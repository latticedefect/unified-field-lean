import Vendor.Whole.Dec29.GapStrip.Cone
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMIRBasin.ConcreteLinkIntegrate
import Mathlib.Logic.Function.DependsOn

/-!
# A zero-free strip round the real couplings, in every volume

Tom, 2026-12-29: "the gap is the strip".

A finite system: links `E`, each with a value in a compact space `G` with a probability measure, and plaquettes `P`, each a real function `|f p| ≤ 1` of the links `lk p`. Its partition function at a complex coupling is `ZZ β f = ∫ exp(β Σ_p f p)`.

* **`good`**: if a plaquette has at most `k + 1` links, a link is in at most `d` plaquettes, and an angle `θ < π/2` satisfies `2d (|Im β| q^k + |Re β| k (sin θ / 2) q^k) ≤ θ` with `q = 1/cos² θ`, then the partition function has no zero, and no choice of a boundary value turns its phase by more than `θ`.
* **`strip`**: for every `B` with `d k B < 1` there is one `δ > 0` such that `ZZ β f ≠ 0` for `|Re β| ≤ B`, `|Im β| ≤ δ`: **for every number of links and of plaquettes.** * **`good_log`**: there `ZZ β f = e^w` with `|w| ≤ |β| |P| q^(k+1)`: the logarithm is of the size of the volume, with one constant.

**The proof.** The links are integrated one at a time. The partition function with the link `a` frozen at `v` depends on `v` only through the plaquettes of `a`; along the line from one value of `a` to another the phase of `Z` turns at the rate `Im (β Σ ⟨f' − f⟩)`, a sum over at most `d` plaquettes. Each average is over a system with one link fewer, frozen link by link at the at most `k` other links of the plaquette, and each of those freezings has turned the phase by at most `θ`. A real function averaged against a weight of phase within `θ` has an imaginary part at most `θ/2` (`im_mass_le`), once for each of the `k` links. So the phase turns by at most `2d (|Im β| + |Re β| k θ/2)` and this stays below `θ` as long as `d k |Re β| < 1`. No expansion in polymers and no counting of them.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GapStrip

open MeasureTheory Set Function

section defs

variable {E P G : Type*} [Fintype E] [DecidableEq E] [Fintype P] [MeasurableSpace G] (μ : Measure G)

/-- The weight at a complex coupling. -/
def wt (β : ℂ) (f : P → (E → G) → ℝ) (ω : E → G) : ℂ := Complex.exp (β * ∑ p, (f p ω : ℂ))

/-- **The partition function at a complex coupling.** -/
def ZZ (β : ℂ) (f : P → (E → G) → ℝ) : ℂ := ∫ ω, wt β f ω ∂Measure.pi fun _ : E => μ

/-- The average of `g`. -/
def AV (β : ℂ) (f : P → (E → G) → ℝ) (g : (E → G) → ℝ) : ℂ := (∫ ω, (g ω : ℂ) * wt β f ω ∂Measure.pi fun _ : E => μ) / ZZ μ β f

/-- The system with the link `a` frozen at `v`. -/
def frz (a : E) (v : G) (f : P → (E → G) → ℝ) : P → (E → G) → ℝ := fun p ω => f p (update ω a v)

/-- The line from one system to another. -/
def mix (f f' : P → (E → G) → ℝ) (t : ℝ) : P → (E → G) → ℝ := fun p ω => f p ω + t * (f' p ω - f p ω)

variable [TopologicalSpace G]

/-- A system whose plaquettes see only the live links `A`. -/
structure Sys (lk : P → Finset E) (A : Finset E) (f : P → (E → G) → ℝ) : Prop where
  cont : ∀ p, Continuous (f p)
  le : ∀ p ω, |f p ω| ≤ 1
  dep : ∀ p, DependsOn (f p) (↑(lk p ∩ A) : Set E)

/-- **What is carried through the induction**: no zero, and averages of functions of one plaquette that are nearly real. -/
def Good (lk : P → Finset E) (β : ℂ) (θ : ℝ) (A : Finset E) : Prop := ∀ f : P → (E → G) → ℝ, Sys lk A f → ZZ μ β f ≠ 0 ∧
  ∀ (p : P) (g : (E → G) → ℝ), Continuous g → (∀ ω, |g ω| ≤ 1) → DependsOn g (↑(lk p ∩ A) : Set E) →
    ‖AV μ β f g‖ ≤ (1 / Real.cos θ ^ 2) ^ (lk p ∩ A).card ∧ |(AV μ β f g).im| ≤ (lk p ∩ A).card * (Real.sin θ / 2) * (1 / Real.cos θ ^ 2) ^ (lk p ∩ A).card

end defs

variable {E P G : Type*} [Fintype E] [DecidableEq E] [Fintype P] [TopologicalSpace G] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

theorem int_cont {F : (E → G) → ℂ} (hF : Continuous F) : Integrable F (Measure.pi fun _ : E => μ) := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **One link integrated last.** -/
theorem int_update (a : E) {F : (E → G) → ℂ} (hF : Continuous F) : ∫ ω, F ω ∂(Measure.pi fun _ : E => μ) = ∫ v, ∫ ω, F (update ω a v) ∂(Measure.pi fun _ : E => μ) ∂μ := by
  have h := YMIRBasin.ConcreteLink.measurePreserving_update_pi (fun _ : E => μ) a
  have cu : Continuous fun p : (E → G) × G => F (update p.1 a p.2) := hF.comp (continuous_fst.update a continuous_snd)
  have hi : Integrable (fun p : (E → G) × G => F (update p.1 a p.2)) ((Measure.pi fun _ : E => μ).prod μ) := cu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e := integral_map (μ := (Measure.pi fun _ : E => μ).prod μ) h.measurable.aemeasurable (f := F) hF.aestronglyMeasurable
  rw [h.map_eq] at e
  exact e.trans (integral_prod_symm _ hi)

theorem cont_frz (a : E) {F : (E → G) → ℂ} (hF : Continuous F) : Continuous fun v => ∫ ω, F (update ω a v) ∂(Measure.pi fun _ : E => μ) := by
  have hc : Continuous (uncurry fun (v : G) (ω : E → G) => F (update ω a v)) := hF.comp (continuous_snd.update a continuous_fst)
  simpa using continuous_parametric_integral_of_continuous (μ := Measure.pi fun _ : E => μ) hc isCompact_univ

section basic

variable {f f' : P → (E → G) → ℝ} {β : ℂ}

omit [Fintype E] [DecidableEq E] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem cont_wt (hf : ∀ p, Continuous (f p)) : Continuous (wt β f) := by
  unfold wt
  exact (continuous_const.mul (continuous_finsetSum _ fun p _ => Complex.continuous_ofReal.comp (hf p))).cexp

theorem AV_mul (r : ℝ) (g : (E → G) → ℝ) : AV μ β f (fun ω => r * g ω) = r * AV μ β f g := by
  unfold AV
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 2
  funext ω
  push_cast; ring

theorem AV_const (h0 : ZZ μ β f ≠ 0) (c : ℝ) : AV μ β f (fun _ => c) = c := by
  unfold AV
  rw [integral_const_mul]
  exact mul_div_cancel_right₀ _ h0

/-- **Along the line from one system to another.** -/
theorem path (hf : ∀ p, Continuous (f p)) (hf' : ∀ p, Continuous (f' p)) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ZZ μ β (mix f f' t) ≠ 0) {c s : P → ℝ}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, ‖AV μ β (mix f f' t) fun ω => f' p ω - f p ω‖ ≤ c p) (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, |(AV μ β (mix f f' t) fun ω => f' p ω - f p ω).im| ≤ s p) :
    ∃ w : ℂ, ZZ μ β f' = Complex.exp w * ZZ μ β f ∧ ‖w‖ ≤ ‖β‖ * ∑ p, c p ∧ |w.im| ≤ |β.im| * ∑ p, c p + |β.re| * ∑ p, s p := by
  set a : (E → G) → ℂ := fun ω => β * ∑ p, (f p ω : ℂ) with ha
  set b : (E → G) → ℂ := fun ω => β * ∑ p, ((f' p ω - f p ω : ℝ) : ℂ) with hb
  have ca : Continuous a := continuous_const.mul (continuous_finsetSum _ fun p _ => Complex.continuous_ofReal.comp (hf p))
  have cb : Continuous b := continuous_const.mul (continuous_finsetSum _ fun p _ => Complex.continuous_ofReal.comp ((hf' p).sub (hf p)))
  have e1 : ∀ t : ℝ, wt β (mix f f' t) = fun ω => Complex.exp (a ω + t * b ω) := fun t => by
    funext ω
    unfold wt mix
    congr 1
    simp only [ha, hb]
    push_cast
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have cm : ∀ t p, Continuous (mix f f' t p) := fun t p => (hf p).add (continuous_const.mul ((hf' p).sub (hf p)))
  have e2 : ∀ t ∈ Icc (0 : ℝ) 1, (∫ ω, b ω * Complex.exp (a ω + t * b ω) ∂Measure.pi fun _ : E => μ) / ZZ μ β (mix f f' t) = β * ∑ p, AV μ β (mix f f' t) fun ω => f' p ω - f p ω := fun t _ => by
    unfold AV
    rw [← Finset.sum_div, ← mul_div_assoc]
    congr 1
    have hi : ∀ p ∈ (Finset.univ : Finset P), Integrable (fun ω => ((f' p ω - f p ω : ℝ) : ℂ) * wt β (mix f f' t) ω) (Measure.pi fun _ : E => μ) := fun p _ => int_cont μ ((Complex.continuous_ofReal.comp ((hf' p).sub (hf p))).mul (cont_wt (cm t)))
    refine Eq.trans ?_ (congrArg (β * ·) (integral_finsetSum _ hi))
    rw [← integral_const_mul]
    congr 1
    funext ω
    rw [e1 t]
    simp only [hb]
    rw [← Finset.sum_mul]; ring
  have cZ' : Continuous fun t : ℝ => ∫ ω, b ω * Complex.exp (a ω + t * b ω) ∂Measure.pi fun _ : E => μ := by
    have hc : Continuous (uncurry fun (t : ℝ) (ω : E → G) => b ω * Complex.exp (a ω + t * b ω)) := by
      have := Complex.continuous_ofReal
      show Continuous fun x : ℝ × (E → G) => b x.2 * Complex.exp (a x.2 + x.1 * b x.2)
      fun_prop
    simpa using continuous_parametric_integral_of_continuous (μ := Measure.pi fun _ : E => μ) hc isCompact_univ
  have eZ : ∀ t : ℝ, ZZ μ β (mix f f' t) = ∫ ω, Complex.exp (a ω + t * b ω) ∂Measure.pi fun _ : E => μ := fun t => by unfold ZZ; rw [e1 t]
  obtain ⟨w, w1, w2, w3⟩ := exists_log (Z := fun t => ZZ μ β (mix f f' t)) (Z' := fun t => ∫ ω, b ω * Complex.exp (a ω + t * b ω) ∂Measure.pi fun _ : E => μ) (M := ‖β‖ * ∑ p, c p) (θ := |β.im| * ∑ p, c p + |β.re| * ∑ p, s p)
    (fun t => by simp only [eZ]; exact hasDerivAt_int ca cb t) cZ' h0 (fun t ht => by
      rw [e2 t ht, norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => hc t ht p)) (norm_nonneg _)) fun t ht => by
      rw [e2 t ht, Complex.mul_im]
      have n1 : |(∑ p, AV μ β (mix f f' t) fun ω => f' p ω - f p ω).re| ≤ ∑ p, c p := (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => hc t ht p))
      have n2 : |(∑ p, AV μ β (mix f f' t) fun ω => f' p ω - f p ω).im| ≤ ∑ p, s p := by
        rw [Complex.im_sum]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => hs t ht p)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, add_comm]
      exact add_le_add (mul_le_mul_of_nonneg_left n1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left n2 (abs_nonneg _))
  have m0 : mix f f' 0 = f := by funext p ω; simp [mix]
  have m1 : mix f f' 1 = f' := by funext p ω; simp [mix]
  simp only [m0, m1] at w1
  exact ⟨w, w1, w2, w3⟩

end basic

section systems

variable {lk : P → Finset E} {A B : Finset E} {f f' : P → (E → G) → ℝ} {β : ℂ} {θ : ℝ}

omit [Fintype E] [Fintype P] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem Sys.mix (hf : Sys lk A f) (hf' : Sys lk A f') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Sys lk A (mix f f' t) where
  cont p := (hf.cont p).add (continuous_const.mul ((hf'.cont p).sub (hf.cont p)))
  le p ω := by
    have h1 := abs_le.1 (hf.le p ω)
    have h2 := abs_le.1 (hf'.le p ω)
    unfold RH.GapStrip.mix
    rw [abs_le]
    constructor <;> nlinarith [ht.1, ht.2]
  dep p x y h := by unfold RH.GapStrip.mix; rw [hf.dep p h, hf'.dep p h]

omit [Fintype E] [TopologicalSpace G] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem dep_frz {g : (E → G) → ℝ} {S : Finset E} (hg : DependsOn g (↑S : Set E)) (a : E) (v : G) : DependsOn (fun ω => g (update ω a v)) (↑(S.erase a) : Set E) := fun x y h => by
  refine hg fun i hi => ?_
  by_cases e : i = a
  · subst e; simp
  · rw [update_of_ne e, update_of_ne e]
    exact h i (by simpa [e] using hi)

omit [Fintype E] [Fintype P] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem Sys.frz (hf : Sys lk A f) (a : E) (v : G) : Sys lk (A.erase a) (frz a v f) where
  cont p := (hf.cont p).comp (continuous_id.update a continuous_const)
  le p ω := hf.le p _
  dep p := by
    have := dep_frz (hf.dep p) a v
    rwa [← Finset.inter_erase] at this

/-- **A link turned**: two systems on the live links `B` that differ only at the plaquettes of one link `a`. -/
theorem turn (hG : Good μ lk β θ B) (hθ0 : 0 ≤ Real.sin θ) (hθ1 : 0 < Real.cos θ) (hf : Sys lk B f) (hf' : Sys lk B f') {a : E} (hsame : ∀ p, a ∉ lk p → f' p = f p) {d k : ℕ}
    (hd : (Finset.univ.filter fun p => a ∈ lk p).card ≤ d) (hk : ∀ p, a ∈ lk p → (lk p ∩ B).card ≤ k) :
    ∃ w : ℂ, ZZ μ β f' = Complex.exp w * ZZ μ β f ∧ |w.im| ≤ 2 * d * (|β.im| * (1 / Real.cos θ ^ 2) ^ k + |β.re| * (k * (Real.sin θ / 2) * (1 / Real.cos θ ^ 2) ^ k)) := by
  set q := 1 / Real.cos θ ^ 2 with hq
  have q1 : 1 ≤ q := by
    rw [hq, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_one₀ hθ1.le (Real.cos_le_one θ)
  have q0 : 0 < q := by linarith
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, ‖AV μ β (RH.GapStrip.mix f f' t) fun ω => f' p ω - f p ω‖ ≤ (if a ∈ lk p then 2 * q ^ k else 0) ∧ |(AV μ β (RH.GapStrip.mix f f' t) fun ω => f' p ω - f p ω).im| ≤ if a ∈ lk p then 2 * (k * (Real.sin θ / 2) * q ^ k) else 0 := fun t ht p => by
    by_cases hp : a ∈ lk p
    · rw [if_pos hp, if_pos hp]
      have e : (fun ω => f' p ω - f p ω) = fun ω => 2 * ((f' p ω - f p ω) / 2) := by funext ω; ring
      obtain ⟨h1, h2⟩ := (hG _ (hf.mix hf' ht)).2 p (fun ω => (f' p ω - f p ω) / 2) (((hf'.cont p).sub (hf.cont p)).div_const 2) (fun ω => by
        have h1 := abs_le.1 (hf.le p ω)
        have h2 := abs_le.1 (hf'.le p ω)
        rw [abs_le]; constructor <;> linarith) fun x y h => by show (f' p x - f p x) / 2 = (f' p y - f p y) / 2; rw [hf.dep p h, hf'.dep p h]
      have hm := hk p hp
      have pm : q ^ (lk p ∩ B).card ≤ q ^ k := pow_le_pow_right₀ q1 hm
      rw [e, AV_mul]
      constructor
      · rw [norm_mul, Complex.norm_real]
        norm_num
        exact h1.trans pm
      · rw [show ((2 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.im_ofReal_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) two_pos.le
        have hm' : ((lk p ∩ B).card : ℝ) ≤ k := by exact_mod_cast hm
        exact mul_le_mul (mul_le_mul_of_nonneg_right hm' (by positivity)) pm (by positivity) (by positivity)
    · rw [if_neg hp, if_neg hp]
      have e : (fun ω => f' p ω - f p ω) = fun ω => 0 * (0 : ℝ) := by funext ω; rw [hsame p hp]; ring
      rw [e, AV_mul]; simp
  obtain ⟨w, w1, -, w3⟩ := path μ hf.cont hf'.cont (fun t ht => (hG _ (hf.mix hf' ht)).1) (fun t ht p => (key t ht p).1) fun t ht p => (key t ht p).2
  refine ⟨w, w1, w3.trans ?_⟩
  have hd' : ((Finset.univ.filter fun p => a ∈ lk p).card : ℝ) ≤ d := by exact_mod_cast hd
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have r1 : 0 ≤ |β.im| * (2 * q ^ k) + |β.re| * (2 * (k * (Real.sin θ / 2) * q ^ k)) := by positivity
  calc _ = ((Finset.univ.filter fun p => a ∈ lk p).card : ℝ) * (|β.im| * (2 * q ^ k) + |β.re| * (2 * (k * (Real.sin θ / 2) * q ^ k))) := by ring
    _ ≤ d * (|β.im| * (2 * q ^ k) + |β.re| * (2 * (k * (Real.sin θ / 2) * q ^ k))) := mul_le_mul_of_nonneg_right hd' r1
    _ = _ := by ring

/-- **The induction**: links are made live one at a time. -/
theorem good {d k : ℕ} (hd : ∀ a, (Finset.univ.filter fun p => a ∈ lk p).card ≤ d) (hk : ∀ p, (lk p).card ≤ k + 1) (hθ0 : 0 ≤ θ) (hθ1 : θ < Real.pi / 2)
    (hθ : 2 * d * (|β.im| * (1 / Real.cos θ ^ 2) ^ k + |β.re| * (k * (Real.sin θ / 2) * (1 / Real.cos θ ^ 2) ^ k)) ≤ θ) : ∀ A : Finset E, Good μ lk β θ A := by
  have hpi := Real.pi_pos
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
  intro f hf
  obtain ⟨v₀⟩ : Nonempty G := nonempty_of_isProbabilityMeasure μ
  -- one link frozen
  have near : ∀ a ∈ A, ∀ u v, Near θ (ZZ μ β (frz a u f)) (ZZ μ β (frz a v f)) := fun a ha u v => by
    obtain ⟨w, w1, w2⟩ := turn μ (ih _ (Finset.erase_ssubset ha)) hs hc (hf.frz a v) (hf.frz a u) (a := a) (k := k) (fun p hp => by
      funext ω
      refine hf.dep p fun i hi => ?_
      have : i ≠ a := by rintro rfl; exact hp (Finset.mem_inter.1 hi).1
      rw [update_of_ne this, update_of_ne this]) (hd a) fun p hp => by
        have h1 : lk p ∩ A.erase a ⊆ (lk p).erase a := fun i hi => by
          rw [Finset.mem_inter, Finset.mem_erase] at hi
          exact Finset.mem_erase.2 ⟨hi.2.1, hi.1⟩
        have h2 := Finset.card_le_card h1
        have h3 := Finset.card_erase_add_one hp
        have h4 := hk p
        omega
    rw [w1]
    exact near_of_exp hθ1.le (w2.trans hθ)
  have cW := cont_wt (β := β) hf.cont
  have cF : ∀ a, Continuous fun v => ZZ μ β (frz a v f) := fun a => cont_frz μ a cW
  have split : ∀ a, ZZ μ β f = ∫ v, ZZ μ β (frz a v f) ∂μ := fun a => int_update μ a cW
  have iG : ∀ {F : G → ℂ}, Continuous F → Integrable F μ := fun hF => hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ : ZZ μ β f ≠ 0 := by
    rcases A.eq_empty_or_nonempty with hA | ⟨a, ha⟩
    · have : wt β f = fun _ => wt β f fun _ => v₀ := by
        funext ω
        unfold wt
        congr 2
        exact Finset.sum_congr rfl fun p _ => by rw [hf.dep p (y := fun _ => v₀) fun i hi => by simp [hA] at hi]
      unfold ZZ
      rw [this, integral_const]
      simp [wt]
    · rw [split a]
      exact int_ne_zero (iG (cF a)) hc (fun v => (ih _ (Finset.erase_ssubset ha) _ (hf.frz a v)).1) (near a ha)
  refine ⟨hZ, fun p g cg hg dg => ?_⟩
  rcases (lk p ∩ A).eq_empty_or_nonempty with hE | ⟨a, ha⟩
  · have e : g = fun _ => g fun _ => v₀ := funext fun ω => dg fun i hi => by simp [hE] at hi
    rw [e, AV_const μ hZ, hE]
    simpa using hg _
  have haA := (Finset.mem_inter.1 ha).2
  have hcard : (lk p ∩ A.erase a).card + 1 = (lk p ∩ A).card := by rw [Finset.inter_erase, Finset.card_erase_add_one ha]
  set m := (lk p ∩ A.erase a).card
  rw [← hcard]
  set q := 1 / Real.cos θ ^ 2 with hq
  have q0 : 0 < q := by positivity
  set ρ : G → ℂ := fun v => ZZ μ β (frz a v f) * (ZZ μ β f)⁻¹ with hρ
  set gv : G → (E → G) → ℝ := fun v ω => g (update ω a v)
  set K : G → ℂ := fun v => AV μ β (frz a v f) (gv v) with hK
  have good' := fun v => ih _ (Finset.erase_ssubset haA) _ (hf.frz a v)
  have bK := fun v => (good' v).2 p (gv v) (cg.comp (continuous_id.update a continuous_const)) (fun ω => hg _) (by
    have := dep_frz dg a v
    rwa [← Finset.inter_erase] at this)
  have cgW : Continuous fun ω => (g ω : ℂ) * wt β f ω := (Complex.continuous_ofReal.comp cg).mul cW
  have cK : Continuous K := (cont_frz μ a cgW).div (cF a) fun v => (good' v).1
  have cρ : Continuous ρ := (cF a).mul continuous_const
  have e : AV μ β f g = ∫ v, K v * ρ v ∂μ := by
    unfold AV
    rw [int_update μ a cgW, div_eq_mul_inv, ← integral_mul_const]
    congr 1
    funext v
    show _ = AV μ β (frz a v f) (gv v) * (ZZ μ β (frz a v f) * (ZZ μ β f)⁻¹)
    unfold AV
    rw [← mul_assoc, div_mul_cancel₀ _ (good' v).1]
    rfl
  have h1 : ∫ v, ρ v ∂μ = 1 := by
    rw [hρ, integral_mul_const, ← split a, mul_inv_cancel₀ hZ]
  obtain ⟨r1, r2⟩ := avg_le (iG cρ) hc h1 (fun u v => (near a haA u v).mul_right _) hs cρ.measurable cK.aestronglyMeasurable (c := q ^ m) (s := m * (Real.sin θ / 2) * q ^ m) (by positivity) (by positivity) (fun v => (bK v).1) fun v => (bK v).2
  rw [e]
  refine ⟨r1.trans_eq (by rw [pow_succ]; ring), r2.trans_eq ?_⟩
  push_cast
  rw [pow_succ]; ring

/-- **No zero, for a system of any size.** -/
theorem no_zero {d k : ℕ} (hd : ∀ a, (Finset.univ.filter fun p => a ∈ lk p).card ≤ d) (hk : ∀ p, (lk p).card ≤ k + 1) (hθ0 : 0 ≤ θ) (hθ1 : θ < Real.pi / 2)
    (hθ : 2 * d * (|β.im| * (1 / Real.cos θ ^ 2) ^ k + |β.re| * (k * (Real.sin θ / 2) * (1 / Real.cos θ ^ 2) ^ k)) ≤ θ) (hf : Sys lk Finset.univ f) : ZZ μ β f ≠ 0 := (good μ hd hk hθ0 hθ1 hθ _ f hf).1

/-- **The logarithm is of the size of the volume.** -/
theorem good_log {d k : ℕ} (hd : ∀ a, (Finset.univ.filter fun p => a ∈ lk p).card ≤ d) (hk : ∀ p, (lk p).card ≤ k + 1) (hθ0 : 0 ≤ θ) (hθ1 : θ < Real.pi / 2)
    (hθ : 2 * d * (|β.im| * (1 / Real.cos θ ^ 2) ^ k + |β.re| * (k * (Real.sin θ / 2) * (1 / Real.cos θ ^ 2) ^ k)) ≤ θ) (hf : Sys lk Finset.univ f) :
    ∃ w : ℂ, ZZ μ β f = Complex.exp w ∧ ‖w‖ ≤ ‖β‖ * (Fintype.card P * (1 / Real.cos θ ^ 2) ^ (k + 1)) := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩
  have q1 : 1 ≤ 1 / Real.cos θ ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_one₀ hc.le (Real.cos_le_one θ)
  have hG := good μ hd hk hθ0 hθ1 hθ Finset.univ
  have h0 : Sys lk Finset.univ (fun (_ : P) (_ : E → G) => (0 : ℝ)) := ⟨fun _ => continuous_const, fun _ _ => by simp, fun _ _ _ _ => rfl⟩
  obtain ⟨w, w1, w2, -⟩ := path μ (β := β) h0.cont hf.cont (fun t ht => (hG _ (h0.mix hf ht)).1) (c := fun _ => (1 / Real.cos θ ^ 2) ^ (k + 1)) (s := fun _ => (1 / Real.cos θ ^ 2) ^ (k + 1)) (fun t ht p => by
    have := ((hG _ (h0.mix hf ht)).2 p (f p) (hf.cont p) (hf.le p) (hf.dep p)).1
    simp only [sub_zero]
    exact this.trans (pow_le_pow_right₀ q1 ((Finset.card_le_card Finset.inter_subset_left).trans (hk p)))) fun t ht p => by
    have := ((hG _ (h0.mix hf ht)).2 p (f p) (hf.cont p) (hf.le p) (hf.dep p)).1
    simp only [sub_zero]
    exact (Complex.abs_im_le_norm _).trans (this.trans (pow_le_pow_right₀ q1 ((Finset.card_le_card Finset.inter_subset_left).trans (hk p))))
  refine ⟨w, ?_, by simpa using w2⟩
  rw [w1]
  simp [ZZ, wt]

end systems

/-- **One angle and one width for every `B` with `d k B < 1`.** -/
theorem width {d k : ℕ} {B : ℝ} (hB0 : 0 ≤ B) (hB : d * k * B < 1) : ∃ θ δ : ℝ, 0 ≤ θ ∧ θ < Real.pi / 2 ∧ 0 < δ ∧
    ∀ β : ℂ, |β.re| ≤ B → |β.im| ≤ δ → 2 * d * (|β.im| * (1 / Real.cos θ ^ 2) ^ k + |β.re| * (k * (Real.sin θ / 2) * (1 / Real.cos θ ^ 2) ^ k)) ≤ θ := by
  set b := d * k * B
  have b0 : 0 ≤ b := by positivity
  have hcont : Filter.Tendsto (fun θ : ℝ => (1 / Real.cos θ ^ 2) ^ k) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have : ContinuousAt (fun θ : ℝ => (1 / Real.cos θ ^ 2) ^ k) 0 := by
      refine ContinuousAt.pow (ContinuousAt.div continuousAt_const (Real.continuous_cos.continuousAt.pow 2) (by simp)) k
    have h := this.tendsto
    simp only [Real.cos_zero, one_pow, div_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have t1 : 1 < min 2 (2 / (1 + b)) := lt_min one_lt_two (by rw [lt_div_iff₀ (by positivity)]; linarith)
  obtain ⟨θ, h1, h2⟩ := ((hcont.eventually (gt_mem_nhds t1)).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  set Q := (1 / Real.cos θ ^ 2) ^ k
  have Q0 : 0 ≤ Q := by positivity
  have Q2 : Q ≤ 2 := h1.le.trans (min_le_left _ _)
  have Q3 : Q * (1 + b) ≤ 2 := by
    have := h1.le.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have θ0 := h2.1
  refine ⟨θ, θ * (1 - b) / (8 * (d + 1)), θ0.le, by linarith [Real.pi_gt_three, h2.2], div_pos (mul_pos θ0 (by linarith)) (by positivity), fun β r1 r2 => ?_⟩
  have s0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi θ0.le (by linarith [Real.pi_gt_three, h2.2])
  have s1 : Real.sin θ ≤ θ := Real.sin_le θ0.le
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e1 : 2 * d * (|β.im| * Q) ≤ θ * (1 - b) / 2 := by
    have : |β.im| * Q ≤ θ * (1 - b) / (8 * (d + 1)) * 2 := mul_le_mul r2 Q2 Q0 (div_nonneg (mul_nonneg θ0.le (by linarith)) (by positivity))
    calc 2 * d * (|β.im| * Q) ≤ 2 * d * (θ * (1 - b) / (8 * (d + 1)) * 2) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = θ * (1 - b) / 2 * (d / (d + 1)) := by field_simp; ring
      _ ≤ θ * (1 - b) / 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) (div_nonneg (mul_nonneg θ0.le (by linarith)) two_pos.le)
      _ = _ := mul_one _
  have e2 : 2 * d * (|β.re| * (k * (Real.sin θ / 2) * Q)) ≤ θ * (b * Q) := by
    calc 2 * d * (|β.re| * (k * (Real.sin θ / 2) * Q)) = d * k * Q * (|β.re| * Real.sin θ) := by ring
      _ ≤ d * k * Q * (B * θ) := mul_le_mul_of_nonneg_left (mul_le_mul r1 s1 s0 hB0) (by positivity)
      _ = _ := by ring
  have e3 : b * Q ≤ (1 + b) / 2 := by
    have h3 : b * Q * (1 + b) ≤ b * 2 := by nlinarith
    have h4 : b * 2 ≤ (1 + b) / 2 * (1 + b) := by nlinarith [sq_nonneg (1 - b)]
    exact le_of_mul_le_mul_right (h3.trans h4) (by positivity)
  calc _ = 2 * d * (|β.im| * Q) + 2 * d * (|β.re| * (k * (Real.sin θ / 2) * Q)) := by ring
    _ ≤ θ * (1 - b) / 2 + θ * ((1 + b) / 2) := add_le_add e1 (e2.trans (mul_le_mul_of_nonneg_left e3 θ0.le))
    _ = θ := by ring

end RH.GapStrip

end

#print axioms RH.GapStrip.good
#print axioms RH.GapStrip.good_log
#print axioms RH.GapStrip.width
