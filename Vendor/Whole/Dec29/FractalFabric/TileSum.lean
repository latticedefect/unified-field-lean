import Vendor.Whole.Dec29.FractalFabric.ClogString
import Vendor.Whole.Dec25.WeakCoupling.SpaceDecimation

/-!
# A block cut into tiles: the string's share, if most tiles can hold a clog

Tom, 2026-12-29: "Use thick clogs / Try to prove the area cost with the π² clog, so the block can get thicker".

The general part, with no lattice in it. Links `E` with values in `SU(2)`; tiles `Q`; each tile sees some of the links (`pull q`), and some of what it sees is its own inside (`inner`), seen by no other tile. The action is a wall part `w`, which sees no inside, and one part `s σ` for each tile, with the sign `σ` of its clog.

* `tile_int`: the insides can be integrated first, each by itself.
* **`compact_pay`**: if a tile that is at rest can be given either sign for less than `P`, then so can every tile that is nearly at rest, and both weights are at least `m e^{−Pβ}`.
* **`tiles_le`**: then the signed sum over all clogs is at most `2 exp (−κ n/2)` of the plain sum, `n` the number of tiles, `κ = m e^{−Pβ}`: at least half the tiles are nearly at rest, or the block pays for the rest.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ThickClog

open Real Finset MeasureTheory StatementsV3 RH.WeakCoupling

abbrev G := SUN 2

/-! ## The insides first -/

section tiles

variable {E Λ Q : Type} [Fintype E] [Fintype Λ] [Fintype Q] [DecidableEq Q] (inner : Λ → Prop) [DecidablePred inner] (pull : Q → Λ → E)

/-- The links inside a tile. -/
abbrev Inn : Type := {a : Λ // inner a}

/-- The links of a tile, its inside drawn anew. -/
def redo (V : Λ → G) (c : Inn inner → G) : Λ → G := ovr (fun a : Inn inner => a.1) V c

/-- The links of the block, the inside of the tile `q` drawn anew. -/
def redoAt (q : Q) (U : E → G) (c : Inn inner → G) : E → G := ovr (fun a : Inn inner => pull q a.1) U c

/-- An inside is seen by its own tile only, once. -/
def Own : Prop := ∀ (q q' : Q) (a b : Λ), inner b → pull q a = pull q' b → q = q' ∧ a = b

variable {inner pull}

lemma Own.inj (h : Own inner pull) (q : Q) : Function.Injective fun a : Inn inner => pull q a.1 := fun a b hab => Subtype.ext (h q q a.1 b.1 b.2 hab).2

lemma redo_same (h : Own inner pull) (q : Q) (U : E → G) (c : Inn inner → G) : redoAt inner pull q U c ∘ pull q = redo inner (U ∘ pull q) c := by
  funext a
  show redoAt inner pull q U c (pull q a) = _
  unfold redoAt redo
  by_cases ha : inner a
  · rw [show pull q a = (fun a : Inn inner => pull q a.1) ⟨a, ha⟩ from rfl, ovr_in (h.inj q)]
    exact (ovr_in (ι := fun a : Inn inner => a.1) Subtype.val_injective (U ∘ pull q) c ⟨a, ha⟩).symm
  · rw [ovr_out _ _ fun (b : Inn inner) hb => ha (by rw [(h q q a b.1 b.2 hb.symm).2]; exact b.2), ovr_out _ _ fun (b : Inn inner) hb => ha (by rw [← hb]; exact b.2)]; rfl

lemma redo_other (h : Own inner pull) {q q' : Q} (hq : q' ≠ q) (U : E → G) (c : Inn inner → G) : redoAt inner pull q U c ∘ pull q' = U ∘ pull q' := by
  funext a
  show redoAt inner pull q U c (pull q' a) = _
  unfold redoAt
  rw [ovr_out _ _ fun (b : Inn inner) hb => hq (h q' q a b.1 b.2 hb.symm).1]; rfl

lemma redo_redo (V : Λ → G) (c c' : Inn inner → G) : redo inner (redo inner V c) c' = redo inner V c' := by
  funext a
  unfold redo
  by_cases ha : inner a
  · rw [show a = (fun a : Inn inner => a.1) ⟨a, ha⟩ from rfl, ovr_in Subtype.val_injective, ovr_in Subtype.val_injective]
  · have k : ∀ b : Inn inner, b.1 ≠ a := fun b hb => ha (by rw [← hb]; exact b.2)
    rw [ovr_out _ _ k, ovr_out _ _ k, ovr_out _ _ k]

variable (inner) in
/-- The mean over the inside. -/
def avg (f : (Λ → G) → ℝ) (V : Λ → G) : ℝ := ∫ c, f (redo inner V c) ∂hM (Inn inner)

lemma continuous_redo : Continuous fun p : (Λ → G) × (Inn inner → G) => redo inner p.1 p.2 := continuous_ovr

lemma continuous_avg {f : (Λ → G) → ℝ} (hf : Continuous f) : Continuous (avg inner f) := by
  have h : Continuous (Function.uncurry fun (V : Λ → G) (c : Inn inner → G) => f (redo inner V c)) := hf.comp continuous_redo
  have h2 := continuous_parametric_integral_of_continuous (μ := hM (Inn inner)) h isCompact_univ
  simp only [Measure.restrict_univ] at h2
  exact h2

lemma avg_redo (f : (Λ → G) → ℝ) (V : Λ → G) (c : Inn inner → G) : avg inner f (redo inner V c) = avg inner f V := by unfold avg; simp only [redo_redo]

/-- **The insides integrated first, each by itself.** -/
theorem tile_int (h : Own inner pull) {g : (E → G) → ℝ} (hg : Continuous g) (hgi : ∀ q U c, g (redoAt inner pull q U c) = g U) {f : (Λ → G) → ℝ} (hf : Continuous f) :
    ∫ U, g U * ∏ q, f (U ∘ pull q) ∂hM E = ∫ U, g U * ∏ q, avg inner f (U ∘ pull q) ∂hM E := by
  have cp : ∀ q : Q, Continuous fun U : E → G => U ∘ pull q := fun q => continuous_pi fun a => continuous_apply (pull q a)
  have key : ∀ S : Finset Q, ∫ U, g U * ∏ q, f (U ∘ pull q) ∂hM E = ∫ U, g U * ∏ q, (if q ∈ S then avg inner f (U ∘ pull q) else f (U ∘ pull q)) ∂hM E := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert q S hq ih =>
      have cF : ∀ T : Finset Q, Continuous fun U : E → G => g U * ∏ q', (if q' ∈ T then avg inner f (U ∘ pull q') else f (U ∘ pull q')) := fun T =>
        hg.mul (continuous_finsetProd _ fun q' _ => by split_ifs; exacts [(continuous_avg hf).comp (cp q'), hf.comp (cp q')])
      rw [ih, integral_ovr (h.inj q) (cF S), integral_ovr (h.inj q) (cF (insert q S))]
      congr 1; funext U
      set A := g U * ∏ q' ∈ univ.erase q, (if q' ∈ S then avg inner f (U ∘ pull q') else f (U ∘ pull q')) with hA
      have e : ∀ (T : Finset Q) (c : Inn inner → G), (∀ q', q' ≠ q → (q' ∈ T ↔ q' ∈ S)) → g (redoAt inner pull q U c) * ∏ q', (if q' ∈ T then avg inner f (redoAt inner pull q U c ∘ pull q') else f (redoAt inner pull q U c ∘ pull q')) =
          A * (if q ∈ T then avg inner f (U ∘ pull q) else f (redo inner (U ∘ pull q) c)) := fun T c hT => by
        rw [hgi, ← mul_prod_erase univ _ (mem_univ q), redo_same h, avg_redo, hA, mul_assoc, mul_comm (∏ q' ∈ univ.erase q, _)]
        congr 2
        refine prod_congr rfl fun q' hq' => ?_
        have hne := ne_of_mem_erase hq'
        rw [redo_other h hne]
        by_cases hs : q' ∈ S <;> simp [hs, hT q' hne]
      refine (integral_congr_ae (Filter.Eventually.of_forall fun c => e S c fun _ _ => Iff.rfl)).trans (Eq.trans ?_ (integral_congr_ae (Filter.Eventually.of_forall fun c => e (insert q S) c fun q' hne => by simp [hne])).symm)
      simp only [hq, if_false, mem_insert_self, if_true]
      rw [integral_const_mul, integral_const, probReal_univ, one_smul]; rfl
  have := key univ
  simpa using this

end tiles

/-! ## Tiles nearly at rest -/

section pay

variable {Λ : Type} [Fintype Λ] {inner : Λ → Prop} [DecidablePred inner] {s : ZMod 2 → (Λ → G) → ℝ}

/-- The weight of a tile with the sign `σ`, its inside free. -/
def wt (inner : Λ → Prop) [DecidablePred inner] (s : ZMod 2 → (Λ → G) → ℝ) (β : ℝ) (σ : ZMod 2) (V : Λ → G) : ℝ := avg inner (fun V => exp (-(β * s σ V))) V

/-- A tile at rest can have either sign for less than `P`. -/
def Pays (inner : Λ → Prop) [DecidablePred inner] (s : ZMod 2 → (Λ → G) → ℝ) (P : ℝ) : Prop := ∀ V, (∃ σ, s σ V = 0) → ∀ σ, ∃ c, s σ (redo inner V c) < P

/-- **Nearly at rest is enough.** -/
theorem compact_pay (hs : ∀ σ, Continuous (s σ)) (h0 : ∀ σ V, 0 ≤ s σ V) {P : ℝ} (hP : 0 < P) (h : Pays inner s P) :
    ∃ η m : ℝ, 0 < η ∧ 0 < m ∧ ∀ β : ℝ, 0 ≤ β → ∀ V, (∃ σ, s σ V < η) → ∀ σ, m * exp (-(P * β)) ≤ wt inner s β σ V := by
  set r : (Λ → G) → ℝ := fun V => min (s 0 V) (s 1 V) with hr
  have cr : Continuous r := (hs 0).min (hs 1)
  set f : ZMod 2 → (Λ → G) → ℝ := fun σ V => max (P - s σ V) 0 with hf
  have cf : ∀ σ, Continuous (f σ) := fun σ => (continuous_const.sub (hs σ)).max continuous_const
  set H : (Λ → G) → ℝ := fun V => min (avg inner (f 0) V) (avg inner (f 1) V) with hH
  have cH : Continuous H := (continuous_avg (cf 0)).min (continuous_avg (cf 1))
  have two : ∀ σ : ZMod 2, σ = 0 ∨ σ = 1 := by decide
  have rz : ∀ V, r V = 0 → ∃ σ, s σ V = 0 := fun V hV => by
    rcases min_choice (s 0 V) (s 1 V) with h | h
    · exact ⟨0, h ▸ hV⟩
    · exact ⟨1, h ▸ hV⟩
  have pos : ∀ V, r V = 0 → 0 < H V := fun V hV => by
    have k : ∀ σ, 0 < avg inner (f σ) V := fun σ => by
      obtain ⟨c, hc⟩ := h V (rz V hV) σ
      have cc : Continuous fun c : Inn inner → G => f σ (redo inner V c) := (cf σ).comp (continuous_redo.comp (Continuous.prodMk_right V))
      have : (hM (Inn inner)).IsOpenPosMeasure := by unfold hM sunHaar; infer_instance
      exact cc.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _) (fun c => le_max_right _ _) (x := c) (by
        show max (P - s σ (redo inner V c)) 0 ≠ 0
        rw [max_eq_left (by linarith)]; linarith)
    exact lt_min (k 0) (k 1)
  obtain ⟨η, hη, hηH⟩ : ∃ η : ℝ, 0 < η ∧ ∀ V, r V ≤ η → 0 < H V := by
    by_cases hne : {V : Λ → G | H V ≤ 0}.Nonempty
    · obtain ⟨V₀, hV₀, hmin⟩ := (isClosed_le cH continuous_const).isCompact.exists_isMinOn hne cr.continuousOn
      have h1 : 0 < r V₀ := lt_of_le_of_ne (le_min (h0 0 _) (h0 1 _)) fun hh => absurd (pos V₀ hh.symm) (not_lt.2 hV₀)
      refine ⟨r V₀ / 2, by positivity, fun V hV => ?_⟩
      by_contra hc
      have := hmin (show V ∈ {V : Λ → G | H V ≤ 0} from not_lt.1 hc)
      simp only [Set.mem_setOf_eq] at this
      have h2 : r V₀ ≤ r V := this
      linarith
    · exact ⟨1, one_pos, fun V _ => by
        by_contra hc
        exact hne ⟨V, not_lt.1 hc⟩⟩
  obtain ⟨m₀, hm₀, hm⟩ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ V, r V ≤ η → m₀ ≤ H V := by
    by_cases hne : {V : Λ → G | r V ≤ η}.Nonempty
    · obtain ⟨V₀, hV₀, hmin⟩ := (isClosed_le cr continuous_const).isCompact.exists_isMinOn hne cH.continuousOn
      exact ⟨H V₀, hηH V₀ hV₀, fun V hV => hmin hV⟩
    · exact ⟨1, one_pos, fun V hV => absurd ⟨V, hV⟩ hne⟩
  refine ⟨η, m₀ / P, hη, by positivity, fun β hβ V hV σ => ?_⟩
  have h1 : r V ≤ η := by
    obtain ⟨σ', h'⟩ := hV
    rcases two σ' with rfl | rfl
    · exact (min_le_left _ _).trans h'.le
    · exact (min_le_right _ _).trans h'.le
  have h2 : m₀ ≤ avg inner (f σ) V := by
    rcases two σ with rfl | rfl
    · exact (hm V h1).trans (min_le_left _ _)
    · exact (hm V h1).trans (min_le_right _ _)
  have c1 : Continuous fun c : Inn inner → G => exp (-(P * β)) / P * f σ (redo inner V c) := continuous_const.mul ((cf σ).comp (continuous_redo.comp (Continuous.prodMk_right V)))
  have c2 : Continuous fun c : Inn inner → G => exp (-(β * s σ (redo inner V c))) := continuous_exp.comp (continuous_const.mul ((hs σ).comp (continuous_redo.comp (Continuous.prodMk_right V)))).neg
  have h3 := integral_mono (int_hM c1) (int_hM c2) fun c => by
    show exp (-(P * β)) / P * max (P - s σ (redo inner V c)) 0 ≤ exp (-(β * s σ (redo inner V c)))
    rcases le_total P (s σ (redo inner V c)) with hle | hle
    · rw [max_eq_right (by linarith), mul_zero]; exact (exp_pos _).le
    · rw [max_eq_left (by linarith), div_mul_eq_mul_div, div_le_iff₀ hP]
      have a1 : exp (-(P * β)) ≤ exp (-(β * s σ (redo inner V c))) := exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hle hβ])
      have a2 := h0 σ (redo inner V c)
      have a3 := exp_pos (-(P * β))
      nlinarith [mul_nonneg a3.le a2]
  rw [integral_const_mul] at h3
  calc m₀ / P * exp (-(P * β)) = exp (-(P * β)) / P * m₀ := by ring
    _ ≤ exp (-(P * β)) / P * avg inner (f σ) V := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ _ := h3

end pay

/-! ## The estimate -/

section estimate

variable {E Λ Q : Type} [Fintype E] [Fintype Λ] [Fintype Q] [DecidableEq Q] {inner : Λ → Prop} [DecidablePred inner] {pull : Q → Λ → E} {s : ZMod 2 → (Λ → G) → ℝ} {w : (E → G) → ℝ}

lemma avg_mono {f f' : (Λ → G) → ℝ} (hf : Continuous f) (hf' : Continuous f') {V : Λ → G} (h : ∀ c, f (redo inner V c) ≤ f' (redo inner V c)) : avg inner f V ≤ avg inner f' V :=
  integral_mono (int_hM (hf.comp (continuous_redo.comp (Continuous.prodMk_right V)))) (int_hM (hf'.comp (continuous_redo.comp (Continuous.prodMk_right V)))) h

lemma avg_const (a : ℝ) (V : Λ → G) : avg inner (fun _ => a) V = a := by unfold avg; simp

/-- **Tiles that can hold a clog wear the string away.** -/
theorem tiles_le (ho : Own inner pull) (hs : ∀ σ, Continuous (s σ)) (h0 : ∀ σ V, 0 ≤ s σ V) (hw : Continuous w) (hw0 : ∀ U, 0 ≤ w U) (hwi : ∀ q U c, w (redoAt inner pull q U c) = w U)
    {β η κ v : ℝ} (hβ : 0 ≤ β) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hκ : κ ≤ β * η / 4) (hv : 2 ≤ v * exp (β * η / 16))
    (good : ∀ V, (∃ σ, s σ V < η) → ∀ σ, κ ≤ wt inner s β σ V)
    (low : (v * exp (-(β * η / 16))) ^ Fintype.card Q ≤ ∫ U, exp (-(β * w U)) * ∏ q, exp (-(β * s 0 (U ∘ pull q))) ∂hM E) :
    |∫ U, exp (-(β * w U)) * ∏ q, (exp (-(β * s 0 (U ∘ pull q))) - exp (-(β * s 1 (U ∘ pull q)))) ∂hM E| ≤
      2 * exp (-(κ * Fintype.card Q / 2)) * ∫ U, exp (-(β * w U)) * ∏ q, (exp (-(β * s 0 (U ∘ pull q))) + exp (-(β * s 1 (U ∘ pull q)))) ∂hM E := by
  classical
  set n := Fintype.card Q with hn
  have cf : ∀ σ, Continuous fun V : Λ → G => exp (-(β * s σ V)) := fun σ => continuous_exp.comp (continuous_const.mul (hs σ)).neg
  have ch : ∀ σ, Continuous fun V : Λ → G => exp (-(β * s σ V / 2)) := fun σ => continuous_exp.comp ((continuous_const.mul (hs σ)).div_const 2).neg
  have cg : Continuous fun U : E → G => exp (-(β * w U)) := continuous_exp.comp (continuous_const.mul hw).neg
  have gi : ∀ q U c, exp (-(β * w (redoAt inner pull q U c))) = exp (-(β * w U)) := fun q U c => by rw [hwi]
  have cp : ∀ q : Q, Continuous fun U : E → G => U ∘ pull q := fun q => continuous_pi fun a => continuous_apply (pull q a)
  set Φ := wt inner s β with hΦ
  have cΦ : ∀ σ, Continuous (Φ σ) := fun σ => continuous_avg (cf σ)
  set B := avg inner (fun V => exp (-(β * s 0 V / 2)) + exp (-(β * s 1 V / 2))) with hB
  have cB : Continuous B := continuous_avg ((ch 0).add (ch 1))
  have slice : ∀ {f : (Λ → G) → ℝ}, Continuous f → ∀ V, Integrable (fun c => f (redo inner V c)) (hM (Inn inner)) := fun hf V => int_hM (hf.comp (continuous_redo.comp (Continuous.prodMk_right V)))
  have aD : ∀ V, avg inner (fun V => exp (-(β * s 0 V)) - exp (-(β * s 1 V))) V = Φ 0 V - Φ 1 V := fun V => integral_sub (slice (cf 0) V) (slice (cf 1) V)
  have aT : ∀ V, avg inner (fun V => exp (-(β * s 0 V)) + exp (-(β * s 1 V))) V = Φ 0 V + Φ 1 V := fun V => integral_add (slice (cf 0) V) (slice (cf 1) V)
  have Φ0 : ∀ σ V, 0 ≤ Φ σ V := fun σ V => integral_nonneg fun _ => (exp_pos _).le
  have Φ1 : ∀ σ V, Φ σ V ≤ 1 := fun σ V => by
    have := avg_mono (inner := inner) (cf σ) (continuous_const (y := (1 : ℝ))) (V := V) fun c => exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (h0 σ _)))
    rwa [avg_const] at this
  have B0 : ∀ V, 0 ≤ B V := fun V => integral_nonneg fun _ => add_nonneg (exp_pos _).le (exp_pos _).le
  have B2 : ∀ V, B V ≤ 2 := fun V => by
    have := avg_mono (inner := inner) ((ch 0).add (ch 1)) (continuous_const (y := (2 : ℝ))) (V := V) fun c => by
      have k : ∀ σ, exp (-(β * s σ (redo inner V c) / 2)) ≤ 1 := fun σ => exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (mul_nonneg hβ (h0 σ _)) two_pos.le))
      show _ + _ ≤ (2 : ℝ)
      linarith [k 0, k 1]
    rwa [avg_const] at this
  have FB : ∀ V, Φ 0 V + Φ 1 V ≤ B V := fun V => by
    rw [← aT]
    refine avg_mono ((cf 0).add (cf 1)) ((ch 0).add (ch 1)) fun c => ?_
    have k : ∀ σ, exp (-(β * s σ (redo inner V c))) ≤ exp (-(β * s σ (redo inner V c) / 2)) := fun σ => exp_le_exp.2 (by linarith [mul_nonneg hβ (h0 σ (redo inner V c))])
    exact add_le_add (k 0) (k 1)
  -- each tile is good or bad
  have dich : ∀ V, (∀ σ, κ ≤ Φ σ V) ∨ Φ 0 V + Φ 1 V ≤ exp (-(β * η / 2)) * B V := fun V => by
    by_cases h : ∃ c σ, s σ (redo inner V c) < η
    · obtain ⟨c, σ, hc⟩ := h
      left; intro σ'
      exact (good _ ⟨σ, hc⟩ σ').trans_eq (avg_redo _ V c)
    · right
      push Not at h
      rw [← aT, hB, ← show avg inner (fun V => exp (-(β * η / 2)) * (exp (-(β * s 0 V / 2)) + exp (-(β * s 1 V / 2)))) V = exp (-(β * η / 2)) * avg inner (fun V => exp (-(β * s 0 V / 2)) + exp (-(β * s 1 V / 2))) V from integral_const_mul _ _]
      refine avg_mono ((cf 0).add (cf 1)) (continuous_const.mul ((ch 0).add (ch 1))) fun c => ?_
      have k : ∀ σ, exp (-(β * s σ (redo inner V c))) ≤ exp (-(β * η / 2)) * exp (-(β * s σ (redo inner V c) / 2)) := fun σ => by
        rw [← exp_add]; exact exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left (h c σ) hβ])
      show exp (-(β * s 0 (redo inner V c))) + exp (-(β * s 1 (redo inner V c))) ≤ exp (-(β * η / 2)) * (exp (-(β * s 0 (redo inner V c) / 2)) + exp (-(β * s 1 (redo inner V c) / 2)))
      rw [mul_add]; exact add_le_add (k 0) (k 1)
  have goodle : ∀ V, (∀ σ, κ ≤ Φ σ V) → |Φ 0 V - Φ 1 V| ≤ exp (-κ) * (Φ 0 V + Φ 1 V) := fun V h => by
    have a := h 0; have b := h 1
    have c := Φ1 0 V; have d := Φ1 1 V
    have e : 1 - κ ≤ exp (-κ) := by linarith [add_one_le_exp (-κ)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right e (add_nonneg (Φ0 0 V) (Φ0 1 V)))
    rw [abs_le]
    constructor <;> nlinarith
  have anyle : ∀ V, |Φ 0 V - Φ 1 V| ≤ Φ 0 V + Φ 1 V := fun V => by rw [abs_le]; constructor <;> linarith [Φ0 0 V, Φ0 1 V]
  have point : ∀ W : Q → Λ → G, |∏ q, (Φ 0 (W q) - Φ 1 (W q))| ≤ exp (-(κ * n / 2)) * ∏ q, (Φ 0 (W q) + Φ 1 (W q)) + exp (-(β * η * n / 4)) * ∏ q, B (W q) := fun W => by
    set S := univ.filter fun q : Q => ∀ σ, κ ≤ Φ σ (W q) with hS
    have hcard : (S.card : ℝ) + ((univ.filter fun q : Q => ¬∀ σ, κ ≤ Φ σ (W q)).card : ℝ) = n := by
      rw [hS, hn, ← card_univ]; exact_mod_cast card_filter_add_card_filter_not (s := (univ : Finset Q)) fun q : Q => ∀ σ, κ ≤ Φ σ (W q)
    have p1 : 0 ≤ ∏ q, (Φ 0 (W q) + Φ 1 (W q)) := prod_nonneg fun q _ => add_nonneg (Φ0 0 _) (Φ0 1 _)
    have p2 : 0 ≤ ∏ q, B (W q) := prod_nonneg fun q _ => B0 _
    rw [abs_prod]
    rcases le_total ((n : ℝ) / 2) S.card with h | h
    · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le p2))
      calc ∏ q, |Φ 0 (W q) - Φ 1 (W q)| ≤ ∏ q, ((if ∀ σ, κ ≤ Φ σ (W q) then exp (-κ) else 1) * (Φ 0 (W q) + Φ 1 (W q))) := prod_le_prod (fun _ _ => abs_nonneg _) fun q _ => by
            split_ifs with hq
            · exact goodle _ hq
            · rw [one_mul]; exact anyle _
        _ = exp (-(κ * S.card)) * ∏ q, (Φ 0 (W q) + Φ 1 (W q)) := by
            rw [prod_mul_distrib, prod_ite, prod_const, prod_const_one, mul_one, ← exp_nat_mul]; congr 2; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.2 (by nlinarith)) p1
    · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (exp_pos _).le p1))
      have hb : (n : ℝ) / 2 ≤ (univ.filter fun q : Q => ¬∀ σ, κ ≤ Φ σ (W q)).card := by linarith
      calc ∏ q, |Φ 0 (W q) - Φ 1 (W q)| ≤ ∏ q, ((if ∀ σ, κ ≤ Φ σ (W q) then 1 else exp (-(β * η / 2))) * B (W q)) := prod_le_prod (fun _ _ => abs_nonneg _) fun q _ => by
            split_ifs with hq
            · rw [one_mul]; exact (anyle _).trans (FB _)
            · exact (anyle _).trans ((dich (W q)).resolve_left hq)
        _ = exp (-(β * η / 2 * (univ.filter fun q : Q => ¬∀ σ, κ ≤ Φ σ (W q)).card)) * ∏ q, B (W q) := by
            rw [prod_mul_distrib, prod_ite, prod_const_one, one_mul, prod_const, ← exp_nat_mul]; congr 2; ring
        _ ≤ _ := by
            have hη : 0 ≤ β * η := by linarith
            exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (by nlinarith)) p2
  have iD := tile_int ho cg gi ((cf 0).sub (cf 1))
  have iT := tile_int ho cg gi ((cf 0).add (cf 1))
  simp only [Pi.sub_apply, Pi.add_apply] at iD iT
  have eD : (fun V : Λ → G => exp (-(β * s 0 V)) - exp (-(β * s 1 V))) = (fun V => exp (-(β * s 0 V))) - fun V => exp (-(β * s 1 V)) := rfl
  have eT : (fun V : Λ → G => exp (-(β * s 0 V)) + exp (-(β * s 1 V))) = (fun V => exp (-(β * s 0 V))) + fun V => exp (-(β * s 1 V)) := rfl
  rw [← eD] at iD
  rw [← eT] at iT
  simp only [aD] at iD
  simp only [aT] at iT
  rw [iD, iT]
  have c1 : Continuous fun U : E → G => exp (-(β * w U)) * ∏ q, (Φ 0 (U ∘ pull q) - Φ 1 (U ∘ pull q)) := cg.mul (continuous_finsetProd _ fun q _ => ((cΦ 0).comp (cp q)).sub ((cΦ 1).comp (cp q)))
  have c2 : Continuous fun U : E → G => exp (-(β * w U)) * ∏ q, (Φ 0 (U ∘ pull q) + Φ 1 (U ∘ pull q)) := cg.mul (continuous_finsetProd _ fun q _ => ((cΦ 0).comp (cp q)).add ((cΦ 1).comp (cp q)))
  have c3 : Continuous fun U : E → G => exp (-(β * w U)) * ∏ q, B (U ∘ pull q) := cg.mul (continuous_finsetProd _ fun q _ => cB.comp (cp q))
  have c4 : Continuous fun U : E → G => exp (-(β * w U)) * ∏ q, exp (-(β * s 0 (U ∘ pull q))) := cg.mul (continuous_finsetProd _ fun q _ => (cf 0).comp (cp q))
  have c5 : Continuous fun U : E → G => exp (-(β * w U)) * ∏ q, (exp (-(β * s 0 (U ∘ pull q))) + exp (-(β * s 1 (U ∘ pull q)))) := cg.mul (continuous_finsetProd _ fun q _ => ((cf 0).comp (cp q)).add ((cf 1).comp (cp q)))
  set T := ∫ U, exp (-(β * w U)) * ∏ q, (Φ 0 (U ∘ pull q) + Φ 1 (U ∘ pull q)) ∂hM E with hT
  have T1 : (v * exp (-(β * η / 16))) ^ n ≤ T := by
    rw [← iT]
    refine low.trans (integral_mono (int_hM c4) (int_hM c5) fun U => ?_)
    exact mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => (exp_pos _).le) fun q _ => le_add_of_nonneg_right (exp_pos _).le) (exp_pos _).le
  have hB' : ∫ U, exp (-(β * w U)) * ∏ q, B (U ∘ pull q) ∂hM E ≤ 2 ^ n := by
    have := integral_mono (int_hM c3) (int_hM (continuous_const (y := (2 : ℝ) ^ n))) fun U => by
      show exp (-(β * w U)) * ∏ q, B (U ∘ pull q) ≤ 2 ^ n
      calc _ ≤ 1 * ∏ _q : Q, (2 : ℝ) := mul_le_mul (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (hw0 U)))) (prod_le_prod (fun _ _ => B0 _) fun _ _ => B2 _) (prod_nonneg fun _ _ => B0 _) zero_le_one
        _ = _ := by rw [one_mul, prod_const, card_univ]
    simpa using this
  have h2n : exp (-(β * η * n / 4)) * 2 ^ n ≤ exp (-(κ * n / 2)) * T := by
    have a1 : (2 : ℝ) ^ n ≤ (v * exp (β * η / 16)) ^ n := pow_le_pow_left₀ two_pos.le hv n
    have a2 : (v * exp (β * η / 16)) ^ n = exp (β * η * n / 8) * (v * exp (-(β * η / 16))) ^ n := by
      have : v * exp (β * η / 16) = exp (β * η / 8) * (v * exp (-(β * η / 16))) := by
        rw [mul_left_comm, ← exp_add]; congr 2; ring
      rw [this, mul_pow, ← exp_nat_mul]; congr 2; ring
    have hTp : 0 ≤ T := integral_nonneg fun U => mul_nonneg (exp_pos _).le (prod_nonneg fun q _ => add_nonneg (Φ0 0 _) (Φ0 1 _))
    calc exp (-(β * η * n / 4)) * 2 ^ n ≤ exp (-(β * η * n / 4)) * (exp (β * η * n / 8) * T) := mul_le_mul_of_nonneg_left (a1.trans (a2.le.trans (mul_le_mul_of_nonneg_left T1 (exp_pos _).le))) (exp_pos _).le
      _ = exp (-(β * η * n / 8)) * T := by rw [← mul_assoc, ← exp_add]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg (α := ℝ) n)])) hTp
  calc |∫ U, exp (-(β * w U)) * ∏ q, (Φ 0 (U ∘ pull q) - Φ 1 (U ∘ pull q)) ∂hM E| ≤ ∫ U, |exp (-(β * w U)) * ∏ q, (Φ 0 (U ∘ pull q) - Φ 1 (U ∘ pull q))| ∂hM E := abs_integral_le_integral_abs
    _ ≤ ∫ U, (exp (-(κ * n / 2)) * (exp (-(β * w U)) * ∏ q, (Φ 0 (U ∘ pull q) + Φ 1 (U ∘ pull q))) + exp (-(β * η * n / 4)) * (exp (-(β * w U)) * ∏ q, B (U ∘ pull q))) ∂hM E := by
        refine integral_mono (int_hM c1.abs) (int_hM ((continuous_const.mul c2).add (continuous_const.mul c3))) fun U => ?_
        show |_ * _| ≤ _
        rw [abs_mul, abs_of_pos (exp_pos _)]
        have := mul_le_mul_of_nonneg_left (point fun q => U ∘ pull q) (exp_pos (-(β * w U))).le
        refine this.trans (le_of_eq ?_); ring
    _ = exp (-(κ * n / 2)) * T + exp (-(β * η * n / 4)) * ∫ U, exp (-(β * w U)) * ∏ q, B (U ∘ pull q) ∂hM E := by
        have d2 : Continuous fun U : E → G => exp (-(κ * n / 2)) * (exp (-(β * w U)) * ∏ q, (Φ 0 (U ∘ pull q) + Φ 1 (U ∘ pull q))) := continuous_const.mul c2
        have d3 : Continuous fun U : E → G => exp (-(β * η * n / 4)) * (exp (-(β * w U)) * ∏ q, B (U ∘ pull q)) := continuous_const.mul c3
        rw [integral_add (int_hM d2) (int_hM d3), integral_const_mul, integral_const_mul]
    _ ≤ exp (-(κ * n / 2)) * T + exp (-(κ * n / 2)) * T := by
        have := (mul_le_mul_of_nonneg_left hB' (exp_pos (-(β * η * n / 4))).le).trans h2n
        linarith
    _ = _ := by ring

end estimate

end RH.ThickClog

end

#print axioms RH.ThickClog.tile_int
#print axioms RH.ThickClog.compact_pay
#print axioms RH.ThickClog.tiles_le
