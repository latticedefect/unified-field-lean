import Vendor.Whole.Jan01.PairWaves.SecondRicci

/-!
# Einstein's equations, one order beyond Newton

Tom, 2027-01-01: "Derive it", the form of the correction for two bodies that `PairLaw.lean` puts in. The metric of slow bodies, for light of the speed `1/ε`, has three parts: Newton's potential `U`, a drag `V` and the next term `ψ` of the rate of clocks.

* `slowMetric`: `−(1 − 2ε²U + 2ε⁴(U² − ψ)) dx₀² − 8ε³ V_i dx₀ dx_i + (1 + 2ε²U) dx_i²`, all of them in the time `t = ε x₀` of the bodies.
* `slow_second`: its Ricci tensor to the second order, from `ricci_second`. `lin_time`, `lin_mixed`, `lin_space`: the first order, exactly. **`quad_iso`**: the second order, in the entry of time, is `−2|∇U|²` where `U` has no source.
* **`limits`**: the first term of every entry. **`beyond_newton`**: the vacuum equations hold at this order if and only if `ΔU = 0`, `ΔV_j = ∂_j(∂_tU + ∂·V)` and `Δψ = −3∂_t²U − 4∂_t ∂·V` (`NewtonNext`).

**What it teaches.** With the rate of clocks written as `e^{−2ε²(U + ε²ψ)}` the field does not act on itself at this order: `−2U²` in the metric takes up the whole of `quad_iso`. So the fields of several bodies add, and that is why the action of two bodies has one term for each pair of masses.

**Triviality check.** The three equations are in every book on the motion of planets (Einstein, Infeld and Hoffmann 1938; Chandrasekhar 1965). Here they are an equivalence with the tree's own `ricci`, with limits and not with dropped terms.
**What it is not.** The metric has this form by assumption: rulers the same in every direction, and no other part at this order.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology RH.GravityLaw RH.GravityLaw.Linearised RH.GravityLaw.Calculus
open scoped Matrix

/-! ## 1. Slow time -/

/-- How much slower than light a change in the direction `a` is. -/
def wt (ε : ℝ) (a : Fin 4) : ℝ := if a = 0 then ε else 1

/-- The time of slow bodies, `t = ε x⁰ + d`, for light of the speed `1/ε`. -/
def clock (ε d : ℝ) (q : Coord 4) : Coord 4 := fun a => wt ε a * q a + if a = 0 then d else 0

theorem clock_deriv (ε d : ℝ) (q : Coord 4) : HasFDerivAt (clock ε d) (ContinuousLinearMap.pi fun a => wt ε a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a) q := by
  rw [hasFDerivAt_pi]; intro a
  exact ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a).hasFDerivAt (x := q)).const_mul (wt ε a)).add_const _)

theorem clock_smooth (ε d : ℝ) : ContDiff ℝ 2 (clock ε d) := by unfold clock; fun_prop

section chain
variable {F : Coord 4 → ℝ} {ε d : ℝ} {q : Coord 4}

theorem clock_d (hF : DifferentiableAt ℝ F (clock ε d q)) (a : Fin 4) : coordPartial a (fun q => F (clock ε d q)) q = wt ε a * coordPartial a F (clock ε d q) := by
  have h := (hF.hasFDerivAt.comp q (clock_deriv ε d q)).fderiv
  change fderiv ℝ (F ∘ clock ε d) q (Pi.single a 1) = _
  rw [h, ContinuousLinearMap.comp_apply, coordPartial, ← smul_eq_mul, ← map_smul]
  congr 1; funext b
  by_cases hb : b = a
  · subst hb; simp
  · simp [hb]

theorem clock_dd (hF : ContDiffAt ℝ 2 F (clock ε d q)) (a b : Fin 4) :
    coordPartial a (coordPartial b fun q => F (clock ε d q)) q = wt ε a * wt ε b * coordPartial a (coordPartial b F) (clock ε d q) := by
  have ev : ∀ᶠ y in 𝓝 (clock ε d q), DifferentiableAt ℝ F y := (hF.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  have e : coordPartial b (fun q => F (clock ε d q)) =ᶠ[𝓝 q] fun q => wt ε b * coordPartial b F (clock ε d q) := by
    filter_upwards [(clock_smooth ε d).continuous.continuousAt.eventually ev] with y hy using clock_d hy b
  have d2 : DifferentiableAt ℝ (coordPartial b F) (clock ε d q) := differentiableAt_coordPartial hF b
  rw [Covariance.coordPartial_congr a e, coordPartial_const_mul, clock_d d2 a]; ring
end chain

/-! ## 2. The metric of slow bodies -/

/-- The parts of the field: Newton's potential `U` in every direction; the drag `V`, in the entries of time and space; what is new in the rate of clocks. -/
def partA (U : Coord 4 → ℝ) (a b : Fin 4) (q : Coord 4) : ℝ := if a = b then 2 * U q else 0
def partB (V : Fin 4 → Coord 4 → ℝ) (a b : Fin 4) (q : Coord 4) : ℝ := if a = 0 then (if b = 0 then 0 else -4 * V b q) else if b = 0 then -4 * V a q else 0
def partC (U ψ : Coord 4 → ℝ) (a b : Fin 4) (q : Coord 4) : ℝ := if a = 0 then (if b = 0 then 2 * ψ q - 2 * U q ^ 2 else 0) else 0

/-- The entries of the field, in the time of slow bodies. -/
def entry (U ψ : Coord 4 → ℝ) (V : Fin 4 → Coord 4 → ℝ) (ε : ℝ) (a b : Fin 4) (q : Coord 4) : ℝ := partA U a b q + ε * partB V a b q + ε ^ 2 * partC U ψ a b q

def slowField (U ψ : Coord 4 → ℝ) (V : Fin 4 → Coord 4 → ℝ) (ε : ℝ) : MetricField 4 := fun q => Matrix.of fun a b => entry U ψ V ε a b (clock ε 0 q)

/-- **The metric of slow bodies**, for light of the speed `1/ε`: `−(1 − 2ε²U + 2ε⁴(U² − ψ)) dx₀² − 8ε³ V_i dx₀ dx_i + (1 + 2ε²U) dx_i²`. -/
def slowMetric (U ψ : Coord 4 → ℝ) (V : Fin 4 → Coord 4 → ℝ) (ε : ℝ) : MetricField 4 := perturb (eta 4) (slowField U ψ V ε) (ε ^ 2)

/-- The place `(t, x)` in the coordinates of the metric. -/
def spotAt (p : Coord 4) (ε : ℝ) : Coord 4 := fun a => if a = 0 then p 0 / ε else p a

theorem clock_spot (p : Coord 4) {ε : ℝ} (hε : ε ≠ 0) : clock ε 0 (spotAt p ε) = p := by
  funext a; by_cases ha : a = 0
  · subst ha; simp [clock, spotAt, wt]; field_simp
  · simp [clock, spotAt, wt, ha]

theorem clock_still (p : Coord 4) : clock 0 (p 0) p = p := by
  funext a; by_cases ha : a = 0
  · subst ha; simp [clock, wt]
  · simp [clock, wt, ha]

theorem entry_symm (U ψ : Coord 4 → ℝ) (V : Fin 4 → Coord 4 → ℝ) (ε : ℝ) (a b : Fin 4) (q : Coord 4) : entry U ψ V ε a b q = entry U ψ V ε b a q := by
  unfold entry partA partB partC
  by_cases h : a = b
  · subst h; rfl
  · by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp_all [eq_comm]

section jets
variable {U ψ : Coord 4 → ℝ} {V : Fin 4 → Coord 4 → ℝ} {p : Coord 4}

theorem parts_smooth (hU : ContDiffAt ℝ 2 U p) (hψ : ContDiffAt ℝ 2 ψ p) (hV : ∀ a, ContDiffAt ℝ 2 (V a) p) (a b : Fin 4) : ContDiffAt ℝ 2 (partA U a b) p ∧ ContDiffAt ℝ 2 (partB V a b) p ∧ ContDiffAt ℝ 2 (partC U ψ a b) p := by
  have := hV a; have := hV b
  refine ⟨?_, ?_, ?_⟩
  · unfold partA; split_ifs <;> fun_prop
  · unfold partB; split_ifs <;> fun_prop
  · unfold partC; split_ifs <;> fun_prop

theorem entry_smooth (hU : ContDiffAt ℝ 2 U p) (hψ : ContDiffAt ℝ 2 ψ p) (hV : ∀ a, ContDiffAt ℝ 2 (V a) p) (ε : ℝ) (a b : Fin 4) : ContDiffAt ℝ 2 (entry U ψ V ε a b) p := by
  obtain ⟨h1, h2, h3⟩ := parts_smooth hU hψ hV a b
  unfold entry; fun_prop

theorem entry_d (hU : ContDiffAt ℝ 2 U p) (hψ : ContDiffAt ℝ 2 ψ p) (hV : ∀ a, ContDiffAt ℝ 2 (V a) p) (ε : ℝ) (i a b : Fin 4) :
    coordPartial i (entry U ψ V ε a b) p = coordPartial i (partA U a b) p + ε * coordPartial i (partB V a b) p + ε ^ 2 * coordPartial i (partC U ψ a b) p := by
  obtain ⟨h1, h2, h3⟩ := parts_smooth hU hψ hV a b
  have h1 := h1.differentiableAt (by norm_num); have h2 := h2.differentiableAt (by norm_num); have h3 := h3.differentiableAt (by norm_num)
  change coordPartial i (fun q => partA U a b q + ε * partB V a b q + ε ^ 2 * partC U ψ a b q) p = _
  rw [coordPartial_add (h1.fun_add (h2.const_mul ε)) (h3.const_mul _), coordPartial_add h1 (h2.const_mul ε), coordPartial_const_mul, coordPartial_const_mul]

theorem near2 {f : Coord 4 → ℝ} (hf : ContDiffAt ℝ 2 f p) : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 f q := hf.eventually (by norm_num)

theorem entry_dd (hU : ContDiffAt ℝ 2 U p) (hψ : ContDiffAt ℝ 2 ψ p) (hV : ∀ a, ContDiffAt ℝ 2 (V a) p) (ε : ℝ) (i j a b : Fin 4) :
    coordPartial i (coordPartial j (entry U ψ V ε a b)) p = coordPartial i (coordPartial j (partA U a b)) p + ε * coordPartial i (coordPartial j (partB V a b)) p + ε ^ 2 * coordPartial i (coordPartial j (partC U ψ a b)) p := by
  obtain ⟨h1, h2, h3⟩ := parts_smooth hU hψ hV a b
  have e : coordPartial j (entry U ψ V ε a b) =ᶠ[𝓝 p] fun q => coordPartial j (partA U a b) q + ε * coordPartial j (partB V a b) q + ε ^ 2 * coordPartial j (partC U ψ a b) q := by
    filter_upwards [near2 hU, near2 hψ, eventually_all.2 fun a => near2 (hV a)] with q a1 a2 a3 using entry_d a1 a2 a3 ε j a b
  have h1 := differentiableAt_coordPartial h1 j; have h2 := differentiableAt_coordPartial h2 j; have h3 := differentiableAt_coordPartial h3 j
  rw [Covariance.coordPartial_congr i e, coordPartial_add (h1.fun_add (h2.const_mul ε)) (h3.const_mul _), coordPartial_add h1 (h2.const_mul ε), coordPartial_const_mul, coordPartial_const_mul]

/-- The field with Newton's potential alone, held still. -/
def heldStill (U : Coord 4 → ℝ) (d : ℝ) : MetricField 4 := fun q => Matrix.of fun a b => partA U a b (clock 0 d q)

/-- **The Ricci tensor of slow bodies, to the second order.** -/
theorem slow_second (hU : ContDiffAt ℝ 2 U p) (hψ : ContDiffAt ℝ 2 ψ p) (hV : ∀ a, ContDiffAt ℝ 2 (V a) p) (k j : Fin 4) :
    Tendsto (fun ε => (ricci (slowMetric U ψ V ε) k j (spotAt p ε) / ε ^ 2 - linRicci (eta 4) (slowField U ψ V ε) k j (spotAt p ε)) / ε ^ 2) (𝓝[≠] 0) (𝓝 (quadRicci (eta 4) (heldStill U (p 0)) k j p)) := by
  have cw : ∀ i : Fin 4, Continuous fun ε : ℝ => wt ε i := fun i => by unfold wt; split_ifs <;> fun_prop
  have ne : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ≠ 0 := self_mem_nhdsWithin
  have T : ∀ {f : ℝ → ℝ}, Continuous f → Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := fun hf => hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have pA := fun a b => (parts_smooth hU hψ hV a b).1
  refine ricci_second (h := slowField U ψ V) (h₀ := heldStill U (p 0)) (p := spotAt p) (p₀ := p) eta_det_ne eta_isSymm (fun ε q => Matrix.IsSymm.ext fun a b => entry_symm U ψ V ε b a _) ?_ ?_ (fun a b => ?_) (fun i a b => ?_) (fun i j a b => ?_) k j
  · filter_upwards [ne] with ε hε a b
    have h := entry_smooth hU hψ hV ε a b
    rw [← clock_spot p hε] at h
    exact h.comp _ (clock_smooth ε 0).contDiffAt
  · intro a b
    have h := pA a b
    rw [← clock_still p] at h
    exact h.comp _ (clock_smooth 0 (p 0)).contDiffAt
  · have t := T (f := fun ε => partA U a b p + ε * partB V a b p + ε ^ 2 * partC U ψ a b p) (by fun_prop)
    have v : heldStill U (p 0) p a b = partA U a b p := by simp [heldStill, clock_still]
    rw [v]
    refine (t.congr' (ne.mono fun ε hε => ?_)).trans (le_of_eq (by simp))
    show _ = entry U ψ V ε a b (clock ε 0 (spotAt p ε)); rw [clock_spot p hε]; rfl
  · have t := T (f := fun ε => wt ε i * (coordPartial i (partA U a b) p + ε * coordPartial i (partB V a b) p + ε ^ 2 * coordPartial i (partC U ψ a b) p)) (by have := cw i; fun_prop)
    have v : coordPartial i (fun q => heldStill U (p 0) q a b) p = wt 0 i * coordPartial i (partA U a b) p := by
      have := clock_d (F := partA U a b) (ε := 0) (d := p 0) (q := p) (by rw [clock_still]; exact (pA a b).differentiableAt (by norm_num)) i
      rw [clock_still] at this; exact this
    rw [v]
    refine (t.congr' (ne.mono fun ε hε => ?_)).trans (le_of_eq (by simp))
    have := clock_d (F := entry U ψ V ε a b) (ε := ε) (d := 0) (q := spotAt p ε) (by rw [clock_spot p hε]; exact (entry_smooth hU hψ hV ε a b).differentiableAt (by norm_num)) i
    rw [clock_spot p hε, entry_d hU hψ hV] at this; exact this.symm
  · have t := T (f := fun ε => wt ε i * wt ε j * (coordPartial i (coordPartial j (partA U a b)) p + ε * coordPartial i (coordPartial j (partB V a b)) p + ε ^ 2 * coordPartial i (coordPartial j (partC U ψ a b)) p)) (by have := cw i; have := cw j; fun_prop)
    have v : coordPartial i (coordPartial j fun q => heldStill U (p 0) q a b) p = wt 0 i * wt 0 j * coordPartial i (coordPartial j (partA U a b)) p := by
      have := clock_dd (F := partA U a b) (ε := 0) (d := p 0) (q := p) (by rw [clock_still]; exact pA a b) i j
      rw [clock_still] at this; exact this
    rw [v]
    refine (t.congr' (ne.mono fun ε hε => ?_)).trans (le_of_eq (by simp))
    have := clock_dd (F := entry U ψ V ε a b) (ε := ε) (d := 0) (q := spotAt p ε) (by rw [clock_spot p hε]; exact entry_smooth hU hψ hV ε a b) i j
    rw [clock_spot p hε, entry_dd hU hψ hV] at this; exact this.symm
end jets

/-! ## 3. The first order -/

section value
variable {U ψ : Coord 4 → ℝ} {V : Fin 4 → Coord 4 → ℝ} {p : Coord 4}

theorem dd_mul (c : ℝ) (f : Coord 4 → ℝ) (x y : Fin 4) (p : Coord 4) : coordPartial x (coordPartial y fun q => c * f q) p = c * coordPartial x (coordPartial y f) p := by
  have : coordPartial y (fun q => c * f q) = fun q => c * coordPartial y f q := funext fun q => coordPartial_const_mul _ _ _ _
  rw [this, coordPartial_const_mul]

theorem dd_zero (x y : Fin 4) (p : Coord 4) : coordPartial x (coordPartial y fun _ : Coord 4 => (0 : ℝ)) p = 0 := by
  have : coordPartial y (fun _ : Coord 4 => (0 : ℝ)) = fun _ => 0 := funext fun q => coordPartial_const _ _ _
  rw [this, coordPartial_const]

theorem dd_rest (hU : ContDiffAt ℝ 2 U p) (hψ : ContDiffAt ℝ 2 ψ p) (x y : Fin 4) : coordPartial x (coordPartial y fun q => 2 * ψ q - 2 * U q ^ 2) p =
    2 * coordPartial x (coordPartial y ψ) p - 4 * (coordPartial x U p * coordPartial y U p + U p * coordPartial x (coordPartial y U) p) := by
  have e : (coordPartial y fun q => 2 * ψ q - 2 * U q ^ 2) =ᶠ[𝓝 p] fun q => 2 * coordPartial y ψ q - 4 * (U q * coordPartial y U q) := by
    filter_upwards [near2 hU, near2 hψ] with q a b
    have a := a.differentiableAt (by norm_num); have b := b.differentiableAt (by norm_num)
    have e1 : (fun q => 2 * ψ q - 2 * U q ^ 2) = fun q => 2 * ψ q - 2 * (U q * U q) := funext fun q => by ring
    rw [e1, coordPartial_sub (b.const_mul 2) ((a.fun_mul a).const_mul 2), coordPartial_const_mul, coordPartial_const_mul, Covariance.coordPartial_mul y a a]; ring
  have a := hU.differentiableAt (by norm_num)
  have a' := differentiableAt_coordPartial hU y; have b' := differentiableAt_coordPartial hψ y
  rw [Covariance.coordPartial_congr x e, coordPartial_sub (b'.const_mul 2) ((a.fun_mul a').const_mul 4), coordPartial_const_mul, coordPartial_const_mul, Covariance.coordPartial_mul x a a']

/-- The second changes of an entry. -/
def jet (ε : ℝ) (uu cc : Fin 4 → Fin 4 → ℝ) (vv : Fin 4 → Fin 4 → Fin 4 → ℝ) (x y a b : Fin 4) : ℝ :=
  (if a = b then 2 * uu x y else 0) + ε * (if a = 0 then (if b = 0 then 0 else -4 * vv b x y) else if b = 0 then -4 * vv a x y else 0) + ε ^ 2 * (if a = 0 then (if b = 0 then cc x y else 0) else 0)

theorem entry_jet (hU : ContDiffAt ℝ 2 U p) (hψ : ContDiffAt ℝ 2 ψ p) (hV : ∀ a, ContDiffAt ℝ 2 (V a) p) (ε : ℝ) (x y a b : Fin 4) : coordPartial x (coordPartial y (entry U ψ V ε a b)) p =
    jet ε (fun x y => coordPartial x (coordPartial y U) p) (fun x y => coordPartial x (coordPartial y fun q => 2 * ψ q - 2 * U q ^ 2) p) (fun c x y => coordPartial x (coordPartial y (V c)) p) x y a b := by
  rw [entry_dd hU hψ hV, jet]
  congr 1
  · congr 1
    · by_cases h : a = b
      · simp only [if_pos h, ← dd_mul]; congr 2; funext q; simp [partA, h]
      · simp only [if_neg h]; rw [← dd_zero x y p]; congr 2; funext q; simp [partA, h]
    · congr 1
      by_cases h : a = 0 <;> by_cases h' : b = 0
      · simp only [h, h', if_true]; rw [← dd_zero x y p]; congr 2
      · simp only [h, h', if_true, if_false, ← dd_mul]; congr 2; funext q; simp [partB, h']
      · simp only [h, h', if_true, if_false, ← dd_mul]; congr 2; funext q; simp [partB, h]
      · simp only [h, h', if_false]; rw [← dd_zero x y p]; congr 2; funext q; simp [partB, h, h']
  · congr 1
    by_cases h : a = 0 <;> by_cases h' : b = 0
    · simp only [h, h', if_true]; congr 2
    · simp only [h, h', if_true, if_false]; rw [← dd_zero x y p]; congr 2; funext q; simp [partC, h']
    · simp only [h, if_false]; rw [← dd_zero x y p]; congr 2; funext q; simp [partC, h]
    · simp only [h, if_false]; rw [← dd_zero x y p]; congr 2; funext q; simp [partC, h]

/-- The first-order Ricci tensor, as a sum over the second changes. -/
def linSum (ε : ℝ) (D : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (k j : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ a, ∑ b, eta 4 a b * (wt ε a * wt ε k * D a k b j + wt ε a * wt ε j * D a j b k - wt ε a * wt ε b * D a b k j - wt ε k * wt ε j * D k j a b)

theorem lin_at (hU : ContDiffAt ℝ 2 U p) (hψ : ContDiffAt ℝ 2 ψ p) (hV : ∀ a, ContDiffAt ℝ 2 (V a) p) {ε : ℝ} (hε : ε ≠ 0) (k j : Fin 4) : linRicci (eta 4) (slowField U ψ V ε) k j (spotAt p ε) =
    linSum ε (jet ε (fun x y => coordPartial x (coordPartial y U) p) (fun x y => coordPartial x (coordPartial y fun q => 2 * ψ q - 2 * U q ^ 2) p) fun c x y => coordPartial x (coordPartial y (V c)) p) k j := by
  have c : ∀ x y a b, coordPartial x (coordPartial y fun q => slowField U ψ V ε q a b) (spotAt p ε) = wt ε x * wt ε y * coordPartial x (coordPartial y (entry U ψ V ε a b)) p := fun x y a b => by
    have := clock_dd (F := entry U ψ V ε a b) (ε := ε) (d := 0) (q := spotAt p ε) (by rw [clock_spot p hε]; exact entry_smooth hU hψ hV ε a b) x y
    rwa [clock_spot p hε] at this
  simp only [linRicci, linSum, eta_inv, c, entry_jet hU hψ hV]
end value

section algebra
variable {ε : ℝ} {uu cc : Fin 4 → Fin 4 → ℝ} {vv : Fin 4 → Fin 4 → Fin 4 → ℝ}

theorem lin_time (sv : ∀ c x y, vv c x y = vv c y x) : linSum ε (jet ε uu cc vv) 0 0 = -(uu 1 1 + uu 2 2 + uu 3 3) +
    ε ^ 2 * (-3 * uu 0 0 - 4 * (vv 1 0 1 + vv 2 0 2 + vv 3 0 3) - (cc 1 1 + cc 2 2 + cc 3 3) / 2) := by
  have a := sv 1 1 0; have b := sv 2 2 0; have c := sv 3 3 0
  simp [linSum, jet, Fin.sum_univ_four, eta, Matrix.diagonal_apply, wt, a, b, c]; ring

theorem lin_mixed (su : ∀ x y, uu x y = uu y x) (sv : ∀ c x y, vv c x y = vv c y x) (sc : ∀ x y, cc x y = cc y x) {j : Fin 4} (hj : j ≠ 0) :
    linSum ε (jet ε uu cc vv) 0 j = ε * (2 * (vv j 1 1 + vv j 2 2 + vv j 3 3) - 2 * (uu j 0 + (vv 1 j 1 + vv 2 j 2 + vv 3 j 3))) ∧
      linSum ε (jet ε uu cc vv) j 0 = ε * (2 * (vv j 1 1 + vv j 2 2 + vv j 3 3) - 2 * (uu j 0 + (vv 1 j 1 + vv 2 j 2 + vv 3 j 3))) := by
  fin_cases j
  · exact absurd rfl hj
  all_goals
    simp [linSum, jet, Fin.sum_univ_four, eta, Matrix.diagonal_apply, wt]
    constructor <;>
    · simp only [su 0 1, su 0 2, su 0 3, sc 0 1, sc 0 2, sc 0 3, sv _ 1 2, sv _ 1 3, sv _ 2 3]
      ring

theorem lin_space (su : ∀ x y, uu x y = uu y x) {k j : Fin 4} (hk : k ≠ 0) (hj : j ≠ 0) : linSum 0 (jet 0 uu cc vv) k j = -(if k = j then uu 1 1 + uu 2 2 + uu 3 3 else 0) := by
  have a := su 1 2; have b := su 1 3; have c := su 2 3
  fin_cases k <;> fin_cases j <;> simp_all [linSum, jet, Fin.sum_univ_four, eta, Matrix.diagonal_apply, wt] <;> ring
end algebra

/-! ## 4. The second order -/

/-- **The second-order Ricci tensor of a field that is the same in every direction and holds still**, in the entry of time. -/
theorem quad_iso {h : MetricField 4} {f : Coord 4 → ℝ} {p : Coord 4} (hh : ∀ q a b, h q a b = if a = b then f q else 0) (hf : ContDiffAt ℝ 2 f p) (h0 : coordPartial 0 f p = 0) (h1 : ∀ a, coordPartial 0 (coordPartial a f) p = 0) (h2 : ∀ a, coordPartial a (coordPartial 0 f) p = 0) :
    quadRicci (eta 4) h 0 0 p = -(coordPartial 1 f p ^ 2 + coordPartial 2 f p ^ 2 + coordPartial 3 f p ^ 2) / 2 + f p * (coordPartial 1 (coordPartial 1 f) p + coordPartial 2 (coordPartial 2 f) p + coordPartial 3 (coordPartial 3 f) p) / 2 := by
  have E1 : ∀ c : ℝ, (eta 4)⁻¹ * Matrix.of (fun a b : Fin 4 => if a = b then c else 0) * (eta 4)⁻¹ = Matrix.of fun a b : Fin 4 => if a = b then c else 0 := fun c => by
    have : Matrix.of (fun a b : Fin 4 => if a = b then c else 0) = c • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by ext a b; simp [Matrix.one_apply]
    rw [this, eta_inv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, eta_mul_eta]
  have hp : h p = Matrix.of fun a b : Fin 4 => if a = b then f p else 0 := by ext a b; exact hh p a b
  have e1 : ∀ i a b q, coordPartial i (fun q => h q a b) q = if a = b then coordPartial i f q else 0 := fun i a b q => by
    by_cases e : a = b
    · simp only [hh, if_pos e]
    · simp only [hh, if_neg e]; exact coordPartial_const _ _ _
  have e2 : ∀ x i a b, coordPartial x (coordPartial i fun q => h q a b) p = if a = b then coordPartial x (coordPartial i f) p else 0 := fun x i a b => by
    have : (coordPartial i fun q => h q a b) = fun q => if a = b then coordPartial i f q else 0 := funext fun q => e1 i a b q
    rw [this]
    by_cases e : a = b
    · simp only [if_pos e]
    · simp only [if_neg e]; exact coordPartial_const _ _ _
  have hM : ∀ a, Covariance.dM a h p = Matrix.of fun x y : Fin 4 => if x = y then coordPartial a f p else 0 := fun a => by ext x y; exact e1 a x y p
  have sm : Covariance.SmoothM 2 h p := fun a b => by
    by_cases e : a = b
    · simpa only [hh, if_pos e] using hf
    · simp only [hh, if_neg e]; exact contDiffAt_const
  have q : ∀ a k i j, quadSym (eta 4) h a k i j p = -((1 / 2 : ℝ) * (coordPartial a f p * lowered h k i j p + f p * coordPartial a (lowered h k i j) p)) := fun a k i j => by
    simp only [quadSym, hp, hM, E1, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have lc : ∀ k i j, linChristoffel (eta 4) h k i j p = (1 / 2 : ℝ) * ((if k = 0 then (-1 : ℝ) else 1) * lowered h k i j p) := fun k i j => by
    rw [linChristoffel, eta_inv]
    simp only [eta, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [quadRicci, q, lc, coordPartial_lowered sm, lowered, e1, e2]
  simp [Fin.sum_univ_four, h0, h1, h2]
  ring

/-! ## 5. The three equations -/

/-- The sum of the second changes in space. -/
def lapl (f : Coord 4 → ℝ) (p : Coord 4) : ℝ := coordPartial 1 (coordPartial 1 f) p + coordPartial 2 (coordPartial 2 f) p + coordPartial 3 (coordPartial 3 f) p

/-- **Newton's equation and the two that come next**, for the potential `U`, the drag `V` and the rate `ψ`. -/
structure NewtonNext (U ψ : Coord 4 → ℝ) (V : Fin 4 → Coord 4 → ℝ) (p : Coord 4) : Prop where
  pull : lapl U p = 0
  drag : ∀ j, j ≠ 0 → lapl (V j) p = coordPartial j (coordPartial 0 U) p + (coordPartial j (coordPartial 1 (V 1)) p + coordPartial j (coordPartial 2 (V 2)) p + coordPartial j (coordPartial 3 (V 3)) p)
  rate : lapl ψ p = -3 * coordPartial 0 (coordPartial 0 U) p - 4 * (coordPartial 0 (coordPartial 1 (V 1)) p + coordPartial 0 (coordPartial 2 (V 2)) p + coordPartial 0 (coordPartial 3 (V 3)) p)

/-- **Einstein's vacuum equations hold one order beyond Newton**, for a family of metrics: the Ricci tensor is smaller than `ε²` in the entries of space, than `ε³` in the mixed ones and than `ε⁴` in the entry of time. Newton's law alone is the first order `ε²` of the last. -/
structure VacuumNext (g : ℝ → MetricField 4) (p : ℝ → Coord 4) : Prop where
  space : ∀ k j, k ≠ 0 → j ≠ 0 → Tendsto (fun ε => ricci (g ε) k j (p ε) / ε ^ 2) (𝓝[≠] 0) (𝓝 0)
  mixed : ∀ j, j ≠ 0 → Tendsto (fun ε => ricci (g ε) 0 j (p ε) / ε ^ 3) (𝓝[≠] 0) (𝓝 0) ∧ Tendsto (fun ε => ricci (g ε) j 0 (p ε) / ε ^ 3) (𝓝[≠] 0) (𝓝 0)
  time : Tendsto (fun ε => ricci (g ε) 0 0 (p ε) / ε ^ 4) (𝓝[≠] 0) (𝓝 0)

section three
variable {U ψ : Coord 4 → ℝ} {V : Fin 4 → Coord 4 → ℝ} {p : Coord 4}

theorem wt_cont (i : Fin 4) : Continuous fun ε : ℝ => wt ε i := by unfold wt; split_ifs <;> fun_prop

theorem linSum_cont (uu cc : Fin 4 → Fin 4 → ℝ) (vv : Fin 4 → Fin 4 → Fin 4 → ℝ) (k j : Fin 4) : Continuous fun ε => linSum ε (jet ε uu cc vv) k j := by
  have := wt_cont
  unfold linSum jet; fun_prop

theorem limits (hU : ContDiffAt ℝ 2 U p) (hψ : ContDiffAt ℝ 2 ψ p) (hV : ∀ a, ContDiffAt ℝ 2 (V a) p) :
    (∀ k j, k ≠ 0 → j ≠ 0 → Tendsto (fun ε => ricci (slowMetric U ψ V ε) k j (spotAt p ε) / ε ^ 2) (𝓝[≠] 0) (𝓝 (-(if k = j then lapl U p else 0)))) ∧
    (∀ j, j ≠ 0 → Tendsto (fun ε => ricci (slowMetric U ψ V ε) 0 j (spotAt p ε) / ε ^ 3) (𝓝[≠] 0) (𝓝 (2 * lapl (V j) p - 2 * (coordPartial j (coordPartial 0 U) p + (coordPartial j (coordPartial 1 (V 1)) p + coordPartial j (coordPartial 2 (V 2)) p + coordPartial j (coordPartial 3 (V 3)) p)))) ∧
      Tendsto (fun ε => ricci (slowMetric U ψ V ε) j 0 (spotAt p ε) / ε ^ 3) (𝓝[≠] 0) (𝓝 (2 * lapl (V j) p - 2 * (coordPartial j (coordPartial 0 U) p + (coordPartial j (coordPartial 1 (V 1)) p + coordPartial j (coordPartial 2 (V 2)) p + coordPartial j (coordPartial 3 (V 3)) p))))) ∧
    (lapl U p = 0 → Tendsto (fun ε => ricci (slowMetric U ψ V ε) 0 0 (spotAt p ε) / ε ^ 4) (𝓝[≠] 0) (𝓝 (-3 * coordPartial 0 (coordPartial 0 U) p - 4 * (coordPartial 0 (coordPartial 1 (V 1)) p + coordPartial 0 (coordPartial 2 (V 2)) p + coordPartial 0 (coordPartial 3 (V 3)) p) - lapl ψ p))) := by
  have ne : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ≠ 0 := self_mem_nhdsWithin
  have T : ∀ {f : ℝ → ℝ}, Continuous f → Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := fun hf => hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have su : ∀ x y, coordPartial x (coordPartial y U) p = coordPartial y (coordPartial x U) p := fun x y => Covariance.coordPartial_comm hU x y
  have sv : ∀ c x y, coordPartial x (coordPartial y (V c)) p = coordPartial y (coordPartial x (V c)) p := fun c x y => Covariance.coordPartial_comm (hV c) x y
  have sm : ContDiffAt ℝ 2 (fun q => 2 * ψ q - 2 * U q ^ 2) p := by fun_prop
  have sc : ∀ x y, coordPartial x (coordPartial y fun q => 2 * ψ q - 2 * U q ^ 2) p = coordPartial y (coordPartial x fun q => 2 * ψ q - 2 * U q ^ 2) p := fun x y => Covariance.coordPartial_comm sm x y
  have mix : ∀ {k j : Fin 4} {X : ℝ}, (∀ ε : ℝ, ε ≠ 0 → linRicci (eta 4) (slowField U ψ V ε) k j (spotAt p ε) = ε * X) → Tendsto (fun ε => ricci (slowMetric U ψ V ε) k j (spotAt p ε) / ε ^ 3) (𝓝[≠] 0) (𝓝 X) := fun {k j X} hX => by
    have t := (tendsto_const_nhds (x := X)).add ((T continuous_id).mul (slow_second hU hψ hV k j))
    rw [id, zero_mul, add_zero] at t
    refine t.congr' (ne.mono fun ε hε => ?_)
    rw [hX ε hε]; simp only [id]; field_simp; ring
  refine ⟨fun k j hk hj => ?_, fun j hj => ⟨mix fun ε hε => ?_, mix fun ε hε => ?_⟩, fun h0 => ?_⟩
  · have t := (T (linSum_cont (fun x y => coordPartial x (coordPartial y U) p) (fun x y => coordPartial x (coordPartial y fun q => 2 * ψ q - 2 * U q ^ 2) p) (fun c x y => coordPartial x (coordPartial y (V c)) p) k j)).add
      ((T (continuous_pow 2)).mul (slow_second hU hψ hV k j))
    rw [lin_space su hk hj] at t
    refine (t.congr' (ne.mono fun ε hε => ?_)).trans (le_of_eq (by simp [lapl]))
    rw [lin_at hU hψ hV hε]; field_simp; ring
  · rw [lin_at hU hψ hV hε, (lin_mixed su sv sc hj).1]; rfl
  · rw [lin_at hU hψ hV hε, (lin_mixed su sv sc hj).2]; rfl
  · -- the entry of time
    have cl : clock 0 (p 0) p = p := clock_still p
    have fU : ContDiffAt ℝ 2 (fun q => U (clock 0 (p 0) q)) p := by
      have h := hU; rw [← cl] at h; exact h.comp _ (clock_smooth 0 (p 0)).contDiffAt
    have g1 : ∀ i, coordPartial i (fun q => 2 * U (clock 0 (p 0) q)) p = 2 * (wt 0 i * coordPartial i U p) := fun i => by
      have h := clock_d (F := U) (ε := 0) (d := p 0) (q := p) (by rw [cl]; exact hU.differentiableAt (by norm_num)) i
      rw [cl] at h; rw [coordPartial_const_mul, h]
    have g2 : ∀ i j, coordPartial i (coordPartial j fun q => 2 * U (clock 0 (p 0) q)) p = 2 * (wt 0 i * wt 0 j * coordPartial i (coordPartial j U) p) := fun i j => by
      have h := clock_dd (F := U) (ε := 0) (d := p 0) (q := p) (by rw [cl]; exact hU) i j
      rw [cl] at h; rw [dd_mul, h]
    have w0 : wt 0 0 = 0 := by simp [wt]
    have w1 : wt 0 1 = 1 := by simp [wt]
    have w2 : wt 0 2 = 1 := by simp [wt]
    have w3 : wt 0 3 = 1 := by simp [wt]
    have Q := quad_iso (h := heldStill U (p 0)) (f := fun q => 2 * U (clock 0 (p 0) q)) (p := p) (fun q a b => rfl) (fU.const_smul (2 : ℝ)) (by rw [g1, w0]; ring) (fun a => by rw [g2, w0]; ring) (fun a => by rw [g2, w0]; ring)
    simp only [g1, g2, w1, w2, w3, cl] at Q
    have S := slow_second hU hψ hV 0 0
    rw [Q] at S
    have t := S.add (tendsto_const_nhds (x := -3 * coordPartial 0 (coordPartial 0 U) p - 4 * (coordPartial 0 (coordPartial 1 (V 1)) p + coordPartial 0 (coordPartial 2 (V 2)) p + coordPartial 0 (coordPartial 3 (V 3)) p) -
      (coordPartial 1 (coordPartial 1 fun q => 2 * ψ q - 2 * U q ^ 2) p + coordPartial 2 (coordPartial 2 fun q => 2 * ψ q - 2 * U q ^ 2) p + coordPartial 3 (coordPartial 3 fun q => 2 * ψ q - 2 * U q ^ 2) p) / 2))
    refine (t.congr' (ne.mono fun ε hε => ?_)).trans (le_of_eq ?_)
    · rw [lin_at hU hψ hV hε, lin_time sv]
      have h0' := h0; unfold lapl at h0'
      rw [h0']; field_simp; ring
    · congr 1
      simp only [dd_rest hU hψ]
      unfold lapl at h0 ⊢
      linear_combination (4 * U p) * h0

/-- **Einstein's equations, one order beyond Newton, are three equations of Newton's kind.** The metric of slow bodies solves the vacuum equations to this order if and only if `U`, `V` and `ψ` solve `NewtonNext`. They are linear: the fields of several bodies add. -/
theorem beyond_newton (hU : ContDiffAt ℝ 2 U p) (hψ : ContDiffAt ℝ 2 ψ p) (hV : ∀ a, ContDiffAt ℝ 2 (V a) p) : VacuumNext (slowMetric U ψ V) (spotAt p) ↔ NewtonNext U ψ V p := by
  obtain ⟨l1, l2, l3⟩ := limits hU hψ hV
  constructor
  · intro h
    have h0 : lapl U p = 0 := by
      have := tendsto_nhds_unique (l1 1 1 one_ne_zero one_ne_zero) (h.space 1 1 one_ne_zero one_ne_zero)
      rw [if_pos rfl] at this; linarith
    refine ⟨h0, fun j hj => ?_, ?_⟩
    · have := tendsto_nhds_unique (l2 j hj).1 (h.mixed j hj).1; linarith
    · have := tendsto_nhds_unique (l3 h0) h.time; linarith
  · intro h
    refine ⟨fun k j hk hj => (l1 k j hk hj).trans (le_of_eq (by rw [h.pull]; simp)), fun j hj => ⟨(l2 j hj).1.trans (le_of_eq (by rw [h.drag j hj]; simp)), (l2 j hj).2.trans (le_of_eq (by rw [h.drag j hj]; simp))⟩, (l3 h.pull).trans (le_of_eq (by rw [h.rate]; simp))⟩
end three

end RH.PairWaves

end

#print axioms RH.PairWaves.clock_dd
#print axioms RH.PairWaves.slow_second
#print axioms RH.PairWaves.lin_at
#print axioms RH.PairWaves.lin_time
#print axioms RH.PairWaves.lin_mixed
#print axioms RH.PairWaves.lin_space
#print axioms RH.PairWaves.quad_iso
#print axioms RH.PairWaves.limits
#print axioms RH.PairWaves.beyond_newton
