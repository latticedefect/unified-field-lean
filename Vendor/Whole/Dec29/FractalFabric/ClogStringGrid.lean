import Vendor.Whole.Dec29.FractalFabric.ClogString
import Vendor.Whole.Dec25.ToricCode.SheetHole

/-!
# The tree's flux levels, and the price of the string in a box with one unit of flux

`ClogString.lean` on `(ℤ/L)⁴`, joined to the tree's names.

* **`grid_string`**: the tree's box with odd electric flux along a side weighs at most `tanh (β L²)` to the power `L²` times the box without (`RH.OneBox.fluxZ`, `noFluxZ`), at every coupling `β ≥ 0` and every `L`.
* `twisted_even_odd`: with one unit of flux through the planes `0, 1`, the string along the long sheet has the weight `twistedZ (one unit) − twistedZ (two crossed units)`: what sets it apart from the block without the string is the clog of `ClogCost.lean` and nothing else.
* **`string_price`**: so in that box the string's share is below `1` by at least `m e^{−π² β}` and by at most `C e^{−(2 − ε)β}`: its cost closes exponentially at weak coupling, at a rate between `2` and `π²`, the price of the clog.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClogString

open Real Finset MeasureTheory StatementsV3 YMCentre.Twist YMCentre.Twist.ElectricRP YMCentre.Toy2D YMIRBasin.ConcreteHaar RH.SharedLink RH.TwinObjects RH.CubeGlue RH.ToricCode RH.OneBox

/-- The faces of the long plane and the rest, together. -/
lemma total {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (b : Site N → Fin 4 → Fin 4 → ZMod 2) (σ : Place N → ZMod 2) (U : Conf N) :
    rest b U + ∑ p, sg (σ p) * pile b U p = ∑ x : Site N, ∑ q ∈ univ.filter (fun q : Fin 4 × Fin 4 => q.1 < q.2), sg (b x q.1 q.2 + if q = (2, 3) then σ (under x) else 0) * c0 (turn U x q.1 q.2) := by
  have h1 : ∑ p, sg (σ p) * pile b U p = ∑ x : Site N, sg (b x 2 3 + σ (under x)) * c0 (turn U x 2 3) := by
    rw [← sum_fiberwise univ (fun x : Site N => under x)]
    refine sum_congr rfl fun p _ => ?_
    unfold pile
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [(mem_filter.1 hx).2, sg_add]; ring
  rw [h1]
  unfold rest
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hs : univ.filter (fun q : Fin 4 × Fin 4 => q.1 < q.2) = insert (2, 3) (univ.filter fun q : Fin 4 × Fin 4 => q.1 < q.2 ∧ q ≠ (2, 3)) := by decide
  rw [hs, sum_insert (by decide), add_comm]
  congr 1
  exact sum_congr rfl fun q hq => by rw [if_neg (mem_filter.1 hq).2.2, add_zero]

variable {L : ℕ} [NeZero L]

/-- The long plane. -/
def far23 : Pair := ⟨(2, 3), by decide⟩

/-- The tree's partition function of a word that lives on the long plane. -/
theorem word_eq (β : ℝ) (σ : ZMod L × ZMod L → ZMod 2) :
    wordZ (fun p : Face L => if p.2 = far23 then σ (p.1 2, p.1 3) else 0) β = exp (-β) ^ Fintype.card (Face L) * Zs (N := fun _ => L) β (fun _ _ _ => 0) σ := by
  unfold wordZ
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  show ∏ p : Face L, plaqWeight β (cs (if p.2 = far23 then σ (p.1 2, p.1 3) else 0) * hol U p) = exp (β * _)
  rw [total (N := fun _ => L)]
  unfold plaqWeight
  rw [← exp_sum, ← mul_sum]
  congr 2
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_subtype (univ.filter fun q : Fin 4 × Fin 4 => q.1 < q.2) (p := fun q => q.1 < q.2) (by simp) fun q => sg ((0 : ZMod 2) + if q = (2, 3) then σ (under (N := fun _ => L) x) else 0) * c0 (turn (N := fun _ => L) U x q.1 q.2)]
  refine sum_congr rfl fun q _ => ?_
  rw [halfReTr_eq, c0_cs, zero_add]
  have : (q = far23) ↔ (q.1 = (2, 3)) := Subtype.ext_iff
  simp only [this]; rfl

/-- **On the tree's lattice**: the box with odd electric flux through the long plane against the box with none. -/
theorem grid_string {β : ℝ} (hβ : 0 ≤ β) :
    fluxZ 2 negOne_central negOne_sq β L L L L ≤ tanh (β * (L * L)) ^ (L * L) * noFluxZ 2 negOne_central negOne_sq β L L L L := by
  obtain ⟨h1, h2⟩ := seam_levels (L := L) far23 0 0 β
  have e0 : wilsonPartitionFunction 2 L β = exp (-β) ^ Fintype.card (Face L) * even (N := fun _ => L) β (fun _ _ _ => 0) := by
    unfold even
    rw [← word_eq, ← wordZ_zero]
    congr 1; funext p; simp
  have e1 : wordZ (planeSeam far23 (0 : ZMod L) 0) β = exp (-β) ^ Fintype.card (Face L) * odd (N := fun _ => L) β (fun _ _ _ => 0) := by
    unfold odd
    rw [← word_eq]
    congr 1; funext p
    unfold planeSeam at'
    by_cases h : p.2 = far23
    · simp only [h, true_and, if_true, Pi.single_apply, Prod.ext_iff]; rfl
    · simp [h]
  rw [h1, h2, e0, e1]
  have hp : 0 < exp (-β) ^ Fintype.card (Face L) := pow_pos (exp_pos _) _
  have h := (le_abs_self _).trans (string_area (N := fun _ => L) hβ fun _ _ _ => 0)
  have h' := mul_le_mul_of_nonneg_left h hp.le
  have k : tanh (β * (L * L)) ^ (L * L) * ((exp (-β) ^ Fintype.card (Face L) * even (N := fun _ => L) β (fun _ _ _ => 0) + exp (-β) ^ Fintype.card (Face L) * odd (N := fun _ => L) β (fun _ _ _ => 0)) / 2) =
      exp (-β) ^ Fintype.card (Face L) * (tanh (β * (L * L)) ^ (L * L) * (even (N := fun _ => L) β (fun _ _ _ => 0) + odd (N := fun _ => L) β (fun _ _ _ => 0))) / 2 := by ring
  rw [k]
  linarith

/-! ## One unit of flux through the short sheet -/

/-- One unit through the planes `0, 1`. -/
def oneUnit : Tw := fun p => if p = 0 then 1 else 0

/-- The signs of one unit through the planes `0, 1`. -/
def mag (L : ℕ) (x : Site fun _ => L) (μ ν : Fin 4) : ZMod 2 := twBit oneUnit (L := L) x μ ν

lemma twisted_eq (β : ℝ) (n : Tw) (σ : ZMod L × ZMod L → ZMod 2) (h : ∀ (x : LatticeSite L) (μ ν : Fin 4), μ < ν → twBit n x μ ν = mag L x μ ν + if (μ, ν) = (2, 3) then σ (x 2, x 3) else 0) :
    twistedZ L β n = exp (-(6 * (L : ℝ) ^ 4 * β)) * Zs (N := fun _ => L) β (mag L) σ := by
  unfold twistedZ Zs
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  show exp (-(β * twistedAction n U)) = exp (-(6 * (L : ℝ) ^ 4 * β)) * exp (β * _)
  rw [total (N := fun _ => L), ← exp_add]
  congr 1
  have e : twistedAction n U = 6 * (L : ℝ) ^ 4 - ∑ x : LatticeSite L, ∑ q ∈ univ.filter (fun q : Fin 4 × Fin 4 => q.1 < q.2), sg (mag L x q.1 q.2 + if q = (2, 3) then σ (under (N := fun _ => L) x) else 0) * c0 (turn (N := fun _ => L) U x q.1 q.2) := by
    have hx : ∀ x : LatticeSite L, ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν => μ < ν), (1 - (-1 : ℝ) ^ (twBit n x μ ν).val * (rtr (plaquetteHolonomy U x μ ν) / 2)) =
        6 - ∑ q ∈ univ.filter (fun q : Fin 4 × Fin 4 => q.1 < q.2), sg (mag L x q.1 q.2 + if q = (2, 3) then σ (under (N := fun _ => L) x) else 0) * c0 (turn (N := fun _ => L) U x q.1 q.2) := fun x => by
      have a : ∑ q ∈ univ.filter (fun q : Fin 4 × Fin 4 => q.1 < q.2), (1 : ℝ) = 6 := by
        rw [sum_const, show (univ.filter fun q : Fin 4 × Fin 4 => q.1 < q.2).card = 6 by decide]; norm_num
      rw [← a, ← sum_sub_distrib, sum_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun μ _ => ?_
      rw [sum_filter]
      refine sum_congr rfl fun ν _ => ?_
      by_cases hμν : μ < ν
      · simp only [hμν, if_true]
        rw [h x μ ν hμν, RH.GlugRest.rtr_c0]; rfl
      · simp [hμν]
    refine (sum_congr rfl fun x _ => hx x).trans ?_
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [e]; ring

/-- **With one unit of flux in the box** no clog is one unit, and one clog is two crossed units. -/
theorem twisted_even_odd (β : ℝ) : twistedZ L β oneUnit = exp (-(6 * (L : ℝ) ^ 4 * β)) * even (N := fun _ => L) β (mag L) ∧
    twistedZ L β RH.Clog.crossed = exp (-(6 * (L : ℝ) ^ 4 * β)) * odd (N := fun _ => L) β (mag L) := by
  constructor
  · exact twisted_eq β oneUnit 0 fun x μ ν _ => by simp [mag]
  · refine twisted_eq β RH.Clog.crossed (at' (N := fun _ => L) 0) fun x μ ν h => ?_
    have c : ∀ μ ν : Fin 4, μ < ν → RH.Clog.crossed (plane μ ν) = oneUnit (plane μ ν) + if (μ, ν) = (2, 3) then 1 else 0 := by decide
    unfold mag twBit
    rw [c μ ν h]
    by_cases h2 : (μ, ν) = (2, 3)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      have p : oneUnit (plane 2 3) = 0 := by decide
      simp only [if_true, p, zero_add, ite_self]
      unfold at'
      simp only [Pi.single_apply, Prod.ext_iff]; rfl
    · simp [h2]

lemma share_real {c E O e o : ℝ} (hc : 0 < c) (hE : 0 < E) (hO : 0 < O) (h1 : E = c * e) (h2 : O = c * o) : 1 - (e - o) / (e + o) = 2 * O / (E + O) := by
  have hs : 0 < c * (e + o) := by rw [mul_add, ← h1, ← h2]; positivity
  have hs' : 0 < e + o := (pos_iff_pos_of_mul_pos hs).1 hc
  rw [h1, h2]
  field_simp; ring

lemma price_real {E O a p s : ℝ} (hE : 0 < E) (hO : 0 < O) (hE1 : E ≤ 1) (hO1 : O ≤ 1) (hp : 0 ≤ p) (h2 : p ≤ O) (ha : 0 < a) (hs : 0 ≤ s) (k : O ≤ a⁻¹ * s * E) :
    p ≤ 2 * O / (E + O) ∧ 2 * O / (E + O) ≤ 2 * a⁻¹ * s := by
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have hq : 0 ≤ a⁻¹ * s * O := by positivity
    nlinarith

variable (L) in
/-- **The price of the string in that box**: its share is below `1` by the clogs, at least `m e^{−π² β}` and at most `C e^{−(2 − ε)β}`. -/
theorem string_price {ε : ℝ} (hε : 0 < ε) : ∃ m C : ℝ, 0 < m ∧ 0 < C ∧ ∀ β : ℝ, 0 ≤ β →
    m * exp (-(π ^ 2 * β)) ≤ 1 - (even (N := fun _ => L) β (mag L) - odd (N := fun _ => L) β (mag L)) / (even (N := fun _ => L) β (mag L) + odd (N := fun _ => L) β (mag L)) ∧
      1 - (even (N := fun _ => L) β (mag L) - odd (N := fun _ => L) β (mag L)) / (even (N := fun _ => L) β (mag L) + odd (N := fun _ => L) β (mag L)) ≤ C * exp (-((2 - ε) * β)) := by
  obtain ⟨h1, m, hm, h2⟩ := RH.Clog.clog_weight L
  obtain ⟨a, ha, h3⟩ := le_twistedZ_soft L (n := oneUnit) (by decide) hε
  refine ⟨m, 2 * a⁻¹, hm, by positivity, fun β hβ => ?_⟩
  obtain ⟨e1, e2⟩ := twisted_even_odd (L := L) β
  rw [share_real (exp_pos _) (twistedZ_pos L β oneUnit) (twistedZ_pos L β RH.Clog.crossed) e1 e2]
  refine price_real (twistedZ_pos L β oneUnit) (twistedZ_pos L β RH.Clog.crossed) (twistedZ_le_one L hβ oneUnit) (twistedZ_le_one L hβ RH.Clog.crossed) (by positivity) (h2 β hβ) ha (exp_pos _).le ?_
  calc twistedZ L β RH.Clog.crossed ≤ exp (-(2 * β)) := h1 β hβ
    _ = a⁻¹ * exp (-((2 - ε) * β)) * (a * exp (-(ε * β))) := by rw [show -(2 * β) = -((2 - ε) * β) + -(ε * β) by ring, exp_add]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (h3 β hβ) (by positivity)

end RH.ClogString

end

#print axioms RH.ClogString.grid_string
#print axioms RH.ClogString.twisted_even_odd
#print axioms RH.ClogString.string_price
