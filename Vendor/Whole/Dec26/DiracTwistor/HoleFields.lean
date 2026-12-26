import Vendor.Whole.Dec26.DiracTwistor.KerrSpinor
import Vendor.Whole.Dec26.DiracTwistor.Maxwell
import Vendor.Whole.Dec25.HoleComplexTime.PenroseMean

/-!
# The photon and the graviton of a spinning hole

Tom, 2026-12-26: "keep going roger penrose".

`KerrSpinor.lean` took `1/Φ`, `Φ` Kerr's quadric. The power `1/Φ^{s+1}` is a massless field of spin `s` (`holeField`), and it solves the field equations of its spin (`holeField_weyl`; at spin one these
are Maxwell's, `maxwell_iff` in `Maxwell.lean`).

* **`hole_only_middle`**: at every spin, contracted with the hole's own two light directions, every component is zero but the middle one, with as many of the one as of the other.
* **`hole_strength`**: that one is `2πi (−1/(√2 ρ))^{s+1}`, `ρ = r − i a cos θ` the complex distance: `1/ρ`, `1/ρ²`, `1/ρ³` for the potential, the photon and the graviton.
* **`hole_photon`**: the photon is `F = πi (x, y, z − ia)/ρ³`: Coulomb's law, seen from the complex place `(0, 0, ia)`. A charge that sits still at a complex place has a magnetic field.
* **`hole_graviton_is_weyl`**: the graviton is, up to the factor `πi/√2`, the Weyl curvature `Ψ₂ = −M/ρ³` of the tree's curved Kerr metric (`RH.HoleComplexTime.weyl`), whose square gives the Kretschmann
  scalar (`RH.ColeyProblems.kerr_kretschmann_weyl`).

**What it teaches.** One function on twistor space gives the hole at every spin, one power for each, and spin adds no new term: it only moves the source to a complex place. The field of flat space at spin
two is already the curvature of the curved hole.

**Triviality check.** `hole_only_middle` is Cauchy's theorem on each side of the circle; that the contour field has the hole's two directions as its only directions is not put in.
`hole_graviton_is_weyl` compares the contour integral with the tree's `Ψ₂`, a formula there; that this formula is the curvature is `kerr_kretschmann_weyl`, for its square. The results are known (Penrose;
Newman; Lynden-Bell), new in the tree.

What is not here: that the flat field of spin two solves the linearised Einstein equations of `RH.GravityLaw.Linearised`; the charged hole; half-integer spins, for which `Φ^{s+1}` has a square root.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Complex Filter Topology MeasureTheory Set Metric RH.PenroseTwistor Polynomial

/-- The contour field of the twistor function `1/Φᵐ`: `∮ Yᵏ/Φ(twistor p Y)ᵐ dY`. For `k = 0, …, n` a massless field of spin `n/2`; `m = n/2 + 1` is the power that makes it one
field for all observers. -/
def holeField (a : ℝ) (c : ℂ) (R : ℝ) (m k : ℕ) (p : Pt) : ℂ :=
  field (fun T => (kerrFun a T)⁻¹ ^ m) (fun θ => circleMap c R θ ^ k * deriv (circleMap c R) θ) (circleMap c R) 0 (2 * Real.pi) p

theorem holeField_eq (a : ℝ) (c : ℂ) (R : ℝ) (m k : ℕ) : holeField a c R m k =
    field (fun T => (kerrFun a T)⁻¹ ^ m) (fun θ => circleMap c R θ ^ k * deriv (circleMap c R) θ) (circleMap c R) 0 (2 * Real.pi) := rfl

theorem holeField_eq_circleIntegral (a : ℝ) (c : ℂ) (R : ℝ) (m k : ℕ) (p : Pt) :
    holeField a c R m k p = ∮ Y in C(c, R), Y ^ k * (kerrFun a (twistor p Y))⁻¹ ^ m := by
  unfold holeField field circleIntegral
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [smul_eq_mul]; ring

/-- **They solve the massless field equations**, for every power `m` and every neighbouring pair `k`, `k + 1`. -/
theorem holeField_weyl {a : ℝ} {c : ℂ} {R : ℝ} {p : Pt} (h : ∀ Y ∈ sphere c |R|, kerrFun a (twistor p Y) ≠ 0) (m k : ℕ) :
    Weyl (holeField a c R m k) (holeField a c R m (k + 1)) p := by
  have hg : Continuous fun θ => circleMap c R θ ^ k * deriv (circleMap c R) θ := by
    simp only [deriv_circleMap]
    fun_prop
  have e : holeField a c R m (k + 1) = field (fun T => (kerrFun a T)⁻¹ ^ m)
      (fun θ => circleMap c R θ * (circleMap c R θ ^ k * deriv (circleMap c R) θ)) (circleMap c R) 0 (2 * Real.pi) := by
    rw [holeField_eq]
    congr 1
    funext θ
    ring
  have hf : ∀ θ ∈ uIcc 0 (2 * Real.pi), ContDiffAt ℂ 1 (fun T => (kerrFun a T)⁻¹ ^ m) (twistor p (circleMap c R θ)) := fun θ _ =>
    (contDiffAt_inv_kerrFun (h _ (circleMap_mem_sphere' c R θ)) 1).pow m
  have key := weyl_field hg (continuous_circleMap c R) hf
  rw [e, holeField_eq]
  exact key

/-- The field of spin `n/2`, contracted with `n` spinors: the polynomial `P` of degree `≤ n` is the product of the factors `Y − Yᵢ`, one for each spinor `(1, Yᵢ)`. -/
def con (a : ℝ) (c : ℂ) (R : ℝ) (m n : ℕ) (P : ℂ[X]) (p : Pt) : ℂ := ∑ k ∈ Finset.range (n + 1), P.coeff k * holeField a c R m k p

theorem con_eq {a : ℝ} {c : ℂ} {R : ℝ} {p : Pt} (hR : 0 ≤ R) (h : ∀ Y ∈ sphere c R, kerrFun a (twistor p Y) ≠ 0) (m n : ℕ) {P : ℂ[X]} (hP : P.natDegree ≤ n) :
    con a c R m n P p = ∮ Y in C(c, R), P.eval Y * (kerrFun a (twistor p Y))⁻¹ ^ m := by
  have hc : ContinuousOn (fun Y => (kerrFun a (twistor p Y))⁻¹ ^ m) (sphere c R) := by
    refine ContinuousOn.pow (ContinuousOn.inv₀ ?_ h) m
    unfold kerrFun twistor
    fun_prop
  have hi : ∀ k ∈ Finset.range (n + 1), CircleIntegrable (fun Y => P.coeff k * (Y ^ k * (kerrFun a (twistor p Y))⁻¹ ^ m)) c R := fun k _ =>
    ContinuousOn.circleIntegrable hR (continuousOn_const.mul ((continuousOn_id.pow k).mul hc))
  unfold con
  simp only [holeField_eq_circleIntegral, ← circleIntegral.integral_const_mul]
  rw [← circleIntegral.integral_fun_sum hi]
  refine circleIntegral.integral_congr hR fun Y _ => ?_
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

section Real

variable {a t x y z r θ : ℝ} {Y₁ Y₂ c : ℂ} {R : ℝ}

/-- The product of `i` factors of the outgoing light and `j` of the ingoing. -/
def dirs (Y₁ Y₂ : ℂ) (i j : ℕ) : ℂ[X] := (X - C Y₁) ^ i * (X - C Y₂) ^ j

theorem dirs_deg (Y₁ Y₂ : ℂ) (i j : ℕ) : (dirs Y₁ Y₂ i j).natDegree ≤ i + j := by
  unfold dirs
  refine natDegree_mul_le.trans (add_le_add ?_ ?_) <;> refine natDegree_pow_le.trans ?_ <;> simp

/-- Contracted with the hole's own light, the field is an integral of powers of `Y − Y₁` and `Y − Y₂` alone. -/
theorem con_dirs (hxy : x ^ 2 + y ^ 2 = (r ^ 2 + a ^ 2) * Real.sin θ ^ 2) (hz : z = r * Real.cos θ)
    (h0 : (x : ℂ) - I * y ≠ 0) (h1 : (x - I * y) * Y₁ + (z - I * a) = r - I * (a * Real.cos θ : ℝ))
    (h2 : (x - I * y) * Y₂ + (z - I * a) = -(r - I * (a * Real.cos θ : ℝ))) (hin : Y₁ ∈ ball c R) (hout : Y₂ ∉ closedBall c R) (m i j : ℕ) :
    con a c R m (i + j) (dirs Y₁ Y₂ i j) (nullPt t x y z) =
      (-(√2 : ℝ) / (x - I * y)) ^ m * ∮ Y in C(c, R), (Y - Y₁) ^ i * (Y - Y₂) ^ j * ((Y - Y₁)⁻¹ ^ m * (Y - Y₂)⁻¹ ^ m) := by
  have hR : 0 ≤ R := (dist_nonneg.trans_lt (mem_ball.1 hin)).le
  rw [con_eq hR (kerrFun_ne_zero hxy hz h0 h1 h2 hin hout) m (i + j) (dirs_deg Y₁ Y₂ i j), ← circleIntegral.integral_const_mul]
  refine circleIntegral.integral_congr hR fun Y _ => ?_
  simp only [kerrFun_eq_quadric, quadric_factor hxy hz h0 h1 h2, dirs, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  generalize Y - Y₁ = A
  generalize Y - Y₂ = B
  generalize (x : ℂ) - I * y = w
  have e : (-(w * (A * B)) / (√2 : ℝ))⁻¹ = (-(√2 : ℝ) / w : ℂ) * (A⁻¹ * B⁻¹) := by rw [inv_div]; ring
  rw [e, mul_pow, mul_pow]
  ring

/-- **Along the hole's own light only the middle component is there.** For the field of spin `s = m − 1`, contracted with `i` spinors along the outgoing light and `j` along the
ingoing, `i + j = 2s`: zero unless `i = j`. -/
theorem hole_only_middle (hxy : x ^ 2 + y ^ 2 = (r ^ 2 + a ^ 2) * Real.sin θ ^ 2) (hz : z = r * Real.cos θ)
    (h0 : (x : ℂ) - I * y ≠ 0) (h1 : (x - I * y) * Y₁ + (z - I * a) = r - I * (a * Real.cos θ : ℝ))
    (h2 : (x - I * y) * Y₂ + (z - I * a) = -(r - I * (a * Real.cos θ : ℝ))) (hin : Y₁ ∈ ball c R) (hout : Y₂ ∉ closedBall c R)
    {s i j : ℕ} (hs : i + j = 2 * s) (hij : i ≠ j) : con a c R (s + 1) (i + j) (dirs Y₁ Y₂ i j) (nullPt t x y z) = 0 := by
  have hR : 0 ≤ R := (dist_nonneg.trans_lt (mem_ball.1 hin)).le
  have n1 : ∀ Y ∈ sphere c R, Y - Y₁ ≠ 0 := fun Y hY => sub_ne_zero.2 fun h => by
    rw [mem_sphere, h] at hY; rw [mem_ball, hY] at hin; exact lt_irrefl _ hin
  have n2 : ∀ Y ∈ closedBall c R, Y - Y₂ ≠ 0 := fun Y hY => sub_ne_zero.2 fun h => hout (h ▸ hY)
  rw [con_dirs hxy hz h0 h1 h2 hin hout]
  refine mul_eq_zero_of_right _ ?_
  rcases lt_or_gt_of_ne hij with h | h
  · obtain ⟨l, rfl⟩ : ∃ l, j = s + 1 + l := ⟨j - (s + 1), by omega⟩
    have e : (∮ Y in C(c, R), (Y - Y₁) ^ i * (Y - Y₂) ^ (s + 1 + l) * ((Y - Y₁)⁻¹ ^ (s + 1) * (Y - Y₂)⁻¹ ^ (s + 1))) =
        ∮ Y in C(c, R), ∑ q ∈ Finset.range (l + 1), ((Y₁ - Y₂) ^ (l - q) * (l.choose q : ℂ)) * (Y - Y₁) ^ ((i + q : ℤ) - (s + 1 : ℤ)) := by
      refine circleIntegral.integral_congr hR fun Y hY => ?_
      have a1 := n1 Y hY
      have a2 := n2 Y (sphere_subset_closedBall hY)
      have b : (Y - Y₂) ^ l = ∑ q ∈ Finset.range (l + 1), (Y - Y₁) ^ q * (Y₁ - Y₂) ^ (l - q) * (l.choose q : ℂ) := by
        rw [← add_pow]; congr 1; ring
      have b2 : (Y - Y₂) ^ (s + 1 + l) * (Y - Y₂)⁻¹ ^ (s + 1) = (Y - Y₂) ^ l := by
        rw [pow_add, inv_pow]; field_simp
      calc (Y - Y₁) ^ i * (Y - Y₂) ^ (s + 1 + l) * ((Y - Y₁)⁻¹ ^ (s + 1) * (Y - Y₂)⁻¹ ^ (s + 1))
          = (Y - Y₁) ^ i * (Y - Y₁)⁻¹ ^ (s + 1) * ((Y - Y₂) ^ (s + 1 + l) * (Y - Y₂)⁻¹ ^ (s + 1)) := by ring
        _ = _ := by
          rw [b2, b, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [zpow_sub₀ a1, zpow_add₀ a1, zpow_natCast, zpow_natCast, show ((s : ℤ) + 1) = ((s + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, inv_pow]
          ring
    rw [e, circleIntegral.integral_fun_sum]
    · refine Finset.sum_eq_zero fun q hq => ?_
      rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub_zpow_of_ne _, mul_zero]
      have := Finset.mem_range.1 hq
      omega
    · intro q _
      refine ContinuousOn.circleIntegrable hR (continuousOn_const.mul ?_)
      exact ContinuousOn.zpow₀ (by fun_prop) _ fun Y hY => Or.inl (n1 Y hY)
  · obtain ⟨l, rfl⟩ : ∃ l, i = s + 1 + l := ⟨i - (s + 1), by omega⟩
    have e : (∮ Y in C(c, R), (Y - Y₁) ^ (s + 1 + l) * (Y - Y₂) ^ j * ((Y - Y₁)⁻¹ ^ (s + 1) * (Y - Y₂)⁻¹ ^ (s + 1))) =
        ∮ Y in C(c, R), (Y - Y₁) ^ l * (Y - Y₂) ^ j * (Y - Y₂)⁻¹ ^ (s + 1) := by
      refine circleIntegral.integral_congr hR fun Y hY => ?_
      have a1 := n1 Y hY
      have b2 : (Y - Y₁) ^ (s + 1 + l) * (Y - Y₁)⁻¹ ^ (s + 1) = (Y - Y₁) ^ l := by
        rw [pow_add, inv_pow]; field_simp
      rw [← b2]; ring
    rw [e]
    have hd : ∀ Y ∈ closedBall c R, DifferentiableAt ℂ (fun Y => (Y - Y₁) ^ l * (Y - Y₂) ^ j * (Y - Y₂)⁻¹ ^ (s + 1)) Y := fun Y hY =>
      have hb : DifferentiableAt ℂ (fun Y : ℂ => Y - Y₂) Y := by fun_prop
      DifferentiableAt.mul (by fun_prop) ((hb.fun_inv (n2 Y hY)).fun_pow _)
    exact circleIntegral_eq_zero_of_differentiable_on_off_countable hR countable_empty (fun Y hY => (hd Y hY).continuousAt.continuousWithinAt)
      fun Y hY => hd Y (ball_subset_closedBall hY.1)

/-- **The strength of the hole's field of every spin**: the middle component of the field of spin `s`, with the two directions normalised, is `2πi (−1/(√2 (r − i a cos θ)))^{s+1}`. One
over the complex distance for the potential, its square for the photon, its cube for the graviton. -/
theorem hole_strength (hxy : x ^ 2 + y ^ 2 = (r ^ 2 + a ^ 2) * Real.sin θ ^ 2) (hz : z = r * Real.cos θ)
    (h0 : (x : ℂ) - I * y ≠ 0) (h1 : (x - I * y) * Y₁ + (z - I * a) = r - I * (a * Real.cos θ : ℝ))
    (h2 : (x - I * y) * Y₂ + (z - I * a) = -(r - I * (a * Real.cos θ : ℝ))) (hin : Y₁ ∈ ball c R) (hout : Y₂ ∉ closedBall c R) (s : ℕ) :
    con a c R (s + 1) (s + s) (dirs Y₁ Y₂ s s) (nullPt t x y z) / (Y₁ - Y₂) ^ s =
      2 * Real.pi * I * (-1 / ((√2 : ℝ) * (r - I * (a * Real.cos θ : ℝ)))) ^ (s + 1) := by
  have hR : 0 ≤ R := (dist_nonneg.trans_lt (mem_ball.1 hin)).le
  have n1 : ∀ Y ∈ sphere c R, Y - Y₁ ≠ 0 := fun Y hY => sub_ne_zero.2 fun h => by
    rw [mem_sphere, h] at hY; rw [mem_ball, hY] at hin; exact lt_irrefl _ hin
  have n2 : ∀ Y ∈ closedBall c R, Y - Y₂ ≠ 0 := fun Y hY => sub_ne_zero.2 fun h => hout (h ▸ hY)
  have n12 : Y₁ - Y₂ ≠ 0 := n2 Y₁ (ball_subset_closedBall hin)
  have hden : ((x : ℂ) - I * y) * (Y₁ - Y₂) = 2 * (r - I * (a * Real.cos θ : ℝ)) := by linear_combination h1 - h2
  rw [con_dirs hxy hz h0 h1 h2 hin hout]
  have e : (∮ Y in C(c, R), (Y - Y₁) ^ s * (Y - Y₂) ^ s * ((Y - Y₁)⁻¹ ^ (s + 1) * (Y - Y₂)⁻¹ ^ (s + 1))) =
      ∮ Y in C(c, R), (Y - Y₁)⁻¹ • (Y - Y₂)⁻¹ := by
    refine circleIntegral.integral_congr hR fun Y hY => ?_
    have a1 := n1 Y hY
    have a2 := n2 Y (sphere_subset_closedBall hY)
    simp only [smul_eq_mul, inv_pow]
    field_simp
    ring
  have hd : DifferentiableOn ℂ (fun Y : ℂ => (Y - Y₂)⁻¹) (closedBall c R) := fun Y hY =>
    have hb : DifferentiableAt ℂ (fun Y : ℂ => Y - Y₂) Y := by fun_prop
    (hb.fun_inv (n2 Y hY)).differentiableWithinAt
  rw [e, hd.circleIntegral_sub_inv_smul hin, smul_eq_mul]
  have hρ : (r : ℂ) - I * (a * Real.cos θ : ℝ) = (x - I * y) * (Y₁ - Y₂) / 2 := by rw [hden]; ring
  rw [hρ]
  have hs := sqrt_two_sq
  have hs0 := sqrt_two_ne
  generalize (x : ℂ) - I * y = w at *
  generalize Y₁ - Y₂ = δ at *
  have e2 : (-1 / (((√2 : ℝ) : ℂ) * (w * δ / 2)) : ℂ) = (-(√2 : ℝ) / w) * δ⁻¹ := by
    field_simp; linear_combination hs
  rw [e2, mul_pow, pow_succ δ⁻¹, inv_pow]
  field_simp

/-- **The hole's graviton is the hole's Weyl curvature**: `M` times the middle component at spin two is `πi/√2` times `Ψ₂ = −M/(r − i a cos θ)³` of the curved metric
(`RH.HoleComplexTime.weyl`). -/
theorem hole_graviton_is_weyl (M : ℝ) (hxy : x ^ 2 + y ^ 2 = (r ^ 2 + a ^ 2) * Real.sin θ ^ 2) (hz : z = r * Real.cos θ)
    (h0 : (x : ℂ) - I * y ≠ 0) (h1 : (x - I * y) * Y₁ + (z - I * a) = r - I * (a * Real.cos θ : ℝ))
    (h2 : (x - I * y) * Y₂ + (z - I * a) = -(r - I * (a * Real.cos θ : ℝ))) (hin : Y₁ ∈ ball c R) (hout : Y₂ ∉ closedBall c R) :
    M * (con a c R 3 4 (dirs Y₁ Y₂ 2 2) (nullPt t x y z) / (Y₁ - Y₂) ^ 2) = Real.pi * I / (√2 : ℝ) * RH.HoleComplexTime.weyl M a r θ := by
  have h := hole_strength (t := t) hxy hz h0 h1 h2 hin hout 2
  have hs := sqrt_two_sq
  have hs0 := sqrt_two_ne
  rw [show con a c R 3 4 = con a c R (2 + 1) (2 + 2) from rfl, h, RH.HoleComplexTime.weyl]
  generalize (r : ℂ) - I * (a * Real.cos θ : ℝ) = ρ
  have e : (-1 / (((√2 : ℝ) : ℂ) * ρ)) ^ (2 + 1) = -1 / (((√2 : ℝ) : ℂ) ^ 2 * (√2 : ℝ) * ρ ^ 3) := by
    rw [div_pow, mul_pow]; ring
  rw [e, hs]
  ring


theorem con_two (a : ℝ) (c : ℂ) (R : ℝ) (m : ℕ) (u v : ℂ) (p : Pt) : con a c R m 2 ((X - C u) * (X - C v)) p =
    holeField a c R m 2 p - (u + v) * holeField a c R m 1 p + u * v * holeField a c R m 0 p := by
  have e : ((X - C u) * (X - C v) : ℂ[X]) = X ^ 2 - C (u + v) * X + C (u * v) := by simp only [C_add, C_mul]; ring
  rw [con, e]
  simp [Finset.sum_range_succ, coeff_X, coeff_C, coeff_X_pow]
  ring

/-- **The hole's photon is Coulomb's law from the complex place `(0, 0, ia)`**: the three components of `1/Φ²` are `πi (−(x − iy), z − ia, x + iy)/(r − i a cos θ)³`, that is
`F = πi (x, y, z − ia)/(r − i a cos θ)³` in the reading of `maxwell_iff`. -/
theorem hole_photon (hxy : x ^ 2 + y ^ 2 = (r ^ 2 + a ^ 2) * Real.sin θ ^ 2) (hz : z = r * Real.cos θ)
    (h0 : (x : ℂ) - I * y ≠ 0) (h1 : (x - I * y) * Y₁ + (z - I * a) = r - I * (a * Real.cos θ : ℝ))
    (h2 : (x - I * y) * Y₂ + (z - I * a) = -(r - I * (a * Real.cos θ : ℝ))) (hin : Y₁ ∈ ball c R) (hout : Y₂ ∉ closedBall c R) :
    holeField a c R 2 0 (nullPt t x y z) = -(Real.pi * I) * ((x - I * y) / (r - I * (a * Real.cos θ : ℝ)) ^ 3) ∧
    holeField a c R 2 1 (nullPt t x y z) = Real.pi * I * ((z - I * a) / (r - I * (a * Real.cos θ : ℝ)) ^ 3) ∧
    holeField a c R 2 2 (nullPt t x y z) = Real.pi * I * ((x + I * y) / (r - I * (a * Real.cos θ : ℝ)) ^ 3) := by
  have e1 := hole_only_middle (t := t) hxy hz h0 h1 h2 hin hout (s := 1) (i := 2) (j := 0) rfl (by norm_num)
  have e2 := hole_only_middle (t := t) hxy hz h0 h1 h2 hin hout (s := 1) (i := 0) (j := 2) rfl (by norm_num)
  have e3 := hole_strength (t := t) hxy hz h0 h1 h2 hin hout 1
  have n12 : Y₁ - Y₂ ≠ 0 := sub_ne_zero.2 fun h => hout (h ▸ ball_subset_closedBall hin)
  have hd := complex_distance hxy hz
  have hs := sqrt_two_sq
  have hs0 := sqrt_two_ne
  simp only [dirs, pow_zero, mul_one, one_mul, pow_one, sq (X - C Y₁), sq (X - C Y₂), Nat.reduceAdd, con_two] at e1 e2 e3
  generalize holeField a c R 2 0 (nullPt t x y z) = ψ₀ at *
  generalize holeField a c R 2 1 (nullPt t x y z) = ψ₁ at *
  generalize holeField a c R 2 2 (nullPt t x y z) = ψ₂ at *
  have hw : ((x : ℂ) - I * y) * (Y₁ - Y₂) = 2 * (r - I * (a * Real.cos θ : ℝ)) := by linear_combination h1 - h2
  have hρ : (r : ℂ) - I * (a * Real.cos θ : ℝ) ≠ 0 := by
    intro h; rw [h, mul_zero] at hw; exact (mul_ne_zero h0 n12) hw
  generalize (r : ℂ) - I * (a * Real.cos θ : ℝ) = ρ at *
  have k1 : ψ₁ = (Y₁ + Y₂) / 2 * ψ₀ := by
    apply mul_left_cancel₀ n12
    linear_combination (e2 - e1) / 2
  have k2 : ψ₂ = Y₁ * Y₂ * ψ₀ := by rw [k1] at e1; linear_combination e1
  have k0 : ψ₀ = -(Real.pi * I) * ((x - I * y) / ρ ^ 3) := by
    rw [k1, k2] at e3
    have e4 : (-1 / (((√2 : ℝ) : ℂ) * ρ)) ^ (1 + 1) = 1 / (2 * ρ ^ 2) := by rw [div_pow, mul_pow, hs]; norm_num
    rw [e4, div_eq_iff n12] at e3
    have e5 : (Y₁ - Y₂) ^ 2 * ψ₀ = -(2 * (Real.pi * I) / ρ ^ 2) * (Y₁ - Y₂) := by linear_combination (-2) * e3
    have e6 : (Y₁ - Y₂) * ψ₀ = -(2 * (Real.pi * I) / ρ ^ 2) := by
      apply mul_left_cancel₀ n12; linear_combination e5
    have e7 : 2 * ρ * ψ₀ = ((x : ℂ) - I * y) * (-(2 * (Real.pi * I) / ρ ^ 2)) := by rw [← hw, ← e6]; ring
    field_simp at e7 ⊢
    linear_combination e7
  refine ⟨k0, ?_, ?_⟩
  · have w1 : ((x : ℂ) - I * y) * ψ₁ = -((z : ℂ) - I * a) * ψ₀ := by rw [k1]; linear_combination (h1 + h2) / 2 * ψ₀
    apply mul_left_cancel₀ h0
    rw [w1, k0]; ring
  · have w2 : ((x : ℂ) - I * y) * ψ₂ = -((x : ℂ) + I * y) * ψ₀ := by
      rw [k2]
      apply mul_left_cancel₀ h0
      linear_combination (((x : ℂ) - I * y) * Y₂ * ψ₀) * h1 + ((ρ - (z - I * a)) * ψ₀) * h2 + ψ₀ * hd - ((y : ℂ) ^ 2 * ψ₀) * I_sq
    apply mul_left_cancel₀ h0
    rw [w2, k0]; ring

end Real

end RH.DiracTwistor
