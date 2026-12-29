import Vendor.Whole.Dec29.WeilES.EisensteinWeights
import Vendor.Whole.Dec24.PlaneJoins.QuadricLines

/-!
# The tower identity in weight 6: the fourth moment of the traces over every `𝔽_q`

Tom, 2026-12-29: "one on weight-12 Eichler–Shimura from FLT's weight-2 version". `S₆(SL₂(ℤ)) = 0`, so the Lefschetz sum
of `Sym⁴` over the nonsingular `y² = x³ + Ax + B` over `𝔽_q` is the Eisenstein term alone:

  `Σ_{4A³ + 27B² ≠ 0} h₄(a_{A,B}, q) = −(q − 1)`,  `h₄(a, q) = a⁴ − 3qa² + q²`

(**`towerSumK_four`**, every `p ≥ 5`, every `n ≥ 1`). The kernel checked it at `p ≤ 19`, `n = 1`
(`RH.RankinPower.exact_balance`). The input is the fourth moment **`sum_charSum_four`**:
`Σ_{A,B ∈ 𝔽_q} S(A, B)⁴ = q(q − 1)(2q² − 3)`, `S(A, B) = Σ_x χ(x³ + Ax + B)`.

The proof is the fibre-product count of `EisensteinWeights.lean` one step further. Over the monic cubics `G_t`,
`Σ_t T(t)⁴ = Σ_{x,y,z,w} E(x, y, z, w)` with `E = Σ_t χ(G_t(x)) χ(G_t(y)) χ(G_t(z)) χ(G_t(w))`. When the four points take at
most three values, `E` factors (`sum_eval_three`): it is `q²(q − 1)` for one value, `q(q − 1)²` for two values each taken
twice, and `0` whenever some value is taken an odd number of times (`E_diag`, `E_off`). When the four points are
distinct, `G_t(w)` is an affine function of `G_t(x), G_t(y), G_t(z)` (Lagrange, `cub_lagrange`), and the sum is the
three-variable character sum `Σ χ(u)χ(v)χ(s)χ(1 + u + v + s) = −q χ(−1)` times `χ(−1)` (**`E_four`**: `E = −q`). The
one-variable input is Jacobsthal's sum, the tree's `RH.PlaneJoins.jacobsthal`.
-/

set_option autoImplicit false

noncomputable section

open Finset RH.TowerCancellation RH.LefschetzTau

namespace RH.WeilES

section Field

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)

/-! ## One variable -/

omit [DecidableEq F] in
theorem sum_mul_left_eq {c : F} (hc : c ≠ 0) (f : F → ℤ) : ∑ u : F, f u = ∑ u : F, f (c * u) :=
  (Fintype.sum_equiv (Equiv.mulLeft₀ c hc) _ _ (fun _ => rfl)).symm

include hF

theorem sum_chi_cube : ∑ u : F, quadraticChar F u * quadraticChar F u * quadraticChar F u = 0 := by
  simp only [chi_cube, quadraticChar_sum_zero hF]

omit hF in
theorem sum_chi_four : ∑ u : F, quadraticChar F u * quadraticChar F u * (quadraticChar F u * quadraticChar F u) =
    (Fintype.card F : ℤ) - 1 := by
  rw [← sum_chi_mul_self]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [chi_mul_self]
  split_ifs <;> ring

/-- **Jacobsthal**: `Σ_s χ(s) χ(c + s)` is `q − 1` at `c = 0` and `−1` otherwise (`RH.PlaneJoins.jacobsthal`). -/
theorem sum_chi_mul_shift (c : F) :
    ∑ s : F, quadraticChar F s * quadraticChar F (c + s) = if c = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  have h := RH.PlaneJoins.jacobsthal hF (-c)
  have e : ∀ s : F, quadraticChar F s * quadraticChar F (c + s) =
      quadraticChar F (-1) * quadraticChar F (s * (-c - s)) := fun s => by
    rw [← map_mul, ← map_mul, show -1 * (s * (-c - s)) = s * (c + s) by ring]
  have h1 : quadraticChar F (-1) * quadraticChar F (-1) = 1 := by
    rw [← sq, quadraticChar_sq_one (neg_ne_zero.2 one_ne_zero)]
  rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.mul_sum, h, ← mul_assoc, h1, one_mul, RH.PlaneJoins.nuQ]
  simp only [neg_eq_zero]

/-- **The three-variable sum**: `Σ_{u,v,s} χ(u)χ(v)χ(s)χ(1 + u + v + s) = −q χ(−1)`. -/
theorem sum_three_chi :
    ∑ u : F, ∑ v : F, ∑ s : F, quadraticChar F u * quadraticChar F v * quadraticChar F s *
      quadraticChar F (1 + u + v + s) = -(Fintype.card F : ℤ) * quadraticChar F (-1) := by
  have e1 : ∀ u v : F, ∑ s : F, quadraticChar F u * quadraticChar F v * quadraticChar F s *
      quadraticChar F (1 + u + v + s) =
      -(quadraticChar F u * quadraticChar F v) +
        (Fintype.card F : ℤ) * (quadraticChar F u * (if v = -1 - u then quadraticChar F v else 0)) := by
    intro u v
    rw [Finset.sum_congr rfl fun s _ => show quadraticChar F u * quadraticChar F v * quadraticChar F s *
        quadraticChar F (1 + u + v + s) = quadraticChar F u * quadraticChar F v *
        (quadraticChar F s * quadraticChar F ((1 + u + v) + s)) by ring_nf, ← Finset.mul_sum,
      sum_chi_mul_shift hF]
    by_cases hv : v = -1 - u
    · rw [if_pos (by rw [hv]; ring), if_pos hv]; ring
    · rw [if_neg (fun h => hv (by linear_combination h)), if_neg hv]; ring
  simp only [e1, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    quadraticChar_sum_zero hF, mul_zero, neg_zero, zero_add, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have e2 : ∀ u : F, quadraticChar F u * quadraticChar F (-1 - u) =
      quadraticChar F (-1) * (quadraticChar F u * quadraticChar F (1 + u)) := fun u => by
    rw [← map_mul, ← map_mul, ← map_mul, show -1 * (u * (1 + u)) = u * (-1 - u) by ring]
  rw [Finset.sum_congr rfl fun u _ => e2 u, ← Finset.mul_sum, sum_chi_mul_shift hF, if_neg one_ne_zero]
  ring

/-! ## Factorization over at most three points -/

/-- Two distinct points, product form. -/
theorem sum_eval_two_mul {x y : F} (hxy : x ≠ y) (f g : F → ℤ) :
    ∑ t : F × F × F, f (cub t x) * g (cub t y) = (Fintype.card F : ℤ) * ((∑ u, f u) * ∑ v, g v) := by
  rw [sum_eval_two hF hxy (fun u v => f u * g v), Finset.sum_mul_sum]

omit hF in
/-- Three distinct points, product form. -/
theorem sum_eval_three_mul {x y z : F} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (f g h : F → ℤ) :
    ∑ t : F × F × F, f (cub t x) * g (cub t y) * h (cub t z) = (∑ u, f u) * (∑ v, g v) * ∑ w, h w := by
  rw [sum_eval_three hxy hxz hyz (fun u v w => f u * g v * h w), Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_mul_sum]

/-! ## Four points -/

omit hF in
/-- **Lagrange**: for distinct `x, y, z, w`, `G_t(w) = D + α G_t(x) + β G_t(y) + γ G_t(z)` with `D = (w − x)(w − y)(w − z)`
and `α, β, γ` the Lagrange coefficients at `w`. -/
theorem cub_lagrange {x y z w : F} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (t : F × F × F) :
    cub t w = (w - x) * (w - y) * (w - z) + (w - y) * (w - z) / ((x - y) * (x - z)) * cub t x +
      (w - x) * (w - z) / ((y - x) * (y - z)) * cub t y + (w - x) * (w - y) / ((z - x) * (z - y)) * cub t z := by
  have h1 : x - y ≠ 0 := sub_ne_zero.2 hxy
  have h2 : x - z ≠ 0 := sub_ne_zero.2 hxz
  have h3 : y - z ≠ 0 := sub_ne_zero.2 hyz
  have h4 : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  have h5 : z - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxz)
  have h6 : z - y ≠ 0 := sub_ne_zero.2 (Ne.symm hyz)
  simp only [cub]
  field_simp
  ring

omit hF in
/-- The product of the scalings: `(D/α)(D/β)(D/γ)D = −(DV)²`, `V = (x − y)(x − z)(y − z)`. -/
theorem lagrange_scale {x y z w : F} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hxw : x ≠ w) (hyw : y ≠ w)
    (hzw : z ≠ w) :
    (w - x) * (w - y) * (w - z) / ((w - y) * (w - z) / ((x - y) * (x - z))) *
      ((w - x) * (w - y) * (w - z) / ((w - x) * (w - z) / ((y - x) * (y - z)))) *
      ((w - x) * (w - y) * (w - z) / ((w - x) * (w - y) / ((z - x) * (z - y)))) * ((w - x) * (w - y) * (w - z)) =
    -1 * ((w - x) * (w - y) * (w - z) * ((x - y) * (x - z) * (y - z))) ^ 2 := by
  have h1 : x - y ≠ 0 := sub_ne_zero.2 hxy
  have h2 : x - z ≠ 0 := sub_ne_zero.2 hxz
  have h3 : y - z ≠ 0 := sub_ne_zero.2 hyz
  have h4 : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  have h5 : z - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxz)
  have h6 : z - y ≠ 0 := sub_ne_zero.2 (Ne.symm hyz)
  have h7 : w - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxw)
  have h8 : w - y ≠ 0 := sub_ne_zero.2 (Ne.symm hyw)
  have h9 : w - z ≠ 0 := sub_ne_zero.2 (Ne.symm hzw)
  field_simp
  ring

/-- The four-point sum `E(x, y, z, w) = Σ_t χ(G_t(x)) χ(G_t(y)) χ(G_t(z)) χ(G_t(w))`. -/
def E4 (x y z w : F) : ℤ :=
  ∑ t : F × F × F, quadraticChar F (cub t x) * quadraticChar F (cub t y) * quadraticChar F (cub t z) *
    quadraticChar F (cub t w)

/-- **Four distinct points: `E = −q`.** -/
theorem E_four {x y z w : F} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hxw : x ≠ w) (hyw : y ≠ w) (hzw : z ≠ w) :
    E4 x y z w = -(Fintype.card F : ℤ) := by
  have h1 : x - y ≠ 0 := sub_ne_zero.2 hxy
  have h2 : x - z ≠ 0 := sub_ne_zero.2 hxz
  have h3 : y - z ≠ 0 := sub_ne_zero.2 hyz
  have h4 : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  have h5 : z - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxz)
  have h6 : z - y ≠ 0 := sub_ne_zero.2 (Ne.symm hyz)
  have h7 : w - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxw)
  have h8 : w - y ≠ 0 := sub_ne_zero.2 (Ne.symm hyw)
  have h9 : w - z ≠ 0 := sub_ne_zero.2 (Ne.symm hzw)
  obtain ⟨D, hD⟩ : ∃ D : F, D = (w - x) * (w - y) * (w - z) := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : F, α = (w - y) * (w - z) / ((x - y) * (x - z)) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : F, β = (w - x) * (w - z) / ((y - x) * (y - z)) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : F, γ = (w - x) * (w - y) / ((z - x) * (z - y)) := ⟨_, rfl⟩
  have hD0 : D ≠ 0 := by rw [hD]; exact mul_ne_zero (mul_ne_zero h7 h8) h9
  have hα0 : α ≠ 0 := by rw [hα]; exact div_ne_zero (mul_ne_zero h8 h9) (mul_ne_zero h1 h2)
  have hβ0 : β ≠ 0 := by rw [hβ]; exact div_ne_zero (mul_ne_zero h7 h9) (mul_ne_zero h4 h3)
  have hγ0 : γ ≠ 0 := by rw [hγ]; exact div_ne_zero (mul_ne_zero h7 h8) (mul_ne_zero h5 h6)
  have hlag : ∀ t, cub t w = D + α * cub t x + β * cub t y + γ * cub t z := fun t => by
    rw [hD, hα, hβ, hγ]; exact cub_lagrange hxy hxz hyz t
  have hscale : quadraticChar F (D / α) * quadraticChar F (D / β) * quadraticChar F (D / γ) * quadraticChar F D =
      quadraticChar F (-1) := by
    rw [← map_mul, ← map_mul, ← map_mul, hD, hα, hβ, hγ, lagrange_scale hxy hxz hyz hxw hyw hzw, map_mul,
      quadraticChar_sq_one' (mul_ne_zero (mul_ne_zero (mul_ne_zero h7 h8) h9)
        (mul_ne_zero (mul_ne_zero h1 h2) h3)), mul_one]
  unfold E4
  rw [Finset.sum_congr rfl fun t _ => by rw [hlag t],
    sum_eval_three hxy hxz hyz (fun u v s => quadraticChar F u * quadraticChar F v * quadraticChar F s *
      quadraticChar F (D + α * u + β * v + γ * s))]
  rw [sum_mul_left_eq (div_ne_zero hD0 hα0)]
  simp only [fun u => sum_mul_left_eq (div_ne_zero hD0 hβ0) (fun v => ∑ s : F, quadraticChar F (D / α * u) *
    quadraticChar F v * quadraticChar F s * quadraticChar F (D + α * (D / α * u) + β * v + γ * s))]
  simp only [fun u v => sum_mul_left_eq (div_ne_zero hD0 hγ0) (fun s => quadraticChar F (D / α * u) *
    quadraticChar F (D / β * v) * quadraticChar F s *
      quadraticChar F (D + α * (D / α * u) + β * (D / β * v) + γ * s))]
  have hpt : ∀ u v s : F, quadraticChar F (D / α * u) * quadraticChar F (D / β * v) * quadraticChar F (D / γ * s) *
      quadraticChar F (D + α * (D / α * u) + β * (D / β * v) + γ * (D / γ * s)) =
      quadraticChar F (-1) * (quadraticChar F u * quadraticChar F v * quadraticChar F s *
        quadraticChar F (1 + u + v + s)) := fun u v s => by
    have e : D + α * (D / α * u) + β * (D / β * v) + γ * (D / γ * s) = D * (1 + u + v + s) := by
      field_simp
    rw [e, ← hscale]
    simp only [map_mul]
    ring
  simp only [hpt, ← Finset.mul_sum, sum_three_chi hF]
  have h1' : quadraticChar F (-1) * quadraticChar F (-1) = 1 := by
    rw [← sq, quadraticChar_sq_one (neg_ne_zero.2 one_ne_zero)]
  linear_combination (-(Fintype.card F : ℤ)) * h1'

/-! ## The four-fold sum -/

local notation "χ" => quadraticChar F

/-- One value taken four times: `Σ_t χ(G_t(x))⁴ = q²(q − 1)`. -/
theorem sum_one_four (x : F) :
    ∑ t : F × F × F, χ (cub t x) * χ (cub t x) * (χ (cub t x) * χ (cub t x)) =
      (Fintype.card F : ℤ) ^ 2 * ((Fintype.card F : ℤ) - 1) := by
  rw [sum_eval_one hF x (fun u => χ u * χ u * (χ u * χ u)), sum_chi_four]

/-- Two values each taken twice: `q(q − 1)²`. -/
theorem sum_two_sq_sq {x y : F} (hxy : x ≠ y) :
    ∑ t : F × F × F, χ (cub t x) * χ (cub t x) * (χ (cub t y) * χ (cub t y)) =
      (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) ^ 2 := by
  rw [sum_eval_two_mul hF hxy (fun u => χ u * χ u) (fun u => χ u * χ u), sum_chi_mul_self]
  ring

/-- One value three times and one once: `0`. -/
theorem sum_two_cube_one {x y : F} (hxy : x ≠ y) :
    ∑ t : F × F × F, χ (cub t x) * χ (cub t x) * χ (cub t x) * χ (cub t y) = 0 := by
  rw [sum_eval_two_mul hF hxy (fun u => χ u * χ u * χ u) (fun u => χ u), sum_chi_cube hF]
  ring

/-- One value twice and two values once: `0`. -/
theorem sum_three_sq_one_one {x y z : F} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∑ t : F × F × F, χ (cub t x) * χ (cub t x) * χ (cub t y) * χ (cub t z) = 0 := by
  rw [sum_eval_three_mul hxy hxz hyz (fun u => χ u * χ u) (fun u => χ u) (fun u => χ u),
    quadraticChar_sum_zero hF]
  ring

/-- **One value or a pair of values**: `E(x, x, z, w)` is `q²(q − 1)` at `z = w = x`, `q(q − 1)²` at `z = w ≠ x`, and
`0` for `z ≠ w`. -/
theorem E_diag (x z w : F) :
    E4 x x z w = if z = w then (if z = x then (Fintype.card F : ℤ) ^ 2 * ((Fintype.card F : ℤ) - 1) else
      (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) ^ 2) else 0 := by
  unfold E4
  by_cases hzw : z = w
  · subst hzw
    rw [if_pos rfl]
    by_cases hzx : z = x
    · subst hzx
      rw [if_pos rfl, ← sum_one_four hF z]
      exact Finset.sum_congr rfl fun t _ => by ring
    · rw [if_neg hzx, ← sum_two_sq_sq hF (Ne.symm hzx)]
      exact Finset.sum_congr rfl fun t _ => by ring
  · rw [if_neg hzw]
    by_cases hzx : z = x
    · subst hzx
      rw [← sum_two_cube_one hF hzw]
    · by_cases hwx : w = x
      · subst hwx
        rw [← sum_two_cube_one hF (Ne.symm hzx)]
        exact Finset.sum_congr rfl fun t _ => by ring
      · rw [← sum_three_sq_one_one hF (Ne.symm hzx) (Ne.symm hwx) hzw]

/-- **Two distinct first points**: `E(x, y, z, w)` for `x ≠ y` is `q(q − 1)²` when `{z, w} = {x, y}`, `−q` when
`x, y, z, w` are distinct, and `0` otherwise. -/
theorem E_off {x y : F} (hxy : x ≠ y) (z w : F) :
    E4 x y z w = if z = x then (if w = y then (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) ^ 2 else 0) else
      if z = y then (if w = x then (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) ^ 2 else 0) else
        (if w = x ∨ w = y ∨ w = z then 0 else -(Fintype.card F : ℤ)) := by
  by_cases hzx : z = x
  · subst hzx
    rw [if_pos rfl]
    unfold E4
    by_cases hwy : w = y
    · subst hwy
      rw [if_pos rfl, ← sum_two_sq_sq hF hxy]
      exact Finset.sum_congr rfl fun t _ => by ring
    · rw [if_neg hwy]
      by_cases hwz : w = z
      · subst hwz
        rw [← sum_two_cube_one hF hxy]
        exact Finset.sum_congr rfl fun t _ => by ring
      · rw [← sum_three_sq_one_one hF hxy (Ne.symm hwz) (Ne.symm hwy)]
        exact Finset.sum_congr rfl fun t _ => by ring
  · rw [if_neg hzx]
    by_cases hzy : z = y
    · subst hzy
      rw [if_pos rfl]
      unfold E4
      by_cases hwx : w = x
      · subst hwx
        rw [if_pos rfl, ← sum_two_sq_sq hF hxy]
        exact Finset.sum_congr rfl fun t _ => by ring
      · rw [if_neg hwx]
        by_cases hwz : w = z
        · subst hwz
          rw [← sum_two_cube_one hF (Ne.symm hxy)]
          exact Finset.sum_congr rfl fun t _ => by ring
        · rw [← sum_three_sq_one_one hF (Ne.symm hxy) (Ne.symm hwz) (Ne.symm hwx)]
          exact Finset.sum_congr rfl fun t _ => by ring
    · rw [if_neg hzy]
      by_cases hw : w = x ∨ w = y ∨ w = z
      · rw [if_pos hw]
        unfold E4
        rcases hw with hwx | hwy | hwz
        · subst hwx
          rw [← sum_three_sq_one_one hF hxy (Ne.symm hzx) (Ne.symm hzy)]
          exact Finset.sum_congr rfl fun t _ => by ring
        · subst hwy
          rw [← sum_three_sq_one_one hF (Ne.symm hxy) (Ne.symm hzy) (Ne.symm hzx)]
          exact Finset.sum_congr rfl fun t _ => by ring
        · subst hwz
          rw [← sum_three_sq_one_one hF hzx hzy hxy]
          exact Finset.sum_congr rfl fun t _ => by ring
      · rw [if_neg hw]
        simp only [not_or] at hw
        exact E_four hF hxy (Ne.symm hzx) (Ne.symm hzy) (Ne.symm hw.1) (Ne.symm hw.2.1) (Ne.symm hw.2.2)

omit hF in
/-- `Σ_z (if z = x then a else b) = a + (q − 1) b`. -/
theorem sum_ite_eq_else (x : F) (a b : ℤ) :
    ∑ z : F, (if z = x then a else b) = a + ((Fintype.card F : ℤ) - 1) * b := by
  have e : ∀ z : F, (if z = x then a else b) = b + (if z = x then a - b else 0) := fun z => by
    split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

/-- `Σ_{z,w} E(x, x, z, w) = q²(q − 1) + q(q − 1)³`. -/
theorem sum_E_diag (x : F) :
    ∑ z : F, ∑ w : F, E4 x x z w = (Fintype.card F : ℤ) ^ 2 * ((Fintype.card F : ℤ) - 1) +
      (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) ^ 3 := by
  simp only [E_diag hF, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [sum_ite_eq_else]
  ring

/-- `Σ_{z,w} E(x, y, z, w) = 2q(q − 1)² − q(q − 2)(q − 3)` for `x ≠ y`. -/
theorem sum_E_off {x y : F} (hxy : x ≠ y) :
    ∑ z : F, ∑ w : F, E4 x y z w = 2 * ((Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) ^ 2) -
      (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 2) * ((Fintype.card F : ℤ) - 3) := by
  have hz : ∀ z : F, ∑ w : F, E4 x y z w = if z = x then (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) ^ 2
      else if z = y then (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) ^ 2
      else -(Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 3) := by
    intro z
    simp only [E_off hF hxy]
    by_cases hzx : z = x
    · simp only [if_pos hzx, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · by_cases hzy : z = y
      · simp only [if_neg hzx, if_pos hzy, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      · simp only [if_neg hzx, if_neg hzy]
        have e : ∀ w : F, (if w = x ∨ w = y ∨ w = z then (0 : ℤ) else -(Fintype.card F : ℤ)) =
            -(Fintype.card F : ℤ) + ((if w = x then (Fintype.card F : ℤ) else 0) +
              (if w = y then (Fintype.card F : ℤ) else 0) + (if w = z then (Fintype.card F : ℤ) else 0)) := by
          intro w
          by_cases h1 : w = x
          · subst h1; simp [hxy, Ne.symm hzx]
          · by_cases h2 : w = y
            · subst h2; simp [h1, Ne.symm hzy]
            · by_cases h3 : w = z
              · subst h3; simp [h1, h2]
              · simp [h1, h2, h3]
        simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        ring
  simp only [hz]
  have e : ∀ z : F, (if z = x then (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) ^ 2
      else if z = y then (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) ^ 2
      else -(Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 3)) =
      -(Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 3) +
        ((if z = x then (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) ^ 2 +
          (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 3) else 0) +
        (if z = y then (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) ^ 2 +
          (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 3) else 0)) := by
    intro z
    by_cases h1 : z = x
    · subst h1; simp [hxy] <;> ring
    · by_cases h2 : z = y
      · subst h2; simp [h1] <;> ring
      · simp [h1, h2]
  simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

/-- **`Σ_t T(t)⁴ = q²(q − 1)(2q² − 3)`.** -/
theorem sum_cubSum_four :
    ∑ t : F × F × F, cubSum t ^ 4 =
      (Fintype.card F : ℤ) ^ 2 * ((Fintype.card F : ℤ) - 1) * (2 * (Fintype.card F : ℤ) ^ 2 - 3) := by
  have e : ∀ t : F × F × F, cubSum t ^ 4 = ∑ w : F, ∑ z : F, ∑ y : F, ∑ x : F,
      quadraticChar F (cub t x) * quadraticChar F (cub t y) * quadraticChar F (cub t z) *
        quadraticChar F (cub t w) := fun t => by
    rw [show cubSum t ^ 4 = cubSum t * cubSum t * cubSum t * cubSum t by ring]
    simp only [cubSum, Finset.sum_mul, Finset.mul_sum]
  have hE : ∑ t : F × F × F, cubSum t ^ 4 = ∑ x : F, ∑ y : F, ∑ z : F, ∑ w : F, E4 x y z w := by
    simp only [e]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ => ?_
    unfold E4
    exact Finset.sum_congr rfl fun t _ => by ring
  have hxy : ∀ x y : F, ∑ z : F, ∑ w : F, E4 x y z w = if y = x then
      (Fintype.card F : ℤ) ^ 2 * ((Fintype.card F : ℤ) - 1) + (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) ^ 3
      else 2 * ((Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) ^ 2) -
        (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 2) * ((Fintype.card F : ℤ) - 3) := by
    intro x y
    split_ifs with h
    · subst h; exact sum_E_diag hF y
    · exact sum_E_off hF (Ne.symm h)
  rw [hE]
  simp only [hxy, sum_ite_eq_else, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **The fourth moment: `Σ_{A,B} S(A, B)⁴ = q(q − 1)(2q² − 3)`.** -/
theorem sum_charSum_four (h3 : (3 : F) ≠ 0) :
    ∑ A : F, ∑ B : F, charSum A B ^ 4 =
      (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) * (2 * (Fintype.card F : ℤ) ^ 2 - 3) := by
  have h := (sum_cubSum_pow h3 4).symm.trans (sum_cubSum_four hF)
  have hq : (Fintype.card F : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hq
  rw [h]
  ring

theorem charSum_cusp_four (h3 : (3 : F) ≠ 0) (c : F) :
    charSum (-3 * c ^ 2) (2 * c ^ 3) ^ 4 = if c = 0 then 0 else 1 := by
  rw [show charSum (-3 * c ^ 2) (2 * c ^ 3) ^ 4 = (charSum (-3 * c ^ 2) (2 * c ^ 3) ^ 2) ^ 2 by ring,
    charSum_cusp_sq hF h3]
  split_ifs <;> ring

/-- **`Sym⁴`, weight 6: `Σ h₄ = −(q − 1)`**, the Eisenstein `−1` and no cusp form. -/
theorem sum_symTrace_four (h3 : (3 : F) ≠ 0) :
    ∑ A : F, ∑ B : F, (if 4 * A ^ 3 + 27 * B ^ 2 = 0 then 0 else
      symTrace 4 (shortW A B).traceOfFrobenius (Fintype.card F : ℤ)) = -((Fintype.card F : ℤ) - 1) := by
  rw [sum_symTrace_eq_charSum hF, sum_nonsingular hF h3 (fun A B => symTrace 4 (-charSum A B) (Fintype.card F : ℤ))]
  have e : ∀ A B : F, symTrace 4 (-charSum A B) (Fintype.card F : ℤ) =
      charSum A B ^ 4 - 3 * (Fintype.card F : ℤ) * charSum A B ^ 2 + (Fintype.card F : ℤ) ^ 2 := fun A B => by
    rw [symTrace_four]; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, sum_charSum_four hF h3, sum_charSum_sq hF h3, charSum_cusp_four hF h3, charSum_cusp_sq hF h3]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.filter_ne' univ (0 : F), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  push_cast [Nat.cast_sub (Fintype.card_pos (α := F))]
  ring

end Field

/-! ## Over `𝔽_{pⁿ}` -/

variable (p n : ℕ) [Fact p.Prime]

/-- **The tower identity in weight 6, at every `p ≥ 5` and `n ≥ 1`**: `Σ h₄(a_{A,B}, pⁿ) = −(pⁿ − 1)`. -/
theorem towerSumK_four (hp : 5 ≤ p) (hn : n ≠ 0) : towerSumK p n 4 = -((p : ℤ) ^ n - 1) := by
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p n) := Classical.decEq _
  have h := sum_symTrace_four (RH.WeilFamily.galoisField_ringChar_ne_two p n hp)
    (RH.WeilFamily.galoisField_three_ne_zero p n hp)
  rw [card_galoisField p n hn] at h
  exact h

end RH.WeilES
