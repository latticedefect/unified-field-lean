import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.IsogenyHeights

/-!
# Heights under isogenies, II: one resultant, the exact dual of the 2-isogeny, the degree form

Tom, 2026-12-24: "yea you have a list deploy an agent for each to serach everything in the tree"; "yeah I wouldn't
just focus on 167 and brandt".

Continues `IsogenyHeights`.

* `blockRev`, **`sylvester_reflect`**, **`resultant_reflect`**: the Sylvester matrix of `reflect N f`, `reflect N g` is
  that of `f, g` with rows reversed and columns reversed in each block, so
  `resultant (reflect N f) (reflect N g) N N = ± resultant f g N N`; `resultant_reflect_ne_zero`.
* `resultant_ne_zero_of_isCoprime`: `IsCoprime f g` with one of them of degree exactly `N` gives
  `resultant f g N N ≠ 0` (Mathlib's `resultant_ne_zero`, `resultant_add_right_deg`, `resultant_add_left_deg`).
* **`abs_logHeight_binForms_sub_le'`**, **`canon_of_binForms'`**, `canon_of_binForms_coprime`: the height bound and
  `canon ∘ φ = d · canon` with the one hypothesis `resultant f g d d ≠ 0`, or with `IsCoprime f g` and a degree.
* `some_congr`, `ptCast_some`, `vcHom_some`, `velu2Hom_apply`, `velu2Hom_some_eq`, `velu2Hom_some_ne`: the 2-isogeny on
  coordinates: `(x, y) ↦ (x + g/(x − a), y − g y/(x − a)²)`, `g = 3a² + A`, and `(a, y) ↦ 0`.
* `C16`, `C16_smul`: `(x, y) ↦ (x/4, y/8)` carries `y² = x³ + 16Ax + 64B` onto `y² = x³ + Ax + B`.
* `velu2_root2`, `velu2_e16`, **`velu2Dual`**: the dual 2-isogeny: Vélu at `(−2a, 0)` on `E_{A',B'}`, whose quotient is
  `E_{16A,64B}`, then `C16`.
* `dbl_x`, `dbl_y`: the composite of the two `x`-maps (and `y`-maps) is the doubling formula on `E_{A,B}`.
* **`velu2Dual_comp`**: `ψ ∘ φ = [2]` on `E_{A,B}(ℚ)` for every curve of the family with a rational root.
* `velu2Hom_equivariant`: `φ ∘ C16 = C16' ∘ (Vélu at 4a)`, the scaling equivariance.
* **`velu2_isDualPair`**: `IsDualPair velu2Hom velu2Dual 2`, exactly: `φ ∘ ψ = [2]` from `velu2Dual_comp` on
  `E_{A',B'}` and the equivariance.
* **`velu2_canon_dual`**: with no hypothesis, `canon ∘ φ = 2 · canon`, `⟨φP, φQ⟩ = 2⟨P, Q⟩`, the adjunction
  `⟨φP, Q⟩ = ⟨P, ψQ⟩` and `canon ∘ ψ = 2 · canon` (`canon_isog_of_bound`).
* **`velu2_ker`**, `velu2_natCard_ker`: `ker φ = {0, (a, 0)}`, `#ker φ = 2`, the degree of its `x`-map.
* **`isDualPair_linear`**, `isDualPair_unique`: from `α + σ = [t]` and `IsDualPair α σ n`, by algebra alone,
  `IsDualPair (a + bα) (a + bσ) (a² + tab + nb²)`; and the `n` of a dual pair with a fixed dual is unique when the group
  has no bounded exponent.
* `endDatum_linear_dual`: the same for an isogeny endomorphism `α = pointEnd D` with its trace and degree from
  `endDatum_degree_adjoint`; `canon_endo_mulBy`: over `ℚ`, on the family, the multiplication maps and `canon_zsmul`.

Why it is here: it removes the hypotheses `IsogenyHeights` left: the second resultant, the inexact dual of the
2-isogeny, and (for the algebra) the height hypothesis of the degree form.

Not here: Vélu of odd degree in coordinates (the forms of `veluX S` for `oddOrderSummingSet`): `canon_odd_velu` still
takes them as hypotheses; the identification of the degree `finrankAlong D'` of a datum with `pointEnd D' = a + bα`
with `a² + tab + nb²` (proved here only when `a + bσ` is its dual).
-/

set_option autoImplicit false

namespace RH.PlaneJoins

/-! ## One resultant -/

section Reflect

open Polynomial

/-- Reverse each block of `Fin (N + N)`. -/
def blockRev (N : ℕ) : Equiv.Perm (Fin (N + N)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr Fin.revPerm Fin.revPerm).trans finSumFinEquiv)

/-- **The Sylvester matrix of the reflected polynomials** is the Sylvester matrix with its rows reversed and the columns
of each block reversed. -/
theorem sylvester_reflect {K : Type*} [CommRing K] (N : ℕ) (f g : K[X]) :
    sylvester (f.reflect N) (g.reflect N) N N =
      (sylvester f g N N).submatrix Fin.revPerm (blockRev N) := by
  ext i j
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Matrix.submatrix_apply, blockRev, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left,
      Fin.addCases_left, Fin.revPerm_apply, Set.mem_Icc, Fin.val_rev, coeff_reflect]
    have hi := i.isLt; have hj := j.isLt
    split_ifs with h1 h2 h2
    · rw [revAt_le (by omega)]; congr 1; omega
    · omega
    · omega
    · rfl
  | right j =>
    simp only [sylvester, Matrix.of_apply, Matrix.submatrix_apply, blockRev, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right,
      Fin.addCases_right, Fin.revPerm_apply, Set.mem_Icc, Fin.val_rev, coeff_reflect]
    have hi := i.isLt; have hj := j.isLt
    split_ifs with h1 h2 h2
    · rw [revAt_le (by omega)]; congr 1; omega
    · omega
    · omega
    · rfl

/-- **`resultant (reflect N f) (reflect N g) N N = ± resultant f g N N`**: the sign is that of the row reversal times
that of the two block reversals. -/
theorem resultant_reflect {K : Type*} [CommRing K] (N : ℕ) (f g : K[X]) :
    ∃ ε : ℤˣ, resultant (f.reflect N) (g.reflect N) N N = ((ε : ℤ) : K) * resultant f g N N := by
  let _ : DecidableEq (Fin (N + N)) := instDecidableEqFin _
  refine ⟨Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (N + N))) * Equiv.Perm.sign (blockRev N), ?_⟩
  rw [resultant, resultant, sylvester_reflect,
    show (sylvester f g N N).submatrix Fin.revPerm (blockRev N) =
      ((sylvester f g N N).submatrix Fin.revPerm id).submatrix id (blockRev N) from rfl,
    Matrix.det_permute', Matrix.det_permute]
  push_cast; ring

theorem resultant_reflect_ne_zero {K : Type*} [Field K] (N : ℕ) {f g : K[X]} (hr : resultant f g N N ≠ 0) :
    resultant (f.reflect N) (g.reflect N) N N ≠ 0 := by
  obtain ⟨ε, e⟩ := resultant_reflect N f g
  rw [e]
  refine mul_ne_zero ?_ hr
  rcases Int.units_eq_one_or ε with h | h <;> rw [h] <;> simp

/-- **Coprime, with one of degree exactly `N`**, gives a nonzero resultant at `(N, N)`. -/
theorem resultant_ne_zero_of_isCoprime {K : Type*} [Field K] {N : ℕ} {f g : K[X]} (hc : IsCoprime f g)
    (hf : f.natDegree ≤ N) (hg : g.natDegree ≤ N) (hdeg : f.natDegree = N ∨ g.natDegree = N) :
    resultant f g N N ≠ 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h0 := resultant_ne_zero f g hc
  rcases hdeg with e | e
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hg
    have hf0 : f ≠ 0 := by rintro rfl; simp at e; omega
    have : resultant f g N N = resultant f g N (g.natDegree + k) := by rw [← hk]
    rw [this, resultant_add_right_deg _ _ _ _ k le_rfl, ← e]
    exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf0)) h0
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hf
    have hg0 : g ≠ 0 := by rintro rfl; simp at e; omega
    have : resultant f g N N = resultant f g (f.natDegree + k) N := by rw [← hk]
    rw [this, resultant_add_left_deg _ _ _ _ _ le_rfl, ← e]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hg0))) h0

open Height in
/-- **The height bound with the one hypothesis `resultant f g N N ≠ 0`.** -/
theorem abs_logHeight_binForms_sub_le' {K : Type*} [Field K] [AdmissibleAbsValues K] {N : ℕ} (hN : N ≠ 0)
    {f g : Polynomial K} (hf : f.natDegree ≤ N) (hg : g.natDegree ≤ N) (hr : resultant f g N N ≠ 0) :
    ∃ C, ∀ x : Fin 2 → K, |logHeight (fun j => (![binForm N f, binForm N g] j).eval x) - N * logHeight x| ≤ C :=
  abs_logHeight_binForms_sub_le hN hf hg hr (resultant_reflect_ne_zero N hr)

end Reflect

section CanonForms'

open RH.MordellWeil Alpoge.Corollaries

/-- **`canon ∘ φ = d · canon` with the one hypothesis `resultant f g d d ≠ 0`.** -/
theorem canon_of_binForms' {A B A' B' : ℤ} (hd : negCubicDiscr A B ≠ 0) (hd' : negCubicDiscr A' B' ≠ 0)
    (φ : ShortWeierstrassPoint A B →+ ShortWeierstrassPoint A' B') {N : ℕ} (hN : N ≠ 0) {f g : Polynomial ℚ}
    (hf : f.natDegree ≤ N) (hg : g.natDegree ≤ N) (hr : Polynomial.resultant f g N N ≠ 0)
    (hφ : ∀ P, ∃ c : ℚ, c ≠ 0 ∧ (fun j => (![binForm N f, binForm N g] j).eval P.xRep) = c • (φ P).xRep) :
    (∃ C, ∀ P, |(φ P).naiveHeight - N * P.naiveHeight| ≤ C) ∧ (∀ P, canon (φ P) = N * canon P) ∧
      ∀ P Q, pair (φ P) (φ Q) = N * pair P Q :=
  canon_of_binForms hd hd' φ hN hf hg hr (resultant_reflect_ne_zero N hr) hφ

/-- **The same with `IsCoprime f g` and one of degree exactly `d`.** -/
theorem canon_of_binForms_coprime {A B A' B' : ℤ} (hd : negCubicDiscr A B ≠ 0) (hd' : negCubicDiscr A' B' ≠ 0)
    (φ : ShortWeierstrassPoint A B →+ ShortWeierstrassPoint A' B') {N : ℕ} (hN : N ≠ 0) {f g : Polynomial ℚ}
    (hf : f.natDegree ≤ N) (hg : g.natDegree ≤ N) (hc : IsCoprime f g) (hdeg : f.natDegree = N ∨ g.natDegree = N)
    (hφ : ∀ P, ∃ c : ℚ, c ≠ 0 ∧ (fun j => (![binForm N f, binForm N g] j).eval P.xRep) = c • (φ P).xRep) :
    (∀ P, canon (φ P) = N * canon P) ∧ ∀ P Q, pair (φ P) (φ Q) = N * pair P Q :=
  (canon_of_binForms' hd hd' φ hN hf hg (resultant_ne_zero_of_isCoprime hc hf hg hdeg) hφ).2

end CanonForms'

/-! ## The 2-isogeny on coordinates -/

section Coords

open WeierstrassCurve WeierstrassCurve.Affine RH.MordellWeil Alpoge.Corollaries

theorem some_congr {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve.Affine F} {x y x' y' : F}
    {h : W.Nonsingular x y} {h' : W.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst hx hy; rfl

theorem ptCast_some {F : Type*} [Field F] [DecidableEq F] {W W' : WeierstrassCurve F} (e : W = W') {x y : F}
    (h : W.toAffine.Nonsingular x y) : ∃ h' : W'.toAffine.Nonsingular x y, ptCast e (.some x y h) = .some x y h' := by
  subst e; exact ⟨h, rfl⟩

theorem vcHom_some {F : Type*} [Field F] [DecidableEq F] {C : VariableChange F} {W V : WeierstrassCurve.Affine F}
    (e : C • W = V) {x y : F} (h : V.Nonsingular x y) :
    ∃ h', vcHom e (.some x y h) = .some (vcX C x) (vcY C x y) h' := by
  subst e; exact ⟨_, rfl⟩

theorem short_equation {A B : ℤ} {x y : ℚ} (h : (shortWeierstrass A B).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + (A : ℚ) * x + B := by
  have := (Affine.equation_iff _ _).mp h.1
  simp only [shortWeierstrass] at this
  linear_combination this

theorem short_negY (A B : ℤ) (x y : ℚ) : (shortWeierstrass A B).toAffine.negY x y = -y := by
  simp [Affine.negY, shortWeierstrass]

theorem velu2Hom_apply {A B a : ℤ} (h : a ^ 3 + A * a + B = 0) (hd : negCubicDiscr A B ≠ 0)
    (P : ShortWeierstrassPoint A B) :
    velu2Hom h hd P = ptCast (velu2_quotient A B a)
      (veluPointMap2 two_ne_zero (velu2_equation h) (velu2_gy A B a) (velu2_Δ h hd) P) := by
  have := isElliptic_shortWeierstrass hd
  have hs := Classical.choose_spec (exists_addMonoidHom_coe_eq_veluPointMap2
    (shortWeierstrass A B) two_ne_zero (velu2_equation h) (velu2_gy A B a) (velu2_Δ h hd))
  simp only [velu2Hom, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [hs]

theorem velu2Hom_some_eq {A B a : ℤ} (h : a ^ 3 + A * a + B = 0) (hd : negCubicDiscr A B ≠ 0) {x y : ℚ}
    (hxy : (shortWeierstrass A B).toAffine.Nonsingular x y) (hx : x = a) : velu2Hom h hd (.some x y hxy) = 0 := by
  rw [velu2Hom_apply, veluPointMap2_some_of_eq _ _ _ _ hxy hx]
  exact map_zero _

/-- **The 2-isogeny in coordinates**: `(x, y) ↦ (x + g/(x − a), y − g y/(x − a)²)`, `g = 3a² + A`. -/
theorem velu2Hom_some_ne {A B a : ℤ} (h : a ^ 3 + A * a + B = 0) (hd : negCubicDiscr A B ≠ 0) {x y : ℚ}
    (hxy : (shortWeierstrass A B).toAffine.Nonsingular x y) (hx : x ≠ a) :
    ∃ h', velu2Hom h hd (.some x y hxy) =
      .some (x + ((3 * a ^ 2 + A : ℤ) : ℚ) / (x - a)) (y - ((3 * a ^ 2 + A : ℤ) : ℚ) * y / (x - a) ^ 2) h' := by
  rw [velu2Hom_apply, veluPointMap2_some_of_ne _ _ _ _ hxy hx]
  obtain ⟨h₁, e₁⟩ := ptCast_some (velu2_quotient A B a)
    (velu2_map_nonsingular two_ne_zero hxy.1 (velu2_equation h) (velu2_gy A B a) hx (velu2_Δ h hd))
  have ex : (shortWeierstrass A B).velu2X (a : ℚ) 0 x = x + ((3 * a ^ 2 + A : ℤ) : ℚ) / (x - a) := by
    rw [velu2X, velu2_gx]
  have ey : (shortWeierstrass A B).velu2Y (a : ℚ) 0 x y = y - ((3 * a ^ 2 + A : ℤ) : ℚ) * y / (x - a) ^ 2 := by
    rw [velu2Y, velu2_gx]; simp [shortWeierstrass]
  exact ⟨by rw [← ex, ← ey]; exact h₁, e₁.trans (some_congr ex ey)⟩

end Coords

/-! ## The dual 2-isogeny, exactly -/

section Dual

open WeierstrassCurve WeierstrassCurve.Affine RH.MordellWeil Alpoge.Corollaries

/-- `(x, y) ↦ (x/4, y/8)`. -/
noncomputable def C16 : VariableChange ℚ := ⟨Units.mk0 (1 / 2) (by norm_num), 0, 0, 0⟩

theorem C16_smul (A B : ℤ) : C16 • shortWeierstrass A B = shortWeierstrass (16 * A) (64 * B) := by
  ext <;> simp [C16, shortWeierstrass, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆]
  all_goals norm_num [mul_comm]

theorem C16_vcX (x : ℚ) : Affine.vcX C16 x = x / 4 := by simp [Affine.vcX, C16]; ring
theorem C16_vcY (x y : ℚ) : Affine.vcY C16 x y = y / 8 := by simp [Affine.vcY, C16]; ring

theorem velu2_root2 {A B a : ℤ} (h : a ^ 3 + A * a + B = 0) :
    (-2 * a) ^ 3 + velu2A A a * (-2 * a) + velu2B A B a = 0 := by
  have hB : B = -a ^ 3 - A * a := by linarith
  subst hB; simp only [velu2A, velu2B]; ring

theorem velu2_e16 {A B a : ℤ} (h : a ^ 3 + A * a + B = 0) :
    shortWeierstrass (velu2A (velu2A A a) (-2 * a)) (velu2B (velu2A A a) (velu2B A B a) (-2 * a)) =
      shortWeierstrass (16 * A) (64 * B) := by
  have hB : B = -a ^ 3 - A * a := by linarith
  subst hB
  congr 1 <;> simp only [velu2A, velu2B] <;> ring

/-- **The dual 2-isogeny** `E_{A',B'}(ℚ) → E_{A,B}(ℚ)`: Vélu at `(−2a, 0)`, then `(x, y) ↦ (x/4, y/8)`. -/
noncomputable def velu2Dual {A B a : ℤ} (h : a ^ 3 + A * a + B = 0) (hd : negCubicDiscr A B ≠ 0) :
    ShortWeierstrassPoint (velu2A A a) (velu2B A B a) →+ ShortWeierstrassPoint A B :=
  (vcHom (C16_smul A B)).comp ((ptCast (velu2_e16 h)).comp (velu2Hom (velu2_root2 h) (velu2_disc_ne h hd).1))

/-- The composite `x`-map is the doubling `x`-map. -/
theorem dbl_x {x y a A g g₁ c : ℚ} (hg : g = 3 * a ^ 2 + A) (hg₁ : g₁ = -3 * a ^ 2 - 4 * A) (hc : c = -2 * a)
    (hE : y ^ 2 = x ^ 3 + A * x + (-a ^ 3 - A * a)) (hx : x - a ≠ 0) (hq : x + g / (x - a) - c ≠ 0) :
    (x + g / (x - a) + g₁ / (x + g / (x - a) - c)) / 4 = ((3 * x ^ 2 + A) / (2 * y)) ^ 2 - 2 * x := by
  subst hg hg₁ hc
  have e : x + (3 * a ^ 2 + A) / (x - a) - (-2 * a) = (x ^ 2 + a * x + a ^ 2 + A) / (x - a) := by
    field_simp; ring
  have hy2 : y ^ 2 = (x - a) * (x ^ 2 + a * x + a ^ 2 + A) := by rw [hE]; ring
  rw [e] at hq ⊢
  generalize hD : x ^ 2 + a * x + a ^ 2 + A = D at *
  have hD0 : D ≠ 0 := by intro h0; apply hq; rw [h0, zero_div]
  rw [div_pow, mul_pow, hy2]
  field_simp
  rw [← hD]; ring

/-- The composite `y`-map is the doubling `y`-map. -/
theorem dbl_y {x y a A g g₁ c : ℚ} (hg : g = 3 * a ^ 2 + A) (hg₁ : g₁ = -3 * a ^ 2 - 4 * A) (hc : c = -2 * a)
    (hE : y ^ 2 = x ^ 3 + A * x + (-a ^ 3 - A * a)) (hx : x - a ≠ 0) (hy : y ≠ 0) (hq : x + g / (x - a) - c ≠ 0) :
    (y - g * y / (x - a) ^ 2 - g₁ * (y - g * y / (x - a) ^ 2) / (x + g / (x - a) - c) ^ 2) / 8 =
      -(((3 * x ^ 2 + A) / (2 * y)) * ((((3 * x ^ 2 + A) / (2 * y)) ^ 2 - 2 * x) - x) + y) := by
  subst hg hg₁ hc
  have e : x + (3 * a ^ 2 + A) / (x - a) - (-2 * a) = (x ^ 2 + a * x + a ^ 2 + A) / (x - a) := by
    field_simp; ring
  have hy2 : y ^ 2 = (x - a) * (x ^ 2 + a * x + a ^ 2 + A) := by rw [hE]; ring
  rw [e] at hq ⊢
  generalize hD : x ^ 2 + a * x + a ^ 2 + A = D at *
  have hD0 : D ≠ 0 := by intro h0; apply hq; rw [h0, zero_div]
  rw [div_pow (3 * x ^ 2 + A), mul_pow, hy2]
  have hl : (3 * x ^ 2 + A) / (2 * y) = (3 * x ^ 2 + A) * y / (2 * ((x - a) * D)) := by
    rw [← hy2]; field_simp
  rw [hl]
  field_simp
  rw [← hD]
  ring

/-- **`ψ ∘ φ = [2]`** on `E_{A,B}(ℚ)`, for every curve of the family with a rational root `a`. -/
theorem velu2Dual_comp {A B a : ℤ} (h : a ^ 3 + A * a + B = 0) (hd : negCubicDiscr A B ≠ 0)
    (P : ShortWeierstrassPoint A B) : velu2Dual h hd (velu2Hom h hd P) = (2 : ℤ) • P := by
  have hB : (B : ℚ) = -(a : ℚ) ^ 3 - A * a := by
    have : ((a ^ 3 + A * a + B : ℤ) : ℚ) = 0 := by rw [h]; simp
    push_cast at this; linarith
  rw [two_zsmul]
  cases P with
  | zero => show velu2Dual h hd (velu2Hom h hd 0) = 0 + 0; simp
  | some x y hxy =>
    have hE := short_equation hxy
    rw [hB] at hE
    by_cases hx : x = a
    · rw [velu2Hom_some_eq h hd hxy hx, map_zero]
      have hy : y = 0 := by
        subst hx; have : y ^ 2 = 0 := by rw [hE]; ring
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      exact (Point.add_self_of_Y_eq (by rw [short_negY, hy, neg_zero])).symm
    · have hx' : x - a ≠ 0 := sub_ne_zero.mpr hx
      obtain ⟨h1, e1⟩ := velu2Hom_some_ne h hd hxy hx
      simp only [velu2Dual, AddMonoidHom.coe_comp, Function.comp_apply]
      rw [e1]
      set X := x + ((3 * a ^ 2 + A : ℤ) : ℚ) / (x - a) with hXdef
      set Y := y - ((3 * a ^ 2 + A : ℤ) : ℚ) * y / (x - a) ^ 2 with hYdef
      have hDx : X - ((-2 * a : ℤ) : ℚ) = (x ^ 2 + a * x + a ^ 2 + A) / (x - a) := by
        rw [hXdef]; push_cast; field_simp; ring
      have hy2 : y ^ 2 = (x - a) * (x ^ 2 + a * x + a ^ 2 + A) := by rw [hE]; ring
      by_cases hX : X = ((-2 * a : ℤ) : ℚ)
      · rw [velu2Hom_some_eq (velu2_root2 h) (velu2_disc_ne h hd).1 h1 hX, map_zero, map_zero]
        have hD : x ^ 2 + a * x + a ^ 2 + A = 0 := by
          have : (x ^ 2 + a * x + a ^ 2 + A) / (x - a) = 0 := by rw [← hDx, hX, sub_self]
          rcases div_eq_zero_iff.mp this with h0 | h0
          · exact h0
          · exact absurd h0 hx'
        have hy : y = 0 := by
          have : y ^ 2 = 0 := by rw [hy2, hD, mul_zero]
          exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
        exact (Point.add_self_of_Y_eq (by rw [short_negY, hy, neg_zero])).symm
      · obtain ⟨h2, e2⟩ := velu2Hom_some_ne (velu2_root2 h) (velu2_disc_ne h hd).1 h1 hX
        rw [e2]
        obtain ⟨h3, e3⟩ := ptCast_some (velu2_e16 h) h2
        rw [e3]
        obtain ⟨h4, e4⟩ := vcHom_some (C16_smul A B) h3
        rw [e4]
        have hq : X - ((-2 * a : ℤ) : ℚ) ≠ 0 := sub_ne_zero.mpr hX
        have hy : y ≠ 0 := by
          intro hy0
          have hD : x ^ 2 + a * x + a ^ 2 + A = 0 := by
            have : (x - a) * (x ^ 2 + a * x + a ^ 2 + A) = 0 := by rw [← hy2, hy0]; ring
            exact (mul_eq_zero.mp this).resolve_left hx'
          apply hq; rw [hDx, hD, zero_div]
        have hyn : y ≠ (shortWeierstrass A B).toAffine.negY x y := by
          rw [short_negY]; intro h0; apply hy; linarith
        rw [Point.add_self_of_Y_ne hyn]
        have hsl : (shortWeierstrass A B).toAffine.slope x x y y = (3 * x ^ 2 + A) / (2 * y) := by
          rw [Affine.slope_of_Y_ne rfl hyn, short_negY]
          simp only [shortWeierstrass]
          congr 1 <;> ring
        have hg₁ : ((3 * (-2 * a) ^ 2 + velu2A A a : ℤ) : ℚ) = -3 * (a : ℚ) ^ 2 - 4 * A := by
          simp only [velu2A]; push_cast; ring
        have kx := dbl_x (g := ((3 * a ^ 2 + A : ℤ) : ℚ)) (c := ((-2 * a : ℤ) : ℚ)) (by push_cast; ring) hg₁
          (by push_cast; ring) hE hx' hq
        have ky := dbl_y (g := ((3 * a ^ 2 + A : ℤ) : ℚ)) (c := ((-2 * a : ℤ) : ℚ)) (by push_cast; ring) hg₁
          (by push_cast; ring) hE hx' hy hq
        apply some_congr
        · rw [C16_vcX, Affine.addX, hsl]
          simp only [shortWeierstrass]
          linear_combination kx
        · rw [C16_vcY, Affine.addY, Affine.negAddY, Affine.addX, hsl, short_negY]
          simp only [shortWeierstrass]
          linear_combination ky

end Dual

section DualExact

open WeierstrassCurve WeierstrassCurve.Affine RH.MordellWeil Alpoge.Corollaries

/-- **Scaling equivariance**: Vélu at `a` after `(x, y) ↦ (x/4, y/8)` is `(x, y) ↦ (x/4, y/8)` after Vélu at `4a`. -/
theorem velu2Hom_equivariant {A B a : ℤ} (h : a ^ 3 + A * a + B = 0) (hd : negCubicDiscr A B ≠ 0)
    (R : ShortWeierstrassPoint (velu2A (velu2A A a) (-2 * a)) (velu2B (velu2A A a) (velu2B A B a) (-2 * a))) :
    velu2Hom h hd (vcHom (C16_smul A B) (ptCast (velu2_e16 h) R)) =
      velu2Dual (velu2_root2 h) (velu2_disc_ne h hd).1 R := by
  simp only [velu2Dual, AddMonoidHom.coe_comp, Function.comp_apply]
  cases R with
  | zero =>
    rw [show (Point.zero : ShortWeierstrassPoint (velu2A (velu2A A a) (-2 * a))
      (velu2B (velu2A A a) (velu2B A B a) (-2 * a))) = 0 from rfl]
    simp only [map_zero]
  | some x y hR =>
    obtain ⟨h3, e3⟩ := ptCast_some (velu2_e16 h) hR
    obtain ⟨h4, e4⟩ := vcHom_some (C16_smul A B) h3
    rw [e3, e4]
    have hc₂ : ((-2 * (-2 * a) : ℤ) : ℚ) = 4 * a := by push_cast; ring
    by_cases hx : x = ((-2 * (-2 * a) : ℤ) : ℚ)
    · rw [velu2Hom_some_eq (velu2_root2 (velu2_root2 h)) (velu2_disc_ne (velu2_root2 h) (velu2_disc_ne h hd).1).1 hR hx, map_zero, map_zero]
      apply velu2Hom_some_eq
      rw [C16_vcX, hx, hc₂]; ring
    · have hx4 : Affine.vcX C16 x ≠ a := by
        rw [C16_vcX]; intro h0; apply hx; rw [hc₂]; linarith
      obtain ⟨h5, e5⟩ := velu2Hom_some_ne h hd h4 hx4
      obtain ⟨h6, e6⟩ := velu2Hom_some_ne (velu2_root2 (velu2_root2 h)) (velu2_disc_ne (velu2_root2 h) (velu2_disc_ne h hd).1).1 hR hx
      rw [e5, e6]
      obtain ⟨h7, e7⟩ := ptCast_some (velu2_e16 (velu2_root2 h)) h6
      rw [e7]
      obtain ⟨h8, e8⟩ := vcHom_some (C16_smul (velu2A A a) (velu2B A B a)) h7
      rw [e8]
      have hd0 : x - ((-2 * (-2 * a) : ℤ) : ℚ) ≠ 0 := sub_ne_zero.mpr hx
      rw [hc₂] at hd0
      have hd1 : x / 4 - a ≠ 0 := by intro h0; apply hd0; linarith
      have hg₂ : ((3 * (-2 * (-2 * a)) ^ 2 + velu2A (velu2A A a) (-2 * a) : ℤ) : ℚ) = 16 * (3 * (a : ℚ) ^ 2 + A) := by
        simp only [velu2A]; push_cast; ring
      apply some_congr
      · rw [C16_vcX, C16_vcX, hg₂, hc₂]; push_cast
        field_simp; ring
      · rw [C16_vcY, C16_vcY, C16_vcX, hg₂, hc₂]; push_cast
        field_simp; ring

/-- **`IsDualPair velu2Hom velu2Dual 2`**, exactly. -/
theorem velu2_isDualPair {A B a : ℤ} (h : a ^ 3 + A * a + B = 0) (hd : negCubicDiscr A B ≠ 0) :
    AddMonoidHom.IsDualPair (velu2Hom h hd) (velu2Dual h hd) 2 := by
  refine ⟨velu2Dual_comp h hd, fun Q => ?_⟩
  have e : velu2Hom h hd (velu2Dual h hd Q) =
      velu2Dual (velu2_root2 h) (velu2_disc_ne h hd).1 (velu2Hom (velu2_root2 h) (velu2_disc_ne h hd).1 Q) := by
    rw [← velu2Hom_equivariant]; rfl
  rw [e, velu2Dual_comp]

/-- **The 2-isogeny and its dual on `canon`, with no hypothesis.** -/
theorem velu2_canon_dual {A B a : ℤ} (h : a ^ 3 + A * a + B = 0) (hd : negCubicDiscr A B ≠ 0) :
    AddMonoidHom.IsDualPair (velu2Hom h hd) (velu2Dual h hd) 2 ∧
      (∀ P, canon (velu2Hom h hd P) = 2 * canon P) ∧ (∀ P Q, pair (velu2Hom h hd P) (velu2Hom h hd Q) = 2 * pair P Q) ∧
      (∀ P Q, pair (velu2Hom h hd P) Q = pair P (velu2Dual h hd Q)) ∧ ∀ Q, canon (velu2Dual h hd Q) = 2 * canon Q := by
  obtain ⟨hd', ⟨C, hC⟩, -⟩ := velu2_canon h hd
  have := canon_isog_of_bound hd hd' (velu2_isDualPair h hd) two_ne_zero C (fun P => by simpa using hC P)
  simp only [Int.cast_ofNat] at this
  exact ⟨velu2_isDualPair h hd, this⟩

/-- **The kernel of the 2-isogeny is `{0, (a, 0)}`.** -/
theorem velu2_ker {A B a : ℤ} (h : a ^ 3 + A * a + B = 0) (hd : negCubicDiscr A B ≠ 0)
    (hns : (shortWeierstrass A B).toAffine.Nonsingular (a : ℚ) 0) :
    ((velu2Hom h hd).ker : Set (ShortWeierstrassPoint A B)) = {0, .some _ _ hns} := by
  have hB : (B : ℚ) = -(a : ℚ) ^ 3 - A * a := by
    have : ((a ^ 3 + A * a + B : ℤ) : ℚ) = 0 := by rw [h]; simp
    push_cast at this; linarith
  ext P
  simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases P with
  | zero => exact iff_of_true (map_zero _) (Or.inl rfl)
  | some x y hxy =>
    by_cases hx : x = a
    · have hy : y = 0 := by
        have hE := short_equation hxy
        rw [hB, hx] at hE
        have : y ^ 2 = 0 := by rw [hE]; ring
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      simp only [velu2Hom_some_eq h hd hxy hx, true_iff]
      exact Or.inr (some_congr hx hy)
    · obtain ⟨h1, e1⟩ := velu2Hom_some_ne h hd hxy hx
      rw [e1]
      refine ⟨fun h0 => absurd h0 (by simp), ?_⟩
      rintro (h0 | h0)
      · exact absurd h0 (by simp)
      · injection h0 with hxa; exact absurd hxa hx

/-- **`#ker φ = 2`**, the degree of its `x`-map `velu2Forms` (`[X² − aXZ + gZ² : XZ − aZ²]`). -/
theorem velu2_natCard_ker {A B a : ℤ} (h : a ^ 3 + A * a + B = 0) (hd : negCubicDiscr A B ≠ 0) :
    Nat.card (velu2Hom h hd).ker = 2 ∧ ∀ j, (velu2Forms (a : ℚ) ((3 * a ^ 2 + A : ℤ) : ℚ) j).IsHomogeneous 2 := by
  have := isElliptic_shortWeierstrass hd
  have hns : (shortWeierstrass A B).toAffine.Nonsingular (a : ℚ) 0 :=
    ((shortWeierstrass A B).toAffine.equation_iff_nonsingular).mp (velu2_equation h)
  refine ⟨?_, velu2Forms_hom _ _⟩
  rw [← SetLike.coe_sort_coe, velu2_ker h hd hns, Nat.card_coe_set_eq,
    Set.ncard_pair (by simp)]

end DualExact

/-! ## The degree form, by algebra -/

section DegreeAlgebra

variable {G : Type*} [AddCommGroup G]

/-- **`IsDualPair (a + bα) (a + bσ) (a² + tab + nb²)`** from `α + σ = [t]` and `IsDualPair α σ n`, by algebra. -/
theorem isDualPair_linear {α σ : G →+ G} {t n : ℤ} (hd : AddMonoidHom.IsDualPair α σ n)
    (htr : α + σ = t • AddMonoidHom.id G) (a b : ℤ) :
    AddMonoidHom.IsDualPair (a • AddMonoidHom.id G + b • α) (a • AddMonoidHom.id G + b • σ)
      (a ^ 2 + t * a * b + n * b ^ 2) := by
  have hs : ∀ P, α P + σ P = t • P := fun P => by
    have := DFunLike.congr_fun htr P
    simpa using this
  refine ⟨fun P => ?_, fun Q => ?_⟩
  · simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply, map_add, map_zsmul]
    have h1 : σ P = t • P - α P := by rw [← hs P]; abel
    rw [h1, hd.comp_left P]
    module
  · simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply, map_add, map_zsmul]
    have h1 : α Q = t • Q - σ Q := by rw [← hs Q]; abel
    rw [h1, hd.comp_right Q]
    module

/-- **The `n` of a dual pair with a fixed dual is unique** on a group of unbounded exponent. -/
theorem isDualPair_unique {H : Type*} [AddCommGroup H] {φ : G →+ H} {ψ : H →+ G} {n n' : ℤ}
    (h1 : AddMonoidHom.IsDualPair φ ψ n) (h2 : AddMonoidHom.IsDualPair φ ψ n')
    (hG : ∀ k : ℤ, k ≠ 0 → ∃ P : G, k • P ≠ 0) : n = n' := by
  by_contra hne
  obtain ⟨P, hP⟩ := hG (n - n') (sub_ne_zero.mpr hne)
  apply hP
  rw [sub_smul, ← h1.comp_left, ← h2.comp_left, sub_self]

end DegreeAlgebra

section DegreeEnd

open WeierstrassCurve WeierstrassCurve.Affine AlgebraicCurve

/-- **For an isogeny endomorphism `α`** with its own trace `t`, dual `σ` and degree `n` (`endDatum_degree_adjoint`):
`IsDualPair (a + bα) (a + bσ) (a² + tab + nb²)`; and for a datum `D'` with `pointEnd D' = a + bα` whose degree is the `n`
of a dual pair with that dual, on a group of unbounded exponent, `deg D' = a² + tab + nb²`. -/
theorem endDatum_linear_dual {F : Type*} [Field F] [DecidableEq F] [IsAlgClosed F] [CharZero F]
    {W : WeierstrassCurve.Affine F} [W.IsElliptic]
    [GenusOnePlaceGate W] [GenusOnePlaceGate.IsCentred W] [AbelTheorem W]
    (hNs : ∀ D : IsogenyEndDatum W, NormFormulaAlong F D.ι D.hfin) (D : IsogenyEndDatum W) :
    ∃ t : ℤ, ∃ α σ : W.Point →+ W.Point, α = D.pointEnd (hNs D) ∧ α + σ = t • AddMonoidHom.id W.Point ∧
      AddMonoidHom.IsDualPair α σ (finrankAlong F D.ι : ℤ) ∧ ∀ a b : ℤ,
      AddMonoidHom.IsDualPair (a • AddMonoidHom.id W.Point + b • α) (a • AddMonoidHom.id W.Point + b • σ)
        (a ^ 2 + t * a * b + (finrankAlong F D.ι : ℤ) * b ^ 2) ∧
      ∀ D' : IsogenyEndDatum W,
        (a • AddMonoidHom.id W.Point + b • α) = D'.pointEnd (hNs D') →
        AddMonoidHom.IsDualPair (D'.pointEnd (hNs D')) (a • AddMonoidHom.id W.Point + b • σ)
          (finrankAlong F D'.ι : ℤ) →
        (∀ k : ℤ, k ≠ 0 → ∃ P : W.Point, k • P ≠ 0) →
        (finrankAlong F D'.ι : ℤ) = a ^ 2 + t * a * b + (finrankAlong F D.ι : ℤ) * b ^ 2 := by
  obtain ⟨σ, -, t, hdp, htr, -, -, -⟩ := endDatum_degree_adjoint hNs D
  refine ⟨t, D.pointEnd (hNs D), σ, rfl, htr, hdp, fun a b => ⟨isDualPair_linear hdp htr a b,
    fun D' hD' hdual hG => ?_⟩⟩
  have hl := isDualPair_linear hdp htr a b
  rw [hD'] at hl
  exact isDualPair_unique hdual hl hG

open RH.MordellWeil Alpoge.Corollaries in
/-- **Over `ℚ`, on the family, the multiplication maps:** `[m]` is its own dual of degree `m²` and
`canon (m • P) = m² canon P` (`mulBy_isDualPair`, `canon_zsmul`). -/
theorem canon_endo_mulBy {A B : ℤ} (hd : negCubicDiscr A B ≠ 0) (m : ℤ) :
    AddMonoidHom.IsDualPair (zsmulAddGroupHom (α := ShortWeierstrassPoint A B) m) (zsmulAddGroupHom m) (m ^ 2) ∧
      ∀ P : ShortWeierstrassPoint A B, canon (m • P) = (m : ℝ) ^ 2 * canon P :=
  ⟨mulBy_isDualPair m, fun P => canon_zsmul hd P m⟩

end DegreeEnd

end RH.PlaneJoins

#print axioms RH.PlaneJoins.sylvester_reflect
#print axioms RH.PlaneJoins.resultant_reflect
#print axioms RH.PlaneJoins.resultant_reflect_ne_zero
#print axioms RH.PlaneJoins.resultant_ne_zero_of_isCoprime
#print axioms RH.PlaneJoins.abs_logHeight_binForms_sub_le'
#print axioms RH.PlaneJoins.canon_of_binForms'
#print axioms RH.PlaneJoins.canon_of_binForms_coprime
#print axioms RH.PlaneJoins.some_congr
#print axioms RH.PlaneJoins.ptCast_some
#print axioms RH.PlaneJoins.vcHom_some
#print axioms RH.PlaneJoins.short_equation
#print axioms RH.PlaneJoins.short_negY
#print axioms RH.PlaneJoins.velu2Hom_apply
#print axioms RH.PlaneJoins.velu2Hom_some_eq
#print axioms RH.PlaneJoins.velu2Hom_some_ne
#print axioms RH.PlaneJoins.C16_smul
#print axioms RH.PlaneJoins.C16_vcX
#print axioms RH.PlaneJoins.C16_vcY
#print axioms RH.PlaneJoins.velu2_root2
#print axioms RH.PlaneJoins.velu2_e16
#print axioms RH.PlaneJoins.dbl_x
#print axioms RH.PlaneJoins.dbl_y
#print axioms RH.PlaneJoins.velu2Dual_comp
#print axioms RH.PlaneJoins.velu2Hom_equivariant
#print axioms RH.PlaneJoins.velu2_isDualPair
#print axioms RH.PlaneJoins.velu2_canon_dual
#print axioms RH.PlaneJoins.velu2_ker
#print axioms RH.PlaneJoins.velu2_natCard_ker
#print axioms RH.PlaneJoins.isDualPair_linear
#print axioms RH.PlaneJoins.isDualPair_unique
#print axioms RH.PlaneJoins.endDatum_linear_dual
#print axioms RH.PlaneJoins.canon_endo_mulBy
