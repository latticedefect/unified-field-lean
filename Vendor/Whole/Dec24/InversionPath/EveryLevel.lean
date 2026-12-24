import Vendor.FLT.Theorems.Thm_ModularCurve_mem_ssJSet_of_mem_roots_fibrePoly
import Vendor.FLT.Theorems.Thm_ModularCurve_ModularPolynomialData_phi_eq_phiTwo
import Vendor.FLT.Theorems.Thm_ModularCurve_exists_modularPolynomialData_evalSymm
import Vendor.FLT.Theorems.Thm_ModularCurve_ssJSetHasse_eq_image_legendreJ
import Vendor.FLT.Theorems.Thm_ModularCurve_ssJSet_eq_ssJSetHasse
import Vendor.Whole.Dec24.InversionPath.ArithJoin

/-!
# The sheet swap and the Frey curve at every level

`SheetStep.lean` proves the sheet swap is a step of the supersingular graph at 167, on fifteen listed `j`-invariants.
The FLT tree has the same step with no level: in an algebraically closed field of characteristic `q`, a root of the
fibre of the `ℓ`-th modular polynomial at a supersingular `j` is supersingular, and at `ℓ = 2` that polynomial is the
explicit `phiTwo`. This file joins those to the sheet swap's `phi2`:

* `fibrePoly_phiTwo_eval`: the fibre of `phiTwo` at `j`, evaluated at `y`, is `RH.SheetSwap.phi2 j y`;
* `ss_of_phi2`: in characteristic `q ≠ 2`, `phi2 j y = 0` carries a supersingular `j` to a supersingular `y`;
* `sheet_swap_ss_iff`: the time torus at `x` is supersingular exactly when its sheet-swap quotient is;
* `frey_ss_iff_time_torus`: the Frey curve of `A`, `B` is supersingular exactly when the time torus at the modulus
  `−B/A` is;
* `ss_cells_are_frey`: the supersingular `j`-invariants in characteristic `q` are the `j`-invariants `c₄³/Δ` of the Frey
  curves `E_{1,−t}` at the roots `t` of Deuring's polynomial.

On the proof path: it makes the step from Turok's sheet swap to the supersingular cells a statement at every odd prime,
of which 167 is one.
-/

set_option autoImplicit false

namespace RH.InversionPath

open RH.FreyStitch RH.CMCorners RH.SheetSwap ModularCurve

/-- The level-2 modular polynomial of the FLT tree, with its inner variable at `j` and its outer variable at `y`, is the
sheet swap's `phi2 j y`. It identifies the two forms of `Φ₂` in the tree. -/
theorem fibrePoly_phiTwo_eval {K : Type*} [Field K] (j y : K) :
    (fibrePoly phiTwo j).eval y = phi2 j y := by
  simp only [fibrePoly, phiTwo, phiTwoC2, phiTwoC1, phiTwoC0, phi2, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add,
    Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_neg, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_ofNat]
  ring

/-- `phi2` is symmetric in its two arguments. -/
theorem phi2_symm {K : Type*} [Field K] (X Y : K) : phi2 X Y = phi2 Y X := by
  unfold phi2
  ring

section

variable (q : ℕ) [Fact q.Prime] {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K] [CharP K q]

/-- **`Φ₂` preserves the supersingular set at every level.** In an algebraically closed field of characteristic
`q ≠ 2`, if `j` is supersingular and `phi2 j y = 0` then `y` is supersingular. It is the FLT tree's step along the
modular polynomial, read on the polynomial the sheet swap satisfies. -/
theorem ss_of_phi2 (hq : q ≠ 2) {j y : K} (hj : j ∈ ssJSet q K) (h : phi2 j y = 0) : y ∈ ssJSet q K := by
  obtain ⟨data, -⟩ := exists_modularPolynomialData_evalSymm 2
  have hΦ := data.phi_eq_phiTwo
  have hne : fibrePoly data.Φ j ≠ 0 := by
    unfold fibrePoly
    exact (data.monic.map _).ne_zero
  refine mem_ssJSet_of_mem_roots_fibrePoly q (ℓ := 2) (Ne.symm hq) data hj ?_
  rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, hΦ, fibrePoly_phiTwo_eval]
  exact h

/-- **The sheet swap is a step of the supersingular graph at every level.** In characteristic `q ≠ 2`, for `x ≠ 4`,
the time torus's `jSn x` is supersingular exactly when the sheet-swap quotient's `jTurok x` is. It is
`sheet_swap_brandt_step` without the level. -/
theorem sheet_swap_ss_iff (hq : q ≠ 2) {x : K} (hx : x ≠ 4) : jSn x ∈ ssJSet q K ↔ jTurok x ∈ ssJSet q K :=
  ⟨fun h => ss_of_phi2 q hq h (sheet_quotient_isogenous hx),
    fun h => ss_of_phi2 q hq h (by rw [phi2_symm]; exact sheet_quotient_isogenous hx)⟩

/-- **The Frey curve and its time torus are supersingular together, at every level.** In characteristic `q ≠ 2`, for
an elliptic Frey curve of `A`, `B`: the time torus at the modulus `−B/A` is supersingular exactly when the Frey curve
is. So the triple enters the supersingular graph of every prime through one edge of `T₂`. -/
theorem frey_ss_iff_time_torus (hq : q ≠ 2) {A B : K} [(freyAB A B).IsElliptic] :
    jSn (turokX (-B / A)) ∈ ssJSet q K ↔ (freyAB A B).j ∈ ssJSet q K := by
  obtain ⟨hm0, hm1⟩ := frey_modulus_ne (A := A) (B := B)
  have hx : turokX (-B / A) ≠ 4 := by
    intro h
    have h4 := turokX_sub_four hm0
    rw [h, sub_self] at h4
    have h5 : (-B / A - 1) ^ 2 = 0 := by
      have := h4.symm
      rw [div_eq_zero_iff] at this
      tauto
    exact hm1 (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5))
  rw [frey_j, jLegendre_eq_jTurok hm0 hm1]
  exact sheet_swap_ss_iff q hq hx

/-- **The supersingular cells of every level are Frey curves.** In an algebraically closed field of characteristic
`q ≠ 2`, the supersingular `j`-invariants are exactly the values `c₄³/Δ` of the Frey curves `E_{1,−t}` at the roots `t`
of Deuring's polynomial. It is the FLT tree's description by Legendre's `j`, with Legendre's curve read as the Frey
curve of `1 + (−t) = 1 − t`. -/
theorem ss_cells_are_frey (hq : q ≠ 2) :
    ssJSet q K = (fun t : K => (freyAB (1 : K) (-t)).c₄ ^ 3 / (freyAB (1 : K) (-t)).Δ) ''
      {t | ((Polynomial.deuringPolynomial q).map (Int.castRingHom K)).eval t = 0} := by
  rw [ssJSet_eq_ssJSetHasse q hq K, ssJSetHasse_eq_image_legendreJ q hq K]
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff K q 2] at h'
    exact hq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) Nat.prime_two).1 h')
  have h16 : (16 : K) ≠ 0 := by
    have : (16 : K) = 2 ^ 4 := by norm_num
    rw [this]
    exact pow_ne_zero 4 h2
  have hf : (legendreJ : K → K) = fun t => (freyAB (1 : K) (-t)).c₄ ^ 3 / (freyAB (1 : K) (-t)).Δ := by
    funext t
    rw [freyAB_Δ, freyAB_c₄]
    unfold legendreJ
    by_cases ht : t = 0
    · subst ht; simp
    by_cases ht1 : t = 1
    · subst ht1; simp
    have h1 : t - 1 ≠ 0 := sub_ne_zero.2 ht1
    have h1' : (1 : K) + -t ≠ 0 := fun h => ht1 (by linear_combination -h)
    field_simp
    ring
  rw [hf]

end

end RH.InversionPath
