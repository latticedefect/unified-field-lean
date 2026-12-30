import Vendor.Whole.Dec30.WaveSystem.TrackJ2.Shift

/-!
# Wave system, Track J2, module 3: the Lax–Phillips system of a rational echo

## Hits used

* Module 1: `LaxPhillipsZ`, `LaxPhillipsZ.mem_K`, **`Z_eq`**, **`U_sub_Z_mem_Dp`**, `Z_mem_K`, `K_le_Dp_orth`.
* Module 2: `U`, `Dp`, `Hin`, **`Dp_orth_eq`**, `U_Dp`, `U_symm_Hin`, `geo`, **`U_geo`**, `pair`, **`pair_U_symm`**, `summable_sq`.
* Track H1 (`TrackH1/Truncate.lean`, `Eigen.lean`): the pattern `outRep_Z` (truncated translation) and `eigen_exp` (an
  eigenvector is an exponential), here for the shift on `ℓ²(ℤ)`.
* Mathlib: `Polynomial.aeval`, `Polynomial.induction_on'`, `aeval_monomial`, `eval_monomial`, `Summable.tendsto_cofinite_zero`,
  `Function.Injective.tendsto_cofinite`, `Nat.cofinite_eq_atTop`, `ge_of_tendsto'`.

## The scattering

A rational echo `S = A/B` (`A`, `B` polynomials) acts on incoming profiles as multiplication in the spectral variable, which on
`Hin` is `T = U⁻¹` (`pair_U_symm`). `h = S g` means `B(T) h = A(T) g` (`opP`, a polynomial of the shift). The incoming space of
the system is the set of incoming profiles that the echo keeps incoming:
`D₋ = {h ∈ Hin : ∃ g ∈ Hin, B(T) h = A(T) g}` (**`Dm`**). No inverse of `B(T)` is formed, so poles of `S` in the disc (bound
states) need no separate treatment: they appear as the constraint that `h ∈ Hin` forces on `g` (module 4).

* `opP_Hin`, **`pair_opP`**: `p(T)` keeps `Hin`, and `pair λ (p(T) f) = p(λ̄) · pair λ f` on `Hin`: **pairing with `e_λ` evaluates
  at `λ̄`** (Track H2's `inner_resL_scat_eq`, for polynomials of the shift).
* **`eq_zero_of_opP_pow`**: `(T − w)ᵐ` is injective on `Hin`.
* **`model A B : LaxPhillipsZ Mom`**: `U` the shift, `D₊` the outgoing profiles, `D₋ = Dm A B`.
* `model_mem_K`: `K = Hin ∩ D₋ᗮ`. **`Z_apply_neg`**: on `K`, `(Z x)(n) = x(n − 1)` for `n < 0` and `0` for `n ≥ 0`: `Z` is the
  truncated shift (Track H1's `outRep_Z`).
* **`isEigenZ_iff`**: `λ` is an eigenvalue iff `|λ| < 1` and `e_λ ∈ K`; every eigenvector is a multiple of `e_λ` (Track H1's
  `eigen_exp`). **`isEigenZ_iff_pair`**: iff `|λ| < 1` and `pair λ h = 0` for every `h ∈ D₋` (Track H1's `isEigen_iff_orth`).

What is not here: which `λ` pass the test (module 4).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackJ2

open Polynomial
open scoped InnerProductSpace ComplexConjugate
open RH.GravityLaw.ManyPoints (Mom)

/-- `T = U⁻¹`: on incoming profiles, multiplication by the spectral variable. -/
def T : Mom →L[ℂ] Mom := U.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem T_apply (f : Mom) : T f = U.symm f := rfl

theorem clm_mul_apply (f g : Mom →L[ℂ] Mom) (x : Mom) : (f * g) x = f (g x) := rfl

theorem clm_add_apply (f g : Mom →L[ℂ] Mom) (x : Mom) : (f + g) x = f x + g x := rfl

theorem clm_sub_apply (f g : Mom →L[ℂ] Mom) (x : Mom) : (f - g) x = f x - g x := rfl

/-- A polynomial of the shift, `p(T)`. -/
def opP (p : ℂ[X]) : Mom →L[ℂ] Mom := aeval T p

theorem opP_add (p q : ℂ[X]) : opP (p + q) = opP p + opP q := map_add (aeval T) p q

theorem opP_mul (p q : ℂ[X]) : opP (p * q) = opP p * opP q := map_mul (aeval T) p q

theorem opP_mul_apply (p q : ℂ[X]) (f : Mom) : opP (p * q) f = opP p (opP q f) := by
  rw [opP_mul, clm_mul_apply]

theorem opP_monomial (n : ℕ) (a : ℂ) (f : Mom) : opP (monomial n a) f = a • (T ^ n) f := by
  rw [opP, aeval_monomial]
  rfl

theorem T_pow_Hin (n : ℕ) {f : Mom} (hf : f ∈ Hin) : (T ^ n) f ∈ Hin := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [pow_succ', clm_mul_apply]; exact U_symm_Hin ih

/-- `p(T)` keeps the incoming profiles. -/
theorem opP_Hin (p : ℂ[X]) {f : Mom} (hf : f ∈ Hin) : opP p f ∈ Hin := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [opP_add, clm_add_apply]; exact Hin.add_mem hp hq
  | monomial n a => rw [opP_monomial]; exact Hin.smul_mem a (T_pow_Hin n hf)

/-- `p(T)` commutes with `T`. -/
theorem opP_T (p : ℂ[X]) (f : Mom) : opP p (T f) = T (opP p f) := by
  have e : (aeval T) (X : ℂ[X]) = T := aeval_X T
  have h : opP p * T = T * opP p := by
    calc opP p * T = aeval T (p * X) := by rw [map_mul, e]; rfl
      _ = aeval T (X * p) := by rw [mul_comm]
      _ = T * opP p := by rw [map_mul, e]; rfl
  exact congrArg (fun M : Mom →L[ℂ] Mom => M f) h

section Pair

variable {lam : ℂ} (h : ‖lam‖ < 1)

theorem pair_T_pow (n : ℕ) {f : Mom} (hf : f ∈ Hin) : pair h ((T ^ n) f) = conj lam ^ n * pair h f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', clm_mul_apply, T_apply, pair_U_symm h (T_pow_Hin n hf), ih, pow_succ']
    ring

/-- **Pairing with `e_λ` evaluates at `λ̄`**: `⟪e_λ, p(T) f⟫ = p(λ̄) ⟪e_λ, f⟫` for incoming `f`. -/
theorem pair_opP (p : ℂ[X]) {f : Mom} (hf : f ∈ Hin) : pair h (opP p f) = eval (conj lam) p * pair h f := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [opP_add, clm_add_apply, pair_add, hp, hq, eval_add, add_mul]
  | monomial n a => rw [opP_monomial, pair_smul, pair_T_pow h n hf, eval_monomial, mul_assoc]

end Pair

/-! ## `(T − w)ᵐ` is injective on incoming profiles -/

theorem opP_X_sub_C_apply (w : ℂ) (f : Mom) (n : ℤ) : opP (X - C w) f n = f (n + 1) - w * f n := by
  simp only [opP, map_sub, aeval_X, aeval_C, clm_sub_apply, ContinuousLinearMap.algebraMap_apply, T_apply, lp.coeFn_sub,
    lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, U_symm_apply]

theorem eq_zero_of_opP_X_sub_C {w : ℂ} {f : Mom} (hf : f ∈ Hin) (h0 : opP (X - C w) f = 0) : f = 0 := by
  have key : ∀ n, f (n + 1) = w * f n := fun n => by
    have := congrArg (fun g : Mom => g n) h0
    simp only [opP_X_sub_C_apply, lp.coeFn_zero, Pi.zero_apply] at this
    exact sub_eq_zero.1 this
  refine lp.ext (funext fun n => ?_)
  rw [lp.coeFn_zero, Pi.zero_apply]
  by_cases hw : w = 0
  · have h1 := key (n - 1)
    rwa [hw, zero_mul, sub_add_cancel] at h1
  · rcases le_or_gt 0 n with hn | hn
    · exact hf n hn
    · have hneg : ∀ j : ℕ, f (-1 - j) = 0 := by
        intro j
        induction j with
        | zero =>
          have h1 := key (-1)
          rw [show (-1 : ℤ) + 1 = 0 by norm_num, hf 0 le_rfl] at h1
          simpa using (mul_eq_zero.1 h1.symm).resolve_left hw
        | succ j ih =>
          have h1 := key (-1 - ((j + 1 : ℕ) : ℤ))
          rw [show -1 - ((j + 1 : ℕ) : ℤ) + 1 = -1 - (j : ℤ) by push_cast; ring, ih] at h1
          exact (mul_eq_zero.1 h1.symm).resolve_left hw
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -1 - j := ⟨(-1 - n).toNat, by omega⟩
      exact hneg j

/-- **`(T − w)ᵐ` is injective on `Hin`.** -/
theorem eq_zero_of_opP_pow {w : ℂ} (m : ℕ) {f : Mom} (hf : f ∈ Hin) (h0 : opP ((X - C w) ^ m) f = 0) : f = 0 := by
  induction m with
  | zero => simpa [opP] using h0
  | succ m ih =>
    rw [pow_succ', opP_mul_apply] at h0
    exact ih (eq_zero_of_opP_X_sub_C (opP_Hin _ hf) h0)

/-! ## The system -/

/-- **The incoming space of the echo `S = A/B`**: incoming profiles `h = S g` of incoming `g`, i.e. `B(T) h = A(T) g`. -/
def Dm (A B : ℂ[X]) : Submodule ℂ Mom where
  carrier := {h | h ∈ Hin ∧ ∃ g ∈ Hin, opP B h = opP A g}
  add_mem' := by
    rintro a b ⟨ha, g, hg, hag⟩ ⟨hb, g', hg', hbg'⟩
    exact ⟨Hin.add_mem ha hb, g + g', Hin.add_mem hg hg', by rw [map_add, map_add, hag, hbg']⟩
  zero_mem' := ⟨Hin.zero_mem, 0, Hin.zero_mem, by rw [map_zero, map_zero]⟩
  smul_mem' := by
    rintro c a ⟨ha, g, hg, hag⟩
    exact ⟨Hin.smul_mem c ha, c • g, Hin.smul_mem c hg, by rw [map_smul, map_smul, hag]⟩

theorem mem_Dm {A B : ℂ[X]} {h : Mom} : h ∈ Dm A B ↔ h ∈ Hin ∧ ∃ g ∈ Hin, opP B h = opP A g := Iff.rfl

/-- **The Lax–Phillips system of the echo `S = A/B`**: the shift on the ray's profiles, outgoing profiles `D₊`, and `D₋` the
incoming profiles the echo keeps incoming. -/
def model (A B : ℂ[X]) : LaxPhillipsZ Mom where
  U := U
  Dp := Dp
  Dm := Dm A B
  Dp_closed := Dp_closed
  outgoing _ hx := U_Dp hx
  incoming h hh := by
    obtain ⟨hin, g, hg, hgh⟩ := hh
    refine ⟨U_symm_Hin hin, T g, U_symm_Hin hg, ?_⟩
    show opP B (T h) = opP A (T g)
    rw [opP_T, opP_T, hgh]
  orth := by
    intro d hd
    rw [Submodule.mem_orthogonal]
    intro h hh
    exact inner_eq_zero_symm.1 (Submodule.inner_right_of_mem_orthogonal hd (Hin_le_Dp_orth hh.1))

variable {A B : ℂ[X]}

theorem model_mem_K {x : Mom} : x ∈ (model A B).K ↔ x ∈ Hin ∧ ∀ h ∈ Dm A B, ⟪h, x⟫_ℂ = 0 := by
  rw [LaxPhillipsZ.mem_K]
  show x ∈ Dpᗮ ∧ x ∈ (Dm A B)ᗮ ↔ _
  rw [Dp_orth_eq, Submodule.mem_orthogonal]

theorem K_le_Hin {x : Mom} (hx : x ∈ (model A B).K) : x ∈ Hin := (model_mem_K.1 hx).1

theorem geo_mem_K_iff_pair {lam : ℂ} (h : ‖lam‖ < 1) :
    geo lam h ∈ (model A B).K ↔ ∀ f ∈ Dm A B, pair h f = 0 := by
  rw [model_mem_K]
  exact ⟨fun H f hf => inner_eq_zero_symm.1 (H.2 f hf),
    fun H => ⟨geo_mem_Hin h, fun f hf => inner_eq_zero_symm.1 (H f hf)⟩⟩

/-- **On `K`, `Z` is the truncated shift**: `(Z x)(n) = x(n − 1)` for `n < 0`. -/
theorem Z_apply_neg {x : Mom} (hx : x ∈ (model A B).K) {n : ℤ} (hn : n < 0) : (model A B).Z x n = x (n - 1) := by
  have h0 : (model A B).U x - (model A B).Z x ∈ Dp := (model A B).U_sub_Z_mem_Dp hx
  have h := mem_Dp.1 h0 n hn
  rw [lp.coeFn_sub, Pi.sub_apply, sub_eq_zero] at h
  rw [← h]
  rfl

/-- `(Z x)(n) = 0` for `n ≥ 0`: what reaches the end of the ray is cut off. -/
theorem Z_apply_nonneg (x : Mom) {n : ℤ} (hn : 0 ≤ n) : (model A B).Z x n = 0 :=
  mem_Hin.1 (K_le_Hin ((model A B).Z_mem_K x)) n hn

/-- `Z e_λ = λ e_λ` once `e_λ ∈ K`. -/
theorem Z_geo {lam : ℂ} (h : ‖lam‖ < 1) (hK : geo lam h ∈ (model A B).K) :
    (model A B).Z (geo lam h) = lam • geo lam h := by
  rw [(model A B).Z_eq hK]
  have hP : (model A B).Dp.starProjection ((model A B).U (geo lam h)) = delta 0 := by
    refine Submodule.eq_starProjection_of_mem_orthogonal delta_zero_mem_Dp ?_
    show U (geo lam h) - delta 0 ∈ Dpᗮ
    rw [U_geo, add_sub_cancel_right]
    exact Hin_le_Dp_orth (Hin.smul_mem _ (geo_mem_Hin h))
  rw [hP]
  show U (geo lam h) - delta 0 = _
  rw [U_geo, add_sub_cancel_right]

/-- **The eigenvalues are the `λ` in the open disc with `e_λ ∈ K`**, and every eigenvector is a multiple of `e_λ`. -/
theorem isEigenZ_iff (lam : ℂ) : (model A B).IsEigenZ lam ↔ ∃ h : ‖lam‖ < 1, geo lam h ∈ (model A B).K := by
  constructor
  · rintro ⟨x, hxK, hx0, hx⟩
    have hrec : ∀ n < 0, x (n - 1) = lam * x n := fun n hn => by
      have := congrArg (fun f : Mom => f n) hx
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at this
      rw [← Z_apply_neg hxK hn, this]
    have hxin : x ∈ Hin := K_le_Hin hxK
    have hgeom : ∀ j : ℕ, x (-1 - j) = lam ^ j * x (-1) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show -1 - ((j + 1 : ℕ) : ℤ) = (-1 - (j : ℤ)) - 1 by push_cast; ring, hrec _ (by omega), ih, pow_succ]
        ring
    have hx1 : x (-1) ≠ 0 := by
      intro h1
      apply hx0
      refine lp.ext (funext fun n => ?_)
      rw [lp.coeFn_zero, Pi.zero_apply]
      rcases le_or_gt 0 n with hn | hn
      · exact hxin n hn
      · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -1 - j := ⟨(-1 - n).toNat, by omega⟩
        rw [hgeom, h1, mul_zero]
    have hlam : ‖lam‖ < 1 := by
      by_contra hge
      push Not at hge
      have ht : Filter.Tendsto (fun j : ℕ => ‖x (-1 - j)‖ ^ 2) Filter.atTop (nhds 0) := by
        have h1 := (summable_sq x).tendsto_cofinite_zero
        have hinj : Function.Injective (fun j : ℕ => (-1 - j : ℤ)) := fun a b hab => by simpa using hab
        have h2 := h1.comp hinj.tendsto_cofinite
        rwa [Nat.cofinite_eq_atTop] at h2
      have hle : ∀ j : ℕ, ‖x (-1)‖ ^ 2 ≤ ‖x (-1 - j)‖ ^ 2 := fun j => by
        rw [hgeom, norm_mul, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hge)) 2
      have h3 := ge_of_tendsto' ht hle
      have h4 : ‖x (-1)‖ = 0 := by nlinarith [norm_nonneg (x (-1))]
      exact hx1 (norm_eq_zero.1 h4)
    refine ⟨hlam, ?_⟩
    have hge : geo lam hlam = (x (-1))⁻¹ • x := lp.ext (funext fun n => by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rcases le_or_gt 0 n with hn | hn
      · rw [hxin n hn, mem_Hin.1 (geo_mem_Hin hlam) n hn, mul_zero]
      · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -1 - j := ⟨(-1 - n).toNat, by omega⟩
        rw [hgeom, geo_neg, mul_comm (lam ^ j), ← mul_assoc, inv_mul_cancel₀ hx1, one_mul])
    rw [hge]
    exact Submodule.smul_mem _ _ hxK
  · rintro ⟨h, hK⟩
    exact ⟨geo lam h, hK, geo_ne_zero h, Z_geo h hK⟩

/-- **The eigenvalue test** (Track H1's `isEigen_iff_orth`): `λ` is an eigenvalue iff `|λ| < 1` and `e_λ ⊥ D₋`. -/
theorem isEigenZ_iff_pair (lam : ℂ) :
    (model A B).IsEigenZ lam ↔ ∃ h : ‖lam‖ < 1, ∀ f ∈ Dm A B, pair h f = 0 := by
  rw [isEigenZ_iff]
  exact exists_congr fun h => geo_mem_K_iff_pair h

end RH.WaveSystem.TrackJ2
