import OAI.NumberTheory.RankCircuits.XL.Classic.Cadence
import OAI.NumberTheory.RankCircuits.Arithmetic
import OAI.NumberTheory.RankCircuits.XL.North.Prime
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The twist of a weight-two cusp form by a quadratic character, and the sign of its functional equation

For `f` a cusp form of weight two on `Γ₀(N)` with `f | W(N) = −w f`, and `χ` a primitive Dirichlet character mod `D` with
`χ² = 1` and `N` prime to `D`, the twist

  `f_χ = τ(χ)⁻¹ ∑_{a mod D} χ(a) f | [1, a/D; 0, 1]`

is a cusp form on `Γ₀(N D²)` (`twistCusp`), its q-expansion has coefficients `χ̄(n) aₙ` (`score_twistF`, from the Gauss sum of
a primitive character), and `f_χ | W(N D²) = −w χ(−N) f_χ` (`twistF_fricke`). The two matrix identities behind it, in `GL₂(ℚ)`:

* `[1, a/D; 0, 1] γ = δ [1, a γ₁₁²/D; 0, 1]` with `δ ∈ Γ₀(N)` for `γ ∈ Γ₀(N D²)` (`U_mul_gamma0`);
* `[1, a/D; 0, 1] W(N D²) = W(N) (D·1) [D, −b; −aN, e] [1, b/D; 0, 1]` when `De − abN = 1` (`U_mul_W`).

With OpenAI's `Cadence.fe` (a Fricke relation gives the functional equation of the Mellin transform), a cusp form whose
q-expansion is the Euler data of an elliptic curve `E` completes `L(E, s)` with that sign (`isCompletion_of_cusp`).

Used by name from OpenAI's port (`OAI.NumberTheory.Transcendence.MixedTate.Modular`, `…RankCircuits.XL.Classic`): `Umat`,
`W`, `Zmat`, `qsl`, `factor_qsl`, `slash_U`, `smul_U`, `slash_Z`, `rat_smul_slash`, `qsl_T_zpow`, `T_zpow_mem`, `InvAt`,
`Global`, `Global.bundle`, `fricke`, `Score`, `Cadence.fe`, `Cadence.plain`, `Cadence.completed`, `Atlas.euler`.
From Mathlib: `gaussSum_mulShift_of_isPrimitive`.
-/

set_option autoImplicit false

noncomputable section

open CongruenceSubgroup ModularForm UpperHalfPlane Matrix
open scoped MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Modular OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL
  OAI.NumberTheory.RankCircuits.XL.Classic

namespace RH.CongruentNumber

/-! ## 1. Two matrix identities -/

/-- `[D, −b; −aN, e]`, of determinant `De − abN = 1`. -/
def frickeDelta (N D a b e : ℤ) (h : D * e - a * b * N = 1) : SL(2, ℤ) :=
  ⟨!![D, -b; -(a * N), e], by rw [Matrix.det_fin_two_of]; linear_combination h⟩

theorem frickeDelta_mem {N : ℕ} {D a b e : ℤ} (h : D * e - a * b * N = 1) :
    frickeDelta N D a b e h ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp [frickeDelta]

/-- `[1, a/D; 0, 1] W(N D²) = W(N) (D·1) [D, −b; −aN, e] [1, b/D; 0, 1]` when `De − abN = 1`. -/
theorem U_mul_W {N D : ℕ} (hN : 0 < N) (hD : 0 < D) {a b e : ℤ} (h : D * e - a * b * N = 1) :
    Umat ((a : ℚ) / D) * W (N * D ^ 2) =
      W N * Zmat D * qsl (frickeDelta N D a b e h) * Umat ((b : ℚ) / D) := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hq : (D : ℚ) * e - a * b * N = 1 := by exact_mod_cast h
  apply Units.ext
  simp only [Units.val_mul, val_U, val_W (by positivity : 0 < N * D ^ 2), val_W hN, val_Z hD', val_qsl]
  simp only [frickeDelta, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
  push_cast
  apply congr_two <;> field_simp <;>
    first | ring1 | linear_combination (-(D : ℚ)) * hq | linear_combination (D : ℚ) * hq

/-- For `γ ∈ Γ₀(N D²)`, `[1, a/D; 0, 1] γ = δ [1, a γ₁₁²/D; 0, 1]` with `δ ∈ Γ₀(N)`. -/
theorem U_mul_gamma0 {N D : ℕ} (hD : 0 < D) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (N * D ^ 2)) (a : ℤ) :
    ∃ δ ∈ Gamma0 N, Umat ((a : ℚ) / D) * qsl γ = qsl δ * Umat (((a * γ 1 1 ^ 2 : ℤ) : ℚ) / D) := by
  obtain ⟨m, hm⟩ := gamma0_dvd hγ
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2
    rw [Matrix.det_fin_two] at this
    exact this
  have hc : ((γ 1 0 : ℤ) : ℚ) = N * D ^ 2 * m := by rw [hm]; push_cast; ring
  have hq : ((γ 0 0 : ℤ) : ℚ) * (γ 1 1 : ℤ) - (γ 0 1 : ℤ) * (N * D ^ 2 * m) = 1 := by
    rw [← hc]; exact_mod_cast hdet
  obtain ⟨δ, e, hδ⟩ := factor_qsl (γ 0 0 + a * N * D * m)
    (γ 0 1 - a * γ 1 1 * γ 0 1 * N * D * m - a * (a * γ 1 1 ^ 2) * N * m)
    (N * D ^ 2 * m) (γ 1 1 - N * D * m * (a * γ 1 1 ^ 2))
    (A := Umat ((a : ℚ) / D) * qsl γ) (B := Umat (((a * γ 1 1 ^ 2 : ℤ) : ℚ) / D))
    (by rw [det_mul_qsl, det_U, det_U]) (by
      rw [Units.val_mul, val_U, val_U, val_qsl, Matrix.mul_fin_two, Matrix.mul_fin_two]
      push_cast
      rw [hc]
      apply congr_two <;> field_simp <;> first | ring1 | linear_combination (-(a : ℚ) * (γ 1 1 : ℤ)) * hq)
  refine ⟨δ, ?_, e⟩
  rw [Gamma0_mem]
  have : δ 1 0 = N * D ^ 2 * m := by
    have := congrFun (congrFun hδ 1) 0
    simpa using this
  rw [this]
  push_cast
  simp

/-! ## 2. The twist -/

variable {D : ℕ} [NeZero D] (χ : DirichletCharacter ℂ D)

/-- The twist `f_χ = τ(χ)⁻¹ ∑_{a mod D} χ(a) f | [1, a/D; 0, 1]`. -/
def twistF (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ a : ZMod D, (χ a / gaussSum χ ZMod.stdAddChar) • (f ∣[(2 : ℤ)] Umat ((a.val : ℚ) / D))

theorem qParam_add (z : ℂ) (b : ℝ) :
    Function.Periodic.qParam 1 (z + b) =
      Function.Periodic.qParam 1 z * Complex.exp (2 * Real.pi * Complex.I * b) := by
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
  rw [← Complex.exp_add]; ring_nf

theorem stdAddChar_eq (a : ZMod D) :
    (ZMod.stdAddChar a : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (((a.val : ℚ) / D : ℚ) : ℝ)) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  push_cast
  ring_nf

/-- **The q-expansion of the twist**: coefficients `χ̄(n) aₙ`, by the Gauss sum of a primitive character. -/
theorem score_twistF (hχ : χ.IsPrimitive) (hτ : gaussSum χ ZMod.stdAddChar ≠ 0) {f : ℍ → ℂ} {c : ℕ → ℂ}
    (hf : Score f c) : Score (twistF χ f) (fun n => χ⁻¹ (n : ZMod D) * c n) := by
  intro z
  set τ := gaussSum χ ZMod.stdAddChar
  have hterm (a : ZMod D) : HasSum (fun n : ℕ => (χ a / τ) * (c n * Function.Periodic.qParam 1 z ^ n *
      (ZMod.stdAddChar ((n : ZMod D) * a) : ℂ))) ((χ a / τ) * (f ∣[(2 : ℤ)] Umat ((a.val : ℚ) / D)) z) := by
    refine HasSum.mul_left _ ?_
    rw [slash_U]
    have h := hf (toReal (Umat ((a.val : ℚ) / D)) • z)
    rw [smul_U, show ((((a.val : ℚ) / D : ℚ)) : ℂ) = (((((a.val : ℚ) / D : ℚ)) : ℝ) : ℂ) by push_cast; rfl,
      qParam_add] at h
    have e : (fun n : ℕ => c n * Function.Periodic.qParam 1 z ^ n * (ZMod.stdAddChar ((n : ZMod D) * a) : ℂ)) =
        fun n => c n * (Function.Periodic.qParam 1 z *
          Complex.exp (2 * Real.pi * Complex.I * (((((a.val : ℚ) / D : ℚ)) : ℝ) : ℂ))) ^ n := by
      funext n
      rw [mul_pow, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, stdAddChar_eq]
      ring
    rw [e]; exact h
  have hsum := hasSum_sum (fun a (_ : a ∈ Finset.univ) => hterm a)
  have hval : twistF χ f z = ∑ a : ZMod D, (χ a / τ) * (f ∣[(2 : ℤ)] Umat ((a.val : ℚ) / D)) z := by
    simp [twistF, Finset.sum_apply, smul_eq_mul, τ]
  rw [hval]
  convert hsum using 1
  funext n
  have hg := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ (n : ZMod D)
  simp only [gaussSum, AddChar.mulShift_apply] at hg
  calc χ⁻¹ (n : ZMod D) * c n * Function.Periodic.qParam 1 z ^ n
      = c n * Function.Periodic.qParam 1 z ^ n / τ * (χ⁻¹ (n : ZMod D) * τ) := by field_simp
    _ = c n * Function.Periodic.qParam 1 z ^ n / τ *
          ∑ a : ZMod D, χ a * ZMod.stdAddChar ((n : ZMod D) * a) := by
        rw [hg]; rfl
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring

/-- Integer translations fix a form invariant under `Γ₀(N)`. -/
theorem slash_U_int {N : ℕ} {f : ℍ → ℂ} (hf : InvAt 2 (Gamma0 N) f) (t : ℤ) : f ∣[(2 : ℤ)] Umat t = f := by
  rw [← qsl_T_zpow, slash_qsl]
  exact hf _ (Gamma1_in_Gamma0 N (T_zpow_mem N t))

/-- `f | [1, x/D; 0, 1]` depends on `x` only modulo `D`. -/
theorem slash_U_mod {N : ℕ} {f : ℍ → ℂ} (hf : InvAt 2 (Gamma0 N) f) (x : ℤ) :
    f ∣[(2 : ℤ)] Umat ((x : ℚ) / D) = f ∣[(2 : ℤ)] Umat ((((x : ZMod D).val : ℕ) : ℚ) / D) := by
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have hx : x = ((x : ZMod D).val : ℤ) + D * (x / D) := by
    rw [ZMod.val_intCast]; have := Int.emod_add_ediv_mul x D; linarith
  conv_lhs => rw [hx]
  rw [show ((((x : ZMod D).val : ℤ) + D * (x / D) : ℤ) : ℚ) / D =
      (((x / D : ℤ)) : ℚ) + (((x : ZMod D).val : ℕ) : ℚ) / D by push_cast; field_simp; ring,
    U_add, SlashAction.slash_mul, slash_U_int hf]

/-- **The twist is invariant under `Γ₀(N D²)`** when `χ² = 1`. -/
theorem twistF_slash_gamma0 (hχ2 : χ ^ 2 = 1) {N : ℕ} {f : ℍ → ℂ} (hf : InvAt 2 (Gamma0 N) f)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (N * D ^ 2)) : twistF χ f ∣[(2 : ℤ)] qsl γ = twistF χ f := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2; rw [Matrix.det_fin_two] at this; exact this
  obtain ⟨m, hm⟩ := gamma0_dvd hγ
  have hu : IsUnit ((γ 1 1 : ℤ) : ZMod D) := by
    have : ((γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 : ℤ) : ZMod D) = 1 := by rw [hdet]; simp
    rw [hm] at this
    push_cast at this
    rw [show ((D : ℕ) : ZMod D) = 0 from ZMod.natCast_self D] at this
    refine IsUnit.of_mul_eq_one (b := ((γ 0 0 : ℤ) : ZMod D)) ?_
    rw [mul_comm]; simpa using this
  have hχd : χ ((γ 1 1 : ℤ) : ZMod D) ^ 2 = 1 := by
    rw [← MulChar.pow_apply' χ two_ne_zero, hχ2, MulChar.one_apply hu]
  set w : ZMod D := ((γ 1 1 : ℤ) : ZMod D) ^ 2
  have hw : IsUnit w := hu.pow 2
  have hχw : χ w = 1 := by simp only [w, map_pow, hχd]
  have step (a : ZMod D) :
      ((χ a / gaussSum χ ZMod.stdAddChar) • (f ∣[(2 : ℤ)] Umat ((a.val : ℚ) / D))) ∣[(2 : ℤ)] qsl γ =
      (χ (a * w) / gaussSum χ ZMod.stdAddChar) • (f ∣[(2 : ℤ)] Umat (((a * w).val : ℚ) / D)) := by
    rw [rat_smul_slash (by rw [qsl_det]; exact one_pos), ← SlashAction.slash_mul]
    obtain ⟨δ, hδ, e⟩ := U_mul_gamma0 hD hγ (a.val : ℤ)
    rw [show ((a.val : ℚ)) = (((a.val : ℤ)) : ℚ) by push_cast; rfl, e, SlashAction.slash_mul,
      hf.qsl_slash δ hδ, slash_U_mod hf, map_mul χ, hχw, mul_one]
    congr 3
    push_cast
    simp [w]
  unfold twistF
  rw [SlashAction.sum_slash]
  calc _ = ∑ a : ZMod D, (χ (a * w) / gaussSum χ ZMod.stdAddChar) •
        (f ∣[(2 : ℤ)] Umat (((a * w).val : ℚ) / D)) := Finset.sum_congr rfl fun a _ => step a
    _ = _ := Fintype.sum_equiv (hw.unit.mulRight) _ _ (fun a => rfl)

/-- A sum over `ZMod D` of terms vanishing off the units is a sum over the units. -/
theorem sum_eq_sum_units {M : Type*} [AddCommMonoid M] (g : ZMod D → M) (hg : ∀ a, ¬IsUnit a → g a = 0) :
    ∑ a : ZMod D, g a = ∑ u : (ZMod D)ˣ, g u := by
  classical
  have e : ∑ u : (ZMod D)ˣ, g u =
      ∑ a ∈ Finset.univ.map ⟨((↑) : (ZMod D)ˣ → ZMod D), Units.val_injective⟩, g a := by
    rw [Finset.sum_map]; rfl
  rw [e]
  refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hg a fun hu => ha ?_).symm
  exact Finset.mem_map.2 ⟨hu.unit, Finset.mem_univ _, rfl⟩

/-- One term of the Fricke transform of the twist. -/
theorem slash_UW {N : ℕ} (hN : 0 < N) {f : ℍ → ℂ} (hf : InvAt 2 (Gamma0 N) f) {w : ℂ}
    (hfw : f ∣[(2 : ℤ)] W N = -w • f) (a b : ℤ) (hab : (D : ℤ) ∣ a * b * N + 1) :
    f ∣[(2 : ℤ)] (Umat ((a : ℚ) / D) * W (N * D ^ 2)) = -w • (f ∣[(2 : ℤ)] Umat ((b : ℚ) / D)) := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  obtain ⟨e, he⟩ := hab
  have h : (D : ℤ) * e - a * b * N = 1 := by linarith
  rw [U_mul_W hN hD h, SlashAction.slash_mul, SlashAction.slash_mul, SlashAction.slash_mul, hfw,
    slash_Z (by exact_mod_cast hD.ne'), sub_self, zpow_zero, one_smul,
    rat_smul_slash (by rw [qsl_det]; exact one_pos), hf.qsl_slash _ (frickeDelta_mem h),
    rat_smul_slash (pos_U _)]

/-- **The Fricke sign of the twist**: `f_χ | W(N D²) = −w χ(−N) f_χ` when `f | W(N) = −w f`, `χ² = 1` and `N` is prime
to `D`. -/
theorem twistF_fricke (hχ2 : χ ^ 2 = 1) {N : ℕ} (hN : 0 < N) (hND : IsUnit (N : ZMod D)) {f : ℍ → ℂ}
    (hf : InvAt 2 (Gamma0 N) f) {w : ℂ} (hfw : f ∣[(2 : ℤ)] W N = -w • f) :
    twistF χ f ∣[(2 : ℤ)] W (N * D ^ 2) = (-(w * χ (-(N : ZMod D)))) • twistF χ f := by
  set uN := hND.unit
  have hχsq (x : ZMod D) (hx : IsUnit x) : χ x * χ x = 1 := by
    rw [← sq, ← MulChar.pow_apply' χ two_ne_zero, hχ2, MulChar.one_apply hx]
  let e : Equiv.Perm (ZMod D)ˣ := Function.Involutive.toPerm (fun u => -(u * uN)⁻¹)
    (fun u => by simp [_root_.mul_inv_rev, mul_assoc])
  have he (u : (ZMod D)ˣ) : (u : ZMod D) * (e u : ZMod D) * N = -1 := by
    show (u : ZMod D) * ((-(u * uN)⁻¹ : (ZMod D)ˣ) : ZMod D) * N = -1
    rw [show (N : ZMod D) = (uN : ZMod D) from (IsUnit.unit_spec hND).symm]
    push_cast
    simp [_root_.mul_inv_rev, mul_comm]
  have hrel (u : (ZMod D)ˣ) : χ u = χ (-(N : ZMod D)) * χ (e u) := by
    have h2 : χ u * χ (e u) * χ (N : ZMod D) = χ (-1) := by rw [← map_mul, ← map_mul, he]
    have hb := hχsq _ (e u).isUnit
    have hn := hχsq _ hND
    rw [neg_eq_neg_one_mul, map_mul, ← h2]
    linear_combination (-(χ u)) * hb + (-(χ u) * (χ (e u) * χ (e u))) * hn
  have hdvd (u : (ZMod D)ˣ) :
      (D : ℤ) ∣ (((u : ZMod D).val : ℕ) : ℤ) * (((e u : ZMod D).val : ℕ) : ℤ) * N + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, he]
    ring
  have hpos : 0 < (W (N * D ^ 2)).det.val := pos_W (by have := NeZero.pos D; positivity)
  unfold twistF
  rw [SlashAction.sum_slash, Finset.smul_sum]
  rw [sum_eq_sum_units _ (fun a ha => by
      rw [MulChar.map_nonunit χ ha, zero_div, zero_smul, SlashAction.zero_slash]),
    sum_eq_sum_units _ (fun a ha => by rw [MulChar.map_nonunit χ ha, zero_div, zero_smul, smul_zero])]
  refine Fintype.sum_equiv e _ _ fun u => ?_
  have h := slash_UW hN hf hfw ((u : ZMod D).val) ((e u : ZMod D).val) (hdvd u)
  simp only [Int.cast_natCast] at h
  rw [rat_smul_slash hpos, ← SlashAction.slash_mul, h, smul_smul, smul_smul, hrel u]
  congr 1
  ring

/-! ## 3. The twist as a cusp form, and the completion it gives -/

/-- The twist of a cusp form on `Γ₀(N)` is a cusp form on `Γ₀(N D²)`. -/
def twistCusp (hχ2 : χ ^ 2 = 1) {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2) : CuspForm (Gamma0 (N * D ^ 2)) 2 :=
  Global.bundle (f := twistF χ f)
    (Global.sum fun a _ => ((of_cusp (Gamma0_is_congruence N) f).slash _).smul _)
    (fun γ hγ => by rw [← slash_qsl]; exact twistF_slash_gamma0 χ hχ2 (invAt f) hγ)

theorem coe_twistCusp (hχ2 : χ ^ 2 = 1) {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2) :
    ⇑(twistCusp χ hχ2 f) = twistF χ f := rfl

/-- **A completion with a known sign.** A weight-two cusp form on `Γ₀(N)` whose q-expansion is the Euler data of `E`,
with `f | W(N) = −w f`, completes `L(E, s)` with sign `w`: `Λ(2 − s) = w Λ(s)`. -/
theorem isCompletion_of_cusp {E : WeierstrassCurve ℚ} {A : Atlas}
    (hpoly : ∀ q : Nat.Primes, (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    {N : ℕ} [NeZero N] (g : CuspForm (Gamma0 N) 2) (hs : Score g A.tune) {w : ℂ} (hw : w = 1 ∨ w = -1)
    (he : fricke N g = -w • (g : ℍ → ℂ)) :
    HW.IsCompletion E (Cadence.plain g) (Cadence.completed g) ∧
      ∀ s, Cadence.completed g (2 - s) = w * Cadence.completed g s := by
  obtain ⟨hd, hf⟩ := Cadence.fe (by rcases hw with rfl | rfl <;> simp) he
  refine ⟨⟨⟨Cadence.plain_diff hd, ?_⟩, hd, ⟨N, NeZero.pos N, ?_⟩, w, hw, hf⟩, hf⟩
  · intro s hσ
    rw [Cadence.plain_eq hs hσ]
    unfold HW.localFactor
    simp_rw [hpoly]
    exact A.euler hσ
  · intro s hσ
    rw [← Cadence.scale_eq]
    exact Cadence.plain_complete hσ

/-- **The completion of a twist, with its sign.** If `f` on `Γ₀(N)` carries the Euler data of `E` with `f | W(N) = −w f`, and
the Euler data of `E'` are those of `E` twisted by `χ̄` (`χ` primitive mod `D`, `χ² = 1`, `N` prime to `D`), then the twist
completes `L(E', s)` with sign `w χ(−N)`. -/
theorem isCompletion_twist (hχ : χ.IsPrimitive) (hχ2 : χ ^ 2 = 1) (hτ : gaussSum χ ZMod.stdAddChar ≠ 0)
    {E E' : WeierstrassCurve ℚ} {A A' : Atlas}
    (hpoly' : ∀ q : Nat.Primes, (E'.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A'.poly q)
    (htune : ∀ n, A'.tune n = χ⁻¹ (n : ZMod D) * A.tune n)
    {N : ℕ} [NeZero N] (hND : IsUnit (N : ZMod D)) (f : CuspForm (Gamma0 N) 2) (hs : Score f A.tune) {w : ℂ}
    (hw : w = 1 ∨ w = -1) (he : fricke N f = -w • (f : ℍ → ℂ)) :
    ∃ Λ : ℂ → ℂ, ∃ L : ℂ → ℂ, HW.IsCompletion E' L Λ ∧ ∀ s, Λ (2 - s) = w * χ (-(N : ZMod D)) * Λ s := by
  have hN : 0 < N := NeZero.pos N
  have : NeZero (N * D ^ 2) := ⟨by have := NeZero.pos D; positivity⟩
  have hfw : (f : ℍ → ℂ) ∣[(2 : ℤ)] W N = -w • (f : ℍ → ℂ) := by rw [slash_rat]; exact he
  have hχN : χ (-(N : ZMod D)) = 1 ∨ χ (-(N : ZMod D)) = -1 := by
    have h1 : χ (-(N : ZMod D)) * χ (-(N : ZMod D)) = 1 := by
      rw [← sq, ← MulChar.pow_apply' χ two_ne_zero, hχ2, MulChar.one_apply hND.neg]
    exact mul_self_eq_one_iff.1 h1
  have hw' : w * χ (-(N : ZMod D)) = 1 ∨ w * χ (-(N : ZMod D)) = -1 := by
    rcases hw with rfl | rfl <;> rcases hχN with h | h <;> rw [h] <;> norm_num
  set g := twistCusp χ hχ2 f
  have hsg : Score g A'.tune := by
    have e : A'.tune = fun n : ℕ => χ⁻¹ (n : ZMod D) * A.tune n := funext htune
    rw [e]
    exact score_twistF χ hχ hτ hs
  have hfg : fricke (N * D ^ 2) g = -(w * χ (-(N : ZMod D))) • (g : ℍ → ℂ) := by
    show (twistF χ f) ∣[(2 : ℤ)] toReal (W (N * D ^ 2)) = _
    rw [← slash_rat]
    exact twistF_fricke χ hχ2 hN hND (invAt f) hfw
  obtain ⟨h1, h2⟩ := isCompletion_of_cusp hpoly' g hsg hw' hfg
  exact ⟨Cadence.completed g, Cadence.plain g, h1, fun s => by rw [h2 s]⟩

end RH.CongruentNumber
