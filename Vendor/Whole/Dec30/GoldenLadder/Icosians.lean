import Vendor.Whole.Dec30.GoldenLadder.E8Cover
import Vendor.Whole.Dec27.SeedShell.ShellFiftyFive

/-!
# The icosian ring is Euclidean

**What the tree had**, used here by name: the icosian ring as a subring of the real quaternions (`RH.Connect.H4Fold.icosianSubring`,
`icosianRing`), the fold of `E₈` onto it and its real form (`foldQ_eq`, `fold_real`, `fold_even`, `topQ`, `topQ_add`, `topQ_smul`), the
two squared lengths of a lattice vector (`RH.SeedShell.two_lengths`, `even_norm`), and the arithmetic of the doubled coordinates
(`GoldenIcosian.R`, `R_mulRaw_vendored`, `R_conj_vendored`, `R_twice_vendored`, `R_nrd_vendored`, `R_injective_phi_vendored`).

* `IR`, the icosian ring as a type; `rep x`, its doubled coordinates; **`sig`**, the Galois conjugate `φ ↦ ψ` as a ring map to the
  quaternions; **`nrdZ`**, the reduced norm in `ℤ[φ]`, with `normSq x = n + mφ` and `normSq (sig x) = n + mψ`; **`NI`**, the norm of the
  reduced norm, a whole number, multiplicative, zero only at zero.
* `topQ_norm`: `φ² |T_φ y|² + |T_ψ y|² = 2(φ + 2)|y|²` for every `y ∈ ℝ⁸`; so the two halves of the golden fold determine `y`, and
  their norms multiply to at most `5/16 |y|⁴` (`amgm`).
* **`exists_near`**: every pair of real quaternions is within `N < 1` of an icosian and its conjugate, from `e8_cover`.
* **`exists_divide`**: division with remainder, `x = c y + r` with `N r < N y`; **`bezout`**: a right gcd `d = a x + b y`.

**Triviality check.** The content is `exists_near`: the covering radius of `E₈`, read through the golden fold. The rest is the
algebra of a Euclidean ring, written as in the tree's Hurwitz order (`RH.DLadder.Four.exists_divide`, `bezout`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GoldenLadder

open GoldenIcosian RH.Connect.H4Fold RH.SeedShell Real CartanMatrix
open scoped Matrix

local notation "φ" => goldenRatio
local notation "ψ" => goldenConj

/-! ### `ℤ[φ]`: the second real value, the norm, the conjugate -/

/-- The second real value of `a + bφ`: `a + bψ`. -/
def gold' (z : Z2) : ℝ := z.1 + z.2 * ψ

/-- The norm of `a + bφ`: `a² + ab − b²`. -/
def normN (z : Z2) : ℤ := z.1 ^ 2 + z.1 * z.2 - z.2 ^ 2

/-- The conjugate of `a + bφ`: `a + bψ = (a + b) − bφ`. -/
def conjZ (z : Z2) : Z2 := (z.1 + z.2, -z.2)

theorem gold'_cm (x y : Z2) : gold' (cm x y) = gold' x * gold' y := by
  simp only [gold', cm]; push_cast; linear_combination (-((x.2 : ℝ) * y.2)) * goldenConj_sq

theorem gold_mul_gold' (z : Z2) : gold z * gold' z = normN z := by
  simp only [gold, gold', normN]; push_cast
  linear_combination ((z.1 : ℝ) * z.2) * goldenRatio_add_goldenConj + ((z.2 : ℝ) ^ 2) * goldenRatio_mul_goldenConj

theorem normN_cm (x y : Z2) : normN (cm x y) = normN x * normN y := by simp only [normN, cm]; ring

theorem cm_comm (x y : Z2) : cm x y = cm y x := Prod.ext (by simp only [cm]; ring) (by simp only [cm]; ring)

theorem cm_assoc (x y z : Z2) : cm (cm x y) z = cm x (cm y z) := Prod.ext (by simp only [cm]; ring) (by simp only [cm]; ring)

theorem cm_conjZ (z : Z2) : cm z (conjZ z) = (normN z, 0) := Prod.ext (by simp only [cm, conjZ, normN]; ring) (by simp only [cm, conjZ]; ring)

theorem gold_conjZ (z : Z2) : gold (conjZ z) = gold' z := by
  simp only [gold, conjZ, gold']; push_cast; linear_combination (-(z.2 : ℝ)) * goldenRatio_add_goldenConj

theorem gold'_conjZ (z : Z2) : gold' (conjZ z) = gold z := by
  simp only [gold, conjZ, gold']; push_cast; linear_combination (-(z.2 : ℝ)) * goldenRatio_add_goldenConj

theorem gold_one : gold (1, 0) = 1 := by simp [gold]

/-! ### The icosian ring as a type -/

/-- The icosian ring. -/
abbrev IR := ↥icosianSubring

theorem mem_ring (x : IR) : (x : Quaternion ℝ) ∈ icosianRing := x.2

theorem one_mem_ring : (1 : Quaternion ℝ) ∈ icosianRing := by
  rw [← R_one0_vendored goldenRatio]; exact unit_mem (by decide +kernel)

theorem exists_vec (x : IR) : ∃ v : Fin 8 → ℤ, R φ (ico v) = (x : Quaternion ℝ) := (mem_iff _).1 (mem_ring x)

/-- A lattice vector whose icosian is `x`. -/
def vecOf (x : IR) : Fin 8 → ℤ := (exists_vec x).choose

/-- The doubled coordinates of `x`. -/
def rep (x : IR) : Q8 := ico (vecOf x)

theorem R_rep (x : IR) : R φ (rep x) = x := (exists_vec x).choose_spec

theorem rep_eq {x : IR} {p : Q8} (h : R φ p = x) : rep x = p := R_injective_phi_vendored ((R_rep x).trans h.symm)

/-- The doubled coordinates of zero. -/
def zq : Q8 := ⟨0, 0, 0, 0⟩

theorem R_zq (t : ℝ) : R t zq = 0 := by
  ext <;> simp [R_re_vendored, R_imI_vendored, R_imJ_vendored, R_imK_vendored, zq, cv] <;> rfl

theorem rep_zero : rep 0 = zq := rep_eq (by rw [R_zq]; simp)

theorem rep_one : rep 1 = one0 := rep_eq (by rw [R_one0_vendored]; simp)

theorem rep_add (x y : IR) : rep (x + y) = (rep x).add (rep y) := rep_eq (by rw [R_add_vendored, R_rep, R_rep]; simp)

theorem rep_mul (x y : IR) : (rep (x * y)).twice = (rep x).mulRaw (rep y) :=
  R_injective_phi_vendored (by rw [R_twice_vendored, R_rep, R_mulRaw_vendored _ goldenRatio_sq, R_rep, R_rep]; simp)

theorem cv_injective_psi : Function.Injective (cv ψ) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [cv] at h
  have h' : (a : ℝ) - c = ((d : ℝ) - b) * ψ := by linarith
  by_cases hbd : b = d
  · subst hbd
    have h'' : (a : ℝ) - c = 0 := by rw [h']; ring
    exact Prod.ext (by exact_mod_cast sub_eq_zero.1 h'') rfl
  · exfalso
    have hne : ((d : ℝ) - b) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (Ne.symm hbd))
    apply goldenConj_irrational
    refine ⟨((a - c : ℤ) : ℚ) / ((d - b : ℤ) : ℚ), ?_⟩
    push_cast
    rw [div_eq_iff hne]; linarith

theorem R_injective_psi : Function.Injective (R ψ) := by
  rintro ⟨p0, p1, p2, p3⟩ ⟨q0, q1, q2, q3⟩ h
  have h0 := congrArg (fun x : Quaternion ℝ => x.re) h
  have h1 := congrArg (fun x : Quaternion ℝ => x.imI) h
  have h2 := congrArg (fun x : Quaternion ℝ => x.imJ) h
  have h3 := congrArg (fun x : Quaternion ℝ => x.imK) h
  simp only [R_re_vendored, R_imI_vendored, R_imJ_vendored, R_imK_vendored] at h0 h1 h2 h3
  simp only [Q8.mk.injEq]
  exact ⟨cv_injective_psi h0, cv_injective_psi h1, cv_injective_psi h2, cv_injective_psi h3⟩

/-- **The Galois conjugate**, `φ ↦ ψ`, as a ring map from the icosians to the quaternions. -/
def sig : IR →+* Quaternion ℝ where
  toFun x := R ψ (rep x)
  map_one' := by show R ψ (rep 1) = 1; rw [rep_one, R_one0_vendored]
  map_mul' x y := by
    show R ψ (rep (x * y)) = R ψ (rep x) * R ψ (rep y)
    have h := congrArg (R ψ) (rep_mul x y)
    rw [R_twice_vendored, R_mulRaw_vendored _ goldenConj_sq] at h
    exact smul_right_injective (Quaternion ℝ) (two_ne_zero) h
  map_zero' := by show R ψ (rep 0) = 0; rw [rep_zero, R_zq]
  map_add' x y := by show R ψ (rep (x + y)) = R ψ (rep x) + R ψ (rep y); rw [rep_add, R_add_vendored]

theorem sig_apply (x : IR) : sig x = R ψ (rep x) := rfl

/-! ### The reduced norm in `ℤ[φ]`, and its norm -/

theorem nrdRaw_rep (x : IR) : ∃ n m : ℤ, (rep x).nrdRaw = (4 * n, 4 * m) := by
  obtain ⟨n, hn⟩ := even_norm (vecOf x)
  obtain ⟨m, h1, -⟩ := two_lengths (vecOf x) hn
  exact ⟨n, m, h1⟩

/-- **The reduced norm of `x` in `ℤ[φ]`.** -/
def nrdZ (x : IR) : Z2 := ((rep x).nrdRaw.1 / 4, (rep x).nrdRaw.2 / 4)

theorem nrdRaw_eq (x : IR) : (rep x).nrdRaw = (4 * (nrdZ x).1, 4 * (nrdZ x).2) := by
  obtain ⟨n, m, h⟩ := nrdRaw_rep x
  simp only [nrdZ, h]
  exact Prod.ext (by simp) (by simp)

theorem gold_nrdZ (x : IR) : gold (nrdZ x) = Quaternion.normSq (x : Quaternion ℝ) := by
  rw [← R_rep x, normSq_R, nrdRaw_eq]; simp only [gold]; push_cast; ring

theorem gold'_nrdZ (x : IR) : gold' (nrdZ x) = Quaternion.normSq (sig x) := by
  rw [sig_apply, R_nrd_vendored ψ goldenConj_sq, cv, nrdRaw_eq]; simp only [gold']; push_cast; ring

theorem nrdZ_mul (x y : IR) : nrdZ (x * y) = cm (nrdZ x) (nrdZ y) :=
  gold_injective (by rw [gold_nrdZ, gold_cm, gold_nrdZ, gold_nrdZ]; push_cast; exact map_mul Quaternion.normSq _ _)

theorem normN_nrdZ (x : IR) : (normN (nrdZ x) : ℝ) = Quaternion.normSq (x : Quaternion ℝ) * Quaternion.normSq (sig x) := by
  rw [← gold_mul_gold', gold_nrdZ, gold'_nrdZ]

theorem normN_nonneg (x : IR) : 0 ≤ normN (nrdZ x) := by
  have h := normN_nrdZ x
  have h0 : (0 : ℝ) ≤ Quaternion.normSq (x : Quaternion ℝ) * Quaternion.normSq (sig x) :=
    mul_nonneg (Quaternion.normSq_nonneg) (Quaternion.normSq_nonneg)
  exact_mod_cast (show (0 : ℝ) ≤ normN (nrdZ x) by linarith)

/-- **The norm of the reduced norm**, a whole number. -/
def NI (x : IR) : ℕ := (normN (nrdZ x)).toNat

theorem NI_int (x : IR) : (NI x : ℤ) = normN (nrdZ x) := Int.toNat_of_nonneg (normN_nonneg x)

theorem NI_real (x : IR) : (NI x : ℝ) = Quaternion.normSq (x : Quaternion ℝ) * Quaternion.normSq (sig x) := by
  rw [← normN_nrdZ, ← NI_int]; norm_cast

theorem NI_mul (x y : IR) : NI (x * y) = NI x * NI y := by
  have h : (NI (x * y) : ℝ) = NI x * NI y := by
    rw [NI_real, NI_real, NI_real, map_mul sig x y]; push_cast
    rw [map_mul Quaternion.normSq, map_mul Quaternion.normSq]; ring
  exact_mod_cast h

theorem sig_eq_zero {x : IR} (h : sig x = 0) : x = 0 := by
  have hr : rep x = zq := R_injective_psi (by rw [← sig_apply, h, R_zq])
  exact Subtype.ext (by rw [← R_rep x, hr, R_zq]; simp)

theorem NI_eq_zero (x : IR) : NI x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h' : Quaternion.normSq (x : Quaternion ℝ) * Quaternion.normSq (sig x) = 0 := by rw [← NI_real, h]; simp
    rcases mul_eq_zero.1 h' with h1 | h1
    · exact Subtype.ext (by simpa using Quaternion.normSq_eq_zero.1 h1)
    · exact sig_eq_zero (Quaternion.normSq_eq_zero.1 h1)
  · rintro rfl
    have : (NI (0 : IR) : ℝ) = 0 := by rw [NI_real]; simp
    exact_mod_cast this

theorem NI_pos {x : IR} (hx : x ≠ 0) : 0 < NI x := Nat.pos_of_ne_zero (mt (NI_eq_zero x).1 hx)

theorem sig_ne_zero {x : IR} (hx : x ≠ 0) : sig x ≠ 0 := fun h => hx (sig_eq_zero h)

theorem NI_one : NI 1 = 1 := by
  have : (NI (1 : IR) : ℝ) = 1 := by rw [NI_real, map_one]; simp
  exact_mod_cast this

/-! ### Conjugation and the scalars `ℤ[φ]` -/

/-- The quaternion conjugate, on the icosians. -/
def hstar (x : IR) : IR := ⟨star (x : Quaternion ℝ), star_mem (mem_ring x)⟩

theorem coe_hstar (x : IR) : ((hstar x : IR) : Quaternion ℝ) = star (x : Quaternion ℝ) := rfl

theorem rep_hstar (x : IR) : rep (hstar x) = (rep x).conj := rep_eq (by rw [R_conj_vendored, R_rep]; rfl)

theorem sig_hstar (x : IR) : sig (hstar x) = star (sig x) := by rw [sig_apply, sig_apply, rep_hstar, R_conj_vendored]

theorem hstar_mul (x y : IR) : hstar (x * y) = hstar y * hstar x := Subtype.ext (by push_cast [coe_hstar]; exact star_mul _ _)

theorem hstar_hstar (x : IR) : hstar (hstar x) = x := Subtype.ext (by simp [coe_hstar])

theorem hstar_add (x y : IR) : hstar (x + y) = hstar x + hstar y := Subtype.ext (by push_cast [coe_hstar]; exact star_add _ _)

theorem nrdZ_hstar (x : IR) : nrdZ (hstar x) = nrdZ x :=
  gold_injective (by rw [gold_nrdZ, gold_nrdZ, coe_hstar, Quaternion.normSq_star])

theorem NI_hstar (x : IR) : NI (hstar x) = NI x := by simp only [NI, nrdZ_hstar]

/-- The scalar `a + bφ`, an icosian. -/
def scl (z : Z2) : IR := ⟨gold z • (1 : Quaternion ℝ), gold_smul_mem z one_mem_ring⟩

theorem coe_scl (z : Z2) : ((scl z : IR) : Quaternion ℝ) = ((gold z : ℝ) : Quaternion ℝ) := by
  show gold z • (1 : Quaternion ℝ) = _
  rw [← Quaternion.coe_mul_eq_smul, mul_one]

theorem self_mul_hstar (x : IR) : x * hstar x = scl (nrdZ x) :=
  Subtype.ext (by push_cast; rw [coe_hstar, Quaternion.self_mul_star, coe_scl, gold_nrdZ])

theorem hstar_mul_self (x : IR) : hstar x * x = scl (nrdZ x) :=
  Subtype.ext (by push_cast; rw [coe_hstar, Quaternion.star_mul_self, coe_scl, gold_nrdZ])

theorem scl_comm (z : Z2) (y : IR) : scl z * y = y * scl z :=
  Subtype.ext (by push_cast; rw [coe_scl]; exact Quaternion.coe_commutes _ _)

theorem scl_mul (z w : Z2) : scl (cm z w) = scl z * scl w :=
  Subtype.ext (by push_cast; rw [coe_scl, coe_scl, coe_scl, gold_cm, Quaternion.coe_mul])

theorem scl_one : scl (1, 0) = 1 := Subtype.ext (by rw [coe_scl, gold_one]; simp)

theorem nrdZ_scl (z : Z2) : nrdZ (scl z) = cm z z :=
  gold_injective (by rw [gold_nrdZ, coe_scl, Quaternion.normSq_coe, gold_cm]; ring)

theorem scl_injective : Function.Injective scl := fun z w h =>
  gold_injective (by have := congrArg (fun x : IR => (x : Quaternion ℝ).re) h; simpa [coe_scl] using this)

theorem scl_ne_zero {z : Z2} (hz : z ≠ 0) : scl z ≠ 0 := by
  intro h
  apply hz
  apply scl_injective
  rw [h]; exact Subtype.ext (by rw [coe_scl]; simp [gold])

/-- **An icosian whose reduced norm is a unit of `ℤ[φ]` is a unit.** -/
theorem inv_of_normN_one {x : IR} (h : normN (nrdZ x) = 1) :
    (scl (conjZ (nrdZ x)) * hstar x) * x = 1 ∧ x * (scl (conjZ (nrdZ x)) * hstar x) = 1 := by
  have key : scl (conjZ (nrdZ x)) * scl (nrdZ x) = 1 := by
    rw [← scl_mul, cm_comm, cm_conjZ, h, scl_one]
  constructor
  · rw [mul_assoc, hstar_mul_self, key]
  · rw [← mul_assoc, ← scl_comm, mul_assoc, self_mul_hstar, key]

/-! ### The golden fold on all of `ℝ⁸` -/

/-- The half of the fold that is `x`. -/
def A1 (y : Fin 8 → ℝ) : Quaternion ℝ := (φ / 2) • topQ φ y

/-- The half of the fold that is the conjugate. -/
def A2 (y : Fin 8 → ℝ) : Quaternion ℝ := (ψ / 2) • topQ ψ y

theorem A1_ico (v : Fin 8 → ℤ) : A1 (sreR v) = R φ (ico v) := (foldQ_eq v).symm

theorem A2_ico (v : Fin 8 → ℤ) : A2 (sreR v) = R ψ (ico v) := by
  have he := fold_even v
  have hr := fold_real ψ goldenConj_sq (toSRE v)
  have h2 : R ψ (foldZ (toSRE v)) = (2 : ℝ) • R ψ (ico v) := by rw [← R_twice_vendored, ico, he]
  have hs : sreR v = (1 / 2 : ℝ) • (fun i => (toSRE v i : ℝ)) := by funext i; simp [sreR]; ring
  rw [A2, hs, topQ_smul]
  rw [hr] at h2
  have : R ψ (ico v) = (1 / 2 : ℝ) • ((ψ / 2) • topQ ψ (fun i => (toSRE v i : ℝ))) := by
    rw [h2, smul_smul]; norm_num
  rw [this, smul_comm]

theorem A1_sub (y y' : Fin 8 → ℝ) : A1 (y - y') = A1 y - A1 y' := by
  have : y - y' = y + (-1 : ℝ) • y' := by funext i; simp; ring
  rw [A1, A1, A1, this, topQ_add, topQ_smul, smul_add, smul_comm]; simp [sub_eq_add_neg]

theorem A2_sub (y y' : Fin 8 → ℝ) : A2 (y - y') = A2 y - A2 y' := by
  have : y - y' = y + (-1 : ℝ) • y' := by funext i; simp; ring
  rw [A2, A2, A2, this, topQ_add, topQ_smul, smul_add, smul_comm]; simp [sub_eq_add_neg]

/-- **The norm identity of the golden fold.** -/
theorem topQ_norm (y : Fin 8 → ℝ) :
    φ ^ 2 * Quaternion.normSq (topQ φ y) + Quaternion.normSq (topQ ψ y) = 2 * (φ + 2) * ∑ k, y k ^ 2 := by
  have hψ : ψ = 1 - φ := by linarith [goldenRatio_add_goldenConj]
  rw [Quaternion.normSq_def', Quaternion.normSq_def', hψ]
  simp only [topQ_re, topQ_imI, topQ_imJ, topQ_imK, foldMat, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.cons_val]
  linear_combination ((3) * y 7 ^ 2 + (3) * y 6 ^ 2 + (3) * y 5 ^ 2 + (4) * y 4 ^ 2 + (-2) * y 3 * y 7 + (3) * y 3 ^ 2 +
    (-2) * y 2 * y 6 + (3) * y 2 ^ 2 + (-2) * y 1 * y 5 + (3) * y 1 ^ 2 + (3) * y 0 ^ 2 + (-1) * φ * y 7 ^ 2 +
    (-2) * φ * y 6 * y 7 + (-1) * φ * y 6 ^ 2 + (-2) * φ * y 5 * y 7 + (-2) * φ * y 5 * y 6 + (-1) * φ * y 5 ^ 2 +
    (-2) * φ * y 4 ^ 2 + (2) * φ * y 3 * y 7 + (-2) * φ * y 3 * y 6 + (2) * φ * y 3 * y 5 + (-1) * φ * y 3 ^ 2 +
    (2) * φ * y 2 * y 7 + (2) * φ * y 2 * y 6 + (-2) * φ * y 2 * y 5 + (2) * φ * y 2 * y 3 + (-1) * φ * y 2 ^ 2 +
    (-2) * φ * y 1 * y 7 + (2) * φ * y 1 * y 6 + (2) * φ * y 1 * y 5 + (2) * φ * y 1 * y 3 + (2) * φ * y 1 * y 2 +
    (-1) * φ * y 1 ^ 2 + (1) * φ * y 0 ^ 2 + (1) * φ ^ 2 * y 7 ^ 2 + (1) * φ ^ 2 * y 6 ^ 2 + (1) * φ ^ 2 * y 5 ^ 2 +
    (5) * φ ^ 2 * y 4 ^ 2 + (-2) * φ ^ 2 * y 3 * y 7 + (1) * φ ^ 2 * y 3 ^ 2 + (-2) * φ ^ 2 * y 2 * y 6 +
    (1) * φ ^ 2 * y 2 ^ 2 + (-2) * φ ^ 2 * y 1 * y 5 + (1) * φ ^ 2 * y 1 ^ 2 + (-2) * φ ^ 2 * y 0 * y 4 +
    (1) * φ ^ 2 * y 0 ^ 2 + (-3) * φ ^ 3 * y 4 ^ 2 + (2) * φ ^ 3 * y 0 * y 4 + (1) * φ ^ 4 * y 4 ^ 2) * goldenRatio_sq

/-- **The two halves multiply to at most `5/16 |y|⁴`.** -/
theorem amgm (e : Fin 8 → ℝ) : Quaternion.normSq (A1 e) * Quaternion.normSq (A2 e) ≤ 5 / 16 * (∑ k, e k ^ 2) ^ 2 := by
  have h := topQ_norm e
  set a := Quaternion.normSq (topQ φ e)
  set b := Quaternion.normSq (topQ ψ e)
  set S := ∑ k, e k ^ 2
  have hφ := goldenRatio_pos
  have hpq : φ ^ 2 * ψ ^ 2 = 1 := by rw [← mul_pow, goldenRatio_mul_goldenConj]; norm_num
  have h5 : (φ + 2) ^ 2 = 5 * φ ^ 2 := by linear_combination (-4 : ℝ) * goldenRatio_sq
  have hA : Quaternion.normSq (A1 e) * Quaternion.normSq (A2 e) = a * b / 16 := by
    rw [A1, A2, Quaternion.normSq_smul, Quaternion.normSq_smul]
    have : (φ / 2) ^ 2 * a * ((ψ / 2) ^ 2 * b) = (φ ^ 2 * ψ ^ 2) * (a * b) / 16 := by ring
    rw [this, hpq]; ring
  rw [hA]
  have hS : S = (φ ^ 2 * a + b) / (2 * (φ + 2)) := by
    rw [eq_div_iff (by positivity)]; linarith
  rw [hS, div_pow, mul_pow, h5]
  have hφ2 : 0 < φ ^ 2 := by positivity
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
  rw [show 5 / 16 * ((φ ^ 2 * a + b) ^ 2 / (2 ^ 2 * (5 * φ ^ 2))) * 16 = (φ ^ 2 * a + b) ^ 2 / (4 * φ ^ 2) by
    field_simp; ring]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (φ ^ 2 * a - b)]

/-! ### The golden fold is onto -/

/-- Both halves of the fold, as eight real numbers. -/
def Avec (y : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ![(A1 y).re, (A1 y).imI, (A1 y).imJ, (A1 y).imK, (A2 y).re, (A2 y).imI, (A2 y).imJ, (A2 y).imK]

theorem A1_add (y y' : Fin 8 → ℝ) : A1 (y + y') = A1 y + A1 y' := by rw [A1, A1, A1, topQ_add, smul_add]

theorem A2_add (y y' : Fin 8 → ℝ) : A2 (y + y') = A2 y + A2 y' := by rw [A2, A2, A2, topQ_add, smul_add]

theorem A1_smul (c : ℝ) (y : Fin 8 → ℝ) : A1 (c • y) = c • A1 y := by rw [A1, A1, topQ_smul, smul_comm]

theorem A2_smul (c : ℝ) (y : Fin 8 → ℝ) : A2 (c • y) = c • A2 y := by rw [A2, A2, topQ_smul, smul_comm]

/-- The fold, as a linear map of `ℝ⁸`. -/
def Alin : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) where
  toFun := Avec
  map_add' x y := by funext k; fin_cases k <;> simp [Avec, A1_add, A2_add]
  map_smul' c x := by funext k; fin_cases k <;> simp [Avec, A1_smul, A2_smul]

theorem Alin_injective : Function.Injective Alin := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  have c : ∀ k, Avec y k = 0 := fun k => congrFun hy k
  have h1 : A1 y = 0 := by
    ext
    · have := c 0; simp [Avec] at this; exact this
    · have := c 1; simp [Avec] at this; exact this
    · have := c 2; simp [Avec] at this; exact this
    · have := c 3; simp [Avec] at this; exact this
  have h2 : A2 y = 0 := by
    ext
    · have := c 4; simp [Avec] at this; exact this
    · have := c 5; simp [Avec] at this; exact this
    · have := c 6; simp [Avec] at this; exact this
    · have := c 7; simp [Avec] at this; exact this
  have hφ := goldenRatio_ne_zero
  have hψ := goldenConj_ne_zero
  have t1 : topQ φ y = 0 := by
    rw [A1] at h1; exact (smul_eq_zero.1 h1).resolve_left (div_ne_zero hφ two_ne_zero)
  have t2 : topQ ψ y = 0 := by
    rw [A2] at h2; exact (smul_eq_zero.1 h2).resolve_left (div_ne_zero hψ two_ne_zero)
  have h := topQ_norm y
  rw [t1, t2, map_zero] at h
  have hsum : ∑ k, y k ^ 2 = 0 := by
    have : 0 < 2 * (φ + 2) := by have := goldenRatio_pos; linarith
    nlinarith
  funext k
  have hk : y k ^ 2 = 0 := by
    have := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (y j)) |>.1 hsum k (Finset.mem_univ k)
    exact this
  simpa using hk

theorem A_surj (X1 X2 : Quaternion ℝ) : ∃ y : Fin 8 → ℝ, A1 y = X1 ∧ A2 y = X2 := by
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.mp Alin_injective)
    ![X1.re, X1.imI, X1.imJ, X1.imK, X2.re, X2.imI, X2.imJ, X2.imK]
  have c : ∀ k, Avec y k = ![X1.re, X1.imI, X1.imJ, X1.imK, X2.re, X2.imI, X2.imJ, X2.imK] k := fun k => congrFun hy k
  refine ⟨y, ?_, ?_⟩
  · ext
    · simpa [Avec] using c 0
    · simpa [Avec] using c 1
    · simpa [Avec] using c 2
    · simpa [Avec] using c 3
  · ext
    · simpa [Avec] using c 4
    · simpa [Avec] using c 5
    · simpa [Avec] using c 6
    · simpa [Avec] using c 7

/-! ### Division with remainder -/

/-- **Every pair of real quaternions is within `N < 1` of an icosian and its conjugate.** -/
theorem exists_near (X1 X2 : Quaternion ℝ) :
    ∃ c : IR, Quaternion.normSq (X1 - (c : Quaternion ℝ)) * Quaternion.normSq (X2 - sig c) < 1 := by
  obtain ⟨y, hy1, hy2⟩ := A_surj X1 X2
  obtain ⟨w, hw, hd⟩ := e8_cover y
  obtain ⟨v, hv⟩ := exists_toSRE hw
  let c : IR := ⟨R φ (ico v), (mem_iff _).2 ⟨v, rfl⟩⟩
  refine ⟨c, ?_⟩
  have hc1 : (c : Quaternion ℝ) = A1 (sreR v) := (A1_ico v).symm
  have hc2 : sig c = A2 (sreR v) := by rw [sig_apply, rep_eq (x := c) rfl, A2_ico]
  have hs : sreR v = fun k => (w k : ℝ) / 2 := by funext k; simp [sreR, hv]
  rw [hc1, hc2, ← hy1, ← hy2, ← A1_sub, ← A2_sub]
  have hb := amgm (y - sreR v)
  have hd' : ∑ k, (y - sreR v) k ^ 2 ≤ 3 / 2 := by rw [hs]; simpa using hd
  have h0 : 0 ≤ ∑ k, (y - sreR v) k ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  nlinarith

/-- **Division with remainder**: `x = c y + r` with `N r < N y`. -/
theorem exists_divide (x y : IR) (hy : y ≠ 0) : ∃ c r : IR, x = c * y + r ∧ NI r < NI y := by
  have hy' : (y : Quaternion ℝ) ≠ 0 := fun h => hy (Subtype.ext h)
  have hsy := sig_ne_zero hy
  obtain ⟨c, hc⟩ := exists_near ((x : Quaternion ℝ) * (y : Quaternion ℝ)⁻¹) (sig x * (sig y)⁻¹)
  refine ⟨c, x - c * y, by abel, ?_⟩
  have e1 : ((x - c * y : IR) : Quaternion ℝ) = ((x : Quaternion ℝ) * (y : Quaternion ℝ)⁻¹ - (c : Quaternion ℝ)) * y := by
    push_cast; rw [sub_mul, mul_assoc, inv_mul_cancel₀ hy', mul_one]
  have e2 : sig (x - c * y) = (sig x * (sig y)⁻¹ - sig c) * sig y := by
    rw [map_sub, map_mul, sub_mul, mul_assoc, inv_mul_cancel₀ hsy, mul_one]
  have hpos : (0 : ℝ) < NI y := by exact_mod_cast NI_pos hy
  have : (NI (x - c * y) : ℝ) < NI y := by
    rw [NI_real, NI_real, e1, e2, map_mul, map_mul]
    rw [NI_real] at hpos
    have hp1 := Quaternion.normSq_nonneg (a := (x : Quaternion ℝ) * (y : Quaternion ℝ)⁻¹ - (c : Quaternion ℝ))
    have hp2 := Quaternion.normSq_nonneg (a := sig x * (sig y)⁻¹ - sig c)
    nlinarith
  exact_mod_cast this

/-- **A right gcd**: `d = a x + b y` divides `x` and `y` on the right. -/
theorem bezout : ∀ (n : ℕ) (x y : IR), NI y = n → ∃ d a b u v : IR, d = a * x + b * y ∧ x = u * d ∧ y = v * d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn
    by_cases hy : y = 0
    · subst hy
      exact ⟨x, 1, 0, 1, 0, by simp, by simp, by simp⟩
    · obtain ⟨q, r, hqr, hr⟩ := exists_divide x y hy
      obtain ⟨d, a', b', u', v', h1, h2, h3⟩ := ih (NI r) (hn ▸ hr) y r rfl
      refine ⟨d, b', a' - b' * q, q * u' + v', u', ?_, ?_, h2⟩
      · rw [h1, hqr]; noncomm_ring
      · rw [hqr, h3, h2]; noncomm_ring

end RH.GoldenLadder

end
