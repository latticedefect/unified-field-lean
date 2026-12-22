import Vendor.Whole.Dec22.QuaternionRung.Cosets
import Vendor.Whole.Nov08.LatticeCollab.HurwitzDivision

/-!
# The Hurwitz modular group and its Hecke operators

The record's Hurwitz order (`DesertOctavian.V172.IsHurwitz`: quaternions whose coordinates are all in `ℤ` or all in `ℤ + ½`)
read in the real quaternions (`castQ`, `hurwitz`):

* `hurwitz_star`, `hurwitz_intNorm`: closed under conjugation, with integral norms;
* `hurwitz_leftEuclid`: left division with remainder, from the record's `exists_hurwitz_near` (every rational quaternion is
  within norm `½` of a Hurwitz quaternion);
* `hurwitz_finiteBalls`: finitely many Hurwitz quaternions of bounded norm;
* `exists_isReps_hurwitz`, `hurwitz_hecke`: **for every `n > 0` the Hecke operator `T_n` of the Hurwitz modular group
  `Γ = SL₂(H)` exists, and maps functions on `ℍ⁵` invariant under `Γ` to such functions.**

`Γ` is Feingold–Kleinschmidt–Nicolai's `SL₂(H)` (`RH.QuaternionRung.mem_gam_iff`); its image `PSL₂(H)` extended by an
involution is the even Weyl group of the hyperbolic Kac–Moody algebra `F₄⁺⁺`, and its index-3 subgroup `PSL₂⁽⁰⁾(H)` that of
`D₄⁺⁺` (arXiv:0805.3018, Table 1, Prop. 9 and 12).

On the proof path: the Hecke operators of the `ℍ⁵` rung of the ladder, over the quaternion order whose Brandt matrices the
record already uses at `p = 2` (`RH.CdBalance.hurwitzOrder`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.QuaternionRung

open Matrix Quaternion DesertOctavian.V172
open scoped Quaternion Matrix

/-! ## 1. Rational quaternions as real ones -/

/-- The inclusion `ℍ[ℚ] → ℍ[ℝ]`, coordinatewise. -/
def castFun (q : ℍ[ℚ]) : ℍ[ℝ] := ⟨q.re, q.imI, q.imJ, q.imK⟩

@[simp] theorem castFun_re (q : ℍ[ℚ]) : (castFun q).re = q.re := rfl
@[simp] theorem castFun_imI (q : ℍ[ℚ]) : (castFun q).imI = q.imI := rfl
@[simp] theorem castFun_imJ (q : ℍ[ℚ]) : (castFun q).imJ = q.imJ := rfl
@[simp] theorem castFun_imK (q : ℍ[ℚ]) : (castFun q).imK = q.imK := rfl

/-- The inclusion `ℍ[ℚ] → ℍ[ℝ]` as a ring map. -/
def castQ : ℍ[ℚ] →+* ℍ[ℝ] where
  toFun := castFun
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext <;> simp only [castFun_re, castFun_imI, castFun_imJ, castFun_imK, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul] <;> push_cast <;> ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

@[simp] theorem castQ_re (q : ℍ[ℚ]) : (castQ q).re = q.re := rfl
@[simp] theorem castQ_imI (q : ℍ[ℚ]) : (castQ q).imI = q.imI := rfl
@[simp] theorem castQ_imJ (q : ℍ[ℚ]) : (castQ q).imJ = q.imJ := rfl
@[simp] theorem castQ_imK (q : ℍ[ℚ]) : (castQ q).imK = q.imK := rfl

theorem normSq_castQ (q : ℍ[ℚ]) : normSq (castQ q) = ((normSq q : ℚ) : ℝ) := by
  simp only [normSq_def', castQ_re, castQ_imI, castQ_imJ, castQ_imK]
  push_cast
  ring

theorem castQ_star (q : ℍ[ℚ]) : castQ (star q) = star (castQ q) := by
  ext <;> simp

/-! ## 2. The Hurwitz order -/

/-- The Hurwitz quaternions as a subring of `ℍ[ℚ]`. -/
def hurwitzQ : Subring ℍ[ℚ] where
  carrier := {q | IsHurwitz q}
  mul_mem' := isHurwitz_mul
  one_mem' := isHurwitz_one
  add_mem' := isHurwitz_add
  zero_mem' := isHurwitz_zero
  neg_mem' := isHurwitz_neg

/-- **The Hurwitz order** in the real quaternions. -/
def hurwitz : Subring ℍ[ℝ] := hurwitzQ.map castQ

theorem mem_hurwitz {x : ℍ[ℝ]} : x ∈ hurwitz ↔ ∃ q, IsHurwitz q ∧ castQ q = x := Subring.mem_map

theorem hurwitz_star : ∀ x ∈ hurwitz, star x ∈ hurwitz := by
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨star q, isHurwitz_star hq, castQ_star q⟩

theorem hurwitz_intNorm : IntNorm hurwitz := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨n, hn0, hn⟩ := isHurwitz_normSq_integer hq
  refine ⟨n.toNat, ?_⟩
  have e : ((n.toNat : ℤ)) = n := Int.toNat_of_nonneg hn0
  rw [normSq_castQ, hn]
  exact_mod_cast e.symm

theorem hurwitz_leftEuclid : LeftEuclid hurwitz := by
  rintro _ ⟨a, -, rfl⟩ _ ⟨c, -, rfl⟩ hc0
  have hc : c ≠ 0 := by
    rintro rfl
    exact hc0 (map_zero castQ)
  obtain ⟨h, hh, hle⟩ := exists_hurwitz_near (a * c⁻¹)
  refine ⟨castQ h, ⟨h, hh, rfl⟩, ?_⟩
  have e : a - h * c = (a * c⁻¹ - h) * c := by rw [sub_mul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  rw [← map_mul, ← map_sub, normSq_castQ, normSq_castQ, e, map_mul]
  have hpos : 0 < normSq c := lt_of_le_of_ne normSq_nonneg (Ne.symm (mt normSq_eq_zero.1 hc))
  have : normSq (a * c⁻¹ - h) * normSq c < normSq c := by nlinarith
  exact_mod_cast this

/-- `|y| ≤ m + 1` when `y² ≤ m`. -/
theorem abs_le_of_sq_le {y m : ℝ} (h : y ^ 2 ≤ m) : |y| ≤ m + 1 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (y - 1), sq_nonneg (y + 1)]

/-- A Hurwitz quaternion of norm at most `m` has coordinates `c` with `|cᵢ| ≤ 2(m + 1)`. -/
theorem coord_bound (c : IVec) {m : ℝ} (hx : normSq (castQ (hurwitzEmbed c)) ≤ m) (i : Fin 4) :
    |(c i : ℝ)| ≤ 2 * (m + 1) := by
  simp only [normSq_def', castQ_re, castQ_imI, castQ_imJ, castQ_imK, hurwitzEmbed_re, hurwitzEmbed_imI,
    hurwitzEmbed_imJ, hurwitzEmbed_imK] at hx
  push_cast at hx
  have b0 := abs_le_of_sq_le (y := (c 0 : ℝ) + c 3 / 2) (m := m)
    (by nlinarith [sq_nonneg ((c 1 : ℝ) + c 3 / 2), sq_nonneg ((c 2 : ℝ) + c 3 / 2), sq_nonneg ((c 3 : ℝ) / 2)])
  have b1 := abs_le_of_sq_le (y := (c 1 : ℝ) + c 3 / 2) (m := m)
    (by nlinarith [sq_nonneg ((c 0 : ℝ) + c 3 / 2), sq_nonneg ((c 2 : ℝ) + c 3 / 2), sq_nonneg ((c 3 : ℝ) / 2)])
  have b2 := abs_le_of_sq_le (y := (c 2 : ℝ) + c 3 / 2) (m := m)
    (by nlinarith [sq_nonneg ((c 0 : ℝ) + c 3 / 2), sq_nonneg ((c 1 : ℝ) + c 3 / 2), sq_nonneg ((c 3 : ℝ) / 2)])
  have b3 := abs_le_of_sq_le (y := (c 3 : ℝ) / 2) (m := m)
    (by nlinarith [sq_nonneg ((c 0 : ℝ) + c 3 / 2), sq_nonneg ((c 1 : ℝ) + c 3 / 2), sq_nonneg ((c 2 : ℝ) + c 3 / 2)])
  rw [abs_le] at b0 b1 b2 b3 ⊢
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  all_goals constructor <;> linarith

theorem hurwitz_finiteBalls : FiniteBalls hurwitz := by
  intro m
  set K : ℤ := 2 * (⌈m⌉ + 1) with hKdef
  have hK : 2 * (m + 1) ≤ (K : ℝ) := by
    have := Int.le_ceil m
    rw [hKdef]
    push_cast
    linarith
  refine ((Set.finite_Icc (fun _ : Fin 4 => -K) (fun _ => K)).image
    (fun c => castQ (hurwitzEmbed c))).subset ?_
  rintro x ⟨⟨q, ⟨c, rfl⟩, rfl⟩, hx⟩
  have hb : ∀ i, -(K : ℝ) ≤ c i ∧ (c i : ℝ) ≤ K := fun i => by
    have := abs_le.1 (coord_bound c hx i)
    constructor <;> linarith [this.1, this.2]
  exact ⟨c, ⟨fun i => by exact_mod_cast (hb i).1, fun i => by exact_mod_cast (hb i).2⟩, rfl⟩

/-! ## 3. The Hecke operators -/

/-- **The Hecke cosets of the Hurwitz modular group have finite sets of representatives at every `n > 0`.** -/
theorem exists_isReps_hurwitz {n : ℝ} (hn : 0 < n) : ∃ R : Finset M2, IsReps hurwitz n R :=
  exists_isReps hurwitz_star hurwitz_leftEuclid hurwitz_intNorm hurwitz_finiteBalls hn

/-- **The Hecke operator `T_n` of the Hurwitz modular group on `ℍ⁵`**: for every `n > 0` there is a finite `R` with
`T_n F(P) = ∑_{r ∈ R} F(r · P)` sending functions invariant under `Γ` to such functions, the same for every choice of `R`. -/
theorem hurwitz_hecke {n : ℝ} (hn : 0 < n) :
    ∃ R : Finset M2, IsReps hurwitz n R ∧
      (∀ F, IsAutomorphic hurwitz F → IsAutomorphic hurwitz (heckeOp R F)) ∧
      ∀ R', IsReps hurwitz n R' → ∀ F, IsAutomorphic hurwitz F → heckeOp R' F = heckeOp R F := by
  obtain ⟨R, hR⟩ := exists_isReps_hurwitz hn
  exact ⟨R, hR, fun F hF => heckeOp_automorphic hn hR hF,
    fun R' hR' F hF => funext fun P => heckeOp_indep hn hR' hR hF P⟩

/-- **Feingold–Kleinschmidt–Nicolai's generators are in the Hurwitz modular group**: `[[1, 1], [0, 1]]`,
`[[0, 1], [1, 0]]`, and `[[u, 0], [0, v]]` for Hurwitz units `u`, `v` (their Prop. 8). -/
theorem fkn_generators :
    (∃ g ∈ Gam hurwitz, (g : M2) = upper 1) ∧ (∃ g ∈ Gam hurwitz, (g : M2) = swap2) ∧
      ∀ u ∈ hurwitz, ∀ v ∈ hurwitz, normSq u = 1 → normSq v = 1 → ∃ g ∈ Gam hurwitz, (g : M2) = diag2 u v :=
  ⟨upper_gam hurwitz_star hurwitz.one_mem, swap2_gam hurwitz_star,
    fun u hu v hv h1 h2 => diag2_gam hurwitz_star hu hv (by rw [h1, h2, one_mul])⟩

end RH.QuaternionRung
