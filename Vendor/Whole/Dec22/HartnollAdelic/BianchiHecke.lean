import Vendor.Whole.Dec22.QuaternionRung.Hurwitz

/-!
# The Hecke operators of the rungs below the Hurwitz order: `ℤ`, `ℤ[i]`, `ℤ[ω]`

`RH.QuaternionRung` builds the Hecke operator `T_n` of the modular group `Gam O = {S over O : δ(S S†) = 1}` acting on `ℍ⁵`
for any subring `O ⊆ ℍ[ℝ]` with left division, integral norms and finitely many elements of bounded norm
(`exists_isReps`, `heckeOp_automorphic`), and applies it to the Hurwitz order (`hurwitz_hecke`). Here three subrings of the
Hurwitz order get the same operator.

* `ints`, `gaussian`, `eisenstein`: `ℤ`, `ℤ[i] = {a + bi}` and `ℤ[ω] = {a + bω}` with `ω = (−1 + i + j + k)/2`, a Hurwitz unit
  with `ω² + ω + 1 = 0`.
* `ints_le_gaussian`, `ints_le_eisenstein`, `gaussian_le_hurwitz`, `eisenstein_le_hurwitz`, `modular_ladder`: the subrings
  and their modular groups nest, `Gam ℤ ≤ Gam ℤ[i], Gam ℤ[ω] ≤ Gam Hurwitz`.
* `gaussian_leftEuclid`, `eisenstein_leftEuclid`, `ints_leftEuclid`: left division with remainder, by rounding in the
  plane of each subring.
* `gaussian_hecke`, `eisenstein_hecke`, `ints_hecke`: `T_n` exists for each at every `n > 0`, keeps invariant functions
  invariant, and does not depend on the representatives.
* `bianchi_generators`: the translations by `1` and `i` (resp. `ω`) and the swap are in `Gam ℤ[i]` (resp. `Gam ℤ[ω]`).

Why it is here: `Gam ℤ[i]` and `Gam ℤ[ω]` contain the Bianchi groups of De Clerck–Hartnoll–Yang's 5d billiards
(arXiv:2507.08788), the `ℂ` rung between Hartnoll–Yang's `ℍ²` (`RH.BilliardBound`) and the quaternionic rung of
`RH.QuaternionRung` on the ladder of `RH.SelbergHalf.ladder_axes`. The operators of the rungs are now one construction.
-/

set_option autoImplicit false

namespace RH.QuaternionRung

open Matrix Quaternion DesertOctavian.V172
open scoped Quaternion Matrix

/-! ## 0. A named constructor -/

/-- The quaternion `a + bi + cj + dk`. -/
def qmk (a b c d : ℝ) : ℍ[ℝ] := ⟨a, b, c, d⟩

@[simp] theorem qmk_re (a b c d : ℝ) : (qmk a b c d).re = a := rfl
@[simp] theorem qmk_imI (a b c d : ℝ) : (qmk a b c d).imI = b := rfl
@[simp] theorem qmk_imJ (a b c d : ℝ) : (qmk a b c d).imJ = c := rfl
@[simp] theorem qmk_imK (a b c d : ℝ) : (qmk a b c d).imK = d := rfl

/-- `c⁻¹ = (normSq c)⁻¹ • c̄`. -/
theorem inv_eq (c : ℍ[ℝ]) : c⁻¹ = (normSq c)⁻¹ • star c := rfl

theorem normSq_eq (q : ℍ[ℝ]) : normSq q = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := normSq_def' q

/-! ## 1. The subrings -/

/-- `ℤ` in the real quaternions. -/
def ints : Subring ℍ[ℝ] where
  carrier := {x | ∃ a : ℤ, x = qmk a 0 0 0}
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, by ext <;> simp⟩
  one_mem' := ⟨1, by ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by ext <;> simp⟩
  zero_mem' := ⟨0, by ext <;> simp⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, by ext <;> simp⟩

/-- **The Gaussian integers** `ℤ[i] = {a + bi}`. -/
def gaussian : Subring ℍ[ℝ] where
  carrier := {x | ∃ a b : ℤ, x = qmk a b 0 0}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a * c - b * d, a * d + b * c, by ext <;> simp <;> ring⟩
  one_mem' := ⟨1, 0, by ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by ext <;> simp⟩
  zero_mem' := ⟨0, 0, by ext <;> simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by ext <;> simp⟩

/-- **The Eisenstein integers** `ℤ[ω] = {a + bω}`, `ω = (−1 + i + j + k)/2`: `a + bω = (a − b/2) + (b/2)(i + j + k)`. -/
def eisenstein : Subring ℍ[ℝ] where
  carrier := {x | ∃ a b : ℤ, x = qmk ((a : ℝ) - b / 2) ((b : ℝ) / 2) ((b : ℝ) / 2) ((b : ℝ) / 2)}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a * c - b * d, a * d + b * c - b * d, by ext <;> simp <;> ring⟩
  one_mem' := ⟨1, 0, by ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by ext <;> simp <;> ring⟩
  zero_mem' := ⟨0, 0, by ext <;> simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by ext <;> simp <;> ring⟩

/-- `ω = (−1 + i + j + k)/2` is in `ℤ[ω]` and satisfies `ω² + ω + 1 = 0`. -/
theorem omega_mem : qmk (-1 / 2) (1 / 2) (1 / 2) (1 / 2) ∈ eisenstein ∧
    qmk (-1 / 2) (1 / 2) (1 / 2) (1 / 2) ^ 2 + qmk (-1 / 2) (1 / 2) (1 / 2) (1 / 2) + 1 = 0 := by
  refine ⟨⟨0, 1, by ext <;> norm_num⟩, ?_⟩
  ext <;> simp [pow_two] <;> norm_num

/-! ## 2. The ladder of subrings and of modular groups -/

theorem ints_le_gaussian : ints ≤ gaussian := by
  rintro _ ⟨a, rfl⟩
  exact ⟨a, 0, by ext <;> simp⟩

theorem ints_le_eisenstein : ints ≤ eisenstein := by
  rintro _ ⟨a, rfl⟩
  exact ⟨a, 0, by ext <;> simp⟩

theorem gaussian_le_hurwitz : gaussian ≤ hurwitz := by
  rintro _ ⟨a, b, rfl⟩
  exact mem_hurwitz.2 ⟨hurwitzEmbed ![a, b, 0, 0], ⟨_, rfl⟩, by ext <;> simp⟩

theorem eisenstein_le_hurwitz : eisenstein ≤ hurwitz := by
  rintro _ ⟨a, b, rfl⟩
  refine mem_hurwitz.2 ⟨hurwitzEmbed ![a - b, 0, 0, b], ⟨_, rfl⟩, ?_⟩
  ext <;> simp <;> ring

/-- A larger ring has a larger modular group. -/
theorem gam_mono {O O' : Subring ℍ[ℝ]} (h : O ≤ O') : Gam O ≤ Gam O' :=
  fun _ ⟨h1, h2, h3⟩ => ⟨fun i j => h (h1 i j), fun i j => h (h2 i j), h3⟩

/-- **The modular groups nest**: `Gam ℤ ≤ Gam ℤ[i] ≤ Gam Hurwitz` and `Gam ℤ ≤ Gam ℤ[ω] ≤ Gam Hurwitz`. -/
theorem modular_ladder :
    Gam ints ≤ Gam gaussian ∧ Gam gaussian ≤ Gam hurwitz ∧ Gam ints ≤ Gam eisenstein ∧ Gam eisenstein ≤ Gam hurwitz :=
  ⟨gam_mono ints_le_gaussian, gam_mono gaussian_le_hurwitz, gam_mono ints_le_eisenstein,
    gam_mono eisenstein_le_hurwitz⟩

/-! ## 3. Conjugation, integral norms, finite balls -/

theorem intNorm_of_le {O : Subring ℍ[ℝ]} (h : O ≤ hurwitz) : IntNorm O := fun x hx => hurwitz_intNorm x (h hx)

theorem finiteBalls_of_le {O : Subring ℍ[ℝ]} (h : O ≤ hurwitz) : FiniteBalls O := fun m =>
  (hurwitz_finiteBalls m).subset fun _ hx => ⟨h hx.1, hx.2⟩

theorem ints_star : ∀ x ∈ ints, star x ∈ ints := by
  rintro _ ⟨a, rfl⟩
  exact ⟨a, by ext <;> simp⟩

theorem gaussian_star : ∀ x ∈ gaussian, star x ∈ gaussian := by
  rintro _ ⟨a, b, rfl⟩
  exact ⟨a, -b, by ext <;> simp⟩

theorem eisenstein_star : ∀ x ∈ eisenstein, star x ∈ eisenstein := by
  rintro _ ⟨a, b, rfl⟩
  exact ⟨a - b, -b, by ext <;> simp <;> ring⟩

/-! ## 4. Left division by rounding -/

/-- Left division follows from a nearby element of `O` to every quotient `a c⁻¹`. -/
theorem leftEuclid_of_near (O : Subring ℍ[ℝ])
    (hP : ∀ a ∈ O, ∀ c ∈ O, c ≠ 0 → ∃ q ∈ O, normSq (a * c⁻¹ - q) < 1) : LeftEuclid O := by
  intro a ha c hc hc0
  obtain ⟨q, hq, hlt⟩ := hP a ha c hc hc0
  refine ⟨q, hq, ?_⟩
  have e : a - q * c = (a * c⁻¹ - q) * c := by rw [sub_mul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
  rw [e, map_mul]
  have hpos : 0 < normSq c := lt_of_le_of_ne normSq_nonneg (Ne.symm (mt normSq_eq_zero.1 hc0))
  nlinarith

theorem sq_sub_round_le (x : ℝ) : (x - round x) ^ 2 ≤ 1 / 4 := by
  have h := abs_sub_round x
  rw [abs_le] at h
  nlinarith [h.1, h.2]

theorem inv_imJ_imK {c : ℍ[ℝ]} (hJ : c.imJ = 0) (hK : c.imK = 0) : c⁻¹.imJ = 0 ∧ c⁻¹.imK = 0 := by
  rw [inv_eq]
  simp [hJ, hK]

theorem gaussian_leftEuclid : LeftEuclid gaussian := by
  refine leftEuclid_of_near gaussian ?_
  rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ -
  set x : ℍ[ℝ] := qmk a b 0 0 * (qmk c d 0 0)⁻¹ with hx
  obtain ⟨hJ, hK⟩ := inv_imJ_imK (c := qmk c d 0 0) rfl rfl
  have xJ : x.imJ = 0 := by rw [hx]; simp [hJ, hK]
  have xK : x.imK = 0 := by rw [hx]; simp [hJ, hK]
  refine ⟨qmk (round x.re : ℤ) (round x.imI : ℤ) 0 0, ⟨round x.re, round x.imI, rfl⟩, ?_⟩
  rw [normSq_eq]
  simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, qmk_re, qmk_imI, qmk_imJ,
    qmk_imK, xJ, xK]
  have h1 := sq_sub_round_le x.re
  have h2 := sq_sub_round_le x.imI
  simp only [sub_zero, zero_pow two_ne_zero, add_zero]
  linarith

theorem inv_eis {c : ℍ[ℝ]} (h1 : c.imI = c.imJ) (h2 : c.imJ = c.imK) : c⁻¹.imI = c⁻¹.imJ ∧ c⁻¹.imJ = c⁻¹.imK := by
  rw [inv_eq]
  simp [h1, h2]

theorem eisenstein_leftEuclid : LeftEuclid eisenstein := by
  refine leftEuclid_of_near eisenstein ?_
  rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ -
  set y : ℍ[ℝ] := (qmk ((c : ℝ) - d / 2) ((d : ℝ) / 2) ((d : ℝ) / 2) ((d : ℝ) / 2))⁻¹ with hy
  obtain ⟨y1, y2⟩ := inv_eis (c := qmk ((c : ℝ) - d / 2) ((d : ℝ) / 2) ((d : ℝ) / 2) ((d : ℝ) / 2)) rfl rfl
  rw [← hy] at y1 y2
  set x : ℍ[ℝ] := qmk ((a : ℝ) - b / 2) ((b : ℝ) / 2) ((b : ℝ) / 2) ((b : ℝ) / 2) * y with hx
  have yJ : y.imJ = y.imI := y1.symm
  have yK : y.imK = y.imI := (y1.trans y2).symm
  have x1 : x.imI = x.imJ := by
    rw [hx]
    simp only [Quaternion.imI_mul, Quaternion.imJ_mul, qmk_re, qmk_imI, qmk_imJ, qmk_imK, yJ, yK]
    ring
  have x2 : x.imJ = x.imK := by
    rw [hx]
    simp only [Quaternion.imJ_mul, Quaternion.imK_mul, qmk_re, qmk_imI, qmk_imJ, qmk_imK, yJ, yK]
    ring
  -- `x = s + vω` with `v = 2 Im x`, `s = Re x + Im x`
  set v : ℝ := 2 * x.imI with hv
  set s : ℝ := x.re + x.imI with hs
  refine ⟨qmk ((round s : ℤ) - (round v : ℤ) / 2) ((round v : ℤ) / 2) ((round v : ℤ) / 2) ((round v : ℤ) / 2),
    ⟨round s, round v, rfl⟩, ?_⟩
  rw [normSq_eq]
  simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, qmk_re, qmk_imI, qmk_imJ,
    qmk_imK]
  rw [← x2, ← x1]
  have ex : x.re = s - v / 2 := by rw [hs, hv]; ring
  have ei : x.imI = v / 2 := by rw [hv]; ring
  rw [ex, ei]
  have hA := sq_sub_round_le s
  have hB := sq_sub_round_le v
  have hAB := sq_nonneg (s - round s + (v - round v))
  push_cast
  nlinarith [hA, hB, hAB]

theorem ints_leftEuclid : LeftEuclid ints := by
  refine leftEuclid_of_near ints ?_
  rintro _ ⟨a, rfl⟩ _ ⟨c, rfl⟩ -
  set x : ℍ[ℝ] := qmk a 0 0 0 * (qmk c 0 0 0)⁻¹ with hx
  have hI : (qmk c 0 0 0)⁻¹.imI = 0 := by rw [inv_eq]; simp
  obtain ⟨hJ, hK⟩ := inv_imJ_imK (c := qmk c 0 0 0) rfl rfl
  have xI : x.imI = 0 := by rw [hx]; simp [hI, hJ, hK]
  have xJ : x.imJ = 0 := by rw [hx]; simp [hI, hJ, hK]
  have xK : x.imK = 0 := by rw [hx]; simp [hI, hJ, hK]
  refine ⟨qmk (round x.re : ℤ) 0 0 0, ⟨round x.re, rfl⟩, ?_⟩
  rw [normSq_eq]
  simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, qmk_re, qmk_imI, qmk_imJ,
    qmk_imK, xI, xJ, xK]
  have h1 := sq_sub_round_le x.re
  simp only [sub_zero, zero_pow two_ne_zero, add_zero]
  linarith

/-! ## 5. The Hecke operators -/

/-- **The Hecke operator `T_n` of the Gaussian modular group** on `ℍ⁵`, at every `n > 0`. -/
theorem gaussian_hecke {n : ℝ} (hn : 0 < n) :
    ∃ R : Finset M2, IsReps gaussian n R ∧
      (∀ F, IsAutomorphic gaussian F → IsAutomorphic gaussian (heckeOp R F)) ∧
      ∀ R', IsReps gaussian n R' → ∀ F, IsAutomorphic gaussian F → heckeOp R' F = heckeOp R F := by
  obtain ⟨R, hR⟩ := exists_isReps gaussian_star gaussian_leftEuclid (intNorm_of_le gaussian_le_hurwitz)
    (finiteBalls_of_le gaussian_le_hurwitz) hn
  exact ⟨R, hR, fun F hF => heckeOp_automorphic hn hR hF,
    fun R' hR' F hF => funext fun P => heckeOp_indep hn hR' hR hF P⟩

/-- **The Hecke operator `T_n` of the Eisenstein modular group** on `ℍ⁵`, at every `n > 0`. -/
theorem eisenstein_hecke {n : ℝ} (hn : 0 < n) :
    ∃ R : Finset M2, IsReps eisenstein n R ∧
      (∀ F, IsAutomorphic eisenstein F → IsAutomorphic eisenstein (heckeOp R F)) ∧
      ∀ R', IsReps eisenstein n R' → ∀ F, IsAutomorphic eisenstein F → heckeOp R' F = heckeOp R F := by
  obtain ⟨R, hR⟩ := exists_isReps eisenstein_star eisenstein_leftEuclid (intNorm_of_le eisenstein_le_hurwitz)
    (finiteBalls_of_le eisenstein_le_hurwitz) hn
  exact ⟨R, hR, fun F hF => heckeOp_automorphic hn hR hF,
    fun R' hR' F hF => funext fun P => heckeOp_indep hn hR' hR hF P⟩

/-- **The Hecke operator `T_n` of the integral modular group** on `ℍ⁵`, at every `n > 0`. -/
theorem ints_hecke {n : ℝ} (hn : 0 < n) :
    ∃ R : Finset M2, IsReps ints n R ∧
      (∀ F, IsAutomorphic ints F → IsAutomorphic ints (heckeOp R F)) ∧
      ∀ R', IsReps ints n R' → ∀ F, IsAutomorphic ints F → heckeOp R' F = heckeOp R F := by
  have hle : ints ≤ hurwitz := le_trans ints_le_gaussian gaussian_le_hurwitz
  obtain ⟨R, hR⟩ := exists_isReps ints_star ints_leftEuclid (intNorm_of_le hle) (finiteBalls_of_le hle) hn
  exact ⟨R, hR, fun F hF => heckeOp_automorphic hn hR hF,
    fun R' hR' F hF => funext fun P => heckeOp_indep hn hR' hR hF P⟩

/-- **The generators of the Bianchi groups**: the translations by `1` and by `i` and the swap are in `Gam ℤ[i]`; the
translations by `1` and by `ω` and the swap are in `Gam ℤ[ω]`. -/
theorem bianchi_generators :
    (∃ g ∈ Gam gaussian, (g : M2) = upper 1) ∧ (∃ g ∈ Gam gaussian, (g : M2) = upper (qmk 0 1 0 0)) ∧
      (∃ g ∈ Gam gaussian, (g : M2) = swap2) ∧
    (∃ g ∈ Gam eisenstein, (g : M2) = upper 1) ∧
      (∃ g ∈ Gam eisenstein, (g : M2) = upper (qmk (-1 / 2) (1 / 2) (1 / 2) (1 / 2))) ∧
      (∃ g ∈ Gam eisenstein, (g : M2) = swap2) :=
  ⟨upper_gam gaussian_star gaussian.one_mem, upper_gam gaussian_star ⟨0, 1, by ext <;> simp⟩, swap2_gam gaussian_star,
    upper_gam eisenstein_star eisenstein.one_mem, upper_gam eisenstein_star omega_mem.1, swap2_gam eisenstein_star⟩

end RH.QuaternionRung
