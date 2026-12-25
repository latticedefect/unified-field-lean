/-
  Vendor/Whole/Dec25/GrassmannLevels/ShtukaRatio.lean

  The shtuka's gap joined to the tree's ratio (Tom 2026-12-25: "Join the shtuka gap").

  Searched first. What the tree had, used here by name:

  * `RH.GluedGenus.toHalfStepFamily G p q hward hbal` (`Definitions/Def_U64_GenusHalfStep.lean`): a glued genus
    whose classes have `q + 1` neighbours at `p`, with reciprocal gluing, is a half-step family. So the shtuka
    at `p` is already the kind of object whose step is `RH.PictureJoins.halfStepCLM`.
  * `RH.ShtukaFamily.Shtuka`, `massGap_every_dimension`: at every dimension `8k` and prime `p`, every rational
    eigenvalue is at most `photonCount (8k) p`, strictly below it off the photon on a connected graph.
  * `RH.WittSixteen.wardBalanced16`, `balancedAt_lattices`: the rank-16 genus of the lattices themselves has
    `d16Neighbours p` neighbours per class and reciprocal gluing at every prime, with no hypothesis.
    `RH.D16Rung.offdiag_of_balanced`: `286 a = 405 b`. `massGap_691`: the gap of its walk is `691 t(p)`.
  * `RH.PictureJoins.stepEntry`, `sum_stepEntry_mul`, `halfStepCLM`, `vacuum`: the step in the frame of the
    masses. Its ratio there, `halfStep_hasRatio`, is proved from the half-step bound of Ramanujan, `2√q`.

  The half-step bound `2√q` is the Brandt walk's. It is not the bound of a lattice genus: for rank 16 at
  `p = 2` the photon is `32895` and the other eigenvalue is `1800`, above `2√32894 ≈ 363` (by hand from
  `τ(2) = −24`, not in Lean). So the join cannot go through `halfStep_hasRatio`. It goes through the same
  construction with the genus's own bound:

  * `sum_stepEntry_sq_le_of_bound`, `norm_halfStepCLM_le_of_bound`, **`halfStep_hasRatio_of_bound`**: a
    half-step family whose step is bounded by `R` on the observables of mass zero has
    `HasRatio (halfStepCLM F) (R/(q + 1))`. `RH.PictureJoins.sum_stepEntry_sq_le` is the case `R² = 4q`.
  * `eigen_abs_le_of_bound`: under that bound every eigenvalue off the vacuum is at most `R` in absolute value,
    so the gap of `massGap_every_dimension` is at least `photonCount − R`.
  * **`shtuka_hasRatio_of_bound`**: the shtuka of every dimension `8k`, at a prime with reciprocal gluing.
  * `twoClass_eigen`, `twoClass_bound`, **`twoClass_hasRatio`**, `twoClass_ratio_le_one`: a family with two
    classes acts off the vacuum by the one number `q + 1 − (a + b)`, so its ratio is `|q + 1 − (a + b)|/(q + 1)`.
  * `ratio16_lt_one`, `ratio16_eq`, **`rank16_hasRatio`**, **`rank16_area_minor`**: the rank-16 genus of the
    lattices at every prime, with no hypothesis: the ratio in the transfer operator's definition is
    `|N − 691 t(p)| / N`, `N = d16Neighbours p` and `691 t(p)` the gap of the lattices' walk, and it is below
    one; with it the contraction of areas and the bound on the 2×2 minors of `RatioJoin`.
-/

import Vendor.Whole.Dec25.GrassmannLevels.RatioJoin
import Definitions.Def_U64_GenusHalfStep
import Vendor.Whole.Dec13.ShtukaRungs.ShtukaFamily
import Vendor.Whole.Dec24.WittSixteen.Witt

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GrassmannLevels

open RH.TransferOperator (HasRatio)
open RH.GrassmannLevels.GramForm
open YangMills (HalfStepFamily)
open RH.PictureJoins RH.GluedGenus RH.ShtukaFamily RH.D16Rung RH.Rank16Holonomy RH.WittSixteen

/-! ### A half-step family with any bound off the vacuum -/

section family

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The bound in the frame of the masses, for any constant `R` (`RH.PictureJoins.sum_stepEntry_sq_le` is the
case `R² = 4q`). -/
theorem sum_stepEntry_sq_le_of_bound (F : HalfStepFamily ι) {R : ℝ}
    (hR : ∀ u : ι → ℝ, (∑ i, F.mass i * u i = 0) →
      ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2 ≤ R ^ 2 * ∑ i, F.mass i * u i ^ 2)
    (y : ι → ℝ) (hy : ∑ i, Real.sqrt (F.mass i) * y i = 0) :
    ∑ i, (∑ j, stepEntry F i j * y j) ^ 2 ≤ R ^ 2 / ((F.q : ℝ) + 1) ^ 2 * ∑ i, y i ^ 2 := by
  have hsq : ∀ j, Real.sqrt (F.mass j) ≠ 0 := fun j => (Real.sqrt_pos.mpr (F.mass_pos j)).ne'
  obtain ⟨u, rfl⟩ : ∃ u : ι → ℝ, y = fun j => Real.sqrt (F.mass j) * u j :=
    ⟨fun j => y j / Real.sqrt (F.mass j), funext fun j => (mul_div_cancel₀ _ (hsq j)).symm⟩
  have hu : ∑ i, F.mass i * u i = 0 := by
    rw [← hy]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, Real.mul_self_sqrt (F.mass_pos i).le]
  have hQ : (0 : ℝ) < ((F.q : ℝ) + 1) ^ 2 := by positivity
  have e1 : ∑ i, (∑ j, stepEntry F i j * (Real.sqrt (F.mass j) * u j)) ^ 2 =
      (∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2) / ((F.q : ℝ) + 1) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_stepEntry_mul, mul_pow, div_pow, Real.sq_sqrt (F.mass_pos i).le, mul_div_assoc]
  have e2 : ∑ i, (Real.sqrt (F.mass i) * u i) ^ 2 = ∑ i, F.mass i * u i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (F.mass_pos i).le]
  rw [e1, e2, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hR u hu) hQ.le

/-- Off the vacuum the half-step shrinks every vector by `R/(q + 1)`. -/
theorem norm_halfStepCLM_le_of_bound [Nonempty ι] (F : HalfStepFamily ι) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ u : ι → ℝ, (∑ i, F.mass i * u i = 0) →
      ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2 ≤ R ^ 2 * ∑ i, F.mass i * u i ^ 2)
    (f : EuclideanSpace ℝ ι) (hf : inner ℝ (vacuum F) f = 0) :
    ‖halfStepCLM F f‖ ≤ R / ((F.q : ℝ) + 1) * ‖f‖ := by
  have hM : 0 < ∑ k, F.mass k := Finset.sum_pos (fun i _ => F.mass_pos i) Finset.univ_nonempty
  have hc : (Real.sqrt (∑ k, F.mass k))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hM).ne'
  have h0 : ∑ i, Real.sqrt (F.mass i) * f i = 0 := by
    have h1 : inner ℝ (vacuum F) f = (Real.sqrt (∑ k, F.mass k))⁻¹ * ∑ i, Real.sqrt (F.mass i) * f i := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [RCLike.inner_apply, conj_trivial, vacuum]
      ring
    rw [h1] at hf
    exact (mul_eq_zero.mp hf).resolve_left hc
  have hn : ∀ g : EuclideanSpace ℝ ι, ‖g‖ ^ 2 = ∑ i, g i ^ 2 := fun g => by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  have hr0 : 0 ≤ R / ((F.q : ℝ) + 1) := div_nonneg hR0 (by positivity)
  have h2 : ‖halfStepCLM F f‖ ^ 2 ≤ (R / ((F.q : ℝ) + 1) * ‖f‖) ^ 2 := by
    rw [mul_pow, div_pow, hn, hn]
    exact sum_stepEntry_sq_le_of_bound F hR (fun i => f i) h0
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hr0 (norm_nonneg f)) two_ne_zero).mp h2

/-- **A half-step family with a bound `R` off the vacuum has the transfer operator's ratio `R/(q + 1)`.** -/
theorem halfStep_hasRatio_of_bound [Nonempty ι] (F : HalfStepFamily ι) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ u : ι → ℝ, (∑ i, F.mass i * u i = 0) →
      ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2 ≤ R ^ 2 * ∑ i, F.mass i * u i ^ 2) :
    HasRatio (halfStepCLM F) (R / ((F.q : ℝ) + 1)) :=
  ⟨1, vacuum F, one_pos, norm_vacuum F, by rw [halfStepCLM_vacuum, one_smul],
    fun f hf => by simpa using norm_halfStepCLM_le_of_bound F hR0 hR f hf⟩

/-- **Under the bound, every eigenvalue off the vacuum is at most `R` in absolute value.** -/
theorem eigen_abs_le_of_bound (F : HalfStepFamily ι) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ u : ι → ℝ, (∑ i, F.mass i * u i = 0) →
      ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2 ≤ R ^ 2 * ∑ i, F.mass i * u i ^ 2)
    (u : ι → ℝ) (lam : ℝ) (hu : ∀ i, ∑ j, (F.count i j : ℝ) * u j = lam * u i)
    (hperp : ∑ i, F.mass i * u i = 0) (hne : u ≠ 0) : |lam| ≤ R := by
  have h := hR u hperp
  have e : ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2 = lam ^ 2 * ∑ i, F.mass i * u i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hu i]; ring
  rw [e] at h
  obtain ⟨i₀, hi₀⟩ : ∃ i, u i ≠ 0 := by
    by_contra hcon
    exact hne (funext fun i => by simpa using not_exists.mp hcon i)
  have hpos : 0 < ∑ i, F.mass i * u i ^ 2 :=
    Finset.sum_pos' (fun i _ => mul_nonneg (F.mass_pos i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ _, mul_pos (F.mass_pos i₀) (by positivity)⟩
  exact abs_le_of_sq_le_sq (le_of_mul_le_mul_right h hpos) hR0

end family

/-! ### The shtuka of every dimension -/

/-- **The shtuka's ratio.** For the shtuka of dimension `8k` at a prime `p` where its gluing is reciprocal:
if its gluing is bounded by `R` on the observables of mass zero, the averaged step of its half-step family
has the transfer operator's ratio `R / photonCount (8k) p`. -/
theorem shtuka_hasRatio_of_bound {k : ℕ} (S : Shtuka k) (p : ℕ) (hp : p.Prime) {q : ℕ}
    (hq : photonCount (8 * k) p = q + 1) (hbal : BalancedAt S.G p) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ u : S.G.ι → ℝ, (∑ i, 1 / (S.G.aut i : ℝ) * u i = 0) →
      ∑ i, 1 / (S.G.aut i : ℝ) * (∑ j, (S.G.nbr p i j : ℝ) * u j) ^ 2
        ≤ R ^ 2 * ∑ i, 1 / (S.G.aut i : ℝ) * u i ^ 2) :
    HasRatio (halfStepCLM (toHalfStepFamily S.G p q (fun i => (S.kneser p hp i).trans hq) hbal))
      (R / ((q : ℝ) + 1)) := by
  have := S.nonempty
  exact halfStep_hasRatio_of_bound _ hR0 hR

/-! ### Two classes -/

section twoClass

/-- A family with two classes acts on the observables of mass zero by the number `q + 1 − (a + b)`, `a` and `b`
the two counts between the classes. -/
theorem twoClass_eigen (F : HalfStepFamily (Fin 2)) (u : Fin 2 → ℝ) (hu : ∑ i, F.mass i * u i = 0)
    (i : Fin 2) :
    ∑ j, (F.count i j : ℝ) * u j
      = ((F.q : ℝ) + 1 - ((F.count 0 1 : ℝ) + (F.count 1 0 : ℝ))) * u i := by
  rw [Fin.sum_univ_two] at hu
  have w0 : (F.count 0 0 : ℝ) + (F.count 0 1 : ℝ) = (F.q : ℝ) + 1 := by
    have h := F.ward 0
    rw [Fin.sum_univ_two] at h
    exact_mod_cast h
  have w1 : (F.count 1 0 : ℝ) + (F.count 1 1 : ℝ) = (F.q : ℝ) + 1 := by
    have h := F.ward 1
    rw [Fin.sum_univ_two] at h
    exact_mod_cast h
  have key : (F.count 0 1 : ℝ) * u 1 + (F.count 1 0 : ℝ) * u 0 = 0 := by
    have h1 : F.mass 1 * ((F.count 0 1 : ℝ) * u 1 + (F.count 1 0 : ℝ) * u 0) = 0 := by
      linear_combination (F.count 0 1 : ℝ) * hu - u 0 * F.balance 0 1
    exact (mul_eq_zero.mp h1).resolve_left (F.mass_pos 1).ne'
  rw [Fin.sum_univ_two]
  fin_cases i
  · show (F.count 0 0 : ℝ) * u 0 + (F.count 0 1 : ℝ) * u 1 = _ * u 0
    linear_combination u 0 * w0 + key
  · show (F.count 1 0 : ℝ) * u 0 + (F.count 1 1 : ℝ) * u 1 = _ * u 1
    linear_combination u 1 * w1 + key

/-- The bound of a family with two classes, with equality. -/
theorem twoClass_bound (F : HalfStepFamily (Fin 2)) (u : Fin 2 → ℝ) (hu : ∑ i, F.mass i * u i = 0) :
    ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2
      ≤ |(F.q : ℝ) + 1 - ((F.count 0 1 : ℝ) + (F.count 1 0 : ℝ))| ^ 2 * ∑ i, F.mass i * u i ^ 2 := by
  rw [sq_abs, Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by rw [twoClass_eigen F u hu i]; ring)

/-- **A family with two classes has the ratio `|q + 1 − (a + b)| / (q + 1)`.** -/
theorem twoClass_hasRatio (F : HalfStepFamily (Fin 2)) :
    HasRatio (halfStepCLM F)
      (|(F.q : ℝ) + 1 - ((F.count 0 1 : ℝ) + (F.count 1 0 : ℝ))| / ((F.q : ℝ) + 1)) :=
  halfStep_hasRatio_of_bound F (abs_nonneg _) (twoClass_bound F)

/-- That ratio is at most one. -/
theorem twoClass_ratio_le_one (F : HalfStepFamily (Fin 2)) :
    |(F.q : ℝ) + 1 - ((F.count 0 1 : ℝ) + (F.count 1 0 : ℝ))| / ((F.q : ℝ) + 1) ≤ 1 := by
  have w0 : (F.count 0 0 : ℝ) + (F.count 0 1 : ℝ) = (F.q : ℝ) + 1 := by
    have h := F.ward 0
    rw [Fin.sum_univ_two] at h
    exact_mod_cast h
  have w1 : (F.count 1 0 : ℝ) + (F.count 1 1 : ℝ) = (F.q : ℝ) + 1 := by
    have h := F.ward 1
    rw [Fin.sum_univ_two] at h
    exact_mod_cast h
  have h00 : (0 : ℝ) ≤ F.count 0 0 := Nat.cast_nonneg _
  have h01 : (0 : ℝ) ≤ F.count 0 1 := Nat.cast_nonneg _
  have h10 : (0 : ℝ) ≤ F.count 1 0 := Nat.cast_nonneg _
  have h11 : (0 : ℝ) ≤ F.count 1 1 := Nat.cast_nonneg _
  rw [div_le_one (by positivity)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A family with two classes whose cross counts satisfy `0 < b < a` has ratio below one. -/
theorem twoClass_ratio_lt_one (F : HalfStepFamily (Fin 2)) (hb : 0 < F.count 1 0)
    (hba : F.count 1 0 < F.count 0 1) :
    |(F.q : ℝ) + 1 - ((F.count 0 1 : ℝ) + (F.count 1 0 : ℝ))| / ((F.q : ℝ) + 1) < 1 := by
  have w0 : (F.count 0 0 : ℝ) + (F.count 0 1 : ℝ) = (F.q : ℝ) + 1 := by
    have h := F.ward 0
    rw [Fin.sum_univ_two] at h
    exact_mod_cast h
  have h00 : (0 : ℝ) ≤ F.count 0 0 := Nat.cast_nonneg _
  have hb' : (0 : ℝ) < F.count 1 0 := by exact_mod_cast hb
  have hba' : (F.count 1 0 : ℝ) < F.count 0 1 := by exact_mod_cast hba
  rw [div_lt_one (by positivity)]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end twoClass

/-! ### Rank 16, every prime, no hypothesis -/

section rank16

/-- The half-step family of the rank-16 genus of the lattices at a prime `p`: counts the lattices' own
neighbour counts, masses `1/|Aut|`, `q + 1 = d16Neighbours p`. -/
def family16 {p : ℕ} (hp : p.Prime) {q : ℕ} (hq : d16Neighbours p = q + 1) :
    HalfStepFamily (rank16 genusNbr).ι :=
  toHalfStepFamily (rank16 genusNbr) p q (fun i => ((wardBalanced16 p hp).1 i).trans hq)
    (wardBalanced16 p hp).2

/-- The ratio of the rank-16 step at `p`: `|N − (a + b)| / N`, `N = d16Neighbours p` and `a`, `b` the numbers of
`p`-neighbours of `E8 ⊕ E8` in the class of `D16⁺` and back. -/
def ratio16 (p q : ℕ) : ℝ :=
  |(q : ℝ) + 1 - (((rank16 genusNbr).nbr p 0 1 : ℝ) + ((rank16 genusNbr).nbr p 1 0 : ℝ))| / ((q : ℝ) + 1)

/-- **The rank-16 ratio is below one at every prime**: both cross counts are positive
(`RH.PlaneJoins.nbr_cross_pos`) and reciprocity gives `286 a = 405 b` (`offdiag_of_balanced`), so `0 < b < a`. -/
theorem ratio16_lt_one {p : ℕ} (hp : p.Prime) {q : ℕ} (hq : d16Neighbours p = q + 1) : ratio16 p q < 1 := by
  obtain ⟨ha, hb⟩ := RH.PlaneJoins.nbr_cross_pos hp
  have hrec := offdiag_of_balanced genusNbr p (wardBalanced16 p hp).2
  have hba : (rank16 genusNbr).nbr p 1 0 < (rank16 genusNbr).nbr p 0 1 := by omega
  exact twoClass_ratio_lt_one (family16 hp hq) hb hba

/-- The ratio in the tree's gap: `|N − 691 t(p)| / N`, `691 t(p)` the gap of the lattices' walk
(`RH.WittSixteen.massGap_691`, `gap_eq_691`). -/
theorem ratio16_eq {p : ℕ} (hp : p.Prime) (q : ℕ) :
    ratio16 p q = |(q : ℝ) + 1 - 691 * (cuspT genusNbr p : ℝ)| / ((q : ℝ) + 1) := by
  have h := (gap_eq_691 genusNbr p (wardBalanced16 p hp).2).2.1
  have h' : ((rank16 genusNbr).nbr p 0 1 : ℝ) + ((rank16 genusNbr).nbr p 1 0 : ℝ)
      = 691 * (cuspT genusNbr p : ℝ) := by exact_mod_cast h
  unfold ratio16
  rw [h']

/-- **The rank-16 shtuka has the transfer operator's ratio at every prime, with no hypothesis**, and the
ratio is below one. -/
theorem rank16_hasRatio {p : ℕ} (hp : p.Prime) {q : ℕ} (hq : d16Neighbours p = q + 1) :
    HasRatio (halfStepCLM (family16 hp hq)) (ratio16 p q) ∧ ratio16 p q < 1 :=
  ⟨twoClass_hasRatio (family16 hp hq), ratio16_lt_one hp hq⟩

/-- **Areas and minors of the rank-16 shtuka at every prime, with no hypothesis.** -/
theorem rank16_area_minor {p : ℕ} (hp : p.Prime) {q : ℕ} (hq : d16Neighbours p = q + 1) :
    ∃ (lam : ℝ) (Ω : EuclideanSpace ℝ (rank16 genusNbr).ι), 0 < lam ∧ ‖Ω‖ = 1 ∧
      halfStepCLM (family16 hp hq) Ω = lam • Ω ∧
      (∀ u v, gramDet ℝ (lam⁻¹ • halfStepCLM (family16 hp hq) u) (lam⁻¹ • halfStepCLM (family16 hp hq) v)
        ≤ ratio16 p q ^ 2 * gramDet ℝ u v) ∧
      ∀ u v u' v',
        ‖crossGram ℝ u v (lam⁻¹ • halfStepCLM (family16 hp hq) u') (lam⁻¹ • halfStepCLM (family16 hp hq) v')‖ ^ 2
          ≤ ratio16 p q ^ 2 * (gramDet ℝ u v * gramDet ℝ u' v') :=
  hasRatio_area_minor (halfStepCLM_symm _) (rank16_hasRatio hp hq).1
    (div_nonneg (abs_nonneg _) (by positivity)) (rank16_hasRatio hp hq).2.le

end rank16

end RH.GrassmannLevels

#print axioms RH.GrassmannLevels.halfStep_hasRatio_of_bound
#print axioms RH.GrassmannLevels.shtuka_hasRatio_of_bound
#print axioms RH.GrassmannLevels.twoClass_hasRatio
#print axioms RH.GrassmannLevels.rank16_hasRatio
#print axioms RH.GrassmannLevels.ratio16_eq
#print axioms RH.GrassmannLevels.rank16_area_minor
