import Mathlib
import Vendor.Whole.Dec25.PictureJoins.WalkRatio
import Vendor.Whole.Dec24.WittSixteen.Witt
import Vendor.Whole.Dec24.D16Rung.TwoTableD
import Vendor.Dec12.Rank16Count
import Definitions.Def_U64_GenusHalfStep

/-!
# The gluing walk of a genus in the transfer operator's shape: Brandt, rank 8 and rank 16 as instances

Tom, 2026-12-25: "you should be putting a bunch of agents to stitch all this stuff together".

The transfer operator's gap is `RH.TransferOperator.HasRatio T r` (`Vendor/Whole/Dec23/TransferOperator/KernelGap.lean`).
`RH.PictureJoins.halfStep_hasRatio` (`Vendor/Whole/Dec25/PictureJoins/WalkRatio.lean`) puts the Brandt walk in it, with the
ratio `2√q/(q + 1)` from the bound of Ramanujan. The rank-16 walk is not Ramanujan in that sense (its second eigenvalue is
of size `p¹⁰` against `√(q + 1) ~ p⁷`), so this file states the general theorem with the ratio as a parameter, and reads
the three walks off it.

Used by name: `halfStepCLM`, `halfStepCLM_symm`, `halfStepCLM_vacuum`, `norm_vacuum`, `vacuum`, `sum_stepEntry_mul`,
`stepEntry` (`RH.PictureJoins`, `WalkRatio.lean`); `RH.TransferCluster.hasRatio_cluster` (`VacuumCluster.lean`);
`YangMills.HalfStepFamily` and its `Ramanujan`, `r`, `r_sq_vendored`, `r_nonneg_vendored`, `kappa`
(`Definitions/Def_U64_LatticeClasses.lean`, `Vendor/Nov17/LatticeClasses.lean`); `RH.GluedGenus.toHalfStepFamily`,
`rank8At` (`Definitions/Def_U64_GenusHalfStep.lean`); `RH.WittSixteen.wardBalanced16` (`Vendor/Whole/Dec24/WittSixteen/
Witt.lean`); `RH.D16Rung.offdiag_of_balanced`, `gap_eq_691`, `N16_eq` (`D16Rung/Gap.lean`); `RH.D16Rung.latNbr_pos`
(`TwoNeighbours.lean`), `rank16_nbr_eq_latNbr` (`TwoTableD.lean`); `RH.GluedGenus.cuspT_two_vendored`
(`Vendor/Dec12/Congruence691.lean`), `count_two_vendored` (`Vendor/Dec12/Rank16Count.lean`).

New here:
* **`SecondBound F r`** and **`hasRatio_of_secondBound`**: for a half-step family whose step, on the observables of weighted
  sum zero, is at most `r (q + 1)` in the masses' norm, `HasRatio (halfStepCLM F) r`. With `cluster_of_secondBound`, the
  correlations decay like `rᵗ`.
* **`ramanujan_secondBound`**: the bound of Ramanujan is `SecondBound F F.r`, so `halfStep_hasRatio` is an instance.
* **`two_class_secondBound`**: every family on two classes has the exact ratio `|N − a − b| / N` (`N = q + 1`, `a`, `b` the
  two cross counts): the observable of weighted sum zero is an eigenvector with eigenvalue `N − a − b`.
* **`glued_hasRatio`**: the same for the gluing operator `heckeAt G p` of any glued genus with Kneser's row sums and
  reciprocity at `p` (`RH.GluedGenus.toHalfStepFamily`).
* **`rank16_hasRatio`**: the rank-16 walk of the lattices `E8 ⊕ E8`, `D16⁺` (`rank16 genusNbr`) at every prime `p`, with no
  hypothesis: `HasRatio` with ratio `r16 p = |N − 691 t(p)| / N`, `N = d16Neighbours p`, and `r16 p < 1`. At `p = 2`,
  `r16 2 = 40/731` (`r16_two`).
* **`rank8_hasRatio`**: rank 8 (one class, `E8`): ratio `0`.
* **`CountCLAt`**, **`countCL_iff_at`**, **`countCLAt_two`**: `CountCL` prime by prime; at `2` it holds for every `nbrOdd`
  (the count at 2 is the lattices' own, `count_two_vendored`). **`r16_of_countCLAt`**: where it holds, the ratio is
  `|mu16 p| / N16 p`, the Chenevier–Lannes eigenvalue over the row sum.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Rank16Joins

open RH.TransferOperator (HasRatio)
open YangMills (HalfStepFamily)
open RH.PictureJoins RH.GluedGenus RH.Rank16Holonomy

/-! ## 1. The general theorem -/

section General

variable {ι : Type*} [Fintype ι]

/-- **The second bound with ratio `r`**: on the observables of weighted sum zero, the sum over the half-steps is at most
`r (q + 1)` in the masses' norm. -/
def SecondBound (F : HalfStepFamily ι) (r : ℝ) : Prop :=
  ∀ u : ι → ℝ, (∑ i, F.mass i * u i = 0) →
    ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2 ≤ (r * ((F.q : ℝ) + 1)) ^ 2 * ∑ i, F.mass i * u i ^ 2

/-- The bound in the frame of the masses. -/
theorem sum_stepEntry_sq_le_of_bound (F : HalfStepFamily ι) {r : ℝ} (hB : SecondBound F r) (y : ι → ℝ)
    (hy : ∑ i, Real.sqrt (F.mass i) * y i = 0) :
    ∑ i, (∑ j, stepEntry F i j * y j) ^ 2 ≤ r ^ 2 * ∑ i, y i ^ 2 := by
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
  rw [e1, e2, div_le_iff₀ hQ]
  have h := hB u hu
  calc ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2
      ≤ (r * ((F.q : ℝ) + 1)) ^ 2 * ∑ i, F.mass i * u i ^ 2 := h
    _ = r ^ 2 * (∑ i, F.mass i * u i ^ 2) * ((F.q : ℝ) + 1) ^ 2 := by ring

variable [DecidableEq ι]

/-- **Off the vacuum the step shrinks every vector by `r`.** -/
theorem norm_halfStepCLM_le_of_bound [Nonempty ι] (F : HalfStepFamily ι) {r : ℝ} (hr : 0 ≤ r)
    (hB : SecondBound F r) (f : EuclideanSpace ℝ ι) (hf : inner ℝ (vacuum F) f = 0) :
    ‖halfStepCLM F f‖ ≤ r * ‖f‖ := by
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
  have h2 : ‖halfStepCLM F f‖ ^ 2 ≤ (r * ‖f‖) ^ 2 := by
    rw [mul_pow, hn, hn]
    exact sum_stepEntry_sq_le_of_bound F hB (fun i => f i) h0
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg f)) two_ne_zero).mp h2

/-- **The general theorem**: a half-step family with the second bound `r` has the transfer operator's spectral ratio
`r`, with the constants (in the frame of the masses) as the vacuum and eigenvalue `1`. -/
theorem hasRatio_of_secondBound [Nonempty ι] (F : HalfStepFamily ι) {r : ℝ} (hr : 0 ≤ r) (hB : SecondBound F r) :
    HasRatio (halfStepCLM F) r :=
  ⟨1, vacuum F, one_pos, norm_vacuum F, by rw [halfStepCLM_vacuum, one_smul],
    fun f hf => by simpa using norm_halfStepCLM_le_of_bound F hr hB f hf⟩

/-- **Decay of correlations** from the second bound, by `RH.TransferCluster.hasRatio_cluster`. -/
theorem cluster_of_secondBound [Nonempty ι] (F : HalfStepFamily ι) {r : ℝ} (hr : 0 ≤ r) (hB : SecondBound F r)
    (φ ψ : EuclideanSpace ℝ ι) (t : ℕ) :
    |inner ℝ φ ((halfStepCLM F ^ t) ψ) - inner ℝ φ (vacuum F) * inner ℝ (vacuum F) ψ| ≤ r ^ t * ‖φ‖ * ‖ψ‖ := by
  have h := RH.TransferCluster.hasRatio_cluster (halfStepCLM_symm F) one_pos hr (norm_vacuum F)
    (by rw [halfStepCLM_vacuum, one_smul]) (fun f hf => by simpa using norm_halfStepCLM_le_of_bound F hr hB f hf)
    φ ψ t
  simpa using h

omit [DecidableEq ι] in
/-- **The Brandt walk is an instance**: the bound of Ramanujan is the second bound with `F.r = 2√q/(q + 1)`. -/
theorem ramanujan_secondBound (F : HalfStepFamily ι) (hR : F.Ramanujan) : SecondBound F F.r := by
  intro u hu
  have hk : (F.r * ((F.q : ℝ) + 1)) ^ 2 = 4 * (F.q : ℝ) := by
    rw [mul_pow, F.r_sq_vendored, HalfStepFamily.kappa]
    have : ((F.q : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    field_simp
  rw [hk]
  exact hR u hu

/-- `halfStep_hasRatio` recovered from the general theorem. -/
theorem halfStep_hasRatio' [Nonempty ι] (F : HalfStepFamily ι) (hR : F.Ramanujan) : HasRatio (halfStepCLM F) F.r :=
  hasRatio_of_secondBound F F.r_nonneg_vendored (ramanujan_secondBound F hR)

end General

/-! ## 2. Two classes: the exact ratio -/

section Two

/-- **Every family on two classes has the exact ratio `|N − a − b| / N`**, `N = q + 1`: with Ward and Eichler's balance,
the observable of weighted sum zero is an eigenvector of the step with eigenvalue `N − a − b`. -/
theorem two_class_secondBound (F : HalfStepFamily (Fin 2)) :
    SecondBound F (|((F.q : ℝ) + 1) - ((F.count 0 1 : ℝ) + F.count 1 0)| / ((F.q : ℝ) + 1)) := by
  intro u hu
  have hN : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  have w0 : (F.count 0 0 : ℝ) + F.count 0 1 = (F.q : ℝ) + 1 := by
    have := F.ward 0
    simp only [Fin.sum_univ_two] at this
    exact_mod_cast this
  have w1 : (F.count 1 0 : ℝ) + F.count 1 1 = (F.q : ℝ) + 1 := by
    have := F.ward 1
    simp only [Fin.sum_univ_two] at this
    exact_mod_cast this
  have hbal := F.balance 0 1
  have hu' : F.mass 0 * u 0 + F.mass 1 * u 1 = 0 := by simpa [Fin.sum_univ_two] using hu
  have hm1 : F.mass 1 ≠ 0 := (F.mass_pos 1).ne'
  set a : ℝ := (F.count 0 1 : ℝ)
  set b : ℝ := (F.count 1 0 : ℝ)
  set μ : ℝ := ((F.q : ℝ) + 1) - (a + b)
  have hab : a * u 1 + b * u 0 = 0 := by
    have : F.mass 1 * (a * u 1 + b * u 0) = 0 := by linear_combination a * hu' - u 0 * hbal
    exact (mul_eq_zero.mp this).resolve_left hm1
  have e0 : ∑ j, (F.count 0 j : ℝ) * u j = μ * u 0 := by
    simp only [Fin.sum_univ_two]
    linear_combination u 0 * w0 + hab
  have e1 : ∑ j, (F.count 1 j : ℝ) * u j = μ * u 1 := by
    simp only [Fin.sum_univ_two]
    linear_combination u 1 * w1 + hab
  have hr : (|μ| / ((F.q : ℝ) + 1) * ((F.q : ℝ) + 1)) ^ 2 = μ ^ 2 := by
    rw [div_mul_cancel₀ _ hN.ne', sq_abs]
  rw [hr]
  simp only [Fin.sum_univ_two] at e0 e1 ⊢
  rw [e0, e1]
  apply le_of_eq
  ring

/-- The ratio of a two-class family is below one exactly when `0 < a + b < 2N`. -/
theorem two_class_ratio_lt_one (F : HalfStepFamily (Fin 2)) (hpos : 0 < (F.count 0 1 : ℝ) + F.count 1 0)
    (hlt : (F.count 0 1 : ℝ) + F.count 1 0 < 2 * ((F.q : ℝ) + 1)) :
    |((F.q : ℝ) + 1) - ((F.count 0 1 : ℝ) + F.count 1 0)| / ((F.q : ℝ) + 1) < 1 := by
  have hN : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  rw [div_lt_one hN, abs_sub_lt_iff]
  constructor <;> linarith

end Two

/-! ## 3. The gluing operator of a glued genus -/

section Glued

/-- **The general theorem on a glued genus**: if every class of `G` has `q + 1` neighbours at `p`, the gluing is
reciprocal there, and the gluing operator `heckeAt G p` has the second bound `r`, then its averaged step in the frame of the
masses `1/|Aut|` has the transfer operator's ratio `r`. -/
theorem glued_hasRatio (G : GluedGenus) [Nonempty G.ι] (p q : ℕ) (hw : ∀ i, ∑ j, G.nbr p i j = q + 1)
    (hb : BalancedAt G p) {r : ℝ} (hr : 0 ≤ r) (hB : SecondBound (toHalfStepFamily G p q hw hb) r) :
    HasRatio (halfStepCLM (toHalfStepFamily G p q hw hb)) r :=
  hasRatio_of_secondBound _ hr hB

/-- The entries of that step are the gluing operator's: `√(1/|Aut i|) · heckeAt G p i j / (√(1/|Aut j|) (q + 1))`. -/
theorem glued_step_entry (G : GluedGenus) (p q : ℕ) (hw : ∀ i, ∑ j, G.nbr p i j = q + 1) (hb : BalancedAt G p)
    (i j : G.ι) :
    stepEntry (toHalfStepFamily G p q hw hb) i j =
      Real.sqrt (1 / (G.aut i : ℝ)) * ((heckeAt G p i j : ℚ) : ℝ) / (Real.sqrt (1 / (G.aut j : ℝ)) * ((q : ℝ) + 1)) := by
  simp [stepEntry, toHalfStepFamily, heckeAt]

/-- **Rank 8** (one class, `E8`): the step is the identity, ratio `0`. -/
theorem rank8_hasRatio (p : ℕ) : HasRatio (halfStepCLM (rank8At p)) 0 := by
  refine hasRatio_of_secondBound _ le_rfl fun u hu => ?_
  have h0 : u 0 = 0 := by
    have hm := (rank8At p).mass_pos 0
    have : (rank8At p).mass 0 * u 0 = 0 := by simpa using hu
    exact (mul_eq_zero.mp this).resolve_left hm.ne'
  simp [h0]

end Glued

/-! ## 4. Rank 16, the lattices' own walk, at every prime -/

section Rank16

theorem one_le_d16Neighbours (p : ℕ) : 1 ≤ d16Neighbours p := by
  unfold d16Neighbours
  rw [Finset.sum_range_succ', pow_zero]
  omega

/-- Kneser's row sums of `rank16 genusNbr` at a prime, as `q + 1` with `q = d16Neighbours p − 1`. -/
theorem ward16 {p : ℕ} (hp : p.Prime) :
    ∀ i, ∑ j, (rank16 RH.D16Rung.genusNbr).nbr p i j = (d16Neighbours p - 1) + 1 := fun i => by
  rw [Nat.sub_add_cancel (one_le_d16Neighbours p)]
  exact (RH.WittSixteen.wardBalanced16 p hp).1 i

/-- **The rank-16 walk of `E8 ⊕ E8` and `D16⁺` at `p`** as a half-step family: counts the lattices' own `p`-neighbour
counts, masses `1/|Aut|`. -/
def F16 {p : ℕ} (hp : p.Prime) : HalfStepFamily (Fin 2) :=
  toHalfStepFamily (rank16 RH.D16Rung.genusNbr) p (d16Neighbours p - 1) (ward16 hp)
    (RH.WittSixteen.wardBalanced16 p hp).2

/-- The ratio of the rank-16 walk: `|N − 691 t(p)| / N`, `N = d16Neighbours p`. -/
def r16 (p : ℕ) : ℝ := |(d16Neighbours p : ℝ) - 691 * (cuspT RH.D16Rung.genusNbr p : ℝ)| / (d16Neighbours p : ℝ)

theorem F16_q_add_one {p : ℕ} (hp : p.Prime) : ((F16 hp).q : ℝ) + 1 = d16Neighbours p := by
  show ((d16Neighbours p - 1 : ℕ) : ℝ) + 1 = d16Neighbours p
  rw [Nat.cast_sub (one_le_d16Neighbours p)]
  ring

theorem F16_cross {p : ℕ} (hp : p.Prime) :
    ((F16 hp).count 0 1 : ℝ) + (F16 hp).count 1 0 = 691 * (cuspT RH.D16Rung.genusNbr p : ℝ) := by
  have h := (RH.D16Rung.gap_eq_691 RH.D16Rung.genusNbr p (RH.WittSixteen.wardBalanced16 p hp).2).2.1
  have h' : (((rank16 RH.D16Rung.genusNbr).nbr p 0 1 : ℚ) : ℝ) + (((rank16 RH.D16Rung.genusNbr).nbr p 1 0 : ℚ) : ℝ) =
      ((691 * (cuspT RH.D16Rung.genusNbr p : ℚ) : ℚ) : ℝ) := by rw [← h]; push_cast; ring
  push_cast at h'
  exact h'

theorem r16_eq {p : ℕ} (hp : p.Prime) :
    r16 p = |((F16 hp).q + 1 : ℝ) - (((F16 hp).count 0 1 : ℝ) + (F16 hp).count 1 0)| / ((F16 hp).q + 1 : ℝ) := by
  rw [F16_q_add_one, F16_cross, r16]

/-- `0 < a + b < 2N` for the lattices: `a > 0` (a `D16⁺`-neighbour exists, `latNbr_pos`), and `405 b = 286 a`, so
`b < a ≤ N`. -/
theorem F16_cross_bounds {p : ℕ} (hp : p.Prime) :
    0 < ((F16 hp).count 0 1 : ℝ) + (F16 hp).count 1 0 ∧
      ((F16 hp).count 0 1 : ℝ) + (F16 hp).count 1 0 < 2 * ((F16 hp).q + 1 : ℝ) := by
  have ha : 0 < (rank16 RH.D16Rung.genusNbr).nbr p 0 1 := by
    rw [RH.D16Rung.rank16_nbr_eq_latNbr]
    exact RH.D16Rung.latNbr_pos p hp
  have hrec := RH.D16Rung.offdiag_of_balanced RH.D16Rung.genusNbr p (RH.WittSixteen.wardBalanced16 p hp).2
  have hrow : (rank16 RH.D16Rung.genusNbr).nbr p 0 0 + (rank16 RH.D16Rung.genusNbr).nbr p 0 1 = d16Neighbours p := by
    have h := (RH.WittSixteen.wardBalanced16 p hp).1 0
    rwa [Fin.sum_univ_two] at h
  have hc01 : (F16 hp).count 0 1 = (rank16 RH.D16Rung.genusNbr).nbr p 0 1 := rfl
  have hc10 : (F16 hp).count 1 0 = (rank16 RH.D16Rung.genusNbr).nbr p 1 0 := rfl
  have hlt : (rank16 RH.D16Rung.genusNbr).nbr p 0 1 + (rank16 RH.D16Rung.genusNbr).nbr p 1 0 <
      2 * d16Neighbours p := by omega
  rw [F16_q_add_one, hc01, hc10]
  have ha' : (0 : ℝ) < (rank16 RH.D16Rung.genusNbr).nbr p 0 1 := by exact_mod_cast ha
  have hlt' : (((rank16 RH.D16Rung.genusNbr).nbr p 0 1 + (rank16 RH.D16Rung.genusNbr).nbr p 1 0 : ℕ) : ℝ) <
      ((2 * d16Neighbours p : ℕ) : ℝ) := by exact_mod_cast hlt
  push_cast at hlt'
  exact ⟨by positivity, hlt'⟩

/-- **The rank-16 walk has the transfer operator's gap at every prime, with no hypothesis.** For the lattices
`E8 ⊕ E8` and `D16⁺` and every prime `p`, the averaged `p`-neighbour step in the frame of the masses has
`HasRatio` with ratio `r16 p = |N − 691 t(p)| / N`, and `0 ≤ r16 p < 1`. -/
theorem rank16_hasRatio {p : ℕ} (hp : p.Prime) :
    HasRatio (halfStepCLM (F16 hp)) (r16 p) ∧ 0 ≤ r16 p ∧ r16 p < 1 := by
  have hnn : 0 ≤ r16 p := by unfold r16; positivity
  obtain ⟨hpos, hlt⟩ := F16_cross_bounds hp
  refine ⟨?_, hnn, ?_⟩
  · have hB := two_class_secondBound (F16 hp)
    rw [← r16_eq hp] at hB
    exact hasRatio_of_secondBound _ hnn hB
  · rw [r16_eq hp]
    exact two_class_ratio_lt_one _ hpos hlt

/-- **Decay of correlations on the rank-16 genus at every prime**: after `t` steps the correlation of two observables is
within `(r16 p)ᵗ ‖φ‖ ‖ψ‖` of its vacuum value. -/
theorem rank16_cluster {p : ℕ} (hp : p.Prime) (φ ψ : EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    |inner ℝ φ ((halfStepCLM (F16 hp) ^ t) ψ) - inner ℝ φ (vacuum (F16 hp)) * inner ℝ (vacuum (F16 hp)) ψ| ≤
      r16 p ^ t * ‖φ‖ * ‖ψ‖ := by
  have hB := two_class_secondBound (F16 hp)
  rw [← r16_eq hp] at hB
  exact cluster_of_secondBound _ (rank16_hasRatio hp).2.1 hB φ ψ t

/-- At `p = 2`: `t(2) = 45`, so the ratio is `|32895 − 31095| / 32895 = 40/731`. -/
theorem r16_two : r16 2 = 40 / 731 := by
  rw [r16, (cuspT_two_vendored RH.D16Rung.genusNbr).1, RH.D16Rung.d16Neighbours_two]
  norm_num [abs_of_pos]

end Rank16

/-! ## 5. `CountCL` prime by prime -/

section CountAt

/-- `CountCL` at one prime. -/
def CountCLAt (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (p : ℕ) : Prop :=
  ((rank16 nbrOdd).nbr p 0 1 : ℚ) = 405 * ((1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℚ) ^ 11 - tau p)) / 691

theorem countCL_iff_at (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) :
    CountCL nbrOdd ↔ ∀ p, p.Prime → p ≠ 2 → CountCLAt nbrOdd p := Iff.rfl

/-- **`CountCL` at `2` holds for every `nbrOdd`**: the count at 2 is the lattices' own (`count_two_vendored`). -/
theorem countCLAt_two (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) : CountCLAt nbrOdd 2 := by
  have h := count_two_vendored
  simp only [CountCLAt]
  push_cast at h ⊢
  exact h

/-- Where `CountCL` holds, the gap is Ramanujan's: `691 t(p) = gap16 p`. -/
theorem gap_of_countCLAt {p : ℕ} (hp : p.Prime) (hC : CountCLAt RH.D16Rung.genusNbr p) :
    691 * (cuspT RH.D16Rung.genusNbr p : ℚ) = gap16 p := by
  obtain ⟨-, -, ha⟩ := RH.D16Rung.gap_eq_691 RH.D16Rung.genusNbr p (RH.WittSixteen.wardBalanced16 p hp).2
  rw [gap16, N16_sub_mu16]
  unfold CountCLAt at hC
  rw [ha] at hC
  linarith

/-- **Where `CountCL` holds, the ratio is the Chenevier–Lannes eigenvalue over the row sum**: `r16 p = |mu16 p| / N16 p`. -/
theorem r16_of_countCLAt {p : ℕ} (hp : p.Prime) (hC : CountCLAt RH.D16Rung.genusNbr p) :
    r16 p = |((mu16 p : ℚ) : ℝ)| / ((N16 p : ℚ) : ℝ) := by
  have h := gap_of_countCLAt hp hC
  have hN := RH.D16Rung.N16_eq p
  have hμ : (d16Neighbours p : ℚ) - 691 * (cuspT RH.D16Rung.genusNbr p : ℚ) = mu16 p := by
    rw [h, gap16, ← hN]; ring
  have hμR : (d16Neighbours p : ℝ) - 691 * (cuspT RH.D16Rung.genusNbr p : ℝ) = ((mu16 p : ℚ) : ℝ) := by
    rw [← hμ]; push_cast; ring
  rw [r16, hμR, hN]
  push_cast
  rfl

end CountAt

end RH.Rank16Joins

end

#print axioms RH.Rank16Joins.hasRatio_of_secondBound
#print axioms RH.Rank16Joins.cluster_of_secondBound
#print axioms RH.Rank16Joins.ramanujan_secondBound
#print axioms RH.Rank16Joins.halfStep_hasRatio'
#print axioms RH.Rank16Joins.two_class_secondBound
#print axioms RH.Rank16Joins.glued_hasRatio
#print axioms RH.Rank16Joins.glued_step_entry
#print axioms RH.Rank16Joins.rank8_hasRatio
#print axioms RH.Rank16Joins.rank16_hasRatio
#print axioms RH.Rank16Joins.rank16_cluster
#print axioms RH.Rank16Joins.r16_two
#print axioms RH.Rank16Joins.countCLAt_two
#print axioms RH.Rank16Joins.gap_of_countCLAt
#print axioms RH.Rank16Joins.r16_of_countCLAt
