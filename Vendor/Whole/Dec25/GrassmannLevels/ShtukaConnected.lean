/-
  Vendor/Whole/Dec25/GrassmannLevels/ShtukaConnected.lean

  The shtuka's gap is the transfer operator's ratio, with no supplied bound (Tom 2026-12-25: "Join the shtuka gap").

  `ShtukaRatio.lean` beside this file takes a bound `R` on the gluing as a hypothesis. The shtuka's own gap theorems in
  the tree are statements about eigenvalues, not about a bound:

  * `RH.ShtukaFamily.massGap_every_dimension`, `eigen_lt_of_connected`, `const_of_top`: on a connected neighbour graph
    (`RH.ShtukaFamily.Connected`) every rational eigenvalue off the photon is strictly below the photon count.
  * `RH.ShtukaThree.massGap_two`, `eigenvalue_two`, `nv_eigen`, `nvVal_le`, `nvVal_ge`, `charpoly_eq_prod_of_eigen`:
    the Niemeier genus (rank 24) at `p = 2` has Nebe–Venkov's 24 eigenvalues and no others, the largest off the photon
    is `4192830`, the gap is `4197825 = 3⁵·5²·691`.
  * `RH.ShtukaThree.connected_two`, `balancedAt_rank24_two`, `rowSum_two`; `RH.PlaneJoins.connected_lattices`: the
    neighbour graphs of rank 24 at 2 and of rank 16 at every prime are connected, with no hypothesis.

  The transfer operator's ratio (`RH.TransferOperator.HasRatio`) is a statement about the norm of the step off the vacuum.
  The join between the two is one fact of finite dimension, proved here:

  * **`exists_top_eigen`**: for a symmetric operator fixing `Ω` on a finite-dimensional real inner product space, the
    best ratio off `Ω` is attained by an eigenvector orthogonal to `Ω`, with eigenvalue `r` or `−r`.
  * **`halfStep_top_eigen`**, **`halfStep_hasRatio_of_eigen`**: so for a half-step family a bound on the real
    eigenvalues of the counts off the photon is the ratio. `RH.EsTower.lap_gap` is the one-sided form of this.
  * `Linked`, `NotBipartite`, `edge_rel`, `eigen_top_eq_zero`, `eigen_bottom_eq_zero`, **`halfStep_exists_hasRatio`**:
    a linked family that is not two-coloured has a ratio below one. `eigen_top_eq_zero` is `const_of_top` over `ℝ`.
  * **`shtuka_exists_hasRatio`**, **`shtuka_hasRatio_of_eigen`**: the shtuka of every dimension `8k` at a prime with
    reciprocal gluing: connected and not two-coloured gives a ratio below one; a bound on its real eigenvalues off the
    photon gives the ratio `R / photonCount (8k) p`.
  * `family24`, `eigenvalue_two_real`, `rank24_two_eigen_bound`, **`rank24_two_hasRatio`**, `rank24_two_area_minor`:
    the Niemeier genus at 2, no hypothesis: the ratio is `4192830/8390655 = 1 − 4197825/8390655`, below one half.
-/

import Vendor.Whole.Dec25.GrassmannLevels.ShtukaRatio
import Vendor.Whole.Dec14.ShtukaThree.ShtukaThree

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GrassmannLevels

open RH.TransferOperator (HasRatio)
open RH.GrassmannLevels.GramForm
open YangMills (HalfStepFamily)
open RH.PictureJoins RH.GluedGenus
open RH.ShtukaFamily (Shtuka photonCount)

/-! ### The ratio off a fixed vector is attained by an eigenvector -/

section top

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_smul_sub_smul_sq (c b : ℝ) (x y : E) :
    ‖c • x - b • y‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 - 2 * (c * b) * inner ℝ x y + b ^ 2 * ‖y‖ ^ 2 := by
  rw [@norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

/-- The algebra of the variation: if `Q f = r²‖f‖² − ‖T f‖²` is nonnegative and vanishes at a unit `f₀`, the test
vector `c f₀ − N h` with `h = r² f₀ − T T f₀`, `N = ‖h‖²`, `c = Q h + 1` forces `N = 0`. -/
theorem top_alg {r a d N M c : ℝ} (hc : c = r ^ 2 * N - M + 1) (hN : N = r ^ 2 * a - d)
    (hγ : 0 ≤ r ^ 2 * N - M)
    (hQ : 0 ≤ r ^ 2 * (c ^ 2 * 1 ^ 2 - 2 * (c * N) * a + N ^ 2 * N)
      - (c ^ 2 * r ^ 2 - 2 * (c * N) * d + N ^ 2 * M)) : N = 0 := by
  subst hc
  have hX : r ^ 2 * ((r ^ 2 * N - M + 1) ^ 2 * 1 ^ 2 - 2 * ((r ^ 2 * N - M + 1) * N) * a + N ^ 2 * N)
      - ((r ^ 2 * N - M + 1) ^ 2 * r ^ 2 - 2 * ((r ^ 2 * N - M + 1) * N) * d + N ^ 2 * M)
      = -(N ^ 2 * (r ^ 2 * N - M + 2)) := by
    linear_combination (2 * (r ^ 2 * N - M + 1) * N) * hN
  rw [hX] at hQ
  have h2 : N ^ 2 ≤ 0 := by nlinarith [sq_nonneg N, mul_nonneg (sq_nonneg N) hγ]
  exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h2 (sq_nonneg N))

variable [FiniteDimensional ℝ E]

/-- **The ratio off a fixed vector is attained by an eigenvector.** A symmetric operator `T` with `T Ω = Ω` on a
finite-dimensional real inner product space has a least constant `r` with `‖T f‖ ≤ r ‖f‖` for `f ⊥ Ω`, and unless
`r = 0` there is an eigenvector orthogonal to `Ω` with eigenvalue `r` or `−r`. -/
theorem exists_top_eigen (T : E →L[ℝ] E) (hs : (T : E →ₗ[ℝ] E).IsSymmetric) {Ω : E} (hT : T Ω = Ω) :
    ∃ r : ℝ, 0 ≤ r ∧ (∀ f, inner ℝ Ω f = 0 → ‖T f‖ ≤ r * ‖f‖) ∧
      (r = 0 ∨ ∃ g : E, g ≠ 0 ∧ inner ℝ Ω g = 0 ∧ (T g = r • g ∨ T g = -(r • g))) := by
  have hsym : ∀ x y : E, inner ℝ (T x) y = inner ℝ x (T y) := fun x y => hs x y
  have hoT : ∀ f : E, inner ℝ Ω f = 0 → inner ℝ Ω (T f) = 0 := fun f hf => by rw [← hsym, hT, hf]
  have hSc : IsCompact (Metric.sphere (0 : E) 1 ∩ {f : E | inner ℝ Ω f = 0}) :=
    (isCompact_sphere (0 : E) 1).inter_right (isClosed_eq (continuous_const.inner continuous_id') continuous_const)
  have hunit : ∀ f : E, inner ℝ Ω f = 0 → f ≠ 0 →
      (‖f‖⁻¹ • f) ∈ Metric.sphere (0 : E) 1 ∩ {f : E | inner ℝ Ω f = 0} := fun f hf hf0 =>
    ⟨by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf0)],
      by show inner ℝ Ω (‖f‖⁻¹ • f) = 0; rw [inner_smul_right, hf, mul_zero]⟩
  by_cases hne : (Metric.sphere (0 : E) 1 ∩ {f : E | inner ℝ Ω f = 0}).Nonempty
  · obtain ⟨f₀, ⟨hf₀, ho⟩, hmax⟩ := hSc.exists_isMaxOn hne (f := fun f => ‖T f‖) T.continuous.norm.continuousOn
    have h1 : ‖f₀‖ = 1 := mem_sphere_zero_iff_norm.mp hf₀
    have ho' : inner ℝ Ω f₀ = 0 := ho
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖T f₀‖ := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := hr ▸ norm_nonneg _
    have hbound : ∀ f, inner ℝ Ω f = 0 → ‖T f‖ ≤ r * ‖f‖ := fun f hf => by
      by_cases hf0 : f = 0
      · rw [hf0, map_zero, norm_zero, mul_zero]
      · have hn : 0 < ‖f‖ := norm_pos_iff.mpr hf0
        have h := isMaxOn_iff.mp hmax _ (hunit f hf hf0)
        simp only [map_smul, norm_smul, norm_inv, norm_norm] at h
        rw [← hr] at h
        calc ‖T f‖ = ‖f‖ * (‖f‖⁻¹ * ‖T f‖) := by rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
          _ ≤ ‖f‖ * r := mul_le_mul_of_nonneg_left h hn.le
          _ = r * ‖f‖ := mul_comm _ _
    refine ⟨r, hr0, hbound, ?_⟩
    have hQ : ∀ f : E, inner ℝ Ω f = 0 → 0 ≤ r ^ 2 * ‖f‖ ^ 2 - ‖T f‖ ^ 2 := fun f hf => by
      have h2 : ‖T f‖ ^ 2 ≤ (r * ‖f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbound f hf) 2
      rw [mul_pow] at h2
      linarith
    -- the maximiser is an eigenvector of `T ∘ T` for `r²`
    obtain ⟨h, hh⟩ : ∃ h : E, h = r ^ 2 • f₀ - T (T f₀) := ⟨_, rfl⟩
    have hho : inner ℝ Ω h = 0 := by
      rw [hh, inner_sub_right, inner_smul_right, ho', mul_zero, hoT _ (hoT _ ho'), sub_zero]
    have hN : ‖h‖ ^ 2 = r ^ 2 * inner ℝ f₀ h - inner ℝ (T f₀) (T h) := by
      have e1 : inner ℝ h h = inner ℝ (r ^ 2 • f₀ - T (T f₀)) h := by rw [← hh]
      rw [← real_inner_self_eq_norm_sq, e1, inner_sub_left, real_inner_smul_left, hsym (T f₀) h]
    obtain ⟨N, hNe⟩ : ∃ N : ℝ, N = ‖h‖ ^ 2 := ⟨_, rfl⟩
    obtain ⟨M, hMe⟩ : ∃ M : ℝ, M = ‖T h‖ ^ 2 := ⟨_, rfl⟩
    obtain ⟨c, hce⟩ : ∃ c : ℝ, c = r ^ 2 * N - M + 1 := ⟨_, rfl⟩
    have hc1 : ‖c • f₀ - N • h‖ ^ 2 = c ^ 2 * 1 ^ 2 - 2 * (c * N) * inner ℝ f₀ h + N ^ 2 * N := by
      rw [norm_smul_sub_smul_sq, h1, ← hNe]
    have hc2 : ‖T (c • f₀ - N • h)‖ ^ 2
        = c ^ 2 * r ^ 2 - 2 * (c * N) * inner ℝ (T f₀) (T h) + N ^ 2 * M := by
      rw [map_sub, map_smul, map_smul, norm_smul_sub_smul_sq, ← hr, ← hMe]
    have hq := hQ (c • f₀ - N • h) (by
      rw [inner_sub_right, inner_smul_right, inner_smul_right, ho', hho, mul_zero, mul_zero, sub_zero])
    rw [hc1, hc2] at hq
    have hN0 : N = 0 := top_alg hce (by rw [hNe]; exact hN) (by rw [hNe, hMe]; exact hQ h hho) hq
    have hh0 : h = 0 := by
      rw [hNe] at hN0
      exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hN0)
    have hTT : T (T f₀) = r ^ 2 • f₀ := by
      have e : r ^ 2 • f₀ - T (T f₀) = 0 := by rw [← hh]; exact hh0
      exact (sub_eq_zero.mp e).symm
    have hf₀ne : f₀ ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    by_cases hr00 : r = 0
    · exact Or.inl hr00
    · right
      by_cases hg : T f₀ + r • f₀ = 0
      · exact ⟨f₀, hf₀ne, ho', Or.inr (eq_neg_of_add_eq_zero_left hg)⟩
      · refine ⟨T f₀ + r • f₀, hg, ?_, Or.inl ?_⟩
        · rw [inner_add_right, inner_smul_right, ho', hoT _ ho', mul_zero, add_zero]
        · rw [map_add, map_smul, hTT]
          module
  · refine ⟨0, le_rfl, fun f hf => ?_, Or.inl rfl⟩
    have hf0 : f = 0 := by
      by_contra hf0
      exact hne ⟨_, hunit f hf hf0⟩
    rw [hf0, map_zero, norm_zero, mul_zero]

end top

/-! ### Linked families -/

section family

variable {ι : Type*} [Fintype ι]

/-- The classes are joined by the counts: no nonempty proper set of classes is closed under the step. For the
family of a glued genus this is `RH.ShtukaFamily.Connected`, Kneser's strong approximation. -/
def Linked (F : HalfStepFamily ι) : Prop :=
  ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → ∃ i ∈ s, ∃ j ∉ s, 0 < F.count i j

/-- The step is not two-coloured: for every set of classes some step stays on one side of it. -/
def NotBipartite (F : HalfStepFamily ι) : Prop :=
  ∀ s : Finset ι, ∃ i j, 0 < F.count i j ∧ (i ∈ s ↔ j ∈ s)

/-- A class that is its own neighbour makes the step not two-coloured. -/
theorem notBipartite_of_loop (F : HalfStepFamily ι) {i : ι} (h : 0 < F.count i i) : NotBipartite F :=
  fun _ => ⟨i, i, h, Iff.rfl⟩

theorem sum_count (F : HalfStepFamily ι) (i : ι) : ∑ j, (F.count i j : ℝ) = (F.q : ℝ) + 1 := by
  exact_mod_cast F.ward i

/-- Ward and balance: summing the counts into `j` against the masses gives `(q + 1) · mass j`. -/
theorem sum_mass_count_sq (F : HalfStepFamily ι) (u : ι → ℝ) :
    ∑ i, ∑ j, F.mass i * (F.count i j : ℝ) * u j ^ 2 = ((F.q : ℝ) + 1) * ∑ j, F.mass j * u j ^ 2 := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc ∑ i, F.mass i * (F.count i j : ℝ) * u j ^ 2
      = ∑ i, F.mass j * u j ^ 2 * (F.count j i : ℝ) :=
        Finset.sum_congr rfl fun i _ => by linear_combination u j ^ 2 * F.balance i j
    _ = ((F.q : ℝ) + 1) * (F.mass j * u j ^ 2) := by rw [← Finset.mul_sum, sum_count, mul_comm]

/-- **The step never grows the weighted square**: Cauchy–Schwarz on each row, then Ward and balance. -/
theorem sum_mass_step_sq_le (F : HalfStepFamily ι) (u : ι → ℝ) :
    ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2 ≤ ((F.q : ℝ) + 1) ^ 2 * ∑ i, F.mass i * u i ^ 2 := by
  have hrow : ∀ i, (∑ j, (F.count i j : ℝ) * u j) ^ 2 ≤ ((F.q : ℝ) + 1) * ∑ j, (F.count i j : ℝ) * u j ^ 2 :=
    fun i => by
      rw [← sum_count F i]
      exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => Nat.cast_nonneg _)
        (fun j _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (fun j _ => le_of_eq (by ring))
  calc ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2
      ≤ ∑ i, F.mass i * (((F.q : ℝ) + 1) * ∑ j, (F.count i j : ℝ) * u j ^ 2) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (F.mass_pos i).le
    _ = ((F.q : ℝ) + 1) * ∑ i, ∑ j, F.mass i * (F.count i j : ℝ) * u j ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have e : ∑ j, F.mass i * (F.count i j : ℝ) * u j ^ 2 = F.mass i * ∑ j, (F.count i j : ℝ) * u j ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [e]
        ring
    _ = ((F.q : ℝ) + 1) ^ 2 * ∑ i, F.mass i * u i ^ 2 := by
        rw [sum_mass_count_sq]
        ring

/-- **The edge relation of an extreme eigenvector.** If the counts act on `u` by `ε (q + 1)` with `ε = ±1`, then
`u i = ε u j` across every step `i → j`: the form `∑ mass i · count i j · (u i − ε u j)²` vanishes. -/
theorem edge_rel (F : HalfStepFamily ι) (u : ι → ℝ) {ε : ℝ} (hε : ε ^ 2 = 1)
    (h : ∀ i, ∑ j, (F.count i j : ℝ) * u j = ε * ((F.q : ℝ) + 1) * u i) (i j : ι) (hij : 0 < F.count i j) :
    u i = ε * u j := by
  have h1 : ∀ i, ∑ j, F.mass i * (F.count i j : ℝ) * (u i - ε * u j) ^ 2
      = -(((F.q : ℝ) + 1) * (F.mass i * u i ^ 2)) + ∑ j, F.mass i * (F.count i j : ℝ) * u j ^ 2 := by
    intro i
    calc ∑ j, F.mass i * (F.count i j : ℝ) * (u i - ε * u j) ^ 2
        = ∑ j, (F.mass i * u i ^ 2 * (F.count i j : ℝ) - 2 * ε * F.mass i * u i * ((F.count i j : ℝ) * u j)
            + F.mass i * (F.count i j : ℝ) * u j ^ 2) :=
          Finset.sum_congr rfl fun j _ => by
            linear_combination (F.mass i * (F.count i j : ℝ) * u j ^ 2) * hε
      _ = -(((F.q : ℝ) + 1) * (F.mass i * u i ^ 2)) + ∑ j, F.mass i * (F.count i j : ℝ) * u j ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_count, h i]
          linear_combination (-2 * ((F.q : ℝ) + 1) * F.mass i * u i ^ 2) * hε
  have hS : ∑ i, ∑ j, F.mass i * (F.count i j : ℝ) * (u i - ε * u j) ^ 2 = 0 := by
    calc ∑ i, ∑ j, F.mass i * (F.count i j : ℝ) * (u i - ε * u j) ^ 2
        = ∑ i, (-(((F.q : ℝ) + 1) * (F.mass i * u i ^ 2))
            + ∑ j, F.mass i * (F.count i j : ℝ) * u j ^ 2) := Finset.sum_congr rfl fun i _ => h1 i
      _ = 0 := by
          rw [Finset.sum_add_distrib, sum_mass_count_sq, Finset.sum_neg_distrib, ← Finset.mul_sum]
          ring
  have hnn : ∀ a ∈ Finset.univ, ∀ b ∈ Finset.univ,
      0 ≤ F.mass a * (F.count a b : ℝ) * (u a - ε * u b) ^ 2 := fun a _ b _ =>
    mul_nonneg (mul_nonneg (F.mass_pos a).le (Nat.cast_nonneg _)) (sq_nonneg _)
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun a ha => Finset.sum_nonneg (hnn a ha)).mp hS i
    (Finset.mem_univ i)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (hnn i (Finset.mem_univ i))).mp h5 j (Finset.mem_univ j)
  have hc : (0 : ℝ) < F.count i j := by exact_mod_cast hij
  have h6 : (u i - ε * u j) ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left (mul_pos (F.mass_pos i) hc).ne'
  exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h6)

/-- On a linked family, a function that vanishes at one class and whose zeros pass across every step vanishes. -/
theorem zero_of_linked (F : HalfStepFamily ι) (hL : Linked F) (u : ι → ℝ)
    (h : ∀ i j, 0 < F.count i j → u i = 0 → u j = 0) {i₀ : ι} (h0 : u i₀ = 0) (i : ι) : u i = 0 := by
  classical
  have hmem : i₀ ∈ Finset.univ.filter fun i => u i = 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
  have huniv : (Finset.univ.filter fun i => u i = 0) = Finset.univ := by
    by_contra hne
    obtain ⟨a, ha, b, hb, hab⟩ := hL _ ⟨i₀, hmem⟩ hne
    exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h a b hab (Finset.mem_filter.mp ha).2⟩)
  have hi : i ∈ Finset.univ.filter fun i => u i = 0 := by
    rw [huniv]
    exact Finset.mem_univ i
  exact (Finset.mem_filter.mp hi).2

/-- **On a linked family the photon's eigenvalue has no other eigenvector** (`RH.ShtukaFamily.const_of_top` and
`eigen_lt_of_connected`, here over `ℝ`): an eigenvector of the counts for `q + 1` of mass zero is zero. -/
theorem eigen_top_eq_zero [Nonempty ι] (F : HalfStepFamily ι) (hL : Linked F) (u : ι → ℝ)
    (hu : ∀ i, ∑ j, (F.count i j : ℝ) * u j = ((F.q : ℝ) + 1) * u i) (hperp : ∑ i, F.mass i * u i = 0) :
    u = 0 := by
  have hedge : ∀ i j, 0 < F.count i j → u i = u j := fun i j hij => by
    have h := edge_rel F u (ε := 1) (by norm_num) (fun i => by rw [hu i]; ring) i j hij
    rw [h, one_mul]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hconst : ∀ i, u i = u i₀ := fun i => by
    have h := zero_of_linked F hL (fun i => u i - u i₀)
      (fun a b hab ha => by
        have ha' : u a - u i₀ = 0 := ha
        show u b - u i₀ = 0
        rw [← hedge a b hab]
        exact ha') (i₀ := i₀) (sub_self _) i
    exact sub_eq_zero.mp h
  have hM : 0 < ∑ k, F.mass k := Finset.sum_pos (fun i _ => F.mass_pos i) Finset.univ_nonempty
  have h0 : u i₀ * ∑ i, F.mass i = 0 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun i _ => by rw [hconst i, mul_comm]).trans hperp
  have hu0 : u i₀ = 0 := (mul_eq_zero.mp h0).resolve_right hM.ne'
  funext i
  show u i = 0
  rw [hconst i, hu0]

/-- **On a linked family that is not two-coloured, `−(q + 1)` is not an eigenvalue of the counts.** -/
theorem eigen_bottom_eq_zero (F : HalfStepFamily ι) (hL : Linked F) (hB : NotBipartite F) (u : ι → ℝ)
    (hu : ∀ i, ∑ j, (F.count i j : ℝ) * u j = -((F.q : ℝ) + 1) * u i) : u = 0 := by
  classical
  have hedge : ∀ i j, 0 < F.count i j → u i = -u j := fun i j hij => by
    have h := edge_rel F u (ε := -1) (by norm_num) (fun i => by rw [hu i]; ring) i j hij
    rw [h]
    ring
  obtain ⟨a, b, hab, hiff⟩ := hB (Finset.univ.filter fun i => 0 < u i)
  have hiff' : 0 < u a ↔ 0 < u b := by simpa using hiff
  have hab' := hedge a b hab
  have ha0 : u a = 0 := by
    by_cases hpos : 0 < u a
    · have := hiff'.mp hpos
      linarith
    · have hb : ¬ 0 < u b := fun h => hpos (hiff'.mpr h)
      linarith [not_lt.mp hpos, not_lt.mp hb]
  funext i
  exact zero_of_linked F hL u (fun i j hij hi => by have := hedge i j hij; linarith) ha0 i

variable [DecidableEq ι]

/-- An eigenvector of the half-step in the frame of the masses is `√mass · u` with `u` an eigenvector of the counts. -/
theorem frame_eigen (F : HalfStepFamily ι) (g : EuclideanSpace ℝ ι) (ν : ℝ) (hg : halfStepCLM F g = ν • g) :
    ∃ u : ι → ℝ, g = WithLp.toLp 2 (fun i => Real.sqrt (F.mass i) * u i) ∧
      ∀ i, ∑ j, (F.count i j : ℝ) * u j = ν * ((F.q : ℝ) + 1) * u i := by
  have hsq : ∀ j, Real.sqrt (F.mass j) ≠ 0 := fun j => (Real.sqrt_pos.mpr (F.mass_pos j)).ne'
  obtain ⟨u, rfl⟩ : ∃ u : ι → ℝ, g = WithLp.toLp 2 (fun i => Real.sqrt (F.mass i) * u i) :=
    ⟨fun j => g j / Real.sqrt (F.mass j), by ext j; exact (mul_div_cancel₀ _ (hsq j)).symm⟩
  refine ⟨u, rfl, fun i => ?_⟩
  rw [halfStepCLM_frame] at hg
  have h : Real.sqrt (F.mass i) * ((∑ j, (F.count i j : ℝ) * u j) / ((F.q : ℝ) + 1))
      = ν * (Real.sqrt (F.mass i) * u i) := congrArg (fun v : EuclideanSpace ℝ ι => v i) hg
  have hQ : (F.q : ℝ) + 1 ≠ 0 := by positivity
  have h2 : Real.sqrt (F.mass i) * ((∑ j, (F.count i j : ℝ) * u j) / ((F.q : ℝ) + 1) - ν * u i) = 0 := by
    linear_combination h
  have h3 : (∑ j, (F.count i j : ℝ) * u j) / ((F.q : ℝ) + 1) = ν * u i :=
    sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (hsq i))
  rw [div_eq_iff hQ] at h3
  rw [h3]
  ring

/-- Orthogonal to the vacuum in the frame of the masses is mass zero. -/
theorem sum_mass_mul_of_orth [Nonempty ι] (F : HalfStepFamily ι) (u : ι → ℝ)
    (ho : inner ℝ (vacuum F) (WithLp.toLp 2 (fun i => Real.sqrt (F.mass i) * u i) : EuclideanSpace ℝ ι) = 0) :
    ∑ i, F.mass i * u i = 0 := by
  have hM : 0 < ∑ k, F.mass k := Finset.sum_pos (fun i _ => F.mass_pos i) Finset.univ_nonempty
  have hc : (Real.sqrt (∑ k, F.mass k))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hM).ne'
  have h := inner_frame F (fun _ => (Real.sqrt (∑ k, F.mass k))⁻¹) u
  have h' : ∑ i, F.mass i * ((Real.sqrt (∑ k, F.mass k))⁻¹ * u i) = 0 := h.symm.trans ho
  have h2 : (Real.sqrt (∑ k, F.mass k))⁻¹ * ∑ i, F.mass i * u i = 0 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun i _ => by ring).trans h'
  exact (mul_eq_zero.mp h2).resolve_left hc

/-- **The ratio of a half-step family is attained by a real eigenvector of its counts.** There is a least ratio `r`
in the transfer operator's definition, and unless `r = 0` it is `|λ|/(q + 1)` for an eigenvalue `λ` of the counts on a
nonzero observable of mass zero. -/
theorem halfStep_top_eigen [Nonempty ι] (F : HalfStepFamily ι) :
    ∃ r : ℝ, 0 ≤ r ∧ HasRatio (halfStepCLM F) r ∧
      (r = 0 ∨ ∃ (u : ι → ℝ) (lam : ℝ), u ≠ 0 ∧ ∑ i, F.mass i * u i = 0 ∧
        (∀ i, ∑ j, (F.count i j : ℝ) * u j = lam * u i) ∧ |lam| = r * ((F.q : ℝ) + 1)) := by
  obtain ⟨r, hr0, hr, htop⟩ := exists_top_eigen (halfStepCLM F) (halfStepCLM_symm F) (halfStepCLM_vacuum F)
  refine ⟨r, hr0, ⟨1, vacuum F, one_pos, norm_vacuum F, by rw [halfStepCLM_vacuum, one_smul],
    fun f hf => by simpa using hr f hf⟩, ?_⟩
  rcases htop with h0 | ⟨g, hg0, hgo, hg⟩
  · exact Or.inl h0
  · right
    have hQ : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
    have key : ∀ ν : ℝ, |ν| = r → halfStepCLM F g = ν • g → ∃ (u : ι → ℝ) (lam : ℝ), u ≠ 0 ∧
        ∑ i, F.mass i * u i = 0 ∧ (∀ i, ∑ j, (F.count i j : ℝ) * u j = lam * u i) ∧
        |lam| = r * ((F.q : ℝ) + 1) := by
      intro ν hν hgν
      obtain ⟨u, rfl, hu⟩ := frame_eigen F g ν hgν
      refine ⟨u, ν * ((F.q : ℝ) + 1), ?_, sum_mass_mul_of_orth F u hgo, hu, ?_⟩
      · rintro rfl
        exact hg0 (by ext i; simp)
      · rw [abs_mul, hν, abs_of_pos hQ]
    rcases hg with hg | hg
    · exact key r (abs_of_nonneg hr0) hg
    · exact key (-r) (by rw [abs_neg, abs_of_nonneg hr0]) (by rw [hg, neg_smul])

/-- **A bound on the real eigenvalues off the photon is the ratio.** If every eigenvalue of the counts on a nonzero
observable of mass zero is at most `R` in absolute value, the half-step has the transfer operator's ratio
`R/(q + 1)`. -/
theorem halfStep_hasRatio_of_eigen [Nonempty ι] (F : HalfStepFamily ι) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ (u : ι → ℝ) (lam : ℝ), u ≠ 0 → ∑ i, F.mass i * u i = 0 →
      (∀ i, ∑ j, (F.count i j : ℝ) * u j = lam * u i) → |lam| ≤ R) :
    HasRatio (halfStepCLM F) (R / ((F.q : ℝ) + 1)) := by
  have hQ : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  obtain ⟨r, hr0, hr, htop⟩ := halfStep_top_eigen F
  refine hr.mono ?_
  rcases htop with h0 | ⟨u, lam, hu0, hperp, hu, hlam⟩
  · rw [h0]
    exact div_nonneg hR0 hQ.le
  · rw [le_div_iff₀ hQ, ← hlam]
    exact hR u lam hu0 hperp hu

/-- **A linked family that is not two-coloured has a ratio below one**, with no bound supplied. -/
theorem halfStep_exists_hasRatio [Nonempty ι] (F : HalfStepFamily ι) (hL : Linked F) (hB : NotBipartite F) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ HasRatio (halfStepCLM F) r := by
  have hQ : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  obtain ⟨r, hr0, hr, htop⟩ := halfStep_top_eigen F
  refine ⟨r, hr0, ?_, hr⟩
  rcases htop with h0 | ⟨u, lam, hu0, hperp, hu, hlam⟩
  · rw [h0]
    exact one_pos
  · have hle : |lam| ≤ (F.q : ℝ) + 1 :=
      eigen_abs_le_of_bound F hQ.le (fun v _ => sum_mass_step_sq_le F v) u lam hu hperp hu0
    have hne1 : lam ≠ (F.q : ℝ) + 1 := fun h =>
      hu0 (eigen_top_eq_zero F hL u (fun i => by rw [hu i, h]) hperp)
    have hne2 : lam ≠ -((F.q : ℝ) + 1) := fun h =>
      hu0 (eigen_bottom_eq_zero F hL hB u (fun i => by rw [hu i, h]))
    have hlt : |lam| < (F.q : ℝ) + 1 := by
      rcases hle.lt_or_eq with h | h
      · exact h
      · exfalso
        rcases (abs_eq hQ.le).mp h with h' | h'
        · exact hne1 h'
        · exact hne2 h'
    rw [hlam] at hlt
    by_contra hge
    have h2 := mul_le_mul_of_nonneg_right (not_lt.mp hge) hQ.le
    rw [one_mul] at h2
    linarith

end family

/-! ### The shtuka of every dimension -/

/-- **The shtuka of every dimension has a ratio below one.** For the shtuka of dimension `8k` at a prime `p` where
its gluing is reciprocal: if its neighbour graph is connected (`RH.ShtukaFamily.Connected`, the hypothesis of
`massGap_every_dimension`) and not two-coloured, the averaged step has the transfer operator's ratio `r` for some
`r < 1`. -/
theorem shtuka_exists_hasRatio {k : ℕ} (S : Shtuka k) (p : ℕ) (hp : p.Prime) {q : ℕ}
    (hq : photonCount (8 * k) p = q + 1) (hbal : BalancedAt S.G p) (hconn : RH.ShtukaFamily.Connected S.G p)
    (hodd : ∀ s : Finset S.G.ι, ∃ i j, 0 < S.G.nbr p i j ∧ (i ∈ s ↔ j ∈ s)) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      HasRatio (halfStepCLM (toHalfStepFamily S.G p q (fun i => (S.kneser p hp i).trans hq) hbal)) r := by
  have := S.nonempty
  exact halfStep_exists_hasRatio _ hconn hodd

/-- **The shtuka's gap is the ratio.** If every real eigenvalue of the gluing at `p` on a nonzero observable of mass
zero is at most `R` in absolute value, the averaged step has the ratio `R / photonCount (8k) p`: a gap
`photonCount − R` of the walk is the ratio `1 − gap / photonCount` of the transfer operator's definition. -/
theorem shtuka_hasRatio_of_eigen {k : ℕ} (S : Shtuka k) (p : ℕ) (hp : p.Prime) {q : ℕ}
    (hq : photonCount (8 * k) p = q + 1) (hbal : BalancedAt S.G p) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ (u : S.G.ι → ℝ) (lam : ℝ), u ≠ 0 → ∑ i, 1 / (S.G.aut i : ℝ) * u i = 0 →
      (∀ i, ∑ j, (S.G.nbr p i j : ℝ) * u j = lam * u i) → |lam| ≤ R) :
    HasRatio (halfStepCLM (toHalfStepFamily S.G p q (fun i => (S.kneser p hp i).trans hq) hbal))
      (R / ((q : ℝ) + 1)) := by
  have := S.nonempty
  exact halfStep_hasRatio_of_eigen _ hR0 hR

/-! ### Rank 24 at the prime 2, no hypothesis -/

section rank24

open RH.ShtukaThree
open Matrix Polynomial

/-- The half-step family of the Niemeier genus at 2: counts the table `nbr24Two`, masses `1/|Aut|`,
`q + 1 = photonCount 24 2 = 8390655`. -/
def family24 : HalfStepFamily (rank24 fun _ _ _ => 0).ι :=
  toHalfStepFamily (rank24 fun _ _ _ => 0) 2 8390654
    (fun i => by rw [rank24_nbr_two, rowSum_two, photonCount_24_two]) (balancedAt_rank24_two _)

theorem family24_count (i j : Fin 24) : family24.count i j = nbr24Two i j := by
  show (rank24 fun _ _ _ => 0).nbr 2 i j = nbr24Two i j
  rw [rank24_nbr_two]

theorem family24_q : (family24.q : ℝ) + 1 = 8390655 := by
  show ((8390654 : ℕ) : ℝ) + 1 = 8390655
  norm_num

/-- The Niemeier graph at 2 is linked: `RH.ShtukaThree.connected_two`. -/
theorem family24_linked : Linked family24 := connected_two _

/-- The table as a real matrix. -/
def M24 : Matrix (Fin 24) (Fin 24) ℝ := Matrix.of fun i j => (nbr24Two i j : ℝ)

theorem nv_eigen_real (k : Fin 24) :
    M24 *ᵥ (fun i => (nvVec k i : ℝ)) = (nvVal k : ℝ) • fun i => (nvVec k i : ℝ) := by
  ext i
  have h := congrFun (nv_eigen k) i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, RH.ShtukaThree.B2, M24, of_apply] at h ⊢
  exact_mod_cast h

/-- **Every real eigenvalue of the gluing at 2 is one of Nebe–Venkov's 24** (`RH.ShtukaThree.eigenvalue_two` over
`ℝ`, by the same `charpoly_eq_prod_of_eigen`). -/
theorem eigenvalue_two_real (u : Fin 24 → ℝ) (lam : ℝ)
    (hu : ∀ i, ∑ j, (nbr24Two i j : ℝ) * u j = lam * u i) (hne : u ≠ 0) : ∃ k, lam = (nvVal k : ℝ) := by
  have hinj : Function.Injective fun k => (nvVal k : ℝ) := Int.cast_injective.comp nvVal_injective
  have hv0 : ∀ k, (fun i => (nvVec k i : ℝ)) ≠ 0 := fun k h => nvVec_ne_zero k (funext fun i => by
    have := congrFun h i
    simpa using this)
  have hch := charpoly_eq_prod_of_eigen M24 _ hinj (fun k i => (nvVec k i : ℝ)) hv0 nv_eigen_real
  have hMu : M24 *ᵥ u = lam • u := by
    ext i
    simpa [mulVec, dotProduct, M24] using hu i
  have hroot : M24.charpoly.eval lam = 0 := by
    rw [eval_charpoly, ← exists_mulVec_eq_zero_iff]
    refine ⟨u, hne, ?_⟩
    rw [sub_mulVec, hMu]
    ext i
    simp [Matrix.scalar_apply]
  rw [hch, eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨k, -, hk⟩ := hroot
  exact ⟨k, by simpa [sub_eq_zero] using hk⟩

/-- **The real eigenvalues of the Niemeier gluing at 2 off the photon are at most `4192830` in absolute value**:
`RH.ShtukaThree.massGap_two` for real observables, with the lower end `nvVal_ge`. -/
theorem rank24_two_eigen_bound (u : (rank24 fun _ _ _ => 0).ι → ℝ) (lam : ℝ) (hu0 : u ≠ 0)
    (hperp : ∑ i, family24.mass i * u i = 0)
    (hu : ∀ i, ∑ j, (family24.count i j : ℝ) * u j = lam * u i) : |lam| ≤ 4192830 := by
  have hu' : ∀ i : Fin 24, ∑ j, (nbr24Two i j : ℝ) * u j = lam * u i := fun i => by
    have := hu i
    simpa only [family24_count] using this
  obtain ⟨k, rfl⟩ := eigenvalue_two_real u _ hu' hu0
  have hk : k ≠ 0 := by
    rintro rfl
    refine hu0 (eigen_top_eq_zero family24 family24_linked u (fun i => ?_) hperp)
    have h0 : nvVal 0 = 8390655 := by decide +kernel
    rw [hu i, family24_q, h0]
    norm_num
  have h1 : (nvVal k : ℝ) ≤ 4192830 := by exact_mod_cast nvVal_le k hk
  have h2 : (-98280 : ℝ) ≤ nvVal k := by exact_mod_cast nvVal_ge k
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- **The Niemeier genus at 2 has the transfer operator's ratio `4192830/8390655`, with no hypothesis.** -/
theorem rank24_two_hasRatio : HasRatio (halfStepCLM family24) (4192830 / 8390655) := by
  have h := halfStep_hasRatio_of_eigen family24 (R := 4192830) (by norm_num)
    (fun u lam hu0 hperp hu => rank24_two_eigen_bound u lam hu0 hperp hu)
  rwa [family24_q] at h

/-- The ratio is one minus the tree's gap `4197825 = 3⁵·5²·691` over the photon count, and is below one half. -/
theorem rank24_two_ratio :
    (4192830 : ℝ) / 8390655 = 1 - 4197825 / 8390655 ∧ (4192830 : ℝ) / 8390655 < 1 / 2 := by
  constructor <;> norm_num

/-- **Areas and minors of the Niemeier step at 2, with no hypothesis.** -/
theorem rank24_two_area_minor :
    ∃ (lam : ℝ) (Ω : EuclideanSpace ℝ (rank24 fun _ _ _ => 0).ι), 0 < lam ∧ ‖Ω‖ = 1 ∧
      halfStepCLM family24 Ω = lam • Ω ∧
      (∀ u v, gramDet ℝ (lam⁻¹ • halfStepCLM family24 u) (lam⁻¹ • halfStepCLM family24 v)
        ≤ (4192830 / 8390655 : ℝ) ^ 2 * gramDet ℝ u v) ∧
      ∀ u v u' v',
        ‖crossGram ℝ u v (lam⁻¹ • halfStepCLM family24 u') (lam⁻¹ • halfStepCLM family24 v')‖ ^ 2
          ≤ (4192830 / 8390655 : ℝ) ^ 2 * (gramDet ℝ u v * gramDet ℝ u' v') :=
  hasRatio_area_minor (halfStepCLM_symm _) rank24_two_hasRatio (by norm_num) (by norm_num)

end rank24

end RH.GrassmannLevels

#print axioms RH.GrassmannLevels.exists_top_eigen
#print axioms RH.GrassmannLevels.halfStep_top_eigen
#print axioms RH.GrassmannLevels.halfStep_hasRatio_of_eigen
#print axioms RH.GrassmannLevels.halfStep_exists_hasRatio
#print axioms RH.GrassmannLevels.shtuka_exists_hasRatio
#print axioms RH.GrassmannLevels.shtuka_hasRatio_of_eigen
#print axioms RH.GrassmannLevels.rank24_two_hasRatio
#print axioms RH.GrassmannLevels.rank24_two_area_minor
