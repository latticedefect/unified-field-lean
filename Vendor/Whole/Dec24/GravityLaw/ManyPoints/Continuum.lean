import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Clauses
import Vendor.Whole.Dec24.GravityLaw.WaveBasis

/-!
# The continuum theory: a quantum wave map from the circle into the table

The limit of the lattice theories of `RH.GravityLaw.ManyPoints.Lattice` as the number of points tends to infinity at a
fixed circle, stated as in OpenAI's Yang–Mills target (`YangMills.JointExistence`): one choice of couplings `g n` and of
insertions `A n v`, and for every sequence of lattices a further subsequence along which all the correlations converge to those
of one theory with the listed properties. As there, the insertions depend on the lattice and the fields are smeared.

* `KernelAxioms.of_tendsto`: every property of `KernelAxioms` passes to a limit of correlations.
* `exists_limit`: for every choice of couplings and insertions, along every sequence of lattices, the correlations of all words
  converge along some filter finer than `n → ∞`, and the limit satisfies `KernelAxioms`.
* `exists_limit_countable`: on any countable set of words they converge along a subsequence.
* `exists_limit_translation`: there are limits invariant under every rotation of the circle by a rational part of its length.
* `limit_field_sub_le`: with bounded insertions every limit is continuous in the test functions.
* `ContinuumExistence`: the target, with the clauses of `KernelAxioms` and the six clauses of
  `RH.GravityLaw.ManyPoints.Clauses`. `continuumExistence_iff`: it is equivalent to `ContinuumRemaining`, the same statement
  without the clauses of `KernelAxioms`. `ContinuumRemaining` is a proposition, not a theorem;
  `RH.GravityLaw.ManyPoints.continuumExistence_of_core` derives it from two uniform bounds and three properties of the limits.

`RH.GravityLaw.ManyPoints.clauses_consistent` gives a kernel with all the clauses except `Interacting`, so these do not contradict
each other.

On the proof path: the quantum theory of all the points of the circle.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound

open scoped Topology ENNReal ComplexConjugate Real InnerProductSpace NNReal

variable {L : ℝ}

/-! ## 1. The wave system exists -/

/-- **`L²` of the table has a Hilbert basis of Hecke waves** (`RH.GravityLaw.WaveBasis.exists_waveBasis`), so the theory
of `N` points has no hypothesis. -/
theorem exists_waveSystem : Nonempty (WaveSystem ℕ) := by
  obtain ⟨b, ψ, s, lam, hb, -⟩ := WaveBasis.exists_waveBasis
  exact ⟨⟨b, ψ, s, lam, fun k => (hb k).wave, fun k => (hb k).rep⟩⟩

/-! ## 2. Limits -/

section limit

variable {ι : Type*} {𝓕 : Filter ι} [𝓕.NeBot] {k : ι → List (Letter L) → List (Letter L) → ℂ}
  {K : List (Letter L) → List (Letter L) → ℂ}

/-- **Every property that holds at every number of points passes to the limit.** -/
theorem KernelAxioms.of_tendsto (hk : ∀ i, KernelAxioms L (k i))
    (h : ∀ w w', Tendsto (fun i => k i w w') 𝓕 (𝓝 (K w w'))) : KernelAxioms L K := by
  have heq : ∀ {a b c d : List (Letter L)}, (∀ i, k i a b = k i c d) → K a b = K c d := fun {a b c d} e =>
    tendsto_nhds_unique (h a b) ((h c d).congr fun i => (e i).symm)
  have hre : ∀ a b, Tendsto (fun i => (k i a b).re) 𝓕 (𝓝 (K a b).re) := fun a b =>
    (Complex.continuous_re.tendsto _).comp (h a b)
  exact {
    normalised := tendsto_nhds_unique (h [] []) (tendsto_const_nhds.congr fun i => (hk i).normalised.symm)
    bounded := fun w w' => le_of_tendsto (h w w').norm (Eventually.of_forall fun i => (hk i).bounded w w')
    hermitian := fun w w' => tendsto_nhds_unique (h w w')
      (((Complex.continuous_conj.tendsto _).comp (h w' w)).congr fun i => ((hk i).hermitian w w').symm)
    reflection_positive := fun s a => by
      have h1 : Tendsto (fun i => (∑ w ∈ s, ∑ w' ∈ s, conj (a w) * a w' * k i w w').re) 𝓕
          (𝓝 (∑ w ∈ s, ∑ w' ∈ s, conj (a w) * a w' * K w w').re) :=
        (Complex.continuous_re.tendsto _).comp (tendsto_finsetSum _ fun w _ => tendsto_finsetSum _ fun w' _ =>
          (h w w').const_mul _)
      exact ge_of_tendsto h1 (Eventually.of_forall fun i => (hk i).reflection_positive s a)
    evolve_symmetric := fun t w w' => heq fun i => (hk i).evolve_symmetric t w w'
    evolve_semigroup := fun r t w w' => heq fun i => (hk i).evolve_semigroup r t w w'
    evolve_zero := fun w w' => heq fun i => (hk i).evolve_zero w w'
    evolve_contraction := fun t w => le_of_tendsto_of_tendsto (hre _ _) (hre _ _)
      (Eventually.of_forall fun i => (hk i).evolve_contraction t w)
    vacuum_invariant := fun t w => heq fun i => (hk i).vacuum_invariant t w
    weyl_adjoint := fun v h w w' => heq fun i => (hk i).weyl_adjoint v h w w'
    weyl_add := fun v h k w w' => heq fun i => (hk i).weyl_add v h k w w'
    weyl_zero := fun v w w' => heq fun i => (hk i).weyl_zero v w w'
    weyl_commute := fun v h u k w w' => heq fun i => (hk i).weyl_commute v h u k w w' }

end limit

variable {κ : Type*} (T : WaveSystem κ) (g : ℕ → ℝ) (A : ℕ → ℕ → Obs)

/-- The kernels bounded by `1`. -/
def kerBox (L : ℝ) : Set (List (Letter L) → List (Letter L) → ℂ) := {K | ∀ w w', K w w' ∈ Metric.closedBall 0 1}

theorem isCompact_kerBox : IsCompact (kerBox L) := by
  have h : kerBox L = Set.pi univ fun w => Set.pi univ fun w' => Metric.closedBall (0 : ℂ) 1 := by
    ext K; simp [kerBox, Set.mem_pi]
  rw [h]
  exact isCompact_univ_pi fun w => isCompact_univ_pi fun w' => isCompact_closedBall _ _

/-- **Limits exist for every choice of couplings**: along every sequence of lattices there is a filter finer than `n → ∞`
along which the correlations of all words converge, and the limit has all the properties of `KernelAxioms`. -/
theorem exists_limit (p : ℕ → ℕ) :
    ∃ (𝓕 : Filter ℕ) (K : List (Letter L) → List (Letter L) → ℂ), 𝓕.NeBot ∧ 𝓕 ≤ atTop ∧
      (∀ w w', Tendsto (fun n => latK T L g A (p n) w w') 𝓕 (𝓝 (K w w'))) ∧ KernelAxioms L K := by
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hmem : ∀ n, latK T L g A (p n) ∈ kerBox L := fun n w w' => by
    rw [mem_closedBall_zero_iff]; exact norm_latK_le T L g A (p n) w w'
  obtain ⟨K, -, hK⟩ := isCompact_kerBox.ultrafilter_le_nhds (U.map fun n => latK T L g A (p n))
    (le_principal_iff.2 (Eventually.of_forall hmem : ∀ᶠ n in (U : Filter ℕ), latK T L g A (p n) ∈ kerBox L))
  have hlim : ∀ w w', Tendsto (fun n => latK T L g A (p n) w w') U (𝓝 (K w w')) := fun w w' => by
    have h1 : Tendsto (fun n => latK T L g A (p n)) U (𝓝 K) := hK
    exact ((continuous_apply w').tendsto _).comp (((continuous_apply w).tendsto K).comp h1)
  exact ⟨U, K, inferInstance, hU, hlim, KernelAxioms.of_tendsto (fun n => latK_axioms T L g A (p n)) hlim⟩

/-- **On a countable set of words the correlations converge along a subsequence**, to the values of a kernel with all the
properties of `KernelAxioms`. -/
theorem exists_limit_countable (p : ℕ → ℕ) (S : Set (List (Letter L)))
    (hS : S.Countable) : ∃ (q : ℕ → ℕ) (K : List (Letter L) → List (Letter L) → ℂ), StrictMono q ∧ KernelAxioms L K ∧
      ∀ w ∈ S, ∀ w' ∈ S, Tendsto (fun n => latK T L g A (p (q n)) w w') atTop (𝓝 (K w w')) := by
  have := hS.to_subtype
  let k : ℕ → (S × S) → ℂ := fun n a => latK T L g A (p n) a.1 a.2
  have hc : IsCompact (Set.pi univ fun a : S × S => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun a => isCompact_closedBall _ _
  obtain ⟨K₀, -, q, hq, hlim⟩ := hc.tendsto_subseq (x := k) fun n a _ => by
    rw [mem_closedBall_zero_iff]; exact norm_latK_le T L g A (p n) a.1 a.2
  obtain ⟨𝓕, K, h1, h2, h3, h4⟩ := exists_limit T g A (p ∘ q)
  refine ⟨q, K, hq, h4, fun w hw w' hw' => ?_⟩
  have h5 : Tendsto (fun n => latK T L g A (p (q n)) w w') atTop (𝓝 (K₀ (⟨w, hw⟩, ⟨w', hw'⟩))) :=
    ((continuous_apply ((⟨w, hw⟩, ⟨w', hw'⟩) : S × S)).tendsto _).comp hlim
  rwa [tendsto_nhds_unique (h3 w w') (h5.mono_left h2)]

/-- **Limits with bounded insertions are continuous in the test function**: if the insertions of the field number `v` are bounded
by `C` at every number of points, every limit of the correlations changes by at most `L C sup |h|` when `e^{iΦ_v(h)}` is
inserted. -/
theorem limit_field_sub_le (hL : 0 ≤ L) {𝓕 : Filter ℕ} [𝓕.NeBot] {p : ℕ → ℕ} {K : List (Letter L) → List (Letter L) → ℂ}
    (hK : ∀ w w', Tendsto (fun n => latK T L g A (p n) w w') 𝓕 (𝓝 (K w w'))) {v : ℕ} {C : ℝ} (hC : ∀ n, ‖(A n v).1‖ ≤ C)
    (h : Test L) {δ : ℝ} (hδ : ∀ x, |h.1 x| ≤ δ) (w w' : List (Letter L)) :
    ‖K w (Letter.weyl v h :: w') - K w w'‖ ≤ L * δ * C := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ 0)
  refine le_of_tendsto ((hK _ _).sub (hK _ _)).norm (Eventually.of_forall fun n => ?_)
  exact (latK_field_sub_le T g A hL (p n) v h hδ w w').trans (mul_le_mul_of_nonneg_left (hC _) (by positivity))

/-- On the lattice with `n + 1` points the correlations are invariant under the translation by every multiple of the
spacing. -/
theorem latK_translation_int (n : ℕ) (k : ℤ) (w w' : List (Letter L)) :
    latK T L g A n (w.map (Letter.shift (k * (L / (n + 1))))) (w'.map (Letter.shift (k * (L / (n + 1))))) =
      latK T L g A n w w' := by
  have hadd : ∀ (a b : ℝ) (w : List (Letter L)), (w.map (Letter.shift a)).map (Letter.shift b) = w.map (Letter.shift (a + b)) :=
    fun a b w => by
      rw [List.map_map]
      refine List.map_congr_left fun l _ => ?_
      cases l with
      | evolve t => rfl
      | weyl v h =>
        simp only [Function.comp_apply, Letter.shift]
        congr 1
        exact Subtype.ext (funext fun x => congrArg h.1 (by ring))
  have h0 : ∀ w : List (Letter L), w.map (Letter.shift 0) = w := fun w => by
    conv_rhs => rw [← List.map_id w]
    refine List.map_congr_left fun l _ => ?_
    cases l with
    | evolve t => rfl
    | weyl v h =>
      simp only [Letter.shift, id]
      congr 1
      exact Subtype.ext (funext fun x => congrArg h.1 (sub_zero x))
  have hnat : ∀ (j : ℕ) (w w' : List (Letter L)), latK T L g A n (w.map (Letter.shift (j * (L / (n + 1)))))
      (w'.map (Letter.shift (j * (L / (n + 1))))) = latK T L g A n w w' := by
    intro j
    induction j with
    | zero => intro w w'; simp only [Nat.cast_zero, zero_mul, h0]
    | succ j ih =>
      intro w w'
      have e : ((j + 1 : ℕ) : ℝ) * (L / (n + 1)) = j * (L / (n + 1)) + L / (n + 1) := by push_cast; ring
      rw [e, ← hadd, ← hadd, latK_translation T g A, ih]
  rcases Int.eq_nat_or_neg k with ⟨j, rfl | rfl⟩
  · exact_mod_cast hnat j w w'
  · have h1 := hnat j (w.map (Letter.shift (((-(j : ℤ) : ℤ) : ℝ) * (L / (n + 1)))))
      (w'.map (Letter.shift (((-(j : ℤ) : ℤ) : ℝ) * (L / (n + 1)))))
    have e : (((-(j : ℤ) : ℤ) : ℝ) * (L / (n + 1))) + j * (L / (n + 1)) = 0 := by push_cast; ring
    rw [hadd, hadd, e, h0, h0] at h1
    exact h1.symm

/-- **Limits with a translation symmetry exist for every choice of couplings**: along the lattices with `(n + 1)!` points
there are limits of the correlations of all words that have all the properties of `KernelAxioms` and are invariant under
every rotation of the circle by a rational part of its length. -/
theorem exists_limit_translation : ∃ (p : ℕ → ℕ) (𝓕 : Filter ℕ)
    (K : List (Letter L) → List (Letter L) → ℂ), StrictMono p ∧ 𝓕.NeBot ∧ 𝓕 ≤ atTop ∧
      (∀ w w', Tendsto (fun n => latK T L g A (p n) w w') 𝓕 (𝓝 (K w w'))) ∧ KernelAxioms L K ∧
      ∀ (q : ℚ) (w w' : List (Letter L)), K (w.map (Letter.shift (q * L))) (w'.map (Letter.shift (q * L))) = K w w' := by
  let p : ℕ → ℕ := fun n => (n + 1).factorial - 1
  have hp1 : ∀ n, p n + 1 = (n + 1).factorial := fun n => Nat.sub_add_cancel (Nat.factorial_pos _)
  have hp : StrictMono p := strictMono_nat_of_lt_succ fun n => by
    have h0 : (n + 1).factorial < (n + 1 + 1).factorial := (Nat.factorial_lt (Nat.succ_pos n)).2 (Nat.lt_succ_self (n + 1))
    have h3 := Nat.factorial_pos (n + 1)
    have h1 := hp1 n
    have h2 := hp1 (n + 1)
    show p n < p (n + 1)
    omega
  obtain ⟨𝓕, K, h1, h2, h3, h4⟩ := exists_limit T g A p
  refine ⟨p, 𝓕, K, hp, h1, h2, h3, h4, fun q w w' => ?_⟩
  refine tendsto_nhds_unique (h3 _ _) ((h3 w w').congr' ?_)
  filter_upwards [h2 (eventually_ge_atTop q.den)] with n hn
  obtain ⟨m, hm⟩ : q.den ∣ (n + 1).factorial := Nat.dvd_factorial q.den_pos (Nat.le_succ_of_le hn)
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hf : ((p n : ℝ) + 1) = q.den * m := by exact_mod_cast (hp1 n).trans hm
  have hm0 : (m : ℝ) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hf
    have : (0 : ℝ) < (p n : ℝ) + 1 := by positivity
    linarith
  have e : (q : ℝ) * L = ((q.num * m : ℤ) : ℝ) * (L / ((p n : ℝ) + 1)) := by
    rw [hf]
    have hq : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
    rw [hq]
    push_cast
    field_simp
  rw [e]
  exact (latK_translation_int T g A (p n) _ w w').symm

/-! ## 3. The target -/

/-- An observable that is not constant on the half plane. -/
def Obs.Nonconstant (f : Obs) : Prop := ∃ z w : ℍ, f.1 z ≠ f.1 w

/-- There are nonconstant observables: `min(|ψ|, 1)` for a Hecke wave `ψ`. -/
theorem exists_nonconstant_obs : ∃ f : Obs, f.Nonconstant := by
  obtain ⟨ψ, s, lam, h, -⟩ := exists_heckeWave
  have hc : Continuous fun z : ℍ => min ‖ψ z‖ 1 := h.continuous_upper.norm.min continuous_const
  let f : BoundedContinuousFunction ℍ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup _ hc 1 fun z => by
    rw [Real.norm_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
    exact min_le_right _ _
  have hf : ∀ z, f z = min ‖ψ z‖ 1 := fun _ => rfl
  refine ⟨⟨f, fun g z => ?_⟩, ?_⟩
  · have h1 := h.oddW g z
    simp only at h1
    rw [hf, hf, h1, norm_mul, norm_chi, one_mul]
  · obtain ⟨p, hp, hne⟩ := h.ne
    refine ⟨⟨p.1 + p.2 * Complex.I, mem_upper (table_subset_upper hp)⟩,
      ⟨((0 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I, mem_upper two_pos⟩, ?_⟩
    have h2 : ψ (((0 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) = 0 :=
      h.walls 0 2 le_rfl (by norm_num) two_pos (by norm_num) (Or.inl rfl)
    show min ‖ψ (p.1 + p.2 * Complex.I)‖ 1 ≠ min ‖ψ (((0 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I)‖ 1
    rw [h2, norm_zero, min_eq_left zero_le_one]
    exact (lt_min (norm_pos_iff.2 hne) one_pos).ne'

variable (L) in
/-- The correlations of all words converge along the lattices `p 0, p 1, …`. -/
def Converges (p : ℕ → ℕ) (K : List (Letter L) → List (Letter L) → ℂ) : Prop :=
  ∀ w w', Tendsto (fun n => latK T L g A (p n) w w') atTop (𝓝 (K w w'))

variable (L) in
/-- The clauses that remain once the uniform ones are proved. -/
structure RemainingClauses (K : List (Letter L) → List (Letter L) → ℂ) : Prop where
  time_continuous : TimeContinuous K
  field_continuous : FieldContinuous K
  translation_invariant : TranslationInvariant K
  speed_one : SpeedOne K
  interacting : Interacting K
  clustering : Clustering K

/-- **The continuum theory.** On every circle there are couplings `g n` and insertions `A n v`, bounded functions of the value at
one point invariant under `W`, such that along every sequence of lattices a further subsequence converges, for all words in
evolutions and exponentials of smeared fields, to a kernel of correlations that is normalised, bounded, hermitian and
reflection positive with a symmetric contraction semigroup, an invariant vacuum and unitary exponentials of real fields that
commute at equal times, and is continuous in time and in the test functions and invariant under rotations of the circle, in
which signals travel with speed one and no slower, whose spectrum is not that of finitely many free fields, and which has a
unique vacuum. -/
def ContinuumExistence : Prop := ∀ L : ℝ, 0 < L → ∃ (g : ℕ → ℝ) (A : ℕ → ℕ → Obs), (∀ n, 0 < g n) ∧
  ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ K, Converges L T g A (p ∘ q) K ∧ KernelAxioms L K ∧
    RemainingClauses L K

/-- What remains of it: convergence along a subsequence for all words at once, and the clauses of `RemainingClauses`. -/
def ContinuumRemaining : Prop := ∀ L : ℝ, 0 < L → ∃ (g : ℕ → ℝ) (A : ℕ → ℕ → Obs), (∀ n, 0 < g n) ∧
  ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ K, Converges L T g A (p ∘ q) K ∧ RemainingClauses L K

/-- **The finite theories give every clause of `KernelAxioms`**: the target is equivalent to what remains. -/
theorem continuumExistence_iff : ContinuumExistence T ↔ ContinuumRemaining T := by
  constructor
  · intro h L hL
    obtain ⟨g, A, h0, h1⟩ := h L hL
    refine ⟨g, A, h0, fun p hp => ?_⟩
    obtain ⟨q, h2, K, h3, -, h4⟩ := h1 p hp
    exact ⟨q, h2, K, h3, h4⟩
  · intro h L hL
    obtain ⟨g, A, h0, h1⟩ := h L hL
    refine ⟨g, A, h0, fun p hp => ?_⟩
    obtain ⟨q, h2, K, h3, h4⟩ := h1 p hp
    exact ⟨q, h2, K, h3, KernelAxioms.of_tendsto (fun n => latK_axioms T L g A ((p ∘ q) n)) h3, h4⟩

/-- **The lowest energy of the lattice theory** is at least `4π² (n + 1)` times the scale `g² (n + 1)/(2L)`: the energy
that is subtracted in the limit. -/
theorem vacuum_energy_ge (L : ℝ) (n : ℕ) :
    (scaleL L g n : ℝ) * (4 * π ^ 2 * (n + 1)) ≤ scaleL L g n * lamN T (n + 1) 0 (epsL g n) := by
  have h := lamN_lower_bound T (n + 1) (epsL_nonneg g n) 0
  push_cast at h
  exact mul_le_mul_of_nonneg_left h (NNReal.coe_nonneg _)

end RH.GravityLaw.ManyPoints
