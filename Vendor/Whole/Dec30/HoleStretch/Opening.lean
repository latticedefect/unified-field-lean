import Vendor.Whole.Dec25.IndexFlow.Crossing
import Vendor.Whole.Dec27.HoleDirections.Count

/-!
# The Myers–Perry opening is a vortex resonance: one crossing theorem for both

Tom, 2026-12-30: "higher dimensional blackholes with ricci flow is intersitng", "it should be the navier stokes of stretching
vortex"; on "Build the crossing join: derive the Myers–Perry instability count from the stretching theorem, one engine for both":
"Build the crossing join".

## Used by name

* The engine: `not_hasNeg_of_crossing`, `hasDerivWithinAt_pencil`, `form_pencil_slope` (`Vendor/Whole/Dec25/IndexFlow/Crossing.lean`);
  `pencil`, `Above`, `HasNeg`, `HasPos`, `form_pencil`, `hasNeg_pencil_iff`, `pencil_isSymmetric`, `hasNeg_or_hasPos`,
  `not_above_of_rank_le`, `posDefOn_iff`, `form_neg` (`Vendor/Whole/Dec25/IndexFlow/InertiaFlow.lean`, ym_gap's port).
  `RH.VortexJoins.not_above_of_stretch` (`Vendor/Whole/Dec25/VortexJoins/VortexStretch.lean`) is the same engine for a deformation
  gradient; `gap_of_stretch_bound` is it for the transfer step.
* The hole: `bend`, `unstable`, `count_split`, `bend_form`, `kap_equal`, `warm_iff` (`Vendor/Whole/Dec27/HoleDirections/Count.lean`),
  `form_equal`, `le_sigNeg` (`Planes.lean`), `mu_pos` (`Area.lean`); Mathlib's `exists_finrank_eq_sigNeg_and_negDef`. Not used:
  `count_slow`, `count_fast`, `block_opens`, `together_stable`. The count is derived here again, by the engine.

## What is here

* **The engine, both signs** (`not_above_of_stretch_symm`, `not_below_of_stretch`). Along a path of symmetric steps `T` with a
  threshold `w`, at a resonance `T² v = w² v`: if the stretching `⟪T v, T' v⟫` is below the threshold's growth `w w' ‖v‖²`, no
  direction goes above the threshold (the vortex and the gap); if it is above, no direction comes back below (`Below`). Both are
  `not_hasNeg_of_crossing`, for the pencil `w² − T²` and for its negative. `above_of_not_below`: off a resonance, what is not below
  is above.
* **The hole is a pencil** (`bend_eq_pencil`, `succ_le_unstable_iff`). On the changes of the `n` spins at fixed mass, the second
  derivative of the free energy of the Myers–Perry hole with equal spins `b` and horizon `r` is, after a change of variables
  (`lines`), the vortex pencil `r² ‖y‖² − ‖T y‖²` with `T = b P`, `P` the projection on the spin differences (`spinDiff`). So
  `k + 1 ≤ unstable ↔ Above (b P) r k`: the hole's unstable directions are the size and the spin differences that the spin `b`
  stretches past the horizon radius `r`.
* **The count from the engine.** `unstable_le`: at most `n`, from the rank bound of the vortex (`not_above_of_rank_le`; `P` has
  rank `n - 1`). `slow_by_crossing`: for `b² ≤ r²` it is `1`, from the vortex direction of the engine along `s ↦ s b P` from `T = 0`,
  with no resonance before the end. `fast_by_crossing`: for `b² > r²` it is `n`, from the other direction of the engine, started
  at the opening `s₀ = r / |b|`, where only the sum is below the threshold (`P` has corank one), and an index count at the end.
  `count_by_crossing`: the count of `RH.HoleDirections.count`, `1` or `n`, obtained this way.
* **The opening is the resonance** (`resonance_iff`, `stretch_at_resonance`). `T² v = r² v` with `v ≠ 0` happens exactly at
  `(s b)² = r²` on the spin differences, and there the stretching is `s b² ‖v‖² > 0 = w w' ‖v‖²`. The condition of the vortex and of
  the gap fails at the opening with the opposite sign, and the engine then gives the jump `n - 1`, the dimension of the spin
  differences.

## What it says, and what it does not

The ultraspinning threshold `b² = r²` and the vortex threshold `‖T v‖ = w ‖v‖` are one condition, and the count of unstable
directions of the hole and the count of lines stretched past the threshold are one index, governed by the sign of the stretching at
the resonance. For the vortex that sign is the open hypothesis; for the hole it is computed, and it is the wrong sign for stability.
The change of variables uses the closed form of the second derivative (`form_equal`); the engine replaces the inspection of that
form, not its computation. The direct count in `Count.lean` is shorter. Nothing here is a Ricci flow: that a negative direction of the
free energy grows under the flow is cited in `Count.lean` and not proved.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HoleStretch

open YangMills.InertiaFlow RH.IndexFlow Module Set Filter Topology
open RH.GravityLaw.MyersPerryVacuum (horizonFn)
open RH.HoleComplexTime (kap)
open scoped InnerProductSpace

/-! ## The engine, both signs -/

section engine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- At least `k` independent directions strictly below the threshold. -/
def Below (T : E →L[ℝ] E) (w : ℝ) (k : ℕ) : Prop :=
  ∃ V : Submodule ℝ E, k ≤ finrank ℝ V ∧ ∀ v ∈ V, v ≠ 0 → ‖T v‖ ^ 2 < w ^ 2 * ‖v‖ ^ 2

omit [FiniteDimensional ℝ E] in
theorem hasPos_pencil_iff {T : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric) (w : ℝ) (k : ℕ) :
    HasPos (pencil T w) k ↔ Below T w k := by
  unfold HasPos Below PosDefOn
  simp only [form_pencil hT, sub_pos]

omit [FiniteDimensional ℝ E] in
theorem hasNeg_neg_iff (A : E →L[ℝ] E) (k : ℕ) : HasNeg (-A) k ↔ HasPos A k := by
  unfold HasNeg HasPos
  simp only [posDefOn_iff]

omit [FiniteDimensional ℝ E] in
theorem isSymmetric_neg {A : E →L[ℝ] E} (h : (A : E →ₗ[ℝ] E).IsSymmetric) : ((-A : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := by
  intro u v
  have := h u v
  simp only [ContinuousLinearMap.coe_coe] at this
  simp only [ContinuousLinearMap.coe_neg, LinearMap.neg_apply, ContinuousLinearMap.coe_coe, inner_neg_left, inner_neg_right, this]

omit [FiniteDimensional ℝ E] in
theorem pencil_apply_eq_zero {T : E →L[ℝ] E} {w : ℝ} {v : E} : pencil T w v = 0 ↔ T (T v) = w ^ 2 • v := by
  simp only [pencil, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.mul_apply, sub_eq_zero]
  exact eq_comm

/-- **Stretching below the threshold's growth at every resonance: no direction goes above the threshold.** For every `k`;
`gap_of_stretch_bound` is the case `k = 2` from rank one. -/
theorem not_above_of_stretch_symm {T T' : ℝ → E →L[ℝ] E} {w w' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hT : ContinuousOn T (Icc a b)) (hw : ContinuousOn w (Icc a b)) (hsym : ∀ s ∈ Icc a b, (T s : E →ₗ[ℝ] E).IsSymmetric)
    (hsym' : ∀ s ∈ Ico a b, (T' s : E →ₗ[ℝ] E).IsSymmetric) (hdT : ∀ s ∈ Ico a b, HasDerivWithinAt T (T' s) (Ioi s) s)
    (hdw : ∀ s ∈ Ico a b, HasDerivWithinAt w (w' s) (Ioi s) s)
    (hstretch : ∀ s ∈ Ico a b, ∀ v, v ≠ 0 → T s (T s v) = w s ^ 2 • v → ⟪T s v, T' s v⟫_ℝ < w s * w' s * ‖v‖ ^ 2)
    {k : ℕ} (ha : ¬ Above (T a) (w a) k) : ¬ Above (T b) (w b) k := by
  rw [← hasNeg_pencil_iff (hsym a ⟨le_rfl, hab⟩)] at ha
  rw [← hasNeg_pencil_iff (hsym b ⟨hab, le_rfl⟩)]
  exact not_hasNeg_of_crossing (A := fun s => pencil (T s) (w s)) hab
    (((hw.pow 2).smul continuousOn_const).sub (hT.mul hT)) (fun s hs => pencil_isSymmetric (hsym s hs) (w s))
    (fun s hs => hasDerivWithinAt_pencil (hdT s hs) (hdw s hs)) (fun s hs v hv0 hv => by
      rw [form_pencil_slope (hsym s (Ico_subset_Icc_self hs)) (hsym' s hs)]
      have := hstretch s hs v hv0 (pencil_apply_eq_zero.1 hv)
      linarith) ha

/-- **Stretching above the threshold's growth at every resonance: no direction comes back below the threshold.** The same engine,
for the negative of the pencil. -/
theorem not_below_of_stretch {T T' : ℝ → E →L[ℝ] E} {w w' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hT : ContinuousOn T (Icc a b)) (hw : ContinuousOn w (Icc a b)) (hsym : ∀ s ∈ Icc a b, (T s : E →ₗ[ℝ] E).IsSymmetric)
    (hsym' : ∀ s ∈ Ico a b, (T' s : E →ₗ[ℝ] E).IsSymmetric) (hdT : ∀ s ∈ Ico a b, HasDerivWithinAt T (T' s) (Ioi s) s)
    (hdw : ∀ s ∈ Ico a b, HasDerivWithinAt w (w' s) (Ioi s) s)
    (hstretch : ∀ s ∈ Ico a b, ∀ v, v ≠ 0 → T s (T s v) = w s ^ 2 • v → w s * w' s * ‖v‖ ^ 2 < ⟪T s v, T' s v⟫_ℝ)
    {k : ℕ} (ha : ¬ Below (T a) (w a) k) : ¬ Below (T b) (w b) k := by
  rw [← hasPos_pencil_iff (hsym a ⟨le_rfl, hab⟩), ← hasNeg_neg_iff] at ha
  rw [← hasPos_pencil_iff (hsym b ⟨hab, le_rfl⟩), ← hasNeg_neg_iff]
  exact not_hasNeg_of_crossing (A := fun s => -pencil (T s) (w s)) hab
    ((((hw.pow 2).smul continuousOn_const).sub (hT.mul hT)).neg)
    (fun s hs => isSymmetric_neg (pencil_isSymmetric (hsym s hs) (w s)))
    (fun s hs => (hasDerivWithinAt_pencil (hdT s hs) (hdw s hs)).neg) (fun s hs v hv0 hv => by
      have hv' : pencil (T s) (w s) v = 0 := by
        have h := hv
        simp only [ContinuousLinearMap.neg_apply, neg_eq_zero] at h
        exact h
      rw [form_neg, form_pencil_slope (hsym s (Ico_subset_Icc_self hs)) (hsym' s hs)]
      have := hstretch s hs v hv0 (pencil_apply_eq_zero.1 hv')
      linarith) ha

/-- **Off a resonance, what is not below the threshold is above it**: with `finrank E - k` directions never below, `k + 1` are
above. -/
theorem above_of_not_below {T : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric) {w : ℝ}
    (hres : ∀ v, T (T v) = w ^ 2 • v → v = 0) (k : ℕ) (h : ¬ Below T w (finrank ℝ E - k)) : Above T w (k + 1) := by
  rcases hasNeg_or_hasPos (pencil_isSymmetric hT w) (fun v hv => hres v (pencil_apply_eq_zero.1 hv)) k with h1 | h1
  · exact (hasNeg_pencil_iff hT w _).1 h1
  · exact absurd ((hasPos_pencil_iff hT w _).1 h1) h

end engine

/-! ## The spin differences -/

section spins

variable {n : ℕ}

/-- The changes of the `n` spins, with the Euclidean inner product. -/
abbrev Spins (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The mean of the entries of a function on `Fin n`. -/
def avg (f : Fin n → ℝ) : ℝ := (∑ j, f j) / n

theorem sum_sub_avg (hn : (n : ℝ) ≠ 0) (f : Fin n → ℝ) : ∑ i, (f i - avg f) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, avg]
  field_simp
  ring

/-- **The square of a change split into its spread and its mean.** -/
theorem sum_sq_split (hn : (n : ℝ) ≠ 0) (f : Fin n → ℝ) (p q : ℝ) :
    ∑ i, (p * (f i - avg f) + q * avg f) ^ 2 = p ^ 2 * (∑ i, f i ^ 2 - (∑ i, f i) ^ 2 / n) + q ^ 2 * ((∑ i, f i) ^ 2 / n) := by
  have e : ∀ i, (p * (f i - avg f) + q * avg f) ^ 2 = p ^ 2 * f i ^ 2 + 2 * p * (q - p) * avg f * f i + (q - p) ^ 2 * avg f ^ 2 :=
    fun i => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [avg]
  field_simp
  ring

/-- The constant change `𝟙`. -/
def one (n : ℕ) : Spins n := WithLp.toLp 2 fun _ => (1 : ℝ)

/-- **The projection on the spin differences**: a change less its mean, on every plane. -/
def spinDiffLin (n : ℕ) : Spins n →ₗ[ℝ] Spins n where
  toFun y := WithLp.toLp 2 fun i => y i - avg (fun j => y j)
  map_add' y z := by
    ext i
    simp only [PiLp.toLp_apply, PiLp.add_apply, avg, Finset.sum_add_distrib]
    ring
  map_smul' c y := by
    ext i
    simp only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, avg, ← Finset.mul_sum]
    ring

/-- The projection on the spin differences, as a continuous operator. -/
def spinDiff (n : ℕ) : Spins n →L[ℝ] Spins n := LinearMap.toContinuousLinearMap (spinDiffLin n)

theorem spinDiff_apply (y : Spins n) (i : Fin n) : spinDiff n y i = y i - avg (fun j => y j) := rfl

theorem inner_spins (y z : Spins n) : ⟪y, z⟫_ℝ = ∑ i, y i * z i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem norm_sq_spins (y : Spins n) : ‖y‖ ^ 2 = ∑ i, y i ^ 2 := EuclideanSpace.real_norm_sq_eq y

theorem spinDiff_isSymmetric : ((spinDiff n : Spins n →L[ℝ] Spins n) : Spins n →ₗ[ℝ] Spins n).IsSymmetric := by
  intro y z
  simp only [ContinuousLinearMap.coe_coe, inner_spins, spinDiff_apply, avg]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem avg_spinDiff (hn : (n : ℝ) ≠ 0) (y : Spins n) : avg (fun j => spinDiff n y j) = 0 := by
  simp only [spinDiff_apply]
  rw [avg, sum_sub_avg hn (fun j => y j), zero_div]

theorem spinDiff_idem (hn : (n : ℝ) ≠ 0) (y : Spins n) : spinDiff n (spinDiff n y) = spinDiff n y := by
  ext i
  rw [spinDiff_apply (spinDiff n y), avg_spinDiff hn, sub_zero]

theorem norm_sq_spinDiff (hn : (n : ℝ) ≠ 0) (y : Spins n) :
    ‖spinDiff n y‖ ^ 2 = ∑ i, y i ^ 2 - (∑ i, y i) ^ 2 / n := by
  have h := sum_sq_split hn (fun j => y j) 1 0
  simp only [one_mul, zero_mul, add_zero, one_pow, zero_pow two_ne_zero] at h
  rw [norm_sq_spins]
  simp only [spinDiff_apply]
  rw [h]

theorem norm_sq_mean (hn : (n : ℝ) ≠ 0) (y : Spins n) : ‖y - spinDiff n y‖ ^ 2 = (∑ i, y i) ^ 2 / n := by
  have h := sum_sq_split hn (fun j => y j) 0 1
  simp only [zero_mul, zero_add, one_mul, one_pow, zero_pow two_ne_zero] at h
  rw [norm_sq_spins]
  simp only [PiLp.sub_apply, spinDiff_apply, sub_sub_cancel]
  rw [h]

theorem norm_sq_split (hn : (n : ℝ) ≠ 0) (y : Spins n) : ‖y‖ ^ 2 = ‖spinDiff n y‖ ^ 2 + ‖y - spinDiff n y‖ ^ 2 := by
  rw [norm_sq_spinDiff hn, norm_sq_mean hn, norm_sq_spins]
  ring

theorem spinDiff_one (hn : (n : ℝ) ≠ 0) : spinDiff n (one n) = 0 := by
  ext i
  simp only [spinDiff_apply, one, PiLp.toLp_apply, avg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, PiLp.zero_apply]
  field_simp
  ring

theorem one_ne_zero' (hn : 0 < n) : one n ≠ 0 := fun h => by
  have := congrArg (fun y : Spins n => y ⟨0, hn⟩) h
  simp [one] at this

theorem finrank_spins : finrank ℝ (Spins n) = n := finrank_euclideanSpace_fin

/-- **`P` has rank `n - 1`**: the constant change is in its kernel. -/
theorem rank_spinDiff (hn : 0 < n) : finrank ℝ (LinearMap.range ((spinDiff n : Spins n →L[ℝ] Spins n) : Spins n →ₗ[ℝ] Spins n)) ≤ n - 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 := LinearMap.finrank_range_add_finrank_ker ((spinDiff n : Spins n →L[ℝ] Spins n) : Spins n →ₗ[ℝ] Spins n)
  rw [finrank_spins] at h1
  have h2 : Submodule.span ℝ {one n} ≤ LinearMap.ker ((spinDiff n : Spins n →L[ℝ] Spins n) : Spins n →ₗ[ℝ] Spins n) := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact spinDiff_one hn'
  have h3 := Submodule.finrank_mono h2
  rw [finrank_span_singleton (one_ne_zero' hn)] at h3
  omega

/-- **`1 - P` has rank at most one**: what is left of a change is its mean. -/
theorem rank_mean : finrank ℝ (LinearMap.range ((1 - spinDiff n : Spins n →L[ℝ] Spins n) : Spins n →ₗ[ℝ] Spins n)) ≤ 1 := by
  have h : LinearMap.range ((1 - spinDiff n : Spins n →L[ℝ] Spins n) : Spins n →ₗ[ℝ] Spins n) ≤ Submodule.span ℝ {one n} := by
    rintro z ⟨y, rfl⟩
    refine Submodule.mem_span_singleton.2 ⟨avg (fun j => y j), ?_⟩
    ext i
    simp [one, spinDiff_apply]
  exact (Submodule.finrank_mono h).trans ((finrank_span_le_card ({one n} : Set (Spins n))).trans (by simp))

theorem range_smul_le (c : ℝ) (A : Spins n →L[ℝ] Spins n) :
    LinearMap.range ((c • A : Spins n →L[ℝ] Spins n) : Spins n →ₗ[ℝ] Spins n) ≤ LinearMap.range (A : Spins n →ₗ[ℝ] Spins n) := by
  rintro z ⟨y, rfl⟩
  exact ⟨c • y, by simp⟩

/-- The step `c P`: the spin `c` acting on the spin differences. -/
theorem smul_isSymmetric (c : ℝ) : ((c • spinDiff n : Spins n →L[ℝ] Spins n) : Spins n →ₗ[ℝ] Spins n).IsSymmetric := by
  intro y z
  have := spinDiff_isSymmetric y z
  simp only [ContinuousLinearMap.coe_coe] at this
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smul_apply, inner_smul_left, inner_smul_right, this, conj_trivial]

theorem norm_sq_smul_spinDiff (c : ℝ) (y : Spins n) : ‖(c • spinDiff n) y‖ ^ 2 = c ^ 2 * ‖spinDiff n y‖ ^ 2 := by
  rw [ContinuousLinearMap.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- **The resonance of `c P` at the threshold `r`** is `c² = r²` on the spin differences. -/
theorem resonance_iff (hn : (n : ℝ) ≠ 0) {c r : ℝ} (hr : r ≠ 0) {v : Spins n} (hv : v ≠ 0) :
    (c • spinDiff n) ((c • spinDiff n) v) = r ^ 2 • v ↔ c ^ 2 = r ^ 2 ∧ spinDiff n v = v := by
  have e : (c • spinDiff n) ((c • spinDiff n) v) = c ^ 2 • spinDiff n v := by
    simp only [ContinuousLinearMap.smul_apply, map_smul, spinDiff_idem hn, smul_smul, sq]
  rw [e]
  constructor
  · intro h
    have hP := congrArg (spinDiff n) h
    simp only [map_smul, spinDiff_idem hn] at hP
    -- `c² P v = r² P v`, and `c² P v = r² v`
    have hPv : spinDiff n v ≠ 0 := by
      intro h0
      rw [h0, smul_zero] at h
      exact hv ((smul_eq_zero.1 h.symm).resolve_left (pow_ne_zero 2 hr))
    have hc : c ^ 2 = r ^ 2 := by
      have h2 : (c ^ 2 - r ^ 2) • spinDiff n v = 0 := by rw [sub_smul, hP, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hPv)
    refine ⟨hc, ?_⟩
    rw [hc] at h
    exact smul_right_injective _ (pow_ne_zero 2 hr) h
  · rintro ⟨hc, hP⟩
    rw [hc, hP]

/-- **The stretching at the resonance** along `s ↦ s b P`: `⟪T v, T' v⟫ = s b² ‖v‖²`, positive. -/
theorem stretch_at_resonance (hn : (n : ℝ) ≠ 0) {b r s : ℝ} (hr : r ≠ 0) (hs : 0 ≤ s) {v : Spins n} (hv : v ≠ 0)
    (hres : ((s * b) • spinDiff n) (((s * b) • spinDiff n) v) = r ^ 2 • v) :
    ⟪((s * b) • spinDiff n) v, (b • spinDiff n) v⟫_ℝ = s * b ^ 2 * ‖v‖ ^ 2 ∧ 0 < s * b ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨hc, hP⟩ := (resonance_iff hn hr hv).1 hres
  have e : ⟪((s * b) • spinDiff n) v, (b • spinDiff n) v⟫_ℝ = s * b ^ 2 * ‖v‖ ^ 2 := by
    simp only [ContinuousLinearMap.smul_apply, hP, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial]
    ring
  refine ⟨e, ?_⟩
  have hsb : 0 < (s * b) ^ 2 := by rw [hc]; positivity
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_mul] at hsb; simp at hsb
  have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hsb; simp at hsb
  have : 0 < ‖v‖ := norm_pos_iff.2 hv
  have : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  positivity

end spins

/-! ## The hole is a pencil -/

section hole

variable {n : ℕ} {μ b r : ℝ}

/-- **The change of variables** from the spins of the hole to the lines of the vortex: spread scaled by `p`, mean by `q`. -/
def linesLin (n : ℕ) (p q : ℝ) : (Fin n → ℝ) →ₗ[ℝ] Spins n where
  toFun x := WithLp.toLp 2 fun i => p * (x i - avg x) + q * avg x
  map_add' x y := by
    ext i
    simp only [PiLp.toLp_apply, PiLp.add_apply, Pi.add_apply, avg, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    ext i
    simp only [PiLp.toLp_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, avg, ← Finset.mul_sum]
    ring

theorem linesLin_apply (p q : ℝ) (x : Fin n → ℝ) (i : Fin n) : linesLin n p q x i = p * (x i - avg x) + q * avg x := rfl

theorem avg_linesLin (hn : (n : ℝ) ≠ 0) (p q : ℝ) (x : Fin n → ℝ) : avg (fun j => linesLin n p q x j) = q * avg x := by
  simp only [linesLin_apply]
  rw [avg, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sub_avg hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

theorem linesLin_injective (hn : (n : ℝ) ≠ 0) {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) : Function.Injective (linesLin n p q) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hm : avg x = 0 := by
    have := avg_linesLin hn p q x
    rw [hx] at this
    simp only [PiLp.zero_apply, avg, Finset.sum_const_zero, zero_div] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hq
  funext i
  have := congrArg (fun y : Spins n => y i) hx
  simp only [linesLin_apply, hm, sub_zero, mul_zero, add_zero, PiLp.zero_apply] at this
  exact (mul_eq_zero.1 this).resolve_left hp

/-- The change of variables, as an isomorphism. -/
def lines (hn : 0 < n) {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) : (Fin n → ℝ) ≃ₗ[ℝ] Spins n :=
  LinearEquiv.ofBijective (linesLin n p q) ⟨linesLin_injective (by exact_mod_cast hn.ne') hp hq,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [finrank_spins, Module.finrank_fin_fun])).1
      (linesLin_injective (by exact_mod_cast hn.ne') hp hq)⟩

/-- **The pencil in the new variables**: `r² (p² A + q² B) − b² p² A`, `A` the spread and `B` the mean. -/
theorem form_pencil_lines (hn : (n : ℝ) ≠ 0) (p q b r : ℝ) (x : Fin n → ℝ) :
    form (pencil (b • spinDiff n) r) (linesLin n p q x) =
      (r ^ 2 - b ^ 2) * p ^ 2 * (∑ i, x i ^ 2 - (∑ i, x i) ^ 2 / n) + r ^ 2 * q ^ 2 * ((∑ i, x i) ^ 2 / n) := by
  rw [form_pencil (smul_isSymmetric b), norm_sq_smul_spinDiff, norm_sq_spinDiff hn, norm_sq_spins]
  have hP : ∀ i, linesLin n p q x i - avg (fun j => linesLin n p q x j) = p * (x i - avg x) + 0 * avg x := fun i => by
    rw [avg_linesLin hn, linesLin_apply]; ring
  have h1 := sum_sq_split hn x p q
  have h2 := sum_sq_split hn x p 0
  have h3 : ∑ i, linesLin n p q x i ^ 2 - (∑ i, linesLin n p q x i) ^ 2 / n =
      ∑ i, (linesLin n p q x i - avg (fun j => linesLin n p q x j)) ^ 2 := by
    have := sum_sq_split hn (fun j => linesLin n p q x j) 1 0
    simp only [one_mul, zero_mul, add_zero, one_pow, zero_pow two_ne_zero] at this
    rw [this]
  simp only [linesLin_apply] at h1 h3 hP ⊢
  rw [h3]
  simp only [hP, h1, h2]
  ring

/-- The coefficient of the square of the sum in the closed form of the second derivative (`form_equal`). -/
def sumCoeff (n : ℕ) (b r κ : ℝ) : ℝ := (2 * n - 1) * (b ^ 2 + (2 * n - 1) * r ^ 2) / (4 * n * κ ^ 2 * r ^ 2 * (r ^ 2 + b ^ 2) ^ 2)

/-- The scale of the spread. -/
def spreadScale (μ b r : ℝ) : ℝ := Real.sqrt (1 / (μ * (r ^ 2 + b ^ 2) ^ 2))

/-- The scale of the mean. -/
def meanScale (n : ℕ) (μ b r κ : ℝ) : ℝ := Real.sqrt (sumCoeff n b r κ * n / μ) / r

theorem sumCoeff_pos (hn : 0 < n) (hr : 0 < r) {κ : ℝ} (hκ : 0 < κ) : 0 < sumCoeff n b r κ := by
  have h2 := RH.HoleDirections.two_n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : 0 < b ^ 2 + (2 * n - 1) * r ^ 2 := by have := mul_pos h2 (pow_pos hr 2); positivity
  unfold sumCoeff
  positivity

/-- **The hole's second derivative at fixed mass is the vortex pencil**, after the change of variables `lines`: with equal spins
`b`, horizon `r`, the step `b P` and the threshold `r`. -/
theorem bend_eq_pencil (hn : 0 < n) (hr : 0 < r) (hh : horizonFn μ (fun _ : Fin n => b) r = 0)
    (hκ : 0 < kap μ (fun _ : Fin n => b) r) (x : Fin n → ℝ) :
    RH.HoleDirections.bend μ (fun _ : Fin n => b) r (0, x) =
      form (pencil (b • spinDiff n) r) (linesLin n (spreadScale μ b r) (meanScale n μ b r (kap μ (fun _ : Fin n => b) r)) x) := by
  have hμ := RH.HoleDirections.mu_pos hr hh
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set κ := kap μ (fun _ : Fin n => b) r with hκdef
  have hC := sumCoeff_pos (b := b) hn hr hκ
  rw [form_pencil_lines hn', RH.HoleDirections.bend_form hr hh hκ, RH.HoleDirections.form_equal hn hr hκ (RH.HoleDirections.kap_equal hr hh)]
  have hp : spreadScale μ b r ^ 2 = 1 / (μ * (r ^ 2 + b ^ 2) ^ 2) := Real.sq_sqrt (by positivity)
  have hq : meanScale n μ b r κ ^ 2 = sumCoeff n b r κ * n / μ / r ^ 2 := by
    rw [meanScale, div_pow, Real.sq_sqrt (by positivity)]
  rw [hp, hq]
  unfold sumCoeff
  have hD : r ^ 2 + b ^ 2 ≠ 0 := by positivity
  field_simp

theorem spreadScale_ne (hμ : 0 < μ) (hr : 0 < r) : spreadScale μ b r ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'

theorem meanScale_ne (hn : 0 < n) (hμ : 0 < μ) (hr : 0 < r) {κ : ℝ} (hκ : 0 < κ) : meanScale n μ b r κ ≠ 0 := by
  have hC := sumCoeff_pos (b := b) hn hr hκ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  exact (div_pos (Real.sqrt_pos.2 (by positivity)) hr).ne'

/-- **The hole's unstable directions are the size and the spin differences stretched past the horizon.** -/
theorem succ_le_unstable_iff (hn : 0 < n) (hr : 0 < r) (hh : horizonFn μ (fun _ : Fin n => b) r = 0)
    (hκ : 0 < kap μ (fun _ : Fin n => b) r) (k : ℕ) :
    k + 1 ≤ RH.HoleDirections.unstable μ (fun _ : Fin n => b) r ↔ Above (b • spinDiff n) r k := by
  have hμ := RH.HoleDirections.mu_pos hr hh
  set Q := (RH.HoleDirections.bend μ (fun _ : Fin n => b) r).comp (LinearMap.inr ℝ ℝ (Fin n → ℝ)) with hQ
  set L := lines hn (spreadScale_ne (b := b) hμ hr) (meanScale_ne (b := b) hn hμ hr hκ) with hL
  have key : ∀ x, Q x = form (pencil (b • spinDiff n) r) (L x) := fun x => bend_eq_pencil hn hr hh hκ x
  rw [RH.HoleDirections.count_split hn hr hh hκ, ← hQ, add_comm 1, Nat.add_le_add_iff_right,
    ← hasNeg_pencil_iff (smul_isSymmetric b)]
  constructor
  · intro hk
    obtain ⟨V, hV, hd⟩ := exists_finrank_eq_sigNeg_and_negDef Q
    refine ⟨V.map (L : (Fin n → ℝ) →ₗ[ℝ] Spins n), ?_, ?_⟩
    · rw [LinearEquiv.finrank_map_eq, hV]; exact hk
    · rintro y ⟨x, hx, rfl⟩ hy0
      have hx0 : x ≠ 0 := fun h => hy0 (by rw [h, map_zero])
      have := hd ⟨x, hx⟩ (fun h => hx0 (congrArg Subtype.val h))
      simp only [QuadraticMap.restrict_apply, QuadraticMap.neg_apply] at this
      show form (pencil (b • spinDiff n) r) (L x) < 0
      rw [← key]; linarith
  · rintro ⟨W, hW, hneg⟩
    have h1 := RH.HoleDirections.le_sigNeg Q (W.map (L.symm : Spins n →ₗ[ℝ] (Fin n → ℝ))) fun x hx hx0 => by
      obtain ⟨y, hy, rfl⟩ := hx
      have hy0 : y ≠ 0 := fun h => hx0 (by rw [h, map_zero])
      rw [key]
      have e : L (L.symm y) = y := L.apply_symm_apply y
      simp only [LinearEquiv.coe_coe] at e ⊢
      rw [e]
      exact hneg y hy hy0
    rw [LinearEquiv.finrank_map_eq] at h1
    omega

end hole

/-! ## The count from the engine -/

section count

variable {n : ℕ} {μ b r : ℝ}

/-- **At most `n` unstable directions**: the vortex's rank bound, `P` having rank `n - 1`. -/
theorem unstable_le (hn : 0 < n) (hr : 0 < r) (hh : horizonFn μ (fun _ : Fin n => b) r = 0)
    (hκ : 0 < kap μ (fun _ : Fin n => b) r) : RH.HoleDirections.unstable μ (fun _ : Fin n => b) r ≤ n := by
  by_contra h
  have hA := (succ_le_unstable_iff hn hr hh hκ n).1 (by omega)
  have hrk := not_above_of_rank_le ((Submodule.finrank_mono (range_smul_le b (spinDiff n))).trans (rank_spinDiff hn)) r
  rw [Nat.sub_add_cancel hn] at hrk
  exact hrk hA

/-- The path `s ↦ s b P` of steps, with the constant threshold `r`. -/
theorem path_facts (b : ℝ) (s : ℝ) :
    HasDerivWithinAt (fun t : ℝ => (t * b) • spinDiff n) (b • spinDiff n) (Ioi s) s := by
  have := (hasDerivAt_mul_const (x := s) b).smul_const (spinDiff n)
  exact this.hasDerivWithinAt

theorem path_continuous (b : ℝ) (I : Set ℝ) : ContinuousOn (fun t : ℝ => (t * b) • spinDiff n) I :=
  ((continuous_id.mul continuous_const).smul continuous_const).continuousOn

/-- **Up to the opening the size is the only unstable direction**, from the vortex direction of the engine: along `s ↦ s b P`
from `T = 0` there is no resonance before the end. -/
theorem slow_by_crossing (hn : 0 < n) (hr : 0 < r) (hh : horizonFn μ (fun _ : Fin n => b) r = 0)
    (hκ : 0 < kap μ (fun _ : Fin n => b) r) (hb : b ^ 2 ≤ r ^ 2) : RH.HoleDirections.unstable μ (fun _ : Fin n => b) r = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h0 : ¬ Above ((0 * b) • spinDiff n) r (0 + 1) := not_above_of_rank_le (by simp) r
  have h1 : ¬ Above ((1 * b) • spinDiff n) r (0 + 1) :=
    not_above_of_stretch_symm (T := fun s => (s * b) • spinDiff n) (T' := fun _ => b • spinDiff n) (w := fun _ => r)
      (w' := fun _ => 0) zero_le_one (path_continuous b _) continuousOn_const (fun s _ => smul_isSymmetric (s * b))
      (fun _ _ => smul_isSymmetric b) (fun s _ => path_facts b s) (fun s _ => hasDerivWithinAt_const _ _ _)
      (fun s hs v hv0 hres => by
        exfalso
        obtain ⟨hc, -⟩ := (resonance_iff hn' hr.ne' hv0).1 hres
        have hs1 : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
        have : (s * b) ^ 2 < r ^ 2 := by
          rw [mul_pow]
          nlinarith [sq_nonneg b, pow_pos hr 2, sq_nonneg s]
        linarith) h0
  rw [one_mul] at h1
  have hsplit := RH.HoleDirections.count_split hn hr hh hκ
  have h2 : ¬ (1 + 1 ≤ RH.HoleDirections.unstable μ (fun _ : Fin n => b) r) := fun h =>
    h1 ((succ_le_unstable_iff hn hr hh hκ 1).1 h)
  omega

/-- **Past the opening there are `n`**, from the other direction of the engine: started at the opening, where only the mean is
below the threshold, with the stretching above the threshold's growth at the resonance. -/
theorem fast_by_crossing (hn : 0 < n) (hr : 0 < r) (hh : horizonFn μ (fun _ : Fin n => b) r = 0)
    (hκ : 0 < kap μ (fun _ : Fin n => b) r) (hb : r ^ 2 < b ^ 2) : RH.HoleDirections.unstable μ (fun _ : Fin n => b) r = n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  -- a warm hole past the opening has at least two planes
  have hn2 : 2 ≤ n := by
    by_contra h
    have h1 : n = 1 := by omega
    have hw := (RH.HoleDirections.warm_iff hr hh).1 hκ
    subst h1
    norm_num at hw
    linarith
  have hb0 : 0 < |b| := by
    rcases eq_or_ne b 0 with h | h
    · rw [h] at hb; nlinarith [pow_pos hr 2]
    · exact abs_pos.2 h
  set s₀ := r / |b| with hs₀
  have hs₀b : (s₀ * b) ^ 2 = r ^ 2 := by
    have hbne : b ≠ 0 := abs_pos.1 hb0
    rw [hs₀, mul_pow, div_pow, sq_abs]; field_simp
  have hs₀1 : s₀ ≤ 1 := by
    rw [hs₀, div_le_one hb0]
    have : r ^ 2 < |b| ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg b]
  have hs₀0 : 0 ≤ s₀ := div_nonneg hr.le hb0.le
  -- at the opening only the mean is below the threshold
  have hstart : ¬ Below ((s₀ * b) • spinDiff n) r 2 := by
    rintro ⟨V, hV, hVb⟩
    refine not_above_of_rank_le (k := 1) (rank_mean (n := n)) 0 ⟨V, hV, fun v hv hv0 => ?_⟩
    have h1 := hVb v hv hv0
    rw [norm_sq_smul_spinDiff, hs₀b] at h1
    have h2 := norm_sq_split hn' v
    have h3 : (1 - spinDiff n) v = v - spinDiff n v := rfl
    rw [h3]
    have : ‖spinDiff n v‖ ^ 2 < ‖v‖ ^ 2 := lt_of_mul_lt_mul_left h1 (pow_pos hr 2).le
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    linarith
  have hend : ¬ Below ((1 * b) • spinDiff n) r 2 :=
    not_below_of_stretch (T := fun s => (s * b) • spinDiff n) (T' := fun _ => b • spinDiff n) (w := fun _ => r)
      (w' := fun _ => 0) hs₀1 (path_continuous b _) continuousOn_const (fun s _ => smul_isSymmetric (s * b))
      (fun _ _ => smul_isSymmetric b) (fun s _ => path_facts b s) (fun s _ => hasDerivWithinAt_const _ _ _)
      (fun s hs v hv0 hres => by
        obtain ⟨e, hpos⟩ := stretch_at_resonance hn' hr.ne' (hs₀0.trans hs.1) hv0 hres
        rw [e, mul_zero, zero_mul]
        exact hpos) hstart
  rw [one_mul] at hend
  have hA : Above (b • spinDiff n) r (n - 2 + 1) := by
    refine above_of_not_below (smul_isSymmetric b) (fun v hv => ?_) (n - 2) ?_
    · by_contra hv0
      obtain ⟨hc, -⟩ := (resonance_iff hn' hr.ne' hv0).1 hv
      linarith
    · rw [finrank_spins, Nat.sub_sub_self hn2]; exact hend
  have hlow := (succ_le_unstable_iff hn hr hh hκ (n - 2 + 1)).2 hA
  have hup := unstable_le hn hr hh hκ
  omega

/-- **The count of the Myers–Perry hole, from the crossing theorem.** For every `n ≥ 1`, radius `r` and equal spins `b` below the
full spin there is the hole in `D = 2n + 2` dimensions, and it has one unstable direction for `b² ≤ r²` and `n` for `b² > r²`:
`RH.HoleDirections.count`, obtained from the engine of the vortex and the gap. -/
theorem count_by_crossing (hn : 0 < n) (hr : 0 < r) (hb : b ^ 2 < (2 * n - 1) * r ^ 2) :
    ∃ μ, horizonFn μ (fun _ : Fin n => b) r = 0 ∧ 0 < kap μ (fun _ : Fin n => b) r ∧
      RH.HoleDirections.unstable μ (fun _ : Fin n => b) r = if b ^ 2 ≤ r ^ 2 then 1 else n := by
  have hh : horizonFn ((r ^ 2 + b ^ 2) ^ n / r) (fun _ : Fin n => b) r = 0 := by
    unfold horizonFn; simp; field_simp; ring
  have hκ := (RH.HoleDirections.warm_iff hr hh).2 hb
  refine ⟨_, hh, hκ, ?_⟩
  split_ifs with h
  · exact slow_by_crossing hn hr hh hκ h
  · exact fast_by_crossing hn hr hh hκ (not_le.1 h)

end count

end RH.HoleStretch
