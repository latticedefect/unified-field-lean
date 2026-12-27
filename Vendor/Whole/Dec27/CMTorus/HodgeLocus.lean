import Vendor.Whole.Dec27.CMTorus.CMTorus

/-!
# The Hodge locus of the torus: the rank of `NS(E_z × E_z)` is 3, and 4 exactly at the imaginary quadratic `z`

Tom, 2026-12-27: "Prove the Hodge locus", "Rank 3 to 4 jump exactly at imaginary-quadratic z; no codim ≥ 2 work".

`E_z = ℂ/(ℤz + ℤ)`. An endomorphism is a complex number `α` with `α(ℤz + ℤ) ⊆ ℤz + ℤ` (`endSet`, `mem_endSet_iff`);
the rank of `End(E_z)` is the dimension of its `ℚ`-span (`endRank`). On `E_z × E_z` the rational `(1, 1)` classes are the
two fibres and the graphs of the endomorphisms (`NS(E × E') ≅ ℤ² ⊕ Hom(E, E')`, cited, with Lefschetz `(1, 1)`), so the
rank of `NS(E_z × E_z)` is `nsRank z = 2 + endRank z`. The Hodge-theoretic reading of an endomorphism is proved here:
a real-linear map of `H¹(E_z, ℝ) = ℂ` that respects the complex structure is multiplication by a number (`complexLinear_iff`),
and it preserves the rational lattice exactly when that number is in `endSet z` (`hodge_class_iff`).

**New here.**
* `isCM_of_mem_endSet`, `mem_endSet_of_isCM`, **`exists_nonint_end_iff`**: `E_z` has an endomorphism that is not an
  integer exactly when `z` satisfies `az² + bz + c = 0` with integers, `a ≠ 0`; the endomorphism `az` is one.
* **`disc_neg`**, `isCM_iff_imagQuad`: for `z` off the real line such a relation has `b² − 4ac < 0`: `z` is imaginary
  quadratic.
* **`endRank_of_not_isCM`**, **`endRank_of_isCM`**: `endRank z = 1` off the locus (every endomorphism is an integer,
  `endSet_subset_int`) and `2` on it (the span is `ℚ + ℚz`).
* **`nsRank_eq_four_iff`**, **`nsRank_eq_three_iff`**, `nsRank_three_or_four`, **`hodge_locus`** (for `τ ∈ ℍ`): the rank
  of `NS` is `3`, and jumps to `4` exactly at the imaginary quadratic `τ`.
* On the locus: **`endSet_rho`**, `endSet_I` (at the corners every period is an endomorphism, which is what
  `RH.CMTorus.ns` used); `nsRank_rho`, `nsRank_I`; **`isImagQuad_attractor`**, `nsRank_attractor`: every integral attractor
  `RH.FabricEntropy.attractor A q`, `A² < 4q` (the CM point of an over-extremal Hecke hole and of each Eichler term of
  `RH.CMCorners`), is on the locus.
* Off the locus: **`not_isCM_sqrt`**, `nsRank_sqrt`: `z = i·2^{1/4}` has rank 3 (from `irrational_sqrt_two`).
* The Gowdy family: **`gowdy_hodge_locus`**: the shape `Q + ie^{−P}` of the symmetry torus at a point has `NS` of rank 4
  exactly where it is imaginary quadratic, 3 elsewhere; `corners_on_locus`: the constant vacua at `ρ` and `i`
  (`RH.TorusJoins.corner_rho`, `corner_i`) are on it.

**Used by name.** `RH.CMTorus.rho_sq`; `RH.EisensteinTorus.rho`; `RH.FabricEntropy.attractor`, `attractor_root`,
`attractor_im_pos`; `RH.GravityLaw.Root.gowdyPt`, `RH.TorusJoins.constP`, `constQ`, `gowdyPt_const`; Mathlib's
`LinearIndependent.pair_iff`, `finrank_span_eq_card`, `finrank_span_singleton`, `irrational_sqrt_two`.

**Triviality check.** `nsRank = 2 + endRank` is the cited formula for `NS(E × E)`, put in by definition; the content is
`endRank`, the dimension of the `ℚ`-span of the set of complex numbers that preserve the lattice, which is not defined
through the quadratic relation. That it is `1` or `2` and `2` exactly at the imaginary quadratic points is the classical
fact that `End(ℂ/Λ)` is `ℤ` or an order of an imaginary quadratic field; the proofs are elementary. Both sides are
inhabited: `ρ`, `i` and the attractors on, `i·2^{1/4}` off.

That `endSet τ` is the set of algebraic endomorphisms of the Weierstrass curve of `τ` is proved in `AlgebraicEnd.lean`,
from the FLT body's `PeriodPair` uniformization.

**What is not here.** Algebraic cycles on a surface (no scheme `E × E` is built; the identification of `NS` with
`ℤ² ⊕ End` and of rational `(1, 1)` classes in `H¹ ⊗ H¹` with Hodge endomorphisms is cited); anything in codimension `≥ 2`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CMTorus.HodgeLocus

open Complex

/-! ## 1. Periods and endomorphisms -/

/-- `w` is a period of `E_z = ℂ/(ℤz + ℤ)`. -/
def IsPeriod (z w : ℂ) : Prop := ∃ m n : ℤ, w = m * z + n

theorem isPeriod_one (z : ℂ) : IsPeriod z 1 := ⟨0, 1, by push_cast; ring⟩

theorem isPeriod_self (z : ℂ) : IsPeriod z z := ⟨1, 0, by push_cast; ring⟩

theorem isPeriod_int (z : ℂ) (n : ℤ) : IsPeriod z n := ⟨0, n, by push_cast; ring⟩

/-- The endomorphisms of `E_z`: `α` with `α·1` and `α·z` periods. -/
def endSet (z : ℂ) : Set ℂ := {α | IsPeriod z α ∧ IsPeriod z (α * z)}

/-- **An endomorphism carries the whole period lattice into itself**, and conversely. -/
theorem mem_endSet_iff (z α : ℂ) : α ∈ endSet z ↔ ∀ w, IsPeriod z w → IsPeriod z (α * w) := by
  constructor
  · rintro ⟨⟨r, s, hr⟩, ⟨p, q, hp⟩⟩ w ⟨m, n, rfl⟩
    refine ⟨m * p + n * r, m * q + n * s, ?_⟩
    push_cast
    linear_combination (m : ℂ) * hp + (n : ℂ) * hr
  · intro h
    exact ⟨by simpa using h 1 (isPeriod_one z), h z (isPeriod_self z)⟩

theorem int_mem_endSet (z : ℂ) (n : ℤ) : (n : ℂ) ∈ endSet z :=
  ⟨isPeriod_int z n, n, 0, by push_cast; ring⟩

theorem one_mem_endSet (z : ℂ) : (1 : ℂ) ∈ endSet z := by simpa using int_mem_endSet z 1

/-! ## 2. Complex multiplication -/

/-- `z` satisfies an integer quadratic relation `az² + bz + c = 0`, `a ≠ 0`. -/
def IsCM (z : ℂ) : Prop := ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℂ) * z ^ 2 + b * z + c = 0

/-- `z` is imaginary quadratic: such a relation with `b² − 4ac < 0`. -/
def IsImagQuad (z : ℂ) : Prop :=
  ∃ a b c : ℤ, a ≠ 0 ∧ b ^ 2 - 4 * a * c < 0 ∧ (a : ℂ) * z ^ 2 + b * z + c = 0

/-- **Off the real line an integer quadratic relation has negative discriminant**: `b² − 4ac = −4a²(Im z)²`. -/
theorem disc_neg {z : ℂ} (hz : z.im ≠ 0) {a b c : ℤ} (ha : a ≠ 0) (h : (a : ℂ) * z ^ 2 + b * z + c = 0) :
    b ^ 2 - 4 * a * c < 0 := by
  have hre : (a : ℝ) * (z.re ^ 2 - z.im ^ 2) + b * z.re + c = 0 := by
    have := congrArg Complex.re h
    simp [pow_two] at this
    linear_combination this
  have him : (2 * (a : ℝ) * z.re + b) * z.im = 0 := by
    have := congrArg Complex.im h
    simp [pow_two] at this
    linear_combination this
  have h1 : 2 * (a : ℝ) * z.re + b = 0 := (mul_eq_zero.1 him).resolve_right hz
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have key : (b : ℝ) ^ 2 - 4 * a * c = -(4 * (a : ℝ) ^ 2 * z.im ^ 2) := by
    linear_combination ((b : ℝ) + 2 * a * z.re) * h1 + (-4 * (a : ℝ)) * hre
  have hpos : 0 < (a : ℝ) ^ 2 * z.im ^ 2 :=
    mul_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 ha')))
      (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hz)))
  have : ((b ^ 2 - 4 * a * c : ℤ) : ℝ) < 0 := by push_cast; linarith
  exact_mod_cast this

theorem isCM_iff_imagQuad {z : ℂ} (hz : z.im ≠ 0) : IsCM z ↔ IsImagQuad z := by
  constructor
  · rintro ⟨a, b, c, ha, h⟩
    exact ⟨a, b, c, ha, disc_neg hz ha h, h⟩
  · rintro ⟨a, b, c, ha, -, h⟩
    exact ⟨a, b, c, ha, h⟩

/-- **An endomorphism that is not an integer gives the relation**: if `α = mz + n`, `αz = pz + q`, `α ∉ ℤ`, then
`mz² + (n − p)z − q = 0` with `m ≠ 0`. -/
theorem isCM_of_mem_endSet {z α : ℂ} (h : α ∈ endSet z) (hα : ∀ n : ℤ, α ≠ n) : IsCM z := by
  obtain ⟨⟨m, n, hm⟩, ⟨p, q, hp⟩⟩ := h
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hα n (by rw [hm]; push_cast; ring)
  refine ⟨m, n - p, -q, hm0, ?_⟩
  rw [hm] at hp
  push_cast
  linear_combination hp

/-- **The relation gives the endomorphism `az`**: `(az)·z = −bz − c`. -/
theorem mem_endSet_of_isCM {z : ℂ} {a b c : ℤ} (h : (a : ℂ) * z ^ 2 + b * z + c = 0) : (a : ℂ) * z ∈ endSet z :=
  ⟨⟨a, 0, by push_cast; ring⟩, ⟨-b, -c, by push_cast; linear_combination h⟩⟩

/-- **`E_z` has an endomorphism that is not an integer exactly when `z` has complex multiplication.** -/
theorem exists_nonint_end_iff {z : ℂ} (hz : z.im ≠ 0) : (∃ α ∈ endSet z, ∀ n : ℤ, α ≠ n) ↔ IsCM z := by
  constructor
  · rintro ⟨α, h, hα⟩
    exact isCM_of_mem_endSet h hα
  · rintro ⟨a, b, c, ha, h⟩
    refine ⟨a * z, mem_endSet_of_isCM h, fun n hn => ?_⟩
    have := congrArg Complex.im hn
    simp [ha, hz] at this

/-- **Off the locus every endomorphism is an integer.** -/
theorem endSet_subset_int {z : ℂ} (h : ¬ IsCM z) {α : ℂ} (hα : α ∈ endSet z) : ∃ n : ℤ, α = n := by
  by_contra hne
  exact h (isCM_of_mem_endSet hα (not_exists.1 hne))

/-! ## 3. The rank -/

/-- The rank of `End(E_z)`: the dimension of its `ℚ`-span in `ℂ`. -/
def endRank (z : ℂ) : ℕ := Module.finrank ℚ (Submodule.span ℚ (endSet z))

theorem rat_smul_eq (q : ℚ) (w : ℂ) : q • w = (q : ℂ) * w := Rat.smul_def q w

/-- **Off the locus `End(E_z)` has rank 1**: its span is `ℚ`. -/
theorem endRank_of_not_isCM {z : ℂ} (h : ¬ IsCM z) : endRank z = 1 := by
  have hspan : Submodule.span ℚ (endSet z) = Submodule.span ℚ {(1 : ℂ)} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro α hα
      obtain ⟨n, rfl⟩ := endSet_subset_int h hα
      have e : ((n : ℚ) • (1 : ℂ)) = (n : ℂ) := by rw [rat_smul_eq]; push_cast; ring
      show (n : ℂ) ∈ Submodule.span ℚ {(1 : ℂ)}
      rw [← e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span (one_mem_endSet z)
  unfold endRank
  rw [hspan]
  exact finrank_span_singleton one_ne_zero

/-- `1` and `z` are independent over `ℚ` when `z` is off the real line. -/
theorem linearIndependent_one_z {z : ℂ} (hz : z.im ≠ 0) : LinearIndependent ℚ ![(1 : ℂ), z] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  rw [rat_smul_eq, rat_smul_eq] at hst
  have him := congrArg Complex.im hst
  have hre := congrArg Complex.re hst
  simp [hz] at him
  subst him
  simp at hre
  exact ⟨hre, rfl⟩

/-- **On the locus `End(E_z)` has rank 2**: its span is `ℚ + ℚz`. -/
theorem endRank_of_isCM {z : ℂ} (hz : z.im ≠ 0) (h : IsCM z) : endRank z = 2 := by
  obtain ⟨a, b, c, ha, hrel⟩ := h
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hspan : Submodule.span ℚ (endSet z) = Submodule.span ℚ (Set.range ![(1 : ℂ), z]) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro α ⟨⟨m, n, rfl⟩, -⟩
      have e : (n : ℚ) • (1 : ℂ) + (m : ℚ) • z = (m : ℂ) * z + n := by
        rw [rat_smul_eq, rat_smul_eq]; push_cast; ring
      show (m : ℂ) * z + n ∈ Submodule.span ℚ (Set.range ![(1 : ℂ), z])
      rw [← e]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Submodule.span_le]
      rintro w ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span (one_mem_endSet z)
      · have hz' : z = ((a : ℚ)⁻¹) • ((a : ℂ) * z) := by
          rw [rat_smul_eq]; push_cast; field_simp
        have hmem : ((a : ℚ)⁻¹) • ((a : ℂ) * z) ∈ Submodule.span ℚ (endSet z) :=
          Submodule.smul_mem _ _ (Submodule.subset_span (mem_endSet_of_isCM hrel))
        rw [← hz'] at hmem
        exact hmem
  unfold endRank
  rw [hspan, finrank_span_eq_card (linearIndependent_one_z hz)]
  simp

/-- The rank of `NS(E_z × E_z)`: `2 + rank End(E_z)` (the two fibres and the graphs; `NS(E × E') ≅ ℤ² ⊕ Hom(E, E')`,
cited). -/
def nsRank (z : ℂ) : ℕ := 2 + endRank z

/-- **The rank of `NS` is 4 exactly at the imaginary quadratic `z`.** -/
theorem nsRank_eq_four_iff {z : ℂ} (hz : z.im ≠ 0) : nsRank z = 4 ↔ IsImagQuad z := by
  rw [← isCM_iff_imagQuad hz]
  by_cases h : IsCM z
  · simp [nsRank, endRank_of_isCM hz h, h]
  · simp [nsRank, endRank_of_not_isCM h, h]

/-- **And 3 everywhere else.** -/
theorem nsRank_eq_three_iff {z : ℂ} (hz : z.im ≠ 0) : nsRank z = 3 ↔ ¬ IsImagQuad z := by
  rw [← isCM_iff_imagQuad hz]
  by_cases h : IsCM z
  · simp [nsRank, endRank_of_isCM hz h, h]
  · simp [nsRank, endRank_of_not_isCM h, h]

theorem nsRank_three_or_four {z : ℂ} (hz : z.im ≠ 0) : nsRank z = 3 ∨ nsRank z = 4 := by
  by_cases h : IsCM z
  · right; simp [nsRank, endRank_of_isCM hz h]
  · left; simp [nsRank, endRank_of_not_isCM h]

/-- **The Hodge locus on the upper half plane**: for `τ ∈ ℍ`, `NS(E_τ × E_τ)` has rank 3, and 4 exactly when `τ` is
imaginary quadratic. -/
theorem hodge_locus (τ : UpperHalfPlane) :
    (nsRank τ = 4 ↔ IsImagQuad τ) ∧ (nsRank τ = 3 ↔ ¬ IsImagQuad τ) :=
  ⟨nsRank_eq_four_iff (UpperHalfPlane.im_pos τ).ne', nsRank_eq_three_iff (UpperHalfPlane.im_pos τ).ne'⟩

/-! ## 4. The Hodge-theoretic reading -/

/-- **A real-linear map of `H¹(E, ℝ) = ℂ` that respects the complex structure is multiplication by a number.** -/
theorem complexLinear_iff (T : ℂ →ₗ[ℝ] ℂ) : (∀ w, T (I * w) = I * T w) ↔ ∀ w, T w = w * T 1 := by
  constructor
  · intro h w
    have hI : T I = I * T 1 := by simpa using h 1
    calc T w = T ((w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • I) := by
          congr 1; apply Complex.ext <;> simp
      _ = (w.re : ℝ) • T 1 + (w.im : ℝ) • T I := by rw [map_add, map_smul, map_smul]
      _ = w * T 1 := by
          rw [hI, Complex.real_smul, Complex.real_smul]
          conv_rhs => rw [← Complex.re_add_im w]
          ring
  · intro h w
    rw [h (I * w), h w]
    ring

/-- **A Hodge endomorphism of the lattice is an endomorphism of the curve**: a real-linear `T` that respects the complex
structure and carries the periods into the periods is multiplication by an element of `endSet z`, and conversely. -/
theorem hodge_class_iff (z : ℂ) (T : ℂ →ₗ[ℝ] ℂ) :
    ((∀ w, T (I * w) = I * T w) ∧ ∀ w, IsPeriod z w → IsPeriod z (T w)) ↔
      (T 1 ∈ endSet z ∧ ∀ w, T w = w * T 1) := by
  constructor
  · rintro ⟨hc, hl⟩
    have hm := (complexLinear_iff T).1 hc
    refine ⟨(mem_endSet_iff z (T 1)).2 fun w hw => ?_, hm⟩
    rw [mul_comm, ← hm]
    exact hl w hw
  · rintro ⟨he, hm⟩
    refine ⟨(complexLinear_iff T).2 hm, fun w hw => ?_⟩
    rw [hm, mul_comm]
    exact (mem_endSet_iff z (T 1)).1 he w hw

/-! ## 5. On the locus: the corners and the attractors -/

open RH.EisensteinTorus in
theorem isImagQuad_rho : IsImagQuad (rho : ℂ) :=
  ⟨1, -1, 1, one_ne_zero, by norm_num, by push_cast; linear_combination RH.CMTorus.rho_sq⟩

theorem isImagQuad_I : IsImagQuad I :=
  ⟨1, 0, 1, one_ne_zero, by norm_num, by push_cast; linear_combination Complex.I_sq⟩

open RH.EisensteinTorus in
theorem nsRank_rho : nsRank (rho : ℂ) = 4 :=
  (nsRank_eq_four_iff (UpperHalfPlane.im_pos rho).ne').2 isImagQuad_rho

theorem nsRank_I : nsRank I = 4 :=
  (nsRank_eq_four_iff (by simp)).2 isImagQuad_I

open RH.EisensteinTorus in
/-- **At `ρ` every period is an endomorphism**: `(mρ + n)ρ = (m + n)ρ − m`. This is the lattice of graphs of
`RH.CMTorus.ns`. -/
theorem endSet_rho : endSet (rho : ℂ) = {w | IsPeriod (rho : ℂ) w} := by
  ext w
  constructor
  · exact fun h => h.1
  · rintro ⟨m, n, rfl⟩
    exact ⟨⟨m, n, rfl⟩, m + n, -m, by push_cast; linear_combination (m : ℂ) * RH.CMTorus.rho_sq⟩

/-- **At `i` every period is an endomorphism**: `(mi + n)i = ni − m`. -/
theorem endSet_I : endSet I = {w | IsPeriod I w} := by
  ext w
  constructor
  · exact fun h => h.1
  · rintro ⟨m, n, rfl⟩
    exact ⟨⟨m, n, rfl⟩, n, -m, by push_cast; linear_combination (m : ℂ) * Complex.I_sq⟩

/-- **Every integral attractor is on the locus**: `RH.FabricEntropy.attractor A q`, the root in `ℍ` of `z² − Az + q`,
`A² < 4q` (the CM point of an over-extremal Hecke hole, and of each Eichler term), is imaginary quadratic. -/
theorem isImagQuad_attractor {A q : ℤ} (h : A ^ 2 < 4 * q) : IsImagQuad (RH.FabricEntropy.attractor A q) := by
  have hr := RH.FabricEntropy.attractor_root (A := (A : ℝ)) (q := (q : ℝ)) (by exact_mod_cast h.le)
  refine ⟨1, -A, q, one_ne_zero, by rw [neg_sq]; linarith, ?_⟩
  push_cast at hr ⊢
  linear_combination hr

theorem nsRank_attractor {A q : ℤ} (h : A ^ 2 < 4 * q) : nsRank (RH.FabricEntropy.attractor A q) = 4 :=
  (nsRank_eq_four_iff (RH.FabricEntropy.attractor_im_pos (by exact_mod_cast h)).ne').2 (isImagQuad_attractor h)

/-! ## 6. Off the locus -/

/-- **`i·2^{1/4}` has no complex multiplication**: a relation would make `√2` rational. -/
theorem not_isCM_sqrt : ¬ IsCM (I * ((Real.sqrt (Real.sqrt 2) : ℝ) : ℂ)) := by
  rintro ⟨a, b, c, ha, h⟩
  have hre := congrArg Complex.re h
  simp [pow_two] at hre
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  apply irrational_sqrt_two
  refine ⟨(c : ℚ) / a, ?_⟩
  push_cast
  rw [div_eq_iff ha']
  linear_combination hre

theorem nsRank_sqrt : nsRank (I * ((Real.sqrt (Real.sqrt 2) : ℝ) : ℂ)) = 3 := by
  have hz : (I * ((Real.sqrt (Real.sqrt 2) : ℝ) : ℂ)).im ≠ 0 := by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    have : 0 < Real.sqrt (Real.sqrt 2) := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num))
    nlinarith
  exact (nsRank_eq_three_iff hz).2 fun hq => not_isCM_sqrt ((isCM_iff_imagQuad hz).2 hq)

/-! ## 7. The Gowdy family -/

open RH.GravityLaw RH.GravityLaw.Root in
/-- **The Hodge locus of the Gowdy family**: at every point the symmetry torus has shape `Q + ie^{−P}`, and
`NS(E × E)` of that torus has rank 4 exactly where the shape is imaginary quadratic, 3 elsewhere. -/
theorem gowdy_hodge_locus (P Q : Coord 2 → ℝ) (r : Coord 2) :
    (nsRank (gowdyPt P Q r) = 4 ↔ IsImagQuad (gowdyPt P Q r)) ∧
      (nsRank (gowdyPt P Q r) = 3 ↔ ¬ IsImagQuad (gowdyPt P Q r)) :=
  hodge_locus (gowdyPt P Q r)

open RH.GravityLaw RH.GravityLaw.Root RH.TorusJoins in
/-- **The constant vacua at the corners are on the locus.** -/
theorem corners_on_locus (r : Coord 2) :
    nsRank (gowdyPt (constP RH.EisensteinTorus.rho) (constQ RH.EisensteinTorus.rho) r) = 4 ∧
      nsRank (gowdyPt (constP UpperHalfPlane.I) (constQ UpperHalfPlane.I) r) = 4 := by
  rw [gowdyPt_const, gowdyPt_const, UpperHalfPlane.coe_I]
  exact ⟨nsRank_rho, nsRank_I⟩

end RH.CMTorus.HodgeLocus
