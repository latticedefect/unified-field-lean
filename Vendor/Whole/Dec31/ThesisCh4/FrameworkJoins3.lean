import Mathlib
import Vendor.Nov15.NewtonBridge
import Vendor.Whole.Dec31.ThesisCh4.FrameworkJoins2
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Tom's thesis Lean for chapter 4, last set, joined to the tree

From `intake/raw/thesis_lean_framework/Framework` (there `by sage`, `native_decide`), under his names:

* **`Substrate/InvolutionInteraction`** (§4.5.7), verbatim: the symmetrisation of an action under an involution, its
  invariance, idempotence, zero set, and the vanishing of the derivative along odd directions and the fixedness of the
  gradient at a fixed point (his proofs, Mathlib only).
* **`Brandt/WalkCountsToDeterminant`** (item 8): his Faddeev–LeVerrier list on the walk counts of `B₂(167)` ends in
  `det B₂(167) = −27`, by the tree's `RH.WalkCounts.elemList_getLast_vendored` (the bridge his file left open) and the
  tree's determinant (`det167_from_walkCounts`); `elem167` is his coefficient list (`elem167`).
* **`Substrate/KerrOrbitStructure`** (§4.1.5): `H(p) = ⌊p/12⌋ + ε` at 167, 197, 263, 349 is the dimension of the tree's good
  certificate (`class_number_cert`); the self-loop trace `1 + 2 + 1 = 4` is the diagonal of `B₂(167)` (`self_loops`);
  `|det B₂(167)| = 27 = 3³`.
* **`Substrate/JitterbugTwist`** (§4.3): the cuboctahedron's `(NN, non-NN) = (4, 7)` at every vertex of the FCC shell
  (`cubocta_neighbours`).
* **`Substrate/TightFrameLorentz`**: the FCC shell is a tight frame, `Σ v vᵀ = 8 I` (`fcc_tight_frame`).
* **`Substrate/PlaquetteCount`, `TetrahedralCompression`**: his integer identities.
-/

namespace RH.Thesis.Framework.Substrate.InvolutionInteraction

/-- Average a real action over a supplied transformation. -/
noncomputable def symmetrize {E : Type*} (K : E → E) (S : E → ℝ) (x : E) : ℝ :=
  (S x + S (K x)) / 2

/-- The constructed action has the required symmetry. -/
theorem symmetrize_invariant {E : Type*} (K : E → E)
    (hK : Function.Involutive K) (S : E → ℝ) (x : E) :
    symmetrize K S (K x) = symmetrize K S x := by
  simp only [symmetrize, hK x]
  ring

/-- Averaging is a projection on the space of actions. -/
theorem symmetrize_idempotent {E : Type*} (K : E → E)
    (hK : Function.Involutive K) (S : E → ℝ) :
    symmetrize K (symmetrize K S) = symmetrize K S := by
  funext x
  simp only [symmetrize, hK x]
  ring

/-- An already invariant action is unchanged. -/
theorem symmetrize_eq_of_invariant {E : Type*} (K : E → E) (S : E → ℝ)
    (hS : ∀ x, S (K x) = S x) : symmetrize K S = S := by
  funext x
  simp only [symmetrize, hS x]
  ring

/-- Averaging preserves nonnegativity. -/
theorem symmetrize_nonneg {E : Type*} (K : E → E) (S : E → ℝ)
    (hS : ∀ x, 0 ≤ S x) (x : E) : 0 ≤ symmetrize K S x := by
  exact div_nonneg (add_nonneg (hS x) (hS (K x))) (by norm_num)

/-- For a nonnegative action, a zero of its average is a zero of both terms. -/
theorem symmetrize_zero_iff {E : Type*} (K : E → E) (S : E → ℝ)
    (hS : ∀ x, 0 ≤ S x) (x : E) :
    symmetrize K S x = 0 ↔ S x = 0 ∧ S (K x) = 0 := by
  unfold symmetrize
  constructor
  · intro h
    constructor <;> nlinarith [hS x, hS (K x)]
  · rintro ⟨h, h'⟩
    rw [h, h']
    norm_num

/-- If the original zero set is invariant, averaging preserves it exactly. -/
theorem symmetrize_same_zero_set {E : Type*} (K : E → E) (S : E → ℝ)
    (hS : ∀ x, 0 ≤ S x) (hZ : ∀ x, S x = 0 → S (K x) = 0) (x : E) :
    symmetrize K S x = 0 ↔ S x = 0 := by
  rw [symmetrize_zero_iff K S hS x]
  exact ⟨And.left, fun h => ⟨h, hZ x h⟩⟩

section Linear

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The same action value along opposite directions follows from symmetry. -/
theorem curve_even (K : E →ₗ[ℝ] E) (S : E → ℝ)
    (hS : ∀ y, S (K y) = S y) (x v : E)
    (hx : K x = x) (hv : K v = -v) (t : ℝ) :
    S (x + (-t) • v) = S (x + t • v) := by
  have h := hS (x + t • v)
  simpa only [map_add, map_smul, hx, hv, smul_neg, neg_smul] using h

/-- A differentiable even real curve has zero derivative at the origin. -/
theorem even_hasDerivAt_eq_zero (f : ℝ → ℝ) (hf : ∀ t, f (-t) = f t)
    (d : ℝ) (hd : HasDerivAt f d 0) : d = 0 := by
  have hn : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id 0).neg
  have hd' : HasDerivAt f d (- (0 : ℝ)) := by simpa using hd
  have hc : HasDerivAt (fun t : ℝ => f (-t)) (-d) 0 := by
    have := hd'.comp 0 hn; simpa [Function.comp_def] using this
  have heq : (fun t : ℝ => f (-t)) = f := funext hf
  rw [heq] at hc
  have hu := hd.unique hc
  linarith

/-- At an invariant state, the action derivative in every odd direction is zero.
This is a nonlinear result: no quadratic-action assumption is made. -/
theorem odd_direction_derivative_zero (K : E →ₗ[ℝ] E) (S : E → ℝ)
    (hS : ∀ y, S (K y) = S y) (x v : E)
    (hx : K x = x) (hv : K v = -v) (d : ℝ)
    (hd : HasDerivAt (fun t : ℝ => S (x + t • v)) d 0) : d = 0 := by
  exact even_hasDerivAt_eq_zero _ (curve_even K S hS x v hx hv) d hd

/-- The averaged action satisfies the nonlinear derivative theorem. -/
theorem symmetrize_odd_derivative_zero (K : E →ₗ[ℝ] E)
    (hK : Function.Involutive K) (S : E → ℝ) (x v : E)
    (hx : K x = x) (hv : K v = -v) (d : ℝ)
    (hd : HasDerivAt (fun t : ℝ => symmetrize K S (x + t • v)) d 0) : d = 0 := by
  exact odd_direction_derivative_zero K (symmetrize K S)
    (symmetrize_invariant K hK S) x v hx hv d hd

end Linear

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For an orthogonal involution, an invariant differentiable action's gradient
at a fixed state is fixed. `hg` is the directional characterization of a gradient.
This proves tangency of the gradient force, not existence/uniqueness of a flow. -/
theorem gradient_fixed (K : E ≃ₗᵢ[ℝ] E) (hK : Function.Involutive K)
    (S : E → ℝ) (hS : ∀ y, S (K y) = S y) (x g : E) (hx : K x = x)
    (hg : ∀ v, HasDerivAt (fun t : ℝ => S (x + t • v)) (inner ℝ g v) 0) :
    K g = g := by
  let w := g - K g
  have hw : K w = -w := by
    dsimp [w]
    rw [map_sub, hK g]
    abel
  have hgw : inner ℝ g w = 0 :=
    odd_direction_derivative_zero K.toLinearEquiv.toLinearMap S hS x w hx hw
      (inner ℝ g w) (hg w)
  have hKgw : inner ℝ (K g) w = 0 := by
    have h := K.inner_map_map g w
    rw [hw, inner_neg_right, hgw] at h
    linarith
  have hww : inner ℝ w w = 0 := by
    change inner ℝ (g - K g) w = 0
    rw [inner_sub_left, hgw, hKgw, sub_self]
  have hz : w = 0 := (inner_self_eq_zero.mp hww)
  exact (sub_eq_zero.mp hz).symm

/-- The symmetrized action has no odd component of its gradient at a fixed state. -/
theorem symmetrize_gradient_fixed (K : E ≃ₗᵢ[ℝ] E) (hK : Function.Involutive K)
    (S : E → ℝ) (x g : E) (hx : K x = x)
    (hg : ∀ v, HasDerivAt (fun t : ℝ => symmetrize K S (x + t • v))
      (inner ℝ g v) 0) : K g = g := by
  exact gradient_fixed K hK (symmetrize K S) (symmetrize_invariant K hK S) x g hx hg

end Gradient

/-- A reindexing that fixes a uniquely distinguished coordinate of one mode
cannot reverse a second mode that is nonzero at that coordinate. Applied to the
two golden Brandt modes, this distinguishes spectral parity from a mere vertex
permutation. The finite eigenvector data are checked separately in Sage. -/
theorem no_reindexing_of_opposite_parities {ι : Type*} (p m : ι → ℝ) (i : ι)
    (hp : ∀ j, p j = p i → j = i) (hm : m i ≠ 0) :
    ¬ ∃ π : ι → ι, (∀ j, p (π j) = p j) ∧ (∀ j, m (π j) = -m j) := by
  rintro ⟨π, hπp, hπm⟩
  have hi : π i = i := hp (π i) (hπp i)
  have heq : m i = -m i := by simpa only [hi] using hπm i
  apply hm
  linarith

end RH.Thesis.Framework.Substrate.InvolutionInteraction

namespace RH.Thesis.Framework.Brandt

open Matrix

/-- His walk counts `Tr B₂(167)^k`, `k = 1 … 15`, over `ℚ`. -/
def walkCounts167 : List ℚ := RH.WalkCounts.traces (B167.map (Int.cast : ℤ → ℚ))

/-- **The determinant from the walk counts**: the last entry of the Faddeev–LeVerrier list is `det B₂(167) = −27`. -/
theorem det167_from_walkCounts : (RH.WalkCounts.elemList walkCounts167).getLast! = -27 := by
  rw [walkCounts167, RH.WalkCounts.elemList_getLast_vendored]
  have h : B167 = RH.Connect.BrandtCharpoly.brandt167 := by decide +kernel
  rw [show B167.map (Int.cast : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix B167 from rfl, ← RingHom.map_det, h,
    RH.ThesisCh4.det_B]
  norm_num

/-- His coefficient list (the elementary symmetric functions of the fifteen eigenvalues). -/
theorem elem167 : RH.WalkCounts.elemList walkCounts167 =
    [1, 4, -17, -78, 99, 578, -212, -2066, 10, 3778, 550, -3351, -710, 1113, 324, -27] := by decide +kernel

/-- `|det B₂(167)| = 27 = 3³`. -/
theorem det_brandt_abs_is_color_cubed : |(B167.map (Int.cast : ℤ → ℚ)).det| = 3 ^ 3 := by
  rw [← RH.WalkCounts.elemList_getLast_vendored, ← walkCounts167, det167_from_walkCounts]; norm_num

/-- **The self-loop trace** `1 + 2 + 1 = 4`: the nonzero diagonal of `B₂(167)` is `1, 2, 1`, at three cells. -/
theorem self_loops :
    (Finset.univ.filter fun i : Fin 15 => B167 i i ≠ 0).card = 3 ∧
    (Finset.univ.filter fun i : Fin 15 => B167 i i = 2).card = 1 ∧ B167.trace = 1 + 2 + 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end RH.Thesis.Framework.Brandt

namespace RH.Thesis.Framework.Substrate

open Matrix

/-! ## §4.1.5 Kerr orbits -/

abbrev kerr_q : ℕ := 2
theorem photon_sphere_radius_to_three_halves : (8 : ℕ) ^ 2 = 4 ^ 3 := by decide
theorem isco_radius_to_three_halves : (27 : ℕ) ^ 2 = 9 ^ 3 := by decide
theorem period_at_photon_sphere : (8 : ℕ) + 1 = 3 ^ 2 := by decide
theorem period_at_isco : (27 : ℕ) + 1 = 28 := by decide
theorem isco_period_as_sigma1_b : (28 : ℕ) = 4 * 7 := by decide
theorem isco_period_as_orbitb_g2 : (28 : ℕ) = 2 * 14 := by decide
theorem horizon_ergosphere_geom_mean_sq : (1 : ℕ) * 2 = kerr_q := by decide
theorem class_number_167 : 167 / 12 + 2 = 15 := by decide
theorem class_number_197 : 197 / 12 + 1 = 17 := by decide
theorem class_number_263 : 263 / 12 + 2 = 23 := by decide
theorem class_number_349 : 349 / 12 + 0 = 29 := by decide
theorem constituent_tower_increasing : 15 < 17 ∧ 17 < 23 ∧ 23 < 29 := by decide
theorem prograde_retrograde_isco_gap : (9 : ℕ) - 1 = 8 := by decide
theorem retrograde_isco_profile_coefficient : (1 : ℕ) + 8 = 3 ^ 2 := by decide

/-- **Eichler's count is the tree's**: `⌊p/12⌋ + ε` is the dimension of a good certificate at each of the four levels. -/
theorem class_number_cert :
    (∃ c : RH.FillM8.BrandtCert (167 / 12 + 2), c.Good 167) ∧ (∃ c : RH.FillM8.BrandtCert (197 / 12 + 1), c.Good 197) ∧
    (∃ c : RH.FillM8.BrandtCert (263 / 12 + 2), c.Good 263) ∧ (∃ c : RH.FillM8.BrandtCert (349 / 12 + 0), c.Good 349) :=
  ⟨⟨RH.FillM8.c167, RH.FillM8.good167⟩, ⟨RH.FillM8.c197, RH.FillM8.good197_vendored⟩,
    ⟨RH.FillM8.c263, RH.FillM8.good263⟩, ⟨RH.ThesisCh4.c349, RH.ThesisCh4.c349_good⟩⟩

/-! ## §4.3 Jitterbug -/

theorem cuboctahedron_decomposition : (4 : ℕ) + 7 = 11 := by decide
theorem icosahedron_decomposition : (5 : ℕ) + 6 = 11 := by decide
theorem endpoints_equal : (4 : ℕ) + 7 = 5 + 6 := by decide
theorem plus_minus_exchange : (4 : ℕ) + 1 = 5 ∧ (7 : ℕ) - 1 = 6 := by decide
theorem twist_cos_sq_six_sevenths : (6 : ℕ) + 1 = 7 := by decide
theorem twist_cos_sq_five_eighths : (5 : ℕ) + 3 = 8 := by decide

/-- **The cuboctahedron's `(NN, non-NN) = (σ₁, b) = (4, 7)`**: every vertex of the FCC shell has 4 others at distance `√2`
and 7 farther. -/
theorem cubocta_neighbours : ∀ v ∈ fccShell,
    (fccShell.filter fun w => (v - w) ⬝ᵥ (v - w) = 2).card = 4 ∧
    (fccShell.filter fun w => w ≠ v ∧ (v - w) ⬝ᵥ (v - w) ≠ 2).card = 7 := by decide +kernel

/-! ## Tight frame -/

theorem frame_weight : (3 : ℚ) / 12 = 1 / 4 := by norm_num
theorem lorentz_cancellation : (3 : ℚ) * 4 / 12 = 1 := by norm_num
theorem d_times_sigma1_eq_ZA : 3 * 4 = (12 : ℕ) := by norm_num
theorem three_independent_sources : 3 * 4 = 12 ∧ 3 + 4 + 5 = 12 ∧ 12 - 5 = 7 := by omega
theorem ramanujan_squared_lt_eisenstein_squared : (8 : ℕ) < 9 := by norm_num
theorem mass_gap_integer_form : 9 - 8 = (1 : ℕ) := by norm_num
theorem metric_coefficient (v : ℚ) : (3 : ℚ) / 12 * 4 * v ^ 2 = v ^ 2 := by ring
theorem spacetime_interval (v : ℚ) : (3 : ℚ) ^ 2 - (3 / 12 * 4 * v ^ 2) = 9 - v ^ 2 := by ring

/-- **The FCC shell is a tight frame**: `Σ_v v vᵀ = 8 I` over its 12 vectors, so `(3/12)·Σ (v·x)² = 2|x|²`: the
frame weight `3/12` of his file. -/
theorem fcc_tight_frame : ∀ i j : Fin 3, ∑ v ∈ fccShell, v i * v j = if i = j then 8 else 0 := by decide +kernel

/-! ## Plaquettes and the compression ladder -/

abbrev plaquette_Z_A : ℕ := 12
abbrev sevenFactorial : ℕ := 5040
abbrev plaquetteCount : ℕ := 60480
theorem seven_factorial : (7 : ℕ).factorial = sevenFactorial := by decide
theorem plaquette_count_factorization : plaquetteCount = plaquette_Z_A * sevenFactorial := by decide
theorem plaquette_count_via_factorial : plaquetteCount = plaquette_Z_A * (7 : ℕ).factorial := by decide
theorem plaquette_count_div_Z_A : plaquetteCount % plaquette_Z_A = 0 := by decide
theorem plaquette_per_kissing_direction : plaquetteCount / plaquette_Z_A = sevenFactorial := by decide
/-- `60480 = 240 · 56 · 27 / 6` (§4.2: 56 neighbours per root, 27 common neighbours per adjacent pair). -/
theorem plaquette_from_roots : plaquetteCount = 240 * 56 * 27 / 6 := by decide
theorem compression_full : (5 : ℕ) * 4 = 20 := by decide
theorem dim_decomposition : (3 : ℕ) * 2 + 1 * 2 = 8 := by decide
theorem pion_backbone_triple : (3 : ℕ) * 7 * 13 = 273 := by decide
theorem proton_backbone_prod : (34 : ℕ) * 54 = 1836 := by decide
theorem neutron_backbone : (1836 : ℕ) + 3 = 1839 := by decide

end RH.Thesis.Framework.Substrate
