import Vendor.Whole.Dec24.PlaneJoins.HalfSpacePlane
import Vendor.Whole.Dec25.TorusJoins.TorusLattice
import Vendor.Whole.Dec18.TurokCmHartnollMp.HeckeHoles

/-!
# The CM torus: the Hodge hypothesis on `E × E` from `eisForm_pos`, and the CM element as Frobenius

Tom, 2026-12-27: "should this solve the hodge conjecture", "how would we use it torus,", then "Write CMTorus
HodgeHyp from eisForm_pos, Castelnuovo–Severi, t² ≤ 4N(φ) at ρ and i".

The symmetry torus of the tree's Gowdy space-time is the elliptic curve `E_z = ℂ/(ℤz + ℤ)` (`RH.TorusJoins.quad_torus`).
At the corners `z = ρ = e^{iπ/3}` and `z = i` (`RH.TorusJoins.corner_rho`, `corner_i`) it has complex multiplication: every
period `α = mz + n` is an endomorphism (`period_mul_rho`, `period_mul_i`), of degree `|α|²`. On the surface `E × E` the
rational `(1, 1)` classes are the two fibres and the graphs `Γ_α` of the endomorphisms; with `Γ_α·(pt × E) = 1`,
`Γ_α·(E × pt) = deg α`, `Γ_α·Γ_β = deg(α − β)` they form the lattice `End(E) ⊕ U` with the form `−2 deg` on `End(E)`:
`U ⊕ A₂(−1)` at `ρ`, `U ⊕ ⟨−2⟩²` at `i`. That this is the Néron–Severi lattice of `E × E`, and that it is all of
`H^{1,1} ∩ H²(ℚ)` at a CM point, is cited (`NS(E × E') ≅ ℤ² ⊕ Hom(E, E')`; Lefschetz `(1,1)`, which is also OpenAI's
rational Hodge theorem for CM abelian varieties, result 032 of `intake/raw/openai_bridge/CONTENTS.md`, at `p = 1`). The
lattice itself, its form and its intersection numbers are defined and proved here.

**Used by name.** `RH.PlaneJoins.RealPlane.negR`, `hs`, **`hodge_hs`** (a positive semidefinite form plus a hyperbolic
plane satisfies the tree's Hodge hypothesis) (`Vendor/Whole/Dec24/PlaneJoins/HalfSpacePlane.lean`);
**`RH.WeilCS.castelnuovo_severi_vendored`**, **`RH.WeilCS.weil_bound_vendored`** (`Vendor/Nov02/CastelnuovoSeveri.lean`);
**`RH.EisensteinTorus.eisForm_pos`**, `latQ_rho`, `rho` (`Vendor/Whole/Dec24/EisensteinTorus/`); `RH.EisensteinCount.pt`,
`norm_pt` (`ℤ[ζ₃]`, `Vendor/Whole/Dec22/YangMillsTheta/EisensteinCount.lean`); `RH.TorusJoins.corner_rho`, `torusVec`,
`constP`, `constQ` (`Vendor/Whole/Dec25/TorusJoins/TorusLattice.lean`); `RH.HeckeHoles.kerrDelta`, `kerrDelta_hole`,
`hole_no_horizon_iff`, `hole_extremal_iff`, `hole_two_horizons_iff` (`Vendor/Whole/Dec18/TurokCmHartnollMp/HeckeHoles.lean`).

**New here.**
* `real_nonneg_of_int_nonneg`: a real binary quadratic form that is `≥ 0` on `ℤ²` is `≥ 0` on `ℝ²` (scale by `n`, take
  floors, let `n → ∞`). So **`eis_psd`**: `eisForm_pos` gives `m² + mn + n² ≥ 0` on all of `ℝ²`.
* `endForm`, `deg`, `ns`, `fib₁`, `fib₂`, `graph`: the lattice `NS(E × E) ⊗ ℝ = (End E ⊗ ℝ) ⊕ U`, the tree's `negR` of the
  polarised degree form; `ns_graph_fib₁`, `ns_graph_fib₂`, `ns_graph_self`, **`ns_graph_graph`**: the intersection numbers
  of `E × E`.
* **`hodgeHyp_ns`**, **`hodgeHyp_rho`**, **`hodgeHyp_i`**: the tree's `HodgeHyp` for the ample class `fib₁ + fib₂`;
  **`castelnuovo_severi_rho`**, **`castelnuovo_severi_i`**: the tree's Castelnuovo–Severi on `E_ρ × E_ρ`, `E_i × E_i`.
* **`weil_ns`**: the tree's Weil bound, run on `E × E` with the graph of the identity as `Δ` and the graph of a CM element
  `φ` as `Γ` (genus 1, `q = deg φ`, `N = Γ·Δ = deg(φ − 1)`), is `tr(φ)² ≤ 4 deg φ`. **`trace_sq_le_rho`**:
  `(m + 2n)² ≤ 4(m² + mn + n²)`; **`trace_sq_le_i`**: `(2n)² ≤ 4(m² + n²)`.
* The torus: **`period_mul_rho`**, **`period_mul_i`** (the periods are closed under multiplication: CM by `ℤ[ρ]`, `ℤ[i]`),
  `deg_eq_norm` (the degree is the norm of `ℤ[ζ₃]`), **`latQ_rho_eq_deg`** and **`graph_graph_eq_latQ`** (the intersection
  of two graphs is `√3/2` times the torus's squared distance between the two periods), **`torus_metric_rho`** (the Gowdy
  metric on the period `p` of the `ρ`-vacuum is `e^{−x₀}·(2/√3)·Γ_p·(E × pt)`).
* The holes: `mulRho`, `mulI` (multiplication by a period on the lattice), **`charpoly_hole_rho`**, `charpoly_hole_i`
  (their characteristic polynomials are `4` times the horizon function of the hole `M = t/4`, `a = √q/2`);
  **`not_two_horizons_rho`**, `not_two_horizons_i` (from the Hodge bound: no CM hole is sub-extremal);
  **`overExtremal_iff_rho`**, `overExtremal_iff_i` (over-extremal exactly when the period is not real, `m ≠ 0`);
  `extremal_iff_rho`, `extremal_iff_i` (extremal exactly when it is an integer, `m = 0`).
* The test: **`not_hodgeHyp_indefinite`**, **`not_weil_indefinite`**: for the indefinite form `x₁² − 3x₁x₂ + x₂²` (a real
  quadratic order, no CM) the same lattice fails the Hodge hypothesis and the bound; the element `(1, 1)` is a
  sub-extremal hole.

**Triviality check.** Castelnuovo–Severi on `End(E) ⊕ U` is equivalent to `deg ≥ 0` (as `RH.PlaneJoins.RealPlane.cs` notes
for any `V ⊕ U`), and for `φ = mρ + n` the bound `t² ≤ 4q` is `4q − t² = 3m² ≥ 0`, at `i` `4m² ≥ 0`: the inequalities are
elementary. What is not by construction: the hypothesis the tree carries for Spec ℤ (`HodgeHyp`, the input of
`castelnuovo_severi_vendored` and `weil_bound_vendored`) holds on a geometric model built from the tree's own torus, from the
named lattice positivity `eisForm_pos` (through `real_nonneg_of_int_nonneg`, which is not a restatement); the classes
`Δ`, `Γ_φ` carry the intersection numbers of `E × E`, which are the torus's own metric (`graph_graph_eq_latQ`); and the
Frobenius of the tree's Weil route is replaced by a CM element of the torus, whose matrix is the tree's Hecke hole.
The split between over-extremal and extremal is the discriminant identity `4q − t² = |D| m²`, `D = −3, −4`.

**What is not here.** That `ns` is the Néron–Severi lattice of the complex surface `E × E` (no algebraic surface is built);
Picard number 3 off the CM points (so that `ρ`, `i` are the Hodge locus of the Gowdy family); the Hodge conjecture in
codimension `≥ 2` (on `E^n` it is generated by these divisors, classical; on a simple CM abelian variety of dimension `≥ 4`
it is OpenAI's result 032, whose Lean, `OAI.AlgebraicGeometry.HodgeConjecture.MainSolution`, is not on disk).
-/

set_option autoImplicit false

noncomputable section

namespace RH.CMTorus

-- an import makes `Classical.decEq` and `Classical.propDecidable` global instances; the matrix lemmas need the computable ones
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. Lattice positivity gives real positivity -/

theorem neg_abs_le_mul {c u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : -|c| ≤ c * u := by
  rcases le_or_gt 0 c with hc | hc
  · rw [abs_of_nonneg hc]; nlinarith
  · rw [abs_of_neg hc]; nlinarith

theorem mul_le_abs {c u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : c * u ≤ |c| := by
  rcases le_or_gt 0 c with hc | hc
  · rw [abs_of_nonneg hc]; nlinarith
  · rw [abs_of_neg hc]; nlinarith

/-- The last step of `real_nonneg_of_int_nonneg`: `0 ≤ P²Q − PL + R` with `L ≥ −K`, `R ≤ M`, `K + M < P(−Q)`, `P ≥ 1` is
impossible. -/
theorem scale_contra {P Q K M L R : ℝ} (hP1 : 1 ≤ P) (hM0 : 0 ≤ M) (hab : 0 ≤ P ^ 2 * Q - P * L + R)
    (hL : -K ≤ L) (hR : R ≤ M) (hnQ : K + M < P * (-Q)) : False := by
  have hP0 : 0 ≤ P := by linarith
  have h1 : 0 ≤ P * (L + K) := mul_nonneg hP0 (by linarith)
  have h2 : 0 < P * (P * (-Q) - K - M) := mul_pos (by linarith) (by linarith)
  have h3 : 0 ≤ (P - 1) * M := mul_nonneg (by linarith) hM0
  nlinarith [h1, h2, h3, hab, hR]

/-- **A binary quadratic form that is `≥ 0` on `ℤ²` is `≥ 0` on `ℝ²`.** If `Q(x, y) < 0`, take `n` large and the integer
point `(⌊nx⌋, ⌊ny⌋)`: `Q` there is `n² Q(x, y) + O(n)`, negative. -/
theorem real_nonneg_of_int_nonneg {A B C : ℝ}
    (h : ∀ p : ℤ × ℤ, 0 ≤ A * (p.1 : ℝ) ^ 2 + B * (p.1 : ℝ) * (p.2 : ℝ) + C * (p.2 : ℝ) ^ 2) (x y : ℝ) :
    0 ≤ A * x ^ 2 + B * x * y + C * y ^ 2 := by
  by_contra hneg
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = A * x ^ 2 + B * x * y + C * y ^ 2 := ⟨_, rfl⟩
  have hQ : Q < 0 := by rw [hQdef]; exact not_le.1 hneg
  obtain ⟨K, hKdef⟩ : ∃ K, K = 2 * |A * x| + |B * x| + |B * y| + 2 * |C * y| := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M, M = |A| + |B| + |C| := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  have hM0 : 0 ≤ M := by rw [hMdef]; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((K + M) / (-Q))
  have hnQ : K + M < n * (-Q) := by rwa [div_lt_iff₀ (by linarith)] at hn
  have hnpos : (0 : ℝ) < n := by
    rcases (Nat.cast_nonneg n : (0 : ℝ) ≤ n).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, zero_mul] at hnQ; linarith
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.cast_pos.1 hnpos)
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = ⌊(n : ℝ) * x⌋ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = ⌊(n : ℝ) * y⌋ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (n : ℝ) * x - a := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (n : ℝ) * y - b := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu, ha]; linarith [Int.floor_le ((n : ℝ) * x)]
  have hu1 : u ≤ 1 := by rw [hu, ha]; linarith [Int.lt_floor_add_one ((n : ℝ) * x)]
  have hw0 : 0 ≤ w := by rw [hw, hb]; linarith [Int.floor_le ((n : ℝ) * y)]
  have hw1 : w ≤ 1 := by rw [hw, hb]; linarith [Int.lt_floor_add_one ((n : ℝ) * y)]
  have hab : 0 ≤ A * (a : ℝ) ^ 2 + B * (a : ℝ) * (b : ℝ) + C * (b : ℝ) ^ 2 := h (a, b)
  have hae : (a : ℝ) = n * x - u := by rw [hu]; ring
  have hbe : (b : ℝ) = n * y - w := by rw [hw]; ring
  rw [hae, hbe] at hab
  have hL : -K ≤ 2 * (A * x * u) + B * x * w + B * y * u + 2 * (C * y * w) := by
    have e1 := neg_abs_le_mul (c := A * x) hu0 hu1
    have e2 := neg_abs_le_mul (c := B * x) hw0 hw1
    have e3 := neg_abs_le_mul (c := B * y) hu0 hu1
    have e4 := neg_abs_le_mul (c := C * y) hw0 hw1
    rw [hKdef]; linarith
  have hR : A * u ^ 2 + B * (u * w) + C * w ^ 2 ≤ M := by
    have r1 := mul_le_abs (c := A) (sq_nonneg u) (pow_le_one₀ hu0 hu1)
    have r2 := mul_le_abs (c := B) (mul_nonneg hu0 hw0) (mul_le_one₀ hu1 hw0 hw1)
    have r3 := mul_le_abs (c := C) (sq_nonneg w) (pow_le_one₀ hw0 hw1)
    rw [hMdef]; linarith
  have hexp : A * (n * x - u) ^ 2 + B * (n * x - u) * (n * y - w) + C * (n * y - w) ^ 2 =
      (n : ℝ) ^ 2 * Q - n * (2 * (A * x * u) + B * x * w + B * y * u + 2 * (C * y * w)) +
        (A * u ^ 2 + B * (u * w) + C * w ^ 2) := by
    rw [hQdef]; ring
  rw [hexp] at hab
  exact scale_contra hn1 hM0 hab hL hR hnQ

/-! ## 2. The degree form on `End(E) ⊗ ℝ` -/

/-- The polarised degree form on `End(E) ⊗ ℝ = ℝ²` (coordinates `(m, n)` of the period `mz + n`):
`B(x, y) = 2A x₁y₁ + B(x₁y₂ + x₂y₁) + 2C x₂y₂`. -/
def endForm (A B C : ℝ) : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => 2 * A * x.1 * y.1 + B * (x.1 * y.2 + x.2 * y.1) + 2 * C * x.2 * y.2)
    (fun x x' y => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun r x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun r x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

theorem endForm_apply (A B C : ℝ) (x y : ℝ × ℝ) :
    endForm A B C x y = 2 * A * x.1 * y.1 + B * (x.1 * y.2 + x.2 * y.1) + 2 * C * x.2 * y.2 := rfl

theorem endForm_symm (A B C : ℝ) (x y : ℝ × ℝ) : endForm A B C x y = endForm A B C y x := by
  rw [endForm_apply, endForm_apply]; ring

/-- The degree `A x₁² + B x₁x₂ + C x₂²`: at `z`, with `A = |z|²`, `B = 2 Re z`, `C = 1`, it is `|x₁z + x₂|²`. -/
def deg (A B C : ℝ) (x : ℝ × ℝ) : ℝ := A * x.1 ^ 2 + B * x.1 * x.2 + C * x.2 ^ 2

theorem endForm_self (A B C : ℝ) (x : ℝ × ℝ) : endForm A B C x x = 2 * deg A B C x := by
  rw [endForm_apply]; unfold deg; ring

theorem deg_sub (A B C : ℝ) (x y : ℝ × ℝ) :
    deg A B C (x - y) = deg A B C x + deg A B C y - endForm A B C x y := by
  rw [endForm_apply]; unfold deg; simp only [Prod.fst_sub, Prod.snd_sub]; ring

/-- The identity endomorphism, the period `1 = 0·z + 1`. -/
def idE : ℝ × ℝ := (0, 1)

/-- The trace `φ + φ̄ = B(φ, 1)`. -/
def tr (A B C : ℝ) (x : ℝ × ℝ) : ℝ := endForm A B C x idE

/-! ## 3. `NS(E × E) ⊗ ℝ = (End E ⊗ ℝ) ⊕ U` -/

/-- The space `(End E ⊗ ℝ) × ℝ × ℝ`. -/
abbrev NS := (ℝ × ℝ) × ℝ × ℝ

/-- The intersection form: the tree's `negR` of the degree form, `−2 deg` on `End(E)` plus a hyperbolic plane. -/
def ns (A B C : ℝ) : LinearMap.BilinForm ℝ NS := RH.PlaneJoins.RealPlane.negR (endForm A B C)

theorem ns_apply (A B C : ℝ) (X Y : NS) :
    ns A B C X Y = -(endForm A B C X.1 Y.1 + (X.2.1 * Y.2.2 + X.2.2 * Y.2.1)) := rfl

theorem ns_symm (A B C : ℝ) (X Y : NS) : ns A B C X Y = ns A B C Y X := by
  rw [ns_apply, ns_apply, endForm_symm]; ring

/-- The fibre `pt × E`. -/
def fib₁ : NS := (0, -1, 0)

/-- The fibre `E × pt`. -/
def fib₂ : NS := (0, 0, 1)

/-- The graph `Γ_x` of the endomorphism `x`. -/
def graph (A B C : ℝ) (x : ℝ × ℝ) : NS := (x, -deg A B C x, 1)

theorem ns_fib₁_fib₁ (A B C : ℝ) : ns A B C fib₁ fib₁ = 0 := by
  rw [ns_apply]; simp [fib₁]

theorem ns_fib₂_fib₂ (A B C : ℝ) : ns A B C fib₂ fib₂ = 0 := by
  rw [ns_apply]; simp [fib₂]

theorem ns_fib₁_fib₂ (A B C : ℝ) : ns A B C fib₁ fib₂ = 1 := by
  rw [ns_apply]; simp [fib₁, fib₂]

/-- `Γ_x · (pt × E) = 1`. -/
theorem ns_graph_fib₁ (A B C : ℝ) (x : ℝ × ℝ) : ns A B C (graph A B C x) fib₁ = 1 := by
  rw [ns_apply]; simp [graph, fib₁, endForm_apply]

/-- `Γ_x · (E × pt) = deg x`. -/
theorem ns_graph_fib₂ (A B C : ℝ) (x : ℝ × ℝ) : ns A B C (graph A B C x) fib₂ = deg A B C x := by
  rw [ns_apply]; simp [graph, fib₂, endForm_apply]

/-- `Γ_x · Γ_y = deg(x − y)`. -/
theorem ns_graph_graph (A B C : ℝ) (x y : ℝ × ℝ) :
    ns A B C (graph A B C x) (graph A B C y) = deg A B C (x - y) := by
  rw [ns_apply, deg_sub]; simp only [graph]; ring

/-- `Γ_x² = 0`, the genus-one adjunction `Γ² = deg x · (2 − 2g)`. -/
theorem ns_graph_self (A B C : ℝ) (x : ℝ × ℝ) : ns A B C (graph A B C x) (graph A B C x) = 0 := by
  rw [ns_graph_graph, sub_self]; simp [deg]

/-- The ample class `fib₁ + fib₂` is the base point `hs B 0 1` of the tree's half space. -/
theorem ample_eq (A B C : ℝ) : fib₁ + fib₂ = RH.PlaneJoins.RealPlane.hs (endForm A B C) 0 1 := by
  simp [fib₁, fib₂, RH.PlaneJoins.RealPlane.hs]

/-- **The Hodge hypothesis on `E × E`**: if the degree is `≥ 0`, no class orthogonal to the ample class `fib₁ + fib₂` has
positive square (the tree's `hodge_hs`). -/
theorem hodgeHyp_ns {A B C : ℝ} (hpsd : ∀ x, 0 ≤ deg A B C x) :
    RH.WeilCS.HodgeHyp (ns A B C) (fib₁ + fib₂) := by
  rw [ample_eq A B C]
  exact RH.PlaneJoins.RealPlane.hodge_hs (endForm A B C) (endForm_symm A B C)
    (fun x => by rw [endForm_self]; linarith [hpsd x]) 0 one_ne_zero

/-- **Castelnuovo–Severi on `E × E`** (the tree's `castelnuovo_severi_vendored`). -/
theorem castelnuovo_severi_ns {A B C : ℝ} (hpsd : ∀ x, 0 ≤ deg A B C x) (D : NS) :
    ns A B C D D ≤ 2 * ns A B C D fib₁ * ns A B C D fib₂ :=
  RH.WeilCS.castelnuovo_severi_vendored (ns_symm A B C) (ns_fib₁_fib₁ A B C) (ns_fib₂_fib₂ A B C)
    (ns_fib₁_fib₂ A B C) (hodgeHyp_ns hpsd) D

/-- **The Weil bound on `E × E` with a CM element as Frobenius**: the tree's `weil_bound_vendored` at genus 1, with
`Δ = Γ_1`, `Γ = Γ_x`, `q = deg x`, `N = Γ·Δ = deg(x − 1)`, is `tr(x)² ≤ 4 deg x`. -/
theorem weil_ns {A B C : ℝ} (hpsd : ∀ x, 0 ≤ deg A B C x) (hC : C = 1) (x : ℝ × ℝ) :
    tr A B C x ^ 2 ≤ 4 * deg A B C x := by
  have hd1 : deg A B C idE = 1 := by simp [deg, idE, hC]
  have hb := RH.WeilCS.weil_bound_vendored (ns_symm A B C) (Δ := graph A B C idE) (Γ := graph A B C x)
    (g := 1) (q := deg A B C x) (N := deg A B C (x - idE)) one_pos
    (ns_fib₁_fib₁ A B C) (ns_fib₂_fib₂ A B C) (ns_fib₁_fib₂ A B C)
    (ns_graph_fib₁ A B C idE) (by rw [ns_graph_fib₂, hd1]) (by rw [ns_graph_self]; norm_num)
    (ns_graph_fib₁ A B C x) (ns_graph_fib₂ A B C x) (by rw [ns_graph_self]; ring)
    (ns_graph_graph A B C x idE) (hodgeHyp_ns hpsd)
  rw [deg_sub, hd1] at hb
  unfold tr
  nlinarith [hb]

/-- The same for every form nonnegative on the lattice `ℤ²` with `C = 1`: the bound needs only the lattice positivity. -/
theorem weil_of_int_nonneg {A B C : ℝ}
    (h : ∀ p : ℤ × ℤ, 0 ≤ A * (p.1 : ℝ) ^ 2 + B * (p.1 : ℝ) * (p.2 : ℝ) + C * (p.2 : ℝ) ^ 2) (hC : C = 1)
    (x : ℝ × ℝ) : tr A B C x ^ 2 ≤ 4 * deg A B C x :=
  weil_ns (fun x => real_nonneg_of_int_nonneg h x.1 x.2) hC x

/-! ## 4. The corners `ρ` and `i` -/

/-- `eisForm_pos` as lattice nonnegativity. -/
theorem eis_int_nonneg (p : ℤ × ℤ) :
    0 ≤ 1 * (p.1 : ℝ) ^ 2 + 1 * (p.1 : ℝ) * (p.2 : ℝ) + 1 * (p.2 : ℝ) ^ 2 := by
  by_cases hp : p = 0
  · simp [hp]
  · have := RH.EisensteinTorus.eisForm_pos hp
    push_cast at this
    linarith

/-- **`eisForm_pos` gives the real positivity of the degree at `ρ`.** -/
theorem eis_psd (x : ℝ × ℝ) : 0 ≤ deg 1 1 1 x := real_nonneg_of_int_nonneg eis_int_nonneg x.1 x.2

theorem gauss_int_nonneg (p : ℤ × ℤ) :
    0 ≤ 1 * (p.1 : ℝ) ^ 2 + 0 * (p.1 : ℝ) * (p.2 : ℝ) + 1 * (p.2 : ℝ) ^ 2 := by
  nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]

theorem gauss_psd (x : ℝ × ℝ) : 0 ≤ deg 1 0 1 x := real_nonneg_of_int_nonneg gauss_int_nonneg x.1 x.2

/-- **The Hodge hypothesis on `E_ρ × E_ρ`**, from `eisForm_pos`. -/
theorem hodgeHyp_rho : RH.WeilCS.HodgeHyp (ns 1 1 1) (fib₁ + fib₂) := hodgeHyp_ns eis_psd

/-- **The Hodge hypothesis on `E_i × E_i`.** -/
theorem hodgeHyp_i : RH.WeilCS.HodgeHyp (ns 1 0 1) (fib₁ + fib₂) := hodgeHyp_ns gauss_psd

/-- **Castelnuovo–Severi on `E_ρ × E_ρ`.** -/
theorem castelnuovo_severi_rho (D : NS) : ns 1 1 1 D D ≤ 2 * ns 1 1 1 D fib₁ * ns 1 1 1 D fib₂ :=
  castelnuovo_severi_ns eis_psd D

/-- **Castelnuovo–Severi on `E_i × E_i`.** -/
theorem castelnuovo_severi_i (D : NS) : ns 1 0 1 D D ≤ 2 * ns 1 0 1 D fib₁ * ns 1 0 1 D fib₂ :=
  castelnuovo_severi_ns gauss_psd D

/-- **`t² ≤ 4N(φ)` at `ρ`**: for the period `φ = mρ + n`, trace `m + 2n`, norm `m² + mn + n²`, from the Weil bound on
`E_ρ × E_ρ`. -/
theorem trace_sq_le_rho (m n : ℤ) : ((m : ℝ) + 2 * n) ^ 2 ≤ 4 * ((m : ℝ) ^ 2 + m * n + n ^ 2) := by
  have h := weil_ns eis_psd rfl ((m : ℝ), (n : ℝ))
  simp only [tr, endForm_apply, deg, idE] at h
  nlinarith [h]

/-- **`t² ≤ 4N(φ)` at `i`**: for `φ = mi + n`, trace `2n`, norm `m² + n²`. -/
theorem trace_sq_le_i (m n : ℤ) : (2 * (n : ℝ)) ^ 2 ≤ 4 * ((m : ℝ) ^ 2 + n ^ 2) := by
  have h := weil_ns gauss_psd rfl ((m : ℝ), (n : ℝ))
  simp only [tr, endForm_apply, deg, idE] at h
  nlinarith [h]

/-! ## 5. The torus: the periods are the endomorphisms -/

open RH.EisensteinTorus in
theorem rho_sq : (rho : ℂ) ^ 2 = (rho : ℂ) - 1 := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  show (1 / 2 + (Real.sqrt 3 / 2) * Complex.I : ℂ) ^ 2 = (1 / 2 + (Real.sqrt 3 / 2) * Complex.I) - 1
  linear_combination (Complex.I ^ 2 / 4) * h3 + (3 / 4 : ℂ) * Complex.I_sq

open RH.EisensteinTorus in
/-- **The periods of the `ρ`-torus are closed under multiplication**: `(mρ + n)(aρ + b) = ((m + n)a + mb)ρ + (nb − ma)`.
Every period is an endomorphism: complex multiplication by `ℤ[ρ]`, acting by the matrix `mulRho m n`. -/
theorem period_mul_rho (m n a b : ℤ) :
    ((m : ℂ) * rho + n) * ((a : ℂ) * rho + b) =
      (((m + n) * a + m * b : ℤ) : ℂ) * rho + ((-m * a + n * b : ℤ) : ℂ) := by
  push_cast
  linear_combination ((m : ℂ) * a) * rho_sq

/-- **The periods of the `i`-torus are closed under multiplication**: `(mi + n)(ai + b) = (na + mb)i + (nb − ma)`. -/
theorem period_mul_i (m n a b : ℤ) :
    ((m : ℂ) * Complex.I + n) * ((a : ℂ) * Complex.I + b) =
      ((n * a + m * b : ℤ) : ℂ) * Complex.I + ((-m * a + n * b : ℤ) : ℂ) := by
  push_cast
  linear_combination ((m : ℂ) * a) * Complex.I_sq

/-- **The degree is the norm of `ℤ[ζ₃]`**: the period `mρ + n` is `n + mε`, `ε = 1 + ζ₃ = e^{iπ/3}`. -/
theorem deg_eq_norm (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K] (m n : ℤ) :
    deg 1 1 1 ((m : ℝ), (n : ℝ)) = ((Algebra.norm ℤ (RH.EisensteinCount.pt K n m) : ℤ) : ℝ) := by
  rw [RH.EisensteinCount.norm_pt]; unfold deg; push_cast; ring

/-- **The torus metric is the degree**: `latQ ρ (m, n) = |mρ + n|²/Im ρ = (2/√3) deg(m, n)`. -/
theorem latQ_rho_eq_deg (p : ℤ × ℤ) :
    RH.Paths.Scattering.latQ RH.EisensteinTorus.rho p = 2 / Real.sqrt 3 * deg 1 1 1 ((p.1 : ℝ), (p.2 : ℝ)) := by
  rw [RH.EisensteinTorus.latQ_rho]; unfold deg; push_cast; ring

/-- **The intersection of two graphs is the torus distance**: `Γ_p · Γ_{p'} = (√3/2) latQ ρ (p − p')`, the squared length
of `p − p'` in the torus metric. -/
theorem graph_graph_eq_latQ (p p' : ℤ × ℤ) :
    ns 1 1 1 (graph 1 1 1 ((p.1 : ℝ), (p.2 : ℝ))) (graph 1 1 1 ((p'.1 : ℝ), (p'.2 : ℝ))) =
      Real.sqrt 3 / 2 * RH.Paths.Scattering.latQ RH.EisensteinTorus.rho (p - p') := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  rw [ns_graph_graph, latQ_rho_eq_deg]
  unfold deg
  simp only [Prod.fst_sub, Prod.snd_sub]
  push_cast
  field_simp

open RH.GravityLaw RH.GravityLaw.Gowdy RH.TorusJoins in
/-- **The Gowdy metric of the `ρ`-vacuum on its symmetry torus is an intersection number**: on the period `p`,
`g(p, p) = e^{−x₀} (2/√3) Γ_p·(E × pt)`. -/
theorem torus_metric_rho (x : Coord 4) (p : ℤ × ℤ) :
    quad (gowdy (constP RH.EisensteinTorus.rho) (constQ RH.EisensteinTorus.rho) (fun _ => 0)) x (torusVec p) =
      Real.exp (-x 0) * (2 / Real.sqrt 3 * ns 1 1 1 (graph 1 1 1 ((p.1 : ℝ), (p.2 : ℝ))) fib₂) := by
  rw [corner_rho.2.1 x p, ns_graph_fib₂]
  unfold deg
  push_cast
  ring

/-! ## 6. The CM element is a Hecke hole, never sub-extremal -/

/-- Multiplication by `mρ + n` on the periods, in the basis `(ρ, 1)` (`period_mul_rho`). -/
def mulRho (m n : ℤ) : Matrix (Fin 2) (Fin 2) ℝ := !![(m : ℝ) + n, m; -m, n]

/-- Multiplication by `mi + n` on the periods, in the basis `(i, 1)` (`period_mul_i`). -/
def mulI (m n : ℤ) : Matrix (Fin 2) (Fin 2) ℝ := !![(n : ℝ), m; -m, n]

theorem trace_mulRho (m n : ℤ) : (mulRho m n).trace = m + 2 * n := by
  rw [mulRho, Matrix.trace_fin_two_of]; ring

theorem det_mulRho (m n : ℤ) : (mulRho m n).det = m ^ 2 + m * n + n ^ 2 := by
  rw [mulRho, Matrix.det_fin_two_of]; ring

theorem trace_mulI (m n : ℤ) : (mulI m n).trace = 2 * n := by
  rw [mulI, Matrix.trace_fin_two_of]; ring

theorem det_mulI (m n : ℤ) : (mulI m n).det = m ^ 2 + n ^ 2 := by
  rw [mulI, Matrix.det_fin_two_of]; ring

theorem det_mulRho_nonneg (m n : ℤ) : 0 ≤ (mulRho m n).det := by
  rw [det_mulRho]; have := eis_psd ((m : ℝ), (n : ℝ)); unfold deg at this; simpa using this

theorem det_mulI_nonneg (m n : ℤ) : 0 ≤ (mulI m n).det := by
  rw [det_mulI]; positivity

/-- **The CM element is the hole `M = t/4`, `a = √q/2`**: `det(μ − mulRho) = 4 Δ(μ/2)`. -/
theorem charpoly_hole_rho (m n : ℤ) (μ : ℝ) :
    (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - mulRho m n).det =
      4 * RH.HeckeHoles.kerrDelta ((mulRho m n).trace / 4) (√(mulRho m n).det / 2) (μ / 2) := by
  rw [RH.HeckeHoles.kerrDelta_hole (det_mulRho_nonneg m n), trace_mulRho, det_mulRho, Matrix.det_fin_two]
  simp only [mulRho, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
  norm_num
  ring

theorem charpoly_hole_i (m n : ℤ) (μ : ℝ) :
    (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - mulI m n).det =
      4 * RH.HeckeHoles.kerrDelta ((mulI m n).trace / 4) (√(mulI m n).det / 2) (μ / 2) := by
  rw [RH.HeckeHoles.kerrDelta_hole (det_mulI_nonneg m n), trace_mulI, det_mulI, Matrix.det_fin_two]
  simp only [mulI, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
  norm_num
  ring

/-- **No CM hole at `ρ` is sub-extremal**: the hole of `mρ + n` never has two real horizons (the Hodge bound
`trace_sq_le_rho`). -/
theorem not_two_horizons_rho (m n : ℤ) :
    ¬ ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧
      RH.HeckeHoles.kerrDelta ((mulRho m n).trace / 4) (√(mulRho m n).det / 2) r₁ = 0 ∧
      RH.HeckeHoles.kerrDelta ((mulRho m n).trace / 4) (√(mulRho m n).det / 2) r₂ = 0 := by
  rw [RH.HeckeHoles.hole_two_horizons_iff (det_mulRho_nonneg m n), not_lt, trace_mulRho, det_mulRho]
  exact trace_sq_le_rho m n

theorem not_two_horizons_i (m n : ℤ) :
    ¬ ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧
      RH.HeckeHoles.kerrDelta ((mulI m n).trace / 4) (√(mulI m n).det / 2) r₁ = 0 ∧
      RH.HeckeHoles.kerrDelta ((mulI m n).trace / 4) (√(mulI m n).det / 2) r₂ = 0 := by
  rw [RH.HeckeHoles.hole_two_horizons_iff (det_mulI_nonneg m n), not_lt, trace_mulI, det_mulI]
  exact trace_sq_le_i m n

/-- **Over-extremal exactly off the real line**: the hole of `mρ + n` has no real horizon iff `m ≠ 0`
(`4q − t² = 3m²`). -/
theorem overExtremal_iff_rho (m n : ℤ) :
    (∀ r : ℝ, RH.HeckeHoles.kerrDelta ((mulRho m n).trace / 4) (√(mulRho m n).det / 2) r ≠ 0) ↔ m ≠ 0 := by
  rw [RH.HeckeHoles.hole_no_horizon_iff (det_mulRho_nonneg m n), trace_mulRho, det_mulRho]
  constructor
  · rintro h rfl
    push_cast at h
    nlinarith [h]
  · intro hm
    have : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    nlinarith [this]

/-- **Extremal exactly on the integers**: the hole of `mρ + n` is extremal iff `m = 0`. -/
theorem extremal_iff_rho (m n : ℤ) :
    (∃ r₀ : ℝ, ∀ r, RH.HeckeHoles.kerrDelta ((mulRho m n).trace / 4) (√(mulRho m n).det / 2) r = (r - r₀) ^ 2) ↔
      m = 0 := by
  rw [RH.HeckeHoles.hole_extremal_iff (det_mulRho_nonneg m n), trace_mulRho, det_mulRho]
  constructor
  · intro h
    have h3 : (3 : ℝ) * (m : ℝ) ^ 2 = 0 := by linear_combination -h
    have : (m : ℝ) = 0 := by nlinarith [sq_nonneg (m : ℝ)]
    exact_mod_cast this
  · rintro rfl
    push_cast
    ring

theorem overExtremal_iff_i (m n : ℤ) :
    (∀ r : ℝ, RH.HeckeHoles.kerrDelta ((mulI m n).trace / 4) (√(mulI m n).det / 2) r ≠ 0) ↔ m ≠ 0 := by
  rw [RH.HeckeHoles.hole_no_horizon_iff (det_mulI_nonneg m n), trace_mulI, det_mulI]
  constructor
  · rintro h rfl
    push_cast at h
    nlinarith [h]
  · intro hm
    have : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    nlinarith [this]

theorem extremal_iff_i (m n : ℤ) :
    (∃ r₀ : ℝ, ∀ r, RH.HeckeHoles.kerrDelta ((mulI m n).trace / 4) (√(mulI m n).det / 2) r = (r - r₀) ^ 2) ↔
      m = 0 := by
  rw [RH.HeckeHoles.hole_extremal_iff (det_mulI_nonneg m n), trace_mulI, det_mulI]
  constructor
  · intro h
    have h3 : (4 : ℝ) * (m : ℝ) ^ 2 = 0 := by linear_combination -h
    have : (m : ℝ) = 0 := by nlinarith [sq_nonneg (m : ℝ)]
    exact_mod_cast this
  · rintro rfl
    push_cast
    ring

/-! ## 7. The test: off the CM forms the hypothesis fails -/

/-- **The Hodge hypothesis is not automatic**: for the indefinite form `x₁² − 3x₁x₂ + x₂²` (discriminant `5`, a real
quadratic order, no complex multiplication) the class `((1, 1), 0, 0)` is orthogonal to the ample class and has square
`2 > 0`. -/
theorem not_hodgeHyp_indefinite : ¬ RH.WeilCS.HodgeHyp (ns 1 (-3) 1) (fib₁ + fib₂) := by
  intro h
  have h1 := h ((1, 1), 0, 0) (by rw [ns_apply]; simp [fib₁, fib₂, endForm_apply])
  rw [ns_apply, endForm_apply] at h1
  norm_num at h1

/-- **And the bound fails with it**: at `x = (1, 1)` the trace is `−1` and the degree `−1`, so `t² ≤ 4 deg` is false: the
element is a sub-extremal (hyperbolic) hole. -/
theorem not_weil_indefinite : ¬ tr 1 (-3) 1 (1, 1) ^ 2 ≤ 4 * deg 1 (-3) 1 (1, 1) := by
  simp only [tr, endForm_apply, deg, idE]
  norm_num

/-! ## 8. The seam -/

/-- **The CM torus in one statement.** At `ρ`: the Hodge hypothesis on `E_ρ × E_ρ` from `eisForm_pos`; Castelnuovo–Severi;
every period is an endomorphism; the intersection of two graphs is the torus distance of their periods; the Weil bound with
the CM element as Frobenius, `t² ≤ 4N(φ)`; the CM hole is never sub-extremal, over-extremal exactly off the real line. -/
theorem cm_torus_rho :
    RH.WeilCS.HodgeHyp (ns 1 1 1) (fib₁ + fib₂) ∧
      (∀ D : NS, ns 1 1 1 D D ≤ 2 * ns 1 1 1 D fib₁ * ns 1 1 1 D fib₂) ∧
      (∀ m n a b : ℤ, ((m : ℂ) * RH.EisensteinTorus.rho + n) * ((a : ℂ) * RH.EisensteinTorus.rho + b) =
        (((m + n) * a + m * b : ℤ) : ℂ) * RH.EisensteinTorus.rho + ((-m * a + n * b : ℤ) : ℂ)) ∧
      (∀ p p' : ℤ × ℤ, ns 1 1 1 (graph 1 1 1 ((p.1 : ℝ), (p.2 : ℝ))) (graph 1 1 1 ((p'.1 : ℝ), (p'.2 : ℝ))) =
        Real.sqrt 3 / 2 * RH.Paths.Scattering.latQ RH.EisensteinTorus.rho (p - p')) ∧
      (∀ m n : ℤ, ((m : ℝ) + 2 * n) ^ 2 ≤ 4 * ((m : ℝ) ^ 2 + m * n + n ^ 2)) ∧
      (∀ m n : ℤ, (∀ r : ℝ, RH.HeckeHoles.kerrDelta ((mulRho m n).trace / 4) (√(mulRho m n).det / 2) r ≠ 0) ↔
        m ≠ 0) :=
  ⟨hodgeHyp_rho, castelnuovo_severi_rho, period_mul_rho, graph_graph_eq_latQ, trace_sq_le_rho,
    overExtremal_iff_rho⟩

end RH.CMTorus
