import Vendor.Whole.Dec30.ShannonGravity.LatticeStiffness
import Vendor.Whole.Dec24.GravityLaw.UnfoldedLattice
import Vendor.Whole.Dec24.GravityLaw.HoleTable
import Vendor.Whole.Dec24.GravityLaw.WallCrossing

/-!
# The stiffness of the lattice is what a flux through the ring costs

Tom, 2026-12-30: "just keep it simple lattice stiffness", "should be related to the fluex", "can you take this seriously".

A ring of `N` points of space is joined by springs, and each link carries a relabelling of the torus (`UnfoldedLattice.couplingLink`). The product of the links around the ring is the **flux**: go once around
and you come back to your own shape moved by it. The tree has that a ring without flux can be laid flat and costs nothing (`exists_unfold`). Here is the cost with flux.

* **`flux_cost`**: a ring of `N` springs with the flux `g`, held at the shape `p`, costs exactly `d(p, g p)²/N`. This is Hooke's law for the ring, at every size of the flux. The lattice is as
  stiff as the flux moves its shape.
* **`twist_cost`**, `twist_cost_le`: a twist of `m` whole turns costs `(2 arsinh(m/2y))²/N ≤ m²/(N y²)` at the height `y`. The ring lets go of it by climbing: `twist_unwinds`.
* **`flip_cost`**: the flip `z ↦ −1/z` exchanges the two horizons of a hole. As a flux, held at the outer horizon, it costs `(log(A₊/A₋))²/N`. `flip_cost_golden`: at the golden hole of rung `n` this is
  `(2n log φ)²/N`.
* **`golden_loop_cost`**: the loop `(2, 1; 1, 1)` wound `k` times costs `(4k log φ)²/N` at the least over **every** shape of the ring. It cannot be let go of, and the cost is `k²` times the cost of one.
  `golden_loop_is_rung`: it is the cost of the flip at the golden hole of rung `2k`.
* **`half_loop_cost`**, **`every_rung`**: the half loop `(1, 1; 1, 0)` exchanges the two cycles of the torus and then twists once. Wound `r` times it costs `(2r log φ)²/N` at the least over every shape of the
  ring, and that is `(log(A₊/A₋))²/N` for the golden hole of rung `r`, **for every `r ≥ 1`**. `half_sq`: twice the half loop is the golden loop. `chi_half`: each turn of it changes the sign of a state, as
  a wall of the table does. `rung_107`: at the rung 107 the cost is `(214 log φ)²/N`.
* **`half_is_unit`**: the half loop is the unit. Among all fluxes the least positive floor is `(2 log φ)²/N`, the half loop's. `floor_or_unit`: a flux either has no floor above `0`, or it moves every
  shape by at least `2 log φ`. `cosh_keep`, `cosh_turn`: the reason, a flux with the whole trace `t` moves every shape by `d` with `cosh d ≥ 1 + (t² − 4)/2`, or `≥ 1 + t²/2` if it turns the table over.

**What it teaches.** The golden ladder is one flux, wound: rung `r` is `r` turns of the half loop. It is golden because the trace of a flux is a whole number: the least one that is not `0` is `1`, and
`x − 1/x = 1` is the equation of `φ`. The area ratio of a rung is read off the energy of a ring that carries the golden loop, and the energy goes as the square of the number of
turns. A plain twist has no such floor.

**Used by name.** `couplingLink`, `partialProd_last` (the links), `flip_swaps_horizons`, `area_ratio` (the horizons), `golden_rap` (the rungs), `rho_gl` (the action of a matrix), `shearZ`,
`swapZ`, `rho_swapZ` (the twist and the exchange of the cycles), Mathlib's `Real.coe_fib_eq`.

**Triviality check.** The lower bound is the triangle inequality with Cauchy's, and it is reached by `N` equal steps on a geodesic. That the golden loop has the length `4 log φ` is classical
(`cycle_dilation` has its length on its own line). The half loop's floor is half the golden loop's, by one more triangle. That the shortest closed
geodesic belongs to trace `1` is classical; here it is the least cost of a flux in the lattice. New is the energy of the lattice as a function of the flux, and that it is the hole's two areas.

What is not here: the quantum motion of the points (this is the energy of the springs), a reason for one rung over another (107 is one value of `r` among all), and why a hole should carry a flux.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.RingFlux

open Filter Topology UpperHalfPlane RH.BilliardBound RH.FabricEntropy RH.KerrComplexTime RH.HalphenFlow RH.KerrPhase RH.StateCount
open RH.GravityLaw.UnfoldedLattice (couplingLink partialProd_last)
open RH.GravityLaw.HoleTable (gl rho_gl gl_val)
open RH.GravityLaw.WallCrossing (shearZ swapZ rho_swapZ)

variable {n : ℕ}

/-! ## 1. The flux -/

/-- **The flux** of the links: their product around the ring. -/
def flux (ℓ : Fin (n + 1) → W) : W := (List.ofFn ℓ).prod

/-- Every relabelling is the flux of some links. -/
theorem exists_links (n : ℕ) (g : W) : ∃ ℓ : Fin (n + 1) → W, flux ℓ = g := by
  refine ⟨Fin.cons g fun _ => 1, ?_⟩
  rw [flux, List.ofFn_succ, List.prod_cons]
  simp

/-- The ring cut at the point `0` and laid out in the half-plane. -/
def unroll (ℓ : Fin (n + 1) → W) (y : Fin (n + 1) → ℍ) (i : Fin (n + 2)) : ℍ := Fin.partialProd ℓ i • (Fin.snoc (α := fun _ => ℍ) y (y 0) : Fin (n + 2) → ℍ) i

theorem snoc_rot {α : Type*} (y : Fin (n + 1) → α) (i : Fin (n + 1)) : (Fin.snoc (α := fun _ => α) y (y 0) : Fin (n + 2) → α) i.succ = y (finRotate (n + 1) i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.succ_last, Fin.snoc_last, finRotate_last]
  · rw [Fin.succ_castSucc, Fin.snoc_castSucc, finRotate_apply, Fin.coeSucc_eq_succ]

theorem unroll_zero (ℓ : Fin (n + 1) → W) (y : Fin (n + 1) → ℍ) : unroll ℓ y 0 = y 0 := by
  rw [unroll, Fin.partialProd_zero, one_smul, show (0 : Fin (n + 2)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]

/-- **Once around, the shape has been moved by the flux.** -/
theorem unroll_last (ℓ : Fin (n + 1) → W) (y : Fin (n + 1) → ℍ) : unroll ℓ y (Fin.last (n + 1)) = flux ℓ • y 0 := by
  rw [unroll, partialProd_last, Fin.snoc_last, flux]

theorem coupling_unroll (ℓ : Fin (n + 1) → W) (y : Fin (n + 1) → ℍ) : couplingLink ℓ y = ∑ i : Fin (n + 1), dist (unroll ℓ y i.castSucc) (unroll ℓ y i.succ) ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [unroll, unroll, Fin.partialProd_succ, Fin.snoc_castSucc, snoc_rot, mul_smul, dist_smul]

theorem dist_le_sum : ∀ {m : ℕ} (q : Fin (m + 1) → ℍ), dist (q 0) (q (Fin.last m)) ≤ ∑ i : Fin m, dist (q i.castSucc) (q i.succ)
  | 0, q => by
    show dist (q 0) (q 0) ≤ _
    rw [dist_self]
    exact Finset.sum_nonneg fun _ _ => dist_nonneg
  | m + 1, q => by
    have h1 := dist_le_sum fun i : Fin (m + 1) => q i.castSucc
    have h2 := dist_triangle (q 0) (q (Fin.last m).castSucc) (q (Fin.last (m + 1)))
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc, Fin.succ_last]
    rw [Fin.castSucc_zero] at h1
    linarith

/-- **A ring with flux costs at least the square of what the flux moves, over the number of springs.** -/
theorem cost_ge (ℓ : Fin (n + 1) → W) (y : Fin (n + 1) → ℍ) : dist (y 0) (flux ℓ • y 0) ^ 2 / (n + 1) ≤ couplingLink ℓ y := by
  have h1 := dist_le_sum (unroll ℓ y)
  rw [unroll_zero, unroll_last] at h1
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin (n + 1) => dist (unroll ℓ y i.castSucc) (unroll ℓ y i.succ))
  rw [Finset.card_univ, Fintype.card_fin, ← coupling_unroll] at h2
  push_cast at h2
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact (pow_le_pow_left₀ dist_nonneg h1 2).trans h2

/-! ## 2. Geodesics -/

theorem dist_eq_of_cosh {z w : ℍ} {t : ℝ} (h : Real.cosh (dist z w) = Real.cosh t) : dist z w = |t| := by
  rw [← Real.cosh_abs t] at h
  exact Real.cosh_strictMonoOn.injOn dist_nonneg (abs_nonneg t) h

/-- The half circle of centre `c` and radius `R`, by its length. -/
def arc (c R : ℝ) (hR : 0 < R) (s : ℝ) : ℍ := ⟨⟨c + R * (Real.sinh s / Real.cosh s), R / Real.cosh s⟩, div_pos hR (Real.cosh_pos s)⟩

theorem dist_arc (c R : ℝ) (hR : 0 < R) (s t : ℝ) : dist (arc c R hR s) (arc c R hR t) = |s - t| := by
  refine dist_eq_of_cosh ?_
  have e1 : ∀ s, (arc c R hR s).re = c + R * (Real.sinh s / Real.cosh s) := fun _ => rfl
  have e2 : ∀ s, (arc c R hR s).im = R / Real.cosh s := fun _ => rfl
  rw [UpperHalfPlane.cosh_dist', e1, e1, e2, e2, Real.cosh_sub]
  have hs := Real.cosh_pos s
  have ht := Real.cosh_pos t
  have k1 := Real.cosh_sq s
  have k2 := Real.cosh_sq t
  generalize Real.cosh s = C at *
  generalize Real.cosh t = C' at *
  generalize Real.sinh s = S at *
  generalize Real.sinh t = S' at *
  field_simp
  linear_combination (-(C' ^ 2 * R ^ 2)) * k1 + (-(C ^ 2 * R ^ 2)) * k2

/-- The vertical line, by its length. -/
def vert (x s : ℝ) : ℍ := ⟨⟨x, Real.exp s⟩, Real.exp_pos s⟩

theorem dist_vert (x s t : ℝ) : dist (vert x s) (vert x t) = |s - t| := by
  rw [UpperHalfPlane.dist_of_re_eq (show (vert x s).re = (vert x t).re from rfl), show (vert x s).im = Real.exp s from rfl, show (vert x t).im = Real.exp t from rfl, Real.log_exp, Real.log_exp,
    Real.dist_eq]

/-- Two points on a line of unit speed are joined by it from `0` to their distance. -/
theorem geodesic_of {Z : ℝ → ℍ} (hZ : ∀ s t, dist (Z s) (Z t) = |s - t|) (s₀ s₁ : ℝ) :
    ∃ γ : ℝ → ℍ, γ 0 = Z s₀ ∧ γ (dist (Z s₀) (Z s₁)) = Z s₁ ∧ ∀ s t, dist (γ s) (γ t) = |s - t| := by
  rcases le_total s₀ s₁ with h | h
  · refine ⟨fun t => Z (s₀ + t), by simp, ?_, fun s t => ?_⟩
    · show Z _ = _
      rw [hZ, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), add_sub_cancel]
    · show dist (Z _) (Z _) = _
      rw [hZ, add_sub_add_left_eq_sub]
  · refine ⟨fun t => Z (s₀ - t), by simp, ?_, fun s t => ?_⟩
    · show Z _ = _
      rw [hZ, abs_of_nonneg (sub_nonneg.2 h), sub_sub_cancel]
    · show dist (Z _) (Z _) = _
      rw [hZ, sub_sub_sub_cancel_left, abs_sub_comm]

/-- **Any two shapes are joined by a geodesic.** -/
theorem exists_geodesic (p q : ℍ) : ∃ γ : ℝ → ℍ, γ 0 = p ∧ γ (dist p q) = q ∧ ∀ s t, dist (γ s) (γ t) = |s - t| := by
  by_cases h : p.re = q.re
  · have e : ∀ z : ℍ, z.re = p.re → vert p.re (Real.log z.im) = z := fun z hz => by
      refine UpperHalfPlane.ext (Complex.ext hz.symm ?_)
      show Real.exp (Real.log z.im) = z.im
      exact Real.exp_log z.im_pos
    have := geodesic_of (dist_vert p.re) (Real.log p.im) (Real.log q.im)
    rwa [e p rfl, e q h.symm] at this
  · have hne : q.re - p.re ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    obtain ⟨c, hc⟩ : ∃ c : ℝ, (p.re - c) ^ 2 + p.im ^ 2 = (q.re - c) ^ 2 + q.im ^ 2 := by
      refine ⟨(q.re ^ 2 + q.im ^ 2 - p.re ^ 2 - p.im ^ 2) / (2 * (q.re - p.re)), ?_⟩
      field_simp
      ring
    have hp : 0 < (p.re - c) ^ 2 + p.im ^ 2 := by have := p.im_pos; positivity
    have hR : 0 < √((p.re - c) ^ 2 + p.im ^ 2) := Real.sqrt_pos.2 hp
    have e : ∀ z : ℍ, (z.re - c) ^ 2 + z.im ^ 2 = (p.re - c) ^ 2 + p.im ^ 2 → arc c _ hR (Real.arsinh ((z.re - c) / z.im)) = z := fun z hz => by
      have hy := z.im_pos
      have hch : Real.cosh (Real.arsinh ((z.re - c) / z.im)) = √((p.re - c) ^ 2 + p.im ^ 2) / z.im := by
        rw [Real.cosh_arsinh, ← hz, show 1 + ((z.re - c) / z.im) ^ 2 = ((z.re - c) ^ 2 + z.im ^ 2) / z.im ^ 2 by field_simp; ring, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hy.le]
      refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
      · show c + √((p.re - c) ^ 2 + p.im ^ 2) * (Real.sinh _ / Real.cosh _) = z.re
        rw [hch, Real.sinh_arsinh]
        field_simp
        ring
      · show √((p.re - c) ^ 2 + p.im ^ 2) / Real.cosh _ = z.im
        rw [hch]
        field_simp
    have := geodesic_of (dist_arc c _ hR) (Real.arsinh ((p.re - c) / p.im)) (Real.arsinh ((q.re - c) / q.im))
    rwa [e p rfl, e q hc.symm] at this

/-! ## 3. The cost of a flux -/

/-- The energies of the ring with the links `ℓ`, its point `0` held at the shape `p`. -/
def energies (ℓ : Fin (n + 1) → W) (p : ℍ) : Set ℝ := {E | ∃ y : Fin (n + 1) → ℍ, y 0 = p ∧ couplingLink ℓ y = E}

/-- **The cost of a flux**: the ring of `N = n + 1` springs with the flux `g`, held at `p`, has the lowest energy `d(p, g p)²/N`, and it is reached. -/
theorem flux_cost (ℓ : Fin (n + 1) → W) (p : ℍ) : IsLeast (energies ℓ p) (dist p (flux ℓ • p) ^ 2 / (n + 1)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨γ, h0, h1, hγ⟩ := exists_geodesic p (flux ℓ • p)
    set d := dist p (flux ℓ • p) with hd
    have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let y : Fin (n + 1) → ℍ := fun i => (Fin.partialProd ℓ i.castSucc)⁻¹ • γ ((i : ℕ) * (d / (n + 1)))
    have hy0 : y 0 = p := by
      show (Fin.partialProd ℓ (Fin.castSucc 0))⁻¹ • γ (((0 : Fin (n + 1)) : ℕ) * (d / (n + 1))) = p
      rw [Fin.castSucc_zero, Fin.partialProd_zero, inv_one, one_smul, Fin.val_zero, Nat.cast_zero, zero_mul, h0]
    have hu : ∀ j : Fin (n + 2), unroll ℓ y j = γ ((j : ℕ) * (d / (n + 1))) := fun j => by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [unroll_last, hy0, Fin.val_last, Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ hN.ne', h1]
      · rw [unroll, Fin.snoc_castSucc, Fin.val_castSucc]
        exact smul_inv_smul _ _
    refine ⟨y, hy0, ?_⟩
    rw [coupling_unroll]
    have e : ∀ i : Fin (n + 1), dist (unroll ℓ y i.castSucc) (unroll ℓ y i.succ) ^ 2 = (d / (n + 1)) ^ 2 := fun i => by
      rw [hu, hu, hγ, sq_abs, Fin.val_succ, Fin.val_castSucc]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  · rintro _ ⟨y, rfl, rfl⟩
    exact cost_ge ℓ y

/-! ## 4. A twist can be let go of -/

/-- **A twist of `m` whole turns at the height `y`** costs `(2 arsinh(m/2y))²/N`. -/
theorem twist_cost {ℓ : Fin (n + 1) → W} {m : ℤ} (hℓ : ∀ z : ℍ, flux ℓ • z = (m : ℝ) +ᵥ z) (p : ℍ) :
    IsLeast (energies ℓ p) ((2 * Real.arsinh (m / (2 * p.im))) ^ 2 / (n + 1)) := by
  have h := flux_cost ℓ p
  rwa [hℓ p, RH.LatticeStiffness.dist_shear] at h

/-- It is at most `m²/(N y²)`: the stiffness of a spring to a twist is `1/y²`. -/
theorem twist_cost_le (m : ℤ) (p : ℍ) : (2 * Real.arsinh (m / (2 * p.im))) ^ 2 / (n + 1) ≤ (m : ℝ) ^ 2 / ((n + 1) * p.im ^ 2) := by
  have hy := p.im_pos
  have h1 : |Real.arsinh ((m : ℝ) / (2 * p.im))| ≤ |(m : ℝ) / (2 * p.im)| := by
    have h2 : |Real.arsinh ((m : ℝ) / (2 * p.im))| ≤ Real.sinh |Real.arsinh ((m : ℝ) / (2 * p.im))| := Real.self_le_sinh_iff.2 (abs_nonneg _)
    rwa [← Real.abs_sinh, Real.sinh_arsinh] at h2
  have h3 := sq_le_sq.2 h1
  have e : (m : ℝ) ^ 2 / ((n + 1) * p.im ^ 2) = 2 ^ 2 * ((m : ℝ) / (2 * p.im)) ^ 2 / (n + 1) := by field_simp
  rw [e, mul_pow]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **The ring lets go of a twist by climbing**: there is no floor above `0`. -/
theorem twist_unwinds {ℓ : Fin (n + 1) → W} {m : ℤ} (hℓ : ∀ z : ℍ, flux ℓ • z = (m : ℝ) +ᵥ z) {ε : ℝ} (hε : 0 < ε) : ∃ y : Fin (n + 1) → ℍ, couplingLink ℓ y < ε := by
  have hY : 0 < √((m : ℝ) ^ 2 / ε + 1) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨y, -, hy⟩ := (twist_cost hℓ (iy _ hY)).1
  refine ⟨y, ?_⟩
  rw [hy]
  refine (twist_cost_le m _).trans_lt ?_
  rw [RH.LatticeStiffness.iy_im, Real.sq_sqrt (by positivity), div_lt_iff₀ (by positivity)]
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h2 : ε * ((m : ℝ) ^ 2 / ε + 1) = (m : ℝ) ^ 2 + ε := by field_simp
  nlinarith [sq_nonneg (m : ℝ)]

/-! ## 5. The flip, held at the outer horizon -/

variable {M a : ℝ}

/-- **The flip as a flux, held at the outer horizon, costs `(log(A₊/A₋))²/N`.** -/
theorem flip_cost {ℓ : Fin (n + 1) → W} (hℓ : ∀ z : ℍ, flux ℓ • z = ModularGroup.S • z) (h : a < M) (ha : 0 < a) :
    IsLeast (energies ℓ (iy (rp M a / a) (div_pos (RH.HoleComplexTime.rp_pos'' h ha) ha))) (Real.log (area M a / innerArea M a) ^ 2 / (n + 1)) := by
  have hc := flux_cost ℓ (iy (rp M a / a) (div_pos (RH.HoleComplexTime.rp_pos'' h ha) ha))
  have hp := RH.HoleComplexTime.rp_pos'' h ha
  have hm := rm_pos h ha
  have hre : ∀ {y : ℝ} (hy : 0 < y), (iy y hy).re = 0 := fun {y} hy => by
    show (Complex.I * y : ℂ).re = 0
    simp
  have e : dist (iy (rp M a / a) (div_pos hp ha)) (flux ℓ • iy (rp M a / a) (div_pos hp ha)) ^ 2 = Real.log (area M a / innerArea M a) ^ 2 := by
    rw [hℓ, RH.HoleComplexTime.flip_swaps_horizons h ha, UpperHalfPlane.dist_of_re_eq ((hre _).trans (hre _).symm), RH.LatticeStiffness.iy_im, RH.LatticeStiffness.iy_im, Real.dist_eq, sq_abs,
      ← Real.log_div (div_pos hp ha).ne' (div_pos hm ha).ne', div_div_div_cancel_right₀ ha.ne', RH.HoleComplexTime.area_ratio h ha]
  rwa [e] at hc

/-- The logarithm of the ratio of the areas is twice the rapidity. -/
theorem log_areas (h : a < M) (ha : 0 < a) : Real.log (area M a / innerArea M a) = 2 * rap M a := by
  obtain ⟨e1, e2⟩ := area_ladder h ha
  have hJ := angMom_pos h ha
  have hpi := Real.pi_pos
  rw [← div_div_div_cancel_right₀ (four_ne_zero' ℝ), e1, e2, mul_div_mul_left _ _ (by positivity), ← Real.exp_sub, Real.log_exp]
  ring

/-- **At the golden hole of rung `r` it is `(2r log φ)²/N`.** -/
theorem flip_cost_golden {ℓ : Fin (n + 1) → W} (hℓ : ∀ z : ℍ, flux ℓ • z = ModularGroup.S • z) {r : ℕ} (hr : 1 ≤ r) :
    IsLeast (energies ℓ (iy (rp (goldM r) (goldA r) / goldA r) (div_pos (RH.HoleComplexTime.rp_pos'' (gold_sub hr).1 (gold_sub hr).2) (gold_sub hr).2)))
      ((2 * r * Real.log Real.goldenRatio) ^ 2 / (n + 1)) := by
  have h := flip_cost hℓ (gold_sub hr).1 (gold_sub hr).2
  rwa [log_areas (gold_sub hr).1 (gold_sub hr).2, (golden_rap hr).2, ← mul_assoc] at h

/-! ## 6. The golden loop cannot be let go of -/

theorem cassini (k : ℕ) : (Nat.fib (2 * k + 1) : ℤ) * (Nat.fib (2 * k + 1) - Nat.fib (2 * k)) - Nat.fib (2 * k) * Nat.fib (2 * k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : Nat.fib (2 * (k + 1)) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) := Nat.fib_add_two
    have e2 : Nat.fib (2 * (k + 1) + 1) = Nat.fib (2 * k + 1) + Nat.fib (2 * (k + 1)) := Nat.fib_add_two
    rw [e2, e1]
    push_cast
    linear_combination ih

/-- The golden loop wound `k` times, with Fibonacci numbers for entries. -/
def golden (k : ℕ) : W := ⟨rho (gl (Nat.fib (2 * k + 1)) (Nat.fib (2 * k)) (Nat.fib (2 * k)) (Nat.fib (2 * k + 1) - Nat.fib (2 * k)) (cassini k)), _, rfl⟩

/-- **It is the loop `(2, 1; 1, 1)` taken `k` times.** -/
theorem golden_pow (k : ℕ) : golden k = golden 1 ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine Subtype.ext ?_
    show rho _ = 1
    rw [← map_one rho]
    congr 1
    refine Units.ext ?_
    rw [gl_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ← ih]
    refine Subtype.ext ?_
    show rho _ = rho _ * rho _
    rw [← map_mul]
    congr 1
    refine Units.ext ?_
    rw [Units.val_mul, gl_val, gl_val, gl_val]
    have e1 : Nat.fib (2 * (k + 1)) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) := Nat.fib_add_two
    have e2 : Nat.fib (2 * (k + 1) + 1) = Nat.fib (2 * k + 1) + Nat.fib (2 * (k + 1)) := Nat.fib_add_two
    have e3 : Nat.fib (2 * 1) = 1 := rfl
    have e4 : Nat.fib (2 * 1 + 1) = 2 := rfl
    rw [e2, e1, e3, e4]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- What the golden loop moves a shape `x + iy` by. -/
theorem cosh_golden (k : ℕ) (z : ℍ) :
    Real.cosh (dist z (golden k • z)) = 1 + (Nat.fib (2 * k) : ℝ) ^ 2 * ((z.re ^ 2 - z.re - 1 + z.im ^ 2) ^ 2 + 5 * z.im ^ 2) / (2 * z.im ^ 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := rho_gl (cassini k) z
  have hs : golden k • z = rho (gl (Nat.fib (2 * k + 1)) (Nat.fib (2 * k)) (Nat.fib (2 * k)) (Nat.fib (2 * k + 1) - Nat.fib (2 * k)) (cassini k)) z := rfl
  have hdet : ((Nat.fib (2 * k + 1) : ℝ)) * (Nat.fib (2 * k + 1) - Nat.fib (2 * k)) - Nat.fib (2 * k) * Nat.fib (2 * k) = 1 := by exact_mod_cast cassini k
  rw [RH.GravityLaw.HoleTable.normSq_eq] at h4
  rw [hs, UpperHalfPlane.cosh_dist']
  generalize rho (gl (Nat.fib (2 * k + 1)) (Nat.fib (2 * k)) (Nat.fib (2 * k)) (Nat.fib (2 * k + 1) - Nat.fib (2 * k)) (cassini k)) z = w at *
  have hy := z.im_pos
  have hw := w.im_pos
  push_cast at h1 h2 h3 h4
  generalize (Nat.fib (2 * k + 1) : ℝ) = A at *
  generalize (Nat.fib (2 * k) : ℝ) = B at *
  generalize z.re = x at *
  generalize z.im = y at *
  generalize w.re = X at *
  generalize w.im = Y at *
  generalize hD : (B * x + (A - B)) ^ 2 + (B * y) ^ 2 = D at *
  have e : ((x - X) ^ 2 + y ^ 2 + Y ^ 2) * D = (x ^ 2 + y ^ 2) * D - 2 * x * (X * D) + (X ^ 2 + Y ^ 2) * D := by ring
  have e2 : ((x - X) ^ 2 + y ^ 2 + Y ^ 2) / (2 * y * Y) = (((x - X) ^ 2 + y ^ 2 + Y ^ 2) * D) / (2 * y * (Y * D)) := by
    field_simp
  rw [e2, h2, e, h3, h4, ← hD]
  field_simp
  linear_combination (2 * y ^ 2) * hdet

theorem cosh_turns (k : ℕ) : Real.cosh (4 * k * Real.log Real.goldenRatio) = 1 + 5 * (Nat.fib (2 * k) : ℝ) ^ 2 / 2 := by
  have hφ := Real.goldenRatio_pos
  have e : Real.sinh (2 * k * Real.log Real.goldenRatio) = √5 * Nat.fib (2 * k) / 2 := by
    have e1 : Real.exp (2 * k * Real.log Real.goldenRatio) = Real.goldenRatio ^ (2 * k) := by
      rw [← Real.exp_log (pow_pos hφ (2 * k)), Real.log_pow]
      push_cast
      ring_nf
    have e2 : (Real.goldenRatio ^ (2 * k))⁻¹ = Real.goldenConj ^ (2 * k) := by
      rw [← inv_pow, Real.inv_goldenRatio, neg_pow, pow_mul (-1 : ℝ) 2 k]
      norm_num
    rw [Real.sinh_eq, Real.exp_neg, e1, e2, Real.coe_fib_eq]
    field_simp
  rw [show 4 * k * Real.log Real.goldenRatio = 2 * (2 * k * Real.log Real.goldenRatio) by ring, Real.cosh_two_mul, Real.cosh_sq, e, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- **Every shape is moved by at least `4k log φ`.** -/
theorem golden_moves (k : ℕ) (z : ℍ) : 4 * k * Real.log Real.goldenRatio ≤ dist z (golden k • z) := by
  have hl : 0 ≤ 4 * k * Real.log Real.goldenRatio := mul_nonneg (by positivity) (Real.log_nonneg Real.one_lt_goldenRatio.le)
  rw [← Real.cosh_strictMonoOn.le_iff_le (Set.mem_Ici.2 hl) (Set.mem_Ici.2 dist_nonneg), cosh_turns, cosh_golden]
  have hy := z.im_pos
  have h : 5 * (Nat.fib (2 * k) : ℝ) ^ 2 / 2 ≤ (Nat.fib (2 * k) : ℝ) ^ 2 * ((z.re ^ 2 - z.re - 1 + z.im ^ 2) ^ 2 + 5 * z.im ^ 2) / (2 * z.im ^ 2) := by
    rw [div_le_div_iff₀ two_pos (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (Nat.fib (2 * k) : ℝ)) (sq_nonneg (z.re ^ 2 - z.re - 1 + z.im ^ 2))]
  linarith

/-- The top of the golden line, `½ + i√5/2`. -/
def top : ℍ := ⟨⟨1 / 2, √5 / 2⟩, by show 0 < √5 / 2; positivity⟩

theorem golden_moves_top (k : ℕ) : dist top (golden k • top) = 4 * k * Real.log Real.goldenRatio := by
  have hl : 0 ≤ 4 * k * Real.log Real.goldenRatio := mul_nonneg (by positivity) (Real.log_nonneg Real.one_lt_goldenRatio.le)
  rw [← abs_of_nonneg hl]
  refine dist_eq_of_cosh ?_
  have h1 : top.re = 1 / 2 := rfl
  have h2 : top.im = √5 / 2 := rfl
  have h5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h6 : (√(5 : ℝ) / 2) ^ 2 = 5 / 4 := by rw [div_pow, h5]; norm_num
  rw [cosh_turns, cosh_golden, h1, h2, h6]
  ring

/-- **The golden loop wound `k` times costs `(4k log φ)²/N` at the least over every shape of the ring**, and it is reached. -/
theorem golden_loop_cost {ℓ : Fin (n + 1) → W} {k : ℕ} (hℓ : flux ℓ = golden 1 ^ k) :
    IsLeast {E | ∃ y : Fin (n + 1) → ℍ, couplingLink ℓ y = E} ((4 * k * Real.log Real.goldenRatio) ^ 2 / (n + 1)) := by
  rw [← golden_pow] at hℓ
  have hl : 0 ≤ 4 * k * Real.log Real.goldenRatio := mul_nonneg (by positivity) (Real.log_nonneg Real.one_lt_goldenRatio.le)
  refine ⟨?_, ?_⟩
  · obtain ⟨y, -, hy⟩ := (flux_cost ℓ top).1
    rw [hℓ, golden_moves_top] at hy
    exact ⟨y, hy⟩
  · rintro _ ⟨y, rfl⟩
    refine le_trans ?_ (cost_ge ℓ y)
    rw [hℓ]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hl (golden_moves k (y 0)) 2) (by positivity)

/-- **The golden loop wound `k` times costs what the flip costs at the outer horizon of the golden hole of rung `2k`**: the square of the logarithm of its area ratio, over the number of springs. -/
theorem golden_loop_is_rung {ℓ : Fin (n + 1) → W} {k : ℕ} (hk : 1 ≤ k) (hℓ : flux ℓ = golden 1 ^ k) :
    IsLeast {E | ∃ y : Fin (n + 1) → ℍ, couplingLink ℓ y = E}
      (Real.log (area (goldM (2 * k)) (goldA (2 * k)) / innerArea (goldM (2 * k)) (goldA (2 * k))) ^ 2 / (n + 1)) := by
  have h2 : 1 ≤ 2 * k := by omega
  have h := golden_loop_cost hℓ
  rw [log_areas (gold_sub h2).1 (gold_sub h2).2, (golden_rap h2).2]
  push_cast
  rwa [show 2 * (2 * (k : ℝ) * Real.log Real.goldenRatio) = 4 * k * Real.log Real.goldenRatio by ring]

/-! ## 7. The half loop, and every rung -/

/-- **The half loop** `(1, 1; 1, 0)`: the exchange of the two cycles of the torus, then one twist. -/
def half : W := ⟨rho (shearZ 1 * swapZ), _, rfl⟩

theorem half_val : (shearZ 1 * swapZ).val = !![1, 1; 1, 0] := by
  rw [Units.val_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearZ, swapZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Twice the half loop is the golden loop.** -/
theorem half_sq : half ^ 2 = golden 1 := by
  rw [pow_two]
  refine Subtype.ext ?_
  show rho _ * rho _ = rho _
  rw [← map_mul]
  congr 1
  refine Units.ext ?_
  rw [Units.val_mul, half_val, gl_val]
  have e3 : Nat.fib (2 * 1) = 1 := rfl
  have e4 : Nat.fib (2 * 1 + 1) = 2 := rfl
  rw [e3, e4]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **The half loop turns the table over**: its sign is `−1`. -/
theorem chi_half : chi half = -1 := by
  rw [chi_eq (A := shearZ 1 * swapZ) rfl, half_val, Matrix.det_fin_two_of]
  norm_num

/-- It is `z ↦ 1 + 1/z̄`. -/
theorem half_smul (z : ℍ) : (half • z).re = 1 + z.re / (z.re ^ 2 + z.im ^ 2) ∧ (half • z).im = z.im / (z.re ^ 2 + z.im ^ 2) := by
  have e : half • z = rho (gl 1 1 0 1 (by norm_num)) (RH.GravityLaw.BianchiNine.unitRefl z) := by
    show rho (shearZ 1 * swapZ) z = _
    have e1 : shearZ 1 = gl 1 1 0 1 (by norm_num) := Units.ext (by rw [gl_val]; rfl)
    rw [map_mul, Equiv.Perm.mul_apply, rho_swapZ, e1]
  obtain ⟨-, h2, h3, -⟩ := rho_gl (A := 1) (B := 1) (C := 0) (D := 1) (by norm_num) (RH.GravityLaw.BianchiNine.unitRefl z)
  rw [← e] at h2 h3
  norm_num at h2 h3
  rw [RH.GravityLaw.BianchiNine.unitRefl_im] at h2
  rw [RH.GravityLaw.BianchiNine.unitRefl_re] at h3
  exact ⟨by rw [h3]; ring, h2⟩

/-- **`r` half loops move every shape by at least `2r log φ`**: twice `r` half loops are `r` golden loops. -/
theorem half_moves (r : ℕ) (z : ℍ) : 2 * r * Real.log Real.goldenRatio ≤ dist z (half ^ r • z) := by
  have h1 : half ^ r • half ^ r • z = golden r • z := by rw [← mul_smul, ← pow_add, ← two_mul, pow_mul, half_sq, ← golden_pow]
  have h2 := golden_moves r z
  have h3 := dist_triangle z (half ^ r • z) (half ^ r • half ^ r • z)
  rw [dist_smul, h1] at h3
  linarith

theorem cosh_unit : Real.cosh (2 * Real.log Real.goldenRatio) = 3 / 2 := by
  have h1 := cosh_turns 1
  rw [show 4 * ((1 : ℕ) : ℝ) * Real.log Real.goldenRatio = 2 * (2 * Real.log Real.goldenRatio) by push_cast; ring, Real.cosh_two_mul, Real.sinh_sq, show Nat.fib (2 * 1) = 1 from rfl] at h1
  have h2 := Real.cosh_pos (2 * Real.log Real.goldenRatio)
  push_cast at h1
  nlinarith

theorem half_top : dist top (half • top) = 2 * Real.log Real.goldenRatio := by
  have hl : 0 ≤ 2 * Real.log Real.goldenRatio := mul_nonneg two_pos.le (Real.log_nonneg Real.one_lt_goldenRatio.le)
  rw [← abs_of_nonneg hl]
  refine dist_eq_of_cosh ?_
  obtain ⟨e1, e2⟩ := half_smul top
  have t1 : top.re = 1 / 2 := rfl
  have t2 : top.im = √5 / 2 := rfl
  have h5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h6 : (√(5 : ℝ) / 2) ^ 2 = 5 / 4 := by rw [div_pow, h5]; norm_num
  rw [t1, t2, h6] at e1 e2
  rw [cosh_unit, UpperHalfPlane.cosh_dist', e1, e2, t1, t2, div_pow, h6]
  field_simp
  rw [h5]
  norm_num

/-- **The top of the golden line is moved by exactly `2r log φ`.** -/
theorem half_moves_top (r : ℕ) : dist top (half ^ r • top) = 2 * r * Real.log Real.goldenRatio := by
  refine le_antisymm ?_ (half_moves r top)
  induction r with
  | zero => simp
  | succ r ih =>
    have h := dist_triangle top (half ^ r • top) (half ^ r • half • top)
    rw [dist_smul, half_top, ← mul_smul, ← pow_succ] at h
    push_cast
    linarith

/-- **The half loop wound `r` times costs `(2r log φ)²/N` at the least over every shape of the ring**, and it is reached. -/
theorem half_loop_cost {ℓ : Fin (n + 1) → W} {r : ℕ} (hℓ : flux ℓ = half ^ r) :
    IsLeast {E | ∃ y : Fin (n + 1) → ℍ, couplingLink ℓ y = E} ((2 * r * Real.log Real.goldenRatio) ^ 2 / (n + 1)) := by
  have hl : 0 ≤ 2 * r * Real.log Real.goldenRatio := mul_nonneg (by positivity) (Real.log_nonneg Real.one_lt_goldenRatio.le)
  refine ⟨?_, ?_⟩
  · obtain ⟨y, -, hy⟩ := (flux_cost ℓ top).1
    rw [hℓ, half_moves_top] at hy
    exact ⟨y, hy⟩
  · rintro _ ⟨y, rfl⟩
    refine le_trans ?_ (cost_ge ℓ y)
    rw [hℓ]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hl (half_moves r (y 0)) 2) (by positivity)

/-- **Every golden rung is a winding.** The half loop wound `r` times costs the square of the logarithm of the area ratio of the golden hole of rung `r`, over the number of springs: what the flip costs at
that hole's outer horizon (`flip_cost`). -/
theorem every_rung {ℓ : Fin (n + 1) → W} {r : ℕ} (hr : 1 ≤ r) (hℓ : flux ℓ = half ^ r) :
    IsLeast {E | ∃ y : Fin (n + 1) → ℍ, couplingLink ℓ y = E} (Real.log (area (goldM r) (goldA r) / innerArea (goldM r) (goldA r)) ^ 2 / (n + 1)) := by
  have h := half_loop_cost hℓ
  rwa [log_areas (gold_sub hr).1 (gold_sub hr).2, (golden_rap hr).2, ← mul_assoc]

/-- The rung 107: `214 log φ` is the logarithm of its area ratio, and its flux costs the square of that. -/
theorem rung_107 {ℓ : Fin (n + 1) → W} (hℓ : flux ℓ = half ^ 107) :
    Real.log (area (goldM 107) (goldA 107) / innerArea (goldM 107) (goldA 107)) = 214 * Real.log Real.goldenRatio ∧
      IsLeast {E | ∃ y : Fin (n + 1) → ℍ, couplingLink ℓ y = E} ((214 * Real.log Real.goldenRatio) ^ 2 / (n + 1)) := by
  have h1 : 1 ≤ 107 := by norm_num
  have e : Real.log (area (goldM 107) (goldA 107) / innerArea (goldM 107) (goldA 107)) = 214 * Real.log Real.goldenRatio := by
    rw [log_areas (gold_sub h1).1 (gold_sub h1).2, (golden_rap h1).2]
    push_cast
    ring
  exact ⟨e, by rw [← e]; exact every_rung h1 hℓ⟩

/-! ## 8. The half loop is the unit -/

/-- What a flux that keeps the table's side moves a shape by; `a + d` is its trace. -/
theorem cosh_keep {a b c d : ℤ} (h : a * d - b * c = 1) (z : ℍ) :
    Real.cosh (dist z (rho (gl a b c d h) z)) =
      1 + ((c * (z.re ^ 2 + z.im ^ 2) + (d - a) * z.re - b) ^ 2 + (((a : ℝ) + d) ^ 2 - 4) * z.im ^ 2) / (2 * z.im ^ 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := rho_gl h z
  have hdet : (a : ℝ) * d - b * c = 1 := by exact_mod_cast h
  rw [RH.GravityLaw.HoleTable.normSq_eq] at h4
  rw [UpperHalfPlane.cosh_dist']
  generalize rho (gl a b c d h) z = w at *
  have hy := z.im_pos
  have hw := w.im_pos
  generalize z.re = x at *
  generalize z.im = y at *
  generalize w.re = X at *
  generalize w.im = Y at *
  generalize hD : ((c : ℝ) * x + d) ^ 2 + (c * y) ^ 2 = D at *
  have e : ((x - X) ^ 2 + y ^ 2 + Y ^ 2) * D = (x ^ 2 + y ^ 2) * D - 2 * x * (X * D) + (X ^ 2 + Y ^ 2) * D := by ring
  have e2 : ((x - X) ^ 2 + y ^ 2 + Y ^ 2) / (2 * y * Y) = (((x - X) ^ 2 + y ^ 2 + Y ^ 2) * D) / (2 * y * (Y * D)) := by
    field_simp
  have e3 : ∀ K : ℝ, 1 + K / (2 * y ^ 2) = (2 * y ^ 2 + K) / (2 * y ^ 2) := fun K => by field_simp
  rw [e2, h2, e, h3, h4, ← hD, e3, show 2 * y * y = 2 * y ^ 2 by ring]
  congr 1
  linear_combination (-2 * y ^ 2) * hdet

/-- What a flux that turns the table over moves a shape by; its matrix is `(−a, −b; c, d)` and its trace is `d − a`. -/
theorem cosh_turn {a b c d : ℤ} (h : a * d - b * c = 1) (z : ℍ) :
    Real.cosh (dist z (J • rho (gl a b c d h) z)) =
      1 + ((c * (z.re ^ 2 + z.im ^ 2) + (a + d) * z.re + b) ^ 2 + ((d : ℝ) - a) ^ 2 * z.im ^ 2) / (2 * z.im ^ 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := rho_gl h z
  have hdet : (a : ℝ) * d - b * c = 1 := by exact_mod_cast h
  rw [RH.GravityLaw.HoleTable.normSq_eq] at h4
  rw [UpperHalfPlane.cosh_dist', J_re, J_im]
  generalize rho (gl a b c d h) z = w at *
  have hy := z.im_pos
  have hw := w.im_pos
  generalize z.re = x at *
  generalize z.im = y at *
  generalize w.re = X at *
  generalize w.im = Y at *
  generalize hD : ((c : ℝ) * x + d) ^ 2 + (c * y) ^ 2 = D at *
  have e : ((x - -X) ^ 2 + y ^ 2 + Y ^ 2) * D = (x ^ 2 + y ^ 2) * D + 2 * x * (X * D) + (X ^ 2 + Y ^ 2) * D := by ring
  have e2 : ((x - -X) ^ 2 + y ^ 2 + Y ^ 2) / (2 * y * Y) = (((x - -X) ^ 2 + y ^ 2 + Y ^ 2) * D) / (2 * y * (Y * D)) := by
    field_simp
  have e3 : ∀ K : ℝ, 1 + K / (2 * y ^ 2) = (2 * y ^ 2 + K) / (2 * y ^ 2) := fun K => by field_simp
  rw [e2, h2, e, h3, h4, ← hD, e3, show 2 * y * y = 2 * y ^ 2 by ring]
  congr 1
  linear_combination (2 * y ^ 2) * hdet

theorem dist_sq_le {z w : ℍ} {K : ℝ} (h : Real.cosh (dist z w) = 1 + K) : dist z w ^ 2 ≤ 2 * K := by
  have h1 : Real.cosh (dist z w) = 1 + 2 * Real.sinh (dist z w / 2) ^ 2 := by
    rw [show dist z w = 2 * (dist z w / 2) by ring, Real.cosh_two_mul, Real.cosh_sq]
    ring_nf
  have h2 : dist z w / 2 ≤ Real.sinh (dist z w / 2) := Real.self_le_sinh_iff.2 (by positivity)
  have h3 := pow_le_pow_left₀ (by positivity : 0 ≤ dist z w / 2) h2 2
  nlinarith

theorem unit_le {z w : ℍ} (h : 3 / 2 ≤ Real.cosh (dist z w)) : 2 * Real.log Real.goldenRatio ≤ dist z w := by
  have hl : 0 ≤ 2 * Real.log Real.goldenRatio := mul_nonneg two_pos.le (Real.log_nonneg Real.one_lt_goldenRatio.le)
  rwa [← Real.cosh_strictMonoOn.le_iff_le (Set.mem_Ici.2 hl) (Set.mem_Ici.2 dist_nonneg), cosh_unit]

theorem exists_gl {B : GL (Fin 2) ℤ} (h : B.val.det = 1) : ∃ (a b c d : ℤ) (h' : a * d - b * c = 1), B = gl a b c d h' :=
  ⟨B.val 0 0, B.val 0 1, B.val 1 0, B.val 1 1, by rw [← Matrix.det_fin_two]; exact h, Units.ext (by rw [gl_val]; exact Matrix.eta_fin_two _)⟩

/-- The shape `x + i√w`. -/
def at' (x w : ℝ) (hw : 0 < w) : ℍ := ⟨⟨x, √w⟩, Real.sqrt_pos.2 hw⟩

theorem at'_re (x w : ℝ) (hw : 0 < w) : (at' x w hw).re = x := rfl

theorem at'_im (x w : ℝ) (hw : 0 < w) : (at' x w hw).im ^ 2 = w := Real.sq_sqrt hw.le

/-- A flux that keeps the side, with the trace `0`, `±1` or `±2`, moves some shape by as little as you like. -/
theorem keep_small {a b c d : ℤ} (h : a * d - b * c = 1) (ht : (a + d) ^ 2 ≤ 4) {ε : ℝ} (hε : 0 < ε) : ∃ z : ℍ, dist z (rho (gl a b c d h) z) ^ 2 < ε := by
  have hdet : (a : ℝ) * d - b * c = 1 := by exact_mod_cast h
  have ht' : ((a : ℝ) + d) ^ 2 ≤ 4 := by exact_mod_cast ht
  have key : ∀ (x w : ℝ) (hw : 0 < w), dist (at' x w hw) (rho (gl a b c d h) (at' x w hw)) ^ 2 ≤ ((c * (x ^ 2 + w) + (d - a) * x - b) ^ 2 + (((a : ℝ) + d) ^ 2 - 4) * w) / w := fun x w hw => by
    have h1 := dist_sq_le (cosh_keep h (at' x w hw))
    rw [at'_re, at'_im] at h1
    refine h1.trans (le_of_eq ?_)
    field_simp
  by_cases hc : c = 0
  · subst hc
    have had : a * d = 1 := by simpa using h
    have hda : d = a := by rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    subst hda
    have h4 : ((d : ℝ) + d) ^ 2 = 4 := by
      have : (d : ℝ) * d = 1 := by exact_mod_cast had
      linear_combination 4 * this
    have hw : 0 < (b : ℝ) ^ 2 / ε + 1 := by positivity
    refine ⟨at' 0 _ hw, (key 0 _ hw).trans_lt ?_⟩
    rw [h4, div_lt_iff₀ hw]
    have h5 : ε * ((b : ℝ) ^ 2 / ε + 1) = (b : ℝ) ^ 2 + ε := by field_simp
    rw [h5]
    push_cast
    nlinarith
  · have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    have hc2 : 0 < (c : ℝ) ^ 2 := by positivity
    have e : ∀ w : ℝ, (c * (((a - d) / (2 * c) : ℝ) ^ 2 + w) + (d - a) * ((a - d) / (2 * c)) - b) ^ 2 + (((a : ℝ) + d) ^ 2 - 4) * w =
        (c * w - (4 - ((a : ℝ) + d) ^ 2) / (4 * c)) ^ 2 := fun w => by
      have hb : (b : ℝ) = (a * d - 1) / c := by field_simp; linarith
      rw [hb]
      field_simp
      ring
    rcases ht'.lt_or_eq with hlt | heq
    · have hw : 0 < (4 - ((a : ℝ) + d) ^ 2) / (4 * c ^ 2) := div_pos (by linarith) (by positivity)
      refine ⟨at' ((a - d) / (2 * c)) _ hw, (key _ _ hw).trans_lt ?_⟩
      rw [e, show c * ((4 - ((a : ℝ) + d) ^ 2) / (4 * c ^ 2)) - (4 - ((a : ℝ) + d) ^ 2) / (4 * c) = 0 by field_simp; ring]
      simpa using hε
    · have hw : 0 < ε / (2 * (c : ℝ) ^ 2) := by positivity
      refine ⟨at' ((a - d) / (2 * c)) _ hw, (key _ _ hw).trans_lt ?_⟩
      rw [e, heq, sub_self, zero_div, sub_zero, mul_pow, div_lt_iff₀ hw, pow_two (ε / _), ← mul_assoc]
      refine mul_lt_mul_of_pos_right ?_ hw
      rw [show (c : ℝ) ^ 2 * (ε / (2 * c ^ 2)) = ε / 2 by field_simp]
      linarith

/-- A flux that turns the table over with the trace `0` is a mirror: it leaves some shape where it is. -/
theorem turn_small {a b c d : ℤ} (h : a * d - b * c = 1) (ht : d - a = 0) {ε : ℝ} (hε : 0 < ε) : ∃ z : ℍ, dist z (J • rho (gl a b c d h) z) ^ 2 < ε := by
  obtain rfl : d = a := by linarith
  have hdet : (d : ℝ) * d - b * c = 1 := by exact_mod_cast h
  have key : ∀ (x w : ℝ) (hw : 0 < w), c * (x ^ 2 + w) + (d + d) * x + b = 0 → dist (at' x w hw) (J • rho (gl d b c d h) (at' x w hw)) ^ 2 < ε := fun x w hw h0 => by
    have h1 := dist_sq_le (cosh_turn h (at' x w hw))
    rw [at'_re, at'_im, h0, sub_self] at h1
    refine h1.trans_lt ?_
    simpa using hε
  by_cases hc : c = 0
  · subst hc
    have hd : (d : ℝ) ≠ 0 := fun h0 => by rw [h0] at hdet; norm_num at hdet
    exact ⟨_, key (-b / (2 * d)) 1 one_pos (by push_cast; field_simp; ring)⟩
  · have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    refine ⟨_, key (-d / c) (1 / (c : ℝ) ^ 2) (by positivity) ?_⟩
    field_simp
    linear_combination -hdet

/-- **A flux either has no floor above `0`, or it moves every shape by at least `2 log φ`.** -/
theorem floor_or_unit (g : W) : (∀ ε : ℝ, 0 < ε → ∃ z : ℍ, dist z (g • z) ^ 2 < ε) ∨ ∀ z : ℍ, 2 * Real.log Real.goldenRatio ≤ dist z (g • z) := by
  obtain ⟨A, hA⟩ := g.2
  have hg : ∀ z : ℍ, g • z = rho A z := fun z => by rw [W_smul, ← hA]
  simp only [hg]
  rcases det_cases A with hd | hd
  · obtain ⟨a, b, c, d, h, rfl⟩ := exists_gl hd
    by_cases ht : (a + d) ^ 2 ≤ 4
    · exact Or.inl fun ε hε => keep_small h ht hε
    · refine Or.inr fun z => unit_le ?_
      have h5 : (5 : ℝ) ≤ ((a : ℝ) + d) ^ 2 := by exact_mod_cast (by omega : 5 ≤ (a + d) ^ 2)
      have hy : 0 < z.im ^ 2 := pow_pos z.im_pos 2
      rw [cosh_keep, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (c * (z.re ^ 2 + z.im ^ 2) + (d - a) * z.re - b), mul_le_mul_of_nonneg_right h5 hy.le]
  · have hJ : ∀ z : ℍ, rho A z = J • rho (JZ * A) z := fun z => by rw [rho_of_det_neg hd, rho_of_det_one (det_JZ_mul' hd)]
    simp only [hJ]
    obtain ⟨a, b, c, d, h, e⟩ := exists_gl (det_JZ_mul' hd)
    rw [e]
    by_cases ht : d - a = 0
    · exact Or.inl fun ε hε => turn_small h ht hε
    · refine Or.inr fun z => unit_le ?_
      have h1 : (1 : ℝ) ≤ ((d : ℝ) - a) ^ 2 := by exact_mod_cast (by have := sq_pos_of_ne_zero ht; omega : 1 ≤ (d - a) ^ 2)
      have hy : 0 < z.im ^ 2 := pow_pos z.im_pos 2
      rw [cosh_turn, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (c * (z.re ^ 2 + z.im ^ 2) + (a + d) * z.re + b), mul_le_mul_of_nonneg_right h1 hy.le]

/-- **The same for the ring**: either it can let go of its flux, down to nothing, or it costs at least what one half loop costs. -/
theorem cost_or_unit (ℓ : Fin (n + 1) → W) :
    (∀ ε : ℝ, 0 < ε → ∃ y : Fin (n + 1) → ℍ, couplingLink ℓ y < ε) ∨ ∀ y : Fin (n + 1) → ℍ, (2 * Real.log Real.goldenRatio) ^ 2 / (n + 1) ≤ couplingLink ℓ y := by
  have hl : 0 ≤ 2 * Real.log Real.goldenRatio := mul_nonneg two_pos.le (Real.log_nonneg Real.one_lt_goldenRatio.le)
  refine (floor_or_unit (flux ℓ)).imp (fun h ε hε => ?_) fun h y => (div_le_div_of_nonneg_right (pow_le_pow_left₀ hl (h (y 0)) 2) (by positivity)).trans (cost_ge ℓ y)
  obtain ⟨z, hz⟩ := h ε hε
  obtain ⟨y, -, hy⟩ := (flux_cost ℓ z).1
  refine ⟨y, ?_⟩
  rw [hy]
  exact (div_le_self (sq_nonneg _) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])).trans_lt hz

/-- **The half loop is the unit.** Over all the fluxes a ring of `N = n + 1` springs can carry, the least positive floor is `(2 log φ)²/N`, that of one half loop. -/
theorem half_is_unit (n : ℕ) :
    (∀ ℓ : Fin (n + 1) → W, flux ℓ = half → IsLeast {E | ∃ y : Fin (n + 1) → ℍ, couplingLink ℓ y = E} ((2 * Real.log Real.goldenRatio) ^ 2 / (n + 1))) ∧
      IsLeast {F : ℝ | 0 < F ∧ ∃ ℓ : Fin (n + 1) → W, IsGLB {E | ∃ y : Fin (n + 1) → ℍ, couplingLink ℓ y = E} F} ((2 * Real.log Real.goldenRatio) ^ 2 / (n + 1)) := by
  have h1 : ∀ ℓ : Fin (n + 1) → W, flux ℓ = half → IsLeast {E | ∃ y : Fin (n + 1) → ℍ, couplingLink ℓ y = E} ((2 * Real.log Real.goldenRatio) ^ 2 / (n + 1)) := fun ℓ hℓ => by
    have h := half_loop_cost (r := 1) (hℓ.trans (pow_one half).symm)
    rwa [Nat.cast_one, mul_one] at h
  refine ⟨h1, ⟨?_, ?_⟩, ?_⟩
  · have := Real.log_pos Real.one_lt_goldenRatio
    positivity
  · obtain ⟨ℓ, hℓ⟩ := exists_links n half
    exact ⟨ℓ, (h1 ℓ hℓ).isGLB⟩
  · rintro F ⟨hF, ℓ, hG⟩
    rcases cost_or_unit ℓ with h | h
    · obtain ⟨y, hy⟩ := h F hF
      exact absurd (hG.1 ⟨y, rfl⟩) (not_le.2 hy)
    · exact hG.2 (by rintro _ ⟨y, rfl⟩; exact h y)

end RH.RingFlux
