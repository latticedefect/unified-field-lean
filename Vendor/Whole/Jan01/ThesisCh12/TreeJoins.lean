import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec29.TorsionBounce.TorsionBounce
import Vendor.Whole.Dec30.ShannonGravity.FlipIsJ
import Vendor.Whole.Dec30.ShannonGravity.LatticeStiffness
import Vendor.Whole.Dec25.HoleQuasicrystal.HoleQuasicrystal
import Vendor.Whole.Jan01.ThesisCh12.Bounce
import Vendor.Whole.Jan01.ThesisCh12.KreinGas
import Vendor.Whole.Jan01.ThesisCh12.FieldEq
import Vendor.Whole.Dec30.ThesisDirac.NearSites
import Vendor.Whole.Nov17.YmGapNewer.ErgoHecke
import Vendor.Whole.Dec31.ThesisCh4.H4Items
import Vendor.Whole.Jan01.FrictionJoin.EveryLevel

/-!
# Thesis chapter 12 (September text): the open items, joined to what the tree already has

Tom, 2027-01-01: "we have this … search, we have stiffness", "and the Frobenius swap". The four items left open (68, 123, 157,
177) and the bounce of §12.1.6–6b, read against the tree:

* **The bounce is `Dec29/TorsionBounce`** (Tom 12-29, "Bounce and Ricci. Add those two as modules"): with `C = 8πG/3` the
  chapter's `V(t) = S/M + (9/4)CMt²` is `RH.TorsionBounce.vol` (`bounce_is_torsion`), and the curvature at the turn
  `9CM²/S` is `9/Δ` with the tree's cell `Δ = 3S/(8πGM²)`, the scalar curvature of its metric at `0` (`curvature_is_cell`).
* **Item 123, the source and the floor** (`floor_from_spin`): with Popławski's coefficient `S = 8πGn²/32` (the chapter's ECKS
  law, `RH.ThesisCh12.Bounce.ecks_coefficient`) and spin-½ dust `M = mn`, the tree's `cell_spinFluid` gives `Δ = 3/(32m²)` and
  the curvature at the turn is `96m²`: **the number density `n₀` and Newton's constant drop out**. The chapter's missing `n₀` is
  not needed; the floor and the curvature cap are fixed by the particle's mass alone, and the family is bounded.
* **Item 68, the chiral generator is the flip** (`chiral_is_flip`): the chapter's `J_g = (0, −1; 1, 0)` is the tree's modular
  flip `RH.HalfTurns.crossM`, which is `−i·2J` for the qubit spin `J` (`RH.FlipIsJ.flip_is_J`) and exchanges the two horizons of
  a hole (`RH.HoleComplexTime.flip_swaps_horizons`): the Frobenius swap of the two sheets. So `[B|_{V_g}, J_g] ≠ 0` says the
  golden block does not commute with the flip that swaps the horizons.
* **Item 68, the spin-sector square is the lattice's coupling** (`shear_square_is_coupling`, `equal_spin_is_rest`): for three
  spins placed on the squeeze axis of the table, `z_i = i e^{J_i}`, the tree's lattice coupling `RH.GravityLaw.ManyPoints.coupling`
  on a ring of three is `Σ_{i<j}(J_i − J_j)²`, so `V_⊥ = (κ/6)·coupling`, and it vanishes exactly on the equal-spin line; moving one
  point by a squeeze costs the stiffness `2` (`RH.LatticeStiffness.squeeze_stiffness`). The square and its kernel are the lattice's
  own springs; `κ` is the coupling `ε` of `RH.StiffLattice`.
* **Item 177, a window** (`golden_window`): the tree's cut-and-project is `RH.HoleQuasicrystal`: the golden winding
  `t ↦ (wt, φwt)` on the torus, accepted at the times it enters a neighbourhood `U` of `0` (the window), which recur at every
  scale (`returns`), and whose inflation by `φ` is the cat map (`golden_every_scale`).
* **Item 157, the transport coefficients from the graph** (`relax_is_site_flow`, `gradient_from_roads`): the tree's
  `Dec30/ThesisDirac` (Tom 12-30, "starting from chapter 12's gradient terms") derives both from the Ricci step on the network.
  The phase law `ṗ_r = −M_p p_r(ζ_r − ζ̄)` is the start of the flow with matter, `RH.ThesisDirac.site_flow`, with `ζ = κ + m`
  (curvature plus matter on each road) and `M_p = 1` per unit of flow time; it rests exactly when `ζ` is one number on the roads
  in use (`site_still`), chemical equilibrium; its work is `−Var_p(ζ)` (`RH.ThesisCh12.FieldEq.relax_work`). The gradient penalty
  is the relative entropy between neighbouring networks, `t²/2·Var_p(a − b)` (`entropy_is_gradient`): `K_e = K/w_e` in the metric
  of the road weights. The vortex source `Σ∇ζ_a × ∇Φ_a` round a closed way is the area cut out in the planes `(ζ_a, Φ_a)`
  (`RH.ThesisDirac.push_is_area`). Left: the viscosity `ν`, which the network does not fix.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh12.TreeJoins

open Real

/-! ## The bounce -/

/-- **The chapter's bounce volume is the tree's**: `S/M + (9/4)(8πG/3)Mt² = S/M + 6πGMt²`. -/
theorem bounce_is_torsion (G M S t : ℝ) :
    RH.ThesisCh12.Bounce.vol (8 * π * G / 3) M S t = RH.TorsionBounce.vol G M S t := by
  unfold RH.ThesisCh12.Bounce.vol RH.TorsionBounce.vol; ring

/-- **The curvature at the turn is the tree's cell**: `9CM²/S = 9/Δ = R(0)` of the tree's metric. -/
theorem curvature_is_cell {G M S : ℝ} (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) :
    9 * (8 * π * G / 3) * M ^ 2 / S = 9 / RH.TorsionBounce.cell G M S ∧
      RH.TorsionBounce.scalar G M S 0 = 9 / RH.TorsionBounce.cell G M S := by
  refine ⟨?_, RH.TorsionBounce.scalar_zero hG hM hS⟩
  have := pi_pos
  unfold RH.TorsionBounce.cell; field_simp <;> ring

/-- **The floor from the spin fluid**: with `S = 8πGn²/32` and `M = mn`, `Δ = 3/(32m²)` and `R(0) = 96m²`, whatever `n` and `G`. -/
theorem floor_from_spin {G m n : ℝ} (hG : 0 < G) (hm : 0 < m) (hn : 0 < n) :
    RH.TorsionBounce.cell G (m * n) (8 * π * G * n ^ 2 / 32) = 3 / (32 * m ^ 2) ∧
      RH.TorsionBounce.scalar G (m * n) (8 * π * G * n ^ 2 / 32) 0 = 96 * m ^ 2 := by
  have hc := RH.TorsionBounce.cell_spinFluid (G := G) hG hm hn
  have hS : 0 < 8 * π * G * n ^ 2 / 32 := by have := pi_pos; positivity
  refine ⟨hc, ?_⟩
  rw [RH.TorsionBounce.scalar_zero hG (mul_pos hm hn) hS, hc]
  field_simp; ring

/-! ## The flip -/

/-- **The chiral generator is the flip**: `J_g` is the tree's `crossM`, which is `−i·2J` for the qubit spin `J`. -/
theorem chiral_is_flip :
    RH.ThesisCh12.KreinGas.Jg.map (fun r : ℝ => (r : ℂ)) = RH.HalfTurns.crossM ∧
      RH.HalfTurns.crossM = -Complex.I • ((2 : ℂ) • RH.FlipIsJ.J) := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [RH.ThesisCh12.KreinGas.Jg, RH.HalfTurns.crossM]
  · rw [RH.HalfTurns.crossM]; exact RH.FlipIsJ.flip_is_J

/-! ## The spin-sector square -/

/-- Three spins on the squeeze axis of the table. -/
def axisPts (J : Fin 3 → ℝ) : Fin 3 → UpperHalfPlane := fun i => RH.HalphenFlow.iy (Real.exp (J i)) (Real.exp_pos _)

theorem gap_axis (J : Fin 3 → ℝ) (i : Fin 3) :
    RH.GravityLaw.ManyPoints.gap i (axisPts J) ^ 2 = (J i - J (finRotate 3 i)) ^ 2 := by
  unfold RH.GravityLaw.ManyPoints.gap axisPts
  rw [UpperHalfPlane.dist_of_re_eq (by simp [RH.HalphenFlow.iy])]
  have e : ∀ x : ℝ, (RH.HalphenFlow.iy (Real.exp x) (Real.exp_pos _)).im = Real.exp x := fun x => by
    show (Complex.I * ((Real.exp x : ℝ) : ℂ)).im = Real.exp x
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [e, e, Real.log_exp, Real.log_exp, Real.dist_eq, sq_abs]

/-- **The shear square is the lattice coupling on three points**: `coupling = Σ_{i<j}(J_i − J_j)²`, so `V_⊥ = (κ/6)·coupling`. -/
theorem shear_square_is_coupling (J : Fin 3 → ℝ) (κ : ℝ) :
    RH.GravityLaw.ManyPoints.coupling (axisPts J) = (J 0 - J 1) ^ 2 + (J 0 - J 2) ^ 2 + (J 1 - J 2) ^ 2 ∧
      κ / 6 * RH.GravityLaw.ManyPoints.coupling (axisPts J) =
        κ / 2 * ((J 0 ^ 2 + J 1 ^ 2 + J 2 ^ 2) - (J 0 + J 1 + J 2) ^ 2 / 3) := by
  have h0 : (finRotate 3) 0 = 1 := by decide
  have h1 : (finRotate 3) 1 = 2 := by decide
  have h2 : (finRotate 3) 2 = 0 := by decide
  have hc : RH.GravityLaw.ManyPoints.coupling (axisPts J) = (J 0 - J 1) ^ 2 + (J 0 - J 2) ^ 2 + (J 1 - J 2) ^ 2 := by
    unfold RH.GravityLaw.ManyPoints.coupling
    rw [Fin.sum_univ_three, gap_axis, gap_axis, gap_axis, h0, h1, h2]; ring
  exact ⟨hc, by rw [hc]; ring⟩

/-- **The square vanishes exactly on the equal-spin line**, where the three points are one shape. -/
theorem equal_spin_is_rest (J : Fin 3 → ℝ) :
    RH.GravityLaw.ManyPoints.coupling (axisPts J) = 0 ↔ J 0 = J 1 ∧ J 1 = J 2 := by
  rw [(shear_square_is_coupling J 1).1]
  constructor
  · intro h
    have a := sq_nonneg (J 0 - J 1); have b := sq_nonneg (J 0 - J 2); have c := sq_nonneg (J 1 - J 2)
    have e1 : (J 0 - J 1) ^ 2 = 0 := by linarith
    have e3 : (J 1 - J 2) ^ 2 = 0 := by linarith
    exact ⟨by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp e1], by
      nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp e3]⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]; ring

/-! ## A window -/

/-- **The tree's window**: a golden winding enters every neighbourhood `U` of `0` after every time (`returns`), and its
inflation by `φⁿ` is the `n`-th power of the cat map (`golden_every_scale`). -/
theorem golden_window (w : ℝ) {U : Set (Fin 2 → RH.HoleQuasicrystal.Circ)} (hU : U ∈ nhds 0) (T : ℕ) (t : ℝ) (k : ℕ) :
    (∃ s : ℝ, (T : ℝ) ≤ s ∧ RH.HoleQuasicrystal.spiral ![w, goldenRatio * w] s ∈ U) ∧
      RH.HoleQuasicrystal.spiral ![w, goldenRatio * w] (goldenRatio ^ k * t) =
        RH.HoleQuasicrystal.cat^[k] (RH.HoleQuasicrystal.spiral ![w, goldenRatio * w] t) :=
  ⟨RH.HoleQuasicrystal.returns _ hU T, RH.HoleQuasicrystal.golden_every_scale w t k⟩

/-! ## The transport coefficients from the network -/

/-- **The phase relaxation is the Ricci flow's start**: `d/dh siteLaw = −1 · p_e(ζ_e − ζ̄)` at `h = 0`, `ζ = κ + m`: the chapter's
`D_t p_r = −M_p p_r(ζ_r − ζ̄)` with `M_p = 1`; and its work is `−Var_p(ζ)`. -/
theorem relax_is_site_flow {E : Type*} [Fintype E] (κ m p : E → ℝ) (hs : ∑ e, p e = 1) (e : E) :
    HasDerivAt (fun h => RH.ThesisDirac.siteLaw h κ m p e)
        (-1 * p e * ((κ e + m e) - ∑ f, p f * (κ f + m f))) 0 ∧
      ∑ r, (κ r + m r) * (-1 * p r * ((κ r + m r) - ∑ f, p f * (κ f + m f))) =
        -1 * ∑ r, p r * ((κ r + m r) - ∑ f, p f * (κ f + m f)) ^ 2 := by
  refine ⟨(RH.ThesisDirac.site_flow hs e).congr_deriv ?_, ?_⟩
  · rw [show (∑ f, (κ f + m f) * p f) = ∑ f, p f * (κ f + m f) from Finset.sum_congr rfl fun f _ => mul_comm _ _]; ring
  · exact RH.ThesisCh12.FieldEq.relax_work Finset.univ p (fun r => κ r + m r) 1 hs

/-- **The gradient penalty from the roads**: the entropy between neighbouring networks is `t²/2·Var_p(a − b)`. -/
theorem gradient_from_roads {E : Type*} [Fintype E] (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) (a b : E → ℝ) :
    Filter.Tendsto (fun t : ℝ => RH.ChemicalPotential.relEnt (RH.ThesisDirac.bentLaw p fun e => t * a e)
        (RH.ThesisDirac.bentLaw p fun e => t * b e) / t ^ 2) (nhdsWithin 0 {0}ᶜ)
      (nhds ((∑ e, (a e - b e) ^ 2 * p e - (∑ e, (a e - b e) * p e) ^ 2) / 2)) :=
  RH.ThesisDirac.entropy_is_gradient hp hs a b

/-! ## The golden rate is the Kerr angular potential (item 68) -/

/-- **At the golden rung `q = φ^{2n}` the horizon's angular velocity, in units of its diameter, is `2/(φⁿ + φ⁻ⁿ)`**
(`ErgoHecke.contraction_eq_rotation`: it is the Hecke walk's contraction `2√q/(q + 1)`); at the first rung it is `2/√5`, so
`r₊Ω_H` times the gap `1/φ + φ = √5` between the two golden modes, the coefficient of `[B|_{V_g}, J_g] = −√5σ_x`, is `1`. -/
theorem golden_rate_is_kerr (n : ℕ) :
    2 * ErgoHecke.rPlus (goldenRatio ^ (2 * n)) * ErgoHecke.omega (goldenRatio ^ (2 * n)) (ErgoHecke.rPlus (goldenRatio ^ (2 * n))) =
        2 / (goldenRatio ^ n + goldenRatio⁻¹ ^ n) ∧
      ErgoHecke.rPlus (goldenRatio ^ 2) * ErgoHecke.omega (goldenRatio ^ 2) (ErgoHecke.rPlus (goldenRatio ^ 2)) *
        (goldenRatio⁻¹ + goldenRatio) = 1 ∧ goldenRatio⁻¹ + goldenRatio = Real.sqrt 5 := by
  have hφ := goldenRatio_pos
  have key : ∀ n : ℕ, 2 * ErgoHecke.rPlus (goldenRatio ^ (2 * n)) *
      ErgoHecke.omega (goldenRatio ^ (2 * n)) (ErgoHecke.rPlus (goldenRatio ^ (2 * n))) =
        2 / (goldenRatio ^ n + goldenRatio⁻¹ ^ n) := fun n => by
    have hq : 0 < goldenRatio ^ (2 * n) := pow_pos hφ _
    rw [← ErgoHecke.contraction_eq_rotation hq]
    have hs : √(goldenRatio ^ (2 * n)) = goldenRatio ^ n := by
      rw [pow_mul', Real.sqrt_sq (pow_nonneg hφ.le _)]
    rw [hs, inv_pow]
    have hn : 0 < goldenRatio ^ n := pow_pos hφ n
    field_simp
    ring
  have hsum : goldenRatio⁻¹ + goldenRatio = Real.sqrt 5 := by
    rw [inv_goldenRatio, goldenConj, goldenRatio]; ring
  refine ⟨key n, ?_, hsum⟩
  have k1 := key 1
  simp only [mul_one, pow_one] at k1
  have h5 : 0 < goldenRatio⁻¹ + goldenRatio := by have := inv_pos.mpr hφ; linarith
  calc ErgoHecke.rPlus (goldenRatio ^ 2) * ErgoHecke.omega (goldenRatio ^ 2) (ErgoHecke.rPlus (goldenRatio ^ 2)) *
        (goldenRatio⁻¹ + goldenRatio)
      = (2 * ErgoHecke.rPlus (goldenRatio ^ 2) * ErgoHecke.omega (goldenRatio ^ 2) (ErgoHecke.rPlus (goldenRatio ^ 2))) / 2 *
        (goldenRatio⁻¹ + goldenRatio) := by ring
    _ = 1 := by rw [k1, add_comm goldenRatio]; field_simp

/-! ## The particle of the Planck cell (item 123) -/

/-- **If the floor is the Planck cell** (`Δ = 1/m_Pl²`) and `m_Pl = m_e φ^{107}√(27/25)`, the spin-fluid particle has
`m² = (3/32)m_Pl² = (81/800) m_e² φ^{214}`: the cell fixes the one mass left (`cell_spinFluid`). Speculative as a value. -/
theorem planck_cell_mass {m mPl me : ℝ} (hm : 0 < m) (hP : 0 < mPl) (hcell : 3 / (32 * m ^ 2) = 1 / mPl ^ 2)
    (hPl : mPl = me * goldenRatio ^ 107 * Real.sqrt (27 / 25)) :
    m ^ 2 = 3 / 32 * mPl ^ 2 ∧ m ^ 2 = 81 / 800 * me ^ 2 * goldenRatio ^ 214 := by
  have h1 : m ^ 2 = 3 / 32 * mPl ^ 2 := by
    have hm2 : m ^ 2 ≠ 0 := by positivity
    have hP2 : mPl ^ 2 ≠ 0 := by positivity
    field_simp at hcell; linarith
  refine ⟨h1, ?_⟩
  rw [h1, hPl, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul]; ring

/-! ## The window and the neighbour rule (item 177) -/

/-- **An exact window and neighbour rule for the `E₈ → H₄` stencil**: the perpendicular window `⟨v, Gv⟩ = 0` accepts one
Elser–Sloane shell, `120` roots (`RH.ThesisCh4.H4.two_shells`), and from every accepted root the accepted neighbours at
inner product `1` number `32`, those across `24` (`shell_incidence`): the same rule at every root. -/
theorem window_rule :
    RH.Connect.E8Fold.roots.countP (fun v => decide (RH.ThesisCh4.H4.shell v = 0)) = 120 ∧
      ∀ v ∈ RH.Connect.E8Fold.roots, RH.ThesisCh4.H4.inc v true 1 = 32 ∧ RH.ThesisCh4.H4.inc v false 1 = 24 := by
  obtain ⟨-, h120, -⟩ := RH.ThesisCh4.H4.two_shells
  refine ⟨h120, fun v hv => ?_⟩
  obtain ⟨-, h⟩ := RH.ThesisCh4.H4.shell_incidence
  obtain ⟨h1, h2⟩ := h v hv
  simp only [Prod.mk.injEq] at h1 h2
  exact ⟨h1.2.2.2.1, h2.2.2⟩

/-! ## The viscosity (item 157) -/

/-- **The viscosity of the golden modes at 167**: with `q = 2` the factor `(q + 1)/(q + 1 − λ)` of
`RH.Friction.family_eigen` is `3/(3 + φ)` at `λ = −φ` and `3/(4 − φ)` at `λ = 1/φ`; their product is `9/11`, their sum `21/11`;
both lie in Ramanujan's band `[3/(√2 + 1)², 3/(√2 − 1)²]` of `RH.Friction.viscosity_every_level_free`. -/
theorem golden_viscosity :
    3 / (3 + goldenRatio) * (3 / (3 - goldenRatio⁻¹)) = 9 / 11 ∧
      3 / (3 + goldenRatio) + 3 / (3 - goldenRatio⁻¹) = 21 / 11 ∧
      3 / (Real.sqrt 2 + 1) ^ 2 ≤ 3 / (3 + goldenRatio) ∧ 3 / (3 - goldenRatio⁻¹) ≤ 3 / (Real.sqrt 2 - 1) ^ 2 := by
  have hs := goldenRatio_sq
  have e : 3 - goldenRatio⁻¹ = 4 - goldenRatio := by rw [inv_goldenRatio, goldenConj, goldenRatio]; ring
  have hφ1 : 1 < goldenRatio := one_lt_goldenRatio
  have hφ2 : goldenRatio < 2 := by nlinarith
  have h11 : (3 + goldenRatio) * (4 - goldenRatio) = 11 := by nlinarith
  have ha : (0 : ℝ) < 3 + goldenRatio := by linarith
  have hb : (0 : ℝ) < 4 - goldenRatio := by linarith
  have r2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have r21 : 1 < Real.sqrt 2 := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have r22 : Real.sqrt 2 < 1.5 := by nlinarith [Real.sqrt_nonneg 2]
  rw [e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_mul_div_comm, h11]; norm_num
  · rw [div_add_div _ _ ha.ne' hb.ne', h11]; ring_nf
  · apply div_le_div_of_nonneg_left (by norm_num) ha; nlinarith
  · apply div_le_div_of_nonneg_left (by norm_num) (by nlinarith); nlinarith

end RH.ThesisCh12.TreeJoins
