import Vendor.Whole.Dec26.GeneratorSquare.AnyFamily
import Vendor.Whole.Dec25.ColeyProblems.RamanujanBianchi
import Vendor.Whole.Dec28.FreeBoundary.EpochsNotFree
import Vendor.Whole.Dec28.GhostField.GhostField
import Vendor.Whole.Dec24.PlaneJoins.HoleStep
import Vendor.Whole.Dec28.VeiledTable.VeiledTable
import Vendor.Whole.Dec29.EraKnot.EraKnot
import Vendor.Whole.Dec29.HeckeUnfolded.Flow
import Vendor.Whole.Dec29.GLnWaves.Join
import Vendor.Whole.Dec29.LightMass.LightMass
import Vendor.Whole.Dec30.OpenEnd.Resonances167
import Vendor.Whole.Dec29.DiracHands.HandFloor
import Vendor.Whole.Dec30.HoleStretch.Opening
import Vendor.Whole.Dec25.HoleComplexTime.Temperature
import Vendor.Whole.Dec30.LightTravel.WaveJoin
import Vendor.Whole.Dec26.QUE.LocalKernel

/-!
# Nine folders that no other folder used, each joined to another body of work

Tom, 2026-12-30: "what are the 6 sorries or things not connected", "can't we close and linnk thises".

Each theorem below uses a theorem of one of these folders (not only its definitions) together with a theorem of another
folder, and says something neither says alone.

* `hecke_lap`, `hecke_energy`, `hecke_wheelerDeWitt` (GeneratorSquare with ColeyProblems and BilliardBound): the Hecke
  operators commute with the generator of the Wheeler–DeWitt evolution, domains included, so by `generator_sq_all` with
  the closed Laplacian of the table with its walls; they carry the domain of `Δ` into itself, so they carry finite-energy
  Wheeler–DeWitt solutions to Wheeler–DeWitt solutions.
* `vacuum_free_iff_flat` (FreeBoundary with GravityLaw's Kasner): a power-law universe is a vacuum solution satisfying
  Turok's free boundary condition exactly when it is flat space.
* `kneser_plane_krein`, `kneser_krein_unitary`, `kneser_born` (GhostField with PlaneJoins): **thin.** The boost of a
  Kneser step, `diag(1/p, p)`, keeps the Krein form `2ΩΥ` of one mode and is Krein-unitary for the ghost parity, so
  Bateman and Turok's Born rule holds across it. Nothing more is claimed.
* `veiled_three_cycle`, `veiled_m2_same_map` (VeiledTable with EraKnot): the three-bounce map of Hartnoll and Zhiboedov's
  M2 window has exactly one fixed point, `(1 + √3)/2`; this closed orbit of the billiard is EraKnot's cycle with eras of
  two and one epochs, around which the lattice discriminant runs once.
* `heckeU_wave_bounds` (HeckeUnfolded with ColeyProblems and GLnWaves): on a one-point Hecke wave state the unfolded
  `T_p` acts by `λ_p`, strictly below its cover bound `p + 1`; under constantterm/gln's named statements `EigenformSource`
  and `MaassCoefficients` it is at most `2√p`.
* `photon_weight`, `green_photon_split` (LightMass with OpenEnd's Resonances167 and GapSurvival): the photon's weight in
  the spectral measure of the opened 167 network at a cell is the cell's mass share `m_c/83`, which Resonances167 lists
  as read off but not proved.
* `cheapest_charge_window`, `cheapest_charge_tendsto` (DiracHands with FractalFabric): the cheapest clog's charge lies
  between `2π² − ε` and twice its price, which is below `2π²`; so it tends to `2π²` from below.
* `kerr_one_unstable` (HoleStretch with KerrComplexTime and HoleComplexTime): every sub-extremal Kerr hole, read as the
  Myers–Perry hole with one spin, has exactly one unstable direction, by the crossing engine.
* `kinv_zero_light` (LightTravel with QUE): the diagonal value of every point-pair kernel of the modular table is the
  sine transform of the averaged light of one era of a Bianchi IX universe.
-/

set_option autoImplicit false

-- `GeneratorSquare`, `HeckeUnfolded` and `QUE` see grh-compact's port, which makes `Classical.decEq` a global instance.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.TreeStitch.LinksGravity

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

/-! ## 1. GeneratorSquare: the Hecke operators commute with the closed Laplacian -/

section generator

open RH.GravityLaw.Evolution (WaveFamily)

/-- On a family of waves, `T_p` multiplies the `j`-th coefficient by `λ_j(p)`: `T_p` is symmetric and the eigenvalues are
real. -/
theorem repr_HopK {F : WaveFamily} (p : ℕ) [Fact p.Prime] (x : F.space) (j : ℕ) :
    F.basis.repr (RH.ColeyProblems.BianchiNine.HopK F p x) j = F.lam j p * F.basis.repr x j := by
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, Submodule.coe_inner, Submodule.coe_inner]
  have h1 : ((RH.ColeyProblems.BianchiNine.HopK F p x : F.space) : RH.BilliardBound.H) =
      RH.BilliardBound.Hop p (x : RH.BilliardBound.H) := rfl
  rw [h1, ← RH.BilliardBound.Hop_symm]
  have h2 : RH.BilliardBound.Hop p ((F.basis j : F.space) : RH.BilliardBound.H) =
      ((RH.ColeyProblems.BianchiNine.HopK F p (F.basis j) : F.space) : RH.BilliardBound.H) := rfl
  rw [h2, F.basis_apply, RH.ColeyProblems.BianchiNine.HopK_unitVec, Submodule.coe_smul, inner_smul_left,
    Complex.conj_eq_iff_im.2 ((F.wave j).lam_real Fact.out)]

/-- **`T_p` commutes with the generator of the evolution**, domain included: it carries the domain of `energy` into itself
and `energy (T_p x) = T_p (energy x)`. -/
theorem hecke_energy {F : WaveFamily} (p : ℕ) [Fact p.Prime] {x : F.space} (hx : x ∈ F.energy.domain) :
    ∃ h : RH.ColeyProblems.BianchiNine.HopK F p x ∈ F.energy.domain,
      F.energy ⟨_, h⟩ = RH.ColeyProblems.BianchiNine.HopK F p (F.energy ⟨x, hx⟩) := by
  have e := RH.GravityLaw.Evolution.repr_gen F.basis F.γ ⟨x, hx⟩
  exact RH.GravityLaw.Evolution.gen_of_coef F.basis F.γ (f := RH.ColeyProblems.BianchiNine.HopK F p x)
    (g := RH.ColeyProblems.BianchiNine.HopK F p (F.energy ⟨x, hx⟩)) fun j => by
      rw [repr_HopK, repr_HopK]
      have ej : F.basis.repr (F.energy ⟨x, hx⟩) j = F.γ j * F.basis.repr x j := e j
      rw [ej]
      ring

/-- **The Hecke operators commute with the closed Laplacian of the table**, domains included. GeneratorSquare's
`generator_sq_all` (the closed Laplacian with walls is `energy² + ¼`) joined to ColeyProblems' Hecke operators on the
closed span of the waves: if `(x, y)` is in the graph of `Δ`, so is `(T_p x, T_p y)`. -/
theorem hecke_lap {F : WaveFamily} (hF : F.space = ⊤) (p : ℕ) [Fact p.Prime] (x y : F.space)
    (h : ((x : RH.BilliardBound.H), (y : RH.BilliardBound.H)) ∈ RH.GravityLaw.WaveBasis.lapOp.closure.graph) :
    (((RH.ColeyProblems.BianchiNine.HopK F p x : F.space) : RH.BilliardBound.H),
      ((RH.ColeyProblems.BianchiNine.HopK F p y : F.space) : RH.BilliardBound.H)) ∈
        RH.GravityLaw.WaveBasis.lapOp.closure.graph := by
  obtain ⟨h1, h2, e⟩ := (RH.GravityLaw.Root.generator_sq_all hF x y).1 h
  obtain ⟨k1, e1⟩ := hecke_energy p h1
  obtain ⟨k2, e2⟩ := hecke_energy p h2
  have k3 : F.energy ⟨_, k1⟩ ∈ F.energy.domain := by
    rw [e1]
    exact k2
  have e3 : F.energy ⟨_, k3⟩ = RH.ColeyProblems.BianchiNine.HopK F p (F.energy ⟨_, h2⟩) := by
    have q : (⟨F.energy ⟨_, k1⟩, k3⟩ : F.energy.domain) =
        ⟨RH.ColeyProblems.BianchiNine.HopK F p (F.energy ⟨x, h1⟩), k2⟩ := Subtype.ext e1
    rw [q]
    exact e2
  have key : F.energy ⟨_, k3⟩ + (1 / 4 : ℂ) • RH.ColeyProblems.BianchiNine.HopK F p x =
      RH.ColeyProblems.BianchiNine.HopK F p y := by
    rw [e3, ← e, map_add, map_smul]
  exact (RH.GravityLaw.Root.generator_sq_all hF _ _).2 ⟨k1, k3, key⟩

/-- **`T_p` carries Wheeler–DeWitt solutions to Wheeler–DeWitt solutions.** For every state `f` in the domain of the closed
Laplacian, `T_p f` is in it too, and the evolution of `T_p f` is `T_p` of the evolution of `f`; so
`RH.GravityLaw.Root.wheelerDeWitt_all` applies to `T_p f`: `(∂_τ² + Δ − ¼) U(τ) T_p f = 0`. -/
theorem hecke_wheelerDeWitt {F : WaveFamily} (hF : F.space = ⊤) (p : ℕ) [Fact p.Prime] (f : F.space)
    (hf : (f : RH.BilliardBound.H) ∈ RH.GravityLaw.WaveBasis.lapOp.closure.domain) (τ : ℝ) :
    ((RH.ColeyProblems.BianchiNine.HopK F p f : F.space) : RH.BilliardBound.H) ∈
        RH.GravityLaw.WaveBasis.lapOp.closure.domain ∧
      F.U τ (RH.ColeyProblems.BianchiNine.HopK F p f) = RH.ColeyProblems.BianchiNine.HopK F p (F.U τ f) := by
  have hg := RH.GravityLaw.WaveBasis.lapOp.closure.mem_graph ⟨f, hf⟩
  have hl := hecke_lap hF p f ⟨RH.GravityLaw.WaveBasis.lapOp.closure ⟨f, hf⟩, RH.GravityLaw.Root.mem_top hF _⟩ hg
  exact ⟨LinearPMap.mem_domain_of_mem_graph hl, (RH.ColeyProblems.BianchiNine.HopK_U F p τ f).symm⟩

end generator

/-! ## 2. FreeBoundary: vacuum and free only when flat -/

/-- **Among power laws, Einstein's vacuum equations and Turok's free boundary condition meet only in flat space.**
FreeBoundary's `kasner_free_iff` (free exactly when `p = 0` or `∑ pᵢ > 1`) and GravityLaw's `kasner_isVacuum_iff` (vacuum
exactly when `p = 0` or `∑ pᵢ = ∑ pᵢ² = 1`): the vacuum Kasner circle lies on the edge `∑ pᵢ = 1` of the free region. -/
theorem vacuum_free_iff_flat (p : Fin 3 → ℝ) :
    (RH.GravityLaw.IsVacuum (RH.GravityLaw.Kasner.kasnerMetric p) RH.GravityLaw.Kasner.future ∧
      RH.FreeBoundary.SatisfiesFreeBoundary (RH.GravityLaw.Kasner.kasnerMetric p)) ↔ p = 0 := by
  rw [RH.GravityLaw.Kasner.kasner_isVacuum_iff, RH.FreeBoundary.kasner_free_iff]
  constructor
  · rintro ⟨h1 | ⟨hs, -⟩, h2 | h2⟩
    all_goals first | assumption | linarith
  · rintro rfl
    exact ⟨Or.inl rfl, Or.inl rfl⟩

/-! ## 3. GhostField: the Kneser step is Krein-unitary (thin) -/

section ghost

/-- Turok's ghost parity `Ω ↔ Υ` on one mode. -/
def ghostParity : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The boost `diag(1/p, p)` of a Kneser step (`RH.PlaneJoins.boostMat`), over `ℂ`. -/
def kneserBoost (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := (RH.PlaneJoins.boostMat p).map Complex.ofReal

theorem ghostParity_sq : ghostParity * ghostParity = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ghostParity, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Kneser step keeps the Krein form `2ΩΥ` of one mode: its plane, with coordinates `(a, b)`, is one ghost mode. -/
theorem kneser_plane_krein (p : ℝ) (hp : p ≠ 0) (a b : ℝ) :
    RH.GhostField.krein 1 (fun _ => (Matrix.mulVec (RH.PlaneJoins.boostMat p) ![a, b]) 0,
        fun _ => (Matrix.mulVec (RH.PlaneJoins.boostMat p) ![a, b]) 1) = RH.GhostField.krein 1 (fun _ => a, fun _ => b) := by
  have e0 : (Matrix.mulVec (RH.PlaneJoins.boostMat p) ![a, b]) 0 = p⁻¹ * a := by
    simp [RH.PlaneJoins.boostMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have e1 : (Matrix.mulVec (RH.PlaneJoins.boostMat p) ![a, b]) 1 = p * b := by
    simp [RH.PlaneJoins.boostMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [RH.GhostField.krein, Fin.sum_univ_one, e0, e1]
  have hpp : p⁻¹ * p = 1 := inv_mul_cancel₀ hp
  linear_combination (2 * a * b) * hpp

/-- The Kneser step is Krein-unitary for the ghost parity: `S† S = 1` with `S† = κ Sᴴ κ`. -/
theorem kneser_krein_unitary (p : ℝ) (hp : p ≠ 0) :
    RH.GhostField.dag ghostParity (kneserBoost p) * kneserBoost p = 1 := by
  have hp' : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp
  have hS : kneserBoost p = !![(p : ℂ)⁻¹, 0; 0, (p : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kneserBoost, RH.PlaneJoins.boostMat]
  have hSH : Matrix.conjTranspose (kneserBoost p) = !![(p : ℂ)⁻¹, 0; 0, (p : ℂ)] := by
    rw [hS]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  unfold RH.GhostField.dag
  rw [hSH, hS, ghostParity]
  simp only [Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hp']

/-- **The Born rule across a Kneser step (thin).** GhostField's `born_total` for the Kneser boost: since the step is a
Krein-unitary `2 × 2` map for the ghost parity, Bateman and Turok's probabilities of a complete set of Krein projections
after it add up to the trace of the projection before it. Nothing more is claimed: in particular not that each probability
is nonnegative. -/
theorem kneser_born (p : ℝ) (hp : p ≠ 0) {o : Type*} [Fintype o] {P : Matrix (Fin 2) (Fin 2) ℂ}
    {Q : o → Matrix (Fin 2) (Fin 2) ℂ} (hP : RH.GhostField.dag ghostParity P = P) (hPP : P * P = P)
    (hQ : ∀ i, RH.GhostField.dag ghostParity (Q i) = Q i) (hQQ : ∀ i, Q i * Q i = Q i) (hsum : ∑ i, Q i = 1) :
    ∑ i, RH.GhostField.prob ghostParity (Q i * kneserBoost p * P) = P.trace :=
  RH.GhostField.born_total ghostParity ghostParity_sq (kneser_krein_unitary p hp) hP hPP hQ hQQ hsum

end ghost

/-! ## 4. VeiledTable: the closed orbit behind M2's three bounces is a modular knot -/

/-- **The three-bounce map of the veiled table has one fixed point, and its orbit is EraKnot's knot with `a = 2`.** On
`4/3 < u < 3/2`, where VeiledTable's `bkl_three` makes three bounces the Möbius map `u ↦ (u − 1)/(3 − 2u)`, the only fixed
point is `u* = (1 + √3)/2`: a closed orbit of the billiard of period three (an era of one epoch, then an era of two). Its
Gauss variable `u* − 1 = (1 + √3)⁻¹` is the cycle of EraKnot's `two_eras` with `a = 2` (`x² = 2x + 2`, `x = 1 + √3`),
along which the discriminant of the lattice runs round zero once. -/
theorem veiled_three_cycle :
    4 / 3 < (1 + Real.sqrt 3) / 2 ∧ (1 + Real.sqrt 3) / 2 < 3 / 2 ∧
      (∀ u : ℝ, 4 / 3 < u → u < 3 / 2 → (RH.BilliardBound.bkl^[3] u = u ↔ u = (1 + Real.sqrt 3) / 2)) ∧
      RH.BilliardBound.bkl^[3] ((1 + Real.sqrt 3) / 2) = (1 + Real.sqrt 3) / 2 ∧
      (1 + Real.sqrt 3)⁻¹ = (1 + Real.sqrt 3) / 2 - 1 ∧
      RH.EraKnot.Winds (fun s => RH.EraKnot.latticeDelta
          (RH.EraKnot.w₁ (RH.GravityLaw.ClassicalLimit.Pm (1 + Real.sqrt 3)⁻¹⁻¹ 2) (1 + Real.sqrt 3)⁻¹⁻¹
            (RH.GravityLaw.ClassicalLimit.dn (RH.GravityLaw.ClassicalLimit.Pm (1 + Real.sqrt 3)⁻¹⁻¹ 2)
              (1 + Real.sqrt 3)⁻¹⁻¹) s) (RH.EraKnot.w₂ s))
        (Real.log (RH.GravityLaw.ClassicalLimit.dn (RH.GravityLaw.ClassicalLimit.Pm (1 + Real.sqrt 3)⁻¹⁻¹ 2)
          (1 + Real.sqrt 3)⁻¹⁻¹)) 1 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg 3
  have hb1 : 4 / 3 < (1 + Real.sqrt 3) / 2 := by nlinarith
  have hb2 : (1 + Real.sqrt 3) / 2 < 3 / 2 := by nlinarith
  have huniq : ∀ u : ℝ, 4 / 3 < u → u < 3 / 2 → (RH.BilliardBound.bkl^[3] u = u ↔ u = (1 + Real.sqrt 3) / 2) := by
    intro u h1 h2
    rw [RH.VeiledTable.bkl_three h1 h2]
    have hne : (3 - 2 * u) ≠ 0 := by intro h; linarith
    rw [div_eq_iff hne]
    constructor
    · intro h
      have hsq : (2 * u - 1 - Real.sqrt 3) * (2 * u - 1 + Real.sqrt 3) = 0 := by
        linear_combination 2 * h - hs
      rcases mul_eq_zero.1 hsq with h3 | h3
      · linarith
      · linarith
    · rintro rfl
      linear_combination (1 / 2) * hs
  have hx : (0 : ℝ) < 1 + Real.sqrt 3 := by positivity
  have hx2 : (1 + Real.sqrt 3) ^ 2 = ((2 : ℕ) : ℝ) * (1 + Real.sqrt 3) + ((2 : ℕ) : ℝ) := by
    push_cast
    linear_combination hs
  have hw := RH.EraKnot.two_eras (a := 2) (by norm_num) hx hx2
  rw [show ((2 : ℕ) : ℤ) - 1 = 1 by norm_num] at hw
  refine ⟨hb1, hb2, huniq, (huniq _ hb1 hb2).2 rfl, ?_, hw⟩
  exact inv_eq_of_mul_eq_one_right (by linear_combination (1 / 2) * hs)

/-- **M2 is in the window of that map.** Every `u > 1` whose ratio is M2's printed `26.81432` (VeiledTable's `m2_epoch`) has
`4/3 < u < 3/2`, so its next three bounces are the Möbius map whose only fixed point is the closed orbit above. -/
theorem veiled_m2_same_map {u : ℝ} (h1 : 1 < u) (hlo : 26.814315 ≤ RH.VeiledTable.qRatio u)
    (hhi : RH.VeiledTable.qRatio u ≤ 26.814325) :
    4 / 3 < u ∧ u < 3 / 2 ∧ RH.BilliardBound.bkl^[3] u = (u - 1) / (3 - 2 * u) := by
  obtain ⟨ha, hb⟩ := RH.VeiledTable.m2_epoch h1 hlo hhi
  have h43 : (4 : ℝ) / 3 < u := lt_of_lt_of_le (by norm_num) ha
  have h32 : u < 3 / 2 := lt_of_le_of_lt hb (by norm_num)
  exact ⟨h43, h32, RH.VeiledTable.bkl_three h43 h32⟩

/-! ## 5. HeckeUnfolded: the unfolded `T_p` on a wave state -/

/-- **The unfolded `T_p` on a one-point wave state.** HeckeUnfolded's `heckeU_wave` (a Hecke wave is an eigenvector with
eigenvalue `λ_p`) with ColeyProblems' `lam_lt` (`‖λ_p‖ < p + 1`): on a nonzero wave state the operator stays strictly below
its cover bound `p + 1` (`norm_heckeU_le`). The last clause is **conditional on constantterm/gln's named statements
`EigenformSource` and `MaassCoefficients`** (an accepted Lean proof, cited by name): through `ramanujan_of_gln`, Ramanujan's
bound gives `‖T_p x‖ ≤ 2√p ‖x‖`. -/
theorem heckeU_wave_bounds (p : ℕ) [Fact p.Prime] {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}
    (h : RH.BilliardBound.HeckeWave ψ s lam) {x : RH.GravityLaw.UnfoldedLattice.HU 0}
    (hx : (x : (Fin 1 → UpperHalfPlane) → ℂ) =ᵐ[RH.GravityLaw.UnfoldedLattice.muU 0] fun z => ψ (z 0)) :
    RH.HeckeUnfolded.heckeU p 0 x = lam p • x ∧
      ‖RH.HeckeUnfolded.heckeU p 0 x‖ = |(lam p).re| * ‖x‖ ∧
      (x ≠ 0 → ‖RH.HeckeUnfolded.heckeU p 0 x‖ < ((p : ℝ) + 1) * ‖x‖) ∧
      (RH.GLnWaves.EigenformSource → RH.GLnWaves.MaassCoefficients →
        ‖RH.HeckeUnfolded.heckeU p 0 x‖ ≤ 2 * Real.sqrt p * ‖x‖) := by
  have hp : p.Prime := Fact.out
  have he := RH.HeckeUnfolded.heckeU_wave p h hx
  have hre : lam p = ((lam p).re : ℂ) := Complex.ext rfl (by simp [h.lam_real hp])
  have hnorm : ‖lam p‖ = |(lam p).re| :=
    (congrArg norm hre).trans (by rw [Complex.norm_real, Real.norm_eq_abs])
  have hn : ‖RH.HeckeUnfolded.heckeU p 0 x‖ = |(lam p).re| * ‖x‖ := by
    rw [he, norm_smul, hnorm]
  refine ⟨he, hn, fun hx0 => ?_, fun hE hC => ?_⟩
  · rw [he, norm_smul]
    exact mul_lt_mul_of_pos_right (RH.ColeyProblems.lam_lt h hp) (norm_pos_iff.2 hx0)
  · have hR := RH.GLnWaves.ramanujan_of_gln hE hC ψ s lam h p hp
    have h4 : Real.sqrt (4 * (p : ℝ)) = 2 * Real.sqrt p := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have hab := Real.abs_le_sqrt hR
    rw [h4] at hab
    rw [hn]
    exact mul_le_mul_of_nonneg_right hab (norm_nonneg x)

/-! ## 6. LightMass: the photon's weight in the opened 167 network -/

/-- **The photon's weight at a cell is the cell's mass share.** LightMass's photon (`photon_value`, `spec167 i₀ = 3`), whose
eigenvector GapSurvival shows is the constant line (`eigen_three_photon`), read in OpenEnd's spectral measure at the
opened cell (`weight_eq`: weight `U_{ci}²`): the photon's weight at `c` is `m_c/83`. Resonances167 lists this as read off
but not proved; here it is proved. -/
theorem photon_weight (c : Fin 15) :
    RH.GapSurvival.P167 c RH.LightMass.i₀ * RH.GapSurvival.Q167 RH.LightMass.i₀ c =
      (RH.Thesis.Ramanujan167.mass167 c : ℝ) / 83 := by
  obtain ⟨-, hev⟩ := RH.GapSurvival.spec167_eigen RH.LightMass.i₀
  rw [RH.LightMass.photon_value] at hev
  obtain ⟨k, hk⟩ := RH.GapSurvival.eigen_three_photon hev
  have hcol : ∀ j, RH.GapSurvival.P167 j RH.LightMass.i₀ = k := fun j => by
    have := congrFun hk j
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have hU : ∀ j, RH.GapSurvival.U167 j RH.LightMass.i₀ = k * RH.GapSurvival.sqm j := fun j => by
    have h1 := hcol j
    rw [RH.GapSurvival.P167, Matrix.diagonal_mul] at h1
    have hs := (RH.GapSurvival.sqm_pos j).ne'
    calc RH.GapSurvival.U167 j RH.LightMass.i₀
        = RH.GapSurvival.sqm j * (1 / RH.GapSurvival.sqm j * RH.GapSurvival.U167 j RH.LightMass.i₀) := by
          field_simp
      _ = k * RH.GapSurvival.sqm j := by rw [h1]; ring
  have hU1 : star RH.GapSurvival.U167 * RH.GapSurvival.U167 = 1 :=
    Unitary.coe_star_mul_self RH.GapSurvival.S167_herm.eigenvectorUnitary
  have hunit : ∑ j, RH.GapSurvival.U167 j RH.LightMass.i₀ * RH.GapSurvival.U167 j RH.LightMass.i₀ = 1 := by
    have := congrFun (congrFun hU1 RH.LightMass.i₀) RH.LightMass.i₀
    simpa [Matrix.mul_apply, star_trivial] using this
  have hm : ∑ j, (RH.Thesis.Ramanujan167.mass167 j : ℝ) = 83 := by exact_mod_cast RH.Exchange167.mass_sum
  have hk2 : k ^ 2 * 83 = 1 := by
    calc k ^ 2 * 83 = ∑ j, k ^ 2 * (RH.Thesis.Ramanujan167.mass167 j : ℝ) := by rw [← Finset.mul_sum, hm]
      _ = ∑ j, RH.GapSurvival.U167 j RH.LightMass.i₀ * RH.GapSurvival.U167 j RH.LightMass.i₀ :=
          Finset.sum_congr rfl fun j _ => by rw [hU j, ← RH.GapSurvival.sqm_mul_self]; ring
      _ = 1 := hunit
  rw [RH.OpenEnd.Resonances.weight_eq, hU c, mul_pow, sq (RH.GapSurvival.sqm c), RH.GapSurvival.sqm_mul_self,
    eq_div_iff (by norm_num)]
  linear_combination (RH.Thesis.Ramanujan167.mass167 c : ℝ) * hk2

/-- **LightMass's split of the walks, cell by cell.** OpenEnd's Green function at the opened cell `c` (`green_entry`) is the
photon's term, with weight `m_c/83` and its two poles `u = 1`, `u = ½`, plus the fourteen mass modes' terms. -/
theorem green_photon_split (c : Fin 15) (u : ℂ) (hd : ∀ i, 1 + 2 * u ^ 2 - u * RH.OpenEnd.Resonances.lamC i ≠ 0) :
    ((1 + 2 * u ^ 2) • (1 : Matrix (Fin 15) (Fin 15) ℂ) - u • RH.OpenEnd.At167.B)⁻¹ c c =
      (((RH.Thesis.Ramanujan167.mass167 c : ℝ) / 83 : ℝ) : ℂ) / ((1 - u) * (1 - 2 * u)) +
        ∑ i ∈ Finset.univ.erase RH.LightMass.i₀,
          ((RH.GapSurvival.U167 c i ^ 2 : ℝ) : ℂ) / (1 + 2 * u ^ 2 - u * RH.OpenEnd.Resonances.lamC i) := by
  rw [RH.OpenEnd.Resonances.green_entry RH.OpenEnd.Resonances.QC_mul_PC RH.OpenEnd.Resonances.B_diag c 2 u hd]
  have hw : ∀ i, RH.OpenEnd.Resonances.PC c i * RH.OpenEnd.Resonances.QC i c =
      ((RH.GapSurvival.U167 c i ^ 2 : ℝ) : ℂ) := fun i => by
    rw [← RH.OpenEnd.Resonances.weight_eq]
    simp [RH.OpenEnd.Resonances.PC, RH.OpenEnd.Resonances.QC]
  simp_rw [hw]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ RH.LightMass.i₀)]
  congr 1
  have hl : RH.OpenEnd.Resonances.lamC RH.LightMass.i₀ = 3 := by
    simp [RH.OpenEnd.Resonances.lamC, RH.LightMass.photon_value]
  have hwt := photon_weight c
  rw [RH.OpenEnd.Resonances.weight_eq] at hwt
  rw [hl, hwt]
  congr 1
  ring

/-! ## 7. DiracHands: the cheapest clog's charge tends to `2π²` from below -/

theorem handT_nonneg {L : ℕ} [NeZero L] (σ : ℝ) (V : StatementsV3.LatticeConfig 2 L) : 0 ≤ RH.HandJoin.handT σ V := by
  unfold RH.HandJoin.handT RH.ClogLimit.S4
  positivity

/-- **The cheapest clog's charge window.** DiracHands' `charge_floor` (`|charge| ≥ 2π² − ε` from some size on) with its
Bogomolny inequality `handsT_le` and `enS_twisted`, and FractalFabric's `clog_ceiling` (the price is below `π²`): the charge
of every cheapest clog lies between `2π² − ε` and twice its price, and twice the price is below `2π²`. -/
theorem cheapest_charge_window {ε : ℝ} (hε : 0 < ε) : ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∀ u : StatementsV3.LatticeConfig 2 L, YMCentre.Twist.ElectricRP.twistedAction RH.Clog.crossed u = RH.ClogLimit.leastClog L →
      2 * Real.pi ^ 2 - ε ≤ |RH.HandJoin.chargeT u| ∧ |RH.HandJoin.chargeT u| ≤ 2 * RH.ClogLimit.leastClog L ∧
        RH.ClogLimit.leastClog L < Real.pi ^ 2 := by
  obtain ⟨L₀, hL₀⟩ := RH.HandJoin.charge_floor hε
  refine ⟨L₀, fun L _ hL u hu => ⟨(hL₀ L hL u hu).1, ?_, ?_⟩⟩
  · have h1 := RH.HandJoin.handsT_le u (σ := 1) (Or.inl rfl)
    have h2 := RH.HandJoin.handsT_le u (σ := -1) (Or.inr rfl)
    have n1 := handT_nonneg 1 u
    have n2 := handT_nonneg (-1) u
    rw [RH.HandJoin.enS_twisted, hu] at h1 h2
    rw [abs_le']
    constructor <;> linarith
  · exact (RH.ClogLimit.leastClog_le _).trans_lt RH.Clog.clog_ceiling

/-- **The cheapest clog's charge tends to `2π²`**, for every choice of cheapest clogs on the blocks of side `n + 1`. -/
theorem cheapest_charge_tendsto (u : ∀ n : ℕ, StatementsV3.LatticeConfig 2 (n + 1))
    (hu : ∀ n, YMCentre.Twist.ElectricRP.twistedAction RH.Clog.crossed (u n) = RH.ClogLimit.leastClog (n + 1)) :
    Filter.Tendsto (fun n => |RH.HandJoin.chargeT (u n)|) Filter.atTop (nhds (2 * Real.pi ^ 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L₀, hL₀⟩ := cheapest_charge_window (half_pos hε)
  refine ⟨L₀, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hL₀ (n + 1) (by omega) (u n) (hu n)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ## 8. HoleStretch: the Kerr hole has one unstable direction -/

/-- **Every sub-extremal Kerr hole has exactly one unstable direction.** The Kerr hole of `KerrComplexTime` is the
Myers–Perry hole with one spin (`μ = 2M`, horizon `r₊`, surface gravity `κ₊ = kp M a` by `HoleComplexTime.kap_kerr`), and
HoleStretch's crossing engine (`slow_by_crossing`, `b² ≤ r²` since `a ≤ r₊`) counts one unstable direction, the size. -/
theorem kerr_one_unstable {M a : ℝ} (ha : 0 ≤ a) (h : a < M) :
    RH.HoleDirections.unstable (2 * M) (fun _ : Fin 1 => a) (RH.KerrComplexTime.rp M a) = 1 := by
  have hD := RH.KerrComplexTime.D_pos h ha
  have hrp : 0 < RH.KerrComplexTime.rp M a := by
    unfold RH.KerrComplexTime.rp
    linarith
  have hh : RH.GravityLaw.MyersPerryVacuum.horizonFn (2 * M) (fun _ : Fin 1 => a) (RH.KerrComplexTime.rp M a) = 0 := by
    have hs := RH.KerrComplexTime.rp_add_rm (M := M) (a := a)
    have hm := RH.KerrComplexTime.rp_mul_rm h.le ha
    rw [RH.GravityLaw.MyersPerryVacuum.horizonFn, Fin.prod_univ_one]
    linear_combination (-1) * hm + RH.KerrComplexTime.rp M a * hs
  have hκ : 0 < RH.HoleComplexTime.kap (2 * M) (fun _ : Fin 1 => a) (RH.KerrComplexTime.rp M a) := by
    rw [RH.HoleComplexTime.kap_kerr, RH.KerrComplexTime.kp]
    have hd : RH.KerrComplexTime.rp M a - RH.KerrComplexTime.rm M a = 2 * RH.KerrComplexTime.D M a := by
      unfold RH.KerrComplexTime.rp RH.KerrComplexTime.rm
      ring
    rw [hd]
    exact div_pos (by linarith) (mul_pos two_pos (add_pos_of_pos_of_nonneg (pow_pos hrp 2) (sq_nonneg a)))
  have hle : a ≤ RH.KerrComplexTime.rp M a := by
    unfold RH.KerrComplexTime.rp
    linarith
  exact RH.HoleStretch.slow_by_crossing (n := 1) one_pos hrp hh hκ (pow_le_pow_left₀ ha hle 2)

/-! ## 9. LightTravel: the local Weyl term is the light of an era -/

/-- **The diagonal of every point-pair kernel of the modular table is the light of one era, transformed.** QUE's
`kinv_zero_spec` (`k(0) = (1/4π) ∫ h(r) r tanh(πr) dr`, the local Weyl density) with LightTravel's `mean_light_sine`
(the sine transform of the averaged light of a pass of a Bianchi IX universe is `π² tanh(πr)`). -/
theorem kinv_zero_light {g : ℝ → ℝ} {δ : ℝ} (h : RH.GravityLaw.ClassicalLimit.GT g δ) (σ : ℝ) :
    RH.GravityLaw.ClassicalLimit.kinv g 0 = 1 / (4 * Real.pi ^ 3) * ∫ r, RH.GravityLaw.ClassicalLimit.hh g r *
      (r * ∫ Δ in Set.Ioi (0 : ℝ), (∫⁻ w, ENNReal.ofReal (RH.LightTravel.passLight (σ, Δ, w))).toReal *
        Real.sin (r * Δ)) := by
  rw [(RH.QUE.kinv_zero_spec h).2]
  have e : ∀ r : ℝ, RH.GravityLaw.ClassicalLimit.hh g r *
      (r * ∫ Δ in Set.Ioi (0 : ℝ), (∫⁻ w, ENNReal.ofReal (RH.LightTravel.passLight (σ, Δ, w))).toReal *
        Real.sin (r * Δ)) = Real.pi ^ 2 * (RH.GravityLaw.ClassicalLimit.hh g r * (r * Real.tanh (Real.pi * r))) := by
    intro r
    rw [RH.LightTravel.mean_light_sine]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_const_mul]
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

end RH.TreeStitch.LinksGravity

end

#print axioms RH.TreeStitch.LinksGravity.repr_HopK
#print axioms RH.TreeStitch.LinksGravity.hecke_energy
#print axioms RH.TreeStitch.LinksGravity.hecke_lap
#print axioms RH.TreeStitch.LinksGravity.hecke_wheelerDeWitt
#print axioms RH.TreeStitch.LinksGravity.vacuum_free_iff_flat
#print axioms RH.TreeStitch.LinksGravity.ghostParity_sq
#print axioms RH.TreeStitch.LinksGravity.kneser_plane_krein
#print axioms RH.TreeStitch.LinksGravity.kneser_krein_unitary
#print axioms RH.TreeStitch.LinksGravity.kneser_born
#print axioms RH.TreeStitch.LinksGravity.veiled_three_cycle
#print axioms RH.TreeStitch.LinksGravity.veiled_m2_same_map
#print axioms RH.TreeStitch.LinksGravity.heckeU_wave_bounds
#print axioms RH.TreeStitch.LinksGravity.photon_weight
#print axioms RH.TreeStitch.LinksGravity.green_photon_split
#print axioms RH.TreeStitch.LinksGravity.handT_nonneg
#print axioms RH.TreeStitch.LinksGravity.cheapest_charge_window
#print axioms RH.TreeStitch.LinksGravity.cheapest_charge_tendsto
#print axioms RH.TreeStitch.LinksGravity.kerr_one_unstable
#print axioms RH.TreeStitch.LinksGravity.kinv_zero_light
