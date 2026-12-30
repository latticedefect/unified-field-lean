import Vendor.Whole.Dec30.HermiteJoin.E8Unique
import Theorems.Thm_RH_E8Absorption_hasMellin_P8_epstein
import Vendor.Whole.Nov16.HawkingPage
import Vendor.Nov02.E8Absorption
import Vendor.Whole.Dec24.ColourLattice.E8Models

/-!
# The twin partition function of `E8` is the tree's `E8` theta, the Eisenstein series `E₄`, and its Mellin transform is rung 8

Tom 2026-12-30: "link them" (the partition function's temperature and the Kerr and Myers–Perry temperatures), "Build the Mellin
bridge", "we have mellin bridge", "there is more here to connect".

The tree has the Mellin bridge for `E8` since 2026-11-02: `RH.E8Absorption` sums the Gaussian over the coordinate model of `E8`
(`hasSum_E8ind`, the Jacobi form `thetaE8 = ½(θ₃⁸ + θ₄⁸ + θ₂⁸)`), carries it to the Cartan form `Q(v) = vᵀ E₈ v` on `ℤ⁸`
(`eZ`, `Qe_eZ`, `theta_E8_eq_jacobi`), builds the weak functional-equation pair `E8FE` (`f = 1 + Σ_{v ≠ 0} e^{−πtQ(v)}`, `k = 4`),
and proves Mellin = Epstein (`Λ_E8_eq_epstein`, `hasMellin_P8_epstein`); `RH.HawkingPage.rung_eight_is_E8` reads the Epstein zeta
as rung 8, `Z_{E8}(w) = 240 · 2^{−w} ζ(w) ζ(w − 3)`. The one step missing was that the port's `E8Lattice`, on which the twin
partition function `twinZ` of `Twin.lean` is summed, is that model. It is, halved: `RH.PackingJoins.mem_E8Lattice_iff` with the
tree's `RH.ColourLattice.inE8_iff_inE8Dbl`, `inE8Dbl_iff_isE8` (the three doubled models are one predicate).

* **`e8Equiv`**, **`norm_e8Equiv_sq`**: `y ↦ y/2` is a bijection from the coordinate model onto `E8Lattice`, with `‖y/2‖² = Qe y`.
* **`twinZ_e8_eq_thetaE8`**: for `β > 0`, `Ẑ_{E8}(β) = Σ_{x ∈ E8} e^{−πβ‖x‖²} = ½(θ₃⁸ + θ₄⁸ + θ₂⁸)(β)`.
* **`twinZ_e8_sub_one`**: for `u ≠ 0`, `Ẑ_{E8}(u²) − 1 = P8(u)`, the tree's `E8` absorption state.
* **`twinZ_e8_crossing`**: for `β > 0`, `Ẑ_{E8}(1/β) = β⁴ Ẑ_{E8}(β)`, the crossing equation of the twin problem at `c = 4`.
* **`twinZ_e8_eq_E4`**: `Ẑ_{E8}(β) = E₄(iβ)`, the Eisenstein series (the rank-8 port's theta series is a modular form of weight
  4 with constant term 1, so it is `E₄`). **`e8_spectrum`**: the extremal theory at `c = 4` has exactly `240 σ₃(n)` primaries at
  `Δ = n` for every `n ≥ 1` (`RH.WittSixteen.Eight.thetaCoeff_sigma`). In the tree's Cartan coordinates both were already
  proved (`RH.DLadder.thetaE8MF_eq_E4_vendored`, `rE8_eq_vendored`, `Vendor/Nov02/DLadder.lean`); here they are carried to the
  port's lattice, on which the twin partition function is summed.
* **`twinZ_e8_hasMellin`**, **`twinZ_e8_mellin_rung`**, **`twinZ_e8_mellin_zeta`**: in the inverse temperature,
  `∫₀^∞ (Ẑ_{E8}(β) − 1) β^{w−1} dβ = π^{−w} Γ(w) · 240 · 2^{−w} ζ(w) ζ(w − 3)` for `Re w > 4`, from `E8FE.hasMellin` and
  `Λ_E8_eq_epstein`; `twinZ_e8_hasMellin_sqrt` is the same in `u = √β`, from `hasMellin_P8_epstein`.

**What it says about the temperatures, and what it does not.** `β` is the inverse temperature of the twin theory on its torus, and
its Mellin partner is the ladder's variable `w`. No theorem here mentions the rung's inverse temperature `RH.HawkingPage.betaRung 8`
or a Kerr hole, and nothing relates `β` to `β₈` or to a Hawking temperature `κ/2π`. What the tree has, separately, is that rung 8
is both the line `Re w = 2` of this Mellin variable (`RH.FoldOrbits.RungDefinite`, the line `Re w = D/4`) and the fold Kerr hole of
mass `M = 8/4` (`RH.KerrComplexTime`, `M = D/4`); the coincidence is that both are defined as `D/4`. The reflection `w ↔ 4 − w`
about `Re w = 2` (`RH.E8Absorption.Λ8_functional`, `Λ_functional`) holds for the continuation; the Mellin integral here converges
only for `Re w > 4`, and the continuation is cited, not proved here.

**Not here.** The same bridge for Leech: the tree has no Leech Mellin–Epstein statement to wire to.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HermiteJoin

open Real MeasureTheory

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

/-! ## 1. The port's `E8` is the tree's coordinate model, halved -/

/-- **`y ↦ y/2` from the tree's coordinate model of `E8` onto the port's `E8Lattice`.** -/
def e8Equiv : {y : Fin 8 → ℤ | RH.E8Absorption.IsE8 y} ≃ SPPort.E8Lattice :=
  Equiv.ofBijective
    (fun y => ⟨RH.PackingJoins.e8Half y.1, (RH.PackingJoins.mem_E8Lattice_iff _).2
      ⟨y.1, (RH.ColourLattice.inE8_iff_inE8Dbl _).2 ((RH.ColourLattice.inE8Dbl_iff_isE8 _).2 y.2), rfl⟩⟩)
    ⟨fun a b h => Subtype.ext (RH.PackingJoins.e8Half_injective (congrArg Subtype.val h)),
      fun x => by
        obtain ⟨y, hy, hxy⟩ := (RH.PackingJoins.mem_E8Lattice_iff x.1).1 x.2
        exact ⟨⟨y, (RH.ColourLattice.inE8Dbl_iff_isE8 _).1 ((RH.ColourLattice.inE8_iff_inE8Dbl _).1 hy)⟩,
          Subtype.ext hxy.symm⟩⟩

theorem e8Equiv_coe (y : {y : Fin 8 → ℤ | RH.E8Absorption.IsE8 y}) :
    ((e8Equiv y : SPPort.E8Lattice) : ℝ⁸) = RH.PackingJoins.e8Half y.1 := rfl

/-- `‖y/2‖² = Qe y`, the tree's norm in doubled coordinates. -/
theorem norm_e8Equiv_sq (y : {y : Fin 8 → ℤ | RH.E8Absorption.IsE8 y}) :
    ‖((e8Equiv y : SPPort.E8Lattice) : ℝ⁸)‖ ^ 2 = RH.E8Absorption.Qe y.1 := by
  rw [e8Equiv_coe, RH.PackingJoins.norm_e8Half_sq]
  simp [RH.E8Absorption.Qe, RH.E8Absorption.nrm]

/-! ## 2. The twin partition function of `E8` is the tree's `E8` theta -/

/-- **`Ẑ_{E8}(β) = ½(θ₃⁸ + θ₄⁸ + θ₂⁸)(β)`**: the Gaussian summed over the port's `E8` is the tree's Jacobi form. -/
theorem twinZ_e8_eq_thetaE8 {t : ℝ} (ht : 0 < t) : twinZ SPPort.E8Lattice t = RH.E8Absorption.thetaE8 t := by
  have h1 := RH.E8Absorption.hasSum_E8ind ht
  have hind : RH.E8Absorption.E8ind t =
      {y : Fin 8 → ℤ | RH.E8Absorption.IsE8 y}.indicator (RH.E8Absorption.gau t) := by
    funext y
    simp only [RH.E8Absorption.E8ind, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [hind, ← hasSum_subtype_iff_indicator] at h1
  have h3 : HasSum ((fun x : SPPort.E8Lattice => Real.exp (-(π * t) * ‖(x : ℝ⁸)‖ ^ 2)) ∘ e8Equiv)
      (RH.E8Absorption.thetaE8 t) := by
    convert h1 using 1
    funext y
    simp only [Function.comp_apply, norm_e8Equiv_sq, RH.E8Absorption.gau]
    congr 1
    ring
  rw [twinZ_eq]
  exact (e8Equiv.hasSum_iff.1 h3).tsum_eq

/-- **`Ẑ_{E8}(u²) − 1 = P8(u)`**: the twin partition function without its vacuum is the tree's `E8` absorption state. -/
theorem twinZ_e8_sub_one {u : ℝ} (hu : u ≠ 0) : twinZ SPPort.E8Lattice (u ^ 2) - 1 = RH.E8Absorption.P8 u := by
  have ht : 0 < u ^ 2 := by positivity
  rw [twinZ_e8_eq_thetaE8 ht, ← RH.E8Absorption.theta_E8_eq_jacobi ht]
  simp only [RH.E8Absorption.P8, RH.E8Absorption.periodized]
  ring

/-- **The crossing equation at `c = 4`**: `Ẑ_{E8}(1/β) = β⁴ Ẑ_{E8}(β)`. -/
theorem twinZ_e8_crossing {β : ℝ} (hβ : 0 < β) :
    twinZ SPPort.E8Lattice (1 / β) = β ^ 4 * twinZ SPPort.E8Lattice β := by
  rw [twinZ_e8_eq_thetaE8 (one_div_pos.2 hβ), twinZ_e8_eq_thetaE8 hβ, RH.E8Absorption.thetaE8_inversion hβ]

/-! ## 3. The twin partition function of `E8` is `E₄`, and its spectrum is `240 σ₃(n)` -/

section Eisenstein

open SPPort.SpherePacking.Rank8 SPPort.SpherePacking.Rank8.Uniqueness.RigidityClassify
open scoped CongruenceSubgroup MatrixGroups

/-- On the imaginary axis the rank-8 port's theta series is the twin partition function: `Θ_L(iβ) = Ẑ_L(β)`. -/
theorem thetaSeries8_I_mul (L : Submodule ℤ ℝ⁸) (t : ℝ) :
    thetaSeries L (Complex.I * (t : ℂ)) = (twinZ L t : ℂ) := by
  rw [twinZ_eq, Complex.ofReal_tsum]
  unfold thetaSeries
  refine tsum_congr fun z => ?_
  rw [thetaTerm, Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination ((π : ℂ) * (t : ℂ) * ((‖(z : ℝ⁸)‖ : ℂ) ^ 2)) * Complex.I_sq

/-- **The theta series of an even unimodular lattice of `ℝ⁸` is `E₄`** as a function on the upper half plane (the modular
form of weight 4 with constant term 1; weight 4 has no cusp forms). The argument is the one inside
`RH.WittSixteen.Eight.thetaCoeff_eq_E4`, stated for the function. -/
theorem thetaSeriesUHP8_eq_E4 (L : Submodule ℤ ℝ⁸) [DiscreteTopology L] [IsZLattice ℝ L] (hE : EvenNormSq L)
    (hU : Unimodular L) (z : UpperHalfPlane) : thetaSeriesUHP L z = SPPort.E₄ z := by
  obtain ⟨f, hf⟩ := NiemeierRootless.thetaSeries_is_modularForm_weight4 L hE hU
  have h0 := NiemeierRootless.qExpansion_coeff_zero_thetaSeries L hE f hf
  have hcusp : SPPort.IsCuspForm Γ(1) 4 (f - SPPort.E₄) := by
    rw [SPPort.IsCuspForm_iff_coeffZero_eq_zero]
    have hq := SPPort.qExpansion_sub1 f SPPort.E₄
    rw [FunLike.coe_sub, hq]
    simp only [map_sub, h0, SPPort.E4_q_exp_zero, sub_self]
  have hfeq : f = SPPort.E₄ := sub_eq_zero.1 (SPPort.IsCuspForm_weight_lt_eq_zero 4 (by norm_num) _ hcusp)
  rw [← hf z, hfeq]

/-- **`Ẑ_{E8}(β) = E₄(iβ)`**: the partition function of the extremal theory at `c = 4` is the Eisenstein series of weight 4 on
the imaginary axis. -/
theorem twinZ_e8_eq_E4 {β : ℝ} (hβ : 0 < β) :
    ((twinZ SPPort.E8Lattice β : ℝ) : ℂ) = SPPort.E₄ ⟨Complex.I * β, by simpa using hβ⟩ := by
  rw [← thetaSeries8_I_mul]
  exact thetaSeriesUHP8_eq_E4 SPPort.E8Lattice e8_even e8_covolume ⟨Complex.I * β, by simpa using hβ⟩

/-- **The spectrum of the extremal theory at `c = 4`**: exactly `240 σ₃(n)` primaries at `Δ = n`, for every `n ≥ 1`. -/
theorem e8_spectrum (n : ℕ) (hn : 1 ≤ n) :
    {x : ℝ⁸ | x ∈ SPPort.E8Lattice ∧ dimOf x = n}.ncard = 240 * ArithmeticFunction.sigma 3 n := by
  have h := RH.WittSixteen.Eight.thetaCoeff_sigma SPPort.E8Lattice e8_even e8_covolume n hn
  rw [← h, thetaCoeff, ← Set.ncard_eq_toFinset_card _ (finite_thetaShell (L := SPPort.E8Lattice) n)]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, thetaShell, dimOf]
  constructor <;> rintro ⟨hx, h2⟩ <;> exact ⟨hx, by linarith⟩

end Eisenstein

/-! ## 4. The Mellin transform in the temperature is rung 8 -/

/-- `Ẑ_{E8}(t) − 1 = Σ_{v ≠ 0} e^{−πtQ(v)}`, the nonzero part of the tree's `E8` theta, for `t > 0`. -/
theorem twinZ_e8_sub_one_thetaP {t : ℝ} (ht : 0 < t) :
    twinZ SPPort.E8Lattice t - 1 = RH.E8Absorption.thetaP RH.E8Absorption.Qz t := by
  rw [twinZ_e8_eq_thetaE8 ht, ← RH.E8Absorption.theta_E8_eq_jacobi ht]
  ring

/-- **In the variable `u = √β`**: the Mellin transform of `Ẑ_{E8}(u²) − 1` is the tree's `½ π^{−s/2} Γ(s/2) Z_{E8}(s/2)`. -/
theorem twinZ_e8_hasMellin_sqrt {s : ℂ} (hs : 8 < s.re) :
    HasMellin (fun u : ℝ => ((twinZ SPPort.E8Lattice (u ^ 2) - 1 : ℝ) : ℂ)) s
      ((1 / 2 : ℂ) * ((π : ℂ) ^ (-(s / 2)) * Complex.Gamma (s / 2) * RH.E8Absorption.ZE8 (s / 2))) := by
  have h := RH.E8Absorption.hasMellin_P8_epstein hs
  have hfg : ∀ u : ℝ, 0 < u → ((RH.E8Absorption.P8 u : ℝ) : ℂ) = ((twinZ SPPort.E8Lattice (u ^ 2) - 1 : ℝ) : ℂ) :=
    fun u hu => by rw [twinZ_e8_sub_one (ne_of_gt hu)]
  exact ⟨RH.E8Absorption.mellinConvergent_congr_pos hfg h.1, by rw [← RH.E8Absorption.mellin_congr_pos hfg s, h.2]⟩

/-- **In the inverse temperature `β`**: `∫₀^∞ (Ẑ_{E8}(β) − 1) β^{w−1} dβ = π^{−w} Γ(w) Z_{E8}(w)` for `Re w > 4`
(the tree's weak FE-pair `E8FE` and `Λ_E8_eq_epstein`). -/
theorem twinZ_e8_hasMellin {w : ℂ} (hw : 4 < w.re) :
    HasMellin (fun β : ℝ => ((twinZ SPPort.E8Lattice β - 1 : ℝ) : ℂ)) w
      ((π : ℂ) ^ (-w) * Complex.Gamma w * RH.E8Absorption.ZE8 w) := by
  have hk : RH.E8Absorption.E8FE.k < w.re := by
    simp [RH.E8Absorption.E8FE, RH.E8Absorption.thetaFE]; linarith
  have h := RH.E8Absorption.E8FE.hasMellin hk
  rw [RH.E8Absorption.Λ_E8_eq_epstein hw] at h
  have hfg : ∀ t : ℝ, 0 < t → RH.E8Absorption.E8FE.f t - RH.E8Absorption.E8FE.f₀ =
      ((twinZ SPPort.E8Lattice t - 1 : ℝ) : ℂ) := fun t ht => by
    rw [twinZ_e8_sub_one_thetaP ht]
    simp [RH.E8Absorption.E8FE, RH.E8Absorption.thetaFE]
  exact ⟨RH.E8Absorption.mellinConvergent_congr_pos hfg h.1, by rw [← RH.E8Absorption.mellin_congr_pos hfg w, h.2]⟩

/-- **The Mellin transform of the `E8` partition function in the temperature is rung 8**:
`∫₀^∞ (Ẑ_{E8}(β) − 1) β^{w−1} dβ = π^{−w} Γ(w) · 240 · 2^{−w} · rungM 8 w`. -/
theorem twinZ_e8_mellin_rung {w : ℂ} (hw : 4 < w.re) :
    HasMellin (fun β : ℝ => ((twinZ SPPort.E8Lattice β - 1 : ℝ) : ℂ)) w
      ((π : ℂ) ^ (-w) * Complex.Gamma w * (240 * (2 : ℂ) ^ (-w) * RH.FoldOrbits.rungM 8 w)) := by
  rw [← RH.HawkingPage.rung_eight_is_E8 hw]
  exact twinZ_e8_hasMellin hw

/-- **The same with the zetas written out**: `π^{−w} Γ(w) · 240 · 2^{−w} · ζ(w) ζ(w − 3)`. -/
theorem twinZ_e8_mellin_zeta {w : ℂ} (hw : 4 < w.re) :
    mellin (fun β : ℝ => ((twinZ SPPort.E8Lattice β - 1 : ℝ) : ℂ)) w =
      (π : ℂ) ^ (-w) * Complex.Gamma w * (240 * (2 : ℂ) ^ (-w) * (riemannZeta w * riemannZeta (w - 3))) := by
  rw [(twinZ_e8_mellin_rung hw).2]
  unfold RH.FoldOrbits.rungM
  congr 3
  push_cast
  ring_nf

end RH.HermiteJoin
