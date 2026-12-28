import Vendor.Whole.Dec27.PastExtremal.Root
import Vendor.Whole.Dec27.ColourOrbits.ColourMass

/-!
# The network's root carried over: to the 4D lattice through one box, to the waves through closure

Tom, 2026-12-27: "it should" (carry the network's root over), "if it just the brandt it onny su4", "Write them".

`Root.lean` has the root proved on the supersingular network (`every_level_root`) and open on the waves and on the lattice. Here
is what carries over, and what is left on each side.

**The bridge.** The network's ratio at `q` is `netRatio q = 2√q/(q + 1)`, its Ramanujan bound over its vacuum. At the coupling
matched to `q`, one link of `SU(2)` has exactly that ratio (`link_is_network`, from `RH.ClosedLine.Overspin.link_mass`): the
matched coupling `2 β*(q)` is defined from `SU(2)`'s one-link class law (`RH.ClassGaugeBridge.couplingStar`, `r1`). So the bridge
is structural for `SU(2)`, the unit quaternions, which is what the network is built from (Tom: "if it just the brandt it onny su4").

**To the `SU(2)` lattice.**
* `excited_at_network`: at the matched coupling every state above the vacuum of the transfer operator, in every volume, has at
  most the network's ratio to the fourth power (`RH.ClosedLine.FullStep.low_le`): four links, each the network's step.
* **`su2_root_of_box`**: if one box of side `L₀` pays the vacuum's share, `160 low^(L₀−2) Z(2) ≤ r^{L₀} Z(L₀)` for some `r` below
  the network's ratio (`RH.ClosedLine.FullStep.ratio_of_one_box`), the transfer operator of every side `L ≥ 2L₀` is a strict
  root at `q`. `su2_root_of_orbits`: the same with the box bounded by its number of sites,
  `160 (netRatio q ⁴)^(L₀−2) e^{96 L₀⁴ β} ≤ r^{L₀}`.
  What is left is that one finite-dimensional inequality. The crude form holds only at strong coupling (the factor
  `e^{96 L₀⁴ β}` grows); a box of fixed side fails at weak coupling (`RH.YmChainJoins.fixed_box_fails`), so the box must grow.

**To `SU(N)`, `N ≥ 3`.** `colour_root_of_orbits`: the same statement with the quark's link (`RH.ColourOrbits.quarkLink`) in
the place of the network's ratio, at a `q` matched to it (`exists_matched`, `RH.ClosedLine.Overspin.exists_q`). Here the match is
a number only. The network behind such a `q` would be the definite `U(N)` over a CM field (`ℚ(√−3)` for `SU(3)`), whose root is
open: it is the Hecke-root condition `GoodRoots` in the hypothesis `hsph` of
`RH.GLnPolarized.Compact.zeros_on_line_of_unitary` (`Vendor/Whole/Dec27/GLnPolarized/CompactZeros.lean`), Ramanujan for the
unitary eigenform.

**To the waves, through closure.** `networkVals q`: the values above the vacuum of every network of degree `q` with the Ramanujan
bound; the supersingular networks at every prime level are among them (`every_level_vals`). The band is closed
(`band_isClosed`), so a limit of network values is in it (`band_of_mem_closure`). **`wave_root_of_network_limit`**,
**`rp_of_network_limits`**: a wave whose `λ_p` is a limit of network values at `p` is a root at `p`, and if every wave is,
`RamanujanPetersson` holds. **`rp_iff_network_limits`**: given `NetworkDense p` at every prime, the network's values fill the
band at `p`, `RamanujanPetersson` is exactly that every wave's `λ_p` is a limit of network values.

**Triviality check.** `band_of_mem_closure` is the closedness of the band; the content is the direction it points: what is
proved on the network passes to every limit of it. `NetworkDense` is not proved here: `Serre.lean` derives it from Serre's moments
(`SerreMoments`, the equidistribution of the eigenvalues of `T_p` on the networks as the level grows). The tree has Serre's law
with its mass and moments (`RH.HeckeAngleLaw.plancherel`, `plancherel_mass`, `plancherel_moment`) and cites his theorem without
proving it. There is no Jacquet–Langlands map from the definite network to the
level-1 waves: the forms of a definite quaternion algebra go to discrete series at `∞`, the waves are principal series there
([classical]; `JacquetLanglands` appears in the tree only as a name in `Vendor/Nov01/RicciBrandt/IharaRicciOperator.lean`).

**What is not here.** The box inequality at weak coupling; `NetworkDense`; the definite `U(N)` network's root.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PastExtremal

open Real RH.HeckeHoles RH.WaveDoors RH.TransferOperator RH.OneBox RH.ClosedLine.FullStep RH.ClassGaugeBridge YangMills
open RH.GravityLaw.WaveRamanujan RH.BilliardBound

/-! ## The bridge -/

/-- **The network's ratio** at `q`: its Ramanujan bound `2√q` over its vacuum's `q + 1`. -/
def netRatio (q : ℝ) : ℝ := 2 * √q / (q + 1)

theorem netRatio_pos {q : ℝ} (hq : 1 < q) : 0 < netRatio q := by
  unfold netRatio
  have : 0 < √q := Real.sqrt_pos.2 (by linarith)
  positivity

theorem netRatio_lt_one {q : ℝ} (hq : 1 < q) : netRatio q < 1 := by
  unfold netRatio
  rw [div_lt_one (by linarith)]
  have h1 : 1 < √q := (Real.lt_sqrt zero_le_one).2 (by linarith)
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ q by linarith)
  nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h1)]

/-- **The bridge**: at the coupling matched to `q`, one link of `SU(2)` has the network's ratio. -/
theorem link_is_network {q : ℝ} (hq : 1 < q) : YMCentre.Toy2D.cHat (2 * couplingStar q) 1 = netRatio q := by
  have h := RH.ClosedLine.Overspin.link_mass hq
  unfold netRatio
  rw [eq_div_iff (by linarith)]
  linarith

/-! ## To the `SU(2)` lattice -/

/-- **Every state above the vacuum, in every volume, has at most the network's ratio to the fourth power**, at the matched
coupling. -/
theorem excited_at_network {q : ℝ} (hq : 1 < q) (L : ℕ) [NeZero L] : low L (2 * couplingStar q) ≤ netRatio q ^ 4 := by
  rw [← link_is_network hq]
  exact low_le (RH.ClosedLine.two_couplingStar_pos hq)

/-- **The network's root carried to the `SU(2)` lattice through one box.** At the coupling matched to `q`: if one box of side
`L₀` pays the vacuum's share for a ratio `r` below the network's, the transfer operator of every side `L ≥ 2L₀` is a strict root
at `q`. -/
theorem su2_root_of_box {q : ℝ} (hq : 1 < q) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) [NeZero (2 * L₀)] {r : ℝ} (hr0 : 0 < r)
    (hr : r < netRatio q)
    (h : 160 * (low (2 * L₀) (2 * couplingStar q) ^ (L₀ - 2) * boxZ 2 (2 * couplingStar q) 2 (2 * L₀) (2 * L₀) (2 * L₀)) ≤
      r ^ L₀ * boxZ 2 (2 * couplingStar q) L₀ (2 * L₀) (2 * L₀) (2 * L₀))
    (L : ℕ) [NeZero L] (hL : 2 * L₀ ≤ L) : StrictRootAt q (transfer 2 L (2 * couplingStar q)) := by
  have e := link_is_network hq
  have hR : HasRatio (transfer 2 L (2 * couplingStar q)) r :=
    ratio_of_one_box (RH.ClosedLine.two_couplingStar_pos hq) hL₀ hr0 (hr.trans (netRatio_lt_one hq)) h L hL
  exact (pastBy_one_iff (by linarith) _).1
    (pastBy_of_ratio hq hR (by rw [e]; exact hr) (by rw [e, one_mul]; exact hr.le))

/-- **The same with the box bounded by its number of sites**, in the network's ratio alone. -/
theorem su2_root_of_orbits {q : ℝ} (hq : 1 < q) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {r : ℝ} (hr0 : 0 < r) (hr : r < netRatio q)
    (h : 160 * ((netRatio q ^ 4) ^ (L₀ - 2) * exp (96 * L₀ ^ 4 * (2 * couplingStar q))) ≤ r ^ L₀)
    (L : ℕ) [NeZero L] (hL : 2 * L₀ ≤ L) : StrictRootAt q (transfer 2 L (2 * couplingStar q)) := by
  have e := link_is_network hq
  have hR : HasRatio (transfer 2 L (2 * couplingStar q)) r :=
    ratio_of_orbits (RH.ClosedLine.two_couplingStar_pos hq) hL₀ hr0 (hr.trans (netRatio_lt_one hq)) (by rw [e]; exact h) L hL
  exact (pastBy_one_iff (by linarith) _).1
    (pastBy_of_ratio hq hR (by rw [e]; exact hr) (by rw [e, one_mul]; exact hr.le))

/-! ## To `SU(N)`, `N ≥ 3`: the quark's link as the ratio -/

/-- At strong coupling the quark's link of `SU(N)` is the network's ratio at some `q > 1`. -/
theorem exists_matched {N : ℕ} [NeZero N] (hN : 3 ≤ N) {β : ℝ} (hβ : 0 < β) (hb : β ≤ 1 / 2) :
    ∃ q, 1 < q ∧ netRatio q = RH.ColourOrbits.quarkLink N β :=
  RH.ClosedLine.Overspin.exists_q (RH.ColourOrbits.quarkLink_pos hN hβ hb) (RH.ColourOrbits.quarkLink_lt_one hN hβ.le hb)

/-- **The root on the `SU(N)` lattice, `N ≥ 3`, through one box**, at a `q` whose ratio is the quark's link. -/
theorem colour_root_of_orbits {N : ℕ} [NeZero N] (hN : 3 ≤ N) {β : ℝ} (hβ : 0 < β) (hb : β ≤ 1 / 2) {q : ℝ} (hq : 1 < q)
    (hm : netRatio q = RH.ColourOrbits.quarkLink N β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {r : ℝ} (hr0 : 0 < r) (hr : r < netRatio q)
    (h : 160 * ((netRatio q ^ 4) ^ (L₀ - 2) * exp (96 * L₀ ^ 4 * β)) ≤ r ^ L₀) (L : ℕ) [NeZero L] (hL : 2 * L₀ ≤ L) :
    StrictRootAt q (transfer N L β) := by
  have hx := RH.ColourOrbits.quarkLink_pos hN hβ hb
  have hx1 := RH.ColourOrbits.quarkLink_lt_one hN hβ.le hb
  have hR : HasRatio (transfer N L β) r :=
    RH.ColourOrbits.ratio_of_orbits hβ.le (RH.ColourOrbits.one_quark hN hβ.le hb) hx.le hx1.le hL₀ hr0
      (hr.trans (netRatio_lt_one hq)) (by rw [← hm]; exact h) L hL
  have e := link_is_network hq
  exact (pastBy_one_iff (by linarith) _).1
    (pastBy_of_ratio hq hR (by rw [e]; exact hr) (by rw [e, one_mul]; exact hr.le))

/-! ## To the waves, through closure -/

theorem brandtStep_hole {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) (l : ℝ) : (brandtStep F).hole l = l := by
  have : (F.q : ℝ) + 1 ≠ 0 := by positivity
  simp only [Step.hole, brandtStep]; field_simp

/-- **The network's values at `q`**: the values above the vacuum of every network of degree `q` with the Ramanujan bound. -/
def networkVals (q : ℕ) : Set ℝ :=
  {l | ∃ (ι : Type) (_ : Fintype ι) (F : HalfStepFamily ι), F.q = q ∧ F.Ramanujan ∧ l ∈ (brandtStep F).vals}

/-- Every network value is in the band. -/
theorem networkVals_band {q : ℕ} {l : ℝ} (hl : l ∈ networkVals q) : Band l q := by
  obtain ⟨ι, _, F, hFq, hR, hl⟩ := hl
  have h := brandt_root F hR l hl
  rw [brandtStep_hole] at h
  subst hFq
  exact h

/-- The supersingular networks of every prime level are among them. -/
theorem every_level_vals (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))] (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p)
    [NeZero (ℓ : ℕ)] :
    ∃ F : HalfStepFamily ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A)), F.q = ℓ ∧
      (brandtStep F).vals ⊆ networkVals ℓ := by
  obtain ⟨F, h1, -, -, h4⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp
    (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ)
    (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ)
  exact ⟨F, h1, fun l hl => ⟨_, inferInstance, F, h1, h4, hl⟩⟩

/-- The band is closed. -/
theorem band_isClosed (q : ℝ) : IsClosed {l : ℝ | Band l q} :=
  isClosed_le (continuous_pow 2) continuous_const

/-- **A limit of network values is in the band.** -/
theorem band_of_mem_closure {q : ℕ} {x : ℝ} (hx : x ∈ closure (networkVals q)) : Band x q :=
  closure_minimal (fun _ hl => networkVals_band hl) (band_isClosed (q : ℝ)) hx

/-- **The waves inherit the network's root through closure**: a wave whose `λ_p` is a limit of network values at `p` is a root
at `p`. -/
theorem wave_root_of_network_limit {lam : ℕ → ℂ} {p : ℕ} (h : (lam p).re ∈ closure (networkVals p)) :
    (waveStep lam p).Root := by
  intro l hl
  simp only [waveStep, Set.mem_singleton_iff] at hl
  subst hl
  rw [waveStep_hole]
  exact band_of_mem_closure h

/-- **Ramanujan–Petersson from the network**: if every wave's `λ_p` is a limit of network values at `p`, `RamanujanPetersson`. -/
theorem rp_of_network_limits
    (h : ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime → (lam p).re ∈ closure (networkVals p)) :
    RamanujanPetersson :=
  rp_iff_root.2 fun ψ s lam hw p hp => wave_root_of_network_limit (h ψ s lam hw p hp)

/-- **The open converse on the network side**: the network's values fill the band at `q` (Serre's equidistribution). -/
def NetworkDense (q : ℕ) : Prop := ∀ l : ℝ, Band l q → l ∈ closure (networkVals q)

/-- **Given the network fills the band, Ramanujan–Petersson is the carry-over**: every wave's `λ_p` is a limit of network
values at `p`. -/
theorem rp_iff_network_limits (hD : ∀ p : ℕ, p.Prime → NetworkDense p) :
    RamanujanPetersson ↔
      ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime → (lam p).re ∈ closure (networkVals p) :=
  ⟨fun hRP ψ s lam hw p hp => hD p hp _ ((rp_iff_band.1 hRP) ψ s lam hw p hp), rp_of_network_limits⟩

end RH.PastExtremal

#print axioms RH.PastExtremal.link_is_network
#print axioms RH.PastExtremal.excited_at_network
#print axioms RH.PastExtremal.su2_root_of_box
#print axioms RH.PastExtremal.su2_root_of_orbits
#print axioms RH.PastExtremal.exists_matched
#print axioms RH.PastExtremal.colour_root_of_orbits
#print axioms RH.PastExtremal.networkVals_band
#print axioms RH.PastExtremal.every_level_vals
#print axioms RH.PastExtremal.band_of_mem_closure
#print axioms RH.PastExtremal.wave_root_of_network_limit
#print axioms RH.PastExtremal.rp_of_network_limits
#print axioms RH.PastExtremal.rp_iff_network_limits
