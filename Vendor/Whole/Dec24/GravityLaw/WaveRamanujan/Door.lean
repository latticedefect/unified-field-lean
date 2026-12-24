import Vendor.Whole.Dec22.HartnollAdelic.SymPowerDoor
import Vendor.Whole.Dec22.HartnollAdelic.RankinAverage
import Vendor.Whole.Dec22.HartnollAdelic.WaveGlue
import Vendor.Whole.Dec22.HartnollAdelic.HYLevel

/-!
# Ramanujan–Petersson inside the wave theorems

For every odd Hecke wave `ψ` (`RH.BilliardBound.HeckeWave ψ s lam`) and every prime `p`:

* `unterberger84_iff_ramanujan`: Unterberger's weak Theorem 8.4 at a point where `ψ ≠ 0` holds exactly when
  `(Re λ_p)² ≤ 4p`. The boost decay that `RH.BilliardBound.unterberger84_iff` asks for is the wave's boundedness
  (`HeckeWave.bounded`, `boostDecay_of_bounded`); the eigenvalue is real (`HeckeWave.lam_real`).
* `RamanujanPetersson`: the statement `(Re λ_p)² ≤ 4p` for every Hecke wave and prime. `rp_iff_unterberger`,
  `rp_iff_symTrivial` restate it as Unterberger's bound and as the trivial bound on every symmetric power.
* Under it: `wave_adelic_rp` (the glued factor of `RH.Glue.wave_adelic` over any finite set of primes is a pure phase on
  the half line, with `RamanujanPetersson` in place of the strict bound `λ_p² < 4p`), `hy_level_waves` (Hartnoll–Yang's photon limit with the waves as the cusp
  states), `symTrivial_two_rp` (the trivial bound on the symmetric square).
-/

set_option autoImplicit false

namespace RH.GravityLaw.WaveRamanujan

open RH.BilliardBound Complex Filter Topology
open UpperHalfPlane hiding I
open RH.HeckeTau (up down coe_up coe_down)
open scoped ComplexConjugate

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- A Hecke wave has period one on `ℍ`. -/
theorem per (h : HeckeWave ψ s lam) : Per (fun z : ℍ => ψ z) := by
  intro n z
  simp only
  rw [← UpperHalfPlane.modular_T_zpow_smul z n, h.inv]

/-- The Hecke relation with the real eigenvalue `Re λ_p`. -/
theorem heckeOp_re (h : HeckeWave ψ s lam) (p : ℕ) [Fact p.Prime] :
    ∀ z, heckeOp p (fun w : ℍ => ψ w) z = ((lam p).re : ℂ) * ψ z := by
  intro z
  have hl : ((lam p).re : ℂ) = lam p := Complex.ext rfl (by simp [h.lam_real Fact.out])
  rw [hl, ← h.hecke p Fact.out z, heckeOp]
  simp only [coe_up, coe_down, Int.cast_natCast]

/-- A Hecke wave decays along the boost at every point (it is bounded). -/
theorem boostDecay (h : HeckeWave ψ s lam) (p : ℕ) [Fact p.Prime] (z₀ : ℍ) :
    BoostDecay p (fun z : ℍ => ψ z) z₀ := by
  obtain ⟨B, -, hB⟩ := h.bounded
  exact boostDecay_of_bounded p hB z₀

/-- A Hecke wave is nonzero at some point of `ℍ`. -/
theorem exists_ne (h : HeckeWave ψ s lam) : ∃ z₀ : ℍ, ψ z₀ ≠ 0 := by
  obtain ⟨q, hq, hψq⟩ := h.ne
  exact ⟨⟨q.1 + q.2 * I, by simpa using hq.2.2.1⟩, hψq⟩

/-- For every Hecke wave, every prime `p` and every `z₀` with `ψ(z₀) ≠ 0`: Unterberger's weak Theorem 8.4
at `z₀` holds exactly when `(Re λ_p)² ≤ 4p`. On the path: the door of `RH.BilliardBound.unterberger84_iff` with its
boost-decay input discharged by the wave's boundedness. -/
theorem unterberger84_iff_ramanujan (h : HeckeWave ψ s lam) (p : ℕ) [Fact p.Prime] {z₀ : ℍ} (h0 : ψ z₀ ≠ 0) :
    Unterberger84 p (fun z : ℍ => ψ z) z₀ ↔ (lam p).re ^ 2 ≤ 4 * p :=
  unterberger84_iff p (per h) (heckeOp_re h p) h0 (boostDecay h p z₀)

/-- The same with Satake parameters: Unterberger's bound at `z₀` is the trivial bound on every symmetric power. -/
theorem unterberger84_iff_symTrivial' (h : HeckeWave ψ s lam) (p : ℕ) [Fact p.Prime] {z₀ : ℍ} (h0 : ψ z₀ ≠ 0)
    {α β : ℂ} (hs : α + β = (((lam p).re / √(p : ℝ) : ℝ) : ℂ)) (hm : α * β = 1) :
    Unterberger84 p (fun z : ℍ => ψ z) z₀ ↔ ∀ k, SymTrivial p α β k :=
  unterberger84_iff_symTrivial p (per h) (heckeOp_re h p) h0 (boostDecay h p z₀) hs hm

/-! ## Ramanujan–Petersson as one statement -/

/-- **Ramanujan–Petersson for the odd Hecke waves**: `(Re λ_p)² ≤ 4p` at every prime, for every odd Hecke wave.
On the path: the input at the finite places of `RH.Glue.wave_adelic` and the cusp bound of `hy_level_photon`. -/
def RamanujanPetersson : Prop :=
  ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p

/-- `RamanujanPetersson` is Unterberger's weak Theorem 8.4 at every point where the wave is nonzero. -/
theorem rp_iff_unterberger : RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ (p : ℕ) [Fact p.Prime] (z₀ : ℍ), ψ z₀ ≠ 0 →
      Unterberger84 p (fun z : ℍ => ψ z) z₀ := by
  constructor
  · intro hRP ψ s lam h p _ z₀ h0
    exact (unterberger84_iff_ramanujan h p h0).2 (hRP ψ s lam h p Fact.out)
  · intro hU ψ s lam h p hp
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨z₀, h0⟩ := exists_ne h
    exact (unterberger84_iff_ramanujan h p h0).1 (hU ψ s lam h p z₀ h0)

/-- `RamanujanPetersson` is the trivial bound on every symmetric power, for the Satake parameters at every prime. -/
theorem rp_iff_symTrivial : RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ (p : ℕ) [Fact p.Prime] (α β : ℂ),
      α + β = (((lam p).re / √(p : ℝ) : ℝ) : ℂ) → α * β = 1 → ∀ k, SymTrivial p α β k := by
  constructor
  · intro hRP ψ s lam h p _ α β hs hm
    exact (ramanujan_iff_symTrivial p hs hm).1 (hRP ψ s lam h p Fact.out)
  · intro hS ψ s lam h p hp
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨α, β, hs, hm⟩ := exists_satake ((lam p).re / √(p : ℝ))
    exact (ramanujan_iff_symTrivial p hs hm).2 (hS ψ s lam h p α β hs hm)

/-- `(Re λ)² ≤ 4p` gives `|Re λ| ≤ 2√p`. -/
theorem abs_le_of_sq_le {p : ℕ} {x : ℝ} (hR : x ^ 2 ≤ 4 * p) : |x| ≤ 2 * √(p : ℝ) := by
  rw [← Real.sqrt_sq_eq_abs, show 2 * √(p : ℝ) = √(4 * p) by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt hR

/-- **The trivial bound on the symmetric square**, under `RamanujanPetersson`: `SymTrivial p α β 2` for the Satake
parameters of every wave at every prime. -/
theorem symTrivial_two_rp (hRP : RamanujanPetersson) (h : HeckeWave ψ s lam) (p : ℕ) [Fact p.Prime] {α β : ℂ}
    (hs : α + β = (((lam p).re / √(p : ℝ) : ℝ) : ℂ)) (hm : α * β = 1) : SymTrivial p α β 2 :=
  (rp_iff_symTrivial.1 hRP) ψ s lam h p α β hs hm 2

/-- **The trivial bound on the first symmetric power, for every wave**: `SymTrivial p α β 1` for the Satake parameters of
every odd Hecke wave at every prime, from Hecke's bound `‖λ_p‖ ≤ p + 1` (`HeckeWave.lam_le`). On the path: the `k = 1`
member of `rp_iff_symTrivial` with no input. -/
theorem symTrivial_one_wave (h : HeckeWave ψ s lam) (p : ℕ) [Fact p.Prime] {α β : ℂ}
    (hs : α + β = (((lam p).re / √(p : ℝ) : ℝ) : ℂ)) (hm : α * β = 1) : SymTrivial p α β 1 :=
  symTrivial_one p hs hm ((Complex.abs_re_le_norm _).trans (h.lam_le Fact.out))

/-! ## The corollaries -/

/-- **The glue on every Hecke wave**, under `RamanujanPetersson`: for every finite set `S` of primes there are Satake
angles with `Re λ_p = 2√p cos θ_p` on `S`, and Hartnoll–Yang's glued factor over `∞` and `S` is a pure phase at every point
of the half line. On the path: `RH.Glue.wave_adelic` with its strict temperedness input `λ_p² < 4p` replaced by
`RamanujanPetersson`'s `≤`. -/
theorem wave_adelic_rp (hRP : RamanujanPetersson) (h : HeckeWave ψ s lam) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ θ : ℕ → ℝ, (∀ p ∈ S, (lam p).re = 2 * √(p : ℝ) * Real.cos (θ p)) ∧
      ∀ w : ℂ, w.re = 1 / 2 →
        ‖RH.Glue.gammaR (1 + s.im * I) w / RH.Glue.gammaR (conj (1 + (s.im : ℂ) * I)) (1 - w) *
          ∏ p ∈ S, RH.Glue.gammaP (θ p) p w‖ = 1 := by
  have hq : ∀ p ∈ S, (0 : ℝ) < p := fun p hp => by exact_mod_cast (hS p hp).pos
  have hang : ∀ p ∈ S, ∃ θ : ℝ, (lam p).re = 2 * √(p : ℝ) * Real.cos θ := fun p hp =>
    RH.BoostRotation.angle_of_ramanujan (hq p hp) (abs_le_of_sq_le (hRP ψ s lam h p (hS p hp)))
  classical
  let θ : ℕ → ℝ := fun p => if hp : p ∈ S then Classical.choose (hang p hp) else 0
  have hθ : ∀ p ∈ S, (lam p).re = 2 * √(p : ℝ) * Real.cos (θ p) := by
    intro p hp
    simp only [θ, dif_pos hp]
    exact Classical.choose_spec (hang p hp)
  refine ⟨θ, hθ, fun w hw => ?_⟩
  have hne : RH.Glue.gammaR (1 + s.im * I) w ≠ 0 := by
    apply RH.Glue.gammaR_ne_zero
    simp [hw]
    norm_num
  refine RH.Glue.adelic_phase S θ (fun p hp => (hS p hp).pos) hw hne fun p hp => ?_
  exact RH.Glue.local_ne_zero (by exact_mod_cast (hS p hp).one_lt) (θ p) hw

/-- **`RH.Glue.wave_adelic` with `RamanujanPetersson` as its one input**: Hartnoll–Yang's wave, and at every finite set
of primes Satake angles and a glued factor of norm one on the half line. -/
theorem wave_adelic_of_rp (hRP : RamanujanPetersson) : ∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ),
    HeckeWave ψ s lam ∧ s.re = 1 / 2 ∧ (∀ p : ℕ, p.Prime → (lam p).im = 0) ∧
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∃ θ : ℕ → ℝ, (∀ p ∈ S, (lam p).re = 2 * √(p : ℝ) * Real.cos (θ p)) ∧
        ∀ w : ℂ, w.re = 1 / 2 →
          ‖RH.Glue.gammaR (1 + s.im * I) w / RH.Glue.gammaR (conj (1 + (s.im : ℂ) * I)) (1 - w) *
            ∏ p ∈ S, RH.Glue.gammaP (θ p) p w‖ = 1 := by
  obtain ⟨ψ, s, lam, h, hreal⟩ := exists_heckeWave
  exact ⟨ψ, s, lam, h, h.half, hreal, fun S hS => wave_adelic_rp hRP h S hS⟩

/-- The states of Hartnoll–Yang's `ℓ = 0` sector built from a finite family of waves: the photon `none` with `λ = p + 1`,
and the wave `i` with `Re λ_p` of its eigenvalue. -/
noncomputable def waveStates {ι : Type*} (lamW : ι → ℕ → ℂ) : Option ι → ℕ → ℝ :=
  fun a p => a.elim ((p : ℝ) + 1) fun i => (lamW i p).re

/-- **Hartnoll–Yang's photon limit with the waves as cusp states**, under `RamanujanPetersson`: for a finite family of
Hecke waves and a nonempty finite set `S` of primes, at every real `σ > 1` the free energy density of
`Z_M = ∑_a L_a(σ)^M` tends to `log L_photon(σ)` and the photon's share of `Z_M` tends to `1`. On the path:
`hy_level_photon` with its cusp bound supplied for the waves. -/
theorem hy_level_waves (hRP : RamanujanPetersson) {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : ι → ℂ → ℂ)
    (s : ι → ℂ) (lamW : ι → ℕ → ℂ) (hW : ∀ i, HeckeWave (ψ i) (s i) (lamW i)) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hne : S.Nonempty) {σ : ℝ} (hσ : 1 < σ) :
    Tendsto (fun M : ℕ => Real.log (∑ a, hyL S (waveStates lamW a) σ ^ M) / M) atTop
        (𝓝 (Real.log (hyL S (fun p => (p : ℝ) + 1) σ))) ∧
      Tendsto (fun M : ℕ => (∑ a, hyL S (waveStates lamW a) σ ^ M) / hyL S (fun p => (p : ℝ) + 1) σ ^ M) atTop
        (𝓝 1) := by
  refine hy_level_photon hS hne (waveStates lamW) none (fun p _ => rfl) (fun a ha p hp => ?_) hσ
  obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 ha
  exact abs_le_of_sq_le (hRP (ψ i) (s i) (lamW i) (hW i) p (hS p hp))

end RH.GravityLaw.WaveRamanujan
