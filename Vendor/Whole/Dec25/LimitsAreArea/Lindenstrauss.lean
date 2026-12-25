import Vendor.Whole.Dec25.LimitsAreArea.VagueLimits
import Vendor.Whole.Dec22.HartnollAdelic.WaveLOne
import Vendor.Whole.Dec21.BilliardBound.HeckeCoset

/-!
# Lindenstrauss's route to `LimitsAreArea`: the three parts as statements, and the elementary Hecke inputs

Lindenstrauss's proof (Ann. of Math. 163 (2006)) has three parts:
1. **the microlocal lift** (Zelditch, Wolpert; Lindenstrauss's construction with raising operators): a weak limit `ν` of
   `|ψ_j|² dA` lifts to a measure `μ` on `SL₂(ℤ)\SL₂(ℝ)`, the unit tangent bundle, invariant under the geodesic flow
   `g ↦ g a(t)`, `a(t) = diag(e^{t/2}, e^{−t/2})`, that projects to `ν`;
2. **Hecke recurrence and positive entropy** (Bourgain–Lindenstrauss, Comm. Math. Phys. 2003): `μ` is recurrent under the
   Hecke correspondences at a prime, and the mass of every small Bowen tube `x u⁻(s₁) a(t) u⁺(s₂)`, `|sᵢ| < ε`, `|t| < 1`,
   is `O(ε^κ)`, which forces positive entropy on almost every ergodic component;
3. **measure rigidity** (Lindenstrauss): such a measure, of finite mass on a fundamental domain, is a multiple of Haar measure.

Here the unit tangent bundle is `SL₂(ℝ)` inside the `2 × 2` real matrices `M2`, with Haar measure written in Iwasawa
coordinates `g = n(x) a(y) k(θ)`, `dμ = dx dy dθ / y²` (`haarSL`). The three parts are the named Props `MicrolocalLift`,
`BourgainLindenstrauss` and `MeasureRigidity`.

Proved here (elementary, from the Hecke relations; used by name: `HeckeWave.euler_one`, `HeckeRec`
(`Vendor/Whole/Dec22/HartnollAdelic/WaveLOne.lean`, `WaveEuler.lean`), `HeckeWave.heckeOp_eq`
(`Vendor/Whole/Dec22/HartnollAdelic/WaveCoeff.lean`), `heckeOp_eq_sum`, `rgen` (`Vendor/Whole/Dec21/BilliardBound/HeckeCoset.lean`)):
* `hecke_square`, `hecke_dichotomy`: with `b(p) = λ_p/√p`, `b(p²) = b(p)² − 1`, so `|b(p)| ≥ ½` or `|b(p²)| ≥ ¾` at every prime:
  the amplifier input of Bourgain–Lindenstrauss.
* `hecke_pointwise`: `|λ_p|² |ψ(z)|² ≤ (p + 1) ∑_{k ≤ p} |ψ(α_k z)|²` over the `p + 1` Hecke neighbours of `z`: the mass at `z`
  is seen by its Hecke neighbours, the pointwise form of Hecke recurrence.

Not written: the join `MicrolocalLift ∧ BourgainLindenstrauss ∧ MeasureRigidity → LimitsAreArea`. It needs the projection of
`haarSL` to the table (`2π` times the area, from `proj (n(x) a(y) k(θ)) = x + iy`), and `MicrolocalLift` as stated only
tests functions supported in the open table, so it does not see a possible mass of `ν` on the walls; a version tested on all
of `C_c(ℍ)` needs the lift to be invariant under the reflection `z ↦ −z̄` as well.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.LimitsAreAreaProof

open scoped Topology ENNReal NNReal MatrixGroups
open UpperHalfPlane MeasureTheory Set Filter RH.BilliardBound RH.GravityLaw.WaveBasis RH.GravityLaw.ClassicalLimit

/-! ## 1. The Hecke relations: the elementary inputs -/

section Hecke

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- **`b(p²) = b(p)² − 1`** for the normalised Hecke eigenvalues `b(p) = λ_p/√p` of a wave. -/
theorem hecke_square (h : HeckeWave ψ s lam) :
    ∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      ∀ p : ℕ, p.Prime → b (p * p) = b p ^ 2 - 1 := by
  obtain ⟨C₁, b, -, hHR, -, -, hbp, -⟩ := h.euler_one
  refine ⟨b, hHR, hbp, fun p hp => ?_⟩
  have h1 := hHR.hecke p hp p hp.pos
  rw [if_pos dvd_rfl, Nat.div_self hp.pos, hHR.one] at h1
  rw [sq]
  linear_combination -h1

/-- **At every prime one of `b(p)`, `b(p²)` is large**: `|b(p)| ≥ ½` or `|b(p²)| ≥ ¾`. -/
theorem hecke_dichotomy (h : HeckeWave ψ s lam) :
    ∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      ∀ p : ℕ, p.Prime → 1 / 2 ≤ ‖b p‖ ∨ 3 / 4 ≤ ‖b (p * p)‖ := by
  obtain ⟨b, hHR, hbp, hsq⟩ := hecke_square h
  refine ⟨b, hHR, hbp, fun p hp => ?_⟩
  by_cases h1 : 1 / 2 ≤ ‖b p‖
  · exact Or.inl h1
  · right
    push Not at h1
    rw [hsq p hp]
    have h3 : ‖b p ^ 2‖ ≤ 1 / 4 := by
      rw [norm_pow]
      nlinarith [norm_nonneg (b p)]
    have h4 := norm_sub_norm_le (1 : ℂ) (b p ^ 2)
    rw [norm_one, norm_sub_rev] at h4
    linarith

/-- **The mass at a point is seen by its `p + 1` Hecke neighbours**:
`|λ_p|² |ψ(z)|² ≤ (p + 1) ∑_{k ≤ p} |ψ(α_k z)|²`, `α_k z ∈ {pz, (z + j)/p}`. -/
theorem hecke_pointwise (h : HeckeWave ψ s lam) (p : ℕ) [Fact p.Prime] (z : ℍ) :
    ‖lam p‖ ^ 2 * ‖ψ z‖ ^ 2 ≤ (p + 1) * ∑ k ∈ Finset.range (p + 1), ‖ψ (rgen p k z)‖ ^ 2 := by
  have e : lam p * ψ z = ∑ k ∈ Finset.range (p + 1), ψ (rgen p k z) := by
    rw [← h.heckeOp_eq p z, heckeOp_eq_sum]
  have h1 : ‖lam p‖ * ‖ψ z‖ ≤ ∑ k ∈ Finset.range (p + 1), ‖ψ (rgen p k z)‖ := by
    rw [← norm_mul, e]
    exact norm_sum_le _ _
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.range (p + 1)) (f := fun k => ‖ψ (rgen p k z)‖)
  rw [Finset.card_range] at h2
  push_cast at h2
  calc ‖lam p‖ ^ 2 * ‖ψ z‖ ^ 2 = (‖lam p‖ * ‖ψ z‖) ^ 2 := by ring
    _ ≤ (∑ k ∈ Finset.range (p + 1), ‖ψ (rgen p k z)‖) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ ≤ _ := h2

end Hecke

/-! ## 2. The unit tangent bundle `SL₂(ℝ)` and its flows -/

/-- `2 × 2` real matrices. -/
abbrev M2 : Type := Fin 2 → Fin 2 → ℝ

/-- The product of matrices. -/
def mmul (g h : M2) : M2 := fun i j => ∑ k, g i k * h k j

/-- The determinant. -/
def det2 (g : M2) : ℝ := g 0 0 * g 1 1 - g 0 1 * g 1 0

/-- The geodesic flow, `a(t) = diag(e^{t/2}, e^{−t/2})`. -/
def aflow (t : ℝ) : M2 := ![![Real.exp (t / 2), 0], ![0, Real.exp (-(t / 2))]]

/-- The unstable horocycle `u⁺(x) = [[1, x], [0, 1]]`. -/
def uplus (x : ℝ) : M2 := ![![1, x], ![0, 1]]

/-- The stable horocycle `u⁻(x) = [[1, 0], [x, 1]]`. -/
def uminus (x : ℝ) : M2 := ![![1, 0], ![x, 1]]

/-- The rotation `k(θ)`. -/
def rot (θ : ℝ) : M2 := ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

/-- An element of `SL₂(ℤ)` as a real matrix. -/
def gamZ (γ : SL(2, ℤ)) : M2 := fun i j => ((γ : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ)

/-- The projection to the half plane, `g ↦ g · i = (ai + b)/(ci + d)`. -/
def proj (g : M2) : ℂ := (g 0 0 * Complex.I + g 0 1) / (g 1 0 * Complex.I + g 1 1)

/-- Iwasawa coordinates `(x, y, θ) ↦ n(x) a(y) k(θ)`, `a(y) = diag(√y, 1/√y)`. -/
def iwasawa (p : ℝ × ℝ × ℝ) : M2 :=
  mmul (mmul (uplus p.1) ![![Real.sqrt p.2.1, 0], ![0, (Real.sqrt p.2.1)⁻¹]]) (rot p.2.2)

/-- **Haar measure of `SL₂(ℝ)`**, `dx dy dθ / y²` on `n(x) a(y) k(θ)`, `y > 0`, `0 ≤ θ < 2π`. -/
def haarSL : Measure M2 :=
  Measure.map iwasawa (((volume : Measure (ℝ × ℝ × ℝ)).restrict (univ ×ˢ (Ioi 0 ×ˢ Ico 0 (2 * Real.pi)))).withDensity
    fun p => ENNReal.ofReal (p.2.1 ^ 2)⁻¹)

/-- `μ` is a measure on `SL₂(ℝ)`, invariant under `SL₂(ℤ)` on the left and the geodesic flow on the right, of finite mass
over the closed fundamental domain `|Re z| ≤ ½, |z| ≥ 1`. -/
structure IsFlowMeasure (μ : Measure M2) : Prop where
  locFin : IsLocallyFiniteMeasure μ
  sl : μ {g | det2 g ≠ 1} = 0
  left : ∀ γ : SL(2, ℤ), μ.map (mmul (gamZ γ)) = μ
  flow : ∀ t : ℝ, μ.map (fun g => mmul g (aflow t)) = μ
  finite : μ (proj ⁻¹' {w : ℂ | |w.re| ≤ 1 / 2 ∧ 1 ≤ Complex.normSq w}) < ⊤

/-- `μ` lifts `ν` over the open table: `∫ f dν = ∫_{g · i ∈ tile} f(g · i) dμ` for every continuous `f` of compact support
inside the table. -/
def LiftsOnTable (ν : Measure ℍ) (μ : Measure M2) : Prop :=
  ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ UpperHalfPlane.coe '' tile →
    ∫ z, f z ∂ν = ∫ g in proj ⁻¹' (UpperHalfPlane.coe '' tile), f (proj g) ∂μ

/-- **Part 1, the microlocal lift** (named Prop): every weak limit of the wave measures lifts to a flow-invariant measure. -/
def MicrolocalLift : Prop :=
  ∀ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ) (hb : IsWaveBasis b ψ s lam)
    (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ ν : ProbabilityMeasure ℍ, Tendsto (fun n => waveP hb (φ n)) atTop (𝓝 ν) →
      ∃ μ : Measure M2, IsFlowMeasure μ ∧ LiftsOnTable ν μ

/-- **Hecke recurrence at the prime `p`** (Lindenstrauss's definition): for every measurable `B`, almost every `g ∈ B` returns
to `SL₂(ℤ) B` under the primitive Hecke correspondences `T_{pⁿ}` for infinitely many `n`. -/
def HeckeRecurrent (p : ℕ) (μ : Measure M2) : Prop :=
  ∀ B : Set M2, MeasurableSet B → ∀ᵐ g ∂(μ.restrict B), ∃ᶠ n : ℕ in atTop, ∃ A : Fin 2 → Fin 2 → ℤ,
    A 0 0 * A 1 1 - A 0 1 * A 1 0 = (p : ℤ) ^ n ∧ ¬ (∀ i j, (p : ℤ) ∣ A i j) ∧ ∃ γ : SL(2, ℤ),
      mmul (gamZ γ) (mmul (fun i j => (p : ℝ) ^ (-(n : ℝ) / 2) * (A i j : ℝ)) g) ∈ B

/-- **The Bourgain–Lindenstrauss tube bound**: Bowen tubes `g u⁻(s₁) a(t) u⁺(s₂)`, `|sᵢ| < ε`, `|t| < 1`, around points of a
compact set have mass `O(ε^κ)`. -/
def TubeBound (μ : Measure M2) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ R : ℝ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : M2, det2 g = 1 → (∀ i j, |g i j| ≤ R) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      μ {h | ∃ s₁ s₂ t : ℝ, |s₁| < ε ∧ |s₂| < ε ∧ |t| < 1 ∧
        h = mmul g (mmul (mmul (uminus s₁) (aflow t)) (uplus s₂))} ≤ C * ENNReal.ofReal (ε ^ κ)

/-- **Part 2, Bourgain–Lindenstrauss** (named Prop): every lift of a weak limit is Hecke-recurrent at every prime and satisfies
the tube bound. -/
def BourgainLindenstrauss : Prop :=
  ∀ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ) (hb : IsWaveBasis b ψ s lam)
    (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ ν : ProbabilityMeasure ℍ, Tendsto (fun n => waveP hb (φ n)) atTop (𝓝 ν) →
      ∀ μ : Measure M2, IsFlowMeasure μ → LiftsOnTable ν μ → (∀ p : ℕ, p.Prime → HeckeRecurrent p μ) ∧ TubeBound μ

/-- **Part 3, Lindenstrauss's measure rigidity** (named Prop): a flow-invariant measure that is Hecke-recurrent at some prime
and satisfies the tube bound is a multiple of Haar measure. -/
def MeasureRigidity : Prop :=
  ∀ μ : Measure M2, IsFlowMeasure μ → (∃ p : ℕ, p.Prime ∧ HeckeRecurrent p μ) → TubeBound μ →
    ∃ c : ℝ≥0∞, μ = c • haarSL

end RH.GravityLaw.LimitsAreAreaProof

#print axioms RH.GravityLaw.LimitsAreAreaProof.hecke_square
#print axioms RH.GravityLaw.LimitsAreAreaProof.hecke_dichotomy
#print axioms RH.GravityLaw.LimitsAreAreaProof.hecke_pointwise
#print axioms RH.BilliardBound.HeckeWave.euler_one
#print axioms RH.BilliardBound.heckeOp_eq_sum
#print axioms RH.BilliardBound.HeckeWave.heckeOp_eq
