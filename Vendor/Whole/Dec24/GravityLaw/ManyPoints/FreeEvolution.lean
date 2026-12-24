import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Coupled
import Vendor.Whole.Dec24.GravityLaw.Evolution.Diagonal

/-!
# The evolution of uncoupled points

`T : WaveSystem ℕ`. One point of space evolves by `oneFlow T τ`, the unitary operator with `ψ_j ↦ e^{−iγ_jτ} ψ_j`,
`γ_j = |Im s_j|` (the group of `RH.GravityLaw.Evolution` in the basis of waves).

* `manyFlow T N τ`: the tensor product of `N` copies, `⊗ f_i ↦ ⊗ oneFlow τ f_i`.
* `manyFlow_waveBasis`: a product of waves gets the phase `e^{−i(∑_i γ_{J i})τ}`.
* `manyFlow_add`, `manyFlow_zero`: it is a one-parameter group. `manyFlow_eq_flow`: it is the unitary group with the
  frequencies `∑_i γ_{J i}` in the basis of products of waves; `continuous_manyFlow`, `manyFlow_generator`: it is
  strongly continuous and its generator is self-adjoint, equal to `∑_i γ_{J i}` on the products.

On the proof path: the quantum evolution of `N` points of space without coupling, the limit at the singularity.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.Evolution

open scoped Topology InnerProductSpace

/-- The frequency of a wave: `γ_j = |Im s_j|`, so that `s(1 − s) = ¼ + γ²`. -/
def freqOf (T : WaveSystem ℕ) (j : ℕ) : ℝ := |(T.s j).im|

theorem freqOf_sq (T : WaveSystem ℕ) (j : ℕ) : T.s j * (1 - T.s j) = ((1 / 4 + freqOf T j ^ 2 : ℝ) : ℂ) := by
  have h := T.ev_eq j
  rw [RH.SelbergHalf.lap] at h
  rw [freqOf, sq_abs, show (1 / 4 + (T.s j).im ^ 2 : ℝ) = T.ev j from rfl, ← h]
  norm_num

/-- The evolution of one point of space. -/
def oneFlow (T : WaveSystem ℕ) (τ : ℝ) : H ≃ₗᵢ[ℂ] H := flow T.b (freqOf T) τ

/-- **The evolution of `N` uncoupled points**: the tensor product of the evolutions of the points. -/
def manyFlow (T : WaveSystem ℕ) (N : ℕ) (τ : ℝ) : HN N ≃ₗᵢ[ℂ] HN N := tensorU fun _ => oneFlow T τ

variable (T : WaveSystem ℕ) (N : ℕ)

/-- It acts factor by factor. -/
theorem manyFlow_prodVec (τ : ℝ) (f : Fin N → H) :
    manyFlow T N τ (prodVec f) = prodVec fun i => oneFlow T τ (f i) := tensorU_prodVec _ f

theorem manyFlow_add (σ τ : ℝ) : manyFlow T N (σ + τ) = manyFlow T N σ * manyFlow T N τ := by
  rw [manyFlow, manyFlow, manyFlow, ← tensorU_mul]
  congr 1
  funext _
  exact flow_add T.b (freqOf T) σ τ

/-- The frequency of a product of waves: the sum of the frequencies. -/
def freqN (J : Fin N → ℕ) : ℝ := ∑ i, freqOf T (J i)

/-- **A product of waves gets the phase of the sum of the frequencies.** -/
theorem manyFlow_waveBasis (τ : ℝ) (J : Fin N → ℕ) :
    manyFlow T N τ (T.waveBasis N J) = Complex.exp (-Complex.I * (freqN T N J : ℝ) * τ) • T.waveBasis N J := by
  rw [WaveSystem.waveBasis, prodBasis_apply, manyFlow_prodVec]
  have h1 : (fun i => oneFlow T τ (T.b (J i))) = fun i => phase (freqOf T) τ (J i) • T.b (J i) :=
    funext fun i => flow_basis T.b (freqOf T) τ (J i)
  rw [h1]
  have hexp : Complex.exp (-Complex.I * (freqN T N J : ℝ) * τ) = ∏ i, phase (freqOf T) τ (J i) := by
    simp only [phase]
    rw [← Complex.exp_sum, freqN]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hexp]
  refine Lp.ext ?_
  filter_upwards [prodVec_ae_of (fun i => phase (freqOf T) τ (J i) • T.b (J i)) fun i => Lp.coeFn_smul _ _,
    prodVec_ae fun i => T.b (J i),
    Lp.coeFn_smul (∏ i, phase (freqOf T) τ (J i)) (prodVec fun i => T.b (J i))] with z a b c
  rw [a, c, Pi.smul_apply, b, smul_eq_mul, ← Finset.prod_mul_distrib]
  rfl

variable [NeZero N]

/-- The products of waves listed by `ℕ`. -/
def listing : ℕ ≃ (Fin N → ℕ) :=
  haveI : Nonempty (Fin N) := ⟨0⟩
  haveI : Infinite (Fin N → ℕ) := inferInstance
  (Denumerable.ofEncodableOfInfinite (Fin N → ℕ)).eqv.symm

theorem listed_dense : ⊤ ≤ (Submodule.span ℂ (range fun n => T.waveBasis N (listing N n))).topologicalClosure := by
  have : range (fun n => T.waveBasis N (listing N n)) = range (T.waveBasis N) := (listing N).surjective.range_comp _
  rw [this, (T.waveBasis N).dense_span]

/-- The Hilbert basis of products of waves, listed by `ℕ`. -/
def listed : HilbertBasis ℕ ℂ (HN N) :=
  HilbertBasis.mk ((T.waveBasis N).orthonormal.comp _ (listing N).injective) (listed_dense T N)

theorem listed_apply (n : ℕ) : listed T N n = T.waveBasis N (listing N n) :=
  congrFun (HilbertBasis.coe_mk _ (listed_dense T N)) n

/-- **The evolution of `N` uncoupled points is the unitary group with frequencies `∑_i γ_{J i}` in the basis of products
of waves.** -/
theorem manyFlow_eq_flow (τ : ℝ) (f : HN N) :
    manyFlow T N τ f = flow (listed T N) (fun n => freqN T N (listing N n)) τ f := by
  refine flow_unique (listed T N) (fun n => freqN T N (listing N n)) τ
    (manyFlow T N τ).toContinuousLinearEquiv.toContinuousLinearMap (fun n => ?_) f
  show manyFlow T N τ (listed T N n) = _
  rw [listed_apply, manyFlow_waveBasis]
  rfl

theorem manyFlow_zero : manyFlow T N 0 = 1 := LinearIsometryEquiv.ext fun f => by
  rw [manyFlow_eq_flow, flow_zero]

/-- **The evolution is strongly continuous.** -/
theorem continuous_manyFlow (f : HN N) : Continuous fun τ : ℝ => manyFlow T N τ f := by
  simp only [manyFlow_eq_flow]
  exact continuous_flow _ _ f

/-- **Its generator**: a self-adjoint operator `G` with `G Ψ_J = (∑_i γ_{J i}) Ψ_J`, and for `f` in its domain
`d/dτ U(τ) f = −i U(τ) G f`. -/
theorem manyFlow_generator : ∃ G : HN N →ₗ.[ℂ] HN N, IsSelfAdjoint G ∧
    (∀ J : Fin N → ℕ, ∃ h : T.waveBasis N J ∈ G.domain, G ⟨_, h⟩ = (freqN T N J : ℂ) • T.waveBasis N J) ∧
    ∀ (f : G.domain) (τ : ℝ), HasDerivAt (fun t : ℝ => manyFlow T N t (f : HN N))
      (-Complex.I • manyFlow T N τ (G f)) τ := by
  refine ⟨gen (listed T N) fun n => freqN T N (listing N n), gen_isSelfAdjoint _ _, fun J => ?_, fun f τ => ?_⟩
  · obtain ⟨h, e⟩ := gen_basis (listed T N) (fun n => freqN T N (listing N n)) ((listing N).symm J)
    have h1 : listed T N ((listing N).symm J) = T.waveBasis N J := by rw [listed_apply, Equiv.apply_symm_apply]
    simp only [h1, Equiv.apply_symm_apply] at e
    exact ⟨h1 ▸ h, e⟩
  · simp only [manyFlow_eq_flow]
    exact hasDerivAt_flow _ _ f τ

end RH.GravityLaw.ManyPoints
