import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeSource
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeMoment

set_option autoImplicit false
set_option maxHeartbeats 220000

open MeasureTheory StatementsV3 R35.Cross YMCentre.Toy2D YMIRBasin.ConcreteHaar

noncomputable section
namespace R35.Spokes

local notation "G" => SUN 2

variable {L : ℕ}

theorem D_shift (β : ℝ) (a r s t : G) :
    Triangle.D β (a*r*s*(a*t)⁻¹) = Triangle.D β (r*s*t⁻¹) := by
  have he : a*r*s*(a*t)⁻¹ = a*(r*s*t⁻¹)*a⁻¹ := by simp only [mul_inv_rev, mul_assoc]
  rw [he, Triangle.D, Triangle.D, plaqWeight_conj]

def temporal (β : ℝ) (x : LatticeSite L) (U : LatticeConfig 2 L) : ℝ :=
  ∫ g, weight β (mixed x) (refill U x g) ∂vertexHaar

def tilted (β : ℝ) (x : LatticeSite L) (U : LatticeConfig 2 L)
    (f : (V → G) → ℝ) : ℝ :=
  (∫ g, weight β (mixed x) (refill U x g) * f g ∂vertexHaar) / temporal β x U

def evenTilt (β : ℝ) (x : LatticeSite L) (U : LatticeConfig 2 L) (g : V → G) : ℝ :=
  Real.cosh (β * mixedTrace x U g)

theorem continuous_evenTilt (β : ℝ) (x : LatticeSite L) (U : LatticeConfig 2 L) :
    Continuous (evenTilt β x U) :=
  Real.continuous_cosh.comp (continuous_const.mul (continuous_mixedTrace x U))

theorem continuous_mixed_weight (β : ℝ) (x : LatticeSite L) (U : LatticeConfig 2 L) :
    Continuous (fun g => weight β (mixed x) (refill U x g)) :=
  (continuous_weight β (mixed x)).comp
    ((continuous_refill x).comp (continuous_const.prodMk continuous_id))

theorem continuous_temporal [NeZero L] (β : ℝ) (x : LatticeSite L) :
    Continuous (temporal β x) :=
  continuous_average x (continuous_weight β (mixed x))

theorem temporal_pos (β : ℝ) (x : LatticeSite L) (U : LatticeConfig 2 L) :
    0 < temporal β x U := by
  have hi := (continuous_mixed_weight β x U).integrable_of_hasCompactSupport
    (μ := vertexHaar) (HasCompactSupport.of_compactSpace _)
  apply (integral_pos_iff_support_of_nonneg (fun g => (weight_pos β (mixed x)
    (refill U x g)).le) hi).mpr
  have he : Function.support (fun g => weight β (mixed x) (refill U x g)) = Set.univ :=
    Set.eq_univ_of_forall fun g => (weight_pos _ _ _).ne'
  rw [he, measure_univ]
  exact one_pos

theorem evenTilt_lower (β : ℝ) (x : LatticeSite L) (U : LatticeConfig 2 L) :
    1 ≤ ∫ g, evenTilt β x U g ∂vertexHaar := by
  have hi := (continuous_evenTilt β x U).integrable_of_hasCompactSupport
    (μ := vertexHaar) (HasCompactSupport.of_compactSpace _)
  have ht := integral_mono (integrable_const (1 : ℝ)) hi
    (show (fun _ => (1:ℝ)) ≤ evenTilt β x U from fun _ => Real.one_le_cosh _)
  rwa [integral_const, probReal_univ, one_smul] at ht

/-- Simultaneous negation pairs the physical temporal weight with its
opposite. No integration or independence of the temporal links is needed. -/
theorem even_integral (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) (U : LatticeConfig 2 L)
    {f : (V → G) → ℝ} (hf : Continuous f) (hs : ∀ g, f ((fun _ => negOne) * g) = f g) :
    (∫ g, weight β (mixed x) (refill U x g) * f g ∂vertexHaar) =
      Real.exp (-(12 * β)) * ∫ g, evenTilt β x U g * f g ∂vertexHaar := by
  let a := fun _ : V => negOne
  let q := fun g => weight β (mixed x) (refill U x g) * f g
  have hc : Continuous q := (continuous_mixed_weight β x U).mul hf
  have hi := hc.integrable_of_hasCompactSupport (μ := vertexHaar) (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun g => q (a * g)) vertexHaar :=
    (hc.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (g : V → G) :
      Real.exp (-(12 * β)) * (evenTilt β x U g * f g) = (q g + q (a * g)) / 2 := by
    unfold q a evenTilt
    rw [mixed_exp hL, mixed_exp hL, hs, mixedTrace_neg hL, mul_neg, Real.cosh_eq]
    ring
  rw [← integral_const_mul]
  simp_rw [he]
  rw [integral_div, integral_add hi hj, integral_mul_left_eq_self q a]
  exact (add_self_div_two _).symm

theorem temporal_even (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) (U : LatticeConfig 2 L) :
    temporal β x U = Real.exp (-(12 * β)) * ∫ g, evenTilt β x U g ∂vertexHaar := by
  simpa only [temporal, mul_one] using even_integral hL β x U
    (f := fun _ => 1) continuous_const (fun _ => rfl)

theorem tilted_even (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) (U : LatticeConfig 2 L)
    {f : (V → G) → ℝ} (hf : Continuous f) (hs : ∀ g, f ((fun _ => negOne) * g) = f g) :
    tilted β x U f =
      (∫ g, evenTilt β x U g * f g ∂vertexHaar) / ∫ g, evenTilt β x U g ∂vertexHaar := by
  rw [tilted, even_integral hL β x U hf hs, temporal_even hL,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

end R35.Spokes
