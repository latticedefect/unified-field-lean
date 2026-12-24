import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutCovariance

set_option autoImplicit false
set_option maxHeartbeats 260000

open MeasureTheory StatementsV3

noncomputable section
namespace R35.Cut

variable {L : ℕ}

local notation "Ω" => LatticeConfig 2 L
local notation "T" => (Pair L × Ω)

def turn (q : T) : T := ((q.1.2,q.2),q.1.1)

theorem continuous_turn : Continuous (turn (L := L)) :=
  ((continuous_fst.snd).prodMk continuous_snd).prodMk continuous_fst.fst

variable [NeZero L]
local notation "μ" => latticeHaar 2 L
local notation "ν" => Measure.prod (pairHaar L) μ
local notation "Z" => wilsonPartitionFunction 2 L
local notation "B" => wilsonAction 2 L

/-- Half the normalized expectation of three independent Wilson configurations,
with the same normalization as the two-copy covariance. -/
def triple (β : ℝ) (f : T → ℝ) : ℝ :=
  average β (fun p => wilsonExpectation 2 L β (fun z => f (p,z)))

private theorem hi {f : T → ℝ} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem haar_turn {f : T → ℝ} (hf : Continuous f) :
    (∫ q, f (turn q) ∂ν) = ∫ q, f q ∂ν := by
  have hc := hi (f := fun q => f (turn q)) (hf.comp continuous_turn)
  rw [integral_prod _ hc, integral_prod _ (hi hf)]
  rw [integral_prod _ hc.integral_prod_left]
  rw [integral_integral_swap (f := fun p z => f (p,z)) (hi hf)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hx : Continuous (fun p : Pair L => f (p,x)) :=
    hf.comp (continuous_id.prodMk continuous_const)
  exact (integral_prod (fun p : Pair L => f (p,x))
    (hx.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm

private def integrand (β : ℝ) (f : T → ℝ) (q : T) : ℝ :=
  Real.exp (exponent β q.1) * (f q * Real.exp (-B β q.2))

private theorem cont (β : ℝ) {f : T → ℝ} (hf : Continuous f) :
    Continuous (integrand β f) :=
  (Real.continuous_exp.comp ((continuous_exponent β).comp continuous_fst)).mul
    (hf.mul (Real.continuous_exp.comp ((wilsonAction_continuous 2 L β).comp continuous_snd).neg))

private theorem triple_eq (β : ℝ) {f : T → ℝ} (hf : Continuous f) :
    triple β f = (∫ q, integrand β f q ∂ν) / Z β / (2 * Z β ^ 2) := by
  rw [integral_prod _ (hi (cont β hf)), triple, average]
  simp only [integrand, wilsonExpectation, integral_const_mul, ← mul_div_assoc, integral_div]

theorem triple_turn (β : ℝ) {f : T → ℝ} (hf : Continuous f) :
    triple β (fun q => f (turn q)) = triple β f := by
  have he (q : T) : integrand β (fun u => f (turn u)) q = integrand β f (turn q) := by
    simp only [integrand, exponent, turn, Real.exp_add]
    ring
  rw [triple_eq β (f := fun q => f (turn q)) (hf.comp continuous_turn), triple_eq β hf]
  simp_rw [he, haar_turn (cont β hf)]

theorem triple_add (β : ℝ) {f g : T → ℝ} (hf : Continuous f) (hg : Continuous g) :
    triple β (fun q => f q + g q) = triple β f + triple β g := by
  have he (q : T) : integrand β (fun u => f u + g u) q = integrand β f q + integrand β g q := by
    simp only [integrand, add_mul, mul_add]
  rw [triple_eq β (f := fun q => f q + g q) (hf.add hg), triple_eq β hf, triple_eq β hg]
  simp_rw [he, integral_add (hi (cont β hf)) (hi (cont β hg)), add_div]

end R35.Cut
