import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchProfile
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeResponse
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeOrientation

set_option autoImplicit false
set_option maxHeartbeats 300000

open MeasureTheory StatementsV3 YMIRBasin.ConcreteHaar R35.Spokes

noncomputable section
namespace R35.Cross.Patch

local notation "G" => SUN 2
local notation "Ω" => LatticeConfig 2

variable (P : Patch) {L : ℕ}

def centered (β : ℝ) (S : Finset E) (Z : E → G) (g : V → G) : ℝ :=
  P.product β S Z g - (if S = ∅ then 1 else 0)

/-- Conditional correction, divided by the integral of the twelve actual
temporal factors. The vacuum is removed only in the empty mask. -/
def correction (β : ℝ) (x : LatticeSite L) (U : Ω L) (S : Finset E) (Z : E → G) : ℝ :=
  tilted β x U (P.centered β S Z)

theorem continuous_centered (β : ℝ) (S : Finset E) (Z : E → G) :
    Continuous (P.centered β S Z) := by
  have hc : Continuous (fun g : V → G => (Z,g)) := continuous_const.prodMk continuous_id
  have hp : Continuous (P.product β S Z) := by
    simpa only [Function.comp_def, Function.uncurry] using (P.continuous_product β S).comp hc
  exact hp.sub continuous_const

theorem centered_shift (β : ℝ) (S : Finset E) (Z : E → G) (g : V → G) (a : G) :
    P.centered β S Z ((fun _ => a) * g) = P.centered β S Z g := by
  simp only [centered, product, edge, Pi.mul_apply, D_shift]

theorem centered_integral (β : ℝ) (S : Finset E) (Z : E → G) :
    (∫ g, P.centered β S Z g ∂vertexHaar) = P.kernel β S Z := by
  let c : ℝ := if S = ∅ then 1 else 0
  have hc : Continuous (fun g : V → G => (Z,g)) := continuous_const.prodMk continuous_id
  have hi : Integrable (P.product β S Z) vertexHaar :=
    ((P.continuous_product β S).comp hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold centered kernel
  rw [integral_sub hi (integrable_const c), integral_const, probReal_univ, one_smul]


theorem correction_le (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3/50)
    (x : LatticeSite L) (U : Ω L) {S : Finset E} (hm : S ∈ P.masks) (Z : E → G) :
    |P.correction β x U S Z| ≤ P.mixedCost S := by
  have hi : |∫ g, P.centered β S Z g ∂vertexHaar| ≤ P.cost S := by
    rw [P.centered_integral]
    exact P.kernel_le hβ h hm Z
  apply (tilted_le hL hβ h x U (P.continuous_centered β S Z)
    (fun g => P.centered_shift β S Z g negOne) (P.osc_nonneg S) hi (P.product_le hβ h hm Z)).trans
  have ha := P.osc_nonneg S
  unfold mixedCost
  gcongr

theorem continuous_correction [NeZero L] (β : ℝ) (x : LatticeSite L) (S : Finset E) :
    Continuous (fun t : Ω L × (E → G) => P.correction β x t.1 S t.2) := by
  have h1 : Continuous (fun t : (Ω L × (E → G)) × (V → G) =>
      weight β (mixed x) (refill t.1.1 x t.2)) :=
    (continuous_weight β (mixed x)).comp ((continuous_refill x).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have h2 : Continuous (fun t : (Ω L × (E → G)) × (V → G) =>
      P.product β S t.1.2 t.2) := by
    simpa only [Function.comp_def, Function.uncurry] using (P.continuous_product β S).comp
      (((continuous_snd.comp continuous_fst).prodMk continuous_snd) :
        Continuous (fun t : (Ω L × (E → G)) × (V → G) => (t.1.2,t.2)))
  unfold correction tilted
  apply Continuous.div _ ((continuous_temporal β x).comp continuous_fst)
    (fun t => (temporal_pos β x t.1).ne')
  have hc : Continuous (Function.uncurry (fun (t : Ω L × (E → G)) (g : V → G) =>
      weight β (mixed x) (refill t.1 x g) * P.centered β S t.2 g)) :=
    h1.mul (h2.sub continuous_const)
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := vertexHaar) hc isCompact_univ)

theorem incident_product (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L)
    (U : Ω L) (g : V → G) {S : Finset E} (hm : S ∈ P.masks) :
    let a := fun e => P.coeff e * (Triangle.D β (hol (refill U x g) (incident x e)) - 1)
    P.product β S (z U x) g = (∏ e ∈ P.ordinary, (1 + a e)) * ∏ e ∈ S, a e := by
  intro a
  have he (e : E) (h : e ∈ P.edges) : P.edge β (z U x) g e = a e := by
    unfold edge a
    rw [incident_D hL β U x g (P.valid h)]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun e h => congrArg (1 + ·) (he e (Finset.mem_sdiff.mp h).1))
    (Finset.prod_congr rfl fun e h => he e (P.sub (Finset.mem_powerset.mp hm h)))

end R35.Cross.Patch
