import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutExchange

set_option autoImplicit false
set_option maxHeartbeats 240000

open MeasureTheory StatementsV3 YMIRBasin.ConcreteLink

noncomputable section
namespace R35.Cut

variable {L : ℕ} (A : Finset (Link L))
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

theorem splice_cont (u : Ω) : Continuous (fun x => splice A x u) :=
  ((exchange_cont A).comp (continuous_id.prodMk continuous_const)).fst

variable [NeZero L]

theorem integral_splice {g : Ω → ℝ} (hg : Continuous g) :
    (∫ x, g x ∂H) = ∫ u, ∫ x, g (splice A x u) ∂H ∂H := by
  let f := fun p : Pair L => g p.2
  have hf : Continuous f := hg.comp continuous_snd
  have help {h : Pair L → ℝ} (hh : Continuous h) : Integrable h (pairHaar L) :=
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := exchange_integral A f hf
  have hc : Continuous (fun p => f (exchange A p)) := hf.comp (exchange_cont A)
  rw [integral_prod _ (help hc), integral_prod _ (help hf)] at he
  simpa only [f, exchange, integral_const, probReal_univ, one_smul] using he.symm

private theorem integrate_second {f : Pair L → ℝ} (hf : Continuous f) :
    Continuous (fun x => ∫ y, f (x,y) ∂H) := by
  have hc : Continuous (Function.uncurry (fun x y => f (x,y))) := hf
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := H) hc isCompact_univ)

/-- Insert two fresh Haar configurations. Each supplies just the links
in A, while the two exterior integrals remain independent Haar integrals. -/
theorem integral_fresh {f : Pair L → ℝ} (hf : Continuous f) :
    (∫ p, f p ∂pairHaar L) =
      ∫ u, ∫ v, ∫ x, ∫ y, f (splice A x u, splice A y v) ∂H ∂H ∂H ∂H := by
  have hi : Integrable f (pairHaar L) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hi, integral_splice A (integrate_second hf)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hs (x : Ω) : Continuous (fun y => f (splice A x u,y)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have he (x : Ω) := integral_splice A (hs x)
  simp_rw [he]
  let g := fun p : Pair L => ∫ y, f (splice A p.1 u, splice A y p.2) ∂H
  have hg : Continuous g := by
    let pairTop : TopologicalSpace (Pair L) := inferInstance
    have hh : Continuous (fun q : Pair L × Ω =>
        f (splice A q.1.1 u, splice A q.2 q.1.2)) :=
      hf.comp (((splice_cont A u).comp continuous_fst.fst).prodMk
        ((exchange_cont A).comp (continuous_snd.prodMk continuous_fst.snd)).fst)
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := H) hh isCompact_univ)
  exact integral_integral_swap
    (hg.integrable_of_hasCompactSupport (μ := pairHaar L) (HasCompactSupport.of_compactSpace _))

end R35.Cut
