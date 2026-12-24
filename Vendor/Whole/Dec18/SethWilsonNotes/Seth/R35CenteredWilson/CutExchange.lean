import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutBase

set_option autoImplicit false
set_option maxHeartbeats 220000

open MeasureTheory StatementsV3 R35.Spokes YMIRBasin.ConcreteLink

noncomputable section
namespace R35.Cut

abbrev Pair (L : ℕ) := LatticeConfig 2 L × LatticeConfig 2 L

variable {L : ℕ}

def splice (A : Finset (Link L)) (U V : LatticeConfig 2 L) : LatticeConfig 2 L :=
  fun x d => if (x,d) ∈ A then V x d else U x d

def exchange (A : Finset (Link L)) (p : Pair L) : Pair L :=
  (splice A p.1 p.2, splice A p.2 p.1)

theorem exchange_inv (A : Finset (Link L)) : Function.Involutive (exchange A) := by
  intro p
  apply Prod.ext <;> funext x d <;> by_cases h : (x,d) ∈ A <;> simp [exchange, splice, h]

theorem exchange_mul (A : Finset (Link L)) (p q : Pair L) :
    exchange A (p * q) = exchange A p * exchange A q := by
  apply Prod.ext <;> funext x d <;> by_cases h : (x,d) ∈ A <;> simp [exchange, splice, h]

theorem exchange_comm (A B : Finset (Link L)) (p : Pair L) :
    exchange A (exchange B p) = exchange B (exchange A p) := by
  apply Prod.ext <;> funext x d <;> by_cases h : (x,d) ∈ A <;>
    by_cases k : (x,d) ∈ B <;> simp [exchange, splice, h, k]

theorem exchange_cont (A : Finset (Link L)) : Continuous (exchange A) := by
  have hc : Continuous (fun p : Pair L => splice A p.1 p.2) := by
    apply continuous_pi
    intro x
    apply continuous_pi
    intro d
    unfold splice
    split
    · exact (continuous_apply _).comp ((continuous_apply _).comp continuous_snd)
    · exact (continuous_apply _).comp ((continuous_apply _).comp continuous_fst)
  exact hc.prodMk (hc.comp continuous_swap)

variable [NeZero L]

abbrev pairHaar (L : ℕ) [NeZero L] := (latticeHaar 2 L).prod (latticeHaar 2 L)

/-- The two copies can be exchanged on any subset of links before applying
their Wilson weights. This uses product Haar, not independent plaquettes. -/
theorem exchange_integral (A : Finset (Link L)) (f : Pair L → ℝ) (hf : Continuous f) :
    (∫ p, f (exchange A p) ∂pairHaar L) = ∫ p, f p ∂pairHaar L := by
  let hLeft : (Measure.pi fun _ : Fin 4 => sunHaar 2).IsMulLeftInvariant :=
    Measure.pi.isMulLeftInvariant _
  let hLeftU : (latticeHaar 2 L).IsMulLeftInvariant :=
    Measure.pi.isMulLeftInvariant (fun _ : LatticeSite L => Measure.pi (fun _ : Fin 4 => sunHaar 2))
  let hRight : (Measure.pi fun _ : Fin 4 => sunHaar 2).IsMulRightInvariant :=
    Measure.pi.isMulRightInvariant _
  let hRightU : (latticeHaar 2 L).IsMulRightInvariant :=
    Measure.pi.isMulRightInvariant (fun _ : LatticeSite L => Measure.pi (fun _ : Fin 4 => sunHaar 2))
  let pairTop : TopologicalSpace (Pair L) := inferInstance
  let pairMeas : MeasurableSpace (Pair L) := inferInstance
  let pairLeft : (pairHaar L).IsMulLeftInvariant := Measure.prod.instIsMulLeftInvariant
  let pairRight : (pairHaar L).IsMulRightInvariant := Measure.prod.instIsMulRightInvariant
  let g := fun p q : Pair L => f (exchange A p * q)
  have hc : Continuous (Function.uncurry g) :=
    hf.comp (((exchange_cont A).comp continuous_fst).mul continuous_snd)
  have hi (q : Pair L) : (∫ p, g p q ∂pairHaar L) = ∫ p, f (exchange A p) ∂pairHaar L := by
    have h := integral_mul_right_eq_self (μ := pairHaar L) (fun p => f (exchange A p))
      (exchange A q)
    simpa only [exchange_mul, exchange_inv A q, g] using h
  have hj (p : Pair L) : (∫ q, g p q ∂pairHaar L) = ∫ q, f q ∂pairHaar L :=
    integral_mul_left_eq_self (μ := pairHaar L) f (exchange A p)
  have he := integral_integral_swap (hc.integrable_of_hasCompactSupport
    (μ := (pairHaar L).prod (pairHaar L)) (HasCompactSupport.of_compactSpace _))
  simpa only [hi, hj, integral_const, probReal_univ, one_smul] using he.symm

end R35.Cut
