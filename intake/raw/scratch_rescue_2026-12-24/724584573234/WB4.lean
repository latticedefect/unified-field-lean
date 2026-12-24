import OpenaiYm.PublicWilson
import OpenaiYm.YM.Extraction.Limits

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace YangMills
open MeasureTheory YM.Lattice
open scoped BigOperators Topology Matrix.Norms.Frobenius

def GaugeGroup.core (g : GaugeGroup) : YM.Gauge := ⟨g.n, g.image, g.imageClosed⟩

theorem GaugeGroup.coreSimple {g : GaugeGroup} (hg : g.IsSimple) : g.core.Simple := by
  have h : g.core.lie = g.lieAlgebra := by
    ext m
    exact (g.generates m).symm
  rw [YM.Gauge.Simple, h]
  exact hg

variable {g : GaugeGroup}
def wilsonFamily (C : YM.Family g.core) : WilsonFamily g where
  period := C.S.period
  denominator := C.S.denominator
  periodStrict := C.S.period_strict
  denominatorStrict := C.S.den_strict
  beta := C.beta
  haar := g.core.probHaar
  probability := inferInstanceAs (IsProbabilityMeasure g.core.probHaar)
  invariantHaar := inferInstanceAs g.core.probHaar.IsHaarMeasure
  Token := C.book.Token
  insertion N p v x := C.seen (N := N) (p := p) v x

theorem energy_eq {l : ℕ+} (U : Configuration g l) :
    wilsonEnergy U = YM.Wilson.energy (G := g.core) U := by
  apply Finset.sum_congr rfl
  intro p _
  have face : faceValue U p = plaquette U p.1 p.2.val.1 p.2.val.2 := by
    simp only [faceValue, square, travel, Step.pos_read, Step.neg_read, Step.vec_neg,
      Step.vec_pos, mul_one, plaquette, step]
    congr 4 <;> abel_nf
  rw [show g.core.price (faceValue U p) = g.core.price (plaquette U p.1 p.2.val.1 p.2.val.2) from congrArg g.core.price face]
  rfl

theorem law_eq (l : ℕ+) (β : ℝ) :
    wilsonLaw g l β g.core.probHaar = YM.Wilson.law g.core l β := by
  simp only [wilsonLaw, energy_eq]
  rfl

variable (C : YM.Family g.core)
theorem moment_eq (N p : ℕ) {n : ℕ} (v : Fin n → C.book.Token)
    (x : Fin n → YM.Lattice.Site (C.side N p)) :
    (wilsonFamily C).finiteMoment N p v x = C.numeric N p v x := by
  unfold WilsonFamily.finiteMoment
  change (∫ U, _ ∂wilsonLaw g _ _ g.core.probHaar) = _
  rw [law_eq, C.num]
  rfl

theorem smear_eq (N p : ℕ) {n : ℕ} (v : Fin n → C.book.Token) (t : YM.Test n) :
    (wilsonFamily C).smear N p v t = YM.Extraction.Order.smears C N p v t := by
  -- PORT: our simp does not match moment_eq (its tokens are C.book.Token, the goal's (wilsonFamily C).Token, the same by
  -- unfolding), and the rfl after it unfolds the integral without end; moment_eq applied term by term
  simp only [WilsonFamily.smear, YM.Extraction.Order.smears]
  refine congrArg₂ (· * ·) ?_ ?_
  · rfl
  · exact Finset.sum_congr rfl fun x _ => by rw [moment_eq C N p v x]; rfl

theorem fromWilson {S : YM.Table C.book} {s : YM.Extraction.Sequence}
    (h : (YM.Extraction.Order.mk .full s).Ordered C S) :
    (wilsonFamily C).Converges s (fun v x => S.read x v) := by
  -- PORT: our simp_rw cannot use smear_eq here (the tokens again); the limit is rewritten by itself
  intro n v t
  obtain ⟨h1, row, h2, h3⟩ := h.reads n v t
  refine ⟨h1, row, fun p hp => ?_, h3⟩
  have e : (fun N => (wilsonFamily C).smear N p v t) = fun N => YM.Extraction.Order.smears C N p v t :=
    funext fun N => smear_eq C N p v t
  rw [e]; exact h2 p hp

end YangMills
