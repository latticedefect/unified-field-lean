-- PORT: ym_gap `WilsonBridge.lean` (latticedefect/ym_gap; on disk as `.lake/ym_gap/WilsonBridge.lean`), brought into the build
-- beside `LadderGap` on 2026-12-24 by `scripts/ymgap_port/bring_in.py`. The import lines are rewritten to this repository's
-- modules; the imports `YM.Extraction.Limits` are dropped; 2 ranges (31 of 69 lines) that need ym_gap's or OpenAI's Yang-Mills
-- library beyond the modules of `Ports/OpenaiYm` are cut, each marked `-- PORT` where it stood. Nothing else is changed.

import OpenaiYm.PublicWilson
import OpenaiYm.YM.Wilson.Law
import OpenaiYm.YM.Gauge.Lie

set_option autoImplicit false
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
-- PORT (unified-field-lean, 2026-12-24): the source's `wilsonFamily` is cut here: it needs OpenAI's `YM.Family`
-- (`YM.Extraction.Limits`, whose import cone is 33 modules that are not in `Ports/OpenaiYm`). The chain to `KanazawaEndgame`
-- does not use it. Source lines 20 to 30.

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

-- PORT (unified-field-lean, 2026-12-24): the source's `moment_eq`, `smear_eq` and `fromWilson` are cut here: they are
-- statements about `wilsonFamily`. (With the 33 modules copied in, `smear_eq`'s closing `rfl` did not finish in ten minutes at
-- this pin with ym_gap's `maxHeartbeats 0`, and timed out at this library's 200000.) Source lines 48 to 67.

end YangMills
