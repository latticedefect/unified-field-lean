import Vendor.Whole.Dec25.YmChainJoins.ChainOpen

/-!
# Coley's M2 and Simon's BS14, against OpenAI's Yang–Mills statement

A. A. Coley, *Open problems in mathematical physics* (arXiv:1710.02105), lists M2 (Yang–Mills existence and mass gap) and Simon's
BS14: "A: give a precise mathematical construction of quantum chromodynamics … B: Construct any non-trivial renormalizable but not
super-renormalizable quantum field theory. C: Prove that quantum electrodynamics is not a consistent theory. D: …".

* **M2** is the tree's `RH.YmChainJoins.JointExistenceWithGap` (`M2`): OpenAI's `JointExistence` with a mass gap `Δ > 0`, the
  spectral projection of the energy–momentum on the momenta of invariant mass below `Δ` being zero. Its existence half is OpenAI's
  theorem `YangMills.jointExistence` (submission of 2026-10-28, `intake/raw/yangmills_ym/`, kernel-replayed by the Yang–Mills group,
  100,168 declarations); in this build `YangMills.JointExistence` is the statement and the proof is not compiled, so it enters below
  as a hypothesis. The gap is open: the tree proves it on the lattice for small couplings only.
* **BS14(B)**, read on OpenAI's objects (`BS14B`): for every simple gauge group, a Wilson family whose bare coupling runs
  logarithmically, `β / log(1/a) → slope > 0` (`WilsonRegularity.running`: the coupling is marginal, which is what "renormalizable
  but not super-renormalizable" means in four dimensions), and a hierarchy of correlations that reconstructs to a theory satisfying
  OpenAI's Wightman axioms (`Reconstructed`) and is not free (`TraceTest`: the two-point function of the trace of the stress tensor
  behaves as `3 dim g / π⁴ · r⁻⁸ log⁻²(1/r)`, and it is not equal, near `r = 0`, to any finite combination of products of free
  mass-shell kernels). **`bs14B_of_jointExistence`**: OpenAI's theorem gives `BS14B`.

What `TraceTest` excludes is a finite free-field description; the assessment of the group says it "does not rule out every description
in terms of composites of Gaussian fields". So `BS14B` is Simon's B with non-triviality in that sense.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColeyProblems

open YangMills

/-- **Coley's M2**: the tree's statement of Yang–Mills existence with a mass gap. -/
def M2 : Prop := RH.YmChainJoins.JointExistenceWithGap

/-- M2 contains OpenAI's existence statement. -/
theorem M2.existence (h : M2) : JointExistence := RH.YmChainJoins.JointExistenceWithGap.toJointExistence h

/-- **Simon's BS14(B), on OpenAI's objects**: for every simple gauge group a four-dimensional lattice theory with logarithmic running
of the bare coupling whose continuum correlations reconstruct to a Wightman theory that is not free. -/
def BS14B : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g, WilsonRegularity C ∧ ∃ T : Hierarchy C, T.Reconstructed ∧ T.TraceTest

/-- **OpenAI's Yang–Mills theorem gives Simon's BS14(B).** -/
theorem bs14B_of_jointExistence (h : JointExistence) : BS14B := fun g hg => by
  obtain ⟨C, hreg, hC⟩ := h g hg
  obtain ⟨q, -, T, hT⟩ := hC id strictMono_id
  exact ⟨C, hreg, T, hT.reconstruction, hT.nonfree⟩

/-- The same with M2 as the input. -/
theorem bs14B_of_M2 (h : M2) : BS14B := bs14B_of_jointExistence h.existence

end RH.ColeyProblems
