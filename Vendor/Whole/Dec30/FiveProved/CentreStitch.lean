import Vendor.Whole.Dec30.FiveProved.CentreFabric
import Vendor.Whole.Nov17.YmGapNewer.Z2Peierls
import Vendor.Whole.Nov17.YmGapNewer.Z2Count

/-!
# The fabric stitched to ym_gap's `ℤ/2` chain: the second distance in all six twist classes, and the relabelling of cubes as dual links

Tom, 2026-12-30: "we have this figured out already if you can find and stich". ym_gap did both pieces that join 562 left
open, on 2026-11-19, for the counterexample to line A's start: `Z2Peierls.piece_card_ge` (a closed `ℤ/2` plaquette field
with odd flux through a coordinate torus has at least `n²` faces) and `Z2Count`'s duality of cubes and links
(`cubeLink`, `faceDual`, `d2T_eq_d1`, `sum_d2T_eq_sum_d1`). They are brought into the build by `scripts/ymgap_port/bring_in.py`
(`Vendor/Whole/Nov17/YmGapNewer/{Z2Poisson, Z2Torus, Z2Count, Z2Vacua, Z2Peierls}`, one repair in `Z2Torus` for this pin).

**Used by name.** `YangMills.Z2Torus.d1`, `d1_mulVec`, `d2`, `d2_d1`, `torus`, `torus_mem_kerT`, `cotorus`, `cotorus_mem_kerM`,
`cotorus_dot_torus`, `q01`, `InQ`, `supp`, `ind_supp`, **`piece_card_ge`**, `Cube`, `cubeLink`, `faceDual`,
**`sum_d2T_eq_sum_d1`**; `YangMills.Z2Poisson.wt`; `RH.FabricDuality.gaugeSum`, `incid`, `area`; `RH.CentreFabric.flux_eq_bL`,
`twWord`.

**What is here.** ym_gap's types are the fabric's: `Face (Per n)` is `RH.CubeGlue.Face n`, `Edge (Site n)` is `Link n`.
* **`d1_eq_flux`**: ym_gap's plaquette coboundary `d1` is the fabric's flux `v ᵥ* incid`.
* **`twWord_eq_cotorus`**: `CentreHeat`'s 't Hooft twist is ym_gap's `cotorus q01`.
* **`twisted_area`**: for every plane `q` and every link field `v`, the twisted flux `cotorus q + v ᵥ* incid` has area
  at least `n²`: closed, with odd flux through `torus q 0`, so `piece_card_ge` applies. The fabric code's second distance
  holds in all six twist classes. **`twisted_flux_area_of_peierls`**: join 562's `twisted_flux_area` recovered from it.
* `prod_ite_wt`; **`gaugeSum_eq_cubeSum`**: the tree's `ℤ/2` gauge theory is the sum over the `ℤ/2` fields on the cubes of
  the weight of their boundary words `d2ᵀ σ`. This is the relabelling of cubes as dual links that `Wegner.lean` left
  unwritten, now joined to `gaugeSum`.

**What it teaches.** The second distance, which breaks the heat inequality for the centre, is the Peierls bound ym_gap
proved for the vortex sheets of a deconfined `ℤ/2` field. One argument covers both: every translate of the coordinate
torus meets the sheet. Wegner's duality is now complete on the fabric. Link flips at `β` are closed surfaces at `tanh β`
(`gauge_surfaces`), closed surfaces are cube words with six twists (`surfaces_twists`), and cube words are link flips
again (`gaugeSum_eq_cubeSum`).

**Triviality check.** `d1_eq_flux` and `twWord_eq_cotorus` identify definitions. `twisted_area` is `piece_card_ge` applied
once its two hypotheses are checked on the twisted flux. `gaugeSum_eq_cubeSum` is `sum_d2T_eq_sum_d1` with the weight of
`gaugeSum`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 200000

namespace RH.CentreStitch

open Finset Matrix StatementsV3 RH.CubeGlue RH.FabricDuality RH.CentreFabric
open YM YM.Lattice YangMills.Z2Torus YangMills.Z2Poisson

variable (n : ℕ+)

/-- **ym_gap's plaquette coboundary is the fabric's flux.** -/
theorem d1_eq_flux (v : RH.CubeGlue.Link n.val → ZMod 2) (p : RH.CubeGlue.Face n.val) :
    (YangMills.Z2Torus.d1 n *ᵥ v) p = (v ᵥ* incid n.val) p := by
  rw [d1_mulVec, flux_eq_bL]
  rfl

theorem d1_eq_flux' (v : RH.CubeGlue.Link n.val → ZMod 2) :
    YangMills.Z2Torus.d1 n *ᵥ v = fun p => (v ᵥ* incid n.val) p := funext (d1_eq_flux n v)

/-- **CentreHeat's 't Hooft twist is ym_gap's `cotorus` of the plane `(0, 1)`.** -/
theorem twWord_eq_cotorus : twWord n.val = cotorus n q01 := by
  funext p
  simp only [twWord, cotorus, q01, InQ]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun c hc => by rcases hc with rfl | rfl; exacts [h2, h3]⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2 0 (Or.inl rfl), h2 1 (Or.inr rfl)⟩

/-- **Every twisted flux pattern of the fabric has area at least `n²`, in all six twist classes**: for the twist
`cotorus q` of any plane `q` and every link configuration `v`. From ym_gap's Peierls bound `piece_card_ge`: the pattern is
closed (`cotorus_mem_kerM`, `d2_d1`) and has odd flux through `torus q 0` (`cotorus_dot_torus`, `torus_mem_kerT`). -/
theorem twisted_area (q : PlaqAxes) (v : RH.CubeGlue.Link n.val → ZMod 2) :
    n.val ^ 2 ≤ area (fun p => cotorus n q p + (v ᵥ* incid n.val) p) := by
  set ω : YM.Lattice.Face (Per n) → ZMod 2 := cotorus n q + YangMills.Z2Torus.d1 n *ᵥ v with hω
  have hclosed : d2 n *ᵥ ω = 0 := by
    rw [hω, mulVec_add, cotorus_mem_kerM, d2_d1, add_zero]
  have hodd : torus n q 0 ⬝ᵥ ω = 1 := by
    rw [hω, dotProduct_add, dotProduct_comm, cotorus_dot_torus, if_pos rfl, dotProduct_mulVec,
      ← mulVec_transpose, torus_mem_kerT, zero_dotProduct, add_zero]
  have h := piece_card_ge n q (supp n ω) (by rw [ind_supp]; exact hclosed) (by rw [ind_supp]; exact hodd)
  have e : area (fun p => cotorus n q p + (v ᵥ* incid n.val) p) = (supp n ω).card := by
    unfold area supp
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and, hω, Pi.add_apply, d1_eq_flux]
  rw [e]
  exact h

/-- **The plane `(0, 1)`: `RH.CentreFabric.twisted_flux_area` from ym_gap's Peierls bound.** -/
theorem twisted_flux_area_of_peierls (v : RH.CubeGlue.Link n.val → ZMod 2) :
    n.val ^ 2 ≤ area (fun p => twWord n.val p + (v ᵥ* incid n.val) p) := by
  rw [twWord_eq_cotorus]
  exact twisted_area n q01 v

/-- A product of two values over the faces is a power of each, counted by the weight. -/
theorem prod_ite_wt (w : RH.CubeGlue.Face n.val → ZMod 2) (X Y : ℝ) :
    ∏ p, (if w p = 0 then X else Y) = X ^ (Fintype.card (RH.CubeGlue.Face n.val) - wt w) * Y ^ wt w := by
  classical
  rw [Finset.prod_ite, prod_const, prod_const]
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (RH.CubeGlue.Face n.val))) (fun p => w p = 0)
  rw [card_univ] at h
  have hw : (univ.filter fun p => ¬ w p = 0).card = wt w := by
    unfold wt; congr 1
  have h1 : (univ.filter fun p => w p = 0).card = Fintype.card (RH.CubeGlue.Face n.val) - wt w := by omega
  rw [h1, hw]

/-- **The relabelling of cubes as dual links, on the fabric**: the tree's `ℤ/2` gauge theory `gaugeSum` is the sum over the
`ℤ/2` fields on the cubes of the weight of their boundary words `d2ᵀ σ`. ym_gap's `sum_d2T_eq_sum_d1` (the bijections
`cubeLink`, `faceDual` of `Z2Count`, 2026-11-19) is the relabelling that `Wegner.lean` left unwritten. -/
theorem gaugeSum_eq_cubeSum (X Y : ℝ) :
    gaugeSum n.val X Y = ∑ σ : Cube n → ZMod 2,
      X ^ (Fintype.card (RH.CubeGlue.Face n.val) - wt ((d2 n)ᵀ *ᵥ σ)) * Y ^ wt ((d2 n)ᵀ *ᵥ σ) := by
  have h := sum_d2T_eq_sum_d1 n (fun k => X ^ (Fintype.card (RH.CubeGlue.Face n.val) - k) * Y ^ k)
  rw [h]
  unfold gaugeSum RH.ThroatLattice.codeSum
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun v => ?_
  rw [Equiv.refl_apply, ← prod_ite_wt, d1_eq_flux']

end RH.CentreStitch
