import Mathlib
import Vendor.FLT.Definitions.Def_WeierstrassCurve_RationalEnd
import Vendor.FLT.Definitions.Def_WeierstrassCurve_VariableChangePointEquiv
import P2M.Util
import Vendor.FLT.P2M.Sol.S_WeierstrassCurve_exists_variableChange_forall_eq_equivOfVariableChangeEq_of_comp_eq_id
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem WeierstrassCurve.exists_variableChange_forall_eq_equivOfVariableChangeEq_of_comp_eq_id
    {k : Type*} [Field k] [IsAlgClosed k] [DecidableEq k]
    (W W' : WeierstrassCurve k) [W.IsElliptic] [W'.IsElliptic]
    (u : W.toAffine.Point →+ W'.toAffine.Point) (hu : u ∈ WeierstrassCurve.rationalHomSet k W W')
    (u' : W'.toAffine.Point →+ W.toAffine.Point) (hu' : u' ∈ WeierstrassCurve.rationalHomSet k W' W)
    (h : u'.comp u = AddMonoidHom.id _) (h' : u.comp u' = AddMonoidHom.id _) :
    ∃ (γ : WeierstrassCurve.VariableChange k) (hγ : γ • W' = W),
      ∀ P, u P = WeierstrassCurve.Affine.Point.equivOfVariableChangeEq hγ P := by p2m_exact_reverting @_root_.P2MW.S_WeierstrassCurve_exists_variableChange_forall_eq_equivOfVariableChangeEq_of_comp_eq_id.solution
