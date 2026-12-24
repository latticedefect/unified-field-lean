import Vendor.Whole.Dec18.TurokCmHartnollMp.UnitaryBridge
import Vendor.Whole.Dec18.TurokCmHartnollMp.PseudoDelta
import Vendor.Whole.Dec18.TurokCmHartnollMp.DeltaEuler
import Vendor.Whole.Dec16.DedekindLine.DedekindLine
import Vendor.Whole.Dec16.ShtukaRH.ShtukaRH
import Vendor.Whole.Dec14.AbcRow.AbcRow
import Vendor.Whole.Dec14.ERHBridge.ERHBridge
import Vendor.Whole.Dec14.ProofStitch.ProofStitch
import Vendor.Whole.Dec14.AbcFormalConjectures.AbcFormalConjectures
import Vendor.Whole.Dec14.BealBridge.BealBridge
import Vendor.Whole.Dec14.TensorPhysics.TensorPhysics
import Vendor.Whole.Dec13.PhaseIndependence.ShtukaWire
import Vendor.Whole.Dec14.AbcEffective.AbcEffective
import Vendor.Whole.Dec12.OpenaiErh.ERHNodes
import Vendor.Whole.Dec12.OpenaiErh.ManySitePrice
import Vendor.Whole.Dec12.OpenaiErh.CountJoin
import Vendor.Whole.Dec12.OpenaiErh.OneSitePrice
import Vendor.Whole.Dec12.OpenaiErh.ERHUnder
import Vendor.Whole.Dec12.OpenaiErh.ExcessJoin
import Vendor.Whole.Dec12.OpenaiErh.CodeTensor
import Vendor.Whole.Dec15.FamilyNodes.QuadDescent
import Vendor.Whole.Dec12.OpenaiErh.ERHDefs
import Vendor.Dec12.FrobBridge
import Vendor.Dec12.Intertwiner
import Solutions.S_RH_generalized_riemann_hypothesis
import Definitions.Def_U67_FrobBridge
import Theorems.Thm_RH_riemann_hypothesis
import Theorems.Thm_RH_Golden_goldenRH
open Lean Meta
def uc (ci : ConstantInfo) : Array Name := ci.type.getUsedConstants ++ (match ci with
  | .thmInfo t => t.value.getUsedConstants | .defnInfo d => d.value.getUsedConstants | .opaqueInfo d => d.value.getUsedConstants | _ => #[])
run_meta do
  let env ← getEnv
  let used : List String := ["Attached.exists_det_eq_avatar","CMType.toIsCMField","CMType.toNumberField","EmbeddedNumberField.toNumberField","IsTraceNondeg.comp","IsTraceNondeg.continuous_of_trace","IsTraceNondeg.exists_conj_of_trace_eq","IsTraceNondeg.hasSemiprimeSpan","New.grh","New.zeros_on_line","New.zeta_zeros_on_line","OAI.NumberTheory.ABC.Effective.explicit_abc_bound","OAI.NumberTheory.ABC.Effective.log_radical_bound","OAI.NumberTheory.ABC.Effective.optimal_multiplier","OAI.NumberTheory.ABC.Effective.primrec_maximizers","OAI.NumberTheory.ABC.Effective.primrec_optimum","OAI.NumberTheory.ABC.Effective.ratio_seed","OAI.NumberTheory.ABC.Effective.strict_cutoff","OAI.NumberTheory.ABC.abc","OAI.NumberTheory.ABC.abc.variants.lt_constant_mul","OAI.NumberTheory.ABC.abc.variants.quality","OAI.NumberTheory.Beal.conjecture","OAI.NumberTheory.Beal.fermatLastTheorem","OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure.hasDerivAt_neg_potential","OAI.NumberTheory.ExtendedRiemannHypothesis.CriticalLine.riemannHypothesis","OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.mono_kernel","OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_eq_bot","OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_smul","OAI.NumberTheory.ExtendedRiemannHypothesis.IsLFunction.euler","OAI.NumberTheory.ExtendedRiemannHypothesis.IsLFunction.nf","OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.pi_spec","OAI.NumberTheory.ExtendedRiemannHypothesis.Price.direct","OAI.NumberTheory.ExtendedRiemannHypothesis.Price.width_nonneg","OAI.NumberTheory.ExtendedRiemannHypothesis.Price.width_singleton","OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band.Fundamental.length","OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band.mem_primes","OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.RegularH.subset","OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.RegularL.core_subset","OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.RegularL.subset","OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale.X_eq","OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale.X_pos","OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale.b_ge","OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale.b_pos","OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale.m_pow","OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale.regH","OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale.regL","OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.mem_frobPlaces","OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.primeTarget","OAI.NumberTheory.ExtendedRiemannHypothesis.arithmeticBound","OAI.NumberTheory.ExtendedRiemannHypothesis.artinCriticalStrip_of_criticalLine","OAI.NumberTheory.ExtendedRiemannHypothesis.critical_line_of_comparison","OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine","OAI.NumberTheory.ExtendedRiemannHypothesis.gainLowerBound","OAI.NumberTheory.ExtendedRiemannHypothesis.hasDigitPrimes","OAI.NumberTheory.ExtendedRiemannHypothesis.heckeCriticalStrip_of_criticalLine","OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis","OAI.NumberTheory.Transcendence.Arith.FinPlace.natCast_mem","OAI.NumberTheory.Transcendence.Arith.FinPlace.under_int","OAI.NumberTheory.Transcendence.Arith.mem_pPlaces","OAI.NumberTheory.Transcendence.Artin.Dedekind.euler","OAI.NumberTheory.Transcendence.Artin.Dedekind.excise_tendsto","OAI.NumberTheory.Transcendence.Modularity.eq_euler_iff","OAI.NumberTheory.Transcendence.Modularity.eulerCoeff_add_two","OAI.NumberTheory.Transcendence.Modularity.eulerCoeff_one","OAI.NumberTheory.Transcendence.Modularity.eulerCoeff_zero","OAI.NumberTheory.Transcendence.Modularity.euler_prime_pow","OAI.NumberTheory.Transcendence.Modularity.isMultiplicative_euler","OAI.NumberTheory.Transcendence.Tensor.Layout.rel_atom","OAI.NumberTheory.Transcendence.Tensor.Layout.rel_pi","OAI.NumberTheory.Transcendence.Tensor.Layout.rel_prod","OAI.NumberTheory.Transcendence.Tensor.tpow_apply","ThePrime.toFact","ValuativeArc.toIsDomain","WeilData.toStablyUnram","avatarCompatAt_of_stablyUnram","chebotarev","exists_rep_of_pseudo","instCharZeroΩ","instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_lib","one_classical","sphericalCompat_std"]
  let us : Std.HashSet String := Std.HashSet.ofList used
  let pm := env.header.moduleNames.map fun m => [`Lib,`New,`Statements,`OAI].contains m.getRoot
  let isP (n : Name) : Bool := match env.getModuleIdxFor? n with | some i => pm[i.toNat]?.getD false | none => false
  for (n, ci) in ([`New.grh,`sphericalCompat_std,`chebotarev,`New.grh,`OAI.NumberTheory.Transcendence.Arith.mem_pPlaces,`CMType.toIsCMField] : List Name).filterMap (fun n => (env.find? n).map (n, ·)) do
    let mut seen : Std.HashSet Name := {n}
    let mut todo := uc ci
    let mut ds : Array String := #[]
    while h : todo.size > 0 do
      let x := todo.back; todo := todo.pop
      if seen.contains x then continue
      seen := seen.insert x
      if !isP x then continue
      if us.contains x.toString then ds := ds.push x.toString; continue
      if let some cx := env.find? x then todo := todo ++ uc cx
    (← IO.FS.Handle.mk "/private/tmp/claude-501/s/494616407871/scratchpad/naive.txt" .append).putStrLn (n.toString ++ "\t" ++ "|".intercalate ds.toList)
