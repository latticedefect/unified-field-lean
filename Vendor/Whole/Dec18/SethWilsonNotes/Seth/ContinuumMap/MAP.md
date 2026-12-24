# ContinuumSchwingerData 2: field map and first unproved Wilson step estimate (Claude, 2026-12-14)

READ-ONLY mapping note. No build, Lean run, compute, git or mail went into it. clay_complete = false. Nothing here is
mass-gap progress. Status: S = proved Lean for the actual Wilson measure; S* = proved only in scratch Lean (isolated
ACCEPTED, not canonical); D = definitional/easy; O = genuine analytic obligation. LS = /Volumes/data/Projects/
ym-2026-11/lean/src (canonical, built). SC = .../ym-2026-11/scratch. OSR = LS/YMSpec/OSReconstruction.lean.
ES = SC/claude/e-small-lean-2026-12-05/candidate/YMCentre/Reflection. "unbuilt" = source only, never compiled.
Schedule convention below: Obs := Unit, c_k := site-0 Wilson mean.

## 1. Pins (field, OSR line, status, supplier)

| field (OSR) | st | supplier / reason |
|---|---|---|
| Obs :106, obsReflect :107-108, obsRotate :109-111 | D | Unit, id; SC AG ActionObsUnitPackage4D (isolated) |
| actionObs :112, actionObs_reflect :113, actionObs_rotate :114 | D | (), rfl |
| L_k :115, a_k :116, L_pos :118, a_pos :119, a_tendsto_zero :120 | S* | TrajectoryFields.lean:14, :55 (see note) |
| phys_vol_tendsto_top :121 | S* | TrajectoryFields.lean:66 (2 M_k a_k >= 2k) |
| β_k :117, beta_tendsto_top :122 | D | TrajectoryFields.lean:80 passes T.hβ (external A-S) |
| latObs :123, latObs_continuous :124, z_k :125, z_pos :126, c_k :127 | S* | ES/R3LatObs.lean:107 r3, :147 |
| actionObs_latObs :128, stencilRadius :130, stencil_phys_zero :131 | S* | same r3; radius 1 (R3LatObs:57) |
| latObs_gauge_invariant :132, _trans_covariant :134, _local :136 | S* | same r3; LS Statements.lean:357, :363 |
| r_step :139, r_nonneg :140, r_lt_one :141 | D | any 0 <= r < 1 (J54 uses 1/4) |
| dyadic_step_bound :142, n = 0 | D | S_k(0) = 1: Statements.lean:334; OS0Instance.lean:33 |
| dyadic_step_bound, n = 1 | S* | S_k(1) = 0 for c_k = mean: OS0Instance.lean:48, :92, :81 |
| dyadic_step_bound, n = 2 / n >= 3 | O | first gap is n = 2 (section 3); n >= 3 needs more |
| lat_os0_bound :146 | O | OS0Instance.lean:142, conditional on WordBound (OS0Conditional:19) |
| lat_iso4_restoration :152 | O | AG scratch TranslationRestoration: translation half only |
| lat_reflection_positivity :157 | O | even L_k: LS EvenSchedulePackage.lean:100 from open :73 |
| Δ :164, Δ_pos :165, lat_exponential_clustering :166 | O | O-GAP; untouched here |
| c0 :170, c0_pos :171, u0 :172, u0_pos :173 | D | constants |
| lat_nonGaussian_actionObs :174 (pair / quartic) | O | pair = anchor (a), section 3; AnchorsLower:36 / :40 |

Note: TrajectoryFields = SC/claude/trajectory-fields-lean-2026-12-05/candidate/YMCentre/Reflection/
TrajectoryFields.lean. OS0Instance and OS0Conditional are in SC/claude/j56-densmean-xfree-lean-2026-12-05.
Consumers: toEuclideanOSPackage OSR:245. schwinger_from_wilson := schwinger_tendsto OSR:193 uses only
dyadic_step_bound, r_nonneg and r_lt_one (via OSR:73). os0, os1, os2 and os4 take the matching lat_* field.
os3 is unconditional. nonGaussian uses lat_nonGaussian_actionObs with OSR:210 and :216.

## 2. Existing results

Canonical (LS, built):
- V3Content.lean:177 def latticeCov N L hL β y y' := E[s_y s_y'] - E[s_y] E[s_y'] (s = localWilsonDensity).
- V3Content.lean:75 renorm_connected (z c) (A B) (hA : Continuous A) (hB : Continuous B):
  E[z(A-c) * z(B-c)] - E[z(A-c)] E[z(B-c)] = z^2 (E[A B] - E[A] E[B]). Unconditional.
- V3Content.lean:204 renormalized_cov_tendsto. Conditional on P : EuclideanOSPackage N (the target) and x ≠ y.
- V3ContentRenorm.lean:65 |localWilsonDensity| <= 32; :73 |latticeCov ..| <= 2048. Both unconditional.
- V3ContentRenorm.lean:102 zk_not_tendsto_zero (P : EuclideanOSPackage N). Conditional on the target.
- ShiftedLogConvex.lean:51 wilsonExpectation_configShift; Statements.lean:363 localWilsonDensity_configShift.
- StrongCoupling/ExactBetaZeroCov.lean:215 (hL3 : 3 <= L) (hy : y ≠ y') : latticeCov 2 L hL 0 y y' = 0.
- Reflection/ConnectedSliceRP.lean:97, :103, :172: spatial slice density only; >= 0 and log-convex, not > 0.
- No concrete (a_k, β_k, z_k) schedule exists anywhere in LS.
Scratch Lean, isolated accepted:
- ES/ZWindowCore.lean:131 scale_pair, under (hobs : ∀ y U, latObs O y U = z * (localWilsonDensity N L U y - c)):
  connectedPair (wilsonSchwingerApprox N L hL a β latObs) O x y = z^2 * connectedPair (.. (densObs N L)) () x y.
  :148 connectedPair_dens = the explicit Wilson covariance at y_x, y_y.
- ES/AnchorsLower.lean:60 pair_r3: connectedTwoPoint (Sact N T κ k) () 1 = κ^2 * PiK (T.a k) (covT N T k).
  :148 anchors_of_lower is conditional on PairLower and FourLower.
Scratch Lean, unbuilt (AG, SC/antigravity/q1_challenge):
- PreETwoPointScaleComparison_v2.lean:204 is the exact n = 2 step on preE = vol + round + loopRenorm +
  actionDefect costs. It uses coarseDecimate :74 and Haar pushforward :141. Premises :219 (four_costs_decay and
  unit_sep_non_erasure) are unproved.
- PreETwoRefScaleMatching.lean:144 twoRefScaleMatched_iff requires 0 < refCov1.
Paper only:
- SC/codex/j54-all-arity-forward-mirror-2026-12-02/NOTE.md proves dyadic_step_bound with r_step = 1/4 by thinning a
  compactly convergent sequence. It is conditional on external A-S LocalCumulantBounds and torus matching
  (external YM4 commit 3932084a), which are not Lean-verified here.
- J50/J51 anchors, Π_k ≍ 1. Conditional on external A-S; see SC/claude/z-window-consistency-2026-12-05/NOTE.md.
- SC/claude/q1/preE_cov_positivity_v1: C(n) = Q_τ(P_n) - Q_τ(A_n)/4, indefinite. Codex: CORRECTIONS REQUIRED.
- AG ..._DERIVATION_AND_OBSTRUCTION.md §5: three unpaid rates (bulk κ3 summability, β-a matching, z-β lock).

## 3. First unproved Wilson step estimate

Write y_k x := continuumToLattice (L_k k) (a_k k) x and Cov_k(x,x') := latticeCov 2 (L_k k) (L_pos k) (β_k k)
(y_k x) (y_k x'). Under hobs and c_k = site mean, S_k(1) = 0 and S_k(2)(x,x') = z_k^2 Cov_k(x,x') exactly. The n = 2
dyadic_step_bound plus the pair conjunct of lat_nonGaussian_actionObs (c_k cancels there) is therefore exactly this:

```lean
-- PROPOSED, NOT PROVED. Same L_k, L_pos, a_k, β_k, z_k as D (latObs and c_k as above).
-- Hypotheses carried by D: 0 < c0, 0 <= r, r < 1, ∀ k, 0 < z_k k.
def PairStepAndAnchor (L_k : ℕ → ℕ) (L_pos : ∀ k, 0 < L_k k) (a_k β_k z_k : ℕ → ℝ) (r c0 : ℝ) : Prop :=
  (∀ᶠ k in Filter.atTop, c0 ≤ z_k k ^ 2 * YMSpec.V3Content.latticeCov 2 (L_k k) (L_pos k) (β_k k)
      (continuumToLattice (L_k k) (a_k k) 0)
      (continuumToLattice (L_k k) (a_k k) (euclideanTimePoint 1))) ∧
  ∀ x x' : Spacetime4D, x ≠ x' → ∃ (D : ℝ) (k₀ : ℕ), 0 ≤ D ∧ ∀ k, k₀ ≤ k →
    |z_k (k + 1) ^ 2 * YMSpec.V3Content.latticeCov 2 (L_k (k + 1)) (L_pos (k + 1)) (β_k (k + 1))
        (continuumToLattice (L_k (k + 1)) (a_k (k + 1)) x)
        (continuumToLattice (L_k (k + 1)) (a_k (k + 1)) x') -
      z_k k ^ 2 * YMSpec.V3Content.latticeCov 2 (L_k k) (L_pos k) (β_k k)
        (continuumToLattice (L_k k) (a_k k) x) (continuumToLattice (L_k k) (a_k k) x')| ≤ D * r ^ k
```

Why this is the first gap (checked, not assumed):
1. The n = 0 and n = 1 steps are 0 (section 1).
2. dyadic_step_bound alone is not the gap. With z_k := r^k, |S_k(n)| <= (64 r^k)^n by Statements.lean:423 and
   V3ContentRenorm.lean:65, so the step bound holds on any (L_k, a_k, β_k). Conjunct (a) rules this out. This is
   already recorded in coordination/ag-driver/CURRENT_PATH.md:36, and the canonical guard is zk_not_tendsto_zero.
3. The rate is soft: J54 gets r = 1/4 by thinning. The content is the comparison at the anchor normalization.
4. Take the smallest z_k that (a) allows, z_k^2 = c0 / Cov_k(0, e_0). Then (b) becomes the z-free ratio step
   |R_{k+1} - R_k| <= (D/c0) r^k, with R_k(x,x') := Cov_k(x,x') / Cov_k(0, e_0).
5. The primitive fact inside (a) is: eventually 0 < Cov_k(0, e_0). It has no Lean proof for any β > 0. At β = 0 the
   value is 0 (ExactBetaZeroCov.lean:215). Reflection positivity signs only the spatial slice part
   (ConnectedSliceRP.lean:97). For the full density the parity split is indefinite (paper above).
6. Every other O field needs these inputs plus more. None of them sits below n = 2.
Proved inputs: latticeCov; bound V3ContentRenorm.lean:73; renorm_connected V3Content.lean:75; translation invariance
(ShiftedLogConvex.lean:51, Statements.lean:363). Scratch-accepted: scale_pair :131, connectedPair_dens :148,
actualS_one :48, schedule fields. The preE four-cost identity exists but is unbuilt.
Concrete schedules, both scratch:
- A-S: L_k = 2 M_k, a_k = L^(m - K_k), z_k = κ a_k^(-4), c_k = site mean, β_k under hβ (R3LatObs.lean:92-107).
  Here (a) ⟺ PairLower (AnchorsLower.lean:36 via pair_r3 :60). J50 supplies it on paper only.
- preE: M_k = 4^(k+1), a_k = 2^(-k), β_k = β₀ + b k, z_k = z* β_k 16^k (v2 :15-:45). Here (b) = the four costs.

## 4. Smallest Lean target

The lemma below is kinematic and contains no estimate. It makes section 3 a Lean Prop on canonical objects and closes
the n <= 1 steps. Suggested home: a new LS/YMCentre/Continuum/PairStep.lean, so no existing file changes.

```lean
import YMSpec.OSReconstruction
import YMSpec.V3Content
import YMCentre.Reflection.ShiftedLogConvex

theorem schwingerApprox_two_eq_cov {L : ℕ} (hL : 0 < L) (a β z c : ℝ)
    (latObs : Unit → LatticeSite L → LatticeConfig 2 L → ℝ)
    (hobs : ∀ y U, latObs () y U = z * (localWilsonDensity 2 L U y - c))
    (hc : c = @wilsonExpectation 2 L ⟨hL.ne'⟩ β (fun U => localWilsonDensity 2 L U 0))
    (x x' : Spacetime4D) :
    YMSpec.wilsonSchwingerApprox 2 L hL a β latObs 2 ![(), ()] ![x, x'] =
      z ^ 2 * YMSpec.V3Content.latticeCov 2 L hL β (continuumToLattice L a x) (continuumToLattice L a x')
```

Companions under the same hypotheses: the n = 1 value is 0, and the n = 0 value is 1 (wilsonExpectation_const).
Proof route: Fin.prod_univ_two, then hobs; renorm_connected V3Content.lean:75 as in the proof of :204. The one-point
term is 0 by ShiftedLogConvex.lean:51, Statements.lean:363 and hc, a port of OS0Instance siteMean_eq_zero :81.
ES/ZWindowCore.lean:131 and :148 contain the same algebra. After this lemma the first content lemma is eventual
0 < Cov_k(0, e_0) on the chosen schedule. The repo has no admissible route to it; small-β expansion is excluded.

## 5. Search log

/usr/bin/grep -rn over LS, SC/{codex,antigravity,claude}, research/ and coordination/ (quoted --include='*.lean'):
- dyadic_step_bound: OSR:142, :193; EvenSchedulePackage; AG CompactLimitClayReduction; J54 NOTE; AG preE.
- latticeCov: V3Content:177, V3ContentRenorm:73, ExactBetaZeroCov:215, AG preE / RefScaleMatching.
- scale_pair, connectedPair_dens, pair_r3, PairLower: ES ZWindowCore and AnchorsLower only.
- dyadic_select, JointCompactConv: ledger mentions only. No dyadic_select declaration exists (L-DYAD parked).
- a_k :=, preEa_k, ASTrajectory: none in LS; SC TrajectoryFields and AG preE only.
- coarseDecimate, four_costs, unit_sep_non_erasure, refCov1: AG q1_challenge only.
- strict covariance positivity: preE_cov_positivity_v1 paper plus the Codex review; no Lean.
- trivially satisfiable / z_k -> 0: coordination/ag-driver/CURRENT_PATH.md:36.
ASTERISM: I attempted one workbench_search with public keywords ("quotient of two sequences with geometric Cauchy
steps and denominator bounded below"). The worker failed ("container not running", "Connection closed"). I did not
retry it, made no other Workbench call, and used no Workbench result.
