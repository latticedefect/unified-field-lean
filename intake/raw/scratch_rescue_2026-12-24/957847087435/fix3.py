import re
p='/Users/tomblackburn/Developer/rh-lean/Vendor/Whole/Dec23/ChemicalPotential/RicciStep.lean'
s=open(p).read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:80]); s=s.replace(a,b)
s=s.replace('ricciStep','lawStep')
a=s.index('/-!\n# One Ricci'); b=s.index('set_option autoImplicit false')
s=s[:a]+"""/-!
# One Ricci flow step minimises cost plus relative entropy

The record's step on an edge of weight `w` and curvature `κ` is `flowStep h κ w = (1 − hκ) w` (`RH.Thesis.RicciFlow`). Normalised over
the edges it is `lawStep`.

* `step_decomp`, `lawStep_unique_min`: **the step from the law `p` is the only minimiser, over the laws `x` on the edges of `p`, of**
  `stepAction h κ p x = Σ_e C_e x_e + (1/h) Σ_e x_e log (x_e/p_e)`, with the cost `C_e = −(1/h) log (1 − hκ_e)`; the excess of any
  other law is `1/h` times its relative entropy to the step.
* `curvature_le_stepCost`, `tendsto_stepCost`: the cost is at least the curvature and tends to it as `h → 0`.
* `stepAction_lawStep`: the least value is the cost of the mean curvature. `mean_drop`: at fixed curvatures the step lowers the mean
  curvature by `h` times its variance over `1 − h` times the mean.
* `hasDerivAt_stepAction`, `equilibrium_step_iff`: the derivative in the weight of an edge is its chemical potential, and the step is the
  only positive law at which every edge has the same one. `lawStep_fixed_iff`: the step fixes a law exactly when the curvature is the same
  on all its edges.
* `W1`, `ollivier`: the transport distance of two laws on a finite set, and Ollivier's curvature `1 − W₁(P_i, P_j)/d(i, j)` of a walk, `0`
  on a loop. `ollivier_le_one`: it is at most `1`, so the step is defined for every `0 < h < 1`.
* `ricciWalk`: the step on a reversible walk `YangMills.Walk`, again a reversible walk; its conductances are `flowStep h κ_ij c_ij`
  (`ricciWalk_c`). `ricciWalk_row_min`, `ricciWalk_edge_min`: each row of transition probabilities, and the law of the edges, is the
  only minimiser from the old one. `ricciFlow_min`: at every step of the flow, with the curvature of the current walk.
  `family_ricci_min`: at every level, on the walk of a half-step family (`YangMills.HalfStepFamily`).
* The heat flow makes the same kind of step, with the square of the distance for the relative entropy (`form_step_gap`, for any symmetric
  form). `graph_heat_min`: `RH.RicciHorth.dStep` on every finite weighted Brandt matrix, the only minimiser. `level_heat_min`,
  `hecke_heat_min`: `RH.RicciHorth.flowStep` at every cascade level, a minimiser among the vectors with the same photon part, by the
  level's Hodge index. `clip_heat_min`: `RH.Thesis.RicciClip.flowMap`.
* `walk_heat_tendsto`, `stepped_heat_tendsto`: the walk after a curvature step meets the hypotheses of the every-graph heat flow
  (`RH.RicciHorth.dIter_tendsto`) but for its gap, and with a gap that flow goes to the new photon, the new stationary weights.

Why it is here: it makes one step of the curvature flow a chemical equilibrium, on the walks whose entropy
`RH.ChemicalPotential.second_law` dissipates, and puts it beside the heat flow that the doors of `RH.RicciHorth` use. The cost and the
reference law change at every step; no one function is shown to decrease along the flow.
-/

"""+s[b:]
r("import Definitions.Def_RH_Thesis_RicciClip\n","import Definitions.Def_RH_Thesis_RicciClip\nimport Definitions.Def_U64_LatticeClasses\nimport Vendor.Whole.Nov16.RicciHorth\n")
r("""  unfold lawStep flowStep
  rw [div_eq_zero_iff, or_iff_left (step_mass_pos hk hp hs).ne', mul_eq_zero, or_iff_right (hk e).ne']""",
"""  rw [lawStep, div_eq_zero_iff, or_iff_left (step_mass_pos hk hp hs).ne']
  unfold flowStep
  rw [mul_eq_zero, or_iff_right (hk e).ne']""")
r("theorem step_decomp (hh : 0 < h) (hk","theorem step_decomp (hk")
s=s.replace("step_decomp hh hk","step_decomp hk")
r("theorem stepAction_lawStep (hh : 0 < h) (hk","theorem stepAction_lawStep (hk")
s=s.replace("stepAction_lawStep hh hk","stepAction_lawStep hk")
r("""end Step
""","""/-- **The step fixes a law exactly when the curvature is the same on all its edges.** -/
theorem lawStep_fixed_iff (hh : h ≠ 0) (hk : ∀ e, 0 < 1 - h * κ e) (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) :
    lawStep h κ p = p ↔ ∀ e, p e ≠ 0 → κ e = ∑ f, κ f * p f := by
  have hZ := (step_mass_pos hk hp hs).ne'
  have key : ∀ e, lawStep h κ p e = p e ↔ (p e ≠ 0 → κ e = ∑ f, κ f * p f) := fun e => by
    rw [lawStep, div_eq_iff hZ, step_mass hs, show flowStep h (κ e) (p e) = (1 - h * κ e) * p e from rfl]
    constructor
    · intro H hpe
      have h1 : 1 - h * κ e = 1 - h * ∑ f, κ f * p f := mul_right_cancel₀ hpe (by linarith)
      exact mul_left_cancel₀ hh (by linarith)
    · intro H
      by_cases hpe : p e = 0
      · rw [hpe]; ring
      · rw [H hpe]; ring
  exact ⟨fun H e => (key e).1 (congrFun H e), fun H => funext fun e => (key e).2 (H e)⟩

end Step
""")
r("theorem sum_c (w : Walk ι)","omit [DecidableEq ι] in\ntheorem sum_c (w : Walk ι)")
r("""end Curvature
""","""/-- **At every level**: on the walk of a half-step family (the counts of `q`-neighbours of a class set with their masses), the law of the
edges after a Ricci step is the only minimiser of the curvature cost plus the relative entropy to the old one. -/
theorem family_ricci_min [Nonempty ι] (F : HalfStepFamily ι) :
    IsLaw (edgeLaw F.walk) (edgeLaw (ricciWalk d hd hs h h0 h1 F.walk)) ∧ ∀ x, IsLaw (edgeLaw F.walk) x →
      stepAction h (fun e : ι × ι => ollivier d F.walk.P e.1 e.2) (edgeLaw F.walk) (edgeLaw (ricciWalk d hd hs h h0 h1 F.walk)) ≤
          stepAction h (fun e : ι × ι => ollivier d F.walk.P e.1 e.2) (edgeLaw F.walk) x ∧
        (stepAction h (fun e : ι × ι => ollivier d F.walk.P e.1 e.2) (edgeLaw F.walk) x =
            stepAction h (fun e : ι × ι => ollivier d F.walk.P e.1 e.2) (edgeLaw F.walk) (edgeLaw (ricciWalk d hd hs h h0 h1 F.walk)) ↔
          x = edgeLaw (ricciWalk d hd hs h h0 h1 F.walk)) :=
  ricciWalk_edge_min hd hs h0 h1 F.walk

end Curvature
""")
a=s.index("/-! ## 6. The heat flow -/")
s=s[:a]+"""/-! ## 6. The heat flow -/

section Heat

/-- **The heat step, for any symmetric form**: in `b(a, y) + b(y − x, y − x)/(2 dt)` the excess of `y` over the step `x − dt·a` is
`b(z, z)/(2 dt)`, `z = y − (x − dt·a)`. -/
theorem form_step_gap {V : Type*} [AddCommGroup V] [Module ℝ V] (b : LinearMap.BilinForm ℝ V) (hb : ∀ x y, b x y = b y x) {dt : ℝ}
    (hdt : dt ≠ 0) (a x y : V) :
    b a y + b (y - x) (y - x) / (2 * dt) =
      b a (x - dt • a) + b (x - dt • a - x) (x - dt • a - x) / (2 * dt) + b (y - (x - dt • a)) (y - (x - dt • a)) / (2 * dt) := by
  obtain ⟨z, rfl⟩ : ∃ z, y = x - dt • a + z := ⟨y - (x - dt • a), by abel⟩
  have e1 : x - dt • a + z - x = z - dt • a := by abel
  have e2 : x - dt • a - x = -(dt • a) := by abel
  have e3 : x - dt • a + z - (x - dt • a) = z := by abel
  rw [e1, e2, e3]
  simp only [map_sub, map_add, map_neg, map_smul, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, hb z a]
  field_simp
  ring

open RH.RicciHorth RH.CascadeBridge

/-- **At every cascade level the flow step is a minimiser**, among the vectors with the same pairing with the photon: the level's form is
not positive off the photon (its Hodge index), so its negative measures the distance there. -/
theorem level_heat_min {L : CascadeLevel} {A : L.V →ₗ[ℝ] L.V} (hA : ∀ a b, L.B (A a) b = L.B a (A b)) (hAH : A L.H = 0) {dt : ℝ}
    (hdt : 0 < dt) (x y : L.V) (hy : L.B y L.H = L.B x L.H) :
    -(L.B (A x) (RH.RicciHorth.flowStep L A dt x) +
        L.B (RH.RicciHorth.flowStep L A dt x - x) (RH.RicciHorth.flowStep L A dt x - x) / (2 * dt)) ≤
      -(L.B (A x) y + L.B (y - x) (y - x) / (2 * dt)) := by
  have h1 := form_step_gap L.B L.symm hdt.ne' (A x) x y
  have h2 : L.B (y - RH.RicciHorth.flowStep L A dt x) L.H = 0 := by
    rw [LinearMap.map_sub₂, B_flowStep_H hA hAH, hy, sub_self]
  have h3 := div_nonpos_of_nonpos_of_nonneg (L.hodge _ h2) (show 0 ≤ 2 * dt by linarith)
  unfold RH.RicciHorth.flowStep at h3 ⊢
  linarith

/-- The Hecke flow of `RH.RicciHorth.rh_of_brandt_banach_heckeClip`, at a prime of the level. -/
theorem hecke_heat_min {L : CascadeLevel} {p : ℕ} (hp : p ∈ L.primes) {dt : ℝ} (hdt : 0 < dt) (x y : L.V) (hy : L.B y L.H = L.B x L.H) :
    -(L.B (heckeLap L p x) (RH.RicciHorth.flowStep L (heckeLap L p) dt x) +
        L.B (RH.RicciHorth.flowStep L (heckeLap L p) dt x - x) (RH.RicciHorth.flowStep L (heckeLap L p) dt x - x) / (2 * dt)) ≤
      -(L.B (heckeLap L p x) y + L.B (y - x) (y - x) / (2 * dt)) :=
  level_heat_min (heckeLap_selfAdj hp) (heckeLap_H hp) hdt x y hy

variable {ι : Type} [Fintype ι]

theorem wip_self_eq_zero {m : ι → ℝ} (hm : ∀ i, 0 < m i) {z : ι → ℝ} (h : wip m z z = 0) : z = 0 := by
  funext i
  have h1 := coord_sq_le hm z i
  rw [h, mul_zero] at h1
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))

/-- **On every finite weighted graph the heat step is the only minimiser** of `⟨Lap x, y⟩ + ‖y − x‖²/(2 dt)` in the weighted form. -/
theorem graph_heat_min {m : ι → ℝ} (hm : ∀ i, 0 < m i) (μ : ℝ) (B : Matrix ι ι ℝ) {dt : ℝ} (hdt : 0 < dt) (x y : ι → ℝ) :
    wip m (dLap μ B x) (dStep μ dt B x) + wip m (dStep μ dt B x - x) (dStep μ dt B x - x) / (2 * dt) ≤
        wip m (dLap μ B x) y + wip m (y - x) (y - x) / (2 * dt) ∧
      (wip m (dLap μ B x) y + wip m (y - x) (y - x) / (2 * dt) =
          wip m (dLap μ B x) (dStep μ dt B x) + wip m (dStep μ dt B x - x) (dStep μ dt B x - x) / (2 * dt) ↔ y = dStep μ dt B x) := by
  let b : LinearMap.BilinForm ℝ (ι → ℝ) := LinearMap.mk₂ ℝ (wip m) wip_add_left (fun c x y => wip_smul_left c x y) wip_add_right
    (fun c x y => wip_smul_right c x y)
  have hgap : wip m (dLap μ B x) y + wip m (y - x) (y - x) / (2 * dt) =
      wip m (dLap μ B x) (dStep μ dt B x) + wip m (dStep μ dt B x - x) (dStep μ dt B x - x) / (2 * dt) +
        wip m (y - dStep μ dt B x) (y - dStep μ dt B x) / (2 * dt) := form_step_gap b (fun x y => wip_comm x y) hdt.ne' (dLap μ B x) x y
  have h2 : 0 < 2 * dt := by linarith
  rw [hgap]
  refine ⟨le_add_of_nonneg_right (div_nonneg (wip_self_nonneg hm _) h2.le), ?_⟩
  rw [add_eq_left, div_eq_zero_iff, or_iff_left h2.ne']
  exact ⟨fun H => sub_eq_zero.1 (wip_self_eq_zero hm H), fun H => by rw [H, sub_self]; simp [wip]⟩

open RH.Thesis.SpectralBridge RH.Thesis.RicciClip in
open scoped InnerProductSpace in
/-- The heat flow of `RH.Thesis.RicciClip`, on a Euclidean space: the step is the only minimiser of `⟪Tx, y⟫ + ‖y − x‖²/(2 dt)`. -/
theorem clip_heat_min {n : ℕ} {dt : ℝ} (hdt : 0 < dt) (T : Vec n →ₗ[ℝ] Vec n) (x y : Vec n) :
    ⟪T x, flowMap dt T x⟫_ℝ + ‖flowMap dt T x - x‖ ^ 2 / (2 * dt) ≤ ⟪T x, y⟫_ℝ + ‖y - x‖ ^ 2 / (2 * dt) ∧
      (⟪T x, y⟫_ℝ + ‖y - x‖ ^ 2 / (2 * dt) = ⟪T x, flowMap dt T x⟫_ℝ + ‖flowMap dt T x - x‖ ^ 2 / (2 * dt) ↔ y = flowMap dt T x) := by
  have hgap := form_step_gap (V := Vec n) (bilinFormOfRealInner) (fun x y => real_inner_comm y x) hdt.ne' (T x) x y
  simp only [bilinFormOfRealInner_apply, real_inner_self_eq_norm_sq] at hgap
  have h2 : 0 < 2 * dt := by linarith
  unfold flowMap
  rw [hgap]
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  rw [add_eq_left, div_eq_zero_iff, or_iff_left h2.ne', sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-! ## 7. The heat flow after a curvature step -/

open YangMills

/-- **The heat flow on a reversible walk goes to its photon**, the stationary weights, when the walk has a gap. -/
theorem walk_heat_tendsto [Nonempty ι] (w : Walk ι) {g : ℝ}
    (hgap : ∀ y : ι → ℝ, ∑ i, y i = 0 → g * wip w.π y y ≤ wip w.π y (dLap 1 (Matrix.of w.P) y)) (hg : 0 < g) (hg2 : g ≤ 2) (x : ι → ℝ) :
    dLap 1 (Matrix.of w.P) w.π = 0 ∧
      Filter.Tendsto (fun N => dIter 1 (g / (4 * 1 ^ 2)) (Matrix.of w.P) N x) Filter.atTop
        (nhds (((∑ i, x i) / ∑ i, w.π i) • w.π)) :=
  ⟨dLap_mass w.ward w.balance, dIter_tendsto w.π_pos w.P_nonneg w.ward w.balance hgap hg (by linarith) x⟩

/-- **After a curvature step the heat flow goes to the new photon**: the walk `ricciWalk` meets every hypothesis of the every-graph heat
flow but the gap, which is assumed of the new walk. -/
theorem stepped_heat_tendsto [Nonempty ι] [DecidableEq ι] {d : ι → ι → ℝ} (hd : ∀ i j, 0 ≤ d i j) (hs : ∀ i j, d i j = d j i) {h : ℝ}
    (h0 : 0 < h) (h1 : h < 1) (w : Walk ι) {g : ℝ}
    (hgap : ∀ y : ι → ℝ, ∑ i, y i = 0 → g * wip (ricciWalk d hd hs h h0 h1 w).π y y ≤
      wip (ricciWalk d hd hs h h0 h1 w).π y (dLap 1 (Matrix.of (ricciWalk d hd hs h h0 h1 w).P) y))
    (hg : 0 < g) (hg2 : g ≤ 2) (x : ι → ℝ) :
    dLap 1 (Matrix.of (ricciWalk d hd hs h h0 h1 w).P) (ricciWalk d hd hs h h0 h1 w).π = 0 ∧
      Filter.Tendsto (fun N => dIter 1 (g / (4 * 1 ^ 2)) (Matrix.of (ricciWalk d hd hs h h0 h1 w).P) N x) Filter.atTop
        (nhds (((∑ i, x i) / ∑ i, (ricciWalk d hd hs h h0 h1 w).π i) • (ricciWalk d hd hs h h0 h1 w).π)) :=
  walk_heat_tendsto _ hgap hg hg2 x

end Heat

end RH.ChemicalPotential
"""
open(p,'w').write(s)
