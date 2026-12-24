import Vendor.Whole.Dec24.GravityLaw.GaussErgodic.Liouville
import Vendor.Whole.Dec24.GravityLaw.GaussErgodic.NatExt

/-!
# The billiard flow is ergodic for Liouville measure

* `billiardFlow t`: the motion of a state for the time `t`. `billiardFlow_law`: for almost every state it is the path
  given by the law `IsBilliardPath`, and the only one (`billiardFlow_unique`).
* `billiardFlow_mp`: it preserves `liouville`.
* `billiardFlow_ergodic`: **a measurable set of states that the flow leaves invariant is null or conull.** Such a set is a
  `GL(2, ℤ)`-invariant set of pairs of endpoints; every generic pair is moved into `eraDom` (`exists_eraDom`), and there
  the set is invariant under `eraTwo`, which is ergodic.

On the path: this is the classical chaos of the billiard whose waves are the Hecke waves of the record.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.GaussErgodic

open MeasureTheory Set Filter Topology RH.BilliardBound
open scoped ENNReal MatrixGroups

/-! ## 1. The group preserves the measure -/

theorem measurable_actC (g : G2) : Measurable (actC g) := by
  have h1 := measurable_mob g
  have h2 := measurable_den g
  unfold actC
  fun_prop

theorem measurable_smulG (g : G2) : Measurable fun s : GState => g • s :=
  ((measurable_actC g).comp measurable_subtype_coe).subtype_mk

theorem gen_mp (i : Fin 3) : MeasurePreserving (fun s : GState => rr i • s) ka ka := by
  have hR : MeasurePreserving (actC (rr i)) kc kc := by
    fin_cases i
    · exact kc_r0
    · exact kc_r1
    · exact kc_r2
  refine sub_mp hR (fun s => rfl) fun x hx => ?_
  have h1 := actC_mem (rr i) hx
  have h2 : actC (rr i) (actC (rr i) x) = x := by
    fin_cases i
    · show actC r0 (actC r0 x) = x
      simp [act_r0]
    · show actC r1 (actC r1 x) = x
      simp [act_r1]
    · show actC r2 (actC r2 x) = x
      have hx' : actC r2 x ∈ goodSet := hx
      rw [act_r2] at hx'
      have ha : x.1.1 ≠ 0 := fun h => hx'.1.1.ne_zero (by show x.1.1⁻¹ = 0; rw [h, inv_zero])
      have hb : x.1.2 ≠ 0 := fun h => hx'.1.2.1.ne_zero (by show x.1.2⁻¹ = 0; rw [h, inv_zero])
      rw [act_r2, act_r2]
      ext
      · simp
      · simp
      · simp only
        field_simp
  rwa [h2] at h1

theorem mp_mul {g h : G2} (hg : MeasurePreserving (fun s : GState => g • s) ka ka)
    (hh : MeasurePreserving (fun s : GState => h • s) ka ka) :
    MeasurePreserving (fun s : GState => (g * h) • s) ka ka := by
  have := hg.comp hh
  have e : (fun s : GState => (g * h) • s) = (fun s : GState => g • s) ∘ fun s : GState => h • s :=
    funext fun s => mul_smul g h s
  rwa [e]

theorem mp_inv {g : G2} (hg : MeasurePreserving (fun s : GState => g • s) ka ka) :
    MeasurePreserving (fun s : GState => g⁻¹ • s) ka ka := by
  refine ⟨measurable_smulG _, ?_⟩
  conv_lhs => rw [← hg.map_eq]
  rw [Measure.map_map (measurable_smulG _) (measurable_smulG _)]
  have : ((fun s : GState => g⁻¹ • s) ∘ fun s : GState => g • s) = id := funext fun s => inv_smul_smul g s
  rw [this, Measure.map_id]

/-- **`GL(2, ℤ)` preserves Liouville measure.** -/
theorem smul_mp (g : G2) : MeasurePreserving (fun s : GState => g • s) ka ka := by
  have hSL : ∀ k : SL(2, ℤ), MeasurePreserving (fun s : GState => ofSL k • s) ka ka := by
    intro k
    have hk : k ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
      rw [_root_.SpecialLinearGroup.SL2Z_generators]; trivial
    induction hk using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · have : ofSL ModularGroup.S = rr 0 * rr 2 := Units.ext (by decide)
        rw [this]; exact mp_mul (gen_mp 0) (gen_mp 2)
      · rw [mem_singleton_iff] at hx
        subst hx
        have : ofSL ModularGroup.T = rr 1 * rr 0 := Units.ext (by decide)
        rw [this]; exact mp_mul (gen_mp 1) (gen_mp 0)
    | one =>
      have : (fun s : GState => ofSL 1 • s) = id := funext fun s => by rw [ofSL_one, one_smul]; rfl
      rw [this]; exact MeasurePreserving.id ka
    | mul x y _ _ hx hy => rw [ofSL_mul]; exact mp_mul hx hy
    | inv x _ hx => rw [ofSL_inv]; exact mp_inv hx
  rcases sg_cases g with h | h
  · obtain ⟨k, rfl⟩ := exists_ofSL h
    exact hSL k
  · have h3 : sg (r0 * g) = 1 := by rw [sg_mul, sg_r0, h]; norm_num
    obtain ⟨k, hk⟩ := exists_ofSL h3
    have : g = rr 0 * ofSL k := by
      rw [hk, ← mul_assoc]
      show g = r0 * r0 * g
      rw [r0_mul_self, one_mul]
    rw [this]; exact mp_mul (gen_mp 0) (hSL k)

/-- The free motion preserves Liouville measure. -/
theorem gfl_mp (t : ℝ) : MeasurePreserving (gfl t) ka ka := by
  refine sub_mp (kc_flC t) (fun s => rfl) fun x hx => ?_
  have h1 := flC_mem (-t) hx
  have h2 : flC (-t) (flC t x) = x := by
    simp only [flC, neg_neg]
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rwa [h2] at h1

/-! ## 2. The states of the table are a fundamental domain -/

/-- `GL(2, ℤ)` modulo the elements that act trivially. -/
def WG : Subgroup (Equiv.Perm GState) := (MulAction.toPermHom G2 GState).range

instance : Countable WG := (countable_range (MulAction.toPermHom G2 GState)).to_subtype

theorem WG_exists (w : WG) : ∃ g : G2, ∀ s : GState, w • s = g • s := by
  obtain ⟨_, g, rfl⟩ := w
  exact ⟨g, fun s => rfl⟩

/-- The class of an element of `GL(2, ℤ)`. -/
def toWG (g : G2) : WG := ⟨MulAction.toPermHom G2 GState g, g, rfl⟩

theorem toWG_smul (g : G2) (s : GState) : toWG g • s = g • s := rfl

instance : MeasurableConstSMul WG GState := ⟨fun w => by
  obtain ⟨g, hg⟩ := WG_exists w
  have : (fun s : GState => w • s) = fun s => g • s := funext hg
  show Measurable fun s : GState => w • s
  rw [this]; exact measurable_smulG g⟩

instance : SMulInvariantMeasure WG GState ka := ⟨fun w B hB => by
  obtain ⟨g, hg⟩ := WG_exists w
  have : (fun s : GState => w • s) = fun s => g • s := funext hg
  rw [this]; exact (smul_mp g).measure_preimage hB.nullMeasurableSet⟩

theorem measurable_wA (i : Fin 3) : Measurable (wA i) := by
  fin_cases i
  · exact measurable_id
  · exact (by fun_prop : Measurable fun a : ℝ => 1 - 2 * a)
  · exact (by fun_prop : Measurable fun a : ℝ => a ^ 2 - 1)

theorem measurable_wf (i : Fin 3) : Measurable (wf i) := by
  have h := measurable_wA i
  unfold wf
  fun_prop

theorem measurableSet_TP : MeasurableSet TP := by
  have : TP = ⋂ i, {s : GState | Inw i s.1} := by ext s; simp [TP]
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  have h1 : Measurable fun s : GState => wf i s.1 := (measurable_wf i).comp measurable_subtype_coe
  have h2 : Measurable fun s : GState => wA i s.1.1.1 :=
    (measurable_wA i).comp (measurable_fst.comp (measurable_fst.comp measurable_subtype_coe))
  exact (measurableSet_lt measurable_const h1).union
    ((measurableSet_eq_fun h1 measurable_const).inter (measurableSet_lt h2 measurable_const))

/-- Every translate of `TP` along the free motion is a fundamental domain. -/
theorem fund_dom (t : ℝ) : IsFundamentalDomain WG (gfl t ⁻¹' TP) ka := by
  refine IsFundamentalDomain.mk' ((gfl_mp t).measurable measurableSet_TP).nullMeasurableSet fun s => ?_
  obtain ⟨g, hg⟩ := exists_TP (gfl t s)
  refine ⟨toWG g, ?_, fun w hw => ?_⟩
  · show gfl t (g • s) ∈ TP
    rwa [← smul_gfl]
  · obtain ⟨k, hk⟩ := WG_exists w
    have h1 : k • gfl t s ∈ TP := by
      have : gfl t (w • s) ∈ TP := hw
      rwa [hk, ← smul_gfl] at this
    apply Subtype.ext
    apply Equiv.ext
    intro u
    show w • u = g • u
    rw [hk]
    have h2 : (k * g⁻¹) • g • gfl t s ∈ TP := by rwa [← mul_smul, inv_mul_cancel_right]
    have h3 := TP_unique hg h2 (g • u)
    rwa [← mul_smul, inv_mul_cancel_right] at h3

theorem fund_dom_zero : IsFundamentalDomain WG TP ka := by
  have h := fund_dom 0
  have : gfl 0 ⁻¹' TP = TP := by ext s; simp [gfl_zero]
  rwa [this] at h

/-! ## 3. The flow on the generic states -/

/-- The set of states whose folding lies in `B`. -/
def unfold' (B : Set GState) : Set GState := {s | fold s ∈ B}

theorem unfold_eq (B : Set GState) : unfold' B = ⋃ g : G2, (fun s : GState => g • s) ⁻¹' (B ∩ TP) := by
  ext s
  simp only [mem_iUnion, mem_preimage, mem_inter_iff]
  constructor
  · intro h
    exact ⟨_, h, fold_mem s⟩
  · rintro ⟨g, h1, h2⟩
    show fold s ∈ B
    rwa [fold_eq h2]

theorem measurable_fold : Measurable fold := fun B hB => by
  show MeasurableSet (unfold' B)
  rw [unfold_eq]
  exact MeasurableSet.iUnion fun g => measurable_smulG g (hB.inter measurableSet_TP)

theorem unfold_inv (B : Set GState) (w : WG) : (fun s : GState => w • s) ⁻¹' unfold' B = unfold' B := by
  obtain ⟨g, hg⟩ := WG_exists w
  ext s
  show fold (w • s) ∈ B ↔ fold s ∈ B
  rw [hg, fold_smul]

/-- The billiard flow on the generic states. -/
def bfl (t : ℝ) (s : GState) : GState := fold (gfl t s)

theorem measurable_bfl (t : ℝ) : Measurable (bfl t) := measurable_fold.comp (gfl_mp t).measurable

/-- **The billiard flow preserves Liouville measure**, in the coordinates. -/
theorem bfl_mp (t : ℝ) : MeasurePreserving (bfl t) (ka.restrict TP) (ka.restrict TP) := by
  refine ⟨measurable_bfl t, Measure.ext fun B hB => ?_⟩
  have hU : MeasurableSet (unfold' B) := measurable_fold hB
  rw [Measure.map_apply (measurable_bfl t) hB, Measure.restrict_apply (measurable_bfl t hB), Measure.restrict_apply hB]
  have e1 : bfl t ⁻¹' B ∩ TP = gfl t ⁻¹' (unfold' B ∩ gfl (-t) ⁻¹' TP) := by
    ext s
    show (fold (gfl t s) ∈ B ∧ s ∈ TP) ↔ (fold (gfl t s) ∈ B ∧ gfl (-t) (gfl t s) ∈ TP)
    rw [← gfl_add, neg_add_cancel, gfl_zero]
  have e2 : B ∩ TP = unfold' B ∩ TP := by
    ext s
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by show fold s ∈ B; rwa [fold_of_TP h2], h2⟩
    · rintro ⟨h1, h2⟩
      have h1' : fold s ∈ B := h1
      rw [fold_of_TP h2] at h1'
      exact ⟨h1', h2⟩
  rw [e1, (gfl_mp t).measure_preimage
    (hU.inter ((gfl_mp (-t)).measurable measurableSet_TP)).nullMeasurableSet, e2]
  exact (fund_dom (-t)).measure_set_eq fund_dom_zero hU (unfold_inv B)

/-! ## 4. The physical flow -/

theorem ae_of_pair {P : ℝ × ℝ → Prop} (h : ∀ᵐ z : ℝ × ℝ, P z) : ∀ᵐ s ∂kc, P s.1 := by
  have h1 : ∀ᵐ z ∂pm, P z := pm_ac.ae_le h
  exact Measure.quasiMeasurePreserving_fst.ae h1

/-- Almost no state is on a wall. -/
theorem ae_off_wall : ∀ᵐ s ∂kc, ∀ i, wf i s ≠ 0 := by
  refine ae_all_iff.2 fun i => ?_
  have hm : MeasurableSet {s : (ℝ × ℝ) × ℝ | wf i s ≠ 0} :=
    (measurableSet_eq_fun (measurable_wf i) measurable_const).compl
  refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
  filter_upwards [pm_ac.ae_le ae_irr2] with z hz
  have hac : pr ≪ volume := withDensity_absolutelyContinuous _ _
  refine hac.ae_le ?_
  have hA := wA_ne hz.1 i
  set c := -wA i z.2 / wA i z.1 with hc
  filter_upwards [Measure.ae_ne volume (Real.sqrt c), Measure.ae_ne volume (-Real.sqrt c)] with p h1 h2 h3
  have h4 : p ^ 2 = c := by
    have : wA i z.1 * p ^ 2 + wA i z.2 = 0 := h3
    rw [hc, eq_div_iff hA]; linarith
  rw [← h4, Real.sqrt_sq_eq_abs] at h1 h2
  rcases abs_choice p with h | h
  · exact h1 h.symm
  · exact h2 (by rw [h, neg_neg])

/-- **The endpoint coordinates carry Liouville measure of the table.** -/
theorem toB_table_mp : MeasurePreserving (fun s : GState => toB s.1) (ka.restrict TP) liouville := by
  have hm : Measurable fun s : GState => toB s.1 := measurable_toB.comp measurable_subtype_coe
  refine ⟨hm, Measure.ext fun B hB => ?_⟩
  have hT : MeasurableSet {s : BState | s.1 ∈ table} := measurable_fst measurableSet_table
  rw [Measure.map_apply hm hB, Measure.restrict_apply (hm hB), liouville, Measure.restrict_apply hB, ka_apply,
    ← toB_mp.measure_preimage (hB.inter hT).nullMeasurableSet]
  refine measure_congr ?_
  filter_upwards [ae_of_pair ae_good, ae_off_wall] with x h1 h2
  apply propext
  show x ∈ Subtype.val '' ((fun s : GState => toB s.1) ⁻¹' B ∩ TP) ↔ toB x ∈ B ∩ {s : BState | s.1 ∈ table}
  constructor
  · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
    exact ⟨hs1, (table_iff s).2 fun i => (hs2 i).resolve_right fun h => h2 i h.1⟩
  · rintro ⟨hs1, hs2⟩
    have hx : x ∈ goodSet := by
      refine ⟨h1, ?_⟩
      have h3 : 0 < (x.1.2 - x.1.1) * x.2 / (1 + x.2 ^ 2) := table_height hs2
      have h4 := (div_pos_iff_of_pos_right (one_add_sq_pos x.2)).1 h3
      rwa [mul_comm]
    exact ⟨⟨x, hx⟩, ⟨hs1, TP_of_table hs2⟩, rfl⟩

theorem toB_inj : Function.Injective fun s : GState => toB s.1 := fun s u h => Subtype.ext (toB_injOn s.2 u.2 h)

instance : StandardBorelSpace GState := measurableSet_goodSet.standardBorel

theorem toB_emb : MeasurableEmbedding fun s : GState => toB s.1 :=
  (measurable_toB.comp measurable_subtype_coe).measurableEmbedding toB_inj

open Classical in
/-- The motion for the time `t` of a generic state: its geodesic folded into the table; a state outside the table stays. -/
def stepB (t : ℝ) (s : GState) : BState := if s ∈ TP then toB (bfl t s).1 else toB s.1

/-- **The billiard flow**: the motion of a state for the time `t`. On the generic states of the table it folds the geodesic
into the table; on the remaining states, a null set, it does nothing. -/
def billiardFlow (t : ℝ) : BState → BState := Function.extend (fun s : GState => toB s.1) (stepB t) id

theorem billiardFlow_toB (t : ℝ) {s : GState} (h : s ∈ TP) : billiardFlow t (toB s.1) = toB (bfl t s).1 :=
  (toB_inj.extend_apply (stepB t) id s).trans (if_pos h)

theorem measurable_billiardFlow (t : ℝ) : Measurable (billiardFlow t) := by
  have hm : Measurable fun s : GState => toB s.1 := measurable_toB.comp measurable_subtype_coe
  have h1 : Measurable (stepB t) := Measurable.ite measurableSet_TP (hm.comp (measurable_bfl t)) hm
  exact toB_emb.measurable_extend h1 measurable_id

/-- Almost every state over the table is generic. -/
theorem ae_generic : ∀ᵐ z ∂liouville, ∃ s : GState, s ∈ TP ∧ toB s.1 = z := by
  rw [← toB_table_mp.map_eq]
  refine (ae_map_iff toB_table_mp.measurable.aemeasurable ?_).2 ?_
  · have : {z : BState | ∃ s : GState, s ∈ TP ∧ toB s.1 = z} = (fun s : GState => toB s.1) '' TP := rfl
    rw [this]; exact toB_emb.measurableSet_image' measurableSet_TP
  · filter_upwards [ae_restrict_mem measurableSet_TP] with s hs
    exact ⟨s, hs, rfl⟩

/-- **The flow is the motion given by the law**: for almost every state `z` over the table, `t ↦ billiardFlow t z` obeys
`IsBilliardPath` and starts at `z`. -/
theorem billiardFlow_law : ∀ᵐ z ∂liouville, IsBilliardPath (fun t => billiardFlow t z) ∧ billiardFlow 0 z = z := by
  filter_upwards [ae_generic] with z hz
  obtain ⟨s, hs, rfl⟩ := hz
  have e : (fun t => billiardFlow t (toB s.1)) = fun t => toB (fold (gfl t s)).1 :=
    funext fun t => billiardFlow_toB t hs
  refine ⟨by rw [e]; exact fold_isBilliardPath s, ?_⟩
  rw [billiardFlow_toB 0 hs, bfl, gfl_zero, fold_of_TP hs]

/-- **It is the only one**: any path with the law of the billiard through `z` is `t ↦ billiardFlow t z`. -/
theorem billiardFlow_unique : ∀ᵐ z ∂liouville, ∀ γ : ℝ → BState, IsBilliardPath γ → γ 0 = z →
    γ = fun t => billiardFlow t z := by
  filter_upwards [billiardFlow_law] with z hz γ hγ h0
  exact billiard_unique hγ hz.1 (h0.trans hz.2.symm)

/-- The flow property, for almost every state. -/
theorem billiardFlow_add : ∀ᵐ z ∂liouville, ∀ t u, billiardFlow (t + u) z = billiardFlow t (billiardFlow u z) := by
  filter_upwards [ae_generic] with z hz t u
  obtain ⟨s, hs, rfl⟩ := hz
  have hu : bfl u s ∈ TP := fold_mem _
  rw [billiardFlow_toB _ hs, billiardFlow_toB _ hs, billiardFlow_toB _ hu]
  show _ = toB (fold (gfl t (fold (gfl u s)))).1
  rw [fold_gfl_fold, ← gfl_add]
  rfl

/-- **The billiard flow preserves Liouville measure.** -/
theorem billiardFlow_mp (t : ℝ) : MeasurePreserving (billiardFlow t) liouville liouville := by
  refine ⟨measurable_billiardFlow t, ?_⟩
  conv_lhs => rw [← toB_table_mp.map_eq]
  rw [Measure.map_map (measurable_billiardFlow t) toB_table_mp.measurable]
  have e : (billiardFlow t ∘ fun s : GState => toB s.1) =ᵐ[ka.restrict TP] (fun s : GState => toB s.1) ∘ bfl t := by
    filter_upwards [ae_restrict_mem measurableSet_TP] with s hs
    exact billiardFlow_toB t hs
  rw [Measure.map_congr e]
  exact (toB_table_mp.comp (bfl_mp t)).map_eq

/-! ## 5. Every geodesic starts an era somewhere -/

/-- The translation `x ↦ x + n`. -/
def tr (n : ℤ) : G2 := ⟨!![1, n; 0, 1], !![1, -n; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

theorem mob_tr (n : ℤ) (a : ℝ) : mob (tr n) a = a + n := by simp [mob, den, en, tr]

theorem mob_r0 (a : ℝ) : mob r0 a = -a := by simp [mob, den, en, r0]

theorem mob_r1 (a : ℝ) : mob r1 a = 1 - a := by simp [mob, den, en, r1]; ring

theorem mob_r2 (a : ℝ) : mob r2 a = a⁻¹ := by simp [mob, den, en, r2]

theorem smul_pair (g : G2) (s : GState) : (g • s).1.1 = (mob g s.1.1.1, mob g s.1.1.2) := rfl

/-- The endpoints of a geodesic at a point of the table are more than one apart. -/
theorem TP_apart {s : GState} (h : s ∈ TP) : 1 < |s.1.1.2 - s.1.1.1| := by
  have hq := one_add_sq_pos s.1.2
  have hz : ∀ i, 0 ≤ wz i (toB s.1).1 := fun i => by
    have h1 : 0 ≤ wf i s.1 := by rcases h i with h | h; exacts [h.le, h.1.ge]
    rw [wf_eq] at h1
    exact (mul_nonneg_iff_of_pos_left hq).1 h1
  have h0 : 0 ≤ (toB s.1).1.1 := hz 0
  have h1 : 0 ≤ 1 - 2 * (toB s.1).1.1 := hz 1
  have h2 : 0 ≤ (toB s.1).1.1 ^ 2 + (toB s.1).1.2 ^ 2 - 1 := hz 2
  have hy2 : 3 / 4 ≤ (toB s.1).1.2 ^ 2 := by nlinarith
  have e : (toB s.1).1.2 = (s.1.1.2 - s.1.1.1) * s.1.2 / (1 + s.1.2 ^ 2) := rfl
  rw [e, div_pow, le_div_iff₀ (by positivity)] at hy2
  have h3 : 4 * s.1.2 ^ 2 ≤ (1 + s.1.2 ^ 2) ^ 2 := by nlinarith [sq_nonneg (s.1.2 ^ 2 - 1)]
  have hp : 0 < s.1.2 ^ 2 := by have := p_ne s; positivity
  have h4 : 3 * s.1.2 ^ 2 ≤ (s.1.1.2 - s.1.1.1) ^ 2 * s.1.2 ^ 2 := by nlinarith
  have h5 : 3 ≤ (s.1.1.2 - s.1.1.1) ^ 2 := le_of_mul_le_mul_right h4 hp
  rw [← sq_abs] at h5
  nlinarith [abs_nonneg (s.1.1.2 - s.1.1.1)]

/-- **Every generic geodesic is carried by `GL(2, ℤ)` to the start of an era**: `−1 < a < 0`, `b > 1`. -/
theorem exists_eraDom (s : GState) : ∃ g : G2, (g • s).1.1 ∈ eraDom := by
  -- an endpoint on each side of `0`
  have step1 : ∃ g : G2, (g • s).1.1.1 < 0 ∧ 0 < (g • s).1.1.2 := by
    obtain ⟨g, hg⟩ := exists_TP s
    have h1 := TP_apart hg
    set u := g • s with hu
    rcases lt_abs.1 h1 with h | h
    · refine ⟨tr (-(⌊u.1.1.1⌋ + 1)) * g, ?_⟩
      rw [mk_smul, ← hu, smul_pair, mob_tr, mob_tr]
      push_cast
      constructor
      · have := Int.lt_floor_add_one u.1.1.1; linarith
      · have := Int.floor_le u.1.1.1; linarith
    · refine ⟨r0 * (tr (-(⌊u.1.1.2⌋ + 1)) * g), ?_⟩
      rw [mk_smul, mk_smul, ← hu, smul_pair, smul_pair, mob_tr, mob_tr, mob_r0, mob_r0]
      push_cast
      constructor
      · have := Int.floor_le u.1.1.2; linarith
      · have := Int.lt_floor_add_one u.1.1.2; linarith
  have step2 : ∃ g : G2, (g • s).1.1.1 < 0 ∧ 1 < (g • s).1.1.2 := by
    obtain ⟨g, h1, h2⟩ := step1
    rcases lt_or_gt_of_ne (g • s).2.1.2.1.ne_one with h | h
    · refine ⟨r2 * g, ?_⟩
      rw [mk_smul, smul_pair, mob_r2, mob_r2]
      exact ⟨inv_lt_zero.2 h1, (one_lt_inv₀ h2).2 h⟩
    · exact ⟨g, h1, h⟩
  obtain ⟨g, h1, h2⟩ := step2
  have hi := (g • s).2.1.1
  refine ⟨tr ⌊-(g • s).1.1.1⌋ * g, ?_⟩
  rw [mk_smul, smul_pair, mob_tr, mob_tr]
  set a := (g • s).1.1.1
  have h3 := Int.floor_le (-a)
  have h4 := Int.lt_floor_add_one (-a)
  have h5 : a + ((⌊-a⌋ : ℤ) : ℝ) ≠ 0 := (hi.add_intCast _).ne_zero
  have h6 : (0 : ℝ) ≤ ((⌊-a⌋ : ℤ) : ℝ) := by exact_mod_cast Int.floor_nonneg.2 (by linarith : (0 : ℝ) ≤ -a)
  refine ⟨⟨by simp only; linarith, lt_of_le_of_ne (by simp only; linarith) h5⟩, ?_⟩
  show 1 < (g • s).1.1.2 + ((⌊-a⌋ : ℤ) : ℝ)
  linarith

/-- The element that runs one era over `⌊b⌋ = k`: `x ↦ 1/(x − k)`. -/
def eg (k : ℤ) : G2 := ⟨!![0, 1; 1, -k], !![k, 1; 1, 0], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

theorem mob_eg (k : ℤ) (a : ℝ) : mob (eg k) a = (a - k)⁻¹ := by simp [mob, den, en, eg, sub_eq_add_neg]

/-! ## 6. Ergodicity -/

/-- **The zero–one law on the generic states**: a measurable set that the group and the free motion leave invariant is null
or conull. -/
theorem zero_one {A : Set GState} (hA : MeasurableSet A) (hG : ∀ (g : G2) s, g • s ∈ A ↔ s ∈ A)
    (hF : ∀ t s, gfl t s ∈ A ↔ s ∈ A) : ka A = 0 ∨ ka Aᶜ = 0 := by
  set sec : ℝ × ℝ → (ℝ × ℝ) × ℝ := fun z => (z, z.2 - z.1) with hsec
  have hsm : Measurable sec := by fun_prop
  set E : Set (ℝ × ℝ) := sec ⁻¹' (Subtype.val '' A) with hE
  have hEm : MeasurableSet E := hsm (measurableSet_goodSet.subtype_image hA)
  have hsg : ∀ z : ℝ × ℝ, GoodPair z → sec z ∈ goodSet := fun z hz => by
    refine ⟨hz, ?_⟩
    have := sub_ne_zero.2 hz.2.2.1.symm
    exact mul_self_pos.2 this
  have hAE : ∀ s : GState, s ∈ A ↔ s.1.1 ∈ E := by
    intro s
    have hsec' := hsg s.1.1 s.2.1
    have hd : s.1.1.2 - s.1.1.1 ≠ 0 := sub_ne_zero.2 s.2.1.2.2.1.symm
    have hp := p_ne s
    have hr : 0 < (s.1.1.2 - s.1.1.1) / s.1.2 := by
      have := s.2.2
      have e : (s.1.1.2 - s.1.1.1) / s.1.2 = s.1.2 * (s.1.1.2 - s.1.1.1) / s.1.2 ^ 2 := by field_simp
      rw [e]; positivity
    have h1 : gfl (-Real.log ((s.1.1.2 - s.1.1.1) / s.1.2)) s = ⟨sec s.1.1, hsec'⟩ := by
      apply Subtype.ext
      show (s.1.1, Real.exp (-(-Real.log ((s.1.1.2 - s.1.1.1) / s.1.2))) * s.1.2) = (s.1.1, s.1.1.2 - s.1.1.1)
      rw [neg_neg, Real.exp_log hr, div_mul_cancel₀ _ hp]
    rw [← hF (-Real.log ((s.1.1.2 - s.1.1.1) / s.1.2)) s, h1]
    constructor
    · intro h; exact ⟨_, h, rfl⟩
    · rintro ⟨u, hu, he⟩
      have : u = ⟨sec s.1.1, hsec'⟩ := Subtype.ext he
      rwa [← this]
  have hinv : eraTwo ⁻¹' E =ᵐ[pm.restrict eraDom] E := by
    filter_upwards [ae_restrict_of_ae (pm_ac.ae_le ae_good)] with z hz
    apply propext
    show eraTwo z ∈ E ↔ z ∈ E
    have h1 := hAE ⟨sec z, hsg z hz⟩
    have h2 := hAE (eg ⌊z.2⌋ • ⟨sec z, hsg z hz⟩)
    have h3 : (eg ⌊z.2⌋ • (⟨sec z, hsg z hz⟩ : GState)).1.1 = eraTwo z := by
      rw [smul_pair, mob_eg, mob_eg]; rfl
    rw [h3] at h2
    rw [← h2, hG, h1]
  -- a null set of pairs in `eraDom` gives a null set of states
  have key : ∀ S : Set GState, (∀ (g : G2) s, g • s ∈ S ↔ s ∈ S) → ∀ N : Set (ℝ × ℝ),
      (∀ s : GState, s ∈ S → s.1.1 ∈ eraDom → s.1.1 ∈ N) → (∀ᵐ z ∂(pm.restrict eraDom), z ∉ N) → ka S = 0 := by
    intro S hS N hN h0
    have h1 : ∀ᵐ z ∂pm, z ∈ eraDom → z ∉ N := (ae_restrict_iff' measurableSet_eraDom).1 h0
    have h2 : ∀ᵐ s ∂kc, s.1 ∈ eraDom → s.1 ∉ N := Measure.quasiMeasurePreserving_fst.ae h1
    have h3 : ka {s : GState | s.1.1 ∈ eraDom ∧ s.1.1 ∈ N} = 0 := by
      rw [ka_apply]
      refine measure_mono_null ?_ (ae_iff.1 h2)
      rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
      exact fun h => h hs1 hs2
    have h4 : S ⊆ ⋃ g : G2, (fun s : GState => g • s) ⁻¹' {s : GState | s.1.1 ∈ eraDom ∧ s.1.1 ∈ N} := by
      intro s hs
      obtain ⟨g, hg⟩ := exists_eraDom s
      exact mem_iUnion.2 ⟨g, hg, hN _ ((hS g s).2 hs) hg⟩
    refine measure_mono_null h4 (measure_iUnion_null fun g => ?_)
    exact (smul_mp g).quasiMeasurePreserving.preimage_null h3
  rcases eraTwo_ergodic.quasiErgodic.ae_mem_or_ae_notMem₀ hEm.nullMeasurableSet hinv with h | h
  · right
    refine key Aᶜ (fun g s => not_congr (hG g s)) Eᶜ (fun s hs _ hE' => hs ((hAE s).2 hE')) ?_
    filter_upwards [h] with z hz hz'
    exact hz' hz
  · left
    exact key A hG E (fun s hs _ => (hAE s).1 hs) h

/-- A flow is ergodic for `μ`: it preserves `μ`, and a measurable set that every `φ t` leaves invariant is null or
conull. -/
structure IsErgodicFlow {X : Type*} [MeasurableSpace X] (φ : ℝ → X → X) (μ : Measure X) : Prop where
  measurePreserving : ∀ t, MeasurePreserving (φ t) μ μ
  zero_one : ∀ A, MeasurableSet A → (∀ t, φ t ⁻¹' A = A) → μ A = 0 ∨ μ Aᶜ = 0

/-- **The billiard flow on `RH.BilliardBound.table` is ergodic for Liouville measure.** -/
theorem billiardFlow_ergodic : IsErgodicFlow billiardFlow liouville := by
  refine ⟨billiardFlow_mp, fun A hA hinv => ?_⟩
  set B : Set GState := (fun s : GState => toB s.1) ⁻¹' A with hB
  have hBm : MeasurableSet B := toB_table_mp.measurable hA
  have hBinv : ∀ t, ∀ s ∈ TP, (bfl t s ∈ B ↔ s ∈ B) := by
    intro t s hs
    have h1 := Set.ext_iff.1 (hinv t) (toB s.1)
    rw [mem_preimage, billiardFlow_toB t hs] at h1
    exact h1
  have h01 := zero_one (A := unfold' B) (measurable_fold hBm)
    (fun g s => by show fold (g • s) ∈ B ↔ fold s ∈ B; rw [fold_smul])
    (fun t s => by
      show fold (gfl t s) ∈ B ↔ fold s ∈ B
      rw [← fold_gfl_fold]
      exact hBinv t (fold s) (fold_mem s))
  have tr : ∀ C : Set BState, MeasurableSet C → ka (unfold' ((fun s : GState => toB s.1) ⁻¹' C)) = 0 →
      liouville C = 0 := by
    intro C hC h0
    rw [← toB_table_mp.measure_preimage hC.nullMeasurableSet, Measure.restrict_apply (toB_table_mp.measurable hC)]
    refine measure_mono_null ?_ h0
    rintro s ⟨h1, h2⟩
    show toB (fold s).1 ∈ C
    rw [fold_of_TP h2]
    exact h1
  rcases h01 with h | h
  · exact Or.inl (tr A hA h)
  · exact Or.inr (tr Aᶜ hA.compl h)

end RH.GravityLaw.GaussErgodic
