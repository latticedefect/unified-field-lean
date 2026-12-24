import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.PreTrace
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Unfolding a sum over conjugacy classes of the reflection group

`InvSet`: a set `S` of elements of the reflection group `W` closed under conjugation. `W` acts on `ℍ × S` by
`g (z, γ) = (g z, g γ g⁻¹)`.

* `unfold_classes`: for `f(g z, g γ g⁻¹) = f(z, γ)`, representatives `γ_i` of the classes of `S` and measurable fundamental domains
  `D_i` of their centralisers, `∑_{γ ∈ S} ∫_tile f(z, γ) dz = ∑_i ∫_{D_i} f(z, γ_i) dz`.

On the proof path: it turns the integral of the folded kernel along the diagonal into one integral for each class: the area, the two
rotations, the parabolic elements, the two walls and the closed orbits.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped Topology Real ENNReal
open UpperHalfPlane MeasureTheory Set Filter RH.BilliardBound

/-- A set of elements of `W` closed under conjugation. -/
structure InvSet where
  car : Set W
  inv : ∀ (g γ : W), γ ∈ car → g * γ * g⁻¹ ∈ car

/-- The elements of the set, with the action by conjugation. -/
@[ext] structure Cls (S : InvSet) where
  val : W
  mem : val ∈ S.car

variable {S : InvSet}

instance : MeasurableSpace (Cls S) := ⊤
instance : MeasurableSingletonClass (Cls S) := ⟨fun _ => trivial⟩
instance : Countable (Cls S) := Function.Injective.countable (f := Cls.val) fun _ _ h => Cls.ext h

instance : MulAction W (Cls S) where
  smul g σ := ⟨g * σ.val * g⁻¹, S.inv g _ σ.mem⟩
  one_smul σ := by ext1; show 1 * σ.val * 1⁻¹ = σ.val; group
  mul_smul g h σ := by ext1; show g * h * σ.val * (g * h)⁻¹ = g * (h * σ.val * h⁻¹) * g⁻¹; group

theorem cls_smul_val (g : W) (σ : Cls S) : (g • σ).val = g * σ.val * g⁻¹ := rfl

/-- The slice at `σ`. -/
def sl (σ : Cls S) (z : ℍ) : ℍ × Cls S := (z, σ)

theorem emb_sl (σ : Cls S) : MeasurableEmbedding (sl σ) where
  injective := fun _ _ h => congrArg Prod.fst h
  measurable := measurable_id.prodMk measurable_const
  measurableSet_image' := fun {s} hs => by
    have e : sl σ '' s = s ×ˢ {σ} := by ext p; simp [sl, Prod.ext_iff, eq_comm]
    rw [e]; exact hs.prod (measurableSet_singleton σ)

/-- The area on every slice. -/
def mC (S : InvSet) : Measure (ℍ × Cls S) := Measure.sum fun σ : Cls S => (volume : Measure ℍ).map (sl σ)

theorem mC_apply {A : Set (ℍ × Cls S)} (hA : MeasurableSet A) : mC S A = ∑' σ : Cls S, volume (sl σ ⁻¹' A) := by
  rw [mC, Measure.sum_apply _ hA]
  exact tsum_congr fun σ => Measure.map_apply (emb_sl σ).measurable hA

theorem ae_mC {p : ℍ × Cls S → Prop} (h : ∀ σ, ∀ᵐ z : ℍ, p (z, σ)) : ∀ᵐ x ∂(mC S), p x := by
  rw [mC, Measure.ae_sum_iff]
  exact fun σ => (emb_sl σ).ae_map_iff.2 (h σ)

instance : MeasurableConstSMul W (ℍ × Cls S) := ⟨fun g =>
  ((measurable_const_smul g).comp measurable_fst).prodMk ((measurable_of_countable fun σ : Cls S => g • σ).comp measurable_snd)⟩

instance : SMulInvariantMeasure W (ℍ × Cls S) (mC S) := ⟨fun g A hA => by
  rw [mC_apply hA, mC_apply (measurable_const_smul g hA), ← (MulAction.toPerm g : Equiv.Perm (Cls S)).tsum_eq fun σ => volume (sl σ ⁻¹' A)]
  refine tsum_congr fun σ => ?_
  exact measure_preimage_smul (μ := (volume : Measure ℍ)) g (sl (g • σ) ⁻¹' A)⟩

theorem fd_left : IsFundamentalDomain W (tile ×ˢ (univ : Set (Cls S))) (mC S) := by
  refine IsFundamentalDomain.mk'' (measurableSet_tile.prod MeasurableSet.univ).nullMeasurableSet ?_ (fun g hg => ?_)
    fun g => (measurePreserving_smul g (mC S)).quasiMeasurePreserving
  · refine ae_mC fun σ => ?_
    filter_upwards [isFundamentalDomain_tile.ae_covers] with z hz
    obtain ⟨g, h⟩ := hz
    exact ⟨g, h, trivial⟩
  · refine Disjoint.aedisjoint (disjoint_left.2 ?_)
    rintro _ ⟨p, hp, rfl⟩ h
    exact hg (eq_one_of_mem_tile hp.1 h.1)

/-- The union of the domains over the representatives. -/
def FR {ι : Type} (rep : ι → Cls S) (D : ι → Set ℍ) : Set (ℍ × Cls S) := ⋃ i, D i ×ˢ {rep i}

theorem slice_FR {ι : Type} {rep : ι → Cls S} (D : ι → Set ℍ) (hinj : Function.Injective rep) (i : ι) :
    sl (rep i) ⁻¹' FR rep D = D i := by
  ext z
  simp only [FR, sl, mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff]
  exact ⟨fun ⟨j, h1, h2⟩ => by rw [hinj h2]; exact h1, fun h => ⟨i, h, rfl⟩⟩

/-- The data of a family of classes: representatives, one for each class, with domains of their centralisers. -/
structure ClassData {ι : Type} (rep : ι → Cls S) (D : ι → Set ℍ) : Prop where
  meas : ∀ i, MeasurableSet (D i)
  cov : ∀ σ : Cls S, ∃ i, ∃ g : W, g • rep i = σ
  uniq : ∀ i j (g : W), g • rep i = rep j → i = j
  dcov : ∀ i, ∀ᵐ z : ℍ, ∃ g : W, g • rep i = rep i ∧ g • z ∈ D i
  disj : ∀ i (g : W), g • rep i = rep i → g ≠ 1 → ∀ z ∈ D i, g • z ∉ D i

theorem fd_right {ι : Type} [Countable ι] {rep : ι → Cls S} {D : ι → Set ℍ} (h : ClassData rep D) :
    IsFundamentalDomain W (FR rep D) (mC S) := by
  refine IsFundamentalDomain.mk'' (MeasurableSet.iUnion fun i => (h.meas i).prod (measurableSet_singleton _)).nullMeasurableSet ?_
    (fun g hg => ?_) fun g => (measurePreserving_smul g (mC S)).quasiMeasurePreserving
  · refine ae_mC fun σ => ?_
    obtain ⟨i, g, rfl⟩ := h.cov σ
    have h1 := (measurePreserving_smul g⁻¹ (volume : Measure ℍ)).quasiMeasurePreserving.ae (h.dcov i)
    filter_upwards [h1] with z hz
    obtain ⟨c, hc, hz⟩ := hz
    refine ⟨c * g⁻¹, mem_iUnion.2 ⟨i, ?_, ?_⟩⟩
    · show (c * g⁻¹) • z ∈ D i
      rw [mul_smul]; exact hz
    · show (c * g⁻¹) • g • rep i = rep i
      rw [mul_smul, inv_smul_smul, hc]
  · refine Disjoint.aedisjoint (disjoint_left.2 ?_)
    rintro _ ⟨⟨z, σ⟩, hp, rfl⟩ h2
    obtain ⟨i, hz, hσ⟩ := mem_iUnion.1 hp
    obtain ⟨j, hz', hσ'⟩ := mem_iUnion.1 h2
    obtain rfl : σ = rep i := hσ
    have h3 : g • rep i = rep j := hσ'
    obtain rfl := h.uniq i j g h3
    exact h.disj i g h3 hg z hz hz'

/-- **Unfolding over the classes.** -/
theorem unfold_classes {ι : Type} [Countable ι] {rep : ι → Cls S} {D : ι → Set ℍ} (h : ClassData rep D) {f : ℍ → W → ℂ}
    (hf : ∀ (g : W) z γ, f (g • z) (g * γ * g⁻¹) = f z γ) (hi : ∀ i, IntegrableOn (fun z => f z (rep i).val) (D i))
    (hs : Summable fun i => ∫ z in D i, ‖f z (rep i).val‖) :
    (∀ σ : Cls S, IntegrableOn (fun z => f z σ.val) tile) ∧ (Summable fun σ : Cls S => ∫ z in tile, ‖f z σ.val‖) ∧
      ∑' σ : Cls S, ∫ z in tile, f z σ.val = ∑' i, ∫ z in D i, f z (rep i).val := by
  set F : ℍ × Cls S → ℂ := fun p => f p.1 p.2.val with hF
  have hFi : ∀ (g : W) p, F (g • p) = F p := fun g p => hf g p.1 p.2.val
  have hinj : Function.Injective rep := fun i j hij => h.uniq i j 1 (by rw [one_smul, hij])
  have hmR : MeasurableSet (FR rep D) := MeasurableSet.iUnion fun i => (h.meas i).prod (measurableSet_singleton _)
  have hmL : MeasurableSet (tile ×ˢ (univ : Set (Cls S))) := measurableSet_tile.prod MeasurableSet.univ
  -- the restricted measures
  have hr : ∀ A : Set (ℍ × Cls S), MeasurableSet A →
      (mC S).restrict A = Measure.sum fun σ : Cls S => ((volume : Measure ℍ).restrict (sl σ ⁻¹' A)).map (sl σ) := fun A hA => by
    rw [mC, Measure.restrict_sum _ hA]
    congr 1; funext σ
    exact (emb_sl σ).restrict_map _ _
  have hsL : ∀ σ : Cls S, sl σ ⁻¹' (tile ×ˢ (univ : Set (Cls S))) = tile := fun σ => by ext z; simp [sl]
  have hout : ∀ σ : Cls S, σ ∉ range rep → sl σ ⁻¹' FR rep D = ∅ := fun σ hσ => by
    ext z
    simp only [FR, sl, mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff, mem_empty_iff_false, iff_false]
    rintro ⟨i, -, rfl⟩
    exact hσ ⟨i, rfl⟩
  -- integrability on the right domain
  have hR : IntegrableOn F (FR rep D) (mC S) := by
    rw [IntegrableOn, hr _ hmR, integrable_sum_measure_iff]
    constructor
    · intro σ
      rw [(emb_sl σ).integrable_map_iff]
      by_cases hσ : σ ∈ range rep
      · obtain ⟨i, rfl⟩ := hσ
        rw [slice_FR D hinj]; exact hi i
      · rw [hout σ hσ, Measure.restrict_empty]; exact integrable_zero_measure
    · refine (hinj.summable_iff fun σ hσ => ?_).1 (hs.congr fun i => ?_)
      · rw [(emb_sl σ).integral_map, hout σ hσ, Measure.restrict_empty, integral_zero_measure]
      · show _ = ∫ x, ‖F x‖ ∂_
        rw [(emb_sl (rep i)).integral_map, slice_FR D hinj]; rfl
  have hL : IntegrableOn F (tile ×ˢ (univ : Set (Cls S))) (mC S) := (fd_left.integrableOn_iff (fd_right h) hFi).2 hR
  have hL' := hL
  rw [IntegrableOn, hr _ hmL, integrable_sum_measure_iff] at hL'
  have hint : ∀ σ : Cls S, ∀ g : ℍ × Cls S → ℂ, ∫ x, g x ∂(((volume : Measure ℍ).restrict (sl σ ⁻¹' (tile ×ˢ (univ : Set (Cls S))))).map (sl σ)) =
      ∫ z in tile, g (z, σ) := fun σ g => by rw [(emb_sl σ).integral_map, hsL]; rfl
  have heq := fd_left.setIntegral_eq (fd_right h) hFi
  have e1 : ∫ x in tile ×ˢ (univ : Set (Cls S)), F x ∂(mC S) = ∑' σ : Cls S, ∫ z in tile, f z σ.val := by
    have h1 := hL
    rw [IntegrableOn, hr _ hmL] at h1
    rw [hr _ hmL, integral_sum_measure h1]
    exact tsum_congr fun σ => hint σ F
  have e2 : ∫ x in FR rep D, F x ∂(mC S) = ∑' i, ∫ z in D i, f z (rep i).val := by
    have h1 := hR
    rw [IntegrableOn, hr _ hmR] at h1
    rw [hr _ hmR, integral_sum_measure h1, ← hinj.tsum_eq]
    · refine tsum_congr fun i => ?_
      rw [(emb_sl (rep i)).integral_map, slice_FR D hinj]; rfl
    · intro σ hσ
      by_contra hcon
      refine hσ ?_
      show ∫ x, F x ∂((volume.restrict (sl σ ⁻¹' FR rep D)).map (sl σ)) = 0
      rw [(emb_sl σ).integral_map, hout σ hcon, Measure.restrict_empty, integral_zero_measure]
  refine ⟨fun σ => ?_, ?_, by rw [← e1, heq, e2]⟩
  · have h1 := hL'.1 σ
    rw [(emb_sl σ).integrable_map_iff, hsL] at h1
    exact h1
  · refine hL'.2.congr fun σ => ?_
    rw [(emb_sl σ).integral_map, hsL]; rfl

/-! ## The region below a height -/

/-- The points no image of which is above the height `Y`. -/
def VY (Y : ℝ) : Set ℍ := {z | ∀ g : W, (g • z).im ≤ Y}

theorem measurableSet_VY (Y : ℝ) : MeasurableSet (VY Y) := by
  have e : VY Y = ⋂ g : W, {z : ℍ | (g • z).im ≤ Y} := by ext z; simp [VY]
  rw [e]
  exact MeasurableSet.iInter fun g => measurableSet_le (continuous_im.measurable.comp (measurable_const_smul g)) measurable_const

theorem VY_inv (Y : ℝ) (g : W) (z : ℍ) : g • z ∈ VY Y ↔ z ∈ VY Y := by
  constructor
  · intro h a
    have := h (a * g⁻¹)
    rwa [smul_smul, inv_mul_cancel_right] at this
  · intro h a
    rw [smul_smul]; exact h _

theorem tile_VY {Y : ℝ} (hY : 2 ≤ Y) {z : ℍ} (hz : z ∈ tile) : z ∈ VY Y ↔ z.im ≤ Y := by
  constructor
  · intro h; have := h 1; rwa [one_smul] at this
  · intro h g
    rcases im_W g z with h1 | h1
    · rw [h1]; exact h
    · have h2 := tile_half hz
      have h3 := (g • z).im_pos
      nlinarith

end RH.GravityLaw.ClassicalLimit
