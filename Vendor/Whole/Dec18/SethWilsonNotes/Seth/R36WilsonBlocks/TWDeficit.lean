import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.TWCylinder
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.TWCold
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.FPMain

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

section
variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

def energy (S : Finset (Link L)) (x u : Ω) : ℝ :=
  wilsonAction 2 L 1 (splice S x u)

theorem energy_cont (S : Finset (Link L)) (x : Ω) : Continuous (energy S x) :=
  (wilsonAction_continuous 2 L 1).comp
    (((exchange_cont S).comp (continuous_const.prodMk continuous_id)).fst)

theorem mass_at (β : ℝ) (S : Finset (Link L)) (x u : Ω) :
    mass β (splice S x u) = Real.exp (-β * energy S x u) := by
  change Real.exp (-wilsonAction 2 L β (splice S x u)) = _
  unfold energy wilsonAction
  rw [one_mul, neg_mul]

/-- A Haar symmetry of the free variables forces exact centering even when
the fixed exterior is not itself sampled from a symmetric distribution. -/
theorem symmetry_zero (S : Finset (Link L)) (x : Ω) (U : C(Ω, ℝ))
    (e : Ω ≃ᵐ Ω) (hp : MeasurePreserving e H H)
    (ha : ∀ u, energy S x (e u) = energy S x u)
    (hu : ∀ u, U (splice S x (e u)) = -U (splice S x u)) (β : ℝ) :
    refresh S (U * mass β) x = 0 := by
  let f := fun u => U (splice S x u) * mass β (splice S x u)
  have he : (fun u => f (e u)) = fun u => -f u := by
    funext u
    unfold f
    rw [mass_at, mass_at, ha, hu, neg_mul]
  have h := hp.integral_comp' (f := e) f
  rw [he, integral_neg] at h
  change (∫ u, f u ∂H) = 0
  linarith only [h]

/-- The signed deficit only needs to be positive at the minima. The
threshold for inverse temperature may depend on the entire pinned box. -/
theorem cold_deficit (S : Finset (Link L)) (x : Ω) (U V : C(Ω, ℝ)) {c : ℝ}
    (hm : ∀ u, (∀ v, energy S x u ≤ energy S x v) →
      c * (U (splice S x u)^2 + V (splice S x u)^2) <
      2 * (U (splice S x u) * V (splice S x u))) :
    ∀ᶠ β : ℝ in atTop, 0 < deficit β S c U V x := by
  let : (latticeHaar 2 L).IsOpenPosMeasure := by unfold latticeHaar; infer_instance
  let D := fun u => 2 * (U (splice S x u) * V (splice S x u)) -
    c * (U (splice S x u)^2 + V (splice S x u)^2)
  have hs : Continuous (splice S x) :=
    ((exchange_cont S).comp (continuous_const.prodMk continuous_id)).fst
  have hu := U.continuous.comp hs
  have hv := V.continuous.comp hs
  have hd : Continuous D :=
    (continuous_const.mul (hu.mul hv)).sub
      (continuous_const.mul ((hu.pow 2).add (hv.pow 2)))
  filter_upwards [cold_sign H (energy_cont S x) hd (fun u h => sub_pos.mpr (hm u h))]
    with β hβ
  let J (F G : C(Ω, ℝ)) (u : Ω) := (F * G * mass β : C(Ω, ℝ)) (splice S x u)
  have hi (F G : C(Ω, ℝ)) : Integrable (J F G) H :=
    ((F * G * mass β : C(Ω, ℝ)).continuous.comp hs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hid (u : Ω) : D u * Real.exp (-β * energy S x u) =
      2 * J U V u - c * (J U U u + J V V u) := by
    simp only [J, D, ContinuousMap.mul_apply, mass_at]
    ring
  simp_rw [hid] at hβ
  have hj : Integrable (fun u => J U U u + J V V u) H := (hi U U).add (hi V V)
  rw [integral_sub ((hi U V).const_mul 2) (hj.const_mul c),
    integral_const_mul, integral_const_mul, integral_add (hi U U) (hi V V)] at hβ
  exact hβ
end

section
variable {n h : ℕ} [NeZero (n*h)]
local notation "Ω" => LatticeConfig 2 (n*h)
local notation "A" => mask (h := h) 0
local notation "H" => latticeHaar 2 (n*h)

/-- A nonzero common minimizer reading and an exact odd symmetry obstruct
any fixed coefficient below one, regardless of the relative phase weights. -/
theorem cold_obstruction (hh : 2 ≤ h) (i j : Fin n) (hij : i ≠ j) (hn : ¬ Apart i j)
    (x : Ω) (U V : C(Ω, ℝ))
    (hu : Supports (rim (A i) (A j) ∩ (A i ∪ A j)) U)
    (hv : Supports (rim (A j) (A i) ∩ (A i ∪ A j)) V)
    (e : Ω ≃ᵐ Ω) (hp : MeasurePreserving e H H)
    (ha : ∀ u, energy (A i ∪ A j) x (e u) = energy (A i ∪ A j) x u)
    (hu' : ∀ u, U (splice (A i ∪ A j) x (e u)) = -U (splice (A i ∪ A j) x u))
    (hv' : ∀ u, V (splice (A i ∪ A j) x (e u)) = -V (splice (A i ∪ A j) x u))
    (hm : ∀ u, (∀ v, energy (A i ∪ A j) x u ≤ energy (A i ∪ A j) x v) →
      U (splice (A i ∪ A j) x u) = V (splice (A i ∪ A j) x u) ∧
      U (splice (A i ∪ A j) x u) ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    ∀ᶠ β : ℝ in atTop, ¬ PinnedTest 0 β n h c := by
  have hb : ∀ᶠ β : ℝ in atTop, 0 < deficit β (A i ∪ A j) c U V x := by
    apply cold_deficit
    intro u h
    obtain ⟨he, hne⟩ := hm u h
    rw [← he, ← sq, ← two_mul]
    exact mul_lt_of_lt_one_left (by positivity) hc'
  filter_upwards [hb] with β hβ
  intro ht
  exact pin_obstruction 0 β _ _ hc x U V hu hv
    (symmetry_zero _ x U e hp ha hu' β) (symmetry_zero _ x V e hp ha hv' β) hβ
    ((pinned_iff 0 β hh hc).mp ht i j hij hn)

end

private theorem rim_of_time_face {L : ℕ} [NeZero L] (A B : Finset (Link L))
    (w : LatticeSite L) (d : Fin 4) (hd : d ≠ 0) (e f : Link L)
    (he : e ∈ B) (hn : e ∉ A) (hf : f ∈ A)
    (ep : e ∈ plaqLinks w 0 d) (fp : f ∈ plaqLinks w 0 d) : e ∈ rim A B := by
  have hp : (w, (0 : Fin 4), d) ∈ faces L := by
    unfold faces
    exact Finset.mem_filter.mpr ⟨by simp, show (0 : Fin 4) < d by omega⟩
  have hnear : (w, (0 : Fin 4), d) ∈ nearFaces A := by
    unfold nearFaces
    exact Finset.mem_filter.mpr ⟨hp, fun h => Finset.mem_compl.mp (h fp) hf⟩
  unfold rim
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨he, hn⟩, Finset.mem_biUnion.mpr ⟨(w, 0, d), hnear, ep⟩⟩))

/-- For the first two masks the left facing slice is one step before the
start of the second mask, and the right one is one step past the first. -/
theorem faces_of_masks {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h)
    (i j : Fin n) (hi : i.val = 0) (hj : j.val = 1) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    (i ≠ j ∧ ¬ Apart i j) ∧
    (∀ v : LatticeSite (n*h), v 0 = ((2*h-1:ℕ) : ZMod (n*h)) →
      ∀ d : Fin 4, d ≠ 0 → (v,d) ∈ rim A B ∩ (A ∪ B)) ∧
    (∀ v : LatticeSite (n*h), v 0 = ((h-1:ℕ) : ZMod (n*h)) →
      ∀ d : Fin 4, d ≠ 0 → (v,d) ∈ rim B A ∩ (A ∪ B)) := by
  have hsize := Nat.mul_le_mul_right h hn
  have outside (k : Fin n) (r : ℕ) (hr : r < n*h) (hk : k.val*h + 2*h ≤ n*h)
      (hout : r < k.val*h ∨ k.val*h + (2*h-1) ≤ r) :
      ¬ Hits h k (r : ZMod (n*h)) := by
    rintro ⟨s, hs, he⟩
    have hsr : k.val*h + s < n*h := by omega
    have hm := congrArg (fun t : ZMod (n*h) => t.val) he
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hsr, Nat.mod_eq_of_lt hr] at hm
    omega
  refine ⟨⟨by omega, by unfold Apart; omega⟩, ?_, ?_⟩
  · intro v hv d hd
    have hb : (v,d) ∈ mask (h:=h) 0 j := by
      refine (mem_mask 0 j (v,d)).mpr ⟨h-1, by omega, ?_⟩
      change ((j.val*h + (h-1) : ℕ) : ZMod (n*h)) = v 0
      rw [hj, one_mul, show h + (h-1) = 2*h-1 by omega, hv]
    have ha : (v,d) ∉ mask (h:=h) 0 i := by
      intro hmem
      have hit : Hits h i (v 0) := (mem_mask 0 i (v,d)).mp hmem
      rw [hv] at hit
      exact outside i (2*h-1) (by omega) (by rw [hi, zero_mul]; omega)
        (by rw [hi, zero_mul]; omega) hit
    let w := v - Pi.single (0 : Fin 4) (1 : ZMod (n*h))
    have hw : latticeShift w 0 = v := sub_add_cancel _ _
    have hf : (w,0) ∈ mask (h:=h) 0 i := by
      refine (mem_mask 0 i (w,0)).mpr ⟨2*h-2, by omega, ?_⟩
      change ((i.val*h + (2*h-2) : ℕ) : ZMod (n*h)) = w 0
      simp only [hi, zero_mul, zero_add, w, Pi.sub_apply, Pi.single_eq_same, hv]
      rw [eq_sub_iff_add_eq, ← Nat.cast_succ, show (2*h-2).succ = 2*h-1 by omega]
    exact Finset.mem_inter.mpr ⟨rim_of_time_face _ _ w d hd (v,d) (w,0) hb ha hf
      (by simp [plaqLinks, hw]) (base_mem_plaqLinks _ _ _), Finset.mem_union.mpr (Or.inr hb)⟩
  · intro v hv d hd
    have ha : (v,d) ∈ mask (h:=h) 0 i := by
      refine (mem_mask 0 i (v,d)).mpr ⟨h-1, by omega, ?_⟩
      change ((i.val*h + (h-1) : ℕ) : ZMod (n*h)) = v 0
      rw [hi, zero_mul, zero_add, hv]
    have hb : (v,d) ∉ mask (h:=h) 0 j := by
      intro hmem
      have hit : Hits h j (v 0) := (mem_mask 0 j (v,d)).mp hmem
      rw [hv] at hit
      exact outside j (h-1) (by omega) (by rw [hj, one_mul]; omega)
        (by rw [hj, one_mul]; omega) hit
    have hf : (latticeShift v 0,d) ∈ mask (h:=h) 0 j := by
      refine (mem_mask 0 j (latticeShift v 0,d)).mpr ⟨0, by omega, ?_⟩
      change ((j.val*h + 0 : ℕ) : ZMod (n*h)) = latticeShift v 0 0
      simp only [hj, one_mul, add_zero, latticeShift, Pi.add_apply, Pi.single_eq_same, hv]
      rw [← Nat.cast_succ, show (h-1).succ = h by omega]
    exact Finset.mem_inter.mpr ⟨rim_of_time_face _ _ v d hd (v,d) (latticeShift v 0,d)
      ha hb hf (by simp [plaqLinks]) (by simp [plaqLinks]), Finset.mem_union.mpr (Or.inl ha)⟩

section

variable {L : ℕ}
local notation "Ω" => LatticeConfig 2 L

theorem reading_support [NeZero L] (S : Finset (Link L)) (z : LatticeSite L)
    (t : ℕ) (hs : ∀ v : LatticeSite L, v 0 = z 0 + (t : ZMod L) →
      ∀ d : Fin 4, d ≠ 0 → (v,d) ∈ S) : Supports S (reading z t) := by
  intro U V he
  have hx (i) : horizontal U z t i = horizontal V z t i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hu : U (pt z t i) 1 = V (pt z t i) 1 :=
        he _ (hs _ (by simp) _ (by decide))
      rw [horizontal, horizontal, ih, hu]
  have hy (i) : tran U (pt z t 0) i = tran V (pt z t 0) i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hu : U (tp (pt z t 0) i) 2 = V (tp (pt z t 0) i) 2 :=
        he _ (hs _ (by simp [pt]) _ (by decide))
      rw [tran, tran, ih, hu]
  exact congrArg₂ mixed (hx L) (hy L)

end


/-- The nontrivial central element of SU(2). -/
def negI : SUN 2 :=
  ⟨-1, by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, Matrix.det_neg]
    simp⟩

theorem negI_mul_self : negI * negI = 1 := by
  apply Subtype.ext
  change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * (-1) = 1
  simp

theorem negI_comm (u : SUN 2) : negI * u = u * negI := by
  apply Subtype.ext
  change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * u.val = u.val * (-1)
  simp

/-- Change the sign of every direction-2 link crossing one periodic seam. -/
def flip {L : ℕ} (b : ZMod L) (U : LatticeConfig 2 L) : LatticeConfig 2 L :=
  fun v d => if d = 2 ∧ v 2 = b then negI * U v d else U v d

theorem flip_twice {L : ℕ} (b : ZMod L) (U : LatticeConfig 2 L) :
    flip b (flip b U) = U := by
  funext v d
  by_cases h : d = 2 ∧ v 2 = b
  · simp only [flip, if_pos h, ← mul_assoc, negI_mul_self, one_mul]
  · simp only [flip, if_neg h]

private theorem flip_preserving {L : ℕ} [NeZero L] (b : ZMod L) :
    MeasurePreserving (flip b) (latticeHaar 2 L) (latticeHaar 2 L) := by
  have hlink (v : LatticeSite L) (d : Fin 4) : MeasurePreserving
      (fun u : SUN 2 => if d = 2 ∧ v 2 = b then negI * u else u) (sunHaar 2) (sunHaar 2) := by
    by_cases h : d = 2 ∧ v 2 = b
    · simp only [if_pos h]
      exact measurePreserving_mul_left (sunHaar 2) negI
    · simp only [if_neg h]
      exact MeasurePreserving.id _
  have hsite (v : LatticeSite L) : MeasurePreserving
      (fun u : Fin 4 → SUN 2 => fun d => if d = 2 ∧ v 2 = b then negI * u d else u d)
      (Measure.pi fun _ : Fin 4 => sunHaar 2) (Measure.pi fun _ : Fin 4 => sunHaar 2) :=
    measurePreserving_pi (fun _ => sunHaar 2) (fun _ => sunHaar 2) (hlink v)
  exact measurePreserving_pi _ _ hsite

def flipEquiv {L : ℕ} [NeZero L] (b : ZMod L) : LatticeConfig 2 L ≃ᵐ LatticeConfig 2 L where
  toFun := flip b
  invFun := flip b
  left_inv := flip_twice b
  right_inv := flip_twice b
  measurable_toFun := (flip_preserving b).measurable
  measurable_invFun := (flip_preserving b).measurable

theorem flip_measure {L : ℕ} [NeZero L] (b : ZMod L) :
    MeasurePreserving (flipEquiv b) (latticeHaar 2 L) (latticeHaar 2 L) :=
  flip_preserving b

private def seamFactor {L : ℕ} (b : ZMod L) (v : LatticeSite L) (d : Fin 4) : SUN 2 :=
  if d = 2 ∧ v 2 = b then negI else 1

private theorem flip_factor {L : ℕ} (b : ZMod L) (U : LatticeConfig 2 L)
    (v : LatticeSite L) (d : Fin 4) : flip b U v d = seamFactor b v d * U v d := by
  unfold flip seamFactor
  split
  · rfl
  · exact (one_mul _).symm

private theorem seam_opposite {L : ℕ} (b : ZMod L) (v : LatticeSite L)
    {i j : Fin 4} (h : i ≠ j) : seamFactor b (latticeShift v i) j = seamFactor b v j := by
  by_cases hj : j = 2
  · subst j
    have hv : latticeShift v i 2 = v 2 := by
      simp only [latticeShift, Pi.add_apply, Pi.single_eq_of_ne h.symm, add_zero]
    simp only [seamFactor, hv]
  · simp [seamFactor, hj]

private theorem center_cancel (A B C D s t : SUN 2)
    (hs : ∀ u, s * u = u * s) (ht : ∀ u, t * u = u * t) :
    s * A * (t * B) * (s * C)⁻¹ * (t * D)⁻¹ = A * B * C⁻¹ * D⁻¹ := by
  have hm : s * A * (t * B) * (s * C)⁻¹ = A * (t * B) * C⁻¹ := by
    rw [mul_assoc s A (t * B), hs (A * (t * B)), hs C]
    group
  rw [hm, mul_assoc A (t * B) C⁻¹, mul_assoc t B C⁻¹, ht (B * C⁻¹), ht D]
  group

theorem flip_plaquette {L : ℕ} (b : ZMod L) (U : LatticeConfig 2 L)
    (v : LatticeSite L) {i j : Fin 4} (h : i ≠ j) :
    plaquetteHolonomy (flip b U) v i j = plaquetteHolonomy U v i j := by
  have hc (d : Fin 4) (u : SUN 2) : seamFactor b v d * u = u * seamFactor b v d := by
    unfold seamFactor
    split
    · exact negI_comm u
    · simp
  simp only [plaquetteHolonomy, flip_factor, seam_opposite b v h, seam_opposite b v h.symm]
  exact center_cancel _ _ _ _ _ _ (hc i) (hc j)

theorem flip_action {L : ℕ} [NeZero L] (b : ZMod L) (U : LatticeConfig 2 L) :
    wilsonAction 2 L 1 (flip b U) = wilsonAction 2 L 1 U := by
  unfold wilsonAction localWilsonDensity
  refine congrArg (fun r : ℝ => 1 * r) (Finset.sum_congr rfl fun v _ => ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  rw [flip_plaquette b U v hij.ne]


section
open YMCentre.Compactified
variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

omit [NeZero L] in
private theorem half_neg (x : SUN 2) : halfReTr (negI*x) = -halfReTr x := by
  unfold halfReTr
  rw [coe_mul_SUN]
  change (Matrix.trace ((-1 : Matrix (Fin 2) (Fin 2) ℂ) * x.val)).re / 2 = _
  rw [neg_one_mul, Matrix.trace_neg, Complex.neg_re, neg_div]

omit [NeZero L] in
private theorem mixed_neg (x y : SUN 2) : mixed x (negI*y) = -mixed x y := by
  unfold mixed
  rw [← mul_assoc, ← negI_comm, mul_assoc, half_neg, half_neg]
  ring

private theorem marker_flip (v : LatticeSite L) (U : Ω) :
    marker (flip (v 2) U) v = negI * marker U v := by
  have h (i : ℕ) (hi : 0 < i) (hl : i ≤ L) :
      tran (flip (v 2) U) v i = negI * tran U v i := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases h0 : i = 0
      · subst i
        simp [tran, tp, flip]
      have hm : (i : ZMod L) ≠ 0 := by
        intro he
        have hh := congrArg ZMod.val he
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : i < L), ZMod.val_zero] at hh
        contradiction
      have hn : tp v i 2 ≠ v 2 := by
        simp only [tp, Pi.add_apply, Pi.single_eq_same]
        exact fun hh => hm (add_left_cancel (hh.trans (add_zero _).symm))
      rw [tran, tran, ih (by omega) (by omega)]
      simp [flip, hn, mul_assoc]
  exact h L (NeZero.pos L) le_rfl

theorem reading_flip (U : Ω) (z : LatticeSite L) (t : ℕ) :
    reading z t (flip (z 2) U) = -reading z t U := by
  have hx (s : ℕ) : horizontal (flip (z 2) U) z t s = horizontal U z t s := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [horizontal, horizontal, ih]
      simp [flip]
  have hy := marker_flip (pt z t 0) U
  rw [show pt z t 0 2 = z 2 by simp [pt]] at hy
  change mixed (horizontal _ z t L) (marker _ _) = -mixed (horizontal _ z t L) (marker _ _)
  rw [hx, hy, mixed_neg]

omit [NeZero L] in
theorem reading_gauge (U : Ω) (g : SUN 2) (z : LatticeSite L) (t : ℕ) :
    reading z t (gaugeTransform (fun _ => g) U) = reading z t U := by
  let V := gaugeTransform (fun _ => g) U
  have hx (i) : horizontal V z t i = g * horizontal U z t i * g⁻¹ := by
    induction i with
    | zero => simp [horizontal]
    | succ i ih =>
      rw [horizontal, horizontal, ih]
      unfold V gaugeTransform
      group
  have hy (i) : tran V (pt z t 0) i = g * tran U (pt z t 0) i * g⁻¹ := by
    induction i with
    | zero => simp [tran]
    | succ i ih =>
      rw [tran, tran, ih]
      unfold V gaugeTransform
      group
  change mixed (horizontal V z t L) (tran V (pt z t 0) L) = _
  rw [hx, hy, mixed_conj]
  rfl

def turn (b : ZMod L) (g : SUN 2) : Ω ≃ᵐ Ω :=
  (flipEquiv b).trans (gaugeEquiv 2 L (fun _ => g))

theorem turn_measure (b : ZMod L) (g : SUN 2) :
    MeasurePreserving (turn b g) (latticeHaar 2 L) (latticeHaar 2 L) :=
  (measurePreserving_gaugeTransform 2 L (fun _ => g)).comp (flip_measure b)

theorem turn_splice (b : ZMod L) (g : SUN 2) (x : Ω) (hx : turn b g x = x)
    (S : Finset (Link L)) (u : Ω) :
    splice S x (turn b g u) = turn b g (splice S x u) := by
  have he : turn b g (splice S x u) = splice S (turn b g x) (turn b g u) := by
    change gaugeTransform (fun _ => g) (flip b (splice S x u)) =
      splice S (gaugeTransform (fun _ => g) (flip b x)) (gaugeTransform (fun _ => g) (flip b u))
    funext v d
    by_cases h : (v,d) ∈ S <;> simp only [splice, gaugeTransform, flip, h, if_true, if_false]
  rw [he, hx]

end

/-- A failure criterion for the actual periodic masks. The cutoff threshold
depends on the box. In particular there is no interchange of the limits. -/
theorem obstruction {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h)
    (i j : Fin n) (hi : i.val = 0) (hj : j.val = 1)
    (x : LatticeConfig 2 (n*h)) (z : LatticeSite (n*h)) (hz : z 0 = -1)
    (g : SUN 2) (hx : turn (z 2) g x = x)
    (hm : let S := mask (h:=h) 0 i ∪ mask (h:=h) 0 j
          ∀ u, (∀ v, energy S x u ≤ energy S x v) → Saturated (splice S x u) z h)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    ∀ᶠ β : ℝ in atTop, ¬ PinnedTest 0 β n h c := by
  let S := mask (h:=h) 0 i ∪ mask (h:=h) 0 j
  obtain ⟨⟨hij,ha⟩,h₁,h₂⟩ := faces_of_masks hn hh i j hi hj
  have htime (t : ℕ) (ht : 0 < t) : z 0 + (t : ZMod (n*h)) = ((t-1 : ℕ) : ZMod (n*h)) := by
    rw [hz, Nat.cast_sub ht, Nat.cast_one, sub_eq_add_neg, add_comm]
  have odd (t : ℕ) (u) : reading z t (splice S x (turn (z 2) g u)) =
      -reading z t (splice S x u) := by
    rw [turn_splice _ _ _ hx]
    exact (reading_gauge _ g z t).trans (reading_flip _ z t)
  refine cold_obstruction hh i j hij ha x (reading z (2*h)) (reading z h)
    (reading_support _ z _ (by rw [htime (2*h) (by omega)]; exact h₁))
    (reading_support _ z _ (by rw [htime h (by omega)]; exact h₂))
    _ (turn_measure (z 2) g) ?_ (odd _) (odd _) ?_ hc hc'
  · intro u
    unfold energy
    rw [turn_splice _ _ _ hx]
    exact (wilsonAction_gaugeTransform 2 _ 1 (fun _ => g) _).trans (flip_action _ _)
  · intro u hu
    have hsize : 8 ≤ 3*h*(n*h) := by
      have hm' := Nat.mul_le_mul_right h hn
      exact le_trans (by omega : 8 ≤ n*h) (Nat.le_mul_of_pos_left _ (by omega))
    obtain ⟨he, hv⟩ := reading_locked _ z hsize (hm u hu)
    exact ⟨he.symm, he ▸ show reading z h (splice S x u) ≠ 0 from
      fun h0 => by change (reading z h (splice S x u))^2 = 3/4 at hv; rw [h0] at hv; norm_num at hv⟩

open YMCentre.Compactified

def bundle {L : ℕ} [NeZero L] (z : LatticeSite L) :=
  Finset.univ.filter (fun v : LatticeSite L => v 0 = z 0 ∧ v 1 = z 1)

def tile {L : ℕ} (p : LatticeSite L × ℕ × ℕ) : FaceId L :=
  (pt p.1 p.2.1 p.2.2, 0, 1)


theorem tile_inj {L N : ℕ} [NeZero L] (z : LatticeSite L) (hn : N ≤ L) :
    Set.InjOn (tile (L:=L)) ↑((bundle z) ×ˢ (Finset.range N ×ˢ Finset.range L)) := by
  rintro ⟨v, t, s⟩ hv ⟨w, a, b⟩ hw h
  simp only [Finset.mem_coe, Finset.mem_product, bundle, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_range] at hv hw
  have he : pt v t s = pt w a b := congrArg Prod.fst h
  have recover {i j : ℕ} (hi : i < L) (hj : j < L) (e : (i : ZMod L) = (j : ZMod L)) :
      i = j := by
    have hh := congrArg ZMod.val e
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hh
  have ht : t = a := by
    have ht' := congrFun he 0
    simp only [pt, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
      add_zero, hv.1.1, hw.1.1] at ht'
    exact recover (lt_of_lt_of_le hv.2.1 hn) (lt_of_lt_of_le hw.2.1 hn) (add_left_cancel ht')
  have hs : s = b := by
    have hs' := congrFun he 1
    simp only [pt, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
      add_zero, hv.1.2, hw.1.2] at hs'
    exact recover hv.2.2 hw.2.2 (add_left_cancel hs')
  subst a
  subst b
  unfold pt at he
  rw [add_right_cancel (add_right_cancel he)]



/-- Both endpoint slices lie outside the union, including the periodic seam. -/
theorem frozen_times {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h)
    (i j : Fin n) (hi : i.val = 0) (hj : j.val = 1)
    (v : LatticeSite (n*h)) (d : Fin 4)
    (ht : v 0 = -1 ∨ v 0 = (-1 : ZMod (n*h)) + ((3*h:ℕ) : ZMod (n*h))) :
    (v,d) ∉ (mask (h:=h) 0 i ∪ mask (h:=h) 0 j) := by
  have hsize := Nat.mul_le_mul_right h hn
  have ht' : v 0 + 1 = 0 ∨ v 0 + 1 = ((3*h : ℕ) : ZMod (n*h)) := by
    rcases ht with he | he
    · left
      rw [he, neg_add_cancel]
    · right
      rw [he, add_right_comm, neg_add_cancel, zero_add]
  have miss (k : Fin n) (hk : k.val*h ≤ h) : ¬ Hits h k (v 0) := by
    rintro ⟨s, hs, he⟩
    have hlt : k.val*h+s+1 < n*h := by omega
    have hm : ((k.val*h+s+1 : ℕ) : ZMod (n*h)).val = (v 0 + 1).val := by
      rw [Nat.cast_add, Nat.cast_one, he]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hm
    rcases ht' with hz | hz
    · rw [hz, ZMod.val_zero] at hm
      omega
    · rw [hz, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 3*h < n*h)] at hm
      omega
  intro hm
  rcases Finset.mem_union.mp hm with ha | hb
  · exact miss i (by simp [hi]) ((mem_mask 0 i (v,d)).mp ha)
  · exact miss j (by simp [hj]) ((mem_mask 0 j (v,d)).mp hb)

/-- Splicing preserves both winding products on an untouched time slice. -/
theorem frozen_loops {L : ℕ} [NeZero L] (S : Finset (Link L)) (x u : LatticeConfig 2 L)
    (z : LatticeSite L) (t : ℕ)
    (ho : ∀ v : LatticeSite L, v 0 = z 0 + (t : ZMod L) → ∀ d : Fin 4, (v,d) ∉ S) :
    loop (splice S x u) z t = loop x z t ∧
      marker (splice S x u) (pt z t 0) = marker x (pt z t 0) := by
  have hp (s : ℕ) : pt z t s 0 = z 0 + (t : ZMod L) := by
    simp only [pt, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (0 : Fin 4) ≠ 1 by decide), add_zero]
  have hx (s : ℕ) : horizontal (splice S x u) z t s = horizontal x z t s := by
    induction s with
    | zero => rfl
    | succ s ih =>
      have he : splice S x u (pt z t s) 1 = x (pt z t s) 1 := if_neg (ho _ (hp s) 1)
      rw [horizontal, horizontal, ih, he]
  have hy (s : ℕ) : tran (splice S x u) (pt z t 0) s = tran x (pt z t 0) s := by
    induction s with
    | zero => rfl
    | succ s ih =>
      have ht : tp (pt z t 0) s 0 = z 0 + (t : ZMod L) := by
        simp only [tp, Pi.add_apply, Pi.single_eq_of_ne (show (0 : Fin 4) ≠ 2 by decide),
          add_zero, hp]
      have he : splice S x u (tp (pt z t 0) s) 2 = x (tp (pt z t 0) s) 2 :=
        if_neg (ho _ ht 2)
      rw [tran, tran, ih, he]
  exact ⟨hx L, hy L⟩

section
variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

def tiled (z : LatticeSite L) (N : ℕ) :=
  (bundle z ×ˢ (Finset.range N ×ˢ Finset.range L)).image tile

theorem tiled_faces (z : LatticeSite L) (N : ℕ) : tiled z N ⊆ faces L := by
  intro p hp
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
  exact (faces_mem _).mpr (by change (0 : Fin 4) < 1; decide)

theorem decompose (U : Ω) (z : LatticeSite L) {N : ℕ} (hN : N ≤ L) :
    wilsonAction 2 L 1 U =
    (∑ p ∈ faces L \ tiled z N, contribution U p) +
    ∑ v ∈ bundle z, cylinder U v N := by
  have ht : (∑ p ∈ tiled z N, contribution U p) = ∑ v ∈ bundle z, cylinder U v N := by
    unfold tiled
    rw [Finset.sum_image (tile_inj z hN), Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_product]
    rfl
  rw [action_faces, one_mul, ← ht, Finset.sum_sdiff (tiled_faces z N)]

def budget (L N : ℕ) : ℝ :=
  ((N*L:ℕ):ℝ) * (1-Real.cos (Real.pi / ((N*L:ℕ):ℝ)))

/-- One trial extension. Every non-flat plaquette outside the cylinders
must be fixed by the boundary and have second direction different from 2. -/
def Trial (S : Finset (Link L)) (x : Ω) (z : LatticeSite L) (N : ℕ) (w : Ω) : Prop :=
  (∀ v ∈ bundle z, phase (loop x v 0) = 0 ∧ phase (loop x v N) = Real.pi) ∧
  halfReTr (marker x (pt z 0 0)) = 0 ∧
  (∀ v ∈ bundle z, cylinder (splice S x w) v N ≤ budget L N) ∧
  ∀ p ∈ faces L \ tiled z N, contribution (splice S x w) p = 0 ∨
    (p.2.2 ≠ 2 ∧ plaqLinks p.1 p.2.1 p.2.2 ⊆ Sᶜ)

theorem rigid_of_trial (S : Finset (Link L)) (x : Ω) (z : LatticeSite L)
    {h : ℕ} (hsize : 8 ≤ 3*h*L) (hl : 3*h ≤ L)
    (ho : ∀ v : LatticeSite L, v 0 = z 0 ∨ v 0 = z 0 + ((3*h:ℕ):ZMod L) →
      ∀ d : Fin 4, (v,d) ∉ S)
    (w : Ω) (hw : Trial S x z (3*h) w)
    (u : Ω) (hu : energy S x u ≤ energy S x w) :
    Saturated (splice S x u) z h := by
  let U := splice S x u
  let W := splice S x w
  let D := faces L \ tiled z (3*h)
  obtain ⟨ends,mark,cost,rest⟩ := hw
  have hz : z ∈ bundle z := by simp [bundle]
  have low (v) (hv : v ∈ bundle z) :=
    frozen_loops S x u v 0 (fun y hy => ho y (.inl (by
      simpa only [Nat.cast_zero, add_zero, (Finset.mem_filter.mp hv).2.1] using hy)))
  have ends' (v) (hv : v ∈ bundle z) :
      phase (loop U v 0) = 0 ∧ phase (loop U v (3*h)) = Real.pi := by
    have up := frozen_loops S x u v (3*h) (fun y hy => ho y (.inr (by
      rw [hy, (Finset.mem_filter.mp hv).2.1])))
    unfold U
    rw [(low v hv).1, up.1]
    exact ends v hv
  have hc (v) (hv : v ∈ bundle z) : cylinder W v (3*h) ≤ cylinder U v (3*h) :=
    (cost v hv).trans
      (cylinder_rigidity U v (3*h) hsize (ends' v hv).1 (ends' v hv).2).1
  have hr (p) (hp : p ∈ D) : contribution W p ≤ contribution U p := by
    rcases rest p hp with he | ⟨_, ho'⟩
    · unfold W
      rw [he]
      exact sub_nonneg.mpr (le_trans (le_abs_self _) (YMCentre.Toy2D.abs_halfReTr_le _))
    · apply le_of_eq
      apply contribution_congr
      rintro ⟨v,d⟩ hd
      have hn : (v,d) ∉ S := Finset.mem_compl.mp (ho' hd)
      simp only [W, U, splice, if_neg hn]
  change wilsonAction 2 L 1 U ≤ wilsonAction 2 L 1 W at hu
  rw [decompose U z hl, decompose W z hl] at hu
  have hr' := Finset.sum_le_sum hr
  have hc' := Finset.sum_le_sum hc
  unfold D at hr'
  have hr_eq := (Finset.sum_eq_sum_iff_of_le hr).mp (le_antisymm hr'
    (by unfold D; linarith only [hu,hc']))
  have hc_eq := (Finset.sum_eq_sum_iff_of_le hc).mp (le_antisymm hc'
    (by linarith only [hu,hr']))
  have hf (v : LatticeSite L) (d : Fin 4) (hd : d < 2) :
      plaquetteHolonomy U v d 2 = 1 := by
    have hi : (v,d,(2:Fin 4)) ∈ D := by
      refine Finset.mem_sdiff.mpr ⟨(faces_mem _).mpr hd, ?_⟩
      intro hm
      obtain ⟨p,_,he⟩ := Finset.mem_image.mp hm
      exact (by decide : (1:Fin 4) ≠ 2) (congrArg (fun q : FaceId L => q.2.2) he)
    have he : contribution U (v,d,2) = 0 := by
      rw [← hr_eq _ hi]
      exact (rest _ hi).resolve_right (fun hne => hne.1 rfl)
    exact trace_ext_one _ (sub_eq_zero.mp he).symm
  refine ⟨(ends' z hz).1, (ends' z hz).2, ?_, ?_, fun _ _ _ _ => hf _ 0 (by decide),
    fun _ _ _ _ _ _ => hf _ 1 (by decide)⟩
  · exact (hc_eq _ hz).symm.trans_le (cost _ hz)
  · rw [(low z hz).2, mark]

end

/-- It suffices to exhibit one extension with the stated face costs. -/
theorem trial_obstruction {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h)
    (i j : Fin n) (hi : i.val = 0) (hj : j.val = 1)
    (x : LatticeConfig 2 (n*h)) (z : LatticeSite (n*h)) (hz : z 0 = -1)
    (g : SUN 2) (hx : turn (z 2) g x = x)
    (w : LatticeConfig 2 (n*h))
    (hw : Trial (mask (h:=h) 0 i ∪ mask (h:=h) 0 j) x z (3*h) w)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    ∀ᶠ β : ℝ in atTop, ¬ PinnedTest 0 β n h c := by
  refine obstruction hn hh i j hi hj x z hz g hx ?_ hc hc'
  dsimp only
  intro u hu
  have hlarge := Nat.mul_le_mul_right h hn
  have hs : 8 ≤ 3*h*(n*h) :=
    le_trans (by omega : 8 ≤ n*h) (Nat.le_mul_of_pos_left _ (by omega))
  refine rigid_of_trial _ x z hs (by omega) ?_ w hw u (hu w)
  intro v hv d
  rw [hz] at hv
  exact frozen_times hn hh i j hi hj v d hv

/-- One cold threshold for the whole coefficient family at a fixed box.
This does not control the dependence of the threshold on the box. -/
theorem trial_threshold {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h)
    (i j : Fin n) (hi : i.val = 0) (hj : j.val = 1)
    (x : LatticeConfig 2 (n*h)) (z : LatticeSite (n*h)) (hz : z 0 = -1)
    (g : SUN 2) (hx : turn (z 2) g x = x)
    (w : LatticeConfig 2 (n*h))
    (hw : Trial (mask (h:=h) 0 i ∪ mask (h:=h) 0 j) x z (3*h) w) :
    ∀ᶠ β : ℝ in atTop, ∀ (δ : ℝ), 0 ≤ δ → ∀ r : ℕ,
      ¬ PinnedTest 0 β n h (stepC (δ/4^r)) := by
  filter_upwards [trial_obstruction hn hh i j hi hj x z hz g hx w hw
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)] with β hβ
  intro δ hδ r ht
  apply hβ
  apply (pinned_iff 0 β hh (by norm_num : (0:ℝ) ≤ 1/2)).mpr
  intro a b hab had U V hu hv hu0 hv0
  have hd : 0 ≤ δ/4^r := by positivity
  have he := (pinned_iff 0 β hh (stepC_nonneg hd)).mp ht a b hab had U V hu hv hu0 hv0
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (stepC_le hd) (norm_nonneg _)) (norm_nonneg _))

end R35.Twist
