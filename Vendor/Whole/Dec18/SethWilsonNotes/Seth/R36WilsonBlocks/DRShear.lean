import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.HMRefresh
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.PMWire

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

def shear (e : Link L) (A : C(Ω, SUN 2)) (U : Ω) : Ω :=
  fun v d => if (v,d) = e then A U * U v d else U v d

omit [NeZero L] in
theorem shear_cont (e : Link L) (A : C(Ω, SUN 2)) : Continuous (shear e A) := by
  apply continuous_pi
  intro v
  apply continuous_pi
  intro d
  have hu : Continuous (fun u : Ω => u v d) :=
    (continuous_apply d).comp (continuous_apply v)
  by_cases h : (v,d) = e
  · simp only [shear, if_pos h]
    exact A.continuous.mul hu
  · simp only [shear, if_neg h]
    exact hu

/-- On the one-link fiber the multiplier is constant. All other links
of the auxiliary Haar field are discarded by the splice. -/
theorem shear_refresh (S : Finset (Link L)) (x : Ω) (e : Link L) (he : e ∈ S)
    (A : C(Ω, SUN 2)) (ha : ∀ u v : Ω, A (splice {e} u v) = A u)
    (F G : C(Ω, ℝ)) (hg : ∀ u, G u = F (shear e A u)) :
    refresh S G x = refresh S F x := by
  have hone : refresh {e} G = refresh {e} F := by
    ext y
    let T := fun u : Ω => fun v d => A y * u v d
    have hp : MeasurePreserving T H H := by
      have hsite : MeasurePreserving (fun u : Fin 4 → SUN 2 => fun d => A y * u d)
          (Measure.pi fun _ : Fin 4 => sunHaar 2) (Measure.pi fun _ : Fin 4 => sunHaar 2) :=
        measurePreserving_pi (fun _ => sunHaar 2) (fun _ => sunHaar 2)
          (fun _ => measurePreserving_mul_left (sunHaar 2) (A y))
      exact measurePreserving_pi _ _ (fun _ : LatticeSite L => hsite)
    have hsp (u : Ω) : shear e A (splice {e} y u) = splice {e} y (T u) := by
      funext v d
      unfold shear
      rw [ha]
      by_cases h : (v,d) = e
      · simp only [splice, Finset.mem_singleton, if_pos h, T]
      · simp only [splice, Finset.mem_singleton, if_neg h]
    have hf : AEStronglyMeasurable (pin {e} y F) (Measure.map T H) := by
      rw [hp.map_eq]
      exact (pin {e} y F).continuous.aestronglyMeasurable
    change (∫ u, G (splice {e} y u) ∂H) = ∫ u, F (splice {e} y u) ∂H
    simp_rw [hg, hsp]
    calc
      _ = ∫ u, pin {e} y F u ∂(Measure.map T H) :=
        (integral_map hp.measurable.aemeasurable hf).symm
      _ = _ := by
        change _ = ∫ u, pin {e} y F u ∂H
        rw [hp.map_eq]
  have hu : S ∪ {e} = S := Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr he)
  have h := congrArg (refresh S) hone
  rw [haar_union, haar_union, hu] at h
  exact congrArg (fun K : C(Ω, ℝ) => K x) h

omit [NeZero L] in
private theorem segment_away (z : LatticeSite L) (t : ℕ) (e : Link L) (x u : Ω)
    (s : ℕ) (h : ∀ k < s, (pt z t k, (1 : Fin 4)) ≠ e) :
    horizontal (splice {e} x u) z t s = horizontal x z t s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [horizontal, horizontal, ih (fun k hk => h k (by omega))]
    simp only [splice, Finset.mem_singleton, if_neg (h s (Nat.lt_succ_self _))]

omit [NeZero L] in
private theorem segment_factor (z : LatticeSite L) (t m : ℕ) (hm : 0 < m) (hl : m ≤ L)
    (e : Link L) (he : e ∈ (Finset.range m).image (fun i => (pt z t i, (1 : Fin 4))))
    (x : Ω) : ∃ a b : SUN 2, ∀ u : Ω, horizontal (splice {e} x u) z t m = a * u e.1 e.2 * b := by
  induction m with
  | zero => omega
  | succ m ih =>
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    have him := Finset.mem_range.mp hi
    have hil : i < L := him.trans_le hl
    have hne (k : ℕ) (hk : k < L) (hne : k ≠ i) :
        (pt z t k, (1 : Fin 4)) ≠ (pt z t i, 1) := by
      intro h
      have hp : pt z t k 1 = pt z t i 1 := congrArg (fun f : Link L => f.1 1) h
      simp only [pt, Pi.add_apply, Pi.single_eq_same] at hp
      have hv := congrArg ZMod.val (add_left_cancel hp)
      rw [ZMod.val_natCast_of_lt hk, ZMod.val_natCast_of_lt hil] at hv
      exact hne hv
    by_cases h : m = i
    · subst m
      refine ⟨horizontal x z t i, 1, fun u => ?_⟩
      rw [horizontal, segment_away z t _ x u i (fun k hk => hne k (by omega) hk.ne)]
      simp [splice]
    obtain ⟨a,b,hb⟩ := ih (by omega) (by omega)
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
    refine ⟨a, b * x (pt z t m) 1, fun u => ?_⟩
    rw [horizontal, hb]
    simp only [splice, Finset.mem_singleton, if_neg (hne m (by omega) h), mul_assoc]

theorem segment_haar (z : LatticeSite L) (t m : ℕ) (hm : 0 < m) (hl : m ≤ L)
    (e : Link L) (he : e ∈ (Finset.range m).image (fun i => (pt z t i, (1 : Fin 4))))
    (F : C(SUN 2, ℝ)) (x : Ω) :
    (∫ u, F (horizontal (splice {e} x u) z t m) ∂H) = ∫ g, F g ∂(sunHaar 2) := by
  obtain ⟨a,b,hab⟩ := segment_factor z t m hm hl e he x
  have hsite : MeasurePreserving (fun u : Ω => u e.1) H
      (Measure.pi fun _ : Fin 4 => sunHaar 2) :=
    measurePreserving_eval
      (μ := fun _ : LatticeSite L => Measure.pi fun _ : Fin 4 => sunHaar 2) e.1
  have hlink : MeasurePreserving (fun u : Ω => u e.1 e.2) H (sunHaar 2) :=
    (measurePreserving_eval (μ := fun _ : Fin 4 => sunHaar 2) e.2).comp hsite
  let T := fun u : Ω => a * u e.1 e.2 * b
  have hp : MeasurePreserving T H (sunHaar 2) :=
    (measurePreserving_mul_right (sunHaar 2) b).comp
      ((measurePreserving_mul_left (sunHaar 2) a).comp hlink)
  simp_rw [hab]
  have hf : AEStronglyMeasurable F (Measure.map T H) := by
    rw [hp.map_eq]
    exact F.continuous.aestronglyMeasurable
  calc
    _ = ∫ g, F g ∂(Measure.map T H) := (integral_map hp.measurable.aemeasurable hf).symm
    _ = _ := by rw [hp.map_eq]

end R35.Twist
