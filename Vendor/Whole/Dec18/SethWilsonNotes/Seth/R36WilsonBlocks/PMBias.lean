import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RSIntegral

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

theorem toggle_cont (e : Link L) : Continuous (toggle e) := by
  apply continuous_pi
  intro v
  apply continuous_pi
  intro d
  have hu : Continuous (fun u : Ω => u v d) :=
    (continuous_apply d).comp (continuous_apply v)
  by_cases h : (v,d) = e
  · simp only [toggle, if_pos h]
    exact continuous_const.mul hu
  · simp only [toggle, if_neg h]
    exact hu

theorem toggle_comm (e f : Link L) (u : Ω) :
    toggle e (toggle f u) = toggle f (toggle e u) := by
  funext v d
  unfold toggle
  split_ifs <;> rfl

def damp (β : ℝ) : ℝ := (1-floorRatio β)/(1+floorRatio β)

theorem damp_bounds (β : ℝ) : 0 ≤ damp β ∧ damp β < 1 := by
  have hp : 0 < floorRatio β := Real.exp_pos _
  have hq : floorRatio β ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  unfold damp
  exact ⟨div_nonneg (sub_nonneg.mpr hq) (by positivity),
    (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

private theorem pair_pos (β : ℝ) (e : Link L) (u : Ω) :
    0 < mass β u + mass β (toggle e u) := add_pos (Real.exp_pos _) (Real.exp_pos _)

/-- Conditional sign bias on the two-point orbit of one link. -/
def bias (β : ℝ) (e : Link L) : C(Ω, ℝ) :=
  ⟨fun u => (mass β u - mass β (toggle e u)) / (mass β u + mass β (toggle e u)), by
    have h := (mass (L:=L) β).continuous
    have ht := h.comp (toggle_cont e)
    exact (h.sub ht).div (h.add ht) fun u => (pair_pos β e u).ne'⟩

private theorem bias_apply (β : ℝ) (e : Link L) (u : Ω) :
    bias β e u = (mass β u - mass β (toggle e u)) / (mass β u + mass β (toggle e u)) := rfl

theorem bias_abs (β : ℝ) (e : Link L) (u : Ω) : |bias β e u| ≤ damp β := by
  have hq : 0 < floorRatio β := Real.exp_pos _
  have hd : 0 < 1 + floorRatio β := by positivity
  have hu : floorRatio β * mass β u ≤ mass β (toggle e u) := toggle_mass β e u
  have hv : floorRatio β * mass β (toggle e u) ≤ mass β u := by
    simpa only [toggle_twice, floorRatio] using toggle_mass β e (toggle e u)
  rw [bias_apply, damp, abs_le, ← neg_div, div_le_div_iff₀ hd (pair_pos β e u),
    div_le_div_iff₀ (pair_pos β e u) hd]
  exact ⟨by linarith only [hv], by linarith only [hu]⟩

private theorem bias_local (β : ℝ) (e : Link L) (u : Ω) :
    let w := piece β (nearFaces {e})
    bias β e u = (w u - w (toggle e u)) / (w u + w (toggle e u)) := by
  intro w
  let R := piece β (faces L \ nearFaces {e})
  have hp : 0 < R u := Real.exp_pos _
  have hf : R (toggle e u) = R u := by
    refine far_support β {e} (toggle e u) u ?_
    rintro ⟨v,d⟩ hk
    have hn : (v,d) ≠ e := fun he => Finset.mem_compl.mp hk (Finset.mem_singleton.mpr he)
    exact if_neg hn
  rw [bias_apply, mass_split β {e}]
  change (R u * w u - R (toggle e u) * w (toggle e u)) /
    (R u * w u + R (toggle e u) * w (toggle e u)) = _
  rw [hf, ← mul_sub, ← mul_add, mul_div_mul_left _ _ hp.ne']

theorem bias_fixed (β : ℝ) (e f : Link L) (ha : ¬ coface e f) (u : Ω) :
    bias β e (toggle f u) = bias β e u := by
  let w := piece β (nearFaces {e})
  have hs : Supports ({f} : Finset (Link L))ᶜ w := by
    refine piece_support β (nearFaces {e}) _ ?_
    intro q hq k hk
    apply Finset.mem_compl.mpr
    intro hkf
    rw [Finset.mem_singleton.mp hkf] at hk
    obtain ⟨hqf, hne⟩ := Finset.mem_filter.mp hq
    apply hne
    intro t ht
    apply Finset.mem_compl.mpr
    intro hte
    rw [Finset.mem_singleton.mp hte] at ht
    exact ha ⟨q, hqf, ht, hk⟩
  have hf (v : Ω) : w (toggle f v) = w v := by
    apply hs
    rintro ⟨p,d⟩ hk
    have hn : (p,d) ≠ f := fun he => Finset.mem_compl.mp hk (Finset.mem_singleton.mpr he)
    exact if_neg hn
  rw [bias_local, bias_local, toggle_comm e f, hf, hf]

theorem bias_weight (β : ℝ) (e : Link L) (u : Ω) :
    (1-bias β e (toggle e u)) * mass β (toggle e u) = (1-bias β e u) * mass β u := by
  have hp := pair_pos β e u
  rw [bias_apply, bias_apply, toggle_twice, add_comm (mass β (toggle e u))]
  field_simp
  ring

end R35.Twist
