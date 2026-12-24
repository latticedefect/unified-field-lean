import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.PMMean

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

private theorem local_pos (β : ℝ) (e : Link L) (u : Ω) :
    0 < piece β (nearFaces {e}) u := Real.exp_pos _

def coin (β : ℝ) (e : Link L) : C(Ω, ℝ) :=
  let w := piece β (nearFaces {e})
  ⟨fun u => floorRatio β * refresh {e} w u / w u,
    (continuous_const.mul (refresh {e} w).continuous).div w.continuous
      (fun u => (local_pos β e u).ne')⟩

private theorem local_ratio (β : ℝ) (e : Link L) (u v : Ω) :
    floorRatio β * piece β (nearFaces {e}) v ≤ piece β (nearFaces {e}) u := by
  let s := nearFaces {e}
  let A := fun x : Ω => ∑ p ∈ s, contribution x p
  have ht (p : FaceId L) : |contribution u p - contribution v p| ≤ 2 := by
    unfold contribution
    obtain ⟨h₁,h₂⟩ := abs_le.mp (YMCentre.Toy2D.abs_halfReTr_le (hol u p))
    obtain ⟨h₃,h₄⟩ := abs_le.mp (YMCentre.Toy2D.abs_halfReTr_le (hol v p))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hs : |A u - A v| ≤ 32 := by
    unfold A
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply (Finset.sum_le_sum (s := s) (fun p _ => ht p)).trans
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (s.card : ℝ) ≤ 16 := by exact_mod_cast single_count e
    linarith
  have hb : β * (A u - A v) ≤ 32 * |β| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm 32]
    exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  change Real.exp (-(32 * |β|)) * Real.exp (-β * A v) ≤ Real.exp (-β * A u)
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [hb]

theorem coin_bounds (β : ℝ) (e : Link L) (u : Ω) :
    0 ≤ coin β e u ∧ coin β e u ≤ 1 := by
  let w := piece β (nearFaces {e})
  have hp : 0 < w u := local_pos β e u
  have hq : 0 < floorRatio β := Real.exp_pos _
  change 0 ≤ floorRatio β * refresh {e} w u / w u ∧ floorRatio β * refresh {e} w u / w u ≤ 1
  refine ⟨div_nonneg (mul_nonneg hq.le (denom_pos β {e} u).le) hp.le, ?_⟩
  rw [div_le_iff₀ hp, one_mul]
  have hi : Integrable (fun v => w (splice {e} u v)) H :=
    (pin {e} u w).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change floorRatio β * (∫ v, w (splice {e} u v) ∂H) ≤ w u
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ _v, w u ∂H := integral_mono (hi.const_mul _) (integrable_const _)
      (fun v => local_ratio β e u (splice {e} u v))
    _ = w u := by rw [integral_const, probReal_univ, one_smul]

theorem coin_fixed (β : ℝ) (e f : Link L) (ha : ¬ coface e f) :
    Supports ({f} : Finset (Link L))ᶜ (coin β e) := by
  let w := piece β (nearFaces {e})
  have hw : Supports ({f} : Finset (Link L))ᶜ w := by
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
  intro x y he
  have hr : refresh {e} w x = refresh {e} w y := by
    change (∫ v, w (splice {e} x v) ∂H) = ∫ v, w (splice {e} y v) ∂H
    refine integral_congr_ae (ae_of_all _ fun v => hw _ _ ?_)
    rintro ⟨z,d⟩ hk
    by_cases h : (z,d) ∈ ({e} : Finset (Link L))
    · simp only [splice, if_pos h]
    · simp only [splice, if_neg h]
      exact he (z,d) hk
  exact congrArg₂ (fun a b : ℝ => floorRatio β * a / b) hr (hw x y he)

theorem coin_mass (β : ℝ) (e : Link L) :
    coin β e * mass β = floorRatio β • refresh {e} (mass β) := by
  let w := piece β (nearFaces {e})
  let R := piece β (faces L \ nearFaces {e})
  rw [mass_split β {e}, pull _ _ _ (far_support β {e})]
  ext u
  change (floorRatio β * refresh {e} w u / w u) * (R u * w u) =
    floorRatio β * (R u * refresh {e} w u)
  rw [mul_left_comm, div_mul_cancel₀ _ (local_pos β e u).ne', mul_left_comm]

end R35.Twist
