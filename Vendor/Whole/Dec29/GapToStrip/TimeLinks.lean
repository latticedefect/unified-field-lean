import Vendor.Whole.Dec29.GapToStrip.Su2
import Vendor.Whole.Dec29.GapToStrip.Forget

/-!
# A time link held at any value hardly changes the partition function

With all spatial links live and the time links held, the value of a time link can be moved: a gauge transformation at the site between two time links takes a factor from one to the next (`move`). So turning `b` is the same as multiplying the time link `a` that lies `m` steps before it by an element that does not depend on the value of `a` (`carry_link`).

* `trS_gt`, `Zr_gt`: plaquettes, and the partition function of a region, do not see a gauge transformation.
* **`time_real`**: so by `forget` and the mixing of `SU(2)`, `|Z(b ↦ u) / Z − 1| ≤ e^{12β} C κⁿ` for `2n + 1 < T`, `0 ≤ β ≤ 11/25`.

For compact light the value can be moved and averaged in the same way; what fails there at weak coupling is the mixing.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GapToStrip

open MeasureTheory StatementsV3 Function Finset RH.GapStrip RH.OneBox RH.SpectralWeight RH.TransferOperator RH.PatchGap

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

section gauge

variable {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X] {e : Fin 4 → X} {T N : ℕ}

/-- A gauge transformation. -/
def gt (e : Fin 4 → X) (K : X → SUN N) (ω : X × Fin 4 → SUN N) : X × Fin 4 → SUN N := fun i => K i.1 * ω i * (K (i.1 + e i.2))⁻¹

theorem trS_gt (K : X → SUN N) (p : X × Pl) (ω : X × Fin 4 → SUN N) : trS (shA e) N p (gt e K ω) = trS (shA e) N p ω := by
  unfold trS
  congr 1
  have h : plaq4 (shA e) (Function.curry (gt e K ω)) p.1 p.2.1.1 p.2.1.2 = K p.1 * plaq4 (shA e) (Function.curry ω) p.1 p.2.1.1 p.2.1.2 * (K p.1)⁻¹ := by
    unfold plaq4 gt Function.curry shA
    simp only
    rw [add_right_comm p.1 (e p.2.1.2) (e p.2.1.1)]
    group
  rw [h, plaq_conj]

theorem Sf_gt (K : X → SUN N) (ω : X × Fin 4 → SUN N) : Sf (trS (shA e) N) (gt e K ω) = Sf (trS (shA e) N) ω := sum_congr rfl fun p _ => trS_gt K p ω

theorem ov_gt (K : X → SUN N) (J : Finset (X × Fin 4)) (σ ω : X × Fin 4 → SUN N) : ov J (gt e K σ) (gt e K ω) = gt e K (ov J σ ω) := by
  funext i
  show (if i ∈ J then K i.1 * ω i * (K (i.1 + e i.2))⁻¹ else K i.1 * σ i * (K (i.1 + e i.2))⁻¹) = K i.1 * (if i ∈ J then ω i else σ i) * (K (i.1 + e i.2))⁻¹
  split_ifs <;> rfl

theorem turn_preserving (N : ℕ) (a b : SUN N) : MeasurePreserving (fun u : SUN N => a * u * b) (sunHaar N) (sunHaar N) := by
  have h1 : MeasurePreserving (fun u : SUN N => a * u) (sunHaar N) (sunHaar N) := measurePreserving_mul_left (sunHaar N) a
  have h2 : MeasurePreserving (fun u : SUN N => u * b) (sunHaar N) (sunHaar N) := measurePreserving_mul_right (sunHaar N) b
  exact h2.comp h1

theorem gt_preserving (K : X → SUN N) : MeasurePreserving (gt e K) (pr (sunHaar N) (X × Fin 4)) (pr (sunHaar N) (X × Fin 4)) := by
  have h : ∀ i : X × Fin 4, MeasurePreserving (fun u : SUN N => K i.1 * u * (K (i.1 + e i.2))⁻¹) (sunHaar N) (sunHaar N) := fun i => turn_preserving N _ _
  exact measurePreserving_pi (fun _ : X × Fin 4 => sunHaar N) (fun _ : X × Fin 4 => sunHaar N) h

/-- **The partition function of a region does not see a gauge transformation of its boundary.** -/
theorem Zr_gt (K : X → SUN N) (J : Finset (X × Fin 4)) (σ : X × Fin 4 → SUN N) (x : ℝ) : Zr (sunHaar N) (trS (shA e) N) J (gt e K σ) x = Zr (sunHaar N) (trS (shA e) N) J σ x := by
  have cS : Continuous (Sf (trS (shA e) N)) := cont_Sf (act_trS (e := e) N)
  have hc : Continuous fun ω => Real.exp (x * Sf (trS (shA e) N) (ov J (gt e K σ) ω)) := Real.continuous_exp.comp (continuous_const.mul (cS.comp (continuous_ov J _)))
  have h1 := int_pres (gt_preserving (e := e) K) hc.aestronglyMeasurable
  have h2 : ∀ ω, Real.exp (x * Sf (trS (shA e) N) (ov J (gt e K σ) (gt e K ω))) = Real.exp (x * Sf (trS (shA e) N) (ov J σ ω)) := fun ω => by rw [ov_gt, Sf_gt]
  simp only [h2] at h1
  exact h1

/-- The partition function with all spatial links live. -/
def Zt (e : Fin 4 → X) (N : ℕ) (σ : X × Fin 4 → SUN N) (x : ℝ) : ℝ := Zr (sunHaar N) (trS (shA e) N) (spat X) σ x

theorem Zt_congr {σ σ' : X × Fin 4 → SUN N} (h : ∀ y, σ (y, 0) = σ' (y, 0)) (x : ℝ) : Zt e N σ x = Zt e N σ' x := by
  have : ∀ ω, ov (spat X) σ ω = ov (spat X) σ' ω := fun ω => ov_congr (fun i hi => by
    have hi0 : i.2 = 0 := by by_contra h0; exact hi (mem_filter.2 ⟨mem_univ _, h0⟩)
    obtain ⟨y, μ⟩ := i
    simp only at hi0
    subst hi0; exact h y) ω
  unfold Zt Zr
  simp only [this]

/-- **A factor moves from one time link to the one before it.** -/
theorem move (σ : X × Fin 4 → SUN N) (x : ℝ) (y : X) (h0 : e 0 ≠ 0) (g : SUN N) :
    Zt e N (update σ (y + e 0, 0) (g * σ (y + e 0, 0))) x = Zt e N (update σ (y, 0) (σ (y, 0) * g)) x := by
  have hy : y ≠ y + e 0 := fun h => h0 (left_eq_add.1 h)
  -- a gauge transformation at the site `y + e 0`
  refine Eq.trans (Zt_congr (σ' := gt e (fun z => if z = y + e 0 then g else 1) (update σ (y, 0) (σ (y, 0) * g))) (fun z => ?_) x) (Zr_gt (e := e) _ (spat X) (update σ (y, 0) (σ (y, 0) * g)) x)
  show _ = (if z = y + e 0 then g else 1) * update σ (y, 0) (σ (y, 0) * g) (z, 0) * (if z + e 0 = y + e 0 then g else 1)⁻¹
  by_cases h1 : z = y + e 0
  · have h2 : z + e 0 ≠ y + e 0 := fun h => hy ((add_right_cancel h).symm.trans h1)
    have h3 : ((z, (0 : Fin 4)) : X × Fin 4) ≠ (y, 0) := fun h => hy ((congrArg Prod.fst h).symm.trans h1)
    rw [if_pos h1, if_neg h2, inv_one, mul_one, update_of_ne h3, h1, update_self]
  · have h3 : ((z, (0 : Fin 4)) : X × Fin 4) ≠ (y + e 0, 0) := fun h => h1 (congrArg Prod.fst h)
    rw [if_neg h1, one_mul, update_of_ne h3]
    by_cases h4 : z = y
    · subst h4; rw [if_pos rfl, update_self, mul_assoc, mul_inv_cancel, mul_one]
    · have h5 : z + e 0 ≠ y + e 0 := fun h => h4 (add_right_cancel h)
      have h6 : ((z, (0 : Fin 4)) : X × Fin 4) ≠ (y, 0) := fun h => h4 (congrArg Prod.fst h)
      rw [if_neg h5, inv_one, mul_one, update_of_ne h6]

/-- The time link `m` steps after `(x, 0)`. -/
def tl (e : Fin 4 → X) (y : X) (m : ℕ) : X × Fin 4 := (y + (m : ℤ) • e 0, 0)

theorem tl_ne (hT : Tor X e T) (y : X) {m n : ℕ} (h : m < n) (hn : n < T) : tl e y m ≠ tl e y n := fun hc => by
  have h1 := congrArg Prod.fst hc
  simp only [tl, add_right_inj] at h1
  have h2 : ∑ μ, (if μ = 0 then (n : ℤ) - m else 0) • e μ = 0 := sum_eq_zero fun μ _ => by
    split_ifs with h
    · subst h; rw [sub_smul, h1, sub_self]
    · exact zero_smul _ _
  have h3 := hT.per _ h2
  simp only [if_true] at h3
  have := Int.le_of_dvd (by omega) h3
  omega

/-- **A factor carried `m` steps along the time links**, whatever the value of the last one. -/
theorem carry_link (hT : Tor X e T) (y : X) (x : ℝ) : ∀ m : ℕ, 1 ≤ m → m < T → ∀ (σ : X × Fin 4 → SUN N) (g : SUN N), ∃ g' : SUN N, ∀ h : SUN N,
    Zt e N (update (update σ (tl e y 0) h) (tl e y m) (g * σ (tl e y m))) x = Zt e N (update σ (tl e y 0) (h * g')) x := by
  have h0 : 1 < T → e 0 ≠ 0 := fun h he => tl_ne hT y (m := 0) (n := 1) one_pos h (by simp [tl, he])
  have stp : ∀ m, tl e y (m + 1) = ((tl e y m).1 + e 0, 0) := fun m => by simp [tl, add_smul, add_assoc]
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro h1 σ g
    refine ⟨g, fun h => ?_⟩
    have hne := tl_ne hT y (m := 0) (n := 1) one_pos h1
    have := move (update σ (tl e y 0) h) x (tl e y 0).1 (h0 h1) g
    have e1 : ((tl e y 0).1 + e 0, (0 : Fin 4)) = tl e y 1 := (stp 0).symm
    have e2 : ((tl e y 0).1, (0 : Fin 4)) = tl e y 0 := rfl
    rw [e1, e2, update_of_ne hne.symm, update_self, update_idem] at this
    exact this
  | succ m hm ih =>
    intro h1 σ g
    obtain ⟨g', hg'⟩ := ih (by omega) σ (σ (tl e y m) * g * (σ (tl e y m))⁻¹)
    refine ⟨g', fun h => ?_⟩
    have n1 := tl_ne hT y (m := 0) (n := m) (by omega) (by omega)
    have n2 := tl_ne hT y (m := 0) (n := m + 1) (by omega) h1
    have := move (update σ (tl e y 0) h) x (tl e y m).1 (h0 (by omega)) g
    have e2 : ((tl e y m).1, (0 : Fin 4)) = tl e y m := rfl
    rw [← stp m, e2, update_of_ne n2.symm, update_of_ne n1.symm] at this
    rw [this, ← hg' h]
    congr 2; group

end gauge

/-- **A time link hardly changes the partition function at a real coupling.** -/
theorem time_real {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X] {e : Fin 4 → X} {T : ℕ} (hT : Tor X e T) {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 11 / 25) (σ : X × Fin 4 → SUN 2) (y : X) (u : SUN 2) {n : ℕ} (hn : 1 ≤ n) (hnT : 2 * n + 1 < T) :
    |Zt e 2 (update σ (y, 0) u) β / Zt e 2 σ β - 1| ≤ Real.exp 12 * mixC * rateK ^ n := by
  set y₀ := y - ((n + 1 : ℕ) : ℤ) • e 0 with hy₀
  have hby : (y, (0 : Fin 4)) = tl e y₀ (n + 1) := by simp only [tl, hy₀, sub_add_cancel]
  obtain ⟨g', hg'⟩ := carry_link (N := 2) hT y₀ β (n + 1) (by omega) (by omega) σ (u * (σ (tl e y₀ (n + 1)))⁻¹)
  have hub : u * (σ (tl e y₀ (n + 1)))⁻¹ * σ (tl e y₀ (n + 1)) = u := by group
  rw [hub] at hg'
  have hfar : n < far e (tl e y₀ 0) (tl e y₀ (n + 1)) := far_time hT (m := n + 1) (by simp [tl]) (by omega) (by omega)
  have key := forget (sunHaar 2) (act_trS (e := e) 2) (Λ := spat X) (J := spat X) Subset.rfl (t := far e) (x := β) hβ (mix_su2 hT hβ hβ2) (d := 6) (card_through (shA e) fun μ => shA_injective μ)
    (fun a p i hi j hj => far_step hT a p hi hj) (a := tl e y₀ 0) (b := tl e y₀ (n + 1)) (fun h => (mem_filter.1 h).2 rfl) (fun h => (mem_filter.1 h).2 rfl) hn hfar u σ (g' := g') hg'
  rw [hby]
  have h0 : 0 ≤ mixC * rateK ^ n := by have := mixC_pos; have := rateK_pos; positivity
  have h1 : Real.exp (2 * ((6 : ℕ) : ℝ) * β) ≤ Real.exp 12 := Real.exp_le_exp.2 (by push_cast; linarith)
  exact key.trans ((mul_le_mul_of_nonneg_right h1 h0).trans_eq (mul_assoc _ _ _).symm)

end RH.GapToStrip

end

#print axioms RH.GapToStrip.time_real
