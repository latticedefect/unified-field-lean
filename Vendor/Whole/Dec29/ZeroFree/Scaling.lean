import Vendor.Whole.Dec29.ZeroFree.Coupling
import Vendor.Whole.Dec28.OneTorusChain.ChainSU3

/-!
# From the gap at each coupling to the units of the continuum, and the chain from start to finish

Tom, 2026-12-29: "what is the physcial picture from from start to finish what do we see mathetmically and geometrically and please finish htis".

The absence of zeros gives a gap at each coupling. In the units of the continuum the spacing `ε(β) = e^{−ρ(β)}` falls as `β` grows, and the gap has to fall no faster. That is a second fact about the box, on its rate.

* **`RunBound N R C c₀ β₂`** (open): from `β₂` on, on every box whose cost is at most `c₀`, the action difference is at most `R(β) · cost · (y + C √y)`, `y = −log cost`. `R = ρ'` is the rate of the spacing. In a box of physical size `x` the cost is about `x^{3/2} e^{−mx}` (one glueball going round), so the leading term is exact and `C √y` holds the power of `x`.
* **`cost_falls`**: one box, one length `a`, no doubling: with the bound, `√y + C` falls no faster than `e^{−ρ/2}`.
* **`physicalBox_of_run`**: so along any family with `β → ∞` and spacing at most `C₁ ε(β)` there is a small box of bounded physical size: `RH.YmChainJoins.PhysicalBox`.
* **`gap_in_units_su2`**: for `SU(2)`, no zeros up to `β₂` and the rate past it give one `Δ > 0` for the transfer spectra in physical units on every large torus, and the torus at its own period.
* **`start_to_finish_su3`**: for `SU(3)`, the same two facts and Tom's door (`RH.OneTorusChain.Door₃`, a theorem of ym_gap's build and a hypothesis here) give existence with a mass gap.

**Why the box and not one state.** `RH.StateAction.LowestBound` holds the lowest mass and says nothing on how many states there are. The torus of a family is closed at its own period, and there the number of states counts as well as the mass of the first. The cost of the box has both.

**What is open.** Two facts: `NoZeros` between strong coupling and `β₂`, which is that there is no transition, and `RunBound` past `β₂`, which is that the box follows the running coupling.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ZeroFree

open MeasureTheory StatementsV3 Filter Topology Real Set RH.TransferOperator RH.OneBox RH.ActionBound RH.YmChainJoins RH.OneTorusChain YangMills YangMills.SU3Group

/-- **The rate of the box, the second open input**: past `β₂`, on every box of cost at most `c₀`, the action difference is at most the rate `R` of the spacing times `cost · (y + C √y)`, `y = −log cost`. -/
def RunBound (N : ℕ) (R : ℝ → ℝ) (C c₀ β₂ : ℝ) : Prop := ∀ β, β₂ ≤ β → ∀ a, 2 ≤ a → 0 < cost (boxZ N β) a → cost (boxZ N β) a ≤ c₀ →
  actDiff N β a ≤ R β * (cost (boxZ N β) a * (-log (cost (boxZ N β) a) + C * √(-log (cost (boxZ N β) a))))

theorem RunBound.mono {N : ℕ} {R : ℝ → ℝ} {C c₀ c₁ β₂ : ℝ} (h : RunBound N R C c₀ β₂) (hc : c₁ ≤ c₀) : RunBound N R C c₁ β₂ := fun β hβ a ha h0 h1 => h β hβ a ha h0 (h1.trans hc)

/-- **One box followed in the coupling, at the running rate.** -/
theorem cost_falls {N : ℕ} {R ρ : ℝ → ℝ} {C c₀ β₂ : ℝ} (hC : 0 ≤ C) (hc0 : 0 < c₀) (hc1 : c₀ < 1) (hρ : ∀ s, β₂ ≤ s → HasDerivAt ρ (R s) s) (hR : ∀ s, β₂ ≤ s → 0 ≤ R s) (h : RunBound N R C c₀ β₂) {a : ℕ} (ha : 2 ≤ a)
    {w₂ : ℝ} (hw : cost (boxZ N β₂) a ≤ exp (-w₂ ^ 2)) (hw0 : 0 ≤ w₂) {β : ℝ} (hβ : β₂ ≤ β) (hbig : 2 * (√(-log c₀) + C) ≤ (w₂ + C) * exp (-(ρ β - ρ β₂) / 2)) : cost (boxZ N β) a ≤ c₀ := by
  set w₀ := √(-log c₀) with hw₀
  have hl : 0 < -log c₀ := neg_pos.2 (log_neg hc0 hc1)
  have hw00 : 0 < w₀ := sqrt_pos.2 hl
  have hwsq : exp (-w₀ ^ 2) = c₀ := by rw [hw₀, sq_sqrt hl.le, neg_neg, exp_log hc0]
  set η := 1 / (β - β₂ + 1) with hη
  have hη0 : 0 < η := by have : 0 < β - β₂ + 1 := by linarith
                         positivity
  have hη1 : η * (β - β₂) ≤ 1 := by rw [hη, div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; linarith
  have hmono : MonotoneOn ρ (Icc β₂ β) := monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun s hs => (hρ s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => by rw [interior_Icc] at hs; exact (hρ s hs.1.le).differentiableAt.differentiableWithinAt) (fun s hs => by rw [interior_Icc] at hs; rw [(hρ s hs.1.le).deriv]; exact hR s hs.1.le)
  set w : ℝ → ℝ := fun s => (w₂ + C) * exp (-(ρ s - ρ β₂) / 2 - η * (s - β₂) / 2) - C with hwd
  have hwge : ∀ s ∈ Icc β₂ β, w₀ ≤ w s := fun s hs => by
    have e1 : exp (-(ρ β - ρ β₂) / 2) * (1 / 2) ≤ exp (-(ρ s - ρ β₂) / 2 - η * (s - β₂) / 2) := by
      have e2 : (1 / 2 : ℝ) ≤ exp (-(1 / 2)) := by linarith [add_one_le_exp (-(1 / 2 : ℝ))]
      have e3 : η * (s - β₂) ≤ η * (β - β₂) := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hη0.le
      calc exp (-(ρ β - ρ β₂) / 2) * (1 / 2) ≤ exp (-(ρ β - ρ β₂) / 2) * exp (-(1 / 2)) := mul_le_mul_of_nonneg_left e2 (exp_pos _).le
        _ = exp (-(ρ β - ρ β₂) / 2 + -(1 / 2)) := (exp_add _ _).symm
        _ ≤ _ := exp_le_exp.2 (by linarith [hmono hs ⟨hβ, le_rfl⟩ hs.2])
    have e4 := mul_le_mul_of_nonneg_left e1 (by linarith : 0 ≤ w₂ + C)
    show w₀ ≤ (w₂ + C) * exp (-(ρ s - ρ β₂) / 2 - η * (s - β₂) / 2) - C
    linarith [show (w₂ + C) * (exp (-(ρ β - ρ β₂) / 2) * (1 / 2)) = (w₂ + C) * exp (-(ρ β - ρ β₂) / 2) / 2 by ring]
  have dw : ∀ s ∈ Icc β₂ β, HasDerivAt w (-((w s + C) * ((R s + η) / 2))) s := fun s hs => by
    have h1 : HasDerivAt (fun s => -(ρ s - ρ β₂) / 2 - η * (s - β₂) / 2) (-((R s + η) / 2)) s := by
      have h2 := (((hρ s hs.1).sub_const (ρ β₂)).neg.div_const 2).sub ((((hasDerivAt_id s).sub_const β₂).const_mul η).div_const 2)
      exact h2.congr_deriv (by ring)
    refine ((h1.exp.const_mul (w₂ + C)).sub_const C).congr_deriv ?_
    simp only [hwd]; ring
  have dB : ∀ s ∈ Icc β₂ β, HasDerivAt (fun s => exp (-(w s) ^ 2)) (exp (-(w s) ^ 2) * (w s * ((w s + C) * (R s + η)))) s := fun s hs => by
    have h1 := ((dw s hs).pow 2).neg.exp
    exact h1.congr_deriv (by simp only [Pi.neg_apply, Pi.pow_apply]; ring)
  have h0 : w β₂ = w₂ := by simp [hwd]
  have key := image_le_of_deriv_right_lt_deriv_boundary' (f := fun s => cost (boxZ N s) a) (f' := fun s => actDiff N s a) (a := β₂) (b := β) (B := fun s => exp (-(w s) ^ 2)) (B' := fun s => exp (-(w s) ^ 2) * (w s * ((w s + C) * (R s + η))))
    (fun s _ => (hasDerivAt_cost N a s).continuousAt.continuousWithinAt) (fun s _ => (hasDerivAt_cost N a s).hasDerivWithinAt) (by show cost (boxZ N β₂) a ≤ exp (-(w β₂) ^ 2); rw [h0]; exact hw)
    (fun s hs => (dB s hs).continuousAt.continuousWithinAt) (fun s hs => (dB s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) (fun s hs he => by
      have hs' : s ∈ Icc β₂ β := ⟨hs.1, hs.2.le⟩
      have he : cost (boxZ N s) a = exp (-(w s) ^ 2) := he
      have w1 := hwge s hs'
      have w2 : 0 < w s := hw00.trans_le w1
      have w3 : exp (-(w s) ^ 2) ≤ c₀ := by rw [← hwsq]; exact exp_le_exp.2 (neg_le_neg (pow_le_pow_left₀ hw00.le w1 2))
      have h1 := h s hs.1 a ha (by rw [he]; exact exp_pos _) (by rw [he]; exact w3)
      rw [he, log_exp, neg_neg, sqrt_sq w2.le] at h1
      refine h1.trans_lt ?_
      have h2 : 0 < exp (-(w s) ^ 2) * (w s * (w s + C)) * η := by positivity
      linarith [show exp (-(w s) ^ 2) * (w s * ((w s + C) * (R s + η))) = R s * (exp (-(w s) ^ 2) * ((w s) ^ 2 + C * w s)) + exp (-(w s) ^ 2) * (w s * (w s + C)) * η by ring])
    (right_mem_Icc.2 hβ)
  have key : cost (boxZ N β) a ≤ exp (-(w β) ^ 2) := key
  refine key.trans ?_
  rw [← hwsq]
  exact exp_le_exp.2 (neg_le_neg (pow_le_pow_left₀ hw00.le (hwge β ⟨hβ, le_rfl⟩) 2))

/-- **A small box of bounded physical size**, along any family whose spacing follows `e^{−ρ}`. -/
theorem physicalBox_of_run {N : ℕ} {R ρ : ℝ → ℝ} {C c₀ β₂ : ℝ} (hβ₂ : 0 ≤ β₂) (hs : SmallBox N β₂) (hC : 0 ≤ C) (hc0 : 0 < c₀) (hρ : ∀ s, β₂ ≤ s → HasDerivAt ρ (R s) s) (hR : ∀ s, β₂ ≤ s → 0 ≤ R s) (h : RunBound N R C c₀ β₂)
    {X : Type*} {l : Filter X} {β a : X → ℝ} (hβ : ∀ᶠ x in l, β₂ ≤ β x) {C₁ : ℝ} (hC₁ : 0 < C₁) (ha : ∀ᶠ x in l, a x ≤ C₁ * exp (-ρ (β x))) : PhysicalBox N l β a := by
  set c₁ := min c₀ (1 / 100) with hc₁
  have hc10 : 0 < c₁ := lt_min hc0 (by norm_num)
  have hc11 : c₁ ≤ 1 / 100 := min_le_right _ _
  have h' := h.mono (min_le_left c₀ (1 / 100))
  obtain ⟨m, hm, A, hA2, hA⟩ := cost_exp (b := β₂) (β₁ := β₂) hβ₂ (fun s hs' => by rwa [show s = β₂ from le_antisymm hs'.2 hs'.1])
  set w₀ := √(-log c₁)
  set K := 4 * (w₀ + C) ^ 2 / m with hK
  have hw00 : 0 ≤ w₀ := sqrt_nonneg _
  have hK0 : 0 ≤ K := by positivity
  refine ⟨C₁ * (K * exp (-ρ β₂) + (A + 1) * exp (-ρ β₂)), 1 / 100, by positivity, by norm_num, by norm_num, ?_⟩
  filter_upwards [hβ, ha] with x h1 h2
  have hρm : ρ β₂ ≤ ρ (β x) := by
    have hmono : MonotoneOn ρ (Icc β₂ (β x)) := monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun s hs => (hρ s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => by rw [interior_Icc] at hs; exact (hρ s hs.1.le).differentiableAt.differentiableWithinAt) (fun s hs => by rw [interior_Icc] at hs; rw [(hρ s hs.1.le).deriv]; exact hR s hs.1.le)
    exact hmono ⟨le_rfl, h1⟩ ⟨h1, le_rfl⟩ h1
  set E := exp (ρ (β x) - ρ β₂) with hE
  set L := ⌈K * E⌉₊ + A with hL
  have hL2 : 2 ≤ L := hA2.trans (Nat.le_add_left _ _)
  have hL1 : K * E ≤ L := (Nat.le_ceil _).trans (by rw [hL]; push_cast; linarith [(Nat.cast_nonneg A : (0 : ℝ) ≤ A)])
  have hL3 : (L : ℝ) ≤ K * E + (A + 1) := by rw [hL]; push_cast; linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ K * E)).le]
  refine ⟨L, hL2, ?_, ?_⟩
  · have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    calc a x * L ≤ C₁ * exp (-ρ (β x)) * L := mul_le_mul_of_nonneg_right h2 hL0
      _ ≤ C₁ * exp (-ρ (β x)) * (K * E + (A + 1)) := mul_le_mul_of_nonneg_left hL3 (by positivity)
      _ = C₁ * (K * (exp (-ρ (β x)) * E) + (A + 1) * exp (-ρ (β x))) := by ring
      _ ≤ _ := by
        have e1 : exp (-ρ (β x)) * E = exp (-ρ β₂) := by rw [hE, ← exp_add]; congr 1; ring
        have e2 : exp (-ρ (β x)) ≤ exp (-ρ β₂) := exp_le_exp.2 (by linarith)
        rw [e1]
        gcongr
  · have hw : cost (boxZ N β₂) L ≤ exp (-(√(m * L)) ^ 2) := by rw [sq_sqrt (by positivity)]; exact hA β₂ ⟨le_rfl, le_rfl⟩ L (Nat.le_add_left _ _)
    have hbig : 2 * (√(-log c₁) + C) ≤ (√(m * L) + C) * exp (-(ρ (β x) - ρ β₂) / 2) := by
      have e1 : 2 * (w₀ + C) * exp ((ρ (β x) - ρ β₂) / 2) ≤ √(m * L) := by
        refine le_sqrt_of_sq_le ?_
        have e2 : exp ((ρ (β x) - ρ β₂) / 2) ^ 2 = E := by rw [← exp_nat_mul, hE]; congr 1; push_cast; ring
        rw [mul_pow, e2]
        have e3 : m * (K * E) = (2 * (w₀ + C)) ^ 2 * E := by rw [hK]; field_simp; ring
        rw [← e3]
        exact mul_le_mul_of_nonneg_left hL1 hm.le
      have e4 : exp ((ρ (β x) - ρ β₂) / 2) * exp (-(ρ (β x) - ρ β₂) / 2) = 1 := by rw [← exp_add, show (ρ (β x) - ρ β₂) / 2 + -(ρ (β x) - ρ β₂) / 2 = 0 by ring, exp_zero]
      have e5 := mul_le_mul_of_nonneg_right (e1.trans (le_add_of_nonneg_right hC)) (exp_pos (-(ρ (β x) - ρ β₂) / 2)).le
      rwa [mul_assoc, e4, mul_one] at e5
    have h3 := cost_falls hC hc10 (hc11.trans_lt (by norm_num)) hρ hR h' hL2 hw (sqrt_nonneg _) h1 hbig
    exact ((defect_le_cost (box_boxZ N (hβ₂.trans h1)) L).trans h3).trans hc11

/-! ## Start to finish -/

/-- A small box at the end of the zero-free stretch. -/
theorem small_at {N : ℕ} {β₂ δ : ℝ} (hβ₂ : 1 / 28 ≤ β₂) (hδ : 0 < δ) (hz : NoZeros N (1 / 28) (β₂ + δ) δ) : SmallBox N β₂ :=
  smallBox_of_noZeros (by norm_num) (by norm_num) hδ (fun s hs => RH.SpectralWeight.smallBox_fourteenth N (by linarith [hs.1]) hs.2) hz β₂ ⟨hβ₂, le_rfl⟩

/-- **`SU(2)` on the lattice, in physical units**: no zeros up to `β₂`, and the rate of the box past it, give one `Δ > 0` for every large torus of a family whose spacing follows `e^{−ρ}`. -/
theorem gap_in_units_su2 {R ρ : ℝ → ℝ} {C c₀ β₂ δ : ℝ} (hβ₂ : 1 / 28 ≤ β₂) (hδ : 0 < δ) (hz : NoZeros 2 (1 / 28) (β₂ + δ) δ) (hC : 0 ≤ C) (hc0 : 0 < c₀) (hρ : ∀ s, β₂ ≤ s → HasDerivAt ρ (R s) s) (hR : ∀ s, β₂ ≤ s → 0 ≤ R s) (h : RunBound 2 R C c₀ β₂)
    (T : Tori) (hβ : ∀ᶠ x in T.l, β₂ ≤ T.β x) {C₁ : ℝ} (hC₁ : 0 < C₁) (ha : ∀ᶠ x in T.l, T.a x ≤ C₁ * exp (-ρ (T.β x))) :
    FarSlices 2 T ∧ ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in T.l, HasRatio (transfer 2 (T.side x) (T.β x)) (exp (-(Δ * T.a x))) := by
  have hf : FarSlices 2 T := far_of_physicalBox (physicalBox_of_run (by linarith) (small_at hβ₂ hδ hz) hC hc0 hρ hR h hβ hC₁ ha)
  exact ⟨hf, gap_of_far hf⟩

/-- **From strong coupling to existence with a mass gap, for `SU(3)`**: no zeros near the real couplings up to `β₂`, the rate of the box past it, and Tom's door. -/
theorem start_to_finish_su3 {Fam : Set Tori} (door : Door₃ Fam) {R ρ : ℝ → ℝ} {C c₀ β₂ δ : ℝ} (hβ₂ : 1 / 28 ≤ β₂) (hδ : 0 < δ) (hz : NoZeros 3 (1 / 28) (β₂ + δ) δ) (hC : 0 ≤ C) (hc0 : 0 < c₀)
    (hρ : ∀ s, β₂ ≤ s → HasDerivAt ρ (R s) s) (hR : ∀ s, β₂ ≤ s → 0 ≤ R s) (h : RunBound 3 R C c₀ β₂)
    (hfam : ∀ T ∈ Fam, (∀ᶠ x in T.l, β₂ ≤ T.β x) ∧ ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ x in T.l, T.a x ≤ C₁ * exp (-ρ (T.β x))) : JointExistenceWithGapAt gauge₃ :=
  target_su3 door (chainOpen₃_of_physicalBox fun T hT => by
    obtain ⟨h1, C₁, hC₁, h2⟩ := hfam T hT
    exact physicalBox_of_run (by linarith) (small_at hβ₂ hδ hz) hC hc0 hρ hR h h1 hC₁ h2)

end RH.ZeroFree

end

#print axioms RH.ZeroFree.cost_falls
#print axioms RH.ZeroFree.physicalBox_of_run
#print axioms RH.ZeroFree.gap_in_units_su2
#print axioms RH.ZeroFree.start_to_finish_su3
