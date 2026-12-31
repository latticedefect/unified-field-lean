import Vendor.Whole.Dec31.BetterGauge.Near
import Vendor.Whole.Dec29.TwistedTorus.Lines

/-!
# The frame as a measurable function of the field, and the gauge fixed by it

The lowest wave is known up to a sign, so a sign has to be chosen for every field, and in a measurable way. Products of two components of the wave do not see the sign; they are measurable because the lowest waves of all fields together are a compact set.
The sign is then fixed by the first component that is not zero.

* **`exists_measurable_low`**: on a measurable set of fields whose lowest wave is unique up to a sign, there is a measurable choice of it.
* `Nr H`: the fields that some gauge transformation brings within `H` of `1`. It is closed and gauge invariant.
* **`exists_frame`**: if `2048 m L H ≤ 1` there is a measurable `Γ` on the fields with `Γ(g·u) = ± g Γ(u)` for every `u` in `Nr H`, and `Γ(u) = ψ/|ψ|` with `ψ` a lowest wave.
* **`near_box`**: so for every even weight `W`: `∫_{Nr H} e^{−βS(u)} W(Γ u) du = (∫ W) ∫_{Nr H} e^{−βS(u)} du`, exactly, for one `Γ`.

What is not here: that a field of small action is in `Nr H` or in one of its translates by central signs. That is the far-field step of `BETTER_GAUGE.md`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.BetterGauge

open Real StatementsV3 RH.TwistedTorus Finset MeasureTheory
open RH.OneBox (negOne)
open scoped Quaternion ENNReal

/-! ## A measurable choice of the sign -/

section choice

variable {X : Type} [Fintype X] {B : Bg X}

theorem low_neg {u : Lk X} {ψ : QS X} (h : IsLow B u ψ) : IsLow B u (-ψ) := by
  have h1 : size (-ψ) = size ψ := by rw [size_ip, size_ip, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
  have h2 : waveE B u (-ψ) = waveE B u ψ := by
    rw [waveE_ip, waveE_ip]
    refine sum_congr rfl fun μ _ => ?_
    have e : VL B u μ (-ψ) - -ψ = -(VL B u μ ψ - ψ) := by rw [map_neg]; abel
    rw [e, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
  exact ⟨h1.trans h.1, fun χ hχ => h2.le.trans (h.2 χ hχ)⟩

variable (B)

theorem continuous_waveE : Continuous fun p : Lk X × QS X => waveE B p.1 p.2 := by
  have := continuous_qu
  unfold waveE dif Bg.Tq
  fun_prop

theorem isClosed_low : IsClosed {p : Lk X × QS X | IsLow B p.1 p.2} := by
  have h1 : Continuous fun p : Lk X × QS X => size p.2 := by unfold size; fun_prop
  have h2 := continuous_waveE B
  have h3 : ∀ χ : QS X, Continuous fun p : Lk X × QS X => waveE B p.1 χ := fun χ =>
    h2.comp (f := fun p : Lk X × QS X => ((p.1, χ) : Lk X × QS X)) (continuous_fst.prodMk continuous_const)
  have h4 : IsClosed {p : Lk X × QS X | ∀ χ : QS X, size χ = Fintype.card X → waveE B p.1 p.2 ≤ waveE B p.1 χ} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun χ => ?_
    by_cases hχ : size χ = Fintype.card X
    · have e : {p : Lk X × QS X | size χ = Fintype.card X → waveE B p.1 p.2 ≤ waveE B p.1 χ} = {p | waveE B p.1 p.2 ≤ waveE B p.1 χ} := Set.ext fun p => ⟨fun h => h hχ, fun h _ => h⟩
      rw [e]; exact isClosed_le h2 (h3 χ)
    · have e : {p : Lk X × QS X | size χ = Fintype.card X → waveE B p.1 p.2 ≤ waveE B p.1 χ} = Set.univ := Set.eq_univ_of_forall fun p h => absurd h hχ
      rw [e]; exact isClosed_univ
  exact (isClosed_eq h1 continuous_const).inter h4

/-- The lowest waves of all fields together are a compact set. -/
theorem isCompact_low [Nonempty X] : IsCompact {p : Lk X × QS X | IsLow B p.1 p.2} := by
  refine IsCompact.of_isClosed_subset (isCompact_univ.prod (isCompact_closedBall (0 : QS X) (Fintype.card X))) (isClosed_low B) fun p hp => ⟨trivial, ?_⟩
  rw [mem_closedBall_zero_iff]
  have hn : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun x => ?_
  have h1 : ‖p.2 x‖ ^ 2 ≤ Fintype.card X := by
    rw [← (hp : IsLow B p.1 p.2).1]
    exact Finset.single_le_sum (f := fun x => ‖p.2 x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  nlinarith [norm_nonneg (p.2 x)]

/-- **What does not see the sign is measurable.** -/
theorem measurable_even [Nonempty X] {R : Set (Lk X)} (hR : MeasurableSet R) {p : Lk X → QS X} (hp : ∀ u, IsLow B u (p u)) (hu : ∀ u ∈ R, ∀ ψ χ, IsLow B u ψ → IsLow B u χ → χ = ψ ∨ χ = -ψ)
    {F : QS X → QS X} (hF : Continuous F) (he : ∀ ψ, F (-ψ) = F ψ) [DecidablePred (· ∈ R)] : Measurable (R.piecewise (fun u => F (p u)) fun _ => 0) := by
  refine measurable_of_isClosed fun C hC => ?_
  rw [Set.piecewise_preimage]
  have e : (fun u => F (p u)) ⁻¹' C ∩ R = Prod.fst '' ({q : Lk X × QS X | IsLow B q.1 q.2} ∩ (fun q : Lk X × QS X => F q.2) ⁻¹' C) ∩ R := by
    ext u
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨(u, p u), ⟨hp u, h1⟩, rfl⟩, h2⟩
    · rintro ⟨⟨⟨v, χ⟩, ⟨h1, h3⟩, h4⟩, h2⟩
      have h5 : v = u := h4
      subst h5
      refine ⟨?_, h2⟩
      have h3' : F χ ∈ C := h3
      show F (p v) ∈ C
      rcases hu v h2 _ _ h1 (hp v) with h6 | h6
      · rw [h6]; exact h3'
      · rw [h6, he]; exact h3'
  have hcl : IsClosed (Prod.fst '' ({q : Lk X × QS X | IsLow B q.1 q.2} ∩ (fun q : Lk X × QS X => F q.2) ⁻¹' C)) :=
    (((isCompact_low B).inter_right (hC.preimage (hF.comp continuous_snd))).image continuous_fst).isClosed
  have h1 : MeasurableSet ((fun u => F (p u)) ⁻¹' C ∩ R) := by rw [e]; exact hcl.measurableSet.inter hR
  exact h1.union ((measurable_const hC.measurableSet).diff hR)

theorem continuous_comp' (c : Fin 4) : Continuous fun v : ℍ[ℝ] => comp v c := (cl c).continuous_of_finiteDimensional

/-- The sign fixed by the first component that is not zero. -/
def pick (P : X × Fin 4 → Lk X → QS X) : List (X × Fin 4) → Lk X → QS X
  | [], _ => 0
  | i :: L, u => if 0 < comp (P i u i.1) i.2 then (√(comp (P i u i.1) i.2))⁻¹ • P i u else pick P L u

theorem measurable_pick {P : X × Fin 4 → Lk X → QS X} (hP : ∀ i, Measurable (P i)) (L : List (X × Fin 4)) : Measurable (pick P L) := by
  induction L with
  | nil => exact measurable_const
  | cons i L ih =>
    have h1 : Measurable fun u => comp (P i u i.1) i.2 := (continuous_comp' i.2).measurable.comp ((measurable_pi_apply i.1).comp (hP i))
    exact Measurable.ite (measurableSet_lt measurable_const h1) (h1.sqrt.inv.smul (hP i)) ih

theorem pick_eq {P : X × Fin 4 → Lk X → QS X} {u : Lk X} {ψ : QS X} (hP : ∀ i, P i u = comp (ψ i.1) i.2 • ψ) (L : List (X × Fin 4)) (h : ∃ i ∈ L, comp (ψ i.1) i.2 ≠ 0) :
    pick P L u = ψ ∨ pick P L u = -ψ := by
  induction L with
  | nil => obtain ⟨i, hi, _⟩ := h; simp at hi
  | cons i L ih =>
    have e : comp (P i u i.1) i.2 = comp (ψ i.1) i.2 * comp (ψ i.1) i.2 := by
      rw [hP]; show cl i.2 (comp (ψ i.1) i.2 • ψ i.1) = _; rw [map_smul, smul_eq_mul]; rfl
    show (if 0 < comp (P i u i.1) i.2 then _ else _) = ψ ∨ (if 0 < comp (P i u i.1) i.2 then _ else _) = -ψ
    by_cases h0 : comp (ψ i.1) i.2 = 0
    · have h1 : ¬ 0 < comp (P i u i.1) i.2 := by rw [e, h0]; simp
      rw [if_neg h1]
      refine ih ?_
      obtain ⟨j, hj, hj0⟩ := h
      rcases List.mem_cons.1 hj with h2 | h2
      · exact absurd h0 (h2 ▸ hj0)
      · exact ⟨j, h2, hj0⟩
    · have h1 : 0 < comp (P i u i.1) i.2 := by rw [e]; exact mul_self_pos.2 h0
      rw [if_pos h1, e, sqrt_mul_self_eq_abs, hP, smul_smul]
      rcases sign_sq h0 with h2 | h2
      · exact Or.inl (by rw [h2, one_smul])
      · exact Or.inr (by rw [h2, neg_one_smul])

/-- **A measurable choice of the lowest wave**, where it is unique up to a sign. -/
theorem exists_measurable_low [Nonempty X] {R : Set (Lk X)} (hR : MeasurableSet R) (hu : ∀ u ∈ R, ∀ ψ χ, IsLow B u ψ → IsLow B u χ → χ = ψ ∨ χ = -ψ) :
    ∃ Ψ : Lk X → QS X, Measurable Ψ ∧ ∀ u ∈ R, IsLow B u (Ψ u) := by
  classical
  choose p hp using exists_low B
  set P : X × Fin 4 → Lk X → QS X := fun i => R.piecewise (fun u => comp (p u i.1) i.2 • p u) fun _ => 0 with hPd
  have hP : ∀ i, Measurable (P i) := fun i => by
    refine measurable_even B hR hp hu (F := fun ψ => comp (ψ i.1) i.2 • ψ) ?_ fun ψ => ?_
    · exact ((continuous_comp' i.2).comp (continuous_apply i.1)).smul continuous_id
    · have e : comp ((-ψ) i.1) i.2 = -comp (ψ i.1) i.2 := map_neg (cl i.2) (ψ i.1)
      show comp ((-ψ) i.1) i.2 • -ψ = _
      rw [e, neg_smul, smul_neg, neg_neg]
  refine ⟨pick P univ.toList, measurable_pick hP _, fun u huR => ?_⟩
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hne : ∃ i ∈ (univ : Finset (X × Fin 4)).toList, comp (p u i.1) i.2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : size (p u) = 0 := sum_eq_zero fun x _ => by
      rw [norm_sq_comp]
      exact sum_eq_zero fun c _ => by rw [hcon (x, c) (mem_toList.2 (mem_univ _))]; norm_num
    rw [(hp u).1] at h1; exact hX.ne' h1
  rcases pick_eq (P := P) (u := u) (ψ := p u) (fun i => Set.piecewise_eq_of_mem _ _ _ huR) _ hne with h | h
  · rw [h]; exact hp u
  · rw [h]; exact low_neg (hp u)

end choice

/-! ## The gauge fixed by a frame, on any invariant set of fields -/

section fixed

variable {X : Type} [Fintype X] (B : Bg X)

/-- **The gauge fixed by a frame that turns with the field**, on a gauge invariant set of fields. -/
theorem set_frame (β : ℝ) {S : Set (Lk X)} (hS : MeasurableSet S) (hinv : ∀ g u, B.gact g u ∈ S ↔ u ∈ S) {Γ : Lk X → X → SUN 2} (hΓ : Measurable Γ) {W : (X → SUN 2) → ℝ≥0∞} (hW : Measurable W)
    (hturn : ∀ g, ∀ u ∈ S, W (Γ (B.gact g u)) = W (fun x => g x * Γ u x)) :
    ∫⁻ u in S, ENNReal.ofReal (Real.exp (-(β * B.act u))) * W (Γ u) ∂lkHaar X = (∫⁻ g, W g ∂siteHaar X) * ∫⁻ u in S, ENNReal.ofReal (Real.exp (-(β * B.act u))) ∂lkHaar X := by
  set φ : Lk X → ℝ≥0∞ := S.indicator fun u => ENNReal.ofReal (Real.exp (-(β * B.act u))) with hφd
  have hφ : Measurable φ := by
    refine Measurable.indicator ?_ hS
    have := B.continuous_act.measurable
    fun_prop
  have hc : ∀ c : X → SUN 2, MeasurePreserving (fun k => k * c) (siteHaar X) (siteHaar X) := fun c =>
    measurePreserving_pi (fun _ : X => sunHaar 2) (fun _ : X => sunHaar 2) fun x => measurePreserving_mul_right (sunHaar 2) (c x)
  have hi : ∀ (g : X → SUN 2) (u : Lk X), φ (B.gact g u) = φ u := fun g u => by
    by_cases hu : u ∈ S
    · rw [hφd, Set.indicator_of_mem ((hinv g u).2 hu), Set.indicator_of_mem hu, B.act_gact]
    · rw [hφd, Set.indicator_of_notMem (fun h => hu ((hinv g u).1 h)), Set.indicator_of_notMem hu]
  have hφt : ∀ (g : X → SUN 2) (u : Lk X), φ u ≠ 0 → W (Γ (B.gact g u)) = W (g * Γ u) := fun g u h0 => by
    refine hturn g u ?_
    by_contra hcon
    exact h0 (Set.indicator_of_notMem hcon _)
  have h := frame_lintegral (μ := lkHaar X) (ν := siteHaar X) (act := B.gact) (fun g => B.mp_gact g) hc hφ hi hΓ hW hφt
  rw [← lintegral_indicator hS, ← lintegral_indicator hS, ← h]
  refine lintegral_congr fun u => ?_
  by_cases hu : u ∈ S
  · rw [Set.indicator_of_mem hu, hφd, Set.indicator_of_mem hu]
  · rw [Set.indicator_of_notMem hu, hφd, Set.indicator_of_notMem hu, zero_mul]

end fixed

/-! ## The twisted box -/

section box

variable {t a l : ℕ} [NeZero t] [NeZero a] [NeZero l]

/-- The fields that a gauge transformation brings within `H` of `1`. -/
def Nr (t a l : ℕ) (H : ℝ) : Set (Lk (BX t a l)) := {u | ∃ g, ∀ x μ, ‖qu ((bg t a l).gact g u x μ) - 1‖ ≤ H}

theorem isClosed_Nr (H : ℝ) : IsClosed (Nr t a l H) := by
  have h1 : IsClosed {p : (BX t a l → SUN 2) × Lk (BX t a l) | ∀ x μ, ‖qu ((bg t a l).gact p.1 p.2 x μ) - 1‖ ≤ H} := by
    have e : {p : (BX t a l → SUN 2) × Lk (BX t a l) | ∀ x μ, ‖qu ((bg t a l).gact p.1 p.2 x μ) - 1‖ ≤ H} = ⋂ x, ⋂ μ, {p | ‖qu ((bg t a l).gact p.1 p.2 x μ) - 1‖ ≤ H} := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [e]
    refine isClosed_iInter fun x => isClosed_iInter fun μ => isClosed_le ?_ continuous_const
    have h2 : Continuous fun p : (BX t a l → SUN 2) × Lk (BX t a l) => (bg t a l).gact p.1 p.2 x μ := (continuous_apply μ).comp ((continuous_apply x).comp (bg t a l).continuous_gact)
    exact ((continuous_qu.comp h2).sub continuous_const).norm
  have e : Nr t a l H = Prod.snd '' {p : (BX t a l → SUN 2) × Lk (BX t a l) | ∀ x μ, ‖qu ((bg t a l).gact p.1 p.2 x μ) - 1‖ ≤ H} := by
    ext u
    constructor
    · rintro ⟨g, hg⟩; exact ⟨(g, u), hg, rfl⟩
    · rintro ⟨⟨g, v⟩, hg, rfl⟩; exact ⟨g, hg⟩
  rw [e]; exact (h1.isCompact.image continuous_snd).isClosed

theorem Nr_gact {H : ℝ} (k : BX t a l → SUN 2) {u : Lk (BX t a l)} (h : u ∈ Nr t a l H) : (bg t a l).gact k u ∈ Nr t a l H := by
  obtain ⟨g, hg⟩ := h
  refine ⟨fun x => g x * (k x)⁻¹, ?_⟩
  have e : (bg t a l).gact (fun x => g x * (k x)⁻¹) ((bg t a l).gact k u) = (bg t a l).gact g u := by
    rw [Bg.gact_mul]; congr 1; funext x; rw [inv_mul_cancel_right]
  rw [e]; exact hg

theorem Nr_iff {H : ℝ} (k : BX t a l → SUN 2) (u : Lk (BX t a l)) : (bg t a l).gact k u ∈ Nr t a l H ↔ u ∈ Nr t a l H := by
  refine ⟨fun h => ?_, Nr_gact k⟩
  have h1 := Nr_gact (fun x => (k x)⁻¹) h
  have e : (bg t a l).gact (fun x => (k x)⁻¹) ((bg t a l).gact k u) = u := by
    rw [Bg.gact_mul]; conv_rhs => rw [← (bg t a l).gact_one u]
    congr 1; funext x; rw [inv_mul_cancel]
  rwa [e] at h1

theorem turn_inj {X : Type} (g : X → SUN 2) {ψ χ : QS X} (h : turn g ψ = turn g χ) : ψ = χ := by
  funext x
  have h1 : qu (g x) * ψ x = qu (g x) * χ x := congrFun h x
  have h2 := congrArg (fun v => star (qu (g x)) * v) h1
  simp only [← mul_assoc, Bg.star_qu_mul, one_mul] at h2
  exact h2

theorem turn_neg {X : Type} (g : X → SUN 2) (ψ : QS X) : turn g (-ψ) = -turn g ψ := by funext x; exact mul_neg _ _

variable {m : ℕ} {H : ℝ}

theorem Nr_unique (ht : t ≤ m) (ha : a ≤ m) (hl : l ≤ m) (h0 : 0 ≤ H) (hs : 2048 * m * (1 + log (1024 * m ^ 2)) * H ≤ 1) {u : Lk (BX t a l)} (h : u ∈ Nr t a l H) (ψ χ : QS (BX t a l))
    (h1 : IsLow (bg t a l) u ψ) (h2 : IsLow (bg t a l) u χ) : χ = ψ ∨ χ = -ψ := by
  obtain ⟨g, hg⟩ := h
  rcases low_unique ht ha hl h0 hg hs (low_gact _ h1 g) (low_gact _ h2 g) with h3 | h3
  · exact Or.inl (turn_inj g h3)
  · exact Or.inr (turn_inj g (by rw [h3, turn_neg]))

/-- There the lowest wave has no zero. -/
theorem Nr_ne (ht : t ≤ m) (ha : a ≤ m) (hl : l ≤ m) (h0 : 0 ≤ H) (hs : 2048 * m * (1 + log (1024 * m ^ 2)) * H ≤ 1) {u : Lk (BX t a l)} (h : u ∈ Nr t a l H) {ψ : QS (BX t a l)}
    (h1 : IsLow (bg t a l) u ψ) (x : BX t a l) : ψ x ≠ 0 := fun hx => by
  obtain ⟨g, hg⟩ := h
  obtain ⟨c, φ, hc, h2, _, h3⟩ := low_split ht ha hl h0 hg hs (low_gact _ h1 g)
  have h4 : c • (((1 : ℝ) : ℍ[ℝ]) + φ x) = 0 := by
    have := (congrFun h2 x).symm
    have e : turn g ψ x = 0 := by show qu (g x) * ψ x = 0; rw [hx, mul_zero]
    rw [e] at this; exact this
  have h5 := (smul_eq_zero.1 h4).resolve_left hc
  rw [Quaternion.coe_one] at h5
  have h6 := norm_le_pi_norm φ x
  rw [show φ x = -1 from (neg_eq_of_add_eq_zero_right h5).symm, norm_neg, norm_one] at h6
  linarith

theorem nrm_qu_mul (g : SUN 2) (y : ℍ[ℝ]) : nrm (qu g * y) = qu g * nrm y := by
  unfold nrm; rw [norm_mul, norm_qu, one_mul, mul_smul_comm]

/-- **The frame of the lowest wave, as one measurable function of the field.** It turns with the field, up to one sign for the whole box. -/
theorem exists_frame (ht : t ≤ m) (ha : a ≤ m) (hl : l ≤ m) (h0 : 0 ≤ H) (hs : 2048 * m * (1 + log (1024 * m ^ 2)) * H ≤ 1) :
    ∃ Γ : Lk (BX t a l) → BX t a l → SUN 2, Measurable Γ ∧ ∀ u ∈ Nr t a l H, (∃ ψ, IsLow (bg t a l) u ψ ∧ ∀ x, qu (Γ u x) = nrm (ψ x)) ∧
      ∀ g : BX t a l → SUN 2, (Γ ((bg t a l).gact g u) = fun x => g x * Γ u x) ∨ Γ ((bg t a l).gact g u) = fun x => negOne * (g x * Γ u x) := by
  obtain ⟨Ψ, hΨ, hlow⟩ := exists_measurable_low (bg t a l) (isClosed_Nr (t := t) (a := a) (l := l) H).measurableSet fun u hu => Nr_unique ht ha hl h0 hs hu
  have hq : ∀ u ∈ Nr t a l H, ∀ x, qu (Bg.rtS (Ψ u) x) = nrm (Ψ u x) := fun u hu x => qu_rt' (Nr_ne ht ha hl h0 hs hu (hlow u hu) x)
  refine ⟨fun u => Bg.rtS (Ψ u), Bg.measurable_rtS.comp hΨ, fun u hu => ⟨⟨Ψ u, hlow u hu, hq u hu⟩, fun g => ?_⟩⟩
  have hu' := Nr_gact g hu
  rcases Nr_unique ht ha hl h0 hs hu' _ _ (low_gact _ (hlow u hu) g) (hlow _ hu') with h | h
  · refine Or.inl (funext fun x => qu_injective ?_)
    rw [hq _ hu', h, qu_mul, hq u hu]; exact nrm_qu_mul _ _
  · refine Or.inr (funext fun x => qu_injective ?_)
    rw [hq _ hu', h, qu_negOne_mul, qu_mul, hq u hu]
    show nrm (-(qu (g x) * Ψ u x)) = _
    rw [nrm_neg, nrm_qu_mul]

/-- **The gauge of the twisted box fixed exactly by the lowest wave**, near the orbit of the flat field, for every even weight: no determinant and no copies. -/
theorem near_box (β : ℝ) (ht : t ≤ m) (ha : a ≤ m) (hl : l ≤ m) (h0 : 0 ≤ H) (hs : 2048 * m * (1 + log (1024 * m ^ 2)) * H ≤ 1) :
    ∃ Γ : Lk (BX t a l) → BX t a l → SUN 2, Measurable Γ ∧ (∀ u ∈ Nr t a l H, ∃ ψ, IsLow (bg t a l) u ψ ∧ ∀ x, qu (Γ u x) = nrm (ψ x)) ∧
      ∀ W : (BX t a l → SUN 2) → ℝ≥0∞, Measurable W → (∀ k, W (fun x => negOne * k x) = W k) →
        ∫⁻ u in Nr t a l H, ENNReal.ofReal (Real.exp (-(β * (bg t a l).act u))) * W (Γ u) ∂lkHaar (BX t a l) =
          (∫⁻ g, W g ∂siteHaar (BX t a l)) * ∫⁻ u in Nr t a l H, ENNReal.ofReal (Real.exp (-(β * (bg t a l).act u))) ∂lkHaar (BX t a l) := by
  obtain ⟨Γ, hΓ, h⟩ := exists_frame (t := t) (a := a) (l := l) ht ha hl h0 hs
  refine ⟨Γ, hΓ, fun u hu => (h u hu).1, fun W hW he => ?_⟩
  refine set_frame (bg t a l) β (isClosed_Nr H).measurableSet (fun g u => Nr_iff g u) hΓ hW fun g u hu => ?_
  rcases (h u hu).2 g with h1 | h1
  · rw [h1]
  · rw [h1]; exact he _

end box

end RH.BetterGauge

end

#print axioms RH.BetterGauge.exists_measurable_low
#print axioms RH.BetterGauge.exists_frame
#print axioms RH.BetterGauge.near_box
