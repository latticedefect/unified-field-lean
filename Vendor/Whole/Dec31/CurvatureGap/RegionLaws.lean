import Vendor.Whole.Dec29.GapToStrip.Su2
import Vendor.Whole.Dec29.GapToStrip.Forget
import Vendor.Whole.Dec31.CurvatureGap.Gap

/-!
# The one-link laws of a region of spatial links, and the decay of the factor of a turned link

The sites are a torus `Tor X e T` in four dimensions, the plaquettes are `trS`, the weight is Wilson's, `e^{x S}`; a region `J` of spatial
links is live and the rest is held at `σ` (`GapToStrip/Freeze.lean`, `Torus.lean`). `far e a j` is the distance of two links.

* `hol4`, `staple4`, `staples`: a plaquette as a function of one of its links is `F (g · s)` for every class function `F`, and the staple `s`
  moves by at most as much as the one link that is changed (`staple_lip` of `SlabFlips.lean`, on the four links `eP` of a plaquette).
* `regρ`, **`lipMoves_region`**, `row_region`: the one-link laws of a region with its held links written into the weight, and their row sums
  `14 τ s`: a spatial link has one other live link in each of two time plaquettes and three in each of four spatial ones.
* `turnW_slope`, `lipBound_near`, `mass_near`: turning a held link `a` puts the factor `turnW` (`Forget.lean`) on the weight; it has a slope in at
  most `24` links, all within `1` of `a`.
* **`region_decay`**: so the mean of `turnW` over the live links nearer to `a` than `n` moves by at most a constant times `s^{−n}` with the live
  links further out (`lip_decay`).

**The held links near `a`.** They are the same on both sides of the comparison, so they are written into the weight (`regρ`) and the one-link
laws do not move with them (`regC`). Counted as a boundary they would stand next to `a` with a small weight and the decay would be lost.

Not here: the mixing itself (`Mix.lean`) and the zeros of the partition function (`MixStrip.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CurvatureGap

open MeasureTheory StatementsV3 Function Finset RH.GapToStrip RH.GapStrip RH.OneBox RH.SpectralWeight RH.TransferOperator RH.HurwitzGauge

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-! ## A plaquette as a function of one of its links -/

section staples

variable {N : ℕ}

/-- The holonomy round four links. -/
def hol4 {I : Type*} (e : Fin 4 → I) (z : I → SUN N) : SUN N := z (e 0) * z (e 1) * (z (e 2))⁻¹ * (z (e 3))⁻¹

/-- A class function that does not see the orientation. -/
structure ClassInv (F : SUN N → ℝ) : Prop where
  comm : ∀ a b, F (a * b) = F (b * a)
  inv : ∀ a, F a⁻¹ = F a

theorem classInv_w (ω : PlaqWeight N) : ClassInv ω.w := ⟨fun a b => w_comm ω a b, ω.inv⟩

theorem classInv_plaq (N : ℕ) : ClassInv (plaq N) :=
  ⟨fun a b => by rw [← plaq_conj N a (b * a)]; congr 1; group, plaq_inv N⟩

theorem gd_mul_le' (a b a' b' : SUN N) : gd (a * b) (a' * b') ≤ gd a a' + gd b b' :=
  (gd_triangle _ (a' * b) _).trans (by rw [gd_mul_right, gd_mul_left])

theorem gd_mul3_le' (a b c a' b' c' : SUN N) : gd (a * b * c) (a' * b' * c') ≤ gd a a' + gd b b' + gd c c' :=
  (gd_mul_le' _ _ _ _).trans (add_le_add_left (gd_mul_le' _ _ _ _) _)

/-- Three different links, of which at most one is the link `j` that moves. -/
theorem gd_three' {I : Type*} [DecidableEq I] {e : Fin 4 → I} (he : Injective e) {j : I} {z z' : I → SUN N} (h : ∀ k, k ≠ j → z k = z' k)
    {m₁ m₂ m₃ : Fin 4} (h12 : m₁ ≠ m₂) (h13 : m₁ ≠ m₃) (h23 : m₂ ≠ m₃) :
    gd (z (e m₁)) (z' (e m₁)) + gd (z (e m₂)) (z' (e m₂)) + gd (z (e m₃)) (z' (e m₃)) ≤ gd (z j) (z' j) := by
  have h0 : ∀ m, e m ≠ j → gd (z (e m)) (z' (e m)) = 0 := fun m hm => by rw [h _ hm, gd_self]
  have hj := gd_nonneg (z j) (z' j)
  by_cases c1 : e m₁ = j
  · rw [h0 m₂ fun h' => h12 (he (c1.trans h'.symm)), h0 m₃ fun h' => h13 (he (c1.trans h'.symm)), c1]; linarith
  · by_cases c2 : e m₂ = j
    · rw [h0 m₁ c1, h0 m₃ fun h' => h23 (he (c2.trans h'.symm)), c2]; linarith
    · by_cases c3 : e m₃ = j
      · rw [h0 m₁ c1, h0 m₂ c2, c3]; linarith
      · rw [h0 m₁ c1, h0 m₂ c2, h0 m₃ c3]; linarith

/-- **A plaquette through a link is `F (g · s)`, and `s` moves by at most as much as the one link that is changed.** -/
theorem staple4 {I : Type*} [DecidableEq I] {e : Fin 4 → I} (he : Injective e) (k : Fin 4) :
    ∃ s : (I → SUN N) → SUN N, (∀ F : SUN N → ℝ, ClassInv F → ∀ z g, F (hol4 e (update z (e k) g)) = F (g * s z)) ∧
      (∀ z z', (∀ m, m ≠ k → z (e m) = z' (e m)) → s z = s z') ∧
        ∀ (j : I) (z z' : I → SUN N), (∀ i, i ≠ j → z i = z' i) → gd (s z) (s z') ≤ gd (z j) (z' j) := by
  have hu : ∀ (z : I → SUN N) (g : SUN N) (m : Fin 4), m ≠ k → update z (e k) g (e m) = z (e m) := fun z g m hm =>
    update_of_ne (fun h => hm (he h)) _ _
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · refine ⟨fun z => z (e 1) * (z (e 2))⁻¹ * (z (e 3))⁻¹, fun F hF z g => ?_, fun z z' h => ?_, fun j z z' h => ?_⟩
    · unfold hol4
      rw [update_self, hu z g 1 (by decide), hu z g 2 (by decide), hu z g 3 (by decide)]
      simp only [mul_assoc]
    · simp only [h 1 (by decide), h 2 (by decide), h 3 (by decide)]
    · refine (gd_mul3_le' _ _ _ _ _ _).trans ?_
      rw [gd_inv, gd_inv]
      exact gd_three' he h (by decide) (by decide) (by decide)
  · refine ⟨fun z => (z (e 2))⁻¹ * (z (e 3))⁻¹ * z (e 0), fun F hF z g => ?_, fun z z' h => ?_, fun j z z' h => ?_⟩
    · unfold hol4
      rw [update_self, hu z g 0 (by decide), hu z g 2 (by decide), hu z g 3 (by decide), mul_assoc, mul_assoc, hF.comm]
      simp only [mul_assoc]
    · simp only [h 0 (by decide), h 2 (by decide), h 3 (by decide)]
    · refine (gd_mul3_le' _ _ _ _ _ _).trans ?_
      rw [gd_inv, gd_inv]
      exact gd_three' he h (by decide) (by decide) (by decide)
  · refine ⟨fun z => (z (e 1))⁻¹ * (z (e 0))⁻¹ * z (e 3), fun F hF z g => ?_, fun z z' h => ?_, fun j z z' h => ?_⟩
    · unfold hol4
      rw [update_self, hu z g 0 (by decide), hu z g 1 (by decide), hu z g 3 (by decide), ← hF.inv,
        show (z (e 0) * z (e 1) * g⁻¹ * (z (e 3))⁻¹)⁻¹ = z (e 3) * (g * ((z (e 1))⁻¹ * (z (e 0))⁻¹)) by group, hF.comm]
      simp only [mul_assoc]
    · simp only [h 0 (by decide), h 1 (by decide), h 3 (by decide)]
    · refine (gd_mul3_le' _ _ _ _ _ _).trans ?_
      rw [gd_inv, gd_inv]
      exact gd_three' he h (by decide) (by decide) (by decide)
  · refine ⟨fun z => z (e 2) * (z (e 1))⁻¹ * (z (e 0))⁻¹, fun F hF z g => ?_, fun z z' h => ?_, fun j z z' h => ?_⟩
    · unfold hol4
      rw [update_self, hu z g 0 (by decide), hu z g 1 (by decide), hu z g 2 (by decide), ← hF.inv]
      congr 1; group
    · simp only [h 0 (by decide), h 1 (by decide), h 2 (by decide)]
    · refine (gd_mul3_le' _ _ _ _ _ _).trans ?_
      rw [gd_inv, gd_inv]
      exact gd_three' he h (by decide) (by decide) (by decide)

/-- `1 − Re Tr/N` has slope at most `1` in a link. -/
theorem plaq_slope (hN : 1 ≤ N) (a b s : SUN N) : |plaq N (a * s) - plaq N (b * s)| ≤ gd a b := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have h1 := abs_re_trace_sub_le s a b
  have h2 : Real.sqrt N ≤ N := Real.sqrt_le_iff.2 ⟨hN0.le, by nlinarith⟩
  rw [(classInv_plaq N).comm a s, (classInv_plaq N).comm b s]
  have e : plaq N (s * a) - plaq N (s * b) = -((((s : Mat N) * a).trace.re - ((s : Mat N) * b).trace.re) / N) := by
    unfold plaq; rw [Submonoid.coe_mul, Submonoid.coe_mul]; ring
  rw [e, abs_neg, abs_div, abs_of_pos hN0, div_le_iff₀ hN0, mul_comm]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (gd_nonneg a b))

end staples

/-! ## The one-link laws of a region -/

section region

variable {N : ℕ} {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X] {e : Fin 4 → X} {T : ℕ}

theorem trS_hol (p : X × Pl) (ω : X × Fin 4 → SUN N) : trS (shA e) N p ω = 1 - plaq N (hol4 (eP e p) ω) := by
  obtain ⟨h0, h1, h2, h3⟩ := eP_eq (e := e) p
  unfold trS plaq4 hol4
  rw [h0, h1, h2, h3]; rfl

/-- What the staples of a link do. -/
def IsStaple (e : Fin 4 → X) (i : X × Fin 4) (s : X × Pl → (X × Fin 4 → SUN N) → SUN N) : Prop :=
  ∀ p, i ∈ lkS (shA e) p → (∀ F : SUN N → ℝ, ClassInv F → ∀ z g, F (hol4 (eP e p) (update z i g)) = F (g * s p z)) ∧
    ∀ (j : X × Fin 4) (z z' : X × Fin 4 → SUN N), (∀ k, k ≠ j → z k = z' k) →
      gd (s p z) (s p z') ≤ if j ∈ lkS (shA e) p then gd (z j) (z' j) else 0

theorem staples (N : ℕ) (hT : Tor X e T) (i : X × Fin 4) : ∃ s : X × Pl → (X × Fin 4 → SUN N) → SUN N, IsStaple e i s := by
  have h : ∀ p : X × Pl, ∃ s : (X × Fin 4 → SUN N) → SUN N, i ∈ lkS (shA e) p →
      (∀ F : SUN N → ℝ, ClassInv F → ∀ z g, F (hol4 (eP e p) (update z i g)) = F (g * s z)) ∧
        ∀ (j : X × Fin 4) (z z' : X × Fin 4 → SUN N), (∀ k, k ≠ j → z k = z' k) →
          gd (s z) (s z') ≤ if j ∈ lkS (shA e) p then gd (z j) (z' j) else 0 := fun p => by
    by_cases hp : i ∈ lkS (shA e) p
    · obtain ⟨k, rfl⟩ := mem_lk.1 hp
      obtain ⟨s, h1, h2, h3⟩ := staple4 (N := N) (eP_injective hT p) k
      refine ⟨s, fun _ => ⟨h1, fun j z z' hzz => ?_⟩⟩
      split_ifs with hj
      · exact h3 j z z' hzz
      · rw [h2 z z' fun m _ => hzz _ fun h' => hj (mem_lk.2 ⟨m, h'⟩), gd_self]
    · exact ⟨fun _ => 1, fun h => absurd h hp⟩
  choose s hs using h
  exact ⟨s, hs⟩

/-- The weight as a function of one link: a constant times the plaquettes through it. -/
theorem weight_link {x : ℝ} (hx : 0 ≤ x) {i : X × Fin 4} {s : X × Pl → (X × Fin 4 → SUN N) → SUN N} (hs : IsStaple e i s)
    (y : X × Fin 4 → SUN N) : ∃ A : ℝ, 0 < A ∧ ∀ g, Real.exp (x * Sf (trS (shA e) N) (update y i g)) =
      A * ∏ p ∈ univ.filter (fun p => i ∈ lkS (shA e) p), (wilson N hx).w (g * s p y) := by
  have act := act_trS (e := e) N
  refine ⟨Real.exp (x * ∑ p ∈ univ.filter (fun p => ¬ i ∈ lkS (shA e) p), trS (shA e) N p y) *
    ∏ _p ∈ univ.filter (fun p => i ∈ lkS (shA e) p), Real.exp x, mul_pos (Real.exp_pos _) (prod_pos fun _ _ => Real.exp_pos _), fun g => ?_⟩
  have e1 : Sf (trS (shA e) N) (update y i g) = ∑ p ∈ univ.filter (fun p => ¬ i ∈ lkS (shA e) p), trS (shA e) N p y +
      ∑ p ∈ univ.filter (fun p => i ∈ lkS (shA e) p), trS (shA e) N p (update y i g) := by
    unfold Sf
    rw [← sum_filter_add_sum_filter_not univ (fun p => i ∈ lkS (shA e) p), add_comm]
    refine congrArg₂ (· + ·) (sum_congr rfl fun p hp => ?_) rfl
    exact act.dep p fun j hj => update_of_ne (show j ≠ i from fun h => (mem_filter.1 hp).2 (h ▸ (Finset.mem_coe.1 hj))) _ _
  have e2 : Real.exp (x * ∑ p ∈ univ.filter (fun p => i ∈ lkS (shA e) p), trS (shA e) N p (update y i g)) =
      ∏ p ∈ univ.filter (fun p => i ∈ lkS (shA e) p), Real.exp x * (wilson N hx).w (g * s p y) := by
    rw [mul_sum, Real.exp_sum]
    refine prod_congr rfl fun p hp => ?_
    rw [trS_hol, ← (hs p (mem_filter.1 hp).2).1 _ (classInv_w (wilson N hx)) y g]
    show _ = Real.exp x * Real.exp (-(x * plaq N _))
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, mul_add, Real.exp_add, e2, prod_mul_distrib, mul_assoc]

/-- **The weight of a region with the held links written in**: it does not depend on `z` off `J`. -/
def regρ (e : Fin 4 → X) (J : Finset (X × Fin 4)) (σ : X × Fin 4 → SUN N) (x : ℝ) (z : X × Fin 4 → SUN N) : ℝ :=
  Real.exp (x * Sf (trS (shA e) N) (ov J σ z))

theorem continuous_regρ (J : Finset (X × Fin 4)) (σ : X × Fin 4 → SUN N) (x : ℝ) : Continuous (regρ e J σ x) :=
  Real.continuous_exp.comp (continuous_const.mul ((cont_Sf (act_trS (e := e) N)).comp (continuous_ov J σ)))

/-- The influences in a region: `τ` for each common plaquette of two live links, nothing from a held link. -/
def regC (e : Fin 4 → X) (τ : ℝ) (J : Finset (X × Fin 4)) (i j : X × Fin 4) : ℝ :=
  if j ∈ J ∧ j ≠ i then τ * (univ.filter fun p => i ∈ lkS (shA e) p ∧ j ∈ lkS (shA e) p).card else 0

theorem regC_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (J : Finset (X × Fin 4)) (i j : X × Fin 4) : 0 ≤ regC e τ J i j := by
  unfold regC; split_ifs <;> positivity

/-- **The one-link laws of a region.** -/
theorem lipMoves_region (hT : Tor X e T) {x : ℝ} (hx : 0 ≤ x) {τ : ℝ} (hτ : LipInfl (wilson N hx) τ) {J₀ J : Finset (X × Fin 4)}
    (h0 : J₀ ⊆ J) (σ : X × Fin 4 → SUN N) : LipMoves (regρ e J σ x) J₀ (regC e τ J) := by
  intro i hi j hj z z' hzz φ d hd hφ
  obtain ⟨s, hs⟩ := staples N hT i
  obtain ⟨A, hA, hA'⟩ := weight_link hx hs (ov J σ z)
  obtain ⟨B, hB, hB'⟩ := weight_link hx hs (ov J σ z')
  unfold regρ
  simp only [ov_update σ _ (h0 hi), hA', hB']
  rw [mean_const_mul _ _ _ hA.ne', mean_const_mul _ _ _ hB.ne']
  have h1 : OneInfl (wilson N hx) φ (τ * d) := fun l hl a b => hτ.2 l hl a b φ d hd hφ
  refine (h1.many (card_through (shA e) (fun μ => shA_injective μ) i) (fun p => s p (ov J σ z)) fun p => s p (ov J σ z')).trans ?_
  have hy : ∀ k, k ≠ j → ov J σ z k = ov J σ z' k := fun k hk => by unfold ov; rw [hzz k hk]
  have h2 : ∑ p ∈ univ.filter (fun p => i ∈ lkS (shA e) p), gd (s p (ov J σ z)) (s p (ov J σ z')) ≤
      (univ.filter fun p => i ∈ lkS (shA e) p ∧ j ∈ lkS (shA e) p).card * gd (ov J σ z j) (ov J σ z' j) := by
    refine (sum_le_sum fun p hp => (hs p (mem_filter.1 hp).2).2 j _ _ hy).trans (le_of_eq ?_)
    rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg hτ.1 hd)).trans (le_of_eq ?_)
  unfold regC
  by_cases hjJ : j ∈ J
  · rw [if_pos ⟨hjJ, hj⟩]
    have e1 : ov J σ z j = z j := if_pos hjJ
    have e2 : ov J σ z' j = z' j := if_pos hjJ
    rw [e1, e2]; ring
  · rw [if_neg fun h => hjJ h.1]
    have e1 : ov J σ z j = ov J σ z' j := by unfold ov; rw [if_neg hjJ, if_neg hjJ]
    rw [e1, gd_self]; ring

/-- The other live links of a plaquette: one if it runs in time, three if not. -/
theorem card_partners {J : Finset (X × Fin 4)} (hJ : J ⊆ spat X) {i : X × Fin 4} (hi : i ∈ J) {p : X × Pl}
    (hp : i ∈ lkS (shA e) p) : (univ.filter fun j => (j ∈ J ∧ j ≠ i) ∧ j ∈ lkS (shA e) p).card ≤ if p.2.1.1 = 0 then 1 else 3 := by
  have h1 : (univ.filter fun j => (j ∈ J ∧ j ≠ i) ∧ j ∈ lkS (shA e) p) ⊆ (lkS (shA e) p ∩ J).erase i := fun j hj => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := (mem_filter.1 hj).2
    exact mem_erase.2 ⟨h2, mem_inter.2 ⟨h3, h1⟩⟩
  have h2 := card_le_card h1
  have h3 := card_erase_add_one (mem_inter.2 ⟨hp, hi⟩)
  split_ifs with h0
  · have h4 : lkS (shA e) p ∩ J ⊆ ({1, 3} : Finset (Fin 4)).image (eP e p) := fun j hj => by
      obtain ⟨h5, h6⟩ := mem_inter.1 hj
      obtain ⟨k, rfl⟩ := mem_lk.1 h5
      exact mem_image_of_mem _ (time_slots p.2 k h0 (mem_filter.1 (hJ h6)).2)
    have h5 := (card_le_card h4).trans card_image_le
    have h6 : ({1, 3} : Finset (Fin 4)).card = 2 := by decide
    omega
  · have h4 := (card_le_card (inter_subset_left (s₁ := lkS (shA e) p) (s₂ := J))).trans (card_lkS (shA e) p)
    omega

/-- **Two and twelve**: a spatial link lies in at most two plaquettes with time and four without. -/
theorem count_fourteen {i : X × Fin 4} (hi : i ∈ spat X) :
    ∑ p ∈ univ.filter (fun p => i ∈ lkS (shA e) p), (if p.2.1.1 = 0 then (1 : ℝ) else 3) ≤ 14 := by
  have hρ : i.2 ≠ 0 := (mem_filter.1 hi).2
  obtain ⟨h1, h2⟩ := planes_time i.2 hρ
  have c1 := card_through_in (e := e) (fun q : Pl => q.1.1 = 0) i
  have c2 := card_through_in (e := e) (fun q : Pl => q.1.1 ≠ 0) i
  rw [h1] at c1
  rw [h2] at c2
  rw [sum_ite, filter_filter, filter_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have c1' : ((univ.filter fun p : X × Pl => i ∈ lkS (shA e) p ∧ p.2.1.1 = 0).card : ℝ) ≤ 2 := by exact_mod_cast c1
  have c2' : ((univ.filter fun p : X × Pl => i ∈ lkS (shA e) p ∧ ¬ p.2.1.1 = 0).card : ℝ) ≤ 4 := by exact_mod_cast c2
  linarith

/-- **The row sums of a region**: `14 τ s`, where `s` bounds the weight of a neighbour. -/
theorem row_region {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) {J : Finset (X × Fin 4)} (hJ : J ⊆ spat X)
    {w : X × Fin 4 → ℝ} {i : X × Fin 4} (hw : 0 ≤ w i) (hi : i ∈ J)
    (hst : ∀ p, i ∈ lkS (shA e) p → ∀ j ∈ J, j ∈ lkS (shA e) p → w j ≤ s * w i) :
    ∑ j, regC e τ J i j * w j ≤ τ * (14 * s) * w i := by
  have hsw : 0 ≤ s * w i := mul_nonneg hs hw
  have e1 : ∀ j, regC e τ J i j * w j =
      τ * ∑ p ∈ univ.filter (fun p => i ∈ lkS (shA e) p), if (j ∈ J ∧ j ≠ i) ∧ j ∈ lkS (shA e) p then w j else 0 := fun j => by
    unfold regC
    by_cases h : j ∈ J ∧ j ≠ i
    · rw [if_pos h, mul_assoc]
      congr 1
      rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul]
      congr 3
      exact filter_congr fun p _ => by simp only [h.1, h.2, ne_eq, not_false_eq_true, true_and]
    · simp only [h, false_and, if_false, sum_const_zero, mul_zero, zero_mul]
  simp only [e1]
  rw [← mul_sum, sum_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hτ
  calc _ ≤ ∑ p ∈ univ.filter (fun p => i ∈ lkS (shA e) p), (if p.2.1.1 = 0 then (1 : ℝ) else 3) * (s * w i) := sum_le_sum fun p hp => by
        have hp' := (mem_filter.1 hp).2
        rw [← sum_filter]
        have h1 : ((univ.filter fun j => (j ∈ J ∧ j ≠ i) ∧ j ∈ lkS (shA e) p).card : ℝ) ≤ if p.2.1.1 = 0 then (1 : ℝ) else 3 := by
          have := card_partners hJ hi hp'
          split_ifs with h0
          · rw [if_pos h0] at this; exact_mod_cast this
          · rw [if_neg h0] at this; exact_mod_cast this
        refine (sum_le_card_nsmul _ _ (s * w i) fun j hj => ?_).trans ?_
        · obtain ⟨⟨h2, -⟩, h3⟩ := (mem_filter.1 hj).2
          exact hst p hp' j h2 h3
        · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right h1 hsw
    _ = (∑ p ∈ univ.filter (fun p => i ∈ lkS (shA e) p), if p.2.1.1 = 0 then (1 : ℝ) else 3) * (s * w i) := (sum_mul _ _ _).symm
    _ ≤ 14 * (s * w i) := mul_le_mul_of_nonneg_right (count_fourteen (hJ hi)) hsw
    _ = _ := by ring

/-! ## The factor of a turned link -/

theorem trS_slope (hN : 1 ≤ N) (hT : Tor X e T) (p : X × Pl) {j : X × Fin 4} {z z' : X × Fin 4 → SUN N} (hzz : ∀ k, k ≠ j → z k = z' k) :
    |trS (shA e) N p z - trS (shA e) N p z'| ≤ if j ∈ lkS (shA e) p then gd (z j) (z' j) else 0 := by
  split_ifs with hj
  · obtain ⟨s, hs⟩ := staples N hT j
    have h1 := (hs p hj).1 _ (classInv_plaq N) z
    have e1 : z = update z j (z j) := (update_eq_self j z).symm
    have e2 : z' = update z j (z' j) := by
      funext k
      by_cases hk : k = j
      · subst hk; simp
      · rw [update_of_ne hk, hzz k hk]
    have a1 := h1 (z j)
    have a2 := h1 (z' j)
    rw [← e1] at a1
    rw [← e2] at a2
    rw [trS_hol, trS_hol, a1, a2, sub_sub_sub_cancel_left, abs_sub_comm]
    exact plaq_slope hN _ _ _
  · rw [(act_trS (e := e) N).dep p (x := z) (y := z') fun k hk => hzz k fun h => hj (h ▸ (Finset.mem_coe.1 hk)), sub_self, abs_zero]

theorem Sf_slope (hN : 1 ≤ N) (hT : Tor X e T) {j : X × Fin 4} {z z' : X × Fin 4 → SUN N} (hzz : ∀ k, k ≠ j → z k = z' k) :
    |Sf (trS (shA e) N) z - Sf (trS (shA e) N) z'| ≤ 6 * gd (z j) (z' j) := by
  unfold Sf
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ => trS_slope hN hT p hzz).trans ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (gd_nonneg _ _)
  exact_mod_cast card_through (shA e) (fun μ => shA_injective μ) j

theorem abs_exp_sub_le {u v M : ℝ} (hu : u ≤ M) (hv : v ≤ M) : |Real.exp u - Real.exp v| ≤ Real.exp M * |u - v| := by
  have key : ∀ {u v : ℝ}, u ≤ M → v ≤ u → |Real.exp u - Real.exp v| ≤ Real.exp M * |u - v| := fun {u v} hu h => by
    have h1 := Real.add_one_le_exp (v - u)
    have h2 : Real.exp v = Real.exp u * Real.exp (v - u) := by rw [← Real.exp_add]; congr 1; ring
    have h3 := Real.exp_pos u
    have h4 : Real.exp u ≤ Real.exp M := Real.exp_le_exp.2 hu
    rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    calc _ ≤ Real.exp u * (u - v) := by rw [h2]; nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (sub_nonneg.2 h)
  rcases le_total v u with h | h
  · exact key hu h
  · rw [abs_sub_comm, abs_sub_comm u]; exact key hv h

/-- The slope of the factor that a turned link puts on the weight. -/
def slopeK (x : ℝ) : ℝ := Real.exp (12 * x) * (12 * x)

theorem slopeK_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ slopeK x := mul_nonneg (Real.exp_pos _).le (by linarith)

theorem turnW_bounds {x : ℝ} (hx : 0 ≤ x) (a : X × Fin 4) (v : SUN N) (ω : X × Fin 4 → SUN N) :
    (Real.exp (12 * x))⁻¹ ≤ turnW (trS (shA e) N) x a v ω ∧ turnW (trS (shA e) N) x a v ω ≤ Real.exp (12 * x) := by
  have h := abs_le.1 (Sf_turn (act_trS (e := e) N) (card_through (shA e) fun μ => shA_injective μ) ω a v)
  push_cast at h
  rw [← Real.exp_neg]
  exact ⟨Real.exp_le_exp.2 (by nlinarith [h.1]), Real.exp_le_exp.2 (by nlinarith [h.2])⟩

theorem turnW_slope (hN : 1 ≤ N) (hT : Tor X e T) {x : ℝ} (hx : 0 ≤ x) {a j : X × Fin 4} (hja : j ≠ a) (v : SUN N)
    {z z' : X × Fin 4 → SUN N} (hzz : ∀ k, k ≠ j → z k = z' k) :
    |turnW (trS (shA e) N) x a v z - turnW (trS (shA e) N) x a v z'| ≤ slopeK x * gd (z j) (z' j) := by
  have hb : ∀ ω : X × Fin 4 → SUN N, x * (Sf (trS (shA e) N) (update ω a v) - Sf (trS (shA e) N) ω) ≤ 12 * x := fun ω =>
    Real.exp_le_exp.1 (turnW_bounds hx a v ω).2
  have h1 := Sf_slope hN hT hzz
  have h2 := Sf_slope hN hT (j := j) (z := update z a v) (z' := update z' a v) fun k hk => by
    by_cases hka : k = a
    · subst hka; simp
    · rw [update_of_ne hka, update_of_ne hka, hzz k hk]
  rw [update_of_ne hja, update_of_ne hja] at h2
  refine (abs_exp_sub_le (hb z) (hb z')).trans ?_
  unfold slopeK
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← mul_sub, abs_mul, abs_of_nonneg hx]
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 h2
  have h5 : |Sf (trS (shA e) N) (update z a v) - Sf (trS (shA e) N) z - (Sf (trS (shA e) N) (update z' a v) - Sf (trS (shA e) N) z')| ≤
      12 * gd (z j) (z' j) := by
    rw [abs_le]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  calc _ ≤ x * (12 * gd (z j) (z' j)) := mul_le_mul_of_nonneg_left h5 hx
    _ = _ := by ring

/-- The slopes of the factor of `a` with the held links written in: live links that share a plaquette with `a`. -/
def nearK (e : Fin 4 → X) (J : Finset (X × Fin 4)) (a : X × Fin 4) (K : ℝ) (j : X × Fin 4) : ℝ :=
  if j ∈ J ∧ ∃ p, j ∈ lkS (shA e) p ∧ a ∈ lkS (shA e) p then K else 0

theorem lipBound_near (hN : 1 ≤ N) (hT : Tor X e T) {x : ℝ} (hx : 0 ≤ x) {J : Finset (X × Fin 4)} {a : X × Fin 4} (ha : a ∉ J)
    (σ : X × Fin 4 → SUN N) (v : SUN N) :
    LipBound (fun z => turnW (trS (shA e) N) x a v (ov J σ z)) (nearK e J a (slopeK x)) := by
  intro j z z' hzz
  show |turnW (trS (shA e) N) x a v (ov J σ z) - turnW (trS (shA e) N) x a v (ov J σ z')| ≤ _
  have hy : ∀ k, k ≠ j → ov J σ z k = ov J σ z' k := fun k hk => by unfold ov; rw [hzz k hk]
  unfold nearK
  by_cases hj : j ∈ J
  · have e1 : ov J σ z j = z j := if_pos hj
    have e2 : ov J σ z' j = z' j := if_pos hj
    have hja : j ≠ a := fun h => ha (h ▸ hj)
    split_ifs with h
    · have := turnW_slope hN hT hx hja v hy
      rwa [e1, e2] at this
    · have h' : ∀ p, a ∈ lkS (shA e) p → j ∉ lkS (shA e) p := fun p h1 h2 => h ⟨hj, p, h2, h1⟩
      have e3 : ov J σ z' = update (ov J σ z) j (ov J σ z' j) := by
        funext k
        by_cases hk : k = j
        · subst hk; simp
        · rw [update_of_ne hk, hy k hk]
      rw [e3, turnW_free (act_trS (e := e) N) hja h' v, sub_self, abs_zero, zero_mul]
  · have e1 : ov J σ z = ov J σ z' := by
      funext k
      by_cases hk : k = j
      · subst hk; unfold ov; rw [if_neg hj, if_neg hj]
      · exact hy k hk
    rw [e1, sub_self, abs_zero, if_neg fun h => hj h.1, zero_mul]

/-- The weighted slopes: at most `24` links, each at distance at most `1`. -/
theorem mass_near {J : Finset (X × Fin 4)} {a : X × Fin 4} {K s : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) {w : X × Fin 4 → ℝ}
    (hw : ∀ j ∈ J, (∃ p, j ∈ lkS (shA e) p ∧ a ∈ lkS (shA e) p) → w j ≤ s) :
    SpectralWeight.mass w (nearK e J a K) ≤ 24 * (s * K) := by
  unfold SpectralWeight.mass nearK
  simp only [mul_ite, mul_zero]
  rw [← sum_filter]
  refine (sum_le_card_nsmul _ _ (s * K) fun j hj => ?_).trans ?_
  · obtain ⟨h1, h2⟩ := (mem_filter.1 hj).2
    exact mul_le_mul_of_nonneg_right (hw j h1 h2) hK
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hs hK)
    have h1 : (univ.filter fun j => j ∈ J ∧ ∃ p, j ∈ lkS (shA e) p ∧ a ∈ lkS (shA e) p) ⊆
        univ.filter fun j => ∃ p, j ∈ lkS (shA e) p ∧ a ∈ lkS (shA e) p := fun j hj =>
      mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2.2⟩
    exact_mod_cast (card_le_card h1).trans (card_near a)

theorem continuous_turnW (x : ℝ) (a : X × Fin 4) (v : SUN N) : Continuous (turnW (trS (shA e) N) x a v) :=
  Real.continuous_exp.comp (continuous_const.mul
    (((cont_Sf (act_trS (e := e) N)).comp (continuous_id.update a continuous_const)).sub (cont_Sf (act_trS (e := e) N))))

/-- The live links nearer to `a` than `n`. -/
def nearJ (e : Fin 4 → X) (J : Finset (X × Fin 4)) (a : X × Fin 4) (n : ℕ) : Finset (X × Fin 4) := J.filter fun j => GapToStrip.far e a j < n

/-- `s` to the distance from `a` on the live links; the held links get `sⁿ`. -/
def farW (e : Fin 4 → X) (J : Finset (X × Fin 4)) (a : X × Fin 4) (n : ℕ) (s : ℝ) (j : X × Fin 4) : ℝ :=
  if j ∈ J then s ^ GapToStrip.far e a j else s ^ n

/-- **The mean of the factor of `a` over the live links nearer than `n` hardly depends on the live links further out.** -/
theorem region_decay (hN : 1 ≤ N) (hT : Tor X e T) {x : ℝ} (hx : 0 ≤ x) {τ s : ℝ} (hτ : LipInfl (wilson N hx) τ) (hs : 1 ≤ s)
    (hα : τ * (14 * s) < 1) {J : Finset (X × Fin 4)} (hJ : J ⊆ spat X) {a : X × Fin 4} (ha : a ∉ J) (σ : X × Fin 4 → SUN N) (v : SUN N)
    (n : ℕ) (ω ω' : X × Fin 4 → SUN N) :
    |endMean (fun η => Real.exp (x * Sf (trS (shA e) N) η)) (nearJ e J a n) (ov J σ ω) (turnW (trS (shA e) N) x a v) -
      endMean (fun η => Real.exp (x * Sf (trS (shA e) N) η)) (nearJ e J a n) (ov J σ ω') (turnW (trS (shA e) N) x a v)| ≤
      2 * (2 * Real.sqrt N) * (24 * (s * slopeK x) / s ^ n) := by
  have hs0 : 0 < s := by linarith
  have h0 : nearJ e J a n ⊆ J := filter_subset _ _
  have e1 : ∀ ω : X × Fin 4 → SUN N, endMean (fun η => Real.exp (x * Sf (trS (shA e) N) η)) (nearJ e J a n) (ov J σ ω)
      (turnW (trS (shA e) N) x a v) =
        endMean (regρ e J σ x) (nearJ e J a n) ω fun z => turnW (trS (shA e) N) x a v (ov J σ z) := fun ω => by
    unfold endMean regρ
    simp only [ov_ov h0]
  rw [e1, e1]
  have hw0 : ∀ j, 0 ≤ farW e J a n s j := fun j => by unfold farW; split_ifs <;> positivity
  have hK := slopeK_nonneg hx
  refine (lip_decay (continuous_regρ J σ x) (fun _ => Real.exp_pos _) (lipMoves_region hT hx hτ h0 σ) (regC_nonneg hτ.1 J) (w := farW e J a n s)
    (fun j hj => ?_) (pow_pos hs0 n) (fun j hj => ?_) (mul_nonneg hτ.1 (by positivity)) hα (fun i hi => ?_)
    ((continuous_turnW x a v).comp (continuous_ov J σ)) (lipBound_near hN hT hx ha σ v)
    (fun k => by unfold nearK; split_ifs <;> [exact hK; exact le_rfl]) ω ω').trans ?_
  · unfold farW; rw [if_pos (h0 hj)]; exact one_le_pow₀ hs
  · unfold farW
    split_ifs with h
    · refine pow_le_pow_right₀ hs ?_
      by_contra hc
      exact hj (mem_filter.2 ⟨h, not_le.1 hc⟩)
    · exact le_rfl
  · refine row_region hτ.1 hs0.le hJ (hw0 i) (h0 hi) fun p hp j hj hjp => ?_
    unfold farW
    rw [if_pos hj, if_pos (h0 hi), ← pow_succ']
    exact pow_le_pow_right₀ hs (far_step hT a p hjp hp)
  · refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mass_near hK hs0.le fun j hj hp => ?_) (pow_pos hs0 n).le) (by positivity)
    obtain ⟨p, h1, h2⟩ := hp
    unfold farW
    rw [if_pos hj]
    calc _ ≤ s ^ 1 := pow_le_pow_right₀ hs (far_one hT p h2 h1)
      _ = s := pow_one s

end region

end RH.CurvatureGap

end

#print axioms RH.CurvatureGap.region_decay
