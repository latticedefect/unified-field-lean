import Vendor.Whole.Dec27.ColourOrbits.ColourKernel
import Vendor.Whole.Dec27.ColourOrbits.ColourCut
import Vendor.Whole.Dec27.ClosedLine.FullStep

/-!
# The lightest glueball of `SU(3)` weighs four quark links, with every plaquette in

Tom, 2026-12-27: "Do SU(3) next. Extend the orbit count and four-link mass to SU(3); weak coupling stays open".

`T` is the tree's transfer operator of the 4D `SU(N)` Wilson lattice, every plaquette in it. As in `RH.ClosedLine.FullStep` for `SU(2)`: every state above the vacuum pays `Λ u⁴` (`excited_le`), and the vacuum's share is paid on one box (`RH.OneBox.transfer_hasRatio_of_box`).

* `boxDefect_le`, `ratio_of_orbits`: for every `N` and every contraction `u` of one link.
* **`mass_four_links`**: for every `ε > 0` there are one `β₀` and one side `L₁`, the same for every `N ≥ 3`, so that for `0 < β ≤ β₀` and `L ≥ L₁` the gap `gapRate` of `T` lies between `(1 - ε)` and `(1 + ε)` times `orbitMass N β`, four quark links. **`mass_su3`** is `N = 3`.
* `ratio_floor`: from above, `orbitMass + 200 β`, for `0 < β ≤ 1/2` and every side `L ≥ 2`, by `ColourCut.lean`.
* **`glue_past`**: for `0 < β ≤ 1/2500`, `N ≥ 3`, `L ≥ 6`, every state above the vacuum is past extremal at the `q` of the quark's link, `|M| ≤ (4/5) a`.

**Triviality check.** The form of the proof is that of `SU(2)`. New are the two facts about one link of `SU(N)`, `one_quark` and `letter_quark`, and that nothing in the constants depends on `N`.

**What is not here.** Weak coupling. Colour above `β = 1/2` in the exact count: there only `orbit_all`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

-- An import makes these instances everywhere; `PrimeOrbits` is stated with the decidable ones.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.ColourOrbits

open Real MeasureTheory StatementsV3 RH.PrimeOrbits RH.TransferOperator RH.OneBox RH.ClassGaugeBridge RH.HurwitzGauge
open RH.ClosedLine.FullStep (PastBy pastBy_of_ratio)

variable {N : ℕ} [NeZero N] {β u : ℝ}

/-! ### Sizes -/

theorem mean_eq (N : ℕ) [NeZero N] (β : ℝ) : exp (-β) * Zq N β = ∫ g, exp (-(β * plaq N g)) ∂sunHaar N := by
  rw [Zq, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g => (exp_plaq β g).symm)

theorem mean_bounds (N : ℕ) [NeZero N] (hβ : 0 ≤ β) : exp (-(2 * β)) ≤ exp (-β) * Zq N β ∧ exp (-β) * Zq N β ≤ 1 := by
  have hi : Integrable (fun g : SUN N => exp (-(β * plaq N g))) (sunHaar N) := icr ((Real.continuous_exp.comp (continuous_const.mul (continuous_plaq N)).neg))
  rw [mean_eq]
  constructor
  · have h := integral_mono (integrable_const (exp (-(2 * β)))) hi fun g => exp_le_exp.2 (by nlinarith [RH.OneBox.plaq_le_two N g] : -(2 * β) ≤ -(β * plaq N g))
    simpa using h
  · have h := integral_mono hi (integrable_const (1 : ℝ)) fun g => Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (plaq_nonneg N g)))
    simpa using h

theorem top_le_one {L : ℕ} [NeZero L] (hβ : 0 ≤ β) : top N L β ≤ 1 := pow_le_one₀ (mul_pos (exp_pos _) (Zq_pos N β)).le (mean_bounds N hβ).2

/-- `quarkLink ≤ β/12`, for every number of colours from three on. -/
theorem quarkLink_small (hN : 3 ≤ N) (hβ : 0 ≤ β) (hb : β ≤ 1 / 2) : quarkLink N β ≤ β / 12 := by
  refine (quarkLink_le hN hβ hb).trans ?_
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg hβ (by nlinarith : (0 : ℝ) ≤ (N : ℝ) ^ 2 - 9)]

/-! ### One box -/

/-- **Of two eigenvectors of the full step the lower one pays four links.** -/
theorem eigen_low {L : ℕ} [NeZero L] (hL : 4 ≤ L) (hβ : 0 ≤ β) (h1u : One (sunHaar N) (wt N β) u) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {v w : L2 (sliceHaar N L)} {a b : ℝ} (hb : 0 < b) (hab : b ≤ a)
    (hv : kerOp (sliceHaar N L) (transferKernel N L β) v = a • v) (hw : kerOp (sliceHaar N L) (transferKernel N L β) w = b • w) (nv : ‖v‖ = 1) (nw : ‖w‖ = 1) (ho : inner ℝ v w = 0) :
    b ≤ top N L β * u ^ 4 := by
  obtain ⟨ω, hω, hω'⟩ := exists_continuous_eigen (sliceHaar N L) (transferKernel N L β) (hb.trans_le hab).ne' hv
  obtain ⟨f, hf, hf'⟩ := exists_continuous_eigen (sliceHaar N L) (transferKernel N L β) hb.ne' hw
  have sq : ∀ {g : C(SliceConfig N L, ℝ)} {u : L2 (sliceHaar N L)}, cls (sliceHaar N L) g = u → ‖u‖ = 1 → 0 < ∫ U, g U ^ 2 ∂sliceHaar N L := fun {g u} h1 h2 => by
    have h3 : inner ℝ (cls (sliceHaar N L) g) (cls (sliceHaar N L) g) = (1 : ℝ) := by rw [h1, real_inner_self_eq_norm_sq, h2, one_pow]
    rw [inner_cls] at h3
    simp only [pow_two]; rw [h3]; exact one_pos
  refine excited_le hL hβ h1u hu0 hu1 hb hab hω' hf' ?_ (sq hω nv) (sq hf nw)
  rw [← inner_cls, hω, hf, ho]

/-- **The defect of one box, by orbits**, for every `SU(N)` and every coupling. -/
theorem boxDefect_le (hβ : 0 ≤ β) (h1u : One (sunHaar N) (wt N β) u) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) [NeZero (2 * L₀)] :
    boxDefect N β L₀ ≤ 2 * ((top N (2 * L₀) β * u ^ 4) ^ (L₀ - 2) * boxZ N β 2 (2 * L₀) (2 * L₀) (2 * L₀)) / boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := by
  set l := 2 * L₀ with hl
  set κ := top N l β * u ^ 4 with hκ
  obtain ⟨ι, -, e, lam, he, hs⟩ := hasSum_eigenvalues (sliceHaar N l) (K := transferKernel N l β) (transferKernel_symm β)
  have hnn : ∀ i, 0 ≤ lam i := fun i => by
    have h : 0 ≤ inner ℝ (e i) (kerOp (sliceHaar N l) (transferKernel N l β) (e i)) := transfer_nonneg N l hβ (e i)
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
    simpa using h
  have hZ : ∀ m, 2 ≤ m → HasSum (fun i => lam i ^ m) (boxZ N β m l l l) := fun m hm => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [← boxZ_cube N l β (j + 2)]
    exact hs j
  have hlow : 0 ≤ κ := mul_nonneg (top_pos β).le (pow_nonneg hu0 4)
  have pair : ∀ i j, i ≠ j → lam j ≤ lam i → lam j ≤ κ := fun i j hij h => by
    rcases (hnn j).lt_or_eq with h0 | h0
    · exact eigen_low (by omega) hβ h1u hu0 hu1 h0 h (he i) (he j) (e.orthonormal.1 i) (e.orthonormal.1 j) (e.orthonormal.2 hij)
    · rw [← h0]; exact hlow
  have hZ1 : 0 < boxZ N β L₀ l l l := siteZ_pos _ β
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, ∀ i, i ≠ i₀ → lam i ≤ κ := by
    by_cases h : ∃ i, κ < lam i
    · obtain ⟨i₀, h⟩ := h
      refine ⟨i₀, fun i hi => ?_⟩
      rcases le_total (lam i) (lam i₀) with h1 | h1
      · exact pair i₀ i (Ne.symm hi) h1
      · exact absurd (pair i i₀ hi h1) (not_le.2 h)
    · have hne : Nonempty ι := by
        by_contra hno
        rw [not_nonempty_iff] at hno
        have := (hZ L₀ hL₀).unique hasSum_empty
        exact hZ1.ne' this
      exact ⟨hne.some, fun i _ => not_lt.1 fun h2 => h ⟨i, h2⟩⟩
  set A := lam i₀ ^ L₀ with hA
  set B := κ ^ (L₀ - 2) * boxZ N β 2 l l l with hB
  have h1 : boxZ N β L₀ l l l ≤ A + B := by
    classical
    refine hasSum_le (fun i => ?_) (hZ L₀ hL₀) ((hasSum_ite_eq i₀ A).add ((hZ 2 le_rfl).mul_left (κ ^ (L₀ - 2))))
    have hp : 0 ≤ κ ^ (L₀ - 2) * lam i ^ 2 := mul_nonneg (pow_nonneg hlow _) (sq_nonneg _)
    by_cases h : i = i₀
    · subst h; simp only [if_true]; linarith
    · simp only [h, if_false, zero_add]
      calc lam i ^ L₀ = lam i ^ (L₀ - 2) * lam i ^ 2 := by rw [← pow_add]; congr 1; omega
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hnn i) (hi₀ i h) _) (sq_nonneg _)
  have h2 : A ^ 2 ≤ boxZ N β l l l l := by
    have := le_hasSum (hZ l (by omega)) i₀ fun j _ => pow_nonneg (hnn j) _
    rwa [hA, ← pow_mul, mul_comm]
  unfold boxDefect
  rw [← hl, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (pow_pos hZ1 2)]
  have e1 : (1 - 2 * B / boxZ N β L₀ l l l) * boxZ N β L₀ l l l ^ 2 = boxZ N β L₀ l l l ^ 2 - 2 * B * boxZ N β L₀ l l l := by
    field_simp
  rw [e1]
  nlinarith [sq_nonneg (A - boxZ N β L₀ l l l)]

/-- **The vacuum's share is paid on one box**, for every `SU(N)`. -/
theorem ratio_of_orbits (hβ : 0 ≤ β) (h1u : One (sunHaar N) (wt N β) u) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (h : 160 * ((u ^ 4) ^ (L₀ - 2) * exp (96 * L₀ ^ 4 * β)) ≤ r ^ L₀) (L : ℕ) [NeZero L] (hL : 2 * L₀ ≤ L) : HasRatio (transfer N L β) r := by
  have : NeZero (2 * L₀) := ⟨by omega⟩
  set κ := top N (2 * L₀) β * u ^ 4 with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg (top_pos β).le (pow_nonneg hu0 4)
  have hκ1 : κ ≤ u ^ 4 := mul_le_of_le_one_left (pow_nonneg hu0 4) (top_le_one hβ)
  have h1 : exp (-(96 * L₀ ^ 4 * β)) ≤ boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := by
    have := (siteZ_bounds (N := N) (boxSh L₀ (2 * L₀) (2 * L₀) (2 * L₀)) hβ).1
    have hc : (Fintype.card (Fin L₀ × Fin (2 * L₀) × Fin (2 * L₀) × Fin (2 * L₀)) : ℝ) = 8 * L₀ ^ 4 := by
      simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    rw [hc, show β * (12 * (8 * (L₀ : ℝ) ^ 4)) = 96 * L₀ ^ 4 * β by ring] at this
    exact this
  have h2 : boxZ N β 2 (2 * L₀) (2 * L₀) (2 * L₀) ≤ 1 := (siteZ_bounds _ hβ).2
  have h20 : 0 < boxZ N β 2 (2 * L₀) (2 * L₀) (2 * L₀) := siteZ_pos _ β
  have hZ1 : 0 < boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := siteZ_pos _ β
  have hc0 : 0 ≤ (u ^ 4) ^ (L₀ - 2) := pow_nonneg (pow_nonneg hu0 4) _
  have hp : 0 < r ^ L₀ := pow_pos hr0 _
  have key : 160 * (κ ^ (L₀ - 2) * boxZ N β 2 (2 * L₀) (2 * L₀) (2 * L₀)) ≤ r ^ L₀ * boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := by
    calc 160 * (κ ^ (L₀ - 2) * boxZ N β 2 (2 * L₀) (2 * L₀) (2 * L₀)) ≤ 160 * ((u ^ 4) ^ (L₀ - 2) * 1) := by gcongr
      _ = 160 * ((u ^ 4) ^ (L₀ - 2) * exp (96 * L₀ ^ 4 * β)) * exp (-(96 * L₀ ^ 4 * β)) := by
          rw [mul_assoc, mul_assoc, ← exp_add, add_neg_cancel, exp_zero]
      _ ≤ r ^ L₀ * exp (-(96 * L₀ ^ 4 * β)) := mul_le_mul_of_nonneg_right h (exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hp.le
  have hL0 : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  have hb : boxDefect N β L₀ ≤ r ^ L₀ / 80 := (boxDefect_le hβ h1u hu0 hu1 hL₀).trans (by rw [div_le_iff₀ hZ1]; linarith)
  have hu : r ^ L₀ / 80 < 1 / 80 := by have := pow_lt_one₀ hr0.le hr1 (by omega : L₀ ≠ 0); linarith
  have hh := transfer_hasRatio_of_box hβ hL₀ (by positivity) hu hb L hL
  have e : exp (-(-log (80 * (r ^ L₀ / 80)) / L₀)) = r := by
    rw [mul_div_cancel₀ _ (by norm_num : (80 : ℝ) ≠ 0), log_pow, neg_div, neg_neg, mul_div_cancel_left₀ _ hL0.ne', exp_log hr0]
  rwa [e] at hh

/-! ### Four links, from below -/

/-- The lightest orbit weighs more than `log 480` once `β ≤ 1/96`. -/
theorem orbitMass_big (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 96) : 160 * 3 ≤ exp (orbitMass N β) := by
  have hx := quarkLink_pos hN hβ (by linarith)
  have hx1 : quarkLink N β ≤ 1 / 288 := (quarkLink_small hN hβ.le (by linarith)).trans (by linarith)
  have e2 : 160 * 3 * quarkLink N β ^ 4 ≤ 1 := by
    have : quarkLink N β ^ 4 ≤ (1 / 288) ^ 4 := pow_le_pow_left₀ hx.le hx1 4
    norm_num at this ⊢; linarith
  rw [← exp_orbitMass hN hβ (by linarith), exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)] at e2
  exact e2

/-- **At least four quark links**, with one `β₀` and one side for every number of colours from three on. -/
theorem four_links {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ L₁ : ℕ, ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ β, 0 < β → β ≤ β₀ → ∀ (L : ℕ) [NeZero L], L₁ ≤ L → HasRatio (transfer N L β) (exp (-((1 - ε) * orbitMass N β))) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (3 / ε)
  set L₀ := max n 2 with hL₀
  have h2 : 2 ≤ L₀ := le_max_right _ _
  have hL0 : (2 : ℝ) ≤ L₀ := by exact_mod_cast h2
  have h3 : 3 ≤ ε * L₀ := by
    have : 3 / ε ≤ L₀ := hn.trans (by exact_mod_cast le_max_left n 2)
    rwa [div_le_iff₀ hε, mul_comm] at this
  have h4 : (1 : ℝ) ≤ (L₀ : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  refine ⟨1 / (96 * L₀ ^ 4), by positivity, 2 * L₀, fun N _ hN β hβ hb L _ hL => ?_⟩
  have hb' : 96 * L₀ ^ 4 * β ≤ 1 := by rw [le_div_iff₀ (by positivity)] at hb; linarith
  have hb1 : β ≤ 1 / 96 := by nlinarith
  have hb2 : β ≤ 1 / 2 := by linarith
  have hm := orbitMass_pos hN hβ hb2
  have h1 : exp (-((1 - ε) * orbitMass N β)) < 1 := by
    have := exp_lt_exp.2 (neg_lt_zero.2 (mul_pos (show 0 < 1 - ε by linarith) hm))
    rwa [exp_zero] at this
  refine ratio_of_orbits hβ.le (one_quark hN hβ.le hb2) (quarkLink_pos hN hβ hb2).le (quarkLink_lt_one hN hβ.le hb2).le h2 (exp_pos _) h1 ?_ L hL
  have e1 : exp (96 * L₀ ^ 4 * β) ≤ 3 := (exp_le_exp.2 hb').trans (by have := exp_one_lt_d9; linarith)
  have e3 : (quarkLink N β ^ 4) ^ (L₀ - 2) = exp (-((L₀ - 2) * orbitMass N β)) := by
    rw [← exp_orbitMass hN hβ hb2, ← exp_nat_mul]; congr 1; rw [Nat.cast_sub h2]; push_cast; ring
  have e4 : exp (-((1 - ε) * orbitMass N β)) ^ L₀ = exp (-((L₀ - 2) * orbitMass N β)) * exp ((ε * L₀ - 2) * orbitMass N β) := by
    rw [← exp_nat_mul, ← exp_add]; congr 1; ring
  have e5 : exp (orbitMass N β) ≤ exp ((ε * L₀ - 2) * orbitMass N β) := exp_le_exp.2 (le_mul_of_one_le_left hm.le (by linarith))
  rw [e3, e4]
  calc 160 * (exp (-((L₀ - 2) * orbitMass N β)) * exp (96 * L₀ ^ 4 * β)) ≤ 160 * (exp (-((L₀ - 2) * orbitMass N β)) * 3) := by gcongr
    _ = exp (-((L₀ - 2) * orbitMass N β)) * (160 * 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((orbitMass_big hN hβ hb1).trans e5) (exp_pos _).le

/-! ### No more than four links -/

/-- **No ratio is below four quark links**, but for `e^{-200 β}`, for `0 < β ≤ 1/2` and every side `L ≥ 2`. -/
theorem ratio_floor (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 2) {L : ℕ} [NeZero L] (hL : 2 ≤ L) {r : ℝ} (h : HasRatio (transfer N L β) r) : exp (-(orbitMass N β + 200 * β)) ≤ r := by
  have hu := quarkLink_pos hN hβ hb
  have hu1 := (quarkLink_lt_one hN hβ.le hb).le
  set x := exp (-β) * Zq N β with hxd
  have hx0 : 0 < x := mul_pos (exp_pos _) (Zq_pos N β)
  have hT : transferW (wilson N hβ.le) L = transfer N L β := by unfold transferW transfer; rw [kernelW_wilson]
  rw [← hT] at h
  have h1 := Cut.ratio_ge (wilson N hβ.le) hL (Cut.quarkMode N hβ.le) (fun Q => by
      show ∫ g, qt N (g * Q) ∂sunHaar N = 0
      rw [integral_mul_right_eq_self (μ := sunHaar N) (fun g => qt N g), qt_mean hN]) qt_one_ne (mul_pos hx0 hu).ne' h
  refine le_trans ?_ h1
  rw [Cut.unit_wilson, ← hxd]
  show _ ≤ (exp (-(2 * β)) ^ 48) ^ 2 * min (x ^ 4) ((x * quarkLink N β) ^ 4)
  have hmin : (x * quarkLink N β) ^ 4 ≤ min (x ^ 4) ((x * quarkLink N β) ^ 4) :=
    le_min (pow_le_pow_left₀ (mul_pos hx0 hu).le (mul_le_of_le_one_right hx0.le hu1) 4) le_rfl
  have hlo : exp (-(2 * β)) ≤ x := (mean_bounds N hβ.le).1
  calc exp (-(orbitMass N β + 200 * β)) = (exp (-(2 * β)) ^ 48) ^ 2 * (exp (-(2 * β)) ^ 4 * quarkLink N β ^ 4) := by
        rw [← exp_orbitMass hN hβ hb, ← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]; congr 1; push_cast; ring
    _ ≤ (exp (-(2 * β)) ^ 48) ^ 2 * (x * quarkLink N β) ^ 4 := by rw [mul_pow]; gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left hmin (by positivity)

/-! ### The mass -/

/-- **The mass of the lightest state above the vacuum** on the side `L`: `-log` of the least ratio of the transfer operator. -/
def gapRate (N L : ℕ) [NeZero L] (β : ℝ) : ℝ := -log (RH.FixedBox.bestRatio (transfer N L β))

theorem gapRate_iff (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 2) {L : ℕ} [NeZero L] (hL : 2 ≤ L) (δ : ℝ) : HasRatio (transfer N L β) (exp (-δ)) ↔ δ ≤ gapRate N L β := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hs := transfer_symm N L β
  have ha := transfer_hasRatio N L hβ.le
  have h0 : 0 < RH.FixedBox.bestRatio (transfer N L β) := (exp_pos _).trans_le (ratio_floor hN hβ hb hL (RH.FixedBox.bestRatio_attained hs ha))
  rw [RH.FixedBox.hasRatio_iff hs ha (exp_pos _).le, gapRate, ← log_le_log_iff h0 (exp_pos _), log_exp]
  constructor <;> intro h <;> linarith

/-- **With every plaquette in, the lightest glueball of `SU(N)` weighs four quark links**, to leading order at strong coupling, in every large volume and for every number of colours from three on at once. -/
theorem mass_four_links {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ L₁ : ℕ, ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ β, 0 < β → β ≤ β₀ → ∀ (L : ℕ) [NeZero L], L₁ ≤ L →
      (1 - ε) * orbitMass N β ≤ gapRate N L β ∧ gapRate N L β ≤ (1 + ε) * orbitMass N β := by
  obtain ⟨β₁, h1, L₁, h⟩ := four_links hε hε1
  refine ⟨min β₁ (min (ε / 200) (1 / 96)), by positivity, max L₁ 2, fun N _ hN β hβ hb L _ hL => ?_⟩
  have hL2 : 2 ≤ L := (le_max_right _ _).trans hL
  have b1 : β ≤ β₁ := hb.trans (min_le_left _ _)
  have b2 : β ≤ ε / 200 := hb.trans ((min_le_right _ _).trans (min_le_left _ _))
  have b3 : β ≤ 1 / 96 := hb.trans ((min_le_right _ _).trans (min_le_right _ _))
  have b4 : β ≤ 1 / 2 := by linarith
  refine ⟨(gapRate_iff hN hβ b4 hL2 _).1 (h N hN β hβ b1 L ((le_max_left _ _).trans hL)), ?_⟩
  have h3 := exp_le_exp.1 (ratio_floor hN hβ b4 hL2 ((gapRate_iff hN hβ b4 hL2 (gapRate N L β)).2 le_rfl))
  have hm : 1 ≤ orbitMass N β := by
    by_contra hno
    have h5 := exp_le_exp.2 (not_le.1 hno).le
    have := orbitMass_big hN hβ b3
    have := exp_one_lt_d9
    linarith
  nlinarith

/-- **`SU(3)`.** -/
theorem mass_su3 {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ L₁ : ℕ, ∀ β, 0 < β → β ≤ β₀ → ∀ (L : ℕ) [NeZero L], L₁ ≤ L → (1 - ε) * orbitMass 3 β ≤ gapRate 3 L β ∧ gapRate 3 L β ≤ (1 + ε) * orbitMass 3 β := by
  obtain ⟨β₀, h0, L₁, h⟩ := mass_four_links hε hε1
  exact ⟨β₀, h0, L₁, h 3 le_rfl⟩

/-! ### In holes -/

/-- **An explicit range**: `0 < β ≤ 1/2500`, every side from 6 on, every `N ≥ 3`: a ratio of `4/5` of one quark link. -/
theorem ratio_below_link (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 2500) (L : ℕ) [NeZero L] (hL : 6 ≤ L) : HasRatio (transfer N L β) (4 / 5 * quarkLink N β) := by
  have hb2 : β ≤ 1 / 2 := by linarith
  have hx := quarkLink_pos hN hβ hb2
  have hx1 := quarkLink_small hN hβ.le hb2
  refine ratio_of_orbits hβ.le (one_quark hN hβ.le hb2) hx.le (quarkLink_lt_one hN hβ.le hb2).le (L₀ := 3) (by norm_num) (by positivity) (by linarith) ?_ L hL
  have e1 : exp (96 * ((3 : ℕ) : ℝ) ^ 4 * β) ≤ 24 := by
    have h1 : exp (96 * ((3 : ℕ) : ℝ) ^ 4 * β) ≤ exp (25 / 8) := exp_le_exp.2 (by push_cast; linarith)
    have h2 : exp (25 / 8) ^ 8 ≤ (24 : ℝ) ^ 8 := by
      rw [← exp_nat_mul, show ((8 : ℕ) : ℝ) * (25 / 8) = ((25 : ℕ) : ℝ) * 1 by norm_num, exp_nat_mul]
      exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 25).trans (by norm_num)
    exact h1.trans ((pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) (by norm_num)).1 h2)
  have e2 : 160 * quarkLink N β * 24 ≤ (4 / 5) ^ 3 := by norm_num; linarith
  show 160 * ((quarkLink N β ^ 4) ^ 1 * exp (96 * ((3 : ℕ) : ℝ) ^ 4 * β)) ≤ (4 / 5 * quarkLink N β) ^ 3
  calc 160 * ((quarkLink N β ^ 4) ^ 1 * exp (96 * ((3 : ℕ) : ℝ) ^ 4 * β)) ≤ 160 * ((quarkLink N β ^ 4) ^ 1 * 24) := by gcongr
    _ = quarkLink N β ^ 3 * (160 * quarkLink N β * 24) := by ring
    _ ≤ quarkLink N β ^ 3 * (4 / 5) ^ 3 := mul_le_mul_of_nonneg_left e2 (pow_pos hx 3).le
    _ = (4 / 5 * quarkLink N β) ^ 3 := by ring

/-- **The glueball of `SU(N)`, `N ≥ 3`, is past extremal** at the `q` whose hole turns like the quark's link, in every volume `L ≥ 6`, for `0 < β ≤ 1/2500`. -/
theorem glue_past (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 2500) :
    ∃ q, 1 < q ∧ 2 * √q / (q + 1) = quarkLink N β ∧ ∀ (L : ℕ) [NeZero L], 6 ≤ L → PastBy q (4 / 5) (transfer N L β) := by
  have hb2 : β ≤ 1 / 2 := by linarith
  have hx := quarkLink_pos hN hβ hb2
  obtain ⟨q, hq, h⟩ := RH.ClosedLine.Overspin.exists_q hx (quarkLink_lt_one hN hβ.le hb2)
  have e : YMCentre.Toy2D.cHat (2 * couplingStar q) 1 = quarkLink N β := by
    rw [RH.ClosedLine.cHat_bridge hq, ← h]
    have : q + 1 ≠ 0 := by linarith
    field_simp; ring
  exact ⟨q, hq, h, fun L _ hL => pastBy_of_ratio hq (ratio_below_link hN hβ hb L hL) (by rw [e]; linarith) (by rw [e])⟩

end RH.ColourOrbits

end
