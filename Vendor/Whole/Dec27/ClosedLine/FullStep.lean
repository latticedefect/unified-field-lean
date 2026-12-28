import Vendor.Whole.Dec27.PrimeOrbits.Kinetic
import Vendor.Whole.Dec23.OneBox.OneBox
import Vendor.Whole.Dec25.PatchGap.SlabSU2
import Vendor.Whole.Dec25.FixedBox.FiniteMass
import Vendor.Whole.Dec25.FixedBox.BestRate
import Vendor.Whole.Dec27.ClosedLine.Overspin

/-!
# With the spatial plaquettes in: the vacuum's share is paid on one box, and the glueball stays four links heavy

Tom, 2026-12-27: "now put the spatial plaquettes in and go".

`T = D K D` is the tree's transfer operator of the 4D `SU(2)` Wilson lattice, all plaquettes in. `RH.PrimeOrbits.excited_le`: every state above the vacuum has `λ ≤ Λ ĉ₁⁴`, in every volume. `mass_ge` stopped there: the vacuum itself is pushed down from `Λ` by an amount that grows with the volume.

The tree had what gets past it. `RH.OneBox.transfer_hasRatio_of_box`: the defect of one box gives the ratio at every larger side, with its rate. So the vacuum's share has to be compared with the orbits on one box only.

* `eigen_low`: of two eigenvectors of `T` the lower one pays the lightest orbit.
* **`boxDefect_le`**: at every coupling the defect of the box `L₀` is at most `2 (Λ ĉ₁⁴)^(L₀-2) Z(2)/Z(L₀)`, all on the slice of side `2L₀`.
* **`ratio_of_one_box`**: so if that is below `r^L₀/80`, `T` has the ratio `r` at every side `L ≥ 2L₀`.
* **`ratio_of_orbits`**: with `Z ≥ e^{-12 β}` for each site, `160 ĉ₁^(4(L₀-2)) e^{96 L₀⁴ β} ≤ r^L₀` is enough.
* **`four_links`**: for every `ε > 0`, at small enough `β` and every large enough side, the mass of the full step is at least `(1 - ε)` times `orbitMass`, four links.
* `ratio_floor`: at every coupling and side it is at most `orbitMass + 200 β`. This is the tree's `RH.FixedBox.wilson_ratio_ge` read in orbits.
* **`mass_four_links`**: so with every plaquette in the lightest glueball weighs four links, to leading order at strong coupling, in every large volume at once.

In holes (`Overspin.lean`): `PastBy q k T`: every state of `T` above its vacuum is past extremal at `q`, `|M| ≤ k a`.

* **`glue_past`**: for `0 < β ≤ 1/2500` and every side `L ≥ 6` that is so for the full step at the coupling's own `q`, with `k = 4/5`.
* **`glue_past_four`**: with `k = e^{-(3/4 - ε) orbitMass}` at small coupling; `lightest_overspin` has `3/4` without the plaquettes. `past_no_further`: no further than `e^{-(3/4) orbitMass - 200 β}`, at every coupling.
* **`uniformGap_iff_past`**: for every `SU(N)` and `β ≥ 0` the lattice has a gap that does not depend on the volume exactly when there is one `q > 1` at which every large side is past extremal.
* `past_two_fifths`: so for `0 ≤ β ≤ 2/5`, from `RH.PatchGap.uniformGap_two_fifths`.

**Triviality check.** `uniformGap_iff_past` is a change of words and `past_two_fifths` is the known gap in them. New are `boxDefect_le` and what follows from it: the rate. The gaps the tree had at small coupling had ratios `40 (1 - e^{-4β})`, `(2 - 14τ)⁻¹ ≥ 1/2` and `√(576/576.001)`; none is below `ĉ₁`, which is about `β/4`, so none puts the glueball past extremal at its own coupling.

**What is not here.** Weak coupling. There `ĉ₁⁴ → 1` while the vacuum's share stays, and no box is known where the first pays for the second (`RH.YmChainJoins.fixed_box_fails`: a box of fixed side fails). `SU(N)` for `N ≥ 3`: that is `Vendor/Whole/Dec27/ColourOrbits/`.
-/

set_option autoImplicit false

-- An import makes these instances everywhere; `PrimeOrbits` is stated with the decidable ones.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.ClosedLine.FullStep

open Real MeasureTheory YMCentre.Toy2D StatementsV3 RH.PrimeOrbits RH.TransferOperator RH.OneBox RH.ClassGaugeBridge RH.HeckeHoles RH.ClosedLine RH.ClosedLine.Overspin

variable {β : ℝ}

/-! ### Sizes -/

theorem cHat_le (hβ : 0 < β) : cHat β 1 ≤ β / 3 := by
  rw [RH.MigdalJoin.cHat_eq_decayRatio hβ]
  have h := r1_le (half_pos hβ).le
  have e : 2 * (β / 2) / 3 = β / 3 := by ring
  rw [e] at h; exact h

theorem top_le_one {L : ℕ} [NeZero L] (hβ : 0 ≤ β) : top L β ≤ 1 := by
  refine pow_le_one₀ (mul_nonneg (exp_pos _).le (Zβ_pos β).le) ?_
  have e : exp (-β) * Zβ β = ∫ g, exp (-(β * plaq 2 g)) ∂sunHaar 2 := by
    rw [Zβ, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => (RH.OneLinkSphere.exp_neg_plaq_two β g).symm)
  rw [e]
  have hi : Integrable (fun g : SUN 2 => exp (-(β * plaq 2 g))) (sunHaar 2) :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_plaq 2)).neg)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mono hi (integrable_const (1 : ℝ)) fun g => Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (plaq_nonneg 2 g)))
  simpa using h

/-- What a state above the vacuum has at most: `Λ ĉ₁⁴`. -/
def low (L : ℕ) [NeZero L] (β : ℝ) : ℝ := top L β * exp (-orbitMass β)

theorem low_pos (L : ℕ) [NeZero L] (β : ℝ) : 0 < low L β := mul_pos (top_pos β) (exp_pos _)

theorem low_le {L : ℕ} [NeZero L] (hβ : 0 < β) : low L β ≤ cHat β 1 ^ 4 := by
  rw [low, exp_orbitMass hβ]
  exact mul_le_of_le_one_left (pow_nonneg (cHat_pos hβ 1).le 4) (top_le_one hβ.le)

/-! ### One box -/

/-- **Of two eigenvectors of the full step the lower one pays the lightest orbit.** -/
theorem eigen_low {L : ℕ} [NeZero L] (hL : 4 ≤ L) (hβ : 0 < β) {v w : L2 (sliceHaar 2 L)} {a b : ℝ} (hb : 0 < b) (hab : b ≤ a)
    (hv : kerOp (sliceHaar 2 L) (transferKernel 2 L β) v = a • v) (hw : kerOp (sliceHaar 2 L) (transferKernel 2 L β) w = b • w) (nv : ‖v‖ = 1) (nw : ‖w‖ = 1) (ho : inner ℝ v w = 0) :
    b ≤ low L β := by
  obtain ⟨ω, hω, hω'⟩ := exists_continuous_eigen (sliceHaar 2 L) (transferKernel 2 L β) (hb.trans_le hab).ne' hv
  obtain ⟨f, hf, hf'⟩ := exists_continuous_eigen (sliceHaar 2 L) (transferKernel 2 L β) hb.ne' hw
  have sq : ∀ {g : C(SliceConfig 2 L, ℝ)} {u : L2 (sliceHaar 2 L)}, cls (sliceHaar 2 L) g = u → ‖u‖ = 1 → 0 < ∫ U, g U ^ 2 ∂sliceHaar 2 L := fun {g u} h1 h2 => by
    have h3 : inner ℝ (cls (sliceHaar 2 L) g) (cls (sliceHaar 2 L) g) = (1 : ℝ) := by rw [h1, real_inner_self_eq_norm_sq, h2, one_pow]
    rw [inner_cls] at h3
    simp only [pow_two]; rw [h3]; exact one_pos
  refine excited_le hL hβ hb hab hω' hf' ?_ (sq hω nv) (sq hf nw)
  rw [← inner_cls, hω, hf, ho]

/-- **The defect of one box, by orbits**, at every coupling: `2 (Λ ĉ₁⁴)^(L₀-2) Z(2)/Z(L₀)` on the slice of side `2L₀`. -/
theorem boxDefect_le (hβ : 0 < β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) [NeZero (2 * L₀)] :
    boxDefect 2 β L₀ ≤ 2 * (low (2 * L₀) β ^ (L₀ - 2) * boxZ 2 β 2 (2 * L₀) (2 * L₀) (2 * L₀)) / boxZ 2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := by
  set l := 2 * L₀ with hl
  obtain ⟨ι, -, e, lam, he, hs⟩ := hasSum_eigenvalues (sliceHaar 2 l) (K := transferKernel 2 l β) (transferKernel_symm β)
  have hnn : ∀ i, 0 ≤ lam i := fun i => by
    have h : 0 ≤ inner ℝ (e i) (kerOp (sliceHaar 2 l) (transferKernel 2 l β) (e i)) := transfer_nonneg 2 l hβ.le (e i)
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
    simpa using h
  have hZ : ∀ m, 2 ≤ m → HasSum (fun i => lam i ^ m) (boxZ 2 β m l l l) := fun m hm => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [← boxZ_cube 2 l β (j + 2)]
    exact hs j
  have hlow := low_pos l β
  have pair : ∀ i j, i ≠ j → lam j ≤ lam i → lam j ≤ low l β := fun i j hij h => by
    rcases (hnn j).lt_or_eq with h0 | h0
    · exact eigen_low (by omega) hβ h0 h (he i) (he j) (e.orthonormal.1 i) (e.orthonormal.1 j) (e.orthonormal.2 hij)
    · rw [← h0]; exact hlow.le
  have hZ1 : 0 < boxZ 2 β L₀ l l l := siteZ_pos _ β
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, ∀ i, i ≠ i₀ → lam i ≤ low l β := by
    by_cases h : ∃ i, low l β < lam i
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
  set B := low l β ^ (L₀ - 2) * boxZ 2 β 2 l l l with hB
  have h1 : boxZ 2 β L₀ l l l ≤ A + B := by
    classical
    refine hasSum_le (fun i => ?_) (hZ L₀ hL₀) ((hasSum_ite_eq i₀ A).add ((hZ 2 le_rfl).mul_left (low l β ^ (L₀ - 2))))
    have hp : 0 ≤ low l β ^ (L₀ - 2) * lam i ^ 2 := mul_nonneg (pow_nonneg hlow.le _) (sq_nonneg _)
    by_cases h : i = i₀
    · subst h; simp only [if_true]; linarith
    · simp only [h, if_false, zero_add]
      calc lam i ^ L₀ = lam i ^ (L₀ - 2) * lam i ^ 2 := by rw [← pow_add]; congr 1; omega
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hnn i) (hi₀ i h) _) (sq_nonneg _)
  have h2 : A ^ 2 ≤ boxZ 2 β l l l l := by
    have := le_hasSum (hZ l (by omega)) i₀ fun j _ => pow_nonneg (hnn j) _
    rwa [hA, ← pow_mul, mul_comm]
  unfold boxDefect
  rw [← hl, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (pow_pos hZ1 2)]
  have e1 : (1 - 2 * B / boxZ 2 β L₀ l l l) * boxZ 2 β L₀ l l l ^ 2 = boxZ 2 β L₀ l l l ^ 2 - 2 * B * boxZ 2 β L₀ l l l := by
    field_simp
  rw [e1]
  nlinarith [sq_nonneg (A - boxZ 2 β L₀ l l l)]

/-- **The vacuum's share is paid on one box**: the full step has the ratio `r` at every side from `2L₀` on. -/
theorem ratio_of_one_box (hβ : 0 < β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) [NeZero (2 * L₀)] {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (h : 160 * (low (2 * L₀) β ^ (L₀ - 2) * boxZ 2 β 2 (2 * L₀) (2 * L₀) (2 * L₀)) ≤ r ^ L₀ * boxZ 2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀)) (L : ℕ) [NeZero L] (hL : 2 * L₀ ≤ L) :
    HasRatio (transfer 2 L β) r := by
  have hZ1 : 0 < boxZ 2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := siteZ_pos _ β
  have hp : 0 < r ^ L₀ := pow_pos hr0 _
  have hL0 : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  have hb : boxDefect 2 β L₀ ≤ r ^ L₀ / 80 := (boxDefect_le hβ hL₀).trans (by rw [div_le_iff₀ hZ1]; linarith)
  have hu : r ^ L₀ / 80 < 1 / 80 := by have := pow_lt_one₀ hr0.le hr1 (by omega : L₀ ≠ 0); linarith
  have hh := transfer_hasRatio_of_box hβ.le hL₀ (by positivity) hu hb L hL
  have e : exp (-(-log (80 * (r ^ L₀ / 80)) / L₀)) = r := by
    rw [mul_div_cancel₀ _ (by norm_num : (80 : ℝ) ≠ 0), log_pow, neg_div, neg_neg, mul_div_cancel_left₀ _ hL0.ne', exp_log hr0]
  rwa [e] at hh

/-- **The same with the box bounded by its number of sites.** -/
theorem ratio_of_orbits (hβ : 0 < β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (h : 160 * ((cHat β 1 ^ 4) ^ (L₀ - 2) * exp (96 * L₀ ^ 4 * β)) ≤ r ^ L₀) (L : ℕ) [NeZero L] (hL : 2 * L₀ ≤ L) : HasRatio (transfer 2 L β) r := by
  have : NeZero (2 * L₀) := ⟨by omega⟩
  refine ratio_of_one_box hβ hL₀ hr0 hr1 ?_ L hL
  have h1 : exp (-(96 * L₀ ^ 4 * β)) ≤ boxZ 2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := by
    have := (siteZ_bounds (N := 2) (boxSh L₀ (2 * L₀) (2 * L₀) (2 * L₀)) hβ.le).1
    have hc : (Fintype.card (Fin L₀ × Fin (2 * L₀) × Fin (2 * L₀) × Fin (2 * L₀)) : ℝ) = 8 * L₀ ^ 4 := by
      simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    rw [hc, show β * (12 * (8 * (L₀ : ℝ) ^ 4)) = 96 * L₀ ^ 4 * β by ring] at this
    exact this
  have h2 : boxZ 2 β 2 (2 * L₀) (2 * L₀) (2 * L₀) ≤ 1 := (siteZ_bounds _ hβ.le).2
  have h20 : 0 < boxZ 2 β 2 (2 * L₀) (2 * L₀) (2 * L₀) := siteZ_pos _ β
  have h3 : low (2 * L₀) β ^ (L₀ - 2) ≤ (cHat β 1 ^ 4) ^ (L₀ - 2) := pow_le_pow_left₀ (low_pos _ β).le (low_le hβ) _
  have hc0 : 0 ≤ (cHat β 1 ^ 4) ^ (L₀ - 2) := pow_nonneg (pow_nonneg (cHat_pos hβ 1).le 4) _
  calc 160 * (low (2 * L₀) β ^ (L₀ - 2) * boxZ 2 β 2 (2 * L₀) (2 * L₀) (2 * L₀)) ≤ 160 * ((cHat β 1 ^ 4) ^ (L₀ - 2) * 1) := by gcongr
    _ = 160 * ((cHat β 1 ^ 4) ^ (L₀ - 2) * exp (96 * L₀ ^ 4 * β)) * exp (-(96 * L₀ ^ 4 * β)) := by
        rw [mul_assoc, mul_assoc, ← exp_add, add_neg_cancel, exp_zero]
    _ ≤ r ^ L₀ * exp (-(96 * L₀ ^ 4 * β)) := mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (pow_pos hr0 _).le

/-! ### Four links -/

/-- **The glueball stays four links heavy**: at small coupling, in every large volume, the mass of the full step is at least `(1 - ε)` of the lightest orbit. -/
theorem four_links {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ L₁ : ℕ, ∀ β, 0 < β → β ≤ β₀ → ∀ (L : ℕ) [NeZero L], L₁ ≤ L → HasRatio (transfer 2 L β) (exp (-((1 - ε) * orbitMass β))) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (3 / ε)
  set L₀ := max n 2 with hL₀
  have h2 : 2 ≤ L₀ := le_max_right _ _
  have hL0 : (2 : ℝ) ≤ L₀ := by exact_mod_cast h2
  have h3 : 3 ≤ ε * L₀ := by
    have : 3 / ε ≤ L₀ := hn.trans (by exact_mod_cast le_max_left n 2)
    rwa [div_le_iff₀ hε, mul_comm] at this
  have h4 : (1 : ℝ) ≤ (L₀ : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  refine ⟨1 / (96 * L₀ ^ 4), by positivity, 2 * L₀, fun β hβ hb L _ hL => ?_⟩
  have hb' : 96 * L₀ ^ 4 * β ≤ 1 := by rw [le_div_iff₀ (by positivity)] at hb; linarith
  have hb1 : β ≤ 1 / 96 := by nlinarith
  have hm := orbitMass_pos hβ
  have h1 : exp (-((1 - ε) * orbitMass β)) < 1 := by
    have := exp_lt_exp.2 (neg_lt_zero.2 (mul_pos (show 0 < 1 - ε by linarith) hm))
    rwa [exp_zero] at this
  refine ratio_of_orbits hβ h2 (exp_pos _) h1 ?_ L hL
  have hx := cHat_pos hβ 1
  have hx1 : cHat β 1 ≤ 1 / 288 := (cHat_le hβ).trans (by linarith)
  have e1 : exp (96 * L₀ ^ 4 * β) ≤ 3 := (exp_le_exp.2 hb').trans (by have := exp_one_lt_d9; linarith)
  have e2 : 160 * 3 * cHat β 1 ^ 4 ≤ 1 := by
    have : cHat β 1 ^ 4 ≤ (1 / 288) ^ 4 := pow_le_pow_left₀ hx.le hx1 4
    norm_num at this ⊢; linarith
  have e3 : (cHat β 1 ^ 4) ^ (L₀ - 2) = exp (-((L₀ - 2) * orbitMass β)) := by
    rw [← exp_orbitMass hβ, ← exp_nat_mul]; congr 1; rw [Nat.cast_sub h2]; push_cast; ring
  have e4 : exp (-((1 - ε) * orbitMass β)) ^ L₀ = exp (-((L₀ - 2) * orbitMass β)) * exp ((ε * L₀ - 2) * orbitMass β) := by
    rw [← exp_nat_mul, ← exp_add]; congr 1; ring
  have e5 : exp (orbitMass β) ≤ exp ((ε * L₀ - 2) * orbitMass β) := exp_le_exp.2 (le_mul_of_one_le_left hm.le (by linarith))
  have e6 : 160 * 3 ≤ exp (orbitMass β) := by
    have h := exp_orbitMass hβ
    rw [← h, exp_neg] at e2
    rwa [← div_eq_mul_inv, div_le_one (exp_pos _)] at e2
  rw [e3, e4]
  calc 160 * (exp (-((L₀ - 2) * orbitMass β)) * exp (96 * L₀ ^ 4 * β)) ≤ 160 * (exp (-((L₀ - 2) * orbitMass β)) * 3) := by gcongr
    _ = exp (-((L₀ - 2) * orbitMass β)) * (160 * 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (e6.trans e5) (exp_pos _).le

/-- **An explicit range**: `0 < β ≤ 1/2500`, every side from 6 on, a ratio of `4/5` of one link. -/
theorem ratio_below_link (hβ : 0 < β) (hb : β ≤ 1 / 2500) (L : ℕ) [NeZero L] (hL : 6 ≤ L) : HasRatio (transfer 2 L β) (4 / 5 * cHat β 1) := by
  have hx := cHat_pos hβ 1
  have hx1 := cHat_le hβ
  refine ratio_of_orbits hβ (L₀ := 3) (by norm_num) (by positivity) (by linarith) ?_ L hL
  have e1 : exp (96 * ((3 : ℕ) : ℝ) ^ 4 * β) ≤ 24 := by
    have h1 : exp (96 * ((3 : ℕ) : ℝ) ^ 4 * β) ≤ exp (25 / 8) := exp_le_exp.2 (by push_cast; linarith)
    have h2 : exp (25 / 8) ^ 8 ≤ (24 : ℝ) ^ 8 := by
      rw [← exp_nat_mul, show ((8 : ℕ) : ℝ) * (25 / 8) = ((25 : ℕ) : ℝ) * 1 by norm_num, exp_nat_mul]
      exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 25).trans (by norm_num)
    exact h1.trans ((pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) (by norm_num)).1 h2)
  have e2 : 160 * cHat β 1 * 24 ≤ (4 / 5) ^ 3 := by norm_num; linarith
  show 160 * ((cHat β 1 ^ 4) ^ 1 * exp (96 * ((3 : ℕ) : ℝ) ^ 4 * β)) ≤ (4 / 5 * cHat β 1) ^ 3
  calc 160 * ((cHat β 1 ^ 4) ^ 1 * exp (96 * ((3 : ℕ) : ℝ) ^ 4 * β)) ≤ 160 * ((cHat β 1 ^ 4) ^ 1 * 24) := by gcongr
    _ = cHat β 1 ^ 3 * (160 * cHat β 1 * 24) := by ring
    _ ≤ cHat β 1 ^ 3 * (4 / 5) ^ 3 := mul_le_mul_of_nonneg_left e2 (pow_pos hx 3).le
    _ = (4 / 5 * cHat β 1) ^ 3 := by ring

/-! ### No more than four links -/

/-- **No ratio is below four links**, but for `e^{-200 β}`, at every coupling and every side: the tree's `wilson_ratio_ge`, read in orbits. -/
theorem ratio_floor (hβ : 0 < β) {L : ℕ} [NeZero L] (hL : 2 ≤ L) {r : ℝ} (h : HasRatio (transfer 2 L β) r) : exp (-(orbitMass β + 200 * β)) ≤ r := by
  refine le_trans ?_ (RH.FixedBox.wilson_ratio_ge hβ hL le_rfl h)
  have hZ := Zβ_pos β
  have hx := cHat_pos hβ 1
  have hx1 := (RH.TwoDTransfer.cHat_one_lt_one hβ).le
  set x := exp (-β) * Zβ β with hxd
  have hx0 : 0 < x := mul_pos (exp_pos _) hZ
  have c0 : RH.HurwitzGauge.cf (RH.HurwitzGauge.wilson 2 hβ.le).w 0 = x := by
    rw [RH.FixedBox.cf_wilson, aW_eq, cHat_zero hβ, hxd]; push_cast; ring
  have c1 : RH.HurwitzGauge.cf (RH.HurwitzGauge.wilson 2 hβ.le).w 1 = x * cHat β 1 := by
    rw [RH.FixedBox.cf_wilson, aW_eq, hxd]; push_cast; ring
  have hlo : exp (-(2 * β)) ≤ x := by
    have e : x = ∫ g, exp (-(β * plaq 2 g)) ∂sunHaar 2 := by
      rw [hxd, Zβ, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun g => (RH.OneLinkSphere.exp_neg_plaq_two β g).symm)
    have hi : Integrable (fun g : SUN 2 => exp (-(β * plaq 2 g))) (sunHaar 2) :=
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_plaq 2)).neg)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h := integral_mono (integrable_const (exp (-(2 * β)))) hi fun g => exp_le_exp.2 (by nlinarith [RH.OneBox.plaq_le_two 2 g] : -(2 * β) ≤ -(β * plaq 2 g))
    rw [e]; simpa using h
  have hmin : (x * cHat β 1) ^ 4 ≤ min (x ^ 4) ((x * cHat β 1) ^ 4) :=
    le_min (pow_le_pow_left₀ (mul_pos hx0 hx).le (mul_le_of_le_one_right hx0.le hx1) 4) le_rfl
  have hc : (RH.HurwitzGauge.wilson 2 hβ.le).c = exp (-(2 * β)) := rfl
  rw [RH.FixedBox.rhoLow, c0, c1, hc]
  calc exp (-(orbitMass β + 200 * β)) = (exp (-(2 * β)) ^ 48) ^ 2 * (exp (-(2 * β)) ^ 4 * cHat β 1 ^ 4) := by
        rw [← exp_orbitMass hβ, ← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]; congr 1; push_cast; ring
    _ ≤ (exp (-(2 * β)) ^ 48) ^ 2 * (x * cHat β 1) ^ 4 := by rw [mul_pow]; gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left hmin (by positivity)

/-- **With every plaquette in, the lightest glueball weighs four links**, to leading order at strong coupling and in every large volume at once: the gap `volRate` of the full step lies between `(1 - ε)` and `(1 + ε)` times `orbitMass`. -/
theorem mass_four_links {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ L₁ : ℕ, ∀ β, (hβ : 0 < β) → β ≤ β₀ → ∀ (L : ℕ) [NeZero L], L₁ ≤ L →
      (1 - ε) * orbitMass β ≤ RH.FixedBox.volRate (RH.HurwitzGauge.wilson 2 hβ.le) L ∧ RH.FixedBox.volRate (RH.HurwitzGauge.wilson 2 hβ.le) L ≤ (1 + ε) * orbitMass β := by
  obtain ⟨β₁, h1, L₁, h⟩ := four_links hε hε1
  refine ⟨min β₁ (min (ε / 200) (1 / 100)), by positivity, max L₁ 2, fun β hβ hb L _ hL => ?_⟩
  have hL2 : 2 ≤ L := (le_max_right _ _).trans hL
  have hs : RH.FixedBox.HasSpin (RH.HurwitzGauge.wilson 2 hβ.le) := ⟨1, le_rfl, (RH.FixedBox.cf_wilson_pos hβ 1).ne'⟩
  have b1 : β ≤ β₁ := hb.trans (min_le_left _ _)
  have b2 : β ≤ ε / 200 := hb.trans ((min_le_right _ _).trans (min_le_left _ _))
  have b3 : β ≤ 1 / 100 := hb.trans ((min_le_right _ _).trans (min_le_right _ _))
  constructor
  · rw [← RH.FixedBox.hasRatio_exp_iff hs hL2, RH.WeakCoupling.transferW_wilson]
    exact h β hβ b1 L ((le_max_left _ _).trans hL)
  · have h2 := (RH.FixedBox.hasRatio_exp_iff hs hL2 (RH.FixedBox.volRate (RH.HurwitzGauge.wilson 2 hβ.le) L)).2 le_rfl
    rw [RH.WeakCoupling.transferW_wilson] at h2
    have h3 := exp_le_exp.1 (ratio_floor hβ hL2 h2)
    -- the orbit weighs more than 1
    have hm : 1 ≤ orbitMass β := by
      have hx := cHat_pos hβ 1
      have hx1 : cHat β 1 ≤ 1 / 300 := (cHat_le hβ).trans (by linarith)
      have e : cHat β 1 ^ 4 ≤ exp (-1) := by
        have e1 : cHat β 1 ^ 4 ≤ (1 / 300) ^ 4 := pow_le_pow_left₀ hx.le hx1 4
        have e2 : 1 / 3 ≤ exp (-1) := by
          rw [exp_neg, one_div]; exact inv_anti₀ (exp_pos _) (by have := exp_one_lt_d9; linarith)
        norm_num at e1; linarith
      rw [← exp_orbitMass hβ, exp_le_exp] at e
      linarith
    nlinarith

/-! ### In holes -/

section past

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `T` has a vacuum, and every other state of `T` is past extremal at `q`, with `|M| ≤ k a`. -/
def PastBy (q k : ℝ) (T : H →L[ℝ] H) : Prop :=
  ∃ (lam : ℝ) (Ω : H), 0 < lam ∧ ‖Ω‖ = 1 ∧ T Ω = lam • Ω ∧ ∀ f, inner ℝ Ω f = 0 → f ≠ 0 → ∀ l : ℝ, T f = l • f →
    (∀ r : ℝ, kerrDelta (holeMass q (l / lam)) (√q / 2) r ≠ 0) ∧ |holeMass q (l / lam)| ≤ k * (√q / 2)

theorem pastBy_of_ratio {T : H →L[ℝ] H} {q k r : ℝ} (hq : 1 < q) (h : HasRatio T r) (hr : r < cHat (2 * couplingStar q) 1) (hk : r ≤ k * cHat (2 * couplingStar q) 1) : PastBy q k T := by
  obtain ⟨lam, Ω, h0, hΩ, hT, hf⟩ := h
  refine ⟨lam, Ω, h0, hΩ, hT, fun f ho hne l hl => ?_⟩
  have hn : 0 < ‖f‖ := norm_pos_iff.2 hne
  have h1 := hf f ho
  rw [hl, norm_smul, Real.norm_eq_abs] at h1
  have h2 : |l / lam| ≤ r := by
    rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]
    exact le_of_mul_le_mul_right h1 hn
  refine ⟨(over_iff hq _).2 (h2.trans_lt hr), ?_⟩
  have hq1 : 0 < q + 1 := by linarith
  rw [holeMass, abs_div, abs_mul, abs_of_pos hq1, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have e := link_mass hq
  have h3 := mul_le_mul_of_nonneg_left (h2.trans hk) hq1.le
  have h4 : (q + 1) * (k * cHat (2 * couplingStar q) 1) = k * (2 * √q) := by linear_combination k * e
  linarith

end past

/-- **The glueball with every plaquette in is past extremal, at its own coupling, in every volume** `L ≥ 6`, for `0 < β ≤ 1/2500`. -/
theorem glue_past (hβ : 0 < β) (hb : β ≤ 1 / 2500) : ∃ q, 1 < q ∧ 2 * couplingStar q = β ∧ ∀ (L : ℕ) [NeZero L], 6 ≤ L → PastBy q (4 / 5) (transfer 2 L β) := by
  obtain ⟨q, hq, rfl⟩ := exists_hole hβ
  have hx := cHat_pos hβ 1
  exact ⟨q, hq, rfl, fun L _ hL => pastBy_of_ratio hq (ratio_below_link hβ hb L hL) (by linarith) le_rfl⟩

/-- **As far past as the orbits alone, up to `ε`.** -/
theorem glue_past_four {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 3 / 4) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ L₁ : ℕ, ∀ β, 0 < β → β ≤ β₀ → ∃ q, 1 < q ∧ 2 * couplingStar q = β ∧ ∀ (L : ℕ) [NeZero L], L₁ ≤ L → PastBy q (exp (-((3 / 4 - ε) * orbitMass β))) (transfer 2 L β) := by
  obtain ⟨β₀, h0, L₁, h⟩ := four_links hε (by linarith)
  refine ⟨β₀, h0, L₁, fun β hβ hb => ?_⟩
  obtain ⟨q, hq, rfl⟩ := exists_hole hβ
  have hm := orbitMass_pos hβ
  have e : exp (-((1 - ε) * orbitMass (2 * couplingStar q))) = exp (-((3 / 4 - ε) * orbitMass (2 * couplingStar q))) * cHat (2 * couplingStar q) 1 := by
    have hc : cHat (2 * couplingStar q) 1 = exp (-(1 / 4 * orbitMass (2 * couplingStar q))) := by
      rw [cHat_eq_exp_tension hβ, orbitMass_eq_tension hβ]; congr 1; ring
    rw [hc, ← exp_add]; congr 1; ring
  refine ⟨q, hq, rfl, fun L _ hL => pastBy_of_ratio hq (h _ hβ hb L hL) ?_ e.le⟩
  rw [e]
  have h1 := exp_lt_exp.2 (neg_lt_zero.2 (mul_pos (show 0 < 3 / 4 - ε by linarith) hm))
  rw [exp_zero] at h1
  exact mul_lt_of_lt_one_left (cHat_pos hβ 1) h1

/-! ### The gap at every volume -/

/-- If every state above the vacuum is past extremal at `q` by `k`, the transfer operator has the ratio `k` of one link of `q`. -/
theorem ratio_of_past {N L : ℕ} [NeZero L] (hβ : 0 ≤ β) {q k : ℝ} (hq : 1 < q) (hk0 : 0 ≤ k) (hk : k ≤ 1) (h : PastBy q k (transfer N L β)) : HasRatio (transfer N L β) (k * cHat (2 * couplingStar q) 1) := by
  obtain ⟨lam, Ω, h0, hΩ, hT, hf⟩ := h
  have hb := two_couplingStar_pos hq
  have hc1 := RH.TwoDTransfer.cHat_one_lt_one hb
  obtain ⟨ι, -, e, la, he, -⟩ := hasSum_eigenvalues (sliceHaar N L) (K := transferKernel N L β) (transferKernel_symm β)
  have he' : ∀ i, transfer N L β (e i) = la i • e i := he
  have hnn : ∀ i, 0 ≤ la i := fun i => by
    have h : 0 ≤ inner ℝ (e i) (transfer N L β (e i)) := transfer_nonneg N L hβ (e i)
    rw [he', inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
    simpa using h
  have hs := transfer_symm N L β
  -- an eigenvector that is not orthogonal to the vacuum has its eigenvalue
  have key : ∀ i, inner ℝ Ω (e i) ≠ 0 → la i = lam := fun i hi => by
    have h1 : inner ℝ (transfer N L β Ω) (e i) = inner ℝ Ω (transfer N L β (e i)) := hs Ω (e i)
    rw [hT, he', inner_smul_left, inner_smul_right] at h1
    exact (mul_right_cancel₀ hi (by simpa using h1)).symm
  have low : ∀ f, inner ℝ Ω f = 0 → f ≠ 0 → ∀ l : ℝ, 0 ≤ l → transfer N L β f = l • f → l ≤ k * cHat (2 * couplingStar q) 1 * lam := fun f ho hne l hl hTf => by
    have hq1 : 0 < q + 1 := by linarith
    have h3 := (hf f ho hne l hTf).2
    rw [holeMass, abs_div, abs_mul, abs_of_pos hq1, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (div_nonneg hl h0.le)] at h3
    have e2 : (q + 1) * (k * cHat (2 * couplingStar q) 1) = k * (2 * √q) := by linear_combination k * link_mass hq
    have h4 : (q + 1) * (l / lam) ≤ (q + 1) * (k * cHat (2 * couplingStar q) 1) := by rw [e2]; linarith
    rw [← div_le_iff₀ h0]
    exact le_of_mul_le_mul_left h4 hq1
  obtain ⟨i₀, hi₀⟩ : ∃ i, inner ℝ Ω (e i) ≠ 0 := by
    by_contra hno
    push Not at hno
    have h1 := e.hasSum_inner_mul_inner Ω Ω
    simp only [hno, zero_mul] at h1
    have h2 := h1.unique hasSum_zero
    rw [real_inner_self_eq_norm_sq, hΩ] at h2
    norm_num at h2
  have h1 := key i₀ hi₀
  refine hasRatio_of_eigenbasis e hs he' hnn (i₀ := i₀) (by rw [h1]; exact h0) (mul_nonneg hk0 (cHat_pos hb 1).le) fun i hi => ?_
  rw [h1]
  by_cases hi1 : inner ℝ Ω (e i) = 0
  · exact low (e i) hi1 (fun h2 => by have := e.orthonormal.1 i; rw [h2, norm_zero] at this; exact zero_ne_one this) _ (hnn i) (he' i)
  · -- two of them would leave one orthogonal to the vacuum at the same eigenvalue
    exfalso
    set a := inner ℝ Ω (e i₀) with ha
    set b := inner ℝ Ω (e i) with hb'
    have h2 := key i hi1
    have ho : inner ℝ Ω (a • e i - b • e i₀) = 0 := by rw [inner_sub_right, inner_smul_right, inner_smul_right, ← ha, ← hb']; ring
    have hne : a • e i - b • e i₀ ≠ 0 := fun h3 => by
      have h4 := congrArg (fun v => inner ℝ (e i) v) h3
      simp only [inner_sub_right, inner_smul_right, inner_zero_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, e.orthonormal.2 hi] at h4
      exact hi₀ (by simpa using h4)
    have h5 : transfer N L β (a • e i - b • e i₀) = lam • (a • e i - b • e i₀) := by
      rw [map_sub, map_smul, map_smul, he', he', h1, h2, smul_sub, smul_comm a, smul_comm b]
    have h6 := low _ ho hne lam h0.le h5
    have h7 : k * cHat (2 * couplingStar q) 1 < 1 := (mul_le_of_le_one_left (cHat_pos hb 1).le hk).trans_lt hc1
    nlinarith

/-- **And no further past than the orbits**: whatever `k` serves for the full step is at least `e^{-(3/4) orbitMass - 200 β}`, at every coupling and side. -/
theorem past_no_further {L : ℕ} [NeZero L] (hL : 2 ≤ L) {q k : ℝ} (hq : 1 < q) (hk0 : 0 ≤ k) (hk : k ≤ 1) (h : PastBy q k (transfer 2 L (2 * couplingStar q))) :
    exp (-(3 / 4 * orbitMass (2 * couplingStar q) + 200 * (2 * couplingStar q))) ≤ k := by
  have hb := two_couplingStar_pos hq
  have h1 := ratio_floor hb hL (ratio_of_past hb.le hq hk0 hk h)
  have hc : cHat (2 * couplingStar q) 1 = exp (-(1 / 4 * orbitMass (2 * couplingStar q))) := by
    rw [cHat_eq_exp_tension hb, orbitMass_eq_tension hb]; congr 1; ring
  refine le_of_mul_le_mul_right ?_ (cHat_pos hb 1)
  refine le_trans (le_of_eq ?_) h1
  rw [hc, ← exp_add]; congr 1; ring

/-- **The mass gap of the 4D lattice in holes**, for every `SU(N)`: a gap that does not depend on the volume is one `q > 1` at which every large volume is past extremal. -/
theorem uniformGap_iff_past {N : ℕ} (hβ : 0 ≤ β) : UniformGap N β ↔ ∃ q, 1 < q ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → PastBy q 1 (transfer N L β) := by
  constructor
  · rintro ⟨δ, hδ, L₀, h⟩
    obtain ⟨q, hq, hc⟩ := exists_hole (eff_pos (half_pos hδ))
    have e := cHat_eq_exp_tension (two_couplingStar_pos hq)
    rw [hc, tension_eff (half_pos hδ), ← hc] at e
    have hlt : exp (-δ) < cHat (2 * couplingStar q) 1 := by rw [e]; exact exp_lt_exp.2 (by linarith)
    exact ⟨q, hq, L₀, fun L _ hL => pastBy_of_ratio hq (h L hL) hlt (by rw [one_mul]; exact hlt.le)⟩
  · rintro ⟨q, hq, L₀, h⟩
    have hb := two_couplingStar_pos hq
    refine ⟨RH.WilsonLoops.tension 1 (2 * couplingStar q / 2), tension_pos hb, L₀, fun L _ hL => ?_⟩
    rw [← cHat_eq_exp_tension hb]
    have := ratio_of_past hβ hq zero_le_one le_rfl (h L hL)
    rwa [one_mul] at this

/-- **Up to `β = 2/5`** the full step of `SU(2)` is past extremal at one `q`, in every large volume. -/
theorem past_two_fifths (hβ : 0 ≤ β) (hb : β ≤ 2 / 5) : ∃ q, 1 < q ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → PastBy q 1 (transfer 2 L β) :=
  (uniformGap_iff_past hβ).1 (RH.PatchGap.uniformGap_two_fifths hβ hb)

end RH.ClosedLine.FullStep

end
