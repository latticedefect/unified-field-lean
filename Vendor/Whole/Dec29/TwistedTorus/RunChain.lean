import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonUnrestrictedPurity4d.WeakCouplingNegControls

/-!
# One doubling at a falling coupling: the chain, and the test on light

Tom, 2026-12-29: "Run the coupling. State one step comparing 2l at β with l at a lower β, tested on light first".

`P β a` is any test of a box of length `a` at the coupling `β`. The step at the rate `b`: **`P (fall b β) a → P β (2a)`**, the box twice as large passes at `β` if the box passes at the lower coupling `fall b β = max (β − b) (β/2)`.

* **`chain`**: from any `β` the step comes down to the couplings `≤ β₁` in `k` doublings, with `2ᵏ` at most any `φ β` that doubles along the fall. `width_fall`: for `fall b` that is `(1 + 16 b) 2^{β/b}`.
* **`no_run`**: if the test passes at every coupling up to `β₁` and at one coupling `β⋆` fails at every length, then no rate `b > 0` has the step. A step with a start excludes a massless phase.

**Light first.** `Rot β a`: the electric flux of compact light on the box, three rotors with the energies `q²/(4βa)` (Seth's `compactU1RotorSpectrum`), passes the box test. It is a model of the flux of light, not derived here from the
`U(1)` Wilson action.
* `rot_start`: it passes for `β ≤ 1/64`, at every length.
* `rot_light`: for `β ≥ 1` it fails at every length (Seth's `compact_u1_rotor_purity_le`).
* **`light_no_run`**: so for compact light the step is false, at every rate `b > 0`. Its flux does not know the length `a`: nothing in it falls when the box doubles.

Free waves show the other half. Their purity does not know `β`, so for them a lower coupling costs nothing; and it is far from passing at every length (`Waves.coloured_light_short`). They never enter the premise. So the step says something only
together with a start at strong coupling, and then it is false for light: a proof of it has to use what light does not have.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open Real

/-! ## The chain -/

/-- **The lower coupling**: `b` less, or half when that is more. -/
def fall (b β : ℝ) : ℝ := max (β - b) (β / 2)

theorem fall_pos {b β : ℝ} (hβ : 0 < β) : 0 < fall b β := lt_max_of_lt_right (by linarith)

theorem fall_drop {b β β₁ : ℝ} (hβ : β₁ < β) (h1 : 0 < β₁) : fall b β ≤ β - min b (β₁ / 2) := by
  refine max_le ?_ ?_
  · linarith [min_le_left b (β₁ / 2)]
  · linarith [min_le_right b (β₁ / 2)]

/-- **The step comes down to strong coupling.** `φ` counts the doublings. -/
theorem chain {P : ℝ → ℕ → Prop} {r φ : ℝ → ℝ} {δ β₁ : ℝ} (hδ : 0 < δ) (hr : ∀ β, β₁ < β → r β ≤ β - δ) (hr0 : ∀ β, 0 < β → 0 < r β) (hφ1 : ∀ β, 1 ≤ φ β) (hφ : ∀ β, 0 < β → β₁ < β → 2 * φ (r β) ≤ φ β)
    (hP : ∀ β, β₁ < β → ∀ a, 2 ≤ a → P (r β) a → P β (2 * a)) {β : ℝ} (hβ : 0 < β) :
    ∃ (k : ℕ) (β' : ℝ), 0 < β' ∧ β' ≤ β₁ ∧ (2 : ℝ) ^ k ≤ φ β ∧ ∀ a, 2 ≤ a → P β' a → P β (2 ^ k * a) := by
  have key : ∀ (n : ℕ) (β : ℝ), 0 < β → β ≤ β₁ + n * δ → ∃ (k : ℕ) (β' : ℝ), 0 < β' ∧ β' ≤ β₁ ∧ (2 : ℝ) ^ k ≤ φ β ∧ ∀ a, 2 ≤ a → P β' a → P β (2 ^ k * a) := by
    intro n
    induction n with
    | zero =>
      intro β hβ h
      exact ⟨0, β, hβ, by simpa using h, by simpa using hφ1 β, fun a _ h => by simpa using h⟩
    | succ n ih =>
      intro β hβ h
      by_cases h1 : β ≤ β₁
      · exact ⟨0, β, hβ, h1, by simpa using hφ1 β, fun a _ h => by simpa using h⟩
      · have h1' := not_le.1 h1
        obtain ⟨k, β', h2, h3, h4, h5⟩ := ih (r β) (hr0 β hβ) (by have := hr β h1'; push_cast at h; linarith)
        refine ⟨k + 1, β', h2, h3, ?_, fun a ha h6 => ?_⟩
        · have := hφ β hβ h1'
          rw [pow_succ]; linarith
        · have h7 := hP β h1' (2 ^ k * a) (ha.trans (Nat.le_mul_of_pos_left _ (by positivity))) (h5 a ha h6)
          rwa [show 2 ^ (k + 1) * a = 2 * (2 ^ k * a) by ring]
  obtain ⟨n, hn⟩ := exists_nat_ge ((β - β₁) / δ)
  rw [div_le_iff₀ hδ] at hn
  exact key n β hβ (by linarith)

/-- The count of the doublings along `fall b`, up to a factor `2^{β/b}`. -/
def width (b β : ℝ) : ℝ := if β < 2 * b then max 1 (16 * β) else (1 + 16 * b) * 2 ^ (β / b)

theorem self_le_two_rpow {x : ℝ} (hx : 0 ≤ x) : x ≤ 2 ^ x := by
  have h1 : exp (x * log 2) = 2 ^ x := by rw [mul_comm, ← rpow_def_of_pos two_pos]
  have h2 := add_one_le_exp (x * log 2 / 2)
  have h3 : exp (x * log 2) = exp (x * log 2 / 2) * exp (x * log 2 / 2) := by rw [← exp_add]; congr 1; ring
  have h4 : (1 / 2 : ℝ) < log 2 := by have := log_two_gt_d9; linarith
  rw [← h1, h3]
  have h5 : 0 ≤ x * log 2 / 2 := by positivity
  nlinarith [mul_le_mul h2 h2 (by linarith) (exp_pos _).le, sq_nonneg (x * log 2 / 2 - 1), mul_nonneg hx (sub_nonneg.2 h4.le)]

theorem one_le_width {b : ℝ} (hb : 0 < b) (β : ℝ) : 1 ≤ width b β := by
  unfold width
  split_ifs with h
  · exact le_max_left _ _
  · have h1 : (1 : ℝ) ≤ 2 ^ (β / b) := one_le_rpow (by norm_num) (div_nonneg (by linarith) hb.le)
    nlinarith

theorem width_le {b β : ℝ} (hb : 0 < b) (hβ : 0 < β) : width b β ≤ (1 + 16 * b) * 2 ^ (β / b) := by
  unfold width
  split_ifs with h
  · have h1 := self_le_two_rpow (div_nonneg hβ.le hb.le)
    have h2 : (1 : ℝ) ≤ 2 ^ (β / b) := one_le_rpow (by norm_num) (by positivity)
    have h3 : 16 * β ≤ 16 * b * 2 ^ (β / b) := by
      have : β = b * (β / b) := by field_simp
      calc 16 * β = 16 * b * (β / b) := by rw [mul_assoc, ← this]
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    refine max_le ?_ ?_
    · nlinarith
    · linarith
  · exact le_rfl

/-- **It doubles along the fall.** -/
theorem width_fall {b β : ℝ} (hb : 0 < b) (hβ : 1 / 8 ≤ β) : 2 * width b (fall b β) ≤ width b β := by
  by_cases h : β < 2 * b
  · have h1 : fall b β = β / 2 := max_eq_right (by linarith)
    unfold width
    rw [h1, if_pos (by linarith), if_pos h, mul_max_of_nonneg _ _ two_pos.le]
    refine max_le (le_max_of_le_right (by linarith)) (le_max_of_le_right (by linarith))
  · have h' := not_lt.1 h
    have h1 : fall b β = β - b := max_eq_left (by linarith)
    have h2 : (2 : ℝ) ^ (β / b) = 2 * 2 ^ ((β - b) / b) := by
      rw [show β / b = 1 + (β - b) / b by field_simp; ring, rpow_add two_pos, rpow_one]
    rw [h1]
    unfold width
    rw [if_neg h, h2]
    split_ifs with h3
    · have h4 : (2 : ℝ) ≤ 2 ^ ((β - b) / b) := by
        calc (2 : ℝ) = 2 ^ (1 : ℝ) := (rpow_one 2).symm
          _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) (by rw [le_div_iff₀ hb]; linarith)
      have h5 : max 1 (16 * (β - b)) ≤ (1 + 16 * b) * 2 := max_le (by linarith) (by linarith)
      have h6 : (1 + 16 * b) * 2 ≤ (1 + 16 * b) * 2 ^ ((β - b) / b) := mul_le_mul_of_nonneg_left h4 (by linarith)
      linarith
    · linarith

/-- **A step with a start excludes a massless phase**: if every coupling up to `β₁` passes at some length and `β⋆` fails at all of them, no rate has the step. -/
theorem no_run {P : ℝ → ℕ → Prop} {β₁ βs b : ℝ} (h1 : 0 < β₁) (hs : 0 < βs) (hstart : ∀ β, 0 < β → β ≤ β₁ → ∃ a, 2 ≤ a ∧ P β a) (hlight : ∀ a, 2 ≤ a → ¬ P βs a) (hb : 0 < b) :
    ¬ ∀ β, β₁ < β → ∀ a, 2 ≤ a → P (fall b β) a → P β (2 * a) := fun hP => by
  have h0 : ∃ φ : ℝ → ℝ, (∀ β, 1 ≤ φ β) ∧ ∀ β, 0 < β → β₁ < β → 2 * φ (fall b β) ≤ φ β := by
    refine ⟨fun β => 2 ^ (β / min b (β₁ / 2)) + if 0 ≤ β then 0 else 1, fun β => ?_, fun β hβ hβ1 => ?_⟩
    · have hm : 0 < min b (β₁ / 2) := lt_min hb (by linarith)
      by_cases h : 0 ≤ β
      · have : (1 : ℝ) ≤ 2 ^ (β / min b (β₁ / 2)) := one_le_rpow (by norm_num) (div_nonneg h hm.le)
        simp only [if_pos h]; linarith
      · have : (0 : ℝ) < 2 ^ (β / min b (β₁ / 2)) := by positivity
        simp only [if_neg h]; linarith
    · have hm : 0 < min b (β₁ / 2) := lt_min hb (by linarith)
      have hf := fall_drop (b := b) hβ1 h1
      have hfp := fall_pos (b := b) hβ
      have h2 : (2 : ℝ) ^ (β / min b (β₁ / 2)) = 2 * 2 ^ ((β - min b (β₁ / 2)) / min b (β₁ / 2)) := by
        rw [show β / min b (β₁ / 2) = 1 + (β - min b (β₁ / 2)) / min b (β₁ / 2) by field_simp; ring, rpow_add two_pos, rpow_one]
      have h3 : (2 : ℝ) ^ (fall b β / min b (β₁ / 2)) ≤ 2 ^ ((β - min b (β₁ / 2)) / min b (β₁ / 2)) :=
        rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right hf hm.le)
      simp only [if_pos hβ.le, if_pos hfp.le]
      linarith
  obtain ⟨φ, hφ1, hφ⟩ := h0
  obtain ⟨k, β', h2, h3, -, h4⟩ := chain (P := P) (r := fall b) (φ := φ) (δ := min b (β₁ / 2)) (β₁ := β₁) (lt_min hb (by linarith)) (fun β hβ => fall_drop hβ h1) (fun β hβ => fall_pos hβ) hφ1 hφ hP hs
  obtain ⟨a, ha, h6⟩ := hstart β' h2 h3
  exact hlight _ (ha.trans (Nat.le_mul_of_pos_left _ (by positivity))) (h4 a ha h6)

/-! ## Compact light -/

open YMCentre.Unrestricted

/-- **The electric flux of compact light passes the box test at the length `a`**: three rotors. -/
def Rot (β : ℝ) (a : ℕ) : Prop := ∃ (hβ : 0 < β) (ha : 1 ≤ a), 1 - 1 / 160 ≤ (compactU1RotorSpectrum β hβ a ha).purity a ^ 3

/-- At strong coupling it passes, at every length. -/
theorem rot_start {β : ℝ} (hβ : 0 < β) (h : β ≤ 1 / 64) {a : ℕ} (ha : 1 ≤ a) : Rot β a := by
  refine ⟨hβ, ha, ?_⟩
  set s := compactU1RotorSpectrum β hβ a ha with hs
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hterm : ∀ (n : ℕ), s.lam n ^ a = exp (-(rotorChargeSq n : ℝ) / (4 * β)) := fun n => by
    show exp (-(rotorChargeSq n : ℝ) / (4 * β * a)) ^ a = _
    rw [← exp_nat_mul]; congr 1; field_simp
  have he : exp (-8 : ℝ) ≤ 1 / 1000 := by
    rw [exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have h1 : (2.7 : ℝ) ≤ exp 1 := by have := exp_one_gt_d9; linarith
    calc (1000 : ℝ) ≤ 2.7 ^ 8 := by norm_num
      _ ≤ exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) h1 8
      _ = exp 8 := by rw [← exp_nat_mul]; norm_num
  have hle : ∀ n : ℕ, s.lam n ^ a ≤ (1 / 1000 : ℝ) ^ n := fun n => by
    rw [hterm]
    have h1 : (n : ℝ) / 2 ≤ rotorChargeSq n := by
      have h2 : n ≤ 2 * ((n + 1) / 2) := by omega
      have h3 : (n + 1) / 2 ≤ rotorChargeSq n := Nat.le_self_pow (by decide) _
      have h4 : (n : ℝ) ≤ 2 * (rotorChargeSq n : ℝ) := by exact_mod_cast h2.trans (Nat.mul_le_mul_left 2 h3)
      linarith
    have h2 : -(rotorChargeSq n : ℝ) / (4 * β) ≤ n * (-8) := by
      rw [div_le_iff₀ (by positivity)]
      have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h5 : 32 * (n : ℝ) * β ≤ 32 * n * (1 / 64) := mul_le_mul_of_nonneg_left h (by positivity)
      nlinarith
    calc exp (-(rotorChargeSq n : ℝ) / (4 * β)) ≤ exp (n * (-8)) := exp_le_exp.2 h2
      _ = exp (-8) ^ n := exp_nat_mul _ n
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le he n
  have hZ1 : s.Z a ≤ 1000 / 999 := by
    have h1 := (s.summable_pow ha).tsum_le_tsum hle (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h1
    refine le_trans h1 (by norm_num)
  have hZ2 : 1 ≤ s.Z (2 * a) := by
    have h1 := (s.summable_pow (show 1 ≤ 2 * a by omega)).le_tsum 0 fun n _ => pow_nonneg (s.lam_nonneg n) _
    refine le_trans (le_of_eq ?_) h1
    show 1 = exp (-(rotorChargeSq 0 : ℝ) / (4 * β * a)) ^ (2 * a)
    simp [rotorChargeSq]
  have hZ0 := s.Z_pos ha
  have hP : (999 / 1000 : ℝ) ^ 2 ≤ s.purity a := by
    show _ ≤ s.Z (2 * a) / s.Z a ^ 2
    rw [le_div_iff₀ (by positivity)]
    have h1 : s.Z a ^ 2 ≤ (1000 / 999) ^ 2 := pow_le_pow_left₀ hZ0.le hZ1 2
    calc (999 / 1000 : ℝ) ^ 2 * s.Z a ^ 2 ≤ (999 / 1000) ^ 2 * (1000 / 999) ^ 2 := by gcongr
      _ = 1 := by norm_num
      _ ≤ _ := hZ2
  refine le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hP 3)

/-- At weak coupling it fails, at every length: its purity does not know the length. -/
theorem rot_light {β : ℝ} (h : 1 ≤ β) (a : ℕ) : ¬ Rot β a := fun ⟨hβ, ha, h1⟩ => by
  have h2 := (compact_u1_rotor_purity_le h ha).2
  have : (1 : ℝ) - 1 / 160 ≤ 8 / 125 := h1.trans h2
  norm_num at this

/-- **For compact light the step is false, at every rate `b > 0`.** -/
theorem light_no_run {b : ℝ} (hb : 0 < b) : ¬ ∀ β, 1 / 64 < β → ∀ a, 2 ≤ a → Rot (fall b β) a → Rot β (2 * a) :=
  no_run (P := Rot) (β₁ := 1 / 64) (βs := 1) (by norm_num) one_pos (fun β h0 h1 => ⟨2, le_rfl, rot_start h0 h1 (by norm_num)⟩) (fun a _ => rot_light le_rfl a) hb

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.chain
#print axioms RH.TwistedTorus.no_run
#print axioms RH.TwistedTorus.light_no_run
