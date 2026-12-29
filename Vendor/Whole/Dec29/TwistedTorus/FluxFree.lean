import Vendor.Whole.Dec29.TwistedTorus.Doubling

/-!
# Once the box is small the flux costs nothing

`Good β a`: the last box of the doubling, `l = 2a`, has a defect of at most `1/800` with its unit of flux, and the unit costs at most `1/800` (`price`). In `Doubling.lean` these were two inputs, with the numbers `1/160` and `1/400`. Here they are one, and
it is the box with no flux:

* **`good_of_box`**: if `boxDefect 2 β a ≤ 1/900` then `Good β a`. A small box forces every twisted box of its size to be nearly the untwisted one, by squaring alone: a sum of powers that is nearly one power has no room for a second
  sector (`Twist.double_le`), first for the flux through the small torus, then for the flux along the long side.
* **`good_double`**: `Good β a → Good β (2a)`, at one coupling: doubling squares the defect. The numbers `1/800` are chosen for this. `good_later`: so `Good β (2ᵏ a)` for every `k`.
* **`good_iff_small`**: some `a` is good exactly when `SmallBox 2 β`.

Why it is here: the step from `l` to `2l` with the coupling running (`Running.lean`) is one statement on `Good`, and it does not matter there whether the flux is in or out. The flux is needed at weak coupling, where the box with none has
fields of zero energy.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open MeasureTheory StatementsV3 Filter Topology Real RH.TransferOperator RH.OneBox RH.ToricCode

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

variable {t a l : ℕ}

/-- **The last box is good**: with its unit of flux its defect is at most `1/800`, and the unit costs at most `1/800`. -/
def Good (β : ℝ) (a : ℕ) : Prop := (0 < Zs (2 * a) β 1 a (2 * a) ∧ 1 - 1 / 800 ≤ Zs (2 * a) β 1 (2 * a) (2 * a) / Zs (2 * a) β 1 a (2 * a) ^ 2) ∧ price β a ≤ 1 / 800

/-- A good box passes the test of `Doubling.lean`. -/
theorem Good.pass {β : ℝ} (h : Good β a) : Pass β (2 * a) a := ⟨h.1.1, le_trans (by norm_num) h.1.2⟩

/-! ## The flux through the small torus -/

/-- The box with one unit of flux, against the box with none and twice its side. -/
theorem Z0_sandwich {β : ℝ} (hβ : 0 ≤ β) (hl : 2 ≤ l) (t a : ℕ) :
    2 * (boxZ 2 β (2 * l) l t a / boxZ 2 β l l t a) - boxZ 2 β l l t a ≤ Z0 l β t a ∧ Z0 l β t a ≤ boxZ 2 β l l t a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ l by omega)
  set τ := aTwist (β := β) (continuous_sAct3 fun _ _ _ => (1 : SUN 2)) (centre_cG (m + 1) t a) (sAct3_twist (centre_cG (m + 1) t a)) with hτ
  have hsym := aKernel_symm (sliceSh (m + 1) t a) (β := β) (continuous_sAct3 (sh := sliceSh (m + 1) t a) fun _ _ _ => (1 : SUN 2))
  have hpos := aKernel_nonneg (sliceSh (m + 1) t a) (β := β) (continuous_sAct3 (sh := sliceSh (m + 1) t a) fun _ _ _ => (1 : SUN 2)) hβ (sAct3_nonneg _)
  have h1 : τ.tw (m + 1) = Z0 (m + 1) β t a := Z0_eq_tw β m t a
  have h2 := tw_le τ hsym hpos hl
  have htw : 0 < τ.tw (m + 1) := τ.tw_pos (aKernel_pos _ _) (m + 1)
  have h3 := τ.double_le hsym hpos hl htw.le
  have h4 := τ.tw_eq_sec (m + 1)
  have h5 := τ.trZ_eq_sec (m + 1)
  have e : ∀ n : ℕ, 1 ≤ n → trZ (linkHaar 2 (Fin (m + 1) × Fin t × Fin a)) (aKernel (sliceSh (m + 1) t a) β (sAct3 (sliceSh (m + 1) t a) fun _ _ _ => (1 : SUN 2)) (continuous_sAct3 _)) n = boxZ 2 β n (m + 1) t a := fun n hn => by
    have : NeZero n := ⟨by omega⟩
    rw [plain, ← boxZ_eq_trZ]
  rw [e _ (by omega)] at h2 h5
  rw [e _ (by omega), e _ (by omega)] at h3
  have hZ : 0 < boxZ 2 β (m + 1) (m + 1) t a := siteZ_pos _ β
  rw [h1] at h2 h4
  refine ⟨?_, h2⟩
  have h6 : boxZ 2 β (2 * (m + 1)) (m + 1) t a / boxZ 2 β (m + 1) (m + 1) t a ≤ τ.sec 1 (m + 1) := (div_le_iff₀ hZ).2 h3
  linarith

/-- The partition function with one unit of flux is a sum of powers in the period. -/
theorem Z0_spec {β : ℝ} (hβ : 0 ≤ β) (a l : ℕ) : Spectral fun n => Zs l β 1 n a + Zs l β (-1) n a := by
  obtain ⟨ι, lam, h0, hs⟩ := Zs_spec (l := l) hβ (s := 1) (by norm_num) a
  obtain ⟨ι', lam', h0', hs'⟩ := Zs_spec (l := l) hβ (s := -1) (by norm_num) a
  refine ⟨ι ⊕ ι', Sum.elim lam lam', fun i => by rcases i with i | i; exacts [h0 i, h0' i], fun n hn => ?_⟩
  exact HasSum.sum (f := fun i => Sum.elim lam lam' i ^ n) (hs n hn) (hs' n hn)

theorem Z0_sum (β : ℝ) (ht : 1 ≤ t) (a l : ℕ) : Zs l β 1 t a + Zs l β (-1) t a = Z0 l β t a := by
  rw [Zs_eq β (by norm_num) ht, Zs_eq β (by norm_num) ht]; ring

/-- The flux along the long side: the sector without it is most of the box, when the box is nearly one power. -/
theorem Zs_low {β : ℝ} (hβ : 0 ≤ β) (ht : 2 ≤ t) (a l : ℕ) : Z0 l β (2 * t) a ≤ Zs l β 1 t a * Z0 l β t a := by
  have h := (flipT a l β).double_le (twK_symm β) (twK_nonneg hβ) ht ((flipT a l β).tw_pos (aKernel_pos _ _) t).le
  rwa [trZ_box β (by omega), trZ_box β (by omega)] at h

/-! ## The last box -/

/-- The numbers, first half: the box with flux is nearly one power. -/
theorem last_first {U V W z₁ z₂ : ℝ} (hV0 : 0 < V) (h1 : (1 - 1 / 900) * U ^ 2 ≤ V) (h2 : (1 - 1 / 900000) * V ^ 2 ≤ W) (hz1 : 0 ≤ z₁) (u1 : z₁ ≤ U) (v0 : 2 * (W / V) - V ≤ z₂) :
    (1 - 1 / 400000) * V ≤ z₂ ∧ (1 - 1 / 890) * z₁ ^ 2 ≤ z₂ := by
  have a1 : (1 - 1 / 900000) * V ≤ W / V := by rw [le_div_iff₀ hV0]; linarith [show (1 - 1 / 900000) * V * V = (1 - 1 / 900000) * V ^ 2 by ring]
  have a2 : z₁ ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hz1 u1 2
  have a3 : (1 - 1 / 400000) * V ≤ z₂ := by linarith
  exact ⟨a3, by linarith [sq_nonneg z₁, sq_nonneg U]⟩

/-- The numbers, second half: the sector with no flux along the long side. -/
theorem last_second {U V z₁ z₂ z₄ s₁ s₂ : ℝ} (hU0 : 0 < U) (hV0 : 0 < V) (h1 : (1 - 1 / 900) * U ^ 2 ≤ V) (u1 : z₁ ≤ U) (a3 : (1 - 1 / 400000) * V ≤ z₂) (p2 : (1 - 1 / 700000) * z₂ ^ 2 ≤ z₄)
    (hs1 : z₂ ≤ s₁ * z₁) (hs2 : z₄ ≤ s₂ * z₂) (n1 : 0 ≤ s₁) (q3 : s₁ ≤ U) : (1 - 1 / 800) * U ≤ s₁ ∧ (1 - 1 / 800) * s₁ ^ 2 ≤ s₂ := by
  have hz2 : 0 < z₂ := by linarith
  have q1 : (1 - 1 / 800) * U ≤ s₁ := by
    have b1 : s₁ * z₁ ≤ s₁ * U := mul_le_mul_of_nonneg_left u1 n1
    have b2 : (1 - 1 / 800) * U * U ≤ s₁ * U := by linarith [show (1 - 1 / 800) * U * U = (1 - 1 / 800) * U ^ 2 by ring, sq_nonneg U]
    exact le_of_mul_le_mul_right b2 hU0
  have q2 : (1 - 1 / 700000) * z₂ ≤ s₂ := by
    have b2 : (1 - 1 / 700000) * z₂ * z₂ ≤ s₂ * z₂ := by linarith [show (1 - 1 / 700000) * z₂ * z₂ = (1 - 1 / 700000) * z₂ ^ 2 by ring]
    exact le_of_mul_le_mul_right b2 hz2
  have q4 : s₁ ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ n1 q3 2
  exact ⟨q1, by linarith [sq_nonneg s₁, sq_nonneg U]⟩

/-- **A small box with no flux makes the last box good.** -/
theorem good_of_box {β : ℝ} (hβ : 0 ≤ β) (ha : 2 ≤ a) (h : boxDefect 2 β a ≤ 1 / 900) : Good β a := by
  have hB := box_boxZ 2 hβ
  have ha2 : 2 ≤ 2 * a := by omega
  have hU0 : 0 < boxZ 2 β a (2 * a) (2 * a) (2 * a) := siteZ_pos _ β
  have hV0 : 0 < boxZ 2 β (2 * a) (2 * a) (2 * a) (2 * a) := siteZ_pos _ β
  have h1 : 1 - 1 / 900 ≤ boxZ 2 β (2 * a) (2 * a) (2 * a) (2 * a) / boxZ 2 β a (2 * a) (2 * a) (2 * a) ^ 2 := by unfold boxDefect at h; linarith
  have h2 := (hB.spec (2 * a) (2 * a) (2 * a)).double ha hU0 hV0 (v := 1 / 900) (by norm_num) h1
  have h2' : (1 - 1 / 900000) * boxZ 2 β (2 * a) (2 * a) (2 * a) (2 * a) ^ 2 ≤ boxZ 2 β (2 * (2 * a)) (2 * a) (2 * a) (2 * a) :=
    (le_div_iff₀ (pow_pos hV0 2)).1 (le_trans (by norm_num) h2)
  have h1' := (le_div_iff₀ (pow_pos hU0 2)).1 h1
  -- one unit of flux, at the periods `a` and `2a`
  have eU : boxZ 2 β (2 * a) (2 * a) a (2 * a) = boxZ 2 β a (2 * a) (2 * a) (2 * a) := by rw [hB.swap₂ (2 * a) (2 * a) a, hB.swap₁ (2 * a) a]
  have u1 := (Z0_sandwich (l := 2 * a) hβ ha2 a (2 * a)).2
  rw [eU] at u1
  have v0 := (Z0_sandwich (l := 2 * a) hβ ha2 (2 * a) (2 * a)).1
  have hs1 := Zs_low (l := 2 * a) hβ ha (2 * a)
  have hs2 := Zs_low (l := 2 * a) hβ ha2 (2 * a)
  have hsum1 := Z0_sum β (show 1 ≤ a by omega) (2 * a) (2 * a)
  have hsum2 := Z0_sum β (show 1 ≤ 2 * a by omega) (2 * a) (2 * a)
  have hsum4 := Z0_sum β (show 1 ≤ 2 * (2 * a) by omega) (2 * a) (2 * a)
  have n1 := (Zs_spec (l := 2 * a) hβ (s := 1) (by norm_num) (2 * a)).nonneg ha
  have n1' := (Zs_spec (l := 2 * a) hβ (s := -1) (by norm_num) (2 * a)).nonneg ha
  have hz1 : 0 ≤ Z0 (2 * a) β a (2 * a) := by rw [← hsum1]; exact add_nonneg n1 n1'
  obtain ⟨a3, p1⟩ := last_first hV0 h1' h2' hz1 u1 v0
  have hz2 : 0 < Z0 (2 * a) β (2 * a) (2 * a) := lt_of_lt_of_le (mul_pos (by norm_num) hV0) a3
  have hz1' : 0 < Z0 (2 * a) β a (2 * a) := lt_of_le_of_ne hz1 fun h0 => by
    rw [← h0, mul_zero] at hs1
    exact absurd hz2 (not_lt.2 hs1)
  have p2 : (1 - 1 / 700000) * Z0 (2 * a) β (2 * a) (2 * a) ^ 2 ≤ Z0 (2 * a) β (2 * (2 * a)) (2 * a) := by
    have h5 := (Z0_spec hβ (2 * a) (2 * a)).double ha (by rw [hsum1]; exact hz1') (by rw [hsum2]; exact hz2) (v := 1 / 890) (by norm_num) (by rw [hsum1, hsum2]; exact (le_div_iff₀ (pow_pos hz1' 2)).2 p1)
    rw [hsum2, hsum4] at h5
    exact (le_div_iff₀ (pow_pos hz2 2)).1 (le_trans (by norm_num) h5)
  obtain ⟨q1, q2⟩ := last_second hU0 hV0 h1' u1 a3 p2 hs1 hs2 n1 (Zs_le_box hβ ha ha2 (2 * a))
  have q4 : 0 < Zs (2 * a) β 1 a (2 * a) := lt_of_lt_of_le (mul_pos (by norm_num) hU0) q1
  refine ⟨⟨q4, (le_div_iff₀ (pow_pos q4 2)).2 q2⟩, ?_⟩
  have := (le_div_iff₀ hU0).2 q1
  unfold price
  linarith

/-- A good last box is small with no flux. -/
theorem box_of_good {β : ℝ} (hβ : 0 ≤ β) (ha : 2 ≤ a) (h : Good β a) : boxDefect 2 β a ≤ 3 / 800 := by
  have hz : 0 < boxZ 2 β a (2 * a) (2 * a) (2 * a) := siteZ_pos _ β
  have h1 := Zs_le_box (l := 2 * a) hβ (show 2 ≤ 2 * a by omega) (by omega) (2 * a)
  obtain ⟨⟨h2, h3⟩, hv⟩ := h
  unfold price at hv
  unfold boxDefect
  set Z := boxZ 2 β a (2 * a) (2 * a) (2 * a)
  set z := Zs (2 * a) β 1 a (2 * a)
  have h4 : 799 / 800 ≤ z / Z := by linarith
  have h5 : (799 / 800 : ℝ) ^ 2 ≤ (z / Z) ^ 2 := pow_le_pow_left₀ (by norm_num) h4 2
  have h6 : (1 - 1 / 800) * (799 / 800 : ℝ) ^ 2 ≤ Zs (2 * a) β 1 (2 * a) (2 * a) / z ^ 2 * (z / Z) ^ 2 := mul_le_mul h3 h5 (by positivity) (le_trans (by norm_num) h3)
  have h7 : Zs (2 * a) β 1 (2 * a) (2 * a) / z ^ 2 * (z / Z) ^ 2 = Zs (2 * a) β 1 (2 * a) (2 * a) / Z ^ 2 := by field_simp
  have h8 : Zs (2 * a) β 1 (2 * a) (2 * a) / Z ^ 2 ≤ boxZ 2 β (2 * a) (2 * a) (2 * a) (2 * a) / Z ^ 2 := div_le_div_of_nonneg_right h1 (by positivity)
  rw [h7] at h6
  norm_num at h6 ⊢
  linarith

/-- **Doubling squares the defect**, at one coupling. -/
theorem defect_double {β v : ℝ} (hβ : 0 ≤ β) (ha : 2 ≤ a) (hv0 : 0 ≤ v) (hv : v ≤ 1 / 80) (h : boxDefect 2 β a ≤ v) : boxDefect 2 β (2 * a) ≤ 128 / 3 * v ^ 2 := by
  have h1 := ((box_boxZ 2 hβ).scale ha hv0 hv (by unfold boxDefect at h; linarith)).2.2.2
  unfold boxDefect
  linarith

/-- A good box is far inside the bound at twice its length. -/
theorem defect_of_good {β : ℝ} (hβ : 0 ≤ β) (ha : 2 ≤ a) (h : Good β a) : boxDefect 2 β (2 * a) ≤ 3 / 5000 :=
  (defect_double hβ ha (by norm_num) (by norm_num) (box_of_good hβ ha h)).trans (by norm_num)

/-- **The step with no running is a theorem**, at every coupling: a good box is good at twice its length. -/
theorem good_double {β : ℝ} (hβ : 0 ≤ β) (ha : 2 ≤ a) (h : Good β a) : Good β (2 * a) := good_of_box hβ (by omega) ((defect_of_good hβ ha h).trans (by norm_num))

/-- **Once good, good at every later scale.** -/
theorem good_later {β : ℝ} (hβ : 0 ≤ β) (ha : 2 ≤ a) (h : Good β a) (k : ℕ) : Good β (2 ^ k * a) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := good_double hβ (ha.trans (Nat.le_mul_of_pos_left _ (by positivity))) ih
    rwa [show 2 ^ (k + 1) * a = 2 * (2 ^ k * a) by ring]

/-- The defect at the scales `2ᵏ a`. -/
theorem defect_scales {β u : ℝ} (hβ : 0 ≤ β) (ha : 2 ≤ a) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 80) (h : boxDefect 2 β a ≤ u) (k : ℕ) : boxDefect 2 β (2 ^ k * a) ≤ 1 / 80 * (80 * u) ^ 2 ^ k := by
  have h1 := (box_boxZ 2 hβ).scales ha hu0 hu (by unfold boxDefect at h; linarith) k
  unfold boxDefect
  linarith

/-- A small box has a good scale. -/
theorem good_of_small {β : ℝ} (hβ : 0 ≤ β) (h : SmallBox 2 β) : ∃ a, 2 ≤ a ∧ boxDefect 2 β a < 1 / 900 := by
  obtain ⟨a, ha, h1⟩ := h
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt h1 (by norm_num : (0 : ℝ) < 1 / 80))
  have hu0 : 0 < u := (le_max_right _ _).trans_lt hu1
  have h2 : Tendsto (fun k : ℕ => (80 * u) ^ 2 ^ k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by linarith)).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2))
  obtain ⟨k, hk⟩ := (h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 12 by norm_num))).exists
  refine ⟨2 ^ k * a, ha.trans (Nat.le_mul_of_pos_left _ (by positivity)), ?_⟩
  have h3 := defect_scales hβ ha hu0.le hu2.le ((le_max_left _ _).trans hu1.le) k
  linarith

/-- **The doubling's last box is good somewhere exactly when the box with no flux is small.** -/
theorem good_iff_small {β : ℝ} (hβ : 0 ≤ β) : (∃ a, 2 ≤ a ∧ Good β a) ↔ SmallBox 2 β := by
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, (box_of_good hβ ha h).trans_lt (by norm_num)⟩
  · intro h
    obtain ⟨a, ha, h1⟩ := good_of_small hβ h
    exact ⟨a, ha, good_of_box hβ ha h1.le⟩

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.good_of_box
#print axioms RH.TwistedTorus.good_later
#print axioms RH.TwistedTorus.good_iff_small
