import Vendor.Whole.Dec23.OneBox.OneBox

/-!
# The one-box criterion is the vanishing of the finite-size correction to the free energy

**A restatement, not a step toward the gap.** `small_iff_excess` and `small_iff_tendsto` say the one-box condition in other
words; they do not show that it holds at any new coupling.

`Z t a b c` is a function of four periods with the properties `RH.OneBox.Box`. Write `A(L) = log Z(L, L, L, L)`.

* `site_anti`: `A(L)/L⁴` does not increase for `L ≥ 2`, so its infimum `bulk Z` is its limit (`tendsto_site`), the free
  energy for each site in infinite volume.
* `excess Z L = A(L) - L⁴ · bulk Z ≥ 0`: the finite-size correction on the torus of side `L`.
* **`defect_le_excess`**: the defect of the box `L × (2L)³` is at most `16 · excess Z L`.
* **`excess_dyadic`**, **`excess_exp`**: a defect at most `u < 1/80` on one box `L₀ × (2L₀)³` makes the correction
  exponentially small in the side: `excess Z L ≤ e^{-c L}` for `L ≥ 2L₀`, `c = -log(80u)/(2L₀)`.
* **`smallBox_iff_excess`**, `smallBox_iff_tendsto`: some box has a defect below `1/80` exactly when some torus has
  correction below `1/1280`, exactly when the correction tends to `0`.
* `excess_dichotomy`: either the correction is at least `1/1280` at every side `L ≥ 2`, or it is exponentially small.

Used by name: `Box.log_cube_le`, `Spectral.log_le`, `Box.whole`, `Box.scales` (`Vendor/Whole/Dec23/OneBox/Doubling.lean`).
-/

set_option autoImplicit false

namespace RH.WeakCoupling

open Filter Topology RH.OneBox

/-- `log Z` on the torus of side `L`, for each site. -/
noncomputable def site (Z : ℕ → ℕ → ℕ → ℕ → ℝ) (L : ℕ) : ℝ := Real.log (Z L L L L) / (L : ℝ) ^ 4

/-- The free energy for each site in infinite volume: the infimum over the sides `L ≥ 2`. -/
noncomputable def bulk (Z : ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ := ⨅ L : ℕ, site Z (L + 2)

/-- **The finite-size correction** on the torus of side `L`. -/
noncomputable def excess (Z : ℕ → ℕ → ℕ → ℕ → ℝ) (L : ℕ) : ℝ := Real.log (Z L L L L) - (L : ℝ) ^ 4 * bulk Z

/-- `log Z` is bounded below by a multiple of the volume. -/
def Extensive (Z : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop := ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → -C ≤ site Z L

variable {Z : ℕ → ℕ → ℕ → ℕ → ℝ}

/-- `log Z / L⁴` does not increase with the side. -/
theorem site_anti (h : Box Z) {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) : site Z q ≤ site Z p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have k1 := h.log_cube_le q hp hpq
  have k2 := (h.spec p p p).log_le (fun _ => h.pos _ _ _ _) hp hpq
  unfold site
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have k3 := mul_le_mul_of_nonneg_left k1 hp0.le
  have k4 := mul_le_mul_of_nonneg_left k2 (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 3)
  nlinarith

theorem bddBelow_site (hC : Extensive Z) : BddBelow (Set.range fun L : ℕ => site Z (L + 2)) := by
  obtain ⟨C, hC⟩ := hC
  exact ⟨-C, by rintro _ ⟨L, rfl⟩; exact hC _ (by omega)⟩

theorem bulk_le (hC : Extensive Z) {L : ℕ} (hL : 2 ≤ L) : bulk Z ≤ site Z L := by
  have := ciInf_le (bddBelow_site hC) (L - 2)
  rw [Nat.sub_add_cancel hL] at this
  exact this

/-- **The infimum is the limit.** -/
theorem tendsto_site (h : Box Z) (hC : Extensive Z) : Tendsto (site Z) atTop (𝓝 (bulk Z)) := by
  have ha : Antitone fun L : ℕ => site Z (L + 2) := fun a b hab => site_anti h (by omega) (by omega)
  exact (tendsto_add_atTop_iff_nat 2).1 (tendsto_atTop_ciInf ha (bddBelow_site hC))

theorem excess_eq {L : ℕ} (hL : 2 ≤ L) : excess Z L = (L : ℝ) ^ 4 * (site Z L - bulk Z) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  unfold excess site
  field_simp

theorem excess_nonneg (hC : Extensive Z) {L : ℕ} (hL : 2 ≤ L) : 0 ≤ excess Z L := by
  rw [excess_eq hL]
  exact mul_nonneg (by positivity) (sub_nonneg.2 (bulk_le hC hL))

/-- **The defect of one box is at most sixteen times the finite-size correction of one torus.** -/
theorem defect_le_excess (h : Box Z) (hC : Extensive Z) {L : ℕ} (hL : 2 ≤ L) :
    1 - Z (2 * L) (2 * L) (2 * L) (2 * L) / Z L (2 * L) (2 * L) (2 * L) ^ 2 ≤ 16 * excess Z L := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hP : 0 < Z (2 * L) (2 * L) (2 * L) (2 * L) / Z L (2 * L) (2 * L) (2 * L) ^ 2 :=
    div_pos (h.pos _ _ _ _) (pow_pos (h.pos _ _ _ _) 2)
  -- `log Z(L, (2L)³) ≤ 8 A(L)`
  have k1 := h.log_cube_le L hL (by omega : L ≤ 2 * L)
  have k2 : Real.log (Z L (2 * L) (2 * L) (2 * L)) ≤ 8 * Real.log (Z L L L L) := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (L : ℝ) ^ 3)
    push_cast at k1
    calc _ ≤ _ := k1
      _ = _ := by ring
  -- `A(2L) ≥ 16 L⁴ bulk`
  have k3 := excess_nonneg hC (L := 2 * L) (by omega)
  unfold excess at k3 ⊢
  push_cast at k3
  have k4 := Real.add_one_le_exp (Real.log (Z (2 * L) (2 * L) (2 * L) (2 * L) / Z L (2 * L) (2 * L) (2 * L) ^ 2))
  rw [Real.exp_log hP, Real.log_div (h.pos _ _ _ _).ne' (pow_pos (h.pos _ _ _ _) 2).ne', Real.log_pow] at k4
  push_cast at k4
  nlinarith

/-- One doubling of the torus: `A(4M) ≥ 16 A(2M) - x²/40` when the defect of the box `M × (2M)³` is at most `x/80`. -/
theorem log_double (h : Box Z) {M : ℕ} (hM : 2 ≤ M) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1)
    (h0 : 1 - 1 / 80 * x ≤ Z (2 * M) (2 * M) (2 * M) (2 * M) / Z M (2 * M) (2 * M) (2 * M) ^ 2) :
    16 * Real.log (Z (2 * M) (2 * M) (2 * M) (2 * M)) - x ^ 2 / 40 ≤
      Real.log (Z (2 * (2 * M)) (2 * (2 * M)) (2 * (2 * M)) (2 * (2 * M))) := by
  have hw := h.whole hM (v := 1 / 80 * x) (by positivity) (by linarith) h0
  have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx
  have ht : (0 : ℝ) < 1 - 80 * (1 / 80 * x) ^ 2 := by nlinarith
  have hl := Real.log_le_log (mul_pos ht (pow_pos (h.pos _ _ _ _) 16)) hw
  rw [Real.log_mul ht.ne' (pow_pos (h.pos _ _ _ _) 16).ne', Real.log_pow] at hl
  have hi := Real.one_sub_inv_le_log_of_pos ht
  have hj : (1 - 80 * (1 / 80 * x) ^ 2)⁻¹ ≤ 1 + x ^ 2 / 40 := by
    rw [inv_le_iff_one_le_mul₀ ht]
    nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (sub_nonneg.2 hx2)]
  push_cast at hl
  linarith

/-- **One box makes the finite-size correction small, at the scales `2^(k+1) L₀`.** -/
theorem excess_dyadic (h : Box Z) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 80)
    (h0 : 1 - u ≤ Z (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / Z L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2) (k : ℕ) :
    excess Z (2 * (2 ^ k * L₀)) ≤ (80 * u) ^ 2 ^ (k + 1) / 600 := by
  set y := (80 * u) ^ 2 ^ (k + 1) with hy
  have hb0 : 0 ≤ 80 * u := by positivity
  have hb1 : 80 * u ≤ 1 := by linarith
  have hy0 : 0 ≤ y := by positivity
  set A : ℕ → ℝ := fun j => Real.log (Z (2 * (2 ^ j * L₀)) (2 * (2 ^ j * L₀)) (2 * (2 ^ j * L₀)) (2 * (2 ^ j * L₀)))
    with hA
  have step : ∀ m, 16 * A (k + m) - y / 40 ≤ A (k + m + 1) := fun m => by
    have hM : 2 ≤ 2 ^ (k + m) * L₀ := hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have h1 := log_double h hM (pow_nonneg hb0 (2 ^ (k + m))) (pow_le_one₀ hb0 hb1) (h.scales hL₀ hu0 hu h0 (k + m))
    have e : 2 ^ (k + m + 1) * L₀ = 2 * (2 ^ (k + m) * L₀) := by ring
    have h2 : ((80 * u) ^ 2 ^ (k + m)) ^ 2 ≤ y := by
      rw [← pow_mul, ← pow_succ, hy]
      exact pow_le_pow_of_le_one hb0 hb1 (Nat.pow_le_pow_right (by norm_num) (by omega))
    simp only [hA, e]
    linarith
  have ind : ∀ m, 16 ^ m * (A k - y / 600) ≤ A (k + m) - y / 600 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have := step m
      rw [pow_succ, ← add_assoc]
      linarith
  have hS : 2 ≤ 2 * (2 ^ k * L₀) := by
    have : 1 ≤ 2 ^ k * L₀ := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hS0 : (0 : ℝ) < ((2 * (2 ^ k * L₀) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * (2 ^ k * L₀))
  -- the infimum is at least the value that the induction keeps
  have hbulk : (A k - y / 600) / ((2 * (2 ^ k * L₀) : ℕ) : ℝ) ^ 4 ≤ bulk Z := by
    refine le_ciInf fun L => ?_
    have hbig : L + 2 ≤ 2 * (2 ^ (k + (L + 2)) * L₀) := by
      have h1 : L + 2 < 2 ^ (L + 2) := Nat.lt_two_pow_self
      have h2 : 2 ^ (L + 2) ≤ 2 ^ (k + (L + 2)) * L₀ :=
        (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
      omega
    refine le_trans ?_ (site_anti h (by omega : 2 ≤ L + 2) hbig)
    have e : ((2 * (2 ^ (k + (L + 2)) * L₀) : ℕ) : ℝ) ^ 4 = 16 ^ (L + 2) * ((2 * (2 ^ k * L₀) : ℕ) : ℝ) ^ 4 := by
      push_cast
      rw [pow_add 2 k (L + 2), show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, mul_comm 4 (L + 2), pow_mul]
      ring
    unfold site
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 16 ^ (L + 2) * (A k - y / 600) ≤ A (k + (L + 2)) := by linarith [ind (L + 2)]
    calc _ = 16 ^ (L + 2) * (A k - y / 600) * ((2 * (2 ^ k * L₀) : ℕ) : ℝ) ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
  rw [div_le_iff₀ (by positivity)] at hbulk
  unfold excess
  linarith

/-- **One box makes the finite-size correction exponentially small in the side.** -/
theorem excess_exp (h : Box Z) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {u : ℝ} (hu0 : 0 < u) (hu : u < 1 / 80)
    (h0 : 1 - u ≤ Z (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / Z L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2) {L : ℕ}
    (hL : 2 * L₀ ≤ L) : excess Z L ≤ Real.exp (-(-Real.log (80 * u) / (2 * L₀) * L)) := by
  have hq : L / (2 * L₀) ≠ 0 := (Nat.div_pos hL (by omega)).ne'
  set k := Nat.log 2 (L / (2 * L₀)) with hk
  have l1 : 2 ^ k * (2 * L₀) ≤ L := (Nat.le_div_iff_mul_le (by omega)).1 (Nat.pow_log_le_self 2 hq)
  have l2 : L < 2 ^ (k + 1) * (2 * L₀) :=
    (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_pow_succ_log_self (by norm_num) _)
  set S := 2 * (2 ^ k * L₀) with hS
  have hSL : S ≤ L := by rw [hS]; linarith
  have hLS : L ≤ 2 * S := by rw [hS]; rw [pow_succ] at l2; linarith
  have hS2 : 2 ≤ S := by
    have : 1 ≤ 2 ^ k * L₀ := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hd := excess_dyadic h hL₀ hu0.le hu.le h0 k
  rw [← hS, excess_eq hS2] at hd
  have hS0 : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL₀' : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  have hy0 : (0 : ℝ) < (80 * u) ^ 2 ^ (k + 1) := by positivity
  -- the power of `80u` is an exponential in `L`
  have hexp : (80 * u) ^ 2 ^ (k + 1) ≤ Real.exp (-(-Real.log (80 * u) / (2 * L₀) * L)) := by
    have hlog : Real.log (80 * u) < 0 := Real.log_neg (by positivity) (by linarith)
    rw [← Real.exp_log hy0, Real.log_pow, Real.exp_le_exp]
    have hle : (L : ℝ) / (2 * L₀) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast l2.le
    calc _ ≤ (L : ℝ) / (2 * L₀) * Real.log (80 * u) := mul_le_mul_of_nonpos_right hle hlog.le
      _ = _ := by ring
  refine le_trans ?_ hexp
  rw [excess_eq (hS2.trans hSL)]
  have h1 : (L : ℝ) ^ 4 ≤ 16 * (S : ℝ) ^ 4 := by
    have : (L : ℝ) ≤ 2 * S := by exact_mod_cast hLS
    calc (L : ℝ) ^ 4 ≤ (2 * S) ^ 4 := pow_le_pow_left₀ hL0.le this 4
      _ = _ := by ring
  have h2 := site_anti h hS2 hSL
  by_cases hs : 0 ≤ site Z S - bulk Z
  · calc (L : ℝ) ^ 4 * (site Z L - bulk Z) ≤ (L : ℝ) ^ 4 * (site Z S - bulk Z) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 16 * (S : ℝ) ^ 4 * (site Z S - bulk Z) := mul_le_mul_of_nonneg_right h1 hs
      _ ≤ _ := by nlinarith
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans hy0.le

/-! ## The criterion -/

/-- Some box has a defect below `1/80` (`RH.OneBox.SmallBox` for any `Z`). -/
def Small (Z : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∃ L₀ : ℕ, 2 ≤ L₀ ∧ 1 - Z (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / Z L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2 < 1 / 80

theorem small_of_excess (h : Box Z) (hC : Extensive Z) {L : ℕ} (hL : 2 ≤ L) (he : excess Z L < 1 / 1280) : Small Z :=
  ⟨L, hL, by linarith [defect_le_excess h hC hL]⟩

/-- A small box makes the correction at most `e^{-cL}` from some side on. -/
theorem exp_of_small (h : Box Z) (hs : Small Z) :
    ∃ c : ℝ, 0 < c ∧ ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L → excess Z L ≤ Real.exp (-(c * L)) := by
  obtain ⟨L₀, hL₀, hb⟩ := hs
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt hb (by norm_num : (0 : ℝ) < 1 / 80))
  have hu0 : 0 < u := (le_max_right _ _).trans_lt hu1
  have hbu := (le_max_left _ _).trans hu1.le
  have hL₀' : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  exact ⟨-Real.log (80 * u) / (2 * L₀),
    div_pos (neg_pos.2 (Real.log_neg (by positivity) (by linarith))) (by positivity), 2 * L₀,
    fun L hL => excess_exp h hL₀ hu0 hu2 (by linarith) hL⟩

theorem tendsto_of_exp (hC : Extensive Z)
    (h : ∃ c : ℝ, 0 < c ∧ ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L → excess Z L ≤ Real.exp (-(c * L))) :
    Tendsto (excess Z) atTop (𝓝 0) := by
  obtain ⟨c, hc, L₁, hL₁⟩ := h
  have h1 : Tendsto (fun L : ℕ => Real.exp (-(c * L))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · exact (eventually_ge_atTop 2).mono fun L hL => excess_nonneg hC hL
  · exact (eventually_ge_atTop L₁).mono hL₁

theorem excess_of_tendsto (h : Tendsto (excess Z) atTop (𝓝 0)) : ∃ L : ℕ, 2 ≤ L ∧ excess Z L < 1 / 1280 :=
  ((eventually_ge_atTop 2).and (h.eventually (gt_mem_nhds (by norm_num)))).exists

/-- **One box is small exactly when one torus has a small finite-size correction.** -/
theorem small_iff_excess (h : Box Z) (hC : Extensive Z) : Small Z ↔ ∃ L : ℕ, 2 ≤ L ∧ excess Z L < 1 / 1280 :=
  ⟨fun hs => excess_of_tendsto (tendsto_of_exp hC (exp_of_small h hs)), fun ⟨_, hL, he⟩ => small_of_excess h hC hL he⟩

/-- **One box is small exactly when the finite-size correction tends to zero.** -/
theorem small_iff_tendsto (h : Box Z) (hC : Extensive Z) : Small Z ↔ Tendsto (excess Z) atTop (𝓝 0) :=
  ⟨fun hs => tendsto_of_exp hC (exp_of_small h hs), fun ht => (small_iff_excess h hC).2 (excess_of_tendsto ht)⟩

/-- **The alternative**: the finite-size correction is at least `1/1280` at every side, or it is exponentially small. -/
theorem excess_dichotomy (h : Box Z) (hC : Extensive Z) :
    (∀ L : ℕ, 2 ≤ L → 1 / 1280 ≤ excess Z L) ∨
      ∃ c : ℝ, 0 < c ∧ ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L → excess Z L ≤ Real.exp (-(c * L)) := by
  by_cases hs : Small Z
  · exact Or.inr (exp_of_small h hs)
  · refine Or.inl fun L hL => ?_
    by_contra hcon
    exact hs (small_of_excess h hC hL (not_le.1 hcon))

end RH.WeakCoupling

#print axioms RH.WeakCoupling.tendsto_site
#print axioms RH.WeakCoupling.defect_le_excess
#print axioms RH.WeakCoupling.excess_dyadic
#print axioms RH.WeakCoupling.excess_exp
#print axioms RH.WeakCoupling.small_iff_excess
#print axioms RH.WeakCoupling.small_iff_tendsto
#print axioms RH.WeakCoupling.excess_dichotomy
