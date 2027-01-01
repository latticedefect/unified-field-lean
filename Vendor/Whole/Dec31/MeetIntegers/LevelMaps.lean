import Vendor.Whole.Dec31.MeetIntegers.LevelSpace

/-!
# From level `M` to level `N`, `M ∣ N`: the zeros in the strip do not change, and the level spaces embed with their flows

Tom, 2027-01-01: "keep going on gln".

constantterm/gln's flow has one compact part, the kernel of its time (`Flow.ker`, `Challenge.lean` line 10700). For the idèle class
group of `ℚ` it is `Ẑ^× = lim (ℤ/N)ˣ`, and a representation of it factors through some level `N`. `LevelSpace.lean` has the space at one
level. Here the levels are put together.

* **`factor_ne_zero`**: for `Re s > 0` each Euler factor `1 − χ(p) p^{−s}` is nonzero, since `|χ(p) p^{−s}| ≤ p^{−Re s} < 1`.
* **`zero_changeLevel_iff`**: so in the strip `L(χ lifted to N, s) = 0` exactly when `L(χ, s) = 0`
  (Mathlib's `DirichletCharacter.LFunction_changeLevel`).
* **`lift`**: the zeros in the strip of `L(χ)` and of its lift are the same points: a bijection that keeps the ordinates.
* **`emb`**: the level-`M` space sits in the level-`N` space, the coordinate of `(χ, ρ)` going to that of `(χ lifted, ρ)`. It is an
  isometry (`norm_emb`), and the flow of `ℝ × (ℤ/N)ˣ` restricts to the flow of `ℝ × (ℤ/M)ˣ` through `(ℤ/N)ˣ → (ℤ/M)ˣ`
  (`act_emb`). The levels form a directed system of unitary flows, as `Ẑ^×` is the limit of the `(ℤ/N)ˣ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers.LevelMaps

open Complex DirichletCharacter RH.MeetIntegers RH.MeetIntegers.DirichletZeros RH.MeetIntegers.LevelSpace

variable {M N : ℕ} [NeZero M] [NeZero N]

omit [NeZero M] in
/-- **An Euler factor does not vanish right of the imaginary axis.** -/
theorem factor_ne_zero (χ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - χ p * (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : χ p * (p : ℂ) ^ (-s) = 1 := by linear_combination -h
  have h2 : ‖χ p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, norm_natCast_cpow_of_pos hp.pos, neg_re]
    have hχ : ‖χ p‖ ≤ 1 := χ.norm_le_one _
    have hpw : (p : ℝ) ^ (-s.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
    calc ‖χ p‖ * (p : ℝ) ^ (-s.re) ≤ 1 * (p : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right hχ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ < 1 := by rw [one_mul]; exact hpw
  rw [h1, norm_one] at h2
  exact lt_irrefl _ h2

/-- **In the strip the lift has the same zeros.** -/
theorem zero_changeLevel_iff (hMN : M ∣ N) (χ : DirichletCharacter ℂ M) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    LFunction (changeLevel hMN χ) s = 0 ↔ LFunction χ s = 0 := by
  have hs : s ≠ 1 := fun e => by rw [e, one_re] at h1; exact lt_irrefl _ h1
  rw [LFunction_changeLevel hMN χ (Or.inr hs), mul_eq_zero, or_iff_left]
  rw [Finset.prod_eq_zero_iff]
  rintro ⟨p, hp, hz⟩
  exact factor_ne_zero χ (Nat.prime_of_mem_primeFactors hp) h0 hz

/-- The zeros of `L(χ)` in the strip, as zeros of the lift. -/
def lift (hMN : M ∣ N) {χ : DirichletCharacter ℂ M} (ρ : Zc χ) : Zc (changeLevel hMN χ) :=
  ⟨ρ.val, ρ.2.1, ρ.2.2.1, (zero_changeLevel_iff hMN χ ρ.2.1 ρ.2.2.1).2 ρ.2.2.2⟩

theorem ordc_lift (hMN : M ∣ N) {χ : DirichletCharacter ℂ M} (ρ : Zc χ) : ordc (lift hMN ρ) = ordc ρ := rfl

/-- The map of the pairs `(χ, ρ)` from level `M` to level `N`. -/
def up (hMN : M ∣ N) (x : Pt M) : Pt N := ⟨changeLevel hMN x.1, lift hMN x.2⟩

theorem up_injective (hMN : M ∣ N) : Function.Injective (up hMN) := by
  rintro ⟨χ, ρ⟩ ⟨ψ, σ⟩ h
  have h1 : changeLevel hMN χ = changeLevel hMN ψ := congrArg Sigma.fst h
  have hχ := changeLevel_injective hMN h1
  subst hχ
  have h2 := (Sigma.mk.inj_iff.1 h).2
  have h3 : (lift hMN ρ).val = (lift hMN σ).val := by
    have := congrArg (fun z : Σ χ : DirichletCharacter ℂ N, Zc χ => (z.2.val : ℂ)) h
    simpa [up] using this
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext h3))

/-- The level-`M` coordinates, extended by zero. -/
def extendZero (hMN : M ∣ N) (a : Pt M → ℂ) : Pt N → ℂ := Function.extend (up hMN) a 0

theorem extendZero_up (hMN : M ∣ N) (a : Pt M → ℂ) (x : Pt M) : extendZero hMN a (up hMN x) = a x :=
  (up_injective hMN).extend_apply a 0 x

theorem extendZero_off (hMN : M ∣ N) (a : Pt M → ℂ) {y : Pt N} (hy : y ∉ Set.range (up hMN)) : extendZero hMN a y = 0 := by
  unfold extendZero
  rw [Function.extend_apply' _ _ _ (by simpa using hy)]; rfl

/-- **The level-`M` space in the level-`N` space.** -/
def emb (hMN : M ∣ N) (a : HN M) : HN N :=
  ⟨extendZero hMN a, (memℓp_gen_iff (by rw [two_toReal]; norm_num)).2 (by
    have h := (memℓp_gen_iff (p := 2) (by rw [two_toReal]; norm_num)).1 a.2
    have e : (fun y => ‖extendZero hMN a y‖ ^ (2 : ENNReal).toReal) ∘ up hMN = fun x => ‖a x‖ ^ (2 : ENNReal).toReal := by
      funext x; simp only [Function.comp, extendZero_up]
    refine ((up_injective hMN).summable_iff fun y hy => ?_).1 (e ▸ h)
    rw [extendZero_off hMN a hy, norm_zero, Real.zero_rpow (by rw [two_toReal]; norm_num)])⟩

theorem emb_apply_up (hMN : M ∣ N) (a : HN M) (x : Pt M) : emb hMN a (up hMN x) = a x := extendZero_up hMN a x

theorem emb_apply_off (hMN : M ∣ N) (a : HN M) {y : Pt N} (hy : y ∉ Set.range (up hMN)) : emb hMN a y = 0 :=
  extendZero_off hMN a hy

/-- **It is an isometry.** -/
theorem norm_emb (hMN : M ∣ N) (a : HN M) : ‖emb hMN a‖ = ‖a‖ := by
  have h1 := lp.norm_rpow_eq_tsum (p := 2) (by rw [two_toReal]; norm_num) (emb hMN a)
  have h2 := lp.norm_rpow_eq_tsum (p := 2) (by rw [two_toReal]; norm_num) a
  have e : ‖emb hMN a‖ ^ (2 : ENNReal).toReal = ‖a‖ ^ (2 : ENNReal).toReal := by
    rw [h1, h2]
    have hs : Function.support (fun y => ‖emb hMN a y‖ ^ (2 : ENNReal).toReal) ⊆ Set.range (up hMN) := by
      intro y hy
      by_contra hc
      apply hy
      simp only
      rw [emb_apply_off hMN a hc, norm_zero, Real.zero_rpow (by rw [two_toReal]; norm_num)]
    rw [← (up_injective hMN).tsum_eq hs]
    exact tsum_congr fun x => by rw [emb_apply_up]
  rw [two_toReal] at e
  exact (Real.rpow_left_injOn (by norm_num : (2 : ℝ) ≠ 0) |>.eq_iff (norm_nonneg _) (norm_nonneg _)).1 e

omit [NeZero M] [NeZero N] in
theorem changeLevel_unit (hMN : M ∣ N) (χ : DirichletCharacter ℂ M) (u : (ZMod N)ˣ) :
    changeLevel hMN χ u = χ (ZMod.unitsMap hMN u) := by
  rw [changeLevel_eq_cast_of_dvd, ZMod.unitsMap_val]

theorem phase_up (hMN : M ∣ N) (t : ℝ) (u : (ZMod N)ˣ) (x : Pt M) :
    phase t u (up hMN x) = phase t (ZMod.unitsMap hMN u) x := by
  rw [phase, phase]
  show changeLevel hMN x.1 u * _ = _
  rw [changeLevel_unit]; rfl

/-- **The flows agree.** The flow of `ℝ × (ℤ/N)ˣ` on the image of level `M` is the flow of `ℝ × (ℤ/M)ˣ`, through `(ℤ/N)ˣ → (ℤ/M)ˣ`. -/
theorem act_emb (hMN : M ∣ N) (t : ℝ) (u : (ZMod N)ˣ) (a : HN M) :
    act t u (emb hMN a) = emb hMN (act t (ZMod.unitsMap hMN u) a) := by
  ext y
  rw [act_apply]
  by_cases hy : y ∈ Set.range (up hMN)
  · obtain ⟨x, rfl⟩ := hy
    rw [emb_apply_up, emb_apply_up, act_apply, phase_up]
  · rw [emb_apply_off hMN _ hy, emb_apply_off hMN _ hy, mul_zero]

end RH.MeetIntegers.LevelMaps
