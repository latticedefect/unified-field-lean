import Vendor.Whole.Dec25.RootIILimit.HeatMode
import Vendor.Whole.Dec24.GravityLaw.Greybody.Whiting.HolomorphicODE
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# The free lattice: the flips and their entropy are bounded in the number of points, and the heat grows like `log n`

The modes of the linear Gowdy lattice of `n + 1` points on a circle of length `L` have the frequencies `latFreq L n k = 2 ((n+1)/L) sin (πk/(n+1))`, `k = 1, …, n` (`HeatRing.lean` proves that
they solve `IsLinearWave`); the mode `k = 0` has no frequency and is left out. Each starts in its lowest state at the time `0`.

* `exists_mode`: the mode exists, for every frequency.
* **`number_uniform`**: the number of quanta of all the modes at the time `t ≥ 0` is at most `(π²/96) L² e^{3t}`, for every `n`.
* **`entropy_uniform`**: the sum of the entropies `entr` is at most a number that depends on `L` and `t` and not on `n`.
* **`survival_uniform`**: the product of `1/|α_k|` over the modes, the probability that no mode has left its lowest state (`HeatWave.lean`), is at least `exp (−(π²/192) L² e^{3t})`.
* **`heat_ge_log`, `heat_le_log`**: for every `t > 0` there are `δ > 0` and `K` with `δ log (n + 1) − K ≤ heat ≤ (e^{2t} L/4)(1 + log (n+1))` for every `n`.
* **`flips_not_heat`**: the four together. **`smeared_speed`**: the mean square velocity of a field smeared with weights `c_k` is at most `(2π/L) ∑ k c_k²`, whatever the heat.

So on the free lattice what is uniform in the number of points is the number of flips and their entropy, and the heat is not. The computation of `FlipOpen.lean` (floating point) is a theorem here, with
bounds in the place of its numbers. Nothing here is about the table.

Used by name: `HeatMode.lean`; `exists_pair_solution` (`Greybody/Whiting/HolomorphicODE.lean`). New: the statements above. The upper bound of the heat was `sum_above_log` (`SpeedFree.lean`) for
frequencies `≥ ck` with a condition on the time; here it has no condition.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.RootIILimit.Heat

open Filter Topology RH.GravityLaw.RootIILimit.Free Finset

/-- **The mode exists**, for every frequency. -/
theorem exists_mode {ω : ℝ} (hω : 0 < ω) : ∃ a b p q, Mode ω a b p q := by
  have hs : 0 < √(2 * ω) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨R, P, R0, P0, h⟩ := RH.GravityLaw.Greybody.Whiting.exists_pair_solution (U := Set.univ) isOpen_univ convex_univ (f := fun _ => 1)
    (g := fun z => -((ω : ℂ) * Complex.exp (-z)) ^ 2) (by fun_prop) (by fun_prop) (Set.mem_univ (0 : ℂ)) ((1 / √(2 * ω) : ℝ) : ℂ) (Complex.I * ((-ω * (1 / √(2 * ω)) : ℝ) : ℂ))
  have hR : ∀ t : ℝ, HasDerivAt R (P t) t := fun t => by have := (h t (Set.mem_univ _)).1; rwa [one_mul] at this
  have hP : ∀ t : ℝ, HasDerivAt P (((-(freq ω t) ^ 2 : ℝ) : ℂ) * R t) t := fun t => by
    have := (h t (Set.mem_univ _)).2
    simpa [freq] using this
  have im : ∀ {F : ℂ → ℂ} {F' : ℂ} {t : ℝ}, HasDerivAt F F' t → HasDerivAt (fun x : ℝ => (F x).im) F'.im t := fun {F F' t} hF => by
    have := (hF.const_mul (-Complex.I)).real_of_complex
    simpa using this
  refine ⟨fun t => (R t).re, fun t => (R t).im, fun t => (P t).re, fun t => (P t).im, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun t => (hR t).real_of_complex
  · exact fun t => im (hR t)
  · exact fun t => (hP t).real_of_complex.congr_deriv (by rw [Complex.re_ofReal_mul])
  · exact fun t => (im (hP t)).congr_deriv (by rw [Complex.im_ofReal_mul])
  · simp only [Complex.ofReal_zero, R0]; exact Complex.ofReal_re _
  · simp only [Complex.ofReal_zero, R0]; exact Complex.ofReal_im _
  · simp only [Complex.ofReal_zero, P0]; simp
  · simp only [Complex.ofReal_zero, P0, R0]; simp

/-- The frequency of the mode `k` of the lattice of `n + 1` points at the time `0`. -/
def latFreq (L : ℝ) (n k : ℕ) : ℝ := 2 * (((n : ℝ) + 1) / L) * Real.sin (Real.pi * k / (n + 1))

section freq

variable {L : ℝ} (hL : 0 < L) {n k : ℕ}
include hL

theorem latFreq_le : latFreq L n k ≤ 2 * Real.pi * k / L := by
  have h := Real.sin_le (show 0 ≤ Real.pi * k / (n + 1) by positivity)
  calc latFreq L n k ≤ 2 * (((n : ℝ) + 1) / L) * (Real.pi * k / (n + 1)) := by unfold latFreq; gcongr
    _ = _ := by field_simp

theorem latFreq_ge (h : 2 * k ≤ n + 1) : 4 / L * k ≤ latFreq L n k := by
  have hk : (2 : ℝ) * k ≤ n + 1 := by exact_mod_cast h
  have h1 := Real.mul_le_sin (show 0 ≤ Real.pi * k / (n + 1) by positivity) (by
    rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos])
  calc 4 / L * k = 2 * (((n : ℝ) + 1) / L) * (2 / Real.pi * (Real.pi * k / (n + 1))) := by
        have := Real.pi_pos.ne'
        field_simp; ring
    _ ≤ _ := by unfold latFreq; gcongr

omit hL in
theorem latFreq_symm (h : k ≤ n + 1) : latFreq L n (n + 1 - k) = latFreq L n k := by
  unfold latFreq
  congr 1
  rw [← Real.sin_pi_sub (Real.pi * k / (n + 1)), Nat.cast_sub h]
  congr 1; push_cast; field_simp

/-- The frequency is at least `4/L` times the distance of `k` from `0` and from `n + 1`. -/
theorem latFreq_ge' (h1 : 1 ≤ k) (h2 : k ≤ n) : ∃ m : ℕ, 1 ≤ m ∧ (m = k ∨ m = n + 1 - k) ∧ 4 / L * m ≤ latFreq L n k := by
  rcases le_total (2 * k) (n + 1) with h | h
  · exact ⟨k, h1, Or.inl rfl, latFreq_ge hL h⟩
  · refine ⟨n + 1 - k, by omega, Or.inr rfl, ?_⟩
    rw [← latFreq_symm (by omega : k ≤ n + 1)]
    exact latFreq_ge hL (by omega)

theorem latFreq_pos (h1 : 1 ≤ k) (h2 : k ≤ n) : 0 < latFreq L n k := by
  obtain ⟨m, h, -, hm⟩ := latFreq_ge' hL h1 h2
  have : (1 : ℝ) ≤ m := by exact_mod_cast h
  exact lt_of_lt_of_le (by positivity) hm

omit hL in
/-- A sum over the modes of a nonnegative function of the distance is at most twice the sum over `1, …, n`. -/
theorem sum_dist {f g : ℕ → ℝ} (hg : ∀ m, 0 ≤ g m) (h : ∀ k ∈ Icc 1 n, ∃ m : ℕ, 1 ≤ m ∧ (m = k ∨ m = n + 1 - k) ∧ f k ≤ g m) :
    ∑ k ∈ Icc 1 n, f k ≤ 2 * ∑ k ∈ Icc 1 n, g k := by
  have h1 : ∀ k ∈ Icc 1 n, f k ≤ g k + g (n + 1 - k) := fun k hk => by
    obtain ⟨m, -, hm | hm, h2⟩ := h k hk
    · rw [hm] at h2; linarith [hg (n + 1 - k)]
    · rw [hm] at h2; linarith [hg k]
  have h2 : ∑ k ∈ Icc 1 n, g (n + 1 - k) = ∑ k ∈ Icc 1 n, g k :=
    Finset.sum_bij' (fun k _ => n + 1 - k) (fun k _ => n + 1 - k) (fun k hk => by rw [Finset.mem_Icc] at hk ⊢; omega) (fun k hk => by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun k hk => by rw [Finset.mem_Icc] at hk; omega) (fun k hk => by rw [Finset.mem_Icc] at hk; omega) fun _ _ => rfl
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, h2, two_mul]

end freq

/-- **The modes of the lattice of `n + 1` points, each in its lowest state at the time `0`.** -/
def LatModes (L : ℝ) (n : ℕ) (a b p q : ℕ → ℝ → ℝ) : Prop := ∀ k ∈ Icc 1 n, Mode (latFreq L n k) (a k) (b k) (p k) (q k)

theorem exists_latModes {L : ℝ} (hL : 0 < L) (n : ℕ) : ∃ a b p q, LatModes L n a b p q := by
  have h : ∀ k, ∃ a b p q, k ∈ Icc 1 n → Mode (latFreq L n k) a b p q := fun k => by
    by_cases hk : k ∈ Icc 1 n
    · obtain ⟨a, b, p, q, h⟩ := exists_mode (latFreq_pos hL (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2)
      exact ⟨a, b, p, q, fun _ => h⟩
    · exact ⟨0, 0, 0, 0, fun h => absurd h hk⟩
  choose a b p q h using h
  exact ⟨a, b, p, q, h⟩

section uniform

variable {L : ℝ} (hL : 0 < L) {n : ℕ} {a b p q : ℕ → ℝ → ℝ} (H : LatModes L n a b p q) {t : ℝ} (ht : 0 ≤ t)
include hL H ht

theorem occ_dist {k : ℕ} (hk : k ∈ Icc 1 n) : ∃ m : ℕ, 1 ≤ m ∧ (m = k ∨ m = n + 1 - k) ∧
    occ (latFreq L n k) (a k) (b k) (p k) (q k) t ≤ L ^ 2 * Real.exp (3 * t) / 32 * (1 / (m : ℝ) ^ 2) ∧
    heat (latFreq L n k) (a k) (b k) (p k) (q k) t ≤ L * Real.exp (2 * t) / 8 * (1 / (m : ℝ)) := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
  obtain ⟨m, m1, m2, m3⟩ := latFreq_ge' hL h1 h2
  have hω := latFreq_pos hL h1 h2
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast m1
  have hm0 : (0 : ℝ) < m := by linarith
  have k1 := occ_le hω (H k hk) ht
  have hW := freq_pos hω t
  have k2 : 4 / L * m * Real.exp (-t) ≤ freq (latFreq L n k) t := mul_le_mul_of_nonneg_right m3 (Real.exp_pos _).le
  have k0 : 0 < 4 / L * m * Real.exp (-t) := by positivity
  have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  refine ⟨m, m1, m2, ?_, ?_⟩
  · refine k1.trans ?_
    calc Real.exp t / (2 * freq (latFreq L n k) t ^ 2) ≤ Real.exp t / (2 * (4 / L * m * Real.exp (-t)) ^ 2) := by gcongr
      _ = _ := by
        rw [Real.exp_neg, show 3 * t = t + t + t by ring, Real.exp_add, Real.exp_add]; field_simp; ring
  · rw [heat_eq_occ hω (H k hk)]
    calc freq (latFreq L n k) t * occ (latFreq L n k) (a k) (b k) (p k) (q k) t ≤ freq (latFreq L n k) t * (Real.exp t / (2 * freq (latFreq L n k) t ^ 2)) := by gcongr
      _ = Real.exp t / (2 * freq (latFreq L n k) t) := by field_simp
      _ ≤ Real.exp t / (2 * (4 / L * m * Real.exp (-t))) := by gcongr
      _ = _ := by rw [Real.exp_neg, two_mul t, Real.exp_add]; field_simp; ring

/-- **The number of flipped quanta is bounded in the number of points.** -/
theorem number_uniform : ∑ k ∈ Icc 1 n, occ (latFreq L n k) (a k) (b k) (p k) (q k) t ≤ Real.pi ^ 2 / 96 * L ^ 2 * Real.exp (3 * t) := by
  refine (sum_dist (g := fun m => L ^ 2 * Real.exp (3 * t) / 32 * (1 / (m : ℝ) ^ 2)) (fun m => by positivity) fun k hk => ?_).trans ?_
  · obtain ⟨m, h1, h2, h3, -⟩ := occ_dist hL H ht hk; exact ⟨m, h1, h2, h3⟩
  rw [← Finset.mul_sum]
  have h := hasSum_zeta_two.summable.sum_le_tsum (Icc 1 n) fun k _ => by positivity
  rw [hasSum_zeta_two.tsum_eq] at h
  have h0 : 0 ≤ L ^ 2 * Real.exp (3 * t) / 32 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h h0]

/-- **The entropy of the flips is bounded in the number of points.** -/
theorem entropy_uniform : ∑ k ∈ Icc 1 n, entr (occ (latFreq L n k) (a k) (b k) (p k) (q k) t) ≤
    12 * (L ^ 2 * Real.exp (3 * t) / 32) ^ (3 / 4 : ℝ) * ∑' m : ℕ, ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  set C := L ^ 2 * Real.exp (3 * t) / 32 with hC
  have hC0 : 0 < C := by positivity
  refine (sum_dist (g := fun m => 6 * C ^ (3 / 4 : ℝ) * ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹) (fun m => by positivity) fun k hk => ?_).trans ?_
  · obtain ⟨m, h1, h2, h3, -⟩ := occ_dist hL H ht hk
    refine ⟨m, h1, h2, ?_⟩
    have hm : (0 : ℝ) < m := by exact_mod_cast h1
    refine (entr_le (occ_nonneg ..)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Real.rpow_le_rpow (occ_nonneg ..) h3 (by norm_num)).trans (le_of_eq ?_)
    rw [Real.mul_rpow hC0.le (by positivity), one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hm.le]
    norm_num
  rw [← Finset.mul_sum]
  have h := (Real.summable_nat_rpow_inv.2 (show (1 : ℝ) < 3 / 2 by norm_num)).sum_le_tsum (Icc 1 n) fun k _ => by positivity
  have h0 : 0 ≤ 6 * C ^ (3 / 4 : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h h0]

/-- **The probability that nothing has flipped is bounded away from `0` in the number of points.** -/
theorem survival_uniform : Real.exp (-(Real.pi ^ 2 / 192 * L ^ 2 * Real.exp (3 * t))) ≤ ∏ k ∈ Icc 1 n, 1 / ‖al (latFreq L n k) (a k) (b k) (p k) (q k) t‖ := by
  have h1 : ∀ k ∈ Icc 1 n, Real.exp (-(occ (latFreq L n k) (a k) (b k) (p k) (q k) t / 2)) ≤ 1 / ‖al (latFreq L n k) (a k) (b k) (p k) (q k) t‖ := fun k hk => by
    have hω := latFreq_pos hL (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2
    have e := bogoliubov hω (H k hk) t
    have h0 := occ_nonneg (latFreq L n k) (a k) (b k) (p k) (q k) t
    set B := occ (latFreq L n k) (a k) (b k) (p k) (q k) t
    set A := ‖al (latFreq L n k) (a k) (b k) (p k) (q k) t‖
    have hA : 0 ≤ A := norm_nonneg _
    have hA1 : 0 < A := by by_contra h; have : A = 0 := le_antisymm (not_lt.1 h) hA; rw [this] at e; linarith
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le hA1 (le_of_sq_le_sq ?_ (Real.exp_pos _).le)
    rw [← Real.exp_nat_mul]
    have := Real.add_one_le_exp B
    push_cast
    rw [mul_div_cancel₀ _ two_ne_zero]
    linarith
  refine le_trans ?_ (Finset.prod_le_prod (fun k _ => (Real.exp_pos _).le) h1)
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_neg_distrib, ← Finset.sum_div]
  have := number_uniform hL H ht
  linarith

/-- **The mean square velocity of a smeared field is bounded in the number of points** by its weights `c`: the sum of `c_k² |u_k'|²` is at most `(2π/L) ∑ k c_k²`. The heat does not enter. -/
theorem smeared_speed (c : ℕ → ℝ) : ∑ k ∈ Icc 1 n, c k ^ 2 * (p k t ^ 2 + q k t ^ 2) ≤ 2 * Real.pi / L * ∑ k ∈ Icc 1 n, k * c k ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hω := latFreq_pos hL (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2
  have h := (mode_velocity hω (H k hk) ht).trans (latFreq_le hL)
  calc c k ^ 2 * (p k t ^ 2 + q k t ^ 2) ≤ c k ^ 2 * (2 * Real.pi * k / L) := by gcongr
    _ = _ := by ring

/-- The heat of the lattice is at most a multiple of `1 + log (n + 1)`, at every time. -/
theorem heat_le_log : ∑ k ∈ Icc 1 n, heat (latFreq L n k) (a k) (b k) (p k) (q k) t ≤ L * Real.exp (2 * t) / 4 * (1 + Real.log (n + 1)) := by
  refine (sum_dist (g := fun m => L * Real.exp (2 * t) / 8 * (1 / (m : ℝ))) (fun m => by positivity) fun k hk => ?_).trans ?_
  · obtain ⟨m, h1, h2, -, h3⟩ := occ_dist hL H ht hk; exact ⟨m, h1, h2, h3⟩
  rw [← Finset.mul_sum]
  have h2 := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at h2
  push_cast at h2
  have h3 : Real.log n ≤ Real.log (n + 1) := by
    rcases n.eq_zero_or_pos with h | h
    · rw [h]; simp
    · exact Real.log_le_log (by exact_mod_cast h) (by linarith)
  simp only [one_div]
  have h0 : 0 ≤ L * Real.exp (2 * t) / 8 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right h3 1)) h0]

end uniform

/-- **The heat of the lattice grows at least like `log n`**, at every time `t > 0`. -/
theorem heat_ge_log {L : ℝ} (hL : 0 < L) {t : ℝ} (ht : 0 < t) : ∃ δ K : ℝ, 0 < δ ∧ ∀ (n : ℕ) (a b p q : ℕ → ℝ → ℝ), LatModes L n a b p q →
    δ * Real.log (n + 1) - K ≤ ∑ k ∈ Icc 1 n, heat (latFreq L n k) (a k) (b k) (p k) (q k) t := by
  have he : 0 < Real.exp t - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 ht)
  have he' : 0 < 1 - Real.exp (-t) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  -- the modes that are fast enough
  set Ω := max (Real.exp t) ((1 + 3 * t * Real.exp (2 * t)) / (Real.exp t - 1)) with hΩ
  set k₀ := ⌈Ω * L / 4⌉₊ + 1 with hk₀
  set δ := 3 * (1 - Real.exp (-t)) ^ 2 / 256 * (L / (2 * Real.pi)) * Real.exp t with hδ
  have hδ0 : 0 < δ := by have := Real.pi_pos; positivity
  refine ⟨δ, δ * (1 + Real.log k₀ + Real.log 2), hδ0, fun n a b p q H => ?_⟩
  set m := (n + 1) / 2 with hm
  have h0 : ∀ k ∈ Icc 1 n, 0 ≤ heat (latFreq L n k) (a k) (b k) (p k) (q k) t := fun k hk => by
    have hω := latFreq_pos hL (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2
    rw [heat_eq_occ hω (H k hk)]
    exact mul_nonneg (freq_pos hω t).le (occ_nonneg ..)
  have h1 : ∀ k ∈ Finset.Ioc k₀ m, δ * (k : ℝ)⁻¹ ≤ heat (latFreq L n k) (a k) (b k) (p k) (q k) t := fun k hk => by
    obtain ⟨c1, c2⟩ := Finset.mem_Ioc.1 hk
    have c3 : 1 ≤ k := by omega
    have c4 : k ≤ n := by omega
    have hω := latFreq_pos hL c3 c4
    have d1 : Ω ≤ latFreq L n k := by
      refine le_trans ?_ (latFreq_ge hL (by omega))
      have e1 := Nat.le_ceil (Ω * L / 4)
      have e2 : (⌈Ω * L / 4⌉₊ : ℝ) ≤ k := by exact_mod_cast (by omega : ⌈Ω * L / 4⌉₊ ≤ k)
      rw [div_mul_eq_mul_div, le_div_iff₀ hL]
      linarith
    have d2 : 1 ≤ freq (latFreq L n k) t := by
      have := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans d1) (Real.exp_pos (-t)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    have d3 : 1 + 3 * t * Real.exp (2 * t) ≤ latFreq L n k * (Real.exp t - 1) := (div_le_iff₀ he).1 ((le_max_right _ _).trans d1)
    refine le_trans ?_ (heat_lower hω (H k (Finset.mem_Icc.2 ⟨c3, c4⟩)) ht.le d2 d3)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast c3
    have d4 : freq (latFreq L n k) t ≤ 2 * Real.pi * k / L * Real.exp (-t) := mul_le_mul_of_nonneg_right (latFreq_le hL) (Real.exp_pos _).le
    have hW := freq_pos hω t
    calc δ * (k : ℝ)⁻¹ = 3 * (1 - Real.exp (-t)) ^ 2 / (256 * (2 * Real.pi * k / L * Real.exp (-t))) := by
          have := Real.pi_pos.ne'
          rw [hδ, Real.exp_neg]; field_simp
      _ ≤ _ := by gcongr
  have h2 : ∑ k ∈ Finset.Ioc k₀ m, heat (latFreq L n k) (a k) (b k) (p k) (q k) t ≤ ∑ k ∈ Icc 1 n, heat (latFreq L n k) (a k) (b k) (p k) (q k) t :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by rw [Finset.mem_Ioc] at hk; rw [Finset.mem_Icc]; omega) fun k hk _ => h0 k hk
  refine le_trans ?_ ((Finset.sum_le_sum h1).trans h2)
  rw [← Finset.mul_sum]
  have h3 : Real.log (n + 1) - Real.log 2 - (1 + Real.log k₀) ≤ ∑ k ∈ Finset.Ioc k₀ m, (k : ℝ)⁻¹ := by
    have e1 := log_add_one_le_harmonic m
    have e2 := harmonic_le_one_add_log k₀
    rw [harmonic_eq_sum_Icc] at e1 e2
    push_cast at e1 e2
    have e3 : Real.log (n + 1) - Real.log 2 ≤ Real.log ((m : ℝ) + 1) := by
      rw [← Real.log_div (by positivity) two_ne_zero]
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ two_pos]
      have : n + 1 ≤ (m + 1) * 2 := by omega
      exact_mod_cast this
    have e4 : ∑ k ∈ Icc 1 m, (k : ℝ)⁻¹ ≤ ∑ k ∈ Icc 1 k₀, (k : ℝ)⁻¹ + ∑ k ∈ Finset.Ioc k₀ m, (k : ℝ)⁻¹ := by
      rw [← Finset.sum_union (Finset.disjoint_left.2 fun k h1 h2 => by rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; rw [Finset.mem_Icc] at hk; omega) fun k _ _ => by positivity
    linarith
  have := mul_le_mul_of_nonneg_left h3 hδ0.le
  linarith

/-- **On the free lattice the flips and their entropy are uniform in the number of points and the heat is not**: for every time `t > 0` there are numbers `N`, `S`, `η > 0`, `δ > 0`, `K`, `M` such
that for every `n` and the modes of the lattice of `n + 1` points, each in its lowest state at the time `0`, at the time `t`: the number of quanta is at most `N`, its entropy at most `S`, the
probability that nothing has flipped at least `η`, and the heat is between `δ log (n+1) − K` and `M (1 + log (n+1))`. -/
theorem flips_not_heat {L : ℝ} (hL : 0 < L) {t : ℝ} (ht : 0 < t) : ∃ N S η δ K M : ℝ, 0 < η ∧ 0 < δ ∧ ∀ (n : ℕ) (a b p q : ℕ → ℝ → ℝ), LatModes L n a b p q →
    ∑ k ∈ Icc 1 n, occ (latFreq L n k) (a k) (b k) (p k) (q k) t ≤ N ∧
    ∑ k ∈ Icc 1 n, entr (occ (latFreq L n k) (a k) (b k) (p k) (q k) t) ≤ S ∧
    η ≤ ∏ k ∈ Icc 1 n, 1 / ‖al (latFreq L n k) (a k) (b k) (p k) (q k) t‖ ∧
    δ * Real.log (n + 1) - K ≤ ∑ k ∈ Icc 1 n, heat (latFreq L n k) (a k) (b k) (p k) (q k) t ∧
    ∑ k ∈ Icc 1 n, heat (latFreq L n k) (a k) (b k) (p k) (q k) t ≤ M * (1 + Real.log (n + 1)) := by
  obtain ⟨δ, K, hδ, h⟩ := heat_ge_log hL ht
  exact ⟨_, _, _, δ, K, _, Real.exp_pos _, hδ, fun n a b p q H =>
    ⟨number_uniform hL H ht.le, entropy_uniform hL H ht.le, survival_uniform hL H ht.le, h n a b p q H, heat_le_log hL H ht.le⟩⟩

end RH.GravityLaw.RootIILimit.Heat

#print axioms RH.GravityLaw.RootIILimit.Heat.exists_mode
#print axioms RH.GravityLaw.RootIILimit.Heat.number_uniform
#print axioms RH.GravityLaw.RootIILimit.Heat.entropy_uniform
#print axioms RH.GravityLaw.RootIILimit.Heat.survival_uniform
#print axioms RH.GravityLaw.RootIILimit.Heat.heat_ge_log
#print axioms RH.GravityLaw.RootIILimit.Heat.flips_not_heat
#print axioms RH.GravityLaw.RootIILimit.Heat.smeared_speed
