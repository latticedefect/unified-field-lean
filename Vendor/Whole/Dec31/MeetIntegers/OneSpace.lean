import Vendor.Whole.Dec31.MeetIntegers.Notes

/-!
# One space for both sides: functions on the points of the scaling flow

Tom, 2026-12-31: "build the one space for both sides".

The space is the one already here: the points `x R` of the scaling flow (`Scaling.lean`, `Free.lean`), with time `t` multiplying by `e^t`. A test function `A` on `(0, ∞)` gives a function on its points: at the point `xℤ` of the line, the sum of `A` over the positive elements of the point,
`lineSum A x = Σ_{n ≥ 1} A(n x)` (`mem_line_pos`: those elements are `x, 2x, 3x, …`). The notes of the flow are its eigenfunctionals, `g ↦ ∫ g(x) x^{s−1} dx`, which the flow multiplies by `e^{−ts}` (`note_flow`).

* **`note_lineSum`**, no hypothesis: for `Re s > 1` the note `s` of the function on the line is `ζ(s)` times that of `A`, and `ζ(s)` is the product over the closed orbits of the same flow (`scaling_product`). So the returns are in the function on the line: each loop is one Euler factor of it.
* `lineSum_poisson`, `lineSum_small` (Poisson's formula, Mathlib): if `∫ A = 0`, the function on the line is smaller than every power of `x` as `x → 0`. It vanishes for large `x`. So every note of it is defined, for every `s` (`note_entire`).
* **`note_lineSum_all`**: then the note `s` of the function on the line is `ζ(s)` times that of `A`, for every `s ≠ 1`.
* **`notes_kill_iff`**, no hypothesis: for `Re s < 1`, a note kills the function on the line of every test function of mean zero if and only if `s` is a zero of `ζ`, the trivial zeros `−2, −4, …` included. The zeros are the notes that the points of the line do not carry.

Both sides are on one space: the returns are the closed orbits of the flow, the zeros are the notes it loses on the line of `ℤ`. It is Connes' spectral realisation of the zeros (1999), in its simplest form, on the points of the scaling flow instead of the whole adèle class space. No hypothesis anywhere in this file; constantterm/gln's flow is not used.

**What this is not.** The zeros are absorbed, not emitted: they are where a functional vanishes on a space of functions, not eigenvalues of an operator with a positive inner product. The loops `ℤ[1/p]` enter as the Euler factors of the line's function; functions on the loops themselves, and on `ℤ[1/6]`, are not used. The full adèle class space is not built.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers

open MeasureTheory Set Filter Topology Complex
open scoped FourierTransform ContDiff
open RH.Thesis RH.Thesis.LevyEnergy RH.Thesis.CC RH.ConnesVSQuad ConnesRZ

variable {A : ℝ → ℝ}

/-! ## 1. Test functions -/

theorem IsPos.large (H : IsPos A) : ∃ R > 0, ∀ u, R ≤ u → A u = 0 := by
  obtain ⟨R, hR⟩ := H.compact.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0 + 1, by positivity, fun u hu => image_eq_zero_of_notMem_tsupport fun hm => ?_⟩
  have h1 := hR hm
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
  have := le_abs_self u
  linarith [le_max_left R 0]

theorem IsPos.comp_mul (H : IsPos A) {a : ℝ} (ha : 0 < a) : IsPos fun u => A (a * u) where
  smooth := H.smooth.comp (contDiff_const.mul contDiff_id)
  compact := H.compact.comp_homeomorph (Homeomorph.mulLeft₀ a ha.ne')
  pos := by
    intro u hu
    have e : (fun u => A (a * u)) = A ∘ (Homeomorph.mulLeft₀ a ha.ne') := rfl
    rw [e, tsupport_comp_eq_preimage] at hu
    have h := H.pos hu
    exact pos_of_mul_pos_right h ha.le

theorem IsPos.sub_two (H : IsPos A) : IsPos fun u => A u - 2 * A (2 * u) where
  smooth := H.smooth.sub (contDiff_const.mul (H.comp_mul two_pos).smooth)
  compact := H.compact.sub ((H.comp_mul two_pos).compact.mul_left (f := fun _ => (2 : ℝ)))
  pos := by
    intro u hu
    have h1 : tsupport (fun u => A u - 2 * A (2 * u)) ⊆ tsupport A ∪ tsupport (fun u => A (2 * u)) := by
      refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
      by_contra hc
      simp only [mem_union, not_or] at hc
      apply hx
      simp only [image_eq_zero_of_notMem_tsupport hc.1, image_eq_zero_of_notMem_tsupport hc.2, mul_zero, sub_zero]
    rcases h1 hu with h | h
    · exact H.pos h
    · exact (H.comp_mul two_pos).pos h

theorem bigO_of_eventually_zero {f : ℝ → ℂ} {l : Filter ℝ} (h : ∀ᶠ x in l, f x = 0) (g : ℝ → ℝ) : f =O[l] g :=
  (Asymptotics.isBigO_zero g l).congr' (h.mono fun _ hx => hx.symm) EventuallyEq.rfl

/-- `A` as a complex function. -/
abbrev cA (A : ℝ → ℝ) : ℝ → ℂ := fun x => (A x : ℂ)

theorem IsPos.top (H : IsPos A) (a : ℝ) : cA A =O[atTop] (· ^ (-a)) := by
  obtain ⟨R, -, hR⟩ := H.large
  exact bigO_of_eventually_zero ((eventually_ge_atTop R).mono fun x hx => by simp [hR x hx]) _

theorem IsPos.bot (H : IsPos A) (b : ℝ) : cA A =O[𝓝[>] 0] (· ^ (-b)) := by
  obtain ⟨δ, hδ, hz⟩ := H.exists_gap
  exact bigO_of_eventually_zero (Filter.mem_of_superset (nhdsWithin_le_nhds (Iio_mem_nhds hδ)) fun x hx => by simp [hz x hx]) _

theorem IsPos.locInt (H : IsPos A) : LocallyIntegrableOn (cA A) (Ioi 0) := ((Complex.continuous_ofReal.comp H.continuous).locallyIntegrable).locallyIntegrableOn _

theorem IsPos.conv (H : IsPos A) (s : ℂ) : MellinConvergent (cA A) s := mellinConvergent_of_isBigO_rpow H.locInt (H.top (s.re + 1)) (by linarith) (H.bot (s.re - 1)) (by linarith)

/-- **The note `s` of a test function is defined for every `s`.** -/
theorem IsPos.mellin_diff (H : IsPos A) (s : ℂ) : DifferentiableAt ℂ (mellin (cA A)) s :=
  mellin_differentiableAt_of_isBigO_rpow H.locInt (H.top (s.re + 1)) (by linarith) (H.bot (s.re - 1)) (by linarith)

/-! ## 2. The function on the points of the line -/

/-- **The positive elements of the point `line t` are `e^t, 2e^t, 3e^t, …`.** -/
theorem mem_line_pos {t y : ℝ} : (y ∈ line t ∧ 0 < y) ↔ ∃ n : ℕ, y = ((n : ℝ) + 1) * Real.exp t := by
  rw [line_eq]
  constructor
  · rintro ⟨hm, hy⟩
    obtain ⟨r, hr, rfl⟩ := mem_gen.1 hm
    have hd : r.den = 1 := by
      by_contra h
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
      exact hr ⟨p, hp⟩ hpd
    have hr' : (r : ℝ) = ((r.num : ℤ) : ℝ) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) (Rat.coe_int_num_of_den_eq_one hd)
      simpa using this.symm
    have hpos : (0 : ℝ) < r := pos_of_mul_pos_right hy (Real.exp_pos t).le
    have hn : 0 < r.num := by rw [hr'] at hpos; exact_mod_cast hpos
    refine ⟨(r.num - 1).toNat, ?_⟩
    have e : (((r.num - 1).toNat : ℕ) : ℝ) + 1 = (r : ℝ) := by
      rw [hr', ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
    rw [e, mul_comm]
  · rintro ⟨n, rfl⟩
    refine ⟨mem_gen.2 ⟨((n + 1 : ℕ) : ℚ), natCast_mem _ _, by push_cast; ring⟩, by positivity⟩

/-- **The function on the line**: at `x`, the sum of `A` over `x, 2x, 3x, …`. -/
def lineSum (A : ℝ → ℝ) (x : ℝ) : ℂ := ∑' n : ℕ, (A (((n : ℝ) + 1) * x) : ℂ)

theorem IsPos.terms_zero (H : IsPos A) {x : ℝ} (hx : 0 < x) : ∃ N : ℕ, ∀ n, N ≤ n → ∀ y, x / 2 < y → A (((n : ℝ) + 1) * y) = 0 := by
  obtain ⟨R, hR0, hR⟩ := H.large
  refine ⟨⌈2 * R / x⌉₊, fun n hn y hy => hR _ ?_⟩
  have h1 : 2 * R / x ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h2 : 2 * R ≤ n * x := by rwa [div_le_iff₀ hx] at h1
  nlinarith

theorem lineSum_eq_sum (H : IsPos A) {x : ℝ} (hx : 0 < x) : ∃ N : ℕ, ∀ y, x / 2 < y → lineSum A y = ∑ n ∈ Finset.range N, (A (((n : ℝ) + 1) * y) : ℂ) := by
  obtain ⟨N, hN⟩ := H.terms_zero hx
  exact ⟨N, fun y hy => tsum_eq_sum fun n hn => by rw [hN n (by simpa using hn) y hy]; simp⟩

theorem lineSum_summable (H : IsPos A) {x : ℝ} (hx : 0 < x) : Summable fun n : ℕ => (A (((n : ℝ) + 1) * x) : ℂ) := by
  obtain ⟨N, hN⟩ := H.terms_zero hx
  exact summable_of_ne_finset_zero (s := Finset.range N) fun n hn => by rw [hN n (by simpa using hn) x (by linarith)]; simp

theorem lineSum_continuousOn (H : IsPos A) : ContinuousOn (lineSum A) (Ioi 0) := fun x hx => by
  obtain ⟨N, hN⟩ := lineSum_eq_sum H hx
  have hc : Continuous fun y => ∑ n ∈ Finset.range N, (A (((n : ℝ) + 1) * y) : ℂ) :=
    continuous_finsetSum _ fun n _ => Complex.continuous_ofReal.comp (H.continuous.comp (continuous_const.mul continuous_id))
  refine (hc.continuousAt.congr ?_).continuousWithinAt
  filter_upwards [Ioi_mem_nhds (show x / 2 < x by linarith [show (0:ℝ) < x from hx])] with y hy
  exact (hN y hy).symm

theorem lineSum_large (H : IsPos A) : ∀ᶠ x in atTop, lineSum A x = 0 := by
  obtain ⟨R, hR0, hR⟩ := H.large
  filter_upwards [eventually_ge_atTop R] with x hx
  refine (tsum_congr fun n => ?_).trans tsum_zero
  rw [hR _ (by nlinarith [show (0:ℝ) ≤ n from Nat.cast_nonneg n])]; simp

/-! ## 3. The note of the line, right of 1: the loops are its Euler factors -/

theorem norm_integrand {s : ℂ} {x : ℝ} (hx : 0 < x) (a : ℝ) : ‖(x : ℂ) ^ (s - 1) * (a : ℂ)‖ = x ^ (s.re - 1) * |a| := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_real, Real.norm_eq_abs]; simp

/-- **The note `s` of the function on the line is `ζ(s)` times the note of `A`**, right of `1`. -/
theorem note_lineSum (H : IsPos A) {s : ℂ} (hs : 1 < s.re) : mellin (lineSum A) s = riemannZeta s * mellin (cA A) s := by
  set F : ℕ → ℝ → ℂ := fun n x => (x : ℂ) ^ (s - 1) * (A (((n : ℝ) + 1) * x) : ℂ) with hF
  have hmel : ∀ n : ℕ, ∫ x in Ioi (0 : ℝ), F n x = (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) * mellin (cA A) s := fun n => by
    have := mellin_comp_mul_left (cA A) s (show (0 : ℝ) < (n : ℝ) + 1 by positivity)
    rw [smul_eq_mul] at this
    rw [← this]; rfl
  have hint : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioi 0)) := fun n => by
    have := (H.comp_mul (show (0 : ℝ) < (n : ℝ) + 1 by positivity)).conv s
    exact this
  -- the norms
  set I : ℝ := ∫ x in Ioi (0 : ℝ), x ^ (s.re - 1) * |A x| with hI
  have hnorm : ∀ n : ℕ, ∫ x in Ioi (0 : ℝ), ‖F n x‖ = ((n : ℝ) + 1) ^ (-s.re) * I := fun n => by
    have hb : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have e1 : ∫ x in Ioi (0 : ℝ), ‖F n x‖ = ∫ x in Ioi (0 : ℝ), ((n : ℝ) + 1) ^ (1 - s.re) * (((n : ℝ) + 1) * x) ^ (s.re - 1) * |A (((n : ℝ) + 1) * x)| := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [hF]; simp only
      have h1 : ((n : ℝ) + 1) ^ (1 - s.re) * ((n : ℝ) + 1) ^ (s.re - 1) = 1 := by rw [← Real.rpow_add hb]; simp
      rw [norm_integrand hx, Real.mul_rpow hb.le (le_of_lt hx)]
      rw [show ((n : ℝ) + 1) ^ (1 - s.re) * (((n : ℝ) + 1) ^ (s.re - 1) * x ^ (s.re - 1)) * |A (((n : ℝ) + 1) * x)| = (((n : ℝ) + 1) ^ (1 - s.re) * ((n : ℝ) + 1) ^ (s.re - 1)) * x ^ (s.re - 1) * |A (((n : ℝ) + 1) * x)| by ring, h1, one_mul]
    rw [e1]
    have e2 := integral_comp_mul_left_Ioi (fun y => y ^ (s.re - 1) * |A y|) 0 hb
    simp only [mul_zero] at e2
    simp_rw [mul_assoc]
    rw [integral_const_mul, e2, smul_eq_mul, hI, ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hb]
    ring_nf
  have hsum : Summable fun n : ℕ => ∫ x in Ioi (0 : ℝ), ‖F n x‖ := by
    simp_rw [hnorm]
    refine Summable.mul_right I ?_
    have h1 : Summable fun n : ℕ => (n : ℝ) ^ (-s.re) := Real.summable_nat_rpow.2 (by linarith)
    have h2 := (summable_nat_add_iff 1).2 h1
    simpa using h2
  have h1 := integral_tsum_of_summable_integral_norm hint hsum
  have e3 : (fun x : ℝ => ∑' n, F n x) = fun x : ℝ => (x : ℂ) ^ (s - 1) • lineSum A x := funext fun x => by
    rw [smul_eq_mul, lineSum, ← tsum_mul_left]
  rw [e3] at h1
  rw [mellin, ← h1]
  simp_rw [hmel]
  rw [tsum_mul_right, zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  congr 1
  refine tsum_congr fun n => ?_
  rw [Complex.cpow_neg, one_div]; push_cast; rfl

/-- **The notes are eigenfunctionals of the flow**: moving the function by `e^t` multiplies its note by `e^{−ts}`. -/
theorem note_flow (g : ℝ → ℂ) (s : ℂ) (t : ℝ) : mellin (fun x => g (Real.exp t * x)) s = (Real.exp t : ℂ) ^ (-s) • mellin g s := mellin_comp_mul_left g s (Real.exp_pos t)

/-! ## 4. Poisson: of mean zero, the function on the line is small near `0` -/

theorem fourier_comp (H : IsPos A) {x : ℝ} (hx : 0 < x) (k : ℝ) : 𝓕 (H.comp_mul hx).toS k = (x⁻¹ : ℂ) * H.φ (k / x) := by
  rw [SchwartzMap.fourier_coe, H.φ_apply, Real.fourier_real_eq, Real.fourier_real_eq]
  have e := Measure.integral_comp_mul_left (fun y : ℝ => (𝐞 (-((y / x) * k)) • (A y : ℂ) : ℂ)) x
  have e1 : (fun v : ℝ => 𝐞 (-(v * k)) • (H.comp_mul hx).toS v) = fun v => 𝐞 (-((x * v / x) * k)) • (A (x * v) : ℂ) := funext fun v => by
    rw [IsPos.toS_apply, mul_div_cancel_left₀ v hx.ne']
  rw [e1, e, abs_inv, abs_of_pos hx, Complex.real_smul]
  push_cast
  congr 2
  funext y; congr 3; ring

theorem fourier_zero_eq (H : IsPos A) (h0 : ∫ u, A u = 0) : H.φ 0 = 0 := by
  rw [H.φ_apply, Real.fourier_real_eq]
  simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul]
  rw [integral_complex_ofReal, h0]; simp

/-- **Poisson**: the function on the line is `x⁻¹ Σ_k Â(k/x)`. -/
theorem lineSum_poisson (H : IsPos A) {x : ℝ} (hx : 0 < x) : lineSum A x = ∑' k : ℤ, (x⁻¹ : ℂ) * H.φ (k / x) := by
  have h := SchwartzMap.tsum_eq_tsum_fourier (H.comp_mul hx).toS 0
  simp only [zero_add, AddCircle.coe_zero] at h
  have hf : ∀ k : ℤ, fourier k (0 : UnitAddCircle) = 1 := fun k => by
    have := fourier_coe_apply (T := 1) (n := k) (x := 0); simpa using this
  simp only [hf, mul_one, fourier_comp H hx] at h
  rw [← h]
  have hg : Function.Injective fun n : ℕ => ((n : ℤ) + 1) := fun a b e => by simpa using e
  have hs : Function.support (fun n : ℤ => (H.comp_mul hx).toS n) ⊆ Set.range fun n : ℕ => ((n : ℤ) + 1) := fun m hm => by
    have h1 : A (x * m) ≠ 0 := by simpa [IsPos.toS_apply] using hm
    have h2 : 0 < x * m := by
      by_contra hc; exact h1 (H.zero_of_nonpos (not_lt.1 hc))
    have h3 : (0 : ℝ) < m := pos_of_mul_pos_right h2 hx.le
    have h4 : 0 < m := by exact_mod_cast h3
    exact ⟨(m - 1).toNat, show (((m - 1).toNat : ℕ) : ℤ) + 1 = m by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
  rw [← hg.tsum_eq hs, lineSum]
  refine tsum_congr fun n => ?_
  rw [IsPos.toS_apply]; push_cast; ring_nf

/-- **Of mean zero, the function on the line is smaller than `x^{N−1}`, for every `N`.** -/
theorem lineSum_small (H : IsPos A) (h0 : ∫ u, A u = 0) (N : ℕ) (hN : 2 ≤ N) : ∃ C : ℝ, ∀ x, 0 < x → ‖lineSum A x‖ ≤ C * x ^ ((N : ℝ) - 1) := by
  obtain ⟨C, -, hC⟩ := H.φ.decay N 0
  have hneg : -(N : ℝ) ≠ 0 := neg_ne_zero.2 (Nat.cast_ne_zero.2 (by omega))
  set S := ∑' k : ℤ, |(k : ℝ)| ^ (-(N : ℝ)) with hS
  have hsum : Summable fun k : ℤ => |(k : ℝ)| ^ (-(N : ℝ)) := Real.summable_abs_int_rpow (by exact_mod_cast (show 1 < N by omega))
  refine ⟨C * S, fun x hx => ?_⟩
  rw [lineSum_poisson H hx]
  have hb : ∀ k : ℤ, ‖(x⁻¹ : ℂ) * H.φ (k / x)‖ ≤ C * x ^ ((N : ℝ) - 1) * |(k : ℝ)| ^ (-(N : ℝ)) := fun k => by
    by_cases hk : k = 0
    · subst hk
      simp only [Int.cast_zero, zero_div, fourier_zero_eq H h0, mul_zero, norm_zero, abs_zero, Real.zero_rpow hneg, le_refl]
    · have hk' : (0 : ℝ) < |(k : ℝ)| := abs_pos.2 (by exact_mod_cast hk)
      have h1 := hC (k / x)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_div, abs_of_pos hx, div_pow] at h1
      have h2 : ‖H.φ (k / x)‖ ≤ C * x ^ N / |(k : ℝ)| ^ N := by
        rw [le_div_iff₀ (by positivity)]
        have := h1; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this; linarith
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
      calc x⁻¹ * ‖H.φ (k / x)‖ ≤ x⁻¹ * (C * x ^ N / |(k : ℝ)| ^ N) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = C * x ^ ((N : ℝ) - 1) * |(k : ℝ)| ^ (-(N : ℝ)) := by
          rw [Real.rpow_sub_one hx.ne', Real.rpow_neg hk'.le, Real.rpow_natCast, Real.rpow_natCast]; field_simp
  have h3 := tsum_of_norm_bounded ((hsum.hasSum).mul_left (C * x ^ ((N : ℝ) - 1))) hb
  rw [← hS] at h3
  calc _ ≤ C * x ^ ((N : ℝ) - 1) * S := h3
    _ = C * S * x ^ ((N : ℝ) - 1) := by ring

/-! ## 5. Every note of it is defined, and is `ζ` times that of `A` -/

theorem note_entire (H : IsPos A) (h0 : ∫ u, A u = 0) (s : ℂ) : DifferentiableAt ℂ (mellin (lineSum A)) s := by
  obtain ⟨C, hC⟩ := lineSum_small H h0 (⌈|s.re|⌉₊ + 2) (by omega)
  set N : ℕ := ⌈|s.re|⌉₊ + 2
  have hN : 1 - s.re ≤ (N : ℝ) - 1 := by
    have := Nat.le_ceil |s.re|; have := neg_abs_le s.re; push_cast [N]; linarith
  refine mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1) ((lineSum_continuousOn H).locallyIntegrableOn measurableSet_Ioi)
    (bigO_of_eventually_zero (lineSum_large H) _) (by linarith) ?_ (by linarith)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx.1 _)]
  have h1 : x ^ ((N : ℝ) - 1) ≤ x ^ (-(s.re - 1)) := Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith)
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC x hx.1); exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos hx.1 _)
  exact (hC x hx.1).trans (mul_le_mul_of_nonneg_left h1 hC0)

/-- **For every `s ≠ 1` the note of the function on the line is `ζ(s)` times that of `A`.** -/
theorem note_lineSum_all (H : IsPos A) (h0 : ∫ u, A u = 0) {s : ℂ} (hs : s ≠ 1) : mellin (lineSum A) s = riemannZeta s * mellin (cA A) s := by
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hfd : DifferentiableOn ℂ (mellin (lineSum A)) {1}ᶜ := fun z _ => (note_entire H h0 z).differentiableWithinAt
  have hf : AnalyticOnNhd ℂ (mellin (lineSum A)) {1}ᶜ := hfd.analyticOnNhd hU
  have hgd : DifferentiableOn ℂ (fun z => riemannZeta z * mellin (cA A) z) {1}ᶜ := fun z hz => ((differentiableAt_riemannZeta hz).mul (H.mellin_diff z)).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ (fun z => riemannZeta z * mellin (cA A) z) {1}ᶜ := hgd.analyticOnNhd hU
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hev : mellin (lineSum A) =ᶠ[𝓝 (2 : ℂ)] fun z => riemannZeta z * mellin (cA A) z := by
    have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    exact note_lineSum H hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected h2 hev hs

/-! ## 6. The zeros are the notes that the line loses -/

theorem integral_sub_two (H : IsPos A) : ∫ u, (A u - 2 * A (2 * u)) = 0 := by
  have hi : Integrable A := H.integrable
  have hi2 : Integrable fun u => 2 * A (2 * u) := ((H.comp_mul two_pos).integrable).const_mul 2
  rw [integral_sub hi hi2, integral_const_mul, Measure.integral_comp_mul_left (fun u => A u) 2, smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  ring

theorem mellin_sub_two (H : IsPos A) (s : ℂ) : mellin (cA fun u => A u - 2 * A (2 * u)) s = (1 - (2 : ℂ) ^ (1 - s)) * mellin (cA A) s := by
  have h1 := H.conv s
  have h2 := (H.comp_mul two_pos).conv s
  have e : cA (fun u => A u - 2 * A (2 * u)) = fun u => cA A u - 2 * cA A (2 * u) := funext fun u => by simp [cA]
  rw [e, mellin]
  have e2 : (fun t : ℝ => (t : ℂ) ^ (s - 1) • (cA A t - 2 * cA A (2 * t))) = fun t : ℝ => (t : ℂ) ^ (s - 1) • cA A t - 2 * ((t : ℂ) ^ (s - 1) • cA A (2 * t)) := funext fun t => by
    simp only [smul_eq_mul]; ring
  rw [e2, integral_sub h1 (h2.const_mul 2), integral_const_mul]
  have h3 := mellin_comp_mul_left (cA A) s (show (0 : ℝ) < 2 by norm_num)
  rw [mellin] at h3
  rw [h3, smul_eq_mul, ← mellin]
  have e3 : (2 : ℂ) * ((2 : ℝ) : ℂ) ^ (-s) = (2 : ℂ) ^ (1 - s) := by
    push_cast
    rw [Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_one, Complex.cpow_neg, div_eq_mul_inv]
  rw [← mul_assoc, e3]; ring

/-- **Left of `1`, a note kills the function on the line of every test function of mean zero exactly at the zeros of `ζ`**, the trivial zeros `−2, −4, …` included. -/
theorem notes_kill_iff {s : ℂ} (h1 : s.re < 1) :
    (∀ A : ℝ → ℝ, IsPos A → ∫ u, A u = 0 → mellin (lineSum A) s = 0) ↔ riemannZeta s = 0 := by
  have hs1 : s ≠ 1 := fun h => by rw [h] at h1; simp at h1
  constructor
  · intro h
    by_contra hz
    have h2 : (1 : ℂ) - (2 : ℂ) ^ (1 - s) ≠ 0 := fun e => by
      have h3 : ‖(2 : ℂ) ^ (1 - s)‖ = 1 := by rw [← sub_eq_zero.1 e, norm_one]
      have h4 : ‖((2 : ℕ) : ℂ) ^ (1 - s)‖ = (2 : ℝ) ^ (1 - s).re := norm_natCast_cpow_of_pos two_pos _
      push_cast at h4
      rw [h4, sub_re, one_re] at h3
      have : (1 : ℝ) < 2 ^ (1 - s.re) := Real.one_lt_rpow (by norm_num) (by linarith)
      linarith
    -- every test function has note `0` at `s`
    have hall : ∀ B : ℝ → ℝ, IsPos B → mellin (cA B) s = 0 := fun B hB => by
      have e := h _ hB.sub_two (integral_sub_two hB)
      rw [note_lineSum_all hB.sub_two (integral_sub_two hB) hs1, mellin_sub_two hB] at e
      rcases mul_eq_zero.1 e with e | e
      · exact absurd e hz
      · exact (mul_eq_zero.1 e).resolve_left h2
    -- so `x^{s−1}` is `0` almost everywhere on `(0, ∞)`
    have hcont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (s - 1)) (Ioi 0) := fun x hx => (continuousAt_ofReal_cpow_const x (s - 1) (Or.inr (ne_of_gt hx))).continuousWithinAt
    have hloc : LocallyIntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1)) (Ioi 0) := hcont.locallyIntegrableOn measurableSet_Ioi
    have hae := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) hloc fun g hg hc ht => by
      have hB : IsPos g := ⟨hg, hc, ht⟩
      have e := hall g hB
      rw [mellin, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        show (x : ℂ) ^ (s - 1) • ((g x : ℝ) : ℂ) = 0
        rw [image_eq_zero_of_notMem_tsupport fun hm => hx (ht hm)]; simp] at e
      rw [← e]
      congr 1; funext x; rw [Complex.real_smul, smul_eq_mul, mul_comm]
    have hne : ∀ x ∈ Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) ≠ 0 := fun x hx => by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (ne_of_gt hx))]; exact Complex.exp_ne_zero _
    have h5 : volume (Ioi (0 : ℝ)) = 0 := by
      rw [ae_iff] at hae
      refine measure_mono_null (fun x hx => ?_) hae
      exact fun h6 => hne x hx (h6 hx)
    rw [Real.volume_Ioi] at h5
    exact ENNReal.top_ne_zero h5
  · intro hz A hA hA0
    rw [note_lineSum_all hA hA0 hs1, hz, zero_mul]

/-- **One space for both sides.** On the points of the scaling flow: the closed orbits are the primes, their product is `ζ`, and right of `1` the note of the line's function is that product times the note of `A`; left of `1`, the notes the line loses are the zeros. -/
theorem one_space : (∀ s : ℂ, 1 < s.re → HasProd (fun v : lattices.Orbit => (1 - Complex.exp (-(s * lattices.len v)))⁻¹) (riemannZeta s) ∧
      ∀ A, IsPos A → mellin (lineSum A) s = riemannZeta s * mellin (cA A) s) ∧
    ∀ s : ℂ, s.re < 1 → ((∀ A : ℝ → ℝ, IsPos A → ∫ u, A u = 0 → mellin (lineSum A) s = 0) ↔ riemannZeta s = 0) :=
  ⟨fun _ hs => ⟨scaling_product hs, fun _ hA => note_lineSum hA hs⟩, fun _ h1 => notes_kill_iff h1⟩

end RH.MeetIntegers

end

#print axioms RH.MeetIntegers.mem_line_pos
#print axioms RH.MeetIntegers.note_lineSum
#print axioms RH.MeetIntegers.lineSum_poisson
#print axioms RH.MeetIntegers.lineSum_small
#print axioms RH.MeetIntegers.note_lineSum_all
#print axioms RH.MeetIntegers.notes_kill_iff
#print axioms RH.MeetIntegers.one_space
