import Vendor.Whole.Dec30.FreeString.Defs

/-!
# The closed string of `N` points: the calculus of functions of the frequency

`circ N f` is the kernel of the function `f` of the frequency `ν_k = 2 sin(πk/N)`; `act f`, `quad f` its action and its form. Proved here:

* products: `act f (act h c) = act (f h) c` (`act_act`), `quad f (act h c) (act h' c') = quad (h f h') c c'` (`quad_act`), and `act 1 = 1` (`act_one`).
* the form as a sum over the modes (`quad_eq`), so its sign and its size are read from `f` on the frequencies: `quad_nonneg`, `quad_mono`, `abs_quad_le`; with
  total momentum zero the mode `k = 0` does not count (`abs_quad_le_of_sum`); the mode `k = 0` alone is a lower bound (`sq_sum_le_quad`).
* the square of the frequency is the energy of the bonds: `quad (ν²) u u = ∑ (u_i − u_{i+1})²` (`quad_sq`).
* the decay of a kick: `d/ds (e^{−2sK} c) = −2K e^{−2sK} c`, and the energy it spends (`hasDerivAt_act_damp`, `hasDerivAt_quad_cost`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.FreeString

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.CircleTime

open scoped Topology InnerProductSpace NNReal ComplexConjugate Real

variable {N : ℕ}

/-! ## 1. The frequencies and the kernel -/

theorem circ_neg (f : ℝ → ℝ) (x : ℝ) : circ N f (-x) = circ N f x := by
  unfold circ
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show 2 * π * k * -x / N = -(2 * π * k * x / N) by ring, Real.cos_neg]

theorem circ_congr {f h : ℝ → ℝ} (hfh : ∀ k < N, f (nu N k) = h (nu N k)) (x : ℝ) : circ N f x = circ N h x := by
  unfold circ
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hfh k (Finset.mem_range.1 hk)]

theorem circ_add_period [NeZero N] (f : ℝ → ℝ) (x : ℝ) : circ N f (x + N) = circ N f x := by
  have hN : (N : ℝ) ≠ 0 := NeZero.ne _
  unfold circ
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show 2 * π * k * (x + N) / N = 2 * π * k * x / N + k * (2 * π) by field_simp, Real.cos_add_nat_mul_two_pi]

theorem nu_zero : nu N 0 = 0 := by simp [nu]

theorem nu_nonneg {k : ℕ} (hk : k < N) : 0 ≤ nu N k := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk.le
  refine mul_nonneg two_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
  rw [div_le_iff₀ hN]
  exact mul_le_mul_of_nonneg_left hk' Real.pi_pos.le

theorem nu_le_two (N k : ℕ) : nu N k ≤ 2 := by
  have := Real.sin_le_one (π * k / N)
  unfold nu
  linarith

/-- The frequencies come in pairs: `ν_{N−k} = ν_k`. -/
theorem nu_reflect {k : ℕ} (h0 : 0 < N) (hk : k ≤ N) : nu N (N - k) = nu N k := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  unfold nu
  rw [Nat.cast_sub hk, show π * ((N : ℝ) - k) / N = π - π * k / N by field_simp, Real.sin_pi_sub]

theorem nu_ge {k : ℕ} (h1 : 1 ≤ k) (hk : k < N) : 4 / N ≤ nu N k := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  have key : ∀ l : ℕ, 1 ≤ l → 2 * l ≤ N → 4 / N ≤ nu N l := by
    intro l hl hlN
    have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hlN' : (2 : ℝ) * l ≤ N := by exact_mod_cast hlN
    have h := Real.mul_le_sin (x := π * l / N) (by positivity) (by
      rw [div_le_div_iff₀ hN two_pos]
      nlinarith [Real.pi_pos])
    have e : 2 / π * (π * l / N) = 2 * l / N := by field_simp
    rw [e] at h
    have h2 : (4 : ℝ) / N ≤ 2 * (2 * l / N) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hN.le
    unfold nu
    linarith
  rcases le_or_gt (2 * k) N with h | h
  · exact key k h1 h
  · rw [← nu_reflect (by omega) hk.le]
    exact key (N - k) (by omega) (by omega)

theorem nu_pos {k : ℕ} (h1 : 1 ≤ k) (hk : k < N) : 0 < nu N k := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  exact (by positivity : (0 : ℝ) < 4 / N).trans_le (nu_ge h1 hk)

/-! ## 2. The kernels multiply -/

/-- The `N`-th roots of unity: `∑_{j<N} e^{2πi m j/N}` is `N` when `N` divides `m`, and zero otherwise. -/
theorem sum_exp [NeZero N] (m : ℤ) :
    ∑ j ∈ Finset.range N, Complex.exp (2 * π * Complex.I * m * j / N) = if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  have hN : N ≠ 0 := NeZero.ne _
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hp := Complex.isPrimitiveRoot_exp N hN
  set z : ℂ := Complex.exp (2 * π * Complex.I / N) ^ m with hz
  have e : ∀ j : ℕ, Complex.exp (2 * π * Complex.I * m * j / N) = z ^ j := by
    intro j
    rw [hz, ← Complex.exp_int_mul, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [e]
  split_ifs with h
  · rw [show z = 1 from (hp.zpow_eq_one_iff_dvd m).2 h]
    simp
  · have h1 : z ≠ 1 := fun h' => h ((hp.zpow_eq_one_iff_dvd m).1 h')
    have h2 : z ^ N = 1 := by
      rw [hz, ← zpow_natCast, ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast, hp.pow_eq_one, one_zpow]
    have h3 := mul_neg_geom_sum z N
    rw [h2, sub_self] at h3
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h1.symm)

/-- The odd part of the kernel vanishes at the points of the circle. -/
theorem sum_sin_eq_zero (f : ℝ → ℝ) (x : ℤ) : ∑ k ∈ Finset.range N, f (nu N k) * Real.sin (2 * π * k * x / N) = 0 := by
  rcases N with _ | M
  · simp
  set g : ℕ → ℝ := fun k => f (nu (M + 1) k) * Real.sin (2 * π * k * x / ((M + 1 : ℕ) : ℝ)) with hg
  have h0 : g 0 = 0 := by simp [hg]
  have hr : ∀ k < M, g (M - 1 - k + 1) = -g (k + 1) := by
    intro k hk
    have hM : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have e : M - 1 - k + 1 = (M + 1) - (k + 1) := by omega
    rw [e]
    simp only [hg]
    rw [nu_reflect (by omega) (by omega), Nat.cast_sub (by omega),
      show 2 * π * (((M + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) * x / ((M + 1 : ℕ) : ℝ) = x * (2 * π) - 2 * π * ((k + 1 : ℕ) : ℝ) * x / ((M + 1 : ℕ) : ℝ) by
        field_simp, Real.sin_int_mul_two_pi_sub]
    ring
  have h1 := Finset.sum_range_reflect (fun k => g (k + 1)) M
  rw [Finset.sum_congr rfl fun k hk => hr k (Finset.mem_range.1 hk), Finset.sum_neg_distrib] at h1
  have h2 := Finset.sum_range_succ' g M
  rw [h0] at h2
  change ∑ k ∈ Finset.range (M + 1), g k = 0
  linarith

/-- At the points of the circle the kernel is `N⁻¹ ∑ f(ν_k) e^{2πikx/N}`. -/
theorem circ_ofReal (f : ℝ → ℝ) (x : ℤ) :
    ((circ N f x : ℝ) : ℂ) = (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (f (nu N k) : ℂ) * Complex.exp (2 * π * Complex.I * k * x / N) := by
  have e : ∀ k : ℕ, (f (nu N k) : ℂ) * Complex.exp (2 * π * Complex.I * k * x / N) =
      ((f (nu N k) * Real.cos (2 * π * k * x / N) : ℝ) : ℂ) + ((f (nu N k) * Real.sin (2 * π * k * x / N) : ℝ) : ℂ) * Complex.I := by
    intro k
    rw [show 2 * π * Complex.I * k * x / N = ((2 * π * k * x / N : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    push_cast
    ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum, sum_sin_eq_zero]
  unfold circ
  push_cast
  ring

/-- **The kernels multiply under convolution.** -/
theorem circ_conv [NeZero N] (f h : ℝ → ℝ) (i l : ℤ) :
    ∑ j : Fin N, circ N f ((i : ℝ) - (j : ℝ)) * circ N h ((j : ℝ) - (l : ℝ)) = circ N (fun ν => f ν * h ν) ((i : ℝ) - (l : ℝ)) := by
  have hN : (N : ℂ) ≠ 0 := NeZero.ne _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => circ N f ((i : ℝ) - (j : ℝ)) * circ N h ((j : ℝ) - (l : ℝ))) N]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have e1 : ∀ j : ℕ, ((circ N f ((i : ℝ) - (j : ℝ)) * circ N h ((j : ℝ) - (l : ℝ)) : ℝ) : ℂ) =
      ∑ k ∈ Finset.range N, ∑ k' ∈ Finset.range N, (N : ℂ)⁻¹ * (N : ℂ)⁻¹ * ((f (nu N k) : ℂ) * (h (nu N k') : ℂ)) *
        Complex.exp (2 * π * Complex.I * (k * i - k' * l) / N) * Complex.exp (2 * π * Complex.I * ((k' - k : ℤ) : ℂ) * j / N) := by
    intro j
    rw [show (i : ℝ) - (j : ℝ) = ((i - j : ℤ) : ℝ) by push_cast; ring, show (j : ℝ) - (l : ℝ) = ((j - l : ℤ) : ℝ) by push_cast; ring, Complex.ofReal_mul,
      circ_ofReal, circ_ofReal, mul_mul_mul_comm, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    have h1 : Complex.exp (2 * π * Complex.I * (k * i - k' * l) / N) * Complex.exp (2 * π * Complex.I * ((k' - k : ℤ) : ℂ) * j / N) =
        Complex.exp (2 * π * Complex.I * k * ((i - j : ℤ) : ℂ) / N) * Complex.exp (2 * π * Complex.I * k' * ((j - l : ℤ) : ℂ) / N) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [mul_assoc ((N : ℂ)⁻¹ * (N : ℂ)⁻¹ * _), h1]
    ring
  rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_comm, show (i : ℝ) - (l : ℝ) = ((i - l : ℤ) : ℝ) by push_cast; ring, circ_ofReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_exp]
  rw [Finset.sum_eq_single k]
  · simp only [sub_self, dvd_zero, if_true]
    push_cast
    rw [show 2 * (π : ℂ) * Complex.I * (k * i - k * l) / N = 2 * π * Complex.I * k * (i - l) / N by ring]
    field_simp
  · intro k' hk' hne
    rw [if_neg, mul_zero]
    intro hd
    have h1 := Finset.mem_range.1 hk
    have h2 := Finset.mem_range.1 hk'
    have h3 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    exact hne (by omega)
  · exact fun h' => absurd hk h'

theorem circ_one [NeZero N] (x : ℤ) : circ N (fun _ => 1) x = if (N : ℤ) ∣ x then 1 else 0 := by
  have hN : (N : ℂ) ≠ 0 := NeZero.ne _
  apply Complex.ofReal_injective
  rw [circ_ofReal]
  have h := sum_exp (N := N) x
  have h1 : ∀ k : ℕ, ((1 : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * k * x / N) = Complex.exp (2 * π * Complex.I * x * k / N) := fun k => by
    rw [Complex.ofReal_one, one_mul]
    congr 1
    ring
  simp_rw [h1]
  rw [h]
  split_ifs <;> simp [hN]

theorem fin_dvd_sub_iff (i j : Fin N) : (N : ℤ) ∣ ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ↔ i = j := by
  constructor
  · intro h
    have h1 := i.2
    have h2 := j.2
    have h3 := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
    exact Fin.ext (by omega)
  · rintro rfl
    simp

theorem circ_one_sub [NeZero N] (i j : Fin N) : circ N (fun _ => 1) ((i : ℝ) - (j : ℝ)) = if i = j then 1 else 0 := by
  rw [show (i : ℝ) - (j : ℝ) = ((((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) : ℝ) by push_cast; ring, circ_one]
  simp only [fin_dvd_sub_iff]

/-- The sum of the kernel over the circle is `f 0`. -/
theorem sum_circ [NeZero N] (f : ℝ → ℝ) (i : ℤ) : ∑ j : Fin N, circ N f ((i : ℝ) - (j : ℝ)) = f 0 := by
  have hN : (N : ℝ) ≠ 0 := NeZero.ne _
  have h0 : ∀ (a : ℝ → ℝ) (x : ℝ), circ N (fun ν => a ν * if ν = 0 then 1 else 0) x = (N : ℝ)⁻¹ * a 0 := by
    intro a x
    unfold circ
    rw [Finset.sum_eq_single 0]
    · simp [nu_zero]
    · intro k hk hk0
      simp [(nu_pos (Nat.one_le_iff_ne_zero.2 hk0) (Finset.mem_range.1 hk)).ne']
    · exact fun h => absurd (Finset.mem_range.2 (NeZero.pos N)) h
  have h1 := circ_conv (N := N) f (fun ν => if ν = 0 then 1 else 0) i 0
  rw [h0 f] at h1
  have h2 : ∀ x : ℝ, circ N (fun ν => if ν = 0 then 1 else 0) x = (N : ℝ)⁻¹ := by
    intro x
    have := h0 (fun _ => 1) x
    simpa using this
  simp_rw [h2, ← Finset.sum_mul] at h1
  rw [mul_comm] at h1
  exact mul_left_cancel₀ (inv_ne_zero hN) h1

/-! ## 3. The action and the form are linear -/

theorem quad_symm (f : ℝ → ℝ) (c c' : Fin N → ℝ) : quad f c c' = quad f c' c := by
  unfold quad act
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← circ_neg f ((j : ℝ) - (i : ℝ)), neg_sub]
  ring

theorem act_add (f : ℝ → ℝ) (c c' : Fin N → ℝ) : act f (c + c') = act f c + act f c' := by
  funext i
  simp only [act, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem act_smul (f : ℝ → ℝ) (a : ℝ) (c : Fin N → ℝ) : act f (a • c) = a • act f c := by
  funext i
  simp only [act, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem act_zero (f : ℝ → ℝ) : act f (0 : Fin N → ℝ) = 0 := by
  funext i
  simp [act]

theorem act_neg (f : ℝ → ℝ) (c : Fin N → ℝ) : act f (-c) = -act f c := by
  rw [← neg_one_smul ℝ c, act_smul, neg_one_smul]

theorem act_sub (f : ℝ → ℝ) (c c' : Fin N → ℝ) : act f (c - c') = act f c - act f c' := by
  rw [sub_eq_add_neg, act_add, act_neg, ← sub_eq_add_neg]

theorem act_sum {ι : Type*} (f : ℝ → ℝ) (s : Finset ι) (v : ι → Fin N → ℝ) : act f (∑ a ∈ s, v a) = ∑ a ∈ s, act f (v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [act_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, act_add, ih]

theorem quad_add_right (f : ℝ → ℝ) (c c' c'' : Fin N → ℝ) : quad f c (c' + c'') = quad f c c' + quad f c c'' := by
  simp only [quad, act_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem quad_add_left (f : ℝ → ℝ) (c c' c'' : Fin N → ℝ) : quad f (c + c') c'' = quad f c c'' + quad f c' c'' := by
  simp only [quad, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem quad_smul_right (f : ℝ → ℝ) (a : ℝ) (c c' : Fin N → ℝ) : quad f c (a • c') = a * quad f c c' := by
  simp only [quad, act_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem quad_smul_left (f : ℝ → ℝ) (a : ℝ) (c c' : Fin N → ℝ) : quad f (a • c) c' = a * quad f c c' := by
  rw [quad_symm, quad_smul_right, quad_symm]

theorem quad_zero_right (f : ℝ → ℝ) (c : Fin N → ℝ) : quad f c 0 = 0 := by
  simp [quad, act_zero]

theorem quad_zero_left (f : ℝ → ℝ) (c : Fin N → ℝ) : quad f 0 c = 0 := by
  simp [quad]

theorem quad_neg_right (f : ℝ → ℝ) (c c' : Fin N → ℝ) : quad f c (-c') = -quad f c c' := by
  rw [← neg_one_smul ℝ c', quad_smul_right, neg_one_mul]

theorem quad_neg_left (f : ℝ → ℝ) (c c' : Fin N → ℝ) : quad f (-c) c' = -quad f c c' := by
  rw [← neg_one_smul ℝ c, quad_smul_left, neg_one_mul]

theorem quad_sub_right (f : ℝ → ℝ) (c c' c'' : Fin N → ℝ) : quad f c (c' - c'') = quad f c c' - quad f c c'' := by
  rw [sub_eq_add_neg, quad_add_right, quad_neg_right, ← sub_eq_add_neg]

theorem quad_sub_left (f : ℝ → ℝ) (c c' c'' : Fin N → ℝ) : quad f (c - c') c'' = quad f c c'' - quad f c' c'' := by
  rw [sub_eq_add_neg, quad_add_left, quad_neg_left, ← sub_eq_add_neg]

theorem quad_sum_right {ι : Type*} (f : ℝ → ℝ) (s : Finset ι) (c : Fin N → ℝ) (v : ι → Fin N → ℝ) :
    quad f c (∑ a ∈ s, v a) = ∑ a ∈ s, quad f c (v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quad_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, quad_add_right, ih]

theorem quad_sum_left {ι : Type*} (f : ℝ → ℝ) (s : Finset ι) (v : ι → Fin N → ℝ) (c : Fin N → ℝ) :
    quad f (∑ a ∈ s, v a) c = ∑ a ∈ s, quad f (v a) c := by
  rw [quad_symm, quad_sum_right]
  exact Finset.sum_congr rfl fun a _ => quad_symm _ _ _

theorem act_congr {f h : ℝ → ℝ} (hfh : ∀ k < N, f (nu N k) = h (nu N k)) (c : Fin N → ℝ) : act f c = act h c := by
  funext i
  exact Finset.sum_congr rfl fun j _ => by rw [circ_congr hfh]

theorem quad_congr {f h : ℝ → ℝ} (hfh : ∀ k < N, f (nu N k) = h (nu N k)) (c c' : Fin N → ℝ) : quad f c c' = quad h c c' := by
  unfold quad
  rw [act_congr hfh]

theorem circ_add_fun (f h : ℝ → ℝ) (x : ℝ) : circ N (fun ν => f ν + h ν) x = circ N f x + circ N h x := by
  simp only [circ, add_mul, Finset.sum_add_distrib, mul_add]

theorem circ_mul_const (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : circ N (fun ν => a * f ν) x = a * circ N f x := by
  simp only [circ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem act_add_fun (f h : ℝ → ℝ) (c : Fin N → ℝ) : act (fun ν => f ν + h ν) c = act f c + act h c := by
  funext i
  simp only [act, circ_add_fun, add_mul, Finset.sum_add_distrib, Pi.add_apply]

theorem act_mul_const (a : ℝ) (f : ℝ → ℝ) (c : Fin N → ℝ) : act (fun ν => a * f ν) c = a • act f c := by
  funext i
  simp only [act, circ_mul_const, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem quad_add_fun (f h : ℝ → ℝ) (c c' : Fin N → ℝ) : quad (fun ν => f ν + h ν) c c' = quad f c c' + quad h c c' := by
  simp only [quad, act_add_fun, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem quad_mul_const (a : ℝ) (f : ℝ → ℝ) (c c' : Fin N → ℝ) : quad (fun ν => a * f ν) c c' = a * quad f c c' := by
  simp only [quad, act_mul_const, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The form on two points of the circle is the kernel at their difference. -/
theorem quad_single (f : ℝ → ℝ) (i j : Fin N) : quad f (Pi.single i 1) (Pi.single j 1) = circ N f ((i : ℝ) - (j : ℝ)) := by
  simp [quad, act, Pi.single_apply]

/-! ## 4. Products -/

/-- **Functions of the frequency multiply.** -/
theorem act_act [NeZero N] (f h : ℝ → ℝ) (c : Fin N → ℝ) : act f (act h c) = act (fun ν => f ν * h ν) c := by
  funext i
  unfold act
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 := circ_conv (N := N) f h ((i : ℕ) : ℤ) ((l : ℕ) : ℤ)
  simp only [Int.cast_natCast] at h1
  rw [← h1, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sum_act_mul (f : ℝ → ℝ) (c c' : Fin N → ℝ) : ∑ i, act f c i * c' i = quad f c c' := by
  rw [quad_symm]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem quad_act [NeZero N] (f h h' : ℝ → ℝ) (c c' : Fin N → ℝ) :
    quad f (act h c) (act h' c') = quad (fun ν => h ν * f ν * h' ν) c c' := by
  have h1 : quad f (act h c) (act h' c') = quad h c (act f (act h' c')) := sum_act_mul h c _
  rw [h1]
  unfold quad
  rw [act_act, act_act]

theorem act_one [NeZero N] (c : Fin N → ℝ) : act (fun _ => 1) c = c := by
  funext i
  simp [act, circ_one_sub]

theorem quad_one [NeZero N] (c c' : Fin N → ℝ) : quad (fun _ => 1) c c' = ∑ i, c i * c' i := by
  simp only [quad, act_one]

/-- The constant mode is an eigenvector with the value at frequency zero. -/
theorem quad_const_mode [NeZero N] (f : ℝ → ℝ) {c : Fin N → ℝ} {a : ℝ} (hc : ∀ i, c i = a) : act f c = fun _ => f 0 * a := by
  funext i
  have h := sum_circ (N := N) f ((i : ℕ) : ℤ)
  simp only [Int.cast_natCast] at h
  simp only [act, hc, ← Finset.sum_mul, h]

theorem sum_act [NeZero N] (f : ℝ → ℝ) (c : Fin N → ℝ) : ∑ i, act f c i = f 0 * ∑ i, c i := by
  have h := sum_act_mul f c fun _ => 1
  simp only [mul_one] at h
  rw [h, quad, quad_const_mode f (a := 1) fun _ => rfl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ## 5. The form as a sum over the modes -/

/-- The cosine coefficient of a vector at the mode `k`. -/
def coefC (c : Fin N → ℝ) (k : ℕ) : ℝ := ∑ i : Fin N, c i * Real.cos (2 * π * k * i / N)

/-- The sine coefficient of a vector at the mode `k`. -/
def coefS (c : Fin N → ℝ) (k : ℕ) : ℝ := ∑ i : Fin N, c i * Real.sin (2 * π * k * i / N)

theorem coefC_zero (c : Fin N → ℝ) : coefC c 0 = ∑ i, c i := by simp [coefC]

theorem coefS_zero (c : Fin N → ℝ) : coefS c 0 = 0 := by simp [coefS]

/-- **The form is a sum over the modes**, each with the weight `f(ν_k)`. -/
theorem quad_eq (f : ℝ → ℝ) (c c' : Fin N → ℝ) :
    quad f c c' = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (nu N k) * (coefC c k * coefC c' k + coefS c k * coefS c' k) := by
  have h1 : quad f c c' = ∑ i : Fin N, ∑ j : Fin N, ∑ k ∈ Finset.range N, (N : ℝ)⁻¹ * (f (nu N k) *
      ((c i * Real.cos (2 * π * k * i / N)) * (c' j * Real.cos (2 * π * k * j / N)) + (c i * Real.sin (2 * π * k * i / N)) * (c' j * Real.sin (2 * π * k * j / N)))) := by
    unfold quad act circ
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show 2 * π * k * ((i : ℝ) - (j : ℝ)) / N = 2 * π * k * i / N - 2 * π * k * j / N by ring, Real.cos_sub]
    ring
  rw [h1, Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  rfl

theorem quad_nonneg {f : ℝ → ℝ} (hf : ∀ k < N, 0 ≤ f (nu N k)) (c : Fin N → ℝ) : 0 ≤ quad f c c := by
  rw [quad_eq]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk => mul_nonneg (hf k (Finset.mem_range.1 hk)) ?_)
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem quad_mono {f h : ℝ → ℝ} (hfh : ∀ k < N, f (nu N k) ≤ h (nu N k)) (c : Fin N → ℝ) : quad f c c ≤ quad h c c := by
  rw [quad_eq, quad_eq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hfh k (Finset.mem_range.1 hk)) ?_) (by positivity)
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- The modes on which the first vector vanishes do not count in the bound. -/
theorem abs_quad_le_of_modes [NeZero N] {f : ℝ → ℝ} {c c' : Fin N → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ k < N, |f (nu N k)| ≤ B ∨ (coefC c k = 0 ∧ coefS c k = 0)) :
    |quad f c c'| ≤ B * (√(∑ i, c i ^ 2) * √(∑ i, c' i ^ 2)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hP : ∀ v : Fin N → ℝ, ∑ k ∈ Finset.range N, √(coefC v k ^ 2 + coefS v k ^ 2) ^ 2 = N * ∑ i, v i ^ 2 := by
    intro v
    have h1 := quad_eq (fun _ => 1) v v
    rw [quad_one] at h1
    have h2 : ∑ i, v i * v i = ∑ i, v i ^ 2 := Finset.sum_congr rfl fun i _ => (sq _).symm
    rw [← h2, h1, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hterm : ∀ k ∈ Finset.range N, |f (nu N k) * (coefC c k * coefC c' k + coefS c k * coefS c' k)| ≤
      B * (√(coefC c k ^ 2 + coefS c k ^ 2) * √(coefC c' k ^ 2 + coefS c' k ^ 2)) := by
    intro k hk
    rcases hf k (Finset.mem_range.1 hk) with h | ⟨h1, h2⟩
    · rw [abs_mul]
      refine mul_le_mul h ?_ (abs_nonneg _) hB
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      nlinarith [sq_nonneg (coefC c k * coefS c' k - coefS c k * coefC c' k)]
    · rw [h1, h2]
      simp
  rw [quad_eq, abs_mul, abs_of_pos (inv_pos.2 hN)]
  calc (N : ℝ)⁻¹ * |∑ k ∈ Finset.range N, f (nu N k) * (coefC c k * coefC c' k + coefS c k * coefS c' k)|
      ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, B * (√(coefC c k ^ 2 + coefS c k ^ 2) * √(coefC c' k ^ 2 + coefS c' k ^ 2)) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)) (inv_pos.2 hN).le
    _ ≤ (N : ℝ)⁻¹ * (B * (√(N * ∑ i, c i ^ 2) * √(N * ∑ i, c' i ^ 2))) := by
        rw [← Finset.mul_sum, ← hP c, ← hP c']
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hB) (inv_pos.2 hN).le
    _ = B * (√(∑ i, c i ^ 2) * √(∑ i, c' i ^ 2)) := by
        rw [Real.sqrt_mul hN.le, Real.sqrt_mul hN.le]
        have h := Real.mul_self_sqrt hN.le
        calc (N : ℝ)⁻¹ * (B * (√(N : ℝ) * √(∑ i, c i ^ 2) * (√(N : ℝ) * √(∑ i, c' i ^ 2))))
            = (N : ℝ)⁻¹ * (√(N : ℝ) * √(N : ℝ)) * (B * (√(∑ i, c i ^ 2) * √(∑ i, c' i ^ 2))) := by ring
          _ = _ := by rw [h, inv_mul_cancel₀ hN.ne', one_mul]

/-- **The form is bounded by the largest value of `f` on the frequencies.** -/
theorem abs_quad_le [NeZero N] {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ k < N, |f (nu N k)| ≤ B) (c c' : Fin N → ℝ) :
    |quad f c c'| ≤ B * (√(∑ i, c i ^ 2) * √(∑ i, c' i ^ 2)) :=
  abs_quad_le_of_modes hB fun k hk => Or.inl (hf k hk)

/-- With total momentum zero the mode `k = 0` does not count. -/
theorem abs_quad_le_of_sum [NeZero N] {f : ℝ → ℝ} {B : ℝ} {c : Fin N → ℝ} (hc : ∑ i, c i = 0) (hB : 0 ≤ B)
    (hf : ∀ k, 1 ≤ k → k < N → |f (nu N k)| ≤ B) (c' : Fin N → ℝ) :
    |quad f c c'| ≤ B * (√(∑ i, c i ^ 2) * √(∑ i, c' i ^ 2)) := by
  refine abs_quad_le_of_modes hB fun k hk => ?_
  rcases Nat.eq_zero_or_pos k with rfl | h
  · exact Or.inr ⟨by rw [coefC_zero, hc], coefS_zero c⟩
  · exact Or.inl (hf k h hk)

/-- The mode `k = 0` alone. -/
theorem sq_sum_le_quad [NeZero N] {f : ℝ → ℝ} (hf : ∀ k < N, 0 ≤ f (nu N k)) (c : Fin N → ℝ) : (∑ i, c i) ^ 2 / N * f 0 ≤ quad f c c := by
  rw [quad_eq]
  have h := Finset.single_le_sum (f := fun k => f (nu N k) * (coefC c k * coefC c k + coefS c k * coefS c k))
    (fun k hk => mul_nonneg (hf k (Finset.mem_range.1 hk)) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))) (Finset.mem_range.2 (NeZero.pos N))
  simp only [nu_zero, coefC_zero, coefS_zero, mul_zero, add_zero] at h
  calc (∑ i, c i) ^ 2 / N * f 0 = (N : ℝ)⁻¹ * (f 0 * ((∑ i, c i) * ∑ i, c i)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-! ## 6. The decay of a kick -/

theorem sum_sq_act [NeZero N] (f : ℝ → ℝ) (c : Fin N → ℝ) : ∑ i, act f c i ^ 2 = quad (fun ν => f ν ^ 2) c c := by
  have h := quad_act (fun _ => 1) f f c c
  rw [quad_one] at h
  simp only [mul_one, ← sq] at h
  exact h

theorem sum_sq_act_damp_le [NeZero N] {s : ℝ} (hs : 0 ≤ s) (c : Fin N → ℝ) : ∑ i, act (dampF s) c i ^ 2 ≤ ∑ i, c i ^ 2 := by
  have h1 : ∑ i, c i ^ 2 = quad (fun _ => 1) c c := by
    rw [quad_one]
    exact Finset.sum_congr rfl fun i _ => sq _
  rw [sum_sq_act, h1]
  refine quad_mono (fun k hk => ?_) c
  have h2 : dampF s (nu N k) ≤ 1 := by
    unfold dampF
    rw [Real.exp_le_one_iff]
    have := nu_nonneg hk
    simp only [Left.neg_nonpos_iff]
    positivity
  exact pow_le_one₀ (Real.exp_pos _).le h2

theorem act_damp_zero [NeZero N] (c : Fin N → ℝ) : act (dampF 0) c = c := by
  have h : dampF 0 = fun _ => 1 := by
    funext ν
    simp [dampF]
  rw [h, act_one]

theorem quad_cost_zero (c : Fin N → ℝ) : quad (costF 0) c c = 0 := by
  have h : costF 0 = fun ν => 0 * ν := by
    funext ν
    simp [costF]
  rw [h, quad_mul_const, zero_mul]

theorem hasDerivAt_circ {F : ℝ → ℝ → ℝ} {F' : ℝ → ℝ} {s : ℝ} (hF : ∀ k < N, HasDerivAt (fun s => F s (nu N k)) (F' (nu N k)) s) (x : ℝ) :
    HasDerivAt (fun s => circ N (F s) x) (circ N F' x) s := by
  unfold circ
  exact (HasDerivAt.fun_sum fun k hk => (hF k (Finset.mem_range.1 hk)).mul_const _).const_mul _

theorem hasDerivAt_act {F : ℝ → ℝ → ℝ} {F' : ℝ → ℝ} {s : ℝ} (hF : ∀ k < N, HasDerivAt (fun s => F s (nu N k)) (F' (nu N k)) s) (c : Fin N → ℝ)
    (i : Fin N) : HasDerivAt (fun s => act (F s) c i) (act F' c i) s := by
  unfold act
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_circ hF _).mul_const _

theorem hasDerivAt_quad {F : ℝ → ℝ → ℝ} {F' : ℝ → ℝ} {s : ℝ} (hF : ∀ k < N, HasDerivAt (fun s => F s (nu N k)) (F' (nu N k)) s) (c c' : Fin N → ℝ) :
    HasDerivAt (fun s => quad (F s) c c') (quad F' c c') s := by
  unfold quad
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_act hF _ _).const_mul _

/-- **The kick decays by `K`**: `d/ds e^{−2sK}c = −2K e^{−2sK}c`. -/
theorem hasDerivAt_act_damp [NeZero N] (c : Fin N → ℝ) (i : Fin N) (s : ℝ) :
    HasDerivAt (fun s => act (dampF s) c i) (-(2 * act id (act (dampF s) c) i)) s := by
  have h1 : ∀ k < N, HasDerivAt (fun s => dampF s (nu N k)) ((fun ν => -2 * (id ν * dampF s ν)) (nu N k)) s := by
    intro k _
    have h2 : HasDerivAt (fun s : ℝ => -(2 * s * nu N k)) (-(2 * nu N k)) s := by
      exact ((((hasDerivAt_id' s).const_mul 2).mul_const (nu N k)).fun_neg).congr_deriv (by ring)
    have h3 := h2.exp
    refine h3.congr_deriv ?_
    simp only [dampF, id]
    ring
  refine (hasDerivAt_act (F := dampF) (F' := fun ν => -2 * (id ν * dampF s ν)) h1 c i).congr_deriv ?_
  rw [act_act, act_mul_const]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **The energy spent by the kick.** -/
theorem hasDerivAt_quad_cost [NeZero N] (c : Fin N → ℝ) (s : ℝ) :
    HasDerivAt (fun s => quad (costF s) c c) (∑ i, act (dampF s) c i ^ 2) s := by
  rw [sum_sq_act]
  refine hasDerivAt_quad (F := costF) (F' := fun ν => dampF s ν ^ 2) (fun k _ => ?_) c c
  generalize nu N k = ν
  by_cases h : ν = 0
  · subst h
    simpa [costF, dampF] using hasDerivAt_id' s
  · have h2 : HasDerivAt (fun s : ℝ => -(4 * s * ν)) (-(4 * ν)) s := by
      exact ((((hasDerivAt_id' s).const_mul 4).mul_const ν).fun_neg).congr_deriv (by ring)
    have h3 := (h2.exp.const_sub 1).div_const (4 * ν)
    simp only [costF, if_neg h]
    refine h3.congr_deriv ?_
    simp only [dampF]
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -(2 * s * ν) = -(4 * s * ν) by push_cast; ring]
    field_simp

/-! ## 7. The square of the frequency -/

theorem circ_sq [NeZero N] (x : ℝ) :
    circ N (fun ν => ν ^ 2) x = 2 * circ N (fun _ => 1) x - circ N (fun _ => 1) (x + 1) - circ N (fun _ => 1) (x - 1) := by
  unfold circ
  rw [mul_left_comm, ← mul_sub, ← mul_sub, Finset.mul_sum (Finset.range N) _ (2 : ℝ), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show 2 * π * k * (x + 1) / N = 2 * π * k * x / N + 2 * (π * k / N) by ring, show 2 * π * k * (x - 1) / N = 2 * π * k * x / N - 2 * (π * k / N) by ring,
    Real.cos_add, Real.cos_sub, nu]
  beta_reduce
  rw [mul_pow, Real.sin_sq, Real.cos_two_mul]
  ring

theorem fin_dvd_succ_iff [NeZero N] (i j : Fin N) : (N : ℤ) ∣ ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) + 1 ↔ j = finRotate N i := by
  have h1 := i.2
  have h2 := j.2
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := NeZero.pos N; omega⟩
  rw [Fin.ext_iff, finRotate_apply, Fin.val_add_one]
  split_ifs with h
  · have h3 : (i : ℕ) = M := by rw [h]; rfl
    constructor
    · intro hd
      have h4 : ((M + 1 : ℕ) : ℤ) ∣ ((j : ℕ) : ℤ) := by
        have := (dvd_refl ((M + 1 : ℕ) : ℤ)).sub hd
        rwa [h3, show ((M + 1 : ℕ) : ℤ) - (((M : ℕ) : ℤ) - ((j : ℕ) : ℤ) + 1) = ((j : ℕ) : ℤ) by push_cast; ring] at this
      have h5 := Int.eq_zero_of_abs_lt_dvd h4 (by rw [abs_lt]; constructor <;> omega)
      exact_mod_cast h5
    · intro h4
      rw [h3, h4]
      simp
  · have h3 : (i : ℕ) ≠ M := fun h' => h (Fin.ext h')
    constructor
    · intro hd
      have h5 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
      omega
    · intro h4
      rw [h4]
      push_cast
      simp

/-- **The square of the frequency is the energy of the bonds.** -/
theorem quad_sq [NeZero N] (u : Fin N → ℝ) : quad (fun ν => ν ^ 2) u u = ∑ i, (u i - u (finRotate N i)) ^ 2 := by
  have h1 : ∀ i j : Fin N, circ N (fun _ => 1) ((i : ℝ) - (j : ℝ) + 1) = if j = finRotate N i then 1 else 0 := by
    intro i j
    rw [show (i : ℝ) - (j : ℝ) + 1 = ((((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) + 1 : ℤ) : ℝ) by push_cast; ring, circ_one]
    simp only [fin_dvd_succ_iff]
  have h2 : ∀ i j : Fin N, circ N (fun _ => 1) ((i : ℝ) - (j : ℝ) - 1) = if i = finRotate N j then 1 else 0 := by
    intro i j
    rw [← h1 j i, ← circ_neg]
    congr 1
    ring
  have h3 : quad (fun ν => ν ^ 2) u u = 2 * ∑ i, u i * u i - 2 * ∑ i, u i * u (finRotate N i) := by
    have e1 : ∑ i : Fin N, ∑ j : Fin N, u i * ((if i = j then (1 : ℝ) else 0) * u j) = ∑ i, u i * u i := by simp
    have e2 : ∑ i : Fin N, ∑ j : Fin N, u i * ((if j = finRotate N i then (1 : ℝ) else 0) * u j) = ∑ i, u i * u (finRotate N i) := by simp
    have e3 : ∑ i : Fin N, ∑ j : Fin N, u i * ((if i = finRotate N j then (1 : ℝ) else 0) * u j) = ∑ i, u i * u (finRotate N i) := by
      rw [Finset.sum_comm]
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    calc quad (fun ν => ν ^ 2) u u = ∑ i : Fin N, ∑ j : Fin N, (2 * (u i * ((if i = j then (1 : ℝ) else 0) * u j)) -
          u i * ((if j = finRotate N i then (1 : ℝ) else 0) * u j) - u i * ((if i = finRotate N j then (1 : ℝ) else 0) * u j)) := by
          unfold quad act
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [circ_sq, circ_one_sub, h1, h2]
          ring
      _ = _ := by
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at e1 e2 e3 ⊢
          rw [e1, e2, e3]
          ring
  have h4 : ∑ i, u (finRotate N i) * u (finRotate N i) = ∑ i, u i * u i := Equiv.sum_comp (finRotate N) fun i => u i * u i
  rw [h3]
  have h5 : ∑ i, (u i - u (finRotate N i)) ^ 2 = ∑ i, u i * u i - 2 * ∑ i, u i * u (finRotate N i) + ∑ i, u (finRotate N i) * u (finRotate N i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h5, h4]
  ring

end RH.GravityLaw.FreeString
