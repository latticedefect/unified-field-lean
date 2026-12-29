import Vendor.Whole.Dec29.SU3Floor.Strip

/-!
# The floor of the Wilson weight on `SU(N)`, `N` odd: the gap to `β (1 + cos(π/N)) ≤ 1/7` and the strip to `9 (1 + cos(π/N)) |Re z| < 1`

Tom, 2026-12-29: "Do the odd N case too, −cos(π/N)".

On `SU(N)` with `N` odd, `−1` is not in the group, and the real part of the normalised trace is at least `−cos(π/N)`; it is reached at the
centre element `e^{iπ(N−1)/N} I`. So Wilson's weight `e^{−β(1 − Re tr/N)}` has the floor `e^{−(1 + cos(π/N))β}`, where `RH.HurwitzGauge.wilson`
used `e^{−2β}` for every `N`.

* **`re_trace_ge_odd`**: `Re tr g ≥ −N cos(π/N)` for every `g ∈ SU(N)`, `N` odd. Write each eigenvalue as `λ = −e^{iψ}`, `ψ ∈ (−π, π]`. Their
  product is `1` and `N` is odd, so `Σ ψ ≡ π (mod 2π)` and `Σ |ψ| ≥ π` (**`sum_arg_ge`**). Then `Σ cos |ψ| ≤ N cos(π/N)` (**`sum_cos_le`**): if
  every `|ψ| ≤ π/2`, by the tangent of `cos` at `π/N` (`tangent_cos`, from its concavity on `[−π/2, π/2]`); otherwise one cosine is at most `0`
  and the rest at most `1`, and `N − 1 ≤ N cos(π/N)` once `π² ≤ 2N`, that is `N ≥ 5`. `N = 3` is `RH.SU3Floor.re_sum_three`, `N = 1` is `g = 1`.
* **`plaq_centre_odd`**: the centre element reaches it, so the floor cannot be raised.
* **`wilsonOdd`**, **`infl_odd`**: the influence of one plaquette is `tanh((1 + cos(π/N))β/2)`.
* **`smallBox_odd`**, **`uniformGap_odd`**: the one box and the gap uniform in the volume for `(1 + cos(π/N)) β ≤ 1/7`. At `N = 3` that is `2/21`;
  **`uniformGap_su5`**: at `N = 5`, with `cos(π/5) = φ/2`, it is `β ≤ 2/(7(2 + φ))`, about `0.0790`. As `N → ∞` it falls to `1/14`.
* **`noZeros_odd`**: the strip in the coupling for `9 (1 + cos(π/N)) |Re z| < 1`, `N ≥ 3` odd: the plaquette function, centred at
  `(1 − cos(π/N))/2`, has half-width `(1 + cos(π/N))/2`. At `N = 3` that is `2/27`; **`noZeros_su5`**: at `N = 5`, `2/(9(2 + φ))`, about `0.0614`.

**What it is not.** Strong coupling, as at `N = 3`. Even `N` stays at `1/14` and `1/18`: there `−1` is in the group.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

noncomputable section

namespace RH.SU3Floor

open Real Polynomial Matrix MeasureTheory StatementsV3 Set RH.SpectralWeight RH.TransferOperator RH.HurwitzGauge RH.OneBox RH.ZeroFree RH.GapStrip

/-! ## Angles on the circle -/

/-- **The tangent of `cos`** on `[−π/2, π/2]`, where it is concave. -/
theorem tangent_cos {a t : ℝ} (ha : a ∈ Icc (-(π / 2)) (π / 2)) (ht : t ∈ Icc (-(π / 2)) (π / 2)) :
    cos t ≤ cos a - sin a * (t - a) := by
  have hc := strictConcaveOn_cos_Icc.concaveOn
  have hd : ∀ x, DifferentiableAt ℝ cos x := fun x => differentiableAt_cos
  rcases lt_trichotomy a t with h | rfl | h
  · have := hc.slope_le_deriv ha ht h (hd a)
    rw [Real.deriv_cos, slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
    linarith
  · simp
  · have := hc.deriv_le_slope ht ha h (hd a)
    rw [Real.deriv_cos, slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
    linarith

/-- **`n ≥ 5` angles in `[0, π]` adding to at least `π` have cosines adding to at most `n cos(π/n)`.** -/
theorem sum_cos_le (s : Multiset ℝ) (hn : 5 ≤ Multiset.card s) (h0 : ∀ t ∈ s, 0 ≤ t ∧ t ≤ π) (hsum : π ≤ s.sum) :
    (s.map cos).sum ≤ Multiset.card s * cos (π / Multiset.card s) := by
  set n := Multiset.card s with hnd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  set a := π / n with ha
  have ha0 : 0 ≤ a := div_nonneg pi_pos.le hn0.le
  have ha1 : a ≤ π / 2 := div_le_div_of_nonneg_left pi_pos.le two_pos (by linarith)
  by_cases hbig : ∃ t ∈ s, π / 2 < t
  · obtain ⟨t₀, ht₀, hlt⟩ := hbig
    obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem ht₀
    have hc0 : cos t₀ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hlt.le (by linarith [(h0 t₀ ht₀).2, pi_pos])
    have hr : (r.map cos).sum ≤ Multiset.card r := by
      have := Multiset.sum_map_le_sum_map (s := r) cos (fun _ => (1 : ℝ)) (fun x _ => cos_le_one x)
      simpa using this
    have hcard : (n : ℝ) = Multiset.card r + 1 := by rw [hnd, Multiset.card_cons]; push_cast; ring
    have hcos : 1 - a ^ 2 / 2 ≤ cos a := one_sub_sq_div_two_le_cos
    have hpi : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
    have key : (n : ℝ) - 1 ≤ n * cos a := by
      have e : (n : ℝ) * a ^ 2 = π ^ 2 / n := by rw [ha]; field_simp
      have h2 : π ^ 2 / n ≤ 2 := by rw [div_le_iff₀ hn0]; linarith
      nlinarith [mul_le_mul_of_nonneg_left hcos hn0.le]
    rw [Multiset.map_cons, Multiset.sum_cons]
    linarith
  · push Not at hbig
    have hle : ∀ t ∈ s, cos t ≤ cos a - sin a * (t - a) := fun t ht =>
      tangent_cos ⟨by linarith, ha1⟩ ⟨by linarith [(h0 t ht).1, pi_pos], hbig t ht⟩
    have h1 := Multiset.sum_map_le_sum_map _ _ hle
    have h2 : (s.map fun t => cos a - sin a * (t - a)).sum = n * cos a - sin a * (s.sum - n * a) := by
      rw [Multiset.sum_map_sub, Multiset.sum_map_mul_left, Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate,
        Multiset.map_const', Multiset.sum_replicate, Multiset.map_id']
      simp [hnd, nsmul_eq_mul]
    have hna : (n : ℝ) * a = π := by rw [ha]; field_simp
    have hs : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [pi_pos])
    rw [h2, hna] at h1
    nlinarith

/-- A unit number is `−e^{iψ}`, `ψ = arg(−z)`: its real part is `−cos |ψ|`. -/
theorem re_eq_neg_cos {z : ℂ} (hz : ‖z‖ = 1) : z.re = -cos |Complex.arg (-z)| := by
  have hz0 : -z ≠ 0 := by intro h; rw [neg_eq_zero] at h; rw [h, norm_zero] at hz; exact zero_ne_one hz
  rw [cos_abs, Complex.cos_arg hz0, norm_neg, hz, div_one, Complex.neg_re, neg_neg]

/-- **An odd number of unit numbers with product one: the angles `|arg(−z)|` add to at least `π`.** -/
theorem sum_arg_ge (s : Multiset ℂ) (hodd : Odd (Multiset.card s)) (hn : ∀ z ∈ s, ‖z‖ = 1) (hp : s.prod = 1) :
    π ≤ (s.map fun z => |Complex.arg (-z)|).sum := by
  set S := (s.map fun z => Complex.arg (-z)).sum with hS
  have hexp : Complex.exp (S * Complex.I) = -1 := by
    have h1 : (s.map fun z => -z).prod = -1 := by
      rw [Multiset.prod_map_neg, hp, mul_one, hodd.neg_one_pow]
    have h2 : (s.map fun z => -z) = s.map fun z => Complex.exp ((Complex.arg (-z) : ℂ) * Complex.I) := by
      refine Multiset.map_congr rfl fun z hz => ?_
      have h := Complex.norm_mul_exp_arg_mul_I (-z)
      rw [norm_neg, hn z hz, Complex.ofReal_one, one_mul] at h
      exact h.symm
    have h0 : (S : ℂ) = (s.map fun z => ((Complex.arg (-z) : ℂ))).sum := by
      rw [hS]
      exact (map_multiset_sum Complex.ofRealHom _).trans (by rw [Multiset.map_map]; rfl)
    have h3 : ((S : ℂ) * Complex.I) = (s.map fun z => ((Complex.arg (-z) : ℂ) * Complex.I)).sum := by
      rw [h0, Multiset.sum_map_mul_right]
    rw [h3, Complex.exp_multiset_sum, Multiset.map_map, ← h1, h2]
    rfl
  have hk : ∃ k : ℤ, S = π + 2 * π * k := by
    have : Complex.exp ((S - π : ℝ) * Complex.I) = 1 := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hexp, Complex.exp_pi_mul_I]; norm_num
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 this
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this
    linarith
  obtain ⟨k, hk⟩ := hk
  have habs : π ≤ |S| := by
    rcases le_or_gt 0 k with h | h
    · have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast h
      have hS0 : π ≤ S := by rw [hk]; nlinarith [pi_pos]
      exact hS0.trans (le_abs_self S)
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have hS1 : S ≤ -π := by rw [hk]; nlinarith [pi_pos]
      rw [abs_of_neg (by linarith [pi_pos])]
      linarith
  refine habs.trans ?_
  have := Multiset.abs_sum_le_sum_abs (s := s.map fun z => Complex.arg (-z))
  rw [Multiset.map_map] at this
  exact this

/-- **An odd number `n` of unit numbers with product one have real parts adding to at least `−n cos(π/n)`.** -/
theorem re_sum_odd (s : Multiset ℂ) (hodd : Odd (Multiset.card s)) (hn : ∀ z ∈ s, ‖z‖ = 1) (hp : s.prod = 1) :
    -(Multiset.card s * cos (π / Multiset.card s)) ≤ s.sum.re := by
  obtain ⟨m, hm⟩ := hodd
  rcases Nat.lt_or_ge m 2 with h | h
  · interval_cases m
    · obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 hm
      simp only [Multiset.prod_singleton] at hp
      simp [hp]
    · obtain ⟨x, y, z, rfl⟩ := Multiset.card_eq_three.1 hm
      have hx := hn x (by simp)
      have hy := hn y (by simp)
      have hd : x * y * z = 1 := by simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton] at hp; rw [← hp]; ring
      have := re_sum_three hx hy hd
      have hc : cos (π / 3) = 1 / 2 := cos_pi_div_three
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton, Multiset.card_cons, Multiset.card_singleton] at this ⊢
      norm_num [hc]
      simp only [Complex.add_re] at this
      linarith
  · have h5 : 5 ≤ Multiset.card s := by omega
    set T := s.map fun z => |Complex.arg (-z)| with hT
    have hTc : Multiset.card T = Multiset.card s := Multiset.card_map _ _
    have h0 : ∀ t ∈ T, 0 ≤ t ∧ t ≤ π := fun t ht => by
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 ht
      exact ⟨abs_nonneg _, abs_le.2 ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩⟩
    have hcos := sum_cos_le T (hTc ▸ h5) h0 (sum_arg_ge s ⟨m, hm⟩ hn hp)
    rw [hTc, hT, Multiset.map_map] at hcos
    have hre : s.sum.re = (s.map Complex.re).sum := map_multiset_sum Complex.reAddGroupHom s
    have hre2 : (s.map Complex.re) = s.map fun z => -cos |Complex.arg (-z)| :=
      Multiset.map_congr rfl fun z hz => re_eq_neg_cos (hn z hz)
    rw [hre, hre2, Multiset.sum_map_neg]
    simp only [Function.comp_def] at hcos
    linarith

/-! ## The trace on `SU(N)`, `N` odd -/

/-- **`Re tr g ≥ −N cos(π/N)` on `SU(N)`, `N` odd.** -/
theorem re_trace_ge_odd {N : ℕ} (hN : Odd N) (g : SUN N) : -(N * cos (π / N)) ≤ (Matrix.trace (g : Matrix (Fin N) (Fin N) ℂ)).re := by
  set A := (g : Matrix (Fin N) (Fin N) ℂ) with hA
  obtain ⟨hU, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.1 g.2
  have hU' : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  have hcard : Multiset.card A.charpoly.roots = N := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have h := re_sum_odd A.charpoly.roots (by rw [hcard]; exact hN) (fun μ hμ => norm_root hU' (isRoot_of_mem_roots hμ))
    (by rw [← Matrix.det_eq_prod_roots_charpoly, hdet])
  rw [hcard, ← Matrix.trace_eq_sum_roots_charpoly] at h
  exact h

/-- **A plaquette of `SU(N)`, `N` odd, has `1 − Re tr/N ≤ 1 + cos(π/N)`.** -/
theorem plaq_le_odd {N : ℕ} (hN : Odd N) (g : SUN N) : plaq N g ≤ 1 + cos (π / N) := by
  have h := re_trace_ge_odd hN g
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN.pos
  unfold plaq
  have : -cos (π / N) ≤ (Matrix.trace (g : Matrix (Fin N) (Fin N) ℂ)).re / N := by
    rw [le_div_iff₀ hN0]; linarith
  linarith

/-- The centre element `e^{iπ(N−1)/N} I`. -/
def zetaOdd (N : ℕ) : ℂ := Complex.exp ((2 * π * (N / 2 : ℕ) / N : ℝ) * Complex.I)

theorem zetaOdd_norm (N : ℕ) : ‖zetaOdd N‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem zetaOdd_pow {N : ℕ} (hN : Odd N) : zetaOdd N ^ N = 1 := by
  obtain ⟨k, rfl⟩ := hN
  have hk : (2 * k + 1) / 2 = k := by omega
  have hN0 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [zetaOdd, hk, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨k, ?_⟩
  have hN0' : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hN0
  push_cast at hN0' ⊢
  field_simp

theorem zetaOdd_re {N : ℕ} (hN : Odd N) : (zetaOdd N).re = -cos (π / N) := by
  obtain ⟨k, rfl⟩ := hN
  have hk : (2 * k + 1) / 2 = k := by omega
  rw [zetaOdd, Complex.exp_ofReal_mul_I_re, hk]
  have hN0 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have e : 2 * π * (k : ℝ) / ((2 * k + 1 : ℕ) : ℝ) = π - π / ((2 * k + 1 : ℕ) : ℝ) := by
    field_simp; push_cast; ring
  rw [e, cos_pi_sub]

/-- **The centre element of `SU(N)`, `N` odd, nearest to `−1`.** -/
def centreOdd {N : ℕ} (hN : Odd N) : SUN N := ⟨zetaOdd N • 1, by
  have h1 := zetaOdd_norm N
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, star_smul, star_one, Matrix.smul_mul, Matrix.one_mul, smul_smul,
    Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  refine ⟨?_, zetaOdd_pow hN⟩
  have h2 : zetaOdd N * star (zetaOdd N) = 1 := by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; simp
  rw [h2, one_smul]⟩

/-- **The floor is reached at the centre**: `1 − Re tr/N = 1 + cos(π/N)`. -/
theorem plaq_centre_odd {N : ℕ} (hN : Odd N) : plaq N (centreOdd hN) = 1 + cos (π / N) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.pos.ne'
  unfold plaq centreOdd
  simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  rw [mul_comm, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zetaOdd_re hN]
  field_simp
  ring

/-! ## The weight with its floor, the box and the gap -/

/-- **Wilson's `SU(N)` weight, `N` odd, with the floor `e^{−(1 + cos(π/N))β}`.** -/
def wilsonOdd {N : ℕ} (hN : Odd N) {β : ℝ} (hβ : 0 ≤ β) : PlaqWeight N :=
  { wilson N hβ with
    c := Real.exp (-((1 + cos (π / N)) * β))
    c_pos := Real.exp_pos _
    lo := fun g => by
      show Real.exp (-((1 + cos (π / N)) * β)) ≤ Real.exp (-(β * plaq N g))
      exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (plaq_le_odd hN g) hβ]) }

/-- **The influence of one plaquette of `SU(N)`, `N` odd, is at most `tanh((1 + cos(π/N))β/2)`.** -/
theorem infl_odd {N : ℕ} (hN : Odd N) {β : ℝ} (hβ : 0 ≤ β) :
    Infl (wilson N hβ) ((1 - Real.exp (-((1 + cos (π / N)) * β))) / (1 + Real.exp (-((1 + cos (π / N)) * β)))) :=
  infl_floor (wilsonOdd hN hβ)

/-- `14 tanh(x/2) < 1` for `x ≤ 1/7`. -/
theorem floor_le {x : ℝ} (h : x ≤ 1 / 7) : 14 * ((1 - Real.exp (-x)) / (1 + Real.exp (-x))) < 1 := by
  have hpos := Real.exp_pos (-x)
  have hE : 13 / 15 < Real.exp (-x) := by
    refine lt_of_lt_of_le ?_ (Real.exp_le_exp.2 (by linarith : -(1 / 7 : ℝ) ≤ -x))
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    refine lt_of_pow_lt_pow_left₀ 7 (by norm_num) ?_
    rw [← Real.exp_nat_mul, show ((7 : ℕ) : ℝ) * (1 / 7) = 1 by norm_num]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  rw [← mul_div_assoc, div_lt_one (by linarith)]
  linarith

/-- **The small box of `SU(N)`, `N` odd, for `(1 + cos(π/N)) β ≤ 1/7`.** -/
theorem smallBox_odd {N : ℕ} (hN : Odd N) {β : ℝ} (hβ : 0 ≤ β) (h : (1 + cos (π / N)) * β ≤ 1 / 7) : RH.OneBox.SmallBox N β :=
  smallBox_of_infl hβ (infl_odd hN hβ) (floor_le h)

/-- **The mass gap of the four-dimensional `SU(N)` lattice theory, `N` odd, uniform in the volume, for `(1 + cos(π/N)) β ≤ 1/7`.** -/
theorem uniformGap_odd {N : ℕ} (hN : Odd N) {β : ℝ} (hβ : 0 ≤ β) (h : (1 + cos (π / N)) * β ≤ 1 / 7) : UniformGap N β := by
  rw [← uniformGapW_wilson_iff hβ]
  exact uniformGapW_of_infl _ (infl_odd hN hβ) (floor_le h)

/-- **`SU(5)`**: `cos(π/5) = φ/2`, so the gap holds for `β ≤ 2/(7(2 + φ))`, about `0.0790`. -/
theorem uniformGap_su5 {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 2 / (7 * (2 + goldenRatio))) : UniformGap 5 β := by
  refine uniformGap_odd (by decide) hβ ?_
  have hφ : 0 < 2 + goldenRatio := by linarith [goldenRatio_pos]
  have hc : 1 + cos (π / ((5 : ℕ) : ℝ)) = (2 + goldenRatio) / 2 := by
    rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, cos_pi_div_five, goldenRatio]; ring
  rw [hc]
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith

/-- And the small box of `SU(5)` there. -/
theorem smallBox_su5 {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 2 / (7 * (2 + goldenRatio))) : RH.OneBox.SmallBox 5 β := by
  refine smallBox_odd (by decide) hβ ?_
  have hφ : 0 < 2 + goldenRatio := by linarith [goldenRatio_pos]
  have hc : 1 + cos (π / ((5 : ℕ) : ℝ)) = (2 + goldenRatio) / 2 := by
    rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, cos_pi_div_five, goldenRatio]; ring
  rw [hc]
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith

/-! ## The strip -/

section sites

variable {N : ℕ} {X : Type} [Fintype X] [DecidableEq X] (sh : Fin 4 → X → X)

/-- The half-width and the centre of the plaquette function on `SU(N)`, `N` odd. -/
def wOdd (N : ℕ) : ℝ := (1 + cos (π / N)) / 2
def mOdd (N : ℕ) : ℝ := (1 - cos (π / N)) / 2

theorem wOdd_pos {N : ℕ} (h3 : 3 ≤ N) : 0 < wOdd N := by
  have hN : (3 : ℝ) ≤ N := by exact_mod_cast h3
  have h1 : 0 ≤ π / N := div_nonneg pi_pos.le (by linarith)
  have h2 : π / N ≤ π / 2 := div_le_div_of_nonneg_left pi_pos.le two_pos (by linarith)
  have := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h2⟩
  unfold wOdd; linarith

/-- **The centred plaquette of `SU(N)`**, `(Re tr/N − m)/w`. -/
def trO (N : ℕ) (p : X × Pl) (U : X × Fin 4 → SUN N) : ℝ := (wOdd N)⁻¹ * (trS sh N p U - mOdd N)

theorem sys_trO (hN : Odd N) (h3 : 3 ≤ N) : Sys (lkS sh) Finset.univ (trO sh N) where
  cont p := continuous_const.mul (((sys_trS (N := N) sh).cont p).sub continuous_const)
  le p U := by
    have hw := wOdd_pos h3
    have h1 := plaq_nonneg N (plaq4 sh (Function.curry U) p.1 p.2.1.1 p.2.1.2)
    have h2 := plaq_le_odd hN (plaq4 sh (Function.curry U) p.1 p.2.1.1 p.2.1.2)
    unfold trO trS
    rw [abs_mul, abs_inv, abs_of_pos hw, inv_mul_le_iff₀ hw, abs_le]
    unfold wOdd mOdd
    constructor <;> linarith
  dep p U V h := by
    unfold trO
    rw [(sys_trS (N := N) sh).dep p h]

theorem ZZ_trO (h3 : 3 ≤ N) (z : ℂ) : ZZ (sunHaar N) z (trS sh N) =
    Complex.exp (z * mOdd N * (Fintype.card (X × Pl) : ℂ)) * ZZ (sunHaar N) ((wOdd N : ℂ) * z) (trO sh N) := by
  have hw : (wOdd N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (wOdd_pos h3).ne'
  unfold ZZ RH.GapStrip.wt
  rw [← integral_const_mul]
  congr 1
  funext ω
  rw [← Complex.exp_add]
  congr 1
  unfold trO
  push_cast
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

end sites

/-- **The strip of `SU(N)`, `N ≥ 3` odd**, for `9 (1 + cos(π/N)) B < 1`, one width for every volume. -/
theorem strip_odd {N : ℕ} (hN : Odd N) (h3 : 3 ≤ N) {B : ℝ} (hB0 : 0 ≤ B) (hB : 9 * (1 + cos (π / N)) * B < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (X : Type) [Fintype X] (sh : Fin 4 → X → X), (∀ μ, Function.Injective (sh μ)) →
    ∀ z : ℂ, |z.re| ≤ B → |z.im| ≤ δ → siteZc N sh z ≠ 0 := by
  classical
  have hw := wOdd_pos h3
  obtain ⟨θ, δ, h0, h1, hδ, h⟩ := width (d := 6) (k := 3) (B := wOdd N * B) (by positivity)
    (by unfold wOdd; push_cast; linarith)
  refine ⟨δ / wOdd N, by positivity, fun X _ sh hsh z hz1 hz2 => ?_⟩
  have hw' : |wOdd N| = wOdd N := abs_of_pos hw
  have hw1 := h ((wOdd N : ℂ) * z) (by rw [Complex.re_ofReal_mul, abs_mul, hw']; exact mul_le_mul_of_nonneg_left hz1 hw.le)
    (by rw [Complex.im_ofReal_mul, abs_mul, hw']; rw [le_div_iff₀ hw] at hz2; linarith)
  have hne := no_zero (sunHaar N) (card_through sh hsh) (card_lkS sh) h0 h1 hw1 (sys_trO sh hN h3)
  rw [siteZc_eq_ZZ, ZZ_trO sh h3]
  exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (Complex.exp_ne_zero _) hne)

/-- **No zeros of the `SU(N)` boxes, `N ≥ 3` odd, near the real couplings for `9 (1 + cos(π/N)) B < 1`**, with no hypothesis. -/
theorem noZeros_odd {N : ℕ} (hN : Odd N) (h3 : 3 ≤ N) {B : ℝ} (hB0 : 0 ≤ B) (hB : 9 * (1 + cos (π / N)) * B < 1) :
    ∃ δ : ℝ, 0 < δ ∧ NoZeros N (-B) B δ := by
  obtain ⟨δ, hδ, h⟩ := strip_odd hN h3 hB0 hB
  refine ⟨δ, hδ, ⟨0, fun a _ z z1 z2 z3 => ⟨?_, ?_⟩⟩⟩
  · exact h _ _ (boxSh_injective _ _ _ _) z (abs_le.2 ⟨z1, z2⟩) z3.le
  · exact h _ _ (boxSh_injective _ _ _ _) z (abs_le.2 ⟨z1, z2⟩) z3.le

/-- **`SU(5)`**: no zeros for `|Re z| ≤ B < 2/(9(2 + φ))`, about `0.0614`. -/
theorem noZeros_su5 {B : ℝ} (hB0 : 0 ≤ B) (hB : B < 2 / (9 * (2 + goldenRatio))) : ∃ δ : ℝ, 0 < δ ∧ NoZeros 5 (-B) B δ := by
  refine noZeros_odd (by decide) (by norm_num) hB0 ?_
  have hφ : 0 < 2 + goldenRatio := by linarith [goldenRatio_pos]
  have hc : 1 + cos (π / ((5 : ℕ) : ℝ)) = (2 + goldenRatio) / 2 := by
    rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, cos_pi_div_five, goldenRatio]; ring
  rw [hc]
  rw [lt_div_iff₀ (by positivity)] at hB
  nlinarith

end RH.SU3Floor

end

#print axioms RH.SU3Floor.re_trace_ge_odd
#print axioms RH.SU3Floor.plaq_centre_odd
#print axioms RH.SU3Floor.smallBox_odd
#print axioms RH.SU3Floor.uniformGap_odd
#print axioms RH.SU3Floor.uniformGap_su5
#print axioms RH.SU3Floor.smallBox_su5
#print axioms RH.SU3Floor.noZeros_odd
#print axioms RH.SU3Floor.noZeros_su5
