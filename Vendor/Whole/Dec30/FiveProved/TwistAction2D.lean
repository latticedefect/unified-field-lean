import Vendor.Whole.Dec25.VortexJoins.FluxArea

/-!
# In two dimensions the twist raises the mean action: the twisted ratio of the SU(2) torus rises with the area

Tom, 2026-12-30: "prove the twist raises the mean action". This is the two-dimensional case, exactly, for the heat-kernel
(continuum) torus.

**The objects** (`RH.YangMillsTheta`, `RH.VortexJoins`). The SU(2) torus of area `t` (the coupling times the area,
`t = A/(2β)` in the limit `RH.YangMillsTheta.tendsto_torus`) is `heatTrace t = Σ_{n ≥ 1} e^{−n² t}`, `n` the dimension; with one
unit of 't Hooft flux it is `heatTraceTwisted t = Σ (−1)^{n−1} e^{−n² t}`. The flux fraction (the vortex deficit) is
`(1 − ymTorusTwisted t / ymTorus t)/2 = heatTrace (4t) / heatTrace t` (`RH.VortexJoins.torus_deficit_eq`).

**Theorem** (`twistRatio_mono`, `fluxFrac_anti`). The twisted ratio `ymTorusTwisted t / ymTorus t` is nondecreasing in the area
`t` on `(0, ∞)`, and the flux fraction `heatTrace (4t)/heatTrace t` is nonincreasing. At fixed area the coupling enters only
through `t ∝ 1/β`, so the twisted ratio is nonincreasing in `β`: `d/dβ log(Z_tw/Z) = ⟨S⟩ − ⟨S⟩_tw ≤ 0`, the twist raises the
mean action. In the dimensions: the mean Casimir `n²` over the even `n` is at least its mean over the odd `n`, at every `t`.

**How it goes.** `qr t` = (integer spins)/(half-integer spins) `= Σ_k e^{−(2k+1)² t} / Σ_k e^{−(2k+2)² t}`; the flux fraction
is `1/(1 + qr)`, so it is enough that `qr` rises.
* Large area, `t ≥ 3/20` (`qr_mono_large`): `qr' ≥ 0` because the even mean of `n²` is at least `4` (every even `n ≥ 2`) and the
  odd mean at most `4` (`od2_le`: the excess `Σ ((2k+1)² − 4) e^{−(2k+1)² t}` is `−3e^{−t}` plus a tail at most
  `(32/11) e^{−t}`, from `gk_le`, a geometric bound with ratio `9/20`).
* Small area, `t ≤ π²/60` (`qr_mono_small`): by the theta transformation of the tree (`RH.YangMillsTheta.area_duality`, at `t`
  and `4t`, with `RH.VortexJoins.heat_flux_eq`), `qr t = fR s` with `s = π²/(4t)` and
  `fR s = (1 − 2 heatTraceTwisted s)/(1 + 2 heatTrace s − √(π/s))` (`qr_eq_fR`). On `s ≥ 15` the term `−√(π/s)` rises like
  `s^{−3/2}` while the two theta corrections move like `e^{−s}` (`h2_le`: `Σ n² e^{−n² s} ≤ 2e^{−s}`), so `fR` falls
  (`fR_anti`). The two ranges overlap because `π² ≥ 9`.

**Used by name.** `heatTrace`, `heatTraceTwisted`, `hasSum_heatTrace`, `hasSum_heatTraceTwisted`, `area_duality`
(`AreaTransform.lean`); `ymTorus`, `ymTorusTwisted`; `heat_flux_eq`, `torus_deficit_eq`, `heatTrace_pos` (`FluxArea.lean`).

**What it does not do.** It is the continuum heat-kernel torus. The Wilson lattice torus `Z = Σ ĉ_k^A`,
`Z_tw = Σ (−1)^k ĉ_k^A` (`YMCentre.Toy2D.torusZ_div_hasSum`) converges to it (`RH.VortexJoins.tendsto_stiffness`), so the limit
of its flux fraction is monotone; the lattice monotonicity at finite `A` and `β` is not proved here. Nothing about four
dimensions.

**Triviality check.** The statement is not an identity: in the dimensions it is `⟨n²⟩_even ≥ ⟨n²⟩_odd` under `e^{−n² t}`, where
the even mean exceeds the odd one by about `1/√(π t)` at small `t` and by `3` at large `t`; the termwise comparison fails (the
coefficient of `e^{−13t}` in `Σ_{odd o, even e} (e² − o²) e^{−(o²+e²) t}` is `−5`). The proof needs the theta transformation.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwistAction2D

open Real Filter Topology Set RH.YangMillsTheta RH.TorusContinuum RH.VortexJoins

/-! ## Gaussian series in the dimension and their derivatives -/

/-- `Σ_k c_k e^{−m_k² t}`. -/
def ser (c m : ℕ → ℝ) (t : ℝ) : ℝ := ∑' k, c k * rexp (-(m k) ^ 2 * t)

/-- `Σ_k c_k m_k² e^{−m_k² t}`. -/
def ser2 (c m : ℕ → ℝ) (t : ℝ) : ℝ := ∑' k, c k * ((m k) ^ 2 * rexp (-(m k) ^ 2 * t))

/-- Coefficients at most `1` in size, the `k`-th dimension between `k + 1` and `2k + 2`. -/
structure Adm (c m : ℕ → ℝ) : Prop where
  c_le : ∀ k : ℕ, |c k| ≤ 1
  m_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤ m k
  m_le : ∀ k : ℕ, m k ≤ 2 * (k : ℝ) + 2

section series

variable {c m : ℕ → ℝ}

theorem summable_u {r : ℝ} (hr : 0 < r) :
    Summable fun k : ℕ => (2 * (k : ℝ) + 2) ^ 2 * rexp (-(r * ((k : ℝ) + 1))) := by
  have h := ((summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul 2 hr)).mul_left 4
  refine h.congr fun k => ?_
  push_cast
  rw [show -r * ((k : ℝ) + 1) = -(r * ((k : ℝ) + 1)) by ring]
  ring

theorem exp_le_of_adm (A : Adm c m) {r y : ℝ} (hr : 0 < r) (hy : r ≤ y) (k : ℕ) :
    rexp (-(m k) ^ 2 * y) ≤ rexp (-(r * ((k : ℝ) + 1))) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 := A.m_ge k
  have hsq : (k : ℝ) + 1 ≤ (m k) ^ 2 := by nlinarith [mul_le_mul h1 h1 (by positivity) (by linarith)]
  apply exp_le_exp.2
  nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ y),
    mul_le_mul_of_nonneg_right hy (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1)]

theorem term_le (A : Adm c m) {r y : ℝ} (hr : 0 < r) (hy : r ≤ y) (k : ℕ) :
    ‖c k * ((m k) ^ 2 * rexp (-(m k) ^ 2 * y))‖ ≤ (2 * (k : ℝ) + 2) ^ 2 * rexp (-(r * ((k : ℝ) + 1))) := by
  have hm0 : 0 ≤ m k := by linarith [A.m_ge k, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hsq : (m k) ^ 2 ≤ (2 * (k : ℝ) + 2) ^ 2 := pow_le_pow_left₀ hm0 (A.m_le k) 2
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (m k)), abs_of_pos (exp_pos _)]
  calc |c k| * ((m k) ^ 2 * rexp (-(m k) ^ 2 * y))
      ≤ 1 * ((2 * (k : ℝ) + 2) ^ 2 * rexp (-(r * ((k : ℝ) + 1)))) :=
        mul_le_mul (A.c_le k) (mul_le_mul hsq (exp_le_of_adm A hr hy k) (exp_pos _).le (by positivity))
          (by positivity) zero_le_one
    _ = _ := one_mul _

theorem summable_ser (A : Adm c m) {y : ℝ} (hy : 0 < y) : Summable fun k => c k * rexp (-(m k) ^ 2 * y) := by
  refine Summable.of_norm_bounded (summable_u hy) fun k => ?_
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  calc |c k| * rexp (-(m k) ^ 2 * y) ≤ 1 * rexp (-(y * ((k : ℝ) + 1))) :=
        mul_le_mul (A.c_le k) (exp_le_of_adm A hy le_rfl k) (exp_pos _).le zero_le_one
    _ ≤ (2 * (k : ℝ) + 2) ^ 2 * rexp (-(y * ((k : ℝ) + 1))) := by
        rw [one_mul]; exact le_mul_of_one_le_left (exp_pos _).le (by nlinarith)

theorem summable_ser2 (A : Adm c m) {y : ℝ} (hy : 0 < y) :
    Summable fun k => c k * ((m k) ^ 2 * rexp (-(m k) ^ 2 * y)) :=
  Summable.of_norm_bounded (summable_u hy) fun k => term_le A hy le_rfl k

/-- **The derivative of a Gaussian series in the dimension.** -/
theorem hasDerivAt_ser (A : Adm c m) {t : ℝ} (ht : 0 < t) : HasDerivAt (ser c m) (-ser2 c m t) t := by
  have hd : ∀ (k : ℕ) (y : ℝ), HasDerivAt (fun z => c k * rexp (-(m k) ^ 2 * z))
      (-(c k * ((m k) ^ 2 * rexp (-(m k) ^ 2 * y)))) y := fun k y => by
    have h := (((hasDerivAt_id' y).const_mul (-(m k) ^ 2)).exp).const_mul (c k)
    exact h.congr_deriv (by ring)
  have hmem : t ∈ Ioi (t / 2) := half_lt_self ht
  have h := hasDerivAt_tsum_of_isPreconnected (summable_u (half_pos ht)) isOpen_Ioi isPreconnected_Ioi
    (fun k y _ => hd k y) (fun k y hy => by rw [norm_neg]; exact term_le A (half_pos ht) (le_of_lt hy) k)
    hmem (summable_ser A ht) hmem
  rw [tsum_neg] at h
  exact h

end series

/-! ## The four series: all dimensions, with the centre sign, the odd and the even dimensions -/

/-- The coefficient `1`. -/
def one : ℕ → ℝ := fun _ => 1
/-- The centre sign `(−1)^k` on the spin `k/2`. -/
def sgn : ℕ → ℝ := fun k => (-1) ^ k
/-- The dimension `k + 1` of the spin `k/2`. -/
def mN : ℕ → ℝ := fun k => (k : ℝ) + 1
/-- The odd dimensions `2k + 1`: the integer spins. -/
def mO : ℕ → ℝ := fun k => 2 * (k : ℝ) + 1
/-- The even dimensions `2k + 2`: the half-integer spins. -/
def mE : ℕ → ℝ := fun k => 2 * (k : ℝ) + 2

theorem adm_one_N : Adm one mN :=
  ⟨fun k => by simp [one], fun k => le_rfl, fun k => by simp only [mN]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]⟩

theorem adm_sgn_N : Adm sgn mN :=
  ⟨fun k => by simp [sgn], fun k => le_rfl, fun k => by simp only [mN]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]⟩

theorem adm_one_O : Adm one mO :=
  ⟨fun k => by simp [one], fun k => by simp only [mO]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)],
    fun k => by simp only [mO]; linarith⟩

theorem adm_one_E : Adm one mE :=
  ⟨fun k => by simp [one], fun k => by simp only [mE]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)], fun k => le_rfl⟩

theorem ser_heat {t : ℝ} (ht : 0 < t) : ser one mN t = heatTrace t := by
  unfold ser one mN
  simp only [one_mul]
  exact (hasSum_heatTrace ht).tsum_eq

theorem ser_tw {t : ℝ} (ht : 0 < t) : ser sgn mN t = heatTraceTwisted t := by
  unfold ser sgn mN
  exact (hasSum_heatTraceTwisted ht).tsum_eq

/-- The half-integer spins at area `t` are the torus at area `4t`. -/
theorem ser_ev {t : ℝ} (ht : 0 < t) : ser one mE t = heatTrace (4 * t) := by
  rw [← ser_heat (by positivity : (0 : ℝ) < 4 * t)]
  unfold ser one mE mN
  refine tsum_congr fun k => ?_
  rw [show -(2 * (k : ℝ) + 2) ^ 2 * t = -((k : ℝ) + 1) ^ 2 * (4 * t) by ring]

theorem ser_od_add_ev {t : ℝ} (ht : 0 < t) : ser one mO t + ser one mE t = heatTrace t := by
  rw [← ser_heat ht]
  have hO := summable_ser adm_one_O ht
  have hE := summable_ser adm_one_E ht
  have e1 : (fun k : ℕ => one k * rexp (-(mO k) ^ 2 * t)) = fun k => one (2 * k) * rexp (-(mN (2 * k)) ^ 2 * t) := by
    funext k; simp only [one, mO, mN]; push_cast; ring_nf
  have e2 : (fun k : ℕ => one k * rexp (-(mE k) ^ 2 * t)) =
      fun k => one (2 * k + 1) * rexp (-(mN (2 * k + 1)) ^ 2 * t) := by
    funext k; simp only [one, mE, mN]; push_cast; ring_nf
  unfold ser
  rw [e1, e2]
  rw [e1] at hO
  rw [e2] at hE
  exact tsum_even_add_odd (f := fun k => one k * rexp (-(mN k) ^ 2 * t)) hO hE

theorem ser_od {t : ℝ} (ht : 0 < t) : ser one mO t = heatTrace t - heatTrace (4 * t) := by
  rw [← ser_od_add_ev ht, ser_ev ht]; ring

theorem ser_ev_pos {t : ℝ} (ht : 0 < t) : 0 < ser one mE t := by
  rw [ser_ev ht]; exact heatTrace_pos (by positivity)

theorem ser_od_pos {t : ℝ} (ht : 0 < t) : 0 < ser one mO t :=
  (summable_ser adm_one_O ht).tsum_pos (fun k => by simp only [one, one_mul]; exact (exp_pos _).le) 0
    (by simp only [one, one_mul]; exact exp_pos _)

/-! ## Large area: the odd mean of `n²` is at most `4`, the even mean at least `4` -/

/-- The integer spins over the half-integer spins. -/
def qr (t : ℝ) : ℝ := ser one mO t / ser one mE t

theorem ev2_ge {t : ℝ} (ht : 0 < t) : 4 * ser one mE t ≤ ser2 one mE t := by
  unfold ser ser2
  rw [← tsum_mul_left]
  refine ((summable_ser adm_one_E ht).mul_left 4).tsum_le_tsum (fun k => ?_) (summable_ser2 adm_one_E ht)
  simp only [one, mE, one_mul]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have : (4 : ℝ) ≤ (2 * (k : ℝ) + 2) ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right this (exp_pos _).le

theorem exp_three_fifths : (89 / 50 : ℝ) ≤ rexp (3 / 5) := by
  have h := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 5 by norm_num)
  norm_num at h
  linarith

theorem exp_six_fifths : (25 / 8 : ℝ) ≤ rexp (6 / 5) := by
  have h := exp_three_fifths
  have e : rexp (6 / 5) = rexp (3 / 5) * rexp (3 / 5) := by rw [← exp_add]; norm_num
  rw [e]; nlinarith

theorem exp_twelve_fifths : (28 / 3 : ℝ) ≤ rexp (12 / 5) := by
  have h := exp_six_fifths
  have e : rexp (12 / 5) = rexp (6 / 5) * rexp (6 / 5) := by rw [← exp_add]; norm_num
  rw [e]; nlinarith

/-- **The geometric bound on the odd excess**, with ratio `9/20`. -/
theorem gk_le (k : ℕ) :
    ((2 * (k : ℝ) + 3) ^ 2 - 4) * rexp (-(3 / 5 * (((k : ℝ) + 1) * ((k : ℝ) + 2)))) ≤ 8 / 5 * (9 / 20) ^ k := by
  induction k with
  | zero =>
    have h := exp_six_fifths
    have e : -(3 / 5 * ((((0 : ℕ) : ℝ) + 1) * (((0 : ℕ) : ℝ) + 2))) = -(6 / 5) := by norm_num
    rw [e, exp_neg, show ((2 * ((0 : ℕ) : ℝ) + 3) ^ 2 - 4) = 5 by norm_num, pow_zero, mul_one,
      mul_inv_le_iff₀ (exp_pos _)]
    linarith
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [Nat.cast_succ]
    have hE : rexp (-(3 / 5 * (((k : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 2)))) =
        rexp (-(3 / 5 * (((k : ℝ) + 1) * ((k : ℝ) + 2)))) * rexp (-(6 / 5 * ((k : ℝ) + 2))) := by
      rw [← exp_add]; congr 1; ring
    have hE2 : rexp (-(6 / 5 * ((k : ℝ) + 2))) ≤ rexp (-(12 / 5)) := exp_le_exp.2 (by nlinarith)
    have h12 : rexp (-(12 / 5)) ≤ 3 / 28 := by
      rw [exp_neg]
      apply inv_le_of_inv_le₀ (by norm_num)
      have := exp_twelve_fifths
      norm_num
      linarith
    have hP : (2 * ((k : ℝ) + 1) + 3) ^ 2 - 4 ≤ 21 / 5 * ((2 * (k : ℝ) + 3) ^ 2 - 4) := by nlinarith
    have hP1 : 0 ≤ (2 * ((k : ℝ) + 1) + 3) ^ 2 - 4 := by nlinarith
    have hA := exp_pos (-(3 / 5 * (((k : ℝ) + 1) * ((k : ℝ) + 2))))
    rw [hE]
    calc ((2 * ((k : ℝ) + 1) + 3) ^ 2 - 4) *
          (rexp (-(3 / 5 * (((k : ℝ) + 1) * ((k : ℝ) + 2)))) * rexp (-(6 / 5 * ((k : ℝ) + 2))))
        ≤ (21 / 5 * ((2 * (k : ℝ) + 3) ^ 2 - 4)) * (rexp (-(3 / 5 * (((k : ℝ) + 1) * ((k : ℝ) + 2)))) * (3 / 28)) := by
          refine mul_le_mul hP ?_ (by positivity) (by nlinarith)
          exact mul_le_mul_of_nonneg_left (hE2.trans h12) hA.le
      _ = 9 / 20 * (((2 * (k : ℝ) + 3) ^ 2 - 4) * rexp (-(3 / 5 * (((k : ℝ) + 1) * ((k : ℝ) + 2))))) := by ring
      _ ≤ 9 / 20 * (8 / 5 * (9 / 20) ^ k) := by gcongr
      _ = 8 / 5 * (9 / 20) ^ (k + 1) := by ring

/-- The excess of `n²` over `4` on the odd dimensions. -/
def oddEx (t : ℝ) (k : ℕ) : ℝ := ((2 * (k : ℝ) + 1) ^ 2 - 4) * rexp (-(2 * (k : ℝ) + 1) ^ 2 * t)

theorem summable_oddEx {t : ℝ} (ht : 0 < t) : Summable (oddEx t) := by
  have h := (summable_ser2 adm_one_O ht).sub ((summable_ser adm_one_O ht).mul_left 4)
  refine h.congr fun k => ?_
  simp only [one, mO, oddEx]; ring

theorem od2_sub_eq {t : ℝ} (ht : 0 < t) : ser2 one mO t - 4 * ser one mO t = ∑' k, oddEx t k := by
  have hS1 := summable_ser2 adm_one_O ht
  have hS0 := (summable_ser adm_one_O ht).mul_left 4
  unfold ser ser2
  rw [← tsum_mul_left, ← hS1.tsum_sub hS0]
  refine tsum_congr fun k => ?_
  simp only [one, mO, oddEx]; ring

/-- **At area `t ≥ 3/20` the mean of `n²` over the odd dimensions is at most `4`.** -/
theorem od2_le {t : ℝ} (ht : 3 / 20 ≤ t) : ser2 one mO t ≤ 4 * ser one mO t := by
  have ht0 : 0 < t := by linarith
  have hb : ∀ k : ℕ, oddEx t (k + 1) ≤ rexp (-t) * (8 / 5 * (9 / 20) ^ k) := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [oddEx]
    push_cast
    have e : -(2 * ((k : ℝ) + 1) + 1) ^ 2 * t = -t + -(4 * t * (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by ring
    have hexp : rexp (-(2 * ((k : ℝ) + 1) + 1) ^ 2 * t) ≤
        rexp (-t) * rexp (-(3 / 5 * (((k : ℝ) + 1) * ((k : ℝ) + 2)))) := by
      rw [e, exp_add]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (exp_pos _).le
      have : 0 ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
      nlinarith
    have hP : 0 ≤ (2 * ((k : ℝ) + 1) + 1) ^ 2 - 4 := by nlinarith
    calc ((2 * ((k : ℝ) + 1) + 1) ^ 2 - 4) * rexp (-(2 * ((k : ℝ) + 1) + 1) ^ 2 * t)
        ≤ ((2 * ((k : ℝ) + 1) + 1) ^ 2 - 4) * (rexp (-t) * rexp (-(3 / 5 * (((k : ℝ) + 1) * ((k : ℝ) + 2))))) :=
          mul_le_mul_of_nonneg_left hexp hP
      _ = rexp (-t) * (((2 * (k : ℝ) + 3) ^ 2 - 4) * rexp (-(3 / 5 * (((k : ℝ) + 1) * ((k : ℝ) + 2))))) := by ring
      _ ≤ rexp (-t) * (8 / 5 * (9 / 20) ^ k) := mul_le_mul_of_nonneg_left (gk_le k) (exp_pos _).le
  have hgeo : Summable fun k : ℕ => rexp (-t) * (8 / 5 * (9 / 20 : ℝ) ^ k) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (8 / 5)).mul_left _
  have hle := ((summable_nat_add_iff 1).2 (summable_oddEx ht0)).tsum_le_tsum hb hgeo
  rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
  norm_num at hle
  have h0 : oddEx t 0 = -3 * rexp (-t) := by simp only [oddEx]; norm_num
  have hsplit := (summable_oddEx ht0).tsum_eq_zero_add
  have he := exp_pos (-t)
  have := od2_sub_eq ht0
  linarith

theorem hasDerivAt_qr {t : ℝ} (ht : 0 < t) :
    HasDerivAt qr ((-ser2 one mO t * ser one mE t - ser one mO t * -ser2 one mE t) / ser one mE t ^ 2) t :=
  (hasDerivAt_ser adm_one_O ht).div (hasDerivAt_ser adm_one_E ht) (ser_ev_pos ht).ne'

/-- **At large area the integer-spin share rises.** -/
theorem qr_mono_large : MonotoneOn qr (Ici (3 / 20)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun t ht => (hasDerivAt_qr (by have := mem_Ici.1 ht; linarith)).continuousAt.continuousWithinAt)
    (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Ici] at ht
    exact (hasDerivAt_qr (by have := mem_Ioi.1 ht; linarith)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at ht
    have ht' : 3 / 20 < t := ht
    have ht0 : 0 < t := by linarith
    rw [(hasDerivAt_qr ht0).deriv]
    have h1 := od2_le ht'.le
    have h2 := ev2_ge ht0
    have hO := ser_od_pos ht0
    have hE := ser_ev_pos ht0
    refine div_nonneg ?_ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h2 hO.le, mul_le_mul_of_nonneg_right h1 hE.le]

/-! ## Small area: the theta transformation -/

theorem sq_succ_le_four_pow (k : ℕ) : ((k : ℝ) + 1) ^ 2 ≤ 4 ^ k := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [Nat.cast_succ]
    calc ((n : ℝ) + 1 + 1) ^ 2 ≤ 4 * ((n : ℝ) + 1) ^ 2 := by nlinarith
      _ ≤ 4 * 4 ^ n := by linarith
      _ = 4 ^ (n + 1) := by ring

/-- **`Σ n² e^{−n² s} ≤ 2 e^{−s}` for `s ≥ 1`.** -/
theorem h2_le {s : ℝ} (hs : 1 ≤ s) : ser2 one mN s ≤ 2 * rexp (-s) := by
  have hs0 : 0 < s := by linarith
  have h3 : rexp (-3) ≤ 1 / 8 := by
    rw [exp_neg]
    apply inv_le_of_inv_le₀ (by norm_num)
    have := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num)
    norm_num at this ⊢
    linarith
  have hr0 : 0 ≤ 4 * rexp (-3) := by positivity
  have hr1 : 4 * rexp (-3) ≤ 1 / 2 := by linarith
  have hb : ∀ k : ℕ, one k * ((mN k) ^ 2 * rexp (-(mN k) ^ 2 * s)) ≤ rexp (-s) * (4 * rexp (-3)) ^ k := by
    intro k
    simp only [one, mN, one_mul]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hkk : (3 : ℝ) * k ≤ k * (k + 2) := by
      have : (k : ℝ) ≤ k * k := by exact_mod_cast Nat.le_mul_self k
      nlinarith
    have hexp : rexp (-((k : ℝ) + 1) ^ 2 * s) ≤ rexp (-s) * rexp (-3) ^ k := by
      rw [← exp_nat_mul, ← exp_add]
      apply exp_le_exp.2
      nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ k * (k + 2))]
    calc ((k : ℝ) + 1) ^ 2 * rexp (-((k : ℝ) + 1) ^ 2 * s) ≤ 4 ^ k * (rexp (-s) * rexp (-3) ^ k) :=
          mul_le_mul (sq_succ_le_four_pow k) hexp (exp_pos _).le (by positivity)
      _ = rexp (-s) * (4 * rexp (-3)) ^ k := by rw [mul_pow]; ring
  have hgeo : Summable fun k : ℕ => rexp (-s) * (4 * rexp (-3)) ^ k :=
    (summable_geometric_of_lt_one hr0 (by linarith)).mul_left _
  have hle := (summable_ser2 adm_one_N hs0).tsum_le_tsum hb hgeo
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 (by linarith)] at hle
  have hinv : (1 - 4 * rexp (-3))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  unfold ser2
  calc _ ≤ rexp (-s) * (1 - 4 * rexp (-3))⁻¹ := hle
    _ ≤ rexp (-s) * 2 := mul_le_mul_of_nonneg_left hinv (exp_pos _).le
    _ = 2 * rexp (-s) := by ring

theorem tw2_abs_le {s : ℝ} (hs : 0 < s) : |ser2 sgn mN s| ≤ ser2 one mN s := by
  unfold ser2
  rw [← Real.norm_eq_abs]
  have e : ∀ k, ‖sgn k * ((mN k) ^ 2 * rexp (-(mN k) ^ 2 * s))‖ = one k * ((mN k) ^ 2 * rexp (-(mN k) ^ 2 * s)) :=
    fun k => by
      have hX : 0 ≤ (mN k) ^ 2 * rexp (-(mN k) ^ 2 * s) := by positivity
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hX]
      simp [sgn, one]
  have hn : Summable fun k => ‖sgn k * ((mN k) ^ 2 * rexp (-(mN k) ^ 2 * s))‖ :=
    (summable_ser2 adm_one_N hs).congr fun k => (e k).symm
  exact (norm_tsum_le_tsum_norm hn).trans (le_of_eq (tsum_congr e))

theorem tw_abs_le {s : ℝ} (hs : 0 < s) : |ser sgn mN s| ≤ ser one mN s := by
  unfold ser
  rw [← Real.norm_eq_abs]
  have e : ∀ k, ‖sgn k * rexp (-(mN k) ^ 2 * s)‖ = one k * rexp (-(mN k) ^ 2 * s) := fun k => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    simp [sgn, one]
  have hn : Summable fun k => ‖sgn k * rexp (-(mN k) ^ 2 * s)‖ :=
    (summable_ser adm_one_N hs).congr fun k => (e k).symm
  exact (norm_tsum_le_tsum_norm hn).trans (le_of_eq (tsum_congr e))

theorem h_le_h2 {s : ℝ} (hs : 0 < s) : ser one mN s ≤ ser2 one mN s := by
  unfold ser ser2
  refine (summable_ser adm_one_N hs).tsum_le_tsum (fun k => ?_) (summable_ser2 adm_one_N hs)
  simp only [one, mN, one_mul]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact le_mul_of_one_le_left (exp_pos _).le (by nlinarith)

/-- The integer-spin share in the dual variable `s = π²/(4t)`. -/
def fR (s : ℝ) : ℝ := (1 - 2 * ser sgn mN s) / (1 + 2 * ser one mN s - √(π / s))

theorem hasDerivAt_sqrt_pi_div {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y => √(π / y)) (π * (-(s ^ 2)⁻¹) / (2 * √(π / s))) s := by
  have h := ((hasDerivAt_inv hs.ne').const_mul π).sqrt (mul_pos pi_pos (inv_pos.2 hs)).ne'
  simp only [← div_eq_mul_inv] at h
  exact h

/-- **In the dual variable the share falls**, on `s ≥ 15`. -/
theorem fR_anti : AntitoneOn fR (Ici 15) := by
  have key : ∀ s : ℝ, 15 ≤ s → ∃ d, HasDerivAt fR d s ∧ d ≤ 0 := by
    intro s hs
    have hs0 : 0 < s := by linarith
    have hHpos : 0 < ser one mN s := by rw [ser_heat hs0]; exact heatTrace_pos hs0
    have hR0 : 0 < √(π / s) := Real.sqrt_pos.2 (div_pos pi_pos hs0)
    have hR1 : √(π / s) ≤ 1 := Real.sqrt_le_one.2 ((div_le_one hs0).2 (by linarith [pi_le_four]))
    have hD : 0 < 1 + 2 * ser one mN s - √(π / s) := by linarith
    have hN := ((hasDerivAt_ser adm_sgn_N hs0).const_mul 2).const_sub 1
    have hD' := (((hasDerivAt_ser adm_one_N hs0).const_mul 2).const_add 1).sub (hasDerivAt_sqrt_pi_div hs0)
    have hf := hN.div hD' hD.ne'
    refine ⟨_, hf, ?_⟩
    simp only [Pi.sub_apply]
    clear hf hN hD'
    have hHh := h_le_h2 hs0
    have hw2h : ser2 sgn mN s ≤ ser2 one mN s := (le_abs_self _).trans (tw2_abs_le hs0)
    have hwH := abs_le.1 (tw_abs_le hs0)
    have hh2 : ser2 one mN s ≤ 2 * rexp (-s) := h2_le (by linarith)
    have hexp5 : s ^ 5 / 120 ≤ rexp s := by
      have := Real.pow_div_factorial_le_exp s hs0.le 5
      norm_num [Nat.factorial] at this
      linarith
    have hes : rexp (-s) * s ^ 5 ≤ 120 := by
      rw [exp_neg, inv_mul_le_iff₀ (exp_pos s)]; linarith
    have hW : 3 / (2 * s ^ 2) ≤ π * (s ^ 2)⁻¹ / (2 * √(π / s)) := by
      have eW : π * (s ^ 2)⁻¹ / (2 * √(π / s)) = π / (2 * √(π / s) * s ^ 2) := by
        field_simp
      rw [eW, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pi_gt_three]
    have hW0 : 0 ≤ π * (s ^ 2)⁻¹ / (2 * √(π / s)) := by positivity
    have eneg : π * -(s ^ 2)⁻¹ / (2 * √(π / s)) = -(π * (s ^ 2)⁻¹ / (2 * √(π / s))) := by ring
    rw [eneg]
    generalize π * (s ^ 2)⁻¹ / (2 * √(π / s)) = W at *
    generalize √(π / s) = R at *
    generalize ser2 one mN s = h at *
    generalize ser2 sgn mN s = w2 at *
    generalize ser one mN s = H at *
    generalize ser sgn mN s = w at *
    have h0 : 0 ≤ h := by linarith
    have hh5 : h * s ^ 5 ≤ 240 := by nlinarith [pow_pos hs0 5]
    have hs3 : (3375 : ℝ) ≤ s ^ 3 := by nlinarith
    have hs2 : (225 : ℝ) ≤ s ^ 2 := by nlinarith
    have hX0 : 0 ≤ h * s ^ 2 := by positivity
    have hX : h * s ^ 2 ≤ 240 / 3375 := by
      have e5 : h * s ^ 2 * s ^ 3 = h * s ^ 5 := by ring
      rw [le_div_iff₀ (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left hs3 hX0]
    have hsmall : h ≤ 1 / 1000 := by nlinarith [mul_le_mul_of_nonneg_left hs2 h0]
    have hprod : h * (h * s ^ 2) ≤ 1 / 1000 * (240 / 3375) := mul_le_mul hsmall hX hX0 (by norm_num)
    have hfin : 4 * h * (1 + 2 * h) ≤ (1 - 2 * h) * (3 / (2 * s ^ 2)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith
    have f1 : w2 * (1 + 2 * H - R) ≤ h * (1 + 2 * H - R) := mul_le_mul_of_nonneg_right hw2h hD.le
    have f2 : h * (1 + 2 * H - R) ≤ h * (1 + 2 * h) := mul_le_mul_of_nonneg_left (by linarith) h0
    have f3 : h * (1 - 2 * w) ≤ h * (1 + 2 * h) := mul_le_mul_of_nonneg_left (by linarith) h0
    have f4 : (1 - 2 * h) * W ≤ (1 - 2 * w) * W := mul_le_mul_of_nonneg_right (by linarith) hW0
    have f5 : (1 - 2 * h) * (3 / (2 * s ^ 2)) ≤ (1 - 2 * h) * W := mul_le_mul_of_nonneg_left hW (by linarith)
    refine div_nonpos_iff.2 (Or.inr ⟨?_, sq_nonneg _⟩)
    nlinarith
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun s hs => (key s (mem_Ici.1 hs)).choose_spec.1.continuousAt.continuousWithinAt) (fun s hs => ?_) (fun s hs => ?_)
  · rw [interior_Ici] at hs
    exact (key s (le_of_lt hs)).choose_spec.1.differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hs
    obtain ⟨d, hd, hd0⟩ := key s (le_of_lt hs)
    rw [hd.deriv]
    exact hd0

/-- **The theta transformation of the integer-spin share**: `qr t = fR (π²/(4t))`. -/
theorem qr_eq_fR {t : ℝ} (ht : 0 < t) : qr t = fR (π ^ 2 / (4 * t)) := by
  set s := π ^ 2 / (4 * t) with hs_def
  have hs : 0 < s := by positivity
  have hpi := pi_pos
  have d1 := area_duality ht
  have d2 := area_duality (show (0 : ℝ) < 4 * t by positivity)
  have e1 : π / t = 4 * (s / π) := by rw [hs_def]; field_simp
  have e2 : π ^ 2 / t = 4 * s := by rw [hs_def]; field_simp
  have e3 : π / (4 * t) = s / π := by rw [hs_def]; field_simp
  rw [e1, e2] at d1
  rw [e3, ← hs_def] at d2
  have hsq : √(4 * (s / π)) = 2 * √(s / π) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsq] at d1
  have hr : 0 < √(s / π) := Real.sqrt_pos.2 (div_pos hs hpi)
  have hR : √(π / s) = (√(s / π))⁻¹ := by rw [← Real.sqrt_inv, inv_div]
  have hTw : heatTraceTwisted s = heatTrace s - 2 * heatTrace (4 * s) := by
    have := heat_flux_eq hs; linarith
  have h4t := heatTrace_pos (show (0 : ℝ) < 4 * t by positivity)
  unfold qr fR
  rw [ser_od ht, ser_ev ht, ser_tw hs, ser_heat hs, hR, hTw]
  generalize √(s / π) = r at *
  have hden : 1 + 2 * heatTrace s - r⁻¹ = 2 * heatTrace (4 * t) / r := by
    field_simp
    linarith
  rw [hden, div_div_eq_mul_div, div_eq_div_iff h4t.ne' (by positivity)]
  linear_combination heatTrace (4 * t) * d1 - heatTrace (4 * t) * d2

/-- **At small area the integer-spin share rises**, on `(0, π²/60]`. -/
theorem qr_mono_small : MonotoneOn qr (Ioc 0 (π ^ 2 / 60)) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx.1
  have hy0 : 0 < y := hy.1
  rw [qr_eq_fR hx0, qr_eq_fR hy0]
  have h60 : 60 * y ≤ π ^ 2 := by have := hy.2; linarith
  have hsy : 15 ≤ π ^ 2 / (4 * y) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hsxy : π ^ 2 / (4 * y) ≤ π ^ 2 / (4 * x) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  exact fR_anti (mem_Ici.2 hsy) (mem_Ici.2 (hsy.trans hsxy)) hsxy

/-! ## All areas -/

/-- **The integer-spin share rises with the area, at every area.** -/
theorem qr_mono : MonotoneOn qr (Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have h9 : (3 / 20 : ℝ) ≤ π ^ 2 / 60 := by nlinarith [pi_gt_three]
  by_cases hy' : y ≤ π ^ 2 / 60
  · exact qr_mono_small ⟨hx0, hxy.trans hy'⟩ ⟨hy0, hy'⟩ hxy
  · push Not at hy'
    by_cases hx' : 3 / 20 ≤ x
    · exact qr_mono_large hx' (hx'.trans hxy) hxy
    · push Not at hx'
      calc qr x ≤ qr (3 / 20) := qr_mono_small ⟨hx0, by linarith⟩ ⟨by norm_num, h9⟩ hx'.le
        _ ≤ qr y := qr_mono_large (mem_Ici.2 le_rfl) (mem_Ici.2 (by linarith)) (by linarith)

/-- **The flux fraction of the two-dimensional SU(2) torus falls as the area grows**: `heatTrace (4t) / heatTrace t` is
antitone on `(0, ∞)`. -/
theorem fluxFrac_anti : AntitoneOn (fun t => heatTrace (4 * t) / heatTrace t) (Ioi 0) := by
  have e : ∀ t : ℝ, 0 < t → heatTrace (4 * t) / heatTrace t = 1 / (qr t + 1) := by
    intro t ht
    have hE := ser_ev_pos ht
    have hO := ser_od_pos ht
    unfold qr
    rw [← ser_od_add_ev ht, ← ser_ev ht]
    field_simp
  intro x hx y hy hxy
  simp only
  rw [e x hx, e y hy]
  have hqx : 0 ≤ qr x := div_nonneg (ser_od_pos hx).le (ser_ev_pos hx).le
  exact one_div_le_one_div_of_le (by linarith) (by linarith [qr_mono hx hy hxy])

/-- **The twisted ratio of the two-dimensional SU(2) torus rises with the area**: `ymTorusTwisted t / ymTorus t` is monotone on
`(0, ∞)`. At fixed area it falls as `β` grows: the twist raises the mean action. -/
theorem twistRatio_mono : MonotoneOn (fun t => ymTorusTwisted t / ymTorus t) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' := torus_deficit_eq (show (0 : ℝ) < x from hx)
  have hy' := torus_deficit_eq (show (0 : ℝ) < y from hy)
  have h := fluxFrac_anti hx hy hxy
  simp only at h ⊢
  linarith

/-- The vortex deficit `(1 − Z_tw/Z)/2` of the two-dimensional torus falls as the area grows. -/
theorem deficit_anti : AntitoneOn (fun t => (1 - ymTorusTwisted t / ymTorus t) / 2) (Ioi 0) := by
  intro x hx y hy hxy
  have h := twistRatio_mono hx hy hxy
  simp only at h ⊢
  linarith

end RH.TwistAction2D

end

#print axioms RH.TwistAction2D.hasDerivAt_ser
#print axioms RH.TwistAction2D.ser_od_add_ev
#print axioms RH.TwistAction2D.gk_le
#print axioms RH.TwistAction2D.od2_le
#print axioms RH.TwistAction2D.qr_mono_large
#print axioms RH.TwistAction2D.h2_le
#print axioms RH.TwistAction2D.fR_anti
#print axioms RH.TwistAction2D.qr_eq_fR
#print axioms RH.TwistAction2D.qr_mono_small
#print axioms RH.TwistAction2D.qr_mono
#print axioms RH.TwistAction2D.fluxFrac_anti
#print axioms RH.TwistAction2D.twistRatio_mono
#print axioms RH.TwistAction2D.deficit_anti
