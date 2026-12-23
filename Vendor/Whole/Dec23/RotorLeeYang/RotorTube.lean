import Vendor.Whole.Dec23.RotorLeeYang.StrongDecay

/-!
# The Lee–Yang theorem for rotors in fields of the tube

* `gform u s = s₀ + i ∑ u_k s_{k+1}` for real `u` with `|u| ≤ 1`: the linear functions with non-negative real part on the tube.
* `limit_ne_zero`: along a holomorphic family of exponents `∑ ζ_l gform(U_l)(s_{w l})` with `Re ζ_l ≥ 0` and one factor
  `1 + a gform(u)(s_x)`, `Re a ≥ 0`, the integral against the Boltzmann weight of the pairs has no zero on a connected open set of
  parameters unless it vanishes there identically.
* `tube_ne_zero`: the partition function in the fields `α_v` along the first component and `β_v` along another does not vanish when
  `|β_v| < ⅔ Re α_v`.
* `mean_re_nonneg`: there the mean of `gform u` at any site has non-negative real part.

Why it is here: a holomorphic function with non-negative real part is bounded by its value at one point, so these means are bounded at
complex fields, uniformly in the volume.
-/

set_option autoImplicit false

namespace RH.RotorLeeYang

open Filter Topology MeasureTheory

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-! ## The linear functions -/

/-- `s₀ + i u · s_⊥`. -/
noncomputable def gform (u : Fin (m + 1) → ℝ) (s : Rotor m) : ℂ := comp 0 s + Complex.I * ∑ k, (u k : ℂ) * comp k.succ s

/-- `Y₀ + ζ (Y₁ + i u · Y_⊥)`. -/
noncomputable def genW (u : Fin (m + 1) → ℝ) (ζ : ℂ) (A : Idx m → ℂ) : ℂ := A none + ζ * (A (some 0) + Complex.I * ∑ k, (u k : ℂ) * A (some k.succ))

theorem cone_gen_ne_zero {q : Fin (m + 1) → ℂ} (hq : Ball q) {u : Fin (m + 1) → ℝ} (hu : ∑ k, u k ^ 2 ≤ 1) {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    genW u ζ (conePt q) ≠ 0 := by
  obtain ⟨h0, -, h1, h2⟩ := ball_sphere hq
  set s1 := (1 - qq q) / (1 + qq q) with hs1
  set s : Fin (m + 1) → ℂ := fun k => 2 * q k / (1 + qq q) with hs
  set S := s1 + Complex.I * ∑ k, (u k : ℂ) * s k with hS
  have hSre : 0 < S.re := by
    have e : S.re = s1.re - ∑ k, u k * (s k).im := by
      rw [hS, Complex.add_re, Complex.I_mul_re, Complex.im_sum]
      simp only [Complex.im_ofReal_mul]; ring
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u fun k => (s k).im
    have h3 : (∑ k, u k * (s k).im) ^ 2 < s1.re ^ 2 := by
      have h4 : 0 ≤ ∑ k, (s k).im ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      change ∑ k, (s k).im ^ 2 < s1.re ^ 2 at h2
      nlinarith
    rw [e]; linarith [(abs_lt_of_sq_lt_sq' h3 h1.le).2]
  intro h
  have h5 : 1 + ζ * S = 0 := by
    have e : genW u ζ (conePt q) = (1 + qq q) * (1 + ζ * S) := by
      have e1 : (1 + qq q) * s1 = 1 - qq q := by rw [hs1]; field_simp
      have e2 : (1 + qq q) * ∑ k, (u k : ℂ) * s k = ∑ k, (u k : ℂ) * (2 * q k) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [hs]; field_simp
      simp only [genW, conePt_none, conePt_zero, conePt_succ, hS]
      linear_combination -ζ * e1 - ζ * Complex.I * e2
    exact (mul_eq_zero.1 (e.symm.trans h)).resolve_left h0
  have hz : ζ ≠ 0 := by rintro rfl; simp at h5
  have h6 : S = -ζ⁻¹ := by field_simp; linear_combination h5
  rw [h6, Complex.neg_re, Complex.inv_re] at hSre
  have : 0 ≤ ζ.re / Complex.normSq ζ := div_nonneg hζ (Complex.normSq_nonneg _)
  linarith

theorem isH_genW (u : Fin (m + 1) → ℝ) (ζ : ℂ) : IsH 1 (genW u ζ) :=
  (isH_coord none).add (((isH_coord (some 0)).add ((IsH.sum _ fun k _ => (isH_coord (some k.succ)).const_mul _).const_mul _)).const_mul _)

/-! ## The dilated spins, expanded in the step -/

/-- The spin dilated by `1 - τ²`. -/
noncomputable def Dl (τ : ℝ) (t : Rotor m) : Idx m → ℂ := dil ((1 - τ ^ 2 : ℝ) : ℂ) (one1 t)

theorem Dl_none (τ : ℝ) (t : Rotor m) : Dl τ t none = ((1 - τ * ((2 * τ - τ ^ 3) * ((1 - comp 0 t) / 2)) : ℝ) : ℂ) := by
  simp only [Dl, dil, Option.elim, one1, Pi.add_apply, t0_none, emb_none, t0_some, emb_some, spin, comp]; push_cast; ring

theorem Dl_zero (τ : ℝ) (t : Rotor m) : Dl τ t (some 0) = ((comp 0 t + τ * ((2 * τ - τ ^ 3) * ((1 - comp 0 t) / 2)) : ℝ) : ℂ) := by
  simp only [Dl, dil, Option.elim, Fin.cons_zero, one1, Pi.add_apply, t0_none, emb_none, t0_some, emb_some, spin, comp]; push_cast; ring

theorem Dl_succ (τ : ℝ) (t : Rotor m) (k : Fin (m + 1)) : Dl τ t (some k.succ) = (((1 - τ ^ 2) * comp k.succ t : ℝ) : ℂ) := by
  simp only [Dl, dil, Option.elim, Fin.cons_succ, one1, Pi.add_apply, t0_some, emb_some, spin, comp]; push_cast; ring

/-- The first-order part of the pair factor. -/
noncomputable def Gp (τ c : ℝ) (s t : Rotor m) : ℝ :=
  (2 * τ - τ ^ 3) * (-((1 - comp 0 s) / 2) - (1 - comp 0 t) / 2 + τ * (2 * τ - τ ^ 3) * ((1 - comp 0 s) / 2) * ((1 - comp 0 t) / 2))
    + c * ((comp 0 s + τ * ((2 * τ - τ ^ 3) * ((1 - comp 0 s) / 2))) * (comp 0 t + τ * ((2 * τ - τ ^ 3) * ((1 - comp 0 t) / 2)))
      + (1 - τ ^ 2) ^ 2 * ∑ k : Fin (m + 1), comp k.succ s * comp k.succ t)

theorem pairW_Dl (τ c : ℝ) (s t : Rotor m) : pairW (c * τ) (Dl τ s) (Dl τ t) = 1 + ((Gp τ c s t : ℝ) : ℂ) * τ := by
  have e : ∑ k : Fin (m + 1), Dl τ s (some k.succ) * Dl τ t (some k.succ) = (((1 - τ ^ 2) ^ 2 * ∑ k : Fin (m + 1), comp k.succ s * comp k.succ t : ℝ) : ℂ) := by
    simp only [Dl_succ]
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  rw [pairW, Fin.sum_univ_succ, e, Dl_none, Dl_none, Dl_zero, Dl_zero, Gp]
  push_cast; ring

theorem Gp_zero (c : ℝ) (s t : Rotor m) : Gp 0 c s t = c * dotR s t := by
  have : dotR s t = comp 0 s * comp 0 t + ∑ k : Fin (m + 1), comp k.succ s * comp k.succ t := by
    rw [dotR, Fin.sum_univ_succ]; rfl
  rw [Gp, this]; ring

/-- The first-order part of a field factor. -/
noncomputable def Gf (τ : ℝ) (ζ : ℂ) (u : Fin (m + 1) → ℝ) (t : Rotor m) : ℂ :=
  -(((2 * τ - τ ^ 3) * ((1 - comp 0 t) / 2) : ℝ) : ℂ) + ζ * (Dl τ t (some 0) + Complex.I * ∑ k, (u k : ℂ) * Dl τ t (some k.succ))

theorem genW_Dl (τ : ℝ) (ζ : ℂ) (u : Fin (m + 1) → ℝ) (t : Rotor m) : genW u (ζ * τ) (Dl τ t) = 1 + Gf τ ζ u t * τ := by
  rw [genW, Gf, Dl_none]; push_cast; ring

theorem Gf_zero (ζ : ℂ) (u : Fin (m + 1) → ℝ) (t : Rotor m) : Gf 0 ζ u t = ζ * gform u t := by
  simp only [Gf, Dl_zero, Dl_succ, gform]; simp

theorem continuous_Dl {X : Type*} [TopologicalSpace X] {τ : X → ℝ} {t : X → Rotor m} (hτ : Continuous τ) (ht : Continuous t) (o : Idx m) :
    Continuous fun p => Dl (τ p) (t p) o := by
  have h : ∀ i, Continuous fun p => comp i (t p) := fun i => (continuous_comp i).comp ht
  rcases o with _ | j
  · simp only [Dl_none]; have := h 0; fun_prop
  · refine Fin.cases ?_ (fun k => ?_) j
    · simp only [Dl_zero]; have := h 0; fun_prop
    · simp only [Dl_succ]; have := h k.succ; fun_prop

theorem continuous_genW {X : Type*} [TopologicalSpace X] {τ : X → ℝ} {t : X → Rotor m} {b : X → ℂ} (u : Fin (m + 1) → ℝ)
    (hτ : Continuous τ) (ht : Continuous t) (hb : Continuous b) : Continuous fun p => genW u (b p) (Dl (τ p) (t p)) := by
  have h0 := continuous_Dl hτ ht none
  have h1 := continuous_Dl hτ ht (some 0)
  have h2 := fun k : Fin (m + 1) => continuous_Dl hτ ht (some k.succ)
  unfold genW; fun_prop

theorem continuous_pairDl {X : Type*} [TopologicalSpace X] {τ : X → ℝ} {s t : X → Rotor m} (c : ℝ) (hτ : Continuous τ) (hs : Continuous s)
    (ht : Continuous t) : Continuous fun p => pairW c (Dl (τ p) (s p)) (Dl (τ p) (t p)) := by
  have h1 := continuous_Dl hτ hs
  have h2 := continuous_Dl hτ ht
  unfold pairW
  exact ((h1 none).mul (h2 none)).add (continuous_const.mul (continuous_finset_sum _ fun j _ => (h1 (some j)).mul (h2 (some j))))

theorem cube_bound {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : 0 ≤ 2 * τ - τ ^ 3 ∧ 2 * τ - τ ^ 3 ≤ 2 := by
  have h2 : τ ^ 3 ≤ τ := by nlinarith [sq_nonneg τ, mul_nonneg h0 h0]
  constructor <;> nlinarith [pow_nonneg h0 3]

theorem half_bound (t : Rotor m) : 0 ≤ (1 - comp 0 t) / 2 ∧ (1 - comp 0 t) / 2 ≤ 1 := by
  have := abs_le.1 (abs_comp_le 0 t); constructor <;> linarith [this.1, this.2]

theorem norm_Dl_le {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (t : Rotor m) (j : Fin (m + 2)) : ‖Dl τ t (some j)‖ ≤ 3 := by
  obtain ⟨c0, c1⟩ := cube_bound h0 h1
  obtain ⟨b0, b1⟩ := half_bound t
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [Dl_zero, Complex.norm_real, Real.norm_eq_abs]
    have h2 : 0 ≤ τ * ((2 * τ - τ ^ 3) * ((1 - comp 0 t) / 2)) := by positivity
    have h3 : τ * ((2 * τ - τ ^ 3) * ((1 - comp 0 t) / 2)) ≤ 1 * (2 * 1) :=
      mul_le_mul h1 (mul_le_mul c1 b1 b0 (by norm_num)) (by positivity) (by norm_num)
    have := abs_le.1 (abs_comp_le 0 t)
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  · rw [Dl_succ, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have h2 : |1 - τ ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    calc _ ≤ 1 * 1 := mul_le_mul h2 (abs_comp_le _ _) (abs_nonneg _) zero_le_one
      _ ≤ 3 := by norm_num

theorem norm_Gf_le {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (ζ : ℂ) {u : Fin (m + 1) → ℝ} (hu : ∀ k, |u k| ≤ 1) (t : Rotor m) :
    ‖Gf τ ζ u t‖ ≤ 2 + ‖ζ‖ * (3 * (m + 2)) := by
  obtain ⟨c0, c1⟩ := cube_bound h0 h1
  obtain ⟨b0, b1⟩ := half_bound t
  have h2 : ‖-(((2 * τ - τ ^ 3) * ((1 - comp 0 t) / 2) : ℝ) : ℂ)‖ ≤ 2 := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ 2 * 1 := mul_le_mul c1 b1 b0 (by norm_num)
      _ = 2 := by norm_num
  have h3 : ‖Dl τ t (some 0) + Complex.I * ∑ k, (u k : ℂ) * Dl τ t (some k.succ)‖ ≤ 3 * (m + 2) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    have h4 : ‖∑ k : Fin (m + 1), (u k : ℂ) * Dl τ t (some k.succ)‖ ≤ ∑ _k : Fin (m + 1), (3 : ℝ) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ 1 * 3 := mul_le_mul (hu k) (norm_Dl_le h0 h1 t _) (norm_nonneg _) zero_le_one
        _ = 3 := by norm_num
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    have h5 := norm_Dl_le h0 h1 t 0
    push_cast at h4; linarith
  unfold Gf
  refine (norm_add_le _ _).trans (add_le_add h2 ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)

theorem abs_Gp_le {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (c : ℝ) (s t : Rotor m) : |Gp τ c s t| ≤ 8 + |c| * (9 * (m + 2)) := by
  obtain ⟨c0, c1⟩ := cube_bound h0 h1
  obtain ⟨b0, b1⟩ := half_bound s
  obtain ⟨d0, d1⟩ := half_bound t
  unfold Gp
  set κ := 2 * τ - τ ^ 3
  set A := (1 - comp 0 s) / 2
  set B := (1 - comp 0 t) / 2
  have h2 : |κ * (-A - B + τ * κ * A * B)| ≤ 8 := by
    rw [abs_mul, abs_of_nonneg c0]
    have h3 : 0 ≤ τ * κ * A * B := by positivity
    have h4 : τ * κ * A * B ≤ 1 * 2 * 1 * 1 := by gcongr
    have h5 : |-A - B + τ * κ * A * B| ≤ 4 := by rw [abs_le]; constructor <;> linarith
    calc _ ≤ 2 * 4 := mul_le_mul c1 h5 (abs_nonneg _) (by norm_num)
      _ = 8 := by norm_num
  have hz : ∀ (r : Rotor m), |comp 0 r + τ * (κ * ((1 - comp 0 r) / 2))| ≤ 3 := fun r => by
    have := norm_Dl_le h0 h1 r 0
    rwa [Dl_zero, Complex.norm_real, Real.norm_eq_abs] at this
  have h6 : |(1 - τ ^ 2) ^ 2 * ∑ k : Fin (m + 1), comp k.succ s * comp k.succ t| ≤ (m : ℝ) + 1 := by
    have h7 : |∑ k : Fin (m + 1), comp k.succ s * comp k.succ t| ≤ ∑ _k : Fin (m + 1), (1 : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      calc _ ≤ 1 * 1 := mul_le_mul (abs_comp_le _ _) (abs_comp_le _ _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h7
    have h8 : |(1 - τ ^ 2) ^ 2| ≤ 1 := by
      have : |1 - τ ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) this
    rw [abs_mul]
    calc _ ≤ 1 * ((m + 1 : ℕ) : ℝ) := mul_le_mul h8 h7 (abs_nonneg _) zero_le_one
      _ = _ := by push_cast; ring
  refine (abs_add_le _ _).trans (add_le_add h2 ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
  have h9 : |(comp 0 s + τ * (κ * A)) * (comp 0 t + τ * (κ * B))| ≤ 9 := by
    rw [abs_mul]
    calc _ ≤ 3 * 3 := mul_le_mul (hz s) (hz t) (abs_nonneg _) (by norm_num)
      _ = 9 := by norm_num
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

attribute [irreducible] Dl Gp Gf

/-! ## Zero-free limits -/

/-- Vitali's and Hurwitz's theorems together. -/
theorem zeroFree_limit {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (hF : ∀ k, Differentiable ℂ (F k))
    (hf : Differentiable ℂ f) (hbd : ∀ x, ∃ C : ℝ, ∀ k, ∀ z ∈ Metric.ball x 1, ‖F k z‖ ≤ C) {a b : ℝ} (hab : a < b)
    (hseg : ∀ t ∈ Set.Icc a b, (t : ℂ) ∈ U) (hpt : ∀ z, Tendsto (fun k => F k z) atTop (𝓝 (f z))) (hne : ∀ k, ∀ z ∈ U, F k z ≠ 0)
    {z₁ : ℂ} (hz₁ : z₁ ∈ U) (h₁ : f z₁ ≠ 0) : ∀ z ∈ U, f z ≠ 0 := by
  have hconv := RH.VitaliLeeYang.tendstoLocallyUniformlyOn_of_segment hU hUc (fun k => (hF k).differentiableOn) hf.differentiableOn
    (fun x _ => by obtain ⟨C, hC⟩ := hbd x; exact ⟨1, one_pos, C, Eventually.of_forall hC⟩) hab hseg fun t _ => hpt t
  exact RH.Hurwitz.hurwitz_ne_zero hU hUc (fun k => (hF k).differentiableOn) hne hconv hz₁ h₁

section Family

variable {Λ : Type} [Fintype Λ] (J : V → V → ℝ) (w : Λ → V) (U : Λ → Fin (m + 1) → ℝ) (u : Fin (m + 1) → ℝ) (x₀ : V)

/-- The polynomial at step `n`. -/
noncomputable def famW (n : ℕ) (ζ : Λ → ℂ) (a : ℂ) (Y : V → Idx m → ℂ) : ℂ :=
  (∏ x, ∏ y, if x = y then 1 else pairW (J x y / 2 * (1 / n : ℝ)) (Y x) (Y y)) ^ n * (∏ l, genW (U l) (ζ l * ((1 / n : ℝ) : ℂ)) (Y (w l))) ^ n
    * genW u a (Y x₀)

/-- The integrand in the limit. -/
noncomputable def famB (ζ : Λ → ℂ) (a : ℂ) (s : V → Rotor m) : ℂ :=
  Complex.exp (pairE J s + ∑ l, ζ l * gform (U l) (s (w l))) * (1 + a * gform u (s x₀))

variable {J w U u x₀}

theorem famW_ne_zero (hJ : ∀ x y, 0 ≤ J x y) {n : ℕ} (hn : 0 < n) (hJn : ∀ x y, J x y ≤ n) (hU : ∀ l, ∑ k, U l k ^ 2 ≤ 1) (hu : ∑ k, u k ^ 2 ≤ 1)
    {ζ : Λ → ℂ} (hζ : ∀ l, 0 ≤ (ζ l).re) {a : ℂ} (ha : 0 ≤ a.re) :
    ∫ s : V → Rotor m, famW J w U u x₀ n ζ a (fun x => Dl (1 / n) (s x)) ∂spins V m ≠ 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hτ0 : (0 : ℝ) < 1 / n := by positivity
  have hτ1 : (1 / n : ℝ) ≤ 1 := (div_le_one hn').2 hn1
  have hΦ : SepH (m := m) (famW J w U u x₀ n ζ a) := by
    refine SepH.mul (SepH.mul ((SepH.pairs fun x y => J x y / 2 * (1 / n : ℝ)).pow n) (SepH.pow (SepH.prod _ fun l _ => ?_) n)) ?_
    · exact SepH.lin (isH_genW _ _) (w l)
    · exact SepH.lin (isH_genW _ _) x₀
  have hc : Continuous (famW (m := m) J w U u x₀ n ζ a) := by
    have h1 : ∀ (u : Fin (m + 1) → ℝ) (ζ : ℂ) (x : V), Continuous fun Y : V → Idx m → ℂ => genW u ζ (Y x) := by
      intro u ζ x; unfold genW; fun_prop
    refine Continuous.mul (Continuous.mul (Continuous.pow (continuous_finset_prod _ fun x _ => continuous_finset_prod _ fun y _ => ?_) _)
      (Continuous.pow (continuous_finset_prod _ fun l _ => h1 _ _ _) _)) (h1 _ _ _)
    by_cases hxy : x = y
    · simp only [if_pos hxy]; exact continuous_const
    · simp only [if_neg hxy]; unfold pairW; fun_prop
  have hDl : ∀ s : V → Rotor m, (fun x => Dl (1 / n) (s x)) = fun x => dil ((1 - (1 / n : ℝ) ^ 2 : ℝ) : ℂ) (one1 (s x)) := fun s => by
    funext x; rw [Dl]
  simp only [hDl]
  refine spins_integral_ne_zero hc hΦ (fun q hq => ?_) (r := 1 - (1 / n : ℝ) ^ 2) (by nlinarith) (by nlinarith [pow_pos hτ0 2])
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun x _ => Finset.prod_ne_zero_iff.2 fun y _ => ?_))
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => ?_))) (cone_gen_ne_zero (hq x₀) hu ha)
  · by_cases hxy : x = y
    · rw [if_pos hxy]; exact one_ne_zero
    · rw [if_neg hxy]
      have h0 := hJ x y
      refine cone_pair_ne_zero (hq x) (hq y) (by positivity) ?_
      rw [mul_one_div, div_le_one hn']; linarith [hJn x y]
  · refine cone_gen_ne_zero (hq (w l)) (hU l) ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonneg (hζ l) hτ0.le

/-- The step integrand as a product of powers. -/
theorem famW_Dl (n : ℕ) (ζ : Λ → ℂ) (a : ℂ) (s : V → Rotor m) : famW J w U u x₀ n ζ a (fun x => Dl (1 / n) (s x))
    = (∏ x, ∏ y, if x = y then 1 else (1 + ((Gp (1 / n) (J x y / 2) (s x) (s y) : ℝ) : ℂ) / n) ^ n)
      * (∏ l, (1 + Gf (1 / n) (ζ l) (U l) (s (w l)) / n) ^ n) * genW u a (Dl (1 / n) (s x₀)) := by
  have hc : ((1 / n : ℝ) : ℂ) = 1 / n := by push_cast; rfl
  simp only [famW, ← Finset.prod_pow]
  congr 2
  · refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun y _ => ?_
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [if_neg hxy]; rw [pairW_Dl, hc, mul_one_div]
  · refine Finset.prod_congr rfl fun l _ => ?_
    rw [genW_Dl, hc, mul_one_div]

theorem norm_genW_Dl_le {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (a : ℂ) {u : Fin (m + 1) → ℝ} (hu : ∀ k, |u k| ≤ 1) (t : Rotor m) :
    ‖genW u a (Dl τ t)‖ ≤ 4 + ‖a‖ * (3 * (m + 2)) := by
  have e : genW u a (Dl τ t) = (Dl τ t none + ((2 * τ - τ ^ 3) * ((1 - comp 0 t) / 2) : ℝ)) + Gf τ a u t := by rw [genW, Gf]; ring
  obtain ⟨c0, c1⟩ := cube_bound h0 h1
  obtain ⟨b0, b1⟩ := half_bound t
  have h2 : ‖Dl τ t none + ((2 * τ - τ ^ 3) * ((1 - comp 0 t) / 2) : ℝ)‖ ≤ 1 + 1 := by
    rw [Dl_none, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
    set z := (2 * τ - τ ^ 3) * ((1 - comp 0 t) / 2) with hz
    have hz0 : 0 ≤ z := by positivity
    have hz1 : (1 - τ) * z ≤ 1 := by
      have h3 : (1 - τ) * (2 * τ - τ ^ 3) ≤ 1 := by nlinarith [sq_nonneg (2 * τ - 1), sq_nonneg τ, pow_nonneg h0 3, pow_nonneg h0 4]
      have h4 : 0 ≤ (1 - τ) * (2 * τ - τ ^ 3) := mul_nonneg (by linarith) c0
      calc (1 - τ) * z = ((1 - τ) * (2 * τ - τ ^ 3)) * ((1 - comp 0 t) / 2) := by rw [hz]; ring
        _ ≤ 1 * 1 := mul_le_mul h3 b1 b0 zero_le_one
        _ = 1 := one_mul 1
    have hz2 : 0 ≤ (1 - τ) * z := mul_nonneg (by linarith) hz0
    rw [abs_le]; constructor <;> nlinarith
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have := norm_Gf_le h0 h1 a hu t
  linarith

/-- The bound of the step integrand. -/
noncomputable def famBound (J : V → V → ℝ) (m : ℕ) (L : ℕ) (R : ℝ) : ℝ :=
  Real.exp (∑ x, ∑ y, (8 + |J x y / 2| * (9 * (m + 2)))) * Real.exp (L * (2 + R * (3 * (m + 2)))) * (4 + R * (3 * (m + 2)))

theorem norm_famW_le {n : ℕ} (hn : 0 < n) (hU : ∀ l k, |U l k| ≤ 1) (hu : ∀ k, |u k| ≤ 1) {R : ℝ} {ζ : Λ → ℂ} (hζ : ∀ l, ‖ζ l‖ ≤ R) {a : ℂ}
    (ha : ‖a‖ ≤ R) (s : V → Rotor m) :
    ‖famW J w U u x₀ n ζ a (fun x => Dl (1 / n) (s x))‖ ≤ famBound J m (Fintype.card Λ) R := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hτ0 : (0 : ℝ) ≤ 1 / n := by positivity
  have hτ1 : (1 / n : ℝ) ≤ 1 := (div_le_one hn').2 (by exact_mod_cast hn)
  have hR : 0 ≤ R := (norm_nonneg a).trans ha
  rw [famW_Dl, norm_mul, norm_mul, famBound]
  refine mul_le_mul (mul_le_mul ?_ ?_ (norm_nonneg _) (Real.exp_nonneg _)) ?_ (norm_nonneg _) (by positivity)
  · rw [norm_prod, Real.exp_sum]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun x _ => ?_
    rw [norm_prod, Real.exp_sum]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun y _ => ?_
    by_cases hxy : x = y
    · simp only [if_pos hxy, norm_one]; exact Real.one_le_exp (by positivity)
    · simp only [if_neg hxy]
      refine (norm_one_add_div_pow_le _ _).trans (Real.exp_le_exp.2 ?_)
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_Gp_le hτ0 hτ1 _ _ _
  · have e : (Fintype.card Λ : ℝ) * (2 + R * (3 * (m + 2))) = ∑ _l : Λ, (2 + R * (3 * (m + 2) : ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [norm_prod, e, Real.exp_sum]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun l _ => ?_
    refine (norm_one_add_div_pow_le _ _).trans (Real.exp_le_exp.2 ((norm_Gf_le hτ0 hτ1 _ (hU l) _).trans ?_))
    have := mul_le_mul_of_nonneg_right (hζ l) (show (0 : ℝ) ≤ 3 * (m + 2) by positivity)
    linarith
  · refine (norm_genW_Dl_le hτ0 hτ1 a hu _).trans ?_
    have := mul_le_mul_of_nonneg_right ha (show (0 : ℝ) ≤ 3 * (m + 2) by positivity)
    linarith

theorem tendsto_one_div : Tendsto (fun n : ℕ => (1 / n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat

/-- `(1 + G(1/n)/n)^n → exp G(0)`. -/
theorem tendsto_step {G : ℝ → ℂ} (hG : Continuous G) : Tendsto (fun n : ℕ => (1 + G (1 / n) / n) ^ n) atTop (𝓝 (Complex.exp (G 0))) := by
  refine Complex.tendsto_one_add_pow_exp_of_tendsto (g := fun n : ℕ => G (1 / n) / n) ?_
  refine ((hG.tendsto 0).comp tendsto_one_div).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Function.comp]; field_simp

theorem genW_Dl_zero (a : ℂ) (u : Fin (m + 1) → ℝ) (t : Rotor m) : genW u a (Dl 0 t) = 1 + a * gform u t := by
  simp only [genW, Dl_none, Dl_zero, Dl_succ, gform]; simp

theorem famB_eq (ζ : Λ → ℂ) (a : ℂ) (s : V → Rotor m) :
    famB J w U u x₀ ζ a s = (∏ x, ∏ y, if x = y then 1 else Complex.exp ((Gp 0 (J x y / 2) (s x) (s y) : ℝ) : ℂ))
      * (∏ l, Complex.exp (Gf 0 (ζ l) (U l) (s (w l)))) * genW u a (Dl 0 (s x₀)) := by
  rw [famB, Complex.exp_add, Complex.exp_sum, pairE, Complex.ofReal_sum, Complex.exp_sum, genW_Dl_zero]
  congr 2
  · refine Finset.prod_congr rfl fun x _ => ?_
    rw [Complex.ofReal_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun y _ => ?_
    by_cases hxy : x = y
    · rw [if_pos hxy, if_pos hxy, Complex.ofReal_zero, Complex.exp_zero]
    · rw [if_neg hxy, if_neg hxy, Gp_zero]
  · exact Finset.prod_congr rfl fun l _ => by rw [Gf_zero]

theorem continuous_Gp_left (c : ℝ) (s t : Rotor m) : Continuous fun τ : ℝ => ((Gp τ c s t : ℝ) : ℂ) := by
  refine Complex.continuous_ofReal.comp ?_
  unfold Gp; fun_prop

theorem continuous_Gf_left (ζ : ℂ) (u : Fin (m + 1) → ℝ) (t : Rotor m) : Continuous fun τ : ℝ => Gf τ ζ u t := by
  have h1 := continuous_Dl (continuous_id (X := ℝ)) (continuous_const (y := t)) (some 0)
  have h2 := fun k : Fin (m + 1) => continuous_Dl (continuous_id (X := ℝ)) (continuous_const (y := t)) (some k.succ)
  simp only [id] at h1 h2
  unfold Gf; fun_prop

theorem tendsto_lastW (a : ℂ) (u : Fin (m + 1) → ℝ) (t : Rotor m) :
    Tendsto (fun n : ℕ => genW u a (Dl (1 / n) t)) atTop (𝓝 (genW u a (Dl 0 t))) := by
  have h : Continuous fun τ : ℝ => genW u a (Dl τ t) := continuous_genW u continuous_id continuous_const continuous_const
  exact (h.tendsto 0).comp tendsto_one_div

theorem tendsto_famW (ζ : Λ → ℂ) (a : ℂ) (s : V → Rotor m) :
    Tendsto (fun n : ℕ => famW J w U u x₀ n ζ a (fun x => Dl (1 / n) (s x))) atTop (𝓝 (famB J w U u x₀ ζ a s)) := by
  have h1 : Tendsto (fun n : ℕ => ∏ x, ∏ y, if x = y then (1 : ℂ) else (1 + ((Gp (1 / n) (J x y / 2) (s x) (s y) : ℝ) : ℂ) / n) ^ n) atTop
      (𝓝 (∏ x, ∏ y, if x = y then 1 else Complex.exp ((Gp 0 (J x y / 2) (s x) (s y) : ℝ) : ℂ))) := by
    refine tendsto_finset_prod _ fun x _ => tendsto_finset_prod _ fun y _ => ?_
    by_cases hxy : x = y
    · simp only [if_pos hxy]; exact tendsto_const_nhds
    · simp only [if_neg hxy]; exact tendsto_step (continuous_Gp_left (J x y / 2) (s x) (s y))
  have h2 : Tendsto (fun n : ℕ => ∏ l, (1 + Gf (1 / n) (ζ l) (U l) (s (w l)) / n) ^ n) atTop (𝓝 (∏ l, Complex.exp (Gf 0 (ζ l) (U l) (s (w l))))) :=
    tendsto_finset_prod _ fun l _ => tendsto_step (continuous_Gf_left (ζ l) (U l) (s (w l)))
  simp only [famW_Dl]
  rw [famB_eq]
  exact (h1.mul h2).mul (tendsto_lastW a u (s x₀))

theorem continuous_gform (u : Fin (m + 1) → ℝ) : Continuous (gform u : Rotor m → ℂ) := by
  have := fun i => continuous_comp (m := m) i
  unfold gform; fun_prop

theorem continuous_pairE (J : V → V → ℝ) : Continuous (pairE (m := m) J) := by
  refine continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun y _ => ?_
  by_cases hxy : x = y
  · simp only [if_pos hxy]; exact continuous_const
  · simp only [if_neg hxy]; exact continuous_const.mul (continuous_dotR x y)

/-- **No zero along a family of fields.** -/
theorem limit_ne_zero (hJ : ∀ x y, 0 ≤ J x y) (hU : ∀ l, ∑ k, U l k ^ 2 ≤ 1) (hu : ∑ k, u k ^ 2 ≤ 1) {P : Set ℂ} (hP : IsOpen P)
    (hPc : IsPreconnected P) {ζ : ℂ → Λ → ℂ} {a : ℂ → ℂ} (hζd : ∀ l, Differentiable ℂ fun p => ζ p l) (had : Differentiable ℂ a)
    (hζ : ∀ p ∈ P, ∀ l, 0 ≤ (ζ p l).re) (ha : ∀ p ∈ P, 0 ≤ (a p).re) {t₁ t₂ : ℝ} (ht : t₁ < t₂) (hseg : ∀ t ∈ Set.Icc t₁ t₂, (t : ℂ) ∈ P)
    {z₁ : ℂ} (hz₁ : z₁ ∈ P) (h₁ : ∫ s, famB J w U u x₀ (ζ z₁) (a z₁) s ∂spins V m ≠ 0) :
    ∀ z ∈ P, ∫ s, famB J w U u x₀ (ζ z) (a z) s ∂spins V m ≠ 0 := by
  have habs : ∀ {v : Fin (m + 1) → ℝ}, ∑ k, v k ^ 2 ≤ 1 → ∀ k, |v k| ≤ 1 := fun {v} hv k => by
    have := (Finset.single_le_sum (f := fun k => v k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans hv
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hζc : ∀ l, Continuous fun p => ζ p l := fun l => (hζd l).continuous
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ x, ∑ y, J x y)
  have hsJ : ∀ x y, J x y ≤ ∑ x, ∑ y, J x y := fun x y =>
    (Finset.single_le_sum (f := fun y => J x y) (fun y _ => hJ x y) (Finset.mem_univ y)).trans
      (Finset.single_le_sum (f := fun x => ∑ y, J x y) (fun x _ => Finset.sum_nonneg fun y _ => hJ x y) (Finset.mem_univ x))
  have hJn : ∀ k x y, J x y ≤ ((N + 1 + k : ℕ) : ℝ) := fun k x y => by
    have : (N : ℝ) ≤ ((N + 1 + k : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ N + 1 + k)
    linarith [hsJ x y]
  -- the step functions
  let F : ℕ → ℂ → ℂ := fun k p => ∫ s : V → Rotor m, famW J w U u x₀ (N + 1 + k) (ζ p) (a p) (fun x => Dl (1 / (N + 1 + k : ℕ)) (s x)) ∂spins V m
  have hstepc : ∀ n : ℕ, Continuous fun q : (V → Rotor m) × ℂ => famW J w U u x₀ n (ζ q.2) (a q.2) (fun x => Dl (1 / n) (q.1 x)) := by
    intro n
    have hs : ∀ x, Continuous fun q : (V → Rotor m) × ℂ => q.1 x := fun x => (continuous_apply x).comp continuous_fst
    have hz : ∀ l, Continuous fun q : (V → Rotor m) × ℂ => ζ q.2 l := fun l => (hζc l).comp continuous_snd
    have hac : Continuous fun q : (V → Rotor m) × ℂ => a q.2 := had.continuous.comp continuous_snd
    unfold famW
    refine Continuous.mul (Continuous.mul (Continuous.pow (continuous_finset_prod _ fun x _ => continuous_finset_prod _ fun y _ => ?_) _)
      (Continuous.pow (continuous_finset_prod _ fun l _ => continuous_genW _ continuous_const (hs _) ((hz l).mul continuous_const)) _))
      (continuous_genW _ continuous_const (hs _) hac)
    by_cases hxy : x = y
    · simp only [if_pos hxy]; exact continuous_const
    · simp only [if_neg hxy]; exact continuous_pairDl _ continuous_const (hs x) (hs y)
  have hFd : ∀ k, Differentiable ℂ (F k) := fun k => by
    refine differentiable_integral (hstepc (N + 1 + k)) fun s => ?_
    unfold famW genW; fun_prop
  have hBc : Continuous fun q : (V → Rotor m) × ℂ => famB J w U u x₀ (ζ q.2) (a q.2) q.1 := by
    have hz : ∀ l, Continuous fun q : (V → Rotor m) × ℂ => ζ q.2 l := fun l => (hζc l).comp continuous_snd
    have hac : Continuous fun q : (V → Rotor m) × ℂ => a q.2 := had.continuous.comp continuous_snd
    have hg : ∀ (v : Fin (m + 1) → ℝ) (x : V), Continuous fun q : (V → Rotor m) × ℂ => gform v (q.1 x) := fun v x =>
      (continuous_gform v).comp ((continuous_apply x).comp continuous_fst)
    have hp : Continuous fun q : (V → Rotor m) × ℂ => ((pairE J q.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_pairE J).comp continuous_fst)
    unfold famB
    exact (Complex.continuous_exp.comp (hp.add (continuous_finset_sum _ fun l _ => (hz l).mul (hg _ _)))).mul
      (continuous_const.add (hac.mul (hg _ _)))
  have hfd : Differentiable ℂ fun p => ∫ s, famB J w U u x₀ (ζ p) (a p) s ∂spins V m := by
    refine differentiable_integral hBc fun s => ?_
    unfold famB; fun_prop
  -- local bounds of the parameters
  have hR : ∀ x : ℂ, ∃ R : ℝ, ∀ p ∈ Metric.closedBall x 1, (∀ l, ‖ζ p l‖ ≤ R) ∧ ‖a p‖ ≤ R := by
    intro x
    have hcR : Continuous fun p => ∑ l, ‖ζ p l‖ + ‖a p‖ := (continuous_finset_sum _ fun l _ => (hζc l).norm).add had.continuous.norm
    obtain ⟨R, hR⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn hcR.continuousOn
    refine ⟨R, fun p hp => ?_⟩
    have h2 := (le_abs_self _).trans (hR p hp)
    have h3 : 0 ≤ ∑ l, ‖ζ p l‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine ⟨fun l => ?_, by linarith⟩
    have h4 := Finset.single_le_sum (f := fun l => ‖ζ p l‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
    linarith [norm_nonneg (a p)]
  refine zeroFree_limit hP hPc hFd hfd (fun x => ?_) ht hseg (fun z => ?_) (fun k z hz => ?_) hz₁ h₁
  · obtain ⟨R, hR⟩ := hR x
    refine ⟨famBound J m (Fintype.card Λ) R, fun k z hz => ?_⟩
    obtain ⟨h1, h2⟩ := hR z (Metric.ball_subset_closedBall hz)
    have h3 := norm_integral_le_of_norm_le_const (μ := spins V m) (Eventually.of_forall fun s : V → Rotor m =>
      norm_famW_le (J := J) (w := w) (U := U) (u := u) (x₀ := x₀) (n := N + 1 + k) (by omega) (fun l => habs (hU l)) (habs hu) h1 h2 s)
    rwa [probReal_univ, mul_one] at h3
  · obtain ⟨R, hR⟩ := hR z
    obtain ⟨h1, h2⟩ := hR z (Metric.mem_closedBall_self zero_le_one)
    refine tendsto_integral_of_dominated_convergence (fun _ => famBound J m (Fintype.card Λ) R) (fun k => ?_) (integrable_const _)
      (fun k => Eventually.of_forall fun s => norm_famW_le (n := N + 1 + k) (by omega) (fun l => habs (hU l)) (habs hu) h1 h2 s)
      (Eventually.of_forall fun s => ?_)
    · exact ((hstepc (N + 1 + k)).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · exact (tendsto_famW (ζ z) (a z) s).comp (tendsto_atTop_mono (fun k => Nat.le_add_left k (N + 1)) tendsto_id)
  · exact famW_ne_zero hJ (by omega) (hJn k) hU hu (hζ z hz) (ha z hz)

end Family

end RH.RotorLeeYang
