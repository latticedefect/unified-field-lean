import Vendor.Whole.Dec30.FreeString.Circ

/-!
# The bond of two tables, and the vector field across

Real inequalities at one configuration of the circle; no integrals.

* `bond_ge`: `s/(1+s)² ≤ d(z,z')² − (log y − log y')²` whenever `s · max(y,y')² ≤ (x − x')²`. The distance squared splits into the part along the heights and at least
  this much across.
* `chain`: on the circle `|u_i − u_j| ≤ ∑_k |u_k − u_{k+1}|`.
* `acr j x y = M (Kx)_j/(M² + Q)`, `M = max y`, `Q = ∑ (x_i − x_{i+1})²`: the vector field across the tables; `acrD` its derivative in `x_j`.
  `sum_acr_sq`: its square is below the part across of the bonds. `sum_acrD`: its divergence is `tr K` up to the bonds.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.FreeString.Bond

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.CircleTime

open scoped Topology InnerProductSpace NNReal ComplexConjugate Real

/-! ## 1. One bond -/

theorem sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  have h1 : MonotoneOn (fun x : ℝ => x * Real.cosh x - Real.sinh x) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun y hy => ?_
    rw [interior_Ici] at hy
    have hd : HasDerivAt (fun x : ℝ => x * Real.cosh x - Real.sinh x) (1 * Real.cosh y + y * Real.sinh y - Real.cosh y) y :=
      ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
    rw [hd.deriv]
    have := Real.sinh_nonneg_iff.2 (le_of_lt hy)
    have hy' : (0 : ℝ) < y := hy
    nlinarith [mul_nonneg hy'.le this]
  have h2 := h1 self_mem_Ici (mem_Ici.2 hx) hx
  simp only [zero_mul, Real.sinh_zero, sub_zero] at h2
  linarith

/-- `D (cosh D − cosh w) ≤ (D² − w²)/2 · sinh D` for `0 ≤ w ≤ D`. -/
theorem cosh_sub_le {w D : ℝ} (hw : 0 ≤ w) (h : w ≤ D) : D * (Real.cosh D - Real.cosh w) ≤ (D ^ 2 - w ^ 2) / 2 * Real.sinh D := by
  obtain ⟨a, b, rfl, rfl⟩ : ∃ a b : ℝ, D = a + b ∧ w = a - b := ⟨(D + w) / 2, (D - w) / 2, by ring, by ring⟩
  have hb : 0 ≤ b := by linarith
  have ha : 0 ≤ a := by linarith
  have e : Real.cosh (a + b) - Real.cosh (a - b) = 2 * (Real.sinh a * Real.sinh b) := by rw [Real.cosh_add, Real.cosh_sub]; ring
  rw [e, Real.sinh_add]
  have h1 := sinh_le_mul_cosh ha
  have h2 := sinh_le_mul_cosh hb
  have h3 := Real.sinh_nonneg_iff.2 ha
  have h4 := Real.sinh_nonneg_iff.2 hb
  nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg ha h3), mul_le_mul_of_nonneg_left h1 (mul_nonneg hb h4)]

theorem cosh_le_of_kappa {w s : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s) :
    Real.cosh (√(w ^ 2 + s / (1 + s) ^ 2)) ≤ Real.cosh w + s * Real.exp w / 2 := by
  set k := s / (1 + s) ^ 2 with hk
  have hk0 : 0 ≤ k := by positivity
  have hks : k * (1 + s) ^ 2 = s := by rw [hk]; field_simp
  have hk1 : k ≤ 1 / 4 := by rw [hk, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg (1 - s)]
  have hk2 : k ≤ s := by nlinarith [mul_nonneg hk0 hs, mul_nonneg hk0 (sq_nonneg s)]
  set D := √(w ^ 2 + k) with hD
  have hD2 : D ^ 2 = w ^ 2 + k := Real.sq_sqrt (by positivity)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hwD : w ≤ D := Real.le_sqrt_of_sq_le (by linarith)
  rcases hD0.eq_or_lt with h0 | hpos
  · have : w = 0 := by linarith
    rw [← h0, this, Real.cosh_zero, Real.exp_zero]; linarith
  have h1 := cosh_sub_le hw hwD
  rw [show (D ^ 2 - w ^ 2) = k by linarith] at h1
  have h2 := sinh_le_mul_cosh hD0
  have h3 : (1 + D) * Real.sinh D ≤ D * Real.exp D := by rw [← Real.cosh_add_sinh]; linarith
  -- the exponential of the difference
  have hd2 : (D - w) ^ 2 ≤ k := by nlinarith
  have hd1 : D - w ≤ 1 / 2 := by nlinarith [sq_nonneg (D - w - 1 / 2)]
  have h4 : Real.exp (D - w) ≤ 1 + (D - w) + (D - w) ^ 2 := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := D - w) (by rw [abs_of_nonneg (by linarith)]; linarith))).2
    linarith
  have h5 : Real.exp (D - w) ≤ (1 + D) * (1 + s) := by nlinarith [mul_nonneg hD0 hs]
  have h6 : Real.exp D = Real.exp w * Real.exp (D - w) := by rw [← Real.exp_add]; congr 1; ring
  have hew := Real.exp_pos w
  -- put together
  have h7 : D * ((1 + D) * (Real.cosh D - Real.cosh w)) ≤ D * (k / 2 * Real.exp D) := by nlinarith [mul_le_mul_of_nonneg_left h3 hk0, mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + D by linarith)]
  have h8 : (1 + D) * (Real.cosh D - Real.cosh w) ≤ k / 2 * Real.exp D := le_of_mul_le_mul_left h7 hpos
  have h9 : k / 2 * Real.exp D ≤ (1 + D) * (k * (1 + s) / 2 * Real.exp w) := by
    rw [h6]
    have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ k / 2 * Real.exp w by positivity)
    linarith
  have h10 := le_of_mul_le_mul_left (h8.trans h9) (show 0 < 1 + D by linarith)
  have h11 : k * (1 + s) ≤ s := by nlinarith [mul_nonneg hk0 hs, mul_nonneg hk0 (sq_nonneg s)]
  nlinarith [mul_le_mul_of_nonneg_right h11 hew.le]

theorem cosh_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Real.cosh (Real.log a - Real.log b) = (a ^ 2 + b ^ 2) / (2 * a * b) := by
  rw [Real.cosh_eq, neg_sub, Real.exp_sub, Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
  field_simp

/-- **The square of the distance is at least the part along the heights plus a part across.** -/
theorem bond_ge (z z' : ℍ) {s : ℝ} (hs : 0 ≤ s) (h1 : s * z.im ^ 2 ≤ (z.re - z'.re) ^ 2) (h2 : s * z'.im ^ 2 ≤ (z.re - z'.re) ^ 2) :
    s / (1 + s) ^ 2 ≤ dist z z' ^ 2 - (Real.log z.im - Real.log z'.im) ^ 2 := by
  have hy := z.im_pos
  have hy' := z'.im_pos
  set w := |Real.log z.im - Real.log z'.im| with hw
  have hw0 : 0 ≤ w := abs_nonneg _
  have e1 : Real.cosh (dist z z') = Real.cosh w + (z.re - z'.re) ^ 2 / (2 * z.im * z'.im) := by
    rw [cosh_dist', hw, Real.cosh_abs, cosh_log_div hy hy', ← add_div]
    congr 1
    ring
  have e2 : s * Real.exp w / 2 ≤ (z.re - z'.re) ^ 2 / (2 * z.im * z'.im) := by
    have key : ∀ a b : ℝ, 0 < a → 0 < b → s * a ^ 2 ≤ (z.re - z'.re) ^ 2 → s * Real.exp (Real.log a - Real.log b) / 2 ≤ (z.re - z'.re) ^ 2 / (2 * a * b) := fun a b ha hb h => by
      rw [Real.exp_sub, Real.exp_log ha, Real.exp_log hb, le_div_iff₀ (by positivity)]
      calc s * (a / b) / 2 * (2 * a * b) = s * a ^ 2 := by field_simp
        _ ≤ _ := h
    rcases abs_cases (Real.log z.im - Real.log z'.im) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [hw, h]; exact key _ _ hy hy' h1
    · rw [hw, h, neg_sub]
      have := key _ _ hy' hy h2
      rwa [show 2 * z.im * z'.im = 2 * z'.im * z.im by ring]
  have h3 := cosh_le_of_kappa hw0 hs
  have h4 : Real.cosh (√(w ^ 2 + s / (1 + s) ^ 2)) ≤ Real.cosh (dist z z') := by rw [e1]; linarith
  rw [Real.cosh_le_cosh, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg dist_nonneg, Real.sqrt_le_left dist_nonneg, hw, sq_abs] at h4
  linarith

theorem abs_log_sub_le (z z' : ℍ) : |Real.log z.im - Real.log z'.im| ≤ dist z z' := by
  have h := bond_ge z z' le_rfl (by nlinarith [sq_nonneg (z.re - z'.re)]) (by nlinarith [sq_nonneg (z.re - z'.re)])
  rw [zero_div] at h
  exact abs_le_of_sq_le_sq (by linarith) dist_nonneg

/-! ## 2. The circle -/

variable {N : ℕ}

theorem rot_succ {m : ℕ} (h : m + 1 < N) : finRotate N ⟨m, by omega⟩ = ⟨m + 1, h⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  exact finRotate_of_lt (by omega)

/-- **On the circle two values differ by at most the sum of the steps.** -/
theorem chain (u : Fin N → ℝ) (i j : Fin N) : |u i - u j| ≤ ∑ k, |u k - u (finRotate N k)| := by
  let f : ℕ → ℝ := fun m => if h : m < N then u ⟨m, h⟩ else 0
  let G : ℕ → ℝ := fun m => if h : m < N then |u ⟨m, h⟩ - u (finRotate N ⟨m, h⟩)| else 0
  have hG : ∑ k, |u k - u (finRotate N k)| = ∑ m ∈ Finset.range N, G m := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun k _ => by simp only [G, k.2, dif_pos]
  have hG0 : ∀ m, 0 ≤ G m := fun m => by
    simp only [G]; split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  have key : ∀ i j : Fin N, i ≤ j → |u i - u j| ≤ ∑ m ∈ Finset.range N, G m := fun i j hij => by
    have h1 := dist_le_Ico_sum_dist f (m := i) (n := j) hij
    have e1 : dist (f i) (f j) = |u i - u j| := by simp only [f, i.2, j.2, dif_pos]; rfl
    rw [e1] at h1
    refine h1.trans ((Finset.sum_le_sum fun m hm => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Ico (i : ℕ) j) (fun m hm => ?_) fun m _ _ => hG0 m))
    · have h2 : m + 1 < N := lt_of_le_of_lt (Finset.mem_Ico.1 hm).2 j.2
      have h3 : m < N := by omega
      simp only [f, G, h2, h3, dif_pos, rot_succ h2]
      exact le_of_eq rfl
    · exact Finset.mem_range.2 (lt_trans (Finset.mem_Ico.1 hm).2 j.2)
  rw [hG]
  rcases le_total i j with h | h
  · exact key i j h
  · rw [abs_sub_comm]; exact key j i h

/-! ## 3. The operator `K = act id` -/

theorem circ_zero_nonneg : 0 ≤ circ N id 0 := by
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk => ?_)
  rw [mul_zero, zero_div, Real.cos_zero, mul_one]
  exact nu_nonneg (Finset.mem_range.1 hk)

theorem trace_eq [NeZero N] : (N : ℝ) * circ N id 0 = ∑ k ∈ Finset.range N, nu N k := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [circ, mul_inv_cancel_left₀ hN]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_zero, zero_div, Real.cos_zero, mul_one]; rfl

theorem sum_act_id [NeZero N] (c : Fin N → ℝ) : ∑ i, act id c i = 0 := by rw [sum_act, id, zero_mul]

theorem sum_act_id_sq [NeZero N] (c : Fin N → ℝ) : ∑ i, act id c i ^ 2 = ∑ i, (c i - c (finRotate N i)) ^ 2 := by rw [sum_sq_act, ← quad_sq]; rfl

theorem abs_act_id_le [NeZero N] (c : Fin N → ℝ) (j : Fin N) : |act id c j| ≤ ∑ i, |c i - c (finRotate N i)| := by
  have h1 : act id c j ^ 2 ≤ ∑ i, |c i - c (finRotate N i)| ^ 2 := by
    simp only [sq_abs]
    rw [← sum_act_id_sq]
    exact Finset.single_le_sum (f := fun i => act id c i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact abs_le_of_sq_le_sq (h1.trans (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _)) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-! ## 4. The field across -/

/-- `∑ (x_i − x_{i+1})²`. -/
def qx (x : Fin N → ℝ) : ℝ := ∑ i, (x i - x (finRotate N i)) ^ 2

theorem qx_nonneg (x : Fin N → ℝ) : 0 ≤ qx x := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The derivative of `qx` in `x_j`. -/
def qxD (j : Fin N) (x : Fin N → ℝ) : ℝ :=
  ∑ i, 2 * (x i - x (finRotate N i)) * ((Pi.single j (1 : ℝ) : Fin N → ℝ) i - (Pi.single j (1 : ℝ) : Fin N → ℝ) (finRotate N i))

theorem hasDerivAt_coord (x : Fin N → ℝ) (j k : Fin N) (t : ℝ) :
    HasDerivAt (fun t => Function.update x j t k) ((Pi.single j (1 : ℝ) : Fin N → ℝ) k) t :=
  hasDerivAt_pi.1 (hasDerivAt_update x j t) k

theorem hasDerivAt_qx (x : Fin N → ℝ) (j : Fin N) (t : ℝ) :
    HasDerivAt (fun t => qx (Function.update x j t)) (qxD j (Function.update x j t)) t := by
  refine HasDerivAt.fun_sum fun i _ => ?_
  refine (((hasDerivAt_coord x j i t).sub (hasDerivAt_coord x j (finRotate N i) t)).pow 2).congr_deriv ?_
  simp

theorem hasDerivAt_act_coord (x : Fin N → ℝ) (j : Fin N) (t : ℝ) :
    HasDerivAt (fun t => act id (Function.update x j t) j) (circ N id 0) t := by
  refine (HasDerivAt.fun_sum fun k _ => (hasDerivAt_coord x j k t).const_mul (circ N id ((j : ℝ) - (k : ℝ)))).congr_deriv ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    rw [Pi.single_apply, if_neg hk, mul_zero]
  · exact fun h => absurd (Finset.mem_univ j) h

theorem abs_qxD_le [NeZero N] (j : Fin N) (x : Fin N → ℝ) : |act id x j * qxD j x| ≤ (N + 1) * qx x := by
  have h0 : ∀ i, |(Pi.single j (1 : ℝ) : Fin N → ℝ) i - (Pi.single j (1 : ℝ) : Fin N → ℝ) (finRotate N i)| ≤ 1 := fun i => by
    have h : ∀ k, (Pi.single j (1 : ℝ) : Fin N → ℝ) k = 0 ∨ (Pi.single j (1 : ℝ) : Fin N → ℝ) k = 1 := fun k => by
      by_cases hk : k = j
      · subst hk; right; simp
      · left; rw [Pi.single_apply, if_neg hk]
    rcases h i with a | a <;> rcases h (finRotate N i) with b | b <;> rw [a, b] <;> norm_num
  have h1 : act id x j ^ 2 ≤ qx x := by
    rw [qx, ← sum_act_id_sq]
    exact Finset.single_le_sum (f := fun i => act id x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  rw [qxD, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin N)), |act id x j * (2 * (x i - x (finRotate N i)) *
      ((Pi.single j (1 : ℝ) : Fin N → ℝ) i - (Pi.single j (1 : ℝ) : Fin N → ℝ) (finRotate N i)))| ≤ qx x + (x i - x (finRotate N i)) ^ 2 := fun i _ => by
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    have a := abs_nonneg (act id x j)
    have b := abs_nonneg (x i - x (finRotate N i))
    have c := h0 i
    have d := sq_abs (act id x j)
    have e := sq_abs (x i - x (finRotate N i))
    calc _ ≤ |act id x j| * (2 * |x i - x (finRotate N i)| * 1) := by gcongr
      _ ≤ |act id x j| ^ 2 + |x i - x (finRotate N i)| ^ 2 := by nlinarith [sq_nonneg (|act id x j| - |x i - x (finRotate N i)|)]
      _ ≤ _ := by rw [d, e]; linarith
  refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, qx]
  ring

variable [NeZero N]

/-- The largest value. -/
def topy (y : Fin N → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty y

theorem le_topy (y : Fin N → ℝ) (j : Fin N) : y j ≤ topy y := Finset.le_sup' y (Finset.mem_univ j)

theorem exists_topy (y : Fin N → ℝ) : ∃ j, topy y = y j := by
  obtain ⟨j, -, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty y
  exact ⟨j, h⟩

theorem continuous_topy : Continuous (topy : (Fin N → ℝ) → ℝ) := Continuous.finset_sup'_apply _ fun i _ => continuous_apply i

/-- **The field across**: `M (Kx)_j/(M² + ∑ (x_i − x_{i+1})²)`, `M` the largest height. -/
def acr (j : Fin N) (x y : Fin N → ℝ) : ℝ := topy y * act id x j / (topy y ^ 2 + qx x)

/-- The derivative of `acr j` in `x_j`. -/
def acrD (j : Fin N) (x y : Fin N → ℝ) : ℝ := topy y * (circ N id 0 * (topy y ^ 2 + qx x) - act id x j * qxD j x) / (topy y ^ 2 + qx x) ^ 2

theorem hasDerivAt_acr {y : Fin N → ℝ} (hy : 0 < topy y) (x : Fin N → ℝ) (j : Fin N) (t : ℝ) :
    HasDerivAt (fun t => acr j (Function.update x j t) y) (acrD j (Function.update x j t) y) t := by
  have h0 : topy y ^ 2 + qx (Function.update x j t) ≠ 0 := by have := qx_nonneg (Function.update x j t); positivity
  refine (((hasDerivAt_act_coord x j t).const_mul (topy y)).div ((hasDerivAt_qx x j t).const_add (topy y ^ 2)) h0).congr_deriv ?_
  rw [acrD]
  congr 1
  ring

theorem sum_acr_sq_eq {y : Fin N → ℝ} (hy : 0 < topy y) (x : Fin N → ℝ) :
    ∑ j, acr j x y ^ 2 = topy y ^ 2 * qx x / (topy y ^ 2 + qx x) ^ 2 := by
  have h0 : topy y ^ 2 + qx x ≠ 0 := by have := qx_nonneg x; positivity
  have h1 : ∀ j, acr j x y ^ 2 = topy y ^ 2 / (topy y ^ 2 + qx x) ^ 2 * act id x j ^ 2 := fun j => by rw [acr]; field_simp
  simp only [h1]
  rw [← Finset.mul_sum, sum_act_id_sq, ← qx]
  field_simp

theorem abs_acr_le {y : Fin N → ℝ} (hy : 0 < topy y) (x : Fin N → ℝ) (j : Fin N) : |acr j x y| ≤ 1 := by
  have h1 : acr j x y ^ 2 ≤ ∑ j, acr j x y ^ 2 := Finset.single_le_sum (f := fun j => acr j x y ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  rw [sum_acr_sq_eq hy] at h1
  have h2 : topy y ^ 2 * qx x / (topy y ^ 2 + qx x) ^ 2 ≤ 1 := by
    have := qx_nonneg x
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (topy y ^ 2), sq_nonneg (qx x), mul_nonneg (sq_nonneg (topy y)) this]
  exact abs_le_of_sq_le_sq (by linarith) zero_le_one

/-- The divergence at one point, from below, and its size. -/
theorem acrD_bounds {y : Fin N → ℝ} (hy : ∀ j, 0 < y j) (x : Fin N → ℝ) (j : Fin N) :
    |y j * acrD j x y| ≤ circ N id 0 + (N + 1) ∧
      circ N id 0 * (1 - (Real.log (topy y) - Real.log (y j))) - (circ N id 0 + (N + 1)) * (qx x / topy y ^ 2) ≤ y j * acrD j x y := by
  set M := topy y with hM
  have hyj := hy j
  have hjM : y j ≤ M := le_topy y j
  have hM0 : 0 < M := lt_of_lt_of_le hyj hjM
  have hQ := qx_nonneg x
  have hk := circ_zero_nonneg (N := N)
  set κ := circ N id 0
  set Q := qx x
  have hA := abs_qxD_le j x
  set A := act id x j * qxD j x
  have hP : 0 < M ^ 2 + Q := by positivity
  have hN : (0 : ℝ) < N + 1 := by positivity
  have e : y j * acrD j x y = y j * M * κ / (M ^ 2 + Q) - y j * M * A / (M ^ 2 + Q) ^ 2 := by
    rw [acrD, ← hM]
    show y j * (M * (κ * (M ^ 2 + Q) - A) / (M ^ 2 + Q) ^ 2) = _
    field_simp
  -- the second term
  have h2 : |y j * M * A / (M ^ 2 + Q) ^ 2| ≤ (N + 1) * (Q / (M ^ 2 + Q)) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (M ^ 2 + Q) ^ 2), abs_mul, abs_of_pos (by positivity : 0 < y j * M), mul_div_assoc', div_le_div_iff₀ (by positivity) hP]
    have h3 : y j * M ≤ M ^ 2 + Q := by nlinarith
    calc y j * M * |A| * (M ^ 2 + Q) ≤ (M ^ 2 + Q) * ((N + 1) * Q) * (M ^ 2 + Q) := by gcongr
      _ = _ := by ring
  have h4 : Q / (M ^ 2 + Q) ≤ 1 := (div_le_one hP).2 (by nlinarith [sq_nonneg M])
  have h5 : Q / (M ^ 2 + Q) ≤ Q / M ^ 2 := div_le_div_of_nonneg_left hQ (by positivity) (by linarith)
  constructor
  · rw [e]
    refine (abs_sub _ _).trans (add_le_add ?_ (h2.trans ?_))
    · rw [abs_of_nonneg (by positivity), div_le_iff₀ hP]
      nlinarith [mul_nonneg hk hQ, mul_nonneg hk (mul_nonneg hM0.le (sub_nonneg.2 hjM))]
    · nlinarith
  · have h6 : 1 - (Real.log M - Real.log (y j)) ≤ y j / M := by
      have := Real.log_le_sub_one_of_pos (show 0 < y j / M by positivity)
      rw [Real.log_div hyj.ne' hM0.ne'] at this
      linarith
    have h7 : y j * M * κ / (M ^ 2 + Q) = κ * (y j / M) * (1 - Q / (M ^ 2 + Q)) := by field_simp; ring
    have h8 : y j / M ≤ 1 := (div_le_one hM0).2 hjM
    have h9 : 0 ≤ Q / (M ^ 2 + Q) := by positivity
    have h10 : 0 ≤ y j / M := by positivity
    rw [e, h7]
    have h11 := (abs_le.1 h2).2
    have h12 : κ * (y j / M) * (Q / (M ^ 2 + Q)) ≤ κ * (Q / M ^ 2) := by
      calc κ * (y j / M) * (Q / (M ^ 2 + Q)) ≤ κ * 1 * (Q / M ^ 2) := by gcongr
        _ = _ := by ring
    have h13 := mul_le_mul_of_nonneg_left h6 hk
    have h14 := mul_le_mul_of_nonneg_left h5 hN.le
    nlinarith

/-- The real parts and the heights of a configuration. -/
def reV (z : Fin N → ℍ) : Fin N → ℝ := fun k => (z k).re

/-- The heights. -/
def imV (z : Fin N → ℍ) : Fin N → ℝ := fun k => (z k).im

/-- The logarithms of the heights. -/
def lgV (z : Fin N → ℍ) : Fin N → ℝ := fun k => Real.log (z k).im

theorem step_le_gap (z : Fin N → ℍ) (i : Fin N) : |lgV z i - lgV z (finRotate N i)| ≤ gap i z := abs_log_sub_le _ _

theorem topy_pos (z : Fin N → ℍ) : 0 < topy (imV z) := lt_of_lt_of_le (z 0).im_pos (le_topy (imV z) 0)

/-- One term of `qx/M²`. -/
theorem bond_term (z : Fin N → ℍ) (i : Fin N) : (reV z i - reV z (finRotate N i)) ^ 2 / topy (imV z) ^ 2 / (1 + (reV z i - reV z (finRotate N i)) ^ 2 / topy (imV z) ^ 2) ^ 2 ≤
    gap i z ^ 2 - (lgV z i - lgV z (finRotate N i)) ^ 2 := by
  have hM := topy_pos z
  refine bond_ge (z i) (z (finRotate N i)) (by positivity) ?_ ?_ <;>
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (z _).im_pos.le (le_topy (imV z) _) 2) (sq_nonneg _)

/-- **The square of the field across is below the part across of the bonds.** -/
theorem sum_acr_sq (z : Fin N → ℍ) : ∑ j, acr j (reV z) (imV z) ^ 2 ≤ ∑ i, (gap i z ^ 2 - (lgV z i - lgV z (finRotate N i)) ^ 2) := by
  have hM := topy_pos z
  set M := topy (imV z)
  have hQ := qx_nonneg (reV z)
  rw [sum_acr_sq_eq hM]
  have h1 : M ^ 2 * qx (reV z) / (M ^ 2 + qx (reV z)) ^ 2 = ∑ i, (reV z i - reV z (finRotate N i)) ^ 2 / M ^ 2 / (1 + qx (reV z) / M ^ 2) ^ 2 := by
    rw [← Finset.sum_div, ← Finset.sum_div, ← qx]
    field_simp
  rw [h1]
  refine Finset.sum_le_sum fun i _ => le_trans ?_ (bond_term z i)
  have h2 : (reV z i - reV z (finRotate N i)) ^ 2 ≤ qx (reV z) :=
    Finset.single_le_sum (f := fun i => (reV z i - reV z (finRotate N i)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  gcongr

/-- **The divergence of the field across is the trace of `K` up to the bonds.** -/
theorem sum_acrD {z : Fin N → ℍ} (hz : ∀ i, z i ∈ tile) : (N : ℝ) * circ N id 0 - N * circ N id 0 * ∑ i, gap i z - 4 * N * (circ N id 0 + (N + 1)) * coupling z ≤
    ∑ j, (z j).im * acrD j (reV z) (imV z) := by
  have hM := topy_pos z
  have hk := circ_zero_nonneg (N := N)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  -- the heights
  have h1 : ∀ j, Real.log (topy (imV z)) - Real.log (imV z j) ≤ ∑ i, gap i z := fun j => by
    obtain ⟨k, hk⟩ := exists_topy (imV z)
    rw [hk]
    exact (le_abs_self _).trans ((chain (lgV z) k j).trans (Finset.sum_le_sum fun i _ => step_le_gap z i))
  -- across
  have hh : ∀ {z : ℍ}, z ∈ tile → 17 / 20 < z.im ∧ 0 < z.re ∧ z.re < 1 / 2 := fun {z} hz => ⟨tile_height hz, hz.1, hz.2.1⟩
  have h2 : qx (reV z) / topy (imV z) ^ 2 ≤ 4 * coupling z := by
    rw [qx, Finset.sum_div, coupling, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 := bond_term z i
    obtain ⟨a1, a2, a3⟩ := hh (hz i)
    obtain ⟨b1, b2, b3⟩ := hh (hz (finRotate N i))
    have h4 : (reV z i - reV z (finRotate N i)) ^ 2 ≤ 1 / 4 := by simp only [reV]; nlinarith
    have h5 : (17 / 20 : ℝ) ^ 2 ≤ topy (imV z) ^ 2 := pow_le_pow_left₀ (by norm_num) (a1.le.trans (le_topy (imV z) i)) 2
    set s := (reV z i - reV z (finRotate N i)) ^ 2 / topy (imV z) ^ 2 with hs
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 := by rw [hs, div_le_one (by positivity)]; nlinarith
    have h6 : s / 4 ≤ s / (1 + s) ^ 2 := by gcongr; nlinarith
    nlinarith [sq_nonneg (lgV z i - lgV z (finRotate N i))]
  have h7 : ∀ j ∈ (Finset.univ : Finset (Fin N)), circ N id 0 - circ N id 0 * ∑ i, gap i z - (circ N id 0 + (N + 1)) * (4 * coupling z) ≤ (z j).im * acrD j (reV z) (imV z) := fun j _ => by
    have h8 := (acrD_bounds (fun k => (z k).im_pos) (reV z) j (y := imV z)).2
    refine le_trans ?_ h8
    have h9 := mul_le_mul_of_nonneg_left (h1 j) hk
    have h10 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ circ N id 0 + ((N : ℝ) + 1) by positivity)
    linarith
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum h7)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end RH.GravityLaw.FreeString.Bond
