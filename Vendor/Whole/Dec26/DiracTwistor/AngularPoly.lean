import Mathlib

/-!
# The angular equations without spin, solved by polynomials

For `k = m + ½` the two weights `sin(θ/2)^m cos(θ/2)^(m+1)` and `sin(θ/2)^(m+1) cos(θ/2)^m` turn the angular operator into one on pairs of polynomials in `cos θ` (`polT`).

* `polm_deriv`, `polp_deriv`: the operator on the weighted pairs is `polT` on the polynomials.
* **`polT_value`**: a value of `polT` is `±(n + m + 1)` for some `n`: read off the top coefficients, where the operator only swaps the two entries and multiplies by `−(n + m + 1)`.
* **`polT_exists`**: each of them is a value, of a pair of degree at most `n`.

**What it teaches.** On the top degree the operator is a flip times a whole number. The two signs of the constant are the two values of that flip.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Set Polynomial

/-! ## The two weights -/

/-- The first weight, `sin(θ/2)^m cos(θ/2)^(m+1)`. -/
def wtm (m : ℕ) (θ : ℝ) : ℝ := Real.sin (θ / 2) ^ m * Real.cos (θ / 2) ^ (m + 1)

/-- The second weight, `sin(θ/2)^(m+1) cos(θ/2)^m`. -/
def wtp (m : ℕ) (θ : ℝ) : ℝ := Real.sin (θ / 2) ^ (m + 1) * Real.cos (θ / 2) ^ m

theorem half_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < Real.sin (θ / 2) ∧ 0 < Real.cos (θ / 2) :=
  ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.1, hθ.2]), Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩⟩

theorem sin_half (θ : ℝ) : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by rw [← Real.sin_two_mul]; ring_nf

theorem cos_half (θ : ℝ) : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by rw [← Real.cos_two_mul']; ring_nf

theorem half_sq (θ : ℝ) : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _

theorem sin_half_deriv (θ : ℝ) : HasDerivAt (fun x => Real.sin (x / 2)) (Real.cos (θ / 2) * (1 / 2)) θ := ((hasDerivAt_id' θ).div_const 2).sin

theorem cos_half_deriv (θ : ℝ) : HasDerivAt (fun x => Real.cos (x / 2)) (-Real.sin (θ / 2) * (1 / 2)) θ := ((hasDerivAt_id' θ).div_const 2).cos

/-- `(d/dθ + k/sin θ + cos θ/(2 sin θ))` takes the second weight to `m + 1` times the first, `k = m + ½`. -/
theorem wtp_deriv (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (wtp m) ((m + 1) * wtm m θ - ((m + 1 / 2) / Real.sin θ + Real.cos θ / (2 * Real.sin θ)) * wtp m θ) θ := by
  obtain ⟨h1, h2⟩ := half_pos hθ
  refine (((sin_half_deriv θ).fun_pow (m + 1)).fun_mul ((cos_half_deriv θ).fun_pow m)).congr_deriv ?_
  rw [wtm, wtp, sin_half θ, cos_half θ]
  have h3 := half_sq θ
  set s := Real.sin (θ / 2)
  set c := Real.cos (θ / 2)
  rcases m with _ | m
  · simp only [Nat.cast_zero, pow_zero, Nat.zero_add, zero_mul]
    push_cast
    field_simp
    linear_combination (-1 : ℝ) * h3
  · simp only [Nat.add_sub_cancel]
    push_cast
    have hx : (((m : ℝ) + 1 + 1 / 2) / (2 * s * c) + (c ^ 2 - s ^ 2) / (2 * (2 * s * c))) * (s ^ (m + 1 + 1) * c ^ (m + 1)) =
        (2 * (m + 1) + 1 + c ^ 2 - s ^ 2) / 4 * (s ^ (m + 1) * c ^ m) := by field_simp; ring
    rw [hx]
    linear_combination (-(2 * m + 3) / 4 * (s ^ (m + 1) * c ^ m)) * h3

/-- `(d/dθ - k/sin θ + cos θ/(2 sin θ))` takes the first weight to `-(m + 1)` times the second. -/
theorem wtm_deriv (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (wtm m) (-(m + 1) * wtp m θ - (-((m + 1 / 2) / Real.sin θ) + Real.cos θ / (2 * Real.sin θ)) * wtm m θ) θ := by
  obtain ⟨h1, h2⟩ := half_pos hθ
  refine (((sin_half_deriv θ).fun_pow m).fun_mul ((cos_half_deriv θ).fun_pow (m + 1))).congr_deriv ?_
  rw [wtm, wtp, sin_half θ, cos_half θ]
  have h3 := half_sq θ
  set s := Real.sin (θ / 2)
  set c := Real.cos (θ / 2)
  rcases m with _ | m
  · simp only [Nat.cast_zero, pow_zero, Nat.zero_add, zero_mul]
    push_cast
    field_simp
    linear_combination (1 : ℝ) * h3
  · simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    have h4 : c ^ 2 = 1 - s ^ 2 := by linarith
    ring_nf
    simp only [show c ^ 4 = (c ^ 2) ^ 2 by ring, h4]
    ring

theorem sin_wtm (m : ℕ) (θ : ℝ) : Real.sin θ * wtm m θ = (1 + Real.cos θ) * wtp m θ := by
  have h3 := half_sq θ
  rw [wtm, wtp, sin_half θ, cos_half θ]
  linear_combination (Real.sin (θ / 2) ^ (m + 1) * Real.cos (θ / 2) ^ m) * h3

theorem sin_wtp (m : ℕ) (θ : ℝ) : Real.sin θ * wtp m θ = (1 - Real.cos θ) * wtm m θ := by
  have h3 := half_sq θ
  rw [wtm, wtp, sin_half θ, cos_half θ]
  linear_combination (Real.sin (θ / 2) ^ m * Real.cos (θ / 2) ^ (m + 1)) * h3

/-! ## Polynomial pairs -/

/-- The first component of a polynomial pair. -/
def polm (m : ℕ) (P : ℂ[X]) (θ : ℝ) : ℂ := (wtm m θ : ℂ) * P.eval ((Real.cos θ : ℝ) : ℂ)

/-- The second component of a polynomial pair. -/
def polp (m : ℕ) (q : ℂ[X]) (θ : ℝ) : ℂ := (wtp m θ : ℂ) * (Complex.I * q.eval ((Real.cos θ : ℝ) : ℂ))

/-- **The operator without spin, on polynomial pairs**: `(P, q) ↦ (-(m+1) q + (1-x) q', -(m+1) P - (1+x) P')`. -/
def polT (m : ℕ) : ℂ[X] × ℂ[X] →ₗ[ℂ] ℂ[X] × ℂ[X] where
  toFun Φ := (-((m + 1 : ℂ) • Φ.2) + (1 - X) * derivative Φ.2, -((m + 1 : ℂ) • Φ.1) - (1 + X) * derivative Φ.1)
  map_add' Φ Ψ := by ext1 <;> simp only [Prod.fst_add, Prod.snd_add, smul_add, derivative_add, mul_add] <;> ring
  map_smul' c Φ := by ext1 <;> simp only [Prod.smul_fst, Prod.smul_snd, derivative_smul, RingHom.id_apply, smul_add, smul_sub, smul_neg, smul_comm c, mul_smul_comm]

theorem eval_cos_deriv (P : ℂ[X]) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => P.eval ((Real.cos x : ℝ) : ℂ)) ((derivative P).eval ((Real.cos θ : ℝ) : ℂ) * ((-Real.sin θ : ℝ) : ℂ)) θ :=
  (P.hasDerivAt _).comp θ (Real.hasDerivAt_cos θ).ofReal_comp

theorem polp_deriv (m : ℕ) (Φ : ℂ[X] × ℂ[X]) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (polp m Φ.2) (-Complex.I * polm m (polT m Φ).1 θ - (((m + 1 / 2) / Real.sin θ + Real.cos θ / (2 * Real.sin θ) : ℝ) : ℂ) * polp m Φ.2 θ) θ := by
  refine ((wtp_deriv m hθ).ofReal_comp.fun_mul ((eval_cos_deriv Φ.2 θ).const_mul Complex.I)).congr_deriv ?_
  have e : ((Real.sin θ : ℝ) : ℂ) * ((wtp m θ : ℝ) : ℂ) = (1 - (Real.cos θ : ℝ)) * ((wtm m θ : ℝ) : ℂ) := by exact_mod_cast congrArg Complex.ofReal (sin_wtp m θ)
  simp only [polm, polp, polT, LinearMap.coe_mk, AddHom.coe_mk, eval_add, eval_neg, eval_smul, eval_mul, eval_sub, eval_one, eval_X, smul_eq_mul]
  push_cast
  push_cast at e
  linear_combination (-(Complex.I * (derivative Φ.2).eval (Complex.cos θ))) * e

theorem polm_deriv (m : ℕ) (Φ : ℂ[X] × ℂ[X]) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (polm m Φ.1) (-Complex.I * polp m (polT m Φ).2 θ - ((-((m + 1 / 2) / Real.sin θ) + Real.cos θ / (2 * Real.sin θ) : ℝ) : ℂ) * polm m Φ.1 θ) θ := by
  refine ((wtm_deriv m hθ).ofReal_comp.fun_mul (eval_cos_deriv Φ.1 θ)).congr_deriv ?_
  have e : ((Real.sin θ : ℝ) : ℂ) * ((wtm m θ : ℝ) : ℂ) = (1 + (Real.cos θ : ℝ)) * ((wtp m θ : ℝ) : ℂ) := by exact_mod_cast congrArg Complex.ofReal (sin_wtm m θ)
  simp only [polm, polp, polT, LinearMap.coe_mk, AddHom.coe_mk, eval_add, eval_neg, eval_smul, eval_mul, eval_sub, eval_one, eval_X, smul_eq_mul]
  push_cast
  push_cast at e
  linear_combination (-((derivative Φ.1).eval (Complex.cos θ))) * e + ((wtp m θ : ℂ) * (-((m + 1 : ℂ) * Φ.1.eval (Complex.cos θ)) - (1 + Complex.cos θ) * (derivative Φ.1).eval (Complex.cos θ))) * Complex.I_mul_I

/-! ## Degree -/

/-- Pairs of degree at most `n`. -/
def polF (n : ℕ) : Submodule ℂ (ℂ[X] × ℂ[X]) := (degreeLT ℂ (n + 1)).prod (degreeLT ℂ (n + 1))

theorem polF_finite (n : ℕ) : FiniteDimensional ℂ (polF n) := by
  have h : (degreeLT ℂ (n + 1)).FG := Module.Finite.iff_fg.1 (Module.Finite.equiv (degreeLTEquiv ℂ (n + 1)).symm)
  exact Module.Finite.iff_fg.2 (h.prod h)

theorem mem_polF {n : ℕ} {Φ : ℂ[X] × ℂ[X]} : Φ ∈ polF n ↔ (∀ j, n < j → Φ.1.coeff j = 0) ∧ ∀ j, n < j → Φ.2.coeff j = 0 := by
  rw [polF, Submodule.mem_prod, mem_degreeLT, mem_degreeLT, degree_lt_iff_coeff_zero, degree_lt_iff_coeff_zero]
  exact Iff.rfl

theorem coeff_polT (m : ℕ) (Φ : ℂ[X] × ℂ[X]) (j : ℕ) : (polT m Φ).1.coeff j = -((m + 1 + j) * Φ.2.coeff j) + (j + 1) * Φ.2.coeff (j + 1) ∧
    (polT m Φ).2.coeff j = -((m + 1 + j) * Φ.1.coeff j) - (j + 1) * Φ.1.coeff (j + 1) := by
  constructor <;> rcases j with _ | j <;>
    simp [polT, sub_mul, add_mul, coeff_X_mul, coeff_derivative] <;> ring

theorem polT_mem (m n : ℕ) (Φ : ℂ[X] × ℂ[X]) (h : Φ ∈ polF n) : polT m Φ ∈ polF n := by
  rw [mem_polF] at h ⊢
  constructor <;> intro j hj <;> simp [(coeff_polT m Φ j).1, (coeff_polT m Φ j).2, h.1 j hj, h.2 j hj, h.1 (j + 1) (by omega), h.2 (j + 1) (by omega)]

theorem polF_cover (Φ : ℂ[X] × ℂ[X]) : ∃ n, Φ ∈ polF n := by
  refine ⟨max Φ.1.natDegree Φ.2.natDegree, mem_polF.2 ⟨fun j hj => coeff_eq_zero_of_natDegree_lt ?_, fun j hj => coeff_eq_zero_of_natDegree_lt ?_⟩⟩
  · exact (le_max_left _ _).trans_lt hj
  · exact (le_max_right _ _).trans_lt hj

theorem polF_mono : Monotone polF := fun p q hpq Φ h => by
  rw [mem_polF] at h ⊢
  exact ⟨fun j hj => h.1 j (by omega), fun j hj => h.2 j (by omega)⟩

/-- The values without spin, with the least degree that holds the pair. -/
theorem polT_value_least (m : ℕ) {ν : ℂ} {Φ : ℂ[X] × ℂ[X]} (h0 : Φ ≠ 0) (h : polT m Φ = ν • Φ) : ∃ n : ℕ, ν ^ 2 = ((n + m + 1 : ℕ) : ℂ) ^ 2 ∧ Φ ∈ polF n ∧ ∀ j, Φ ∈ polF j → n ≤ j := by
  classical
  -- the least degree that holds the pair
  let n := Nat.find (polF_cover Φ)
  have hn : Φ ∈ polF n := Nat.find_spec (polF_cover Φ)
  have hmin : ∀ j < n, Φ ∉ polF j := fun j hj => Nat.find_min (polF_cover Φ) hj
  have hc := mem_polF.1 hn
  have htop : Φ.1.coeff n ≠ 0 ∨ Φ.2.coeff n ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rcases hn0 : n with _ | j
    · rw [hn0] at hc hcon
      refine h0 (Prod.ext (Polynomial.ext fun i => ?_) (Polynomial.ext fun i => ?_))
      · rcases i with _ | i
        · simpa using hcon.1
        · simpa using hc.1 (i + 1) (by omega)
      · rcases i with _ | i
        · simpa using hcon.2
        · simpa using hc.2 (i + 1) (by omega)
    · rw [hn0] at hc hcon
      refine hmin j (by omega) (mem_polF.2 ⟨fun i hi => ?_, fun i hi => ?_⟩)
      · rcases (show i = j + 1 ∨ j + 1 < i by omega) with rfl | hi'
        · exact hcon.1
        · exact hc.1 i hi'
      · rcases (show i = j + 1 ∨ j + 1 < i by omega) with rfl | hi'
        · exact hcon.2
        · exact hc.2 i hi'
  have e1 := (coeff_polT m Φ n).1
  have e2 := (coeff_polT m Φ n).2
  rw [h, hc.2 (n + 1) (by omega)] at e1
  rw [h, hc.1 (n + 1) (by omega)] at e2
  simp only [Prod.smul_fst, Prod.smul_snd, coeff_smul, smul_eq_mul, mul_zero, add_zero, sub_zero] at e1 e2
  refine ⟨n, ?_, hn, fun j hj => Nat.find_min' (polF_cover Φ) hj⟩
  push_cast
  rcases htop with ht | ht
  · refine mul_right_cancel₀ ht ?_
    linear_combination ν * e1 - (m + 1 + n) * e2
  · refine mul_right_cancel₀ ht ?_
    linear_combination ν * e2 - (m + 1 + n) * e1

theorem polT_value_mem (m : ℕ) {ν : ℂ} {Φ : ℂ[X] × ℂ[X]} (h0 : Φ ≠ 0) (h : polT m Φ = ν • Φ) : ∃ n : ℕ, ν ^ 2 = ((n + m + 1 : ℕ) : ℂ) ^ 2 ∧ Φ ∈ polF n :=
  (polT_value_least m h0 h).imp fun _ h => ⟨h.1, h.2.1⟩

/-- **The values without spin**: `±(n + m + 1)`, read off the top coefficients. -/
theorem polT_value (m : ℕ) {ν : ℂ} {Φ : ℂ[X] × ℂ[X]} (h0 : Φ ≠ 0) (h : polT m Φ = ν • Φ) : ∃ n : ℕ, ν ^ 2 = ((n + m + 1 : ℕ) : ℂ) ^ 2 :=
  (polT_value_mem m h0 h).imp fun _ h => h.1

/-- **Every one of them is taken**: for each `n` and each sign there is a polynomial pair with the value `±(n + m + 1)`. -/
theorem polT_exists (m n : ℕ) {σ : ℂ} (hσ : σ ^ 2 = 1) : ∃ Φ : ℂ[X] × ℂ[X], Φ ≠ 0 ∧ polT m Φ = (σ * (n + m + 1)) • Φ := by
  have := polF_finite n
  let T' : polF n →ₗ[ℂ] polF n := (polT m).restrict (polT_mem m n) - (σ * (n + m + 1)) • LinearMap.id
  have hT' : ∀ x : polF n, ((T' x : polF n) : ℂ[X] × ℂ[X]) = polT m x - (σ * (n + m + 1)) • (x : ℂ[X] × ℂ[X]) := fun x => rfl
  have key : ∀ x : polF n, (T' x : ℂ[X] × ℂ[X]).1.coeff n - σ * (T' x : ℂ[X] × ℂ[X]).2.coeff n = 0 := fun x => by
    have hc := mem_polF.1 x.2
    rw [hT']
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, coeff_sub, coeff_smul, smul_eq_mul, (coeff_polT m _ n).1, (coeff_polT m _ n).2, hc.1 (n + 1) (by omega), hc.2 (n + 1) (by omega)]
    linear_combination ((n + m + 1) * (x : ℂ[X] × ℂ[X]).2.coeff n) * hσ
  have hns : ¬ Function.Surjective T' := fun hs => by
    obtain ⟨x, hx⟩ := hs ⟨(X ^ n, 0), mem_polF.2 ⟨fun j hj => by rw [coeff_X_pow, if_neg (by omega)], fun j _ => by simp⟩⟩
    have := key x
    rw [hx] at this
    simp at this
  have hni : ¬ Function.Injective T' := fun hi => hns (LinearMap.injective_iff_surjective.1 hi)
  rw [injective_iff_map_eq_zero] at hni
  push Not at hni
  obtain ⟨x, hx, hx0⟩ := hni
  refine ⟨x, fun h => hx0 (Subtype.ext h), sub_eq_zero.1 ?_⟩
  rw [← hT', hx]; rfl

end RH.DiracTwistor
