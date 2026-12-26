import Vendor.Whole.Dec26.DiracTwistor.AngularEach

/-!
# One value and one solution for each whole number

Tom, 2026-12-26: "push it and chase".

* `polT_simple`, `polT_gap`: without spin each value belongs to one polynomial pair, and the others are at least `1` away.
* `no_two`: in a space of vectors, two directions at right angles cannot both stay within `b` of the same value if `2b < 1`.
* **`exactly_one`**: while `max(|aω|, |aμ|) < ½`, near each `±(n + |k| + ½)` there is exactly one value of the electron's constant.
* **`only_one`**: and its solution is one, up to a factor.

**What it teaches.** While the hole turns slowly on the electron's scale, the whole numbers are names: the values with spin and the numbers `±(n + |k| + ½)` match one to one. The condition is `½`, half the step between
neighbours, so it is where two bands first touch.

**Triviality check.** With `constant_near`, which puts every value in some band, and `value_near_each`, which puts one in every band, this is a bijection, not only a bound on the number.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Set MeasureTheory Filter Topology Polynomial
open scoped InnerProductSpace ComplexConjugate

section Dense

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {E : Type*} [AddCommGroup E] [Module ℂ E] {ι : E →ₗ[ℂ] H} {T : E →ₗ[ℂ] E} {F : ℕ → Submodule ℂ E}

/-- A vector at right angles to `φ`, the one value direction of `T` at `λ`, is no longer than what `T − λ` makes of it, if the other values are at least `1` away. -/
theorem perp_lower (hι : Function.Injective ι) (hsym : ∀ x y, ⟪ι (T x), ι y⟫_ℂ = ⟪ι x, ι (T y)⟫_ℂ) (hfin : ∀ n, FiniteDimensional ℂ (F n)) (hmono : Monotone F) (hF : ∀ n, ∀ x ∈ F n, T x ∈ F n)
    (hcov : ∀ x, ∃ n, x ∈ F n) (hdense : Dense (Set.range ι)) {lam : ℝ} {φ : E} (hφ : φ ≠ 0) (hT : T φ = (lam : ℂ) • φ)
    (hgap : ∀ ν : ℝ, ∀ v : E, v ≠ 0 → T v = (ν : ℂ) • v → ⟪ι φ, ι v⟫_ℂ = 0 → 1 ≤ |ν - lam|) {S R : H} (hS : ⟪ι φ, S⟫_ℂ = 0) (heq : ∀ x, ⟪ι (T x - (lam : ℂ) • x), S⟫_ℂ = ⟪ι x, R⟫_ℂ) : ‖S‖ ≤ ‖R‖ := by
  have hφ0 : ι φ ≠ 0 := fun h => hφ (hι (by rw [h, map_zero]))
  have weak : ∀ z : H, ‖⟪z, S⟫_ℂ‖ ≤ ‖z‖ * ‖R‖ := by
    refine fun z => isClosed_property hdense (p := fun z => ‖⟪z, S⟫_ℂ‖ ≤ ‖z‖ * ‖R‖) (isClosed_le (by fun_prop) (by fun_prop)) (fun y => ?_) z
    -- take off the part along `φ`
    set c := ⟪ι φ, ι y⟫_ℂ / ⟪ι φ, ι φ⟫_ℂ with hc
    have hp : ⟪ι φ, ι (y - c • φ)⟫_ℂ = 0 := by rw [map_sub, map_smul, inner_sub_right, inner_smul_right, hc, div_mul_cancel₀ _ (inner_self_ne_zero.2 hφ0), sub_self]
    have hy1 : ⟪ι y, S⟫_ℂ = ⟪ι (y - c • φ), S⟫_ℂ := by rw [map_sub, map_smul, inner_sub_left, inner_smul_left, hS, mul_zero, sub_zero]
    have hy2 : ‖ι (y - c • φ)‖ ≤ ‖ι y‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      have h1 : ι y = ι (y - c • φ) + c • ι φ := by rw [map_sub, map_smul, sub_add_cancel]
      have h2 : ⟪ι (y - c • φ), c • ι φ⟫_ℂ = 0 := by rw [inner_smul_right, ← inner_conj_symm, hp, map_zero, mul_zero]
      conv_rhs => rw [h1, @norm_add_sq ℂ, h2, map_zero, mul_zero, add_zero]
      linarith [sq_nonneg ‖c • ι φ‖]
    obtain ⟨n₁, h1⟩ := hcov (y - c • φ)
    have := hfin n₁
    let X : Submodule ℂ E :=
      { carrier := {z | z ∈ F n₁ ∧ ⟪ι φ, ι z⟫_ℂ = 0}
        add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨(F n₁).add_mem h1 h3, by rw [map_add, inner_add_right, h2, h4, add_zero]⟩
        zero_mem' := ⟨(F n₁).zero_mem, by rw [map_zero, inner_zero_right]⟩
        smul_mem' := fun c z ⟨h1, h2⟩ => ⟨(F n₁).smul_mem c h1, by rw [map_smul, inner_smul_right, h2, mul_zero]⟩ }
    have : FiniteDimensional ℂ X := Submodule.finiteDimensional_of_le (show X ≤ F n₁ from fun z hz => hz.1)
    have hX : ∀ z ∈ X, T z ∈ X := fun z hz => ⟨hF n₁ z hz.1, by rw [← hsym, hT, map_smul, inner_smul_left, hz.2, mul_zero]⟩
    have low : ∀ x ∈ X, ‖ι x‖ ≤ ‖ι (T x - (lam : ℂ) • x)‖ := fun x hx => by
      have := stable_lower hι hsym X hX (l := lam) (δ := 1) zero_le_one (fun ν ⟨v, hv, h0, h1⟩ => hgap ν v h0 h1 hv.2) hx
      rwa [one_mul] at this
    let T' : X →ₗ[ℂ] X := T.restrict hX - (lam : ℂ) • LinearMap.id
    have hT' : ∀ x : X, ((T' x : X) : E) = T x - (lam : ℂ) • (x : E) := fun x => rfl
    have inj : Function.Injective T' := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have h1 := low x x.2
      rw [← hT', hx, ZeroMemClass.coe_zero, map_zero, norm_zero] at h1
      exact Subtype.ext (hι (by rw [norm_le_zero_iff.1 h1, ZeroMemClass.coe_zero, map_zero]))
    obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.1 inj ⟨y - c • φ, h1, hp⟩
    have hx' : T x - (lam : ℂ) • (x : E) = y - c • φ := by rw [← hT', hx]
    rw [hy1, ← hx', heq]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (low x x.2).trans ?_
    rw [hx']; exact hy2
  have h1 := weak S
  rw [inner_self_eq_norm_sq_to_K, norm_pow] at h1
  simp only [Complex.coe_algebraMap, Complex.norm_real, norm_norm] at h1
  rcases (norm_nonneg S).eq_or_lt with h2 | h2
  · rw [← h2]; exact norm_nonneg _
  · nlinarith

/-- **There is no room for two**: two vectors at right angles, disturbed by the same `B` with `‖B x‖ ≤ b ‖x‖`, cannot both have a value within `b` of `λ` if `2b < 1`. -/
theorem no_two (hι : Function.Injective ι) (hsym : ∀ x y, ⟪ι (T x), ι y⟫_ℂ = ⟪ι x, ι (T y)⟫_ℂ) (hfin : ∀ n, FiniteDimensional ℂ (F n)) (hmono : Monotone F) (hF : ∀ n, ∀ x ∈ F n, T x ∈ F n)
    (hcov : ∀ x, ∃ n, x ∈ F n) (hdense : Dense (Set.range ι)) {lam : ℝ} {φ : E} (hφ : φ ≠ 0) (hT : T φ = (lam : ℂ) • φ)
    (hgap : ∀ ν : ℝ, ∀ v : E, v ≠ 0 → T v = (ν : ℂ) • v → ⟪ι φ, ι v⟫_ℂ = 0 → 1 ≤ |ν - lam|) (B : H →L[ℂ] H) {b : ℝ} (hb : 0 ≤ b) (h2b : 2 * b < 1) (hB : ∀ x, ‖B x‖ ≤ b * ‖x‖) {S₁ S₂ : H} {l₁ l₂ : ℝ}
    (h1 : S₁ ≠ 0) (h2 : S₂ ≠ 0) (h12 : ⟪S₁, S₂⟫_ℂ = 0) (e1 : ∀ x, ⟪ι (T x), S₁⟫_ℂ = ⟪ι x, (l₁ : ℂ) • S₁ + B S₁⟫_ℂ) (e2 : ∀ x, ⟪ι (T x), S₂⟫_ℂ = ⟪ι x, (l₂ : ℂ) • S₂ + B S₂⟫_ℂ)
    (n1 : |l₁ - lam| ≤ b) (n2 : |l₂ - lam| ≤ b) : False := by
  -- a combination at right angles to `φ`
  obtain ⟨c₁, c₂, hc, hperp⟩ : ∃ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ ⟪ι φ, c₁ • S₁ + c₂ • S₂⟫_ℂ = 0 := by
    by_cases h : ⟪ι φ, S₁⟫_ℂ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by rw [one_smul, zero_smul, add_zero, h]⟩
    · exact ⟨-⟪ι φ, S₂⟫_ℂ, ⟪ι φ, S₁⟫_ℂ, Or.inr h, by rw [inner_add_right, inner_smul_right, inner_smul_right]; ring⟩
  set S := c₁ • S₁ + c₂ • S₂ with hS
  have pyth : ∀ d₁ d₂ : ℂ, ‖d₁ • S₁ + d₂ • S₂‖ ^ 2 = ‖d₁‖ ^ 2 * ‖S₁‖ ^ 2 + ‖d₂‖ ^ 2 * ‖S₂‖ ^ 2 := fun d₁ d₂ => by
    rw [@norm_add_sq ℂ, inner_smul_left, inner_smul_right, h12, mul_zero, mul_zero, map_zero, mul_zero, add_zero, norm_smul, norm_smul, mul_pow, mul_pow]
  have p1 : 0 < ‖S₁‖ := norm_pos_iff.2 h1
  have p2 : 0 < ‖S₂‖ := norm_pos_iff.2 h2
  have hS0 : 0 < ‖S‖ := by
    refine norm_pos_iff.2 fun h => ?_
    have := pyth c₁ c₂
    rw [← hS, h, norm_zero] at this
    rcases hc with hc | hc
    · have := mul_pos (pow_pos (norm_pos_iff.2 hc) 2) (pow_pos p1 2)
      nlinarith [mul_nonneg (sq_nonneg ‖c₂‖) (sq_nonneg ‖S₂‖)]
    · have := mul_pos (pow_pos (norm_pos_iff.2 hc) 2) (pow_pos p2 2)
      nlinarith [mul_nonneg (sq_nonneg ‖c₁‖) (sq_nonneg ‖S₁‖)]
  set Q := (((l₁ - lam : ℝ) : ℂ) * c₁) • S₁ + (((l₂ - lam : ℝ) : ℂ) * c₂) • S₂ with hQ
  have hQn : ‖Q‖ ≤ b * ‖S‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hQ, hS, pyth, pyth, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow]
    have m1 : |l₁ - lam| ^ 2 ≤ b ^ 2 := by gcongr
    have m2 : |l₂ - lam| ^ 2 ≤ b ^ 2 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_right m1 (mul_nonneg (sq_nonneg ‖c₁‖) (sq_nonneg ‖S₁‖)), mul_le_mul_of_nonneg_right m2 (mul_nonneg (sq_nonneg ‖c₂‖) (sq_nonneg ‖S₂‖))]
  have key := perp_lower hι hsym hfin hmono hF hcov hdense hφ hT hgap (S := S) (R := Q + B S) hperp fun x => by
    have d1 : ⟪ι (T x), S₁⟫_ℂ = (l₁ : ℂ) * ⟪ι x, S₁⟫_ℂ + ⟪ι x, B S₁⟫_ℂ := by rw [e1, inner_add_right, inner_smul_right]
    have d2 : ⟪ι (T x), S₂⟫_ℂ = (l₂ : ℂ) * ⟪ι x, S₂⟫_ℂ + ⟪ι x, B S₂⟫_ℂ := by rw [e2, inner_add_right, inner_smul_right]
    simp only [hS, hQ, map_sub, map_smul, map_add, inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, d1, d2]
    push_cast; ring
  have hR : ‖Q + B S‖ ≤ 2 * b * ‖S‖ := (norm_add_le _ _).trans (by linarith [hB S])
  nlinarith

end Dense

/-! ## The electron's constant -/

variable {a w k μ : ℝ}

/-- A value without spin belongs to one pair only, up to a factor. -/
theorem polT_simple (m n : ℕ) {σ : ℝ} (hσ : σ ^ 2 = 1) {φ v : ℂ[X] × ℂ[X]} (hφ : φ ≠ 0) (h1 : polT m φ = (((σ * (n + m + 1) : ℝ)) : ℂ) • φ) (h2 : polT m v = (((σ * (n + m + 1) : ℝ)) : ℂ) • v) :
    ∃ c : ℂ, v = c • φ := by
  have hdeg : ∀ x : ℂ[X] × ℂ[X], x ≠ 0 → polT m x = (((σ * (n + m + 1) : ℝ)) : ℂ) • x → x ∈ polF n ∧ ∀ j, x ∈ polF j → n ≤ j := fun x hx h => by
    obtain ⟨j, hj, hmem, hmin⟩ := polT_value_least m hx h
    have e : j = n := by
      have h3 : (σ * (n + m + 1)) ^ 2 = ((j + m + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hj
      rw [mul_pow, hσ, one_mul] at h3
      have h4 := (sq_eq_sq₀ (by positivity) (by positivity)).1 h3
      have h5 : n + m + 1 = j + m + 1 := by exact_mod_cast h4
      omega
    subst e
    exact ⟨hmem, hmin⟩
  -- the top coefficients are tied together
  have top : ∀ x : ℂ[X] × ℂ[X], x ∈ polF n → polT m x = (((σ * (n + m + 1) : ℝ)) : ℂ) • x → x.2.coeff n = -(σ : ℂ) * x.1.coeff n := fun x hx h => by
    have e1 := (coeff_polT m x n).2
    rw [h, (mem_polF.1 hx).1 (n + 1) (by omega)] at e1
    simp only [Prod.smul_snd, coeff_smul, smul_eq_mul, mul_zero, sub_zero] at e1
    have hN : ((n + m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + m + 1 ≠ 0)
    refine mul_left_cancel₀ hN ?_
    have hs : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
    push_cast at e1 ⊢
    linear_combination (σ : ℂ) * e1 - ((n + m + 1 : ℂ) * x.2.coeff n) * hs
  have low : ∀ x : ℂ[X] × ℂ[X], x ∈ polF n → x.1.coeff n = 0 → polT m x = (((σ * (n + m + 1) : ℝ)) : ℂ) • x → x = 0 := fun x hx hc h => by
    by_contra h0
    have hc2 := top x hx h
    rw [hc, mul_zero] at hc2
    obtain ⟨_, hmin⟩ := hdeg x h0 h
    have hx' := mem_polF.1 hx
    rcases n with _ | n
    · refine h0 (Prod.ext (Polynomial.ext fun i => ?_) (Polynomial.ext fun i => ?_)) <;> rcases i with _ | i
      · simpa using hc
      · simpa using hx'.1 (i + 1) (by omega)
      · simpa using hc2
      · simpa using hx'.2 (i + 1) (by omega)
    · have := hmin n (mem_polF.2 ⟨fun i hi => ?_, fun i hi => ?_⟩)
      · omega
      · rcases (show i = n + 1 ∨ n + 1 < i by omega) with rfl | hi'
        · exact hc
        · exact hx'.1 i hi'
      · rcases (show i = n + 1 ∨ n + 1 < i by omega) with rfl | hi'
        · exact hc2
        · exact hx'.2 i hi'
  by_cases hv : v = 0
  · exact ⟨0, by rw [hv, zero_smul]⟩
  have hφF := (hdeg φ hφ h1).1
  have hvF := (hdeg v hv h2).1
  have hφc : φ.1.coeff n ≠ 0 := fun h => hφ (low φ hφF h h1)
  refine ⟨v.1.coeff n / φ.1.coeff n, sub_eq_zero.1 (low _ ((polF n).sub_mem hvF ((polF n).smul_mem _ hφF)) ?_ ?_)⟩
  · simp only [Prod.fst_sub, Prod.smul_fst, coeff_sub, coeff_smul, smul_eq_mul]
    rw [div_mul_cancel₀ _ hφc, sub_self]
  · rw [map_sub, map_smul, h1, h2, smul_sub, smul_comm]

/-- The other values are at least one away. -/
theorem polT_gap (m n : ℕ) {σ : ℝ} (hσ : σ ^ 2 = 1) {φ : ℂ[X] × ℂ[X]} (hφ : φ ≠ 0) (h1 : polT m φ = (((σ * (n + m + 1) : ℝ)) : ℂ) • φ) (ν : ℝ) (v : ℂ[X] × ℂ[X]) (hv : v ≠ 0) (h : polT m v = (ν : ℂ) • v)
    (hp : ⟪polι m φ, polι m v⟫_ℂ = 0) : 1 ≤ |ν - σ * (n + m + 1)| := by
  obtain ⟨j, hj⟩ := polT_value m hv h
  have hj' : ν ^ 2 = ((j + m + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hj
  have hz : ∃ z : ℤ, ν - σ * (n + m + 1) = z := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hj' with h3 | h3 <;> rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hσ.trans (one_pow 2).symm) with h4 | h4 <;> rw [h3, h4]
    · exact ⟨(j + m + 1 : ℕ) - (n + m + 1 : ℕ), by push_cast; ring⟩
    · exact ⟨(j + m + 1 : ℕ) + (n + m + 1 : ℕ), by push_cast; ring⟩
    · exact ⟨-(j + m + 1 : ℕ) - (n + m + 1 : ℕ), by push_cast; ring⟩
    · exact ⟨-(j + m + 1 : ℕ) + (n + m + 1 : ℕ), by push_cast; ring⟩
  obtain ⟨z, hz⟩ := hz
  have hz0 : z ≠ 0 := fun h0 => by
    rw [h0, Int.cast_zero, sub_eq_zero] at hz
    rw [hz] at h
    obtain ⟨c, hc⟩ := polT_simple m n hσ hφ h1 h
    have hc0 : c ≠ 0 := fun h => hv (by rw [hc, h, zero_smul])
    rw [hc, map_smul, inner_smul_right] at hp
    have := inner_self_eq_zero.1 ((mul_eq_zero.1 hp).resolve_left hc0)
    exact hφ (polι_injective m (by rw [this, map_zero]))
  rw [hz]
  exact_mod_cast Int.one_le_abs hz0

variable {l l₁ l₂ : ℂ} {Sm Sp Sm₁ Sp₁ Sm₂ Sp₂ : ℝ → ℂ}

/-- A regular solution as a vector satisfies the equation as an identity between vectors. -/
theorem AngSol.right (h : AngSol a w k μ l Sm Sp) : h.pair.memR.toLp = l • h.pair.memL.toLp + spinOp a w μ h.pair.memL.toLp := by
  refine Lp.ext ?_
  filter_upwards [h.pair.memR.coeFn_toLp, h.pair.memL.coeFn_toLp, Lp.coeFn_add (l • (h.pair.memL.toLp (vec Sm Sp))) (spinOp a w μ (h.pair.memL.toLp (vec Sm Sp))), Lp.coeFn_smul l (h.pair.memL.toLp (vec Sm Sp)),
    spinOp_ae a w μ (h.pair.memL.toLp (vec Sm Sp))] with t e1 e2 e3 e4 e5
  rw [e1, e3, Pi.add_apply, e4, Pi.smul_apply, e5, e2]
  ext i; fin_cases i <;> simp [vec, spinMat, spin₁, spin₂] <;> ring

theorem AngSol.vec_ne (h : AngSol a w k μ l Sm Sp) : h.pair.memL.toLp ≠ 0 := fun h0 => by
  obtain ⟨θ, hθ, hne⟩ := h.ne
  have hz := vec_zero h.cm h.cp _ h0 θ hθ
  exact hne.elim (fun h => h hz.1) fun h => h hz.2

/-- A combination of two solutions with the same constant is a solution, unless it is zero. -/
theorem AngSol.comb (h₁ : AngSol a w k μ l Sm₁ Sp₁) (h₂ : AngSol a w k μ l Sm₂ Sp₂) (c : ℂ) (hne : ∃ θ ∈ Ioo 0 Real.pi, Sm₂ θ - c * Sm₁ θ ≠ 0 ∨ Sp₂ θ - c * Sp₁ θ ≠ 0) :
    AngSol a w k μ l (fun θ => Sm₂ θ - c * Sm₁ θ) (fun θ => Sp₂ θ - c * Sp₁ θ) where
  diffm θ hθ := (h₂.diffm θ hθ).fun_sub ((h₁.diffm θ hθ).const_mul c)
  diffp θ hθ := (h₂.diffp θ hθ).fun_sub ((h₁.diffp θ hθ).const_mul c)
  eqm θ hθ := by
    have e1 := h₁.eqm θ hθ
    have e2 := h₂.eqm θ hθ
    rw [angM] at e1 e2 ⊢
    rw [((h₂.diffp θ hθ).hasDerivAt.fun_sub ((h₁.diffp θ hθ).hasDerivAt.const_mul c)).deriv]
    linear_combination e2 - c * e1
  eqp θ hθ := by
    have e1 := h₁.eqp θ hθ
    have e2 := h₂.eqp θ hθ
    rw [angP] at e1 e2 ⊢
    rw [((h₂.diffm θ hθ).hasDerivAt.fun_sub ((h₁.diffm θ hθ).hasDerivAt.const_mul c)).deriv]
    linear_combination e2 - c * e1
  bdd := by
    obtain ⟨B₁, b₁⟩ := h₁.bdd
    obtain ⟨B₂, b₂⟩ := h₂.bdd
    refine ⟨B₂ + ‖c‖ * B₁, fun θ hθ => ⟨?_, ?_⟩⟩ <;> refine (norm_sub_le _ _).trans ?_ <;> rw [norm_mul]
    · exact add_le_add (b₂ θ hθ).1 (mul_le_mul_of_nonneg_left (b₁ θ hθ).1 (norm_nonneg _))
    · exact add_le_add (b₂ θ hθ).2 (mul_le_mul_of_nonneg_left (b₁ θ hθ).2 (norm_nonneg _))
  ne := hne

/-- Two solutions at right angles cannot be near the same whole number. -/
theorem perp_false (m n : ℕ) {σ : ℝ} (hσ : σ ^ 2 = 1) (hb : max |a * w| |a * μ| < 1 / 2) (h₁ : AngSol a w ((m + 1 / 2 : ℝ) : ℂ) μ l₁ Sm₁ Sp₁) (h₂ : AngSol a w ((m + 1 / 2 : ℝ) : ℂ) μ l₂ Sm₂ Sp₂)
    (n₁ : ‖l₁ - ((σ * (n + m + 1) : ℝ) : ℂ)‖ ≤ max |a * w| |a * μ|) (n₂ : ‖l₂ - ((σ * (n + m + 1) : ℝ) : ℂ)‖ ≤ max |a * w| |a * μ|) (h12 : ⟪h₁.pair.memL.toLp, h₂.pair.memL.toLp⟫_ℂ = 0) : False := by
  obtain ⟨φ, hφ, hT⟩ := polT_exists m n (σ := (σ : ℂ)) (by exact_mod_cast hσ)
  have hT' : polT m φ = (((σ * (n + m + 1) : ℝ)) : ℂ) • φ := by rw [hT]; push_cast; rfl
  have r₁ : l₁ = ((l₁.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using constant_real h₁)
  have r₂ : l₂ = ((l₂.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using constant_real h₂)
  have near : ∀ l : ℂ, l = ((l.re : ℝ) : ℂ) → ‖l - ((σ * (n + m + 1) : ℝ) : ℂ)‖ ≤ max |a * w| |a * μ| → |l.re - σ * (n + m + 1)| ≤ max |a * w| |a * μ| := fun l hl h => by
    rwa [hl, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  refine no_two (polι_injective m) (T := polT m) (F := polF) (fun x y => green_inner (polPair m x) (polPair m y)) polF_finite polF_mono (polT_mem m) polF_cover (polι_dense m) hφ hT'
    (polT_gap m n hσ hφ hT') (spinOp a w μ) ((abs_nonneg _).trans (le_max_left |a * w| |a * μ|)) (by linarith) (spinOp_norm a w μ) h₁.vec_ne h₂.vec_ne h12 (l₁ := l₁.re) (l₂ := l₂.re) (fun x => ?_) (fun x => ?_)
    (near l₁ r₁ n₁) (near l₂ r₂ n₂)
  · rw [← r₁, ← h₁.right]; exact green_inner (polPair m x) h₁.pair
  · rw [← r₂, ← h₂.right]; exact green_inner (polPair m x) h₂.pair

theorem only_one_pos (m n : ℕ) {σ : ℝ} (hσ : σ ^ 2 = 1) (hb : max |a * w| |a * μ| < 1 / 2) (h₁ : AngSol a w ((m + 1 / 2 : ℝ) : ℂ) μ l₁ Sm₁ Sp₁) (h₂ : AngSol a w ((m + 1 / 2 : ℝ) : ℂ) μ l₂ Sm₂ Sp₂)
    (n₁ : ‖l₁ - ((σ * (n + m + 1) : ℝ) : ℂ)‖ ≤ max |a * w| |a * μ|) (n₂ : ‖l₂ - ((σ * (n + m + 1) : ℝ) : ℂ)‖ ≤ max |a * w| |a * μ|) :
    l₁ = l₂ ∧ ∃ c : ℂ, ∀ θ ∈ Ioo 0 Real.pi, Sm₂ θ = c * Sm₁ θ ∧ Sp₂ θ = c * Sp₁ θ := by
  have hl : l₁ = l₂ := by
    by_contra hne
    refine perp_false m n hσ hb h₁ h₂ n₁ n₂ ?_
    have g := green_inner h₁.pair h₂.pair
    rw [h₁.right, h₂.right, inner_add_left, inner_add_right, spinOp_symm, inner_smul_left, inner_smul_right, Complex.conj_eq_iff_im.2 (constant_real h₁)] at g
    exact (mul_eq_zero.1 (by linear_combination g : (l₁ - l₂) * ⟪h₁.pair.memL.toLp, h₂.pair.memL.toLp⟫_ℂ = 0)).resolve_left (sub_ne_zero.2 hne)
  subst hl
  refine ⟨rfl, ⟪h₁.pair.memL.toLp, h₂.pair.memL.toLp⟫_ℂ / ⟪h₁.pair.memL.toLp, h₁.pair.memL.toLp⟫_ℂ, ?_⟩
  set c := ⟪h₁.pair.memL.toLp, h₂.pair.memL.toLp⟫_ℂ / ⟪h₁.pair.memL.toLp, h₁.pair.memL.toLp⟫_ℂ with hc
  by_contra hcon
  have hne : ∃ θ ∈ Ioo 0 Real.pi, Sm₂ θ - c * Sm₁ θ ≠ 0 ∨ Sp₂ θ - c * Sp₁ θ ≠ 0 := by
    by_contra h
    push Not at h
    exact hcon fun θ hθ => ⟨sub_eq_zero.1 (h θ hθ).1, sub_eq_zero.1 (h θ hθ).2⟩
  have h₃ := h₁.comb h₂ c hne
  refine perp_false m n hσ hb h₁ h₃ n₁ n₁ ?_
  have e : h₃.pair.memL.toLp = h₂.pair.memL.toLp - c • h₁.pair.memL.toLp := by
    refine Lp.ext ?_
    filter_upwards [h₃.pair.memL.coeFn_toLp, h₂.pair.memL.coeFn_toLp, h₁.pair.memL.coeFn_toLp, Lp.coeFn_sub (h₂.pair.memL.toLp (vec Sm₂ Sp₂)) (c • h₁.pair.memL.toLp (vec Sm₁ Sp₁)),
      Lp.coeFn_smul c (h₁.pair.memL.toLp (vec Sm₁ Sp₁))] with t e1 e2 e3 e4 e5
    rw [e1, e4, Pi.sub_apply, e5, Pi.smul_apply, e2, e3]
    ext i; fin_cases i <;> simp [vec] <;> ring
  rw [e, inner_sub_right, inner_smul_right, hc, div_mul_cancel₀ _ (inner_self_ne_zero.2 h₁.vec_ne), sub_self]

/-- **One value for each whole number**: while `max(|aω|, |aμ|) < ½`, near each `±(n + |k| + ½)` there is exactly one value of the constant. -/
theorem exactly_one (a w μ : ℝ) {k : ℝ} (m n : ℕ) (hk : |k| = m + 1 / 2) {σ : ℝ} (hσ : σ ^ 2 = 1) (hb : max |a * w| |a * μ| < 1 / 2) :
    ∃! l : ℝ, (∃ Sm Sp : ℝ → ℂ, AngSol a w k μ l Sm Sp) ∧ |l - σ * (n + |k| + 1 / 2)| ≤ max |a * w| |a * μ| := by
  obtain ⟨l, Sm, Sp, h, hl⟩ := value_near_each a w μ m n hk hσ
  refine ⟨l, ⟨⟨Sm, Sp, h⟩, hl⟩, ?_⟩
  rintro l' ⟨⟨Sm', Sp', h'⟩, hl'⟩
  have hm : σ * (n + |k| + 1 / 2) = σ * (n + m + 1) := by rw [hk]; ring
  rw [hm] at hl hl'
  have cast : ∀ x : ℝ, |x - σ * (n + m + 1)| ≤ max |a * w| |a * μ| → ‖(x : ℂ) - ((σ * (n + m + 1) : ℝ) : ℂ)‖ ≤ max |a * w| |a * μ| := fun x hx => by
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rcases le_total 0 k with h0 | h0
  · rw [abs_of_nonneg h0] at hk
    rw [hk] at h h'
    exact_mod_cast (only_one_pos m n hσ hb h' h (cast l' hl') (cast l hl)).1
  · rw [abs_of_nonpos h0] at hk
    have s := h.swap
    have s' := h'.swap
    rw [hk] at s s'
    have hb' : max |a * w| |a * μ| = max |a * -w| |a * -μ| := by rw [mul_neg, mul_neg, abs_neg, abs_neg]
    rw [hb'] at hb cast
    rw [hb'] at hl hl'
    exact_mod_cast (only_one_pos m n hσ hb s' s (cast l' hl') (cast l hl)).1

/-- **And one solution**, up to a factor. -/
theorem only_one (m n : ℕ) (hk : |k| = m + 1 / 2) {σ : ℝ} (hσ : σ ^ 2 = 1) (hb : max |a * w| |a * μ| < 1 / 2) (h₁ : AngSol a w k μ l₁ Sm₁ Sp₁) (h₂ : AngSol a w k μ l₂ Sm₂ Sp₂)
    (n₁ : ‖l₁ - ((σ * (n + |k| + 1 / 2) : ℝ) : ℂ)‖ ≤ max |a * w| |a * μ|) (n₂ : ‖l₂ - ((σ * (n + |k| + 1 / 2) : ℝ) : ℂ)‖ ≤ max |a * w| |a * μ|) :
    l₁ = l₂ ∧ ∃ c : ℂ, ∀ θ ∈ Ioo 0 Real.pi, Sm₂ θ = c * Sm₁ θ ∧ Sp₂ θ = c * Sp₁ θ := by
  have hm : σ * (n + |k| + 1 / 2) = σ * (n + m + 1) := by rw [hk]; ring
  rw [hm] at n₁ n₂
  rcases le_total 0 k with h0 | h0
  · rw [abs_of_nonneg h0] at hk
    rw [hk] at h₁ h₂
    exact only_one_pos m n hσ hb h₁ h₂ n₁ n₂
  · rw [abs_of_nonpos h0] at hk
    have s₁ := h₁.swap
    have s₂ := h₂.swap
    rw [hk] at s₁ s₂
    have hb' : max |a * w| |a * μ| = max |a * -w| |a * -μ| := by rw [mul_neg, mul_neg, abs_neg, abs_neg]
    rw [hb'] at hb n₁ n₂
    obtain ⟨e, c, hc⟩ := only_one_pos m n hσ hb s₁ s₂ n₁ n₂
    exact ⟨e, c, fun θ hθ => (hc θ hθ).symm⟩

end RH.DiracTwistor
