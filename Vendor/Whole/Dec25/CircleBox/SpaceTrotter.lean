import Vendor.Whole.Dec25.CircleBox.SpaceWeight

/-!
# The trace of a Trotter product, from above and from below

`sand T N h θ = e^{-hA} e^{-θc} e^{-hA}`, `c` the coupling, `A` the Hamiltonian of `N` uncoupled tables, `H = A + εc`.

* `upper_step`: an eigenvector of `sand (s/2) (sε)` with eigenvalue `μ` has `μ^m ≤ ⟪u, e^{-tH}u⟫ + O(√s)`, `ms = t`, as long as
  `t (1 - μ)/s ≤ L`; the constant is explicit. `upper_sum`: so `∑ μ_j^m ≤ Z + small`, `Z = Tr e^{-tH}`.
* `Slow s ε G`: a symmetric contraction that on the core loses at most `s ⟪F, HF⟫ + O(s²)`. `slow_word`: `X^p e^{-θ₂c} X^p`,
  `X = sand h θ₁`, is `Slow` for `s = 4ph`, whatever `p` is, when the weights add up to `sε`.
* `lower_sum`: for every `δ > 0`, from some `n₀` on, `Tr G^{2^{n+1}} ≥ Z - δ` for **every** `Slow (t/2^{n+1}) ε` operator `G`.

No abstract Trotter theorem is used: the first bound is Jensen's inequality for `e^{-tH}` on the smoothed eigenvectors of the product, the
second is Jensen's inequality for the powers of `G` on functions of the core. New.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.CircleBox

open RH.GravityLaw.ManyPoints MeasureTheory Filter Set Function UpperHalfPlane

open scoped Topology ENNReal ComplexConjugate InnerProductSpace Real

variable {κ : Type*} (T : WaveSystem κ) (N : ℕ) [NeZero N]

/-- `e^{-hA} e^{-θc} e^{-hA}`. -/
def sand {h θ : ℝ} (hh : 0 ≤ h) (hθ : 0 ≤ θ) : HN N →L[ℂ] HN N := heatN T N hh ∘L mulW N hθ ∘L heatN T N hh

theorem sand_apply {h θ : ℝ} (hh : 0 ≤ h) (hθ : 0 ≤ θ) (f : HN N) :
    sand T N hh hθ f = heatN T N hh (mulW N hθ (heatN T N hh f)) := rfl

theorem sand_symm {h θ : ℝ} (hh : 0 ≤ h) (hθ : 0 ≤ θ) (f g : HN N) : ⟪sand T N hh hθ f, g⟫_ℂ = ⟪f, sand T N hh hθ g⟫_ℂ := by
  rw [sand_apply, sand_apply, heatN_symm, mulW_symm, heatN_symm]

theorem norm_sand_le {h θ : ℝ} (hh : 0 ≤ h) (hθ : 0 ≤ θ) (f : HN N) : ‖sand T N hh hθ f‖ ≤ ‖f‖ :=
  (norm_heatN_le T N hh _).trans ((norm_mulW_le hθ _).trans (norm_heatN_le T N hh _))

/-! ## 1. From above -/

section upper

variable {ε : ℝ} (hε : 0 ≤ ε)

theorem quad_diff {Y : HN N →L[ℂ] HN N} (hY : ∀ f, ‖Y f‖ ≤ ‖f‖) {u w : HN N} (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    (⟪w, Y w⟫_ℂ).re ≤ (⟪u, Y u⟫_ℂ).re + 2 * ‖u - w‖ := by
  have e : ⟪w, Y w⟫_ℂ = ⟪u, Y u⟫_ℂ + (⟪w - u, Y w⟫_ℂ + ⟪u, Y (w - u)⟫_ℂ) := by
    rw [map_sub, inner_sub_left, inner_sub_right]; ring
  have h1 : (⟪w - u, Y w⟫_ℂ).re ≤ ‖u - w‖ := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [norm_sub_rev]
    exact mul_le_of_le_one_right (norm_nonneg _) ((hY w).trans hw)
  have h2 : (⟪u, Y (w - u)⟫_ℂ).re ≤ ‖u - w‖ := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [norm_sub_rev u w]
    exact (mul_le_mul hu (hY _) (norm_nonneg _) zero_le_one).trans (one_mul _).le
  rw [e, Complex.add_re, Complex.add_re]
  linarith

/-- The error of `upper_step`. -/
def errU (N : ℕ) (ε t L s : ℝ) : ℝ := s * (L / t + 2 * ε ^ 2 * cD N * L + L ^ 2 / t) + 2 * √(s * (L / t))

/-- The arithmetic of `upper_step`: `W = ‖w‖²`, `qA` the uncoupled energy, `v` the coupling energy, `Yw = ⟪w, e^{-tH}w⟫`. -/
theorem upper_real {s t ε D μ W qA v L Yw : ℝ} (hs : 0 < s) (ht : 0 < t) (hε : 0 ≤ ε) (hD : 0 ≤ D) (hqA0 : 0 ≤ qA) (hv : 0 ≤ v)
    (hδ : s * ε ^ 2 * D ≤ 1 / 2) (h2 : s * qA ≤ 1 - W) (h4 : s * ε * v - (s * ε) ^ 2 * (D * qA) ≤ W - μ) (h5 : μ ≤ W)
    (hL : t * ((1 - μ) / s) ≤ L) (hJ : ∀ q : ℝ, Real.exp (-(t * q)) * (W - t * (qA + ε * v - q * W)) ≤ Yw) :
    Real.exp (-(t * ((1 - μ) / s))) ≤ Yw + s * (L / t + 2 * ε ^ 2 * D * L + L ^ 2 / t) ∧ 1 - W ≤ s * (L / t) := by
  have h2' : 0 ≤ 1 - W := (mul_nonneg hs.le hqA0).trans h2
  have h10 := hJ ((1 - μ) / s)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (1 - μ) / s := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = s * ε ^ 2 * D := ⟨_, rfl⟩
  rw [← hQ] at hL h10 ⊢
  rw [← hδdef] at hδ
  have hsQ : s * Q = 1 - μ := by rw [hQ]; field_simp
  have hQ0 : 0 ≤ Q := by rw [hQ]; exact div_nonneg (by linarith) hs.le
  have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
  have h6 : qA + ε * v - δ * qA ≤ Q := by
    refine le_of_mul_le_mul_left ?_ hs
    rw [hsQ]
    have e1 : (s * ε) ^ 2 * (D * qA) = s * (δ * qA) := by rw [hδdef]; ring
    have e2 : s * (qA + ε * v - δ * qA) = s * qA + s * ε * v - s * (δ * qA) := by ring
    linarith
  have h7 : qA ≤ 2 * Q := by
    have a := mul_nonneg hε hv
    have b := mul_le_mul_of_nonneg_right hδ hqA0
    linarith
  have h8 : qA + ε * v ≤ Q + 2 * δ * Q := by
    have a := mul_le_mul_of_nonneg_left h7 hδ0
    linarith
  have h9 : 1 - s * Q ≤ W := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = s * Q + t * (2 * δ * Q + s * Q ^ 2) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have h11 : 1 - x ≤ W - t * (qA + ε * v - Q * W) := by
    have k1 := mul_le_mul_of_nonneg_left h9 (mul_nonneg ht.le hQ0)
    have k2 := mul_le_mul_of_nonneg_left h8 ht.le
    have e1 : t * (qA + ε * v - Q * W) = t * (qA + ε * v) - t * Q * W := by ring
    have e2 : t * Q * (1 - s * Q) = t * Q - t * (s * Q ^ 2) := by ring
    have e3 : t * (Q + 2 * δ * Q) = t * Q + t * (2 * δ * Q) := by ring
    rw [hx, e1]
    linarith
  have hE0 := Real.exp_pos (-(t * Q))
  have hE1 : Real.exp (-(t * Q)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg ht.le hQ0; linarith)
  have h12 : Real.exp (-(t * Q)) - x ≤ Yw := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left h11 hE0.le).trans h10)
    have := mul_le_of_le_one_left hx0 hE1
    linarith
  have hQL : Q ≤ L / t := by rw [le_div_iff₀ ht]; linarith
  have k1 := mul_le_mul_of_nonneg_left hQL hs.le
  have h16 : x ≤ s * (L / t + 2 * ε ^ 2 * D * L + L ^ 2 / t) := by
    have k2 := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 2 * δ)
    have k3 : t * (s * Q ^ 2) ≤ s * (L ^ 2 / t) := by
      have : t * (s * Q ^ 2) = s * ((t * Q) ^ 2 / t) := by field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg ht.le hQ0) hL 2) ht.le) hs.le
    have k4 : s * (L / t + 2 * ε ^ 2 * D * L + L ^ 2 / t) = s * (L / t) + 2 * δ * L + s * (L ^ 2 / t) := by rw [hδdef]; ring
    rw [hx, k4]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- **One eigenvector of the Trotter product against the coupled evolution.** -/
theorem upper_step {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hδ : s * ε ^ 2 * cD N ≤ 1 / 2) {u : HN N} (hu : ‖u‖ = 1) {μ : ℝ}
    (hμ : (⟪u, sand T N (half_pos hs).le (mul_nonneg hs.le hε) u⟫_ℂ).re = μ) (hμ0 : 0 ≤ μ) {m : ℕ} (hm : m * s = t) {L : ℝ}
    (hL : t * ((1 - μ) / s) ≤ L) : μ ^ m ≤ (⟪u, heatE N T hε ht.le u⟫_ℂ).re + errU N ε t L s := by
  obtain ⟨φ, h1, h2, h3⟩ := exists_smooth N T (half_pos hs) u
  rw [sand_apply, ← heatN_symm, ← h1] at hμ
  rw [← h1, hu, one_pow] at h2 h3
  have h4 := weight_lower (mul_nonneg hs.le hε) φ
  rw [hμ] at h4
  have h5 : μ ≤ ‖embN N φ‖ ^ 2 := by
    rw [← hμ]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq]; exact mul_le_mul_of_nonneg_left (norm_mulW_le _ _) (norm_nonneg _)
  have hqA0 : 0 ≤ ‖φ‖ ^ 2 - ‖embN N φ‖ ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) (embN_contr φ) 2)
  have h2' : s * (‖φ‖ ^ 2 - ‖embN N φ‖ ^ 2) ≤ 1 - ‖embN N φ‖ ^ 2 := by
    have : 2 * (s / 2) = s := by ring
    rwa [this] at h2
  obtain ⟨k1, k2⟩ := upper_real hs ht hε cD_nonneg hqA0 (pot_nonneg φ) hδ h2' h4 h5 hL (jensen N T hε ht.le φ)
  have hw1 : ‖embN N φ‖ ≤ 1 := by
    have : ‖embN N φ‖ ^ 2 ≤ 1 ^ 2 := by have := (mul_nonneg hs.le hqA0).trans h2'; linarith
    exact le_of_sq_le_sq this zero_le_one
  have h13 : μ ^ m ≤ Real.exp (-(t * ((1 - μ) / s))) := by
    have k1 : μ ≤ Real.exp (-(1 - μ)) := by have := Real.add_one_le_exp (-(1 - μ)); linarith
    calc μ ^ m ≤ Real.exp (-(1 - μ)) ^ m := pow_le_pow_left₀ hμ0 k1 m
      _ = _ := by rw [← Real.exp_nat_mul, ← hm]; congr 1; field_simp
  have h14 := quad_diff N (norm_heatE_le N T hε ht.le) hu.le hw1
  have h15 : ‖u - embN N φ‖ ≤ √(s * (L / t)) := Real.le_sqrt_of_sq_le (h3.trans k2)
  unfold errU
  linarith

/-- The trace of `e^{-tH}` bounds its sum over any finite orthonormal family. -/
theorem sum_heatE_le {t : ℝ} (ht : 0 < t) {ι : Type*} {u : ι → HN N} (hu : Orthonormal ℂ u) (J : Finset ι) :
    ∑ j ∈ J, (⟪u j, heatE N T hε ht.le (u j)⟫_ℂ).re ≤ circleZ T ε t N := by
  refine hasSum_le (fun n => ?_) (hasSum_sum fun j _ => hasSum_heatE N T hε ht.le (u j)) (hasSum_circleZ T N hε ht)
  rw [← Finset.mul_sum]
  refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
  have h := hu.sum_inner_products_le ((specE N T hε).e n) (s := J)
  rw [(specE N T hε).e.orthonormal.1 n, one_pow] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h
  rw [HilbertBasis.repr_apply_apply, ← inner_conj_symm, RCLike.norm_conj]

/-- **The trace of the Trotter product from above.** `C₁`, `C₂` bound the traces of the powers `m = 2k` and `k`; `θ` is a cutoff. -/
theorem upper_sum {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hδ : s * ε ^ 2 * cD N ≤ 1 / 2) {ι : Type*} (u : HilbertBasis ι ℂ (HN N)) {μ : ι → ℝ}
    (hμ : ∀ j, sand T N (half_pos hs).le (mul_nonneg hs.le hε) (u j) = (μ j : ℂ) • u j) (hμ0 : ∀ j, 0 ≤ μ j) {k : ℕ}
    (hm : (2 * k : ℕ) * s = t) {Z₁ Z₂ C₁ C₂ : ℝ} (h1 : HasSum (fun j => μ j ^ (2 * k)) Z₁) (h2 : HasSum (fun j => μ j ^ k) Z₂)
    (hC₁ : Z₁ ≤ C₁) (hC₂ : Z₂ ≤ C₂) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    Z₁ ≤ circleZ T ε t N + C₁ / θ ^ 2 * errU N ε t (-(2 * Real.log θ)) s + θ * C₂ := by
  classical
  have hlog : Real.log θ ≤ 0 := Real.log_nonpos hθ.le hθ1
  set L := -(2 * Real.log θ) with hLdef
  have hL0 : 0 ≤ L := by rw [hLdef]; linarith
  have herr : 0 ≤ errU N ε t L s := by have := cD_nonneg (N := N); unfold errU; positivity
  refine h1.tsum_eq ▸ h1.summable.tsum_le_of_sum_le fun J => ?_
  set B := J.filter fun j => θ ^ 2 ≤ μ j ^ (2 * k) with hB
  have hpow : ∀ j, 0 ≤ μ j ^ (2 * k) := fun j => pow_nonneg (hμ0 j) _
  have hcard : (B.card : ℝ) ≤ C₁ / θ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ ((sum_le_hasSum B (fun j _ => hpow j) h1).trans hC₁)
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun j hj => (Finset.mem_filter.1 hj).2
  have hbig : ∑ j ∈ B, μ j ^ (2 * k) ≤ circleZ T ε t N + C₁ / θ ^ 2 * errU N ε t L s := by
    have k1 : ∀ j ∈ B, μ j ^ (2 * k) ≤ (⟪u j, heatE N T hε ht.le (u j)⟫_ℂ).re + errU N ε t L s := fun j hj => by
      have hj2 := (Finset.mem_filter.1 hj).2
      have hr : (⟪u j, sand T N (half_pos hs).le (mul_nonneg hs.le hε) (u j)⟫_ℂ).re = μ j := by
        rw [hμ, inner_smul_right, orthonormal_iff_ite.1 u.orthonormal, if_pos rfl, mul_one, Complex.ofReal_re]
      refine upper_step T N hε hs ht hδ (u.orthonormal.1 j) hr (hμ0 j) hm ?_
      -- `θ² ≤ μ^m ≤ e^{-t(1-μ)/s}`
      have k2 : μ j ≤ Real.exp (-(1 - μ j)) := by have := Real.add_one_le_exp (-(1 - μ j)); linarith
      have k3 := hj2.trans (pow_le_pow_left₀ (hμ0 j) k2 (2 * k))
      rw [← Real.exp_nat_mul] at k3
      have k4 := Real.log_le_log (by positivity) k3
      rw [Real.log_exp, Real.log_pow] at k4
      have k5 : t * ((1 - μ j) / s) = (2 * k : ℕ) * (1 - μ j) := by rw [← hm]; field_simp
      rw [k5, hLdef]
      push_cast at k4 ⊢
      linarith
    refine (Finset.sum_le_sum k1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    exact add_le_add (sum_heatE_le T N hε ht u.orthonormal B) (mul_le_mul_of_nonneg_right hcard herr)
  have hsmall : ∑ j ∈ J.filter (fun j => ¬θ ^ 2 ≤ μ j ^ (2 * k)), μ j ^ (2 * k) ≤ θ * C₂ := by
    refine (Finset.sum_le_sum (g := fun j => θ * μ j ^ k) fun j hj => ?_).trans ?_
    · have k1 := not_le.1 (Finset.mem_filter.1 hj).2
      rw [mul_comm 2 k, pow_mul] at k1 ⊢
      have k2 := pow_nonneg (hμ0 j) k
      have k3 : μ j ^ k ≤ θ := le_of_sq_le_sq k1.le hθ.le
      nlinarith
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((sum_le_hasSum _ (fun j _ => pow_nonneg (hμ0 j) k) h2).trans hC₂) hθ.le
  rw [← Finset.sum_filter_add_sum_filter_not J fun j => θ ^ 2 ≤ μ j ^ (2 * k)]
  linarith

theorem errU_tendsto (t L : ℝ) : Tendsto (errU N ε t L) (𝓝 0) (𝓝 0) := by
  have h : Continuous (errU N ε t L) := by unfold errU; fun_prop
  have := h.tendsto 0
  rwa [show errU N ε t L 0 = 0 by simp [errU]] at this

end upper

/-! ## 2. From below -/

section lower

variable {ε : ℝ} (hε : 0 ≤ ε)

/-- **A symmetric contraction that loses at most `s ⟪F, HF⟫ + O(s²)` on the core.** -/
structure Slow (s ε : ℝ) (G : HN N →L[ℂ] HN N) : Prop where
  symm : ∀ f g, ⟪G f, g⟫_ℂ = ⟪f, G g⟫_ℂ
  contr : ∀ f, ‖G f‖ ≤ ‖f‖
  core : ∀ F : Core N, ‖cv none F‖ ^ 2 - (⟪cv none F, G (cv none F)⟫_ℂ).re ≤
    s * enQ N ε (toQ F) + s ^ 2 * (‖lapC N F‖ + ε * ‖potC F‖) ^ 2

/-- A contraction `X` with adjoint `X'` that moves `v` by at most `c` and loses at most `a + c²` on it. -/
structure Gd (v : HN N) (X X' : HN N →L[ℂ] HN N) (a c : ℝ) : Prop where
  contr : ∀ f, ‖X f‖ ≤ ‖f‖
  contr' : ∀ f, ‖X' f‖ ≤ ‖f‖
  adj : ∀ f g, ⟪X' f, g⟫_ℂ = ⟪f, X g⟫_ℂ
  move : ‖v - X v‖ ≤ c
  move' : ‖v - X' v‖ ≤ c
  loss : (⟪v, v - X v⟫_ℂ).re ≤ a + c ^ 2

variable {N}

theorem Gd.mul {v : HN N} {X X' Y Y' : HN N →L[ℂ] HN N} {a b c d : ℝ} (h : Gd N v X X' a c) (h' : Gd N v Y Y' b d) :
    Gd N v (X * Y) (Y' * X') (a + b) (c + d) where
  contr f := (h.contr _).trans (h'.contr f)
  contr' f := (h'.contr' _).trans (h.contr' f)
  adj f g := (h'.adj _ _).trans (h.adj _ _)
  move := by
    have e : v - (X * Y) v = (v - X v) + X (v - Y v) := by rw [map_sub, mul_apply_eq_comp]; abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add h.move ((h.contr _).trans h'.move))
  move' := by
    have e : v - (Y' * X') v = (v - Y' v) + Y' (v - X' v) := by rw [map_sub, mul_apply_eq_comp]; abel
    rw [e, add_comm c d]
    exact (norm_add_le _ _).trans (add_le_add h'.move' ((h'.contr' _).trans h.move'))
  loss := by
    have e : ⟪v, v - (X * Y) v⟫_ℂ = ⟪v, v - X v⟫_ℂ + ⟪v, v - Y v⟫_ℂ - ⟪v - X' v, v - Y v⟫_ℂ := by
      have e1 : v - (X * Y) v = (v - X v) + X (v - Y v) := by rw [map_sub, mul_apply_eq_comp]; abel
      rw [e1, inner_add_right, ← h.adj, inner_sub_left v (X' v)]
      ring
    have h1 : -(⟪v - X' v, v - Y v⟫_ℂ).re ≤ c * d := by
      refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_))
      exact mul_le_mul h.move' h'.move (norm_nonneg _) ((norm_nonneg _).trans h.move')
    have hc := (norm_nonneg _).trans h.move
    have hd := (norm_nonneg _).trans h'.move
    rw [e, Complex.sub_re, Complex.add_re]
    nlinarith [h.loss, h'.loss, mul_nonneg hc hd]

theorem Gd.pow {v : HN N} {X : HN N →L[ℂ] HN N} {a c : ℝ} (h : Gd N v X X a c) (p : ℕ) : Gd N v (X ^ p) (X ^ p) (p * a) (p * c) := by
  induction p with
  | zero =>
    refine ⟨fun f => by simp, fun f => by simp, fun f g => by simp, by simp, by simp, by simp⟩
  | succ p ih =>
    have := ih.mul h
    rw [← pow_succ, ← pow_succ'] at this
    push_cast
    convert this using 1 <;> ring

variable (N)

theorem gd_heat {h : ℝ} (hh : 0 ≤ h) (F : Core N) : Gd N (cv none F) (heatN T N hh) (heatN T N hh)
    (h * (‖toQ F‖ ^ 2 - ‖embN N (toQ F)‖ ^ 2)) (h * ‖lapC N F‖) :=
  ⟨norm_heatN_le T N hh, norm_heatN_le T N hh, heatN_symm T N hh, (core_heat N T hh F).1, (core_heat N T hh F).1,
    (core_heat N T hh F).2.trans (le_add_of_nonneg_right (sq_nonneg _))⟩

omit [NeZero N] in
theorem gd_weight {θ : ℝ} (hθ : 0 ≤ θ) (F : Core N) : Gd N (cv none F) (mulW N hθ) (mulW N hθ) (θ * pot (toQ F)) (θ * ‖potC F‖) :=
  ⟨norm_mulW_le hθ, norm_mulW_le hθ, mulW_symm hθ, (core_weight hθ F).1, (core_weight hθ F).1,
    (core_weight hθ F).2.trans (le_add_of_nonneg_right (sq_nonneg _))⟩

/-- **A word in short evolutions and weights is slow**: `X^p e^{-θ₂ c} X^p`, `X = e^{-hA} e^{-θ₁ c} e^{-hA}`. -/
theorem slow_word {h θ₁ θ₂ s ε : ℝ} (hh : 0 ≤ h) (h1 : 0 ≤ θ₁) (h2 : 0 ≤ θ₂) (p : ℕ) (hs : 4 * p * h = s) (hθ : 2 * p * θ₁ + θ₂ = s * ε) :
    Slow N s ε (sand T N hh h1 ^ p * mulW N h2 * sand T N hh h1 ^ p) := by
  have hX : ∀ F : Core N, Gd N (cv none F) (sand T N hh h1) (sand T N hh h1) _ _ := fun F =>
    (gd_heat T N hh F).mul ((gd_weight N h1 F).mul (gd_heat T N hh F))
  have hG : ∀ F : Core N, Gd N (cv none F) (sand T N hh h1 ^ p * mulW N h2 * sand T N hh h1 ^ p)
      (sand T N hh h1 ^ p * (mulW N h2 * sand T N hh h1 ^ p)) _ _ := fun F => (((hX F).pow p).mul (gd_weight N h2 F)).mul ((hX F).pow p)
  refine ⟨fun f g => ?_, (hG 0).contr, fun F => ?_⟩
  · have := (hG 0).adj f g
    rwa [← mul_assoc] at this
  · have h3 := (hG F).loss
    have e1 : (⟪cv none F, cv none F⟫_ℂ).re = ‖cv none F‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [inner_sub_right, Complex.sub_re, e1] at h3
    refine h3.trans (le_of_eq ?_)
    unfold enQ
    set A := ‖toQ F‖ ^ 2 - ‖embN N (toQ F)‖ ^ 2
    set P := pot (toQ F)
    set a := ‖lapC N F‖
    set b := ‖potC F‖
    have e2 : ↑p * (h * A + (θ₁ * P + h * A)) + θ₂ * P + ↑p * (h * A + (θ₁ * P + h * A)) = s * (A + ε * P) := by
      linear_combination A * hs + P * hθ
    have e3 : ↑p * (h * a + (θ₁ * b + h * a)) + θ₂ * b + ↑p * (h * a + (θ₁ * b + h * a)) = s * (a + ε * b) := by
      linear_combination a * hs + b * hθ
    rw [e2, e3]
    ring

/-- Jensen's inequality for the powers `2^k` of a symmetric operator. -/
theorem pow_lower {G : HN N →L[ℂ] HN N} (hs : ∀ f g, ⟪G f, g⟫_ℂ = ⟪f, G g⟫_ℂ) {v : HN N} (hv : v ≠ 0) {x : ℝ} (hx : 0 ≤ x)
    (h : x * ‖v‖ ^ 2 ≤ (⟪v, G v⟫_ℂ).re) (n : ℕ) : x ^ 2 ^ (n + 1) * ‖v‖ ^ 2 ≤ ‖(G ^ 2 ^ n) v‖ ^ 2 := by
  have hsp : ∀ (m : ℕ) f g, ⟪(G ^ m) f, g⟫_ℂ = ⟪f, (G ^ m) g⟫_ℂ := fun m => by
    induction m with
    | zero => intro f g; simp
    | succ m ih => intro f g; rw [pow_succ, mul_apply_eq_comp, ih, hs, ← mul_apply_eq_comp, ← pow_succ', pow_succ]
  have hv0 : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 hv; positivity
  have key : ∀ k : ℕ, x ^ 2 ^ k * ‖v‖ ^ 2 ≤ (⟪v, (G ^ 2 ^ k) v⟫_ℂ).re ∧ x ^ 2 ^ (k + 1) * ‖v‖ ^ 2 ≤ ‖(G ^ 2 ^ k) v‖ ^ 2 := fun k => by
    have step : ∀ k : ℕ, x ^ 2 ^ k * ‖v‖ ^ 2 ≤ (⟪v, (G ^ 2 ^ k) v⟫_ℂ).re → x ^ 2 ^ (k + 1) * ‖v‖ ^ 2 ≤ ‖(G ^ 2 ^ k) v‖ ^ 2 := fun k hk => by
      have h1 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) v ((G ^ 2 ^ k) v))
      have h2 := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hx _) hv0.le) (hk.trans h1) 2
      refine le_of_mul_le_mul_right ?_ hv0
      calc x ^ 2 ^ (k + 1) * ‖v‖ ^ 2 * ‖v‖ ^ 2 = (x ^ 2 ^ k * ‖v‖ ^ 2) ^ 2 := by rw [pow_succ 2 k, pow_mul]; ring
        _ ≤ (‖v‖ * ‖(G ^ 2 ^ k) v‖) ^ 2 := h2
        _ = _ := by ring
    induction k with
    | zero =>
      have h0 : x ^ 2 ^ 0 * ‖v‖ ^ 2 ≤ (⟪v, (G ^ 2 ^ 0) v⟫_ℂ).re := by simpa using h
      exact ⟨h0, step 0 h0⟩
    | succ k ih =>
      have h1 : x ^ 2 ^ (k + 1) * ‖v‖ ^ 2 ≤ (⟪v, (G ^ 2 ^ (k + 1)) v⟫_ℂ).re := by
        have e : (⟪v, (G ^ 2 ^ (k + 1)) v⟫_ℂ).re = ‖(G ^ 2 ^ k) v‖ ^ 2 := by
          rw [pow_succ 2 k, mul_two, pow_add, mul_apply_eq_comp, ← hsp]
          exact inner_self_eq_norm_sq (𝕜 := ℂ) _
        rw [e]; exact ih.2
      exact ⟨h1, step (k + 1) h1⟩
  exact (key n).2

theorem enQ_φ (n : ℕ) : enQ N ε ((specE N T hε).φ n) = lamN T N n ε := by
  have h1 := enQ_eq (ε := ε) N ((specE N T hε).φ n)
  have h2 : embN N ((specE N T hε).φ n) = (specE N T hε).e n := (specE N T hε).emb_φ n
  rw [(specE N T hε).inner_φ, if_pos rfl, h2, (specE N T hε).e.orthonormal.1 n, specE_lam] at h1
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, one_pow] at h1
  linarith

theorem continuous_enQ : Continuous (enQ N ε) := by
  have h1 : Continuous fun u : QN N => pot u := by
    unfold pot
    exact Complex.continuous_re.comp (continuous_id.inner (coupOp N).continuous)
  unfold enQ
  exact ((continuous_norm.pow 2).sub ((embN N).continuous.norm.pow 2)).add (continuous_const.mul h1)

/-- **One eigenvector of the coupled Hamiltonian, from below**, uniformly over the slow operators. -/
theorem lower_step {t : ℝ} (ht : 0 < t) (j : ℕ) {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G, Slow N (t / 2 ^ (n + 1)) ε G →
    Real.exp (-(t * lamN T N j ε)) - η ≤ ‖(G ^ 2 ^ n) ((specE N T hε).e j)‖ ^ 2 := by
  set h := (specE N T hε).e j with hh
  set φ := (specE N T hε).φ j with hφ
  have hemb : embN N φ = h := (specE N T hε).emb_φ j
  have hh1 : ‖h‖ = 1 := (specE N T hε).e.orthonormal.1 j
  let Φ : QN N → ℝ := fun u => √(‖embN N u‖ ^ 2 * Real.exp (-(t * (enQ N ε u / ‖embN N u‖ ^ 2)))) - ‖h - embN N u‖
  have hc2 : Continuous fun u : QN N => ‖embN N u‖ ^ 2 := (embN N).continuous.norm.pow 2
  have hΦc : ContinuousAt Φ φ := by
    have h0 : ‖embN N φ‖ ^ 2 ≠ 0 := by rw [hemb, hh1]; norm_num
    refine ContinuousAt.sub ?_ (continuous_const.sub (embN N).continuous).norm.continuousAt
    refine Real.continuous_sqrt.continuousAt.comp (hc2.continuousAt.mul (Real.continuous_exp.continuousAt.comp ?_))
    exact (continuousAt_const.mul ((continuous_enQ N).continuousAt.div hc2.continuousAt h0)).neg
  set E := Real.exp (-(t * lamN T N j ε)) with hE
  have hΦφ : Φ φ = √E := by
    show √(‖embN N φ‖ ^ 2 * Real.exp (-(t * (enQ N ε φ / ‖embN N φ‖ ^ 2)))) - ‖h - embN N φ‖ = _
    rw [hemb, hh1, hφ, enQ_φ, sub_self, norm_zero]; simp [hE]
  have hev1 : ∀ᶠ u in 𝓝 φ, √E - η / 4 < Φ u := hΦc.eventually (lt_mem_nhds (by rw [hΦφ]; linarith))
  have hev2 : ∀ᶠ u in 𝓝 φ, 0 < ‖embN N u‖ ^ 2 := hc2.continuousAt.eventually (lt_mem_nhds (by
    show 0 < ‖embN N φ‖ ^ 2
    rw [hemb, hh1]; norm_num))
  obtain ⟨U, hU, hUo, hUφ⟩ := mem_nhds_iff.1 (hev1.and hev2)
  obtain ⟨F, hF⟩ := (dense_toQ (N := N)).exists_mem_open hUo ⟨φ, hUφ⟩
  obtain ⟨hF1, hF2⟩ : √E - η / 4 < Φ (toQ F) ∧ 0 < ‖embN N (toQ F)‖ ^ 2 := hU hF
  set v := cv none F with hv
  have hev : embN N (toQ F) = v := rfl
  rw [hev] at hF2
  set q := enQ N ε (toQ F) / ‖v‖ ^ 2 with hq
  set C := (‖lapC N F‖ + ε * ‖potC F‖) ^ 2 / ‖v‖ ^ 2 with hC
  -- the powers of the Rayleigh quotient tend to the exponential
  let g : ℕ → ℝ := fun m => -(t / m * q + (t / m) ^ 2 * C)
  have hg : Tendsto (fun m : ℕ => (m : ℝ) * g m) atTop (𝓝 (-(t * q))) := by
    have h1 : Tendsto (fun m : ℕ => -(t * q + t ^ 2 * C * (1 / (m : ℝ)))) atTop (𝓝 (-(t * q + t ^ 2 * C * 0))) :=
      (tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat.const_mul _)).neg
    rw [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [g]
    field_simp
  have hg0 : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => t / (m : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat t
    have := ((h1.mul_const q).add ((h1.pow 2).mul_const C)).neg
    rwa [zero_mul, zero_pow two_ne_zero, zero_mul, add_zero, neg_zero] at this
  have hpow := Real.tendsto_one_add_pow_exp_of_tendsto hg
  have h2n : Tendsto (fun n : ℕ => 2 ^ (n + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : 1 < 2)).comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun n : ℕ => √((1 + g (2 ^ (n + 1))) ^ 2 ^ (n + 1) * ‖v‖ ^ 2)) atTop (𝓝 √(Real.exp (-(t * q)) * ‖v‖ ^ 2)) :=
    (Real.continuous_sqrt.tendsto _).comp ((hpow.comp h2n).mul_const _)
  have hF1' : √E - η / 4 < √(Real.exp (-(t * q)) * ‖v‖ ^ 2) - ‖h - v‖ := by rw [mul_comm (Real.exp _)]; exact hF1
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hlim.eventually (lt_mem_nhds (sub_lt_self _ (by linarith : 0 < η / 4)))).and
    ((hg0.comp h2n).eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))))
  refine ⟨n₀, fun n hn G hG => ?_⟩
  obtain ⟨k1, k2⟩ := hn₀ n hn
  have hv0 : v ≠ 0 := fun h0 => by rw [h0] at hF2; simp at hF2
  have hx : 0 ≤ 1 + g (2 ^ (n + 1)) := by
    have : -1 < g (2 ^ (n + 1)) := k2
    linarith
  have hr : (1 + g (2 ^ (n + 1))) * ‖v‖ ^ 2 ≤ (⟪v, G v⟫_ℂ).re := by
    have h1 := hG.core F
    rw [← hv] at h1
    have e1 : enQ N ε (toQ F) = q * ‖v‖ ^ 2 := by rw [hq]; field_simp
    have e2 : (‖lapC N F‖ + ε * ‖potC F‖) ^ 2 = C * ‖v‖ ^ 2 := by rw [hC]; field_simp
    rw [e1, e2] at h1
    simp only [g]
    push_cast
    linarith
  have h3 := pow_lower N hG.symm hv0 hx hr n
  have h4 : √((1 + g (2 ^ (n + 1))) ^ 2 ^ (n + 1) * ‖v‖ ^ 2) ≤ ‖(G ^ 2 ^ n) v‖ := Real.sqrt_le_iff.2 ⟨norm_nonneg _, h3⟩
  have hcontr : ∀ (m : ℕ) f, ‖(G ^ m) f‖ ≤ ‖f‖ := fun m => by
    induction m with
    | zero => intro f; simp
    | succ m ih => intro f; rw [pow_succ, mul_apply_eq_comp]; exact (ih _).trans (hG.contr f)
  have h5 : ‖(G ^ 2 ^ n) v‖ - ‖h - v‖ ≤ ‖(G ^ 2 ^ n) h‖ := by
    have h6 := norm_sub_norm_le ((G ^ 2 ^ n) v) ((G ^ 2 ^ n) h)
    rw [← map_sub] at h6
    have h7 := h6.trans (hcontr _ _)
    rw [norm_sub_rev] at h7
    linarith
  have h8 : √E - η / 2 ≤ ‖(G ^ 2 ^ n) h‖ := by linarith
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg ht.le (lamE_nonneg N T hε j); linarith)
  have hE2 : √E ^ 2 = E := Real.sq_sqrt (Real.exp_pos _).le
  have hE3 : √E ≤ 1 := Real.sqrt_le_one.2 hE1
  have hE4 := Real.sqrt_nonneg E
  by_cases hc : 0 ≤ √E - η / 2
  · have := pow_le_pow_left₀ hc h8 2
    nlinarith
  · push Not at hc
    nlinarith [sq_nonneg ‖(G ^ 2 ^ n) h‖]

/-- **The trace of the powers of a slow operator from below**, uniformly. -/
theorem lower_sum {t : ℝ} (ht : 0 < t) {δ : ℝ} (hδ : 0 < δ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G, Slow N (t / 2 ^ (n + 1)) ε G → ∀ Z : ℝ,
    HasSum (fun i => ‖(G ^ 2 ^ n) ((specE N T hε).e i)‖ ^ 2) Z → circleZ T ε t N - δ ≤ Z := by
  have hS := hasSum_circleZ T N hε ht
  obtain ⟨J, hJ⟩ := (hS.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hδ)))).exists
  have hη : 0 < δ / (2 * (J.card + 1)) := by positivity
  choose n₀ hn₀ using fun j => lower_step T N hε ht j hη
  refine ⟨J.sup n₀, fun n hn G hG Z hZ => ?_⟩
  have h1 := sum_le_hasSum J (fun i _ => by positivity) hZ
  have h2 : ∑ j ∈ J, (Real.exp (-(t * lamN T N j ε)) - δ / (2 * (J.card + 1))) ≤ ∑ j ∈ J, ‖(G ^ 2 ^ n) ((specE N T hε).e j)‖ ^ 2 :=
    Finset.sum_le_sum fun j hj => hn₀ j n ((Finset.le_sup hj).trans hn) G hG
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h2
  have h3 : (J.card : ℝ) * (δ / (2 * (J.card + 1))) ≤ δ / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) J.card]
  linarith

end lower

end RH.GravityLaw.CircleBox

#print axioms RH.GravityLaw.CircleBox.upper_sum
#print axioms RH.GravityLaw.CircleBox.slow_word
#print axioms RH.GravityLaw.CircleBox.lower_sum
