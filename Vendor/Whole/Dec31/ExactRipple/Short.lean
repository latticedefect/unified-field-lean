import Vendor.Whole.Dec31.ExactRipple.Escape
import Vendor.Whole.Dec31.ExactRipple.Moving

/-!
# The shortest ripples: each point of the lattice against its neighbours

`Exist.lean` has ripples that are long next to the spacing of the lattice. Here they are as short as it can carry: `shortC n j = cos(φ j)` with `φ = 2π ⌊(n + 1)/2⌋/(n + 1)`, which tends to `π`; for an even number of points it is `(−1)^j`.

* `shortC_next`: the two neighbours of a point move against it; `shortC_sum`: the mean square over the points is at least one half.
* **`exists_short_lattice`**: on the line of a still universe the classical lattice is linear, so there is an exact lattice solution with such velocities, of any energy `A`. It is no approximation of a smooth wave.
* **`fol_short`**: packets that follow it, with the energy `A`, the momenta of that solution, and the bounds of the tree's packets.
The states that follow the still universe with these ripples are in `ShortExist.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate

universe u

/-! ## 1. The shortest wave -/

/-- The phase from one point to the next. -/
def shortφ (n : ℕ) : ℝ := 2 * Real.pi * ((n + 1) / 2 : ℕ) / ((n : ℝ) + 1)

/-- The profile of the shortest ripple. -/
def shortC (n : ℕ) (j : Fin (n + 1)) : ℝ := Real.cos (shortφ n * (j : ℕ))

theorem shortC_le (n : ℕ) (j : Fin (n + 1)) : |shortC n j| ≤ 1 := Real.abs_cos_le_one _

theorem shortφ_cos {n : ℕ} (hn : 1 ≤ n) : Real.cos (shortφ n) ≤ -(1 / 2) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = (n + 1) / 2 := ⟨_, rfl⟩
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : 2 * k ≤ n + 1 := by omega
  have h2 : 3 * (n + 1) ≤ 6 * k + (n + 1) := by omega
  have h1' : 2 * (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast h1
  have h2' : 3 * ((n : ℝ) + 1) ≤ 6 * (k : ℝ) + ((n : ℝ) + 1) := by exact_mod_cast h2
  have hpi := Real.pi_pos
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ, ψ = Real.pi - shortφ n := ⟨_, rfl⟩
  have e : ψ = Real.pi * (((n : ℝ) + 1 - 2 * k) / ((n : ℝ) + 1)) := by rw [hψ, shortφ, ← hk]; field_simp
  have h3 : 0 ≤ ψ := by rw [e]; exact mul_nonneg hpi.le (div_nonneg (by linarith) hm.le)
  have h4 : ψ ≤ Real.pi / 3 := by
    rw [e, div_eq_mul_one_div Real.pi 3]
    exact mul_le_mul_of_nonneg_left (by rw [div_le_div_iff₀ hm (by norm_num)]; linarith) hpi.le
  have h5 : Real.cos (Real.pi / 3) ≤ Real.cos ψ := Real.cos_le_cos_of_nonneg_of_le_pi h3 (by linarith) h4
  rw [Real.cos_pi_div_three] at h5
  have h6 : shortφ n = Real.pi - ψ := by rw [hψ]; ring
  rw [h6, Real.cos_pi_sub]; linarith

/-- The wave as a complex number, once round the lattice. -/
theorem short_per (n : ℕ) : Function.Periodic (fun x : ℝ => Complex.exp (((shortφ n * x : ℝ) : ℂ) * Complex.I)) ((n : ℝ) + 1) := fun x => by
  have hm : ((n : ℝ) + 1) ≠ 0 := by positivity
  have e : ((shortφ n * (x + ((n : ℝ) + 1)) : ℝ) : ℂ) * Complex.I = ((shortφ n * x : ℝ) : ℂ) * Complex.I + (((n + 1) / 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have h1 : shortφ n * (x + ((n : ℝ) + 1)) = shortφ n * x + 2 * Real.pi * ((n + 1) / 2 : ℕ) := by rw [mul_add, shortφ]; field_simp
    rw [h1]; push_cast; ring
  simp only [e, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- **Each point moves against its two neighbours.** -/
theorem shortC_next (n : ℕ) (j : Fin (n + 1)) : shortC n (finRotate (n + 1) j) + shortC n ((finRotate (n + 1)).symm j) = 2 * Real.cos (shortφ n) * shortC n j := by
  have hm : ((n : ℝ) + 1) ≠ 0 := by positivity
  have nx : ∀ i : Fin (n + 1), Complex.exp (((shortφ n * ((finRotate (n + 1) i : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) = Complex.exp (((shortφ n * ((i : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * Complex.exp (((shortφ n : ℝ) : ℂ) * Complex.I) := fun i => by
    have h1 := per_next (short_per n) i
    rw [div_self hm, mul_one, mul_one] at h1
    rw [h1, ← Complex.exp_add]; congr 1; push_cast; ring
  have h1 := nx j
  have h2 := nx ((finRotate (n + 1)).symm j)
  rw [Equiv.apply_symm_apply] at h2
  have h3 : Complex.exp (((shortφ n * (((finRotate (n + 1)).symm j : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) = Complex.exp (((shortφ n * ((j : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * Complex.exp (((-shortφ n : ℝ) : ℂ) * Complex.I) := by
    rw [h2, mul_assoc, ← Complex.exp_add]
    have : ((shortφ n : ℝ) : ℂ) * Complex.I + ((-shortφ n : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [this, Complex.exp_zero, mul_one]
  have r1 := congrArg Complex.re h1
  have r3 := congrArg Complex.re h3
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at r1 r3
  rw [shortC, shortC, shortC, r1, r3, Real.cos_add, Real.cos_add, Real.cos_neg, Real.sin_neg]; ring

/-- **The mean square of the profile is at least one half.** -/
theorem shortC_sum (n : ℕ) : ((n : ℝ) + 1) / 2 ≤ ∑ j : Fin (n + 1), shortC n j ^ 2 := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, ζ = Complex.exp (((2 * shortφ n : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
  have hm : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h1 : ζ ^ (n + 1) = 1 := by
    rw [hζ, ← Complex.exp_nat_mul]
    have e : ((n + 1 : ℕ) : ℂ) * (((2 * shortφ n : ℝ) : ℂ) * Complex.I) = ((2 * ((n + 1) / 2) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have h2 : ((n : ℝ) + 1) * (2 * shortφ n) = 2 * ((n + 1) / 2 : ℕ) * (2 * Real.pi) := by rw [shortφ]; field_simp
      have h3 := congrArg (fun x : ℝ => (x : ℂ)) h2
      push_cast at h3 ⊢
      linear_combination Complex.I * h3
    rw [e, Complex.exp_nat_mul_two_pi_mul_I]
  have h2 : 0 ≤ (∑ j ∈ Finset.range (n + 1), ζ ^ j).re := by
    by_cases h3 : ζ = 1
    · rw [h3]; simp; positivity
    · have h4 := mul_geom_sum ζ (n + 1)
      rw [h1, sub_self] at h4
      rw [(mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 h3), Complex.zero_re]
  have h3 : ∀ j : ℕ, (ζ ^ j).re = Real.cos (2 * (shortφ n * j)) := fun j => by
    rw [hζ, ← Complex.exp_nat_mul, show (j : ℂ) * (((2 * shortφ n : ℝ) : ℂ) * Complex.I) = ((2 * (shortφ n * j) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  rw [Complex.re_sum, ← Fin.sum_univ_eq_sum_range (fun j => (ζ ^ j).re)] at h2
  have h4 : ∀ j : Fin (n + 1), shortC n j ^ 2 = 1 / 2 + 1 / 2 * (ζ ^ (j : ℕ)).re := fun j => by
    rw [h3, Real.cos_two_mul, shortC]; ring
  rw [Finset.sum_congr rfl fun j _ => h4 j, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

/-! ## 2. The lattice on one line -/

/-- The point `1/4 + i e^P`. -/
def quart (P : ℝ) : ℍ := ⟨⟨1 / 4, Real.exp P⟩, Real.exp_pos P⟩

theorem quart_re (P : ℝ) : (quart P).re = 1 / 4 := rfl
theorem quart_im (P : ℝ) : (quart P).im = Real.exp P := rfl

theorem gx_quart (φ ψ : ℝ) : gx (quart φ) (quart ψ) = 0 := by
  have h := grad_fst_x (coe_mem_upp (quart φ) (quart ψ))
  simp only [coe_im, coe_re, quart_re] at h
  rw [gx, h]; simp

theorem cc_quart (φ ψ : ℝ) : cc ((quart φ : ℂ), (quart ψ : ℂ)) = cc ((vert φ : ℂ), (vert ψ : ℂ)) := by
  rw [cc_coe, cc_coe, cosh_dist', cosh_dist', quart_re, quart_re, quart_im, quart_im, vert_re, vert_re, vert_im, vert_im, sub_self, sub_self]

theorem gy_quart (φ ψ : ℝ) : gy (quart φ) (quart ψ) = 2 * (φ - ψ) := by
  have h := grad_fst_y (coe_mem_upp (quart φ) (quart ψ))
  have h' := grad_fst_y (coe_mem_upp (vert φ) (vert ψ))
  rw [← gy_vert φ ψ]
  refine Eq.trans h (Eq.trans ?_ h'.symm)
  rw [cc_quart]
  simp only [coe_im, quart_im, vert_im]

section growth
variable {κ a α : ℝ} {f g : ℝ → ℝ} (hf : ∀ t, a - 1 < t → HasDerivAt f (g t) t ∧ HasDerivAt g (-(κ ^ 2 * Real.exp (-2 * t)) * f t) t)
include hf

/-- The height and the speed of a mode on both sides of the time `a`. -/
theorem mode_both (hκ : 0 < κ) (hα : 0 ≤ α) (h0 : f a = 0) (h1 : g a = α) {t τ : ℝ} (ht : a - 1 / 4 ≤ t) (htτ : t ≤ τ) (haτ : a ≤ τ) : |f t| ≤ α * Real.exp τ / κ ∧ |g t| ≤ 3 * α := by
  have abs_of_sq : ∀ {x y : ℝ}, 0 ≤ y → x ^ 2 ≤ y ^ 2 → |x| ≤ y := fun {x y} hy h => by rw [← abs_of_nonneg hy]; exact sq_le_sq.1 h
  have hex : ∀ s : ℝ, Real.exp (-2 * s) * Real.exp s ^ 2 = 1 := fun s => by rw [← Real.exp_nat_mul, ← Real.exp_add]; simp
  rcases le_total a t with h | h
  · constructor
    · have := mode_small hf hκ h0 h1 h
      rw [abs_of_nonneg hα] at this
      exact this.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 htτ) hα) hκ.le)
    · have hd : ∀ s ∈ Icc a t, HasDerivAt (fun s => g s ^ 2 + κ ^ 2 * Real.exp (-2 * s) * f s ^ 2) (-2 * (κ ^ 2 * Real.exp (-2 * s) * f s ^ 2)) s := fun s hs => by
        obtain ⟨d1, d2⟩ := hf s (by linarith [hs.1])
        have d3 : HasDerivAt (fun s : ℝ => κ ^ 2 * Real.exp (-2 * s)) (κ ^ 2 * (Real.exp (-2 * s) * -2)) s := by simpa using (((hasDerivAt_id s).const_mul (-2)).exp).const_mul (κ ^ 2)
        refine ((d2.fun_pow 2).fun_add (d3.fun_mul (d1.fun_pow 2))).congr_deriv ?_
        push_cast; ring
      have hm : AntitoneOn (fun s => g s ^ 2 + κ ^ 2 * Real.exp (-2 * s) * f s ^ 2) (Icc a t) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (fun s hs => (hd s hs).continuousAt.continuousWithinAt) (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) fun s _ => by
          have : 0 ≤ κ ^ 2 * Real.exp (-2 * s) * f s ^ 2 := by positivity
          linarith
      have h2 := hm (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
      simp only [h0, h1] at h2
      refine (abs_of_sq hα ?_).trans (by linarith)
      have : 0 ≤ κ ^ 2 * Real.exp (-2 * t) * f t ^ 2 := by positivity
      nlinarith
  · have hd : ∀ s ∈ Icc t a, HasDerivAt (fun s => (Real.exp s * g s) ^ 2 + κ ^ 2 * f s ^ 2) (2 * (Real.exp s * g s) ^ 2) s := fun s hs => by
      obtain ⟨d1, d2⟩ := hf s (by linarith [hs.1])
      refine ((((Real.hasDerivAt_exp s).fun_mul d2).fun_pow 2).fun_add ((d1.fun_pow 2).const_mul (κ ^ 2))).congr_deriv ?_
      have := hex s
      push_cast
      linear_combination -2 * κ ^ 2 * g s * f s * this
    have hm : MonotoneOn (fun s => (Real.exp s * g s) ^ 2 + κ ^ 2 * f s ^ 2) (Icc t a) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (fun s hs => (hd s hs).continuousAt.continuousWithinAt) (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) fun s _ => by positivity
    have h2 := hm (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
    simp only [h0, h1] at h2
    have hea := Real.exp_pos a
    have het := Real.exp_pos t
    constructor
    · rw [le_div_iff₀ hκ]
      have h3 : |κ * f t| ≤ Real.exp a * α := abs_of_sq (by positivity) (by nlinarith [sq_nonneg (Real.exp t * g t)])
      rw [abs_mul, abs_of_pos hκ] at h3
      have h4 : Real.exp a * α ≤ Real.exp τ * α := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 haτ) hα
      linarith
    · have h3 : |Real.exp t * g t| ≤ Real.exp a * α := abs_of_sq (by positivity) (by nlinarith [sq_nonneg (κ * f t)])
      rw [abs_mul, abs_of_pos het] at h3
      have h4 : Real.exp a ≤ 3 * Real.exp t := by
        have h5 : Real.exp a ≤ Real.exp (1 + t) := Real.exp_le_exp.2 (by linarith)
        rw [Real.exp_add] at h5
        have := Real.exp_one_lt_d9
        nlinarith
      have h6 : Real.exp t * |g t| ≤ Real.exp t * (3 * α) := by nlinarith
      exact le_of_mul_le_mul_left h6 het

end growth

set_option maxHeartbeats 1000000 in
/-- **The shortest ripple as an exact solution of the classical lattice**, of the energy `A`, with the bounds that the packets need. -/
theorem exists_short_lattice {L a b δ A : ℝ} (hL : 0 < L) (hab : a ≤ b) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hA : 0 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 ≤ n → ∃ (α : ℝ) (z : ℝ → Fin (n + 1) → ℍ) (p q : ℝ → Fin (n + 1) → ℝ), (p = fun _ _ => 0) ∧ IsLatticeWaveMap L n (a - δ) (b + δ) z p q ∧
      (∀ t ∈ Icc (a - δ) (b + δ), ∀ j : Fin (n + 1), ‖((z t j : ℍ) : ℂ) - still‖ < η) ∧ 0 ≤ α ∧ α ≤ √(4 * A / L) ∧ α ^ 2 * (L / (2 * ((n : ℝ) + 1))) * ∑ j, shortC n j ^ 2 = A ∧
      (∀ j, (z a j : ℂ) = still) ∧ (∀ j, q a j = α * shortC n j) ∧
      (∀ t ∈ Icc (a - δ) (b + δ), ∀ j, |p t j| ≤ C ∧ |q t j| ≤ C) ∧
      (∀ t ∈ Icc (a - δ) (b + δ), ∀ j, ‖((z t (finRotate (n + 1) j) : ℍ) : ℂ) - z t j‖ ≤ C / ((n : ℝ) + 1)) ∧
      ∀ u π : ℝ → Fin (n + 1) × Bool → ℝ,
        (∀ t ∈ Icc (a - δ) (b + δ), ∀ i, HasDerivWithinAt (fun s => u s i)
          (Matrix.mulVec (cK (((n : ℝ) + 1) / (2 * L)) (cz (z t)) (momW (((n : ℝ) + 1) / (2 * L)) (z t) (p t) (q t))) (u t) i +
            Matrix.mulVec (cD (((n : ℝ) + 1) / (2 * L)) (cz (z t))) (π t) i) (Icc (a - δ) (b + δ)) t) →
        (∀ t ∈ Icc (a - δ) (b + δ), ∀ i, HasDerivWithinAt (fun s => π s i)
          (-(Matrix.mulVec (cW (((n : ℝ) + 1) / (2 * L)) (Real.exp (-2 * t)) (cz (z t)) (momW (((n : ℝ) + 1) / (2 * L)) (z t) (p t) (q t))) (u t) i +
            Matrix.mulVec (Matrix.transpose (cK (((n : ℝ) + 1) / (2 * L)) (cz (z t)) (momW (((n : ℝ) + 1) / (2 * L)) (z t) (p t) (q t)))) (π t) i)) (Icc (a - δ) (b + δ)) t) →
        ∀ t ∈ Icc (a - δ) (b + δ), ∑ i, (u t i ^ 2 + π t i ^ 2) ≤ C * ((n : ℝ) + 1) ^ 2 * ∑ i, (u (a - δ) i ^ 2 + π (a - δ) i ^ 2) := by
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : ℝ, α₀ = √(4 * A / L) := ⟨_, rfl⟩
  have hα₀0 : 0 ≤ α₀ := hα₀ ▸ Real.sqrt_nonneg _
  have hα₀2 : α₀ ^ 2 = 4 * A / L := by rw [hα₀]; exact Real.sq_sqrt (by positivity)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = α₀ * Real.exp (b + δ) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = 6 + 3 * α₀ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 8 * B + 1 := ⟨_, rfl⟩
  have hA'0 : 0 ≤ A' := by rw [hA']; positivity
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = lowC (1 / 4) A' * varG (a - δ) (b + δ) (1 / 4) A' D * highC (a - δ) A' / L ^ 2 := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; unfold lowC varG highC; positivity
  have hDL : 0 ≤ D * L := by positivity
  refine ⟨1 + A' + G + D * L, by linarith, fun η hη => ?_⟩
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (L * (1 + 8 * D + B + (8 * B + 1) / η))
  refine ⟨n₀, fun n hn hn1 => ?_⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = dens L n := ⟨_, rfl⟩
  have hνe : ν = ((n : ℝ) + 1) / L := by rw [hν, dens]
  have hνb : 1 + 8 * D + B + (8 * B + 1) / η ≤ ν := by
    have h1 : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    rw [hνe, le_div_iff₀ hL]; linarith
  have hx0 : 0 ≤ (8 * B + 1) / η := by positivity
  have hν1 : 1 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  have hνη : (8 * B + 1) / ν ≤ η := by rw [div_le_iff₀ hν0]; have := (div_le_iff₀ hη).1 (show (8 * B + 1) / η ≤ ν by linarith); linarith
  have hνB : B / ν ≤ 1 := (div_le_one hν0).2 (by linarith)
  have hνD : D / ν ≤ 1 / 8 := by rw [div_le_iff₀ hν0]; linarith
  -- the amplitude
  obtain ⟨Sg, hSg⟩ : ∃ s : ℝ, s = ∑ j, shortC n j ^ 2 := ⟨_, rfl⟩
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hSg1 : ((n : ℝ) + 1) / 2 ≤ Sg := by rw [hSg]; exact shortC_sum n
  have hSg0 : 0 < Sg := by linarith
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = √(2 * ((n : ℝ) + 1) * A / (L * Sg)) := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := hα ▸ Real.sqrt_nonneg _
  have hα2 : α ^ 2 = 2 * ((n : ℝ) + 1) * A / (L * Sg) := by rw [hα]; exact Real.sq_sqrt (by positivity)
  have hα1 : α ≤ α₀ := by
    rw [hα, hα₀]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (by positivity) hL]
    have h1 : 0 ≤ A * L := by positivity
    nlinarith
  -- the mode
  obtain ⟨cφ, hcφ⟩ : ∃ c : ℝ, c = Real.cos (shortφ n) := ⟨_, rfl⟩
  have hcφ1 : cφ ≤ -(1 / 2) := by rw [hcφ]; exact shortφ_cos hn1
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ν * √(2 - 2 * cφ) := ⟨_, rfl⟩
  have hs1 : 1 ≤ √(2 - 2 * cφ) := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hκν : ν ≤ κ := by rw [hκ]; exact le_mul_of_one_le_right hν0.le hs1
  have hκ0 : 0 < κ := by linarith
  have hκ2 : κ ^ 2 = ν ^ 2 * (2 - 2 * cφ) := by rw [hκ, mul_pow, Real.sq_sqrt (by linarith)]
  obtain ⟨f, g, f0, g0, hf⟩ := exists_mode κ a α
  have hbd : ∀ t ∈ Icc (a - δ) (b + δ), |f t| ≤ B / ν ∧ |g t| ≤ 3 * α₀ := fun t ht => by
    obtain ⟨h1, h2⟩ := mode_both hf hκ0 hα0 f0 g0 (by linarith [ht.1]) ht.2 (by linarith)
    refine ⟨h1.trans ?_, h2.trans (by linarith)⟩
    rw [hB]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hα1 (Real.exp_pos _).le) hν0 hκν
  obtain ⟨P, hP⟩ : ∃ P : ℝ → Fin (n + 1) → ℝ, P = fun t j => Real.log 2 + f t * shortC n j := ⟨_, rfl⟩
  have hfc : ∀ t ∈ Icc (a - δ) (b + δ), ∀ j, |f t * shortC n j| ≤ B / ν := fun t ht j => by
    rw [abs_mul]
    calc _ ≤ B / ν * 1 := mul_le_mul (hbd t ht).1 (shortC_le n j) (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  have him : ∀ t j, (quart (P t j)).im = 2 * Real.exp (f t * shortC n j) := fun t j => by rw [quart_im, hP]; simp only; rw [Real.exp_add, Real.exp_log two_pos]
  have hst : ∀ t j, ((quart (P t j) : ℍ) : ℂ) - still = ((2 * (Real.exp (f t * shortC n j) - 1) : ℝ) : ℂ) * Complex.I := fun t j => by
    have h1 : ((quart (P t j) : ℍ) : ℂ) = 1 / 4 + ((2 * Real.exp (f t * shortC n j) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · rw [coe_re, quart_re, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero]; norm_num
      · rw [coe_im, him, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]; norm_num
    rw [h1, still]; push_cast; ring
  have hstn : ∀ t ∈ Icc (a - δ) (b + δ), ∀ j, ‖((quart (P t j) : ℍ) : ℂ) - still‖ ≤ 4 * (B / ν) := fun t ht j => by
    have h1 := hfc t ht j
    have h2 := Real.abs_exp_sub_one_le (h1.trans hνB)
    rw [hst, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    linarith
  have hstep : ∀ t ∈ Icc (a - δ) (b + δ), ∀ i j, ‖((quart (P t i) : ℍ) : ℂ) - quart (P t j)‖ < D / ν := fun t ht i j => by
    have h1 := norm_sub_le_norm_sub_add_norm_sub ((quart (P t i) : ℍ) : ℂ) still (quart (P t j))
    rw [norm_sub_rev still] at h1
    have h2 := hstn t ht i
    have h3 := hstn t ht j
    have h4 : D / ν = 8 * (B / ν) + 1 / ν := by rw [hD]; ring
    have h5 : 0 < 1 / ν := by positivity
    rw [h4]; linarith
  have hmap : IsLatticeWaveMap L n (a - δ) (b + δ) (fun t j => quart (P t j)) (fun _ _ => 0) (fun t j => g t * shortC n j) := by
    have hdP : ∀ t ∈ Icc (a - δ) (b + δ), ∀ j, HasDerivWithinAt (fun t => P t j) (g t * shortC n j) (Icc (a - δ) (b + δ)) t := fun t ht j => by
      rw [hP]; exact (((hf t (by linarith [ht.1])).1.mul_const _).const_add _).hasDerivWithinAt
    refine ⟨fun t _ j => ?_, fun t ht j => ?_, fun t _ j => ?_, fun t ht j => ?_⟩
    · simp only [quart_re, mul_zero]; exact hasDerivWithinAt_const _ _ _
    · simp only [quart_im]; exact (hdP t ht j).exp
    · simp only [gx_quart]; exact (hasDerivWithinAt_const _ _ _).congr_deriv (by ring)
    · simp only [gy_quart]
      refine ((hf t (by linarith [ht.1])).2.mul_const (shortC n j)).hasDerivWithinAt.congr_deriv ?_
      have h1 := shortC_next n j
      have ex : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hP, hκ2, ex, hνe, hcφ]
      simp only
      linear_combination -(((n : ℝ) + 1) / L) ^ 2 * Real.exp (-t) ^ 2 * f t * h1
  have hLB : LatticeBounds L n (a - δ) (b + δ) (1 / 4) A' D (fun t j => quart (P t j)) (fun _ _ => 0) (fun t j => g t * shortC n j) := by
    have hI : ∀ t ∈ Icc (a - δ) (b + δ), ∀ j, 1 ≤ (quart (P t j)).im ∧ (quart (P t j)).im ≤ 3 := fun t ht j => by
      have h1 := (Complex.abs_im_le_norm _).trans (hstn t ht j)
      have h2 : still.im = 2 := by simp [still]
      rw [Complex.sub_im, h2, coe_im] at h1
      have h3 := abs_le.1 h1
      have h4 : 4 * (B / ν) ≤ 1 := by
        have : 8 * (B / ν) ≤ D / ν := by rw [hD, ← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hν0.le
        linarith
      constructor <;> linarith [h3.1, h3.2]
    refine ⟨hmap, fun t ht j => by linarith [(hI t ht j).1], fun t ht j => (hI t ht j).2.trans (by rw [hA']; linarith), fun _ _ _ => by rw [abs_zero]; exact hA'0, fun t ht j => ?_, fun t ht j => by rw [← hν]; exact hstep t ht _ _, fun t ht j => by rw [← hν]; exact hstep t ht _ _⟩
    rw [abs_mul]
    have := mul_le_mul (hbd t ht).2 (shortC_le n j) (abs_nonneg _) (by positivity)
    rw [hA']; linarith
  have hσ : a - δ ≤ b + δ := by linarith
  refine ⟨α, fun t j => quart (P t j), fun _ _ => 0, fun t j => g t * shortC n j, rfl, hmap, fun t ht j => ?_, hα0, by rw [← hα₀]; exact hα1, ?_, fun j => ?_, fun j => by simp only [g0], fun t ht j => ⟨(hLB.a_le t ht j).trans (by linarith), (hLB.b_le t ht j).trans (by linarith)⟩, fun t ht j => (hLB.next t ht j).le.trans ?_, fun u π hu hπ t ht => ?_⟩
  · refine (hstn t ht j).trans_lt (lt_of_lt_of_le ?_ hνη)
    rw [← mul_div_assoc]; exact div_lt_div_of_pos_right (by linarith) hν0
  · rw [← hSg, hα2]; field_simp
  · have := hst a j
    rw [f0, zero_mul, Real.exp_zero, sub_self, mul_zero, Complex.ofReal_zero, zero_mul] at this
    exact sub_eq_zero.1 this
  · rw [dens, div_div_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · refine (lattice_growth hL hσ hLB (by norm_num) hA'0 hD0 (by rw [← hν]; exact hν1) (by rw [← hν]; linarith) (by rw [← hν]; linarith) ⟨hu, hπ⟩ ht).trans ?_
    rw [← hG]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (Finset.sum_nonneg fun i _ => by positivity)

/-! ## 3. The packets -/

/-- **The gradient of a packet is `i` times its momentum**, summed over the lattice, in the units of the classical lattice. -/
theorem packet_rest {ħ r : ℝ} {n : ℕ} {L C A₁ b₁ C₃ m : ℝ} {χ : (Fin (n + 1) → ℂ) → ℝ} (hL : 0 < L) (hC : 1 ≤ C) (hA₁ : 1 ≤ A₁) (hb₁ : 0 ≤ b₁) (hm : m = (n : ℝ) + 1) (hm1 : 1 ≤ m) (hħ : 0 < ħ) (hħ1 : ħ ≤ 1)
    (hχ : Cut r (b₁ * m ^ 6) χ) (hr : 0 < r) (hħr : 8 * Real.exp 1 * (((n + 1 : ℕ) : ℝ) + 1) * ħ ≤ (4 * C * m ^ 3)⁻¹ * r ^ 2) (hrN : 8 * ((n + 1 : ℕ) : ℝ) * r ≤ 1)
    {u u' : Data (n + 1)} (hb : DataBound (A₁ * m ^ 3) (4 * C * m ^ 3)⁻¹ r C₃ u u') (hs : ∀ j k, u.2.2.2.1 j k = u.2.2.2.1 k j) :
    m / (2 * L) * ∑ j : Fin (n + 1) × Bool, ‖(ħ : ℂ) • cv (some j) (⟨pkF ħ χ u, core_pkF ħ hχ u hb.inside⟩ : Core (n + 1)) - (((((u.2.2.2.2 j.1).im * u.2.2.1 j : ℝ)) : ℂ) * Complex.I) • cv none (⟨pkF ħ χ u, core_pkF ħ hχ u hb.inside⟩ : Core (n + 1))‖ ^ 2 ≤
      32 * Real.exp 1 ^ 2 * C / L * (A₁ + 4 * A₁ ^ 2 + 2 * A₁ * b₁) ^ 2 * (ħ * m ^ 48) * ‖cv none (⟨pkF ħ χ u, core_pkF ħ hχ u hb.inside⟩ : Core (n + 1))‖ ^ 2 := by
  have hC0 : 0 < C := by linarith
  have hm0 : 0 < m := by linarith
  have e0 : ((n + 1 : ℕ) : ℝ) = m := by rw [hm]; push_cast; ring
  have hcard : ((Fintype.card (Fin (n + 1) × Bool) : ℕ) : ℝ) = 2 * m := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast; rw [hm]; ring
  have hr1 : r ≤ 1 := by rw [e0] at hrN; nlinarith
  obtain ⟨F, hF⟩ : ∃ F : Core (n + 1), F = ⟨pkF ħ χ u, core_pkF ħ hχ u hb.inside⟩ := ⟨_, rfl⟩
  have hF1 : F.1 = pkF ħ χ u := by rw [hF]
  have hF2 : cv none F = pkS ħ hχ u := by rw [hF]; exact (pkS_eq ħ hχ u hb.inside).symm
  rw [← hF, hF2]
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = pkS ħ hχ u := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = A₁ * m ^ 3 + (A₁ * m ^ 3 + 1) * (2 * m * (A₁ * m ^ 3) + b₁ * m ^ 6) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 4 * Real.exp 1 ^ 2 * K ^ 2 * ħ * (m + 1) / (4 * C * m ^ 3)⁻¹ := ⟨_, rfl⟩
  have k1 : ∀ j : Fin (n + 1) × Bool, ‖(ħ : ℂ) • cv (some j) F - ((((u.2.2.2.2 j.1).im * u.2.2.1 j : ℝ) : ℂ) * Complex.I) • φ‖ ^ 2 ≤ D * ‖φ‖ ^ 2 := fun j => by
    obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (u.2.2.2.2 j.1).im * u.2.2.1 j := ⟨_, rfl⟩
    rw [← hg]
    have h1 := rel_linear hχ hr (Nat.le_add_left 1 n) hħ hb.real (by positivity) hb.pos hb.inside hħr hrN (a := 0) (K := K) le_rfl hK0 ((ħ : ℂ) • cv (some j) F - ((g : ℂ) * Complex.I) • φ) (by
        filter_upwards [Lp.coeFn_sub ((ħ : ℂ) • cv (some j) F) (((g : ℂ) * Complex.I) • φ), Lp.coeFn_smul (ħ : ℂ) (cv (some j) F), Lp.coeFn_smul ((g : ℂ) * Complex.I) φ, cv_ae (some j) F,
          (memLp_pkF ħ hχ u).coeFn_toLp] with z a1 a2 a3 a4 a5
        have a6 : φ z = pkF ħ χ u (cz z) := by rw [hφ]; exact a5
        rw [a1, Pi.sub_apply, a2, a3, Pi.smul_apply, Pi.smul_apply, a4, a6, smul_eq_mul, smul_eq_mul, hF1, hK, hg]
        have h2 := comp_pkF_sub_le hχ hr1 hħ hħ1 (show 0 ≤ A₁ * m ^ 3 by positivity) hb.q hb.p hb.M hs j z
        rw [hcard] at h2
        exact h2)
    rw [← hφ, e0, show 4 * Real.exp 1 * (0 : ℝ) ^ 2 + 4 * Real.exp 1 ^ 2 * K ^ 2 * ħ * (m + 1) / (4 * C * m ^ 3)⁻¹ = D by rw [hD]; ring] at h1
    exact h1
  rw [← hφ]
  have hφ0 : 0 ≤ ‖φ‖ ^ 2 := by positivity
  calc _ ≤ m / (2 * L) * ∑ _j : Fin (n + 1) × Bool, D * ‖φ‖ ^ 2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => k1 j) (by positivity)
    _ = m / (2 * L) * (2 * m * D) * ‖φ‖ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ hφ0
      obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = A₁ + 4 * A₁ ^ 2 + 2 * A₁ * b₁ := ⟨_, rfl⟩
      have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
      have m3 : 1 ≤ m ^ 3 := one_le_pow₀ hm1
      have hKle : K ≤ K₂ * m ^ 9 := by
        have a1 : 1 ≤ A₁ * m ^ 3 := one_le_mul_of_one_le_of_one_le hA₁ m3
        have p1 : m ^ 3 ≤ m ^ 9 := pow_le_pow_right₀ hm1 (by norm_num)
        have p2 : m ^ 7 ≤ m ^ 9 := pow_le_pow_right₀ hm1 (by norm_num)
        calc K ≤ A₁ * m ^ 3 + (A₁ * m ^ 3 + A₁ * m ^ 3) * (2 * m * (A₁ * m ^ 3) + b₁ * m ^ 6) := by rw [hK]; gcongr
          _ = A₁ * m ^ 3 + 4 * A₁ ^ 2 * m ^ 7 + 2 * A₁ * b₁ * m ^ 9 := by ring
          _ ≤ A₁ * m ^ 9 + 4 * A₁ ^ 2 * m ^ 9 + 2 * A₁ * b₁ * m ^ 9 := by gcongr
          _ = _ := by rw [hK₂]; ring
      rw [← hK₂, hD, div_inv_eq_mul]
      have k2 : K ^ 2 ≤ (K₂ * m ^ 9) ^ 2 := pow_le_pow_left₀ hK0 hKle 2
      have k3 : m + 1 ≤ 2 * m := by linarith
      have k4 : m ^ 24 ≤ m ^ 48 := pow_le_pow_right₀ hm1 (by norm_num)
      calc _ ≤ m / (2 * L) * (2 * m * (4 * Real.exp 1 ^ 2 * (K₂ * m ^ 9) ^ 2 * ħ * (2 * m) * (4 * C * m ^ 3))) := by gcongr
        _ = 32 * Real.exp 1 ^ 2 * C / L * K₂ ^ 2 * (ħ * m ^ 24) := by field_simp; ring
        _ ≤ _ := by gcongr

set_option maxHeartbeats 2000000 in
/-- **Packets that carry the shortest ripple**, for a still universe, at every accuracy. The proof is that of `fol_sharp`, with the lattice solution of `exists_short_lattice` in the place of one near a smooth wave. -/
theorem fol_short {L a b A : ℝ} (hL : 0 < L) (hab : a ≤ b) (hA : 0 ≤ A) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 ≤ n ∧ ∀ ħ : ℝ, 0 < ħ → ħ * ((n : ℝ) + 1) ^ 48 ≤ c → ∀ {κ : Type u} (T : WaveSystem κ) (V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)), IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V →
      ∃ (x : HN (n + 1)) (α : ℝ) (F : Core (n + 1)), ‖x‖ = 1 ∧ cv none F = V a 0 x ∧ 0 ≤ α ∧ α ≤ √(4 * A / L) ∧ α ^ 2 * (L / (2 * ((n : ℝ) + 1))) * ∑ j, shortC n j ^ 2 = A ∧
        (∀ t ∈ Icc a b, ‖indV (measurableSet_far η (smp L n (fun _ => still) t)) (V t 0 x)‖ ≤ η) ∧ totE L ħ a (toQ F) ≤ A + η ∧ (∀ y : Fin (n + 1) → ℍ, F.1 (cz y) ≠ 0 → ∀ j, ‖(y j : ℂ) - still‖ ≤ η) ∧
          ((n : ℝ) + 1) / (2 * L) * ∑ j : Fin (n + 1) × Bool, ‖(ħ : ℂ) • cv (some j) F - ((((if j.2 then 0 else α * shortC n j.1 * (L / ((n : ℝ) + 1)) : ℝ)) : ℂ) * Complex.I) • cv none F‖ ^ 2 ≤ η := by
  obtain ⟨δ, hδ, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 := ⟨1 / 4, by norm_num, le_rfl⟩
  have hKc : IsCompact ({still} : Set ℂ) := isCompact_singleton
  obtain ⟨ρ, hρ, hρt⟩ := hKc.exists_cthickening_subset_open isOpen_tileC (singleton_subset_iff.2 still_mem)
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : Set ℂ, K₁ = Metric.cthickening ρ ({still} : Set ℂ) := ⟨_, rfl⟩
  rw [← hK₁] at hρt
  have hK₁c : IsCompact K₁ := hK₁ ▸ hKc.cthickening
  obtain ⟨r₁, hr₁, C₃, hC₃, hrem⟩ := rem3_le hK₁c fun w hw => (hρt hw).2.2.2
  obtain ⟨A₀, hA₀0, hA₀b⟩ : ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ w ∈ K₁, ‖w‖ ≤ A₀ := by
    obtain ⟨A, hA⟩ := hK₁c.exists_bound_of_continuousOn (f := fun w : ℂ => w) continuousOn_id
    exact ⟨max A 0, le_max_right _ _, fun w hw => (hA w hw).trans (le_max_left _ _)⟩
  obtain ⟨b₀, hb₀, hcut⟩ := exists_cutoff_poly
  obtain ⟨C, hC1, hst⟩ := exists_short_lattice hL hab hδ hδ1 hA
  have hC0 : 0 < C := by linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * √(4 * A / L) + 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; have := Real.sqrt_nonneg (4 * A / L); linarith
  have hM0 : 0 ≤ M := by linarith
  have haI' : a ∈ Icc (a - δ) (b + δ) := ⟨by linarith, by linarith⟩
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : ℝ, W₀ = Real.exp (-2 * a) := ⟨_, rfl⟩
  have hW₀0 : 0 ≤ W₀ := hW₀ ▸ (Real.exp_pos _).le
  -- the small numbers
  obtain ⟨Lκ, hLκ⟩ : ∃ Lκ : ℝ, Lκ = L * (2 + 6 * M) ^ 2 := ⟨_, rfl⟩
  have hLκ0 : 0 ≤ Lκ := by rw [hLκ]; positivity
  obtain ⟨θ, hθd⟩ : ∃ θ : ℝ, θ = η / (8 * (L * M ^ 2 + Lκ + 1)) := ⟨_, rfl⟩
  have hθ : 0 < θ := by rw [hθd]; positivity
  have hθ1 : θ * (L * M ^ 2 + Lκ) ≤ η / 8 := by
    have : θ * (L * M ^ 2 + Lκ + 1) = η / 8 := by rw [hθd]; field_simp
    linarith
  obtain ⟨ε, hε0, hε1, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ Lκ * ε * (1 + W₀) ≤ η / 8 := by
    refine ⟨min (1 / 4) (η / (8 * (Lκ * (1 + W₀) + 1))), by positivity, min_le_left _ _, ?_⟩
    have h1 := min_le_right (1 / 4) (η / (8 * (Lκ * (1 + W₀) + 1)))
    have h2 : 0 ≤ Lκ * (1 + W₀) := by positivity
    have h3 : η / (8 * (Lκ * (1 + W₀) + 1)) * (Lκ * (1 + W₀) + 1) = η / 8 := by field_simp
    have h4 : 0 < η / (8 * (Lκ * (1 + W₀) + 1)) := by positivity
    calc Lκ * min (1 / 4) (η / (8 * (Lκ * (1 + W₀) + 1))) * (1 + W₀) = min (1 / 4) (η / (8 * (Lκ * (1 + W₀) + 1))) * (Lκ * (1 + W₀)) := by ring
      _ ≤ η / (8 * (Lκ * (1 + W₀) + 1)) * (Lκ * (1 + W₀)) := mul_le_mul_of_nonneg_right h1 h2
      _ ≤ _ := by linarith
  obtain ⟨ρ₁, hρ₁0, hρ₁1, hρ₁r, hρ₁ρ, hρ₁η, hρ₁ε, hρ₁L⟩ : ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ 1 / 8 ∧ ρ₁ ≤ r₁ ∧ ρ₁ ≤ ρ / 2 ∧ ρ₁ ≤ η / 2 ∧ ρ₁ ≤ ε / 4 ∧ 2 * ρ₁ / L ≤ ε / 4 := by
    refine ⟨min (min (1 / 8) (min r₁ (min (ρ / 2) (η / 2)))) (min (ε / 4) (ε * L / 8)), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))), (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    rw [div_le_iff₀ hL]
    linarith [(min_le_right (min (1 / 8) (min r₁ (min (ρ / 2) (η / 2)))) (min (ε / 4) (ε * L / 8))).trans (min_le_right _ _)]
  obtain ⟨n₀, hst⟩ := hst (min (min (ρ / 2) (η / 2)) (ε / 4)) (by positivity)
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (4 * C / ε)
  -- the constants
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = 1 + A₀ + 2 * C * L + 2 * (A₀ * C) + 4 * C := ⟨_, rfl⟩
  have hA₁1 : 1 ≤ A₁ := by
    have : 0 ≤ 2 * C * L := by positivity
    have : 0 ≤ 2 * (A₀ * C) := by positivity
    linarith
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ℝ, b₁ = b₀ / ρ₁ ^ 5 := ⟨_, rfl⟩
  have hb₁0 : 0 ≤ b₁ := by rw [hb₁]; positivity
  obtain ⟨CK, hCK⟩ : ∃ CK : ℝ, CK = b₁ * A₁ + 2 * (1 / (2 * L)) * (A₁ + 1) ^ 2 * b₁ + 12 * (1 / (2 * L)) * (A₁ + 1) ^ 2 * b₁ * A₁ + 2 * (1 / (2 * L)) * (8 * A₁ ^ 3 + 8 * A₁ ^ 2) +
      (1 / (2 * L)) * W₀ * C₃ + 2 * (1 / (2 * L)) * (2 * A₁ + 1) * A₁ := ⟨_, rfl⟩
  obtain ⟨CE, hCE⟩ : ∃ CE : ℝ, CE = 4 * Real.exp 1 ^ 2 * CK ^ 2 * (3072 * C ^ 3 + 8 * C) := ⟨_, rfl⟩
  have hCE0 : 0 ≤ CE := by rw [hCE]; positivity
  have hba : 0 ≤ b - a := by linarith
  obtain ⟨δe, hδe⟩ : ∃ δe : ℝ, δe = η ^ 2 / (6 * (b - a + 1)) := ⟨_, rfl⟩
  have hδe0 : 0 < δe := by rw [hδe]; positivity
  obtain ⟨CV, hCV⟩ : ∃ CV : ℝ, CV = (1 + 1 / θ) * (32 * Real.exp 1 ^ 2 * C / L * (A₁ + 4 * A₁ ^ 2 + 2 * A₁ * b₁) ^ 2) := ⟨_, rfl⟩
  have hCV0 : 0 ≤ CV := by rw [hCV]; positivity
  obtain ⟨CR, hCR⟩ : ∃ CR : ℝ, CR = 32 * Real.exp 1 ^ 2 * C / L * (A₁ + 4 * A₁ ^ 2 + 2 * A₁ * b₁) ^ 2 := ⟨_, rfl⟩
  have hCR0 : 0 ≤ CR := by rw [hCR]; positivity
  refine ⟨min (min (min 1 (min (δe ^ 2 / (CE + 1)) (ρ₁ ^ 2 / (64 * Real.exp 1 * C)))) (η / 8 / (CV + 1))) (η / (CR + 1)), by positivity, max (max n₀ 1) n₂, fun n hn => ⟨by omega, fun ħ hħ hsmall'' => ?_⟩⟩
  have hsmall' := hsmall''.trans (min_le_left _ _)
  have hsR : CR * (ħ * ((n : ℝ) + 1) ^ 48) ≤ η := by
    have h1 := hsmall''.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h1
    have h2 : 0 ≤ ħ * ((n : ℝ) + 1) ^ 48 := by positivity
    linarith
  have hsmall := hsmall'.trans (min_le_left _ _)
  have hsV : CV * (ħ * ((n : ℝ) + 1) ^ 48) ≤ η / 8 := by
    have h1 := hsmall'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h1
    have h2 : 0 ≤ ħ * ((n : ℝ) + 1) ^ 48 := by positivity
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (n : ℝ) + 1 := ⟨_, rfl⟩
  rw [← hm] at hsmall
  have hm1 : 1 ≤ m := by rw [hm]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm0 : 0 < m := by linarith
  have e0 : ((n + 1 : ℕ) : ℝ) = m := by rw [hm]; push_cast; ring
  have hCm' : C / m ≤ ε / 4 := by
    have h1 : (n₂ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    have h2 : 4 * C / ε ≤ m := by linarith
    rw [div_le_iff₀ hε0] at h2
    rw [div_le_iff₀ hm0]; linarith
  obtain ⟨hħ1, hsE, hrN, hħr⟩ := small_conditions hC0 hρ₁0 hρ₁1 hCE0 hm1 hħ hsmall
  -- the classical lattice, its variations, the width
  have hn1 : 1 ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  obtain ⟨α, z, p, q, hp, hw, hnear, hα0, hα1, hαA, hza, hqa, hvel, hslope, hvar⟩ := hst n (((le_max_left _ _).trans (le_max_left _ _)).trans hn) hn1
  obtain ⟨c1, c2, c3, c4, c5⟩ := width_coeffs hL hw
  have hR1 : 1 ≤ C * ((n : ℝ) + 1) ^ 2 := by
    rw [← hm]; exact one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ hm1)
  obtain ⟨M', dM, sM, bM, posM⟩ := exists_riccati_bound (show a - δ ≤ b + δ by linarith) hR1 c1 c2 c3 c4 c5 hvar
  have hΛ : 2 * ((Fintype.card (Fin (n + 1) × Bool) : ℕ) : ℝ) * (C * ((n : ℝ) + 1) ^ 2) = 4 * C * m ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hm]; push_cast; ring
  rw [hΛ] at bM posM
  obtain ⟨w, hray, hdat⟩ := exists_rayPath_of_width hL hw (t₀ := a) (t₁ := b) (by linarith) hab (by linarith) dM sM
  have hI : ∀ t ∈ Icc a b, t ∈ Icc (a - δ) (b + δ) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the points of the lattice lie near the solution
  have hball : ∀ t ∈ Icc a b, ∀ j, ∀ w : ℂ, ‖w - z t j‖ ≤ ρ / 2 → w ∈ K₁ := fun t ht j w hw => by
    have hd : ‖(z t j : ℂ) - still‖ ≤ ρ / 2 := (hnear t (hI t ht) j).le.trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [hK₁]
    refine Metric.mem_cthickening_of_dist_le w still ρ _ (mem_singleton _) ?_
    rw [dist_eq_norm]
    calc ‖w - still‖ = ‖(w - z t j) + ((z t j : ℂ) - still)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  -- the cut-off
  have hr0 : 0 < ρ₁ / m := by positivity
  have hrρ : ρ₁ / m ≤ ρ₁ := div_le_self hρ₁0.le hm1
  have hr1 : ρ₁ / m ≤ 1 := by linarith
  obtain ⟨χ, hχ'⟩ := hcut (n + 1) (ρ₁ / m) (Nat.le_add_left 1 n) hr0 hr1
  have eB : b₀ * ((n + 1 : ℕ) : ℝ) / (ρ₁ / m) ^ 5 = b₁ * m ^ 6 := by rw [e0, hb₁]; field_simp
  rw [eB] at hχ'
  have hdb : ∀ t ∈ Icc a b, ∃ u' : Data (n + 1), HasDerivAt w u' t ∧
      Ray (((n : ℝ) + 1) / (2 * L)) (Real.exp (-2 * t)) (w t).2.2.2.2 u'.2.2.2.2 (w t).2.2.1 u'.2.2.1 (w t).2.2.2.1 u'.2.2.2.1 u'.1 u'.2.1 ∧
      DataBound (A₁ * m ^ 3) (4 * C * m ^ 3)⁻¹ (ρ₁ / m) (C₃ * m) (w t) u' ∧ Real.exp (-2 * t) ≤ W₀ := fun t ht => by
    obtain ⟨u', hu', hr'⟩ := hray t ht
    obtain ⟨d1, d2, d3, d4⟩ := hdat t
    exact ⟨u', hu', hr', dataBound_of hL hC1 hA₀0 hm hm1 hA₁ hρt hA₀b hrem (hrρ.trans hρ₁r) (fun j w hw => hball t ht j w (hw.trans (hrρ.trans hρ₁ρ))) hr0.le (fun j => hvel t (hI t ht) j)
      (bM t (hI t ht)) (posM t (hI t ht)) hr' d1 d2 d3 d4, by rw [hW₀]; exact Real.exp_le_exp.2 (by linarith [ht.1])⟩
  have hδE := relE_small (n := n) (L := L) (C := C) (A₁ := A₁) (W₀ := W₀) (C₃ := C₃) (b₁ := b₁) (m := m) (ħ := ħ) (δe := δe) hL hC1 (by linarith) hW₀0 hC₃ hb₁0 hm hm1 hħ hCK (by rw [← hCE]; exact hsE)
  have hAm : 1 ≤ A₁ * m ^ 3 := one_le_mul_of_one_le_of_one_le hA₁1 (one_le_pow₀ hm1)
  have hCm : 0 ≤ C₃ * m := by positivity
  have hcm : 0 < (4 * C * m ^ 3)⁻¹ := by positivity
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab
  -- the classical energies at the time `a`
  have hε4 : min (min (ρ / 2) (η / 2)) (ε / 4) ≤ ε / 4 := min_le_right _ _
  have him2 : still.im = 2 := by simp [still]
  have gZ : ∀ _i : Fin (n + 1), 3 / 4 ≤ still.im := fun _ => by rw [him2]; norm_num
  have hzim : ∀ i, (z a i).im = 2 := fun i => by have := congrArg Complex.im (hza i); rw [him2] at this; exact this
  obtain ⟨Us, hUs⟩ : ∃ Us : Fin (n + 1) → ℂ, Us = fun i => ((z a i).im : ℂ) * ((p a i : ℂ) + (q a i : ℂ) * Complex.I) := ⟨_, rfl⟩
  have hUn : ∀ i, ‖Us i‖ = 2 * |α * shortC n i| := fun i => by
    rw [hUs, hp]; simp only
    rw [hzim, hqa, Complex.ofReal_zero, zero_add, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have gU : ∀ i, ‖Us i‖ ≤ M := fun i => by
    rw [hUn, abs_mul, abs_of_nonneg hα0, hM]
    have := mul_le_mul hα1 (shortC_le n i) (abs_nonneg _) (Real.sqrt_nonneg _)
    linarith
  have hkin := packet_kin_sum (z := z a) (a := p a) (b := q a) (Zs := fun _ => still) (Us := Us) hL gZ gU hε0.le hε1 (fun i => by rw [hza, sub_self, norm_zero]; exact hε0.le) (fun i => by rw [hUs]; simp only [sub_self, norm_zero]; exact hε0.le)
  have hbond := fun (x : Fin (n + 1) → ℍ) (hx : ‖cz x - cz (z a)‖ ≤ ρ₁ / m) => packet_bond_ball (x := x) (z := z a) (Zs := fun _ => still) (Us := fun _ => 0) (M := M) hL hm hm0 gZ (fun _ => by rw [norm_zero]; exact hM0) hε0 hε1 (fun i => by rw [hza, sub_self, norm_zero]; positivity)
    (fun i => by rw [hza, hza, sub_self, mul_zero, sub_zero, norm_zero]; positivity) (hslope a haI') hCm' (hrρ.trans hρ₁ε) hρ₁L hx
  have hk₀ := packet_kin_bound (n := n) (Zs := fun _ => still) hL gZ gU
  have hkA : 1 / 2 * ∑ i : Fin (n + 1), L / ((n : ℝ) + 1) * (‖Us i‖ ^ 2 / still.im ^ 2) = A := by
    rw [← hαA, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hUn, him2, mul_pow, sq_abs]; field_simp
  have hbud := packet_budget (v₀ := 1 / 2 * ∑ i : Fin (n + 1), L / ((n : ℝ) + 1) * (‖(0 : ℂ)‖ ^ 2 / still.im ^ 2)) (w := A) (W := W₀) (e₁ := η / 8) hW₀0 hLκ0 hη hθ hε0.le (by linarith) hk₀ (by rw [hkA]; simp; positivity) hθ1 hεη le_rfl
  intro κ T V hV
  obtain ⟨x, hx1, ⟨hx3, hx4⟩, hx2⟩ := follow_rayPath_rel hL hab hħ hħ1 hχ' hr0 hr1 T hV hAm hW₀0 hCm hcm hdb (by rw [e0]; exact hħr) (by rw [e0]; exact hrN) hδe0.le hδE
  obtain ⟨u', -, hr', hb, -⟩ := hdb a haI
  obtain ⟨-, d2, -, d4⟩ := hdat a
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : Core (n + 1), F₀ = ⟨pkF ħ χ (w a), core_pkF ħ hχ' (w a) hb.inside⟩ := ⟨_, rfl⟩
  have hF₀n : cv none F₀ = pkS ħ hχ' (w a) := by rw [hF₀]; exact (pkS_eq ħ hχ' (w a) hb.inside).symm
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ‖cv none F₀‖⁻¹ := ⟨_, rfl⟩
  have hn0 : 0 < ‖cv none F₀‖ := by rw [hF₀n]; exact hx3
  have hs0 : 0 < s := by rw [hs]; positivity
  have hFx : cv none ((s : ℂ) • F₀) = V a 0 x := by rw [map_smul, hx4, hs, hF₀n]
  have hu1 : ‖cv none ((s : ℂ) • F₀)‖ = 1 := by rw [hFx, LinearIsometryEquiv.norm_map, hx1]
  have hmom : ∀ j : Fin (n + 1) × Bool, (((w a).2.2.2.2 j.1).im * (w a).2.2.1 j) = if j.2 then 0 else α * shortC n j.1 * (L / ((n : ℝ) + 1)) := fun j => by
    rw [d2, d4, momW]
    have h1 : (cz (z a) j.1).im = 2 := hzim j.1
    rw [h1, hzim, hp]
    split_ifs
    · simp
    · rw [hqa]; field_simp
  refine ⟨x, α, (s : ℂ) • F₀, hx1, hFx, hα0, hα1, hαA, fun t ht => ?_, ?_, fun y hy => ?_, ?_⟩
  · -- near the still universe
    have h1 := (hx2 t ht).2 (η / 2) (hrρ.trans hρ₁η)
    have h2 : 6 * δe * (b - a) ≤ η ^ 2 := by
      have h3 : 6 * δe * (b - a + 1) = η ^ 2 := by rw [hδe]; field_simp
      have h4 : 0 ≤ 6 * δe := by positivity
      linarith
    refine (norm_indV_mono _ (measurableSet_far (η / 2) (w t).2.2.2.2) ?_ _).trans (le_of_sq_le_sq (h1.trans h2) hη.le)
    rintro y ⟨j, hj⟩
    refine ⟨j, ?_⟩
    rw [(hdat t).2.2.2]
    have h3 := (hnear t (hI t ht) j).le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h4 := norm_sub_le_norm_sub_add_norm_sub (y j : ℂ) (z t j) still
    have hj' : η ≤ ‖(y j : ℂ) - still‖ := hj
    show η / 2 ≤ ‖(y j : ℂ) - z t j‖
    linarith
  · -- the energy
    obtain ⟨q', hq1, hq2⟩ := energy_normed hL hħ (t₀ := a) (E := A + η) (F := F₀) hn0 (y := V a 0 x) (by rw [hF₀n]; exact hx4) (by
      rw [hF₀]
      refine (energy_start_sharp hL hC1 hA₁1 hb₁0 hm hm1 hħ hħ1 hχ' hr0 (by rw [e0]; exact hħr) (by rw [e0]; exact hrN) hb hr'.sym hθ (Eq.trans_le (by rw [d2, d4]) hkin) (fun x hx => hbond x (by rw [← d4]; exact hx))
        (e₁ := η / 8) (by rw [← hCV, hm]; exact hsV)).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      rw [← hW₀, show 1 / 2 * L * ((2 + 6 * M) ^ 2 * ε) = 1 / 2 * (Lκ * ε) by rw [hLκ]; ring]
      exact hbud)
    have e1 : q' = toQ ((s : ℂ) • F₀) := embN_injective (hq1.trans hFx.symm)
    rw [e1] at hq2; exact hq2
  · -- the support
    have hy' : pkF ħ χ (w a) (cz y) ≠ 0 := fun h0 => hy (by
      show (s : ℂ) * F₀.1 (cz y) = 0
      rw [hF₀]; show (s : ℂ) * pkF ħ χ (w a) (cz y) = 0
      rw [h0, mul_zero])
    have h1 : cz y ∈ Metric.closedBall (w a).2.2.2.2 (ρ₁ / m) := by
      by_contra hcon; exact hy' (pkF_zero ħ hχ' (w a) hcon)
    rw [Metric.mem_closedBall, dist_eq_norm, d4] at h1
    intro j
    have h2 := (norm_le_pi_norm (cz y - cz (z a)) j).trans h1
    have h3 : (cz y - cz (z a)) j = (y j : ℂ) - still := by show (y j : ℂ) - z a j = _; rw [hza]
    rw [h3] at h2
    linarith
  · -- the gradient
    have h1 := packet_rest hL hC1 hA₁1 hb₁0 hm hm1 hħ hħ1 hχ' hr0 (by rw [e0]; exact hħr) (by rw [e0]; exact hrN) hb hr'.sym
    rw [← hCR, ← hF₀] at h1
    have h2 : ∀ j : Fin (n + 1) × Bool, ‖(ħ : ℂ) • cv (some j) ((s : ℂ) • F₀) - ((((if j.2 then 0 else α * shortC n j.1 * (L / ((n : ℝ) + 1)) : ℝ)) : ℂ) * Complex.I) • cv none ((s : ℂ) • F₀)‖ ^ 2 =
        s ^ 2 * ‖(ħ : ℂ) • cv (some j) F₀ - (((((w a).2.2.2.2 j.1).im * (w a).2.2.1 j : ℝ) : ℂ) * Complex.I) • cv none F₀‖ ^ 2 := fun j => by
      rw [← hmom, map_smul, map_smul, smul_comm (ħ : ℂ), smul_comm (_ * Complex.I), ← smul_sub, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    rw [Finset.sum_congr rfl fun j _ => h2 j, ← Finset.mul_sum]
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
    have h4 : s ^ 2 * ‖cv none F₀‖ ^ 2 = 1 := by rw [hs]; field_simp
    have h5 : s ^ 2 * (CR * (ħ * m ^ 48) * ‖cv none F₀‖ ^ 2) = CR * (ħ * m ^ 48) := by linear_combination CR * (ħ * m ^ 48) * h4
    rw [h5, hm] at h3
    linarith

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.exists_short_lattice
#print axioms RH.GravityLaw.EinsteinLimit.fol_short
