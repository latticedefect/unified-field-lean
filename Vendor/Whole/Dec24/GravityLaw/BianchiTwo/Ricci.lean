import Vendor.Whole.Dec24.GravityLaw.BianchiTwo.Christoffel
import Vendor.Whole.Dec24.GravityLaw.BianchiTwo.Taub

/-!
# Vacuum Bianchi II from Einstein's equations

* `ricci_bianchiTwo`: the Ricci tensor of `−N² dt² + e^(2 b₀)(dx − z dy)² + e^(2 b₁) dy² + e^(2 b₂) dz²`, from the definition.
* `bianchiTwo_isVacuum_iff`: the vacuum equations are the evolution equations
  `b₀'' + b₀'(∑ b' − N'/N) = −½ N² e^(2 b₀ − 2 b₁ − 2 b₂)`, the same with `+½` for `b₁`, `b₂`, and the constraint
  `b₀'b₁' + b₁'b₂' + b₂'b₀' = ¼ N² e^(2 b₀ − 2 b₁ − 2 b₂)`.
* `bianchiTwo_gauge_isVacuum_iff`: in the gauge `N = e^(∑ b)` they are the one-wall system `WallSystem`.

On the proof path: it derives from the field equations the exponential wall `e^(4 b₀)` of the billiard and its strength.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiTwo

open RH.GravityLaw RH.GravityLaw.Calculus
open RH.GravityLaw.Kasner (slab forall_slab differentiableAt_deriv)
open scoped BigOperators Topology Matrix
open Filter

/-! ## 1. The derivatives of the Christoffel symbols -/

/-- The symbols are affine in the ten functions of time. -/
theorem gam_affine (n a₀ a₁ a₂ κ₀ κ₁ κ₂ S T z : ℝ) (k i j : Fin 4) :
    gam n a₀ a₁ a₂ κ₀ κ₁ κ₂ S T z k i j = gam 0 0 0 0 0 0 0 0 0 z k i j +
      n * (gam 1 0 0 0 0 0 0 0 0 z k i j - gam 0 0 0 0 0 0 0 0 0 z k i j) +
      a₀ * (gam 0 1 0 0 0 0 0 0 0 z k i j - gam 0 0 0 0 0 0 0 0 0 z k i j) +
      a₁ * (gam 0 0 1 0 0 0 0 0 0 z k i j - gam 0 0 0 0 0 0 0 0 0 z k i j) +
      a₂ * (gam 0 0 0 1 0 0 0 0 0 z k i j - gam 0 0 0 0 0 0 0 0 0 z k i j) +
      κ₀ * (gam 0 0 0 0 1 0 0 0 0 z k i j - gam 0 0 0 0 0 0 0 0 0 z k i j) +
      κ₁ * (gam 0 0 0 0 0 1 0 0 0 z k i j - gam 0 0 0 0 0 0 0 0 0 z k i j) +
      κ₂ * (gam 0 0 0 0 0 0 1 0 0 z k i j - gam 0 0 0 0 0 0 0 0 0 z k i j) +
      S * (gam 0 0 0 0 0 0 0 1 0 z k i j - gam 0 0 0 0 0 0 0 0 0 z k i j) +
      T * (gam 0 0 0 0 0 0 0 0 1 z k i j - gam 0 0 0 0 0 0 0 0 0 z k i j) := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp only [gam, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-- The `z`-derivative of the symbols. -/
def gamZ (a₀ a₁ κ₀ S T z : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => !![0, 0, 0, 0; 0, 0, -κ₀, 0; 0, -κ₀, 2 * z * κ₀, 0; 0, 0, 0, 0]
  | 1 => !![0, 0, a₁ - a₀, 0; 0, 0, 0, -S; a₁ - a₀, 0, 0, 2 * z * S; 0, -S, 2 * z * S, 0]
  | 2 => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, S; 0, 0, S, 0]
  | 3 => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, -2 * T, 0; 0, 0, 0, 0]

section Symbols

variable {n a₀ a₁ a₂ κ₀ κ₁ κ₂ S T : ℝ → ℝ} {n' a₀' a₁' a₂' κ₀' κ₁' κ₂' S' T' t : ℝ}

theorem hasDerivAt_gam (hn : HasDerivAt n n' t) (h0 : HasDerivAt a₀ a₀' t) (h1 : HasDerivAt a₁ a₁' t)
    (h2 : HasDerivAt a₂ a₂' t) (k0 : HasDerivAt κ₀ κ₀' t) (k1 : HasDerivAt κ₁ κ₁' t) (k2 : HasDerivAt κ₂ κ₂' t)
    (hS : HasDerivAt S S' t) (hT : HasDerivAt T T' t) (z : ℝ) (k i j : Fin 4) :
    HasDerivAt (fun t => gam (n t) (a₀ t) (a₁ t) (a₂ t) (κ₀ t) (κ₁ t) (κ₂ t) (S t) (T t) z k i j)
      (gam n' a₀' a₁' a₂' κ₀' κ₁' κ₂' S' T' z k i j - gam 0 0 0 0 0 0 0 0 0 z k i j) t := by
  have h := ((((((((((hn.mul_const (gam 1 0 0 0 0 0 0 0 0 z k i j - gam 0 0 0 0 0 0 0 0 0 z k i j)).const_add
    (gam 0 0 0 0 0 0 0 0 0 z k i j)).fun_add
    (h0.mul_const (gam 0 1 0 0 0 0 0 0 0 z k i j - gam 0 0 0 0 0 0 0 0 0 z k i j))).fun_add
    (h1.mul_const (gam 0 0 1 0 0 0 0 0 0 z k i j - gam 0 0 0 0 0 0 0 0 0 z k i j))).fun_add
    (h2.mul_const (gam 0 0 0 1 0 0 0 0 0 z k i j - gam 0 0 0 0 0 0 0 0 0 z k i j))).fun_add
    (k0.mul_const (gam 0 0 0 0 1 0 0 0 0 z k i j - gam 0 0 0 0 0 0 0 0 0 z k i j))).fun_add
    (k1.mul_const (gam 0 0 0 0 0 1 0 0 0 z k i j - gam 0 0 0 0 0 0 0 0 0 z k i j))).fun_add
    (k2.mul_const (gam 0 0 0 0 0 0 1 0 0 z k i j - gam 0 0 0 0 0 0 0 0 0 z k i j))).fun_add
    (hS.mul_const (gam 0 0 0 0 0 0 0 1 0 z k i j - gam 0 0 0 0 0 0 0 0 0 z k i j))).fun_add
    (hT.mul_const (gam 0 0 0 0 0 0 0 0 1 z k i j - gam 0 0 0 0 0 0 0 0 0 z k i j)))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => gam_affine _ _ _ _ _ _ _ _ _ z k i j)).congr_deriv ?_
  rw [gam_affine n']
  ring

/-- The symbols are quadratic in `z`. -/
theorem gam_poly (n a₀ a₁ a₂ κ₀ κ₁ κ₂ S T z : ℝ) (k i j : Fin 4) :
    gam n a₀ a₁ a₂ κ₀ κ₁ κ₂ S T z k i j = gam n a₀ a₁ a₂ κ₀ κ₁ κ₂ S T 0 k i j +
      z * (1 / 2 * (gam n a₀ a₁ a₂ κ₀ κ₁ κ₂ S T 1 k i j - gam n a₀ a₁ a₂ κ₀ κ₁ κ₂ S T (-1) k i j)) +
      z ^ 2 * (1 / 2 * (gam n a₀ a₁ a₂ κ₀ κ₁ κ₂ S T 1 k i j + gam n a₀ a₁ a₂ κ₀ κ₁ κ₂ S T (-1) k i j) -
        gam n a₀ a₁ a₂ κ₀ κ₁ κ₂ S T 0 k i j) := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp only [gam, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem gamZ_poly (n a₀ a₁ a₂ κ₀ κ₁ κ₂ S T z : ℝ) (k i j : Fin 4) :
    gamZ a₀ a₁ κ₀ S T z k i j =
      1 / 2 * (gam n a₀ a₁ a₂ κ₀ κ₁ κ₂ S T 1 k i j - gam n a₀ a₁ a₂ κ₀ κ₁ κ₂ S T (-1) k i j) +
      2 * z * (1 / 2 * (gam n a₀ a₁ a₂ κ₀ κ₁ κ₂ S T 1 k i j + gam n a₀ a₁ a₂ κ₀ κ₁ κ₂ S T (-1) k i j) -
        gam n a₀ a₁ a₂ κ₀ κ₁ κ₂ S T 0 k i j) := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp only [gam, gamZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-- The partial derivatives of the symbols. -/
theorem coordPartial_gam {p : Coord 4} (ht : p 0 = t) (hn : HasDerivAt n n' t) (h0 : HasDerivAt a₀ a₀' t)
    (h1 : HasDerivAt a₁ a₁' t) (h2 : HasDerivAt a₂ a₂' t) (k0 : HasDerivAt κ₀ κ₀' t) (k1 : HasDerivAt κ₁ κ₁' t)
    (k2 : HasDerivAt κ₂ κ₂' t) (hS : HasDerivAt S S' t) (hT : HasDerivAt T T' t) (l k i j : Fin 4) :
    coordPartial l (fun q : Coord 4 => gam (n (q 0)) (a₀ (q 0)) (a₁ (q 0)) (a₂ (q 0)) (κ₀ (q 0)) (κ₁ (q 0)) (κ₂ (q 0))
      (S (q 0)) (T (q 0)) (q 3) k i j) p =
      if l = 0 then gam n' a₀' a₁' a₂' κ₀' κ₁' κ₂' S' T' (p 3) k i j - gam 0 0 0 0 0 0 0 0 0 (p 3) k i j
      else if l = 3 then gamZ (a₀ t) (a₁ t) (κ₀ t) (S t) (T t) (p 3) k i j else 0 := by
  subst ht
  have g := fun z => hasDerivAt_gam hn h0 h1 h2 k0 k1 k2 hS hT z k i j
  have e : (fun q : Coord 4 => gam (n (q 0)) (a₀ (q 0)) (a₁ (q 0)) (a₂ (q 0)) (κ₀ (q 0)) (κ₁ (q 0)) (κ₂ (q 0))
      (S (q 0)) (T (q 0)) (q 3) k i j) = _ := funext fun q => gam_poly _ _ _ _ _ _ _ _ _ (q 3) k i j
  rw [e]
  have h := coordPartial_poly (p := p) (g 0) (((g 1).fun_sub (g (-1))).const_mul (1 / 2))
    ((((g 1).fun_add (g (-1))).const_mul (1 / 2)).fun_sub (g 0)) l
  rw [h]
  split_ifs
  · rw [gam_poly n' _ _ _ _ _ _ _ _ (p 3), gam_poly 0 _ _ _ _ _ _ _ _ (p 3)]
    ring
  · rw [gamZ_poly (n (p 0)) _ _ (a₂ (p 0)) _ (κ₁ (p 0)) (κ₂ (p 0))]
  · rfl

end Symbols

/-! ## 2. The algebra of the Ricci tensor -/

/-- The Ricci tensor in the logarithmic rates `n`, `aᵢ`, the second derivatives `cᵢ = bᵢ''`, the squares `A`, `B`, `C` of
the scale factors, and `M = N²`. -/
def ricMat (n a₀ a₁ a₂ c₀ c₁ c₂ A B C M z : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let Y₀ := (c₀ + a₀ * (a₀ + a₁ + a₂ - n)) / M + A / (B * C) / 2
  let Y₁ := (c₁ + a₁ * (a₀ + a₁ + a₂ - n)) / M - A / (B * C) / 2
  let Y₂ := (c₂ + a₂ * (a₀ + a₁ + a₂ - n)) / M - A / (B * C) / 2
  !![n * (a₀ + a₁ + a₂) - (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) - (c₀ + c₁ + c₂), 0, 0, 0;
    0, A * Y₀, -z * (A * Y₀), 0; 0, -z * (A * Y₀), z ^ 2 * (A * Y₀) + B * Y₁, 0; 0, 0, 0, C * Y₂]

theorem ricci_algebra (n n' a₀ a₁ a₂ c₀ c₁ c₂ A B C M z : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hM : M ≠ 0)
    (G : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hG : G = gam n a₀ a₁ a₂ (A * a₀ / M) (B * a₁ / M) (C * a₂ / M) (A / B / 2) (A / C / 2) z)
    (hD0 : ∀ k i j, D 0 k i j = gam n' c₀ c₁ c₂ (A * (c₀ + 2 * a₀ ^ 2 - 2 * n * a₀) / M)
      (B * (c₁ + 2 * a₁ ^ 2 - 2 * n * a₁) / M) (C * (c₂ + 2 * a₂ ^ 2 - 2 * n * a₂) / M)
      (A / B * (a₀ - a₁)) (A / C * (a₀ - a₂)) z k i j - gam 0 0 0 0 0 0 0 0 0 z k i j)
    (hD1 : ∀ k i j, D 1 k i j = 0) (hD2 : ∀ k i j, D 2 k i j = 0)
    (hD3 : ∀ k i j, D 3 k i j = gamZ a₀ a₁ (A * a₀ / M) (A / B / 2) (A / C / 2) z k i j) (k j : Fin 4) :
    ∑ l, (D l l j k - D j l l k + ∑ m, (G m j k * G l l m - G m l k * G l j m)) =
      ricMat n a₀ a₁ a₂ c₀ c₁ c₂ A B C M z k j := by
  subst hG
  fin_cases k <;> fin_cases j <;>
    simp [Fin.sum_univ_four, hD0, hD1, hD2, hD3, gam, gamZ, ricMat] <;> field_simp <;> ring

/-! ## 3. The Ricci tensor -/

section Ricci

variable {N : ℝ → ℝ} {b : Fin 3 → ℝ → ℝ} {p : Coord 4}

theorem hasDerivAt_kappa {N f : ℝ → ℝ} {t : ℝ} (hN : DifferentiableAt ℝ N t) (hN0 : N t ≠ 0)
    (hf : ContDiffAt ℝ 2 f t) :
    HasDerivAt (fun s => Real.exp (2 * f s) * deriv f s / N s ^ 2)
      (Real.exp (2 * f t) * (deriv (deriv f) t + 2 * deriv f t ^ 2 - 2 * (deriv N t / N t) * deriv f t) / N t ^ 2) t := by
  have h := ((hasDerivAt_exp_two (hf.differentiableAt (by norm_num))).fun_mul
    (differentiableAt_deriv hf).hasDerivAt).fun_div (hN.hasDerivAt.fun_pow 2) (pow_ne_zero 2 hN0)
  refine h.congr_deriv ?_
  field_simp
  ring

theorem hasDerivAt_ratio {f h : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) (hh : DifferentiableAt ℝ h t) :
    HasDerivAt (fun s => Real.exp (2 * f s - 2 * h s) / 2)
      (Real.exp (2 * f t) / Real.exp (2 * h t) * (deriv f t - deriv h t)) t := by
  have h := (((hf.hasDerivAt.const_mul 2).fun_sub (hh.hasDerivAt.const_mul 2)).exp).div_const 2
  refine h.congr_deriv ?_
  rw [Real.exp_sub]
  ring

/-- **The Ricci tensor of the Bianchi II metric.** -/
theorem ricci_bianchiTwo (hNc : ContDiffAt ℝ 2 N (p 0)) (hN : N (p 0) ≠ 0) (hb : ∀ i, ContDiffAt ℝ 2 (b i) (p 0))
    (k j : Fin 4) :
    ricci (bianchiTwo N b) k j p = ricMat (deriv N (p 0) / N (p 0)) (deriv (b 0) (p 0)) (deriv (b 1) (p 0))
      (deriv (b 2) (p 0)) (deriv (deriv (b 0)) (p 0)) (deriv (deriv (b 1)) (p 0)) (deriv (deriv (b 2)) (p 0))
      (Real.exp (2 * b 0 (p 0))) (Real.exp (2 * b 1 (p 0))) (Real.exp (2 * b 2 (p 0))) (N (p 0) ^ 2) (p 3) k j := by
  have hc : Tendsto (fun q : Coord 4 => q 0) (𝓝 p) (𝓝 (p 0)) := (continuous_apply 0).continuousAt
  have hev : ∀ {f : ℝ → ℝ}, ContDiffAt ℝ 2 f (p 0) → ∀ᶠ q : Coord 4 in 𝓝 p, DifferentiableAt ℝ f (q 0) := fun h =>
    hc.eventually ((h.eventually (by simp)).mono fun _ hs => hs.differentiableAt (by norm_num))
  have hG : ∀ l i j, christoffel (bianchiTwo N b) l i j =ᶠ[𝓝 p] Gam N b l i j := fun l i j => by
    filter_upwards [hc.eventually (hNc.continuousAt.eventually_ne hN), hev hNc, hev (hb 0), hev (hb 1), hev (hb 2)]
      with q h1 h2 h3 h4 h5
    exact christoffel_bianchiTwo h1 h2 (fun i => by fin_cases i <;> assumption) l i j
  rw [ricci_of_eventuallyEq hG]
  have hNd := hNc.differentiableAt (by norm_num)
  have hbd := fun i => (hb i).differentiableAt (by norm_num)
  have hn : HasDerivAt (fun t => deriv N t / N t) (deriv (fun t => deriv N t / N t) (p 0)) (p 0) :=
    ((differentiableAt_deriv hNc).fun_div hNd hN).hasDerivAt
  have hd := fun i => (differentiableAt_deriv (hb i)).hasDerivAt
  have key := coordPartial_gam (p := p) rfl hn (hd 0) (hd 1) (hd 2) (hasDerivAt_kappa hNd hN (hb 0))
    (hasDerivAt_kappa hNd hN (hb 1)) (hasDerivAt_kappa hNd hN (hb 2)) (hasDerivAt_ratio (hbd 0) (hbd 1))
    (hasDerivAt_ratio (hbd 0) (hbd 2))
  refine ricci_algebra _ (deriv (fun t => deriv N t / N t) (p 0)) _ _ _ _ _ _ _ _ _ _ _ (Real.exp_ne_zero _)
    (Real.exp_ne_zero _) (Real.exp_ne_zero _) (pow_ne_zero 2 hN) (fun k => Matrix.of fun i j => Gam N b k i j p)
    (fun l k => Matrix.of fun i j => coordPartial l (Gam N b k i j) p) ?_ ?_ ?_ ?_ ?_ k j
  · funext k i j
    simp only [Matrix.of_apply, Gam, Real.exp_sub]
  · intro k i j
    exact (key 0 k i j).trans (if_pos rfl)
  · intro k i j
    exact (key 1 k i j).trans (by simp)
  · intro k i j
    exact (key 2 k i j).trans (by simp)
  · intro k i j
    refine (key 3 k i j).trans ?_
    simp [Real.exp_sub]

/-- **The vacuum equations at a point.** -/
theorem ricci_bianchiTwo_eq_zero_iff (hNc : ContDiffAt ℝ 2 N (p 0)) (hN : N (p 0) ≠ 0)
    (hb : ∀ i, ContDiffAt ℝ 2 (b i) (p 0)) :
    (∀ k j, ricci (bianchiTwo N b) k j p = 0) ↔
      (deriv (deriv (b 0)) (p 0) + deriv (b 0) (p 0) * (∑ i, deriv (b i) (p 0) - deriv N (p 0) / N (p 0)) =
          -(1 / 2) * (N (p 0) ^ 2 * Real.exp (2 * b 0 (p 0) - 2 * b 1 (p 0) - 2 * b 2 (p 0))) ∧
        deriv (deriv (b 1)) (p 0) + deriv (b 1) (p 0) * (∑ i, deriv (b i) (p 0) - deriv N (p 0) / N (p 0)) =
          1 / 2 * (N (p 0) ^ 2 * Real.exp (2 * b 0 (p 0) - 2 * b 1 (p 0) - 2 * b 2 (p 0))) ∧
        deriv (deriv (b 2)) (p 0) + deriv (b 2) (p 0) * (∑ i, deriv (b i) (p 0) - deriv N (p 0) / N (p 0)) =
          1 / 2 * (N (p 0) ^ 2 * Real.exp (2 * b 0 (p 0) - 2 * b 1 (p 0) - 2 * b 2 (p 0))) ∧
        deriv (b 0) (p 0) * deriv (b 1) (p 0) + deriv (b 1) (p 0) * deriv (b 2) (p 0) +
            deriv (b 2) (p 0) * deriv (b 0) (p 0) =
          1 / 4 * (N (p 0) ^ 2 * Real.exp (2 * b 0 (p 0) - 2 * b 1 (p 0) - 2 * b 2 (p 0)))) := by
  simp only [ricci_bianchiTwo hNc hN hb, Fin.sum_univ_three, Real.exp_sub]
  have hA := Real.exp_ne_zero (2 * b 0 (p 0))
  have hB := Real.exp_ne_zero (2 * b 1 (p 0))
  have hC := Real.exp_ne_zero (2 * b 2 (p 0))
  have hM := pow_ne_zero 2 hN
  generalize Real.exp (2 * b 0 (p 0)) = A at *
  generalize Real.exp (2 * b 1 (p 0)) = B at *
  generalize Real.exp (2 * b 2 (p 0)) = C at *
  generalize deriv N (p 0) / N (p 0) = n
  generalize N (p 0) ^ 2 = M at *
  generalize deriv (deriv (b 0)) (p 0) = c₀
  generalize deriv (deriv (b 1)) (p 0) = c₁
  generalize deriv (deriv (b 2)) (p 0) = c₂
  generalize deriv (b 0) (p 0) = a₀
  generalize deriv (b 1) (p 0) = a₁
  generalize deriv (b 2) (p 0) = a₂
  generalize p 3 = z
  have hV : A / (B * C) = A / B / C := by rw [div_div]
  constructor
  · intro h
    have h11 : A * ((c₀ + a₀ * (a₀ + a₁ + a₂ - n)) / M + A / (B * C) / 2) = 0 := h 1 1
    have h22 : z ^ 2 * (A * ((c₀ + a₀ * (a₀ + a₁ + a₂ - n)) / M + A / (B * C) / 2)) +
      B * ((c₁ + a₁ * (a₀ + a₁ + a₂ - n)) / M - A / (B * C) / 2) = 0 := h 2 2
    have h33 : C * ((c₂ + a₂ * (a₀ + a₁ + a₂ - n)) / M - A / (B * C) / 2) = 0 := h 3 3
    have h00 : n * (a₀ + a₁ + a₂) - (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) - (c₀ + c₁ + c₂) = 0 := h 0 0
    rw [h11, mul_zero, zero_add] at h22
    have y0 := (mul_eq_zero.1 h11).resolve_left hA
    have y1 := (mul_eq_zero.1 h22).resolve_left hB
    have y2 := (mul_eq_zero.1 h33).resolve_left hC
    rw [hV] at y0 y1 y2
    generalize A / B / C = V at *
    field_simp at y0 y1 y2
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩ k j
    have y0 : (c₀ + a₀ * (a₀ + a₁ + a₂ - n)) / M + A / (B * C) / 2 = 0 := by
      rw [hV, h0]; generalize A / B / C = V; field_simp; ring
    have y1 : (c₁ + a₁ * (a₀ + a₁ + a₂ - n)) / M - A / (B * C) / 2 = 0 := by
      rw [hV, h1]; generalize A / B / C = V; field_simp; ring
    have y2 : (c₂ + a₂ * (a₀ + a₁ + a₂ - n)) / M - A / (B * C) / 2 = 0 := by
      rw [hV, h2]; generalize A / B / C = V; field_simp; ring
    have y : n * (a₀ + a₁ + a₂) - (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) - (c₀ + c₁ + c₂) = 0 := by
      linear_combination -h0 - h1 - h2 + 2 * h3
    simp only [ricMat, y0, y1, y2, y]
    fin_cases k <;> fin_cases j <;> simp

end Ricci

/-! ## 4. The vacuum equations on a time interval -/

/-- **Vacuum Bianchi II.** For `N`, `bᵢ` of class `C²` on an open set of times with `N ≠ 0`, Einstein's vacuum equations are
three evolution equations and one constraint. -/
theorem bianchiTwo_isVacuum_iff {N : ℝ → ℝ} {b : Fin 3 → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hNc : ContDiffOn ℝ 2 N I) (hN : ∀ t ∈ I, N t ≠ 0) (hb : ∀ i, ContDiffOn ℝ 2 (b i) I) :
    IsVacuum (bianchiTwo N b) (slab I) ↔ ∀ t ∈ I,
      deriv (deriv (b 0)) t + deriv (b 0) t * (∑ i, deriv (b i) t - deriv N t / N t) =
          -(1 / 2) * (N t ^ 2 * Real.exp (2 * b 0 t - 2 * b 1 t - 2 * b 2 t)) ∧
        deriv (deriv (b 1)) t + deriv (b 1) t * (∑ i, deriv (b i) t - deriv N t / N t) =
          1 / 2 * (N t ^ 2 * Real.exp (2 * b 0 t - 2 * b 1 t - 2 * b 2 t)) ∧
        deriv (deriv (b 2)) t + deriv (b 2) t * (∑ i, deriv (b i) t - deriv N t / N t) =
          1 / 2 * (N t ^ 2 * Real.exp (2 * b 0 t - 2 * b 1 t - 2 * b 2 t)) ∧
        deriv (b 0) t * deriv (b 1) t + deriv (b 1) t * deriv (b 2) t + deriv (b 2) t * deriv (b 0) t =
          1 / 4 * (N t ^ 2 * Real.exp (2 * b 0 t - 2 * b 1 t - 2 * b 2 t)) := by
  rw [← forall_slab]
  refine forall₂_congr fun _ hx => ?_
  have hn := hI.mem_nhds hx
  exact ricci_bianchiTwo_eq_zero_iff (hNc.contDiffAt hn) (hN _ hx) fun i => (hb i).contDiffAt hn

/-- **In the gauge `N = e^(∑ b)` the vacuum equations are one exponential wall**: `b₀'' = −½ e^(4 b₀)`,
`b₁'' = b₂'' = ½ e^(4 b₀)`, with the constraint `b₀'b₁' + b₁'b₂' + b₂'b₀' = ¼ e^(4 b₀)`. -/
theorem bianchiTwo_gauge_isVacuum_iff {b : Fin 3 → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hb : ∀ i, ContDiffOn ℝ 2 (b i) I) :
    IsVacuum (bianchiTwo (fun t => Real.exp (∑ i, b i t)) b) (slab I) ↔ WallSystem b I := by
  have hS : ContDiffOn ℝ 2 (fun t => ∑ i, b i t) I := ContDiffOn.sum fun i _ => hb i
  rw [bianchiTwo_isVacuum_iff hI hS.exp (fun _ _ => Real.exp_ne_zero _) hb]
  refine forall₂_congr fun t ht => ?_
  have hd : ∀ i, DifferentiableAt ℝ (b i) t := fun i =>
    ((hb i).contDiffAt (hI.mem_nhds ht)).differentiableAt (by norm_num)
  have h1 : deriv (fun t => Real.exp (∑ i, b i t)) t / Real.exp (∑ i, b i t) = ∑ i, deriv (b i) t := by
    have h2 : HasDerivAt (fun t => ∑ i, b i t) (∑ i, deriv (b i) t) t :=
      HasDerivAt.fun_sum fun i _ => (hd i).hasDerivAt
    rw [h2.exp.deriv]
    field_simp
  have h3 : Real.exp (∑ i, b i t) ^ 2 * Real.exp (2 * b 0 t - 2 * b 1 t - 2 * b 2 t) = Real.exp (4 * b 0 t) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Fin.sum_univ_three]
    congr 1
    push_cast
    ring
  rw [h1, h3]
  simp

end RH.GravityLaw.BianchiTwo
