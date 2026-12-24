import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.OrbTerms

/-!
# Convergence of the sum over the closed orbits

* `summable_orbit`: `∑_{O, r} e^{−σ (r+1) ℓ(O)}` converges for `σ > 1`.
* `orbW`: the weight `ℓ(O)/(e^{ℓ/2} − δ e^{−ℓ/2})` of the orbit `O` run `r + 1` times, `ℓ = (r + 1) ℓ(O)`; `orbW_le`: it is at most
  `C e^{−(½ − η) ℓ}`.
* `summable_orbW`: against a function `O(e^{−(½ + η)|t|})` the orbit sum converges absolutely.

On the proof path: the orbit term of the trace formula converges on the whole class of test functions.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped Topology Real
open Filter Set RH.BilliardBound

/-- The length of the repeated orbit. -/
def ellO (p : OrbT × ℕ) : ℝ := (p.2 + 1) * lenT p.1

theorem ellO_pos (p : OrbT × ℕ) : 0 < ellO p := by have := lenT_pos p.1; unfold ellO; positivity

/-- The orbit as a periodic point with a period. -/
def orbFix (p : OrbT × ℕ) : Σ n : ℕ, Fix (n + 1) :=
  ⟨perT (xO p.1) * (p.2 + 1) - 1, xO p.1, by
    have hx := xO_mem p.1
    have hp := perT_pos hx
    refine ⟨hx.1, ?_⟩
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))]
    exact (show Function.IsPeriodicPt gaussMap (perT (xO p.1)) (xO p.1) from perT_fix _).mul_const (p.2 + 1)⟩

theorem orbFix_fst (p : OrbT × ℕ) : (orbFix p).1 + 1 = perT (xO p.1) * (p.2 + 1) :=
  Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by have hp := perT_pos (xO_mem p.1); positivity))

theorem orbFix_injective : Function.Injective orbFix := fun p q h => by
  have h1 : xO p.1 = xO q.1 := congrArg (fun a : Σ n : ℕ, Fix (n + 1) => (a.2 : ℝ)) h
  have h2 := congrArg (fun a : Σ n : ℕ, Fix (n + 1) => a.1 + 1) h
  simp only [orbFix_fst] at h2
  rw [h1] at h2
  have h3 := Nat.eq_of_mul_eq_mul_left (perT_pos (xO_mem q.1)) h2
  exact Prod.ext (Subtype.ext (by rw [xO_orbit p.1, xO_orbit q.1, h1])) (by omega)

theorem mult_orbFix (p : OrbT × ℕ) : mult ((orbFix p).1 + 1) (orbFix p).2 = Real.exp (ellO p / 2) := by
  have hx := xO_mem p.1
  show mult ((orbFix p).1 + 1) (xO p.1) = _
  rw [orbFix_fst]
  rw [mul_comm, mult_iterate (perT_fix _), ellO, lenT_eq, show ((p.2 : ℝ) + 1) * (2 * Real.log (lamT (xO p.1))) / 2 =
    ((p.2 + 1 : ℕ) : ℝ) * Real.log (lamT (xO p.1)) by push_cast; ring, Real.exp_nat_mul, Real.exp_log (by linarith [one_lt_lamT hx])]
  rfl

theorem summable_fix {σ : ℝ} (hσ : 1 < σ) : Summable fun a : Σ n : ℕ, Fix (n + 1) => mult (a.1 + 1) a.2 ^ (-(2 * σ)) := by
  set a : ℝ := 2 ^ (-(σ - 1)) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hpos : ∀ (n : ℕ) (x : Fix (n + 1)), 1 ≤ mult (n + 1) x := fun n x => one_le_mult _ (orbit_mem n.succ_ne_zero x.2.1 x.2.2)
  -- the geometric factor
  have hle : ∀ (n : ℕ) (x : Fix (n + 1)), mult (n + 1) x ^ (-(2 * σ)) ≤ a ^ n * (mult (n + 1) x ^ 2)⁻¹ := fun n x => by
    have h1 := hpos n x
    have h0 : 0 < mult (n + 1) x := by linarith
    have h2 := two_pow_le_mult ((n + 1) / 2) ((n + 1) % 2) (orbit_mem n.succ_ne_zero x.2.1 x.2.2)
    rw [Nat.div_add_mod] at h2
    have e : mult (n + 1) x ^ (-(2 * σ)) = mult (n + 1) x ^ (-(2 * (σ - 1))) * (mult (n + 1) x ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg h0.le, ← Real.rpow_add h0]; congr 1; push_cast; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc mult (n + 1) x ^ (-(2 * (σ - 1))) ≤ ((2 : ℝ) ^ ((n + 1) / 2)) ^ (-(2 * (σ - 1))) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)
      _ = a ^ (2 * ((n + 1) / 2)) := by
          rw [ha, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
      _ ≤ a ^ n := pow_le_pow_of_le_one ha0.le ha1.le (by omega)
  have hnn : 0 ≤ fun a : Σ n : ℕ, Fix (n + 1) => mult (a.1 + 1) a.2 ^ (-(2 * σ)) := fun a =>
    Real.rpow_nonneg (by linarith [hpos a.1 a.2]) _
  refine (summable_sigma_of_nonneg hnn).2 ⟨fun n => ?_, ?_⟩
  · exact Summable.of_nonneg_of_le (fun x => hnn ⟨n, x⟩) (hle n) ((summable_mult n.succ_ne_zero).1.mul_left _)
  · refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun x => hnn ⟨n, x⟩) (fun n => ?_)
      ((summable_geometric_of_lt_one ha0.le ha1).mul_right 2)
    have h1 : Summable fun x : Fix (n + 1) => mult (n + 1) x ^ (-(2 * σ)) :=
      Summable.of_nonneg_of_le (fun x => hnn ⟨n, x⟩) (hle n) ((summable_mult n.succ_ne_zero).1.mul_left _)
    refine (h1.tsum_le_tsum (hle n) ((summable_mult n.succ_ne_zero).1.mul_left _)).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (summable_mult n.succ_ne_zero).2 (by positivity)

/-- **The orbit sum converges** for exponents greater than `1`. -/
theorem summable_orbit {σ : ℝ} (hσ : 1 < σ) : Summable fun p : OrbT × ℕ => Real.exp (-(σ * ellO p)) := by
  refine ((summable_fix hσ).comp_injective orbFix_injective).congr fun p => ?_
  simp only [Function.comp]
  rw [mult_orbFix, ← Real.exp_mul]
  congr 1; ring

/-- The weight of a repeated orbit. -/
def orbW (p : OrbT × ℕ) : ℝ := lenT p.1 / wtT (sgnT p.1 (p.2 + 1)) (ellO p)

theorem orbW_pos (p : OrbT × ℕ) : 0 < orbW p := div_pos (lenT_pos _) (wtT_pos (sgnT_le _ _).1 (ellO_pos p))

theorem ell_lower (p : OrbT × ℕ) : 9 / 4 ≤ Real.exp (ellO p) := by
  have h1 := three_halves_le_mult (perT_pos (xO_mem p.1)).ne' (show xO p.1 ∈ Fix (perT (xO p.1)) from ⟨(xO_mem p.1).1, perT_fix _⟩)
  have h2 : (3 / 2 : ℝ) ≤ lamT (xO p.1) := h1
  have h3 : Real.exp (ellO p) = (lamT (xO p.1) ^ 2) ^ (p.2 + 1) := by
    rw [← pow_mul, lamT_pow p.1 (p.2 + 1), ellO]; push_cast; rfl
  rw [h3]
  have h4 : 9 / 4 ≤ lamT (xO p.1) ^ 2 := by nlinarith
  exact h4.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero _))

/-- The weight against the exponential. -/
theorem orbW_le {η : ℝ} (hη : 0 < η) (p : OrbT × ℕ) : orbW p ≤ 2 / η * Real.exp (-((1 / 2 - η) * ellO p)) := by
  have hℓ := ellO_pos p
  have h1 := ell_lower p
  have h2 := (sgnT_le p.1 (p.2 + 1)).1
  set ℓ := ellO p
  have he : Real.exp ℓ = Real.exp (ℓ / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hq := Real.exp_pos (ℓ / 2)
  have h3 : Real.exp (ℓ / 2) / 2 ≤ wtT (sgnT p.1 (p.2 + 1)) ℓ := by
    have h4 : Real.exp (-(ℓ / 2)) ≤ Real.exp (ℓ / 2) / 2 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ hq]; nlinarith
    have h5 := Real.exp_pos (-(ℓ / 2))
    unfold wtT; nlinarith
  have h6 : lenT p.1 ≤ ℓ := by
    have := lenT_pos p.1
    have h7 : (0 : ℝ) ≤ p.2 := p.2.cast_nonneg
    show lenT p.1 ≤ (p.2 + 1) * lenT p.1
    nlinarith
  have h8 : ℓ ≤ 1 / η * Real.exp (η * ℓ) := by
    have := Real.add_one_le_exp (η * ℓ)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hη]; linarith
  calc orbW p ≤ ℓ / (Real.exp (ℓ / 2) / 2) := div_le_div₀ hℓ.le h6 (by positivity) h3
    _ ≤ (1 / η * Real.exp (η * ℓ)) / (Real.exp (ℓ / 2) / 2) := by gcongr
    _ = 2 / η * Real.exp (-((1 / 2 - η) * ℓ)) := by
        rw [show -((1 / 2 - η) * ℓ) = η * ℓ - ℓ / 2 by ring, Real.exp_sub]; field_simp

/-- **Absolute convergence of the orbit term** on exponentially decaying functions, with a bound independent of the function. -/
theorem summable_orbW {η : ℝ} (hη : 0 < η) : Summable fun p : OrbT × ℕ => orbW p * Real.exp (-((1 / 2 + η) * ellO p)) := by
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (orbW_pos p).le (Real.exp_pos _).le) (fun p => ?_)
    ((summable_orbit (σ := 1 + η / 2) (by linarith)).mul_left (2 / (η / 2)))
  have h := orbW_le (half_pos hη) p
  calc orbW p * Real.exp (-((1 / 2 + η) * ellO p)) ≤ (2 / (η / 2) * Real.exp (-((1 / 2 - η / 2) * ellO p))) * Real.exp (-((1 / 2 + η) * ellO p)) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end RH.GravityLaw.ClassicalLimit
