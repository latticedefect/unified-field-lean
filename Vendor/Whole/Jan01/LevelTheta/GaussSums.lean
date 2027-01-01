import Vendor.Whole.Jan01.LevelTheta.CosetPoisson
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# The Gauss sums of a lattice: vanishing off `L` and completing the square

Tom, 2027-01-01: "Go on" (the level-`N` theta build, `dag/plans/2027-01-01_level_N_theta_plan.md`, step 5, G1 and G2).

`CosetPoisson.theta_gamma` writes `Θ_L(γτ)` as `covol⁻¹ (τ'/i)^{n/2} ∑_{m ∈ L*} e^{πiτ'|m|²} G_c(a, m)` with the finite Gauss
sums `G_c(a, m) = ∑_{x ∈ L/cL} e^{πi(a/c)|x|²} e^{2πi⟨x, m⟩/c}` (`gaussSumL`). Here, for `L` even and integral:

* **`sum_translate`**: a sum over the representatives of `L/cL` of a function constant on cosets of `cL` is unchanged by
  translating by any `t ∈ L` (the translation permutes the classes).
* **`gaussTerm_shift`**: `e^{πi(a/c)|x+cy|²}e^{2πi⟨x+cy, m⟩/c} = (the same at x)·e^{2πi⟨y,m⟩}e^{2πia⟨x,y⟩}e^{πiac|y|²}`.
* **`gauss_vanish`** (G1): if `m ∈ L*` and `w` has `cw ∈ L`, `⟨L, w⟩ ⊆ ℤ` and `c|w|² ∈ 2ℤ` (for `w ∈ L*` these hold when
  the level divides `c`), then `G_c(a, m) = e^{2πi⟨w, m⟩} G_c(a, m)`: so `G_c(a, m) = 0` unless `⟨w, m⟩ ∈ ℤ`.
* **`gauss_square`** (G2): if `m ∈ L` and `ad − bc = 1`, then `G_c(a, m) = e^{−πi(d/c)|m|²} G_c(a, 0)`: completing the
  square, `x ↦ x + dm`, with `ad ≡ 1 (mod c)`.

With these the sum over `L*` in `theta_gamma` collapses to `G_c(a, 0) Θ_L(τ)` (plan step 5); what is left is the value of
`G_c(a, 0)` (G3).
-/

set_option autoImplicit false

open Complex Module

namespace RH.LevelTheta

section Translate

variable {E : Type*} [AddCommGroup E] [Module ℤ E] (L : Submodule ℤ E) [Module.Free ℤ L] [Module.Finite ℤ L]

theorem rep_congr (c : ℕ) [NeZero c] {k k' : Module.Free.ChooseBasisIndex ℤ L → Fin c} (ν : L)
    (h : rep L c k = rep L c k' + (c : ℤ) • ν) : k = k' := by
  have : cosetEquiv L c (k, 0) = cosetEquiv L c (k', ν) := by
    simp only [cosetEquiv, Equiv.coe_fn_mk, smul_zero, add_zero]; exact h
  exact congrArg Prod.fst ((cosetEquiv L c).injective this)

/-- **Sums over `L/cL` are invariant under translation** by `t ∈ L`, for `f` constant on cosets of `cL`. -/
theorem sum_translate (c : ℕ) [NeZero c] {M : Type*} [AddCommMonoid M] (f : L → M)
    (hf : ∀ x ℓ : L, f (x + (c : ℤ) • ℓ) = f x) (t : L) :
    ∑ k, f (rep L c k + t) = ∑ k, f (rep L c k) := by
  let σ : (Module.Free.ChooseBasisIndex ℤ L → Fin c) → (Module.Free.ChooseBasisIndex ℤ L → Fin c) :=
    fun k => ((cosetEquiv L c).symm (rep L c k + t)).1
  have hσ : ∀ k, ∃ μ : L, rep L c k + t = rep L c (σ k) + (c : ℤ) • μ := by
    intro k
    refine ⟨((cosetEquiv L c).symm (rep L c k + t)).2, ?_⟩
    have := (cosetEquiv L c).apply_symm_apply (rep L c k + t)
    simp only [cosetEquiv, Equiv.coe_fn_mk] at this
    exact this.symm
  have hinj : Function.Injective σ := by
    intro k k' hkk
    obtain ⟨μ1, h1⟩ := hσ k
    obtain ⟨μ2, h2⟩ := hσ k'
    rw [hkk] at h1
    apply rep_congr L c (μ1 - μ2)
    have e1 : rep L c k = rep L c (σ k') + (c : ℤ) • μ1 - t := eq_sub_of_add_eq h1
    have e2 : rep L c k' = rep L c (σ k') + (c : ℤ) • μ2 - t := eq_sub_of_add_eq h2
    rw [e1, e2, smul_sub]; abel
  let e := Equiv.ofBijective σ hinj.bijective_of_finite
  calc ∑ k, f (rep L c k + t) = ∑ k, f (rep L c (σ k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        obtain ⟨μ, h⟩ := hσ k
        rw [h, hf]
    _ = ∑ k, f (rep L c k) := Equiv.sum_comp e (fun k => f (rep L c k))

end Translate

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- The summand of the Gauss sum. -/
noncomputable def gaussTerm (c : ℕ) (a : ℤ) (m x : ℝⁿ) : ℂ :=
  cexp ((Real.pi : ℂ) * I * ((a : ℂ) / c) * ((‖x‖ ^ 2 : ℝ) : ℂ)) * cexp (2 * Real.pi * I * inner ℝ ((1 / (c : ℝ)) • x) m)

theorem gaussSumL_eq (L : Submodule ℤ ℝⁿ) [Module.Free ℤ L] [Module.Finite ℤ L] (c : ℕ) (a : ℤ) (m : ℝⁿ) :
    gaussSumL L c a m = ∑ k, gaussTerm c a m ((rep L c k : L) : ℝⁿ) := rfl

theorem gaussTerm_shift (c : ℕ) (hc : (c : ℝ) ≠ 0) (a : ℤ) (m x y : ℝⁿ) :
    gaussTerm c a m (x + (c : ℝ) • y) = gaussTerm c a m x * cexp (2 * Real.pi * I * inner ℝ y m) *
      cexp (2 * Real.pi * I * (a * inner ℝ x y)) * cexp ((Real.pi : ℂ) * I * (a * c * ‖y‖ ^ 2)) := by
  unfold gaussTerm
  simp only [← Complex.exp_add]
  congr 1
  rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, smul_add, inner_add_left, inner_smul_left,
    inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real, Real.norm_natCast]
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  push_cast
  field_simp
  ring

theorem exp_two_pi_int (k : ℤ) : cexp (2 * Real.pi * I * (k : ℂ)) = 1 := by
  rw [show 2 * (Real.pi : ℂ) * I * k = k * (2 * Real.pi * I) by ring, Complex.exp_int_mul_two_pi_mul_I]

/-- The shift phases vanish on `x + cy` when `⟨y, m⟩, ⟨x, y⟩ ∈ ℤ` and `c|y|² ∈ 2ℤ`. -/
theorem gaussTerm_shift_int (c : ℕ) (hc : (c : ℝ) ≠ 0) (a : ℤ) (m x y : ℝⁿ) (k1 k2 k3 : ℤ)
    (h1 : inner ℝ y m = k1) (h2 : inner ℝ x y = k2) (h3 : (c : ℝ) * ‖y‖ ^ 2 = 2 * k3) :
    gaussTerm c a m (x + (c : ℝ) • y) = gaussTerm c a m x := by
  rw [gaussTerm_shift c hc, h1, h2]
  have e3 : (Real.pi : ℂ) * I * (a * c * ((‖y‖ : ℝ) : ℂ) ^ 2) = 2 * Real.pi * I * ((a * k3 : ℤ) : ℂ) := by
    have : ((c : ℝ) * ‖y‖ ^ 2 : ℝ) = 2 * k3 := h3
    have hC : (c : ℂ) * ((‖y‖ : ℝ) : ℂ) ^ 2 = 2 * (k3 : ℂ) := by exact_mod_cast this
    push_cast
    linear_combination (Real.pi : ℂ) * I * a * hC
  rw [e3]
  have e2 : 2 * (Real.pi : ℂ) * I * ((a : ℂ) * ((k2 : ℝ) : ℂ)) = 2 * Real.pi * I * ((a * k2 : ℤ) : ℂ) := by push_cast; ring
  rw [e2, show ((k1 : ℝ) : ℂ) = ((k1 : ℤ) : ℂ) by push_cast; ring, exp_two_pi_int, exp_two_pi_int, exp_two_pi_int]
  ring

section Sums

theorem zsmul_eq_smul (c : ℕ) (v : EuclideanSpace ℝ (Fin n)) : ((c : ℤ) • v) = ((c : ℝ) • v) := by
  rw [← Int.cast_smul_eq_zsmul ℝ]; simp

/-- For `m ∈ L*` the Gauss summand is constant on cosets of `cL`. -/
theorem gaussTerm_coset (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [Module.Free ℤ L] [Module.Finite ℤ L]
    (hint : ∀ x y : L, ∃ k : ℤ, inner ℝ (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) = k)
    (hev : ∀ x : L, ∃ k : ℤ, ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 2 * k)
    (c : ℕ) [NeZero c] (a : ℤ) (m : ℝⁿ) (hm : ∀ ℓ : L, ∃ k : ℤ, inner ℝ (ℓ : ℝⁿ) m = k)
    (x ℓ : L) : gaussTerm c a m ((x + (c : ℤ) • ℓ : L) : ℝⁿ) = gaussTerm c a m (x : ℝⁿ) := by
  have hc : (c : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne c
  obtain ⟨k1, h1⟩ := hm ℓ
  obtain ⟨k2, h2⟩ := hint x ℓ
  obtain ⟨k3, h3⟩ := hev ℓ
  rw [Submodule.coe_add, Submodule.coe_smul_of_tower, zsmul_eq_smul]
  exact gaussTerm_shift_int c hc a m x ℓ k1 k2 (c * k3) h1 h2 (by rw [h3]; push_cast; ring)

/-- **G1**: `G_c(a, m) = e^{2πi⟨w, m⟩} G_c(a, m)` for `m ∈ L*` and `w` with `cw ∈ L`, `⟨L, w⟩ ⊆ ℤ`, `c|w|² ∈ 2ℤ`. -/
theorem gauss_vanish (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [Module.Free ℤ L] [Module.Finite ℤ L]
    (hint : ∀ x y : L, ∃ k : ℤ, inner ℝ (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) = k)
    (hev : ∀ x : L, ∃ k : ℤ, ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 2 * k)
    (c : ℕ) [NeZero c] (a : ℤ) (m : ℝⁿ) (hm : ∀ ℓ : L, ∃ k : ℤ, inner ℝ (ℓ : ℝⁿ) m = k)
    (w : ℝⁿ) (hw : (c : ℝ) • w ∈ L) (hxw : ∀ x : L, ∃ k : ℤ, inner ℝ (x : ℝⁿ) w = k)
    (hcw : ∃ k : ℤ, (c : ℝ) * ‖w‖ ^ 2 = 2 * k) :
    gaussSumL L c a m = cexp (2 * Real.pi * I * inner ℝ w m) * gaussSumL L c a m := by
  have hc : (c : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne c
  simp only [gaussSumL_eq]
  have ht := sum_translate L c (fun x : L => gaussTerm c a m (x : ℝⁿ)) (gaussTerm_coset L hint hev c a m hm)
    ⟨(c : ℝ) • w, hw⟩
  conv_lhs => rw [← ht]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨k2, h2⟩ := hxw (rep L c k)
  obtain ⟨k3, h3⟩ := hcw
  simp only [Submodule.coe_add]
  rw [gaussTerm_shift c hc, h2]
  have e3 : (Real.pi : ℂ) * I * (a * c * ((‖w‖ : ℝ) : ℂ) ^ 2) = 2 * Real.pi * I * ((a * k3 : ℤ) : ℂ) := by
    have hC : (c : ℂ) * ((‖w‖ : ℝ) : ℂ) ^ 2 = 2 * (k3 : ℂ) := by exact_mod_cast h3
    push_cast
    linear_combination (Real.pi : ℂ) * I * a * hC
  have e2 : 2 * (Real.pi : ℂ) * I * ((a : ℂ) * ((k2 : ℝ) : ℂ)) = 2 * Real.pi * I * ((a * k2 : ℤ) : ℂ) := by push_cast; ring
  rw [e3, e2, exp_two_pi_int, exp_two_pi_int]
  ring

/-- **G2**: for `m ∈ L` and `ad − bc = 1`, `G_c(a, m) = e^{−πi(d/c)|m|²} G_c(a, 0)`. -/
theorem gauss_square (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [Module.Free ℤ L] [Module.Finite ℤ L]
    (hint : ∀ x y : L, ∃ k : ℤ, inner ℝ (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) = k)
    (hev : ∀ x : L, ∃ k : ℤ, ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 2 * k)
    (c : ℕ) [NeZero c] (a b d : ℤ) (hdet : a * d - b * c = 1) (m : L) :
    gaussSumL L c a (m : ℝⁿ) = cexp (-((Real.pi : ℂ) * I * ((d : ℂ) / c) * ((‖(m : ℝⁿ)‖ ^ 2 : ℝ) : ℂ))) * gaussSumL L c a (0 : ℝⁿ) := by
  have hc : (c : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have h0 : ∀ ℓ : L, ∃ k : ℤ, inner ℝ (ℓ : ℝⁿ) (0 : ℝⁿ) = k := fun ℓ => ⟨0, by simp⟩
  simp only [gaussSumL_eq]
  have ht := sum_translate L c (fun x : L => gaussTerm c a 0 (x : ℝⁿ)) (gaussTerm_coset L hint hev c a 0 h0) (d • m)
  rw [← ht, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨k2, h2⟩ := hint (rep L c k) m
  obtain ⟨k3, h3⟩ := hev m
  have hsm : ((d • m : L) : ℝⁿ) = (d : ℝ) • (m : ℝⁿ) := by
    rw [Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℝ]
  simp only [gaussTerm, Submodule.coe_add, hsm, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, inner_smul_left, RCLike.conj_to_real, h2]
  have hn : ‖((rep L c k : L) : ℝⁿ) + (d : ℝ) • (m : ℝⁿ)‖ ^ 2 =
      ‖((rep L c k : L) : ℝⁿ)‖ ^ 2 + 2 * d * k2 + d ^ 2 * (2 * k3) := by
    rw [norm_add_sq_real, inner_smul_right, h2, norm_smul, mul_pow, h3, Real.norm_eq_abs, sq_abs]; ring
  rw [hn, h3, ← Complex.exp_add, ← Complex.exp_add]
  have hd : ((a : ℂ) * d - b * c) = 1 := by exact_mod_cast hdet
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(b * k2 + b * d * k3), ?_⟩
  push_cast
  field_simp
  linear_combination (-(2 * (k2 : ℂ)) - 2 * (d : ℂ) * (k3 : ℂ)) * hd

end Sums

end RH.LevelTheta
