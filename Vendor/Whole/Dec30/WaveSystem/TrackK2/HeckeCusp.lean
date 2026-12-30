import Vendor.Whole.Dec30.WaveSystem.TrackK2.HeckeE
import Vendor.Whole.Dec30.WaveSystem.EvenCoeff

/-!
# Wave system, Track K2, module 4: the constant term of `T_p F`, and `T_p` on the smoothed cusp forms

The constant term of `T_p F` at height `y` is a combination of constant terms of `F` at the two heights `py` and `y/p`:
`∫₀¹ (T_p F)(x + iy) dx = ∫₀¹ F(x + ipy) dx + p ∫₀¹ F(x + iy/p) dx` for every `F` of period one whose two slices are
integrable (`ct_heckeOp`). The first term is `F(pz)` integrated over one period of `x ↦ px`, which runs over `p` periods of
`F`; the second is the `p` maps `(z + j)/p`, whose images of `[0, 1]` tile one period of `F` at height `y/p`, each with the
Jacobian `p`. So no constant term in, none out: a smoothed cusp form stays a cusp form under `T_p` (`HopE_KopE_mem_cusp`).
That is enough for every eigenspace of `KopE²` with a nonzero eigenvalue, since there `v = μ⁻¹ KopE (KopE v)`.

**Hits used by name.**
* `BilliardBound/Hecke.lean`: `heckeOp`, `Per`, `continuous_heckeOp`; `RH.HeckeTau`: `up`, `down`, `coe_up`, `coe_down`.
* `ColeyProblems/RamanujanBianchi.lean`: **`heckeOp_even`**.
* `HartnollAdelic/HeckeCoeff.lean`: `continuous_line`.
* `TrackJ1/CuspInvariant.lean`: `cpt_add_one`, **`ct_full_eq`**, **`KopE_mem_cusp`**. `TrackD1`: `cpt`, `coe_cpt`.
* `EvenCoeff.lean`: **`psiE_ct_full`** (zero constant term of `psiE f`, `f ∈ cusp`, on every line).
* `TrackC2/EvenExt.lean`: `psiE`, `psiE_smooth`, `psiE_even`, `psiE_continuous`, `KopE`, `EE_KopE`.
* Module 1: **`mem_cusp_of_rep`**. Module 3: `HopE`, **`EE_HopE`**, `heckeOp_ae`.
* Mathlib: `Function.Periodic.intervalIntegrable₀`, `Function.Periodic.intervalIntegral_add_eq`,
  `intervalIntegral.integral_comp_mul_left`, `intervalIntegral.integral_comp_div`, `intervalIntegral.integral_comp_add_right`,
  `intervalIntegral.sum_integral_adjacent_intervals`, `IntervalIntegrable.comp_mul_left`, `comp_mul_right`, `comp_add_right`.

## Here

* `up_cpt`, `down_cpt`: `p(x + iy) = px + ipy`, `(x + iy + j)/p = (x + j)/p + iy/p`; `periodic_slice`.
* `integral_comp_mul_nat`: `∫₀¹ g(px) dx = ∫₀¹ g` for `g` of period one, integrable on a period.
* `integral_sum_down`: `∑_{j<p} ∫₀¹ g((x + j)/p) dx = p ∫₀¹ g`.
* **`ct_heckeOp`**: `∫₀¹ (T_p G)(x + iy) dx = ∫₀¹ G(x + ipy) dx + p ∫₀¹ G(x + iy/p) dx`.
* **`HopE_KopE_mem_cusp`**: `w ∈ cusp → HopE p (KopE w) ∈ cusp`.
* `HopE_mem_cusp_of_eigen`: if `v ∈ cusp`, `KopE (KopE v) = μ v`, `μ ≠ 0`, then `HopE p v ∈ cusp`.

## What it teaches

Hecke operators and constant terms commute up to the two heights: `ct(T_p F)(y) = ct F(py) + p ct F(y/p)`, the same rule that
makes `y^s` an eigenfunction of `T_p` with eigenvalue `p^s + p^{1−s}`. A function with no constant term has none after `T_p`.

## What is not here

`HopE` keeping all of `cusp`, which needs integrable slices of `EE f` at almost every height: module 7, `HeckeCuspAll.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK2

open MeasureTheory Set Filter Complex
open UpperHalfPlane hiding I
open RH.BilliardBound (H tile heckeOp heckeOp_ae Per continuous_heckeOp continuous_line)
open RH.WaveSystem.TrackD1 (cpt coe_cpt)
open RH.WaveSystem.TrackC2 (EvenF EE psiE psiE_smooth psiE_even psiE_continuous KopE EE_KopE)
open scoped ENNReal MatrixGroups

/-! ## 1. Slices and the two maps -/

theorem periodic_slice {G : ℍ → ℂ} (hG : Per G) {v : ℝ} (hv : 0 < v) : Function.Periodic (fun x => G (cpt x v)) 1 :=
  fun x => by
    show G (cpt (x + 1) v) = G (cpt x v)
    rw [RH.WaveSystem.TrackJ1.cpt_add_one x hv, modular_T_smul]
    have h := hG 1 (cpt x v)
    rwa [Int.cast_one] at h

variable (p : ℕ) [hp : Fact p.Prime]

theorem pos_p : (0 : ℝ) < p := by exact_mod_cast hp.out.pos

theorem up_cpt (x : ℝ) {y : ℝ} (hy : 0 < y) : RH.HeckeTau.up p (cpt x y) = cpt (p * x) (p * y) := by
  apply UpperHalfPlane.ext
  rw [RH.HeckeTau.coe_up, coe_cpt hy, coe_cpt (mul_pos (pos_p p) hy)]
  push_cast; ring

theorem down_cpt (j : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    RH.HeckeTau.down p (j : ℤ) (cpt x y) = cpt ((x + j) / p) (y / p) := by
  apply UpperHalfPlane.ext
  rw [RH.HeckeTau.coe_down, coe_cpt hy, coe_cpt (div_pos hy (pos_p p))]
  push_cast
  ring

/-! ## 2. Two integrals over a period -/

/-- `∫₀¹ g(px) dx = ∫₀¹ g` for `g` of period one, integrable on a period. -/
theorem integral_comp_mul_nat {g : ℝ → ℂ} (hg : Function.Periodic g 1) (hi : IntervalIntegrable g volume 0 1) :
    ∫ x in (0 : ℝ)..1, g (p * x) = ∫ x in (0 : ℝ)..1, g x := by
  have hp0 := (pos_p p).ne'
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp0
  have I : ∀ a b, IntervalIntegrable g volume a b := hg.intervalIntegrable₀ one_ne_zero hi
  rw [intervalIntegral.integral_comp_mul_left g hp0, mul_zero, mul_one]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume)
    (a := fun k : ℕ => (k : ℝ)) (n := p) fun k _ => I _ _
  simp only [Nat.cast_zero] at hsum
  rw [← hsum]
  have e : ∀ k ∈ Finset.range p, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g x = ∫ x in (0 : ℝ)..1, g x := by
    intro k _
    have h := hg.intervalIntegral_add_eq (k : ℝ) 0
    rw [zero_add] at h
    rw [← h, Nat.cast_succ]
  rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast, ← mul_assoc, inv_mul_cancel₀ hpC, one_mul]

/-- `∑_{j<p} ∫₀¹ g((x + j)/p) dx = p ∫₀¹ g`, for `g` integrable on every interval. -/
theorem integral_sum_down {g : ℝ → ℂ} (I : ∀ a b, IntervalIntegrable g volume a b) :
    ∑ j ∈ Finset.range p, ∫ x in (0 : ℝ)..1, g ((x + j) / p) = (p : ℂ) * ∫ x in (0 : ℝ)..1, g x := by
  have hp0 := (pos_p p).ne'
  have e : ∀ j ∈ Finset.range p, ∫ x in (0 : ℝ)..1, g ((x + j) / p) =
      (p : ℝ) • ∫ x in ((j : ℕ) : ℝ) / p..((j + 1 : ℕ) : ℝ) / p, g x := by
    intro j _
    rw [intervalIntegral.integral_comp_add_right (fun u => g (u / p)) (j : ℝ),
      intervalIntegral.integral_comp_div g hp0, zero_add, add_comm (1 : ℝ) (j : ℝ), Nat.cast_succ]
  rw [Finset.sum_congr rfl e, ← Finset.smul_sum]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume)
    (a := fun k : ℕ => (k : ℝ) / p) (n := p) fun k _ => I _ _
  rw [hsum]
  simp only [Nat.cast_zero, zero_div, div_self hp0, Complex.real_smul, Complex.ofReal_natCast]

/-! ## 3. The constant term of `T_p G` -/

/-- **The constant term of `T_p G`**: for `G` of period one and `y > 0`, if the slices of `G` at heights `py` and `y/p` are
integrable on a period, then `∫₀¹ (T_p G)(x + iy) dx = ∫₀¹ G(x + ipy) dx + p ∫₀¹ G(x + iy/p) dx`. -/
theorem ct_heckeOp {G : ℍ → ℂ} (hG : Per G) {y : ℝ} (hy : 0 < y)
    (h1 : IntervalIntegrable (fun x => G (cpt x (p * y))) volume 0 1)
    (h2 : IntervalIntegrable (fun x => G (cpt x (y / p))) volume 0 1) :
    ∫ x in (0 : ℝ)..1, heckeOp p G (cpt x y) =
      (∫ x in (0 : ℝ)..1, G (cpt x (p * y))) + (p : ℂ) * ∫ x in (0 : ℝ)..1, G (cpt x (y / p)) := by
  have hp0 := (pos_p p).ne'
  set g₁ : ℝ → ℂ := fun x => G (cpt x (p * y)) with hg₁
  set g₂ : ℝ → ℂ := fun x => G (cpt x (y / p)) with hg₂
  have P₁ : Function.Periodic g₁ 1 := periodic_slice hG (mul_pos (pos_p p) hy)
  have P₂ : Function.Periodic g₂ 1 := periodic_slice hG (div_pos hy (pos_p p))
  have I₁ : ∀ a b, IntervalIntegrable g₁ volume a b := P₁.intervalIntegrable₀ one_ne_zero h1
  have I₂ : ∀ a b, IntervalIntegrable g₂ volume a b := P₂.intervalIntegrable₀ one_ne_zero h2
  have e : ∀ x : ℝ, heckeOp p G (cpt x y) = g₁ (p * x) + ∑ j ∈ Finset.range p, g₂ ((x + j) / p) := by
    intro x
    show G (RH.HeckeTau.up p (cpt x y)) + ∑ j ∈ Finset.range p, G (RH.HeckeTau.down p (j : ℤ) (cpt x y)) = _
    rw [up_cpt p x hy]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [down_cpt p j x hy])
  have J₁ : IntervalIntegrable (fun x => g₁ (p * x)) volume 0 1 := by
    have h := (I₁ 0 p).comp_mul_left (c := (p : ℝ))
    rwa [zero_div, div_self hp0] at h
  have K : ∀ a b, IntervalIntegrable (fun u => g₂ (u / p)) volume a b := fun a b => by
    have h := (I₂ (a / p) (b / p)).comp_mul_right (c := (p : ℝ)⁻¹)
    rw [div_inv_eq_mul, div_inv_eq_mul, div_mul_cancel₀ _ hp0, div_mul_cancel₀ _ hp0] at h
    simpa only [div_eq_mul_inv] using h
  have J₂ : ∀ j : ℕ, IntervalIntegrable (fun x => g₂ ((x + j) / p)) volume 0 1 := fun j => by
    have h := (K j (j + 1)).comp_add_right (j : ℝ)
    simpa only [sub_self, add_sub_cancel_left] using h
  have J₃ : IntervalIntegrable (fun x => ∑ j ∈ Finset.range p, g₂ ((x + j) / p)) volume 0 1 := by
    have h := IntervalIntegrable.sum (μ := volume) (a := 0) (b := 1) (Finset.range p)
      (f := fun (j : ℕ) (x : ℝ) => g₂ ((x + j) / p)) fun j _ => J₂ j
    rw [Finset.sum_fn] at h
    exact h
  simp_rw [e]
  rw [intervalIntegral.integral_add J₁ J₃,
    intervalIntegral.integral_finsetSum (f := fun (j : ℕ) (x : ℝ) => g₂ ((x + j) / p)) fun j _ => J₂ j,
    integral_comp_mul_nat p P₁ h1, integral_sum_down p I₂]

/-! ## 4. `T_p` on the smoothed cusp forms -/

theorem slice_psiE (f : H) {v : ℝ} (hv : 0 < v) :
    (fun x : ℝ => psiE f (cpt x v)) = fun x : ℝ => psiE f ((x : ℂ) + (v : ℂ) * Complex.I) :=
  funext fun x => by rw [coe_cpt hv]

theorem ct_psiE_zero {f : H} (hf : f ∈ RH.WaveSystem.cusp) {v : ℝ} (hv : 0 < v) :
    ∫ x in (0 : ℝ)..1, psiE f (cpt x v) = 0 := by
  rw [slice_psiE f hv]
  exact RH.WaveSystem.EvenCoeff.psiE_ct_full hf v hv

theorem intervalIntegrable_psiE (f : H) {v : ℝ} (hv : 0 < v) :
    IntervalIntegrable (fun x : ℝ => psiE f (cpt x v)) volume 0 1 := by
  rw [slice_psiE f hv]
  exact (continuous_line (psiE_smooth f 0).continuousOn hv).intervalIntegrable _ _

/-- **`T_p` of a smoothed cusp form is a cusp form.** -/
theorem HopE_KopE_mem_cusp {w : H} (hw : w ∈ RH.WaveSystem.cusp) : HopE p (KopE w) ∈ RH.WaveSystem.cusp := by
  set G : ℍ → ℂ := heckeOp p fun z : ℍ => psiE w z with hG
  have hGe : EvenF G := RH.ColeyProblems.heckeOp_even p (G := fun z : ℍ => psiE w z) (psiE_even w)
  have hrep : EE (HopE p (KopE w)) =ᵐ[volume] G := (EE_HopE p (KopE w)).trans (heckeOp_ae p (EE_KopE w))
  refine mem_cusp_of_rep (continuous_heckeOp p (psiE_continuous w)).measurable hGe hrep ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy0 : 0 < y := hy
  have hper : Per fun z : ℍ => psiE w z := per_of_even (psiE_even w)
  have h := RH.WaveSystem.TrackJ1.ct_full_eq hGe (v := y) hy0
  rw [hG, ct_heckeOp p hper hy0 (intervalIntegrable_psiE w (mul_pos (pos_p p) hy0))
    (intervalIntegrable_psiE w (div_pos hy0 (pos_p p))), ct_psiE_zero hw (mul_pos (pos_p p) hy0),
    ct_psiE_zero hw (div_pos hy0 (pos_p p)), mul_zero, add_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_left two_ne_zero

/-- On an eigenspace of `KopE²` with a nonzero eigenvalue inside `cusp`, `T_p` stays in `cusp`. -/
theorem HopE_mem_cusp_of_eigen {μ : ℂ} (hμ : μ ≠ 0) {v : H} (hv : v ∈ RH.WaveSystem.cusp)
    (he : KopE (KopE v) = μ • v) : HopE p v ∈ RH.WaveSystem.cusp := by
  have hv' : v = μ⁻¹ • KopE (KopE v) := by rw [he, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  rw [hv', map_smul]
  exact RH.WaveSystem.cusp.smul_mem _ (HopE_KopE_mem_cusp p (RH.WaveSystem.TrackJ1.KopE_mem_cusp hv))

end RH.WaveSystem.TrackK2
