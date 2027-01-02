import Vendor.Whole.Jan02.FourRungs.Mass
import Vendor.Whole.Jan02.NightLight.HeckeBoost

/-!
# The boosts of a prime, acting on the pattern of eight, give it back: its shears interfere

Tom, 2027-01-02: "relativistic compression", "Chase the boost link".

**What the tree had**, used by name. Hecke's `p + 1` matrices `(1 j; 0 p)` and `(p 0; 0 1)` move the crystal of light by a boost of rapidity `log p`, a shear and the scale `p` (`RH.NightLight.HeckeBoost.hecke_is_boost`). The theta function of a code and its series of shells (`RH.PlaneJoins.thetaA`, `hasSum_thetaA_q`). The bright pattern of a code of length 8 comes back from Hecke's relation on its shells (`RH.FourRungs.bright_compress`, join 1123). That was a statement on the numbers; the matrices did not act in it.

Here they act on the upper half plane, `M τ = (aτ + b)/(cτ + d)` (`mob`): the scale `(p 0; 0 1)` sends `τ` to `pτ`, the shear `(1 j; 0 p)` sends it to `(τ + j)/p`.

* **`shears_interfere`**: the `p` sheared copies of a wave `e^{2πinτ}` add up to `p e^{2πi(n/p)τ}` when `p ∣ n` and cancel to nothing otherwise. The shells `p` divides are bright, the others dark.
* **`heckeSum_coeff`**: so for every function with a series `Σ a(m) qᵐ`, the sum over the `p + 1` matrices, `p^{k−1} f(pτ) + (1/p) Σ_j f((τ + j)/p)`, has the series `Σ (a(pm) + p^{k−1} a(m/p)) qᵐ`.
* **`theta_boost`**: for every doubly-even self-dual code of length 8, every prime `p` and every `τ`: the theta function moved by the `p + 1` matrices and added is `1 + p³` times itself.
* **`boost_link`**: the same `p + 1` matrices are a boost, a shear and a scale of the crystal of light, and on the pattern they give it back times `1 + p³`.

**What it teaches.** A prime compresses the pattern in one direction and shears it `p` ways. The shears interfere, and only the shells that `p` divides survive them; what is left is the pattern again, times light's value. That is what Hecke's eigenvalue is here.

**Triviality check.** `shears_interfere` is the sum of the `p`-th roots of unity, and `heckeSum_coeff` is the textbook computation of `T_p` on a `q`-series. New is that it is done with the matrices of `hecke_is_boost` by name, and on the tree's theta function.

**What it is not.** One action by itself: on the crystal the matrices act on displacements, here on `τ`. That the two are one action, a form moved with its root, is `OneAction.lean`. Nothing on the pattern of 24 here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FourRungs

open Finset Complex RH.PlaneJoins

/-- A matrix acting on the upper half plane. -/
def mob (M : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℂ) : ℂ := ((M 0 0 : ℂ) * τ + M 0 1) / ((M 1 0 : ℂ) * τ + M 1 1)

theorem mob_shear (p j : ℕ) (τ : ℂ) : mob !![1, (j : ℤ); 0, (p : ℤ)] τ = (τ + j) / p := by simp [mob]

theorem mob_scale (p : ℕ) (τ : ℂ) : mob !![(p : ℤ), 0; 0, 1] τ = p * τ := by simp [mob]

theorem qParam_pow (z : ℂ) (n : ℕ) : Function.Periodic.qParam 1 z ^ n = cexp (2 * Real.pi * I * n * z) := by
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]; congr 1; push_cast; rw [div_one]; ring

/-- **The shears interfere**: bright on the shells `p` divides, dark on the others. -/
theorem shears_interfere {p : ℕ} (hp : p.Prime) (n : ℕ) (τ : ℂ) :
    ∑ j ∈ range p, cexp (2 * Real.pi * I * n * ((τ + j) / p)) = if p ∣ n then p * cexp (2 * Real.pi * I * (n / p : ℕ) * τ) else 0 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hζ : IsPrimitiveRoot (cexp (2 * Real.pi * I / p)) p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have e : ∀ j : ℕ, cexp (2 * Real.pi * I * n * ((τ + j) / p)) = cexp (2 * Real.pi * I * n * τ / p) * (cexp (2 * Real.pi * I / p) ^ n) ^ j := by
    intro j
    rw [← pow_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; field_simp
  simp only [e, ← mul_sum]
  split_ifs with hd
  · obtain ⟨m, rfl⟩ := hd
    have h1 : cexp (2 * Real.pi * I / p) ^ (p * m) = 1 := by rw [pow_mul, hζ.pow_eq_one, one_pow]
    simp only [h1, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [Nat.mul_div_cancel_left m hp.pos, mul_comm]
    congr 2; push_cast; field_simp
  · have hc : Nat.Coprime n p := Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hd)
    rw [(hζ.pow_of_coprime n hc).geom_sum_eq_zero hp.one_lt, mul_zero]

/-- The sum of a function over Hecke's `p + 1` matrices, in weight `k`. -/
def heckeSum (f : ℂ → ℂ) (k p : ℕ) (τ : ℂ) : ℂ :=
  (p : ℂ) ^ (k - 1) * f (mob !![(p : ℤ), 0; 0, 1] τ) + 1 / p * ∑ j ∈ range p, f (mob !![1, (j : ℤ); 0, (p : ℤ)] τ)

/-- **The `p + 1` matrices on a series**: `Σ (a(pm) + p^{k−1} a(m/p)) qᵐ`. -/
theorem heckeSum_coeff {f : ℂ → ℂ} {a : ℕ → ℂ} (hf : ∀ τ : ℂ, 0 < τ.im → HasSum (fun m => a m * Function.Periodic.qParam 1 τ ^ m) (f τ))
    (k : ℕ) {p : ℕ} (hp : p.Prime) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun m => (a (p * m) + (p : ℂ) ^ (k - 1) * (if p ∣ m then a (m / p) else 0)) * Function.Periodic.qParam 1 τ ^ m) (heckeSum f k p τ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have inj : Function.Injective (fun n : ℕ => p * n) := fun a b h => Nat.eq_of_mul_eq_mul_left hp.pos h
  set q := Function.Periodic.qParam 1 τ
  -- the scale
  have hA : HasSum (fun m => if p ∣ m then a (m / p) * q ^ m else 0) (f (mob !![(p : ℤ), 0; 0, 1] τ)) := by
    rw [mob_scale]
    have h := hf (p * τ) (by rw [show ((p : ℂ) * τ).im = p * τ.im by simp]; exact mul_pos hp0 hτ)
    refine (inj.hasSum_iff (f := fun m => if p ∣ m then a (m / p) * q ^ m else 0) fun m hm => ?_).1 (h.congr_fun fun n => ?_)
    · rw [if_neg]; rintro ⟨c, rfl⟩; exact hm ⟨c, rfl⟩
    · simp only [Function.comp_apply, dvd_mul_right, if_true, Nat.mul_div_cancel_left n hp.pos, q, qParam_pow]
      congr 2; push_cast; ring
  -- the shears
  have hB : HasSum (fun m => a (p * m) * q ^ m) (1 / p * ∑ j ∈ range p, f (mob !![1, (j : ℤ); 0, (p : ℤ)] τ)) := by
    have hj : ∀ j ∈ range p, HasSum (fun n => a n * Function.Periodic.qParam 1 ((τ + j) / p) ^ n) (f (mob !![1, (j : ℤ); 0, (p : ℤ)] τ)) := by
      intro j _
      rw [mob_shear]
      exact hf _ (by rw [Complex.div_natCast_im]; simpa using div_pos hτ hp0)
    have hs := (hasSum_sum hj).mul_left (1 / (p : ℂ))
    have hh : HasSum (fun n => if p ∣ n then a n * q ^ (n / p) else 0) (1 / p * ∑ j ∈ range p, f (mob !![1, (j : ℤ); 0, (p : ℤ)] τ)) := by
      refine hs.congr_fun fun n => ?_
      simp only [qParam_pow, ← mul_sum, shears_interfere hp n τ]
      split_ifs
      · simp only [q, qParam_pow]; field_simp
      · simp
    refine ((inj.hasSum_iff (f := fun n => if p ∣ n then a n * q ^ (n / p) else 0) fun n hn => ?_).2 hh).congr_fun fun m => ?_
    · rw [if_neg]; rintro ⟨c, rfl⟩; exact hn ⟨c, rfl⟩
    · simp [Nat.mul_div_cancel_left m hp.pos]
  refine ((hA.mul_left ((p : ℂ) ^ (k - 1))).add hB).congr_fun fun m => ?_
  split_ifs <;> ring

variable {n k : ℕ} {gen : Matrix (Fin k) (Fin n) (ZMod 2)}

theorem compress_coeff (h : TypeII gen 1) {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (rA gen (p * m) : ℂ) + (p : ℂ) ^ (4 - 1) * (if p ∣ m then (rA gen (m / p) : ℂ) else 0) = (1 + (p : ℂ) ^ 3) * rA gen m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [rA_zero]
  · have c := bright_compress h hp hm
    simp only [brightShell_ncard h] at c
    have c' : ((rA gen (p * m) + (if p ∣ m then p ^ 3 * rA gen (m / p) else 0) : ℕ) : ℂ) = (((1 + p ^ 3) * rA gen m : ℕ) : ℂ) := by rw [c]
    split_ifs at c' ⊢ <;> push_cast at c' ⊢ <;> norm_num at c' ⊢ <;> linear_combination c'

/-- **The boosts of a prime give the pattern of eight back**, times light's `1 + p³`. -/
theorem theta_boost (h : TypeII gen 1) {p : ℕ} (hp : p.Prime) {τ : ℂ} (hτ : 0 < τ.im) :
    heckeSum (thetaA gen) 4 p τ = (1 + (p : ℂ) ^ 3) * thetaA gen τ := by
  have hf : ∀ τ : ℂ, 0 < τ.im → HasSum (fun m => (rA gen m : ℂ) * Function.Periodic.qParam 1 τ ^ m) (thetaA gen τ) :=
    fun τ hτ => by simpa only [smul_eq_mul] using hasSum_thetaA_q gen h.inj h.dbl hτ
  have h1 := heckeSum_coeff hf 4 hp hτ
  have h2 := (hf τ hτ).mul_left (1 + (p : ℂ) ^ 3)
  refine h1.unique (h2.congr_fun fun m => ?_)
  rw [compress_coeff h hp m]; ring

/-- **The boost, the shear and the scale of the crystal, and the pattern they give back**: the same `p + 1` matrices. -/
theorem boost_link (h : TypeII gen 1) {p : ℕ} (hp : p.Prime) :
    (type_of% (RH.NightLight.HeckeBoost.hecke_is_boost (p := (p : ℤ)))) ∧
      (∀ (j : ℕ) (τ : ℂ), mob !![1, (j : ℤ); 0, (p : ℤ)] τ = (τ + j) / p) ∧ (∀ τ : ℂ, mob !![(p : ℤ), 0; 0, 1] τ = p * τ) ∧
      ∀ τ : ℂ, 0 < τ.im → heckeSum (thetaA gen) 4 p τ = (1 + (p : ℂ) ^ 3) * thetaA gen τ :=
  ⟨RH.NightLight.HeckeBoost.hecke_is_boost, fun j τ => mob_shear p j τ, mob_scale p, fun _ hτ => theta_boost h hp hτ⟩

end RH.FourRungs

#print axioms RH.FourRungs.shears_interfere
#print axioms RH.FourRungs.heckeSum_coeff
#print axioms RH.FourRungs.theta_boost
#print axioms RH.FourRungs.boost_link
