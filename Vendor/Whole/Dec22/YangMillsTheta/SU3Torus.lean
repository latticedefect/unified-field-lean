import Vendor.Whole.Dec22.YangMillsTheta.AreaTransform
import Definitions.Def_RH_PhotonSector_Leta0

/-!
# SU(3) on the torus: the Eisenstein integers

The continuum SU(3) Yang–Mills torus of area `t` is the heat-kernel sum `Σ_{(a,b)} e^{−C₂(a,b) t}` over the irreps with Dynkin
labels `(a, b)`, `C₂(a, b) = (a² + b² + ab + 3a + 3b)/3` (`su3Torus`).

* **The Casimir is the Eisenstein norm** (`casimir_shift`): `C₂(a, b) + 1 = N(a + 1, b + 1)/3`, `N(m, n) = m² + mn + n²`, the norm
  form of `ℤ[ω]`.
* **The area transform** (`mellin_su3Torus`): for `Re s > 1`, `∫ e^{−t} Z(t) t^{s−1} dt = Γ(s) 3^s Σ_{m,n ≥ 1} N(m, n)^{−s}`.
* **The `ℤ/3` flux sees the prime 3** (`three_dvd_eisNorm_iff`, `omega_pair`, `mellin_su3TorusTwisted`): with one unit of flux
  each irrep carries `ω^{a + 2b}`, its triality; `3 ∣ N` exactly at triality zero, and the transform is
  `Γ(s) 3^s Σ w(N) N^{−s}`, `w(N) = 1` if `3 ∣ N` and `−½` otherwise.
* **The named input** (`EisensteinCount`): `Σ_{m,n ≥ 1} N^{−s} = ζ(s) L(s, χ₋₃) − ζ(2s)`, the representation count of `ℤ[ω]`; with it
  the transform is `Γ(s) 3^s (ζ(s) L(s, χ₋₃) − ζ(2s))` (`mellin_su3Torus_of_count`), the record's `RH.PhotonSector.Leta0`.

On the proof path: the SU(3) analogue of `RH.YangMillsTheta.mellin_ymTorus`; it joins the gauge group SU(3) to the Eisenstein field
`ℚ(√−3)` of `RH.PhotonSector`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SU3Torus

open Real Filter Topology

/-- The quadratic Casimir of the SU(3) irrep with Dynkin labels `(a, b)`. -/
def casimir (a b : ℕ) : ℝ := ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + a * b + 3 * a + 3 * b) / 3

/-- The norm form of the Eisenstein integers, `m² + mn + n²`. -/
def eisNorm (m n : ℕ) : ℕ := m ^ 2 + m * n + n ^ 2

/-- **The Casimir is the Eisenstein norm**: `C₂(a, b) + 1 = N(a + 1, b + 1)/3`. -/
theorem casimir_shift (a b : ℕ) : casimir a b + 1 = (eisNorm (a + 1) (b + 1) : ℝ) / 3 := by
  unfold casimir eisNorm
  push_cast
  ring

theorem eisNorm_comm (m n : ℕ) : eisNorm m n = eisNorm n m := by
  unfold eisNorm
  ring

theorem eisNorm_pos (a b : ℕ) : 0 < eisNorm (a + 1) (b + 1) := by
  unfold eisNorm
  positivity

theorem mul_le_eisNorm (a b : ℕ) : ((a : ℝ) + 1) * ((b : ℝ) + 1) ≤ (eisNorm (a + 1) (b + 1) : ℝ) := by
  unfold eisNorm
  push_cast
  nlinarith [sq_nonneg ((a : ℝ) + 1), sq_nonneg ((b : ℝ) + 1)]

theorem casimir_ge (a b : ℕ) : (a : ℝ) + b ≤ casimir a b := by
  unfold casimir
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  rw [le_div_iff₀ (by norm_num)]
  nlinarith [mul_nonneg ha hb, sq_nonneg (a : ℝ), sq_nonneg (b : ℝ)]

/-- The SU(3) Yang–Mills torus of area `t`: `Σ_{(a,b)} e^{−C₂(a,b) t}`. -/
def su3Torus (t : ℝ) : ℝ := ∑' p : ℕ × ℕ, Real.exp (-casimir p.1 p.2 * t)

theorem summable_casimir {t : ℝ} (ht : 0 < t) : Summable fun p : ℕ × ℕ => Real.exp (-casimir p.1 p.2 * t) := by
  have hq : Real.exp (-t) < 1 := by
    have := Real.exp_lt_exp.2 (show -t < 0 by linarith)
    rwa [Real.exp_zero] at this
  have hg : Summable fun a : ℕ => Real.exp (-t) ^ a := summable_geometric_of_lt_one (Real.exp_pos _).le hq
  refine Summable.of_nonneg_of_le (fun p => (Real.exp_pos _).le) (fun p => ?_)
    (hg.mul_of_nonneg hg (fun _ => by positivity) (fun _ => by positivity))
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have := casimir_ge p.1 p.2
  nlinarith

/-- `e^{−t} Z(t) = Σ_{m,n ≥ 1} e^{−N(m,n) t/3}`. -/
theorem hasSum_shift {t : ℝ} (ht : 0 < t) :
    HasSum (fun p : ℕ × ℕ => Real.exp (-((eisNorm (p.1 + 1) (p.2 + 1) : ℝ) / 3) * t)) (Real.exp (-t) * su3Torus t) := by
  have h := (summable_casimir ht).hasSum.mul_left (Real.exp (-t))
  refine h.congr_fun ?_ |> id
  intro p
  rw [← casimir_shift, ← Real.exp_add]
  congr 1
  ring

/-! ## The area transform -/

/-- The Eisenstein lattice sum over the open cone `m, n ≥ 1`. -/
def eisSum (s : ℂ) : ℂ := ∑' p : ℕ × ℕ, ((eisNorm (p.1 + 1) (p.2 + 1) : ℕ) : ℂ) ^ (-s)

theorem summable_eis {σ : ℝ} (hσ : 1 < σ) :
    Summable fun p : ℕ × ℕ => 1 / ((eisNorm (p.1 + 1) (p.2 + 1) : ℝ) / 3) ^ σ := by
  have h1 : Summable fun a : ℕ => 1 / ((a : ℝ) + 1) ^ σ := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 hσ)
    refine this.congr fun a => ?_
    push_cast
    rfl
  have hprod := (h1.mul_of_nonneg h1 (fun _ => by positivity) (fun _ => by positivity)).mul_left ((3 : ℝ) ^ σ)
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) hprod
  have hN : (0 : ℝ) < eisNorm (p.1 + 1) (p.2 + 1) := by exact_mod_cast eisNorm_pos p.1 p.2
  have ha : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (p.2 : ℝ) + 1 := by positivity
  have hle : (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ σ ≤ (eisNorm (p.1 + 1) (p.2 + 1) : ℝ) ^ σ :=
    Real.rpow_le_rpow (by positivity) (mul_le_eisNorm p.1 p.2) (by linarith)
  rw [Real.div_rpow hN.le (by norm_num), Real.mul_rpow ha.le hb.le] at *
  rw [one_div_div]
  calc (3 : ℝ) ^ σ / (eisNorm (p.1 + 1) (p.2 + 1) : ℝ) ^ σ
      ≤ (3 : ℝ) ^ σ / (((p.1 : ℝ) + 1) ^ σ * ((p.2 : ℝ) + 1) ^ σ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hle
    _ = (3 : ℝ) ^ σ * (1 / ((p.1 : ℝ) + 1) ^ σ * (1 / ((p.2 : ℝ) + 1) ^ σ)) := by
        field_simp

theorem cpow_ne_zero' {x : ℂ} (hx : x ≠ 0) (y : ℂ) : x ^ y ≠ 0 := fun h => hx ((Complex.cpow_eq_zero_iff x y).1 h).1

theorem term_eq (s : ℂ) (N : ℕ) (hN : 0 < N) :
    Complex.Gamma s * 1 / (((N : ℝ) / 3 : ℝ) : ℂ) ^ s = Complex.Gamma s * 3 ^ s * ((N : ℕ) : ℂ) ^ (-s) := by
  have h3 : ((((N : ℝ) / 3 : ℝ)) : ℂ) ^ s = ((N : ℕ) : ℂ) ^ s * ((3 : ℂ) ^ s)⁻¹ := by
    rw [show ((N : ℝ) / 3 : ℝ) = (N : ℝ) * (3⁻¹ : ℝ) by ring, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg N) (by norm_num)]
    push_cast
    rw [Complex.inv_cpow _ _ (by
      rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.arg_ofReal_of_nonneg (by norm_num)]
      exact Real.pi_pos.ne)]
  have hN0 : ((N : ℕ) : ℂ) ^ s ≠ 0 := cpow_ne_zero' (by exact_mod_cast hN.ne') s
  have h30 : (3 : ℂ) ^ s ≠ 0 := cpow_ne_zero' (by norm_num) s
  rw [h3, Complex.cpow_neg]
  field_simp

/-- **The area transform of the SU(3) torus**: `∫ e^{−t} Z(t) t^{s−1} dt = Γ(s) 3^s Σ_{m,n ≥ 1} N(m, n)^{−s}`, `Re s > 1`. -/
theorem mellin_su3Torus {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t => ((Real.exp (-t) * su3Torus t : ℝ) : ℂ)) s = Complex.Gamma s * 3 ^ s * eisSum s := by
  have hs0 : 0 < s.re := by linarith
  have h := hasSum_mellin (a := fun _ : ℕ × ℕ => (1 : ℂ)) (p := fun p => (eisNorm (p.1 + 1) (p.2 + 1) : ℝ) / 3)
    (F := fun t => ((Real.exp (-t) * su3Torus t : ℝ) : ℂ)) (fun i => Or.inr (by have := eisNorm_pos i.1 i.2; positivity)) hs0
    (fun t ht => by
      have := Complex.hasSum_ofReal.2 (hasSum_shift ht)
      simpa using this)
    (by simpa using summable_eis hs)
  rw [← h.tsum_eq]
  simp_rw [term_eq s _ (eisNorm_pos _ _)]
  rw [tsum_mul_left]
  rfl

/-! ## One unit of `ℤ/3` flux -/

/-- The cube root of unity `ω = e^{2πi/3}`. -/
def ω : ℂ := Complex.exp (2 * π * Complex.I / 3)

theorem omega_primitive : IsPrimitiveRoot ω 3 := by
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  simpa [ω] using h

theorem omega_cube : ω ^ 3 = 1 := omega_primitive.pow_eq_one

theorem omega_sum : 1 + ω + ω ^ 2 = 0 := by
  have h := omega_primitive.geom_sum_eq_zero (by norm_num)
  simpa [Finset.sum_range_succ, add_assoc] using h

theorem omega_pow_mod (k : ℕ) : ω ^ k = ω ^ (k % 3) := by
  conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, omega_cube, one_pow, one_mul]

/-- The weight of a norm under one unit of flux: `1` when `3 ∣ N`, `−½` otherwise. -/
def fluxWeight (N : ℕ) : ℂ := if 3 ∣ N then 1 else -1 / 2

/-- **`3 ∣ N` exactly at triality zero**: `3 ∣ N(a + 1, b + 1)` iff `a + 2b ≡ 0 mod 3`. -/
theorem three_dvd_eisNorm_iff (a b : ℕ) : 3 ∣ eisNorm (a + 1) (b + 1) ↔ (a + 2 * b) % 3 = 0 := by
  have key : (a + 1 + 2 * (b + 1)) ^ 2 = eisNorm (a + 1) (b + 1) + 3 * ((a + 1) * (b + 1) + (b + 1) ^ 2) := by
    unfold eisNorm
    ring
  have h1 : 3 ∣ eisNorm (a + 1) (b + 1) ↔ 3 ∣ (a + 1 + 2 * (b + 1)) ^ 2 := by
    rw [key]
    exact (Nat.dvd_add_left (dvd_mul_right 3 _)).symm
  rw [h1]
  constructor
  · intro h
    have := Nat.prime_three.dvd_of_dvd_pow h
    omega
  · intro h
    exact dvd_pow (by omega) two_ne_zero

/-- An irrep and its conjugate together carry `2 w(N)`: `ω^{a + 2b} + ω^{b + 2a} = 2 w(N(a + 1, b + 1))`. -/
theorem omega_pair (a b : ℕ) : ω ^ (a + 2 * b) + ω ^ (b + 2 * a) = 2 * fluxWeight (eisNorm (a + 1) (b + 1)) := by
  rw [omega_pow_mod (a + 2 * b), omega_pow_mod (b + 2 * a)]
  unfold fluxWeight
  have hs := omega_sum
  rcases (show (a + 2 * b) % 3 = 0 ∨ (a + 2 * b) % 3 = 1 ∨ (a + 2 * b) % 3 = 2 by omega) with h | h | h
  · rw [h, show (b + 2 * a) % 3 = 0 by omega, if_pos ((three_dvd_eisNorm_iff a b).2 h)]
    norm_num
  · rw [h, show (b + 2 * a) % 3 = 2 by omega, if_neg (by rw [three_dvd_eisNorm_iff]; omega)]
    linear_combination hs
  · rw [h, show (b + 2 * a) % 3 = 1 by omega, if_neg (by rw [three_dvd_eisNorm_iff]; omega)]
    linear_combination hs

/-- The SU(3) torus with one unit of `ℤ/3` flux: each irrep weighted by `ω` to its triality. -/
def su3TorusTwisted (t : ℝ) : ℂ := ∑' p : ℕ × ℕ, ω ^ (p.1 + 2 * p.2) * (Real.exp (-casimir p.1 p.2 * t) : ℂ)

theorem norm_omega : ‖ω‖ = 1 := omega_primitive.norm'_eq_one (by norm_num)

theorem norm_omega_pow (k : ℕ) : ‖ω ^ k‖ = 1 := by
  rw [norm_pow, norm_omega, one_pow]

theorem hasSum_shift_twisted {t : ℝ} (ht : 0 < t) :
    HasSum (fun p : ℕ × ℕ => ω ^ (p.1 + 2 * p.2) * (Real.exp (-((eisNorm (p.1 + 1) (p.2 + 1) : ℝ) / 3) * t) : ℂ))
      ((Real.exp (-t) : ℂ) * su3TorusTwisted t) := by
  have hs : Summable fun p : ℕ × ℕ => ω ^ (p.1 + 2 * p.2) * (Real.exp (-casimir p.1 p.2 * t) : ℂ) := by
    refine Summable.of_norm ?_
    refine (summable_casimir ht).congr fun p => ?_
    rw [norm_mul, norm_omega_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h := hs.hasSum.mul_left (Real.exp (-t) : ℂ)
  refine h.congr_fun ?_ |> id
  intro p
  rw [← casimir_shift]
  push_cast
  rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- **The `ℤ/3` flux sees the prime 3.** With one unit of flux, the area transform of the SU(3) torus is
`Γ(s) 3^s Σ_{m,n ≥ 1} w(N) N^{−s}`, `w(N) = 1` if `3 ∣ N` and `−½` otherwise. -/
theorem mellin_su3TorusTwisted {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t => (Real.exp (-t) : ℂ) * su3TorusTwisted t) s =
      Complex.Gamma s * 3 ^ s * ∑' p : ℕ × ℕ, fluxWeight (eisNorm (p.1 + 1) (p.2 + 1)) *
        ((eisNorm (p.1 + 1) (p.2 + 1) : ℕ) : ℂ) ^ (-s) := by
  have hs0 : 0 < s.re := by linarith
  have h := hasSum_mellin (a := fun p : ℕ × ℕ => ω ^ (p.1 + 2 * p.2))
    (p := fun p => (eisNorm (p.1 + 1) (p.2 + 1) : ℝ) / 3)
    (F := fun t => (Real.exp (-t) : ℂ) * su3TorusTwisted t) (fun i => Or.inr (by have := eisNorm_pos i.1 i.2; positivity)) hs0
    (fun t ht => hasSum_shift_twisted ht)
    (by simpa [norm_omega] using summable_eis hs)
  -- the same sum with each irrep exchanged for its conjugate `(a, b) ↦ (b, a)`
  have h' := (Equiv.prodComm ℕ ℕ).hasSum_iff.2 h
  have hadd := h.add h'
  set M := mellin (fun t => (Real.exp (-t) : ℂ) * su3TorusTwisted t) s
  have hterm : ∀ p : ℕ × ℕ,
      (Complex.Gamma s * ω ^ (p.1 + 2 * p.2) / (((eisNorm (p.1 + 1) (p.2 + 1) : ℝ) / 3 : ℝ) : ℂ) ^ s +
        (Complex.Gamma s * ω ^ (p.2 + 2 * p.1) / (((eisNorm (p.2 + 1) (p.1 + 1) : ℝ) / 3 : ℝ) : ℂ) ^ s)) =
      2 * (Complex.Gamma s * 3 ^ s * (fluxWeight (eisNorm (p.1 + 1) (p.2 + 1)) *
        ((eisNorm (p.1 + 1) (p.2 + 1) : ℕ) : ℂ) ^ (-s))) := by
    intro p
    rw [eisNorm_comm (p.2 + 1) (p.1 + 1), ← add_div, ← mul_add, omega_pair]
    have e := term_eq s _ (eisNorm_pos p.1 p.2)
    rw [mul_one] at e
    have e2 : ∀ x w : ℂ, Complex.Gamma s * (2 * w) / x = 2 * w * (Complex.Gamma s / x) := fun x w => by ring
    rw [e2, e]
    ring
  have h2 : HasSum (fun p : ℕ × ℕ => 2 * (Complex.Gamma s * 3 ^ s * (fluxWeight (eisNorm (p.1 + 1) (p.2 + 1)) *
      ((eisNorm (p.1 + 1) (p.2 + 1) : ℕ) : ℂ) ^ (-s)))) (M + M) := by
    refine hadd.congr_fun ?_ |> id
    intro p
    exact (hterm p).symm
  have h3 := h2.div_const 2
  simp only [mul_div_cancel_left₀ _ (two_ne_zero' ℂ)] at h3
  rw [show (M + M) / 2 = M by ring] at h3
  rw [← h3.tsum_eq, tsum_mul_left]

/-! ## The named input: the representation count of `ℤ[ω]` -/

/-- **The Eisenstein count**, the open input: for `Re s > 1` the lattice sum over the open cone is
`ζ(s) L(s, χ₋₃) − ζ(2s)`, i.e. `#{m, n ≥ 1 : m² + mn + n² = N} = Σ_{d ∣ N} χ₋₃(d) − [N square]`. -/
def EisensteinCount : Prop :=
  ∀ s : ℂ, 1 < s.re → eisSum s = RH.PhotonSector.Leta0 s - riemannZeta (2 * s)

/-- **SU(3) and the Eisenstein field**: given the count, the area transform of the SU(3) torus is
`Γ(s) 3^s (ζ(s) L(s, χ₋₃) − ζ(2s))`. -/
theorem mellin_su3Torus_of_count (h : EisensteinCount) {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t => ((Real.exp (-t) * su3Torus t : ℝ) : ℂ)) s =
      Complex.Gamma s * 3 ^ s * (RH.PhotonSector.Leta0 s - riemannZeta (2 * s)) := by
  rw [mellin_su3Torus hs, h s hs]

/-- **SU(3) on the torus.** The Casimir is the Eisenstein norm; the area transform is `Γ(s) 3^s` times the Eisenstein
lattice sum; with flux it weighs each norm by whether 3 divides it; with the Eisenstein count it is
`Γ(s) 3^s (ζ(s) L(s, χ₋₃) − ζ(2s))`. -/
theorem su3_torus_eisenstein :
    (∀ a b : ℕ, casimir a b + 1 = (eisNorm (a + 1) (b + 1) : ℝ) / 3) ∧
    (∀ s : ℂ, 1 < s.re →
      mellin (fun t => ((Real.exp (-t) * su3Torus t : ℝ) : ℂ)) s = Complex.Gamma s * 3 ^ s * eisSum s) ∧
    (∀ a b : ℕ, 3 ∣ eisNorm (a + 1) (b + 1) ↔ (a + 2 * b) % 3 = 0) ∧
    (∀ s : ℂ, 1 < s.re → mellin (fun t => (Real.exp (-t) : ℂ) * su3TorusTwisted t) s =
      Complex.Gamma s * 3 ^ s * ∑' p : ℕ × ℕ, fluxWeight (eisNorm (p.1 + 1) (p.2 + 1)) *
        ((eisNorm (p.1 + 1) (p.2 + 1) : ℕ) : ℂ) ^ (-s)) ∧
    (EisensteinCount → ∀ s : ℂ, 1 < s.re → mellin (fun t => ((Real.exp (-t) * su3Torus t : ℝ) : ℂ)) s =
      Complex.Gamma s * 3 ^ s * (RH.PhotonSector.Leta0 s - riemannZeta (2 * s))) :=
  ⟨casimir_shift, fun _ hs => mellin_su3Torus hs, three_dvd_eisNorm_iff, fun _ hs => mellin_su3TorusTwisted hs,
    fun h _ hs => mellin_su3Torus_of_count h hs⟩

end RH.SU3Torus
