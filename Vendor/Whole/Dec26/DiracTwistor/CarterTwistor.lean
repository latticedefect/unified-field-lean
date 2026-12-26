import Vendor.Whole.Dec26.DiracTwistor.RotorSpinor
import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.Carter

/-!
# Carter's constant is the size of Kerr's quadric on the light, and the product of two rotor energies

Tom, 2026-12-26: "keep going roger penrose".

The tree has Carter's constant `K` of a geodesic of Kerr's hole (`RH.GravityLaw.KerrGeodesic.carter`, constant by `carter_const`), found by separating the equations, and Kerr's quadric `Φ`
on twistor space, whose zeros are the hole's two light directions. Walker and Penrose (1970) say that the second is the reason for the first.

* **`quadric_ray`**: `Φ` does not change along a light ray, because the twistor does not.
* **`quadric_size`**: `|Φ|²/(1 + |Y|²)² = |x × s|² + a²(1 − s_z²) − 2a (x × s)_z`, `s` the direction of the light: at `a = 0` the square of the angular momentum.
* **`carter_is_twistor`**: for light in the tree's Kerr metric at `M = 0`, in its Boyer–Lindquist coordinates, `K = ṫ² |Φ|²/(1 + |Y|²)²`.
* **`carter_rotors`**: that size is `(r² + a²)(1 − s · s₁)(1 − s · s₂)`, `s₁`, `s₂` the two rotors of the hole. **`carter_is_rotors`**: so is Carter's constant, times `ṫ²`.
  `carter_zero_iff`: it is zero exactly for light along one of the two.
* **`carter_light`**: with mass, for light: `Δ K = (E (r² + a²) − a L − Σ ṙ)(E (r² + a²) − a L + Σ ṙ)`, one factor for each of the two light directions.

**What it teaches.** The hidden constant of a spinning hole measures how far the light is from each of the hole's own two directions: it is the product of the energies of the light's rotor with
the hole's two rotors.

**Triviality check.** `carter_is_twistor` is not put in: one side is the tree's constant in spheroidal coordinates, the other a polynomial on twistors. `carter_light` is `radial_equation` with a
difference of squares.

What is not here: `carter_is_twistor` with mass, which needs the two-index twistor equation in curved space (Walker and Penrose's own theorem); bodies with rest mass.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Complex RH.PenroseTwistor RH.RotorLeeYang RH.GravityLaw RH.GravityLaw.Horizon RH.GravityLaw.KerrGeodesic

variable {a x y z r θ : ℝ} {Y Y₁ Y₂ : ℂ}

/-- **Kerr's quadric does not change along a light ray.** -/
theorem quadric_ray (a x y z l : ℝ) (Y : ℂ) :
    quadric a (x + l * dir Y 0) (y + l * dir Y 1) (z + l * dir Y 2) Y = quadric a x y z Y := by
  have h : (1 + normSq Y : ℂ) ≠ 0 := by exact_mod_cast (one_add_pos Y).ne'
  have hn : (normSq Y : ℂ) = Y * (Y.re - I * Y.im) := by
    rw [normSq_eq_conj_mul_self, mul_comm]; congr 1; apply Complex.ext <;> simp
  have hY : (Y.re : ℂ) + I * Y.im = Y := by rw [mul_comm]; exact re_add_im Y
  have k : ((2 * Y.re - I * (2 * Y.im)) * Y ^ 2 + 2 * (1 - normSq Y) * Y - (2 * Y.re + I * (2 * Y.im)) : ℂ) = 0 := by
    rw [hn]; linear_combination (-2 : ℂ) * hY
  have e : quadric a (x + l * dir Y 0) (y + l * dir Y 1) (z + l * dir Y 2) Y = quadric a x y z Y +
      l / (1 + normSq Y) * ((2 * Y.re - I * (2 * Y.im)) * Y ^ 2 + 2 * (1 - normSq Y) * Y - (2 * Y.re + I * (2 * Y.im))) := by
    simp only [quadric, dir, Matrix.cons_val]
    push_cast
    field_simp
    ring
  rw [e, k, mul_zero, add_zero]

/-- The size of the quadric in ordinary vectors. -/
theorem quadric_size (a x y z : ℝ) (Y : ℂ) : normSq (quadric a x y z Y) / (1 + normSq Y) ^ 2 =
    (y * dir Y 2 - z * dir Y 1) ^ 2 + (z * dir Y 0 - x * dir Y 2) ^ 2 + (x * dir Y 1 - y * dir Y 0) ^ 2 + a ^ 2 * (1 - dir Y 2 ^ 2) -
      2 * a * (x * dir Y 1 - y * dir Y 0) := by
  have h := (one_add_pos Y).ne'
  simp only [dir, Matrix.cons_val]
  field_simp
  simp only [quadric, normSq_apply]
  simp [pow_two]
  ring

/-- **The size of the quadric is the product of the energies with the hole's two rotors.** -/
theorem carter_rotors (hxy : x ^ 2 + y ^ 2 = (r ^ 2 + a ^ 2) * Real.sin θ ^ 2) (hz : z = r * Real.cos θ) (h0 : (x : ℂ) - I * y ≠ 0)
    (h1 : (x - I * y) * Y₁ + (z - I * a) = r - I * (a * Real.cos θ : ℝ))
    (h2 : (x - I * y) * Y₂ + (z - I * a) = -(r - I * (a * Real.cos θ : ℝ))) (Y : ℂ) :
    normSq (quadric a x y z Y) / (1 + normSq Y) ^ 2 =
      (r ^ 2 + a ^ 2) * ((1 - dotR (rotorOf Y) (rotorOf Y₁)) * (1 - dotR (rotorOf Y) (rotorOf Y₂))) := by
  have hdot : ∀ W, dotR (rotorOf Y) (rotorOf W) = dir Y 0 * dir W 0 + dir Y 1 * dir W 1 + dir Y 2 * dir W 2 := fun W => by
    simp [dotR, Fin.sum_univ_three, rotorOf]
  obtain ⟨hR, -, -⟩ := axis_ne hxy h0
  have hu := dir_unit Y
  have hs := Real.sin_sq_add_cos_sq θ
  rw [quadric_size, hdot, hdot, kerr_rotor_out hxy hz h0 h1, kerr_rotor_in hxy hz h0 h2]
  simp only [Matrix.cons_val]
  subst hz
  generalize dir Y 0 = d₀ at *
  generalize dir Y 1 = d₁ at *
  generalize dir Y 2 = d₂ at *
  generalize Real.cos θ = c at *
  generalize Real.sin θ = s at *
  have e : (r ^ 2 + a ^ 2) * ((1 - (d₀ * ((r * x - a * y) / (r ^ 2 + a ^ 2)) + d₁ * ((r * y + a * x) / (r ^ 2 + a ^ 2)) + d₂ * c)) *
      (1 - (d₀ * (-(r * x + a * y) / (r ^ 2 + a ^ 2)) + d₁ * (-(r * y - a * x) / (r ^ 2 + a ^ 2)) + d₂ * -c))) =
      ((r ^ 2 + a ^ 2 - (d₀ * (r * x - a * y) + d₁ * (r * y + a * x)) - (r ^ 2 + a ^ 2) * (d₂ * c)) *
        (r ^ 2 + a ^ 2 + (d₀ * (r * x + a * y) + d₁ * (r * y - a * x)) + (r ^ 2 + a ^ 2) * (d₂ * c))) / (r ^ 2 + a ^ 2) := by
    field_simp
    ring
  rw [e, eq_div_iff hR]
  linear_combination r ^ 2 * (r ^ 2 + a ^ 2) * hu + ((d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) * r ^ 2 + d₂ ^ 2 * a ^ 2) * (hxy + (r ^ 2 + a ^ 2) * hs)

/-! ## Carter's constant of the tree's geodesics -/

/-- Cartesian coordinates of a point of the flat metric `kerrBL 0 a`. -/
def cart (a : ℝ) (p : Coord 4) : Fin 3 → ℝ :=
  ![√(p 1 ^ 2 + a ^ 2) * Real.sin (p 2) * Real.cos (p 3), √(p 1 ^ 2 + a ^ 2) * Real.sin (p 2) * Real.sin (p 3), p 1 * Real.cos (p 2)]

/-- With mass, for light: the radial equation is a product, one factor for each of the hole's light directions. -/
theorem carter_light {M a : ℝ} {γ : ℝ → Coord 4} {t : ℝ} (hp : γ t ∈ kerrDomain M a) (h0 : massSq M a γ t = 0) :
    Del M a (γ t 1) * carter M a γ t =
      (energy M a γ t * (γ t 1 ^ 2 + a ^ 2) - a * angMomZ M a γ t - Sig a (γ t 1) (γ t 2) * vel γ t 1) *
      (energy M a γ t * (γ t 1 ^ 2 + a ^ 2) - a * angMomZ M a γ t + Sig a (γ t 1) (γ t 2) * vel γ t 1) := by
  have h := radial_equation hp
  rw [h0] at h
  linear_combination h

/-- **Carter's constant is the size of Kerr's quadric**: for light in the tree's metric at `M = 0` that moves in the direction `dir Y`. -/
theorem carter_is_twistor {γ : ℝ → Coord 4} {t : ℝ} (hd : ∀ i, DifferentiableAt ℝ (fun u => γ u i) t) (hp : γ t ∈ kerrDomain 0 a)
    (hv : ∀ i, deriv (fun u => cart a (γ u) i) t = vel γ t 0 * dir Y i) :
    carter 0 a γ t = vel γ t 0 ^ 2 * (normSq (quadric a (cart a (γ t) 0) (cart a (γ t) 1) (cart a (γ t) 2) Y) / (1 + normSq Y) ^ 2) := by
  obtain ⟨hS, hD, hs⟩ := hp
  have hR : 0 < γ t 1 ^ 2 + a ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm (by simpa [Del] using hD))
  have h1 : HasDerivAt (fun u => γ u 1) (vel γ t 1) t := (hd 1).hasDerivAt
  have h2 : HasDerivAt (fun u => γ u 2) (vel γ t 2) t := (hd 2).hasDerivAt
  have h3 : HasDerivAt (fun u => γ u 3) (vel γ t 3) t := (hd 3).hasDerivAt
  have hq : HasDerivAt (fun u => √(γ u 1 ^ 2 + a ^ 2)) (γ t 1 * vel γ t 1 / √(γ t 1 ^ 2 + a ^ 2)) t := by
    have := ((h1.fun_pow 2).add_const (a ^ 2)).sqrt hR.ne'
    convert this using 1
    push_cast
    field_simp
  have v0 := (((hq.fun_mul h2.sin).fun_mul h3.cos).deriv).symm.trans (hv 0)
  have v1 := (((hq.fun_mul h2.sin).fun_mul h3.sin).deriv).symm.trans (hv 1)
  have v2 := ((h1.fun_mul h2.cos).deriv).symm.trans (hv 2)
  have hu := dir_unit Y
  have hq2 : √(γ t 1 ^ 2 + a ^ 2) ^ 2 = γ t 1 ^ 2 + a ^ 2 := Real.sq_sqrt hR.le
  have hq0 : √(γ t 1 ^ 2 + a ^ 2) ≠ 0 := (Real.sqrt_pos.2 hR).ne'
  have t1 := Real.sin_sq_add_cos_sq (γ t 2)
  have t2 := Real.sin_sq_add_cos_sq (γ t 3)
  have hSe : Sig a (γ t 1) (γ t 2) = γ t 1 ^ 2 + a ^ 2 * Real.cos (γ t 2) ^ 2 := rfl
  have hDe : Del 0 a (γ t 1) = γ t 1 ^ 2 + a ^ 2 := by simp [Del]
  rw [quadric_size, carter_eq_quadratic hS hs, quad_BL hS]
  simp only [cart, Matrix.cons_val, fB, fW, fX]
  rw [hDe]
  generalize √(γ t 1 ^ 2 + a ^ 2) = q at *
  generalize dir Y 0 = d₀ at *
  generalize dir Y 1 = d₁ at *
  generalize dir Y 2 = d₂ at *
  generalize Real.sin (γ t 2) = s at *
  generalize Real.cos (γ t 2) = c at *
  generalize Real.sin (γ t 3) = s' at *
  generalize Real.cos (γ t 3) = c' at *
  generalize Sig a (γ t 1) (γ t 2) = S at *
  generalize vel γ t 0 = T at *
  generalize vel γ t 1 = ρ at *
  generalize vel γ t 2 = α at *
  generalize vel γ t 3 = β at *
  generalize γ t 1 = r at *
  have hR' : r ^ 2 + a ^ 2 ≠ 0 := hR.ne'
  -- the angular momentum, the radial part and the speed, in the spheroidal coordinates
  have E3 : q * s * c' * (T * d₁) - q * s * s' * (T * d₀) = (r ^ 2 + a ^ 2) * s ^ 2 * β := by
    rw [← v0, ← v1]; field_simp; linear_combination (q ^ 2 * s * β) * t2 + s * β * hq2
  have E4 : q * s * c' * (T * d₀) + q * s * s' * (T * d₁) + r * c * (T * d₂) = r * ρ + a ^ 2 * s * c * α := by
    rw [← v0, ← v1, ← v2]; field_simp
    linear_combination (s * (r * ρ * s + q ^ 2 * c * α)) * t2 + r * ρ * t1 + s * c * α * hq2
  have E2 : (T * d₀) ^ 2 + (T * d₁) ^ 2 + (T * d₂) ^ 2 = S / (r ^ 2 + a ^ 2) * ρ ^ 2 + S * α ^ 2 + (r ^ 2 + a ^ 2) * s ^ 2 * β ^ 2 := by
    rw [← v0, ← v1, ← v2, ← hq2, hSe]
    field_simp
    linear_combination ((r * ρ * s + q ^ 2 * c * α) ^ 2 + q ^ 4 * s ^ 2 * β ^ 2) * t2 + r ^ 2 * (ρ ^ 2 + α ^ 2 * q ^ 2) * t1 + c ^ 2 * (ρ ^ 2 + α ^ 2 * q ^ 2) * hq2
  have E5 : T ^ 2 = S / (r ^ 2 + a ^ 2) * ρ ^ 2 + S * α ^ 2 + (r ^ 2 + a ^ 2) * s ^ 2 * β ^ 2 := by
    rw [← E2]; linear_combination (-T ^ 2) * hu
  have E6 : (-(r ^ 2 + a ^ 2) * (T - a * s ^ 2 * β) ^ 2 + s ^ 2 * ((r ^ 2 + a ^ 2) * β - a * T) ^ 2) / S = -T ^ 2 + (r ^ 2 + a ^ 2) * s ^ 2 * β ^ 2 := by
    rw [div_eq_iff hS, hSe]; linear_combination (a ^ 2 * (T ^ 2 - (r ^ 2 + a ^ 2) * s ^ 2 * β ^ 2)) * t1
  have v2' : ρ * c - r * s * α = T * d₂ := by linear_combination v2
  have E7 : T ^ 2 * ((q * s * s' * d₂ - r * c * d₁) ^ 2 + (r * c * d₀ - q * s * c' * d₂) ^ 2 + (q * s * c' * d₁ - q * s * s' * d₀) ^ 2 +
      a ^ 2 * (1 - d₂ ^ 2) - 2 * a * (q * s * c' * d₁ - q * s * s' * d₀)) =
      (q ^ 2 * s ^ 2 + r ^ 2 * c ^ 2) * T ^ 2 - (r * ρ + a ^ 2 * s * c * α) ^ 2 + a ^ 2 * (T ^ 2 - (ρ * c - r * s * α) ^ 2) -
        2 * a * T * ((r ^ 2 + a ^ 2) * s ^ 2 * β) := by
    rw [← E3, ← E4, v2']
    linear_combination (T ^ 2 * q ^ 2 * s ^ 2 * (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2)) * t2 + (T ^ 2 * (q ^ 2 * s ^ 2 + r ^ 2 * c ^ 2)) * hu
  have hw : (r ^ 2 + a ^ 2) * (S / (r ^ 2 + a ^ 2) * ρ ^ 2) = S * ρ ^ 2 := by field_simp
  rw [E6, E7, hq2]
  generalize S / (r ^ 2 + a ^ 2) * ρ ^ 2 = w at *
  subst hSe
  linear_combination (a ^ 2 * c ^ 2 - (r ^ 2 + a ^ 2)) * E5 - (r ^ 2 * T ^ 2 - α ^ 2 * (r ^ 2 + a ^ 2 * c ^ 2) * a ^ 2) * t1 - hw

/-- **Carter's constant of light is the product of its energies with the hole's two rotors**, times `ṫ² (r² + a²)`, at `M = 0`. -/
theorem carter_is_rotors {γ : ℝ → Coord 4} {t : ℝ} (hd : ∀ i, DifferentiableAt ℝ (fun u => γ u i) t) (hp : γ t ∈ kerrDomain 0 a)
    (hv : ∀ i, deriv (fun u => cart a (γ u) i) t = vel γ t 0 * dir Y i) (h0 : (cart a (γ t) 0 : ℂ) - I * cart a (γ t) 1 ≠ 0)
    (h1 : (cart a (γ t) 0 - I * cart a (γ t) 1) * Y₁ + (cart a (γ t) 2 - I * a) = γ t 1 - I * (a * Real.cos (γ t 2) : ℝ))
    (h2 : (cart a (γ t) 0 - I * cart a (γ t) 1) * Y₂ + (cart a (γ t) 2 - I * a) = -(γ t 1 - I * (a * Real.cos (γ t 2) : ℝ))) :
    carter 0 a γ t = vel γ t 0 ^ 2 * ((γ t 1 ^ 2 + a ^ 2) *
      ((1 - dotR (rotorOf Y) (rotorOf Y₁)) * (1 - dotR (rotorOf Y) (rotorOf Y₂)))) := by
  have hR : 0 ≤ γ t 1 ^ 2 + a ^ 2 := by positivity
  have hxy : cart a (γ t) 0 ^ 2 + cart a (γ t) 1 ^ 2 = (γ t 1 ^ 2 + a ^ 2) * Real.sin (γ t 2) ^ 2 := by
    simp only [cart, Matrix.cons_val]
    linear_combination (√(γ t 1 ^ 2 + a ^ 2) ^ 2 * Real.sin (γ t 2) ^ 2) * Real.sin_sq_add_cos_sq (γ t 3) + Real.sin (γ t 2) ^ 2 * Real.sq_sqrt hR
  rw [carter_is_twistor hd hp hv, carter_rotors hxy (show cart a (γ t) 2 = γ t 1 * Real.cos (γ t 2) from rfl) h0 h1 h2]

/-- **The constant is zero exactly for light along one of the hole's two directions.** -/
theorem carter_zero_iff {γ : ℝ → Coord 4} {t : ℝ} (hd : ∀ i, DifferentiableAt ℝ (fun u => γ u i) t) (hp : γ t ∈ kerrDomain 0 a)
    (hv : ∀ i, deriv (fun u => cart a (γ u) i) t = vel γ t 0 * dir Y i) (ht : vel γ t 0 ≠ 0) (h0 : (cart a (γ t) 0 : ℂ) - I * cart a (γ t) 1 ≠ 0)
    (h1 : (cart a (γ t) 0 - I * cart a (γ t) 1) * Y₁ + (cart a (γ t) 2 - I * a) = γ t 1 - I * (a * Real.cos (γ t 2) : ℝ))
    (h2 : (cart a (γ t) 0 - I * cart a (γ t) 1) * Y₂ + (cart a (γ t) 2 - I * a) = -(γ t 1 - I * (a * Real.cos (γ t 2) : ℝ))) :
    carter 0 a γ t = 0 ↔ Y = Y₁ ∨ Y = Y₂ := by
  have hR : γ t 1 ^ 2 + a ^ 2 ≠ 0 := by simpa [Del] using hp.2.1
  rw [carter_is_rotors hd hp hv h0 h1 h2, mul_eq_zero, or_iff_right (pow_ne_zero 2 ht), mul_eq_zero, or_iff_right hR, mul_eq_zero, sub_eq_zero, sub_eq_zero,
    eq_comm, dotR_eq_one_iff, eq_comm (a := (1 : ℝ)), dotR_eq_one_iff]

end RH.DiracTwistor
