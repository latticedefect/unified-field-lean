import Vendor.Whole.Jan02.NightLight.FullPlaces
import Vendor.Whole.Dec29.TwistedTorus.Gauss
import Vendor.Whole.Dec14.Exchange167.Exchange167

/-!
# Bosons on a network: each prime walk any number of times, and bosons and fermions cancel

Tom's §10.1.1b and nugget 19: the determinant below the line is the boson's, the integral over a field; above the line it is the fermion's.

**What the tree had**, used by name. Gauss's integral for a positive matrix, `∫ e^{−½ x·Mx} = (2π)^{n/2}/√det M` (`RH.TwistedTorus.gauss_form`), which was to be this section's theorem. The fermion's sum over full and empty places, equal to the product over the prime walks (`RH.NightLight.FullPlaces.full_places`, `full_is_primes`). The balance `mᵢ Bᵢⱼ = mⱼ Bⱼᵢ` at 167 (`RH.Exchange167.photon_balance_two`).

A field `x` on the places of a network with masses `m` has the energy `½ ∑ᵢ mᵢ xᵢ (xᵢ − z (Bx)ᵢ)` (`field`). Let `Z` be the integral of `e^{−energy}` over all fields.

* **`energy_positive`**: if the masses balance the network, `q` ways out of each place at most, and `|z| q < 1`, the energy is positive except at `x = 0`.
* **`boson_times_fermion`**: then `Z² · ∏ mᵢ · ∑_S (−z)^{#S} det B[S, S] = (2π)^H`. Two real fields, which are one charged boson, against one charged fermion: the product does not depend on the hopping `z`, nor on the network.
* **`boson_walks`**: `Z² ∏ mᵢ/(2π)^H = ∏_d (1 − z^d)^{−π_d}`, over the prime walks. Each factor is `1 + z^d + z^{2d} + ⋯`: a boson goes round a prime walk any number of times, a fermion once or not at all.
* **`network_bosons`**: both at 167 for real `|z| < ⅓`.

**What it teaches.** On a network boson and fermion have one list of prime walks and differ only in how often a walk may be used. So one of each leave a number that no longer knows the network.

**Triviality check.** It is Gauss's integral at the matrix `m(1 − zB)`, with the determinant read through `full_places`. The balance of the masses is what makes the matrix symmetric.

**What it is not.** Free fields: nothing acts on anything. The time of the walks is their number of steps.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.BosonWalks

open Finset Matrix MeasureTheory RH.NightLight.PrimeWalks RH.NightLight.PrimeWalkCount RH.NightLight.FullPlaces
open RH.Thesis.Framework.Brandt (B167)
open RH.Thesis.Ramanujan167 (mass167)

variable {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) (m : Fin k → ℝ) (z : ℝ)

/-- The matrix of the energy: masses times `1 − zB`. -/
def field : Matrix (Fin k) (Fin k) ℝ := diagonal m * (1 - z • B.map (Int.cast : ℤ → ℝ))

theorem field_apply (i j : Fin k) : field B m z i j = m i * ((if i = j then 1 else 0) - z * B i j) := by
  rw [field, diagonal_mul]; simp [Matrix.one_apply]

/-- The bosons' sum over all fields. -/
def bosons : ℝ := ∫ x : Fin k → ℝ, Real.exp (-(1 / 2 * (x ⬝ᵥ field B m z *ᵥ x)))

theorem field_det : (field B m z).det = (∏ i, m i) * (1 - z • B.map (Int.cast : ℤ → ℝ)).det := by rw [field, det_mul, det_diagonal]

variable {B m z}

/-- **The energy is positive.** -/
theorem energy_positive {q : ℝ} (hm : ∀ i, 0 < m i) (hB : ∀ i j, 0 ≤ B i j) (hs : ∀ i j, m i * B i j = m j * B j i)
    (hq : ∀ i, ∑ j, (B i j : ℝ) ≤ q) (hz : |z| * q < 1) : (field B m z).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    rw [conjTranspose_apply, star_trivial, field_apply, field_apply]
    by_cases h : i = j
    · rw [h]
    · rw [if_neg h, if_neg (Ne.symm h)]; linear_combination z * hs i j
  · have e : star x ⬝ᵥ field B m z *ᵥ x = ∑ i, m i * x i ^ 2 - z * ∑ i, ∑ j, m i * B i j * (x i * x j) := by
      rw [star_trivial, dotProduct, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mulVec, dotProduct, mul_sum, mul_sum]
      have h1 : m i * x i ^ 2 = ∑ j, x i * (m i * (if i = j then 1 else 0) * x j) := by simp; ring
      rw [h1, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [field_apply]; ring
    have b0 : ∀ i j, (0 : ℝ) ≤ m i * B i j := fun i j => mul_nonneg (hm i).le (by exact_mod_cast hB i j)
    have s1 : ∑ i, ∑ j, m i * B i j * x i ^ 2 ≤ q * ∑ i, m i * x i ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [show ∑ j, m i * (B i j : ℝ) * x i ^ 2 = (m i * x i ^ 2) * ∑ j, (B i j : ℝ) by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring, mul_comm q]
      exact mul_le_mul_of_nonneg_left (hq i) (mul_nonneg (hm i).le (sq_nonneg _))
    have s2 : ∑ i, ∑ j, m i * B i j * x j ^ 2 = ∑ i, ∑ j, m i * B i j * x i ^ 2 := by
      rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs]
    have s3 : |∑ i, ∑ j, m i * B i j * (x i * x j)| ≤ ∑ i, ∑ j, m i * B i j * x i ^ 2 := by
      have h2 : ∑ i, ∑ j, m i * (B i j : ℝ) * |x i * x j| ≤ ∑ i, ∑ j, m i * B i j * ((x i ^ 2 + x j ^ 2) / 2) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (b0 i j)
        rw [abs_mul]; nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      have h3 : ∑ i, ∑ j, m i * (B i j : ℝ) * ((x i ^ 2 + x j ^ 2) / 2) = ∑ i, ∑ j, m i * B i j * x i ^ 2 := by
        have : ∑ i, ∑ j, m i * (B i j : ℝ) * ((x i ^ 2 + x j ^ 2) / 2) = (∑ i, ∑ j, m i * B i j * x i ^ 2 + ∑ i, ∑ j, m i * B i j * x j ^ 2) / 2 := by
          rw [← sum_add_distrib, sum_div]
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_add_distrib, sum_div]
          exact sum_congr rfl fun j _ => by ring
        rw [this, s2]; ring
      refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))).trans (h2.trans h3.le)
      rw [abs_mul, abs_of_nonneg (b0 i j)]
    have s4 : 0 < ∑ i, m i * x i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      have h0 : x i ≠ 0 := hi
      exact sum_pos' (fun i _ => mul_nonneg (hm i).le (sq_nonneg _)) ⟨i, mem_univ _, mul_pos (hm i) (by positivity)⟩
    rw [e, sub_pos]
    calc z * ∑ i, ∑ j, m i * B i j * (x i * x j) ≤ |z| * |∑ i, ∑ j, m i * B i j * (x i * x j)| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ |z| * (q * ∑ i, m i * x i ^ 2) := mul_le_mul_of_nonneg_left (s3.trans s1) (abs_nonneg z)
      _ = |z| * q * ∑ i, m i * x i ^ 2 := by ring
      _ < 1 * ∑ i, m i * x i ^ 2 := mul_lt_mul_of_pos_right hz s4
      _ = _ := one_mul _

/-- **Bosons and fermions cancel.** -/
theorem boson_times_fermion (h : (field B m z).PosDef) :
    bosons B m z ^ 2 * (∏ i, m i) * ∑ S : Finset (Fin k), (-z) ^ #S * amplitude (B.map (Int.cast : ℤ → ℝ)) S = (2 * Real.pi) ^ k := by
  have hd := h.det_pos
  rw [full_places, mul_assoc, ← field_det, bosons, RH.TwistedTorus.gauss_form h, div_pow, Real.sq_sqrt hd.le, div_mul_cancel₀ _ hd.ne', Fintype.card_fin,
    ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by positivity)]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem cx_det : (1 - ((z : ℝ) : ℂ) • cx B).det = (((1 - z • B.map (Int.cast : ℤ → ℝ)).det : ℝ) : ℂ) := by
  have h := RingHom.map_det Complex.ofRealHom (1 - z • B.map (Int.cast : ℤ → ℝ))
  refine Eq.trans ?_ h.symm
  congr 1
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- **The bosons' sum is the product over the prime walks, each any number of times.** -/
theorem boson_walks (h : (field B m z).PosDef) (hB : ∀ i j, 0 ≤ B i j) (hz : |z| * ‖cx B‖ < 1) :
    HasProd (fun d : ℕ+ => ((1 - (z : ℂ) ^ (d : ℕ)) ^ (primes (ways B) d).ncard)⁻¹) (((bosons B m z ^ 2 * (∏ i, m i) / (2 * Real.pi) ^ k : ℝ)) : ℂ) := by
  have hp := prime_product hB (z := (z : ℂ)) (by rwa [Complex.norm_real, Real.norm_eq_abs])
  have hb := boson_times_fermion h
  rw [full_places] at hb
  have hpi : (2 * Real.pi) ^ k ≠ 0 := by positivity
  have hd : (1 - z • B.map (Int.cast : ℤ → ℝ)).det ≠ 0 := fun h0 => hpi (by rw [← hb, h0, mul_zero])
  rw [cx_det] at hp
  have e : bosons B m z ^ 2 * (∏ i, m i) / (2 * Real.pi) ^ k = ((1 - z • B.map (Int.cast : ℤ → ℝ)).det)⁻¹ := by
    rw [div_eq_iff hpi, ← hb]; field_simp
  rw [e, Complex.ofReal_inv]
  exact hp.inv₀ (by exact_mod_cast hd)

/-- **Bosons on the network at 167.** -/
theorem network_bosons (hz : |z| < 1 / 3) : bosons B167 (fun i => (mass167 i : ℝ)) z ^ 2 * (∏ i, (mass167 i : ℝ)) *
      ∑ S : Finset (Fin 15), (-z) ^ #S * amplitude (B167.map (Int.cast : ℤ → ℝ)) S = (2 * Real.pi) ^ 15 ∧
    HasProd (fun d : ℕ+ => ((1 - (z : ℂ) ^ (d : ℕ)) ^ (primes (ways B167) d).ncard)⁻¹)
      (((bosons B167 (fun i => (mass167 i : ℝ)) z ^ 2 * (∏ i, (mass167 i : ℝ)) / (2 * Real.pi) ^ 15 : ℝ)) : ℂ) := by
  have h0 : ∀ i j : Fin 15, 0 ≤ B167 i j := by
    letI : ∀ i j : Fin 15, Decidable (0 ≤ B167 i j) := fun _ _ => Int.decLe _ _
    decide
  have hm : ∀ i : Fin 15, 0 < mass167 i := by
    letI : ∀ i : Fin 15, Decidable (0 < mass167 i) := fun _ => Int.decLt _ _
    decide
  have h3 : ‖cx B167‖ ≤ ((3 : ℕ) : ℝ) := norm_le_rows B167 (by decide +kernel)
  have h := energy_positive (B := B167) (m := fun i => (mass167 i : ℝ)) (z := z) (q := 3) (fun i => by exact_mod_cast hm i) h0
    (fun i j => by exact_mod_cast RH.Exchange167.photon_balance_two i j) (fun i => by exact_mod_cast (RH.Exchange167.rowsum_two i).le) (by linarith)
  push_cast at h3
  exact ⟨boson_times_fermion h, boson_walks h h0 (by nlinarith [abs_nonneg z])⟩

end RH.NightLight.BosonWalks

#print axioms RH.NightLight.BosonWalks.energy_positive
#print axioms RH.NightLight.BosonWalks.boson_times_fermion
#print axioms RH.NightLight.BosonWalks.boson_walks
#print axioms RH.NightLight.BosonWalks.network_bosons
