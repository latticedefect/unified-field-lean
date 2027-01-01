import Vendor.Whole.Jan01.LightVortex.Shadow

/-!
# The primes in real time: the light of `E₈ ⊕ U`, counted by its energy, and its shadows in space-time

Tom, 2027-01-01: "we have the time direction solved". `Shadow.lean` counted the primes in the shadow of `E₈`, which has no time. The time is in the tree: it is the one negative direction of `E₈ ⊕ U`, in gravity the volume of a universe near its singularity (`RH.WallLattice`, whose lattice of walls is `E₈ ⊕ U` with the form of DeWitt), and it was not used.
Take two rays of light of the lattice that meet, `dawn` and `dusk`, `(dawn|dusk) = −1`; their sum is a clock. Every vector of `E₈` lifts to one light ray of the ten that `dawn` meets once, and its energy on the clock is its norm.

* **`light_shell`**: of the light of the lattice that meets `dawn` once, `240 σ₃(m)` rays have the energy `m`. **`prime_iff_light`**: `n ≥ 2` is prime exactly if they are `240 (n³ + 1)`. **`light_zeta`**: the sum of their energies to the power `−s` is `240 ζ(s) ζ(s − 3)`.
* **`same_time`**: two lattice points that are light, and meet with a negative product, have shadows on the same side of time. So all of this light goes one way in time, in the four dimensions too.
* **`shadows_count_primes`**: in space-time of four dimensions, `3 + 1`, with its own metric: the shadows of the light of energy `n` are all different, all inside the light cone, all on the side of time of `dawn`'s, and `n` is prime exactly if they are `240 (n³ + 1)`.

**What it teaches.** The count of the primes does not need a space without time. It is a count of light by energy in ten dimensions, and of massive points, all going one way in time, in four.

**Triviality check.** The null vectors `v + (v²/2) dawn + dusk` are the classical lift of a lattice to the cone; the count is that of `E₈`. New here is that it is read by a clock, and that the shadow keeps the count, puts every ray inside the cone and keeps the side of time.

**Not here.** That the energy on this clock is an energy of physics. Light that meets `dawn` more than once.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Filter Topology Set Matrix RH.PlaneJoins RH.LehmerMahler RH.DLadder RH.E8Absorption

/-! ## 1. The light of the lattice -/

/-- The pairing on whole numbers. -/
def prZ (m n : Fin 10 → ℤ) : ℤ := m ⬝ᵥ (starG *ᵥ n)

theorem pr_whole (m n : Fin 10 → ℤ) : pr (whole m) (whole n) = (prZ m n : ℝ) := by
  simp only [pr, prZ, formG, whole, dotProduct, mulVec, Matrix.map_apply, Int.cast_sum, Int.cast_mul]

/-- The first ray: the null root of the affine `E₈`. -/
def dawn : Fin 10 → ℤ := ![3, 2, 4, 0, 1, 2, 3, 4, 5, 6]

/-- The second. -/
def dusk : Fin 10 → ℤ := ![3, 2, 4, 1, 1, 2, 3, 4, 5, 6]

theorem dawn_dusk : prZ dawn dawn = 0 ∧ prZ dusk dusk = 0 ∧ prZ dawn dusk = -1 := by decide

/-- The part of a point of the lattice in `E₈`, in simple roots. -/
def inE8 (n : Fin 10 → ℤ) : Fin 8 → ℤ := ![n 1 - 2 * n 4, n 0 - 3 * n 4, n 2 - 4 * n 4, n 9 - 6 * n 4, n 8 - 5 * n 4, n 7 - 4 * n 4, n 6 - 3 * n 4, n 5 - 2 * n 4]

/-- The light ray over a vector of `E₈`, of energy `m`. -/
def ray (m : ℤ) (v : Fin 8 → ℤ) : Fin 10 → ℤ :=
  ![v 1 + 3 * (m + 1), v 0 + 2 * (m + 1), v 2 + 4 * (m + 1), 1, m + 1, v 7 + 2 * (m + 1), v 6 + 3 * (m + 1), v 5 + 4 * (m + 1), v 4 + 5 * (m + 1), v 3 + 6 * (m + 1)]

theorem ten {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_eight]; rfl

theorem prZ_dawn (n : Fin 10 → ℤ) : prZ n dawn = -n 3 := by
  simp [prZ, starG, dawn, dotProduct, mulVec, ten]

theorem prZ_dusk (n : Fin 10 → ℤ) : prZ n dusk = -(n 4 - n 3) := by
  simp [prZ, starG, dusk, dotProduct, mulVec, ten]; ring

/-- **The norm of a point, from its part in `E₈` and its two products.** -/
theorem prZ_self (n : Fin 10 → ℤ) : prZ n n = Qi (inE8 n) - 2 * (n 4 - n 3) * n 3 := by
  have e : prZ n n = 2 * n 0 * n 0 + 2 * n 1 * n 1 + 2 * n 2 * n 2 + 2 * n 3 * n 3 + 2 * n 4 * n 4 + 2 * n 5 * n 5 + 2 * n 6 * n 6 + 2 * n 7 * n 7 + 2 * n 8 * n 8 + 2 * n 9 * n 9 -
      2 * n 0 * n 9 - 2 * n 1 * n 2 - 2 * n 2 * n 9 - 2 * n 3 * n 4 - 2 * n 4 * n 5 - 2 * n 5 * n 6 - 2 * n 6 * n 7 - 2 * n 7 * n 8 - 2 * n 8 * n 9 := by
    simp only [prZ, dotProduct, mulVec, starG]
    simp only [ten]
    simp
    ring
  rw [e]
  simp [Qi, inE8, CartanMatrix.E₈, dotProduct, mulVec, Fin.sum_univ_eight]
  ring

/-- **The light of energy `m`**: null points of the lattice that meet `dawn` once and `dusk` `m` times. Its energy on the clock `dawn + dusk` is `m + 1`. -/
def Light (m : ℤ) : Set (Fin 10 → ℤ) := {n | prZ n n = 0 ∧ prZ n dawn = -1 ∧ prZ n dusk = -m}

theorem mem_light {m : ℤ} {n : Fin 10 → ℤ} : n ∈ Light m ↔ n 3 = 1 ∧ n 4 = m + 1 ∧ Qi (inE8 n) = 2 * m := by
  rw [Light, mem_ofPred_eq, prZ_self, prZ_dawn, prZ_dusk]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have a : n 3 = 1 := by omega
    have b : n 4 = m + 1 := by omega
    rw [a, b] at h1
    exact ⟨a, b, by linarith⟩
  · rintro ⟨a, b, c⟩
    rw [a, b, c]
    exact ⟨by ring, rfl, by ring⟩

theorem inE8_ray (m : ℤ) (v : Fin 8 → ℤ) : inE8 (ray m v) = v := by
  funext i; fin_cases i <;> simp [inE8, ray]

theorem ray_inE8 {m : ℤ} {n : Fin 10 → ℤ} (h3 : n 3 = 1) (h4 : n 4 = m + 1) : ray m (inE8 n) = n := by
  funext i; fin_cases i <;> simp [inE8, ray, h3, h4]

/-- **Each vector of `E₈` is one light ray**: the light of energy `m` and the vectors of norm `2m`. -/
def lightEquiv (m : ℤ) : Light m ≃ {v : Fin 8 → ℤ // Qi v = 2 * m} where
  toFun n := ⟨inE8 n.1, (mem_light.1 n.2).2.2⟩
  invFun v := ⟨ray m v.1, mem_light.2 ⟨rfl, rfl, by rw [inE8_ray]; exact v.2⟩⟩
  left_inv n := Subtype.ext (ray_inE8 (mem_light.1 n.2).1 (mem_light.1 n.2).2.1)
  right_inv v := Subtype.ext (inE8_ray m v.1)

/-- **`240 σ₃(m)` rays of light have the energy `m`.** -/
theorem light_shell {m : ℕ} (hm : 1 ≤ m) : (Light m).ncard = 240 * ArithmeticFunction.sigma 3 m := by
  rw [← rE8_eq m hm, rE8]
  exact Nat.card_congr (lightEquiv m)

/-- **The light of `E₈ ⊕ U` knows the primes.** -/
theorem prime_iff_light {n : ℕ} (hn : 2 ≤ n) : n.Prime ↔ (Light n).ncard = 240 * (n ^ 3 + 1) := by
  rw [prime_iff_shell hn, shadow_shell (by omega), light_shell (by omega)]

theorem Qz_pos (v : ZNz) : 0 < Qz v := by
  have h := two_le_Qz v
  have h1 : (0 : ℤ) < v.1 ⬝ᵥ (CartanMatrix.E₈ *ᵥ v.1) := by omega
  exact Int.cast_pos.2 h1

/-- The light that meets `dawn` once, but for the one ray of energy zero. -/
def Shining : Set (Fin 10 → ℤ) := {n | prZ n n = 0 ∧ prZ n dawn = -1 ∧ prZ n dusk ≠ 0}

/-- It is `E₈` without zero. -/
def shiningEquiv : Shining ≃ ZNz where
  toFun n := ⟨inE8 n.1, fun h0 => n.2.2.2 (by
    have h := (mem_light (m := -prZ n.1 dusk)).1 ⟨n.2.1, n.2.2.1, by ring⟩
    have h1 := h.2.2
    rw [h0] at h1
    have : Qi 0 = 0 := by simp [Qi]
    omega)⟩
  invFun v := ⟨ray (Qi v.1 / 2) v.1, by
    obtain ⟨k, hk⟩ : ∃ k, Qi v.1 = 2 * k := by
      obtain ⟨k, hk⟩ := (show Even (Qi v.1) from by
        have e : Qi v.1 = 2 * (v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2 + v.1 3 ^ 2 + v.1 4 ^ 2 + v.1 5 ^ 2 + v.1 6 ^ 2 + v.1 7 ^ 2 - v.1 0 * v.1 2 - v.1 1 * v.1 3 - v.1 2 * v.1 3 - v.1 3 * v.1 4 - v.1 4 * v.1 5 - v.1 5 * v.1 6 - v.1 6 * v.1 7) := by
          simp [Qi, CartanMatrix.E₈, dotProduct, mulVec, Fin.sum_univ_eight]; ring
        rw [e]; exact even_two_mul _)
      exact ⟨k, by omega⟩
    have hq : Qi v.1 / 2 = k := by omega
    have h := (mem_light (m := k) (n := ray k v.1)).2 ⟨rfl, rfl, by rw [inE8_ray]; exact hk⟩
    rw [hq]
    refine ⟨h.1, h.2.1, fun h0 => ?_⟩
    have h1 := h.2.2
    rw [h0] at h1
    have h2 : (0 : ℝ) < Qz v := Qz_pos v
    rw [Qz_eq_Qi, hk, show k = 0 by omega] at h2
    norm_num at h2⟩
  left_inv n := by
    have h := (mem_light (m := -prZ n.1 dusk)).1 ⟨n.2.1, n.2.2.1, by ring⟩
    refine Subtype.ext ?_
    show ray (Qi (inE8 n.1) / 2) (inE8 n.1) = n.1
    rw [h.2.2, Int.mul_ediv_cancel_left _ two_ne_zero]
    exact ray_inE8 h.1 h.2.1
  right_inv v := Subtype.ext (inE8_ray _ v.1)

/-- **The zeta function of the light**: the sum over it of its energy to the power `−s` is `240 ζ(s) ζ(s − 3)`. -/
theorem light_zeta {s : ℂ} (hs : 4 < s.re) : ∑' n : Shining, ((-prZ n.1 dusk : ℤ) : ℂ) ^ (-s) = 240 * (riemannZeta s * riemannZeta (s - 3)) := by
  have h2 : (2 : ℂ) ^ (-s) ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by rw [neg_ne_zero]; rintro rfl; norm_num at hs)).2 two_ne_zero
  have h := ZE8_eq_zeta hs
  rw [ZE8, epstein, ← shiningEquiv.tsum_eq] at h
  have e : ∀ n : Shining, ((Qz (shiningEquiv n) : ℝ) : ℂ) ^ (-s) = (2 : ℂ) ^ (-s) * ((-prZ n.1 dusk : ℤ) : ℂ) ^ (-s) := fun n => by
    have h1 := ((mem_light (m := -prZ n.1 dusk)).1 ⟨n.2.1, n.2.2.1, by ring⟩).2.2
    have h3 : Qz (shiningEquiv n) = 2 * ((-prZ n.1 dusk : ℤ) : ℝ) := by rw [Qz_eq_Qi]; exact_mod_cast h1
    have h4 : (0 : ℝ) ≤ ((-prZ n.1 dusk : ℤ) : ℝ) := by have := Qz_pos (shiningEquiv n); rw [h3] at this; linarith
    have h5 := Complex.mul_cpow_ofReal_nonneg (a := 2) (b := ((-prZ n.1 dusk : ℤ) : ℝ)) (by norm_num) h4 (-s)
    rw [h3]
    push_cast at h5 ⊢
    exact h5
  simp only [e] at h
  rw [tsum_mul_left] at h
  refine mul_left_cancel₀ h2 (h.trans ?_)
  ring

/-! ## 2. One side of time -/

section Leaf

variable {u w p q : Fin 10 → ℝ} (hf : ∀ X, pr (wind u w p q X) (wind u w p q X) = -(X 0 ^ 2 - X 1 ^ 2 - X 2 ^ 2 - X 3 ^ 2))

include hf

/-- Across the time of the leaf the form of the ten is not negative. -/
theorem across_time {v : Fin 10 → ℝ} (h : pr (wind u w p q ![1, 0, 0, 0]) v = 0) : 0 ≤ pr v v := by
  obtain ⟨T, hT⟩ : ∃ T, T = wind u w p q ![1, 0, 0, 0] := ⟨_, rfl⟩
  have h1 : pr T T = -1 := by rw [hT, hf]; simp
  rw [← hT] at h
  have h9 : T 9 ≠ 0 := fun h0 => by have := flat_nonneg h0; rw [h1] at this; norm_num at this
  have h2 : (v - (v 9 / T 9) • T) 9 = 0 := by simp [h9]
  have h3 := flat_nonneg h2
  rw [sub_eq_add_neg, ← neg_smul, pr_add_left, pr_add_right, pr_add_right] at h3
  simp only [pr_smul_left, pr_smul_right, h, pr_symm v T, h1] at h3
  nlinarith [sq_nonneg (v 9 / T 9)]

/-- **Light that meets with a negative product goes one way in time**, seen from the four dimensions. -/
theorem same_time (hz : ∀ (X : Fin 4 → ℝ) (n : Fin 10 → ℤ), (wind u w p q X = fun i => (n i : ℝ)) → X = 0) (hr : Free (wind u w p q ![1, 0, 0, 1])) {m n : Fin 10 → ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h1 : prZ m m = 0) (h2 : prZ n n = 0) (h3 : prZ m n < 0) : 0 < shade u w p q (whole m) 0 * shade u w p q (whole n) 0 := by
  have t : ∀ {k : Fin 10 → ℤ}, k ≠ 0 → prZ k k = 0 → shade u w p q (whole k) 0 ≠ 0 := fun {k} hk h0 h => by
    have := light_casts_mass hf hz hr hk (by rw [pr_whole, h0, Int.cast_zero])
    rw [interval, h] at this
    nlinarith [sq_nonneg (shade u w p q (whole k) 1), sq_nonneg (shade u w p q (whole k) 2), sq_nonneg (shade u w p q (whole k) 3)]
  have a := t hm h1
  have b := t hn h2
  by_contra hneg
  have hlt : shade u w p q (whole m) 0 * shade u w p q (whole n) 0 < 0 := lt_of_le_of_ne (not_lt.1 hneg) (mul_ne_zero a b)
  have hx : ∀ k : Fin 10 → ℝ, pr (wind u w p q ![1, 0, 0, 0]) k = -shade u w p q k 0 := fun k => by rw [pr_wind]; simp
  have hc := across_time hf (v := shade u w p q (whole n) 0 • whole m + (-shade u w p q (whole m) 0) • whole n) (by
    rw [pr_add_right, pr_smul_right, pr_smul_right, hx, hx]; ring)
  rw [pr_add_left, pr_add_right, pr_add_right] at hc
  simp only [pr_smul_left, pr_smul_right, pr_symm (whole n) (whole m), pr_whole, h1, h2, Int.cast_zero, mul_zero, zero_add, add_zero] at hc
  have h4 : ((prZ m n : ℤ) : ℝ) < 0 := by exact_mod_cast h3
  nlinarith [mul_pos_of_neg_of_neg hlt h4]

end Leaf

/-- Two rays of the light of `dawn` meet with a negative product, if they are two. -/
theorem light_meets {k : ℤ} {n : Fin 10 → ℤ} (h : n ∈ Light k) : prZ dawn n < 0 := by
  have h1 : prZ dawn n = prZ n dawn := by
    have := pr_symm (whole dawn) (whole n)
    rw [pr_whole, pr_whole] at this
    exact_mod_cast this
  rw [h1, h.2.1]; norm_num

/-- **The primes in space-time.** For each of the four turns of Lehmer's polynomial: space-time of four dimensions, `3 + 1`, with its metric, in the ten of `E₈ ⊕ U`, in which the shadows of the light of energy `n` are inside the light cone and on the side of time of the shadow of `dawn`, and `n ≥ 2` is prime exactly if there are `240 (n³ + 1)` of them. -/
theorem shadows_count_primes {y : ℝ} (hT : T y = 0) (hy : y ^ 2 < 4) : ∃ (x : ℝ) (u w p q : Fin 10 → ℝ), 2 * Real.cos x = y ∧
    (∀ X, pr (wind u w p q X) (wind u w p q X) = -interval X) ∧
    (∀ X, stepM ℝ *ᵥ wind u w p q X = wind u w p q (lor (Real.log lehmerNumber) x X)) ∧
    (∀ (k : ℤ), ∀ X ∈ (fun n => shade u w p q (whole n)) '' Light k, 0 < interval X ∧ 0 < shade u w p q (whole dawn) 0 * X 0) ∧
    ∀ n : ℕ, 2 ≤ n → (n.Prime ↔ ((fun n => shade u w p q (whole n)) '' Light n).ncard = 240 * (n ^ 3 + 1)) := by
  obtain ⟨x, u, w, p, q, hx, hf, hs, hz, hr⟩ := leaf hT hy
  refine ⟨x, u, w, p, q, hx, hf, hs, ?_, fun n hn => ?_⟩
  · rintro k X ⟨n, hn, rfl⟩
    have h0 : n ≠ 0 := by rintro rfl; have := (mem_light.1 hn).1; simp at this
    exact ⟨light_casts_mass hf hz hr h0 (by rw [pr_whole, hn.1, Int.cast_zero]), same_time hf hz hr (by decide) h0 dawn_dusk.1 hn.1 (light_meets hn)⟩
  · rw [ncard_image_of_injective _ fun a b h => shade_injective hr h]
    exact prime_iff_light hn

end RH.LightVortex

end

#print axioms RH.LightVortex.light_shell
#print axioms RH.LightVortex.prime_iff_light
#print axioms RH.LightVortex.light_zeta
#print axioms RH.LightVortex.across_time
#print axioms RH.LightVortex.same_time
#print axioms RH.LightVortex.shadows_count_primes
