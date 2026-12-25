import Vendor.Whole.Dec24.PrimeLayer.DeepLayers
import Vendor.Whole.Dec16.ShtukaRH.ShtukaRH
import Vendor.Whole.Nov03.FoldDoor.FoldDoor
import Vendor.Whole.Nov01.DeBruijnLadder

/-!
# The layers on a rung: each circle its own line, one live circle per strip, and the ladder glued step by step

Tom, 2026-12-24, on the zeros below `σ = 1`: "its going to depend on the dimension the frobius is it breathing", "and the layers create
holomophoric", "and you go up and glue up the ladder".

A rung of rank `n` is `n` circles with dimensions `e : Fin n → ℕ`; its `L`-function is the tree's `RH.ShtukaRH.cycL e s = ∏ⱼ ζ(s − eⱼ)`, and
the Frobenius of `p` on the circle of dimension `e` is multiplication by `p^e` (`RH.ShtukaRH.charpolyRev_diagCyc_frob`). `DeepLayers` did one
circle of dimension `0`. Here:

**The Frobenius breathes with the dimension.** Layer `k` of the circle of dimension `e` is the `k`-th power of its Frobenius, `p^{ke}`, against
`p^{−kσ}` (`circleLayer`).
* `circle_layer_iff`: it converges exactly for `σ > e + 1/k`. The lines of a circle are `e + 1, e + ½, e + ⅓, …`, coming down onto `e`.
* **`ladder_glue`**: the first layer of the circle `e` converges exactly where some layer of the circle `e + 1` does, `σ > e + 1`. The top line
  of each circle is the floor of the next: that is how the ladder is glued.

**The layers of a rung.** `rungLag e p s = Σⱼ −log(1 − p^{eⱼ − s})`.
* `exp_rungLag`, `exp_rungLag_eulerPoly`: it is the logarithm of the rung's Euler factor, the tree's `cycEulerPoly e p` at `p^{−s}`.
* **`rungLag_series`**: layer `k` is the trace of the `k`-th power of the Frobenius, `(Σⱼ (pᵏ)^{eⱼ}) p^{−ks}/k`.
* **`photon_layers`**, `photon_trace`: on the photon's rung that trace is `photonCount n (pᵏ)`. `photon_cover_count`: over any field with `pᵏ`
  elements it is the count of isotropic lines (the tree's `isotropic_count`). So layer `k` of the photon's lag counts the photons over the
  `k`-fold cover of the prime.

**Gluing and going up.**
* `cycL_glue`, `rungLag_glue`: gluing two rungs multiplies their `L`-functions and adds their lags. `cycL_breathe`: raising every dimension by
  one is `s ↦ s − 1`.
* **`photon_step`**: `L_{n+2}(s) = ζ(s) · L_n(s − 1) · ζ(s − n)`: the rung two ranks up is this rung breathed once, with a new bottom circle
  `0` and a new top circle `n`. `photon_climb`: `k` steps. `e8_from_d4`: `E₈` is `D₄` breathed twice with the circles `0, 1` below and `5, 6`
  above. `rank_from_e8`: rank `8 + 2k` is `E₈` breathed `k` times (ranks 16, 24, 32 at `k = 4, 8, 12`).
* `photon_mirror`, **`photon_centre`**: for even `n` the circles are symmetric under `j ↦ n − 2 − j`, and `L_n(n − 1 − s) = ∏ᵢ ζ(1 − (s − eᵢ))`:
  reflecting the rung through its centre reflects every circle through its own seam. The centre `(n − 1)/2` is the seam of the doubled middle
  circle `n/2 − 1`.

**The deep layers of a rung are analytic, and the zeros are the first layers'.**
* `cycL_layers`: `cycL e s = ∏ⱼ firstZeta(s − eⱼ) · exp(Σⱼ deepSum(s − eⱼ))`. `rungDeep_differentiable`: the deep part is analytic on
  `Re s > eⱼ + ½` for all `j`. `cycL_zero_iff_first`: the rung vanishes exactly where one of its first layers does.

**One live circle per strip, with no use of the Riemann hypothesis.** In the strip `j < Re s < j + 1`:
* `strip_below`: a circle of dimension `a < j` has `Re(s − a) > 1`, all its layers converge. `strip_above`: a circle of dimension `a > j`
  has `Re(1 − (s − a)) > 1`, all the layers of its mirror converge. `strip_other_ne_zero`: neither vanishes there.
* **`cycL_strip_zero_iff`**: the rung vanishes exactly where `ζ(s − j)` does, and only if it has a circle of dimension `j`.
* `live_right`, `live_left` (with `zeta_mirror`): right of `j + ½` the zeros are those of the live circle's first layer, left of it those of
  its mirror's first layer.

**The seam.** **`seam`**: at a real `σ` in the strip of the circle `e`, the deep layers converge exactly right of `e + ½`, the mirror's deep
layers exactly left of it, and `e + ½` is the one point where neither does. `mirrorDeep_differentiable`: left of the seam the mirror's deep
layers are analytic.

**Any rank and any weight.** `norm_root_deep_le`, **`rank_deep_summable`**: if the `d` roots at each prime have moduli `p^{wᵢ/2}`, the deep
layers of the lags converge on `Re s > wᵢ/2 + ½` for all `i`. A circle of dimension `e` is weight `2e`, line `e + ½`.
`wave_deep_summable_weight`: a wave of weight `k`, roots of modulus `p^{(k−1)/2}`, line `k/2`.

`layer_ladder` puts these together with the tree's `cycL_zero_strip` (from RH): the zeros in the strip of the circle `j` are on its seam.

What is used and not proved here: that the live circle's first layer has no zero off the seam is the Riemann hypothesis, taken from the tree
(`RH.ShtukaRH.cycL_zero_strip`). The layer structure here places the seam; it does not prove that the zeros are on it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeLayer

open Real Filter Topology Finset
open RH.ShtukaRH (cycL cycEulerPoly cycL_eq_zero_iff cycL_zero_strip)
open RH.ShtukaFamily (photonExps photonCount photonPoly sum_pow_photonExps photonPoly_natCast isotropic_count W)
open RH.GluedGenus (e8Exps)
open scoped Matrix

/-! ## 1. The Frobenius breathes with the dimension -/

/-- Layer `k` of the circle of dimension `e` at the prime `p`: the `k`-th power of the Frobenius, `(p^e)^k`, against `p^{−kσ}`. -/
def circleLayer (e k : ℕ) (σ : ℝ) (p : Nat.Primes) : ℝ := (((p : ℕ) : ℝ) ^ e) ^ k * ((p : ℕ) : ℝ) ^ (-(k * σ))

/-- **Layer `k` of the circle of dimension `e` converges exactly for `σ > e + 1/k`.** -/
theorem circle_layer_iff (e : ℕ) {k : ℕ} (hk : 1 ≤ k) (σ : ℝ) : Summable (circleLayer e k σ) ↔ (e : ℝ) + 1 / k < σ := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e1 : circleLayer e k σ = fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-((k : ℝ) * (σ - e))) := by
    funext p
    have hp : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
    unfold circleLayer
    rw [← pow_mul, ← rpow_natCast, ← rpow_add hp]
    congr 1
    push_cast
    ring
  rw [e1, layer_summable_iff]
  constructor
  · intro h1
    have : 1 / (k : ℝ) < σ - e := by rw [div_lt_iff₀ hk0]; linarith
    linarith
  · intro h1
    have : 1 / (k : ℝ) < σ - e := by linarith
    rw [div_lt_iff₀ hk0] at this
    linarith

/-- **The ladder is glued**: the first layer of the circle `e` converges exactly where some layer of the circle `e + 1` does, on `σ > e + 1`.
The top line of each circle is the floor of the next. -/
theorem ladder_glue (e : ℕ) (σ : ℝ) :
    Summable (circleLayer e 1 σ) ↔ ∃ k : ℕ, 1 ≤ k ∧ Summable (circleLayer (e + 1) k σ) := by
  refine (circle_layer_iff e (le_refl 1) σ).trans ?_
  constructor
  · intro h
    have h' : (0 : ℝ) < σ - (e + 1) := by push_cast at h; linarith
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt h'
    refine ⟨m + 1, by omega, (circle_layer_iff (e + 1) (by omega) σ).2 ?_⟩
    push_cast
    linarith
  · rintro ⟨k, hk, h⟩
    rw [circle_layer_iff (e + 1) hk] at h
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have : (0 : ℝ) < 1 / k := by positivity
    push_cast at h ⊢
    linarith

/-! ## 2. The layers of a rung -/

/-- The lag of a rung at a prime: the sum over its circles, `Σⱼ −log(1 − p^{eⱼ − s})`. -/
def rungLag {n : ℕ} (e : Fin n → ℕ) (p : ℕ) (s : ℂ) : ℂ := ∑ j, -Complex.log (1 - (p : ℂ) ^ ((e j : ℂ) - s))

theorem norm_circle_lt {p : ℕ} (hp : p.Prime) {a : ℕ} {s : ℂ} (h : (a : ℝ) < s.re) : ‖(p : ℂ) ^ ((a : ℂ) - s)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos]
  refine rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) ?_
  simp only [Complex.sub_re, Complex.natCast_re]
  linarith

/-- **The lag of the rung is the logarithm of its Euler factor**, `∏ⱼ (1 − p^{eⱼ − s})⁻¹`. -/
theorem exp_rungLag {n : ℕ} (e : Fin n → ℕ) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : ∀ j, (e j : ℝ) < s.re) :
    Complex.exp (rungLag e p s) = (∏ j, (1 - (p : ℂ) ^ ((e j : ℂ) - s)))⁻¹ := by
  rw [rungLag, Complex.exp_sum, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.exp_neg, Complex.exp_log (one_sub_ne (norm_circle_lt hp (hs j)))]

/-- The same with the tree's Euler polynomial `cycEulerPoly e p = ∏ⱼ (1 − p^{eⱼ} X)` at `X = p^{−s}`, which is `det(1 − X · Frob_p)`
(`RH.ShtukaRH.charpolyRev_diagCyc_frob`). -/
theorem exp_rungLag_eulerPoly {n : ℕ} (e : Fin n → ℕ) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : ∀ j, (e j : ℝ) < s.re) :
    Complex.exp (rungLag e p s) = (((cycEulerPoly e p).map (Int.castRingHom ℂ)).eval ((p : ℂ) ^ (-s)))⁻¹ := by
  rw [exp_rungLag e hp hs, RH.ShtukaRH.eval_cycEulerPoly e hp.ne_zero]

/-- **Layer `k` of the rung is the trace of the `k`-th power of the Frobenius**: `rungLag = Σ_k (Σⱼ (pᵏ)^{eⱼ}) p^{−ks}/k`. -/
theorem rungLag_series {n : ℕ} (e : Fin n → ℕ) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : ∀ j, (e j : ℝ) < s.re) :
    HasSum (fun k : ℕ => (∑ j, (((p : ℂ) ^ k) ^ e j)) * ((p : ℂ) ^ (-s)) ^ k / k) (rungLag e p s) := by
  have h := hasSum_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    Complex.hasSum_taylorSeries_neg_log (norm_circle_lt hp (hs j))
  rw [rungLag]
  refine h.congr_fun fun k => ?_
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← RH.ShtukaRH.natCast_pow_mul_cpow_neg hp.ne_zero, mul_pow, ← pow_mul, ← pow_mul, mul_comm (e j) k]

/-- On the photon's rung the trace of the `k`-th power of the Frobenius is the photon count at `pᵏ`. -/
theorem photon_trace {n : ℕ} (hn : 1 ≤ n) (p k : ℕ) :
    ∑ j, (((p : ℂ) ^ k) ^ photonExps n j) = (photonCount n (p ^ k) : ℂ) := by
  rw [sum_pow_photonExps n hn, ← Nat.cast_pow, photonPoly_natCast]

/-- **Layer `k` of the photon's lag is the photon count over the `k`-fold cover**: `Σ_k photonCount n (pᵏ) · p^{−ks}/k`. -/
theorem photon_layers {n : ℕ} (hn : 1 ≤ n) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : ∀ j, (photonExps n j : ℝ) < s.re) :
    HasSum (fun k : ℕ => (photonCount n (p ^ k) : ℂ) * ((p : ℂ) ^ (-s)) ^ k / k) (rungLag (photonExps n) p s) := by
  have h := rungLag_series (photonExps n) hp hs
  simp only [photon_trace hn] at h
  exact h

/-- **The photon count over a cover is a count of isotropic lines**: over any field with `pᵏ` elements the hyperbolic space of dimension
`2(m + 1)` has `(pᵏ − 1) · photonCount (2(m + 1)) (pᵏ)` isotropic vectors other than `0`. `W F (m + 1) 0` is the tree's count of the pairs
`(x, y)` in `F^{m+1} × F^{m+1}` with `x · y = 0` (`RH.ShtukaFamily.card_isotropic`), and this is its `isotropic_count` at that field. -/
theorem photon_cover_count (F : Type) [Field F] [Fintype F] [DecidableEq F] {p k : ℕ} (hF : Fintype.card F = p ^ k) (m : ℕ) :
    W F (m + 1) 0 - 1 = (((p ^ k : ℕ) : ℤ) - 1) * (photonCount (2 * (m + 1)) (p ^ k) : ℤ) := by
  rw [isotropic_count, hF]
  have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have h2 : 2 * (m + 1) / 2 - 1 = m := by omega
  simp only [photonCount, h1, h2]
  push_cast
  ring

/-! ## 3. Gluing, breathing and going up -/

/-- **Gluing two rungs multiplies their `L`-functions**: the circles of the glued rung are the circles of both. -/
theorem cycL_glue {m n : ℕ} (e : Fin m → ℕ) (e' : Fin n → ℕ) (s : ℂ) : cycL (Fin.append e e') s = cycL e s * cycL e' s := by
  simp only [cycL, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- **and adds their lags.** -/
theorem rungLag_glue {m n : ℕ} (e : Fin m → ℕ) (e' : Fin n → ℕ) (p : ℕ) (s : ℂ) :
    rungLag (Fin.append e e') p s = rungLag e p s + rungLag e' p s := by
  simp only [rungLag, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- **Breathing once**: raising every circle's dimension by one moves the rung's `L`-function one step up, `s ↦ s − 1`. -/
theorem cycL_breathe {n : ℕ} (e : Fin n → ℕ) (s : ℂ) : cycL (fun j => e j + 1) s = cycL e (s - 1) := by
  unfold cycL
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  push_cast
  ring

/-- A product over the photon's circles: `0, 1, …, n − 2` and the centre `n/2 − 1`. -/
theorem prod_photonExps {M : Type*} [CommMonoid M] (n : ℕ) (hn : 1 ≤ n) (f : ℕ → M) :
    ∏ i : Fin n, f (photonExps n i) = (∏ j ∈ range (n - 1), f j) * f (n / 2 - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Fin.prod_univ_castSucc]
  have hlast : photonExps (m + 1) (Fin.last m) = (m + 1) / 2 - 1 := by simp [photonExps]
  have hcs : ∀ i : Fin m, photonExps (m + 1) (Fin.castSucc i) = i := fun i => by simp [photonExps, i.2]
  simp only [hlast, hcs, Nat.add_sub_cancel]
  rw [Fin.prod_univ_eq_prod_range (fun j => f j) m]

/-- **One step up the ladder.** The photon's `L`-function at rank `n + 2` is the one at rank `n` breathed once, glued with a new bottom circle
`0` and a new top circle `n`: `L_{n+2}(s) = ζ(s) · L_n(s − 1) · ζ(s − n)`. -/
theorem photon_step {n : ℕ} (hn : 2 ≤ n) (s : ℂ) :
    cycL (photonExps (n + 2)) s = riemannZeta s * cycL (photonExps n) (s - 1) * riemannZeta (s - n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hA : ∏ i : Fin (m + 2 + 2), riemannZeta (s - (photonExps (m + 2 + 2) i : ℂ)) =
      (∏ j ∈ range (m + 2 + 2 - 1), riemannZeta (s - (j : ℂ))) * riemannZeta (s - (((m + 2 + 2) / 2 - 1 : ℕ) : ℂ)) :=
    prod_photonExps (m + 2 + 2) (by omega) (fun j => riemannZeta (s - (j : ℂ)))
  have hB : ∏ i : Fin (m + 2), riemannZeta (s - 1 - (photonExps (m + 2) i : ℂ)) =
      (∏ j ∈ range (m + 2 - 1), riemannZeta (s - 1 - (j : ℂ))) * riemannZeta (s - 1 - (((m + 2) / 2 - 1 : ℕ) : ℂ)) :=
    prod_photonExps (m + 2) (by omega) (fun j => riemannZeta (s - 1 - (j : ℂ)))
  have h1 : m + 2 + 2 - 1 = m + 1 + 1 + 1 := by omega
  have h2 : (m + 2 + 2) / 2 - 1 = m / 2 + 1 := by omega
  have h3 : m + 2 - 1 = m + 1 := by omega
  have h4 : (m + 2) / 2 - 1 = m / 2 := by omega
  rw [h1, h2] at hA
  rw [h3, h4] at hB
  show ∏ i : Fin (m + 2 + 2), riemannZeta (s - (photonExps (m + 2 + 2) i : ℂ)) =
    riemannZeta s * (∏ i : Fin (m + 2), riemannZeta (s - 1 - (photonExps (m + 2) i : ℂ))) * riemannZeta (s - ((m + 2 : ℕ) : ℂ))
  rw [hA, hB, Finset.prod_range_succ (fun j : ℕ => riemannZeta (s - (j : ℂ))) (m + 1 + 1),
    Finset.prod_range_succ' (fun j : ℕ => riemannZeta (s - (j : ℂ))) (m + 1)]
  have e1 : ∀ j : ℕ, riemannZeta (s - ((j + 1 : ℕ) : ℂ)) = riemannZeta (s - 1 - (j : ℂ)) := fun j => by
    congr 1; push_cast; ring
  have e3 : riemannZeta (s - ((0 : ℕ) : ℂ)) = riemannZeta s := by simp
  simp only [e1, e3]
  ring

/-- **`k` steps up.** `L_{n+2k}(s) = ∏_{j<k} ζ(s − j) · L_n(s − k) · ∏_{j<k} ζ(s − (n + k + j − 1))`: the rung breathed `k` times, with `k`
circles below and `k` above. -/
theorem photon_climb {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (s : ℂ) :
    cycL (photonExps (n + 2 * k)) s =
      (∏ j ∈ range k, riemannZeta (s - j)) * cycL (photonExps n) (s - k) * ∏ j ∈ range k, riemannZeta (s - (n + k + j - 1)) := by
  induction k generalizing s with
  | zero =>
    show cycL (photonExps n) s = _
    simp
  | succ k ih =>
    change cycL (photonExps (n + 2 * k + 2)) s = _
    rw [photon_step (n := n + 2 * k) (by omega) s, ih (s - 1),
      Finset.prod_range_succ' (fun j : ℕ => riemannZeta (s - (j : ℂ))) k,
      Finset.prod_range_succ (fun j : ℕ => riemannZeta (s - ((n : ℂ) + ((k + 1 : ℕ) : ℂ) + (j : ℂ) - 1))) k]
    have a1 : ∀ j : ℕ, riemannZeta (s - ((j + 1 : ℕ) : ℂ)) = riemannZeta (s - 1 - (j : ℂ)) := fun j => by
      congr 1; push_cast; ring
    have a2 : ∀ j : ℕ, riemannZeta (s - ((n : ℂ) + ((k + 1 : ℕ) : ℂ) + (j : ℂ) - 1)) =
        riemannZeta (s - 1 - ((n : ℂ) + (k : ℂ) + (j : ℂ) - 1)) := fun j => by
      congr 1; push_cast; ring
    have a3 : s - ((k + 1 : ℕ) : ℂ) = s - 1 - (k : ℂ) := by push_cast; ring
    have a4 : riemannZeta (s - ((n + 2 * k : ℕ) : ℂ)) = riemannZeta (s - 1 - ((n : ℂ) + (k : ℂ) + (k : ℂ) - 1)) := by
      congr 1; push_cast; ring
    simp only [a1, a2, a3, a4, Nat.cast_zero, sub_zero]
    ring

/-- **`E₈` from `D₄`**: `D₄` breathed twice, with the circles `0, 1` below and `5, 6` above. -/
theorem e8_from_d4 (s : ℂ) :
    cycL e8Exps s = riemannZeta s * riemannZeta (s - 1) * cycL (photonExps 4) (s - 2) * (riemannZeta (s - 5) * riemannZeta (s - 6)) := by
  rw [RH.ShtukaRH.cycL_e8, RH.ShtukaRH.cycL_d4, show s - 2 - 1 = s - 3 by ring, show s - 2 - 2 = s - 4 by ring]
  ring

/-- **Every rank above `E₈`**: rank `8 + 2k` is `E₈` breathed `k` times, with `k` circles below and `k` above. Ranks 16, 24 and 32 are
`k = 4, 8, 12`. -/
theorem rank_from_e8 (k : ℕ) (s : ℂ) :
    cycL (photonExps (8 + 2 * k)) s =
      (∏ j ∈ range k, riemannZeta (s - j)) * cycL e8Exps (s - k) * ∏ j ∈ range k, riemannZeta (s - (7 + k + j)) := by
  rw [photon_climb (by norm_num) k s, RH.HurwitzShtuka.photonExps_eight]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  push_cast
  ring

/-- For even `n` the photon's circles are symmetric under `j ↦ n − 2 − j`. -/
theorem photon_mirror {M : Type*} [CommMonoid M] {n : ℕ} (hn : 2 ≤ n) (he : Even n) (f : ℕ → M) :
    ∏ i : Fin n, f (n - 2 - photonExps n i) = ∏ i : Fin n, f (photonExps n i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 2 := by
    obtain ⟨c, hc⟩ := he
    exact ⟨c - 1, by omega⟩
  have hA : ∏ i : Fin (2 * m + 2), f (2 * m + 2 - 2 - photonExps (2 * m + 2) i) =
      (∏ j ∈ range (2 * m + 2 - 1), f (2 * m + 2 - 2 - j)) * f (2 * m + 2 - 2 - ((2 * m + 2) / 2 - 1)) :=
    prod_photonExps (2 * m + 2) (by omega) (fun j => f (2 * m + 2 - 2 - j))
  have h1 : 2 * m + 2 - 1 = 2 * m + 1 := by omega
  have h2 : (2 * m + 2) / 2 - 1 = m := by omega
  have h3 : 2 * m + 2 - 2 - m = m := by omega
  rw [hA, prod_photonExps (2 * m + 2) (by omega) f, h1, h2, h3]
  congr 1
  exact (Finset.prod_congr rfl fun j _ => rfl).trans (Finset.prod_range_reflect f (2 * m + 1))

/-- **The ladder's centre.** Reflecting the photon's rung through `s ↦ n − 1 − s` reflects every circle through its own seam:
`L_n(n − 1 − s) = ∏ᵢ ζ(1 − (s − eᵢ))`. The centre `(n − 1)/2` is the seam of the doubled middle circle `n/2 − 1`. -/
theorem photon_centre {n : ℕ} (hn : 2 ≤ n) (he : Even n) (s : ℂ) :
    cycL (photonExps n) ((n : ℂ) - 1 - s) = ∏ i, riemannZeta (1 - (s - photonExps n i)) := by
  have h := photon_mirror hn he (fun a : ℕ => riemannZeta ((n : ℂ) - 1 - s - (a : ℂ)))
  refine h.symm.trans (Finset.prod_congr rfl fun i _ => ?_)
  congr 1
  have hle := RH.ShtukaRH.photonExps_le hn i
  rw [Nat.cast_sub hle, Nat.cast_sub hn]
  push_cast
  ring

/-! ## 4. The deep layers of a rung are analytic; its zeros are its first layers' -/

theorem firstZeta_mul_deep (s : ℂ) : firstZeta s * Complex.exp (deepSum s) = riemannZeta s := by
  rw [firstZeta, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- **The rung's `L`-function is its first layers times its deep layers.** -/
theorem cycL_layers {n : ℕ} (e : Fin n → ℕ) (s : ℂ) :
    cycL e s = (∏ j, firstZeta (s - e j)) * Complex.exp (∑ j, deepSum (s - e j)) := by
  rw [Complex.exp_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => (firstZeta_mul_deep _).symm

/-- **The deep layers of a rung are analytic right of every circle's seam**, on `Re s > eⱼ + ½` for all `j`. -/
theorem rungDeep_differentiable {n : ℕ} (e : Fin n → ℕ) :
    DifferentiableOn ℂ (fun s : ℂ => ∑ j, deepSum (s - e j)) {s : ℂ | ∀ j, (e j : ℝ) + 1 / 2 < s.re} := by
  intro s hs
  have hU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine (DifferentiableAt.fun_sum fun j _ => ?_).differentiableWithinAt
  have hj : 1 / 2 < (s - (e j : ℂ)).re := by
    have := hs j
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  have hd : DifferentiableAt ℂ deepSum (s - e j) := deepSum_differentiable.differentiableAt (hU.mem_nhds hj)
  exact hd.comp s (differentiableAt_id.sub_const _)

/-- **A rung vanishes exactly where one of its first layers does.** -/
theorem cycL_zero_iff_first {n : ℕ} (e : Fin n → ℕ) (s : ℂ) : cycL e s = 0 ↔ ∃ j, firstZeta (s - e j) = 0 := by
  rw [cycL_eq_zero_iff]
  exact exists_congr fun j => (firstZeta_zero_iff _).symm

/-! ## 5. One live circle per strip -/

/-- Below the strip: a circle of dimension `a < j` has every layer converging on `Re s > j`. -/
theorem strip_below {a j : ℕ} (ha : a < j) {s : ℂ} (h0 : (j : ℝ) < s.re) : 1 < (s - (a : ℂ)).re := by
  have : (a : ℝ) + 1 ≤ j := by exact_mod_cast ha
  simp only [Complex.sub_re, Complex.natCast_re]
  linarith

/-- Above the strip: a circle of dimension `a > j` has every layer of its mirror converging on `Re s < j + 1`. -/
theorem strip_above {a j : ℕ} (ha : j < a) {s : ℂ} (h1 : s.re < j + 1) : 1 < (1 - (s - (a : ℂ))).re := by
  have : (j : ℝ) + 1 ≤ a := by exact_mod_cast ha
  simp only [Complex.sub_re, Complex.one_re, Complex.natCast_re]
  linarith

/-- **In the strip of the circle `j` no other circle's factor vanishes**, with no use of the Riemann hypothesis. -/
theorem strip_other_ne_zero {a j : ℕ} (ha : a ≠ j) {s : ℂ} (h0 : (j : ℝ) < s.re) (h1 : s.re < j + 1) : riemannZeta (s - a) ≠ 0 := by
  rcases lt_or_gt_of_ne ha with h | h
  · exact riemannZeta_ne_zero_of_one_lt_re (strip_below h h0)
  · have hre := strip_above h h1
    refine RH.FoldDoor.zeta_ne_zero_of_re_nonpos ?_ ?_
    · simp only [Complex.sub_re, Complex.one_re, Complex.natCast_re] at hre ⊢
      linarith
    · rintro ⟨m, hm⟩
      have hs : s.re = (a : ℝ) - 2 * ((m : ℝ) + 1) := by
        have := congrArg Complex.re hm
        simp at this
        linarith
      rw [hs] at h0 h1
      have h0' : (j : ℤ) < (a : ℤ) - 2 * ((m : ℤ) + 1) := by exact_mod_cast h0
      have h1' : (a : ℤ) - 2 * ((m : ℤ) + 1) < (j : ℤ) + 1 := by exact_mod_cast h1
      omega

/-- **One live circle per strip.** In the strip `j < Re s < j + 1` the rung's `L`-function vanishes exactly where `ζ(s − j)` does, and only
if the rung has a circle of dimension `j`: with no use of the Riemann hypothesis. -/
theorem cycL_strip_zero_iff {n : ℕ} (e : Fin n → ℕ) (j : ℕ) {s : ℂ} (h0 : (j : ℝ) < s.re) (h1 : s.re < j + 1) :
    cycL e s = 0 ↔ (∃ i, e i = j) ∧ riemannZeta (s - j) = 0 := by
  rw [cycL_eq_zero_iff]
  constructor
  · rintro ⟨i, hi⟩
    have hij : e i = j := by
      by_contra hne
      exact strip_other_ne_zero hne h0 h1 hi
    exact ⟨⟨i, hij⟩, by rw [← hij]; exact hi⟩
  · rintro ⟨⟨i, hi⟩, hz⟩
    exact ⟨i, by rw [hi]; exact hz⟩

/-- In the critical strip `ζ` vanishes at `w` exactly when it does at the mirror point `1 − w` (the functional equation, through the tree's
`RH.Bridge.DeBruijn.zeta_one_sub_eq_zero`). -/
theorem zeta_mirror {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) : riemannZeta w = 0 ↔ riemannZeta (1 - w) = 0 := by
  constructor
  · intro h
    exact RH.Bridge.DeBruijn.zeta_one_sub_eq_zero ⟨h, h0, h1⟩
  · intro h
    have := RH.Bridge.DeBruijn.zeta_one_sub_eq_zero (ρ := 1 - w)
      ⟨h, by simp only [Complex.sub_re, Complex.one_re]; linarith, by simp only [Complex.sub_re, Complex.one_re]; linarith⟩
    rwa [sub_sub_cancel] at this

/-- **Right of the seam the zeros are the live circle's first layer's.** -/
theorem live_right {n : ℕ} (e : Fin n → ℕ) (j : ℕ) {s : ℂ} (h0 : (j : ℝ) + 1 / 2 < s.re) (h1 : s.re < j + 1) :
    cycL e s = 0 ↔ (∃ i, e i = j) ∧ firstZeta (s - j) = 0 := by
  rw [cycL_strip_zero_iff e j (by linarith) h1, firstZeta_zero_iff]

/-- **Left of the seam they are its mirror's first layer's.** -/
theorem live_left {n : ℕ} (e : Fin n → ℕ) (j : ℕ) {s : ℂ} (h0 : (j : ℝ) < s.re) (h1 : s.re < j + 1 / 2) :
    cycL e s = 0 ↔ (∃ i, e i = j) ∧ firstZeta (1 - (s - j)) = 0 := by
  have hm := zeta_mirror (w := s - j) (by simp only [Complex.sub_re, Complex.natCast_re]; linarith)
    (by simp only [Complex.sub_re, Complex.natCast_re]; linarith)
  rw [cycL_strip_zero_iff e j h0 (by linarith), firstZeta_zero_iff, hm]

/-- **The seam.** On the circle of dimension `e`, at a real `σ` in its strip, the deep layers converge exactly right of `e + ½`, the mirror's
deep layers exactly left of it, and `e + ½` is the one point where neither does. -/
theorem seam (e : ℕ) {σ : ℝ} (h0 : (e : ℝ) < σ) (h1 : σ < e + 1) :
    (Summable (fun p : Nat.Primes => deepR p (σ - e)) ↔ (e : ℝ) + 1 / 2 < σ) ∧
      (Summable (fun p : Nat.Primes => deepR p (1 - (σ - e))) ↔ σ < (e : ℝ) + 1 / 2) ∧
      ((¬ Summable (fun p : Nat.Primes => deepR p (σ - e)) ∧ ¬ Summable (fun p : Nat.Primes => deepR p (1 - (σ - e)))) ↔
        σ = (e : ℝ) + 1 / 2) := by
  have a := deep_real_iff (σ := σ - e) (by linarith)
  have b := deep_real_iff (σ := 1 - (σ - e)) (by linarith)
  refine ⟨a.trans ⟨fun h => by linarith, fun h => by linarith⟩, b.trans ⟨fun h => by linarith, fun h => by linarith⟩, ?_⟩
  rw [a, b]
  constructor
  · rintro ⟨h2, h3⟩
    have h2' := not_lt.1 h2
    have h3' := not_lt.1 h3
    linarith
  · intro h
    exact ⟨not_lt.2 (by linarith), not_lt.2 (by linarith)⟩

/-- **Left of the seam the mirror's deep layers are analytic.** -/
theorem mirrorDeep_differentiable : DifferentiableOn ℂ (fun s : ℂ => deepSum (1 - s)) {s : ℂ | s.re < 1 / 2} := by
  intro s hs
  have hs' : s.re < 1 / 2 := hs
  have hU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hm : 1 / 2 < (1 - s).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hd : DifferentiableAt ℂ deepSum (1 - s) := deepSum_differentiable.differentiableAt (hU.mem_nhds hm)
  exact (hd.comp s (differentiableAt_id.const_sub _)).differentiableWithinAt

/-! ## 6. Any rank and any weight -/

/-- **The deep layers of one root.** A root of modulus `p^{w/2}` (weight `w`) has deep layers at most `2 p^{−2σ}` for `Re s ≥ σ + w/2`,
`σ ≥ ½`. -/
theorem norm_root_deep_le (p : Nat.Primes) {γ : ℂ} {w σ : ℝ} (hγ : ‖γ‖ = ((p : ℕ) : ℝ) ^ (w / 2)) (hσ : 1 / 2 ≤ σ) {s : ℂ}
    (hs : σ + w / 2 ≤ s.re) :
    ‖-Complex.log (1 - γ * ((p : ℕ) : ℂ) ^ (-s)) - γ * ((p : ℕ) : ℂ) ^ (-s)‖ ≤ 2 * ((p : ℕ) : ℝ) ^ (-(2 * σ)) := by
  have hp : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
  have hp1 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.one_lt.le
  set z : ℂ := γ * ((p : ℕ) : ℂ) ^ (-s) with hz
  have hz1 : ‖z‖ ≤ ((p : ℕ) : ℝ) ^ (-σ) := by
    rw [hz, norm_mul, hγ, norm_cpow_prime, ← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hz2 : ‖z‖ < 3 / 4 := lt_of_le_of_lt hz1 (rpow_prime_lt hσ)
  have hn := norm_nonneg z
  have hlog := Complex.norm_log_one_add_sub_self_le (z := -z) (by rw [norm_neg]; linarith)
  rw [norm_neg] at hlog
  have e : -Complex.log (1 - z) - z = -(Complex.log (1 + -z) - -z) := by ring_nf
  rw [e, norm_neg]
  have h1 : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 ≤ 2 * ‖z‖ ^ 2 := by
    have hd : 0 < 1 - ‖z‖ := by linarith
    have : (1 - ‖z‖)⁻¹ ≤ 4 := by rw [inv_le_comm₀ hd (by norm_num)]; linarith
    nlinarith [sq_nonneg ‖z‖]
  have h2 : ‖z‖ ^ 2 ≤ ((p : ℕ) : ℝ) ^ (-(2 * σ)) := by
    rw [show -(2 * σ) = (-σ) * 2 by ring, rpow_mul (Nat.cast_nonneg _), rpow_two]
    exact pow_le_pow_left₀ hn hz1 2
  linarith

/-- **Rank `d`, any weights.** If the `d` roots at each prime have moduli `p^{wᵢ/2}`, the deep layers of the lags converge on
`Re s > wᵢ/2 + ½` for all `i`: each root's line is its weight's, `wᵢ/2 + ½`. -/
theorem rank_deep_summable {d : ℕ} {γ : Nat.Primes → Fin d → ℂ} {w : Fin d → ℝ} (hγ : ∀ p i, ‖γ p i‖ = ((p : ℕ) : ℝ) ^ (w i / 2))
    {s : ℂ} (hs : ∀ i, w i / 2 + 1 / 2 < s.re) :
    Summable fun p : Nat.Primes => ∑ i, (-Complex.log (1 - γ p i * ((p : ℕ) : ℂ) ^ (-s)) - γ p i * ((p : ℕ) : ℂ) ^ (-s)) := by
  refine summable_sum fun i _ => ?_
  have hσ : 1 / 2 < s.re - w i / 2 := by linarith [hs i]
  have h := (deep_layer_summable (k := 2) le_rfl hσ).mul_left 2
  push_cast at h
  exact Summable.of_norm_bounded h fun p => norm_root_deep_le p (hγ p i) hσ.le (by linarith)

/-- **A wave of weight `k`**: roots of modulus `p^{(k−1)/2}`; the deep layers of its lags converge on `Re s > k/2`. -/
theorem wave_deep_summable_weight {α β : Nat.Primes → ℂ} {k : ℝ} (hα : ∀ p, ‖α p‖ = ((p : ℕ) : ℝ) ^ ((k - 1) / 2))
    (hβ : ∀ p, ‖β p‖ = ((p : ℕ) : ℝ) ^ ((k - 1) / 2)) {s : ℂ} (hs : k / 2 < s.re) :
    Summable fun p : Nat.Primes => rootLag (α p) (β p) (((p : ℕ) : ℂ) ^ (-s)) - (α p + β p) * ((p : ℕ) : ℂ) ^ (-s) := by
  have hσ : 1 / 2 < s.re - (k - 1) / 2 := by linarith
  have h := (deep_layer_summable (k := 2) le_rfl hσ).mul_left 4
  push_cast at h
  refine Summable.of_norm_bounded h fun p => ?_
  have e : rootLag (α p) (β p) (((p : ℕ) : ℂ) ^ (-s)) - (α p + β p) * ((p : ℕ) : ℂ) ^ (-s) =
      (-Complex.log (1 - α p * ((p : ℕ) : ℂ) ^ (-s)) - α p * ((p : ℕ) : ℂ) ^ (-s)) +
        (-Complex.log (1 - β p * ((p : ℕ) : ℂ) ^ (-s)) - β p * ((p : ℕ) : ℂ) ^ (-s)) := by
    unfold rootLag; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have a := norm_root_deep_le p (hα p) hσ.le (s := s) (by linarith)
  have b := norm_root_deep_le p (hβ p) hσ.le (s := s) (by linarith)
  linarith

/-! ## 7. All of it -/

/-- **The layers on the ladder.** Layer `k` of the circle `e` converges exactly for `σ > e + 1/k`, and the first layer of the circle `e` exactly
where some layer of the circle `e + 1` does; one step up the ladder is `L_{n+2}(s) = ζ(s) L_n(s − 1) ζ(s − n)`; a rung is its first layers
times its deep layers, the deep layers analytic right of every seam; in the strip of the circle `j` the rung vanishes exactly where `ζ(s − j)`
does; `e + ½` is the one point of the strip of the circle `e` where neither the deep layers nor the mirror's converge; and, with the tree's RH,
the zeros in the strip of each circle are on its seam. -/
theorem layer_ladder :
    (∀ e k : ℕ, 1 ≤ k → ∀ σ : ℝ, Summable (circleLayer e k σ) ↔ (e : ℝ) + 1 / k < σ) ∧
      (∀ (e : ℕ) (σ : ℝ), Summable (circleLayer e 1 σ) ↔ ∃ k : ℕ, 1 ≤ k ∧ Summable (circleLayer (e + 1) k σ)) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ s : ℂ,
        cycL (photonExps (n + 2)) s = riemannZeta s * cycL (photonExps n) (s - 1) * riemannZeta (s - n)) ∧
      (∀ {n : ℕ} (e : Fin n → ℕ),
        DifferentiableOn ℂ (fun s : ℂ => ∑ j, deepSum (s - e j)) {s : ℂ | ∀ j, (e j : ℝ) + 1 / 2 < s.re} ∧
          ∀ s : ℂ, cycL e s = (∏ j, firstZeta (s - e j)) * Complex.exp (∑ j, deepSum (s - e j))) ∧
      (∀ {n : ℕ} (e : Fin n → ℕ) (j : ℕ) (s : ℂ), (j : ℝ) < s.re → s.re < j + 1 →
        (cycL e s = 0 ↔ (∃ i, e i = j) ∧ riemannZeta (s - j) = 0)) ∧
      (∀ (e : ℕ) (σ : ℝ), (e : ℝ) < σ → σ < e + 1 →
        ((¬ Summable (fun p : Nat.Primes => deepR p (σ - e)) ∧ ¬ Summable (fun p : Nat.Primes => deepR p (1 - (σ - e)))) ↔
          σ = (e : ℝ) + 1 / 2)) ∧
      (∀ {n : ℕ} (e : Fin n → ℕ) (j : Fin n) (s : ℂ), (e j : ℝ) < s.re → s.re < e j + 1 → cycL e s = 0 → s.re = e j + 1 / 2) :=
  ⟨fun e _ hk σ => circle_layer_iff e hk σ, ladder_glue, fun _ hn s => photon_step hn s,
    fun e => ⟨rungDeep_differentiable e, cycL_layers e⟩, fun e j _ h0 h1 => cycL_strip_zero_iff e j h0 h1,
    fun e _ h0 h1 => (seam e h0 h1).2.2, fun e j _ h0 h1 hz => cycL_zero_strip e j h0 h1 hz⟩

end RH.PrimeLayer
