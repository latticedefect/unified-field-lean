import Vendor.Whole.Dec28.DensityFabric.CondensateFraction
import Vendor.Whole.Dec23.ChemicalPotential.ChargedGas

/-!
# The condensate and the photon condensing at `s = 1`

Tom, 2026-12-28: "tie the condensate to the photon condensing at s = 1".

Hartnoll and Yang's gas at a prime `q` (`RH.FabricEntropy.gas α β ρ`, weight `αᵃ βᵇ ρ^{a+b}`) has quanta of charge `+1` and `−1`, with the
Frobenius pair `α, β` of the eigenvalue, `αβ = q`, at the fugacity `ρ = q^{−s}`. The photon is `(α, β) = (q, 1)`
(`RH.ChemicalPotential.photon_potential`), and its gas converges exactly for `s > 1` (`photon_condenses`): at `s = 1` its quanta of
charge `+1` cost nothing, `qρ = q^{1−s} = 1`. Here `s` is Hartnoll and Yang's variable, `s = σ + ½`.

* **`gas_neutral`**, **`neutral_hasSum`**: the neutral sector of the gas, `n` quanta of each charge, is a Bose mode of fugacity `αβρ²`.
* **`neutral_eq_photon`**: for every wave the neutral sector is the photon's: `αβ = q = q · 1`, so a neutral pair weighs one photon of each
  charge, `αβρ² = (qρ)(ρ)`. This is why the condensate does not see the wave.
* **`neutral_is_bose`**: at `ρ = q^{−s}` the neutral sector is `Z_q(2s − 1)`, the Bose mode of energy `log q` at `β = 2σ` of
  `DoublingDefect.lean`, and its inverse is the condensate fraction `c_q = 1 − q^{1−2s}` (`condFrac q (s − ½)`).
* **`photon_vacuum`**, **`photon_vacuum_tendsto`**: for `s > 1` the photon's gas is `1/((1 − q^{1−s})(1 − q^{−s}))`, so the weight of its
  empty state is `(1 − q^{1−s})(1 − q^{−s})`, which tends to `0` as `s → 1⁺`: at every prime the photon's quanta of charge `+1` fill.
* **`photon_iff_neutral`**: for `s > ½` and every prime `q`, the photon's gas at `q` converges exactly when the ground-state energies
  `log c_p` of the neutral channels of all the primes are summable: both say `s > 1`.
* **`neutral_hasProd`**, **`neutral_condensate_tendsto`**: over all the primes the neutral condensate is `∏_p c_p = 1/ζ(2s − 1)` for
  `s > 1`, and it tends to `0` as `s → 1⁺`. `ζ(2s − 1)` is `zetaShift s` of `AllPrimes.lean` by definition, whose pole at `s = 1`
  (`zetaShift_order`) is the `+1` of `rank + 1` in the product of the densities.
* **`neutral_at_photon_point`**: at `s = 1` a neutral pair of any wave weighs exactly one photon of charge `−1`, `q^{−1}`, so the neutral
  sector at `q` is `(1 − q^{−1})⁻¹`, `ζ`'s Euler factor at `1`.

**What it teaches.** The condensate of `CondensateFraction.lean` lives in the neutral channel of the charged gas, and a neutral pair is a
photon of each charge, for every wave. Its exponent is the sum of the photon's two, `2s − 1 = (s − 1) + s`. So the neutral channels of all
the primes give `ζ(2s − 1)`, and its pole `2s − 1 = 1` is the equation `s − 1 = 0`: the photon's quanta of charge `+1` becoming free. At
`s = 1` the photon condenses at every prime, its empty state losing all its weight, and the neutral pairs of all the primes condense
together, their empty state `1/ζ(2s − 1)` losing all its weight, because a pair then weighs one photon of charge `−1`, `1/q`, and `Σ 1/q`
diverges. One point, the photon's, read locally and globally; and the same pole gives the extra `1` of `rank + 1` at the centre.

**Language.** The tree's `Condensed` is one state carrying most of the weight; here that state is the empty one. Bose–Einstein
condensation of a mode is its occupation growing without bound, which empties the empty state. So "the photon condenses" and "the
empty-state condensate evaporates" are one event, read in the two languages.

**What is not trivial and what is.** `gas_neutral`, `neutral_eq_photon` and `neutral_at_photon_point` are algebra; `neutral_is_bose`
is a geometric series; `photon_iff_neutral` puts the tree's `photon_condenses` beside `summable_groundEnergy_iff` (Euler's divergence of
`Σ 1/p`); `neutral_hasProd` and `neutral_condensate_tendsto` are `hasProd_condFrac` and `condensate_evaporates` at `σ = s − ½`. The
global photon product `ζ(s)ζ(s − 1)` has its pole at `s = 2`; the coincidence at `s = 1` is between the photon at each prime and the
neutral channels of all of them.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityFabric

open Real Filter Topology RH.DensityFunctional
open RH.FabricEntropy (gas gas_hasSum hecke_factor_split)

/-! ## 1. The neutral sector -/

/-- **A neutral state of `n` pairs weighs `(αβρ²)ⁿ`.** -/
theorem gas_neutral (α β ρ : ℝ) (n : ℕ) : gas α β ρ (n, n) = (α * β * ρ ^ 2) ^ n := by
  simp only [gas, mul_pow, ← pow_mul]; ring

/-- **The neutral sector is a Bose mode of fugacity `αβρ²`.** -/
theorem neutral_hasSum {α β ρ : ℝ} (h0 : 0 ≤ α * β * ρ ^ 2) (h1 : α * β * ρ ^ 2 < 1) :
    HasSum (fun n : ℕ => gas α β ρ (n, n)) (1 - α * β * ρ ^ 2)⁻¹ := by
  simp only [gas_neutral]
  exact hasSum_geometric_of_lt_one h0 h1

/-- **For every wave the neutral sector is the photon's**: a neutral pair weighs one photon of each charge. -/
theorem neutral_eq_photon {q α β : ℝ} (hαβ : α * β = q) (ρ : ℝ) (n : ℕ) :
    gas α β ρ (n, n) = gas q 1 ρ (n, n) := by
  rw [gas_neutral, gas_neutral, hαβ, mul_one]

theorem neutral_fugacity {p : ℕ} (hp : p.Prime) (s : ℝ) :
    (p : ℝ) * ((p : ℝ) ^ (-s)) ^ 2 = (p : ℝ) ^ (-(2 * s - 1)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [sq_rpow_neg ⟨p, hp⟩ s, show -(2 * s - 1) = 1 + -(2 * s) by ring, Real.rpow_add hp0, Real.rpow_one]

/-- **The neutral sector at `q^{−s}` is the Bose mode `Z_q(2s − 1)`**, whose inverse is the condensate fraction `c_q = 1 − q^{1−2s}`,
for every wave with `αβ = q`. -/
theorem neutral_is_bose {p : ℕ} (hp : p.Prime) {α β : ℝ} (hαβ : α * β = p) {s : ℝ} (hs : 1 / 2 < s) :
    HasSum (fun n : ℕ => gas α β ((p : ℝ) ^ (-s)) (n, n)) (boseZ p (2 * s - 1)) ∧
      boseZ p (2 * s - 1) = (condFrac p (s - 1 / 2))⁻¹ := by
  obtain ⟨q0, q1⟩ := radius_mem hp (by linarith : 0 < 2 * s - 1)
  have hf : α * β * ((p : ℝ) ^ (-s)) ^ 2 = (p : ℝ) ^ (-(2 * s - 1)) := by rw [hαβ, neutral_fugacity hp]
  refine ⟨?_, ?_⟩
  · have h := neutral_hasSum (α := α) (β := β) (ρ := (p : ℝ) ^ (-s)) (by rw [hf]; exact q0.le) (by rw [hf]; exact q1)
    rw [hf] at h
    exact h
  · rw [condFrac_eq_weight, inv_inv]
    congr 1; ring

/-! ## 2. The photon at one prime -/

theorem photon_fugacity {p : ℕ} (hp : p.Prime) (s : ℝ) : (p : ℝ) * (p : ℝ) ^ (-s) = (p : ℝ) ^ (1 - s) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [show (1 : ℝ) - s = 1 + -s by ring, Real.rpow_add hp0, Real.rpow_one]

/-- **The photon's gas for `s > 1`**: `1/((1 − q^{1−s})(1 − q^{−s}))`; the weight of its empty state is `(1 − q^{1−s})(1 − q^{−s})`. -/
theorem photon_vacuum {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 < s) :
    HasSum (gas (p : ℝ) 1 ((p : ℝ) ^ (-s))) ((1 - (p : ℝ) ^ (1 - s)) * (1 - (p : ℝ) ^ (-s)))⁻¹ := by
  obtain ⟨a0, a1⟩ := radius_mem hp (by linarith : 0 < s - 1)
  obtain ⟨b0, b1⟩ := radius_mem hp (by linarith : 0 < s)
  have ha : (p : ℝ) * (p : ℝ) ^ (-s) = (p : ℝ) ^ (-(s - 1)) := by rw [photon_fugacity hp]; congr 1; ring
  have h := gas_hasSum (α := (p : ℝ)) (β := 1) (ρ := (p : ℝ) ^ (-s))
    (by rw [ha, Real.norm_eq_abs, abs_of_pos a0]; exact a1)
    (by rw [one_mul, Real.norm_eq_abs, abs_of_pos b0]; exact b1)
  rw [hecke_factor_split, one_mul, photon_fugacity hp, one_div] at h
  exact h

/-- **At every prime the photon's empty state loses its weight as `s → 1⁺`**: its quanta of charge `+1` fill. -/
theorem photon_vacuum_tendsto {p : ℕ} (hp : p.Prime) :
    Tendsto (fun s : ℝ => (1 - (p : ℝ) ^ (1 - s)) * (1 - (p : ℝ) ^ (-s))) (𝓝[>] 1) (𝓝 0) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have e : ∀ s : ℝ, (1 - (p : ℝ) ^ (1 - s)) * (1 - (p : ℝ) ^ (-s)) =
      (1 - Real.exp (Real.log p * (1 - s))) * (1 - Real.exp (Real.log p * (-s))) := fun s => by
    rw [Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hp0]
  simp only [e]
  have hc : Continuous fun s : ℝ => (1 - Real.exp (Real.log p * (1 - s))) * (1 - Real.exp (Real.log p * (-s))) := by
    fun_prop
  have h := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  simpa using h

/-- **The photon at one prime and the neutral channels of all the primes condense at the same `s`**: for `s > ½` and every prime `q`,
the photon's gas at `q` converges exactly when the ground-state energies `log c_p` of all the neutral channels are summable. -/
theorem photon_iff_neutral {q : ℕ} (hq : q.Prime) {s : ℝ} (hs : 1 / 2 < s) :
    Summable (gas (q : ℝ) 1 ((q : ℝ) ^ (-s))) ↔ Summable (groundEnergy (s - 1 / 2)) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  rw [RH.ChemicalPotential.photon_condenses hq1, summable_groundEnergy_iff (by linarith)]
  constructor <;> intro h <;> linarith

/-! ## 3. All the primes -/

/-- **The neutral condensate of all the primes is `1/ζ(2s − 1)`** for `s > 1`: `∏_p c_p(s − ½)`. -/
theorem neutral_hasProd {s : ℝ} (hs : 1 < s) :
    HasProd (fun p : Nat.Primes => condFrac (p : ℕ) (s - 1 / 2)) (primonZ (2 * s - 1))⁻¹ := by
  have h := hasProd_condFrac (σ := s - 1 / 2) (by linarith)
  rwa [show 2 * (s - 1 / 2) = 2 * s - 1 by ring] at h

/-- `ζ(2s − 1)`, the neutral channel of all the primes, is `zetaShift s` of `AllPrimes.lean`: `zetaShift u = riemannZeta (2u − 1)`. -/
theorem neutral_eq_zeta {s : ℝ} (hs : 1 < s) : ((primonZ (2 * s - 1) : ℝ) : ℂ) = riemannZeta (2 * (s : ℂ) - 1) := by
  rw [primonZ_eq (by linarith)]
  push_cast; ring_nf

/-- **The neutral condensate of all the primes evaporates at the photon's point**: `1/ζ(2s − 1) → 0` as `s → 1⁺`. -/
theorem neutral_condensate_tendsto :
    Tendsto (fun s : ℝ => (primonZ (2 * s - 1))⁻¹) (𝓝[>] 1) (𝓝 0) := by
  have hmap : Tendsto (fun s : ℝ => s - 1 / 2) (𝓝[>] 1) (𝓝[>] (1 / 2)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous fun s : ℝ => s - 1 / 2 := by fun_prop
      have := (hc.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
      convert this using 2; norm_num
    · filter_upwards [self_mem_nhdsWithin] with s hs
      show 1 / 2 < s - 1 / 2
      have : (1 : ℝ) < s := hs
      linarith
  have h := condensate_evaporates.comp hmap
  refine h.congr fun s => ?_
  simp only [Function.comp_apply]
  rw [show 2 * (s - 1 / 2) = 2 * s - 1 by ring]

/-- **At `s = 1` a neutral pair of any wave weighs one photon of charge `−1`**: `αβρ² = q^{−1}`, so the neutral sector at `q` is
`(1 − q^{−1})⁻¹`, `ζ`'s Euler factor at `1`. -/
theorem neutral_at_photon_point {p : ℕ} (hp : p.Prime) {α β : ℝ} (hαβ : α * β = p) :
    α * β * ((p : ℝ) ^ (-(1 : ℝ))) ^ 2 = (p : ℝ) ^ (-(1 : ℝ)) ∧
      HasSum (fun n : ℕ => gas α β ((p : ℝ) ^ (-(1 : ℝ))) (n, n)) (1 - (p : ℝ) ^ (-(1 : ℝ)))⁻¹ := by
  obtain ⟨q0, q1⟩ := radius_mem hp (one_pos : (0 : ℝ) < 1)
  have hf : α * β * ((p : ℝ) ^ (-(1 : ℝ))) ^ 2 = (p : ℝ) ^ (-(1 : ℝ)) := by
    rw [hαβ, neutral_fugacity hp]; norm_num
  refine ⟨hf, ?_⟩
  have h := neutral_hasSum (α := α) (β := β) (ρ := (p : ℝ) ^ (-(1 : ℝ))) (by rw [hf]; exact q0.le) (by rw [hf]; exact q1)
  rwa [hf] at h

end RH.DensityFabric
