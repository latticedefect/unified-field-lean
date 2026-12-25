import Vendor.Whole.Dec25.HurwitzGauge.ObsTension
import Vendor.Whole.Dec25.HurwitzGauge.ObsPositive
import Vendor.Whole.Dec25.HurwitzGauge.HurwitzFourD
import Vendor.Whole.Dec25.HurwitzGauge.WilsonBound
import Vendor.Whole.Dec25.SpinCharacters.Table

/-!
# A four-dimensional observable given by Hecke eigenvalues: the string tension of the Hurwitz gauge theory at width one

The 4D lattice theory with gauge group `SU(2)` and the density of `k` steps of the Hurwitz quaternions of norm `p` on every face
(`hurwitz_fourD_gap`: it has a volume-uniform gap). Its Wilson loop of spin `n/2` round a `T × 1` rectangle, in any plane, at any
place, on any `(ℤ/L)⁴`, `L ≥ 3`, `T ≤ L`:

* **`hurwitz_loop_fourD`**: it is `κ_n(p)^{kT}` up to `((|κ_n|^k + κ(ε))/(1 - ε)^{11})^T - |κ_n|^{kT}`, `κ(ε) ≤ 1984 ε²`, for any
  `ε < 1` with `|dens_k - 1| ≤ ε`. Nothing assumed.
* **`hecke_tension`**: there are normalized eigenforms `g_{n,i}` of weight `n + 2` on `Γ₀(2)`, `i < invDim n`, such that whenever
  `|κ_m(p)| ≤ M` for `m ≥ 1` and `M² < |κ_n(p)|`,
  `-log |W_n(T)| = T · (-k log |∑_i a_{g_{n,i}}(p)/((p+1) √pⁿ (n+1))|) + o(1)` as `k → ∞`, uniformly in the volume.
* **`hecke_tension_every_prime`**: at every odd prime `p` some even `n` with `invDim n ≠ 0` satisfies the condition. Nothing assumed.
* **`hurwitz_tension_three`**: at `p = 3` the spins `3` and `4` do: the tensions are `k log 63` and `k log (243/13)`.
* `hurwitz_tension_lower`: `|W_n(T)| ≤ e^{-t k T}` for `t < -log |κ_n|`, `k ≥ k₀(t)`, at every `T ≤ L` and every `L ≥ 3` at once.
* **`hurwitz_tension_ramanujan`**: under `RamanujanAtTwo n p` the tension per step `-log |κ_n(p)|` is at least `-log (2√p/(p+1)) > 0`, a
  number without `n`; `hurwitz_ramanujan_three`: at `p = 3`, spins 3 and 4, with no hypothesis.
* **`hurwitz_loop_odd_fourD`**: the loops of half-integer spin are exactly `0`.
* **`hurwitz_fourD_theory`**: one statement: at every odd prime and every large even `k`, a plaquette weight whose 4D theory has a
  volume-uniform gap, a positive transfer operator at every side, and this tension.

**What is arithmetic here, and what is not.** The loop theorem holds for the steps of any non-central points of `SU(2)`
(`ObsTension.lean`): for one element `g` the tension is `-k log |χ_n(g)/(n+1)|` (`one_point_tension`), a true statement with no arithmetic. What is
arithmetic is the number that stands in it: `κ_n(p)` is a sum of level-2 Hecke eigenvalues (`hurwitzKappa_forms`, Eichler's link), so it
vanishes for odd `n` (the point set is closed under `x ↦ −x`: true of any such set, not arithmetic) and for `n = 2, 4, 10`, where
there is no newform (at `n = 10` the space `S₁₂(Γ₀(2))` has dimension 2, all old), and Deligne's bound for the forms bounds the tension from below with no
`n` in the bound. In contrast to the gap, the observable changes with the eigenvalue.

**What it is not.** (1) Width one: the energy of two sources one lattice step apart. For large rectangles at integer spin the sources
are screened (`ObsLoop.lean`), so this is not a confining tension at large distance. (2) The strong-coupling end: the weight is near
constant. (3) A map of a Brandt module or of an `L`-function into the theory: it is the eigenvalue at one prime `p`, in the weight by
construction and read back from a 4D loop by a theorem.

Used by name: `step_loop`, `step_tension`, `step_tension_lower`, `exists_dominant`, `loop_odd_zero` (`ObsTension.lean`),
`transferW_dens_nonneg` (`ObsPositive.lean`), `hurwitzWeight`, `hurwitz_uniformGapW`, `abs_dens_hurwitz_le` (`HurwitzFourD.lean`),
`hurwitzKappa_forms`, `hurwitzKappa_eq_zero`, `abs_hurwitzKappa_le_inv`, `abs_hurwitzKappa_le_walk` (`HurwitzPlaquette.lean`),
`heckeTr_twelve_three` (`SpinCharacters/Table.lean`), `ramanujanAtTwo_six_three`, `ramanujanAtTwo_eight_three`,
`ramanujanAtTwo_fourteen_three` (`HurwitzWalk/Ramanujan.lean`).
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.HurwitzGauge

open MeasureTheory StatementsV3 Filter Topology YMCentre.Toy2D CongruenceSubgroup UpperHalfPlane ModularFormClass
open RH.EichlerHurwitz RH.EichlerLink RH.DLadder.Four RH.SpinCharacters RH.HurwitzWalk

/-- **The 4D Wilson loop** of spin `n/2` round the `T × 1` rectangle at `x` in the plane `(μ, ν)`, in the theory on `(ℤ/L)⁴` with the
density of `k` Hurwitz steps of norm `p` on every face. -/
def hurwitzLoop4 (p k n : ℕ) (L : ℕ) [NeZero L] (x : LatticeSite L) (μ ν : Fin 4) (T : ℕ) : ℝ :=
  faceExp L (dens (S p) (hurwitzPoint p) k) (loopVar n x μ ν T)

/-- It is the expectation in the theory of any plaquette weight proportional to the density, `hurwitzWeight` among them. -/
theorem hurwitzLoop4_eq {p k : ℕ} (n : ℕ) {ω : PlaqWeight 2} {a : ℝ} (ha : a ≠ 0)
    (hω : ∀ U, ω.w U = dens (S p) (hurwitzPoint p) k U / a) (L : ℕ) [NeZero L] (x : LatticeSite L) (μ ν : Fin 4) (T : ℕ) :
    faceExp L ω.w (loopVar n x μ ν T) = hurwitzLoop4 p k n L x μ ν T := by
  have e : ω.w = fun U => a⁻¹ * dens (S p) (hurwitzPoint p) k U := funext fun U => by rw [hω, div_eq_inv_mul]
  rw [e, faceExp_smul (inv_ne_zero ha), hurwitzLoop4]

section

variable {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
include hp hp2

/-- **The 4D loop is the power of the Hecke coefficient**, with an explicit error, uniformly in the volume. -/
theorem hurwitz_loop_fourD {k : ℕ} (hk : 4 ≤ k) {ε : ℝ} (hε1 : ε < 1) (hε : ∀ U, |dens (S p) (hurwitzPoint p) k U - 1| ≤ ε) {n : ℕ}
    (hn : 1 ≤ n) {L : ℕ} [NeZero L] (hL : 3 ≤ L) {T : ℕ} (hT : T ≤ L) (x : LatticeSite L) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    |hurwitzLoop4 p k n L x μ ν T - hurwitzKappa p n ^ (k * T)| ≤
      ((|hurwitzKappa p n| ^ k + kap ε) / (1 - ε) ^ 11) ^ T - |hurwitzKappa p n| ^ (k * T) := by
  have h := step_loop (S_prime_nonempty hp hp2) (sig_pos hp.pos) (hurwitzPoint_off_centre hp) hk hε1 hε hn hL hT x hμν
  rwa [coef_eq_hurwitzKappa hp.pos] at h

/-- **The tension**, for a spin whose coefficient is above the square of all the others. -/
theorem hurwitz_tension {M : ℝ} (hM : ∀ m, 1 ≤ m → |hurwitzKappa p m| ≤ M) {n : ℕ} (hn : 1 ≤ n) (hMn : M ^ 2 < |hurwitzKappa p n|)
    (T : ℕ) {η : ℝ} (hη : 0 < η) : ∃ k₀ : ℕ, 4 ≤ k₀ ∧ ∀ k, k₀ ≤ k → ∀ (L : ℕ) [NeZero L], 3 ≤ L → T ≤ L →
      ∀ (x : LatticeSite L) (μ ν : Fin 4), μ ≠ ν → hurwitzLoop4 p k n L x μ ν T ≠ 0 ∧
        |-Real.log |hurwitzLoop4 p k n L x μ ν T| - T * (-(k * Real.log |hurwitzKappa p n|))| ≤ η := by
  have h := step_tension (S_prime_nonempty hp hp2) (sig_pos hp.pos) (hurwitzPoint_off_centre hp) (M := M)
    (fun m hm => by rw [coef_eq_hurwitzKappa hp.pos]; exact hM m hm) hn (by rwa [coef_eq_hurwitzKappa hp.pos]) T hη
  rwa [coef_eq_hurwitzKappa hp.pos] at h

/-- **At every length and every volume at once** the loop decays at any rate below `-log |κ_n(p)|` a step and a plaquette. -/
theorem hurwitz_tension_lower {M : ℝ} (hM : ∀ m, 1 ≤ m → |hurwitzKappa p m| ≤ M) {n : ℕ} (hn : 1 ≤ n)
    (hMn : M ^ 2 < |hurwitzKappa p n|) {t : ℝ} (ht : t < -Real.log |hurwitzKappa p n|) : ∃ k₀ : ℕ, 4 ≤ k₀ ∧ ∀ k, k₀ ≤ k →
      ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ T : ℕ, T ≤ L → ∀ (x : LatticeSite L) (μ ν : Fin 4), μ ≠ ν →
        |hurwitzLoop4 p k n L x μ ν T| ≤ Real.exp (-(t * k)) ^ T :=
  step_tension_lower (S_prime_nonempty hp hp2) (sig_pos hp.pos) (hurwitzPoint_off_centre hp) (M := M)
    (fun m hm => by rw [coef_eq_hurwitzKappa hp.pos]; exact hM m hm) hn (by rwa [coef_eq_hurwitzKappa hp.pos])
    (by rwa [coef_eq_hurwitzKappa hp.pos])

/-- **At every odd prime there is a dominant spin**, and it carries forms: `n` is even and `invDim n ≠ 0`. -/
theorem hurwitz_dominant : ∃ n, 1 ≤ n ∧ Even n ∧ invDim n ≠ 0 ∧ hurwitzKappa p n ≠ 0 ∧
    (∀ m, 1 ≤ m → |hurwitzKappa p m| ≤ |hurwitzKappa p n|) ∧ |hurwitzKappa p n| ^ 2 < |hurwitzKappa p n| := by
  obtain ⟨n, hn, h0, h1, h2⟩ := exists_dominant (S_prime_nonempty hp hp2) (sig_pos hp.pos) (hurwitzPoint_off_centre hp)
  simp only [coef_eq_hurwitzKappa hp.pos] at h0 h1 h2
  refine ⟨n, hn, ?_, fun hd => h0 ?_, h0, h1, h2⟩
  · by_contra hodd
    exact h0 (hurwitzKappa_eq_zero (Or.inl (Nat.not_even_iff_odd.1 hodd)) hp hp2)
  · refine hurwitzKappa_eq_zero ?_ hp hp2
    rcases (invDim_eq_zero_iff n).1 hd with h | h | h | h | h
    · exact Or.inl h
    all_goals omega

/-- **The loops of half-integer spin are exactly zero** in the 4D theory: there is no form of odd weight on `Γ₀(2)`. -/
theorem hurwitz_loop_odd_fourD {k : ℕ} (hk : 4 ≤ k) {n : ℕ} (hn : Odd n) {L : ℕ} [NeZero L] (hL : 2 ≤ L) {T : ℕ} (hT1 : 1 ≤ T)
    (hT : T ≤ L) (x : LatticeSite L) {μ ν : Fin 4} (hμν : μ ≠ ν) : hurwitzLoop4 p k n L x μ ν T = 0 :=
  loop_odd_zero (continuous_dens (S_prime_nonempty hp hp2) (sig_pos hp.pos) (hurwitzPoint_off_centre hp) hk)
    (dens_negOne (fun m hm => by rw [coef_eq_hurwitzKappa hp.pos]; exact hurwitzKappa_eq_zero (Or.inl hm) hp hp2) hk)
    hn hL hT1 hT x hμν

/-- **Under Ramanujan at level 2 the tension per step has a floor without the spin**: `-log (2√p/(p+1)) > 0`. -/
theorem hurwitz_tension_ramanujan {n : ℕ} (h : RamanujanAtTwo n p) (h0 : hurwitzKappa p n ≠ 0) :
    0 < -Real.log (2 * Real.sqrt p / ((p : ℝ) + 1)) ∧
      -Real.log (2 * Real.sqrt p / ((p : ℝ) + 1)) ≤ -Real.log |hurwitzKappa p n| := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h1 : 0 < 2 * Real.sqrt p / ((p : ℝ) + 1) := by positivity
  have h2 : 2 * Real.sqrt p / ((p : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; exact two_sqrt_lt hp.one_lt
  exact ⟨neg_pos.2 (Real.log_neg h1 h2), neg_le_neg (Real.log_le_log (abs_pos.2 h0) (abs_hurwitzKappa_le_walk hp hp2 h))⟩

end

/-! ## The Hecke eigenvalues -/

/-- **The 4D string tension at width one is given by the level-2 Hecke eigenvalues.** There are normalized eigenforms `g_{n,i}` of
weight `n + 2` on `Γ₀(2)`, `i < invDim n`, such that at every odd prime `p` and every spin `n/2` with `M² < |κ_n(p)|`, `M` a bound of the
`|κ_m(p)|` with `m ≥ 1`: for each length `T`, as the number `k` of steps grows,
`-log |W_n(T)| = T · (-k log |∑_i a_{g_{n,i}}(p)/((p+1) √pⁿ (n+1))|) + o(1)`, uniformly in the volume. -/
theorem hecke_tension :
    ∃ g : (n : ℕ) → Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2),
      (∀ n : ℕ, 1 ≤ n → ∀ i, IsNormalizedEigenformWt ((n : ℤ) + 2) 2 (g n i)) ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ n : ℕ, 1 ≤ n → ∀ M : ℝ, (∀ m, 1 ≤ m → |hurwitzKappa p m| ≤ M) → M ^ 2 < |hurwitzKappa p n| →
        ∀ T : ℕ, ∀ η : ℝ, 0 < η → ∃ k₀ : ℕ, 4 ≤ k₀ ∧ ∀ k, k₀ ≤ k → ∀ (L : ℕ) [NeZero L], 3 ≤ L → T ≤ L →
          ∀ (x : LatticeSite L) (μ ν : Fin 4), μ ≠ ν → hurwitzLoop4 p k n L x μ ν T ≠ 0 ∧
            |-Real.log |hurwitzLoop4 p k n L x μ ν T| -
              T * (-(k * Real.log ‖(∑ i, (qExpansion 1 (g n i)).coeff p) / (((p : ℂ) + 1) * (Real.sqrt p : ℂ) ^ n * ((n : ℂ) + 1))‖))| ≤ η := by
  have key : ∀ n : ℕ, ∃ g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2), 1 ≤ n →
      (∀ i, IsNormalizedEigenformWt (n + 2) 2 (g i)) ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → (hurwitzKappa p n : ℂ) =
        (∑ i, (qExpansion 1 (g i)).coeff p) / ((p + 1) * Real.sqrt p ^ n * (n + 1)) := fun n => by
    by_cases hn : 1 ≤ n
    · obtain ⟨g, h1, h2⟩ := hurwitzKappa_forms n hn
      exact ⟨g, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hn⟩
  choose g hg using key
  refine ⟨g, fun n hn => (hg n hn).1, fun p hp hp2 n hn M hM hMn T η hη => ?_⟩
  have e : ‖(∑ i, (qExpansion 1 (g n i)).coeff p) / (((p : ℂ) + 1) * (Real.sqrt p : ℂ) ^ n * ((n : ℂ) + 1))‖ = |hurwitzKappa p n| := by
    rw [← (hg n hn).2 p hp hp2, Complex.norm_real, Real.norm_eq_abs]
  rw [e]
  exact hurwitz_tension hp hp2 hM hn hMn T hη

/-- **At every odd prime, with nothing assumed**: the eigenforms of some weight `n + 2` on `Γ₀(2)`, `n` even, give the 4D tension at spin
`n/2`, and their sum at `p` is not zero. -/
theorem hecke_tension_every_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ n, 1 ≤ n ∧ Even n ∧ invDim n ≠ 0 ∧ ∃ g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2),
      (∀ i, IsNormalizedEigenformWt (n + 2) 2 (g i)) ∧ ∑ i, (qExpansion 1 (g i)).coeff p ≠ 0 ∧
      ∀ T : ℕ, ∀ η : ℝ, 0 < η → ∃ k₀ : ℕ, 4 ≤ k₀ ∧ ∀ k, k₀ ≤ k → ∀ (L : ℕ) [NeZero L], 3 ≤ L → T ≤ L →
        ∀ (x : LatticeSite L) (μ ν : Fin 4), μ ≠ ν → hurwitzLoop4 p k n L x μ ν T ≠ 0 ∧
          |-Real.log |hurwitzLoop4 p k n L x μ ν T| -
            T * (-(k * Real.log ‖(∑ i, (qExpansion 1 (g i)).coeff p) / (((p : ℂ) + 1) * (Real.sqrt p : ℂ) ^ n * ((n : ℂ) + 1))‖))| ≤ η := by
  obtain ⟨n, hn, he, hd, h0, h1, h2⟩ := hurwitz_dominant hp hp2
  obtain ⟨g, hg, hk⟩ := hurwitzKappa_forms n hn
  have e : ‖(∑ i, (qExpansion 1 (g i)).coeff p) / (((p : ℂ) + 1) * (Real.sqrt p : ℂ) ^ n * ((n : ℂ) + 1))‖ = |hurwitzKappa p n| := by
    rw [← hk p hp hp2, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨n, hn, he, hd, g, hg, fun hz => h0 ?_, fun T η hη => ?_⟩
  · have := hk p hp hp2
    rw [hz, zero_div] at this
    exact_mod_cast this
  · rw [e]
    exact hurwitz_tension hp hp2 h1 hn h2 T hη

/-! ## `p = 3` -/

theorem sig_three : sig 3 = 1 / 2 := by
  rw [sig, show (3 : ℝ) / (4 * (3 : ℕ)) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem hurwitzKappa_six_three_eq : hurwitzKappa 3 6 = 1 / 63 := by
  have h := (hurwitz_loop_three 1).1
  rwa [hurwitzLoop_eq (by norm_num), pow_one, pow_one] at h

/-- **At `p = 3` every coefficient off spin zero is at most `1/8`.** -/
theorem abs_hurwitzKappa_three_le {m : ℕ} (hm : 1 ≤ m) : |hurwitzKappa 3 m| ≤ 1 / 8 := by
  have hp := Nat.prime_three
  have h2 : (3 : ℕ) ≠ 2 := by norm_num
  by_cases h15 : 15 ≤ m
  · refine (abs_hurwitzKappa_le_inv m hp h2).trans ?_
    have : (15 : ℝ) ≤ m := by exact_mod_cast h15
    rw [sig_three, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h3 : Real.sqrt ((3 : ℕ) : ℝ) ^ 2 = 3 := by rw [Real.sq_sqrt (by positivity)]; norm_num
  by_cases h0 : Odd m ∨ m = 2 ∨ m = 4 ∨ m = 10
  · rw [hurwitzKappa_eq_zero h0 hp h2]; norm_num
  have hcase : m = 6 ∨ m = 8 ∨ m = 12 ∨ m = 14 := by
    rw [not_or, Nat.not_odd_iff_even] at h0
    obtain ⟨⟨r, hr⟩, h0⟩ := h0
    omega
  rcases hcase with rfl | rfl | rfl | rfl
  · rw [hurwitzKappa_six_three_eq, abs_of_pos (by norm_num)]; norm_num
  · rw [hurwitzKappa_eight_three_neg, abs_of_neg (by norm_num)]; norm_num
  · have e : Real.sqrt ((3 : ℕ) : ℝ) ^ 12 = 729 := by
      calc _ = (Real.sqrt ((3 : ℕ) : ℝ) ^ 2) ^ 6 := by ring
        _ = 729 := by rw [h3]; norm_num
    rw [hurwitzKappa_eq 12 hp h2, RH.SpinCharacters.heckeTr_twelve_three, e, abs_of_neg (by norm_num)]; norm_num
  · refine (abs_hurwitzKappa_le_ramanujan hp h2 ramanujanAtTwo_fourteen_three).trans ?_
    have hs : Real.sqrt ((3 : ℕ) : ℝ) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hi : ((invDim 14 : ℕ) : ℝ) = 1 := by norm_num [invDim]
    rw [hi, div_le_div_iff₀ (by positivity) (by norm_num)]
    push_cast at hs ⊢
    linarith

/-- **At `p = 3`, with nothing assumed**: with `k` steps of norm 3 on every face, the 4D tensions at width one of spin `3` and spin `4` are
`k log 63` and `k log (243/13)` to leading order, uniformly in the volume. The numbers are the eigenvalues at `3` of the eigenforms of
weights 8 and 10 on `Γ₀(2)`, `12 = 4 · 27 · 7/63` and `-156 = -4 · 81 · 9 · 13/243`. -/
theorem hurwitz_tension_three (T : ℕ) {η : ℝ} (hη : 0 < η) : ∃ k₀ : ℕ, 4 ≤ k₀ ∧ ∀ k, k₀ ≤ k → ∀ (L : ℕ) [NeZero L], 3 ≤ L → T ≤ L →
    ∀ (x : LatticeSite L) (μ ν : Fin 4), μ ≠ ν →
      |-Real.log |hurwitzLoop4 3 k 6 L x μ ν T| - T * (k * Real.log 63)| ≤ η ∧
        |-Real.log |hurwitzLoop4 3 k 8 L x μ ν T| - T * (k * Real.log (243 / 13))| ≤ η := by
  have hp := Nat.prime_three
  have h2 : (3 : ℕ) ≠ 2 := by norm_num
  have a6 : |hurwitzKappa 3 6| = (63 : ℝ)⁻¹ := by rw [hurwitzKappa_six_three_eq, abs_of_pos (by norm_num)]; norm_num
  have a8 : |hurwitzKappa 3 8| = (243 / 13 : ℝ)⁻¹ := by rw [hurwitzKappa_eight_three_neg, abs_of_neg (by norm_num)]; norm_num
  obtain ⟨k₁, h41, h1⟩ := hurwitz_tension hp h2 (M := 1 / 8) (fun m hm => abs_hurwitzKappa_three_le hm) (n := 6) (by norm_num)
    (by rw [a6]; norm_num) T hη
  obtain ⟨k₂, -, h3⟩ := hurwitz_tension hp h2 (M := 1 / 8) (fun m hm => abs_hurwitzKappa_three_le hm) (n := 8) (by norm_num)
    (by rw [a8]; norm_num) T hη
  refine ⟨max k₁ k₂, h41.trans (le_max_left _ _), fun k hk L _ hL hT x μ ν hμν => ?_⟩
  have b1 := (h1 k ((le_max_left _ _).trans hk) L hL hT x μ ν hμν).2
  have b2 := (h3 k ((le_max_right _ _).trans hk) L hL hT x μ ν hμν).2
  rw [a6, Real.log_inv, mul_neg (k : ℝ), neg_neg] at b1
  rw [a8, Real.log_inv, mul_neg (k : ℝ), neg_neg] at b2
  exact ⟨b1, b2⟩

/-- **Ramanujan's floor at `p = 3`, spins 3 and 4, with no hypothesis**: every tension per step is at least `-log (√3/2) > 0`. -/
theorem hurwitz_ramanujan_three : ∀ n ∈ ({6, 8} : Finset ℕ),
    0 < -Real.log (2 * Real.sqrt (3 : ℕ) / (((3 : ℕ) : ℝ) + 1)) ∧
      -Real.log (2 * Real.sqrt (3 : ℕ) / (((3 : ℕ) : ℝ) + 1)) ≤ -Real.log |hurwitzKappa 3 n| := by
  intro n hn
  have hp := Nat.prime_three
  have h2 : (3 : ℕ) ≠ 2 := by norm_num
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl
  · exact hurwitz_tension_ramanujan hp h2 ramanujanAtTwo_six_three (by rw [hurwitzKappa_six_three_eq]; norm_num)
  · exact hurwitz_tension_ramanujan hp h2 ramanujanAtTwo_eight_three (by rw [hurwitzKappa_eight_three_neg]; norm_num)

/-! ## The theory in one statement -/

/-- **A 4D lattice gauge theory with a gap, a positive transfer operator, and a loop observable given by Hecke eigenvalues.** At every
odd prime `p` there is an even `n` with `κ_n(p) ≠ 0` such that, for every length `T` and `η > 0`, for all large `k` the theory with the
density of `2k` Hurwitz steps on every face has: a volume-uniform gap; a positive transfer operator at every side; and at spin `n/2` the
tension `-2k log |κ_n(p)|` at width one, uniformly in the volume. -/
theorem hurwitz_fourD_theory {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ n, 1 ≤ n ∧ Even n ∧ hurwitzKappa p n ≠ 0 ∧ ∀ T : ℕ, ∀ η : ℝ, 0 < η → ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      ∃ (ω : PlaqWeight 2) (a : ℝ), 0 < a ∧ (∀ U, ω.w U = dens (S p) (hurwitzPoint p) (2 * k) U / a) ∧ UniformGapW ω ∧
        (∀ (L : ℕ) [NeZero L] (f : RH.TransferOperator.L2 (RH.TransferOperator.sliceHaar 2 L)), 0 ≤ inner ℝ f (transferW ω L f)) ∧
        ∀ (L : ℕ) [NeZero L], 3 ≤ L → T ≤ L → ∀ (x : LatticeSite L) (μ ν : Fin 4), μ ≠ ν →
          |-Real.log |faceExp L ω.w (loopVar n x μ ν T)| - T * (-((2 * k : ℕ) * Real.log |hurwitzKappa p n|))| ≤ η := by
  obtain ⟨n, hn, he, -, h0, h1, h2⟩ := hurwitz_dominant hp hp2
  refine ⟨n, hn, he, h0, fun T η hη => ?_⟩
  obtain ⟨k₁, h41, hk₁⟩ := hurwitz_tension hp hp2 h1 hn h2 T hη
  obtain ⟨k₂, h42, hk₂⟩ := hurwitz_fourD_gap hp hp2
  refine ⟨max k₁ k₂, fun k hk => ?_⟩
  have hk1 : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk2 : k₂ ≤ k := (le_max_right _ _).trans hk
  obtain ⟨ω, ε, hε0, -, hω, -, hgap⟩ := hk₂ (2 * k) (by omega)
  have ha : 0 < 1 + ε := by linarith
  refine ⟨ω, 1 + ε, ha, hω, hgap, fun L _ f => ?_, fun L _ hL hT x μ ν hμν => ?_⟩
  · exact transferW_dens_nonneg (S_prime_nonempty hp hp2) (sig_pos hp.pos) (hurwitzPoint_off_centre hp) (h41.trans hk1) ha hω L f
  · rw [hurwitzLoop4_eq n ha.ne' hω]
    exact (hk₁ (2 * k) (by omega) L hL hT x μ ν hμν).2

end RH.HurwitzGauge

#print axioms RH.HurwitzGauge.hurwitz_loop_fourD
#print axioms RH.HurwitzGauge.hurwitz_tension
#print axioms RH.HurwitzGauge.hurwitz_tension_lower
#print axioms RH.HurwitzGauge.hurwitz_dominant
#print axioms RH.HurwitzGauge.hurwitz_loop_odd_fourD
#print axioms RH.HurwitzGauge.hurwitz_tension_ramanujan
#print axioms RH.HurwitzGauge.hecke_tension
#print axioms RH.HurwitzGauge.hecke_tension_every_prime
#print axioms RH.HurwitzGauge.hurwitz_tension_three
#print axioms RH.HurwitzGauge.hurwitz_ramanujan_three
#print axioms RH.HurwitzGauge.hurwitz_fourD_theory
