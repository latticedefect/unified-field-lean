import Vendor.Whole.Jan01.LightVortex.Kronecker
import Vendor.Whole.Jan01.LightVortex.PrimeReturn
import Vendor.Whole.Dec13.PhaseIndependence.DeltaAngles
import Vendor.Whole.Dec13.PhaseIndependence.PrimeTouch
import Vendor.Whole.Dec25.HoleQuasicrystal.HoleQuasicrystal

/-!
# One spacetime carries the return of every prime

Tom, 2027-01-01: "Wire the primes", "its the solution to the spacetime physics". The return is one object: a scale and a turn. At the prime `p` the scale is `log p` and the turn `2θ_p`, `θ_p` the angle of Frobenius. Here all the primes of a finite set are put on one clock `s`: at the time `s` the prime `p` has gone `s/log p` of its way home and has turned by `(s/log p) 2θ_p`. That clock is the horizon of a solution of Einstein's vacuum equations.

* `rates`: the two rates of each prime. **`rates_free`**: they have no relation, if the `log p`, `iπ` and `iθ_p` are algebraically independent: OpenAI's theorem on logarithms, the named statement `RH.PhaseIndependence.OAILogIndependence`, and the independence of the angles.
* **`limits_together`**: then the limits of all the primes together are all the combinations of the limits of each (`RH.LightVortex.Limits`): one torus with two directions for each prime. No prime knows where another stands.
* **`prime_spacetime`**: there is a Myers–Perry hole, in `4n + 2` dimensions for `n` primes, an exact solution of Einstein's vacuum equations, on whose horizon the one clock does this: after the time `log p/κ` the first angle of `p` is home and the second has turned by `2θ_p`; and the clock comes arbitrarily near every point of the torus of all the angles, at arbitrarily late times.
* **`delta_spacetime`**: for Ramanujan's `Δ` and the eight primes below `20`: in `34` dimensions, on `OAILogIndependence` alone. `delta_spacetime_all`: for every finite set of primes, with Deligne's bound and Lehmer's conjecture.
* **`height_spacetime`**: the other clock, the height `t` on the critical line, on which the phase of `p` is `t log p`: a hole in `2n + 2` dimensions whose horizon fills the torus of the phases of Euler's product, for every finite set of primes, **with no hypothesis**. `RH.HoleQuasicrystal.prime_hole` had that it never closes.

**What it teaches.** Each prime is a return, and a return is a hole's own light (`RH.LightVortex.prime_hole`). Many returns with nothing in common are one hole with many planes of spin. The independence of the primes is that its horizon fills its torus.

**Triviality check.** That any rates are those of a vacuum hole is the tree's `every_spiral_occurs`; that the clock fills is Kronecker's theorem (`Kronecker.lean`); what joins them is `rates_free`, which needs the logarithms and the angles at once.

**Not here.** All primes at once, in one spacetime of finitely many dimensions: the sets are finite. Here each prime has planes of its own, so that the phases are kept apart. As motions of space-time they are not apart: a return is a scale and a turn, one plane each, so four dimensions, and one space of four dimensions carries every prime (`FourSpace.lean`, `carry_mul`); and four dimensions wound in ten fill all ten (`Leaf.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Filter Topology Set RH.PhaseIndependence

/-! ## 1. Rates with no relation -/

section Free

variable {d e : Type*} [Fintype d] [Fintype e]

theorem Free.scale {ω : d → ℝ} (h : Free ω) {κ : ℝ} (hκ : κ ≠ 0) : Free fun i => κ * ω i := fun k hk => h k (by
  have : κ * ∑ i, (k i : ℝ) * ω i = 0 := by rw [← hk, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  exact (mul_eq_zero.1 this).resolve_left hκ)

theorem Free.reindex {ω : d → ℝ} (h : Free ω) (σ : e ≃ d) : Free fun i => ω (σ i) := fun k hk => by
  have h1 := h (fun j => k (σ.symm j)) (by rw [← hk, ← σ.sum_comp]; simp)
  funext i
  have := congrFun h1 (σ i)
  simpa using this

theorem free_of_linearIndependent {ω : d → ℝ} (h : LinearIndependent ℚ ω) : Free ω := fun k hk => by
  have h1 := Fintype.linearIndependent_iff.1 h (fun i => (k i : ℚ)) (by
    rw [← hk]; exact Finset.sum_congr rfl fun i _ => by rw [Rat.smul_def]; push_cast; rfl)
  funext i
  exact_mod_cast h1 i

end Free

variable {ι : Type} [Fintype ι]

/-- **The two rates of each prime on the one clock**, in turns: how far home, and how far round. -/
def rates (p : ι → ℕ) (θ : ι → ℝ) : ι ⊕ ι → ℝ := Sum.elim (fun i => 1 / Real.log (p i)) fun i => θ i / (Real.pi * Real.log (p i))

/-- The logarithms at hand: `log p`, `iπ`, `iθ_p`. -/
def logs (p : ι → ℕ) (θ : ι → ℝ) : ι ⊕ Option ι → ℂ := Sum.elim (fun i => ((Real.log (p i) : ℝ) : ℂ)) fun o => ((Option.elim o Real.pi θ : ℝ) : ℂ) * Complex.I

theorem logs_independent {p : ι → ℕ} {θ : ι → ℝ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hθ : LinearIndependent ℚ fun o : Option ι => Option.elim o Real.pi θ) :
    LinearIndependent ℚ (logs p θ) := by
  have hl : LinearIndependent ℚ fun i => Real.log (p i) := log_primes_linearIndependent.comp (fun i => (⟨p i, hp i⟩ : Nat.Primes)) fun i j h => hinj (congrArg Subtype.val h)
  rw [Fintype.linearIndependent_iff] at hl hθ ⊢
  intro g hg
  rw [Fintype.sum_sum_type] at hg
  simp only [logs, Sum.elim_inl, Sum.elim_inr, Rat.smul_def] at hg
  obtain ⟨r, hr⟩ : ∃ r : ι → ℝ, ∀ i, Real.log (p i) = r i := ⟨_, fun _ => rfl⟩
  simp only [hr] at hg hl
  have hre := congrArg Complex.re hg
  have him := congrArg Complex.im hg
  simp only [Complex.add_re, Complex.add_im, Complex.re_sum, Complex.im_sum, Complex.zero_re, Complex.zero_im] at hre him
  have a := hl (fun i => g (Sum.inl i)) (by
    simp only [Rat.smul_def]
    rw [← hre]
    simp)
  have b := hθ (fun o => g (Sum.inr o)) (by
    simp only [Rat.smul_def]
    rw [← him]
    simp)
  rintro (i | o)
  exacts [a i, b o]

/-- **The rates of the primes have no relation.** -/
theorem rates_free (hL : OAILogIndependence.{0}) {p : ι → ℕ} {θ : ι → ℝ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (ha : ∀ i, Complex.exp ((θ i : ℂ) * Complex.I) ∈ algebraicClosure ℚ ℂ)
    (hθ : LinearIndependent ℚ fun o : Option ι => Option.elim o Real.pi θ) : Free (rates p θ) := by
  classical
  have hexp : ∀ j, Complex.exp (logs p θ j) ∈ algebraicClosure ℚ ℂ := by
    rintro (i | _ | i)
    · rw [mem_algebraicClosure_iff]
      have h0 : (0 : ℝ) < p i := by exact_mod_cast (hp i).pos
      show IsAlgebraic ℚ (Complex.exp ((Real.log (p i) : ℝ) : ℂ))
      rw [← Complex.ofReal_exp, Real.exp_log h0]
      simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (p i : ℚ)
    · rw [mem_algebraicClosure_iff]
      show IsAlgebraic ℚ (Complex.exp ((Real.pi : ℂ) * Complex.I))
      rw [Complex.exp_pi_mul_I]
      simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1 : ℚ)
    · exact ha i
  have hA := hL _ (logs p θ) hexp (logs_independent hp hinj hθ)
  intro k hk
  have hlog : ∀ i, Real.log (p i) ≠ 0 := fun i => (Real.log_pos (by exact_mod_cast (hp i).one_lt)).ne'
  -- the relation without denominators
  have hreal : ∑ i, ((k (Sum.inl i) : ℝ) * Real.pi + k (Sum.inr i) * θ i) * ∏ q ∈ Finset.univ.erase i, Real.log (p q) = 0 := by
    have e : ∑ i, ((k (Sum.inl i) : ℝ) * Real.pi + k (Sum.inr i) * θ i) * ∏ q ∈ Finset.univ.erase i, Real.log (p q) = (Real.pi * ∏ q, Real.log (p q)) * ∑ j, (k j : ℝ) * rates p θ j := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun q => Real.log (p q)) (Finset.mem_univ i)]
      have h1 := hlog i
      have h2 := Real.pi_ne_zero
      simp only [rates, Sum.elim_inl, Sum.elim_inr]
      field_simp
    rw [e, hk, mul_zero]
  let P : MvPolynomial (ι ⊕ Option ι) (algebraicClosure ℚ ℂ) :=
    ∑ i, ((k (Sum.inl i) : MvPolynomial (ι ⊕ Option ι) (algebraicClosure ℚ ℂ)) * MvPolynomial.X (Sum.inr none) + (k (Sum.inr i) : MvPolynomial (ι ⊕ Option ι) (algebraicClosure ℚ ℂ)) * MvPolynomial.X (Sum.inr (some i))) *
      ∏ q ∈ Finset.univ.erase i, MvPolynomial.X (Sum.inl q)
  have hev : ∀ v : ι ⊕ Option ι → ℂ, MvPolynomial.aeval v P = ∑ i, ((k (Sum.inl i) : ℂ) * v (Sum.inr none) + k (Sum.inr i) * v (Sum.inr (some i))) * ∏ q ∈ Finset.univ.erase i, v (Sum.inl q) := fun v => by
    simp only [P, map_sum, map_mul, map_add, map_prod, map_intCast, MvPolynomial.aeval_X]
  have hP : P = 0 := by
    refine (injective_iff_map_eq_zero _).1 hA P ?_
    rw [hev]
    have h1 := congrArg (fun r : ℝ => (r : ℂ) * Complex.I) hreal
    simp only [Complex.ofReal_zero, zero_mul] at h1
    rw [← h1, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [logs, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some]
    push_cast; ring
  -- read off the coefficients
  have key : ∀ (i₀ : ι) (y w : ℂ), (k (Sum.inl i₀) : ℂ) * y + k (Sum.inr i₀) * w = 0 := fun i₀ y w => by
    have h1 := hev (Sum.elim (fun q => if q = i₀ then 0 else 1) fun o => Option.elim o y fun _ => w)
    rw [hP, map_zero] at h1
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some] at h1
    rw [Finset.sum_eq_single i₀] at h1
    · rw [Finset.prod_congr rfl (fun q hq => if_neg (Finset.ne_of_mem_erase hq)), Finset.prod_const_one, mul_one] at h1
      exact h1.symm
    · intro i _ hi
      have hz : ∏ q ∈ Finset.univ.erase i, (if q = i₀ then (0 : ℂ) else 1) = 0 := Finset.prod_eq_zero (i := i₀) (Finset.mem_erase.2 ⟨hi.symm, Finset.mem_univ i₀⟩) (if_pos rfl)
      rw [hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  funext j
  rcases j with i | i
  · have := key i 1 0; simpa using this
  · have := key i 0 1; simpa using this

/-! ## 2. All the returns at once -/

section Together

variable {F : Type*} [TopologicalSpace F] [AddAction Turns F] [ContinuousVAdd Turns F] [T2Space F]

/-- Many returns on one clock. -/
def together (Φ : ι → ℝ → F) (s : ℝ) : ι → F := fun i => Φ i s

omit [Fintype ι] [TopologicalSpace F] [ContinuousVAdd Turns F] [T2Space F] in
theorem pose_together (Φ : ι → ℝ → F) (s u : ℝ) (i : ι) : pose (together Φ) (0, s) u i = pose (Φ i) (0, s) u := by
  simp only [pose, zero_vadd, together]

/-- **The limits of many returns together are all the combinations of the limits of each**, if their rates have no relation. -/
theorem limits_together {Φ : ι → ℝ → F} {x P : ι → ℝ} (h : ∀ i, Turned (x i : Turns) (P i) (Φ i)) (hP : ∀ i, 0 < P i)
    (hf : Free (Sum.elim (fun i => 1 / P i) fun i => x i / (2 * Real.pi * P i) : ι ⊕ ι → ℝ)) : Limits (together Φ) = {L | ∀ i, (fun u => L u i) ∈ Limits (Φ i)} := by
  ext L
  constructor
  · rintro ⟨s, hs, hL⟩ i
    refine ⟨s, hs, tendsto_pi_nhds.2 fun u => ?_⟩
    have h1 := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hL u) i
    exact h1.congr fun n => pose_together Φ (s n) u i
  · intro hL
    have hz : ∀ i, ∃ z : Turns × ℝ, pose (Φ i) z = fun u => L u i := fun i => by
      have := hL i
      rw [limits_eq (h i) (hP i)] at this
      obtain ⟨z, -, hz⟩ := this
      exact ⟨z, hz⟩
    choose z hz using hz
    have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
    obtain ⟨s, hs, hlim⟩ := late_sequence hf (Sum.elim (fun i => (((z i).2 / P i : ℝ) : UnitAddCircle)) fun i =>
      (AddCircle.homeomorphAddCircle 1 (2 * Real.pi) one_ne_zero hpi).symm ((z i).1 + (((z i).2 / P i * x i : ℝ) : Turns)))
    refine ⟨s, hs, tendsto_pi_nhds.2 fun u => tendsto_pi_nhds.2 fun i => ?_⟩
    have a1 := tendsto_pi_nhds.1 hlim (Sum.inl i)
    have a2 := tendsto_pi_nhds.1 hlim (Sum.inr i)
    simp only [line, Sum.elim_inl, Sum.elim_inr] at a1 a2
    have b1 := ((AddCircle.homeomorphAddCircle 1 (P i) one_ne_zero (hP i).ne').continuous.tendsto _).comp a1
    have b2 := ((AddCircle.homeomorphAddCircle 1 (2 * Real.pi) one_ne_zero hpi).continuous.tendsto _).comp a2
    rw [AddCircle.homeomorphAddCircle_apply_mk, show (z i).2 / P i * ((1 : ℝ)⁻¹ * P i) = (z i).2 by have := (hP i).ne'; field_simp] at b1
    rw [Homeomorph.apply_symm_apply] at b2
    have c1 : Tendsto (fun n => ((s n : ℝ) : AddCircle (P i))) atTop (𝓝 (((z i).2 : ℝ) : AddCircle (P i))) := b1.congr fun n => by
      simp only [Function.comp_apply]
      rw [AddCircle.homeomorphAddCircle_apply_mk]; congr 1; have := (hP i).ne'; field_simp
    have c2 : Tendsto (fun n => ((s n / P i * x i : ℝ) : Turns)) atTop (𝓝 ((z i).1 + (((z i).2 / P i * x i : ℝ) : Turns))) := b2.congr fun n => by
      simp only [Function.comp_apply]
      rw [AddCircle.homeomorphAddCircle_apply_mk]; congr 1; have := (hP i).ne'; have := Real.pi_ne_zero; field_simp
    have c3 := ((onTorus_cont (h i) (hP i)).tendsto _).comp (c2.prodMk_nhds c1)
    rw [onTorus_coe, add_sub_cancel_right, Prod.mk.eta, hz i] at c3
    refine (tendsto_pi_nhds.1 c3 u).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [onTorus_coe, sub_self, pose_together]

end Together

/-! ## 3. The spacetime -/

section Spacetime

open RH.GravityLaw RH.GravityLaw.MyersPerryVacuum RH.HoleQuasicrystal

/-- **A horizon whose rates have no relation fills the torus of its angles**, at late times. -/
theorem spiral_fills {n : ℕ} {Ω : Fin n → ℝ} (h : Free Ω) (v : Fin n → Circ) : ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ Tendsto (fun k => spiral Ω (s k)) atTop (𝓝 v) := by
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  obtain ⟨s, hs, hl⟩ := late_sequence (h.scale (inv_ne_zero hpi)) fun i => (AddCircle.homeomorphAddCircle 1 (2 * Real.pi) one_ne_zero hpi).symm (v i)
  refine ⟨s, hs, tendsto_pi_nhds.2 fun i => ?_⟩
  have a := ((AddCircle.homeomorphAddCircle 1 (2 * Real.pi) one_ne_zero hpi).continuous.tendsto _).comp (tendsto_pi_nhds.1 hl i)
  rw [Homeomorph.apply_symm_apply] at a
  refine a.congr fun k => ?_
  simp only [Function.comp_apply, line, spiral]
  rw [AddCircle.homeomorphAddCircle_apply_mk]; congr 1; field_simp

/-- **One spacetime carries the return of every prime of a finite set.** An exact solution of Einstein's vacuum equations in `4n + 2` dimensions, with its outer horizon at `r = 1`. On the horizon's clock, in the unit `1/κ`: after `log pᵢ` the first angle of the prime `pᵢ`
is home and the second has turned by `2θᵢ`; and all the angles together come near every point of their torus, again and again. -/
theorem prime_spacetime (hL : OAILogIndependence.{0}) {n : ℕ} (hn : 0 < n) {p : Fin n → ℕ} {θ : Fin n → ℝ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (ha : ∀ i, Complex.exp ((θ i : ℂ) * Complex.I) ∈ algebraicClosure ℚ ℂ) (hθ : LinearIndependent ℚ fun o : Option (Fin n) => Option.elim o Real.pi θ) :
    ∃ (μ κ : ℝ) (a : Fin (n + n) → ℝ), 0 < μ ∧ 0 < κ ∧ (∀ c, IsVacuum (mpMetric μ a c) (mpDomain μ a c)) ∧ horizonFn μ a 1 = 0 ∧ (∀ r, 1 < r → 0 < horizonFn μ a r) ∧
      (∀ i t, spiral (mpOm a 1) (t + Real.log (p i) / κ) (Fin.castAdd n i) = spiral (mpOm a 1) t (Fin.castAdd n i)) ∧
      (∀ i t, spiral (mpOm a 1) (t + Real.log (p i) / κ) (Fin.natAdd n i) = spiral (mpOm a 1) t (Fin.natAdd n i) + ((2 * θ i : ℝ) : Circ)) ∧
      ∀ v, ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ Tendsto (fun k => spiral (mpOm a 1) (s k)) atTop (𝓝 v) := by
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have hlog : ∀ i, Real.log (p i) ≠ 0 := fun i => (Real.log_pos (by exact_mod_cast (hp i).one_lt)).ne'
  obtain ⟨μ, κ, a, hμ, hκ, h1, h2, h3⟩ := every_spiral_occurs (by omega : 0 < n + n) fun j => 2 * Real.pi * rates p θ (finSumFinEquiv.symm j)
  have hf : Free (mpOm a 1) := by
    rw [h3]
    exact (((rates_free hL hp hinj ha hθ).reindex finSumFinEquiv.symm).scale hpi).scale hκ.ne'
  refine ⟨μ, κ, a, hμ, hκ, fun c => mpMetric_isVacuum μ a c, h1, h2, fun i t => ?_, fun i t => ?_, spiral_fills hf⟩
  · simp only [spiral, h3, finSumFinEquiv_symm_apply_castAdd, rates, Sum.elim_inl]
    rw [show κ * (2 * Real.pi * (1 / Real.log (p i))) * (t + Real.log (p i) / κ) = κ * (2 * Real.pi * (1 / Real.log (p i))) * t + 2 * Real.pi by have := hlog i; field_simp]
    exact AddCircle.coe_add_period _ _
  · simp only [spiral, h3, finSumFinEquiv_symm_apply_natAdd, rates, Sum.elim_inr]
    rw [← AddCircle.coe_add]; congr 1
    have := hlog i
    have := Real.pi_ne_zero
    field_simp

/-- **Ramanujan's `Δ` at the eight primes below 20, in one vacuum spacetime of 34 dimensions.** -/
theorem delta_spacetime (hL : OAILogIndependence.{0}) :
    ∃ (μ κ : ℝ) (a : Fin (8 + 8) → ℝ), 0 < μ ∧ 0 < κ ∧ (∀ c, IsVacuum (mpMetric μ a c) (mpDomain μ a c)) ∧ horizonFn μ a 1 = 0 ∧ (∀ r, 1 < r → 0 < horizonFn μ a r) ∧
      (∀ i t, spiral (mpOm a 1) (t + Real.log (primesLtTwenty i) / κ) (Fin.castAdd 8 i) = spiral (mpOm a 1) t (Fin.castAdd 8 i)) ∧
      (∀ i t, spiral (mpOm a 1) (t + Real.log (primesLtTwenty i) / κ) (Fin.natAdd 8 i) = spiral (mpOm a 1) t (Fin.natAdd 8 i) + ((2 * deltaAngle (primesLtTwenty i) : ℝ) : Circ)) ∧
      ∀ v, ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ Tendsto (fun k => spiral (mpOm a 1) (s k)) atTop (𝓝 v) :=
  prime_spacetime hL (by norm_num) primesLtTwenty_prime primesLtTwenty_injective (fun j => (heckeAngle_spec (pow_pos (primesLtTwenty_prime j).pos 11) (by
    rw [tau_primesLtTwenty]
    fin_cases j <;> norm_num [primesLtTwenty])).2) deltaAngles_lt_twenty_linearIndependent

/-- **The same for every finite set of primes**, with Deligne's bound and Lehmer's conjecture. -/
theorem delta_spacetime_all (hL : OAILogIndependence.{0}) (hD : ∀ p : ℕ, p.Prime → |(RH.Rank16Holonomy.tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2)) (hLe : LehmerTau) {n : ℕ} (hn : 0 < n) {p : Fin n → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ∃ (μ κ : ℝ) (a : Fin (n + n) → ℝ), 0 < μ ∧ 0 < κ ∧ (∀ c, IsVacuum (mpMetric μ a c) (mpDomain μ a c)) ∧ horizonFn μ a 1 = 0 ∧ (∀ r, 1 < r → 0 < horizonFn μ a r) ∧
      (∀ i t, spiral (mpOm a 1) (t + Real.log (p i) / κ) (Fin.castAdd n i) = spiral (mpOm a 1) t (Fin.castAdd n i)) ∧
      (∀ i t, spiral (mpOm a 1) (t + Real.log (p i) / κ) (Fin.natAdd n i) = spiral (mpOm a 1) t (Fin.natAdd n i) + ((2 * deltaAngle (p i) : ℝ) : Circ)) ∧
      ∀ v, ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ Tendsto (fun k => spiral (mpOm a 1) (s k)) atTop (𝓝 v) :=
  prime_spacetime hL hn hp hinj (fun i => (delta_touch_of_deligne hD (hp i)).2) (delta_phases_of_deligne_lehmer hD hLe p hp hinj)

/-- **The clock of the height**: a vacuum hole in `2n + 2` dimensions whose horizon turns at `κ log pᵢ`, the rates of the phases of Euler's product, and fills their torus. For every finite set of primes, with no hypothesis. -/
theorem height_spacetime {n : ℕ} (hn : 0 < n) {p : Fin n → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ∃ (μ κ : ℝ) (a : Fin n → ℝ), 0 < μ ∧ 0 < κ ∧ (∀ c, IsVacuum (mpMetric μ a c) (mpDomain μ a c)) ∧ horizonFn μ a 1 = 0 ∧ (∀ r, 1 < r → 0 < horizonFn μ a r) ∧
      (mpOm a 1 = fun i => κ * Real.log (p i)) ∧ ∀ v, ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ Tendsto (fun k => spiral (mpOm a 1) (s k)) atTop (𝓝 v) := by
  obtain ⟨μ, κ, a, hμ, hκ, h1, h2, h3⟩ := every_spiral_occurs hn fun i => Real.log (p i)
  have hl : LinearIndependent ℚ fun i => Real.log (p i) := log_primes_linearIndependent.comp (fun i => (⟨p i, hp i⟩ : Nat.Primes)) fun i j h => hinj (congrArg Subtype.val h)
  refine ⟨μ, κ, a, hμ, hκ, fun c => mpMetric_isVacuum μ a c, h1, h2, h3, ?_⟩
  rw [h3]
  exact spiral_fills ((free_of_linearIndependent hl).scale hκ.ne')

end Spacetime

end RH.LightVortex

end

#print axioms RH.LightVortex.rates_free
#print axioms RH.LightVortex.limits_together
#print axioms RH.LightVortex.prime_spacetime
#print axioms RH.LightVortex.delta_spacetime
#print axioms RH.LightVortex.delta_spacetime_all
#print axioms RH.LightVortex.height_spacetime
