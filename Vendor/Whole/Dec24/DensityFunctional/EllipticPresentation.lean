import Vendor.Whole.Dec24.DensityFunctional.RankJoins
import OAI.NumberTheory.RankCircuits.Analytic.HW.Model
import OAI.NumberTheory.RankCircuits.EC.Existence

/-!
# The Presentation of an elliptic curve by densities

Tom, 2026-12-24: "now do the Presentation for an elliptic curve". `RankJoins.lean` left `Presentation L c G` for an elliptic curve as a
hypothesis: Hasse's bound at the good primes, and the Euler product with the bad primes in `G`. Both are in OpenAI's Lean as ported here,
and this file wires them.

What is used, by name, from OpenAI's port (`Ports/OpenaiErh`, compiled):
* `OAI.NumberTheory.RankCircuits.EC.existence`: every short integral curve with nonzero discriminant has an environment with Frobenius
  angles, `2√p cos θ_p = p + 1 − #E(𝔽_p)` off a finite set of primes. This is Hasse's bound, in angle form.
* `OAI.NumberTheory.RankCircuits.HW.exists_env`: for every elliptic curve `E` over `ℚ`, at all but finitely many primes Mathlib's local
  polynomial is `1 − 2√p cos θ_p · X + p X²` (`HW.Nice E p θ_p`).
* `HW.localFactor`, `HW.den`, `HW.localFactor_reg`: the local factor of Mathlib's `WeierstrassCurve.localPolynomial` at `p^{−s}`, analytic and
  nonzero for `Re s ≥ 1`. `HW.IsLFunction E L`: `L` is entire and is the product of the local factors for `Re s > 3/2`.

What is proved here.
* `localFactor_nice`: at a good prime with angle `θ` the local factor at the real point `σ + ½` is `(1 − 2 cos θ · p^{−σ} + p^{−2σ})⁻¹`,
  the tempered factor of `Rank.lean`.
* `hasProd_tempered`: for `|c_p| ≤ 2`, `σ > 1`, the tempered Euler product converges to `exp (logL c σ)`.
* `curveCoeff S θ`: `2 cos θ_p` at the primes of `S`, `0` elsewhere. `curveG E T`: over the finite set `T` of the other primes, the
  product of the true local factor times `1 + p^{1−2s}`, which undoes the factor a prime of coefficient `0` has in the tempered product.
  `curveG_reg`: it is analytic and nonzero at every real point `≥ 1`; `meromorphic_curveG`.
* **`presentation_of_nice`**: if `Nice E p (θ p)` off a finite set and `IsLFunction E L`, then `Presentation L (curveCoeff S θ) (curveG E _)`.
* **`exists_presentation`**: every elliptic curve over `ℚ` has one, for every `L` with `IsLFunction E L`; and at all but finitely many
  primes `√p · c_p` is an integer `a` with local polynomial `1 − a X + p X²`.
* **`curve_rank_residue`**: for such `L`, every continuation `E'` of the excess of the curve's densities has
  `(s − 1) E'(s) → −(order of L at 1)`.
* **`mordellWeil_rank_density`**: for `y² = x³ + Ax + B`, under `RH.BsdRank.WeakBSD`, if `L` with `IsLFunction` agrees with Mathlib's
  `L`-series right of `3/2`, every continuation of the excess has `(s − 1) E'(s) → −rank A B`.

What is not here. That Mathlib's `WeierstrassCurve.LSeries` is the product of its local factors right of `3/2`, which
`mordellWeil_rank_density` takes as the hypothesis `hLS`: it is proved in `EulerLSeries.lean` (`hasProd_localFactor_lSeries`), where the
theorem is restated without `hLS` (`mordellWeil_rank_density_of_isLFunction`). An `L` with `IsLFunction E L` is the continuation of the
Euler product; it exists, `isLFunction_curveL` (`EntireL.lean`, from OpenAI's modularity), and `WeakBSD` is proved
(`RH.DensityFunctional.weakBSD_rat`, `WeakBSDProof.lean`), so `mordellWeil_rank_density_unconditional` there is the statement with no
hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityFunctional

open Filter Topology
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW

/-! ## 1. A good prime's factor is a tempered factor -/

theorem natCast_cpow_neg (p : Nat.Primes) (σ : ℝ) :
    ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) = (((((p : ℕ) : ℝ) ^ (-σ)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast
  rfl

theorem basePow_shift (p : Nat.Primes) (σ : ℝ) :
    basePow p ((σ + 1 / 2 : ℝ) : ℂ) = ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) / ((√((p : ℕ) : ℝ) : ℝ) : ℂ) := by
  have hp0 : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
  have h1 : basePow p ((σ + 1 / 2 : ℝ) : ℂ) = (((((p : ℕ) : ℝ) ^ (-(σ + 1 / 2))) : ℝ) : ℂ) := by
    rw [basePow, ← Complex.ofReal_neg, ← natCast_cpow_neg]
    push_cast
    rfl
  rw [h1, natCast_cpow_neg, ← Complex.ofReal_div]
  congr 1
  rw [show -(σ + 1 / 2) = -σ + -(1 / 2) by ring, Real.rpow_add hp0, Real.rpow_neg hp0.le (1 / 2), ← Real.sqrt_eq_rpow,
    div_eq_mul_inv]

/-- **A good prime's factor at `σ + ½` is the tempered factor of its angle.** -/
theorem localFactor_nice {E : WeierstrassCurve ℚ} {p : Nat.Primes} {θ : ℝ} (hn : Nice E p θ) (σ : ℝ) :
    localFactor E ((σ + 1 / 2 : ℝ) : ℂ) p =
      (1 - ((2 * Real.cos θ : ℝ) : ℂ) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) + (((p : ℕ) : ℂ) ^ (-(σ : ℂ))) ^ 2)⁻¹ := by
  have hp0 : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
  have hs : (0 : ℝ) < √((p : ℕ) : ℝ) := Real.sqrt_pos.2 hp0
  have hs0 : ((√((p : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hsq : ((√((p : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 = ((p : ℕ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hp0.le]
    push_cast
    rfl
  have hpc : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.pos.ne'
  have e1 : ((2 * √((p : ℕ) : ℝ) * Real.cos θ : ℝ) : ℂ) *
      (((p : ℕ) : ℂ) ^ (-(σ : ℂ)) / ((√((p : ℕ) : ℝ) : ℝ) : ℂ)) =
      ((2 * Real.cos θ : ℝ) : ℂ) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) := by
    push_cast
    field_simp
  have e2 : ((p : ℕ) : ℂ) * (((p : ℕ) : ℂ) ^ (-(σ : ℂ)) / ((√((p : ℕ) : ℝ) : ℝ) : ℂ)) ^ 2 =
      (((p : ℕ) : ℂ) ^ (-(σ : ℂ))) ^ 2 := by
    rw [div_pow, hsq]
    field_simp
  show (den E p ((σ + 1 / 2 : ℝ) : ℂ))⁻¹ = _
  rw [hn, basePow_shift]
  congr 1
  exact congrArg₂ (fun a b : ℂ => 1 - a + b) e1 e2

/-! ## 2. The tempered product converges -/

/-- **The tempered Euler product is the exponential of the sum of the lags.** -/
theorem hasProd_tempered {c : Nat.Primes → ℝ} (hc : ∀ p, |c p| ≤ 2) {σ : ℝ} (hσ : 1 < σ) :
    HasProd (fun p : Nat.Primes => (1 - (c p : ℂ) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) + (((p : ℕ) : ℂ) ^ (-(σ : ℂ))) ^ 2)⁻¹)
      (Complex.exp ((logL c σ : ℝ) : ℂ)) := by
  have hs : HasSum (fun p : Nat.Primes => RH.PrimeLayer.matterLag (c p) (((p : ℕ) : ℝ) ^ (-σ))) (logL c σ) :=
    (summable_matterLag hc hσ).hasSum
  have hs' : HasSum (fun p : Nat.Primes => ((RH.PrimeLayer.matterLag (c p) (((p : ℕ) : ℝ) ^ (-σ)) : ℝ) : ℂ))
      ((logL c σ : ℝ) : ℂ) := by
    have h := Complex.ofRealCLM.hasSum hs
    simpa using h
  refine hs'.cexp.congr_fun fun p => ?_
  have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
  have hx0 : 0 ≤ ((p : ℕ) : ℝ) ^ (-σ) := Real.rpow_nonneg (by linarith) _
  have hx1 : ((p : ℕ) : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hd := RH.PrimeLayer.den_pos (hc p) hx0 hx1
  show _ = Complex.exp ((RH.PrimeLayer.matterLag (c p) (((p : ℕ) : ℝ) ^ (-σ)) : ℝ) : ℂ)
  rw [natCast_cpow_neg, ← Complex.ofReal_exp]
  unfold RH.PrimeLayer.matterLag
  rw [Real.exp_neg, Real.exp_log hd]
  simp only [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_one]

/-! ## 3. The coefficients and the factor of the other primes -/

/-- The coefficients of a curve: `2 cos θ_p` at the primes of `S`, `0` elsewhere. -/
def curveCoeff (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) : Nat.Primes → ℝ := S.indicator fun p => 2 * Real.cos (θ p)

theorem curveCoeff_mem {S : Set Nat.Primes} (θ : Nat.Primes → ℝ) {p : Nat.Primes} (hp : p ∈ S) :
    curveCoeff S θ p = 2 * Real.cos (θ p) := by
  simp [curveCoeff, hp]

theorem curveCoeff_notMem {S : Set Nat.Primes} (θ : Nat.Primes → ℝ) {p : Nat.Primes} (hp : p ∉ S) :
    curveCoeff S θ p = 0 := by
  simp [curveCoeff, hp]

theorem abs_curveCoeff_le (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (p : Nat.Primes) : |curveCoeff S θ p| ≤ 2 := by
  by_cases hp : p ∈ S
  · rw [curveCoeff_mem θ hp]
    exact RH.PrimeLayer.abs_two_cos (θ p)
  · rw [curveCoeff_notMem θ hp, abs_zero]
    norm_num

/-- **The factor of the other primes**: over the finite set `T`, the true local factor times `1 + p^{1−2s}`. -/
def curveG (E : WeierstrassCurve ℚ) (T : Finset Nat.Primes) (s : ℂ) : ℂ :=
  ∏ p ∈ T, localFactor E s p * (1 + (((p : ℕ) : ℂ) ^ (-(s - 1 / 2))) ^ 2)

theorem differentiable_den (E : WeierstrassCurve ℚ) (p : Nat.Primes) : Differentiable ℂ (den E p) := by
  rw [show den E p = fun z => _ from funext (den.eq_def E p)]
  simp_rw [Polynomial.eval₂_eq_eval_map, basePow_eq]
  fun_prop

theorem differentiable_corr (p : Nat.Primes) :
    Differentiable ℂ fun s : ℂ => 1 + (((p : ℕ) : ℂ) ^ (-(s - 1 / 2))) ^ 2 := by
  have hpc : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.pos.ne'
  intro s
  have h1 : DifferentiableAt ℂ (fun s : ℂ => ((p : ℕ) : ℂ) ^ (-(s - 1 / 2))) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hpc)
  exact (differentiableAt_const _).add (h1.pow 2)

/-- At a real point the correction `1 + p^{1−2t}` is not zero. -/
theorem corr_ne (p : Nat.Primes) (t : ℝ) : 1 + (((p : ℕ) : ℂ) ^ (-(((t : ℝ) : ℂ) - 1 / 2))) ^ 2 ≠ 0 := by
  have e : -(((t : ℝ) : ℂ) - 1 / 2) = -(((t - 1 / 2 : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, natCast_cpow_neg]
  have h : (0 : ℝ) < 1 + ((((p : ℕ) : ℝ) ^ (-(t - 1 / 2)))) ^ 2 := by positivity
  have h2 : ((1 + ((((p : ℕ) : ℝ) ^ (-(t - 1 / 2)))) ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  simpa using h2

/-- **The factor of the other primes is analytic and nonzero at every real point `≥ 1`.** -/
theorem curveG_reg (E : WeierstrassCurve ℚ) (T : Finset Nat.Primes) {t : ℝ} (ht : 1 ≤ t) :
    AnalyticAt ℂ (curveG E T) ((t : ℝ) : ℂ) ∧ curveG E T ((t : ℝ) : ℂ) ≠ 0 := by
  have hre : 1 ≤ (((t : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; exact ht
  refine ⟨?_, ?_⟩
  · have h := Finset.analyticAt_fun_prod (𝕜 := ℂ) (f := fun (p : Nat.Primes) (s : ℂ) =>
        localFactor E s p * (1 + (((p : ℕ) : ℂ) ^ (-(s - 1 / 2))) ^ 2)) (c := ((t : ℝ) : ℂ)) T
      (fun p _ => (localFactor_reg E p hre).1.mul ((differentiable_corr p).analyticAt _))
    exact h
  · unfold curveG
    exact Finset.prod_ne_zero_iff.2 fun p _ => mul_ne_zero (localFactor_reg E p hre).2 (corr_ne p t)

theorem meromorphicAt_finset_prod {ι : Type*} (T : Finset ι) (f : ι → ℂ → ℂ) (x : ℂ)
    (h : ∀ i ∈ T, MeromorphicAt (f i) x) : MeromorphicAt (fun s => ∏ i ∈ T, f i s) x := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact MeromorphicAt.const (1 : ℂ) x
  | insert a T ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a T)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem meromorphic_curveG (E : WeierstrassCurve ℚ) (T : Finset Nat.Primes) : Meromorphic (curveG E T) := by
  intro x
  refine meromorphicAt_finset_prod T (fun (p : Nat.Primes) (s : ℂ) =>
    localFactor E s p * (1 + (((p : ℕ) : ℂ) ^ (-(s - 1 / 2))) ^ 2)) x fun p _ => ?_
  have h1 : MeromorphicAt (fun s : ℂ => (den E p s)⁻¹) x := ((differentiable_den E p).analyticAt x).meromorphicAt.inv
  have h2 : MeromorphicAt (fun s : ℂ => 1 + (((p : ℕ) : ℂ) ^ (-(s - 1 / 2))) ^ 2) x :=
    ((differentiable_corr p).analyticAt x).meromorphicAt
  exact h1.mul h2

/-! ## 4. The Presentation -/

/-- **An elliptic curve with angles off a finite set is presented by densities.** If Mathlib's local polynomial of `E` at `p` is
`1 − 2√p cos θ_p · X + p X²` for every `p` in a set `S` with finite complement, and `L` is entire and is the product of the local
factors right of `3/2`, then `L` is presented by the coefficients `2 cos θ_p`, with the other primes in `curveG`. -/
theorem presentation_of_nice {E : WeierstrassCurve ℚ} {S : Set Nat.Primes} (hS : Sᶜ.Finite) {θ : Nat.Primes → ℝ}
    (hn : ∀ p ∈ S, Nice E p (θ p)) {L : ℂ → ℂ} (hL : IsLFunction E L) :
    Presentation L (curveCoeff S θ) (curveG E hS.toFinset) := by
  have hre : ∀ σ : ℝ, 1 < σ → (1 : ℝ) ≤ σ + 1 / 2 := fun σ hσ => by linarith
  refine ⟨abs_curveCoeff_le S θ, meromorphic_curveG E _, fun σ _ => hL.1 _,
    fun σ hσ => (curveG_reg E _ (hre σ hσ)).1.differentiableAt, fun σ hσ => (curveG_reg E _ (hre σ hσ)).2, ?_, ?_, ?_⟩
  · intro σ hσ
    have hre' : 3 / 2 < (((σ + 1 / 2 : ℝ) : ℂ)).re := by
      rw [Complex.ofReal_re]
      linarith
    have ht := hasProd_tempered (abs_curveCoeff_le S θ) hσ
    have hb : HasProd (fun p : Nat.Primes => if p ∈ hS.toFinset then
        localFactor E ((σ + 1 / 2 : ℝ) : ℂ) p * (1 + (((p : ℕ) : ℂ) ^ (-(((σ + 1 / 2 : ℝ) : ℂ) - 1 / 2))) ^ 2) else 1)
        (curveG E hS.toFinset ((σ + 1 / 2 : ℝ) : ℂ)) := by
      have h1 : HasProd (fun p : Nat.Primes => if p ∈ hS.toFinset then
          localFactor E ((σ + 1 / 2 : ℝ) : ℂ) p * (1 + (((p : ℕ) : ℂ) ^ (-(((σ + 1 / 2 : ℝ) : ℂ) - 1 / 2))) ^ 2) else 1)
          (∏ p ∈ hS.toFinset, if p ∈ hS.toFinset then
            localFactor E ((σ + 1 / 2 : ℝ) : ℂ) p * (1 + (((p : ℕ) : ℂ) ^ (-(((σ + 1 / 2 : ℝ) : ℂ) - 1 / 2))) ^ 2) else 1) :=
        hasProd_prod_of_ne_finset_one (fun p hp => if_neg hp)
      rwa [Finset.prod_congr rfl (fun p hp => if_pos hp)] at h1
    have hall : HasProd (localFactor E ((σ + 1 / 2 : ℝ) : ℂ))
        (curveG E hS.toFinset ((σ + 1 / 2 : ℝ) : ℂ) * Complex.exp ((logL (curveCoeff S θ) σ : ℝ) : ℂ)) := by
      refine (hb.mul ht).congr_fun fun p => ?_
      by_cases hp : p ∈ S
      · have hpT : p ∉ hS.toFinset := by
          rw [Set.Finite.mem_toFinset]
          exact fun h => h hp
        rw [if_neg hpT, one_mul, localFactor_nice (hn p hp) σ, curveCoeff_mem θ hp]
      · have hpT : p ∈ hS.toFinset := (Set.Finite.mem_toFinset _).2 hp
        have e : (((σ + 1 / 2 : ℝ) : ℂ) - 1 / 2) = (σ : ℂ) := by
          push_cast
          ring
        have hne := corr_ne p (σ + 1 / 2)
        rw [e] at hne
        rw [if_pos hpT, curveCoeff_notMem θ hp, e, Complex.ofReal_zero, zero_mul, sub_zero, mul_assoc,
          mul_inv_cancel₀ hne, mul_one]
    exact (hL.2 _ hre').unique hall
  · have h := (curveG_reg E hS.toFinset (le_refl (1 : ℝ))).1
    rwa [Complex.ofReal_one] at h
  · have h := (curveG_reg E hS.toFinset (le_refl (1 : ℝ))).2
    rwa [Complex.ofReal_one] at h

/-- **Every elliptic curve over `ℚ` is presented by densities.** For every `L` that is entire and is the product of Mathlib's local
factors of `E` right of `3/2`, there are coefficients `c` and a factor `G` with `Presentation L c G`; and at all but finitely many
primes `√p · c_p` is an integer `a`, the trace of Frobenius, with local polynomial `1 − a X + p X²`. -/
theorem exists_presentation (E : WeierstrassCurve ℚ) [E.IsElliptic] {L : ℂ → ℂ} (hL : IsLFunction E L) :
    ∃ (c : Nat.Primes → ℝ) (G : ℂ → ℂ), Presentation L c G ∧
      ∀ᶠ p : Nat.Primes in cofinite, ∃ a : ℤ, √((p : ℕ) : ℝ) * c p = a ∧
        ∀ s : ℂ, den E p s = 1 - (a : ℂ) * basePow p s + ((p : ℕ) : ℂ) * basePow p s ^ 2 := by
  obtain ⟨e, -, he⟩ := exists_env EC.existence E 0 (by simp)
  have hS : ({p : Nat.Primes | Nice E p (e.angle p)}ᶜ).Finite :=
    eventually_cofinite.1 (he.mono fun p hp => hp.1)
  refine ⟨curveCoeff {p : Nat.Primes | Nice E p (e.angle p)} e.angle, curveG E hS.toFinset,
    presentation_of_nice hS (fun p hp => hp) hL, ?_⟩
  filter_upwards [he] with p hp
  obtain ⟨hnice, a, ha⟩ := hp
  refine ⟨a, ?_, fun s => ?_⟩
  · rw [curveCoeff_mem e.angle (show p ∈ {p : Nat.Primes | Nice E p (e.angle p)} from hnice), ← ha]
    ring
  · rw [hnice s, ha]
    push_cast
    rfl

/-! ## 5. The rank on the densities -/

/-- For an entire `L` presented by densities, every continuation of the excess has residue minus the order of `L` at `1`. -/
theorem Presentation.residue_entire {L G : ℂ → ℂ} {c : Nat.Primes → ℝ} (hP : Presentation L c G) (hLd : Differentiable ℂ L) :
    Continues c 1 (1 / 2) (fun u => logDeriv G u - logDeriv L u) ∧
      ∀ E' : ℂ → ℂ, Continues c 1 (1 / 2) E' →
        Tendsto (fun s => (s - 1) * E' s) (𝓝[≠] 1) (𝓝 (-(analyticOrderNatAt L 1 : ℂ))) := by
  have hne : L (((2 : ℝ) + 1 / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [hP.eq 2 (by norm_num)]
    exact mul_ne_zero (hP.ne 2 (by norm_num)) (Complex.exp_ne_zero _)
  have hfin : analyticOrderAt L 1 ≠ ⊤ := RH.TailsLandau.analyticOrderAt_ne_top_of_entire hLd hne 1
  have han : AnalyticAt ℂ L 1 := hLd.analyticAt 1
  have hcast : analyticOrderAt L 1 = ((analyticOrderNatAt L 1 : ℕ) : ℕ∞) := (Nat.cast_analyticOrderNatAt hfin).symm
  have hord : meromorphicOrderAt L 1 = ((analyticOrderNatAt L 1 : ℕ) : ℤ) := by
    rw [han.meromorphicOrderAt_eq, hcast]
    rfl
  obtain ⟨hE, hlim⟩ := hP.residue (fun x => (hLd.analyticAt x).meromorphicAt) hord
  refine ⟨hE, fun E' hE' => ?_⟩
  have h5 := hlim E' hE'
  rwa [Int.cast_natCast] at h5

/-- **The analytic rank of an elliptic curve is minus the residue of the excess of its densities.** For every elliptic curve `E` over
`ℚ` and every `L` that is entire and is the product of the local factors of `E` right of `3/2`, there are tempered coefficients `c`
whose excess has a continuation, and every continuation `E'` has `(s − 1) E'(s) → −(order of L at 1)`. -/
theorem curve_rank_residue (E : WeierstrassCurve ℚ) [E.IsElliptic] {L : ℂ → ℂ} (hL : IsLFunction E L) :
    ∃ c : Nat.Primes → ℝ, (∀ p, |c p| ≤ 2) ∧ (∃ E' : ℂ → ℂ, Continues c 1 (1 / 2) E') ∧
      ∀ E' : ℂ → ℂ, Continues c 1 (1 / 2) E' →
        Tendsto (fun s => (s - 1) * E' s) (𝓝[≠] 1) (𝓝 (-(analyticOrderNatAt L 1 : ℂ))) := by
  obtain ⟨c, G, hP, -⟩ := exists_presentation E hL
  obtain ⟨hE, hlim⟩ := hP.residue_entire hL.1
  exact ⟨c, hP.tempered, ⟨_, hE⟩, hlim⟩

section MordellWeil

open WeierstrassCurve Alpoge.Corollaries RH.MordellWeil RH.BsdRank

variable {A B : ℤ}

/-- **The Mordell–Weil rank is minus the residue of the excess of the curve's densities.** For `y² = x³ + Ax + B`, under `WeakBSD`, if
`L` is entire, is the product of the local factors right of `3/2`, and agrees there with Mathlib's `L`-series, then there are tempered
coefficients `c` whose excess has a continuation, and every continuation `E'` has `(s − 1) E'(s) → −rank A B`. -/
theorem mordellWeil_rank_density [(shortWeierstrass A B).IsElliptic] (hBSD : WeakBSD (shortWeierstrass A B).toAffine) {L : ℂ → ℂ}
    (hL : IsLFunction (shortWeierstrass A B) L)
    (hLS : ∀ s : ℂ, 3 / 2 < s.re → L s = (shortWeierstrass A B).LSeries s) :
    ∃ c : Nat.Primes → ℝ, (∀ p, |c p| ≤ 2) ∧ (∃ E' : ℂ → ℂ, Continues c 1 (1 / 2) E') ∧
      ∀ E' : ℂ → ℂ, Continues c 1 (1 / 2) E' →
        Tendsto (fun s => (s - 1) * E' s) (𝓝[≠] 1) (𝓝 (-((rank A B : ℕ) : ℂ))) := by
  obtain ⟨c, G, hP, -⟩ := exists_presentation (shortWeierstrass A B) hL
  have hcont : HasMeromorphicContinuation (shortWeierstrass A B) L :=
    ⟨fun x => (hL.1.analyticAt x).meromorphicAt, hLS⟩
  obtain ⟨hE, hlim⟩ := rank_density hBSD hcont hP
  exact ⟨c, hP.tempered, ⟨_, hE⟩, hlim⟩

end MordellWeil

end RH.DensityFunctional
