import Vendor.Whole.Dec31.MeetIntegers.GeoSide
import Vendor.Whole.Dec31.MeetIntegers.Winding

/-!
# One space carrying both sides

Tom, 2026-12-31: "build one space carrying both sides".

`OneSpace.lean` had both sides on the points of the scaling flow, with the zeros absorbed: notes that the line's functions lack. Here they are emitted, on one space.

**The space.** Test functions on the line of `ℤ`, the orbit of `ℤ` under the scaling flow (`line`, `line_to_loop`), completed for the length `‖toF f‖`: the Hilbert space `H` of `Eigen.lean`, in which the translates of the windows are dense (`translates_dense`).

* **The flow** is the translation of the line (`toF_translate`). Its eigenvalues are exactly the zeros (`eigen_iff`).
* **The zero side**: `‖toF f‖² = Σ_ρ m_ρ |f̂(γ_ρ)|²`, the notes of the flow, each with its multiplicity (`zero_side`).
* **The returns side**: `‖toF f‖² = ĝ(0) + ĝ(1) − Σ_{returns} ℓ e^{−τ/2} (g(τ) + g(−τ)) + arch(g)`, where `g` is the overlap of `f` with itself and the sum runs over every return of the line to every loop: the loop of `p` has length `ℓ = log p`, and the line is back on it at the times `τ = k ℓ`, `k ≥ 1` (`returns_side`, from `primeSum_eq_returns`).

So one length on one space is computed two ways: from the notes of the translation, and from the times at which the line comes back to the loops. This is the trace formula of the scaling flow on the points `x R`, in the one form the tree can prove: as a consequence of the proved Riemann hypothesis, the explicit formula (`ConnesRZ.explicit_formula`) and the closed orbits of `Scaling.lean`.

**What this is not.** Connes' adèle class space carries both sides without assuming RH; this space is built with it. The returns enter through the overlap `g`, evaluated at the return times; the loops `ℤ[1/p]` are not themselves given functions.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers

open MeasureTheory Set Filter Topology Complex
open ArithmeticFunction (vonMangoldt)

/-- **The prime sum is a sum over the returns of the line**: each return to the loop of length `ℓ`, at the time `τ = kℓ`, weighs `ℓ e^{−τ/2}`. -/
theorem primeSum_eq_returns (g : ℝ → ℂ) : ConnesRZ.primeSum g = ∑' x : lattices.Orbit × ℕ,
    ((lattices.len x.1 * Real.exp (-(((x.2 + 1 : ℕ) : ℝ) * lattices.len x.1) / 2) : ℝ) : ℂ) *
      (g (((x.2 + 1 : ℕ) : ℝ) * lattices.len x.1) + g (-(((x.2 + 1 : ℕ) : ℝ) * lattices.len x.1))) := by
  rw [ConnesRZ.primeSum]
  let F : ℕ → ℂ := fun n => ((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (g (Real.log n) + g (-Real.log n))
  have hF : Function.support F ⊆ {n | IsPrimePow n} := fun n hn => by
    by_contra h
    refine hn ?_
    show ((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * _ = 0
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.2 h]; simp
  have h1 : ∑' n, F n = ∑' x : Nat.Primes × ℕ, F (Nat.Primes.prodNatEquiv x) := by
    rw [← tsum_subtype_eq_of_support_subset hF]
    exact (Nat.Primes.prodNatEquiv.tsum_eq fun n : {n | IsPrimePow n} => F n).symm
  refine h1.trans ?_
  rw [← (orbitsEquiv.prodCongr (Equiv.refl ℕ)).tsum_eq]
  refine tsum_congr fun x => ?_
  have hp := (lattices.pr x.1).2
  have e1 : ((Nat.Primes.prodNatEquiv ((orbitsEquiv.prodCongr (Equiv.refl ℕ)) x) : {n | IsPrimePow n}) : ℕ) = (lattices.pr x.1 : ℕ) ^ (x.2 + 1) := rfl
  show ((vonMangoldt _ / Real.sqrt _ : ℝ) : ℂ) * _ = _
  rw [e1, ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero _), ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow, ← lattices.len_eq]
  have hl : Real.exp (lattices.len x.1) = (lattices.pr x.1 : ℕ) := lattices.orbit_exp x.1
  have hs : Real.sqrt (((lattices.pr x.1 : ℕ) : ℝ) ^ (x.2 + 1)) = Real.exp ((((x.2 + 1 : ℕ) : ℝ) * lattices.len x.1) / 2) := by
    rw [← hl, ← Real.exp_nat_mul, ← Real.exp_half]
  rw [hs, div_eq_mul_inv, ← Real.exp_neg, neg_div]

/-- **The zero side**: the length is the sum over the notes of the flow. -/
theorem zero_side {f : ℝ → ℝ} (hf : IsTest f) : HasSum (fun ρ : Z => mult ρ * ‖fr f (ord ρ)‖ ^ 2) (‖toF hf‖ ^ 2) := by
  have h2 := lp.norm_rpow_eq_tsum (p := 2) (by rw [two_toReal]; norm_num) (toF hf)
  rw [two_toReal, Real.rpow_two] at h2
  have e : ∀ ρ : Z, ‖toF hf ρ‖ ^ (2 : ℝ) = mult ρ * ‖fr f (ord ρ)‖ ^ 2 := fun ρ => by
    rw [toF_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two, mul_pow, Real.sq_sqrt (mult_pos ρ).le]
  rw [h2]
  have := (toFFun_summable hf).hasSum
  have e' : (fun ρ : Z => mult ρ * ‖fr f (ord ρ)‖ ^ 2) = fun ρ => ‖toFFun f ρ‖ ^ (2 : ℝ) := funext fun ρ => (e ρ).symm
  rw [e']; exact this

/-- **The returns side**: the same length from the returns of the line to the loops. -/
theorem returns_side {f : ℝ → ℝ} (hf : IsTest f) : ((‖toF hf‖ ^ 2 : ℝ) : ℂ) =
    ConnesRZ.mellinHat (overlap f) 0 + ConnesRZ.mellinHat (overlap f) 1 -
      ∑' x : lattices.Orbit × ℕ, ((lattices.len x.1 * Real.exp (-(((x.2 + 1 : ℕ) : ℝ) * lattices.len x.1) / 2) : ℝ) : ℂ) *
        (overlap f (((x.2 + 1 : ℕ) : ℝ) * lattices.len x.1) + overlap f (-(((x.2 + 1 : ℕ) : ℝ) * lattices.len x.1))) +
      ConnesRZ.archTerm (overlap f) := by
  rw [← primeSum_eq_returns]; exact geometric_side_explicit hf

/-- **One space carrying both sides.** On the test functions of the line of `ℤ`, completed for one length: the flow is the translation of the line and its eigenvalues are exactly the zeros; the length is the sum over the notes, and it is the poles, less the returns of the line to its loops, plus the infinite place. -/
theorem one_space_both :
    (∀ t : ℝ, line t = flow t (line 0)) ∧
    (∀ {f : ℝ → ℝ} (hf : IsTest f) (t : ℝ), toF (hf.translate t) = RH.MeetIntegers.turn t (toF hf)) ∧
    (∀ l : ℝ, (∃ v : H, v ≠ 0 ∧ ∀ t, RH.MeetIntegers.turn t v = Complex.exp ((l * t : ℝ) * I) • v) ↔ RiemannHypothesis.Xi.xi (1 / 2 + (l : ℂ) * I) = 0) ∧
    WinTrans.topologicalClosure = ⊤ ∧
    (∀ {f : ℝ → ℝ} (hf : IsTest f), HasSum (fun ρ : Z => mult ρ * ‖fr f (ord ρ)‖ ^ 2) (‖toF hf‖ ^ 2) ∧
      ((‖toF hf‖ ^ 2 : ℝ) : ℂ) = ConnesRZ.mellinHat (overlap f) 0 + ConnesRZ.mellinHat (overlap f) 1 -
        ∑' x : lattices.Orbit × ℕ, ((lattices.len x.1 * Real.exp (-(((x.2 + 1 : ℕ) : ℝ) * lattices.len x.1) / 2) : ℝ) : ℂ) *
          (overlap f (((x.2 + 1 : ℕ) : ℝ) * lattices.len x.1) + overlap f (-(((x.2 + 1 : ℕ) : ℝ) * lattices.len x.1))) +
        ConnesRZ.archTerm (overlap f)) :=
  ⟨fun t => by rw [← line_flow, add_zero], fun hf t => toF_translate hf t, eigen_iff, translates_dense, fun hf => ⟨zero_side hf, returns_side hf⟩⟩

end RH.MeetIntegers

end

#print axioms RH.MeetIntegers.primeSum_eq_returns
#print axioms RH.MeetIntegers.zero_side
#print axioms RH.MeetIntegers.returns_side
#print axioms RH.MeetIntegers.one_space_both
