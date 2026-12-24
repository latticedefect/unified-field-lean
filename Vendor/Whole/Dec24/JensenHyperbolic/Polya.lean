import Vendor.Whole.Dec24.JensenHyperbolic.EvenApprox
import Definitions.Def_RH_Jensen_JensenHardyCollapse
import Theorems.Thm_RH_Thesis_Polya_iteratedDeriv_xiLine_even
import Theorems.Thm_RH_Hammer_JensenClosed_RH_Jensen_aeval_jensenPoly
import Theorems.Thm_RH_Hammer_JensenClosed_RH_Jensen_γ_pos
import Theorems.Thm_RH_Hammer_JensenClosed_RH_Jensen_rh_of_jensen_hyperbolic
import Theorems.Thm_RH_riemann_hypothesis

/-!
# Pólya: the Riemann hypothesis makes every Jensen polynomial of `Ξ` hyperbolic

Griffin–Ono–Rolen–Zagier normalisation (`RH.Hammer.JensenClosed.RH.Jensen`): `γ(m) = 4 b_m m!/(2m)!`,
`Ξ(z) = ∑ γ(m) (−z²)^m/m!`, `J^{d,n}(X) = ∑_{j ≤ d} C(d,j) γ(n+j) X^j`, and `Hyperbolic p` says every complex zero of
`p` is real.

* `tendsto_coeff_of_tendstoLocallyUniformly`: Taylor coefficients at `0` pass to locally uniform limits of polynomials.
* `xPoly E = ∑_k (−1)^k E_{2k} X^k`: for even `E`, `xPoly E (−z²) = E(z)`, and `xPoly E` is real-rooted when `E` is.
* **`xi_laguerrePolya`**: under RH, `F(x) = ∑ γ_k x^k/k!` (so `Ξ(z) = F(−z²)`) is a Taylor limit of real-rooted
  polynomials: `R_N = xPoly (κ_N Qn N)`, with `k! [x^k] R_N → γ_k`.  This is `Ξ` in the Laguerre–Pólya class.
* **`jensen_hyperbolic_of_rh`**: RH ⇒ `Hyperbolic (jensenPoly d n)` for every `d, n`.
* **`jensen_hyperbolic`**: the same with the proved root `RH.riemann_hypothesis`.
* **`riemannHypothesis_iff_jensen_hyperbolic`**: Pólya's equivalence, both directions, with
  `rh_of_jensen_hyperbolic` as the converse.

Why it is here: `rh_of_jensen_hyperbolic` (the JensenClosed door) takes `∀ d ≥ 1, Hyperbolic (jensenPoly d 0)` as its
input, and only the degree-2 case (`jensen_two_hyperbolic`, the Turán inequalities) was derived.  This derives the whole
input from RH, so the door is an equivalence.
-/

namespace RH.JensenHyperbolic

open Polynomial Complex Filter Topology

/-- The iterated derivative of a polynomial function is the iterated polynomial derivative. -/
theorem iteratedDeriv_eval (p : ℂ[X]) (m : ℕ) :
    iteratedDeriv m (fun z => p.eval z) = fun z => (derivative^[m] p).eval z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext z
    exact Polynomial.deriv _

theorem iteratedDeriv_eval_zero (p : ℂ[X]) (m : ℕ) :
    iteratedDeriv m (fun z => p.eval z) 0 = (m.factorial : ℂ) * p.coeff m := by
  rw [iteratedDeriv_eval]
  dsimp only
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul]

/-- **Taylor coefficients pass to locally uniform limits**: if `P_N → f` locally uniformly on `ℂ`, then
`m! [z^m] P_N → f^{(m)}(0)`. -/
theorem tendsto_coeff_of_tendstoLocallyUniformly {P : ℕ → ℂ[X]} {f : ℂ → ℂ}
    (h : TendstoLocallyUniformly (fun N z => (P N).eval z) f atTop) (m : ℕ) :
    Tendsto (fun N => (m.factorial : ℂ) * (P N).coeff m) atTop (𝓝 (iteratedDeriv m f 0)) := by
  have hU : ∀ m, TendstoLocallyUniformlyOn (fun N => iteratedDeriv m (fun z => (P N).eval z))
      (iteratedDeriv m f) atTop Set.univ := by
    intro m
    induction m with
    | zero => simpa using tendstoLocallyUniformlyOn_univ.mpr h
    | succ m ih =>
      have hd := ih.deriv (Eventually.of_forall (fun N => by
        rw [iteratedDeriv_eval]; exact (Polynomial.differentiable _).differentiableOn)) isOpen_univ
      simp only [iteratedDeriv_succ]
      exact hd
  have := (hU m).tendsto_at (Set.mem_univ (0 : ℂ))
  simpa [iteratedDeriv_eval_zero] using this

/-- An even polynomial has no odd coefficients. -/
theorem coeff_odd_eq_zero {p : ℂ[X]} (hp : ∀ z, p.eval (-z) = p.eval z) (k : ℕ) :
    p.coeff (2 * k + 1) = 0 := by
  have h : iteratedDeriv (2 * k + 1) (fun x => p.eval (-x)) 0 =
      (-1 : ℂ) ^ (2 * k + 1) • iteratedDeriv (2 * k + 1) (fun z => p.eval z) (-0) :=
    iteratedDeriv_comp_neg (2 * k + 1) (fun z => p.eval z) 0
  have heq : (fun x => p.eval (-x)) = fun z => p.eval z := funext hp
  rw [heq, neg_zero, iteratedDeriv_eval_zero, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul,
    smul_eq_mul] at h
  have hf : ((2 * k + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : ((2 * k + 1).factorial : ℂ) * p.coeff (2 * k + 1) = 0 := by
    linear_combination (1 / 2 : ℂ) * h
  exact (mul_eq_zero.mp h2).resolve_left hf

/-- The pull-back to `x = −z²`: `xPoly E = ∑_k (−1)^k E_{2k} X^k`. -/
noncomputable def xPoly (E : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (E.natDegree + 1), C ((-1) ^ k * E.coeff (2 * k)) * X ^ k

theorem coeff_xPoly (E : ℂ[X]) (k : ℕ) : (xPoly E).coeff k = (-1) ^ k * E.coeff (2 * k) := by
  rw [xPoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · simp only [Finset.mem_range, not_lt] at hk
    rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

theorem sum_range_two_mul (f : ℕ → ℂ) (M : ℕ) :
    ∑ m ∈ Finset.range (2 * M), f m = ∑ k ∈ Finset.range M, (f (2 * k) + f (2 * k + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

/-- For even `E`, `xPoly E (−z²) = E(z)`. -/
theorem eval_xPoly (E : ℂ[X]) (hE : ∀ z, E.eval (-z) = E.eval z) (z : ℂ) :
    (xPoly E).eval (-(z * z)) = E.eval z := by
  have hlt : E.natDegree < 2 * (E.natDegree + 1) := by omega
  rw [eval_eq_sum_range' hlt, sum_range_two_mul, xPoly, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  rw [coeff_odd_eq_zero hE k, zero_mul, add_zero, eval_mul, eval_C, eval_pow, eval_X,
    neg_pow (z * z) k, pow_mul z 2 k, sq]
  have h1 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  linear_combination (E.coeff (2 * k) * (z * z) ^ k) * h1

/-- For even real-rooted `E`, `xPoly E` is real-rooted: a zero `w` of `xPoly E` is `−z²` for a zero `z` of `E`. -/
theorem wrr_xPoly {E : ℂ[X]} (hE : ∀ z, E.eval (-z) = E.eval z) (hwE : WRR E) : WRR (xPoly E) := by
  intro w hwim hw0
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (-w)
  have hwz : w = -(z * z) := by rw [← hz, neg_neg]
  have hzim : z.im ≠ 0 := by
    intro h0
    apply hwim
    rw [hwz]
    simp [Complex.mul_im, h0]
  rw [hwz, eval_xPoly E hE] at hw0
  have hE0 := hwE z hzim hw0
  unfold xPoly
  rw [hE0]
  simp

/-- **`Ξ` is in the Laguerre–Pólya class under RH, in the Taylor form Jensen polynomials need**: there are real-rooted
polynomials `R_N` with `k! [x^k] R_N → γ_k` for every `k`, where `Ξ(z) = ∑ γ_k (−z²)^k/k!`. -/
theorem xi_laguerrePolya (hRH : _root_.RiemannHypothesis) :
    ∃ R : ℕ → ℂ[X], (∀ N, WRR (R N)) ∧
      ∀ k, Tendsto (fun N => (k.factorial : ℂ) * (R N).coeff k) atTop
        (𝓝 ((RH.Hammer.JensenClosed.RH.Jensen.γ k : ℝ) : ℂ)) := by
  obtain ⟨κ, _, hT⟩ := tendsto_xiApprox
  set E : ℕ → ℂ[X] := fun N => C (κ N) * RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.Qn N with hEdef
  have hEeven : ∀ N z, (E N).eval (-z) = (E N).eval z := by
    intro N z
    simp only [hEdef, eval_mul, eval_C, eval_Qn_neg]
  have hEwrr : ∀ N, WRR (E N) := by
    intro N
    have h := (wrr_Qn hRH N).smul (κ N)
    rwa [smul_eq_C_mul] at h
  refine ⟨fun N => xPoly (E N), fun N => wrr_xPoly (hEeven N) (hEwrr N), ?_⟩
  intro k
  have hc := tendsto_coeff_of_tendstoLocallyUniformly hT (2 * k)
  rw [RH.Thesis.Polya.iteratedDeriv_xiLine_even] at hc
  have heq : ∀ N, (k.factorial : ℂ) * (xPoly (E N)).coeff k =
      ((k.factorial : ℂ) * (-1) ^ k / ((2 * k).factorial : ℂ)) *
        (((2 * k).factorial : ℂ) * (E N).coeff (2 * k)) := by
    intro N
    rw [coeff_xPoly]
    have hf : ((2 * k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
  simp_rw [heq]
  have hlim := hc.const_mul ((k.factorial : ℂ) * (-1) ^ k / ((2 * k).factorial : ℂ))
  convert hlim using 2
  have h1 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  simp only [RH.Hammer.JensenClosed.RH.Jensen.γ, RH.Hammer.JensenClosed.RH.Jensen.b]
  push_cast
  linear_combination (-(4 : ℂ) * ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * RH.Thesis.Polya.Phi u : ℝ) : ℂ) *
    (k.factorial : ℂ) / ((2 * k).factorial : ℂ)) * h1

/-- **Pólya: the Riemann hypothesis makes every Jensen polynomial `J^{d,n}` of `Ξ` hyperbolic.** -/
theorem jensen_hyperbolic_of_rh (hRH : _root_.RiemannHypothesis) (d n : ℕ) :
    RH.Hammer.JensenClosed.RH.Jensen.Hyperbolic (RH.Hammer.JensenClosed.RH.Jensen.jensenPoly d n) := by
  obtain ⟨R, hR, hα⟩ := xi_laguerrePolya hRH
  intro z hz
  by_contra hne
  rw [RH.Hammer.JensenClosed.RH.Jensen.aeval_jensenPoly] at hz
  refine jensen_ne_zero_of_approx R hR _ hα d n ?_ hne ?_
  · exact_mod_cast (RH.Hammer.JensenClosed.RH.Jensen.γ_pos (n + d)).ne'
  · rw [← hz]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring

/-- **Every Jensen polynomial `J^{d,n}` of `Ξ` is hyperbolic** (from the proved root `RH.riemann_hypothesis`): the
input of `rh_of_jensen_hyperbolic`, for every shift `n`. -/
theorem jensen_hyperbolic (d n : ℕ) :
    RH.Hammer.JensenClosed.RH.Jensen.Hyperbolic (RH.Hammer.JensenClosed.RH.Jensen.jensenPoly d n) :=
  jensen_hyperbolic_of_rh RH.riemann_hypothesis d n

/-- **Pólya's equivalence**: RH holds iff every Jensen polynomial `J^{d,n}` of `Ξ` is hyperbolic. -/
theorem riemannHypothesis_iff_jensen_hyperbolic :
    _root_.RiemannHypothesis ↔
      ∀ d n, RH.Hammer.JensenClosed.RH.Jensen.Hyperbolic (RH.Hammer.JensenClosed.RH.Jensen.jensenPoly d n) :=
  ⟨fun h d n => jensen_hyperbolic_of_rh h d n,
    fun h => RH.Hammer.JensenClosed.RH.Jensen.rh_of_jensen_hyperbolic (fun d _ => h d 0)⟩

/-- RH holds iff the shift-0 Jensen polynomials `J^{d,0}`, `d ≥ 1`, are hyperbolic (the door's own input). -/
theorem riemannHypothesis_iff_jensen_hyperbolic_zero :
    _root_.RiemannHypothesis ↔
      ∀ d, 1 ≤ d → RH.Hammer.JensenClosed.RH.Jensen.Hyperbolic (RH.Hammer.JensenClosed.RH.Jensen.jensenPoly d 0) :=
  ⟨fun h d _ => jensen_hyperbolic_of_rh h d 0, RH.Hammer.JensenClosed.RH.Jensen.rh_of_jensen_hyperbolic⟩

end RH.JensenHyperbolic
