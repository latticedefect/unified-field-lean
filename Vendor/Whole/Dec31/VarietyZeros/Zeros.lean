import Vendor.Whole.Dec31.VarietyZeros.Statement
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# The zeros of the `L`-function of every variety, the bad primes included

Tom, 2026-12-31: "push it conitnue". `docs/record/open.md` had: "The zeta function of a curve beyond `H¹`. At the bad primes the factor is still the motive's".

OpenAI's theorem (`Statement.lean`, `HasseWeil`, a named statement) supplies a factor at every prime, good or bad, in every cohomological degree `m` of every smooth proper variety of pure dimension over a number field, and puts the zeros of the *completed* function on `Re s = (m + 1)/2`. Here, for the `L`-function itself, from `AnalyticLaw` alone:

* The completed function is the exponential and Gamma factors times `L` everywhere, and not only where the Euler product converges (identity theorem).
* To the right of `Re s = m/2` the two have the same order at every point: the Gamma factors have no zero or pole there.
* **`zeros_on_line`**: so every zero of `L` with `Re s > m/2` is on `Re s = (m + 1)/2`. To the left of `Re s = m/2` a zero of `L` can sit under a pole of a Gamma factor (the trivial zeros).
* **`odd_no_poles`**: in odd degree the completed function has no pole at all. For a curve that is `m = 1`.
* `variety_zeros`: both for every variety.

**Triviality check.** The line for the completed function is theirs. What is proved is that nothing is lost in passing to `L`: a zero of `L` could be hidden by a pole of a Gamma factor only at `Re s ≤ m/2`.

**Not here.** Their proof. That the tree's elliptic curves and their `curveL` are the case `m = 1`: that asks for an elliptic curve as one of their functors of points.
-/

set_option autoImplicit false

noncomputable section

namespace RH.VarietyZeros

open Filter Topology Complex NumberField
open RH.VarietyZeros.Challenges.Hasse

/-- The exponential and Gamma factors of `AnalyticLaw`. -/
def arch (m : ℕ) (C : ℝ) (μ : Multiset ℂ) (s : ℂ) : ℂ := Complex.exp ((Real.log C : ℂ) / 2 * (s + -(((m : ℂ) + 1) / 2))) * (μ.map fun a => Complex.Gammaℝ (s + a)).prod

theorem gammaR_meromorphic (a : ℂ) : Meromorphic fun s : ℂ => Complex.Gammaℝ (s + a) := by
  have h : Meromorphic fun s : ℂ => (Complex.Gammaℝ (s + a))⁻¹ := fun s =>
    ((Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const a)).analyticAt s).meromorphicAt
  have e : (fun s : ℂ => Complex.Gammaℝ (s + a)) = (fun s : ℂ => (Complex.Gammaℝ (s + a))⁻¹)⁻¹ := by funext s; simp
  rw [e]; exact fun s => (h s).inv

theorem prod_meromorphic (μ : Multiset ℂ) : Meromorphic fun s : ℂ => (μ.map fun a => Complex.Gammaℝ (s + a)).prod := by
  induction μ using Multiset.induction with
  | empty => intro s; simpa using MeromorphicAt.const (1 : ℂ) s
  | cons a μ ih => intro s; simpa using (gammaR_meromorphic a s).fun_mul (ih s)

theorem exp_analytic (m : ℕ) (C : ℝ) (s : ℂ) : AnalyticAt ℂ (fun s : ℂ => Complex.exp ((Real.log C : ℂ) / 2 * (s + -(((m : ℂ) + 1) / 2)))) s := by fun_prop

theorem arch_meromorphic (m : ℕ) (C : ℝ) (μ : Multiset ℂ) : Meromorphic (arch m C μ) := fun s => (exp_analytic m C s).meromorphicAt.mul (prod_meromorphic μ s)

/-- To the right of `m/2` the factors at infinity have no zero and no pole. -/
theorem arch_order {m : ℕ} (C : ℝ) {μ : Multiset ℂ} (hμ : ∀ a ∈ μ, a.im = 0 ∧ -(m : ℝ) / 2 ≤ a.re) {s : ℂ} (hs : (m : ℝ) / 2 < s.re) : meromorphicOrderAt (arch m C μ) s = 0 := by
  have hp : AnalyticAt ℂ (fun s : ℂ => (μ.map fun a => Complex.Gammaℝ (s + a)).prod) s ∧ (μ.map fun a => Complex.Gammaℝ (s + a)).prod ≠ 0 := by
    induction μ using Multiset.induction with
    | empty => exact ⟨by simpa using analyticAt_const, by simp⟩
    | cons a μ ih =>
      obtain ⟨h1, h2⟩ := ih fun b hb => hμ b (Multiset.mem_cons_of_mem hb)
      have ha : 0 < (s + a).re := by rw [add_re]; linarith [(hμ a (Multiset.mem_cons_self a μ)).2]
      have hne : Complex.Gammaℝ (s + a) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos ha
      have hA : AnalyticAt ℂ (fun s : ℂ => Complex.Gammaℝ (s + a)) s := by
        have h3 : AnalyticAt ℂ (fun s : ℂ => (Complex.Gammaℝ (s + a))⁻¹) s := (Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const a)).analyticAt s
        simpa using h3.fun_inv (inv_ne_zero hne)
      exact ⟨by simpa using hA.fun_mul h1, by simpa using mul_ne_zero hne h2⟩
  have hA : AnalyticAt ℂ (arch m C μ) s := (exp_analytic m C s).mul hp.1
  rw [hA.meromorphicOrderAt_eq, hA.analyticOrderAt_eq_zero.2 (mul_ne_zero (Complex.exp_ne_zero _) hp.2)]; rfl

variable {F : Type} [Field F] [NumberField F]

/-- **Every zero of `L` to the right of `m/2` is on the line**, and in odd degree the completed function has no pole. `L` and `Λ` are those of `AnalyticLaw`. -/
theorem zeros_on_line {m : ℕ} {P : FinPlace F → Polynomial ℂ} (h : AnalyticLaw m P) : ∃ L Λ : ℂ → ℂ, Meromorphic L ∧ Meromorphic Λ ∧
    (∀ s : ℂ, 1 + (m : ℝ) / 2 < s.re → HasProd (factor P s) (L s)) ∧
    (∀ s : ℂ, (m : ℝ) / 2 < s.re → meromorphicOrderAt L s = meromorphicOrderAt Λ s) ∧
    (∀ s : ℂ, (m : ℝ) / 2 < s.re → 0 < meromorphicOrderAt L s → s.re = ((m : ℝ) + 1) / 2) ∧
    (Odd m → ∀ s : ℂ, 0 ≤ meromorphicOrderAt Λ s) := by
  obtain ⟨L, Λ, C, μ, ε, t, hL, hΛ, _, hμ, hE, _, _, _, ht, hp0, hp1, hpole, hline⟩ := h
  have hR : Meromorphic (arch m C μ * L) := fun s => (arch_meromorphic m C μ s).mul (hL s)
  have hd : Meromorphic (Λ - arch m C μ * L) := fun s => (hΛ s).sub (hR s)
  have hO : IsOpen {z : ℂ | 1 + (m : ℝ) / 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  set w : ℂ := ((2 + (m : ℝ) / 2 : ℝ) : ℂ)
  have hw : meromorphicOrderAt (Λ - arch m C μ * L) w = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds (show 1 + (m : ℝ) / 2 < w.re by rw [ofReal_re]; linarith))] with z hz
    rw [Pi.sub_apply, (hE z hz).2.2.2, Pi.mul_apply, arch, sub_self]
  have completed_eq : ∀ s, Λ =ᶠ[𝓝[≠] s] arch m C μ * L := fun s => by
    have hs : meromorphicOrderAt (Λ - arch m C μ * L) s = ⊤ := by
      by_contra hne
      exact (hd.exists_meromorphicOrderAt_ne_top_iff_forall.1 ⟨s, hne⟩ w) hw
    rw [meromorphicOrderAt_eq_top_iff] at hs
    filter_upwards [hs] with z hz using sub_eq_zero.1 hz
  have order_eq : ∀ s : ℂ, (m : ℝ) / 2 < s.re → meromorphicOrderAt L s = meromorphicOrderAt Λ s := fun s hs => by
    rw [meromorphicOrderAt_congr (completed_eq s), meromorphicOrderAt_mul (arch_meromorphic m C μ s) (hL s), arch_order C hμ hs, zero_add]
  refine ⟨L, Λ, hL, hΛ, fun s hs => (hE s hs).2.2.1, order_eq, fun s hs h0 => hline s (order_eq s hs ▸ h0), fun hm s => ?_⟩
  by_contra hneg
  rw [not_le] at hneg
  have h0 := ht hm
  rcases hpole s hneg with rfl | rfl
  · rw [hp0, h0] at hneg; simp at hneg
  · rw [hp1, h0] at hneg; simp at hneg

/-- **Every variety, every degree, every prime.** For a smooth proper variety of pure dimension over a number field there are factors at all primes, the zeta function of the special fibre where there is a smooth proper model, such that in every degree `m` the zeros of the Euler product's continuation with `Re s > m/2` are on `Re s = (m + 1)/2`. -/
theorem variety_zeros (H : HasseWeil) (X : Variety F) (d : ℕ) (hd : AG.PureDim X.obj.left d) :
    ∃ (D : ∀ v : FinPlace F, LocalField v) (α : ℕ → FinPlace F → Multiset ℂ),
      (∀ v T, Model (D v) X T → LocalZeta (D v) T d (fun m => polynomial (α m v))) ∧
      ∀ m : ℕ, ∃ L Λ : ℂ → ℂ, Meromorphic L ∧ Meromorphic Λ ∧
        (∀ s : ℂ, 1 + (m : ℝ) / 2 < s.re → HasProd (factor (fun v => polynomial (α m v)) s) (L s)) ∧
        (∀ s : ℂ, (m : ℝ) / 2 < s.re → meromorphicOrderAt L s = meromorphicOrderAt Λ s) ∧
        (∀ s : ℂ, (m : ℝ) / 2 < s.re → 0 < meromorphicOrderAt L s → s.re = ((m : ℝ) + 1) / 2) ∧
        (Odd m → ∀ s : ℂ, 0 ≤ meromorphicOrderAt Λ s) := by
  obtain ⟨D, hD⟩ := H F
  obtain ⟨α, _, h2, h3⟩ := hD X d hd
  exact ⟨D, α, h2, fun m => zeros_on_line (h3 m).2.2.2.2⟩

end RH.VarietyZeros

end

#print axioms RH.VarietyZeros.arch_order
#print axioms RH.VarietyZeros.zeros_on_line
#print axioms RH.VarietyZeros.variety_zeros
