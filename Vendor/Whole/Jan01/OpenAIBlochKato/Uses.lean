import Vendor.Whole.Jan01.OpenAIBlochKato.Statement

/-!
# What OpenAI's Bloch–Kato gives here, with no bridge to the tree's curves

Mined from OpenAI's release of 31 December 2026 (`openai/math` at `a2bbc6fd79ca`): the named statement
`RH.OpenAIBlochKato.BlochKatoStatement` (`Statement.lean`, their accepted `blochKato`), papers XI and XII of "The arithmetic
tensor curve".

**Proved here.**
* **`selmer_eq_bot`**: a submodule `S` of `H¹` whose dimension is the order at `0` of a function analytic and nonzero at `0`
  is `⊥`. Pure algebra and analysis.
* **`central_vanishing`**: if `CentralOrder w X D j ι α` holds, there is a function `L`, analytic at `0`, equal to the Euler
  product `∏_v (eulerPolynomial ι α s v)⁻¹` on a right half-plane, such that `ord₀ L = dim H¹_f` (the classes of cocycles
  satisfying the finite condition everywhere), and, if `L(0) ≠ 0`, every cocycle satisfying the Bloch–Kato finite condition
  at every place is a coboundary, and every geometric extension of the unit by `X` comes from a coboundary (it splits): XI's
  "a nonzero central value forces the Selmer group to vanish".
* **`vanishing_of_statement`**: the same, over every number field, every prime and every geometric `X` of weight `−1`, from
  `BlochKatoStatement`.

**What it teaches.** In weight `−1` the finite local conditions and geometricity cut out the same classes, and their number is
an order of vanishing: a nonzero central value leaves no room for an extension. That is the shape of the tree's
`weakBSD_rat` (rank = order) and of `RH.KummerPhoton.kummer_order` (each monodromy prime one more), now over every number
field and in every weight `−1` motive, on OpenAI's side.

**Not proved here: the bridge to rank and Ш for the tree's curves.** To reach `rank E(F) + corank Ш(E/F)[ℓ^∞] = ord_{s=1} L(E/F, s)`
for an elliptic curve `E` over a number field `F` one needs, none of which is in this folder:
1. A Closures-compatible model of the rational Tate module `V_ℓ E` as a `GaloisRep ℓ F` and a proof that it is `Geometric` for
   OpenAI's `World` (finitely ramified, de Rham above `ℓ`, via Faltings and Tsuji/Scholze), of weight `−1` under `ι` (Hasse's
   bound at the good places).
2. That the Euler roots `α` of `EulerRoots` give, after the shift `z = s − 1`, the tree's `L(E, s)`
   (`RH.DensityFunctional.curveL` over `ℚ`, `RH.GLnGalois.curve_automorphic` over number fields), so that the `L` of
   `CentralOrder` is `L(E, z + 1)` up to a factor holomorphic and nonzero at `0` (as in OpenAI's IX, Example 3.4).
3. The Kummer sequence `0 → E(F) ⊗ ℚ_ℓ → H¹_f(F, V_ℓ E) → V_ℓ Ш → 0` in OpenAI's cocycle model (`cocycles`, `FiniteLocal`),
   which identifies `dim S` with `rank E(F) + corank Ш[ℓ^∞]`.
With these three, `CentralOrder` gives the statement. Over `ℚ` the tree already has it another way (`weakBSD_rat`, and Ш finite
from `RH.StrongBSD.sha_card_ne_zero`). The bridge is not stated here as a theorem or an axiom.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenAIBlochKato

open Function Filter _root_.Topology _root_.NumberField
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges.GaloisTheory

/-- **A space whose dimension is the order at `0` of a function analytic and nonzero at `0` is zero.** -/
theorem selmer_eq_bot {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (S : Submodule K V)
    [FiniteDimensional K S] (L : ℂ → ℂ) (han : AnalyticAt ℂ L 0) (hL0 : L 0 ≠ 0)
    (ho : meromorphicOrderAt L 0 = ↑(Module.finrank K S : ℤ)) : S = ⊥ := by
  have h0 : meromorphicOrderAt L 0 = 0 := by
    rw [han.meromorphicOrderAt_eq, analyticOrderAt_eq_zero.2 (Or.inr hL0)]
    rfl
  rw [h0] at ho
  have hn : (Module.finrank K S : ℤ) = 0 := by exact_mod_cast ho.symm
  exact Submodule.finrank_eq_zero.1 (by exact_mod_cast hn)

section

variable [Closures] {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
  (w : World p F) (X : GaloisRep p F) {b : Beaker p} (D : Crystalline b)
  (j : ∀ v : FinPlace F, v.p.val = p → Sound.Lift p (w.s v))

/-- **A nonzero central value leaves no Selmer class** (OpenAI, XI, Theorem 1.1, in the form of `CentralOrder`). -/
theorem central_vanishing {ι : Coeff p ≃+* ℂ} {α : FinPlace F → Multiset (Coeff p)}
    (h : CentralOrder w X D j ι α) :
    ∃ L : ℂ → ℂ, AnalyticAt ℂ L 0 ∧
      (∃ A : ℝ, ∀ s : ℂ, A < s.re → HasProd (fun v => (eulerPolynomial ι α s v)⁻¹) (L s)) ∧
      (L 0 ≠ 0 →
        (∀ c : cocycles X, (∀ v, FiniteLocal w X D j c v) → c ∈ boundaries X) ∧
        (∀ c : cocycles X, w.Geometric (extension X c) → c ∈ boundaries X)) := by
  obtain ⟨S, L, hfin, hloc, hgeo, -, han, ⟨A, hA⟩, ho⟩ := h
  refine ⟨L, han, ⟨A, fun s hs => (hA s hs).2.1⟩, fun hL0 => ?_⟩
  have hS : S = ⊥ := selmer_eq_bot S L han hL0 ho
  have key : ∀ c : cocycles X, (boundaries X).mkQ c ∈ S → c ∈ boundaries X := by
    intro c hc
    rw [hS, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hc
    exact hc
  exact ⟨fun c hc => key c ((hloc c).2 hc), fun c hc => key c ((hgeo c).2 hc)⟩

/-- **The Selmer dimension is the central order**, unfolded: the classes satisfying the finite condition everywhere form a
finite-dimensional space whose dimension is the order at `0` of the continued Euler product. -/
theorem selmer_dim_eq_order {ι : Coeff p ≃+* ℂ} {α : FinPlace F → Multiset (Coeff p)}
    (h : CentralOrder w X D j ι α) :
    ∃ (S : Submodule (Coeff p) (↥(cocycles X) ⧸ boundaries X)) (L : ℂ → ℂ),
      FiniteDimensional (Coeff p) S ∧
      (∀ c : cocycles X, (boundaries X).mkQ c ∈ S ↔ ∀ v, FiniteLocal w X D j c v) ∧
      AnalyticAt ℂ L 0 ∧
      (∃ A : ℝ, ∀ s : ℂ, A < s.re → HasProd (fun v => (eulerPolynomial ι α s v)⁻¹) (L s)) ∧
      meromorphicOrderAt L 0 = ↑(Module.finrank (Coeff p) S : ℤ) := by
  obtain ⟨S, L, hfin, hloc, -, -, han, ⟨A, hA⟩, ho⟩ := h
  exact ⟨S, L, hfin, hloc, han, ⟨A, fun s hs => (hA s hs).2.1⟩, ho⟩

end

/-- **From OpenAI's statement**: over every number field, for every geometric `X` of weight `−1`, a nonzero central value
forces every Bloch–Kato class to be a coboundary. -/
theorem vanishing_of_statement (h : BlochKatoStatement) :
    ∃ _ : Closures, ∀ (p : ℕ) [Fact p.Prime], ∃ b : Beaker p, Standard b ∧ ∃ D : Crystalline b,
      ∀ (F : Type) [Field F] [NumberField F], ∃ w : World p F, w.SoundAt b ∧
        ∃ j : ∀ v : FinPlace F, v.p.val = p → Sound.Lift p (w.s v),
        ∀ X : GaloisRep p F, w.Geometric X →
          ∃ α : FinPlace F → Multiset (Coeff p), (∀ v, EulerRoots w X v (α v)) ∧
            ∀ ι : Coeff p ≃+* ℂ,
              (∀ᶠ v in cofinite, ∀ a ∈ α v, ‖ι a‖ = (v.q : ℝ) ^ (-(1 : ℝ)/2)) →
              ∃ L : ℂ → ℂ, AnalyticAt ℂ L 0 ∧
                (∃ A : ℝ, ∀ s : ℂ, A < s.re → HasProd (fun v => (eulerPolynomial ι α s v)⁻¹) (L s)) ∧
                (L 0 ≠ 0 → ∀ c : cocycles X, (∀ v, FiniteLocal w X D j c v) → c ∈ boundaries X) := by
  obtain ⟨Ω, hΩ⟩ := h
  refine ⟨Ω, fun p _ => ?_⟩
  obtain ⟨b, hb, -, D, hF⟩ := hΩ p
  refine ⟨b, hb, D, fun F _ _ => ?_⟩
  obtain ⟨w, hw, j, hX⟩ := hF F
  refine ⟨w, hw, j, fun X hXg => ?_⟩
  obtain ⟨α, hα, hι⟩ := hX X hXg
  refine ⟨α, hα, fun ι hpure => ?_⟩
  obtain ⟨L, han, hE, hv⟩ := central_vanishing w X D j (hι ι hpure)
  exact ⟨L, han, hE, fun hL0 => (hv hL0).1⟩

end RH.OpenAIBlochKato

#print axioms RH.OpenAIBlochKato.selmer_eq_bot
#print axioms RH.OpenAIBlochKato.central_vanishing
#print axioms RH.OpenAIBlochKato.selmer_dim_eq_order
#print axioms RH.OpenAIBlochKato.vanishing_of_statement
