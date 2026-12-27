import Vendor.Whole.Dec27.GLnPolarized.Reflection
import Vendor.Whole.Dec27.GLnPolarized.Burnside
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.PoleAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Regular
import Vendor.Whole.Dec18.TurokCmHartnollMp.GeneralGLn

/-!
# `GL_n`: the Riemann hypothesis for pure realizations, irreducibility from the simple pole, and the glue of `GeneralGLn`

Tom, 2026-12-27: "the new bsd paper we pulled in did you pull out and check the Riemann for standard and pairwise
Rankin–Selberg L-functions of regular algebraic polarizable cuspidal representations of GL_n over totally real or CM fields",
then "Port 191 modules at 0364b3e0, compile Pole.goal, write the GL_n join to GeneralGLn".

OpenAI's `th:automorphic` (`literature/papers/openai2026bsdabelian.md`): for `π` regular algebraic polarizable cuspidal on
`GL_n(𝔸_K)`, `K` totally real or CM, (1) its Galois representations are absolutely irreducible at every coefficient place,
(2) the completed standard and (3) pairwise Rankin–Selberg `L`-functions have every zero on the line. Its proof is OpenAI's pole
theorem (`BSDSpec.Trace.Pole.goal`, now compiled here: `intake/raw/plans_2026-12-27/pole_port/`) plus two inputs from the
automorphic literature, which no Lean has: the Galois representations with integral pure Frobenius polynomials (BLGGT,
Caraiani) and the completed functional equations with the simple pole of `π × π^∨` (JPSS, Cogdell). Here they are hypotheses,
stated as what they give: a pure realization `V`, and a completion `L` with its equation or its order at the pole. The rest is
proved, for every number field `K` (the restriction to totally real or CM fields is where BLGGT supplies `V`).

* `zeros_on_line_of_pure`: **(2)**. A pure realization of weight `w` (OpenAI's `IsPure`, at one `ℓ`), Euler data `Λ` with its
  traces and `Λd` with those of `V^∨(w)`, completions `L`, `Ld` with `L(s) = ε(s) Ld(w + 1 − s)`: every zero of `L` off the pole is
  on `Re s = (w + 1)/2`. The dual is pure by OpenAI's `IsPure.adj`, which is the paper's "the dual roots are `λ̄`".
* `rankinSelberg_zeros_on_line`: **(3)**, the same for `V ⊗ V'` of weight `w + w'` (`IsPure.tprod_sup`).
* `irred_of_order`: **(1)**. If the completion of the Euler data of `V^∨(w) ⊗ V` has at most a simple pole at `w + 1`, `V` is
  absolutely irreducible: OpenAI's pole order there is `dim End(V^ss)` (`IsPure.hasPole_adj`), `le_one_of_order` bounds it by
  one, and `Rho.irred_iff` concludes.
* `span_range_eq_top_of_order`: the same in Burnside's form, for `ρ : Gal(ℚ̄/ℚ) →* GL_n(ℚ̄_ℓ)` and any `ι : ℚ̄_ℓ →+* ℂ`: the
  matrices `ρ(σ)` span all of `Matrix n n ℚ̄_ℓ` (`RH.GLnPolarized.span_range_eq_top_of_map`).
* `glue_unique_of_order`: **the join to `RH.GeneralGLn`.** `glue_unique` took the spanning as its hypothesis `hirr`; now the
  simple pole of the completed self-product gives it, and any second continuous representation with the same Frobenius traces
  is conjugate to `ρ`. `euler_factor_determined_of_order`: so every Euler factor is determined.

**Triviality check.** No hypothesis says `L` has no zeros, or that `V` is irreducible: the first comes from OpenAI's `u ≠ 0`, the
second from OpenAI's pole order. The order hypothesis `−1 ≤ meromorphicOrderAt L (w + 1)` is not `n ≤ 1` restated: `n` is
`dim End(V^ss)`, an invariant of the Galois side, and the hypothesis is about the analytic completion. Not vacuous, by argument
(not checked in Lean here): `V` the trivial representation (`w = 0`, every root `1`), `Λ = Λd = {1}`, `G = Gd = Γ_ℝ`, `ε = 1` and
`L = Ld` the completed Riemann zeta function meet every hypothesis of `zeros_on_line_of_pure`, which then gives RH for `ζ`.
-/

set_option autoImplicit false

noncomputable section

open Filter
open OAI.NumberTheory.BirchSwinnertonDyer
open OAI.NumberTheory.BirchSwinnertonDyer.BSD
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian (Galois)
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pole
open RH.GluedGenus (IsFrobeniusAt)

namespace RH.GLnPolarized

section Field

variable {K : Type} [Field K] [NumberField K] [Places K] {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
  {E : IntermediateField ℚ ℂ}

/-- **The Riemann hypothesis for a pure realization with a functional equation** (`th:automorphic` (2)). -/
theorem zeros_on_line_of_pure {w : ℕ} {V : Rho (Galois K)} (hV : IsPure (standard K) ℓ E w V)
    {Λ Λd : FPlace K → Multiset ℂ} (hΛ : Log.Valid FPlace.q Λ ((w : ℝ) / 2))
    (hΛd : Log.Valid FPlace.q Λd ((w : ℝ) / 2))
    (he : ∀ᶠ v in cofinite, (Λ v).sum = V.char v.arithFrob)
    (hed : ∀ᶠ v in cofinite, (Λd v).sum = (V.adj ℓ w).char v.arithFrob)
    {L Ld G Gd ε : ℂ → ℂ}
    (hG : ∀ s : ℂ, (w : ℝ) / 2 + 1/2 < s.re → AnalyticAt ℂ G s ∧ G s ≠ 0)
    (hGd : ∀ s : ℂ, (w : ℝ) / 2 + 1/2 < s.re → AnalyticAt ℂ Gd s ∧ Gd s ≠ 0)
    (hL : ∀ s : ℂ, (w : ℝ) / 2 + 1 < s.re →
      HasProd (fun v => Log.factor (FPlace.q v) (Λ v) s) (L s / G s))
    (hLd : ∀ s : ℂ, (w : ℝ) / 2 + 1 < s.re →
      HasProd (fun v => Log.factor (FPlace.q v) (Λd v) s) (Ld s / Gd s))
    (hLa : ∀ s : ℂ, (w : ℝ) / 2 + 1/2 < s.re → s ≠ poleAt ((w : ℝ) / 2) → AnalyticAt ℂ L s)
    (hLda : ∀ s : ℂ, (w : ℝ) / 2 + 1/2 < s.re → s ≠ poleAt ((w : ℝ) / 2) → AnalyticAt ℂ Ld s)
    (hfe : ∀ s : ℂ, L s = ε s * Ld (w + 1 - s)) (hε : ∀ s : ℂ, ε s ≠ 0)
    {s : ℂ} (hs : s ≠ poleAt ((w : ℝ) / 2)) (hs' : s ≠ w + 1 - poleAt ((w : ℝ) / 2)) (h0 : L s = 0) :
    s.re = (w + 1) / 2 := by
  have hP := hV.isMixed.hasPole hΛ he
  have hPd := hV.adj.isMixed.hasPole hΛd hed
  have e2 : (2 * (((w : ℝ) / 2 : ℝ) : ℂ) + 1) = (w : ℂ) + 1 := by push_cast; ring
  have hfe' : ∀ s : ℂ, L s = ε s * Ld (2 * (((w : ℝ) / 2 : ℝ) : ℂ) + 1 - s) := fun s => by rw [e2]; exact hfe s
  have h := zeros_on_line hP hPd hG hGd hL hLd hLa hLda hfe' hε hs (by rw [e2]; exact hs') h0
  rw [h]
  ring

/-- **Rankin–Selberg** (`th:automorphic` (3)): the same for the tensor product of two pure realizations. -/
theorem rankinSelberg_zeros_on_line {w w' : ℕ} {E' : IntermediateField ℚ ℂ} {V V' : Rho (Galois K)}
    (hV : IsPure (standard K) ℓ E w V) (hV' : IsPure (standard K) ℓ E' w' V')
    {Λ Λd : FPlace K → Multiset ℂ} (hΛ : Log.Valid FPlace.q Λ (((w + w' : ℕ) : ℝ) / 2))
    (hΛd : Log.Valid FPlace.q Λd (((w + w' : ℕ) : ℝ) / 2))
    (he : ∀ᶠ v in cofinite, (Λ v).sum = (V.tprod V').char v.arithFrob)
    (hed : ∀ᶠ v in cofinite, (Λd v).sum = ((V.tprod V').adj ℓ (w + w')).char v.arithFrob)
    {L Ld G Gd ε : ℂ → ℂ}
    (hG : ∀ s : ℂ, ((w + w' : ℕ) : ℝ) / 2 + 1/2 < s.re → AnalyticAt ℂ G s ∧ G s ≠ 0)
    (hGd : ∀ s : ℂ, ((w + w' : ℕ) : ℝ) / 2 + 1/2 < s.re → AnalyticAt ℂ Gd s ∧ Gd s ≠ 0)
    (hL : ∀ s : ℂ, ((w + w' : ℕ) : ℝ) / 2 + 1 < s.re →
      HasProd (fun v => Log.factor (FPlace.q v) (Λ v) s) (L s / G s))
    (hLd : ∀ s : ℂ, ((w + w' : ℕ) : ℝ) / 2 + 1 < s.re →
      HasProd (fun v => Log.factor (FPlace.q v) (Λd v) s) (Ld s / Gd s))
    (hLa : ∀ s : ℂ, ((w + w' : ℕ) : ℝ) / 2 + 1/2 < s.re → s ≠ poleAt (((w + w' : ℕ) : ℝ) / 2) →
      AnalyticAt ℂ L s)
    (hLda : ∀ s : ℂ, ((w + w' : ℕ) : ℝ) / 2 + 1/2 < s.re → s ≠ poleAt (((w + w' : ℕ) : ℝ) / 2) →
      AnalyticAt ℂ Ld s)
    (hfe : ∀ s : ℂ, L s = ε s * Ld ((w + w' : ℕ) + 1 - s)) (hε : ∀ s : ℂ, ε s ≠ 0)
    {s : ℂ} (hs : s ≠ poleAt (((w + w' : ℕ) : ℝ) / 2))
    (hs' : s ≠ ((w + w' : ℕ) : ℂ) + 1 - poleAt (((w + w' : ℕ) : ℝ) / 2)) (h0 : L s = 0) :
    s.re = ((w + w' : ℕ) + 1) / 2 :=
  zeros_on_line_of_pure (hV.tprod_sup hV') hΛ hΛd he hed hG hGd hL hLd hLa hLda hfe hε hs hs' h0

/-- **Absolute irreducibility from the simple pole** (`th:automorphic` (1)). -/
theorem irred_of_order {w : ℕ} {V : Rho (Galois K)} (hV : IsPure (standard K) ℓ E w V) [Nontrivial V]
    {Λ : FPlace K → Multiset ℂ} (hΛ : Log.Valid FPlace.q Λ w)
    (he : ∀ᶠ v in cofinite, (Λ v).sum = ((V.adj ℓ w).tprod V).char v.arithFrob)
    {L G : ℂ → ℂ} (hG : ∀ s : ℂ, (w : ℝ) + 1/2 < s.re → AnalyticAt ℂ G s ∧ G s ≠ 0)
    (hL : ∀ s : ℂ, (w : ℝ) + 1 < s.re → HasProd (fun v => Log.factor (FPlace.q v) (Λ v) s) (L s / G s))
    (hLa : ∀ s : ℂ, (w : ℝ) + 1/2 < s.re → s ≠ poleAt w → AnalyticAt ℂ L s)
    (hord : (-1 : WithTop ℤ) ≤ meromorphicOrderAt L (poleAt w)) : V.Irred := by
  have hP := hV.hasPole_adj hV hΛ he
  have h1 := le_one_of_order hP hG hL hLa hord
  have h2 : 0 < V.homDim V := (Rho.homDim_self_pos V).mpr inferInstance
  have h3 := Rho.homDim_le_ss V V
  exact (Rho.irred_iff V).mpr (by omega)

end Field

/-! ## The join to `RH.GeneralGLn` -/

section GeneralGLn

variable {n : ℕ} {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {E : IntermediateField ℚ ℂ} {w : ℕ}

/-- The complex realization `ι ∘ ρ` of `ρ : Gal(ℚ̄/ℚ) →* GL_n(ℚ̄_ℓ)`, as OpenAI's `Rho`. -/
abbrev complexRealization (ι : PadicAlgCl ℓ →+* ℂ)
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)) : Rho (Galois ℚ) :=
  Rho.ofGL ((Matrix.GeneralLinearGroup.map ι).comp ρ)

/-- **Burnside's form of irreducibility, from the simple pole**: for `ρ : Gal(ℚ̄/ℚ) →* GL_n(ℚ̄_ℓ)` whose complex realization is
pure and whose completed self-product has at most a simple pole, the matrices `ρ(σ)` span `Matrix (Fin n) (Fin n) ℚ̄_ℓ`. -/
theorem span_range_eq_top_of_order [NeZero n] (ι : PadicAlgCl ℓ →+* ℂ)
    {ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)}
    (hV : IsPure (standard ℚ) ℓ E w (complexRealization ι ρ))
    {Λ : FPlace ℚ → Multiset ℂ} (hΛ : Log.Valid FPlace.q Λ w)
    (he : ∀ᶠ v in cofinite,
      (Λ v).sum = (((complexRealization ι ρ).adj ℓ w).tprod (complexRealization ι ρ)).char v.arithFrob)
    {L G : ℂ → ℂ} (hG : ∀ s : ℂ, (w : ℝ) + 1/2 < s.re → AnalyticAt ℂ G s ∧ G s ≠ 0)
    (hL : ∀ s : ℂ, (w : ℝ) + 1 < s.re → HasProd (fun v => Log.factor (FPlace.q v) (Λ v) s) (L s / G s))
    (hLa : ∀ s : ℂ, (w : ℝ) + 1/2 < s.re → s ≠ poleAt w → AnalyticAt ℂ L s)
    (hord : (-1 : WithTop ℤ) ≤ meromorphicOrderAt L (poleAt w)) :
    Submodule.span (PadicAlgCl ℓ)
      (Set.range fun σ => (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤ := by
  have : Nontrivial (complexRealization ι ρ) := inferInstanceAs (Nontrivial (Fin n → ℂ))
  have hirr := irred_of_order hV hΛ he hG hL hLa hord
  have : Representation.IsIrreducible (k := ℂ) (V := Fin n → ℂ)
      ((Matrix.toLinAlgEquiv' (n := Fin n) (R := ℂ)).toMonoidHom.comp
        ((Units.coeHom _).comp ((Matrix.GeneralLinearGroup.map ι).comp ρ))) := hirr
  exact span_range_eq_top_of_map ι ρ ((Matrix.GeneralLinearGroup.map ι).comp ρ) (fun g => rfl)

/-- **The glue is unique, from the simple pole** (`RH.GeneralGLn.glue_unique` with its hypothesis `hirr` supplied): a second
continuous representation with the same Frobenius traces is conjugate to `ρ`. -/
theorem glue_unique_of_order [NeZero n] (ι : PadicAlgCl ℓ →+* ℂ) {a : ℕ → ℚ}
    {ρ₁ ρ₂ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)} {S₁ S₂ : Finset ℕ}
    (h₁ : Continuous fun σ => (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (h₂ : Continuous fun σ => (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (t₁ : ∀ p, p.Prime → p ∉ S₁ → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (t₂ : ∀ p, p.Prime → p ∉ S₂ → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (hV : IsPure (standard ℚ) ℓ E w (complexRealization ι ρ₁))
    {Λ : FPlace ℚ → Multiset ℂ} (hΛ : Log.Valid FPlace.q Λ w)
    (he : ∀ᶠ v in cofinite,
      (Λ v).sum = (((complexRealization ι ρ₁).adj ℓ w).tprod (complexRealization ι ρ₁)).char v.arithFrob)
    {L G : ℂ → ℂ} (hG : ∀ s : ℂ, (w : ℝ) + 1/2 < s.re → AnalyticAt ℂ G s ∧ G s ≠ 0)
    (hL : ∀ s : ℂ, (w : ℝ) + 1 < s.re → HasProd (fun v => Log.factor (FPlace.q v) (Λ v) s) (L s / G s))
    (hLa : ∀ s : ℂ, (w : ℝ) + 1/2 < s.re → s ≠ poleAt w → AnalyticAt ℂ L s)
    (hord : (-1 : WithTop ℤ) ≤ meromorphicOrderAt L (poleAt w)) :
    ∃ P : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ), ∀ σ, ρ₂ σ = P * ρ₁ σ * P⁻¹ :=
  RH.GeneralGLn.glue_unique h₁ h₂ t₁ t₂ (span_range_eq_top_of_order ι hV hΛ he hG hL hLa hord)

/-- **Every Euler factor is determined, from the simple pole** (`RH.GeneralGLn.euler_factor_determined` with `hirr` supplied). -/
theorem euler_factor_determined_of_order [NeZero n] (ι : PadicAlgCl ℓ →+* ℂ) {a : ℕ → ℚ}
    {ρ₁ ρ₂ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)} {S₁ S₂ : Finset ℕ}
    (h₁ : Continuous fun σ => (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (h₂ : Continuous fun σ => (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (t₁ : ∀ p, p.Prime → p ∉ S₁ → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (t₂ : ∀ p, p.Prime → p ∉ S₂ → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (hV : IsPure (standard ℚ) ℓ E w (complexRealization ι ρ₁))
    {Λ : FPlace ℚ → Multiset ℂ} (hΛ : Log.Valid FPlace.q Λ w)
    (he : ∀ᶠ v in cofinite,
      (Λ v).sum = (((complexRealization ι ρ₁).adj ℓ w).tprod (complexRealization ι ρ₁)).char v.arithFrob)
    {L G : ℂ → ℂ} (hG : ∀ s : ℂ, (w : ℝ) + 1/2 < s.re → AnalyticAt ℂ G s ∧ G s ≠ 0)
    (hL : ∀ s : ℂ, (w : ℝ) + 1 < s.re → HasProd (fun v => Log.factor (FPlace.q v) (Λ v) s) (L s / G s))
    (hLa : ∀ s : ℂ, (w : ℝ) + 1/2 < s.re → s ≠ poleAt w → AnalyticAt ℂ L s)
    (hord : (-1 : WithTop ℤ) ≤ meromorphicOrderAt L (poleAt w)) (σ : Field.absoluteGaloisGroup ℚ) :
    (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).charpolyRev =
      (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).charpolyRev :=
  RH.GeneralGLn.euler_factor_determined h₁ h₂ t₁ t₂ (span_range_eq_top_of_order ι hV hΛ he hG hL hLa hord) σ

end GeneralGLn

end RH.GLnPolarized
