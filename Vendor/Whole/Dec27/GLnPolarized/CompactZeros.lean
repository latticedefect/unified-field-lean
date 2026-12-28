import Vendor.Whole.Dec27.GLnPolarized.CompactRoute

/-!
# The Riemann hypothesis for the Galois representations of definite unitary eigenforms

Tom, 2026-12-27: "Feed it in".

`CompactRoute.lean` gives OpenAI's purity for the representation `r` grh-compact attaches to an eigenform `f` on the
definite `U(N)` over a CM field (`isPure_of_unitary`), once the Hecke roots of `f` are pure, integral and in one number
field. `Join.lean` turns a pure realization with a functional equation into zeros on the line, and the simple pole of the
completed self-product into irreducibility, on OpenAI's pole theorem. Here the two are joined:

* `zeros_on_line_of_unitary`: every zero of the completed `L`-function of `r` off the pole is on `Re s = (w + 1)/2`;
* `rankinSelberg_zeros_on_line_of_unitary`: the same for `r ⊗ r'`, two eigenforms;
* `irred_of_unitary`: if the completed `L`-function of `r^∨(w) ⊗ r` has at most a simple pole at the edge, `r` is
  absolutely irreducible.

No local Langlands correspondence enters. The inputs are the Hecke-root conditions (Ramanujan for `f`), the trace field,
and the completed functions: their Euler data, analyticity and functional equation (JPSS, Cogdell), as in `Join.lean`.
-/

set_option autoImplicit false

noncomputable section

open Filter
open OAI.NumberTheory.BirchSwinnertonDyer OAI.NumberTheory.BirchSwinnertonDyer.BSD
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian (Galois)
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pole
open Formalism.ConjugateSelfDual (Qbar)
open RH.GLnPolarized RH.GLnPolarized.Alpoge

namespace RH.GLnPolarized.Compact

attribute [local instance high] instDecidableEqFin

variable {K : Type} [Field K] [EmbeddedNumberField K] [CMType K] [WeilData K] [Places K]
  {ℓ : Nat.Primes} [ThePrime (ℓ : ℕ)] [PadicIso (ℓ : ℕ)] [Algebra ℚ_[ℓ] ℂ]

/-- grh-compact's representation as OpenAI's `Rho`: the contragredient of `ι ∘ r` on `Galois K`. -/
abbrev unitaryRealization {N : ℕ} (r : GalRep (ℓ : ℕ) K (Fin N)) : Rho (Galois K) :=
  realization (PadicIso.ιℓ).symm (transport r)

/-- The realization of a representation of rank `N ≥ 1` is a nonzero space. -/
instance nontrivial_unitaryRealization {N : ℕ} [NeZero N] (r : GalRep (ℓ : ℕ) K (Fin N)) :
    Nontrivial (unitaryRealization r) := by
  unfold unitaryRealization realization
  infer_instance

/-- **The Riemann hypothesis for a definite unitary eigenform's Galois representation.** For `f` on the definite `U(N)`
over the CM field `K` with attached `r` (grh-compact), spherical at almost every place with Hecke roots pure of weight `w`,
integral and in `E'`, every zero of the completed `L`-function of `r` (Euler data `Λ`, analytic right of `w/2 + 1/2` off
the pole, with functional equation `L(s) = ε(s) Ld(w + 1 − s)`) off the pole is on the line `Re s = (w + 1)/2`. -/
theorem zeros_on_line_of_unitary {N : ℕ} [NeZero N] {P κ f} (hf : f ∈ (stdSpace ..).forms κ) (heig : IsEigenform f P)
    (r : GalRep (ℓ : ℕ) K (Fin N)) (hr : Attached P r)
    (hι : ∀ x : ℚ_[ℓ], algebraMap ℚ_[ℓ] ℂ x = (PadicIso.ιℓ).symm (algebraMap ℚ_[ℓ] (Qbar ℓ) x))
    (T : Submodule ℚ_[ℓ] (Qbar ℓ)) [FiniteDimensional ℚ_[ℓ] T]
    (hT : ∀ g, (r g : Matrix (Fin N) (Fin N) (Qbar ℓ)).trace ∈ T)
    (E' : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E'] (w : ℕ)
    (hsph : ∀ᶠ p : FinPlace K in cofinite, f ∈ levelSpace (rightRegular ℂ ..) (maxCompactAt (Fin N) p) 1 ∧
      ∃ hp Q, HasHeckePolyAt f p hp Q ∧ GoodRoots E' (FinPlace.q p) w Q)
    {Λ Λd : FPlace K → Multiset ℂ} (hΛ : Log.Valid FPlace.q Λ ((w : ℝ) / 2))
    (hΛd : Log.Valid FPlace.q Λd ((w : ℝ) / 2))
    (hEu : ∀ᶠ v in cofinite, (Λ v).sum = (unitaryRealization r).char v.arithFrob)
    (hEud : ∀ᶠ v in cofinite, (Λd v).sum = ((unitaryRealization r).adj ℓ w).char v.arithFrob)
    {Lf Ld G Gd ε : ℂ → ℂ}
    (hG : ∀ s : ℂ, (w : ℝ) / 2 + 1/2 < s.re → AnalyticAt ℂ G s ∧ G s ≠ 0)
    (hGd : ∀ s : ℂ, (w : ℝ) / 2 + 1/2 < s.re → AnalyticAt ℂ Gd s ∧ Gd s ≠ 0)
    (hL : ∀ s : ℂ, (w : ℝ) / 2 + 1 < s.re →
      HasProd (fun v => Log.factor (FPlace.q v) (Λ v) s) (Lf s / G s))
    (hLd : ∀ s : ℂ, (w : ℝ) / 2 + 1 < s.re →
      HasProd (fun v => Log.factor (FPlace.q v) (Λd v) s) (Ld s / Gd s))
    (hLa : ∀ s : ℂ, (w : ℝ) / 2 + 1/2 < s.re → s ≠ poleAt ((w : ℝ) / 2) → AnalyticAt ℂ Lf s)
    (hLda : ∀ s : ℂ, (w : ℝ) / 2 + 1/2 < s.re → s ≠ poleAt ((w : ℝ) / 2) → AnalyticAt ℂ Ld s)
    (hfun : ∀ s : ℂ, Lf s = ε s * Ld (w + 1 - s)) (hε : ∀ s : ℂ, ε s ≠ 0)
    {s : ℂ} (hs : s ≠ poleAt ((w : ℝ) / 2)) (hs' : s ≠ w + 1 - poleAt ((w : ℝ) / 2)) (h0 : Lf s = 0) :
    s.re = (w + 1) / 2 :=
  zeros_on_line_of_pure (isPure_of_unitary hf heig r hr hι T hT E' w hsph) hΛ hΛd hEu hEud hG hGd hL hLd hLa hLda
    hfun hε hs hs' h0

/-- **Rankin–Selberg for two definite unitary eigenforms.** The completed `L`-function of `r ⊗ r'` has every zero off the
pole on the line `Re s = (w + w' + 1)/2`. -/
theorem rankinSelberg_zeros_on_line_of_unitary {N N' : ℕ} [NeZero N] [NeZero N']
    {P κ f} (hf : f ∈ (stdSpace ..).forms κ) (heig : IsEigenform f P)
    (r : GalRep (ℓ : ℕ) K (Fin N)) (hr : Attached P r)
    {P' κ' f'} (hf' : f' ∈ (stdSpace ..).forms κ') (heig' : IsEigenform f' P')
    (r' : GalRep (ℓ : ℕ) K (Fin N')) (hr' : Attached P' r')
    (hι : ∀ x : ℚ_[ℓ], algebraMap ℚ_[ℓ] ℂ x = (PadicIso.ιℓ).symm (algebraMap ℚ_[ℓ] (Qbar ℓ) x))
    (T T' : Submodule ℚ_[ℓ] (Qbar ℓ)) [FiniteDimensional ℚ_[ℓ] T] [FiniteDimensional ℚ_[ℓ] T']
    (hT : ∀ g, (r g : Matrix (Fin N) (Fin N) (Qbar ℓ)).trace ∈ T)
    (hT' : ∀ g, (r' g : Matrix (Fin N') (Fin N') (Qbar ℓ)).trace ∈ T')
    (E E' : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] [FiniteDimensional ℚ E'] (w w' : ℕ)
    (hsph : ∀ᶠ p : FinPlace K in cofinite, f ∈ levelSpace (rightRegular ℂ ..) (maxCompactAt (Fin N) p) 1 ∧
      ∃ hp Q, HasHeckePolyAt f p hp Q ∧ GoodRoots E (FinPlace.q p) w Q)
    (hsph' : ∀ᶠ p : FinPlace K in cofinite, f' ∈ levelSpace (rightRegular ℂ ..) (maxCompactAt (Fin N') p) 1 ∧
      ∃ hp Q, HasHeckePolyAt f' p hp Q ∧ GoodRoots E' (FinPlace.q p) w' Q)
    {Λ Λd : FPlace K → Multiset ℂ} (hΛ : Log.Valid FPlace.q Λ (((w + w' : ℕ) : ℝ) / 2))
    (hΛd : Log.Valid FPlace.q Λd (((w + w' : ℕ) : ℝ) / 2))
    (hEu : ∀ᶠ v in cofinite, (Λ v).sum = ((unitaryRealization r).tprod (unitaryRealization r')).char v.arithFrob)
    (hEud : ∀ᶠ v in cofinite,
      (Λd v).sum = (((unitaryRealization r).tprod (unitaryRealization r')).adj ℓ (w + w')).char v.arithFrob)
    {Lf Ld G Gd ε : ℂ → ℂ}
    (hG : ∀ s : ℂ, ((w + w' : ℕ) : ℝ) / 2 + 1/2 < s.re → AnalyticAt ℂ G s ∧ G s ≠ 0)
    (hGd : ∀ s : ℂ, ((w + w' : ℕ) : ℝ) / 2 + 1/2 < s.re → AnalyticAt ℂ Gd s ∧ Gd s ≠ 0)
    (hL : ∀ s : ℂ, ((w + w' : ℕ) : ℝ) / 2 + 1 < s.re →
      HasProd (fun v => Log.factor (FPlace.q v) (Λ v) s) (Lf s / G s))
    (hLd : ∀ s : ℂ, ((w + w' : ℕ) : ℝ) / 2 + 1 < s.re →
      HasProd (fun v => Log.factor (FPlace.q v) (Λd v) s) (Ld s / Gd s))
    (hLa : ∀ s : ℂ, ((w + w' : ℕ) : ℝ) / 2 + 1/2 < s.re → s ≠ poleAt (((w + w' : ℕ) : ℝ) / 2) →
      AnalyticAt ℂ Lf s)
    (hLda : ∀ s : ℂ, ((w + w' : ℕ) : ℝ) / 2 + 1/2 < s.re → s ≠ poleAt (((w + w' : ℕ) : ℝ) / 2) →
      AnalyticAt ℂ Ld s)
    (hfun : ∀ s : ℂ, Lf s = ε s * Ld ((w + w' : ℕ) + 1 - s)) (hε : ∀ s : ℂ, ε s ≠ 0)
    {s : ℂ} (hs : s ≠ poleAt (((w + w' : ℕ) : ℝ) / 2))
    (hs' : s ≠ ((w + w' : ℕ) : ℂ) + 1 - poleAt (((w + w' : ℕ) : ℝ) / 2)) (h0 : Lf s = 0) :
    s.re = ((w + w' : ℕ) + 1) / 2 :=
  rankinSelberg_zeros_on_line (isPure_of_unitary hf heig r hr hι T hT E w hsph)
    (isPure_of_unitary hf' heig' r' hr' hι T' hT' E' w' hsph') hΛ hΛd hEu hEud hG hGd hL hLd hLa hLda hfun hε hs hs' h0

/-- **Absolute irreducibility for a definite unitary eigenform's Galois representation**: if the completed `L`-function of
`r^∨(w) ⊗ r` has at most a simple pole at the edge, `r` (read on `Galois K`) is absolutely irreducible. -/
theorem irred_of_unitary {N : ℕ} [NeZero N] {P κ f} (hf : f ∈ (stdSpace ..).forms κ) (heig : IsEigenform f P)
    (r : GalRep (ℓ : ℕ) K (Fin N)) (hr : Attached P r)
    (hι : ∀ x : ℚ_[ℓ], algebraMap ℚ_[ℓ] ℂ x = (PadicIso.ιℓ).symm (algebraMap ℚ_[ℓ] (Qbar ℓ) x))
    (T : Submodule ℚ_[ℓ] (Qbar ℓ)) [FiniteDimensional ℚ_[ℓ] T]
    (hT : ∀ g, (r g : Matrix (Fin N) (Fin N) (Qbar ℓ)).trace ∈ T)
    (E' : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E'] (w : ℕ)
    (hsph : ∀ᶠ p : FinPlace K in cofinite, f ∈ levelSpace (rightRegular ℂ ..) (maxCompactAt (Fin N) p) 1 ∧
      ∃ hp Q, HasHeckePolyAt f p hp Q ∧ GoodRoots E' (FinPlace.q p) w Q)
    {Λ : FPlace K → Multiset ℂ} (hΛ : Log.Valid FPlace.q Λ w)
    (hEu : ∀ᶠ v in cofinite,
      (Λ v).sum = (((unitaryRealization r).adj ℓ w).tprod (unitaryRealization r)).char v.arithFrob)
    {Lf G : ℂ → ℂ} (hG : ∀ s : ℂ, (w : ℝ) + 1/2 < s.re → AnalyticAt ℂ G s ∧ G s ≠ 0)
    (hL : ∀ s : ℂ, (w : ℝ) + 1 < s.re → HasProd (fun v => Log.factor (FPlace.q v) (Λ v) s) (Lf s / G s))
    (hLa : ∀ s : ℂ, (w : ℝ) + 1/2 < s.re → s ≠ poleAt w → AnalyticAt ℂ Lf s)
    (hord : (-1 : WithTop ℤ) ≤ meromorphicOrderAt Lf (poleAt w)) : (unitaryRealization r).Irred :=
  irred_of_order (isPure_of_unitary hf heig r hr hι T hT E' w hsph) hΛ hEu hG hL hLa hord

end RH.GLnPolarized.Compact
