import Vendor.Whole.Dec25.NumberFieldAbc.Saving

/-!
# One-target data in elementary terms

`NFDataD P ε F` is `NFData P ε F` with OpenAI's gauge conditions replaced by elementary ones:

* the size bound only at the archimedean places (`upper_inf`); at the finite places it holds because the probes are
  integral (`upper_of_inf`);
* the saving at the target given by three pairwise coprime divisors `δ l ∈ 𝓞 F` of the three probe blocks, a bound
  `exp (a w)` on a chosen block at each archimedean place `w`, and the archimedean balance
  `∑_w (mult w / [F : ℚ]) (a w − ∑_l log |δ l|_w) ≤ − ζ T H` (`saves_of_divisors`).

`NFDataD.toNFData` converts.
-/

set_option autoImplicit false

noncomputable section

open Real NumberField Module
open OAI.NumberTheory.ABC.Effective
open OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge

namespace RH.NumberFieldAbc

/-- One-target data over `F` from a form over `𝓞 F`, in elementary terms. -/
structure NFDataD (P : Params) (ε : ℝ) (F : Type) [Field F] [NumberField F] where
  σ : Type
  [σFin : Fintype σ]
  [σDec : DecidableEq σ]
  [σNe : Nonempty σ]
  E : ℕ
  G : FormR (𝓞 F) σ E
  rs : G.Row ε P.T (Jof P) → 𝓞 F
  rs_ne : ∀ r, rs r ≠ 0
  z : P.Label → σ → ℤ
  label : ∀ i, G.IsLabel (z i)
  axis_bound : Fintype.card σ ≤ P.Q
  z_none (x : σ) : |(z none x : ℝ)| ≤ exp (2 * P.H / P.k)
  z_some (ℓ : P.primes) (x : σ) : |(z (some ℓ) x : ℝ)| ≤ exp (P.X ^ 5)
  z_congr (ℓ : P.primes) (x : σ) : (ℓ.val : ℤ) ^ P.s ∣ z none x - z (some ℓ) x
  row : log (Fintype.card (G.Row ε P.T (Jof P))) ≤ P.X ^ 5
  col : log (Fintype.card (Mon σ (Jof P))) ≤ P.X ^ 5
  aspect : log (Fintype.card (G.Row ε P.T (Jof P))) ≤
    P.σ.n + log (Fintype.card (Mon σ (Jof P)))
  /-- Size of every probe entry at every archimedean place. -/
  upper_inf : ∀ (i : P.Label) (l : Fin 3) (w : InfinitePlace F) (r : G.Row ε P.T (Jof P))
    (c : Mon σ (Jof P)),
    w (((Matrix.diagonal rs * G.S ε P.T (Jof P) (z i) l) r c : 𝓞 F) : F) ≤ exp (3 * P.height i)
  /-- Divisors of the three target blocks. -/
  δ : Fin 3 → 𝓞 F
  δ_ne : ∀ l, δ l ≠ 0
  δ_coprime : Pairwise fun i j => IsCoprime (δ i) (δ j)
  δ_dvd : ∀ l r c, δ l ∣ (Matrix.diagonal rs * G.S ε P.T (Jof P) (z none) l) r c
  /-- Archimedean bounds on a chosen target block at each archimedean place. -/
  a : InfinitePlace F → ℝ
  choice : InfinitePlace F → Fin 3
  arch : ∀ w r c,
    w (((Matrix.diagonal rs * G.S ε P.T (Jof P) (z none) (choice w)) r c : 𝓞 F) : F) ≤ exp (a w)
  /-- The archimedean balance. -/
  balance : ∑ w, ((w.mult : ℝ) / finrank ℚ F) * (a w - ∑ l, log (w ((δ l : 𝓞 F) : F))) ≤
    -P.σ.zeta * P.height none

attribute [instance] NFDataD.σFin NFDataD.σDec NFDataD.σNe

/-- A bound at the archimedean places is a bound at every place, for integral entries. -/
theorem upper_of_inf {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {b : ℝ}
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ exp b) (v : Place F) :
    v.abv (x : F) ≤ exp (Gauge.arch v b) := by
  cases v with
  | inf w =>
    rw [arch_eq (v := Place.inf w) rfl, Place.abv_inf]
    exact h w
  | fin z =>
    rw [arch_eq_zero (v := Place.fin z) (Place.not_isInf_fin z), exp_zero, Place.abv_fin]
    exact z.abv_le_one x

/-- Elementary data give `NFData`. -/
def NFDataD.toNFData {P : Params} {ε : ℝ} {F : Type} [Field F] [NumberField F] (D : NFDataD P ε F) :
    NFData P ε F where
  σ := D.σ
  E := D.E
  G := D.G
  rs := D.rs
  rs_ne := D.rs_ne
  z := D.z
  label := D.label
  axis_bound := D.axis_bound
  z_none := D.z_none
  z_some := D.z_some
  z_congr := D.z_congr
  row := D.row
  col := D.col
  aspect := D.aspect
  upper i l v r c :=
    upper_of_inf (fun w => D.upper_inf i l w r c) v
  saving := by
    obtain ⟨f, hf, hm, hv⟩ :=
      saves_of_divisors (fun l => Matrix.diagonal D.rs * D.G.S ε P.T (Jof P) (D.z none) l) D.δ
        D.δ_ne D.δ_coprime D.δ_dvd D.a D.choice D.arch (saving := P.σ.zeta * P.height none)
        (by rw [← neg_mul]; exact D.balance)
    exact ⟨f, hf, by rw [neg_mul]; exact hm, hv⟩

end RH.NumberFieldAbc
