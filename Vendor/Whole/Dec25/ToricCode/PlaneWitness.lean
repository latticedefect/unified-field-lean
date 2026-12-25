import Vendor.Whole.Dec25.ToricCode.PlaneAmplitude
import Vendor.Whole.Dec25.ToricCode.FluxArea

/-!
# The witness: a wrapped plane with flux 1 contributes, with odd wrapped flux and exactly `L²` odd faces

`RH.ToricCode.FluxArea` shows that a contributing `SU(2)` flux pattern with wrapped flux has at least `L²` faces of odd
flux, and that the electric flux weight `fluxZ / boxZ` is a sum over such patterns. It left one thing open: that such a
pattern exists. `RH.ToricCode.fluxAmp_plane` (`PlaneAmplitude`) gives the amplitude of the pattern `planeFlux q y a` with
flux `a` on every face of a wrapped plane, `1/(a + 1)^{L²}`. This file joins the two and reads the result against the
tree's 2D torus.

* `planeFlux q y a`, `wrap_planeFlux`: the pattern, and its wrapped flux modulo 2: `a` through its own pair of directions,
  zero through the other five (`RH.CubeGlue.wrap_plane`).
* `card_odd_planeFlux`: for odd `a` it has exactly `L²` faces of odd flux (`planeWord_weight`).
* **`exists_contributing_odd_wrap`**: a pattern with nonzero amplitude and odd wrapped flux through the directions `0, 1`
  exists, and it has exactly `L²` faces of odd flux. So `sq_le_card_odd` is not vacuous and its bound `L²` is attained,
  and the sum in `fluxZ_eq_oddWrap_area` has a term.
* **`planeFlux_term`**: the term of the 4D flux sum `RH.CubeGlue.flux_sum` at the plane with flux `a` is `κ_a(β)^{L²}`.
  The `(a + 1)^{L²}` of the faces' dimensions cancels the plane's amplitude, and the faces off the plane carry `κ_0 = 1`
  (`kappa_zero`). `planeFlux_term_pos`: for `β > 0` it is positive (`RH.MigdalJoin.kappa_eq_decayRatio`,
  `RH.WilsonBessel.decayRatio_pos`).
* **`hasSum_planeFlux_twisted`**: Migdal's twisted sum on a wrapped plane, `RH.TwoDTransfer.plane_migdal_twisted`, is the
  sum over the patterns of constant flux on that plane of the 4D flux sum's own terms, each with the sign `(−1)^a` of its
  wrapped flux.

What it is and is not. It names one term of the numerator of `RH.CentreFlux.fluxZ_eq_oddWrap` and shows it is positive.
It does not bound that numerator, which also has terms from patterns off one plane, and those are not signed here. In two
dimensions, where the plane is the whole lattice, the bound on the odd part is `RH.PenroseProcess`'s
`torus_stiffness_le_tension`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open StatementsV3 RH.CubeGlue YMCentre.Toy2D
open YMIRBasin.ConcreteHaar (negOne)

variable {L : ℕ} [NeZero L]

/-! ## The pattern -/

/-- The flux pattern with flux `a` on every face of the plane through `y` in the directions `q`, and none elsewhere. -/
def planeFlux (q : Pair) (y : LatticeSite L) (a : ℕ) : Face L → ℕ := fun p =>
  if planeWord ℤ q y p = 1 then a else 0

/-- The amplitude of the pattern: `RH.ToricCode.fluxAmp_plane`. -/
theorem fluxAmp_planeFlux (q : Pair) (y : LatticeSite L) (a : ℕ) :
    fluxAmp (planeFlux q y a) = 1 / ((a : ℝ) + 1) ^ (L ^ 2) := fluxAmp_plane q y a

omit [NeZero L] in
/-- Modulo 2 the pattern is `a` times the wrapped plane of the lattice code. -/
theorem planeFlux_cast (q : Pair) (y : LatticeSite L) (a : ℕ) :
    (fun p => ((planeFlux q y a p : ℕ) : ZMod 2)) = (a : ZMod 2) • planeWord (ZMod 2) q y := by
  funext p
  by_cases h : p.2 = q ∧ ∀ i, i ≠ q.1.1 → i ≠ q.1.2 → p.1 i = y i
  · simp [planeFlux, planeWord, h]
  · simp [planeFlux, planeWord, h]

/-- **The wrapped flux of the pattern**, modulo 2: `a` through its own pair of directions, zero through the others. -/
theorem wrap_planeFlux (q r : Pair) (y : LatticeSite L) (a : ℕ) :
    wrap q (fun p => ((planeFlux r y a p : ℕ) : ZMod 2)) = if q = r then (a : ZMod 2) else 0 := by
  rw [planeFlux_cast, map_smul, wrap_plane]
  split_ifs <;> simp

/-- A wrapped plane has `L²` faces. -/
theorem card_plane_faces (q : Pair) (y : LatticeSite L) :
    (Finset.univ.filter fun p : Face L => planeWord ℤ q y p = 1).card = L ^ 2 := by
  rw [← planeWord_weight (R := ℤ) q y]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold planeWord
  split_ifs <;> simp

/-- For odd `a` the pattern has exactly `L²` faces of odd flux. -/
theorem card_odd_planeFlux {a : ℕ} (ha : Odd a) (q : Pair) (y : LatticeSite L) :
    (Finset.univ.filter fun p => Odd (planeFlux q y a p)).card = L ^ 2 := by
  rw [← card_plane_faces q y]
  refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
  by_cases h : planeWord ℤ q y p = 1
  · simp [planeFlux, h, ha]
  · have h0 : ¬Odd (0 : ℕ) := by decide
    simp [planeFlux, h, h0]

/-! ## The witness -/

/-- **A contributing pattern with odd wrapped flux exists, with exactly `L²` faces of odd flux**: the wrapped plane
through the origin in the directions `0, 1` with flux `1` on every face. So the bound of `sq_le_card_odd` is attained
and the sum of `fluxZ_eq_oddWrap_area` has a term. -/
theorem exists_contributing_odd_wrap :
    ∃ k : Face L → ℕ, fluxAmp k ≠ 0 ∧ wrap ⟨(0, 1), by decide⟩ (fun p => (k p : ZMod 2)) = 1 ∧
      (Finset.univ.filter fun p => Odd (k p)).card = L ^ 2 := by
  refine ⟨planeFlux ⟨(0, 1), by decide⟩ 0 1, ?_, ?_, card_odd_planeFlux odd_one _ _⟩
  · rw [fluxAmp_planeFlux]; positivity
  · rw [wrap_planeFlux, if_pos rfl]; simp

/-! ## The plane's term of the flux sum is Migdal's term -/

/-- **The term of the 4D flux sum at a wrapped plane with flux `a` is `κ_a(β)^{L²}`**, the `a`-th term of Migdal's sum
on the torus. -/
theorem planeFlux_term (q : Pair) (y : LatticeSite L) (a : ℕ) (β : ℝ) :
    (∏ p, (((planeFlux q y a p : ℕ) : ℝ) + 1) * kappa β (planeFlux q y a p)) * fluxAmp (planeFlux q y a)
      = kappa β a ^ (L ^ 2) := by
  have h1 : ∏ p ∈ Finset.univ.filter (fun p : Face L => planeWord ℤ q y p = 1),
      (((planeFlux q y a p : ℕ) : ℝ) + 1) * kappa β (planeFlux q y a p) = (((a : ℝ) + 1) * kappa β a) ^ (L ^ 2) := by
    rw [Finset.prod_congr rfl (g := fun _ => ((a : ℝ) + 1) * kappa β a) (fun p hp => by
      simp only [planeFlux, if_pos (Finset.mem_filter.1 hp).2]), Finset.prod_const, card_plane_faces]
  have h0 : ∏ p ∈ Finset.univ.filter (fun p : Face L => ¬planeWord ℤ q y p = 1),
      (((planeFlux q y a p : ℕ) : ℝ) + 1) * kappa β (planeFlux q y a p) = 1 :=
    Finset.prod_eq_one fun p hp => by
      simp only [planeFlux, if_neg (Finset.mem_filter.1 hp).2, Nat.cast_zero, zero_add, one_mul, kappa_zero]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : Face L => planeWord ℤ q y p = 1), h1, h0, mul_one,
    fluxAmp_planeFlux, mul_pow]
  have h : ((a : ℝ) + 1) ^ (L ^ 2) ≠ 0 := by positivity
  field_simp

/-- For `β > 0` that term is positive. -/
theorem planeFlux_term_pos (q : Pair) (y : LatticeSite L) (a : ℕ) {β : ℝ} (hβ : 0 < β) :
    0 < (∏ p, (((planeFlux q y a p : ℕ) : ℝ) + 1) * kappa β (planeFlux q y a p)) * fluxAmp (planeFlux q y a) := by
  rw [planeFlux_term, RH.MigdalJoin.kappa_eq_decayRatio hβ]
  exact pow_pos (RH.WilsonBessel.decayRatio_pos a (half_pos hβ)) _

/-- **Migdal's twisted sum on a wrapped plane is the sum of the flux sum's terms at the plane's constant patterns**, each
with the sign `(−1)^a` of its wrapped flux: `RH.TwoDTransfer.plane_migdal_twisted`, term by term. -/
theorem hasSum_planeFlux_twisted (q : Pair) (y : LatticeSite L) {β : ℝ} (hβ : 0 < β) :
    HasSum (fun a : ℕ => (-1 : ℝ) ^ a *
        ((∏ p, (((planeFlux q y a p : ℕ) : ℝ) + 1) * kappa β (planeFlux q y a p)) * fluxAmp (planeFlux q y a)))
      ((∫ U, ∏ p ∈ Finset.univ.filter (fun p : Face L => planeWord ℤ q y p = 1),
        plaqWeight β ((if p = (y, q) then negOne ^ (1 : ZMod 2).val else 1) * hol U p) ∂latticeHaar 2 L) /
          Zβ β ^ (L * L)) := by
  have e : (fun a : ℕ => (-1 : ℝ) ^ a *
      ((∏ p, (((planeFlux q y a p : ℕ) : ℝ) + 1) * kappa β (planeFlux q y a p)) * fluxAmp (planeFlux q y a)))
      = fun k => (-1) ^ k * RH.ClassGaugeBridge.decayRatio k (β / 2) ^ (L * L) := by
    funext a
    rw [planeFlux_term, RH.MigdalJoin.kappa_eq_decayRatio hβ, sq]
  rw [e]
  exact RH.TwoDTransfer.plane_migdal_twisted q y hβ

end RH.ToricCode
