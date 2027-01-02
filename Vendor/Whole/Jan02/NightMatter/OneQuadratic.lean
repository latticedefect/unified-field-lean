import Vendor.Whole.Dec31.CarterHecke.CarterHecke
import Vendor.Whole.Dec18.TurokCmHartnollMp.HeckeHoles
import Vendor.Whole.Nov17.YmGapNewer.ErgoHecke
import Vendor.Whole.Dec29.WeilHodge.PowerSums
import Vendor.Whole.Dec29.GLnWaves.Statement
import Vendor.Whole.Dec30.OneRule.Rule
import Vendor.Whole.Dec14.LucasDiophantine.LucasDiophantine
import Definitions.Def_U64_KerrOrbits

/-!
# The one quadratic, under its names

Frobenius adds and multiplies: `α + β = λ`, `αβ = q`, two roots of `X² − λX + q`. The tree defines this quadratic in several folders. Here each is joined to the next.

**The line with content.** **`frobenius_is_horizon`**: for whole `a` and `q ≥ 0`, a complex number `z` is a root of the tree's Frobenius quadratic (`RH.WeilHodge.frobRoots a q`) exactly when `z/2` is a horizon, real or complex, of Kerr's hole with the mass `a/4` and the spin `√q/2`.
**`curve_horizons`**: so the two Frobenius roots of an elliptic curve over a finite field are twice the two horizons of its hole, and both have the size of its spin (Hasse). `real_horizon_iff` is the same on the real line, for `RH.HeckeHoles.kerrDelta`.

**The others are the definitions, compared:** `del_eq`, `kerrHorizon_eq`, `ergo_eq` (the same formula); `flip_eq` (the hole of the codes is the hole of the step at 2); `kerrDelta_heckeQ`, `ergo_heckeQ`; `heckeQ_eval`; `frobRoots_two` (AxiomMath's side and constantterm/gln's side have the same two roots); `seq_lucas`.

**Joined before this file**, and not repeated: `RH.CarterHecke.del_hole` (`Del` and `heckeQ`); `RH.OneFrobenius.hole_kerrDelta_complex`, `state_frobenius` (`kerrDelta` and the Hodge model's `holeShape`); `ErgoHecke.codes_hole` (the numbers of the two `horizon`s); `RH.InversionPath.rung_horizons_kerrDelta`
(the horizons of a rung are roots of `kerrDelta`); `RH.SpectralShtuka.conj_inv_iff_kerrDelta_nonneg` (conjugation inverts `α/β` exactly when `kerrDelta` is nowhere negative); `RH.FabricEntropy.complex_horizon` and `RH.HeckeHoles.tempered_horizon` (for `a² ≤ 4q`, the root `√q e^{iθ}` halved is a complex horizon: one direction of `frobenius_is_horizon`, without the multiset);
`RH.HorizonHecke.horizon_is_hecke_factor` (the same for the hole in anti-de Sitter space, in every dimension).

**Triviality check.** All of it is substitution. It is here so that a theorem about one of these can be used for the others by name.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightMatter.OneQuadratic

open Real RH.HeckeHoles RH.GravityLaw.Horizon RH.CarterHecke RH.WeilHodge

/-! ## Frobenius is the horizons -/

theorem mem_frobRoots_iff (a q : ℤ) (z : ℂ) : z ∈ frobRoots a q ↔ z ^ 2 - (a : ℂ) * z + (q : ℂ) = 0 := by
  refine ⟨frobRoots_isRoot, fun h => ?_⟩
  obtain ⟨α, β, hs, hm⟩ := RH.CurveZeta.exists_roots a q
  rw [frobRoots_eq hs hm, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
  have e : (z - α) * (z - β) = 0 := by linear_combination h - z * hs + hm
  rcases mul_eq_zero.1 e with h1 | h1
  · exact Or.inl (sub_eq_zero.1 h1)
  · exact Or.inr (sub_eq_zero.1 h1)

/-- **A Frobenius root is twice a horizon**: `z` is a root of `x² − ax + q` exactly when `z/2` solves the horizon equation `r² − 2Mr + s² = 0` of the hole with the mass `M = a/4` and the spin `s = √q/2`. -/
theorem frobenius_is_horizon (a : ℤ) {q : ℤ} (hq : 0 ≤ q) (z : ℂ) :
    z ∈ frobRoots a q ↔ (z / 2) ^ 2 - 2 * (((a : ℝ) / 4 : ℝ) : ℂ) * (z / 2) + ((√(q : ℝ) / 2 : ℝ) : ℂ) ^ 2 = 0 := by
  have s : ((√(q : ℝ) : ℝ) : ℂ) ^ 2 = (q : ℂ) := by
    rw [← Complex.ofReal_pow, sq_sqrt (by exact_mod_cast hq)]; simp
  rw [mem_frobRoots_iff]
  push_cast
  constructor <;> intro h
  · linear_combination (1 / 4 : ℂ) * h + (1 / 4 : ℂ) * s
  · linear_combination 4 * h - s

/-- On the real line: `r` is a horizon exactly when `2r` is a Frobenius root. -/
theorem real_horizon_iff (a : ℤ) {q : ℤ} (hq : 0 ≤ q) (r : ℝ) : kerrDelta ((a : ℝ) / 4) (√(q : ℝ) / 2) r = 0 ↔ ((2 * r : ℝ) : ℂ) ∈ frobRoots a q := by
  rw [kerrDelta_hole_eq_zero_iff (by exact_mod_cast hq), mem_frobRoots_iff]
  constructor <;> intro h
  · have := congrArg (fun x : ℝ => (x : ℂ)) h
    push_cast at this ⊢
    exact this
  · exact_mod_cast h

/-- **The hole of a curve**: each Frobenius root of an elliptic curve over a field of `q` elements is twice a horizon of the hole with the mass `a/4` and the spin `√q/2`, and that horizon has the size of the spin. -/
theorem curve_horizons {k : Type} [Field k] [Finite k] (W : WeierstrassCurve k) [W.IsElliptic] {z : ℂ} (hz : z ∈ curveRoots W) :
    (z / 2) ^ 2 - 2 * (((W.traceOfFrobenius : ℝ) / 4 : ℝ) : ℂ) * (z / 2) + ((√(Nat.card k : ℝ) / 2 : ℝ) : ℂ) ^ 2 = 0 ∧ ‖z / 2‖ = √(Nat.card k : ℝ) / 2 := by
  refine ⟨?_, by rw [norm_div, curveRoots_norm W hz]; norm_num⟩
  have h := (frobenius_is_horizon W.traceOfFrobenius (q := (Nat.card k : ℤ)) (Int.natCast_nonneg _) z).1 hz
  simpa using h

/-! ## The definitions, compared -/

/-- The horizon function of the metric field is that of the Hecke holes. -/
theorem del_eq (M a r : ℝ) : Del M a r = kerrDelta M a r := rfl

/-- The horizon function of the orbits is that of the Hecke holes. -/
theorem kerrHorizon_eq (M a r : ℝ) : YangMills.KerrOrbits.kerrHorizon M (a ^ 2) r = kerrDelta M a r := rfl

/-- The hole of the step at `q`. -/
theorem ergo_eq (q r : ℝ) : ErgoHecke.horizon q r = kerrDelta (ErgoHecke.mass q) (ErgoHecke.spin q) r := rfl

/-- **The hole of the codes is the hole of the step at 2.** -/
theorem flip_eq (r : ℝ) : YangMills.HorizonFlip.horizon r = ErgoHecke.horizon 2 r := by
  obtain ⟨hm, hs, -, -⟩ := ErgoHecke.codes_hole
  rw [YangMills.HorizonFlip.horizon, ErgoHecke.horizon, hm, hs]

/-- Hecke's quadratic at `2r`, divided by 4, is the horizon function of the hole of a step. -/
theorem kerrDelta_heckeQ {q : ℝ} (hq : 0 ≤ q) (lam r : ℝ) : kerrDelta (lam / 4) (√q / 2) r = heckeQ lam q (2 * r) / 4 :=
  (del_eq _ _ _).symm.trans (del_hole lam q r hq)

/-- The vacuum's: `λ = q + 1`. -/
theorem ergo_heckeQ {q : ℝ} (hq : 0 ≤ q) (r : ℝ) : ErgoHecke.horizon q r = heckeQ (q + 1) q (2 * r) / 4 :=
  (ergo_eq q r).trans (kerrDelta_heckeQ hq (q + 1) r)

/-- Hecke's quadratic is the Frobenius polynomial, read at a real number. -/
theorem heckeQ_eval (a q : ℤ) (X : ℝ) : ((heckeQ a q X : ℝ) : ℂ) = (frobPoly a q).eval (X : ℂ) := by
  simp [heckeQ, frobPoly]

/-- **The two roots of the curve's side are the two roots of the `GL₂` side.** -/
theorem frobRoots_two (a q : ℤ) : frobRoots a q = RH.GLnWaves.two (a : ℂ) (q : ℂ) := rfl

/-- The sequence of `RH.OneRule` is the Lucas sequence. -/
theorem seq_lucas {R : Type*} [CommRing R] (P Q : R) : ∀ n : ℕ, RH.OneRule.seq P Q n = RH.LucasDiophantine.lucasU P Q n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by rw [RH.OneRule.seq, RH.LucasDiophantine.lucasU_add_two, seq_lucas P Q (n + 1), seq_lucas P Q n]

end RH.NightMatter.OneQuadratic

end

#print axioms RH.NightMatter.OneQuadratic.frobenius_is_horizon
#print axioms RH.NightMatter.OneQuadratic.real_horizon_iff
#print axioms RH.NightMatter.OneQuadratic.curve_horizons
#print axioms RH.NightMatter.OneQuadratic.flip_eq
#print axioms RH.NightMatter.OneQuadratic.ergo_heckeQ
#print axioms RH.NightMatter.OneQuadratic.heckeQ_eval
#print axioms RH.NightMatter.OneQuadratic.frobRoots_two
#print axioms RH.NightMatter.OneQuadratic.seq_lucas
