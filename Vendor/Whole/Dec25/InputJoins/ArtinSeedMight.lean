import OAI.NumberTheory.RankCircuits.LT.Coda
import Vendor.Whole.Dec25.InputJoins.ArtinSeedRoots

/-!
# D5: OpenAI's Artin input to modularity, `XL.Seed.Might`

**What `XL.Seed.Might` states** (`Ports/OpenaiErh/OAI/NumberTheory/RankCircuits/XL/Seed/Might.lean:31`). For every
*tiara* `(r, R)`: `r` an adequate mod-3 representation of `G_ℚ = Gal(ℚ̄/ℚ)` with cyclotomic determinant, `R : G_ℚ →* GL₂(ℂ)`
with the same kernel as `r`, determinant `ω ∘ cycl₃` and unitary (the octahedral Artin lift of Langlands–Tunnell), for every
Dirichlet character `ν` mod `m > 0`, every organic Echo `E` whose prime-power coefficients are
`E (q, k) = ν(q)^k tr R(Frob_q)^k` for all but finitely many `q` (the log-derivative coefficients of `L(R ⊗ ν, s)`), and
every pair of entire functions `A, B` with `A = Λ(E) · B` on `Re s > 1`, `B ≠ 0` there, and the functional equation
`A · B̄ = μ Ā · B` (`Reflect E 1 N μ A B`): at every `s` with `Re s ≥ ½`, `A = f · B` near `s` with `f` analytic at `s`.
So the completed `L(R ⊗ ν, s)` is holomorphic on `Re s ≥ ½`, and by the functional equation everywhere.

**It is a theorem twice in OpenAI's tree, and so here.** `LT.might [XL.Seed.Cottage] : XL.Seed.Might`
(`LT/Might.lean:23`, Langlands–Tunnell: class field theory, the dihedral theta lifts, the converse theorem) and the cottage
`XL.Seed.cottage [Analytic.Lantern]` with `XL.Quasi.lantern` (scoped instances of `XL.Assembly`). `LT.modularity :
XL.Modularity` is `XL.Assembly.modularity_of_might LT.might` (`LT/Coda.lean`). Here: `might`, `modularity_of_seed`.
So the hypothesis `Seed.Might` of `modularity_of_might` (`XL/CommonFinal.lean:15`) is supplied by name, with
`#print axioms` below.

**Against Alpöge's `ArtinHolomorphy.Statement` at `K = ℚ`.** Alpöge's statement
(`Vendor/Whole/Dec13/AlpogeStatements/ArtinHolomorphy.lean`, proved as `RH.AlpogePortTargets.artinHolomorphy`) is about a
representation of a *finite* group `Gal(L/K)`, `L` a number field, irreducible and nontrivial, and every choice of Euler
factors `IsEulerFactor`: their product over all places on `Re s > 1` equals an entire `f`. OpenAI's `Might` is about a
homomorphism from the absolute Galois group, an Echo of coefficients matched only at cofinitely many primes, and the
completed function as a quotient `A/B` with a functional equation. The two state the same mathematics (Artin holomorphy
for the octahedral `R ⊗ ν`) but are different Lean statements. To derive `Might` from Alpöge's one needs:
1. `R` factors through `Gal(L/ℚ)` for a number field `L`. Here: `tiara_range_finite` (the image of `R` is finite, because
   `R` and the continuous mod-3 `r` have the same kernel) and `tiara_pow_eq_one` (every `R g` has finite order). What is not
   written is the field `L`, the fixed field of `ker r` in `ℚ̄`, as a `NumberField` with `R` descended to `L ≃ₐ[ℚ] L`.
2. Irreducibility over `ℂ` of `R ⊗ ν` (from adequacy) and nontriviality.
3. Frobenius: OpenAI's `loc q (frob q)` against Alpöge's `IsFrobeniusAt v σ Q`.
4. The Echo `E` against the logarithmic derivative of Alpöge's Euler product, at the finitely many exceptional primes too,
   and the archimedean factor of `completed E 1 N`; then the identity theorem turns Alpöge's entire `f` into the
   regularity of `A/B` at every `s` with `Re s ≥ ½`.
Since `Might` is itself a theorem, the implication `Alpoge.ArtinHolomorphy.Statement → XL.Seed.Might` is true by
`fun _ => might` and says nothing: we do not state it as a join. The non-trivial direction is the identification 1–4, which
would make Alpöge's theorem a second proof of `Might`; 1 is half done here (finite image).

**D3 on OpenAI's side.** `tiara_trace_le_two` and `plays_norm_le_two`: the coefficients of every Echo that plays a tiara
are at most `2` in modulus at all but finitely many prime powers, with nothing assumed: the octahedral rung lies on the
unit circle (weight zero Ramanujan), by `RH.InputJoins.ArtinSeed.norm_trace_le_two_of_pow_eq_one` (`ArtinSeedRoots.lean`).

Used by name: `OAI.NumberTheory.RankCircuits.LT.might`, `LT.modularity`, `XL.Assembly.modularity_of_might`,
`XL.Seed.Tiara`, `XL.Seed.Plays`, `RH.InputJoins.ArtinSeed.norm_trace_le_two_of_pow_eq_one`. New: the theorems below.
-/

set_option autoImplicit false

namespace RH.InputJoins.ArtinSeed

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL OAI.NumberTheory.RankCircuits.XL.North
  OAI.NumberTheory.RankCircuits.XL.Gal OAI.NumberTheory.RankCircuits.XL.Seed Filter

open scoped XL.Assembly in
/-- **OpenAI's Artin input `XL.Seed.Might` is a theorem**: `LT.might` (Langlands–Tunnell) at the cottage of
`XL.Assembly`. -/
theorem might : XL.Seed.Might := LT.might

/-- **Modularity from the supplied seed**: `XL.Assembly.modularity_of_might` with its hypothesis `Seed.Might` supplied by
`might`. -/
theorem modularity_of_seed : XL.Modularity := XL.Assembly.modularity_of_might might

/-- The two values of `R` agree wherever the mod-3 representation agrees. -/
theorem tiara_eq_of_rho_eq {r : GRes trio} {R : GQ →* Mat ℂ} (t : Tiara r R) {g h : GQ}
    (hgh : r.rho g = r.rho h) : R g = R h := by
  have h1 : r.rho (g * h⁻¹) = 1 := by
    rw [map_mul, hgh, ← map_mul, mul_inv_cancel, map_one]
  have h2 : R (g * h⁻¹) = 1 := (t.ker _).2 h1
  calc R g = R (g * h⁻¹ * h) := by rw [inv_mul_cancel_right]
    _ = R h := by rw [map_mul, h2, one_mul]

/-- **The octahedral lift has finite image**: `R` takes finitely many values, because it factors through the finite
image of the mod-3 representation. -/
theorem tiara_range_finite {r : GRes trio} {R : GQ →* Mat ℂ} (t : Tiara r R) : (Set.range R).Finite := by
  classical
  let f : Mat (ZMod trio) → Mat ℂ := fun m => if hm : ∃ g, r.rho g = m then R hm.choose else 0
  have hf : ∀ g, R g = f (r.rho g) := by
    intro g
    have hm : ∃ g', r.rho g' = r.rho g := ⟨g, rfl⟩
    simp only [f, dif_pos hm]
    exact tiara_eq_of_rho_eq t hm.choose_spec.symm
  haveI : NeZero (trio : ℕ) := ⟨by decide⟩
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨r.rho g, (hf g).symm⟩

/-- **Every value of the octahedral lift has finite order.** -/
theorem tiara_pow_eq_one {r : GRes trio} {R : GQ →* Mat ℂ} (t : Tiara r R) (g : GQ) :
    ∃ n : ℕ, 0 < n ∧ R g ^ n = 1 := by
  haveI : NeZero (trio : ℕ) := ⟨by decide⟩
  let u : (Mat (ZMod trio))ˣ := r.rho.toHomUnits g
  refine ⟨orderOf u, (isOfFinOrder_of_finite u).orderOf_pos, ?_⟩
  have h1 : r.rho (g ^ orderOf u) = 1 := by
    have h := congrArg Units.val (pow_orderOf_eq_one u)
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h
    rw [map_pow]
    exact h
  rw [← map_pow]
  exact (t.ker _).2 h1

/-- **Ramanujan for the octahedral lift**: `‖tr R g‖ ≤ 2` for every `g`. -/
theorem tiara_trace_le_two {r : GRes trio} {R : GQ →* Mat ℂ} (t : Tiara r R) (g : GQ) :
    ‖(R g).trace‖ ≤ 2 := by
  obtain ⟨n, hn, h⟩ := tiara_pow_eq_one t g
  exact norm_trace_le_two_of_pow_eq_one (R g) hn h

/-- **D3 on OpenAI's side: an Echo that plays a tiara is bounded by `2`.** If `E (q, k) = ν(q)^k tr R(Frob_q)^k` for all
but finitely many `q`, then `‖E (q, k)‖ ≤ 2` for all but finitely many `q` and every `k`. -/
theorem plays_norm_le_two {r : GRes trio} {R : GQ →* Mat ℂ} (t : Tiara r R) {m : ℕ} {ν : DirichletCharacter ℂ m}
    {E : Echo} (h : Plays E R ν) :
    ∀ᶠ q : Nat.Primes in cofinite, ∀ k : ℕ+, ‖E (q, k)‖ ≤ 2 := by
  filter_upwards [h] with q hq k
  rw [hq k, norm_mul, norm_pow, ← map_pow]
  have h1 : ‖ν q‖ ^ k.val ≤ 1 := pow_le_one₀ (norm_nonneg _) (DirichletCharacter.norm_le_one ν _)
  have h2 := tiara_trace_le_two t (loc q (frob q) ^ k.val)
  calc ‖ν q‖ ^ k.val * ‖(R (loc q (frob q) ^ k.val)).trace‖ ≤ 1 * 2 :=
        mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 2 := one_mul 2

end RH.InputJoins.ArtinSeed

#print axioms OAI.NumberTheory.RankCircuits.LT.might
#print axioms OAI.NumberTheory.RankCircuits.LT.modularity
#print axioms OAI.NumberTheory.RankCircuits.XL.Assembly.modularity_of_might
#print axioms RH.InputJoins.ArtinSeed.might
#print axioms RH.InputJoins.ArtinSeed.modularity_of_seed
#print axioms RH.InputJoins.ArtinSeed.tiara_range_finite
#print axioms RH.InputJoins.ArtinSeed.tiara_pow_eq_one
#print axioms RH.InputJoins.ArtinSeed.tiara_trace_le_two
#print axioms RH.InputJoins.ArtinSeed.plays_norm_le_two
