import Vendor.Whole.Dec29.DeuringCount.Classes

/-!
# The remaining CM statement: classes of trace `t` inject into the forms of discriminant `t² − 4p`

With the Kronecker–Hurwitz relation proved at every prime (`RH.DeuringCount.khPrime`, `PZCore.lean`),
`RH.WeilES.DeuringCount p ↔ DeuringUpper p` (`deuringCount_iff_deuringUpper`). By `card_modelsWithTrace_eq_classes`,
`DeuringUpper p` says `Σ_{[E], a_E = t} 1/#Aut_{𝔽_p}(E) ≤ H(4p − t²)/2 = Σ_{f reduced, disc t² − 4p} 1/#Aut(f)`.
That follows from an injection of the classes into the forms that does not lower `1/#Aut`, which is
`DeuringInjection p` below.

## The classical proof, and what the tree already has

For `E/𝔽_p` with Frobenius `π` (`π² − tπ + p = 0`):
1. **Lift `π + n`.** FLT's Deuring lifting theorem
   `P2MW.S_WeierstrassCurve_exists_valuationSubring_residueField_equiv_and_reduceHom_comp_eq_of_isAlgClosed_of_comp_self_add_smul_eq_smul.solution`
   lifts `(W, β₀)` over `k = 𝔽̄_p`, for `β₀ ∈ rationalHomSet` with `β₀² − sβ₀ + m = 0` irreducible. Its side
   conditions are: no prime `ℓ` has `ℓ ∣ s` and `ℓ² ∣ m`; `m` odd; `p ∤ m`; `m` not a square. It gives a valuation
   subring `B ⊂ Ω`, `Ω` algebraically closed of characteristic `0` and algebraic over `Frac W(k)`, and `E'/B` with an
   endomorphism `β'` reducing to `β₀`. Take `β₀ = π + n` (Frobenius is rational,
   `WeierstrassCurve.isRationallyRepresented_map_of_pow`; sums, `add_mem_rationalHomSet`): `s = t + 2n`,
   `m = n² + tn + p`, `4m = s² + (4p − t²)`. Choose `n` by CRT and size: `n(n + t) ≢ 0 (mod p)`; `n` even when `t` is
   even (`m` is odd automatically when `t` is odd); `t + 2n` prime to every odd `ℓ` with `ℓ² ∣ 4p − t²`; `n` large, so
   `s² − 4m = t² − 4p < 0` leaves `m` a non-square.
2. **Fixed place.** In the theorem `B` is existential. Reductions of one CM curve at different places above `p` are
   different curves, so injectivity needs every lift at one place: either `B` is the unique extension of the valuation
   of the complete field `Frac W(k)` (`spectralNorm_unique`), or `Gal(ℚ̄/ℚ)` acts transitively on the places of `ℚ̄`
   over `p`. The latter goes through the algebraisation
   `P2MW.S_WeierstrassCurve_exists_valuationSubring_variableChange_smul_eq_and_ratPointHom_reduceHom_comp_eq_of_isAlgebraic_j.solution`.
3. **Lattice.** `Ω ≅ ℂ` (`IsAlgClosed.ringEquiv_of_equiv_of_charZero`, both of cardinality `𝔠`). Then
   `P2MW.S_PeriodPair_exists_variableChange_smul_weierstrassCurve_eq.solution` uniformizes, and
   `P2MW.S_PeriodPair_exists_forall_apply_toPoint_eq_toPoint_mul_of_mem_rationalHomSet.solution` turns `β'` into
   `z ↦ μz`. Normalize `Λ = ℤτ + ℤ`, `τ ∈ F`, `μ − n = π₊ = (t + i√(4p − t²))/2`. The form of `τ` is reduced of
   discriminant `t² − 4p`, and `#Aut(Λ) = #End(lift)^× ≤ #Aut_{𝔽_p}(E)`, because reduction injects `End(lift)` into the
   endomorphisms commuting with `π`.
4. **Injective.** Equal forms make the two lifts isomorphic compatibly with `μ` (at the fixed place). Isomorphisms between
   good-reduction models are integral, so the reductions are isomorphic compatibly with `π`. Such an isomorphism descends
   to `𝔽_p` (`P2MW.S_WeierstrassCurve_mem_rationalHomSet_of_mem_rationalHomSet_baseChange_of_forall_apply_smul.solution`,
   `P2MW.S_WeierstrassCurve_exists_variableChange_of_comp_eq_id_of_mem_rationalHomSet.solution`), so the classes agree
   (`exists_smul_eq_iff_variableChange`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.DeuringCount

/-- `(a, b, c)` is a reduced positive definite form of discriminant `−D`, in the convention of
`RH.Gross23.hurwitz12`: `1 ≤ a`, `−a < b ≤ a ≤ c`, `b ≥ 0` when `a = c`, `b² − 4ac = −D`. -/
def IsReducedForm (D : ℤ) (f : ℤ × ℤ × ℤ) : Prop :=
  1 ≤ f.1 ∧ -f.1 < f.2.1 ∧ f.2.1 ≤ f.1 ∧ f.1 ≤ f.2.2 ∧ (f.1 = f.2.2 → 0 ≤ f.2.1) ∧ f.2.1 ^ 2 - 4 * f.1 * f.2.2 = -D

/-- The order of `Aut(f) ⊂ SL₂(ℤ)` of a reduced form: `4` for `a(x² + y²)`, `6` for `a(x² + xy + y²)`, else `2`
(`24/#Aut(f)` is the `hurwitz12` weight). -/
def formAut (f : ℤ × ℤ × ℤ) : ℕ :=
  if f.2.1 = 0 ∧ f.1 = f.2.2 then 4 else if f.2.1 = f.1 ∧ f.1 = f.2.2 then 6 else 2

/-- **The CM statement left in Deuring's count**: for every `t` with `t² < 4p`, the `𝔽_p`-classes of elliptic curves
with trace `t` inject into the reduced forms of discriminant `t² − 4p`, with `#Aut(form) ≤ #Aut_{𝔽_p}(E)`. -/
def DeuringInjection (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ t ∈ RH.LefschetzTau.hasseRange p, ∃ ι : Cls p → ℤ × ℤ × ℤ,
    Set.InjOn ι {ω | traceCls p ω = t} ∧
      ∀ ω, traceCls p ω = t → IsReducedForm (4 * p - t ^ 2) (ι ω) ∧ formAut (ι ω) ≤ Nat.card (Aut p ω.out)

end RH.DeuringCount
