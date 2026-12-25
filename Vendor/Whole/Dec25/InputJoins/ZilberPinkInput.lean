import AlpogeZeros.P.M33870
import AlpogeZeros.P.M14008
import AlpogeZeros.P.M54508
import AlpogeZeros.P.M38374
import AlpogeZeros.P.M56506
import AlpogeZeros.P.M26144
import AlpogeZeros.P.M32351
import AlpogeZeros.P.M12218
import AlpogeZeros.Statements.ExtendedRiemannHypothesisProvedB
import Vendor.Whole.Dec13.AlpogeStatements.ExtendedRiemannHypothesis
import Vendor.Whole.Dec24.AlpogePortTargets.DirichletGRH

/-!
# E5. The analytic bundle of Alpöge's Zilber–Pink proof, as a theorem

Alpöge's Zilber–Pink project (`project-zilber-pink`, in the tree as `.lake/alpoge_dl/tar/Arithmetic_part12..14of14.tar.gz`)
feeds its whole analytic side through one bundle, `v648205.v724991` (`Ports/AlpogeZeros/AlpogeZeros/P/M33870.lean:80`,
the same file in project-zeros and project-zilber-pink). It has six fields:

| field | type | what it says | proved here by |
|---|---|---|---|
| `w169491` | `w001138` | GRH for Dirichlet `L(χ, s)` in `0 < Re s < 1` | `RH.AlpogePortTargets.dirichletCriticalLine` (`Vendor/Whole/Dec24/AlpogePortTargets/DirichletGRH.lean:197`), from Alpöge's Artin ERH; the two statements are one proposition (`rfl`) |
| `w535623` | `w740790` | ERH for every Dedekind zeta | the port's `w493061.w765667` (`Statements/ExtendedRiemannHypothesisProvedB.lean`), via `w920300.w740790` (`P/M62342.lean:13`), the same text as `v648205.w740790` (`rfl`) |
| `w797686` | `w230043` | the completed `ξ_K`: entire, `ξ(1−s) = ξ(s)` | the port's `v648205.w797686` (`P/M14008.lean:9`) |
| `w548916` | `w632576` | Hecke `L` of a ray-class character: completed `ξ` entire, `(s−1)L` of polynomial growth on `Re s ≥ −½` | the port's `v648205.w931557` (`P/M54508.lean:10`) |
| `order` | `w784830` | every entire `ξ` matching the completed Hecke `L` on `Re s > 1` has order `≤ 3/2` | `order`, below: project-zilber-pink's `v648205.w141451` (`P/M49749.lean`, not in `Ports/AlpogeZeros`), ported line for line; it uses the port's `w838313.w416776` (`P/M32351`) and `w838313.w201745` (`P/M12218`) |
| `w050258` | `w590000` | class field theory for abelian `L/K`: every character of `Gal(L/K)` is a ray-class character | the port's `v648205.w302545` (`P/M38374.lean:8`) |

`bundle : v648205.v724991` is then project-zilber-pink's own assembly `v648205.w308923` (`P/M97855.lean`:
`⟨h₁, h₂, w797686, w931557, w141451, w302545⟩`) with `h₁` and `h₂` the tree's GRH and the port's ERH. Their own proof of the
bundle, `v648205.v879065.w954083 := w830868 w883580.w578280` (`P/M85766.lean`), has a cone of 3,631 modules of which 174 are
not in `Ports/AlpogeZeros`; it is not used.

Checked here (`rfl`): `v648205.w740790 = Alpoge.ExtendedRiemannHypothesis.Statement` (the tree's restated ERH,
`Vendor/Whole/Dec13/AlpogeStatements/ExtendedRiemannHypothesis.lean`) and `v648205.w001138 = RH.OpenAIERH.DirichletCriticalLine`.

New here: the six-field proof, `order` (ported), and the two `rfl` identifications. What the bundle feeds is in
`ZilberPinkInputFrobenius`.
-/

set_option autoImplicit false

namespace RH.InputJoins.ZilberPinkInput

/-- The bundle's ERH field `v648205.w740790` is the tree's `Alpoge.ExtendedRiemannHypothesis.Statement`. -/
theorem erh_statement_eq : v648205.w740790 = Alpoge.ExtendedRiemannHypothesis.Statement := rfl

/-- The bundle's ERH field `v648205.w740790` is the port's `w920300.w740790` (`P/M62342.lean:13`). -/
theorem erh_statement_eq_port : v648205.w740790 = w920300.w740790 := rfl

/-- The bundle's GRH field `v648205.w001138` is OpenAI's `DirichletCriticalLine` node. -/
theorem grh_statement_eq : v648205.w001138 = RH.OpenAIERH.DirichletCriticalLine := rfl

/-- Field `w169491`: GRH for Dirichlet `L(χ, s)` in the strip, from Alpöge's Artin ERH in the tree. -/
theorem grh : v648205.w001138 := RH.AlpogePortTargets.dirichletCriticalLine

/-- Field `w535623`: ERH for every Dedekind zeta, by project-zeros' proof `w493061.w765667`. -/
theorem erh : v648205.w740790 := w493061.w765667

/-- Field `w797686`: the completed Dedekind zeta is entire and symmetric, by the port's `v648205.w797686`. -/
theorem functionalEquation : v648205.w230043 := v648205.w797686

/-- Field `w548916`: continuation and growth of Hecke `L`-functions of ray-class characters, by `v648205.w931557`. -/
theorem hecke : v648205.w632576 := v648205.w931557

/-- Field `order`: every entire function equal to a completed Hecke `L` on `Re s > 1` has order at most `3/2`.
project-zilber-pink's `v648205.w141451` (`P/M49749.lean`), ported line for line: it equals the port's `w416776` function
(`w201745`, identity theorem) and that one has the bound. -/
theorem order : v648205.w784830 := by
  intro K _ _ c ξ hξ w420915
  obtain ⟨w545084, w315680, w949776, -, -, ⟨C, hC⟩, -⟩ := v648205.w838313.w416776 c
  have h : ξ = w545084 :=
    v648205.w838313.w201745 hξ w315680 fun s hs ↦ by rw [w420915 s hs, w949776 s hs]
  exact ⟨C, fun s ↦ h ▸ hC s⟩

/-- Field `w050258`: every character of an abelian Galois group is a ray-class character, by `v648205.w302545`. -/
theorem classField : v648205.w590000 := v648205.w302545

/-- **The analytic bundle of Alpöge's Zilber–Pink proof, with nothing assumed.** project-zilber-pink's assembly
`v648205.w308923` with the tree's GRH and the port's ERH. -/
theorem bundle : v648205.v724991 :=
  ⟨grh, erh, functionalEquation, hecke, order, classField⟩

end RH.InputJoins.ZilberPinkInput

#print axioms RH.InputJoins.ZilberPinkInput.bundle
#print axioms RH.InputJoins.ZilberPinkInput.order
#print axioms RH.InputJoins.ZilberPinkInput.erh_statement_eq
#print axioms RH.InputJoins.ZilberPinkInput.grh_statement_eq
#print axioms RH.AlpogePortTargets.dirichletCriticalLine
#print axioms w493061.w765667
#print axioms v648205.w797686
#print axioms v648205.w931557
#print axioms v648205.w302545
#print axioms v648205.w838313.w416776
#print axioms v648205.w838313.w201745
