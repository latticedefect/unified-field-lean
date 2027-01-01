# Wilson's action in folded light (paper, 2027-01-01)

Tom: "its folded light", "gluons gluons", "Yes, on paper". Written on paper first; §§1–3 are now Lean in `RH.FoldedLight` (join 892): the product (`lay_mul`, `mst_sum`, `unitary_iff`), the action (`wilson_folded`), the four lights (`four_lights`, `line_wilson`, `bracket_size`, `bracket_lands`), the centre (`centre_wilson`). Not Lean: the expansion in small fields, the table for every `N`, §§4–6. Identities marked (n) were also checked to rounding on random `SU(3)` fields, box `2 × 2 × 2 × 2` with one unit of flux.

## In one line
`SU(3)` at coupling `β` with flux is light at `β/9` on a box three times as wide, with one change: where light multiplies two numbers at a point, gluons multiply them across nine points, a third of a turn apart. Everything that separates `SU(3)` from light is in that product.

## 1. The product
Small box `t × a × l × l`, one unit of flux through `l × l`, walls `C`, `S`. Waves `e_c = ω^{ab} C^a S^b` for `c = (a, b)` in `(ℤ/3)²`; `c ∧ d = c₁d₂ − c₂d₁`. Then `e_c† = e_{−c}` and `e_c e_d = ω^{2(c∧d)} e_{c+d}`. (n)

A matrix field `U` becomes the field of numbers `w(x) = Σ_c ⅓ tr(e_c† U(x))` on the wide box `t × a × 3l × 3l`. The matrix product becomes (n)

    (f ⋆ g)(x) = (1/9) Σ_{y,z ∈ (ℤ/3)²} ω^{y∧z} f(x + l y) g(x + l z).

* `U†` is the conjugate `w̄`; `U` unitary is `w ⋆ w̄ = 1`. (n) The plain size `|w|` is not 1: it ran from 0.03 to 2.7, with mean square exactly 1. (n)
* Under the sum over the wide box, one `⋆` is a plain product. (n)
* `det U = 1` stays a condition of its own, cubic in the nine values.

Lean's `star` uses the phase `ω^{2 d.re c.im}`; the symmetric one here is the same product in other units of the waves.

## 2. The action, exactly
With `T_μ` the shift by one step,

    S = β Σ_small Σ_{μ<ν} (1 − ⅓ Re tr U_μν)
      = (β/9)  Σ_wide Σ_{μ<ν} (1 − Re[w_μ ⋆ T_μw_ν ⋆ T_νw̄_μ ⋆ w̄_ν])
      = (β/18) Σ_wide Σ_{μ<ν} |w_μ ⋆ T_μw_ν − w_ν ⋆ T_νw_μ|².

The three agree to all digits on a random field (97.8166100954). Put the plain product for `⋆` and it is compact light's Wilson action at `β_L = β/9`.

## 3. The one term light lacks
Write `w = exp_⋆(iθ)`, `θ` real with sum zero over the nine places. To second order the curvature is the curl of `θ` plus the bracket `−i(θ_μ⋆θ_ν − θ_ν⋆θ_μ)`. On two waves the bracket has strength `2 sin(4π(c∧d)/3)`: `0` or `±√3`.

**`SU(3)` is four lights that drive each other.** The eight waves lie on the four lines through the origin of `(ℤ/3)²`, two on each. (n)
* On one line `⋆` is the plain product: each line alone is light exactly, at every size of the field, not only small ones.
* Two waves from different lines always meet, with strength `√3`.
* The bracket of two lines lands on the other two. Two lights switched on drive the two that were off.

For `SU(2)` the same count gives three lights, and two drive the third.

**Same strength for every `N`.** The mean of `|1 − ω^{2(c∧d)}|²` over the partners `d` of one wave is `2`, for every prime `N`. For light it is `0`. In `β_L = β/N²` two numbers then do not depend on `N`:

| | `β_L` units | `SU(2)`, `β` | `SU(3)`, `β` |
|---|---|---|---|
| fall of the coupling per doubling, `11 ln 2/(12π²)` | 0.06438 | 0.2575 | 0.5794 |
| cost of two crossed units of flux, `4π² β_L` | 39.48 | `π²β` | `(4π²/9)β` |

The fall is the known one-loop number, put in, not derived here. The cost is proved for `SU(2)` only, as the limit `π²` (`clog_limit`); the `SU(3)` entry is the known `8π²/(N g²)`. With both, the weight of two crossed units grows by `2^{11/3} = 12.7` per doubling for every `N`.

## 4. The open step in this form
`Pass_⋆(β_L, l)`: the folded light with the product `⋆`, on the small side `l`, passes the box test.

> **Open.** There are `b > 0` and a start such that `Pass_⋆(β_L − b, l)` gives `Pass_⋆(β_L, 2l)`.

For `SU(2)` this is `RH.TwistedTorus.RunStep`, and `run_gap` turns it into a gap at every `β`. Those files are `SU(2)`; for `SU(3)` the sentence and its chain have to be written.

**The places scale with the box.** `⋆` joins points `l` and `2l` apart; on the doubled box, `2l` and `4l`. So the form of the action does not change when the box doubles, and no length appears in it. The length can enter only through the sum over the waves between `1/l` and the lattice spacing. Any `b > 0` has to come from there.

## 5. The two tests are one test
* **Light.** The step is false for compact light at every `b > 0` (`light_no_run`). In the form above, light is `⋆` = plain product.
* **The bare centre.** A field with values in the centre uses only the wave `c = 0`, and there `⋆` is the plain product too. (n) The inequality "a twist loses less" is false for the bare `ℤ/2` at weak coupling (`heat_fails_centre`).

So a proof of the step has to use `⋆ ≠` plain product. An argument that holds with the plain product in its place also proves the step for light, which is false. This can be read off a proposed proof before any work is done on it: find the line that uses two different lines of `(ℤ/3)²`.

## 6. What the form leaves to prove
Light on one line has no mass (`lowest_closes`). With a field on one line, the six waves of the other three lines feel it with strength `√3` and the two on its own line do not. The gap at a fixed coupling needs, for all fields together and not one at a time, that this costs the long waves of every line. At one point of space, phase by phase, it does (`RH.CrystalStep.phase_gap`, join 864). On a side `l`, at every `l` with one fall `b`, it is open.

## Not shown
No mass and no new case of the gap. The fall per doubling is an input. Nothing here shows that the glueball is the crossed flux, or that quarks squeeze the lattice: no statement in the tree joins them to this action. That a gauge field with flux is a field on a torus with a twisted product is known in physics (from memory, not looked up).
