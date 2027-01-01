# Selberg's ¼ from OpenAI's generalized Ramanujan, through the cusp bridge (2027-01-01)

Tom, 2027-01-01: "Do Selberg's ¼". Folder `Vendor/Whole/Jan01/SelbergQuarter/`, namespace `RH.SelbergQuarter`.

**Target.** On OpenAI's `GeneralizedRamanujanStatement` and constantterm/gln's `EigenformRepresentationVector`, `RepresentationRamanujan`:
every Hecke–Maass eigenform of weight 0, of every level `N` and character (gln's `IsEigenform (Kind.maass _) χ f a`), has
Laplace eigenvalue `λ ≥ ¼`; equivalently its spectral parameter is on the line. At level one this is classical (`λ₁ ≈ 91.1`);
the content is every level.

**Route.** gln's `eigenform_vector` gives a cusp `σ` of `GL₂` with a form `φ'` whose archimedean restriction is the classical
`f` (`IsAdelisation₂.real`), `SO(2)`-invariant (`rot`). The bridge makes `globalRep σ A hA` an OpenAI cusp
(`Irred.globalRep_cusp_of`). Let `x = gen φ'`.

- **Q1, analysis on ℍ (`MeanValue.lean`, `Radial.lean`).** The mean value property. For a smooth `f` with `Lh f = −λ f`
  (`BilliardBound.Lh`), the mean of `f` over the hyperbolic circle of radius `r` about `z` is `ω_λ(r) f(z)`. Here `ω_λ` is the
  radial eigenfunction with `ω(0) = 1`, the Legendre function `P_{−s}(cosh r)`, `λ = s(1 − s)`. Also: `|ω_λ| ≤ 1` when `f` is
  bounded and nonzero. For real `s ∈ (½, 1)`, `ω_λ(r) ≥ c e^{−(1−s) r}`.
- **Q2, the group (`GL2R.lean`).** The Cartan decomposition `GL₂(ℝ) = SO(2) · diag · SO(2)`, and the hyperbolic distance of
  `g·i` from `i`. A lower bound for the Haar measure of `{g : |det g| ∈ (a, 1], d(g·i, i) ∈ [r, r + 1]}` of the form `c e^r`.
- **Q3, the component (`Spherical∞.lean`).** Let `V` be a unitary representation of a locally compact group `G`, `K ≤ G`
  compact, and `x ≠ 0` fixed by `K`, with `∫_K ρ(k g) x dk = ω(g) x` for every `g`. Then the closed span of `ρ(G) x` is
  irreducible, and its matrix coefficient is `⟨ρ(g) x, x⟩ = ω(g) ‖x‖²`. A dense-set L^p estimate on a `K × K`-invariant set
  passes to the `K`-averaged coefficient.
- **Q4, assembly (`Quarter.lean`).**
  1. Transport `globalRep` at `∞` to `GL₂(ℝ)` (`Completions`, `infEquiv`). Q1 with `real` gives Q3's identity for `x`, so the
     span is an OpenAI `Component` at `∞`.
  2. `GeneralizedRamanujan` gives it `AlmostL2`. Q3's dense-set step gives `ω ∈ L^p(shell)` for every `p > 2`.
  3. Q1 and Q2 contradict this for real `s ∈ (½, 1)` and `p ∈ (2, 1/(1 − s))`. So `s ∈ ½ + iℝ`, and `λ ≥ ¼`.

No `sorry`, no `axiom`, no hypothesis standing in for a step.

## Stopped (2027-01-01, afternoon): the search by object

Tom: "we don't have this already? did you serach". What the search found:
- **gln's Maass forms are tempered at ∞ by their type.** `RH.GLnWaves.Kind.maass (t : ℝ)`: the spectral parameter is `it` with `t`
  real, so `λ = ¼ + t²`; `SourceRepresentation.representation` gives `σ.exponents τ = {kindS κ, −kindS κ}` with
  `kindS (.maass t) = t·i`. The tree's level-one waves likewise carry `Re s = ½` in `HeckeWave.half`. So Selberg's ¼ cannot
  be stated for gln's inputs: a form with `λ < ¼` is not an `IsEigenform`, and no route through gln reaches one.
- **gln's own `Ramanujan` has it at ∞.** `Challenge.lean:19852`, structure `Ramanujan (π : CuspidalRep K)`, fields
  `tempered` (almost square-integrable coefficients at every place, the infinite ones included) and
  `infinite : ∀ z ∈ π.exponents τ, ∃ k : ℤ, 2 * z.re = k` (Selberg at ∞ for every cusp). The tree's
  `RepresentationRamanujan` copied only the field `unramified`.
- So the Q1–Q4 route gives nothing new on gln's inputs. Real content would need the adelisation of an arbitrary Maass cusp form
  of `Γ₀(N)` with complex parameter, which gln does not supply.
- Partial files `Jan01/SelbergQuarter/{Radial, MeanValue, GL2R, GL2RHaar, SphericalInf}.lean` from the stopped agents are on
  disk, unbuilt and unchecked; not in `Vendor.lean`.
