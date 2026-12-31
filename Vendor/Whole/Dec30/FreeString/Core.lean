import Vendor.Whole.Dec30.FreeString.Energies
import Vendor.Whole.Dec30.FreeString.Upper
import Vendor.Whole.Dec30.FreeString.Defect
import Vendor.Whole.Dec30.FreeString.Evolve

/-!
# `ContinuumCore`: the circle of tables has a continuum limit

**`continuumCore`**: for every wave system `T`, `ManyPoints.ContinuumCore T`. No hypothesis. On every circle there are couplings `g_n > 0` and insertions with the two uniform bounds, such that
in every limit the vacuum expectation of the commutator of two fields vanishes outside the light cone of speed one and of no smaller speed, the energies are not those of finitely many free fields
with zero modes on a flat torus, and the vacuum is unique. So **`continuumExistence`**: the continuum theory `ManyPoints.ContinuumExistence T` exists.

* The couplings are chosen after `n`, as small as is needed (`Tuned`), and tend to `0`. On `n + 1` tables the tables stay within `C_n g_n` of each other and move as a free closed string
  (`groundUpper`, `defectSmall_of_upper`, `oneStep_of`).
* The insertions are `e^{θ_v G_n(0)/2} cos(p_v · log height / g_n)`, `p_v = 1/(v + 1)`: the vertex operators of the string in the direction of the height. Their slope is `C/g_n` times a factor
  that grows without bound with `n`, so `not_coreAt_of_slope` and `coreAt_tendsto_zero` (`Dec28/CircleTime`) do not speak of them.

**What the limit is** (`two_pt`, `finApprox_word`; that it is this field is read off them and is not a Lean statement). One massless free field on the circle, the displacement of the heights in units
of `g_n`, seen through `cos(p_v φ)`. The clause `Interacting` negates `FreeSpectrum`, which allows free fields with zero modes on a finite-dimensional flat torus only. It holds because the momenta
`1/(v + 1)` generate the rational numbers, so that the energies `P²/(2L)` of the zero mode accumulate at `0`; with finitely many of these insertions it would fail. There is no interaction and no mass
gap. What survives is light: the string's one wave of frequency zero is the wave that is the same at every table, which is the network's light (`light_on_tables`, `Light.lean`), and every solution of
`ContinuumCore` has to lose the gap of its lattice (`grid_goes_massless`). The curvature of the table, its walls, the direction across and the Hecke operators do not enter this limit, and the statement
does not ask that they do.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.FreeString

open RH.GravityLaw.ManyPoints RH.GravityLaw.CircleBox Filter

variable {κ : Type*} (T : WaveSystem κ)

/-- **On `N` tables at small coupling the kicks of the vacuum evolve as those of a free string.** No hypothesis. -/
theorem oneStep (N : ℕ) [NeZero N] : OneStep T N :=
  oneStep_of T N (defectSmall_of_upper T N (groundUpper T N)) (spread_of_upper T N (groundUpper T N))

theorem nearRest (N : ℕ) [NeZero N] : NearRest T N := nearRest_of T N (spread_of_upper T N (groundUpper T N))

/-- The couplings exist. -/
theorem exists_couplings : ∃ g : ℕ → ℝ, Tuned T errN g :=
  exists_tuned T (fun N _ => oneStep T N) (fun N _ => nearRest T N) errN errN_pos

/-- **The clauses of `ContinuumCore` on one circle**, for the couplings `Tuned` and the insertions `insA`. -/
theorem coreAt {g : ℕ → ℝ} (hg : Tuned T errN g) {L : ℝ} (hL : 0 < L) : CoreAt T L g (insA g) :=
  ⟨hg.pos, uniformTime hg hL, uniformField hg hL, fun _ _ hp hK => ⟨speedOne hg hL hp hK, interacting hg hL hp hK, clustering hg hL hp hK⟩⟩

/-- **`ContinuumCore`, for every wave system.** No hypothesis. -/
theorem continuumCore : ContinuumCore T := fun L hL => by
  obtain ⟨g, hg⟩ := exists_couplings T
  exact ⟨g, insA g, coreAt T hg hL⟩

/-- **The continuum theory of the circle of tables exists.** No hypothesis. -/
theorem continuumExistence : ContinuumExistence T := continuumExistence_of_core T (continuumCore T)

end RH.GravityLaw.FreeString
