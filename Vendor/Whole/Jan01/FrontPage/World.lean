import Vendor.Whole.Jan01.CascadeScout.Returns

/-!
# A world, and what is true in every one of them

**In plain words.** A quantum world is a list of levels, an energy for each, and a clock that turns each level at the rate of its energy. That is all that is put in. What can be measured, what a state is, what "warm" means and which changes of description change nothing
are then defined, once, for every world. The quantum lattice of gravity is one, the gas of primes is another (`Two.lean`).

* **`World`**: levels, energies, and a clock. `World.State`: a mean value for every observable. `World.later`: an observable at a later time.
* `World.Balance`: heat balance with the clock. `World.warm`: the state `e^{−βE}/Z`.
* **`Same`**: two descriptions of one world, a change of description that commutes with the clock.
* **`Laws`**, **`every_world`**: in every world (1) the clock fixes the warm state, (2) everything comes back, (3) what settles never moved, (4) nothing that only grows grows, (5) the warm state is the same in every description.

(1) is `RH.ThermalFlow.kms_iff`; (2) to (4) are `RH.CascadeScout.mean_returns`, `settles_iff`, `no_second_law`. (5) is proved here (`Same.warm`).

**What it is not.** The energies are a list, one by one: a world with a continuum of energies, such as the waves that leave through the cusp of the modular surface, is not one of these, and (2) to (4) fail there.
-/

set_option autoImplicit false
set_option linter.checkUnivs false

noncomputable section

namespace RH.FrontPage

open Complex Set Filter RH.ThermalFlow RH.CascadeScout

open scoped Topology InnerProductSpace ComplexOrder

universe u v

/-- **A world**: levels, an energy for each, and a clock that turns each level at the rate of its energy. -/
structure World where
  /-- The names of the levels. -/
  Level : Type u
  /-- The space of states. -/
  Space : Type v
  [group : NormedAddCommGroup Space]
  [inner : InnerProductSpace ℂ Space]
  [complete : CompleteSpace Space]
  [some : Nonempty Level]
  /-- The levels themselves. -/
  level : HilbertBasis Level ℂ Space
  /-- The energy of a level. -/
  energy : Level → ℝ
  /-- The clock. -/
  clock : ℝ → Space ≃ₗᵢ[ℂ] Space
  /-- It turns each level at the rate of its energy. -/
  turns : Clock level energy clock

attribute [instance] World.group World.inner World.complete World.some

namespace World

variable (W : World.{u, v})

/-- What can be measured. -/
abbrev Observable := W.Space →L[ℂ] W.Space

/-- **A state**: a mean value for every observable, positive, `1` on the identity, that lives on the levels. -/
structure State where
  /-- The mean value. -/
  mean : W.Observable →ₗ[ℂ] ℂ
  /-- It is a state. -/
  isState : NState W.level mean

/-- An observable after the time `t`. -/
def later (t : ℝ) (b : W.Observable) : W.Observable := flow W.clock t b

/-- Heat balance with the clock at the temperature `1/β`. -/
def Balance (β : ℝ) (φ : W.State) : Prop := Kms W.clock β φ.mean

/-- The sum `Z = ∑ e^{−βE}` is finite. -/
abbrev Bounded (β : ℝ) : Prop := Summable (wt W.energy β)

/-- **The warm state** `e^{−βE}/Z`. -/
def warm (β : ℝ) (h : W.Bounded β) : W.State := ⟨therm W.level W.energy β h, therm_state W.level h⟩

variable {W} in
theorem State.ext {φ ψ : W.State} (h : φ.mean = ψ.mean) : φ = ψ := by cases φ; cases ψ; cases h; rfl

end World

/-! ## Two descriptions of one world -/

/-- **Two descriptions of one world**: a map of the states that keeps lengths and commutes with the clock. With `W' = W` it is a symmetry. -/
structure Same (W W' : World.{u, v}) where
  /-- The change of description. -/
  map : W.Space ≃ₗᵢ[ℂ] W'.Space
  /-- It commutes with the clock. -/
  keeps : ∀ t x, map (W.clock t x) = W'.clock t (map x)

namespace Same

variable {W W' : World.{u, v}} (S : Same W W')

/-- The way back. -/
def symm : Same W' W := ⟨S.map.symm, fun t x => by rw [LinearIsometryEquiv.symm_apply_eq, S.keeps, LinearIsometryEquiv.apply_symm_apply]⟩

/-- An observable in the other description. -/
def carry (b : W.Observable) : W'.Observable := (S.map : W.Space →L[ℂ] W'.Space) ∘L b ∘L (S.map.symm : W'.Space →L[ℂ] W.Space)

theorem carry_apply (b : W.Observable) (x : W'.Space) : S.carry b x = S.map (b (S.map.symm x)) := rfl

theorem carry_mul (a b : W.Observable) : S.carry (a * b) = S.carry a * S.carry b := by
  ext x
  rw [carry_apply, mul_apply_eq_comp, mul_apply_eq_comp, carry_apply, carry_apply, LinearIsometryEquiv.symm_apply_apply]

theorem carry_one : S.carry 1 = 1 := by
  ext x; rw [carry_apply, one_apply_eq_self, one_apply_eq_self, LinearIsometryEquiv.apply_symm_apply]

theorem carry_star (a : W.Observable) : S.carry (star a) = star (S.carry a) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_
  rw [carry_apply, carry_apply, ← LinearIsometryEquiv.inner_map_map S.map.symm, LinearIsometryEquiv.symm_apply_apply, ContinuousLinearMap.adjoint_inner_left,
    ← LinearIsometryEquiv.inner_map_map S.map, LinearIsometryEquiv.apply_symm_apply]

theorem keeps_symm (t : ℝ) (x : W'.Space) : S.map.symm ((W'.clock t).symm x) = (W.clock t).symm (S.map.symm x) := by
  rw [LinearIsometryEquiv.symm_apply_eq, LinearIsometryEquiv.symm_apply_eq, ← S.keeps, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

theorem carry_later (t : ℝ) (b : W.Observable) : S.carry (W.later t b) = W'.later t (S.carry b) := by
  ext x
  show S.map (W.clock t (b ((W.clock t).symm (S.map.symm x)))) = W'.clock t (S.map (b (S.map.symm ((W'.clock t).symm x))))
  rw [S.keeps, S.keeps_symm]

/-- The warm state of the other description, read in this one. -/
def read (φ : W'.Observable →ₗ[ℂ] ℂ) : W.Observable →ₗ[ℂ] ℂ where
  toFun b := φ (S.carry b)
  map_add' a b := by rw [← map_add]; congr 1; ext x; simp [carry_apply]
  map_smul' c a := by rw [RingHom.id_apply, ← map_smul]; congr 1; ext x; simp [carry_apply]

theorem read_apply (φ : W'.Observable →ₗ[ℂ] ℂ) (b : W.Observable) : S.read φ b = φ (S.carry b) := rfl

/-- The weight of a level of `W` in the warm state of `W'`. -/
theorem read_weight {β : ℝ} (h : W'.Bounded β) (i : W.Level) :
    S.read (W'.warm β h).mean (jump W.level i i) = ((∑' k, wt W'.energy β k * ‖⟪W.level i, S.map.symm (W'.level k)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) / part W'.energy β := by
  rw [read_apply]
  show therm W'.level W'.energy β h (S.carry (jump W.level i i)) = _
  rw [therm_apply, Complex.ofReal_tsum]
  congr 1
  refine tsum_congr fun k => ?_
  rw [carry_apply, jump_apply, map_smul, inner_smul_right, ← LinearIsometryEquiv.inner_map_map S.map.symm (W'.level k), LinearIsometryEquiv.symm_apply_apply,
    ← inner_conj_symm (S.map.symm (W'.level k)), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

/-- **The warm state of one description is a state of the other.** -/
theorem read_state {β : ℝ} (h : W'.Bounded β) : NState W.level (S.read (W'.warm β h).mean) where
  pos a := by rw [read_apply, carry_mul, carry_star]; exact (W'.warm β h).isState.pos _
  one := by rw [read_apply, carry_one]; exact (W'.warm β h).isState.one
  normal := by
    have hp : (part W'.energy β : ℂ) ≠ 0 := by exact_mod_cast (part_pos h).ne'
    obtain ⟨g, hg⟩ : ∃ g : W'.Level × W.Level → ℝ, g = fun p => wt W'.energy β p.1 * ‖⟪W.level p.2, S.map.symm (W'.level p.1)⟫_ℂ‖ ^ 2 := ⟨_, rfl⟩
    have g0 : 0 ≤ g := fun p => by rw [hg]; exact mul_nonneg (wt_pos _ _ _).le (sq_nonneg _)
    have row : ∀ k, HasSum (fun i => g (k, i)) (wt W'.energy β k) := fun k => by
      have a := (parseval W.level (S.map.symm (W'.level k))).mul_left (wt W'.energy β k)
      rw [LinearIsometryEquiv.norm_map, W'.level.orthonormal.1 k, one_pow, mul_one] at a
      rw [hg]; exact a
    have sg : Summable g := (summable_prod_of_nonneg g0).2 ⟨fun k => (row k).summable, by simpa only [(row _).tsum_eq] using h⟩
    have tot : ∑' p, g p = part W'.energy β := by rw [sg.tsum_prod]; exact tsum_congr fun k => (row k).tsum_eq
    have col : HasSum (fun i => ∑' k, g (k, i)) (part W'.energy β) := by
      have a := ((Equiv.prodComm W.Level W'.Level).hasSum_iff.2 sg.hasSum)
      rw [tot] at a
      exact a.prod_fiberwise fun i => (sg.prod_symm.prod_factor i).hasSum
    have b : HasSum (fun i => ((∑' k, g (k, i) : ℝ) : ℂ) / part W'.energy β) ((part W'.energy β : ℂ) / part W'.energy β) :=
      (show HasSum (fun i => ((∑' k, g (k, i) : ℝ) : ℂ)) (part W'.energy β : ℂ) by exact_mod_cast col).div_const _
    rw [div_self hp] at b
    refine b.congr_fun fun i => ?_
    rw [S.read_weight h, hg]

/-- **And it is in heat balance there.** -/
theorem read_balance {β : ℝ} {φ : W'.Observable →ₗ[ℂ] ℂ} (h : Kms W'.clock β φ) : Kms W.clock β (S.read φ) := fun a b => by
  obtain ⟨F, h1, h2, h3, h4⟩ := h (S.carry a) (S.carry b)
  refine ⟨F, h1, h2, h3, fun t => ?_⟩
  have e : S.carry (flow W.clock t b) = flow W'.clock t (S.carry b) := S.carry_later t b
  rw [read_apply, read_apply, carry_mul, carry_mul, e]
  exact h4 t

/-- **The warm state does not depend on the description.** If it exists in one it exists in the other, and every observable has the same mean in both. For `W' = W`: the warm state has every symmetry of the world. -/
theorem warm {β : ℝ} (hβ : 0 < β) : (W.Bounded β ↔ W'.Bounded β) ∧ ∀ (h : W.Bounded β) (h' : W'.Bounded β) (b : W.Observable), (W'.warm β h').mean (S.carry b) = (W.warm β h).mean b := by
  have key : ∀ {W W' : World.{u, v}} (S : Same W W') (h' : W'.Bounded β), ∃ h : W.Bounded β, S.read (W'.warm β h').mean = (W.warm β h).mean := fun {W W'} S h' =>
    (kms_iff W.turns hβ (S.read_state h')).1 (S.read_balance (therm_kms W'.turns hβ h'))
  refine ⟨⟨fun h => (key S.symm h).1, fun h => (key S h).1⟩, fun h h' b => ?_⟩
  obtain ⟨_, e⟩ := key S h'
  exact congrArg (fun φ : W.Observable →ₗ[ℂ] ℂ => φ b) e

end Same

/-! ## The laws -/

/-- **What is true in a world.** -/
structure Laws (W : World.{u, v}) : Prop where
  /-- **The clock fixes the warm state**: a state is in heat balance with the clock exactly if `Z` is finite and it is `e^{−βE}/Z`. -/
  warm : ∀ {β : ℝ}, 0 < β → ∀ φ : W.State, W.Balance β φ ↔ ∃ h : W.Bounded β, φ = W.warm β h
  /-- **Everything comes back**, as near as you like and as late as you like, by one shift for every moment. -/
  returns : ∀ (φ : W.State) (a b : W.Observable), Returns fun t => φ.mean (a * W.later t b)
  /-- **What settles never moved.** -/
  settles : ∀ φ : W.State, (∀ b, ∃ L, Tendsto (fun t => φ.mean (W.later t b)) atTop (𝓝 L)) ↔ ∀ t b, φ.mean (W.later t b) = φ.mean b
  /-- **No arrow of time**: a mean value that never falls is constant. -/
  no_arrow : ∀ (φ : W.State) (b : W.Observable), (Monotone fun t => (φ.mean (W.later t b)).re) → ∀ t, (φ.mean (W.later t b)).re = (φ.mean b).re
  /-- **The description does not matter**: two descriptions of one world have one warm state. -/
  same : ∀ (W' : World.{u, v}) (S : Same W W') {β : ℝ}, 0 < β → (W.Bounded β ↔ W'.Bounded β) ∧
    ∀ (h : W.Bounded β) (h' : W'.Bounded β) (b : W.Observable), (W'.warm β h').mean (S.carry b) = (W.warm β h).mean b

/-- **The laws hold in every world.** -/
theorem every_world (W : World.{u, v}) : Laws W where
  warm hβ φ := (kms_iff W.turns hβ φ.isState).trans ⟨fun ⟨h, e⟩ => ⟨h, World.State.ext e⟩, fun ⟨h, e⟩ => ⟨h, congrArg World.State.mean e⟩⟩
  returns φ a b := mean_returns W.turns φ.isState a b
  settles φ := settles_iff W.turns φ.isState
  no_arrow φ b := no_second_law W.turns φ.isState b
  same _ S _ hβ := S.warm hβ

end RH.FrontPage

#print axioms RH.FrontPage.every_world
