import Vendor.Whole.Jan02.DiracBelt.Joins
import Vendor.Whole.Jan02.DiracBelt.Body
import Vendor.Whole.Jan01.LightVortex.Triangle
import Vendor.Whole.Dec31.SpinningTop.QubitHurwitz
import Vendor.Oct31.IcosianGroup

/-!
# Four bodies of the tree, and the closed ways of turning them: 6, 8, 24, 120

Tom, 2027-01-02: "Write the join". `Body.lean`: a body with the symmetries `G` has `2 |G|` closed ways of turning, the double of `G`. The tree had four such doubles, each found for itself. Each is used here by name.

* **The triangle that spins** (`RH.LightVortex.thirdSpin`, `triangle_six`). **`triangle_body`**: a body that looks the same after a third of a turn has three symmetries and six closed ways of turning. **`triangle_is_colour_and_sign`**: they are the pairs of a number modulo three and a number modulo two.
  **`triangle_phase`**: a phase that a third of a turn picks up may be a true sixth, so colour's third and the spinor's sign are in one group.
* **The racket** (`RH.HalfTurns.crossM`, `sheetM`, `dualM`; `RH.SpinningTop.Qubit.halfTurn`). **`racket_body`**: a body that looks the same after its three half-turns has four symmetries and eight closed ways of turning, and `racket_mem`: these are `±1` and `±` the tree's three half-turns of the sky.
* **The 24** (`RH.SpinningTop.Qubit.racketUnits`, `hurwitz_from_racket`). **`hurwitz_body`**: with the cycle of the axes there are twelve symmetries and twenty-four closed ways of turning, the Hurwitz units. Their number is that of the turns of the one node at `2` (`hurwitz_count_is_node`).
* **The 120** (`GoldenIcosian.Uset`). **`icosian_body`**: the unit icosians are the closed ways of turning a body with sixty symmetries. Their lattice is `E₈` (`RH.GrassmannCluster`'s `milnor_icosian`, not used here).

**What it teaches.** One rule makes the four: space gives the sign, and the body gives the rest. A third of a turn is closed for a body with a threefold symmetry and for no body without one (`no_third`): if colour is a turning, it is the symmetry of a body and not of space.

**What it is not.** That a quark is such a body is a reading. That the body with sixty symmetries is the icosahedron is known and not proved here: only its group of turns is given. That the 24 are the automorphisms of the curve at `2` is a named input elsewhere (`NodeUnits.lean`).

**Triviality check.** The binary groups are classical (Klein). New is that the four lists of the tree are the values of one theorem.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracBelt

open Quaternion Real

/-! ## 1. The triangle -/

/-- A third of a turn, as a spin matrix. -/
def third : SU2 := spinZ (2 * π / 3)

/-- It is the tree's `thirdSpin`. -/
theorem third_val : third.1 = RH.LightVortex.thirdSpin := by rw [third, spinZ_boost, RH.LightVortex.thirdSpin]

theorem third_pow (n : ℕ) : third ^ n = spinZ (n * (2 * π / 3)) := by
  induction n with
  | zero => simp [spinZ_zero]
  | succ n ih => rw [pow_succ, ih, third, ← spinZ_add]; congr 1; push_cast; ring

theorem third_cube : third ^ 3 = minus := by rw [third_pow, ← spinZ_full]; congr 1; push_cast; ring

/-- **Six steps and not before**: the tree's `triangle_six`. -/
theorem third_order : orderOf third = 6 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) ?_ fun q hq hd => ?_
  · rw [show 6 = 3 * 2 from rfl, pow_mul, third_cube, pow_two, minus_sq]
  · intro h
    have v : RH.LightVortex.thirdSpin ^ (6 / q) = 1 := by
      have := congrArg Subtype.val h
      rw [← third_val]; simpa using this
    have d := (RH.LightVortex.triangle_six.2.2.2.2 (6 / q)).1 (by convert v)
    have := hq.two_le
    have p : 0 < 6 / q := Nat.div_pos (Nat.le_of_dvd (by norm_num) hd) hq.pos
    have l : 6 / q < 6 := Nat.div_lt_self (by norm_num) hq.one_lt
    exact absurd (Nat.le_of_dvd p d) (by omega)

/-- The closed ways of turning the triangle. -/
def triSpin : Subgroup SU2 := Subgroup.zpowers third

/-- The symmetries of the triangle: its thirds of a turn. -/
def triBody : Subgroup SO3 := Subgroup.zpowers (spaceZ (2 * π / 3))

instance : Finite triSpin := by
  have : IsOfFinOrder third := orderOf_pos_iff.1 (by rw [third_order]; norm_num)
  exact Nat.finite_of_card_ne_zero (by rw [triSpin, Nat.card_zpowers, third_order]; norm_num)

theorem triBody_eq : triBody = bodyOf triSpin := by rw [bodyOf, triSpin, MonoidHom.map_zpowers]; rfl

instance : Finite triBody := by rw [triBody_eq]; infer_instance

theorem tri_double : double triBody = triSpin := by
  rw [triBody_eq]; exact double_bodyOf (third_cube ▸ Subgroup.npow_mem_zpowers third 3)

/-- **Three symmetries, six closed ways of turning.** -/
theorem triangle_body : Nat.card triBody = 3 ∧ Nat.card (FundamentalGroup (Places triBody) (start triBody)) = 6 := by
  have h : 2 * Nat.card triBody = 6 := by rw [← double_card, tri_double, triSpin, Nat.card_zpowers, third_order]
  exact ⟨by omega, by rw [body_count, h]⟩

/-- **They are colour and sign**: the pairs of a number modulo three and a number modulo two. -/
theorem triangle_is_colour_and_sign : Nonempty (FundamentalGroup (Places triBody) (start triBody) ≃* Multiplicative (ZMod 3 × ZMod 2)) := by
  have c : IsCyclic (Multiplicative (ZMod 3 × ZMod 2)) := (ZMod.chineseRemainder (m := 3) (n := 2) (by decide)).toAddEquiv.toMultiplicative.isCyclic.1 inferInstance
  have e : FundamentalGroup (Places triBody) (start triBody) ≃* triSpin := (body_loops _).trans (MulEquiv.subgroupCongr tri_double)
  have c3 : IsCyclic triSpin := inferInstanceAs (IsCyclic (Subgroup.zpowers third))
  refine ⟨e.trans (mulEquivOfCyclicCardEq ?_)⟩
  rw [triSpin, Nat.card_zpowers, third_order]
  simp [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]

/-- **A true sixth of a phase**: there is a phase of the closed ways of turning the triangle with a value whose square is not one and whose cube is not one. Without the symmetry every square is one (`no_third`). -/
theorem triangle_phase : ∃ (χ : FundamentalGroup (Places triBody) (start triBody) →* ℂˣ) (g : FundamentalGroup (Places triBody) (start triBody)), χ g ^ 2 ≠ 1 ∧ χ g ^ 3 ≠ 1 ∧ χ g ^ 6 = 1 := by
  have e : FundamentalGroup (Places triBody) (start triBody) ≃* triSpin := (body_loops _).trans (MulEquiv.subgroupCongr tri_double)
  -- on the turns about one axis the first entry is a phase
  have z : ∀ A : triSpin, A.1.1 0 1 = 0 := by
    rintro ⟨A, n, rfl⟩
    have h : ∀ n : ℤ, ∃ θ, third ^ n = spinZ θ := fun n => by
      obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
      · exact ⟨_, by rw [zpow_natCast, third_pow]⟩
      · exact ⟨_, by rw [_root_.zpow_neg, zpow_natCast, third_pow, ← spinZ_neg]⟩
    obtain ⟨θ, hθ⟩ := h n
    show (third ^ n).1 0 1 = 0
    rw [hθ]; apply Complex.ext <;> simp [spinZ, suOf]
  let f : triSpin →* ℂ :=
    { toFun := fun A => A.1.1 0 0
      map_one' := by simp
      map_mul' := fun A B => by
        show (A.1.1 * B.1.1) 0 0 = _
        rw [Matrix.mul_apply, Fin.sum_univ_two, z A, zero_mul, add_zero] }
  let t : triSpin := ⟨third, Subgroup.mem_zpowers third⟩
  have inj : ∀ A : triSpin, f A = 1 → A = 1 := fun A h => by
    have h0 : A.1.1 0 0 = 1 := h
    obtain ⟨r1, r2⟩ := su2_row A.1
    exact Subtype.ext (su2_ext (by simp [h0]) (by simp [z A]) (by simp [r2, z A]) (by simp [r1, h0]))
  have o : orderOf t = 6 := by rw [← third_order]; exact Subgroup.orderOf_mk _ _
  have p : ∀ n : ℕ, f.toHomUnits t ^ n = 1 ↔ 6 ∣ n := fun n => by
    rw [← o, orderOf_dvd_iff_pow_eq_one, ← map_pow]
    constructor
    · intro h; exact inj _ (by have := congrArg Units.val h; simpa using this)
    · intro h; rw [h, map_one]
  refine ⟨f.toHomUnits.comp e.toMonoidHom, e.symm t, ?_, ?_, ?_⟩ <;>
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, ne_eq, p] <;> norm_num

/-! ## 2. Lists of quaternions with fractions as coordinates -/

/-- Four fractions as a quaternion. -/
def real4 (c : ℚ × ℚ × ℚ × ℚ) : ℍ[ℝ] := ⟨c.1, c.2.1, c.2.2.1, c.2.2.2⟩

@[simp] theorem real4_re (c : ℚ × ℚ × ℚ × ℚ) : (real4 c).re = c.1 := rfl
@[simp] theorem real4_imI (c : ℚ × ℚ × ℚ × ℚ) : (real4 c).imI = c.2.1 := rfl
@[simp] theorem real4_imJ (c : ℚ × ℚ × ℚ × ℚ) : (real4 c).imJ = c.2.2.1 := rfl
@[simp] theorem real4_imK (c : ℚ × ℚ × ℚ × ℚ) : (real4 c).imK = c.2.2.2 := rfl

theorem real4_injective : Function.Injective real4 := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [real4, Rat.cast_inj] at h0 h1 h2 h3
  subst h0 h1 h2 h3; rfl

/-- The product, on coordinates. -/
def mul4 (x y : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ :=
  (x.1 * y.1 - x.2.1 * y.2.1 - x.2.2.1 * y.2.2.1 - x.2.2.2 * y.2.2.2, x.1 * y.2.1 + x.2.1 * y.1 + x.2.2.1 * y.2.2.2 - x.2.2.2 * y.2.2.1,
    x.1 * y.2.2.1 - x.2.1 * y.2.2.2 + x.2.2.1 * y.1 + x.2.2.2 * y.2.1, x.1 * y.2.2.2 + x.2.1 * y.2.2.1 - x.2.2.1 * y.2.1 + x.2.2.2 * y.1)

theorem real4_mul (x y : ℚ × ℚ × ℚ × ℚ) : real4 (mul4 x y) = real4 x * real4 y := by
  ext
  · rw [Quaternion.re_mul]; simp [real4, mul4]
  · rw [Quaternion.imI_mul]; simp [real4, mul4]
  · rw [Quaternion.imJ_mul]; simp [real4, mul4]
  · rw [Quaternion.imK_mul]; simp [real4, mul4]

/-- The quaternions of a list. -/
def listSet (L : List (ℚ × ℚ × ℚ × ℚ)) : Set ℍ[ℝ] := real4 '' {c | c ∈ L}

theorem listSet_turns {L : List (ℚ × ℚ × ℚ × ℚ)} (one : (1, 0, 0, 0) ∈ L) (neg : (-1, 0, 0, 0) ∈ L) (mul : ∀ x ∈ L, ∀ y ∈ L, mul4 x y ∈ L)
    (str : ∀ x ∈ L, (x.1, -x.2.1, -x.2.2.1, -x.2.2.2) ∈ L) (len : ∀ x ∈ L, x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2 = 1) : Turns (listSet L) where
  one := ⟨_, one, by ext <;> simp [real4]⟩
  minus := ⟨_, neg, by ext <;> simp [real4]⟩
  mul := by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact ⟨_, mul x hx y hy, real4_mul x y⟩
  star := by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, str x hx, by ext <;> simp⟩
  unit := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Quaternion.normSq_def']
    have := len x hx
    simp only [real4]; exact_mod_cast this
  fin := (List.finite_toSet L).image _

theorem listSet_card {L : List (ℚ × ℚ × ℚ × ℚ)} (h : L.Nodup) : (listSet L).ncard = L.length := by
  rw [listSet, Set.ncard_image_of_injective _ real4_injective, ← List.toFinset_card_of_nodup h, ← Set.ncard_coe_finset]
  congr 1; ext c; simp

/-! ## 3. The racket -/

/-- `±1, ±i, ±j, ±k`. -/
def eight : List (ℚ × ℚ × ℚ × ℚ) := [(1, 0, 0, 0), (-1, 0, 0, 0), (0, 1, 0, 0), (0, -1, 0, 0), (0, 0, 1, 0), (0, 0, -1, 0), (0, 0, 0, 1), (0, 0, 0, -1)]

theorem eight_turns : Turns (listSet eight) := listSet_turns (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **They are `±1` and `±` the tree's three half-turns of the sky.** -/
theorem racket_mem (A : SU2) : A ∈ eight_turns.group ↔
    A.1 ∈ ({1, -1, RH.HalfTurns.sheetM, -RH.HalfTurns.sheetM, RH.HalfTurns.crossM, -RH.HalfTurns.crossM, RH.HalfTurns.dualM, -RH.HalfTurns.dualM} : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  have key : ∀ (c : ℚ × ℚ × ℚ × ℚ) (M : Matrix (Fin 2) (Fin 2) ℂ), M 0 0 = ⟨c.1, c.2.1⟩ → M 0 1 = ⟨c.2.2.1, c.2.2.2⟩ → M 1 1 = star (M 0 0) → M 1 0 = -star (M 0 1) → (quat A = real4 c ↔ A.1 = M) := by
    intro c M h0 h1 h2 h3
    constructor
    · intro h
      have e0 : A.1 0 0 = M 0 0 := by rw [h0]; exact Complex.ext (congrArg QuaternionAlgebra.re h) (congrArg QuaternionAlgebra.imI h)
      have e1 : A.1 0 1 = M 0 1 := by rw [h1]; exact Complex.ext (congrArg QuaternionAlgebra.imJ h) (congrArg QuaternionAlgebra.imK h)
      ext i j; fin_cases i <;> fin_cases j
      exacts [e0, e1, by show A.1 1 0 = M 1 0; rw [(su2_row A).2, h3, e1], by show A.1 1 1 = M 1 1; rw [(su2_row A).1, h2, e0]]
    · intro h
      ext <;> simp [h, h0, h1, real4]
  rw [Turns.mem]
  have l : quat A ∈ listSet eight ↔ quat A = real4 (1, 0, 0, 0) ∨ quat A = real4 (-1, 0, 0, 0) ∨ quat A = real4 (0, 1, 0, 0) ∨ quat A = real4 (0, -1, 0, 0) ∨
      quat A = real4 (0, 0, -1, 0) ∨ quat A = real4 (0, 0, 1, 0) ∨ quat A = real4 (0, 0, 0, 1) ∨ quat A = real4 (0, 0, 0, -1) := by
    simp only [listSet, eight, Set.mem_image, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left, eq_comm (b := quat A)]
    tauto
  rw [l]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine or_congr (key _ _ ?_ ?_ ?_ ?_) (or_congr (key _ _ ?_ ?_ ?_ ?_) (or_congr (key _ _ ?_ ?_ ?_ ?_) (or_congr (key _ _ ?_ ?_ ?_ ?_) (or_congr (key _ _ ?_ ?_ ?_ ?_)
    (or_congr (key _ _ ?_ ?_ ?_ ?_) (or_congr (key _ _ ?_ ?_ ?_ ?_) (key _ _ ?_ ?_ ?_ ?_))))))) <;>
    apply Complex.ext <;> simp [RH.HalfTurns.sheetM, RH.HalfTurns.crossM, RH.HalfTurns.dualM]

/-- **Four symmetries, eight closed ways of turning.** -/
theorem racket_body : Nat.card (bodyOf eight_turns.group) = 4 ∧ Nat.card (FundamentalGroup (Places (bodyOf eight_turns.group)) (start (bodyOf eight_turns.group))) = 8 := by
  have h := set_body eight_turns
  rw [listSet_card (by decide +kernel), show eight.length = 8 from rfl] at h
  exact ⟨by omega, h.2⟩

/-- What a spin matrix with one coordinate does to space is the tree's half-turn of the racket. -/
theorem racket_turns (n : Fin 3) : ∃ A ∈ eight_turns.group, (cover A).1 = (RH.SpinningTop.Qubit.halfTurn n).map (Int.cast : ℤ → ℝ) := by
  have h : ∀ c ∈ eight, ∃ A ∈ eight_turns.group, quat A = real4 c := fun c hc => by
    obtain ⟨A, hA⟩ := quat_onto (eight_turns.unit _ ⟨c, hc, rfl⟩)
    exact ⟨A, by rw [Turns.mem, hA]; exact ⟨c, hc, rfl⟩, hA⟩
  have v : ∀ (A : SU2) (c : ℚ × ℚ × ℚ × ℚ), quat A = real4 c → (cover A).1 = rot c.1 (-c.2.1) c.2.2.1 (-c.2.2.2) := fun A c e => by
    have h0 := congrArg QuaternionAlgebra.re e
    have h1 := congrArg QuaternionAlgebra.imI e
    have h2 := congrArg QuaternionAlgebra.imJ e
    have h3 := congrArg QuaternionAlgebra.imK e
    simp only [quat_re, quat_imI, quat_imJ, quat_imK, real4] at h0 h1 h2 h3
    rw [cover_val, turnOf, h0, h1, h2, h3]
  fin_cases n
  · obtain ⟨A, m, e⟩ := h (0, 0, 0, 1) (by decide +kernel)
    refine ⟨A, m, ?_⟩
    rw [v A _ e]; ext i j; fin_cases i <;> fin_cases j <;> simp [rot, RH.SpinningTop.Qubit.halfTurn, Matrix.diagonal]
  · obtain ⟨A, m, e⟩ := h (0, 0, 1, 0) (by decide +kernel)
    refine ⟨A, m, ?_⟩
    rw [v A _ e]; ext i j; fin_cases i <;> fin_cases j <;> simp [rot, RH.SpinningTop.Qubit.halfTurn, Matrix.diagonal]
  · obtain ⟨A, m, e⟩ := h (0, 1, 0, 0) (by decide +kernel)
    refine ⟨A, m, ?_⟩
    rw [v A _ e]; ext i j; fin_cases i <;> fin_cases j <;> simp [rot, RH.SpinningTop.Qubit.halfTurn, Matrix.diagonal]

/-! ## 4. The 24 Hurwitz units -/

open RH.SpinningTop.Qubit in
theorem hurwitz_turns : Turns (listSet hurwitzCoords) := listSet_turns (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

open RH.SpinningTop.Qubit in
/-- They are what the racket's half-turns and the cycle of its axes make. -/
theorem hurwitz_is_racket : listSet hurwitzCoords = listSet (racketUnits.map coords) := by
  ext q; simp only [listSet, Set.mem_image, Set.mem_ofPred_eq, hurwitz_from_racket.1.mem_iff]

open RH.SpinningTop.Qubit in
/-- **Twelve symmetries, twenty-four closed ways of turning**, as many as the node at `2` has turns. -/
theorem hurwitz_body : Nat.card (bodyOf hurwitz_turns.group) = 12 ∧ Nat.card (FundamentalGroup (Places (bodyOf hurwitz_turns.group)) (start (bodyOf hurwitz_turns.group))) = 24 ∧
    Nat.card (FundamentalGroup (Places (bodyOf hurwitz_turns.group)) (start (bodyOf hurwitz_turns.group))) = RH.TwinLink.hurwitz.length := by
  have h := set_body hurwitz_turns
  rw [listSet_card (by decide +kernel), show hurwitzCoords.length = 24 from rfl] at h
  exact ⟨by omega, h.2, by rw [h.2, ← hurwitz_count_is_node]; rfl⟩

/-! ## 5. The 120 icosians -/

open GoldenIcosian in
theorem icosian_turns : Turns (Uset goldenRatio) where
  one := Uset_phi_group_vendored.1
  minus := by
    refine ⟨⟨(-2, 0), (0, 0), (0, 0), (0, 0)⟩, by decide +kernel, ?_⟩
    ext <;> simp [R, cv]
  mul := Uset_phi_group_vendored.2.1
  star := Uset_phi_group_vendored.2.2.1
  unit := Uset_phi_group_vendored.2.2.2.1
  fin := Set.finite_of_ncard_ne_zero (by rw [Uset_ncard_vendored]; norm_num)

/-- **Sixty symmetries, a hundred and twenty closed ways of turning.** -/
theorem icosian_body : Nat.card (bodyOf icosian_turns.group) = 60 ∧ Nat.card (FundamentalGroup (Places (bodyOf icosian_turns.group)) (start (bodyOf icosian_turns.group))) = 120 := by
  have h := set_body icosian_turns
  rw [GoldenIcosian.Uset_ncard_vendored] at h
  exact ⟨by omega, h.2⟩

end RH.DiracBelt

#print axioms RH.DiracBelt.triangle_body
#print axioms RH.DiracBelt.triangle_is_colour_and_sign
#print axioms RH.DiracBelt.triangle_phase
#print axioms RH.DiracBelt.racket_mem
#print axioms RH.DiracBelt.racket_body
#print axioms RH.DiracBelt.racket_turns
#print axioms RH.DiracBelt.hurwitz_is_racket
#print axioms RH.DiracBelt.hurwitz_body
#print axioms RH.DiracBelt.icosian_body
