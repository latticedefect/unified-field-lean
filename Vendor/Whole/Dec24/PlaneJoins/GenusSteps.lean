import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.ShtukaStep
import Vendor.Whole.Dec24.ColourLattice.E8Models
import Vendor.Whole.Dec24.D16Rung.Reciprocity

/-!
# The genus table of rank 16 counts Kneser steps

Tom, 2026-12-24: "yea you have a list deploy an agent for each to serach everything in the tree".

`RH.GluedGenus.nbr` is a field of numbers. For rank 16 the tree also counts from the lattices: `RH.D16Rung.genusNbr` at
odd primes and `RH.D16Rung.count2` at `2`, joined in `RH.D16Rung.rank16_nbr_eq_latNbr`. Here each counted object is a
`RH.AbsoluteShtuka.KneserData` with its map `RH.D16Rung.nbrIso`.

* **`kneser_on_line`**, **`lift_of_step`**: for Construction A of a self-orthogonal doubly-even code with no zero column,
  in every length and at every odd prime, each nonzero isotropic line of `L/pL` is the line of a Kneser step whose `L'` is
  the neighbour `RH.D16Rung.nbrOf` of the line; and every Kneser step of `L` at `p` comes from such a line.
* **`kneser_on_line_two`**: the same at `2` for a certified basis (`RH.D16Rung.Cert`) and the singular lines of `L/2L`.
* **`line_step`**, **`line_step_two`**: every line counted for `E8 ⊕ E8` or `D16⁺` has a step, the class in which the line
  is counted is the class of the step's `L'`, and `nbrIso` carries `L' ⊕ U` onto `L ⊕ U` and keeps the form.
* **`stepNbrs_eq_NbV`**: the neighbours reached by Kneser steps are the intrinsic neighbours of `RH.D16Rung.NbV`.
* **`nbr_eq_card_steps`**: at every prime, `(rank16 genusNbr).nbr p i j` is the number of lattices of class `j` reached
  from the lattice of class `i` by a Kneser step at `p`.
* **`step_transport`**, **`steps_reverse`**: steps are carried by isometries, and a step from `A` to the class of `B`
  gives a step from `B` to the class of `A` (`kneserReverse`).
* **`step_counted`**: every Kneser step of a lattice isometric to `E8 ⊕ E8` or `D16⁺` is counted, at every prime.
* **`nbr_cross_pos`**, **`connected_lattices`**: both cross counts are positive at every prime, so the neighbour graph is
  connected (`RH.ShtukaFamily.Connected`), and `eigen_lt_lattices` is the gap that follows.
* **`offdiag_le`**, **`balancedAt_iff_steps`**: reciprocity against `RH.GluedGenus.BalancedAt`. One inequality holds at
  every prime; `BalancedAt` holds at `p` exactly when every step from `E8 ⊕ E8` at `p` that leaves its class ends in
  `D16⁺`. **`two_steps_d16`**: so at `2`, where the table is balanced, every such step ends in `D16⁺`.
* **`latShtuka`**, **`lattice_absShtuka`**, **`e8e8_d16_absShtuka`**: the member of the shtuka family at rank 16 with the
  lattices' own counts, with no spectral hypothesis; and the absolute shtuka of every Kneser step of the genus, with its
  map. The positivity asked for in `RH.AbsoluteShtuka.absolute_shtuka` is `step_counted`.

Why it is here: the leg of the absolute shtuka is a step, the moduli is a table of numbers; this says the numbers count the
steps, and each counted step is an isometry of one rank-18 lattice.

What changed from the statements first written: a line of a code with a zero column need not carry a vector `y` with
`½ y · v = 1` (the zero code gives `2ℤⁿ`, where `½ y · v` is always even), so `kneser_on_line` asks that no column is zero.

Not here: `BalancedAt` at odd primes with no hypothesis (`RH.D16Rung.balancedAt_lattices_odd` takes Witt's classification;
`balancedAt_iff_steps` says exactly what is used of it); `GlobalHolonomy (rank16 genusNbr)`, which stays the hypothesis of
the Frobenius field of the absolute shtuka.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RH.PlaneJoins

open Matrix RH.D16Rung RH.AbsoluteShtuka RH.OpenAIERH.Tensor RH.GluedGenus
open RH.CodeLadder (d16Gen)

-- an imported port makes the classical instances global; `decide` and the matrix lemmas need the computable ones
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. Construction A in every length: lines are steps, at odd primes -/

section ConstrA

variable {n k : ℕ} {gen : Matrix (Fin k) (Fin n) (ZMod 2)}

theorem latA_intCoords : RH.HurwitzShtuka.IntCoords (latA gen) := by
  rintro _ ⟨y, _, rfl⟩ i
  exact ⟨y i, rfl⟩

theorem latA_twoSpans : RH.HurwitzShtuka.TwoSpans (latA gen) := by
  intro i
  refine ⟨(2 : ℤ) • Pi.single i 1, two_smul_mem gen _, ?_⟩
  funext j
  by_cases h : j = i
  · subst h
    simp [toQ_apply]
  · simp [toQ_apply, h]

/-- A code with no zero column has, for each coordinate, a vector of Construction A that is odd there. -/
theorem latA_odd (hcov : ∀ i, ∃ r, gen r i ≠ 0) (i : Fin n) : ∃ u ∈ latA gen, ∃ z : ℤ, u i = 2 * z + 1 := by
  obtain ⟨r, hr⟩ := hcov i
  have h1 : gen r i = 1 := Fin.eq_one_of_ne_zero (gen r i) hr
  have hrow : gen r ∈ rowCode gen := by
    have h : (Pi.single r 1 : Fin k → ZMod 2) ᵥ* gen = gen r := by
      funext j
      simp [vecMul, dotProduct, Pi.single_apply]
    simp only [rowCode, LinearMap.mem_range]
    exact ⟨Pi.single r 1, h⟩
  refine ⟨toQ n (RH.CodeLadder.lift (gen r)), ⟨_, RH.CodeLadder.lift_mem hrow, rfl⟩, 0, ?_⟩
  rw [toQ_apply, RH.CodeLadder.lift, h1]
  norm_num [ZMod.val_one]

variable {p : ℕ} [Fact p.Prime]

/-- **Every nonzero isotropic line is the line of a Kneser step**, and the step's `L'` is the neighbour of the line, along
every admissible lift. Any length, any odd prime. -/
theorem kneser_on_line (horth : gen * genᵀ = 0) (hdbl : ∀ y ∈ constrA gen, (4 : ℤ) ∣ y ⬝ᵥ y)
    (hcov : ∀ i, ∃ r, gen r i ≠ 0) (hp2 : p ≠ 2) {vb : Fin n → ZMod p} (hvb : vb ≠ 0) (hiso : vb ⬝ᵥ vb = 0) :
    ∃ K : KneserData (halfDot n), K.L = latA gen ∧ K.p = p ∧ (∃ v, IsLift gen p vb v ∧ K.v = toQ n v) ∧
      ∀ v, IsLift gen p vb v → K.L' = nbrOf gen p v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hvb
  have hn : 2 ≤ n := by
    by_contra h
    have huniq : ∀ j, j = i := fun j => Fin.ext (by have := j.2; have := i.2; omega)
    apply hi
    have h1 : vb ⬝ᵥ vb = vb i * vb i :=
      Finset.sum_eq_single i (fun j _ hj => absurd (huniq j) hj) (fun h => absurd (Finset.mem_univ _) h)
    rw [h1] at hiso
    exact mul_self_eq_zero.1 hiso
  obtain ⟨v, hv⟩ := exists_lift (gen := gen) hp2 hvb hiso
  obtain ⟨hvL, ⟨a, ha, hav⟩, hvv⟩ := id hv
  have hpv : ¬ (p : ℤ) ∣ v i := by
    rw [← intCast_eq_zero_iff]
    have h1 : (v i : ZMod p) = a * vb i := congrFun hav i
    rw [h1]
    exact mul_ne_zero ha hi
  have hcop : IsCoprime ((p : ℤ) ^ 2) ((2 : ℤ) ^ 2) :=
    (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes Fact.out Nat.prime_two).2 hp2)).pow
  obtain ⟨z, hz⟩ : (p : ℤ) ^ 2 * (2 : ℤ) ^ 2 ∣ v ⬝ᵥ v := hcop.mul_dvd hvv (by simpa using hdbl v hvL)
  have hhalf : halfDot n (toQ n v) (toQ n v) = 2 * p * ((p * z : ℤ) : ℚ) := by
    rw [halfDot_toQ, hz]
    push_cast
    ring
  obtain ⟨K, hL, hKp, w, hw, hKv⟩ := RH.EichlerRelation.exists_kneser_on_line (latA gen) latA_intCoords latA_twoSpans
    (latA_odd hcov) (latA_integral horth) (latA_even hdbl) Fact.out hp2 hn (mem_latA.2 ⟨v, hvL, rfl⟩) (i := i)
    (a := v i) rfl hpv hhalf
  obtain ⟨w', hw', rfl⟩ := mem_latA.1 hw
  have hKv' : K.v = toQ n (v + (p : ℤ) • w') := by rw [hKv, map_add, map_zsmul]
  have hlift : IsLift gen p vb (v + (p : ℤ) • w') := by
    refine ⟨add_mem hvL (AddSubgroup.zsmul_mem _ hw' _), ⟨a, ha, ?_⟩, ?_⟩
    · rw [map_add, map_zsmul, hav, ← Int.cast_smul_eq_zsmul (ZMod p)]
      simp
    · obtain ⟨t, ht⟩ := K.hvv
      rw [hKv', halfDot_toQ, hKp] at ht
      refine ⟨4 * t, ?_⟩
      have h : (((v + (p : ℤ) • w') ⬝ᵥ (v + (p : ℤ) • w') : ℤ) : ℚ) = ((p ^ 2 * (4 * t) : ℤ) : ℚ) := by
        push_cast at ht ⊢
        linarith
      exact_mod_cast h
  refine ⟨K, hL, hKp, ⟨_, hlift, hKv'⟩, fun v' hv' => ?_⟩
  show kneserL' (halfDot n) K.L K.p K.v = _
  rw [hL, hKp, hKv', ← nbrOf_eq_kneserL' horth hp2 hlift.1]
  exact nbrOf_eq_of_lift hp2 hlift hv'

/-- **Every Kneser step at an odd prime comes from a line**: its `v` reduces to a nonzero isotropic vector, is a lift of
that line, and `L'` is the neighbour of the line. -/
theorem lift_of_step (horth : gen * genᵀ = 0) (hp2 : p ≠ 2) (K : KneserData (halfDot n)) (hL : K.L = latA gen)
    (hKp : K.p = p) :
    ∃ v, toQ n v = K.v ∧ redModP n p v ≠ 0 ∧ redModP n p v ⬝ᵥ redModP n p v = 0 ∧
      IsLift gen p (redModP n p v) v ∧ K.L' = nbrOf gen p v := by
  obtain ⟨v, hvL, hv⟩ := mem_latA.1 (hL ▸ K.hv)
  obtain ⟨y, -, hy⟩ := mem_latA.1 (hL ▸ K.hy)
  have hyv : y ⬝ᵥ v = 2 := by
    have h := K.hyv
    rw [← hv, ← hy, halfDot_toQ] at h
    have h' : ((y ⬝ᵥ v : ℤ) : ℚ) = ((2 : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast h'
  have hvv : (p : ℤ) ^ 2 ∣ v ⬝ᵥ v := by
    obtain ⟨t, ht⟩ := K.hvv
    rw [← hv, halfDot_toQ, hKp] at ht
    refine ⟨4 * t, ?_⟩
    have h : ((v ⬝ᵥ v : ℤ) : ℚ) = ((p ^ 2 * (4 * t) : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h
  refine ⟨v, hv, fun h0 => ?_, ?_, ⟨hvL, ⟨1, one_ne_zero, (one_smul _ _).symm⟩, hvv⟩, ?_⟩
  · have h := redModP_dot (p := p) y v
    rw [h0, dotProduct_zero, hyv] at h
    exact RH.HurwitzShtuka.two_ne_zero_zmod (p := p) hp2 (by exact_mod_cast h)
  · rw [← redModP_dot, intCast_eq_zero_iff]
    exact (dvd_pow_self _ two_ne_zero).trans hvv
  · rw [nbrOf_eq_kneserL' horth hp2 hvL, hv]
    show kneserL' (halfDot n) K.L K.p K.v = _
    rw [hL, hKp]

end ConstrA

/-! ## 2. Lines at `2` are steps -/

/-- **Every singular line of `L/2L` is the line of a Kneser step at `2`**, and the step's `L'` is the 2-neighbour of the
line, along every admissible lift. -/
theorem kneser_on_line_two {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (C : Cert gen) {c : Fin 16 → ZMod 2}
    (hc : c ∈ lines2 C.G) :
    ∃ K : KneserData (halfDot 16), K.L = latA gen ∧ K.p = 2 ∧ (∃ v, IsLift2 C c v ∧ K.v = toQ 16 v) ∧
      ∀ v, IsLift2 C c v → K.L' = nbr2 gen v := by
  have hc' := hc
  simp only [lines2, Finset.mem_filter, Finset.mem_univ, true_and] at hc'
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc'.1
  have hi1 : liftZ c i = 1 := by
    have h1 : c i = 1 := Fin.eq_one_of_ne_zero (c i) hi
    rw [liftZ, h1]
    norm_num [ZMod.val_one]
  have hGGi : C.G * C.Gi = 1 := mul_eq_one_comm.1 C.hinv
  obtain ⟨v0, hv0⟩ : ∃ v0, v0 = liftZ c ᵥ* C.B := ⟨_, rfl⟩
  obtain ⟨y0, hy0⟩ : ∃ y0, y0 = (C.Gi *ᵥ Pi.single i 1) ᵥ* C.B := ⟨_, rfl⟩
  have hv0L : v0 ∈ constrA gen := hv0 ▸ C.mem _
  have hy0L : y0 ∈ constrA gen := hy0 ▸ C.mem _
  have hyv : y0 ⬝ᵥ v0 = 2 := by
    rw [dotProduct_comm, hv0, hy0, C.dot, Matrix.mulVec_mulVec, hGGi, Matrix.one_mulVec, dotProduct_single, hi1]
    norm_num
  have hq : ((liftZ c ⬝ᵥ (upZ C.G *ᵥ liftZ c) : ℤ) : ZMod 2) = 0 := by
    rw [C.qbar_cast, liftZ_mod]
    exact hc'.2
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hq
  have hvv : v0 ⬝ᵥ v0 = 8 * m := by
    rw [hv0, C.dot, C.form_two]
    push_cast at hm ⊢
    rw [hm]
    ring
  let K : KneserData (halfDot 16) := RH.HurwitzShtuka.kneserOfIsotropic (latA gen) 2 Nat.prime_two (toQ 16 v0)
    (toQ 16 y0) (mem_latA.2 ⟨v0, hv0L, rfl⟩) (mem_latA.2 ⟨y0, hy0L, rfl⟩)
    (by rw [halfDot_toQ, hyv]; norm_num) m (by rw [halfDot_toQ, hvv]; push_cast; ring) (halfDot_symm 16)
    (latA_integral C.horth) (latA_even C.hdbl)
  have hKv : K.v = toQ 16 (v0 + (2 : ℤ) • (-(m • y0))) := by
    show toQ 16 v0 - (((2 : ℕ) : ℤ) * m) • toQ 16 y0 = _
    rw [map_add, map_zsmul, map_neg, map_zsmul, smul_neg, smul_smul, sub_eq_add_neg]
    rfl
  have hlift : IsLift2 C c (v0 + (2 : ℤ) • (-(m • y0))) := by
    refine ⟨⟨-(m • y0), neg_mem (AddSubgroup.zsmul_mem _ hy0L _), by rw [hv0]⟩, ?_⟩
    obtain ⟨t, ht⟩ := K.hvv
    rw [hKv, halfDot_toQ] at ht
    refine ⟨t, ?_⟩
    have hK2 : ((K.p : ℕ) : ℚ) = 2 := by
      show (((2 : ℕ) : ℕ) : ℚ) = 2
      norm_num
    rw [hK2] at ht
    have h : (((v0 + (2 : ℤ) • (-(m • y0))) ⬝ᵥ (v0 + (2 : ℤ) • (-(m • y0))) : ℤ) : ℚ) = ((16 * t : ℤ) : ℚ) := by
      push_cast at ht ⊢
      linarith
    exact_mod_cast h
  refine ⟨K, rfl, rfl, ⟨_, hlift, hKv⟩, fun v hv => ?_⟩
  rw [← nbr2_eq_of_lift hlift hv, nbr2_eq_kneserL', ← hKv]
  rfl

/-! ## 3. The two classes -/

/-- The certified bases of the two classes. -/
def classCert : (i : Fin 2) → Cert (classGen i)
  | 0 => certH
  | 1 => certD

/-- No column of the two codes is zero. -/
theorem classGen_cov : ∀ i : Fin 2, ∀ x, ∃ r, classGen i r x ≠ 0 := by
  decide +kernel

open Classical in
/-- The class of a lattice of `ℚ¹⁶` in the two classes of the table: `0` if it is `E8 ⊕ E8`, `1` if not. -/
noncomputable def cls16 (A : AddSubgroup V16) : Fin 2 := if IsIsom A (latA H2) then 0 else 1

theorem cls16_eq_zero {A : AddSubgroup V16} : cls16 A = 0 ↔ IsIsom A (latA H2) := by
  unfold cls16
  split_ifs with h
  · simp [h]
  · simp [h]

theorem cls16_eq_one {A : AddSubgroup V16} : cls16 A = 1 ↔ ¬ IsIsom A (latA H2) := by
  unfold cls16
  split_ifs with h
  · simp [h]
  · simp [h]

/-- The class is an isometry invariant. -/
theorem cls16_of_isIsom {A A' : AddSubgroup V16} (h : IsIsom A A') : cls16 A = cls16 A' := by
  by_cases hA : IsIsom A' (latA H2)
  · rw [cls16_eq_zero.2 hA, cls16_eq_zero.2 (h.trans hA)]
  · rw [cls16_eq_one.2 hA, cls16_eq_one.2 fun h' => hA (h.symm'.trans h')]

/-- `E8 ⊕ E8` is in class `0` and `D16⁺` in class `1`. -/
theorem cls16_classGen (i : Fin 2) : cls16 (latA (classGen i)) = i := by
  fin_cases i
  · exact cls16_eq_zero.2 (isIsom_refl _)
  · exact cls16_eq_one.2 d16_not_e8e8

theorem inClass_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)}
    {vb : Fin 16 → ZMod p} {v : Fin 16 → ℤ} (h : IsLift gen p vb v) (j : Fin 2) :
    InClass p gen vb j ↔ cls16 (nbrOf gen p v) = j := by
  have h0 : ClassE8E8 p gen vb ↔ IsIsom (nbrOf gen p v) (latA H2) :=
    ⟨fun ⟨v', hv', hi⟩ => by rw [nbrOf_eq_of_lift hp2 h hv']; exact hi, fun hi => ⟨v, h, hi⟩⟩
  by_cases hj : j = 0
  · subst hj
    rw [InClass, if_pos rfl, h0, cls16_eq_zero]
  · obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj
    rw [InClass, if_neg hj, h0, cls16_eq_one]

theorem inClass2_iff {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} {C : Cert gen} {c : Fin 16 → ZMod 2}
    {v : Fin 16 → ℤ} (h : IsLift2 C c v) (j : Fin 2) : InClass2 C c j ↔ cls16 (nbr2 gen v) = j := by
  have h0 : Class2 C c ↔ IsIsom (nbr2 gen v) (latA H2) :=
    ⟨fun ⟨v', hv', hi⟩ => by rw [nbr2_eq_of_lift h hv']; exact hi, fun hi => ⟨v, h, hi⟩⟩
  by_cases hj : j = 0
  · subst hj
    rw [InClass2, if_pos rfl, h0, cls16_eq_zero]
  · obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj
    rw [InClass2, if_neg hj, h0, cls16_eq_one]

/-- **Every line counted in `genusNbr p i j` is a step with its map**, at every odd prime: the step starts at the lattice
of class `i`, its `L'` is the neighbour of the line and lies in the class where the line is counted, and `nbrIso` is an
isometry of `ℚ¹⁶ ⊕ U` carrying `L' ⊕ U` onto the lattice plus the plane. -/
theorem line_step (i : Fin 2) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {vb : Fin 16 → ZMod p} (hvb : vb ∈ lineVecs p) :
    ∃ K : KneserData (halfDot 16), K.L = latA (classGen i) ∧ K.p = p ∧
      (∃ v, IsLift (classGen i) p vb v ∧ K.v = toQ 16 v) ∧
      (∀ v, IsLift (classGen i) p vb v → K.L' = nbrOf (classGen i) p v) ∧
      (∀ j, InClass p (classGen i) vb j ↔ cls16 K.L' = j) ∧
      (plusU K.L').map (nbrIso (halfDot 16) p K.v K.y).toAddMonoidHom = plusU (latA (classGen i)) ∧
      ∀ X Y, formU (halfDot 16) (nbrIso (halfDot 16) p K.v K.y X) (nbrIso (halfDot 16) p K.v K.y Y) =
        formU (halfDot 16) X Y := by
  simp only [lineVecs, Finset.mem_filter, Finset.mem_univ, true_and] at hvb
  obtain ⟨K, hL, hKp, ⟨v, hv, hKv⟩, hK⟩ := kneser_on_line (classCert i).horth (classCert i).hdbl (classGen_cov i) hp2
    hvb.1 hvb.2
  have h1 := (kneser_plane K).1
  have h2 := (kneser_plane K).2.2.1
  rw [hL, hKp] at h1
  rw [hKp] at h2
  exact ⟨K, hL, hKp, ⟨v, hv, hKv⟩, hK, fun j => by rw [hK v hv]; exact inClass_iff hp2 hv j, h1, h2⟩

/-- **Every line counted at `2` is a step with its map.** -/
theorem line_step_two (i : Fin 2) {c : Fin 16 → ZMod 2} (hc : c ∈ lines2 (classCert i).G) :
    ∃ K : KneserData (halfDot 16), K.L = latA (classGen i) ∧ K.p = 2 ∧
      (∃ v, IsLift2 (classCert i) c v ∧ K.v = toQ 16 v) ∧
      (∀ v, IsLift2 (classCert i) c v → K.L' = nbr2 (classGen i) v) ∧
      (∀ j, InClass2 (classCert i) c j ↔ cls16 K.L' = j) ∧
      (plusU K.L').map (nbrIso (halfDot 16) (2 : ℕ) K.v K.y).toAddMonoidHom = plusU (latA (classGen i)) ∧
      ∀ X Y, formU (halfDot 16) (nbrIso (halfDot 16) (2 : ℕ) K.v K.y X) (nbrIso (halfDot 16) (2 : ℕ) K.v K.y Y) =
        formU (halfDot 16) X Y := by
  obtain ⟨K, hL, hKp, ⟨v, hv, hKv⟩, hK⟩ := kneser_on_line_two (classCert i) hc
  have h1 := (kneser_plane K).1
  have h2 := (kneser_plane K).2.2.1
  rw [hL, hKp] at h1
  rw [hKp] at h2
  exact ⟨K, hL, hKp, ⟨v, hv, hKv⟩, hK, fun j => by rw [hK v hv]; exact inClass2_iff hv j, h1, h2⟩

/-! ## 4. The neighbours reached by steps, and their number -/

/-- The lattices reached from `A` by a Kneser step at `p`. -/
def StepNbrs (p : ℕ) (A : AddSubgroup V16) : Set (AddSubgroup V16) :=
  {A' | ∃ K : KneserData (halfDot 16), K.L = A ∧ K.p = p ∧ K.L' = A'}

/-- Kneser's `L'` for `½ x · y` is the intrinsic neighbour of `RH.D16Rung.nbV`. -/
theorem kneserL'_eq_nbV (A : AddSubgroup V16) (p : ℕ) (v : V16) : kneserL' (halfDot 16) A p v = nbV A p v := by
  unfold kneserL' nbV
  congr 1
  ext x
  constructor
  · rintro ⟨hx, z, hz⟩
    refine ⟨hx, z, ?_⟩
    rw [halfDot_apply] at hz
    linarith
  · rintro ⟨hx, z, hz⟩
    refine ⟨hx, z, ?_⟩
    rw [halfDot_apply]
    linarith

/-- The `v` of a Kneser step is admissible. -/
theorem admV_of_step (K : KneserData (halfDot 16)) : AdmV K.L K.p K.v := by
  obtain ⟨z, hz⟩ := K.hvv
  refine ⟨K.hv, fun h => ?_, z, by rw [halfDot_apply] at hz; linarith⟩
  obtain ⟨m, hm⟩ := K.integral K.y K.hy _ h
  rw [map_smul, K.hyv, smul_eq_mul, mul_one] at hm
  have h1 : (K.p : ℚ) * m = 1 := by rw [← hm, mul_inv_cancel₀ K.p_ne_zero]
  have h2 : ((K.p : ℕ) : ℤ) * m = ((1 : ℕ) : ℤ) := by exact_mod_cast h1
  have h3 : K.p ∣ 1 := Int.natCast_dvd_natCast.1 ⟨m, h2.symm⟩
  exact K.hp.one_lt.ne' (Nat.dvd_one.1 h3)

/-- **The neighbours reached by steps are the intrinsic neighbours**, for both classes at every prime. -/
theorem stepNbrs_eq_NbV (i : Fin 2) {p : ℕ} (hp : p.Prime) :
    StepNbrs p (latA (classGen i)) = NbV p (latA (classGen i)) := by
  ext A'
  constructor
  · rintro ⟨K, hL, hKp, rfl⟩
    have h := admV_of_step K
    rw [hL, hKp] at h
    refine ⟨K.v, h, ?_⟩
    rw [← kneserL'_eq_nbV, ← hL, ← hKp]
    rfl
  · rintro ⟨w, hw, rfl⟩
    by_cases hp2 : p = 2
    · subst hp2
      obtain ⟨c, hc, v, rfl, hv⟩ := lift2_of_admV (classCert i) hw
      obtain ⟨K, hL, hKp, -, hK⟩ := kneser_on_line_two (classCert i) hc
      exact ⟨K, hL, hKp, by rw [hK v hv, nbr2_eq_nbV]⟩
    · have : Fact p.Prime := ⟨hp⟩
      obtain ⟨v, rfl, hvb, hv⟩ := lift_of_admV hp2 hw
      obtain ⟨K, hL, hKp, -, hK, -⟩ := line_step i hp2 hvb
      exact ⟨K, hL, hKp, by rw [hK v hv, nbrOf_eq_nbV hp2 (classCert i) hv.1]⟩

theorem mem_steps_two (i : Fin 2) (j : Fin 2) (A' : AddSubgroup V16) :
    (A' ∈ StepNbrs 2 (latA (classGen i)) ∧ cls16 A' = j) ↔
      ∃ c, (c ∈ lines2 (classCert i).G ∧ InClass2 (classCert i) c j) ∧ lineNbr2 (classCert i) c = A' := by
  rw [stepNbrs_eq_NbV i Nat.prime_two]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hj⟩
    obtain ⟨c, hc, v, rfl, hv⟩ := lift2_of_admV (classCert i) hw
    rw [← nbr2_eq_nbV] at hj ⊢
    exact ⟨c, ⟨hc, (inClass2_iff hv j).2 hj⟩, lineNbr2_eq (classCert i) hc hv⟩
  · rintro ⟨c, ⟨hc, hj⟩, rfl⟩
    obtain ⟨v, hv⟩ := (classCert i).exists_lift2 hc
    rw [lineNbr2_eq (classCert i) hc hv]
    exact ⟨⟨toQ 16 v, admV_of_lift2 (classCert i) hc hv, nbr2_eq_nbV v⟩, (inClass2_iff hv j).1 hj⟩

theorem mem_steps_odd (i : Fin 2) (j : Fin 2) {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (A' : AddSubgroup V16) :
    (A' ∈ StepNbrs p (latA (classGen i)) ∧ cls16 A' = j) ↔
      ∃ vb, (vb ∈ lineVecs p ∧ InClass p (classGen i) vb j) ∧ lineNbr hp2 (classGen i) vb = A' := by
  rw [stepNbrs_eq_NbV i hp.out]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hj⟩
    obtain ⟨v, rfl, hvb, hv⟩ := lift_of_admV hp2 hw
    rw [← nbrOf_eq_nbV hp2 (classCert i) hv.1] at hj ⊢
    exact ⟨_, ⟨hvb, (inClass_iff hp2 hv j).2 hj⟩, lineNbr_eq hp2 hvb hv⟩
  · rintro ⟨vb, ⟨hvb, hj⟩, rfl⟩
    have hvb' := hvb
    simp only [lineVecs, Finset.mem_filter, Finset.mem_univ, true_and] at hvb'
    obtain ⟨v, hv⟩ := exists_lift (gen := classGen i) hp2 hvb'.1 hvb'.2
    rw [lineNbr_eq hp2 hvb hv]
    exact ⟨⟨toQ 16 v, admV_of_lift hp2 (classCert i) hvb'.1 hv, nbrOf_eq_nbV hp2 (classCert i) hv.1⟩,
      (inClass_iff hp2 hv j).1 hj⟩

/-- Each class reaches finitely many lattices at each prime. -/
theorem stepNbrs_finite (i j : Fin 2) {p : ℕ} (hp : p.Prime) :
    {A' | A' ∈ StepNbrs p (latA (classGen i)) ∧ cls16 A' = j}.Finite := by
  by_cases hp2 : p = 2
  · subst hp2
    refine (Set.finite_range (lineNbr2 (classCert i))).subset fun A' hA' => ?_
    obtain ⟨c, -, h⟩ := (mem_steps_two i j A').1 hA'
    exact ⟨c, h⟩
  · have : Fact p.Prime := ⟨hp⟩
    refine (Set.finite_range (lineNbr hp2 (classGen i))).subset fun A' hA' => ?_
    obtain ⟨c, -, h⟩ := (mem_steps_odd i j hp2 A').1 hA'
    exact ⟨c, h⟩

theorem count2_eq_card_steps (i j : Fin 2) :
    count2 (classCert i) j = Nat.card {A' | A' ∈ StepNbrs 2 (latA (classGen i)) ∧ cls16 A' = j} := by
  classical
  have key := card_eq_mul_of_fibres ((lines2 (classCert i).G).filter fun c => InClass2 (classCert i) c j)
    (lineNbr2 (classCert i)) {A' | A' ∈ StepNbrs 2 (latA (classGen i)) ∧ cls16 A' = j} 1
    (fun A' => by simp only [Finset.mem_filter]; exact mem_steps_two i j A') (fun l hl => ?_)
  · rw [one_mul] at key
    rw [← key]
    unfold count2
    congr
  · have hl' := (Finset.mem_filter.1 hl).1
    obtain ⟨v, hv⟩ := (classCert i).exists_lift2 hl'
    rw [Finset.card_eq_one]
    refine ⟨l, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨hl, rfl⟩, fun m hm => ?_⟩⟩
    obtain ⟨hm, hml⟩ := Finset.mem_filter.1 hm
    have hm' := (Finset.mem_filter.1 hm).1
    obtain ⟨v', hv'⟩ := (classCert i).exists_lift2 hm'
    rw [lineNbr2_eq _ hm' hv', lineNbr2_eq _ hl' hv, nbr2_eq_nbV, nbr2_eq_nbV] at hml
    exact (line_eq_of_nbV2 _ hl' hm' hv hv' hml.symm).symm

theorem genusNbr_eq_card_steps (i j : Fin 2) {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    genusNbr p i j = Nat.card {A' | A' ∈ StepNbrs p (latA (classGen i)) ∧ cls16 A' = j} := by
  classical
  have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
  have hlv : ∀ vb, vb ∈ lineVecs p ↔ vb ≠ 0 ∧ vb ⬝ᵥ vb = 0 := fun vb => by simp [lineVecs]
  have key := card_eq_mul_of_fibres ((lineVecs p).filter fun vb => InClass p (classGen i) vb j)
    (lineNbr hp2 (classGen i)) {A' | A' ∈ StepNbrs p (latA (classGen i)) ∧ cls16 A' = j} (p - 1)
    (fun A' => by simp only [Finset.mem_filter]; exact mem_steps_odd i j hp2 A') (fun l hl => ?_)
  · have h : vecCount p (classGen i) j =
        (p - 1) * Nat.card {A' | A' ∈ StepNbrs p (latA (classGen i)) ∧ cls16 A' = j} := by
      rw [← key]
      unfold vecCount
      congr
    rw [genusNbr_eq, h, Nat.mul_div_cancel_left _ hp1]
  · obtain ⟨hl', hlj⟩ := Finset.mem_filter.1 hl
    have hl2 := (hlv l).1 hl'
    obtain ⟨v, hv⟩ := exists_lift (gen := classGen i) hp2 hl2.1 hl2.2
    have hfib : ((lineVecs p).filter fun vb => InClass p (classGen i) vb j).filter
        (fun m => lineNbr hp2 (classGen i) m = lineNbr hp2 (classGen i) l) =
        ((Finset.univ : Finset (ZMod p)).filter (· ≠ 0)).image fun a => a • l := by
      ext m
      rw [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hm, hml⟩
        have hm' := (Finset.mem_filter.1 hm).1
        have hm2 := (hlv m).1 hm'
        obtain ⟨v', hv'⟩ := exists_lift (gen := classGen i) hp2 hm2.1 hm2.2
        rw [lineNbr_eq hp2 hm' hv', lineNbr_eq hp2 hl' hv, nbrOf_eq_nbV hp2 (classCert i) hv'.1,
          nbrOf_eq_nbV hp2 (classCert i) hv.1] at hml
        obtain ⟨a, ha, rfl⟩ := line_eq_of_nbV hp2 (classCert i) hl2.1 hm2.1 hv hv' hml.symm
        exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        have ha' := (Finset.mem_filter.1 ha).2
        have hml : a • l ∈ lineVecs p := (hlv _).2 ⟨smul_ne_zero ha' hl2.1, by
          rw [smul_dotProduct, dotProduct_smul, hl2.2, smul_zero, smul_zero]⟩
        have hv' : IsLift (classGen i) p (a • l) v := (isLift_smul_iff ha').2 hv
        exact ⟨Finset.mem_filter.2 ⟨hml, (inClass_smul p _ l j ha').2 hlj⟩, by
          rw [lineNbr_eq hp2 hml hv', lineNbr_eq hp2 hl' hv]⟩
    rw [hfib, Finset.card_image_of_injective _ (smul_left_injective (ZMod p) hl2.1), Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

/-- **The table of the rank-16 genus counts Kneser steps.** At every prime `p`, `(rank16 genusNbr).nbr p i j` is the
number of lattices of class `j` that a Kneser step at `p` reaches from the lattice of class `i`. -/
theorem nbr_eq_card_steps {p : ℕ} (hp : p.Prime) (i j : Fin 2) :
    (rank16 genusNbr).nbr p i j = Nat.card {A' | A' ∈ StepNbrs p (latA (classGen i)) ∧ cls16 A' = j} := by
  rw [rank16_nbr_eq_latNbr]
  by_cases hp2 : p = 2
  · subst hp2
    rw [← count2_eq_card_steps]
    fin_cases i <;> fin_cases j <;> rfl
  · have : Fact p.Prime := ⟨hp⟩
    rw [latNbr, if_neg hp2]
    exact genusNbr_eq_card_steps i j hp2

/-! ## 5. Steps along isometries, and the reverse step -/

/-- **A step is carried by an isometry of its lattice**: if `K.L` is isometric to `A`, there is a step from `A` at the same
prime whose neighbour is isometric to `K.L'` (`RH.ColourLattice.kneserMap`). -/
theorem step_transport (K : KneserData (halfDot 16)) {A : AddSubgroup V16} (h : IsIsom K.L A) :
    ∃ K' : KneserData (halfDot 16), K'.L = A ∧ K'.p = K.p ∧ IsIsom K.L' K'.L' := by
  obtain ⟨g, hg⟩ := isIsom_iff_act.1 h
  have hB : ∀ x x', halfDot 16 (g.1 x) (g.1 x') = halfDot 16 x x' := fun x x' => by
    rw [halfDot_apply, halfDot_apply, g.2]
  refine ⟨RH.ColourLattice.kneserMap g.1 hB K, hg, rfl, isIsom_iff_act.2 ⟨g, ?_⟩⟩
  rw [RH.ColourLattice.kneserMap_L']
  rfl

/-- **The reverse of a step between two classes**: a step from `A` at `p` into the class of `A''` gives a step from `A''`
at `p` into the class of `A` (`kneserReverse`, `kneserReverse_L'`). -/
theorem steps_reverse {A A'' : AddSubgroup V16} {p : ℕ}
    (h : ∃ K : KneserData (halfDot 16), K.L = A ∧ K.p = p ∧ IsIsom K.L' A'') :
    ∃ K : KneserData (halfDot 16), K.L = A'' ∧ K.p = p ∧ IsIsom K.L' A := by
  obtain ⟨K, hL, hKp, hi⟩ := h
  obtain ⟨K', hL', hKp', hi'⟩ := step_transport (kneserReverse K) (A := A'') hi
  rw [kneserReverse_L', hL] at hi'
  exact ⟨K', hL', hKp'.trans hKp, hi'.symm'⟩

/-- **Every Kneser step of the genus is counted.** If `K.L` is isometric to the lattice of class `i`, the entry of the
table from `i` to the class of `K.L'` is positive, at every prime. -/
theorem step_counted (K : KneserData (halfDot 16)) {i : Fin 2} (h : IsIsom K.L (latA (classGen i))) :
    0 < (rank16 genusNbr).nbr K.p i (cls16 K.L') := by
  obtain ⟨K', hL', hKp', hi'⟩ := step_transport K h
  rw [nbr_eq_card_steps K.hp]
  have := (stepNbrs_finite i (cls16 K.L') K.hp).to_subtype
  have : Nonempty {A' | A' ∈ StepNbrs K.p (latA (classGen i)) ∧ cls16 A' = cls16 K.L'} :=
    ⟨⟨K'.L', ⟨K', hL', hKp', rfl⟩, (cls16_of_isIsom hi').symm⟩⟩
  exact Nat.card_pos

/-- **At every prime a Kneser step of `E8 ⊕ E8` ends in `D16⁺`** (`RH.D16Rung.exists_d16_neighbour`,
`RH.D16Rung.d16_two_neighbour`). -/
theorem exists_step_d16 {p : ℕ} (hp : p.Prime) :
    ∃ K : KneserData (halfDot 16), K.L = latA H2 ∧ K.p = p ∧ IsIsom K.L' (latA d16Gen) := by
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨hc, hv, hD, -⟩ := d16_two_neighbour
    obtain ⟨K, hL, hKp, -, hK⟩ := kneser_on_line_two certH hc
    exact ⟨K, hL, hKp, by rw [hK _ hv, hD]; exact isIsom_refl _⟩
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨vb, hvb, ⟨v, hv, hD⟩, -⟩ := exists_d16_neighbour p hp2
    obtain ⟨K, hL, hKp, -, hK, -⟩ := line_step 0 hp2 hvb
    exact ⟨K, hL, hKp, by rw [hK v hv]; exact hD.symm'⟩

/-- **Both cross counts are positive at every prime**: the step from `E8 ⊕ E8` to `D16⁺`, and its reverse. -/
theorem nbr_cross_pos {p : ℕ} (hp : p.Prime) :
    0 < (rank16 genusNbr).nbr p 0 1 ∧ 0 < (rank16 genusNbr).nbr p 1 0 := by
  have hs := exists_step_d16 hp
  obtain ⟨K, hL, hKp, hi⟩ := hs
  obtain ⟨K', hL', hKp', hi'⟩ := steps_reverse ⟨K, hL, hKp, hi⟩
  have h1 := step_counted K (i := 0) (by rw [hL]; exact isIsom_refl _)
  have h2 := step_counted K' (i := 1) (by rw [hL']; exact isIsom_refl _)
  rw [cls16_of_isIsom hi, hKp, show cls16 (latA d16Gen) = 1 from cls16_classGen 1] at h1
  rw [cls16_of_isIsom hi', hKp', show cls16 (latA H2) = 0 from cls16_classGen 0] at h2
  exact ⟨h1, h2⟩

/-- **The neighbour graph of the lattices' own table is connected at every prime** (`RH.ShtukaFamily.Connected`). -/
theorem connected_lattices {p : ℕ} (hp : p.Prime) : RH.ShtukaFamily.Connected (rank16 genusNbr) p := by
  obtain ⟨h01, h10⟩ := nbr_cross_pos hp
  intro s hs hne
  by_cases h0 : (0 : Fin 2) ∈ s
  · by_cases h1 : (1 : Fin 2) ∈ s
    · exfalso
      apply hne
      ext x
      fin_cases x
      · simpa using h0
      · simpa using h1
    · exact ⟨0, h0, 1, h1, h01⟩
  · obtain ⟨x, hx⟩ := hs
    have h1 : (1 : Fin 2) ∈ s := by
      fin_cases x
      · exact absurd hx h0
      · exact hx
    exact ⟨1, h1, 0, h0, h10⟩

/-! ## 6. Reciprocity -/

/-- The steps from `D16⁺` into class `0` are the neighbours isometric to `E8 ⊕ E8`. -/
theorem nbr_one_zero_eq {p : ℕ} (hp : p.Prime) :
    (rank16 genusNbr).nbr p 1 0 = nbCount p (latA d16Gen) (latA H2) := by
  rw [nbr_eq_card_steps hp, stepNbrs_eq_NbV 1 hp]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun A' => and_congr_right fun _ => ?_)
  rw [cls16_eq_zero, ← isIsom_iff_act]
  exact ⟨fun h => h.symm', fun h => h.symm'⟩

/-- The steps from `E8 ⊕ E8` that end in `D16⁺` are among those that leave class `0`. -/
theorem d16_nbrs_subset {p : ℕ} (hp : p.Prime) :
    {A' | A' ∈ NbV p (latA H2) ∧ ∃ g : isoGroup, actL g (latA d16Gen) = A'} ⊆
      {A' | A' ∈ StepNbrs p (latA (classGen 0)) ∧ cls16 A' = 1} := by
  rintro A' ⟨h, hg⟩
  rw [Set.mem_ofPred_eq, stepNbrs_eq_NbV 0 hp]
  refine ⟨h, ?_⟩
  rw [← cls16_of_isIsom (isIsom_iff_act.2 hg)]
  exact cls16_classGen 1

/-- **Half of reciprocity, at every prime**: `N_p(D16⁺, E8 ⊕ E8) |Aut (E8 ⊕ E8)| ≤ N_p(E8 ⊕ E8, not E8 ⊕ E8) |Aut D16⁺|`,
with the orders of the table. -/
theorem offdiag_le {p : ℕ} (hp : p.Prime) :
    (rank16 genusNbr).nbr p 1 0 * (rank16 genusNbr).aut 0 ≤
      (rank16 genusNbr).nbr p 0 1 * (rank16 genusNbr).aut 1 := by
  have h1 : (rank16 genusNbr).nbr p 1 0 * (rank16 genusNbr).aut 0 =
      nbCount p (latA H2) (latA d16Gen) * (rank16 genusNbr).aut 1 := by
    rw [nbr_one_zero_eq hp]
    exact (nbCount_balanced hp).symm
  rw [h1]
  refine Nat.mul_le_mul_right _ ?_
  rw [nbr_eq_card_steps hp]
  exact Nat.card_mono (stepNbrs_finite 0 1 hp) (d16_nbrs_subset hp)

/-- **What `BalancedAt` says about steps.** The lattices' own table is reciprocal at `p` exactly when every Kneser step
from `E8 ⊕ E8` at `p` that does not end in `E8 ⊕ E8` ends in `D16⁺`. -/
theorem balancedAt_iff_steps {p : ℕ} (hp : p.Prime) :
    BalancedAt (rank16 genusNbr) p ↔
      ∀ K : KneserData (halfDot 16), K.L = latA H2 → K.p = p → ¬ IsIsom K.L' (latA H2) →
        IsIsom K.L' (latA d16Gen) := by
  have hfin := stepNbrs_finite 0 1 hp
  have hsub := d16_nbrs_subset hp
  have h10 : (rank16 genusNbr).nbr p 1 0 * (rank16 genusNbr).aut 0 =
      nbCount p (latA H2) (latA d16Gen) * (rank16 genusNbr).aut 1 := by
    rw [nbr_one_zero_eq hp]
    exact (nbCount_balanced hp).symm
  have hcard : (rank16 genusNbr).nbr p 0 1 =
      {A' | A' ∈ StepNbrs p (latA (classGen 0)) ∧ cls16 A' = 1}.ncard := nbr_eq_card_steps hp 0 1
  have hcard' : nbCount p (latA H2) (latA d16Gen) =
      {A' | A' ∈ NbV p (latA H2) ∧ ∃ g : isoGroup, actL g (latA d16Gen) = A'}.ncard := rfl
  constructor
  · intro hb K hL hKp hK
    have h := hb 0 1
    rw [h10] at h
    have h' := Nat.eq_of_mul_eq_mul_right ((rank16 genusNbr).aut_pos 1) h
    rw [hcard, hcard'] at h'
    have heq := Set.eq_of_subset_of_ncard_le hsub h'.le hfin
    have hmem : K.L' ∈ {A' | A' ∈ StepNbrs p (latA (classGen 0)) ∧ cls16 A' = 1} :=
      ⟨⟨K, hL, hKp, rfl⟩, cls16_eq_one.2 hK⟩
    rw [← heq] at hmem
    exact (isIsom_iff_act.2 hmem.2).symm'
  · intro hK
    have heq : {A' | A' ∈ NbV p (latA H2) ∧ ∃ g : isoGroup, actL g (latA d16Gen) = A'} =
        {A' | A' ∈ StepNbrs p (latA (classGen 0)) ∧ cls16 A' = 1} := by
      refine hsub.antisymm ?_
      rintro A' ⟨hA', h1⟩
      have hA'' := hA'
      obtain ⟨K, hL, hKp, rfl⟩ := hA'
      rw [stepNbrs_eq_NbV 0 hp] at hA''
      exact ⟨hA'', isIsom_iff_act.1 (hK K hL hKp (cls16_eq_one.1 h1)).symm'⟩
    have h01 : (rank16 genusNbr).nbr p 0 1 * (rank16 genusNbr).aut 1 =
        (rank16 genusNbr).nbr p 1 0 * (rank16 genusNbr).aut 0 := by
      rw [h10, hcard, hcard', heq]
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact h01
    · exact h01.symm
    · rfl

/-- **At `2` every step of `E8 ⊕ E8` ends in `E8 ⊕ E8` or in `D16⁺`**: the table at `2` is reciprocal
(`RH.D16Rung.balancedAt_lattices_two`). -/
theorem two_steps_d16 (K : KneserData (halfDot 16)) (hL : K.L = latA H2) (hKp : K.p = 2) :
    IsIsom K.L' (latA H2) ∨ IsIsom K.L' (latA d16Gen) :=
  or_iff_not_imp_left.2 ((balancedAt_iff_steps Nat.prime_two).1 balancedAt_lattices_two K hL hKp)

/-! ## 7. The shtuka of rank 16 with the lattices' own counts -/

/-- **The member `k = 2` of the shtuka family with the lattices' own counts**, with no spectral hypothesis: Kneser's count
is `RH.D16Rung.latNbr_rows`. -/
noncomputable def latShtuka : RH.ShtukaFamily.Shtuka 2 where
  G := rank16 genusNbr
  rank_eq := rfl
  nonempty := ⟨(0 : Fin 2)⟩
  kneser p hp i := by
    have hN : RH.ShtukaFamily.photonCount (8 * 2) p = d16Neighbours p := rfl
    rw [hN, rank16_nbr_eq_latNbr]
    obtain ⟨h0, h1⟩ := latNbr_rows p hp
    show ∑ j : Fin 2, latNbr p i j = _
    rw [Fin.sum_univ_two]
    fin_cases i
    · exact h0
    · exact h1

/-- **The gap on the lattices' own table**: an eigenvector orthogonal to the constants for the mass has eigenvalue below
the photon count, at every prime. -/
theorem eigen_lt_lattices {p : ℕ} (hp : p.Prime) (v : Fin 2 → ℚ) (lam : ℚ)
    (hv : (heckeAt (rank16 genusNbr) p).mulVec v = lam • v) (hne : v ≠ 0)
    (hperp : ∑ i, v i / ((rank16 genusNbr).aut i : ℚ) = 0) : lam < RH.ShtukaFamily.photonCount 16 p :=
  RH.ShtukaFamily.eigen_lt_of_connected latShtuka p hp (connected_lattices hp) v lam hv hne hperp

/-- **Every Kneser step of the rank-16 genus is an absolute shtuka, with its map.** For a step `K` whose lattice is
isometric to `E8 ⊕ E8` or `D16⁺`, at any prime, and the Frobenius equation of the table (`GlobalHolonomy`): an absolute
shtuka on `K`'s modification with the lattices' table as moduli, and the isometry `nbrIso` carrying `L' ⊕ U` onto
`L ⊕ U`. The positivity asked for by `RH.AbsoluteShtuka.ofShtuka` is `step_counted`. -/
theorem lattice_absShtuka (hG : GlobalHolonomy (rank16 genusNbr)) (K : KneserData (halfDot 16)) {i : Fin 2}
    (h : IsIsom K.L (latA (classGen i))) :
    ∃ X : AbsShtuka V16, X.toLegModification = K.toLegModification ∧ X.leg = K.p ∧
      X.moduli = ofGenus (rank16 genusNbr) ∧
      (plusU X.L').map (nbrIso (halfDot 16) X.leg K.v K.y).toAddMonoidHom = plusU X.L ∧
      ∀ Y Z, formU (halfDot 16) (nbrIso (halfDot 16) X.leg K.v K.y Y) (nbrIso (halfDot 16) X.leg K.v K.y Z) =
        formU (halfDot 16) Y Z := by
  have hc : 0 < latShtuka.G.nbr K.p (cls16 K.L) (cls16 K.L') := by
    rw [cls16_of_isIsom h, cls16_classGen]
    exact step_counted K h
  exact ⟨ofShtuka K latShtuka cls16 hc hG, rfl, rfl, rfl, (kneser_plane K).1, (kneser_plane K).2.2.1⟩

/-- **At every prime, the absolute shtuka from `E8 ⊕ E8` to `D16⁺`, with its map.** -/
theorem e8e8_d16_absShtuka (hG : GlobalHolonomy (rank16 genusNbr)) {p : ℕ} (hp : p.Prime) :
    ∃ (X : AbsShtuka V16) (v y : V16), X.L = latA H2 ∧ IsIsom X.L' (latA d16Gen) ∧ X.leg = p ∧
      X.moduli = ofGenus (rank16 genusNbr) ∧
      (plusU X.L').map (nbrIso (halfDot 16) p v y).toAddMonoidHom = plusU (latA H2) := by
  obtain ⟨K, hL, hKp, hi⟩ := exists_step_d16 hp
  obtain ⟨X, hX, hleg, hm, hmap, -⟩ := lattice_absShtuka hG K (i := 0) (by rw [hL]; exact isIsom_refl _)
  have h1 : X.L = K.L := congrArg LegModification.L hX
  have h2 : X.L' = K.L' := congrArg LegModification.L' hX
  rw [h1, hL, hleg, hKp] at hmap
  exact ⟨X, K.v, K.y, h1.trans hL, h2 ▸ hi, hleg.trans hKp, hm, hmap⟩

/-- The same from the two named inputs of the record: the Chenevier–Lannes spectrum of the lattices' own counts and
Deligne's representation of `Δ` (`RH.Rank16Holonomy.globalHolonomy_rank16_of_nodes`). -/
theorem e8e8_d16_absShtuka_of_nodes (hCL : RH.Rank16Holonomy.CLSpectrum genusNbr) (ℓ : ℕ) [Fact ℓ.Prime]
    (hD : RH.Rank16Holonomy.DeligneDelta ℓ) {p : ℕ} (hp : p.Prime) :
    ∃ (X : AbsShtuka V16) (v y : V16), X.L = latA H2 ∧ IsIsom X.L' (latA d16Gen) ∧ X.leg = p ∧
      X.moduli = ofGenus (rank16 genusNbr) ∧
      (plusU X.L').map (nbrIso (halfDot 16) p v y).toAddMonoidHom = plusU (latA H2) :=
  e8e8_d16_absShtuka (RH.Rank16Holonomy.globalHolonomy_rank16_of_nodes genusNbr hCL ℓ hD) hp

end RH.PlaneJoins

#print axioms RH.PlaneJoins.kneser_on_line
#print axioms RH.PlaneJoins.lift_of_step
#print axioms RH.PlaneJoins.kneser_on_line_two
#print axioms RH.PlaneJoins.cls16_of_isIsom
#print axioms RH.PlaneJoins.cls16_classGen
#print axioms RH.PlaneJoins.line_step
#print axioms RH.PlaneJoins.line_step_two
#print axioms RH.PlaneJoins.stepNbrs_eq_NbV
#print axioms RH.PlaneJoins.stepNbrs_finite
#print axioms RH.PlaneJoins.nbr_eq_card_steps
#print axioms RH.PlaneJoins.step_transport
#print axioms RH.PlaneJoins.steps_reverse
#print axioms RH.PlaneJoins.step_counted
#print axioms RH.PlaneJoins.exists_step_d16
#print axioms RH.PlaneJoins.nbr_cross_pos
#print axioms RH.PlaneJoins.connected_lattices
#print axioms RH.PlaneJoins.nbr_one_zero_eq
#print axioms RH.PlaneJoins.offdiag_le
#print axioms RH.PlaneJoins.balancedAt_iff_steps
#print axioms RH.PlaneJoins.two_steps_d16
#print axioms RH.PlaneJoins.latShtuka
#print axioms RH.PlaneJoins.eigen_lt_lattices
#print axioms RH.PlaneJoins.lattice_absShtuka
#print axioms RH.PlaneJoins.e8e8_d16_absShtuka
#print axioms RH.PlaneJoins.e8e8_d16_absShtuka_of_nodes
