import Mathlib
import Vendor.Whole.Dec24.D16Rung.KneserCount
import Vendor.Whole.Dec24.D16Rung.Gap

/-!
# The rank-16 neighbour counts, from the lattices

Tom, 2026-12-24: "Define the counts from the lattices, find a D16⁺-neighbour per odd p".

`RH.GluedGenus.rank16 nbrOdd` takes the neighbour counts at odd primes as free data. This file defines them from the two
lattices, `E8 ⊕ E8` (Construction A of Hamming ⊕ Hamming) and `D16⁺` (Construction A of `d₁₆⁺`), in `ℚ¹⁶` with the form
`½ x · y`, at every odd prime `p`.

* **The neighbour of a line** (`Lv`, `nbrOf`, `IsLift`). For `v ∈ L`, `L_v = {y ∈ L : p ∣ y · v}` and the neighbour is
  `L_v + ℤ · v/p`. An admissible lift of an isotropic `v̄ ∈ 𝔽_p¹⁶ = L/pL` is a `v ∈ L` reducing to a nonzero multiple of
  `v̄` with `p² ∣ v · v`.
* **It is the neighbour of the line**: every isotropic `v̄ ≠ 0` has an admissible lift (`exists_lift`), and any two lifts
  of the same line give the same lattice (`nbrOf_eq_of_lift`). So `L_v + ℤ v/p` depends only on the line.
* **The class of a neighbour** (`IsIsom`, `ClassE8E8`): a linear isometry of `ℚ¹⁶` carries it onto `E8 ⊕ E8`. Class `0`
  is that, class `1` is its negation; `D16⁺` is in class `1` (`D16Neighbour`), and by Witt's classification (cited, not
  proved here) every neighbour in class `1` is `D16⁺`.
* **The counts** (`lineVecs`, `vecCount`, `genusNbr`): the isotropic lines of `L/pL` by the class of their neighbour,
  counted as vectors and divided by `p − 1` (`dvd_vecCount`: the count of vectors is divisible, from the free action of
  `𝔽_p^×`, `dvd_card_of_smul_closed`).
* **Kneser's count for these counts** (`genusNbr_row`, `ward_rows_genusNbr`): at every odd prime each class has
  `d16Neighbours p` neighbours, from `RH.D16Rung.sumSq16_isotropic`.
* **The walk** (`massGap_genusNbr`): on `rank16 genusNbr`, at every odd prime, the constants are the vacuum, the spectrum
  of `H_p` is `{0, a + b}` with `a`, `b` the two cross counts, and the vacuum is unique once `a + b ≠ 0`.
-/

set_option autoImplicit false

namespace RH.D16Rung

open Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.GluedGenus RH.Rank16Holonomy

/-! ## 1. Lattices in `ℚⁿ`, neighbours, isometry -/

section Defs

variable {n k : ℕ}

/-- `ℤⁿ → ℚⁿ`. -/
def toQ (n : ℕ) : (Fin n → ℤ) →+ (Fin n → ℚ) := AddMonoidHom.compLeft (Int.castAddHom ℚ) (Fin n)

theorem toQ_apply (y : Fin n → ℤ) (i : Fin n) : toQ n y i = (y i : ℚ) := rfl

theorem toQ_dot (y y' : Fin n → ℤ) : toQ n y ⬝ᵥ toQ n y' = ((y ⬝ᵥ y' : ℤ) : ℚ) := by
  simp [dotProduct, toQ_apply]

theorem toQ_injective : Function.Injective (toQ n) := fun y y' h => funext fun i => by
  have := congrFun h i
  simpa [toQ_apply] using this

/-- Construction A of a binary code, in `ℚⁿ`. -/
def latA (gen : Matrix (Fin k) (Fin n) (ZMod 2)) : AddSubgroup (Fin n → ℚ) := (constrA gen).map (toQ n)

theorem mem_latA {gen : Matrix (Fin k) (Fin n) (ZMod 2)} {x : Fin n → ℚ} :
    x ∈ latA gen ↔ ∃ y ∈ constrA gen, toQ n y = x := AddSubgroup.mem_map

/-- `L_v = {y ∈ L : p ∣ y · v}`. -/
def Lv (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (p : ℕ) (v : Fin n → ℤ) : AddSubgroup (Fin n → ℤ) where
  carrier := {y | y ∈ constrA gen ∧ (p : ℤ) ∣ y ⬝ᵥ v}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨add_mem ha hb, by rw [add_dotProduct]; exact dvd_add ha' hb'⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨neg_mem ha, by rw [neg_dotProduct]; exact (dvd_neg).2 ha'⟩

theorem mem_Lv {gen : Matrix (Fin k) (Fin n) (ZMod 2)} {p : ℕ} {v y : Fin n → ℤ} :
    y ∈ Lv gen p v ↔ y ∈ constrA gen ∧ (p : ℤ) ∣ y ⬝ᵥ v := Iff.rfl

/-- **The Kneser neighbour along `v`**: `L_v + ℤ · v/p`, in `ℚⁿ`. -/
def nbrOf (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (p : ℕ) (v : Fin n → ℤ) : AddSubgroup (Fin n → ℚ) :=
  (Lv gen p v).map (toQ n) ⊔ AddSubgroup.zmultiples ((p : ℚ)⁻¹ • toQ n v)

/-- `v` is an admissible lift of the line of `v̄`: a vector of `L` reducing to a nonzero multiple of `v̄`, with
`p² ∣ v · v`. -/
def IsLift (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (p : ℕ) (vb : Fin n → ZMod p) (v : Fin n → ℤ) : Prop :=
  v ∈ constrA gen ∧ (∃ a : ZMod p, a ≠ 0 ∧ redModP n p v = a • vb) ∧ ((p : ℤ) ^ 2 ∣ v ⬝ᵥ v)

/-- `A` and `B` are isometric: a linear isometry of `ℚⁿ` carries `A` onto `B`. -/
def IsIsom (A B : AddSubgroup (Fin n → ℚ)) : Prop :=
  ∃ f : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ), (∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ y) ∧ A.map f.toAddMonoidHom = B

/-- Isometry composes. -/
theorem IsIsom.trans {A B C : AddSubgroup (Fin n → ℚ)} (h₁ : IsIsom A B) (h₂ : IsIsom B C) : IsIsom A C := by
  obtain ⟨f, hf, rfl⟩ := h₁
  obtain ⟨g, hg, rfl⟩ := h₂
  refine ⟨g ∘ₗ f, fun x y => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hg, hf], ?_⟩
  rw [AddSubgroup.map_map]
  rfl

end Defs

/-! ## 2. The neighbour depends only on the line -/

section Lifts

variable {n k p : ℕ} [Fact p.Prime] {gen : Matrix (Fin k) (Fin n) (ZMod 2)}

theorem intCast_eq_zero_iff (z : ℤ) : (z : ZMod p) = 0 ↔ (p : ℤ) ∣ z := ZMod.intCast_zmod_eq_zero_iff_dvd z p

/-- With a lift, `L_v` is `{y ∈ L : ȳ · v̄ = 0}`. -/
theorem mem_Lv_of_lift {vb : Fin n → ZMod p} {v y : Fin n → ℤ} (h : IsLift gen p vb v) :
    y ∈ Lv gen p v ↔ y ∈ constrA gen ∧ redModP n p y ⬝ᵥ vb = 0 := by
  obtain ⟨-, ⟨a, ha, hav⟩, -⟩ := h
  rw [mem_Lv, ← intCast_eq_zero_iff, redModP_dot, hav, dotProduct_smul, smul_eq_mul]
  exact and_congr_right fun _ => ⟨fun h => (mul_eq_zero.1 h).resolve_left ha, fun h => by rw [h, mul_zero]⟩

/-- Two lifts of one line have the same `L_v`. -/
theorem Lv_eq_of_lift {vb : Fin n → ZMod p} {v v' : Fin n → ℤ} (h : IsLift gen p vb v) (h' : IsLift gen p vb v') :
    Lv gen p v = Lv gen p v' := by
  ext y
  rw [mem_Lv_of_lift h, mem_Lv_of_lift h']

theorem nbrOf_le_of_lift (hp2 : p ≠ 2) {vb : Fin n → ZMod p} {v v' : Fin n → ℤ} (h : IsLift gen p vb v)
    (h' : IsLift gen p vb v') : nbrOf gen p v' ≤ nbrOf gen p v := by
  refine sup_le ?_ ?_
  · rw [← Lv_eq_of_lift h h']
    exact le_sup_left
  · rw [AddSubgroup.zmultiples_le]
    obtain ⟨hv, ⟨a, ha, hav⟩, hvv⟩ := h
    obtain ⟨hv', ⟨a', ha', hav'⟩, hvv'⟩ := h'
    -- `v' = m v + p z`
    set m : ℤ := ((a' * a⁻¹ : ZMod p).val : ℤ) with hm
    have hmp : (m : ZMod p) = a' * a⁻¹ := by rw [hm]; simp
    have hm0 : (m : ZMod p) ≠ 0 := by rw [hmp]; exact mul_ne_zero ha' (inv_ne_zero ha)
    have hred : redModP n p (v' - m • v) = 0 := by
      rw [map_sub, map_zsmul, hav, hav', ← Int.cast_smul_eq_zsmul (ZMod p), smul_smul, hmp, mul_assoc,
        inv_mul_cancel₀ ha, mul_one, sub_self]
    obtain ⟨z, hz, hzv⟩ := (redModP_eq_zero_iff hp2 gen (sub_mem hv' (AddSubgroup.zsmul_mem _ hv m))).1 hred
    have hv'eq : v' = m • v + (p : ℤ) • z := by rw [← hzv]; abel
    -- `z ∈ L_v`
    have hzL : z ∈ Lv gen p v := by
      refine ⟨hz, ?_⟩
      obtain ⟨s, hs⟩ := hvv
      obtain ⟨s', hs'⟩ := hvv'
      have hexp : v' ⬝ᵥ v' = m ^ 2 * (v ⬝ᵥ v) + 2 * m * p * (z ⬝ᵥ v) + p ^ 2 * (z ⬝ᵥ z) := by
        rw [hv'eq]
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          dotProduct_comm z v]
        ring
      have h2 : (p : ℤ) ^ 2 ∣ 2 * m * p * (z ⬝ᵥ v) :=
        ⟨s' - m ^ 2 * s - z ⬝ᵥ z, by linear_combination -hexp + hs' - m ^ 2 * hs⟩
      have h3 : (p : ℤ) ∣ 2 * m * (z ⬝ᵥ v) := by
        obtain ⟨t, ht⟩ := h2
        refine ⟨t, ?_⟩
        have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
        apply mul_left_cancel₀ hp0
        linear_combination ht
      have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
      rcases hpr.dvd_or_dvd h3 with h4 | h4
      · rcases hpr.dvd_or_dvd h4 with h5 | h5
        · exfalso
          have : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h5
          have h2le : 2 ≤ p := (Fact.out : p.Prime).two_le
          have : p ≤ 2 := by exact_mod_cast this
          exact hp2 (le_antisymm this h2le)
        · exact absurd ((intCast_eq_zero_iff m).2 h5) hm0
      · exact h4
    have hw : (p : ℚ)⁻¹ • toQ n v' = m • ((p : ℚ)⁻¹ • toQ n v) + toQ n z := by
      rw [hv'eq, map_add, map_zsmul, map_zsmul, smul_add, smul_comm, ← Int.cast_smul_eq_zsmul ℚ (p : ℤ),
        smul_smul]
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      rw [show (p : ℚ)⁻¹ * ((p : ℤ) : ℚ) = 1 by push_cast; exact inv_mul_cancel₀ hp0, one_smul]
    rw [hw]
    exact add_mem (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)) m)
      (AddSubgroup.mem_sup_left (AddSubgroup.mem_map_of_mem _ hzL))

/-- **The neighbour depends only on the line**: two admissible lifts give the same lattice. -/
theorem nbrOf_eq_of_lift (hp2 : p ≠ 2) {vb : Fin n → ZMod p} {v v' : Fin n → ℤ} (h : IsLift gen p vb v)
    (h' : IsLift gen p vb v') : nbrOf gen p v = nbrOf gen p v' :=
  le_antisymm (nbrOf_le_of_lift hp2 h' h) (nbrOf_le_of_lift hp2 h h')

/-- **Every isotropic line has an admissible lift**, at an odd prime. -/
theorem exists_lift (hp2 : p ≠ 2) {vb : Fin n → ZMod p} (hne : vb ≠ 0) (hiso : vb ⬝ᵥ vb = 0) :
    ∃ v, IsLift gen p vb v := by
  obtain ⟨y, hy, hyr⟩ := redModP_surjective hp2 gen vb
  obtain ⟨i, hi⟩ : ∃ i, vb i ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hyy : (p : ℤ) ∣ y ⬝ᵥ y := by
    rw [← intCast_eq_zero_iff, redModP_dot, hyr, hiso]
  obtain ⟨m, hm⟩ := hyy
  have hyi : (y i : ZMod p) = vb i := by rw [← hyr]; rfl
  have h4 : (4 * (y i : ZMod p)) ≠ 0 := by
    refine mul_ne_zero ?_ (by rw [hyi]; exact hi)
    have h2 := RH.HurwitzShtuka.two_ne_zero_zmod (p := p) hp2
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  set l : ℤ := ((-(m : ZMod p) * (4 * (y i : ZMod p))⁻¹).val : ℤ) with hl
  have hlv : (l : ZMod p) = -(m : ZMod p) * (4 * (y i : ZMod p))⁻¹ := by rw [hl]; simp
  set e : Fin n → ℤ := Pi.single i 1 with he
  refine ⟨y + (p * l : ℤ) • ((2 : ℤ) • e), add_mem hy (AddSubgroup.zsmul_mem _ (two_smul_mem gen e) _),
    ⟨1, one_ne_zero, ?_⟩, ?_⟩
  · rw [map_add, map_zsmul, hyr, one_smul]
    have : ((p * l : ℤ) : ZMod p) = 0 := by push_cast; simp
    rw [← Int.cast_smul_eq_zsmul (ZMod p), this, zero_smul, add_zero]
  · have hyi' : y ⬝ᵥ e = y i := by simp [he, dotProduct, Pi.single_apply]
    have hee : e ⬝ᵥ e = 1 := by simp [he, dotProduct, Pi.single_apply]
    have hexp : (y + (p * l : ℤ) • ((2 : ℤ) • e)) ⬝ᵥ (y + (p * l : ℤ) • ((2 : ℤ) • e)) =
        p * (m + 4 * l * y i) + p ^ 2 * (4 * l ^ 2) := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hyi', hee,
        dotProduct_comm e y, hm]
      ring
    rw [hexp]
    have hd : (p : ℤ) ∣ m + 4 * l * y i := by
      rw [← intCast_eq_zero_iff]
      push_cast
      rw [hlv]
      have hX : (4 * (y i : ZMod p)) * (4 * (y i : ZMod p))⁻¹ = 1 := mul_inv_cancel₀ h4
      linear_combination (-(m : ZMod p)) * hX
    obtain ⟨t, ht⟩ := hd
    exact ⟨t + 4 * l ^ 2, by rw [ht]; ring⟩

/-- A lift of a line is a lift of every nonzero multiple of it. -/
theorem isLift_smul_iff {vb : Fin n → ZMod p} {v : Fin n → ℤ} {a : ZMod p} (ha : a ≠ 0) :
    IsLift gen p (a • vb) v ↔ IsLift gen p vb v := by
  refine and_congr_right fun _ => and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨b * a, mul_ne_zero hb ha, by rw [h, smul_smul]⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨b * a⁻¹, mul_ne_zero hb (inv_ne_zero ha), by rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ ha, mul_one]⟩

end Lifts

/-! ## 3. Counting the lines by the class of their neighbour -/

section Count

/-- The free action of `K^×`: a set of nonzero vectors closed under nonzero scalars has `|K| − 1` dividing its size. -/
theorem dvd_card_of_smul_closed {K V : Type*} [Field K] [Fintype K] [DecidableEq K] [AddCommGroup V] [Module K V]
    [DecidableEq V] (S : Finset V) (h0 : (0 : V) ∉ S) (hS : ∀ v ∈ S, ∀ a : K, a ≠ 0 → a • v ∈ S) :
    (Fintype.card K - 1) ∣ S.card := by
  set U : Finset K := univ.filter (· ≠ 0) with hU
  have hUc : U.card = Fintype.card K - 1 := by
    rw [hU, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  let orb : V → Finset V := fun v => U.image fun a => a • v
  have horb_card : ∀ v ∈ S, (orb v).card = U.card := by
    intro v hv
    have hv0 : v ≠ 0 := fun h => h0 (h ▸ hv)
    exact Finset.card_image_of_injective _ (smul_left_injective K hv0)
  have hmem : ∀ v x, x ∈ orb v ↔ ∃ a : K, a ≠ 0 ∧ a • v = x := by
    intro v x
    simp [orb, hU]
  have horb_smul : ∀ v (a : K), a ≠ 0 → orb (a • v) = orb v := by
    intro v a ha
    ext x
    rw [hmem, hmem]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b * a, mul_ne_zero hb ha, by rw [smul_smul]⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b * a⁻¹, mul_ne_zero hb (inv_ne_zero ha), by rw [smul_smul, mul_assoc, inv_mul_cancel₀ ha, mul_one]⟩
  have hfib : ∀ v ∈ S, S.filter (fun x => orb x = orb v) = orb v := by
    intro v hv
    ext x
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨-, hx⟩
      rw [← hx, hmem]
      exact ⟨1, one_ne_zero, one_smul _ _⟩
    · intro hx
      obtain ⟨a, ha, rfl⟩ := (hmem v x).1 hx
      exact ⟨hS v hv a ha, horb_smul v a ha⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := orb) (t := S.image orb) fun x hx => Finset.mem_image_of_mem orb hx]
  have : ∀ b ∈ S.image orb, (S.filter fun x => orb x = b).card = U.card := by
    intro b hb
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hb
    rw [hfib v hv, horb_card v hv]
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, hUc]
  exact Dvd.intro_left _ rfl

variable (p : ℕ) [Fact p.Prime]

/-- The nonzero isotropic vectors of `𝔽_p¹⁶`: by `RH.D16Rung.kneserCount16`, the nonzero isotropic vectors of `L/pL`. -/
def lineVecs : Finset (Fin 16 → ZMod p) := univ.filter fun vb => vb ≠ 0 ∧ vb ⬝ᵥ vb = 0

/-- The neighbour of the line of `v̄` is isometric to `E8 ⊕ E8` (class `0`). By `nbrOf_eq_of_lift` the lift does not
matter. -/
def ClassE8E8 {k : ℕ} (gen : Matrix (Fin k) (Fin 16) (ZMod 2)) (vb : Fin 16 → ZMod p) : Prop :=
  ∃ v, IsLift gen p vb v ∧ IsIsom (nbrOf gen p v) (latA (hamPow 2))

/-- The class of the neighbour: `0` if it is `E8 ⊕ E8`, `1` if not. -/
def InClass {k : ℕ} (gen : Matrix (Fin k) (Fin 16) (ZMod 2)) (vb : Fin 16 → ZMod p) (j : Fin 2) : Prop :=
  if j = 0 then ClassE8E8 p gen vb else ¬ ClassE8E8 p gen vb

open Classical in
/-- The number of nonzero isotropic vectors of `L/pL` whose neighbour is in class `j`. -/
noncomputable def vecCount {k : ℕ} (gen : Matrix (Fin k) (Fin 16) (ZMod 2)) (j : Fin 2) : ℕ :=
  ((lineVecs p).filter fun vb => InClass p gen vb j).card

/-- `|lineVecs| = (p − 1) · d16Neighbours p` at an odd prime. -/
theorem card_lineVecs (hp2 : p ≠ 2) : (lineVecs p).card = (p - 1) * d16Neighbours p := by
  have h := sumSq16_isotropic (p := p) hp2
  have he : lineVecs p = ((univ : Finset (Fin 16 → ZMod p)).filter fun x => x ⬝ᵥ x = 0).erase 0 := by
    ext x
    simp [lineVecs, and_comm]
  have h0 : (0 : Fin 16 → ZMod p) ∈ (univ : Finset (Fin 16 → ZMod p)).filter fun x => x ⬝ᵥ x = 0 := by simp
  rw [he, Finset.card_erase_of_mem h0]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hc : 1 ≤ ((univ : Finset (Fin 16 → ZMod p)).filter fun x => x ⬝ᵥ x = 0).card :=
    Finset.card_pos.2 ⟨0, h0⟩
  zify [hp1, hc]
  exact h

/-- The two classes partition the lines. -/
theorem vecCount_add {k : ℕ} (gen : Matrix (Fin k) (Fin 16) (ZMod 2)) :
    vecCount p gen 0 + vecCount p gen 1 = (lineVecs p).card := by
  classical
  simp only [vecCount, InClass, show (1 : Fin 2) ≠ 0 by decide, if_false]
  convert Finset.card_filter_add_card_filter_not (s := lineVecs p) (fun vb => ClassE8E8 p gen vb) using 3
  simp

/-- The class of the neighbour does not change when the line's vector is scaled. -/
theorem inClass_smul {k : ℕ} (gen : Matrix (Fin k) (Fin 16) (ZMod 2)) (vb : Fin 16 → ZMod p) (j : Fin 2)
    {a : ZMod p} (ha : a ≠ 0) : InClass p gen (a • vb) j ↔ InClass p gen vb j := by
  have : ClassE8E8 p gen (a • vb) ↔ ClassE8E8 p gen vb := by
    simp only [ClassE8E8, isLift_smul_iff ha]
  unfold InClass
  split_ifs <;> simp [this]

/-- **`p − 1` divides each count of vectors**, so the counts of lines are whole numbers. -/
theorem dvd_vecCount {k : ℕ} (gen : Matrix (Fin k) (Fin 16) (ZMod 2)) (j : Fin 2) : (p - 1) ∣ vecCount p gen j := by
  classical
  have h := dvd_card_of_smul_closed (K := ZMod p) ((lineVecs p).filter fun vb => InClass p gen vb j) (by
      simp [lineVecs]) (by
      intro v hv a ha
      simp only [lineVecs, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨⟨smul_ne_zero ha hv.1.1, by rw [smul_dotProduct, dotProduct_smul, hv.1.2, smul_zero, smul_zero]⟩,
        (inClass_smul p gen v j ha).2 hv.2⟩)
  rw [ZMod.card] at h
  unfold vecCount
  convert h

/-- The two classes of rank 16 as codes: `0` is Hamming ⊕ Hamming (`E8 ⊕ E8`), `1` is `d₁₆⁺` (`D16⁺`). -/
def classGen : Fin 2 → Matrix (Fin 8) (Fin 16) (ZMod 2) := ![hamPow 2, d16Gen]

end Count

/-- **The neighbour counts of the rank-16 genus, from the lattices.** At a prime `p`, `genusNbr p i j` is the number of
isotropic lines of `L_i / p L_i` whose `p`-neighbour is in class `j` (`L_0 = E8 ⊕ E8`, `L_1 = D16⁺`); `0` at other `p`. -/
noncomputable def genusNbr (p : ℕ) (i j : Fin 2) : ℕ :=
  if hp : p.Prime then
    haveI : Fact p.Prime := ⟨hp⟩
    vecCount p (classGen i) j / (p - 1)
  else 0

theorem genusNbr_eq (p : ℕ) [hp : Fact p.Prime] (i j : Fin 2) :
    genusNbr p i j = vecCount p (classGen i) j / (p - 1) := by
  simp [genusNbr, hp.out]

/-- **Kneser's count for the lattices' own counts**: at every odd prime each class has `d16Neighbours p` neighbours. -/
theorem genusNbr_row (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (i : Fin 2) :
    genusNbr p i 0 + genusNbr p i 1 = d16Neighbours p := by
  rw [genusNbr_eq, genusNbr_eq]
  have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨a, ha⟩ := dvd_vecCount p (classGen i) 0
  obtain ⟨b, hb⟩ := dvd_vecCount p (classGen i) 1
  have hsum := vecCount_add p (classGen i)
  rw [card_lineVecs p hp2, ha, hb] at hsum
  rw [ha, hb, Nat.mul_div_cancel_left _ hp1, Nat.mul_div_cancel_left _ hp1]
  have : (p - 1) * (a + b) = (p - 1) * d16Neighbours p := by rw [mul_add]; exact hsum
  exact Nat.eq_of_mul_eq_mul_left hp1 this

/-- The row sums of `rank16 genusNbr` at every odd prime: the first half of `WardBalanced16`, for the lattices. -/
theorem ward_rows_genusNbr (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (i : Fin 2) :
    ∑ j, (rank16 genusNbr).nbr p i j = d16Neighbours p := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [rank16, if_neg hp2, Fin.sum_univ_two]
  exact genusNbr_row p hp2 i

/-- **The walk of the lattices' own counts** at every odd prime: the constants are the vacuum, the spectrum of `H_p` is
`{0, a + b}` with `a`, `b` the cross counts, and the vacuum is unique once `a + b ≠ 0`. -/
theorem massGap_genusNbr (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (ham16 genusNbr p).mulVec ![1, 1] = 0 ∧
    (∀ w, w ≠ 0 → ∀ E : ℚ, (ham16 genusNbr p).mulVec w = E • w →
      E = 0 ∨ E = (genusNbr p 0 1 : ℚ) + genusNbr p 1 0) ∧
    ((genusNbr p 0 1 : ℚ) + genusNbr p 1 0 ≠ 0 →
      ∀ w, (ham16 genusNbr p).mulVec w = 0 ↔ ∃ c : ℚ, w = c • ![1, 1]) := by
  have hw := ward_rows_genusNbr p hp hp2
  have hn : ∀ i j, (rank16 genusNbr).nbr p i j = genusNbr p i j := fun i j => by simp [hp2]
  refine ⟨ham16_vacuum_of_rows genusNbr p hw, fun w hne E hE => ?_, fun h => ham16_kernel_of_rows genusNbr p hw
    (by rwa [hn, hn]) ⟩
  have := ham16_spectrum_of_rows genusNbr p hw w hne E hE
  rwa [hn, hn] at this

end RH.D16Rung

#print axioms RH.D16Rung.toQ_dot
#print axioms RH.D16Rung.toQ_injective
#print axioms RH.D16Rung.mem_latA
#print axioms RH.D16Rung.IsIsom.trans
#print axioms RH.D16Rung.mem_Lv_of_lift
#print axioms RH.D16Rung.Lv_eq_of_lift
#print axioms RH.D16Rung.nbrOf_le_of_lift
#print axioms RH.D16Rung.nbrOf_eq_of_lift
#print axioms RH.D16Rung.exists_lift
#print axioms RH.D16Rung.isLift_smul_iff
#print axioms RH.D16Rung.dvd_card_of_smul_closed
#print axioms RH.D16Rung.card_lineVecs
#print axioms RH.D16Rung.vecCount_add
#print axioms RH.D16Rung.inClass_smul
#print axioms RH.D16Rung.dvd_vecCount
#print axioms RH.D16Rung.genusNbr_eq
#print axioms RH.D16Rung.genusNbr_row
#print axioms RH.D16Rung.ward_rows_genusNbr
#print axioms RH.D16Rung.massGap_genusNbr
