import Vendor.Whole.Jan01.Leptons.Relation

/-!
# The neutral leptons: three massless states in each family space, for all Higgs values

**In plain words.** Five fields of each family have no charge and no colour (`neutral_all`), fifteen in all, and the same five can have Higgs values.

* **`neutrino_up`**: the block of `ν` with `ν^c` is that of the up quarks, by one more root of `SO(10)`, for every coupling that `SU(3) × SO(10)` keeps. So before mixing the neutrino would be as heavy as the up quark of its family.
* **`higgs_is_massless`**: for a coupling that changes its sign when its last two places are exchanged, as `E₈`'s does, and any Higgs fields with any values, the field that points along the Higgs values themselves has no mass.
* `neutralMatrix`: the mass matrix of the fifteen, with values for all five neutral Higgs fields. **`two_massless`**: for all seven numbers and all Higgs values at least two independent states have no mass. **`three_massless`**: with `E₈`'s coupling at least three.

**How it goes.** The block between `ν` and `ν^c`, and that between `N` and `S`, have one and the same Higgs value `V`, and a cross product with `V` kills `V`. So four states point along `V`, and only `N^c` can give them a mass; what it gives is at right angles to `V`, two numbers. Four less two is two. The third is the one along the Higgs values.

**What it teaches.** At this order the 27 cannot give mass to all neutral leptons, whatever the Higgs values. In numbers, not in Lean: for generic values exactly three stay massless with `E₈`'s coupling.

**Against experiment.** At least two of the three neutrinos have a mass. So what gives it is not in this bracket. That three states stay massless is not a prediction of three light neutrinos: which three they are depends on the Higgs values, and some can be the fields without weak charge.

**Triviality check.** `higgs_is_massless` is that an antisymmetric form is zero on equal vectors. The count is linear algebra once the twelve neutral triples are known; the triples are the content.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Leptons

open Finset Matrix RH.GluedGenus RH.ThesisCh8
open RH.FamilyCoupling RH.FourColours

/-! ## 1. Neutrinos and up quarks -/

/-- The root that takes the anti-up quark to the neutrino. -/
def up4 : V8 := ![0, 0, 0, 2, 0, 2, 0, 0]

theorem up4_small : small up4 := ⟨Or.inl (mem_filter.2 ⟨root_of (by decide) (by decide) (by decide), by decide⟩), by decide⟩

/-- **The neutrino's block is the up quark's**, the places exchanged, up to signs of the fields. -/
theorem neutrino_up {T : V8 → V8 → V8 → ℂ} (K : KeptTen T) (v : Fin 3 → ℂ) (a b : Fin 3) :
    massMatrix T (neut 0) (neut 1) (neut 4) v a b = -sgn up4 (upAnti + sh a) * massMatrix T upAnti upQuark (neut 4) v a b * sgn up4 (neut 1 + sh b) := by
  have e := across_mass (r := up4) (fun x y z hx hy hz => K.turn _ up4_small x y z hx hy hz) up4_small.1 ⟨rfl, rfl, rfl⟩ ⟨up_matter.2.1, up_matter.2.2.1⟩ (neut_matter 1) (neut_matter 4) (by decide) (by decide) (by decide) v a b
  rwa [show upAnti + up4 = neut 0 by decide, show neut 1 + up4 = upQuark by decide] at e

/-! ## 2. The state along the Higgs values -/

/-- **The field along the Higgs values has no mass**, for any Higgs fields with any values. -/
theorem higgs_is_massless {ι : Type} [Fintype ι] {T : V8 → V8 → V8 → ℂ} (anti : ∀ x y z, Matter x → Matter y → Matter z → T x z y = -T x y z) {h : ι → V8} (hh : ∀ k, Matter (h k)) (v : ι → ℂ) {x : V8} (hx : Matter x) :
    ∑ j, (∑ k, v k * T x (h j) (h k)) * v j = 0 := by
  have e : ∑ j, (∑ k, v k * T x (h j) (h k)) * v j = -∑ j, (∑ k, v k * T x (h j) (h k)) * v j := by
    simp only [sum_mul]
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [anti x (h j) (h k) hx (hh j) (hh k)]; ring
  linear_combination e / 2

theorem coupling_anti : ∀ x y z, Matter x → Matter y → Matter z → coupling x z y = -coupling x y z := fun x y z hx hy hz => by
  rw [← coupling_turn hx hz hy, ← coupling_turn hx hy hz, coupling_swap hy hz hx]

/-! ## 3. The fifteen neutral leptons -/

/-- The mass matrix of the fifteen neutral leptons, for the values `v` of the five neutral Higgs fields. -/
def neutralMatrix (T : V8 → V8 → V8 → ℂ) (v : Fin 5 → Fin 3 → ℂ) : Matrix (Fin 5 × Fin 3) (Fin 5 × Fin 3) ℂ :=
  of fun p q => higgsMatrix T (neut p.1) (neut q.1) neut v p.2 q.2

/-- The Higgs field that joins two neutral fields. Where nothing joins them the entry is not used. -/
def third : Fin 5 → Fin 5 → Fin 5 := ![![0, 4, 0, 0, 1], ![4, 0, 0, 0, 0], ![0, 0, 0, 4, 3], ![0, 0, 4, 3, 2], ![1, 0, 3, 2, 0]]
/-- Which pairs are joined. -/
def joined : Fin 5 → Fin 5 → Bool := ![![false, true, false, false, true], ![true, false, false, false, true], ![false, false, false, true, true], ![false, false, true, true, true], ![true, true, true, true, false]]

theorem neutral_triples (i j k : Fin 5) (h : ¬ (joined i j = true ∧ k = third i j)) : ¬ Flat (neut i + sh 0 + (neut j + sh 1) + (neut k + sh 2)) := by
  unfold Flat; revert i j k; decide

/-- Blocks `vol` with the third field's value and one number for each block. -/
def neutralBlocks (G : Fin 5 → Fin 5 → ℂ) (V : Fin 5 → Fin 3 → ℂ) : Matrix (Fin 5 × Fin 3) (Fin 5 × Fin 3) ℂ := of fun p q => G p.1 q.1 * vol (V (third p.1 q.1)) p.2 q.2

/-- **The shape of the neutral matrix**, for all seven numbers. -/
theorem neutral_shape {T : V8 → V8 → V8 → ℂ} (K : KeptTen T) : ∃ G : Fin 5 → Fin 5 → ℂ, (∀ i j, joined i j = false → G i j = 0) ∧ ∀ v, neutralMatrix T v =
    diagonal (fun p : Fin 5 × Fin 3 => fieldSign (neut p.1) p.2) * neutralBlocks G (fun k c => v k c * fieldSign (neut k) c) * diagonal fun p : Fin 5 × Fin 3 => fieldSign (neut p.1) p.2 := by
  choose g hg using fun i j k => family_shape K.families (neut_matter i).1 (neut_matter j).1 (neut_matter k).1 (neut_matter i).2 (neut_matter j).2 (neut_matter k).2
  have z : ∀ i j k, ¬ (joined i j = true ∧ k = third i j) → g i j k = 0 := fun i j k h => by
    have t := hg i j k 0 1 2
    rw [K.charge _ _ _ (copy (neut_matter i).1 (neut_matter i).2 0) (copy (neut_matter j).1 (neut_matter j).2 1) (copy (neut_matter k).1 (neut_matter k).2 2) (neutral_triples i j k h)] at t
    have n : vol (Pi.single 2 1) 0 1 = 1 := by simp [vol]
    rw [n, mul_one] at t
    exact (mul_eq_zero.1 t.symm).resolve_left (mul_ne_zero (mul_ne_zero (sgn_ne _ _) (sgn_ne _ _)) (sgn_ne _ _))
  refine ⟨fun i j => g i j (third i j), fun i j h => z i j _ (by simp [h]), fun v => ?_⟩
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [mul_diagonal, diagonal_mul]
  simp only [neutralMatrix, neutralBlocks, higgsMatrix, Matrix.sum_apply, massMatrix, of_apply, hg]
  rw [sum_eq_single (third i j) (fun k _ hk => sum_eq_zero fun c _ => by rw [z i j k fun q => hk q.2]; ring) (by simp)]
  have s : ∀ w : Fin 3 → ℂ, vol w a b = ∑ c, w c * vol (Pi.single c 1) a b := fun w => by
    fin_cases a <;> fin_cases b <;> simp [vol, Fin.sum_univ_three]
  rw [s, mul_sum, mul_sum, sum_mul]
  exact sum_congr rfl fun c _ => by ring

/-! ## 4. Counting -/

theorem round (e : Fin 3) (f : Fin 3 → ℂ) : f e + f (e + 1) + f (e + 2) = f 0 + f 1 + f 2 := by
  fin_cases e
  · rfl
  · show f 1 + f 2 + f 0 = _; ring
  · show f 2 + f 0 + f 1 = _; ring

/-- If `M Φ p` vanishes as soon as `k` numbers do, and `Φ` loses nothing, then `m − k` states are killed. -/
theorem many_killed {X : Type} [Fintype X] {m k : ℕ} (M : Matrix X X ℂ) (Φ : (Fin m → ℂ) →ₗ[ℂ] (X → ℂ)) (inj : ∀ p, Φ p = 0 → p = 0) (Ψ : (Fin m → ℂ) →ₗ[ℂ] (Fin k → ℂ)) (h : ∀ p, Ψ p = 0 → M *ᵥ Φ p = 0) :
    ∃ A : Submodule ℂ (X → ℂ), A ≤ LinearMap.ker M.mulVecLin ∧ A ≤ LinearMap.range Φ ∧ m ≤ k + Module.finrank ℂ A := by
  refine ⟨(LinearMap.ker Ψ).map Φ, ?_, LinearMap.map_le_range, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact h p hp
  · have i : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 inj
    rw [← (Submodule.equivMapOfInjective Φ i _).finrank_eq]
    have r := LinearMap.finrank_range_add_finrank_ker Ψ
    have l := Submodule.finrank_le (LinearMap.range Ψ)
    simp only [Module.finrank_fin_fun] at r l
    omega

/-- One row of the neutral matrix. -/
theorem blocks_row (G : Fin 5 → Fin 5 → ℂ) (V u : Fin 5 → Fin 3 → ℂ) (i : Fin 5) (a : Fin 3) :
    (neutralBlocks G V *ᵥ fun q => u q.1 q.2) (i, a) = ∑ j, G i j * crossProduct (u j) (V (third i j)) a := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, neutralBlocks, of_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [← vol_cross, mulVec, dotProduct, mul_sum]
  exact sum_congr rfl fun b _ => by ring

section
variable {G : Fin 5 → Fin 5 → ℂ} (hG : ∀ i j, joined i j = false → G i j = 0) (V : Fin 5 → Fin 3 → ℂ)
include hG

theorem rows (u : Fin 5 → Fin 3 → ℂ) (a : Fin 3) :
    (neutralBlocks G V *ᵥ fun q => u q.1 q.2) (0, a) = G 0 1 * crossProduct (u 1) (V 4) a + G 0 4 * crossProduct (u 4) (V 1) a ∧
    (neutralBlocks G V *ᵥ fun q => u q.1 q.2) (1, a) = G 1 0 * crossProduct (u 0) (V 4) a + G 1 4 * crossProduct (u 4) (V 0) a ∧
    (neutralBlocks G V *ᵥ fun q => u q.1 q.2) (2, a) = G 2 3 * crossProduct (u 3) (V 4) a + G 2 4 * crossProduct (u 4) (V 3) a ∧
    (neutralBlocks G V *ᵥ fun q => u q.1 q.2) (3, a) = G 3 2 * crossProduct (u 2) (V 4) a + G 3 3 * crossProduct (u 3) (V 3) a + G 3 4 * crossProduct (u 4) (V 2) a ∧
    (neutralBlocks G V *ᵥ fun q => u q.1 q.2) (4, a) = G 4 0 * crossProduct (u 0) (V 1) a + G 4 1 * crossProduct (u 1) (V 0) a + G 4 2 * crossProduct (u 2) (V 3) a + G 4 3 * crossProduct (u 3) (V 2) a := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [blocks_row, Fin.sum_univ_five]
  · rw [hG 0 0 rfl, hG 0 2 rfl, hG 0 3 rfl]; simp [third]
  · rw [hG 1 1 rfl, hG 1 2 rfl, hG 1 3 rfl]; simp [third]
  · rw [hG 2 0 rfl, hG 2 1 rfl, hG 2 2 rfl]; simp [third]
  · rw [hG 3 0 rfl, hG 3 1 rfl]; simp [third]
  · rw [hG 4 4 rfl]; simp [third]

/-- If the fields that carry `V 4` have no value there, three states and more stay massless. -/
theorem killed_zero (h4 : V 4 = 0) : 3 ≤ Module.finrank ℂ (LinearMap.ker (neutralBlocks G V).mulVecLin) := by
  let u : (Fin 6 → ℂ) → Fin 5 → Fin 3 → ℂ := fun p => ![![p 0, p 1, p 2], ![p 3, p 4, p 5], 0, 0, 0]
  let Φ : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 5 × Fin 3 → ℂ) :=
    { toFun := fun p q => u p q.1 q.2
      map_add' := fun p p' => by funext ⟨i, a⟩; fin_cases i <;> fin_cases a <;> simp [u]
      map_smul' := fun c p => by funext ⟨i, a⟩; fin_cases i <;> fin_cases a <;> simp [u] }
  obtain ⟨A, h1, -, h2⟩ := many_killed (k := 3) (neutralBlocks G V) Φ (fun p h => by
      have h' : ∀ i a, u p i a = 0 := fun i a => congrFun h (i, a)
      funext k
      fin_cases k
      · exact h' 0 0
      · exact h' 0 1
      · exact h' 0 2
      · exact h' 1 0
      · exact h' 1 1
      · exact h' 1 2)
    ((LinearMap.funLeft ℂ ℂ fun a : Fin 3 => ((4, a) : Fin 5 × Fin 3)) ∘ₗ (neutralBlocks G V).mulVecLin ∘ₗ Φ) fun p h => by
      funext ⟨i, a⟩
      have r := rows hG V (u p) a
      fin_cases i
      · refine r.1.trans ?_; simp [u, h4]
      · refine r.2.1.trans ?_; simp [u, h4]
      · refine r.2.2.1.trans ?_; simp [u]
      · refine r.2.2.2.1.trans ?_; simp [u]
      · exact congrFun h a
  have := Submodule.finrank_mono h1
  omega

/-- If they have a value, two states without `N^c` stay massless. -/
theorem killed_two (h4 : V 4 ≠ 0) : ∃ A : Submodule ℂ (Fin 5 × Fin 3 → ℂ), A ≤ LinearMap.ker (neutralBlocks G V).mulVecLin ∧ (∀ w ∈ A, ∀ a, w (4, a) = 0) ∧ 2 ≤ Module.finrank ℂ A := by
  obtain ⟨e, he⟩ := Function.ne_iff.1 h4
  simp only [Pi.zero_apply] at he
  by_cases g : G 3 2 = 0
  · let u : (Fin 5 → ℂ) → Fin 5 → Fin 3 → ℂ := fun p => ![p 0 • V 4, p 1 • V 4, ![p 2, p 3, p 4], 0, 0]
    let Φ : (Fin 5 → ℂ) →ₗ[ℂ] (Fin 5 × Fin 3 → ℂ) :=
      { toFun := fun p q => u p q.1 q.2
        map_add' := fun p p' => by funext ⟨i, a⟩; fin_cases i <;> fin_cases a <;> simp [u, add_mul]
        map_smul' := fun c p => by funext ⟨i, a⟩; fin_cases i <;> fin_cases a <;> simp [u, mul_assoc] }
    obtain ⟨A, h1, h3, h2⟩ := many_killed (k := 3) (neutralBlocks G V) Φ (fun p h => by
        have h' : ∀ i a, u p i a = 0 := fun i a => congrFun h (i, a)
        funext k
        fin_cases k
        · exact (mul_eq_zero.1 (h' 0 e)).resolve_right he
        · exact (mul_eq_zero.1 (h' 1 e)).resolve_right he
        · exact h' 2 0
        · exact h' 2 1
        · exact h' 2 2)
      ((LinearMap.funLeft ℂ ℂ fun a : Fin 3 => ((4, a) : Fin 5 × Fin 3)) ∘ₗ (neutralBlocks G V).mulVecLin ∘ₗ Φ) fun p h => by
        funext ⟨i, a⟩
        have r := rows hG V (u p) a
        fin_cases i
        · refine r.1.trans ?_; simp [u]
        · refine r.2.1.trans ?_; simp [u]
        · refine r.2.2.1.trans ?_; simp [u]
        · refine r.2.2.2.1.trans ?_; simp [u, g]
        · exact congrFun h a
    refine ⟨A, h1, fun w hw a => ?_, by omega⟩
    obtain ⟨p, rfl⟩ := h3 hw; rfl
  · let u : (Fin 4 → ℂ) → Fin 5 → Fin 3 → ℂ := fun p => ![p 0 • V 4, p 1 • V 4, p 2 • V 4 + (p 3 * (G 3 3 / G 3 2)) • V 3, p 3 • V 4, 0]
    let Φ : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 5 × Fin 3 → ℂ) :=
      { toFun := fun p q => u p q.1 q.2
        map_add' := fun p p' => by funext ⟨i, a⟩; fin_cases i <;> simp [u] <;> ring
        map_smul' := fun c p => by funext ⟨i, a⟩; fin_cases i <;> simp [u] <;> ring }
    -- what `N^c` sees is at right angles to `V 4`
    have right : ∀ p, ∑ a, V 4 a * (neutralBlocks G V *ᵥ fun q => u p q.1 q.2) (4, a) = 0 := fun p => by
      have r := fun a => (rows hG V (u p) a).2.2.2.2
      simp only [Fin.sum_univ_three, r]
      simp [u, cross_apply]; ring
    obtain ⟨A, h1, h3, h2⟩ := many_killed (k := 2) (neutralBlocks G V) Φ (fun p h => by
        have h' : ∀ i a, u p i a = 0 := fun i a => congrFun h (i, a)
        have p3 : p 3 = 0 := (mul_eq_zero.1 (h' 3 e)).resolve_right he
        have p2 : p 2 = 0 := by
          have := h' 2 e
          simp [u, p3] at this
          exact this.resolve_right he
        funext k
        fin_cases k
        · exact (mul_eq_zero.1 (h' 0 e)).resolve_right he
        · exact (mul_eq_zero.1 (h' 1 e)).resolve_right he
        · exact p2
        · exact p3)
      ((LinearMap.funLeft ℂ ℂ fun a : Fin 2 => ((4, ![e + 1, e + 2] a) : Fin 5 × Fin 3)) ∘ₗ (neutralBlocks G V).mulVecLin ∘ₗ Φ) fun p h => by
        funext ⟨i, a⟩
        have r := rows hG V (u p) a
        fin_cases i
        · refine r.1.trans ?_; simp [u]
        · refine r.2.1.trans ?_; simp [u]
        · refine r.2.2.1.trans ?_; simp [u]
        · refine r.2.2.2.1.trans ?_
          have s : crossProduct (V 4) (V 3) a = -crossProduct (V 3) (V 4) a := by rw [← cross_anticomm]; rfl
          simp [u]; rw [s]; field_simp; ring
        · have k1 : (neutralBlocks G V *ᵥ fun q => u p q.1 q.2) (4, e + 1) = 0 := congrFun h 0
          have k2 : (neutralBlocks G V *ᵥ fun q => u p q.1 q.2) (4, e + 2) = 0 := congrFun h 1
          have s := right p
          have k0 : (neutralBlocks G V *ᵥ fun q => u p q.1 q.2) (4, e) = 0 := by
            have s' : V 4 e * (neutralBlocks G V *ᵥ fun q => u p q.1 q.2) (4, e) + V 4 (e + 1) * (neutralBlocks G V *ᵥ fun q => u p q.1 q.2) (4, e + 1) +
                V 4 (e + 2) * (neutralBlocks G V *ᵥ fun q => u p q.1 q.2) (4, e + 2) = 0 := by
              rw [← s, Fin.sum_univ_three]
              exact round e fun a => V 4 a * (neutralBlocks G V *ᵥ fun q => u p q.1 q.2) (4, a)
            rw [k1, k2, mul_zero, mul_zero, add_zero, add_zero] at s'
            exact (mul_eq_zero.1 s').resolve_left he
          have all : ∀ a : Fin 3, a = e ∨ a = e + 1 ∨ a = e + 2 := by clear * -; revert e; decide
          rcases all a with rfl | rfl | rfl
          · exact k0
          · exact k1
          · exact k2
    refine ⟨A, h1, fun w hw a => ?_, by omega⟩
    obtain ⟨p, rfl⟩ := h3 hw; rfl
end

/-- Signs of the fields do not change the number of massless states. -/
theorem killed_signs {X : Type} [Fintype X] [DecidableEq X] {d : X → ℂ} (hd : ∀ p, d p * d p = 1) (M : Matrix X X ℂ) :
    Module.finrank ℂ (LinearMap.ker M.mulVecLin) ≤ Module.finrank ℂ (LinearMap.ker (diagonal d * M * diagonal d).mulVecLin) := by
  have dd : diagonal d * diagonal d = 1 := by rw [diagonal_mul_diagonal, ← diagonal_one]; exact congrArg _ (funext hd)
  have i : Function.Injective (diagonal d).mulVecLin := fun x y h => by
    have := congrArg (diagonal d *ᵥ ·) h
    simpa only [mulVecLin_apply, mulVec_mulVec, dd, one_mulVec] using this
  rw [(Submodule.equivMapOfInjective _ i (LinearMap.ker M.mulVecLin)).finrank_eq]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx' : M *ᵥ x = 0 := hx
  show (diagonal d * M * diagonal d) *ᵥ (diagonal d *ᵥ x) = 0
  rw [mulVec_mulVec, Matrix.mul_assoc, dd, Matrix.mul_one, ← mulVec_mulVec, hx', mulVec_zero]

/-- **For all seven numbers and all Higgs values at least two of the fifteen neutral leptons have no mass.** -/
theorem two_massless {T : V8 → V8 → V8 → ℂ} (K : KeptTen T) (v : Fin 5 → Fin 3 → ℂ) : 2 ≤ Module.finrank ℂ (LinearMap.ker (neutralMatrix T v).mulVecLin) := by
  obtain ⟨G, hG, h⟩ := neutral_shape K
  rw [h v]
  refine le_trans ?_ (killed_signs (fun p => fieldSign_sq _ _) _)
  by_cases h4 : (fun c => v 4 c * fieldSign (neut 4) c) = 0
  · exact le_trans (by norm_num) (killed_zero hG _ h4)
  · obtain ⟨A, h1, -, h2⟩ := killed_two hG (fun k c => v k c * fieldSign (neut k) c) h4
    exact h2.trans (Submodule.finrank_mono h1)

/-- **With a coupling that changes its sign when two places are exchanged at least three have no mass.** -/
theorem three_massless_of {T : V8 → V8 → V8 → ℂ} (K : KeptTen T) (anti : ∀ x y z, Matter x → Matter y → Matter z → T x z y = -T x y z) (v : Fin 5 → Fin 3 → ℂ) :
    3 ≤ Module.finrank ℂ (LinearMap.ker (neutralMatrix T v).mulVecLin) := by
  obtain ⟨G, hG, h⟩ := neutral_shape K
  set V : Fin 5 → Fin 3 → ℂ := fun k c => v k c * fieldSign (neut k) c with hV
  rw [h v]
  refine le_trans ?_ (killed_signs (fun p => fieldSign_sq _ _) _)
  by_cases h4 : V 4 = 0
  · exact killed_zero hG V h4
  obtain ⟨A, h1, h3, h2⟩ := killed_two hG V h4
  -- the state along the Higgs values
  let w : Fin 5 × Fin 3 → ℂ := fun q => V q.1 q.2
  have hw : w ∈ LinearMap.ker (neutralBlocks G V).mulVecLin := by
    have e : neutralMatrix T v *ᵥ (fun q => v q.1 q.2) = 0 := by
      funext ⟨i, a⟩
      have z := higgs_is_massless anti (h := fun k : Fin 5 × Fin 3 => neut k.1 + sh k.2) (fun k => copy (neut_matter k.1).1 (neut_matter k.1).2 k.2) (fun k => v k.1 k.2) (copy (neut_matter i).1 (neut_matter i).2 a)
      refine Eq.trans ?_ z
      simp only [mulVec, dotProduct, neutralMatrix, of_apply, higgsMatrix, Matrix.sum_apply, massMatrix]
      refine sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_prod_type]
    rw [h v] at e
    set d : Fin 5 × Fin 3 → ℂ := fun p => fieldSign (neut p.1) p.2
    have dd : diagonal d * diagonal d = 1 := by rw [diagonal_mul_diagonal, ← diagonal_one]; exact congrArg _ (funext fun p => fieldSign_sq _ _)
    have q : diagonal d *ᵥ (fun q : Fin 5 × Fin 3 => v q.1 q.2) = w := by
      funext p; rw [mulVec_diagonal]; exact mul_comm _ _
    have k := congrArg (diagonal d *ᵥ ·) e
    simp only [mulVec_zero, mulVec_mulVec] at k
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, dd, Matrix.one_mul, ← mulVec_mulVec, q] at k
    exact k
  have w0 : w ∉ A := fun c => h4 (funext fun a => h3 w c a)
  have lt : A < A ⊔ Submodule.span ℂ {w} := by
    refine lt_of_le_of_ne le_sup_left fun c => w0 ?_
    rw [c]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
  have f := Submodule.finrank_lt_finrank_of_lt lt
  have g := Submodule.finrank_mono (sup_le h1 ((Submodule.span_singleton_le_iff_mem w _).2 hw))
  exact (by omega : 3 ≤ Module.finrank ℂ (A ⊔ Submodule.span ℂ {w} : Submodule ℂ _)).trans g

/-- **With `E₈`'s coupling at least three of the fifteen neutral leptons have no mass**, for all Higgs values. -/
theorem three_massless (v : Fin 5 → Fin 3 → ℂ) : 3 ≤ Module.finrank ℂ (LinearMap.ker (neutralMatrix coupling v).mulVecLin) :=
  three_massless_of (Kept.ten coupling_kept) coupling_anti v

end RH.Leptons
