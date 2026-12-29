import Vendor.Whole.Dec29.FractalFabric.TileSum

/-!
# One tile

A tile is closed in the directions `0, 1`, a sheet of `l × l` sites with one unit of flux through it, and open in the directions `2, 3`, where it has the places `0 … b` each way. Its faces are those that touch its inside: all faces over the places `i, j < b` but those that lie in a wall `i = 0` or `j = 0`.

* `act b p σ F`: the action of a field on the faces of the tile, with the sign `σ` over the place `p`.
* `act_congr`: it sees the links in `used` and no others. `act_gauge`, `act_flip`: it does not see a gauge transformation, and turning a row of links to their negatives takes one sign of the clog to the other.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ThickClog

open Real Finset StatementsV3 YMCentre.Twist YMCentre.Twist.ElectricRP YMIRBasin.ConcreteHaar RH.SharedLink RH.TwinObjects RH.ClogString

variable {l : ℕ}

/-- The sites of the short sheet. -/
abbrev Sh (l : ℕ) : Type := ZMod l × ZMod l

/-- A field on the tile: a link at each site, place and direction. -/
abbrev Fld (l : ℕ) : Type := Sh l → ℕ → ℕ → Fin 4 → G

/-- One step on the short sheet. -/
def sx (μ : Fin 4) (x : Sh l) : Sh l := if μ = 0 then (x.1 + 1, x.2) else if μ = 1 then (x.1, x.2 + 1) else x
/-- One step along `2`. -/
def si (μ : Fin 4) (i : ℕ) : ℕ := if μ = 2 then i + 1 else i
/-- One step along `3`. -/
def sj (μ : Fin 4) (j : ℕ) : ℕ := if μ = 3 then j + 1 else j

/-- The turn round a face. -/
def rnd (F : Fld l) (x : Sh l) (i j : ℕ) (μ ν : Fin 4) : G := F x i j μ * F (sx μ x) (si μ i) (sj μ j) ν * (F (sx ν x) (si ν i) (sj ν j) μ)⁻¹ * (F x i j ν)⁻¹

/-- The signs: one unit of flux through the short sheet, and `σ` over the place `p`. -/
def bit (p : ℕ × ℕ) (σ : ZMod 2) (x : Sh l) (i j : ℕ) (μ ν : Fin 4) : ZMod 2 :=
  if μ = 0 ∧ ν = 1 then (if x = (0, 0) then 1 else 0) else if μ = 2 ∧ ν = 3 then (if (i, j) = p then σ else 0) else 0

/-- What a face costs. -/
def fc (p : ℕ × ℕ) (σ : ZMod 2) (F : Fld l) (x : Sh l) (i j : ℕ) (μ ν : Fin 4) : ℝ := 1 - sg (bit p σ x i j μ ν) * c0 (rnd F x i j μ ν)

/-- The planes. -/
def pl : Finset (Fin 4 × Fin 4) := univ.filter fun q => q.1 < q.2

/-- The faces of the tile: not those in its walls. -/
def tf (i j : ℕ) (q : Fin 4 × Fin 4) : Prop := (q.1 ≠ 2 → q.2 ≠ 2 → 1 ≤ i) ∧ (q.1 ≠ 3 → q.2 ≠ 3 → 1 ≤ j)

instance (i j : ℕ) (q : Fin 4 × Fin 4) : Decidable (tf i j q) := by unfold tf; infer_instance

/-- The links inside. -/
def inn (b i j : ℕ) (μ : Fin 4) : Prop := i < b ∧ j < b ∧ (μ ≠ 2 → 1 ≤ i) ∧ (μ ≠ 3 → 1 ≤ j)

instance (b i j : ℕ) (μ : Fin 4) : Decidable (inn b i j μ) := by unfold inn; infer_instance

/-- The links that the faces of the tile see. -/
def used (b i j : ℕ) (μ : Fin 4) : Prop := i ≤ b ∧ j ≤ b ∧ (μ = 2 → i < b) ∧ (μ = 3 → j < b) ∧ (μ ≠ 2 → μ ≠ 3 → (1 ≤ i ∧ i < b) ∨ (1 ≤ j ∧ j < b))

variable [NeZero l]

/-- The action of the tile. -/
def act (b : ℕ) (p : ℕ × ℕ) (σ : ZMod 2) (F : Fld l) : ℝ := ∑ x : Sh l, ∑ i ∈ range b, ∑ j ∈ range b, ∑ q ∈ pl.filter (tf i j), fc p σ F x i j q.1 q.2

lemma fc_nonneg (p : ℕ × ℕ) (σ : ZMod 2) (F : Fld l) (x : Sh l) (i j : ℕ) (μ ν : Fin 4) : 0 ≤ fc p σ F x i j μ ν := by
  unfold fc
  have h : |sg (bit p σ x i j μ ν) * c0 (rnd F x i j μ ν)| ≤ 1 := by rw [abs_mul, sg_abs, one_mul]; exact c0_abs _
  linarith [(abs_le.1 h).2]

lemma act_nonneg (b : ℕ) (p : ℕ × ℕ) (σ : ZMod 2) (F : Fld l) : 0 ≤ act b p σ F :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => fc_nonneg _ _ _ _ _ _ _ _

lemma four : ∀ μ : Fin 4, μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by decide

/-- **The action sees the used links only.** -/
theorem act_congr {b : ℕ} (p : ℕ × ℕ) (σ : ZMod 2) {F F' : Fld l} (h : ∀ x i j μ, used b i j μ → F x i j μ = F' x i j μ) : act b p σ F = act b p σ F' := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun q hq => ?_
  have hi := mem_range.1 hi
  have hj := mem_range.1 hj
  obtain ⟨μ, ν⟩ := q
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hq
  have h1 : μ < ν := (mem_filter.1 h1).2
  simp only at h2 h3
  have k : rnd F x i j μ ν = rnd F' x i j μ ν := by
    have u1 : used b i j μ ∧ used b (si μ i) (sj μ j) ν ∧ used b (si ν i) (sj ν j) μ ∧ used b i j ν := by
      unfold used si sj
      have c1 := four μ
      have c2 := four ν
      rcases c1 with rfl | rfl | rfl | rfl <;> rcases c2 with rfl | rfl | rfl | rfl <;> simp at h1 h2 h3 ⊢ <;> omega
    unfold rnd
    rw [h _ _ _ _ u1.1, h _ _ _ _ u1.2.1, h _ _ _ _ u1.2.2.1, h _ _ _ _ u1.2.2.2]
  unfold fc
  rw [k]

/-- A gauge transformation. -/
def ga (g : Sh l → ℕ → ℕ → G) (F : Fld l) : Fld l := fun x i j μ => g x i j * F x i j μ * (g (sx μ x) (si μ i) (sj μ j))⁻¹

lemma step_comm (μ ν : Fin 4) (x : Sh l) (i j : ℕ) : sx ν (sx μ x) = sx μ (sx ν x) ∧ si ν (si μ i) = si μ (si ν i) ∧ sj ν (sj μ j) = sj μ (sj ν j) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold sx; split_ifs <;> simp
  · unfold si; split_ifs <;> rfl
  · unfold sj; split_ifs <;> rfl

lemma rnd_gauge (g : Sh l → ℕ → ℕ → G) (F : Fld l) (x : Sh l) (i j : ℕ) (μ ν : Fin 4) : rnd (ga g F) x i j μ ν = g x i j * rnd F x i j μ ν * (g x i j)⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := step_comm μ ν x i j
  unfold rnd ga
  rw [h1, h2, h3]; group

/-- **It does not see a gauge transformation.** -/
theorem act_gauge (b : ℕ) (p : ℕ × ℕ) (σ : ZMod 2) (g : Sh l → ℕ → ℕ → G) (F : Fld l) : act b p σ (ga g F) = act b p σ F := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun q _ => ?_
  unfold fc
  have : c0 (rnd (ga g F) x i j q.1 q.2) = c0 (rnd F x i j q.1 q.2) := by rw [rnd_gauge, half_comm, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [this]

/-- A row of links along `2`, from the place `p` to the wall, turned to their negatives. -/
def flip (p : ℕ × ℕ) (F : Fld l) : Fld l := fun x i j μ => cs (if μ = 2 ∧ i = p.1 ∧ j ≤ p.2 then 1 else 0) * F x i j μ

lemma flip_flip (p : ℕ × ℕ) (F : Fld l) : flip p (flip p F) = F := by
  funext x i j μ
  unfold flip
  rw [← mul_assoc, cs_mul_self, one_mul]

lemma fc_flip (p : ℕ × ℕ) (σ : ZMod 2) (F : Fld l) (x : Sh l) (i j : ℕ) {μ ν : Fin 4} (h : μ < ν) : fc p σ (flip p F) x i j μ ν = fc p (σ + 1) F x i j μ ν := by
  unfold fc rnd flip
  rw [c0_quad]
  have key : bit p (σ + 1) x i j μ ν = bit p σ x i j μ ν + ((if μ = 2 ∧ i = p.1 ∧ j ≤ p.2 then 1 else 0) + (if ν = 2 ∧ si μ i = p.1 ∧ sj μ j ≤ p.2 then 1 else 0) +
      (if μ = 2 ∧ si ν i = p.1 ∧ sj ν j ≤ p.2 then 1 else 0) + (if ν = 2 ∧ i = p.1 ∧ j ≤ p.2 then 1 else 0) : ZMod 2) := by
    obtain ⟨a, c⟩ := p
    unfold bit si sj
    by_cases h2 : μ = 2
    · have hν : ν = 3 := by subst h2; revert ν; decide
      subst h2; subst hν
      simp only [true_and, Prod.mk.injEq, show ((2 : Fin 4) = 0) = False by simp, show ((3 : Fin 4) = 2) = False by simp, show ((2 : Fin 4) = 3) = False by simp, false_and, if_false, if_true, add_zero]
      by_cases hi : i = a
      · rcases lt_trichotomy j c with hj | hj | hj
        · have e1 : j ≤ c := hj.le
          have e2 : j + 1 ≤ c := hj
          have e3 : j ≠ c := hj.ne
          simp [hi, e1, e2, e3, show (1 + 1 : ZMod 2) = 0 by decide]
        · subst hj; simp [hi]
        · have e1 : ¬j ≤ c := not_le.2 hj
          have e2 : ¬j + 1 ≤ c := by omega
          have e3 : j ≠ c := hj.ne'
          simp [hi, e1, e2, e3]
      · simp [hi]
    · by_cases h3 : ν = 2
      · subst h3
        have m3 : μ ≠ 3 := by revert μ; decide
        simp only [h2, m3, if_false, false_and, true_and, zero_add, add_zero, show ((2 : Fin 4) = 1) = False by simp, show ((2 : Fin 4) = 3) = False by simp, and_false]
        split_ifs <;> simp [show (1 + 1 : ZMod 2) = 0 by decide]
      · simp [h2, h3]
  rw [key, sg_add (bit p σ x i j μ ν)]; ring

/-- **It takes one sign of the clog to the other.** -/
theorem act_flip (b : ℕ) (p : ℕ × ℕ) (σ : ZMod 2) (F : Fld l) : act b p σ (flip p F) = act b p (σ + 1) F :=
  sum_congr rfl fun x _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun q hq => fc_flip p σ F x i j (mem_filter.1 (mem_filter.1 hq).1).2

/-- At rest every face of the tile is its sign. -/
theorem rest_face {b : ℕ} {p : ℕ × ℕ} {σ : ZMod 2} {F : Fld l} (h : act b p σ F = 0) (x : Sh l) {i j : ℕ} (hi : i < b) (hj : j < b) {μ ν : Fin 4} (hμ : μ < ν) (ht : tf i j (μ, ν)) :
    rnd F x i j μ ν = cs (bit p σ x i j μ ν) := by
  have h1 := (sum_eq_zero_iff_of_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => fc_nonneg _ _ _ _ _ _ _ _).1 h x (mem_univ _)
  have h2 := (sum_eq_zero_iff_of_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => fc_nonneg _ _ _ _ _ _ _ _).1 h1 i (mem_range.2 hi)
  have h3 := (sum_eq_zero_iff_of_nonneg fun _ _ => sum_nonneg fun _ _ => fc_nonneg _ _ _ _ _ _ _ _).1 h2 j (mem_range.2 hj)
  have h4 := (sum_eq_zero_iff_of_nonneg fun _ _ => fc_nonneg _ _ _ _ _ _ _ _).1 h3 (μ, ν) (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hμ⟩, ht⟩)
  refine term_eq_zero (s := bit p σ x i j μ ν) ?_
  rw [RH.GlugRest.rtr_c0]; exact h4

end RH.ThickClog

end

#print axioms RH.ThickClog.act_congr
#print axioms RH.ThickClog.act_gauge
#print axioms RH.ThickClog.act_flip
#print axioms RH.ThickClog.rest_face
