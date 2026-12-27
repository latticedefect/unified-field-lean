import Vendor.Whole.Dec27.EichlerProof.Rank16Schottky

/-!
# Counting `D₄`-frames in a root system with enough symmetry

A `D₄`-frame `(x₀; x₁, x₂, x₃)` is four roots with Gram matrix `cartanD4`: `x₀` the centre, `xₖ · x₀ = −1`, `xⱼ · xₖ = 0`.
For a finite set `R` of roots with a form `β`:
- the frames number `Σ_{x₀ ∈ R} Σ_{x₁ ∈ N(x₀)} m(x₀, x₁)` (`cnt4_sum`), where `N(x₀)` is the set of roots adjacent to
  `x₀` and `m(x₀, x₁)` counts the pairs `(x₂, x₃)` that complete the frame;
- a bijection of `R` keeping `β` keeps `|N|` and `m` (`adjN_equiv`, `comp_equiv`);
- so if such bijections carry one adjacent pair to every other, the frames number `|R| · |N(x₀)| · m(x₀, x₁)`
  (`cnt4_eq`).

`rFrames_eq_cnt4`: the `D₄`-frames of a lattice `X ⊂ ℚ¹⁶` are those of its roots, and through an injective `ι` with
`½ ι(u) · ι(w) = β(u, w)` and `ι(R)` the roots of `X` they are counted in `R`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerProof

open Matrix Finset RH.D16Rung RH.AbsoluteShtuka

section Count

variable {V : Type*} [DecidableEq V] (R : Finset V) (β : V → V → ℤ)

/-- The six conditions of a `D₄`-frame `(x₀; x₁, x₂, x₃)` with centre `x₀`. -/
def D4Cond (q : V × V × V × V) : Prop :=
  β q.2.1 q.1 = -1 ∧ β q.2.2.1 q.1 = -1 ∧ β q.2.2.1 q.2.1 = 0 ∧ β q.2.2.2 q.1 = -1 ∧ β q.2.2.2 q.2.1 = 0 ∧
    β q.2.2.2 q.2.2.1 = 0

instance : DecidablePred (D4Cond β) := fun q => by
  unfold D4Cond
  infer_instance

/-- The `D₄`-frames of `R`. -/
def cnt4 : ℕ := ((R ×ˢ R ×ˢ R ×ˢ R).filter (D4Cond β)).card

/-- `|N(x₀)|`: the roots adjacent to `x₀`. -/
def adjN (x0 : V) : ℕ := (R.filter fun x1 => β x1 x0 = -1).card

/-- `m(x₀, x₁)`: the pairs `(x₂, x₃)` completing the frame. -/
def comp (x0 x1 : V) : ℕ :=
  ((R ×ˢ R).filter fun q => β q.1 x0 = -1 ∧ β q.1 x1 = 0 ∧ β q.2 x0 = -1 ∧ β q.2 x1 = 0 ∧ β q.2 q.1 = 0).card

theorem cnt4_sum : cnt4 R β = ∑ x0 ∈ R, ∑ x1 ∈ R.filter (fun x1 => β x1 x0 = -1), comp R β x0 x1 := by
  unfold cnt4
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x0 _ => ?_
  rw [Finset.sum_product, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x1 _ => ?_
  unfold comp
  rw [Finset.card_filter]
  by_cases h : β x1 x0 = -1
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact if_congr (by simp only [D4Cond, h, true_and]) rfl rfl
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun r _ => ?_
    exact if_neg (by simp only [D4Cond, h, false_and, not_false_eq_true])

/-- `m(x₀, x₁)` as a sum over `x₂`. -/
theorem comp_eq_sum (x0 x1 : V) : comp R β x0 x1 =
    ∑ x2 ∈ R.filter (fun x2 => β x2 x0 = -1 ∧ β x2 x1 = 0),
      (R.filter fun x3 => β x3 x0 = -1 ∧ β x3 x1 = 0 ∧ β x3 x2 = 0).card := by
  unfold comp
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x2 _ => ?_
  rw [Finset.card_filter]
  by_cases h : β x2 x0 = -1 ∧ β x2 x1 = 0
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun x3 _ => ?_
    exact if_congr (by simp only [h, true_and]) rfl rfl
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun x3 _ => if_neg ?_
    rintro ⟨h1, h2, -⟩
    exact h ⟨h1, h2⟩

/-- **The count under transitivity**: `|R| · |N| · m`. -/
theorem cnt4_eq {n1 m : ℕ} (hN : ∀ x0 ∈ R, adjN R β x0 = n1)
    (hM : ∀ x0 ∈ R, ∀ x1 ∈ R, β x1 x0 = -1 → comp R β x0 x1 = m) : cnt4 R β = R.card * n1 * m := by
  rw [cnt4_sum]
  calc ∑ x0 ∈ R, ∑ x1 ∈ R.filter (fun x1 => β x1 x0 = -1), comp R β x0 x1 = ∑ x0 ∈ R, n1 * m :=
        Finset.sum_congr rfl fun x0 hx0 => by
          rw [Finset.sum_congr rfl fun x1 hx1 =>
              hM x0 hx0 x1 (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hx1).2,
            Finset.sum_const, smul_eq_mul]
          exact congrArg (· * m) (hN x0 hx0)
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_assoc]

variable {R β}

theorem comp_equiv (Φ : V ≃ V) (hβ : ∀ u w, β (Φ u) (Φ w) = β u w) (hR : ∀ u, Φ u ∈ R ↔ u ∈ R) (x0 x1 : V) :
    comp R β (Φ x0) (Φ x1) = comp R β x0 x1 := by
  have hβ' : ∀ u w, β (Φ.symm u) w = β u (Φ w) := fun u w => by
    rw [← hβ, Φ.apply_symm_apply]
  have hR' : ∀ u, Φ.symm u ∈ R ↔ u ∈ R := fun u => by
    rw [← hR, Φ.apply_symm_apply]
  unfold comp
  symm
  refine Finset.card_bij (fun q _ => (Φ q.1, Φ q.2)) (fun q hq => ?_) (fun q _ q' _ h => ?_) (fun q hq => ?_)
  · simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
    rw [hR, hR, hβ, hβ, hβ, hβ, hβ]
    exact hq
  · exact Prod.ext (Φ.injective (congrArg Prod.fst h)) (Φ.injective (congrArg Prod.snd h))
  · refine ⟨(Φ.symm q.1, Φ.symm q.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
    rw [hR', hR', hβ', hβ', hβ', hβ', hβ', Φ.apply_symm_apply]
    exact hq

theorem adjN_equiv (Φ : V ≃ V) (hβ : ∀ u w, β (Φ u) (Φ w) = β u w) (hR : ∀ u, Φ u ∈ R ↔ u ∈ R) (x0 : V) :
    adjN R β (Φ x0) = adjN R β x0 := by
  have hβ' : ∀ u w, β (Φ.symm u) w = β u (Φ w) := fun u w => by
    rw [← hβ, Φ.apply_symm_apply]
  have hR' : ∀ u, Φ.symm u ∈ R ↔ u ∈ R := fun u => by
    rw [← hR, Φ.apply_symm_apply]
  unfold adjN
  symm
  refine Finset.card_bij (fun u _ => Φ u) (fun u hu => ?_) (fun u _ u' _ h => Φ.injective h) (fun u hu => ?_)
  · simp only [Finset.mem_filter] at hu ⊢
    rw [hR, hβ]
    exact hu
  · refine ⟨Φ.symm u, ?_, by simp⟩
    simp only [Finset.mem_filter] at hu ⊢
    rw [hR', hβ']
    exact hu

end Count

/-! ## The frames of a lattice are counted on its roots -/

theorem rFrames_eq_cnt4 {V : Type*} [DecidableEq V] (ι : V → Fin 16 → ℚ) (hι : Function.Injective ι)
    (β : V → V → ℤ) (hβ : ∀ u w, halfDot 16 (ι u) (ι w) = β u w) (R : Finset V) (X : AddSubgroup (Fin 16 → ℚ))
    (hR : ∀ x, (x ∈ X ∧ halfDot 16 x x = 2) ↔ ∃ u ∈ R, ι u = x) :
    rFrames X cartanD4 = cnt4 R β := by
  have hsymm : ∀ u w, β u w = β w u := fun u w => by
    have h := halfDot_symm 16 (ι u) (ι w)
    rw [hβ, hβ] at h
    exact_mod_cast h
  have hdiag : ∀ u ∈ R, β u u = 2 := fun u hu => by
    have h := ((hR (ι u)).mpr ⟨u, hu, rfl⟩).2
    rw [hβ] at h
    exact_mod_cast h
  set f : V × V × V × V → Fin 4 → Fin 16 → ℚ := fun q => ![ι q.1, ι q.2.1, ι q.2.2.1, ι q.2.2.2] with hf
  have hinj : Function.Injective f := by
    intro q q' h
    have h0 := hι (congrFun h 0)
    have h1 := hι (congrFun h 1)
    have h2 := hι (congrFun h 2)
    have h3 := hι (congrFun h 3)
    exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))
  have heq : frames (halfDot 16) X cartanD4 = f '' ↑((R ×ˢ R ×ˢ R ×ˢ R).filter (D4Cond β)) := by
    ext x
    simp only [frames, Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_product]
    constructor
    · rintro ⟨hx, hG⟩
      have hroot : ∀ i, ∃ u ∈ R, ι u = x i := fun i =>
        (hR (x i)).mp ⟨hx i, by rw [hG i i]; fin_cases i <;> simp [cartanD4]⟩
      choose u hu hux using hroot
      refine ⟨(u 0, u 1, u 2, u 3), ⟨⟨hu 0, hu 1, hu 2, hu 3⟩, ?_⟩, ?_⟩
      · have hb : ∀ i j, β (u i) (u j) = cartanD4 i j := fun i j => by
          have h := hG i j
          rw [← hux, ← hux, hβ] at h
          exact_mod_cast h
        simp only [D4Cond]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [cartanD4] using hb 1 0
        · simpa [cartanD4] using hb 2 0
        · simpa [cartanD4] using hb 2 1
        · simpa [cartanD4] using hb 3 0
        · simpa [cartanD4] using hb 3 1
        · simpa [cartanD4] using hb 3 2
      · funext i
        fin_cases i <;> simp [hf, hux]
    · rintro ⟨q, ⟨⟨h0, h1, h2, h3⟩, c10, c20, c21, c30, c31, c32⟩, rfl⟩
      have c01 : β q.1 q.2.1 = -1 := by rw [hsymm]; exact c10
      have c02 : β q.1 q.2.2.1 = -1 := by rw [hsymm]; exact c20
      have c12 : β q.2.1 q.2.2.1 = 0 := by rw [hsymm]; exact c21
      have c03 : β q.1 q.2.2.2 = -1 := by rw [hsymm]; exact c30
      have c13 : β q.2.1 q.2.2.2 = 0 := by rw [hsymm]; exact c31
      have c23 : β q.2.2.1 q.2.2.2 = 0 := by rw [hsymm]; exact c32
      have d0 := hdiag _ h0
      have d1 := hdiag _ h1
      have d2 := hdiag _ h2
      have d3 := hdiag _ h3
      refine ⟨fun i => ?_, fun i j => ?_⟩
      · fin_cases i
        · exact ((hR _).mpr ⟨_, h0, rfl⟩).1
        · exact ((hR _).mpr ⟨_, h1, rfl⟩).1
        · exact ((hR _).mpr ⟨_, h2, rfl⟩).1
        · exact ((hR _).mpr ⟨_, h3, rfl⟩).1
      · fin_cases i <;> fin_cases j <;>
          simp [hf, hβ, cartanD4, d0, d1, d2, d3, c10, c20, c21, c30, c31, c32, c01, c02, c12, c03, c13, c23]
  rw [rFrames, heq, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, cnt4]

end RH.EichlerProof

#print axioms RH.EichlerProof.cnt4_sum
#print axioms RH.EichlerProof.cnt4_eq
#print axioms RH.EichlerProof.comp_eq_sum
#print axioms RH.EichlerProof.comp_equiv
#print axioms RH.EichlerProof.adjN_equiv
#print axioms RH.EichlerProof.rFrames_eq_cnt4
