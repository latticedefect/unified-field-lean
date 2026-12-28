import Vendor.Whole.Dec27.ColourClimb.Rooted
import Vendor.Whole.Dec27.ColourClimb.WordCut

/-!
# The faces of a box as a gas, seen from the seam

Tom, 2026-12-27: "Go for one β₀ for all N on every thickness; weak coupling stays open".

`X` a finite set of sites with four shifts, `w` a weight of one face, `s` a factor on each face, `s = 1` off a set `Q` (the seam). Each face weighs `w = 1 + (w - 1)`.

* `lks`: the four links of a face. `Adj4`: two faces share a link. `deg_le`: a face has at most 32 such neighbours, if the shifts are injective.
* `split_links`: functions of disjoint sets of links are independent.
* **`gas_expand`**: `∫ ∏ w = ∑_Y gasT Y · gasW (out Y)` over the sets `Y` of faces that hang on the seam, `gasT Y = ∫ ∏_Y (w - 1)`, `gasW T = ∫ ∏_T w`. Only `Y` sees the seam. What does not touch it is kept whole, so the volume cancels: no logarithm is taken and no cluster of the vacuum is counted.
* `gasW_le`: leaving out `k` faces costs at most `M^k`, `1/M` the least weight of a face.
* **`gasT_move`**: central factors on the links move the seam, and `gasT` does not change.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

-- An import makes these instances everywhere; `Rooted` and `PrimeOrbits` are stated with the decidable ones.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.ColourClimb

open MeasureTheory StatementsV3 Filter Finset RH.OneBox
open RH.TransferOperator (measurePreserving_curry)
open RH.CubeGlue (Pair)

/-! ### Faces and links -/

section faces

variable {N : ℕ} {X : Type} [DecidableEq X] (sh : Fin 4 → X → X)

/-- The holonomy of a face. -/
def hol4 (U : X → Fin 4 → SUN N) (p : X × Pair) : SUN N := plaq4 sh U p.1 p.2.1.1 p.2.1.2

/-- The four links of a face. -/
def lks (p : X × Pair) : Finset (X × Fin 4) := {(p.1, p.2.1.1), (sh p.2.1.1 p.1, p.2.1.2), (sh p.2.1.2 p.1, p.2.1.1), (p.1, p.2.1.2)}

/-- Two faces share a link. -/
def Adj4 (p q : X × Pair) : Prop := ∃ l ∈ lks sh p, l ∈ lks sh q

theorem hol4_congr {U U' : X → Fin 4 → SUN N} {p : X × Pair} (h : ∀ l ∈ lks sh p, U l.1 l.2 = U' l.1 l.2) : hol4 sh U p = hol4 sh U' p := by
  unfold hol4 plaq4
  rw [h (p.1, p.2.1.1) (by simp [lks]), h (sh p.2.1.1 p.1, p.2.1.2) (by simp [lks]), h (sh p.2.1.2 p.1, p.2.1.1) (by simp [lks]), h (p.1, p.2.1.2) (by simp [lks])]

theorem continuous_hol4 (p : X × Pair) : Continuous fun U : X → Fin 4 → SUN N => hol4 sh U p := by unfold hol4 plaq4; fun_prop

/-- The faces on a link `(y, μ)` whose other direction is `d`, unshifted or shifted. -/
def onFace (bk : Fin 4 → X → X) (l : X × Fin 4) (c : Fin 4 × Bool) : Finset (X × Pair) :=
  if h : l.2 < c.1 then {((if c.2 then l.1 else bk c.1 l.1), ⟨(l.2, c.1), h⟩)} else if h : c.1 < l.2 then {((if c.2 then l.1 else bk c.1 l.1), ⟨(c.1, l.2), h⟩)} else ∅

theorem onFace_card (bk : Fin 4 → X → X) (l : X × Fin 4) (c : Fin 4 × Bool) : (onFace bk l c).card ≤ 1 := by
  unfold onFace; split_ifs <;> simp

/-- A link lies on at most eight faces. -/
theorem touch_card (hs : ∀ μ, Function.Injective (sh μ)) (l : X × Fin 4) (T : Finset (X × Pair)) (hT : ∀ p ∈ T, l ∈ lks sh p) : T.card ≤ 8 := by
  have : Nonempty X := ⟨l.1⟩
  let bk : Fin 4 → X → X := fun μ => Function.invFun (sh μ)
  have hb : ∀ μ x, bk μ (sh μ x) = x := fun μ => Function.leftInverse_invFun (hs μ)
  have hsub : T ⊆ (univ : Finset (Fin 4 × Bool)).biUnion (onFace bk l) := fun p hp => by
    have h := hT p hp
    obtain ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩ := p
    have hlt : μ < ν := hμν
    simp only [lks, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact mem_biUnion.2 ⟨(ν, true), mem_univ _, by simp [onFace, hlt]⟩
    · exact mem_biUnion.2 ⟨(μ, false), mem_univ _, by simp [onFace, hlt, hlt.not_gt, hb]⟩
    · exact mem_biUnion.2 ⟨(ν, false), mem_univ _, by simp [onFace, hlt, hb]⟩
    · exact mem_biUnion.2 ⟨(μ, true), mem_univ _, by simp [onFace, hlt, hlt.not_gt]⟩
  calc T.card ≤ _ := card_le_card hsub
    _ ≤ (univ : Finset (Fin 4 × Bool)).card * 1 := card_biUnion_le_card_mul _ _ _ fun c _ => onFace_card bk l c
    _ = 8 := by simp

/-- **A face shares a link with at most 32 faces**, itself counted. -/
theorem deg_le (hs : ∀ μ, Function.Injective (sh μ)) (p : X × Pair) (T : Finset (X × Pair)) (hT : ∀ q ∈ T, Adj4 sh p q) : T.card ≤ 32 := by
  have hsub : T ⊆ (lks sh p).biUnion fun l => T.filter fun q => l ∈ lks sh q := fun q hq => by
    obtain ⟨l, h1, h2⟩ := hT q hq
    exact mem_biUnion.2 ⟨l, h1, mem_filter.2 ⟨hq, h2⟩⟩
  calc T.card ≤ _ := card_le_card hsub
    _ ≤ (lks sh p).card * 8 := card_biUnion_le_card_mul _ _ _ fun l _ => touch_card sh hs l _ fun q hq => (mem_filter.1 hq).2
    _ ≤ 4 * 8 := Nat.mul_le_mul_right _ card_le_four
    _ = 32 := rfl

end faces

/-! ### Independence -/

section split

variable {N : ℕ} {X : Type} [Fintype X] [DecidableEq X]

/-- Haar measure on the links of the box. -/
abbrev cfHaar (N : ℕ) (X : Type) [Fintype X] : Measure (X → Fin 4 → SUN N) := Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N

theorem cf_int {F : (X → Fin 4 → SUN N) → ℝ} (h : Continuous F) : Integrable F (cfHaar N X) := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Functions of disjoint sets of links are independent.** -/
theorem split_links (A : Finset (X × Fin 4)) {F H : (X → Fin 4 → SUN N) → ℝ} (hF : ∀ U U', (∀ l ∈ A, U l.1 l.2 = U' l.1 l.2) → F U = F U') (hH : ∀ U U', (∀ l, l ∉ A → U l.1 l.2 = U' l.1 l.2) → H U = H U') :
    ∫ U, F U * H U ∂cfHaar N X = (∫ U, F U ∂cfHaar N X) * ∫ U, H U ∂cfHaar N X := by
  have hc := measurePreserving_curry (ι := X) (κ := Fin 4) (sunHaar N)
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : X × Fin 4 => sunHaar N) (· ∈ A)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : X × Fin 4 => SUN N) (· ∈ A)
  let F₁ : ({l // l ∈ A} → SUN N) → ℝ := fun v => F fun x μ => if h : (x, μ) ∈ A then v ⟨(x, μ), h⟩ else 1
  let H₁ : ({l // l ∉ A} → SUN N) → ℝ := fun v => H fun x μ => if h : (x, μ) ∈ A then 1 else v ⟨(x, μ), h⟩
  have e1 : ∀ z : X × Fin 4 → SUN N, F (fun x μ => z (x, μ)) = F₁ (e z).1 := fun z => hF _ _ fun l hl => by
    show z (l.1, l.2) = if h : (l.1, l.2) ∈ A then z (l.1, l.2) else 1
    rw [dif_pos hl]
  have e2 : ∀ z : X × Fin 4 → SUN N, H (fun x μ => z (x, μ)) = H₁ (e z).2 := fun z => hH _ _ fun l hl => by
    show z (l.1, l.2) = if h : (l.1, l.2) ∈ A then 1 else z (l.1, l.2)
    rw [dif_neg hl]
  have tr : ∀ Φ : (X → Fin 4 → SUN N) → ℝ, ∫ U, Φ U ∂cfHaar N X = ∫ z : X × Fin 4 → SUN N, Φ (fun x μ => z (x, μ)) ∂Measure.pi fun _ => sunHaar N := fun Φ =>
    (hc.integral_comp' (f := MeasurableEquiv.curry X (Fin 4) (SUN N)) Φ).symm
  have key : ∀ (f : ({l // l ∈ A} → SUN N) → ℝ) (h : ({l // l ∉ A} → SUN N) → ℝ), ∫ z : X × Fin 4 → SUN N, f (e z).1 * h (e z).2 ∂Measure.pi (fun _ => sunHaar N) =
      (∫ v, f v ∂Measure.pi fun _ => sunHaar N) * ∫ v, h v ∂Measure.pi fun _ => sunHaar N := fun f h => by
    rw [he.integral_comp' (f := e) fun p => f p.1 * h p.2]
    convert integral_prod_mul (μ := Measure.pi fun _ : {l // l ∈ A} => sunHaar N) (ν := Measure.pi fun _ : {l // l ∉ A} => sunHaar N) f h
  rw [tr, tr F, tr H]
  simp only [e1, e2]
  have k1 := key F₁ fun _ => 1
  have k2 := key (fun _ => 1) H₁
  simp only [mul_one, one_mul, integral_const, probReal_univ, smul_eq_mul] at k1 k2
  rw [key, k1, k2]

end split

/-! ### The gas -/

section gas

variable {N : ℕ} {X : Type} [Fintype X] [DecidableEq X] (sh : Fin 4 → X → X) (w : C(SUN N, ℝ)) (s : X × Pair → SUN N)

/-- The weight of a set of faces with the constant taken away on each. -/
def gasT (Y : Finset (X × Pair)) : ℝ := ∫ U, ∏ p ∈ Y, (w (s p * hol4 sh U p) - 1) ∂cfHaar N X

/-- The weight of a set of faces. -/
def gasW (T : Finset (X × Pair)) : ℝ := ∫ U, ∏ p ∈ T, w (s p * hol4 sh U p) ∂cfHaar N X

theorem cont_face (p : X × Pair) : Continuous fun U : X → Fin 4 → SUN N => w (s p * hol4 sh U p) := w.continuous.comp (continuous_const.mul (continuous_hol4 sh p))

theorem cont_faceT (Y : Finset (X × Pair)) : Continuous fun U : X → Fin 4 → SUN N => ∏ p ∈ Y, (w (s p * hol4 sh U p) - 1) := continuous_finsetProd _ fun p _ => (cont_face sh w s p).sub continuous_const

theorem cont_faceW (T : Finset (X × Pair)) : Continuous fun U : X → Fin 4 → SUN N => ∏ p ∈ T, w (s p * hol4 sh U p) := continuous_finsetProd _ fun p _ => cont_face sh w s p

/-- **The box as a sum over what hangs on the seam**, each with the full weight of all it does not touch. -/
theorem gas_expand (Q : Finset (X × Pair)) (hQ : ∀ p, p ∉ Q → s p = 1) :
    gasW sh w s univ = ∑ Y ∈ rooted (Adj4 sh) Q, gasT sh w s Y * gasW sh w (fun _ => 1) (out (Adj4 sh) Q Y) := by
  have h1 : ∀ U : X → Fin 4 → SUN N, ∏ p, w (s p * hol4 sh U p) = ∑ Y ∈ rooted (Adj4 sh) Q, (∏ p ∈ Y, (w (s p * hol4 sh U p) - 1)) * ∏ p ∈ out (Adj4 sh) Q Y, w (1 * hol4 sh U p) := fun U => by
    calc ∏ p, w (s p * hol4 sh U p) = ∏ p, ((w (s p * hol4 sh U p) - 1) + 1) := prod_congr rfl fun p _ => (sub_add_cancel _ _).symm
      _ = ∑ S : Finset (X × Pair), ∏ p ∈ S, (w (s p * hol4 sh U p) - 1) := by rw [prod_add_one, powerset_univ]
      _ = _ := by
          rw [sum_rooted (Adj := Adj4 sh) (Q := Q)]
          refine sum_congr rfl fun Y _ => ?_
          have h2 : ∏ p ∈ out (Adj4 sh) Q Y, w (1 * hol4 sh U p) = ∏ p ∈ out (Adj4 sh) Q Y, ((w (s p * hol4 sh U p) - 1) + 1) :=
            prod_congr rfl fun p hp => by rw [hQ p (mem_out.1 hp).2.1, sub_add_cancel]
          rw [h2, prod_add_one, mul_sum]
          exact sum_congr rfl fun R hR => prod_union ((disjoint_out Y).mono_right (mem_powerset.1 hR))
  unfold gasW
  simp only [h1]
  have hi : ∀ Y ∈ rooted (Adj4 sh) Q, Integrable (fun U : X → Fin 4 → SUN N => (∏ p ∈ Y, (w (s p * hol4 sh U p) - 1)) * ∏ p ∈ out (Adj4 sh) Q Y, w (1 * hol4 sh U p)) (cfHaar N X) := fun Y _ =>
    cf_int ((cont_faceT sh w s Y).mul (cont_faceW sh w (fun _ => 1) _))
  rw [integral_finsetSum _ hi]
  refine sum_congr rfl fun Y _ => ?_
  refine split_links (Y.biUnion (lks sh)) (fun U U' h => prod_congr rfl fun p hp => ?_) fun U U' h => prod_congr rfl fun p hp => ?_
  · rw [hol4_congr sh fun l hl => h l (mem_biUnion.2 ⟨p, hp, hl⟩)]
  · rw [hol4_congr sh fun l hl => h l fun h' => by
      obtain ⟨y, hy, hly⟩ := mem_biUnion.1 h'
      exact (mem_out.1 hp).2.2 y hy ⟨l, hly, hl⟩]

variable {w} in
theorem gasW_nonneg (h0 : ∀ g, 0 ≤ w g) (T : Finset (X × Pair)) : 0 ≤ gasW sh w s T := integral_nonneg fun _ => prod_nonneg fun _ _ => h0 _

variable {w} in
/-- Leaving out `k` faces costs at most `M^k`. -/
theorem gasW_le {M : ℝ} (hM : 1 ≤ M) (h0 : ∀ g, 0 ≤ w g) (h1 : ∀ g, 1 ≤ M * w g) (T : Finset (X × Pair)) {k : ℕ} (hk : Fintype.card (X × Pair) ≤ T.card + k) :
    gasW sh w s T ≤ M ^ k * gasW sh w s univ := by
  have hM0 : 0 ≤ M := by linarith
  unfold gasW
  rw [← integral_const_mul]
  refine integral_mono (cf_int (cont_faceW sh w s T)) (cf_int (continuous_const.mul (cont_faceW sh w s univ))) fun U => ?_
  have hP : 0 ≤ ∏ p, w (s p * hol4 sh U p) := prod_nonneg fun _ _ => h0 _
  have hc : (univ \ T).card ≤ k := by
    rw [card_sdiff_of_subset (subset_univ T), card_univ]; omega
  calc ∏ p ∈ T, w (s p * hol4 sh U p) ≤ (∏ p ∈ univ \ T, M * w (s p * hol4 sh U p)) * ∏ p ∈ T, w (s p * hol4 sh U p) :=
        le_mul_of_one_le_left (prod_nonneg fun _ _ => h0 _) (one_le_prod₀ fun p _ => h1 _)
    _ = M ^ (univ \ T).card * ∏ p, w (s p * hol4 sh U p) := by rw [prod_mul_distrib, prod_const, mul_assoc, prod_sdiff (subset_univ T)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM hc) hP

/-- The product of central link factors round a face. -/
def dface (c : X → Fin 4 → SUN N) (p : X × Pair) : SUN N := plaq4 sh c p.1 p.2.1.1 p.2.1.2

theorem hol4_turn {c : X → Fin 4 → SUN N} (hc : ∀ x μ g, c x μ * g = g * c x μ) (U : X → Fin 4 → SUN N) (p : X × Pair) : hol4 sh (fun x μ => c x μ * U x μ) p = dface sh c p * hol4 sh U p := by
  unfold hol4 dface plaq4
  have hi : ∀ x μ g, (c x μ)⁻¹ * g = g * (c x μ)⁻¹ := fun x μ g => by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hc, mul_inv_cancel_right]
  set a := U p.1 p.2.1.1
  set b := U (sh p.2.1.1 p.1) p.2.1.2
  set a' := U (sh p.2.1.2 p.1) p.2.1.1
  set b' := U p.1 p.2.1.2
  simp only [mul_inv_rev]
  calc c p.1 p.2.1.1 * a * (c (sh p.2.1.1 p.1) p.2.1.2 * b) * (a'⁻¹ * (c (sh p.2.1.2 p.1) p.2.1.1)⁻¹) * (b'⁻¹ * (c p.1 p.2.1.2)⁻¹) =
        c p.1 p.2.1.1 * (a * c (sh p.2.1.1 p.1) p.2.1.2) * b * (a'⁻¹ * (c (sh p.2.1.2 p.1) p.2.1.1)⁻¹) * (b'⁻¹ * (c p.1 p.2.1.2)⁻¹) := by simp only [mul_assoc]
    _ = c p.1 p.2.1.1 * (c (sh p.2.1.1 p.1) p.2.1.2 * a) * b * ((c (sh p.2.1.2 p.1) p.2.1.1)⁻¹ * a'⁻¹) * ((c p.1 p.2.1.2)⁻¹ * b'⁻¹) := by rw [← hc (sh p.2.1.1 p.1), ← hi (sh p.2.1.2 p.1), ← hi p.1 p.2.1.2]
    _ = c p.1 p.2.1.1 * c (sh p.2.1.1 p.1) p.2.1.2 * ((a * b) * (c (sh p.2.1.2 p.1) p.2.1.1)⁻¹) * a'⁻¹ * ((c p.1 p.2.1.2)⁻¹ * b'⁻¹) := by simp only [mul_assoc]
    _ = c p.1 p.2.1.1 * c (sh p.2.1.1 p.1) p.2.1.2 * (c (sh p.2.1.2 p.1) p.2.1.1)⁻¹ * ((a * b * a'⁻¹) * (c p.1 p.2.1.2)⁻¹) * b'⁻¹ := by rw [← hi (sh p.2.1.2 p.1)]; simp only [mul_assoc]
    _ = _ := by rw [← hi p.1 p.2.1.2]; simp only [mul_assoc]

variable {s} in
/-- **Central factors on the links move the factors on the faces**, and the weight does not change. -/
theorem gasT_move {c : X → Fin 4 → SUN N} (hc : ∀ x μ g, c x μ * g = g * c x μ) {s' : X × Pair → SUN N} {Y : Finset (X × Pair)} (h : ∀ p ∈ Y, s p = s' p * dface sh c p) : gasT sh w s Y = gasT sh w s' Y := by
  have hm : MeasurePreserving (fun (U : X → Fin 4 → SUN N) x μ => c x μ * U x μ) (cfHaar N X) (cfHaar N X) :=
    measurePreserving_pi _ _ fun x => measurePreserving_pi _ _ fun μ => measurePreserving_mul_left (sunHaar N) (c x μ)
  unfold gasT
  have h1 : ∫ U, ∏ p ∈ Y, (w (s' p * hol4 sh U p) - 1) ∂cfHaar N X = ∫ U, ∏ p ∈ Y, (w (s' p * hol4 sh (fun x μ => c x μ * U x μ) p) - 1) ∂cfHaar N X := by
    conv_lhs => rw [← hm.map_eq]
    exact integral_map hm.measurable.aemeasurable (cont_faceT sh w s' Y).aestronglyMeasurable
  rw [h1]
  refine integral_congr_ae (Eventually.of_forall fun U => prod_congr rfl fun p hp => ?_)
  rw [hol4_turn sh hc, ← mul_assoc, h p hp]

variable {s} in
theorem gasT_congr {s' : X × Pair → SUN N} {Y : Finset (X × Pair)} (h : ∀ p ∈ Y, s p = s' p) : gasT sh w s Y = gasT sh w s' Y := by
  unfold gasT
  exact integral_congr_ae (Eventually.of_forall fun U => prod_congr rfl fun p hp => by rw [h p hp])

end gas

end RH.ColourClimb

end
