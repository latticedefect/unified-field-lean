import Vendor.Whole.Dec24.WittEight.Genus8
import Vendor.Whole.Dec24.WittRoots.AutE8

/-!
# `|Aut E8| = 696729600`

`Aut8` of `Genus8.lean`, from the stabilizer chain of `RH.WittRoots.autE8E8` (`WittRoots/AutE8.lean`): an isometry of
`E8 ⊕ E8` that fixes the eight simple roots of the first `E8` fixes the first block and acts on the second, so the
stabilizer `stabZ (S16 8)` is the isometry group of `E8` (`card_aut_eq_stab`); its order is the product
`240 · 56 · 27 · 16 · 5 · 4 · 3 · 2` of the levels `level_hi`.
-/

set_option autoImplicit false

namespace RH.WittEight

open Matrix RH.WittRoots RH.WittRoots.AutE8 RH.WittSixteen RH.AbsoluteShtuka
open RH.OpenAIERH.Tensor (phi cA phi_mem phi_surjective)

abbrev R8 := Fin 8 → ℝ

/-- `ℝ⁸ ⊕ ℝ⁸ = ℝ¹⁶`. -/
noncomputable def join : (R8 × R8) ≃ₗ[ℝ] VR where
  toFun X := Fin.append (m := 8) (n := 8) X.1 X.2
  map_add' X Y := (RH.D16Rung.append_add_append _ _ _ _).symm
  map_smul' c X := by
    funext i
    refine Fin.addCases (m := 8) (n := 8) (fun j => ?_) (fun j => ?_) i
    · exact (Fin.append_left _ _ _).trans (congrArg (c * ·) (Fin.append_left X.1 X.2 j).symm)
    · exact (Fin.append_right _ _ _).trans (congrArg (c * ·) (Fin.append_right X.1 X.2 j).symm)
  invFun x := (fun j => x (Fin.castAdd 8 j), fun j => x (Fin.natAdd 8 j))
  left_inv X := Prod.ext (funext fun j => Fin.append_left _ _ j) (funext fun j => Fin.append_right _ _ j)
  right_inv x := by
    funext i
    refine Fin.addCases (m := 8) (n := 8) (fun j => ?_) (fun j => ?_) i
    · exact Fin.append_left _ _ j
    · exact Fin.append_right _ _ j

theorem join_apply (X : R8 × R8) : join X = Fin.append (m := 8) (n := 8) X.1 X.2 := rfl

theorem join_dot (X Y : R8 × R8) : join X ⬝ᵥ join Y = X.1 ⬝ᵥ Y.1 + X.2 ⬝ᵥ Y.2 := RH.D16Rung.dot_append _ _ _ _

/-- The real point of `phi a`. -/
def rp (a : V8) : R8 := fun i => (phi a i : ℝ)

theorem mem_e8R {x : R8} : x ∈ e8R ↔ ∃ a, rp a = x := by
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨a, rfl⟩ := phi_surjective hy
    exact ⟨a, funext fun i => by simp [rp, Eight.castQ_apply, castVec]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨phi a, phi_mem a, rfl⟩, funext fun i => by simp [rp, Eight.castQ_apply, castVec]⟩

theorem toR_join (z : Z) : toR z = join (rp z.1, rp z.2) := by
  funext i
  rw [toR_apply, join_apply]
  refine Fin.addCases (m := 8) (n := 8) (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, emb, Fin.append_left]; rfl
  · rw [Fin.append_right, emb, Fin.append_right]; rfl

theorem rp_zero : rp 0 = 0 := by funext i; simp [rp, phi]

theorem join_mem {X : R8 × R8} : join X ∈ e8e8R ↔ X.1 ∈ e8R ∧ X.2 ∈ e8R := by
  rw [mem_e8e8R, mem_e8R, mem_e8R]
  constructor
  · rintro ⟨z, hz⟩
    rw [toR_join] at hz
    have := join.injective hz
    exact ⟨⟨z.1, congrArg Prod.fst this⟩, z.2, congrArg Prod.snd this⟩
  · rintro ⟨⟨a, ha⟩, b, hb⟩
    exact ⟨(a, b), by rw [toR_join]; exact congrArg join (Prod.ext ha hb)⟩

/-! ## An isometry fixing the first simple roots fixes the first block -/

theorem fixes_left {h : VR ≃ₗ[ℝ] VR} (hh : h ∈ stabZ (S16 8)) (x : R8) : h (join (x, 0)) = join (x, 0) := by
  have hf : ∀ j, h (toR (e8v j, 0)) = toR (e8v j, 0) := fun j =>
    (mem_stabZ.1 hh).2 _ (by rw [S16_lo 8 le_rfl]; exact List.mem_map_of_mem (f := zl) (S8_all j))
  have hZ : ∀ a : V8, h (toR (a, 0)) = toR (a, 0) := fun a => by
    rw [decompZ (a, 0)]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, map_sum, map_zsmul, hf]
  have hs : ∀ i : Fin 8, h (join (Pi.single i 1, 0)) = join (Pi.single i 1, 0) := fun i => by
    obtain ⟨a, ha⟩ := phi_surjective (two_smul_mem_cA (Pi.single i 1))
    have h2 : toR (a, 0) = (2 : ℝ) • join (Pi.single i 1, 0) := by
      rw [toR_join, ← map_smul]
      refine congrArg join (Prod.ext (funext fun j => ?_) ?_)
      · show ((phi a j : ℤ) : ℝ) = _
        rw [ha]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      · show rp 0 = _
        rw [rp_zero]
        simp
    have h3 := hZ a
    rw [h2, map_smul] at h3
    exact smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0) h3
  have hx : join (x, 0) = ∑ i, x i • join (Pi.single i 1, 0) := by
    simp only [← map_smul, ← map_sum]
    refine congrArg join (Prod.ext ?_ ?_)
    · rw [Prod.fst_sum]
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    · rw [Prod.snd_sum]
      simp
  rw [hx, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hs]

/-- So it carries the second block into itself. -/
theorem keeps_right {h : VR ≃ₗ[ℝ] VR} (hh : h ∈ stabZ (S16 8)) (y : R8) :
    h (join (0, y)) = join (0, (join.symm (h (join (0, y)))).2) := by
  have hiso := (mem_autGrp.1 (mem_stabZ.1 hh).1).1
  obtain ⟨X, hX⟩ := join.surjective (h (join (0, y)))
  have h1 : X.1 = 0 := by
    have h0 := hiso (join (X.1, 0)) (join (0, y))
    rw [fixes_left hh, ← hX, join_dot, join_dot] at h0
    simp only [zero_dotProduct, dotProduct_zero, add_zero] at h0
    exact dotProduct_self_eq_zero.1 h0
  rw [← hX, LinearEquiv.symm_apply_apply]
  exact congrArg join (Prod.ext h1 rfl)

/-! ## The isometry group of `E8` is the stabilizer -/

/-- `1 ⊕ g`. -/
noncomputable def ext8 (g : R8 ≃ₗ[ℝ] R8) : VR ≃ₗ[ℝ] VR :=
  (join.symm.trans ((LinearEquiv.refl ℝ R8).prodCongr g)).trans join

theorem ext8_join (g : R8 ≃ₗ[ℝ] R8) (X : R8 × R8) : ext8 g (join X) = join (X.1, g X.2) := by
  show join (((LinearEquiv.refl ℝ R8).prodCongr g) (join.symm (join X))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem ext8_mem (g : AutSet e8R) : ext8 g.1 ∈ stabZ (S16 8) := by
  obtain ⟨g, hg, hgL⟩ := g
  have hin : ∀ x, x ∈ e8R → g x ∈ e8R := fun x hx => by
    have h1 : g x ∈ e8R.map (g : R8 →+ R8) := ⟨x, hx, rfl⟩
    rwa [hgL] at h1
  have hout : ∀ x, g x ∈ e8R → x ∈ e8R := fun x hx => by
    rw [← hgL] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    rwa [← g.injective hyx]
  refine mem_stabZ.2 ⟨mem_autGrp.2 ⟨fun x y => ?_, ?_⟩, fun s hs => ?_⟩
  · obtain ⟨X, rfl⟩ := join.surjective x
    obtain ⟨Y, rfl⟩ := join.surjective y
    rw [ext8_join, ext8_join, join_dot, join_dot, hg]
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨Y, rfl⟩ := join.surjective y
      have hY := join_mem.1 hy
      show ext8 g (join Y) ∈ e8e8R
      rw [ext8_join]
      exact join_mem.2 ⟨hY.1, hin _ hY.2⟩
    · intro hx
      obtain ⟨X, rfl⟩ := join.surjective x
      have hX := join_mem.1 hx
      obtain ⟨u, hu⟩ := g.surjective X.2
      refine ⟨join (X.1, u), join_mem.2 ⟨hX.1, hout _ (by rw [hu]; exact hX.2)⟩, ?_⟩
      show ext8 g (join (X.1, u)) = join X
      rw [ext8_join, hu]
  · rw [S16_lo 8 le_rfl] at hs
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hs
    rw [toR_join, ext8_join]
    show join (rp a, g (rp 0)) = join (rp a, rp 0)
    rw [rp_zero, map_zero]

/-- **The isometry group of `E8` is the stabilizer, in that of `E8 ⊕ E8`, of the simple roots of the first `E8`.** -/
theorem card_aut_eq_stab : Nat.card (AutSet e8R) = Nat.card (stabZ (S16 8)) := by
  refine Nat.card_eq_of_bijective (fun g => (⟨ext8 g.1, ext8_mem g⟩ : stabZ (S16 8))) ⟨fun g g' h => ?_, ?_⟩
  · refine Subtype.ext (LinearEquiv.ext fun y => ?_)
    have h1 : ext8 g.1 (join (0, y)) = ext8 g'.1 (join (0, y)) := 
      congrArg (fun k : stabZ (S16 8) => k.1 (join (0, y))) h
    rw [ext8_join, ext8_join] at h1
    exact congrArg Prod.snd (join.injective h1)
  · rintro ⟨h, hh⟩
    have hiso := (mem_autGrp.1 (mem_stabZ.1 hh).1).1
    have hL := (mem_autGrp.1 (mem_stabZ.1 hh).1).2
    let f : R8 →ₗ[ℝ] R8 := LinearMap.snd ℝ R8 R8 ∘ₗ join.symm.toLinearMap ∘ₗ h.toLinearMap ∘ₗ join.toLinearMap ∘ₗ
      LinearMap.inr ℝ R8 R8
    have hf : ∀ y, h (join (0, y)) = join (0, f y) := keeps_right hh
    have hfi : ∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ y := fun x y => by
      have h0 := hiso (join (0, x)) (join (0, y))
      rw [hf, hf, join_dot, join_dot] at h0
      simpa using h0
    have hinj : Function.Injective f := fun x y hxy => by
      have : (x - y) ⬝ᵥ (x - y) = 0 := by rw [← hfi, map_sub, hxy, sub_self, zero_dotProduct]
      exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 this)
    let g := LinearEquiv.ofInjectiveEndo f hinj
    have hg : ∀ x, g x = f x := fun x => congrFun (LinearEquiv.coe_ofInjectiveEndo f _) x
    have hjoin : ∀ X, h (join X) = join (X.1, f X.2) := fun X => by
      have e : X = (X.1, 0) + (0, X.2) := by simp
      conv_lhs => rw [e, map_add, map_add, fixes_left hh, hf, ← map_add]
      simp
    refine ⟨⟨g, fun x y => by rw [hg, hg, hfi], ?_⟩, Subtype.ext (LinearEquiv.ext fun x => ?_)⟩
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        show g y ∈ e8R
        have : h (join (0, y)) ∈ e8e8R := by
          have h1 : h (join (0, y)) ∈ e8e8R.map (h : VR →+ VR) := ⟨_, join_mem.2 ⟨e8R.zero_mem, hy⟩, rfl⟩
          rwa [hL] at h1
        rw [hf] at this
        rw [hg]
        exact (join_mem.1 this).2
      · intro hx
        have : join (0, x) ∈ e8e8R := join_mem.2 ⟨e8R.zero_mem, hx⟩
        rw [← hL] at this
        obtain ⟨z, hz, hzx⟩ := this
        obtain ⟨Y, rfl⟩ := join.surjective z
        have h1 : join (Y.1, f Y.2) = join (0, x) := (hjoin Y).symm.trans hzx
        exact ⟨Y.2, (join_mem.1 hz).2, (hg _).trans (congrArg Prod.snd (join.injective h1))⟩
    · obtain ⟨X, rfl⟩ := join.surjective x
      show ext8 g (join X) = h (join X)
      rw [ext8_join, hjoin, hg]

/-- **`|Aut E8| = 696729600`**: the isometries of `ℝ⁸` carrying `E8` onto itself. -/
theorem aut8 : Aut8 := by
  have h8 := level_hi 0 (by norm_num) ends0 chain0
  have h9 := level_hi 1 (by norm_num) ends1 chain1
  have h10 := level_hi 2 (by norm_num) ends2 chain2
  have h11 := level_hi 3 (by norm_num) ends3 chain3
  have h12 := level_hi 4 (by norm_num) ends4 chain4
  have h13 := level_hi 5 (by norm_num) ends5 chain5
  have h14 := level_hi 6 (by norm_num) ends6 chain6
  have h15 := level_hi 7 (by norm_num) ends7 chain7
  simp only [Nat.reduceAdd] at h8 h9 h10 h11 h12 h13 h14 h15
  rw [Aut8, card_aut_eq_stab, h8, h9, h10, h11, h12, h13, h14, h15, stab_top, len0, len1, len2, len3, len4, len5,
    len6, len7]

end RH.WittEight

#print axioms RH.WittEight.join_apply
#print axioms RH.WittEight.join_dot
#print axioms RH.WittEight.mem_e8R
#print axioms RH.WittEight.toR_join
#print axioms RH.WittEight.rp_zero
#print axioms RH.WittEight.join_mem
#print axioms RH.WittEight.fixes_left
#print axioms RH.WittEight.keeps_right
#print axioms RH.WittEight.ext8_join
#print axioms RH.WittEight.ext8_mem
#print axioms RH.WittEight.card_aut_eq_stab
#print axioms RH.WittEight.aut8
