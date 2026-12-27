import Vendor.Whole.Dec27.EichlerProof.D4Count
import Vendor.Whole.Dec24.WittRoots.AutE8

/-!
# The `D₄`-frames of `E8 ⊕ E8`: `7257600`

`E8 ⊕ E8` in the coordinates of its simple roots is the tree's `RH.WittRoots.AutE8` model: `Z = ℤ⁸ × ℤ⁸`, the form
`bZ = E₈ ⊕ E₈`, the 480 roots `R240` in each block (`root_split`, `mem_R240`), and `emb` onto Construction A of
Hamming ⊕ Hamming. There, every root is reached from the first simple root by a certified path of reflections or the swap
of the blocks (`level_zero`'s paths), and every root adjacent to it from the next simple root of the chain by reflections
fixing it (`level_lo 1`'s paths). So the isometries act transitively on the adjacent pairs of roots (`exists_aut_pair`).
Each isometry is a bijection of `Z` keeping `bZ` (`eqvZ`).

By `cnt4_eq`, the `D₄`-frames number `480 · 56 · 270` (`rFrames_e8e8_D4`). The 56 roots adjacent to a root and the 270
completions of one adjacent pair are kernel counts over the 480 roots (`adj_c0`, `comp_c0c1`).
-/

set_option autoImplicit false
set_option maxRecDepth 20000

noncomputable section

namespace RH.EichlerProof

open Matrix Finset RH.D16Rung RH.WittRoots RH.WittRoots.AutE8 RH.AbsoluteShtuka
open RH.OpenAIERH.Tensor (phi gram_phi phi_mem phi_surjective)

/-! ## 1. The roots -/

/-- `bZ` written out. -/
def bZf (z w : Z) : ℤ := bEf z.1 w.1 + bEf z.2 w.2

theorem bZ_eq_bZf (z w : Z) : bZ z w = bZf z w := by
  rw [bZ, bZf, bE_eq, bE_eq]

/-- The 480 roots, as a list. -/
def L480 : List Z := R240.map zl ++ R240.map zr

theorem R240_root : ∀ a ∈ R240, bE a a = 2 := by
  have h : R240.all (fun a => bEf a a == 2) = true := by decide +kernel
  intro a ha
  rw [bE_eq]
  simpa using List.all_eq_true.mp h a ha

theorem L480_nodup : L480.Nodup := by
  refine List.nodup_append.2 ⟨R240_nodup.map zl_injective, R240_nodup.map zr_injective, fun x hx y hy hxy => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
  have h0 : a = 0 := congrArg Prod.fst hxy
  have := R240_root a ha
  rw [h0, bE_zero_left] at this
  exact absurd this (by norm_num)

/-- The roots of `E8 ⊕ E8`. -/
def RZ : Finset Z := L480.toFinset

theorem mem_RZ {z : Z} : z ∈ RZ ↔ bZ z z = 2 := by
  rw [RZ, List.mem_toFinset, L480, List.mem_append, List.mem_map, List.mem_map]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · rw [bZ_zl_zl]
      exact R240_root a ha
    · rw [bZ_zr_zr]
      exact R240_root a ha
  · intro h
    rcases root_split h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨z.1, mem_R240 h1, Prod.ext rfl h2.symm⟩
    · exact Or.inr ⟨z.2, mem_R240 h2, Prod.ext h1.symm rfl⟩

theorem card_RZ : RZ.card = 480 := by
  rw [RZ, List.toFinset_card_of_nodup L480_nodup, L480, List.length_append, List.length_map, List.length_map]
  rfl

theorem card_filter_RZ (P : Z → Prop) [DecidablePred P] :
    (RZ.filter P).card = (L480.filter fun z => decide (P z)).length := by
  have h : RZ.filter P = (L480.filter fun z => decide (P z)).toFinset := by
    ext z
    simp [RZ, List.mem_filter]
  rw [h, List.toFinset_card_of_nodup (L480_nodup.filter _)]

/-! ## 2. Into the tree's lattice -/

theorem emb_dot (z w : Z) : emb z ⬝ᵥ emb w = 2 * bZ z w := by
  rw [emb, emb, RH.D16Rung.dot_append, gram_phi, gram_phi]
  simp only [bZ, bE]
  ring

theorem halfDot_emb (z w : Z) : halfDot 16 (toQ 16 (emb z)) (toQ 16 (emb w)) = bZf z w := by
  rw [halfDot_toQ, emb_dot, bZ_eq_bZf]
  push_cast
  ring

theorem emb_injective : Function.Injective fun z : Z => toQ 16 (emb z) := by
  intro z w h
  have he : emb z = emb w := toQ_injective h
  exact toR_inj (funext fun i => by rw [toR_apply, toR_apply, he])

theorem emb_mem (z : Z) : toQ 16 (emb z) ∈ latA H2 := by
  refine mem_latA.2 ⟨emb z, ?_, rfl⟩
  refine (RH.CodeLadder.rung16.2.2.2 _).2 ⟨?_, ?_⟩
  · rw [blk0]
    simp only [emb, Fin.append_left]
    exact phi_mem z.1
  · rw [blk1]
    simp only [emb, Fin.append_right]
    exact phi_mem z.2

theorem roots_e8e8 (x : Fin 16 → ℚ) :
    (x ∈ latA H2 ∧ halfDot 16 x x = 2) ↔ ∃ z ∈ RZ, toQ 16 (emb z) = x := by
  constructor
  · rintro ⟨hx, hxx⟩
    obtain ⟨y, hy, rfl⟩ := mem_latA.1 hx
    have hy' := (RH.CodeLadder.rung16.2.2.2 y).1 hy
    rw [blk0, blk1] at hy'
    obtain ⟨a, ha⟩ := phi_surjective hy'.1
    obtain ⟨a', ha'⟩ := phi_surjective hy'.2
    have hemb : emb (a, a') = y := by
      funext i
      refine Fin.addCases (m := 8) (n := 8) (fun i => ?_) (fun i => ?_) i
      · simp only [emb, Fin.append_left, ha]
      · simp only [emb, Fin.append_right, ha']
    refine ⟨(a, a'), mem_RZ.2 ?_, by rw [hemb]⟩
    rw [← hemb, halfDot_emb] at hxx
    rw [bZ_eq_bZf]
    exact_mod_cast hxx
  · rintro ⟨z, hz, rfl⟩
    refine ⟨emb_mem z, ?_⟩
    rw [halfDot_emb, ← bZ_eq_bZf, mem_RZ.1 hz]
    norm_num

/-! ## 3. The isometries as bijections of `Z` -/

theorem exists_act {g : VR ≃ₗ[ℝ] VR} (hg : g ∈ autGrp e8e8R) (z : Z) : ∃ w, toR w = g (toR z) := by
  have hmem : g (toR z) ∈ e8e8R := by
    rw [← (mem_autGrp.1 hg).2]
    exact ⟨toR z, toR_mem z, rfl⟩
  exact mem_e8e8R.1 hmem

/-- The action of an isometry on `Z`. -/
def actZ {g : VR ≃ₗ[ℝ] VR} (hg : g ∈ autGrp e8e8R) (z : Z) : Z := (exists_act hg z).choose

theorem toR_actZ {g : VR ≃ₗ[ℝ] VR} (hg : g ∈ autGrp e8e8R) (z : Z) : toR (actZ hg z) = g (toR z) :=
  (exists_act hg z).choose_spec

theorem bZ_actZ {g : VR ≃ₗ[ℝ] VR} (hg : g ∈ autGrp e8e8R) (z w : Z) : bZ (actZ hg z) (actZ hg w) = bZ z w := by
  have h := (mem_autGrp.1 hg).1 (toR z) (toR w)
  rw [← toR_actZ hg, ← toR_actZ hg, toR_dot, toR_dot] at h
  exact_mod_cast mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) h

/-- An isometry of `E8 ⊕ E8` as a bijection of `Z`. -/
def eqvZ {g : VR ≃ₗ[ℝ] VR} (hg : g ∈ autGrp e8e8R) : Z ≃ Z where
  toFun := actZ hg
  invFun := actZ ((autGrp e8e8R).inv_mem hg)
  left_inv z := toR_inj (by rw [toR_actZ, toR_actZ]; exact inv_smul_smul g (toR z))
  right_inv z := toR_inj (by rw [toR_actZ, toR_actZ]; exact smul_inv_smul g (toR z))

theorem eqvZ_apply {g : VR ≃ₗ[ℝ] VR} (hg : g ∈ autGrp e8e8R) (z : Z) : eqvZ hg z = actZ hg z := rfl

theorem bZf_eqvZ {g : VR ≃ₗ[ℝ] VR} (hg : g ∈ autGrp e8e8R) (u w : Z) :
    bZf (eqvZ hg u) (eqvZ hg w) = bZf u w := by
  rw [eqvZ_apply, eqvZ_apply, ← bZ_eq_bZf, ← bZ_eq_bZf, bZ_actZ]

theorem mem_RZ_eqvZ {g : VR ≃ₗ[ℝ] VR} (hg : g ∈ autGrp e8e8R) (u : Z) : eqvZ hg u ∈ RZ ↔ u ∈ RZ := by
  rw [mem_RZ, mem_RZ, eqvZ_apply, bZ_actZ]

/-! ## 4. Transitivity on the roots and on the adjacent pairs -/

/-- The first simple root. -/
def z₀ : Z := zl (sig8 0)

/-- The next simple root of the chain, adjacent to `z₀`. -/
def z₁ : Z := zl (sig8 1)

theorem bZ_c1_c0 : bZ z₁ z₀ = -1 := by
  rw [bZ_eq_bZf]
  decide +kernel

/-- **Every root is reached from `z₀`** (the paths of `level_zero`, and the swap). -/
theorem reach_root {z : Z} (hz : bZ z z = 2) : Reach [] z₀ z := by
  have hvv : bZ (zl (sig8 0)) (zl (sig8 0)) = 2 := by rw [bZ_zl_zl, sig8_root]
  have hcl : ∀ a, condB (S8 0) (sig8 0) a = true → condZ [] (zl (sig8 0)) (zl a) := fun a h =>
    ⟨by rw [bZ_zl_zl]; exact ((condB_iff _ _ _).1 h).1, fun _ hs => absurd hs List.not_mem_nil⟩
  have hcr : ∀ a, condB (S8 0) (sig8 0) a = true → condZ [] (zl (sig8 0)) (zr a) := fun a h =>
    ⟨by rw [bZ_zr_zr]; exact ((condB_iff _ _ _).1 h).1, fun _ hs => absurd hs List.not_mem_nil⟩
  have hin : ∀ a, bE a a = 2 → a ∈ F8 0 := fun a h =>
    List.mem_filter.2 ⟨mem_R240 h, (condB_iff _ _ _).2 ⟨h, fun _ hs => absurd hs List.not_mem_nil⟩⟩
  rcases root_split hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hzz : z = zl z.1 := Prod.ext rfl h2
    have ha := hin z.1 h1
    rw [← ends0] at ha
    obtain ⟨p, hp, hpe⟩ := List.mem_map.1 ha
    rw [hzz, ← hpe]
    exact reach_path hvv zl bZ_zl_zl (S8 0) (sig8 0) hcl p (sig8 0) (reach_self _ _)
      (List.all_eq_true.1 chain0 p hp)
  · have hzz : z = zr z.2 := Prod.ext h1 rfl
    have ha := hin z.2 h2
    rw [← ends0] at ha
    obtain ⟨p, hp, hpe⟩ := List.mem_map.1 ha
    have hsw : Reach [] (zl (sig8 0)) (zr (sig8 0)) :=
      MulAction.mem_orbit_iff.2 ⟨⟨swapR, swapR_mem⟩, swapR_toR (zl (sig8 0))⟩
    rw [hzz, ← hpe]
    exact reach_path hvv zr bZ_zr_zr (S8 0) (sig8 0) hcr p (sig8 0) hsw (List.all_eq_true.1 chain0 p hp)

/-- **Every root adjacent to `z₀` is reached from `z₁` fixing `z₀`** (the paths of `level_lo 1`). -/
theorem reach_adj {z : Z} (hz : bZ z z = 2) (hz0 : bZ z z₀ = -1) : Reach [z₀] z₁ z := by
  have hvv : bZ (zl (sig8 1)) (zl (sig8 1)) = 2 := by rw [bZ_zl_zl, sig8_root]
  have hcl : ∀ a, condZ [z₀] z₁ (zl a) ↔ condB (S8 1) (sig8 1) a = true := by
    intro a
    rw [condB_iff]
    simp [condZ, z₀, z₁, bZ_zl_zl, AutE8.S8]
  rcases root_split hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hzz : z = zl z.1 := Prod.ext rfl h2
    have hc : condB (S8 1) (sig8 1) z.1 = true := by
      refine (hcl z.1).1 ⟨?_, fun s hs => ?_⟩
      · rw [← hzz]
        exact hz
      · rw [List.mem_singleton] at hs
        rw [hs, ← hzz, hz0, bZ_c1_c0]
    have ha : z.1 ∈ F8 1 := List.mem_filter.2 ⟨mem_R240 h1, hc⟩
    rw [← ends1] at ha
    obtain ⟨p, hp, hpe⟩ := List.mem_map.1 ha
    rw [hzz, ← hpe]
    exact reach_path hvv zl bZ_zl_zl (S8 1) (sig8 1) (fun a h => (hcl a).2 h) p (sig8 1) (reach_self _ _)
      (List.all_eq_true.1 chain1 p hp)
  · exfalso
    have hzz : z = zr z.2 := Prod.ext h1 rfl
    rw [hzz, z₀, bZ_zr_zl] at hz0
    norm_num at hz0

theorem exists_aut_root {x0 : Z} (h0 : bZ x0 x0 = 2) :
    ∃ g : VR ≃ₗ[ℝ] VR, ∃ hg : g ∈ autGrp e8e8R, eqvZ hg z₀ = x0 := by
  obtain ⟨⟨g, hgS⟩, hg⟩ := MulAction.mem_orbit_iff.1 (reach_root h0)
  have hga : g ∈ autGrp e8e8R := (mem_stabZ.1 hgS).1
  have hg' : g (toR z₀) = toR x0 := hg
  exact ⟨g, hga, toR_inj (by rw [eqvZ_apply, toR_actZ, hg'])⟩

/-- **The isometries act transitively on the adjacent pairs of roots.** -/
theorem exists_aut_pair {x0 x1 : Z} (h0 : bZ x0 x0 = 2) (h1 : bZ x1 x1 = 2) (h10 : bZ x1 x0 = -1) :
    ∃ g : VR ≃ₗ[ℝ] VR, ∃ hg : g ∈ autGrp e8e8R, eqvZ hg z₀ = x0 ∧ eqvZ hg z₁ = x1 := by
  obtain ⟨⟨g, hgS⟩, hg⟩ := MulAction.mem_orbit_iff.1 (reach_root h0)
  have hga : g ∈ autGrp e8e8R := (mem_stabZ.1 hgS).1
  have hg' : g (toR z₀) = toR x0 := hg
  have hgi := (autGrp e8e8R).inv_mem hga
  have hc0 : actZ hgi x0 = z₀ := toR_inj (by rw [toR_actZ, ← hg']; exact inv_smul_smul g _)
  have hyy : bZ (actZ hgi x1) (actZ hgi x1) = 2 := by rw [bZ_actZ]; exact h1
  have hy0 : bZ (actZ hgi x1) z₀ = -1 := by rw [← hc0, bZ_actZ]; exact h10
  obtain ⟨⟨h, hhS⟩, hh⟩ := MulAction.mem_orbit_iff.1 (reach_adj hyy hy0)
  obtain ⟨hha, hfix⟩ := mem_stabZ.1 hhS
  have hh' : h (toR z₁) = toR (actZ hgi x1) := hh
  have hh0 : h (toR z₀) = toR z₀ := hfix z₀ (List.mem_singleton_self _)
  refine ⟨g * h, (autGrp e8e8R).mul_mem hga hha, toR_inj ?_, toR_inj ?_⟩
  · rw [eqvZ_apply, toR_actZ]
    show g (h (toR z₀)) = toR x0
    rw [hh0, hg']
  · rw [eqvZ_apply, toR_actZ]
    show g (h (toR z₁)) = toR x1
    rw [hh', toR_actZ]
    exact smul_inv_smul g _

/-! ## 5. The count -/

theorem adj_c0 : adjN RZ bZf z₀ = 56 := by
  rw [adjN, card_filter_RZ]
  decide +kernel

theorem comp_c0c1 : comp RZ bZf z₀ z₁ = 270 := by
  rw [comp_eq_sum]
  have hS : RZ.filter (fun x2 => bZf x2 z₀ = -1 ∧ bZf x2 z₁ = 0) =
      (L480.filter fun x2 => decide (bZf x2 z₀ = -1 ∧ bZf x2 z₁ = 0)).toFinset := by
    ext z
    simp [RZ]
  rw [hS, List.sum_toFinset _ (L480_nodup.filter _)]
  simp only [card_filter_RZ]
  decide +kernel

/-- **`E8 ⊕ E8` has `7257600` `D₄`-frames** (`480 · 56 · 270`). -/
theorem rFrames_e8e8_D4 : rFrames (latA H2) cartanD4 = 7257600 := by
  rw [rFrames_eq_cnt4 (fun z : Z => toQ 16 (emb z)) emb_injective bZf halfDot_emb RZ (latA H2) roots_e8e8]
  have hN : ∀ x0 ∈ RZ, adjN RZ bZf x0 = 56 := fun x0 hx0 => by
    obtain ⟨g, hg, rfl⟩ := exists_aut_root (mem_RZ.1 hx0)
    rw [adjN_equiv (eqvZ hg) (bZf_eqvZ hg) (mem_RZ_eqvZ hg), adj_c0]
  have hM : ∀ x0 ∈ RZ, ∀ x1 ∈ RZ, bZf x1 x0 = -1 → comp RZ bZf x0 x1 = 270 := fun x0 hx0 x1 hx1 h10 => by
    obtain ⟨g, hg, rfl, rfl⟩ := exists_aut_pair (mem_RZ.1 hx0) (mem_RZ.1 hx1) (by rw [bZ_eq_bZf]; exact h10)
    rw [comp_equiv (eqvZ hg) (bZf_eqvZ hg) (mem_RZ_eqvZ hg), comp_c0c1]
  rw [cnt4_eq RZ bZf hN hM, card_RZ]

end RH.EichlerProof

#print axioms RH.EichlerProof.mem_RZ
#print axioms RH.EichlerProof.roots_e8e8
#print axioms RH.EichlerProof.exists_aut_pair
#print axioms RH.EichlerProof.adj_c0
#print axioms RH.EichlerProof.comp_c0c1
#print axioms RH.EichlerProof.rFrames_e8e8_D4
