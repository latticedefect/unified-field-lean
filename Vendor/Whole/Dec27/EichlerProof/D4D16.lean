import Vendor.Whole.Dec27.EichlerProof.D4Count
import Vendor.Whole.Dec24.WittRoots.AutD16

/-!
# The `D₄`-frames of `D16⁺`: `2096640`

`D16⁺ = latA d16Gen` in the coordinates of the frame `f` of `RH.WittRoots.D16Aut` (`f_{2a} = e_{2a} + e_{2a+1}`,
`f_{2a+1} = e_{2a} − e_{2a+1}`, the matrix `Fm`, `Fmᵀ Fm = 2`): an integer vector `c` goes to `Σ cᵢ fᵢ = Fm *ᵥ c`, with
`½ (Fm c) · (Fm c') = c · c'` (`halfDot_embD`).

* **The roots** (`roots_d16_std`). The roots of `latA d16Gen` are exactly the images `Fm c` of the vectors `c ∈ ℤ¹⁶` of
  norm 2, i.e. of the 480 roots `±eᵢ ± eⱼ` of `D₁₆` (`rootsD`, `mem_rootsD`, `exists_rtv_of_norm`). Each `Fm(±eᵢ ± eⱼ)`
  lies in Construction A of `d₁₆⁺`: mod 2 it is `duad(i/2) + duad(j/2)`, a sum of consecutive rows (`gwit_spec`, `rtv_mem`).
  So `Fm` maps the 480 roots of `D₁₆` injectively into the roots of `latA d16Gen`, which number 480
  (`RH.WittSixteen.roots_480_of_goodLat goodLat_D`); hence onto them.
* **Signed permutations** (`sperm`): `c ↦ (εᵢ c_{ρ i})ᵢ` keeps `·` and the norm-2 vectors. One carries the adjacent pair
  `(e₀ + e₁, −e₀ + e₂)` to any adjacent pair of roots (`aut_pair_D`): `ρ` sends the three indices involved to `0, 1, 2`
  (`rho3`, three swaps), `ε` fixes the signs (`eps3`).
* **The count** (`rFrames_d16_D4`): by `cnt4_eq`, `480 · 56 · 78 = 2096640`, with the 56 neighbours of a root and the 78
  completions of an adjacent pair counted by the kernel at the standard pair (`adj_std`, `comp_std`, through `comp_eq_sum`).

Used by name: `RH.EichlerProof.{rFrames_eq_cnt4, cnt4_eq, adjN_equiv, comp_equiv, comp_eq_sum}` (`D4Count.lean`),
`RH.WittRoots.D16Aut.{Fm, FmT_mul, sq_sum_one}` (`AutD16.lean`), `RH.WittSixteen.roots_480_of_goodLat`,
`RH.D16Rung.{goodLat_D, latA, mem_latA, toQ, toQ_injective, halfDot_toQ, redN_toQ_mem, mem_rowCode, redN_apply'}`,
`RH.PlaneJoins.shellL`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerProof

open Matrix RH.D16Rung RH.AbsoluteShtuka RH.OpenAIERH.Tensor RH.CodeLadder RH.PlaneJoins
open RH.WittRoots.D16Aut (Fm FmT_mul sq_sum_one)

-- an import makes `Classical.decEq` and `Classical.propDecidable` global instances (as in `PlaneJoins/GenusSteps.lean`);
-- the kernel counts below need the computable ones
attribute [-instance] Classical.decEq Classical.propDecidable

namespace D16D4

/-- `ℤ¹⁶`, the coordinates in the frame `f`. -/
abbrev Vz := Fin 16 → ℤ

/-! ## 1. The roots of `D₁₆` -/

/-- A sign: `false ↦ 1`, `true ↦ −1`. -/
def sgnB : Bool → ℤ
  | false => 1
  | true => -1

theorem sgnB_ne_zero (b : Bool) : sgnB b ≠ 0 := by cases b <;> decide

theorem sgnB_inj : ∀ a b : Bool, sgnB a = sgnB b → a = b := by decide

theorem sgnB_sq (b : Bool) : sgnB b * sgnB b = 1 := by cases b <;> decide

/-- The vector `sgnB s · eᵢ + sgnB t · eⱼ`. -/
def rtv (i j : Fin 16) (s t : Bool) : Vz := fun k => (if k = i then sgnB s else 0) + (if k = j then sgnB t else 0)

theorem rtv_eq (i j : Fin 16) (s t : Bool) : rtv i j s t = Pi.single i (sgnB s) + Pi.single j (sgnB t) := by
  funext k
  simp only [rtv, Pi.add_apply, Pi.single_apply]

theorem rtv_left {i j : Fin 16} (hij : i ≠ j) (s t : Bool) : rtv i j s t i = sgnB s := by
  simp [rtv, hij]

theorem rtv_right {i j : Fin 16} (hij : i ≠ j) (s t : Bool) : rtv i j s t j = sgnB t := by
  simp [rtv, Ne.symm hij]

theorem rtv_zero {i j k : Fin 16} (hki : k ≠ i) (hkj : k ≠ j) (s t : Bool) : rtv i j s t k = 0 := by
  simp [rtv, hki, hkj]

theorem rtv_ne_zero {i j : Fin 16} (hij : i ≠ j) (s t : Bool) (k : Fin 16) :
    rtv i j s t k ≠ 0 ↔ k = i ∨ k = j := by
  by_cases hki : k = i
  · rw [hki, rtv_left hij]
    exact ⟨fun _ => Or.inl rfl, fun _ => sgnB_ne_zero s⟩
  · by_cases hkj : k = j
    · rw [hkj, rtv_right hij]
      exact ⟨fun _ => Or.inr rfl, fun _ => sgnB_ne_zero t⟩
    · rw [rtv_zero hki hkj]
      exact ⟨fun h => absurd rfl h, fun h => (h.elim hki hkj).elim⟩

theorem rtv_dot (k l : Fin 16) (u v : Bool) (c : Vz) : rtv k l u v ⬝ᵥ c = sgnB u * c k + sgnB v * c l := by
  rw [rtv_eq, add_dotProduct, single_dotProduct, single_dotProduct]

theorem rtv_norm {i j : Fin 16} (hij : i ≠ j) (s t : Bool) : rtv i j s t ⬝ᵥ rtv i j s t = 2 := by
  rw [rtv_dot, rtv_left hij, rtv_right hij]
  linarith [sgnB_sq s, sgnB_sq t]

/-- The parameters `(i, j, s, t)` with `i < j`. -/
abbrev PRt := {q : Fin 16 × Fin 16 × Bool × Bool // q.1 < q.2.1}

/-- The root of a parameter. -/
def rtvq (q : PRt) : Vz := rtv q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2

theorem rtvq_injective : Function.Injective rtvq := by
  rintro ⟨⟨i, j, s, t⟩, hij⟩ ⟨⟨i', j', s', t'⟩, hij'⟩ h
  have h0 : rtv i j s t = rtv i' j' s' t' := h
  have hlt : i < j := hij
  have hlt' : i' < j' := hij'
  have hne : i ≠ j := ne_of_lt hlt
  have hne' : i' ≠ j' := ne_of_lt hlt'
  have a1 : i = i' ∨ i = j' :=
    (rtv_ne_zero hne' s' t' i).1 (by rw [← h0, rtv_left hne]; exact sgnB_ne_zero s)
  have a2 : j = i' ∨ j = j' :=
    (rtv_ne_zero hne' s' t' j).1 (by rw [← h0, rtv_right hne]; exact sgnB_ne_zero t)
  have a3 : i' = i ∨ i' = j :=
    (rtv_ne_zero hne s t i').1 (by rw [h0, rtv_left hne']; exact sgnB_ne_zero s')
  have a4 : j' = i ∨ j' = j :=
    (rtv_ne_zero hne s t j').1 (by rw [h0, rtv_right hne']; exact sgnB_ne_zero t')
  have e : i = i' ∧ j = j' := by
    rw [Fin.lt_def] at hlt hlt'
    simp only [Fin.ext_iff] at a1 a2 a3 a4 ⊢
    omega
  obtain ⟨rfl, rfl⟩ := e
  have es : s = s' := sgnB_inj _ _ (by rw [← rtv_left hne s t, h0, rtv_left hne s' t'])
  have et : t = t' := sgnB_inj _ _ (by rw [← rtv_right hne s t, h0, rtv_right hne s' t'])
  subst es
  subst et
  rfl

/-- **The 480 roots `±eᵢ ± eⱼ` of `D₁₆`.** -/
def rootsD : Finset Vz := Finset.univ.map ⟨rtvq, rtvq_injective⟩

theorem mem_rootsD_iff {c : Vz} : c ∈ rootsD ↔ ∃ q : PRt, rtvq q = c := by
  rw [rootsD, Finset.mem_map]
  exact ⟨fun ⟨q, _, h⟩ => ⟨q, h⟩, fun ⟨q, h⟩ => ⟨q, Finset.mem_univ _, h⟩⟩

theorem card_rootsD : rootsD.card = 480 := by
  rw [rootsD, Finset.card_map, Finset.card_univ]
  decide +kernel

/-- **An integer vector of norm 2 is `±eᵢ ± eⱼ`.** -/
theorem exists_rtv_of_norm {c : Vz} (h : c ⬝ᵥ c = 2) :
    ∃ i j : Fin 16, i < j ∧ ∃ s t : Bool, rtv i j s t = c := by
  have hdot : ∑ j, c j * c j = 2 := h
  obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
    by_contra hc
    have h0 : ∀ j, c j = 0 := fun j => by
      by_contra hj
      exact hc ⟨j, hj⟩
    have hz : ∑ j, c j * c j = 0 := Finset.sum_eq_zero fun j _ => by rw [h0 j, mul_zero]
    rw [hz] at hdot
    exact absurd hdot (by norm_num)
  have hsplit : c k * c k + ∑ j ∈ Finset.univ.erase k, c j * c j = ∑ j, c j * c j :=
    Finset.add_sum_erase Finset.univ (fun j => c j * c j) (Finset.mem_univ k)
  have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase k, c j * c j := Finset.sum_nonneg fun j _ => mul_self_nonneg (c j)
  have hk2 : c k * c k ≤ 2 := by linarith
  have hk1 : c k = 1 ∨ c k = -1 := by
    have h1 : c k ≤ 1 := by
      by_contra hcon
      have h4 : 2 * 2 ≤ c k * c k := mul_le_mul (by omega) (by omega) (by norm_num) (by omega)
      linarith
    have h2 : -1 ≤ c k := by
      by_contra hcon
      have h4 : 2 * 2 ≤ (-c k) * (-c k) := mul_le_mul (by omega) (by omega) (by norm_num) (by omega)
      rw [neg_mul_neg] at h4
      linarith
    omega
  have hkk : c k * c k = 1 := by rcases hk1 with h1 | h1 <;> rw [h1] <;> norm_num
  obtain ⟨m, hm⟩ : ∃ m : Vz, m = fun j => if j = k then 0 else c j := ⟨_, rfl⟩
  have hmk : m k = 0 := by rw [hm]; simp
  have hmj : ∀ j, j ≠ k → m j = c j := fun j hj => by rw [hm]; simp [hj]
  have hm1 : ∑ j, m j * m j = 1 := by
    have hs : m k * m k + ∑ j ∈ Finset.univ.erase k, m j * m j = ∑ j, m j * m j :=
      Finset.add_sum_erase Finset.univ (fun j => m j * m j) (Finset.mem_univ k)
    have hrest : ∑ j ∈ Finset.univ.erase k, m j * m j = ∑ j ∈ Finset.univ.erase k, c j * c j :=
      Finset.sum_congr rfl fun j hj => by rw [hmj j (Finset.ne_of_mem_erase hj)]
    rw [← hs, hmk, hrest]
    linarith
  obtain ⟨l, hl1, hl0⟩ := sq_sum_one hm1
  have hlk : l ≠ k := by
    rintro rfl
    rw [hmk] at hl1
    norm_num at hl1
  have hcl : c l = 1 ∨ c l = -1 := by rw [← hmj l hlk]; exact hl1
  have hc : c = Pi.single k (c k) + Pi.single l (c l) := by
    funext j
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hjk : j = k
    · have hjl : ¬j = l := by rw [hjk]; exact Ne.symm hlk
      rw [if_pos hjk, if_neg hjl, hjk, add_zero]
    · by_cases hjl : j = l
      · rw [if_neg hjk, if_pos hjl, hjl, zero_add]
      · rw [if_neg hjk, if_neg hjl, add_zero, ← hmj j hjk]
        exact hl0 j hjl
  have hsg : ∀ x : ℤ, x = 1 ∨ x = -1 → ∃ b, sgnB b = x := by
    rintro x (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  obtain ⟨bk, hbk⟩ := hsg _ hk1
  obtain ⟨bl, hbl⟩ := hsg _ hcl
  rcases lt_or_gt_of_ne hlk with hlt | hlt
  · refine ⟨l, k, hlt, bl, bk, ?_⟩
    rw [rtv_eq, hbl, hbk]
    exact (hc.trans (add_comm _ _)).symm
  · refine ⟨k, l, hlt, bk, bl, ?_⟩
    rw [rtv_eq, hbk, hbl]
    exact hc.symm

/-- **The roots of `D₁₆` are the integer vectors of norm 2.** -/
theorem mem_rootsD {c : Vz} : c ∈ rootsD ↔ c ⬝ᵥ c = 2 := by
  rw [mem_rootsD_iff]
  constructor
  · rintro ⟨⟨⟨i, j, s, t⟩, hij⟩, rfl⟩
    have hij' : i < j := hij
    exact rtv_norm (ne_of_lt hij') s t
  · intro h
    obtain ⟨i, j, hij, s, t, rfl⟩ := exists_rtv_of_norm h
    exact ⟨⟨(i, j, s, t), hij⟩, rfl⟩

/-- The form: the dot product of `ℤ¹⁶`. -/
def bDot (u w : Vz) : ℤ := u ⬝ᵥ w

/-- `e₀ + e₁`. -/
def stdA : Vz := rtv 0 1 false false

/-- `−e₀ + e₂`, adjacent to `stdA`. -/
def stdB : Vz := rtv 0 2 true false

theorem stdA_eq : stdA = Pi.single 0 1 + Pi.single 1 1 := rtv_eq 0 1 false false

theorem stdB_eq : stdB = Pi.single 0 (-1) + Pi.single 2 1 := rtv_eq 0 2 true false

/-! ## 2. Into Construction A of `d₁₆⁺` -/

/-- The frame map `c ↦ Σ cᵢ fᵢ`, into `ℚ¹⁶`. -/
def embD (c : Vz) : Fin 16 → ℚ := toQ 16 (Fm *ᵥ c)

theorem fm_dot (u w : Vz) : (Fm *ᵥ u) ⬝ᵥ (Fm *ᵥ w) = 2 * (u ⬝ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, FmT_mul, Matrix.vecMul_smul,
    Matrix.vecMul_one, smul_dotProduct, smul_eq_mul]

theorem halfDot_embD (u w : Vz) : halfDot 16 (embD u) (embD w) = (bDot u w : ℚ) := by
  unfold embD
  rw [halfDot_toQ, fm_dot, bDot]
  push_cast
  ring

theorem embD_injective : Function.Injective embD := by
  intro u w h
  have h1 : Fm *ᵥ u = Fm *ᵥ w := toQ_injective (show toQ 16 (Fm *ᵥ u) = toQ 16 (Fm *ᵥ w) from h)
  have h2 : (Fmᵀ * Fm) *ᵥ u = (Fmᵀ * Fm) *ᵥ w := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1]
  rw [FmT_mul, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at h2
  funext k
  have h3 := congrFun h2 k
  simp only [Pi.smul_apply, smul_eq_mul] at h3
  omega

/-- `gᵢ = eᵢ − e₀`. -/
def gvec (i : Fin 16) : Vz := Pi.single i 1 - Pi.single 0 1

/-- The rows of `d₁₆⁺` summing to `Fm gᵢ` mod 2: the first `⌊i/2⌋` (row `a` is `duad a + duad (a + 1)`). -/
def gwit (i : Fin 16) : Fin 8 → ZMod 2 := fun k => if k.val < i.val / 2 then 1 else 0

theorem gwit_spec : ∀ i k : Fin 16, (gwit i ᵥ* d16Gen) k = ((Fm *ᵥ gvec i) k : ZMod 2) := by decide +kernel

theorem stdA_spec : ∀ k : Fin 16, ((0 : Fin 8 → ZMod 2) ᵥ* d16Gen) k = ((Fm *ᵥ stdA) k : ZMod 2) := by
  decide +kernel

theorem mem_of_wit {y : Vz} (a : Fin 8 → ZMod 2) (h : ∀ k, (a ᵥ* d16Gen) k = (y k : ZMod 2)) :
    y ∈ constrA d16Gen :=
  redN_toQ_mem.2 (mem_rowCode.2 ⟨a, funext fun k => by rw [h k, redN_apply']⟩)

/-- `c ↦ Fm c`, additive. -/
def fmH : Vz →+ Vz := AddMonoidHom.mk' (fun c => Fm *ᵥ c) (fun u w => Matrix.mulVec_add Fm u w)

/-- The `c` with `Fm c ∈ constrA d16Gen`. -/
def LcD : AddSubgroup Vz := (constrA d16Gen).comap fmH

theorem mem_LcD {c : Vz} : c ∈ LcD ↔ Fm *ᵥ c ∈ constrA d16Gen := Iff.rfl

theorem rtv_mem (i j : Fin 16) (s t : Bool) : rtv i j s t ∈ LcD := by
  have hg : ∀ m, gvec m ∈ LcD := fun m => mem_LcD.2 (mem_of_wit (gwit m) (gwit_spec m))
  have hx : (Pi.single 0 1 + Pi.single 1 1 : Vz) ∈ LcD := by
    rw [← stdA_eq]
    exact mem_LcD.2 (mem_of_wit 0 stdA_spec)
  rw [rtv_eq]
  cases s <;> cases t
  · have e : Pi.single i (sgnB false) + Pi.single j (sgnB false) =
        gvec i + gvec j + (Pi.single 0 1 + Pi.single 1 1) - gvec 1 := by
      simp only [sgnB, gvec]
      abel
    rw [e]
    exact sub_mem (add_mem (add_mem (hg i) (hg j)) hx) (hg 1)
  · have e : Pi.single i (sgnB false) + Pi.single j (sgnB true) = gvec i - gvec j := by
      simp only [sgnB, gvec, Pi.single_neg]
      abel
    rw [e]
    exact sub_mem (hg i) (hg j)
  · have e : Pi.single i (sgnB true) + Pi.single j (sgnB false) = gvec j - gvec i := by
      simp only [sgnB, gvec, Pi.single_neg]
      abel
    rw [e]
    exact sub_mem (hg j) (hg i)
  · have e : Pi.single i (sgnB true) + Pi.single j (sgnB true) =
        -(gvec i + gvec j + (Pi.single 0 1 + Pi.single 1 1) - gvec 1) := by
      simp only [sgnB, gvec, Pi.single_neg]
      abel
    rw [e]
    exact neg_mem (sub_mem (add_mem (add_mem (hg i) (hg j)) hx) (hg 1))

/-- **`Fm` carries the roots of `D₁₆` into Construction A of `d₁₆⁺`.** -/
theorem fm_mem {c : Vz} (hc : c ∈ rootsD) : Fm *ᵥ c ∈ constrA d16Gen := by
  obtain ⟨⟨⟨i, j, s, t⟩, _⟩, rfl⟩ := mem_rootsD_iff.1 hc
  exact mem_LcD.1 (rtv_mem i j s t)

/-- **The roots of `latA d16Gen` are `Fm (±eᵢ ± eⱼ)`.** -/
theorem roots_rootsD (x : Fin 16 → ℚ) :
    (x ∈ latA d16Gen ∧ halfDot 16 x x = 2) ↔ ∃ u ∈ rootsD, embD u = x := by
  have hsub : embD '' (rootsD : Set Vz) ⊆ shellL (latA d16Gen) 1 := by
    rintro _ ⟨u, hu, rfl⟩
    have hu' : u ∈ rootsD := Finset.mem_coe.1 hu
    show embD u ∈ latA d16Gen ∧ halfDot 16 (embD u) (embD u) = 2 * ((1 : ℕ) : ℚ)
    refine ⟨mem_latA.2 ⟨Fm *ᵥ u, fm_mem hu', rfl⟩, ?_⟩
    rw [halfDot_embD, bDot, mem_rootsD.1 hu']
    norm_num
  have hcard : (shellL (latA d16Gen) 1).ncard = 480 := RH.WittSixteen.roots_480_of_goodLat goodLat_D
  have hfin : (shellL (latA d16Gen) 1).Finite := Set.finite_of_ncard_ne_zero (by rw [hcard]; norm_num)
  have himg : (embD '' (rootsD : Set Vz)).ncard = 480 := by
    rw [Set.ncard_image_of_injective _ embD_injective, Set.ncard_coe_finset, card_rootsD]
  have heq : embD '' (rootsD : Set Vz) = shellL (latA d16Gen) 1 :=
    Set.eq_of_subset_of_ncard_le hsub (hcard.trans himg.symm).le hfin
  constructor
  · rintro ⟨hx, hxx⟩
    have hmem : x ∈ shellL (latA d16Gen) 1 := by
      show x ∈ latA d16Gen ∧ halfDot 16 x x = 2 * ((1 : ℕ) : ℚ)
      exact ⟨hx, by rw [hxx]; norm_num⟩
    rw [← heq] at hmem
    obtain ⟨u, hu, rfl⟩ := hmem
    exact ⟨u, Finset.mem_coe.1 hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    have hmem : embD u ∈ latA d16Gen ∧ halfDot 16 (embD u) (embD u) = 2 * ((1 : ℕ) : ℚ) :=
      hsub ⟨u, Finset.mem_coe.2 hu, rfl⟩
    exact ⟨hmem.1, by rw [hmem.2]; norm_num⟩

/-! ## 3. Signed permutations -/

section Signed

variable (ρ : Equiv.Perm (Fin 16)) (ε : Fin 16 → ℤ) (hε : ∀ i, ε i * ε i = 1)

/-- The signed permutation `c ↦ (εᵢ c_{ρ i})ᵢ`. -/
def sperm : Vz ≃ Vz where
  toFun c i := ε i * c (ρ i)
  invFun c k := ε (ρ.symm k) * c (ρ.symm k)
  left_inv c := by
    funext k
    show ε (ρ.symm k) * (ε (ρ.symm k) * c (ρ (ρ.symm k))) = c k
    rw [Equiv.apply_symm_apply, ← mul_assoc, hε, one_mul]
  right_inv c := by
    funext i
    show ε i * (ε (ρ.symm (ρ i)) * c (ρ.symm (ρ i))) = c i
    rw [Equiv.symm_apply_apply, ← mul_assoc, hε, one_mul]

theorem sperm_apply (c : Vz) (i : Fin 16) : sperm ρ ε hε c i = ε i * c (ρ i) := rfl

theorem sperm_dot (u w : Vz) : sperm ρ ε hε u ⬝ᵥ sperm ρ ε hε w = u ⬝ᵥ w := by
  simp only [dotProduct, sperm_apply]
  calc ∑ i, ε i * u (ρ i) * (ε i * w (ρ i)) = ∑ i, u (ρ i) * w (ρ i) :=
        Finset.sum_congr rfl fun i _ => by
          rw [show ε i * u (ρ i) * (ε i * w (ρ i)) = (ε i * ε i) * (u (ρ i) * w (ρ i)) by ring, hε, one_mul]
    _ = ∑ k, u k * w k := Equiv.sum_comp ρ (fun k => u k * w k)

theorem sperm_add (u w : Vz) : sperm ρ ε hε (u + w) = sperm ρ ε hε u + sperm ρ ε hε w := by
  funext i
  simp only [sperm_apply, Pi.add_apply, mul_add]

theorem sperm_single (m : Fin 16) (x : ℤ) :
    sperm ρ ε hε (Pi.single m x) = Pi.single (ρ.symm m) (ε (ρ.symm m) * x) := by
  funext i
  rw [sperm_apply, Pi.single_apply, Pi.single_apply]
  by_cases h : i = ρ.symm m
  · rw [if_pos h, if_pos (show ρ i = m by rw [h, Equiv.apply_symm_apply]), h]
  · rw [if_neg h, if_neg (fun h' : ρ i = m => h (by rw [← h', Equiv.symm_apply_apply])), mul_zero]

end Signed

/-- Three swaps sending `a, b, d` to `0, 1, 2`. -/
def rho3 (a b d : Fin 16) : Equiv.Perm (Fin 16) :=
  (Equiv.swap a 0).trans ((Equiv.swap (Equiv.swap a 0 b) 1).trans
    (Equiv.swap (Equiv.swap (Equiv.swap a 0 b) 1 (Equiv.swap a 0 d)) 2))

theorem rho3_spec {a b d : Fin 16} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    rho3 a b d a = 0 ∧ rho3 a b d b = 1 ∧ rho3 a b d d = 2 := by
  have h1a : Equiv.swap a 0 a = 0 := Equiv.swap_apply_left a 0
  have h1b : Equiv.swap a 0 b ≠ 0 := fun h => hab ((Equiv.swap a 0).injective (h1a.trans h.symm))
  have h20 : Equiv.swap (Equiv.swap a 0 b) 1 0 = 0 := Equiv.swap_apply_of_ne_of_ne h1b.symm (by decide)
  have h2b : Equiv.swap (Equiv.swap a 0 b) 1 (Equiv.swap a 0 b) = 1 := Equiv.swap_apply_left _ _
  have h2d0 : Equiv.swap (Equiv.swap a 0 b) 1 (Equiv.swap a 0 d) ≠ 0 := fun h =>
    had ((Equiv.swap a 0).injective
      (h1a.trans ((Equiv.swap (Equiv.swap a 0 b) 1).injective (h.trans h20.symm)).symm))
  have h2d1 : Equiv.swap (Equiv.swap a 0 b) 1 (Equiv.swap a 0 d) ≠ 1 := fun h =>
    hbd ((Equiv.swap a 0).injective ((Equiv.swap (Equiv.swap a 0 b) 1).injective (h2b.trans h.symm)))
  refine ⟨?_, ?_, ?_⟩
  · rw [rho3, Equiv.trans_apply, Equiv.trans_apply, h1a, h20]
    exact Equiv.swap_apply_of_ne_of_ne h2d0.symm (by decide)
  · rw [rho3, Equiv.trans_apply, Equiv.trans_apply, h2b]
    exact Equiv.swap_apply_of_ne_of_ne h2d1.symm (by decide)
  · rw [rho3, Equiv.trans_apply, Equiv.trans_apply]
    exact Equiv.swap_apply_left _ _

/-- The signs `sgnB s, sgnB t, sgnB v` at `a, b, d`, and `1` elsewhere. -/
def eps3 (a b d : Fin 16) (s t v : Bool) (i : Fin 16) : ℤ :=
  if i = a then sgnB s else if i = b then sgnB t else if i = d then sgnB v else 1

theorem eps3_sq (a b d : Fin 16) (s t v : Bool) (i : Fin 16) :
    eps3 a b d s t v i * eps3 a b d s t v i = 1 := by
  unfold eps3
  split_ifs <;> first | exact sgnB_sq _ | norm_num

/-- **The standard pair goes to `(s eₐ + t e_b, −s eₐ + v e_d)`** by a signed permutation. -/
theorem aut_std_D {a b d : Fin 16} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (s t v : Bool) :
    ∃ Φ : Vz ≃ Vz, (∀ x y, bDot (Φ x) (Φ y) = bDot x y) ∧ (∀ x, Φ x ∈ rootsD ↔ x ∈ rootsD) ∧
      Φ stdA = Pi.single a (sgnB s) + Pi.single b (sgnB t) ∧
      Φ stdB = Pi.single a (-sgnB s) + Pi.single d (sgnB v) := by
  obtain ⟨ha, hb, hd⟩ := rho3_spec hab had hbd
  have e0 : (rho3 a b d).symm 0 = a := (Equiv.symm_apply_eq _).2 ha.symm
  have e1 : (rho3 a b d).symm 1 = b := (Equiv.symm_apply_eq _).2 hb.symm
  have e2 : (rho3 a b d).symm 2 = d := (Equiv.symm_apply_eq _).2 hd.symm
  have ea : eps3 a b d s t v a = sgnB s := by simp [eps3]
  have eb : eps3 a b d s t v b = sgnB t := by simp [eps3, Ne.symm hab]
  have ed : eps3 a b d s t v d = sgnB v := by simp [eps3, Ne.symm had, Ne.symm hbd]
  refine ⟨sperm (rho3 a b d) (eps3 a b d s t v) (eps3_sq a b d s t v),
    fun x y => sperm_dot (rho3 a b d) (eps3 a b d s t v) (eps3_sq a b d s t v) x y,
    fun x => by rw [mem_rootsD, mem_rootsD, sperm_dot], ?_, ?_⟩
  · rw [stdA_eq, sperm_add, sperm_single, sperm_single, e0, e1, ea, eb, mul_one, mul_one]
  · rw [stdB_eq, sperm_add, sperm_single, sperm_single, e0, e2, ea, ed, mul_neg_one, mul_one]

theorem third16 : ∀ i j : Fin 16, ∃ d : Fin 16, d ≠ i ∧ d ≠ j := by decide +kernel

/-- **The signed permutations act transitively on the roots.** -/
theorem aut_root_D {x0 : Vz} (h0 : x0 ∈ rootsD) :
    ∃ Φ : Vz ≃ Vz, (∀ x y, bDot (Φ x) (Φ y) = bDot x y) ∧ (∀ x, Φ x ∈ rootsD ↔ x ∈ rootsD) ∧
      Φ stdA = x0 := by
  obtain ⟨⟨⟨i, j, s, t⟩, hij⟩, rfl⟩ := mem_rootsD_iff.1 h0
  have hij' : i < j := hij
  obtain ⟨d, hdi, hdj⟩ := third16 i j
  obtain ⟨Φ, h1, h2, h3, -⟩ := aut_std_D (ne_of_lt hij') (Ne.symm hdi) (Ne.symm hdj) s t false
  exact ⟨Φ, h1, h2, h3.trans (rtv_eq i j s t).symm⟩

theorem aut_rtv_D {i j k l : Fin 16} (hij : i < j) (hkl : k < l) (s t u v : Bool)
    (h10 : rtv k l u v ⬝ᵥ rtv i j s t = -1) :
    ∃ Φ : Vz ≃ Vz, (∀ x y, bDot (Φ x) (Φ y) = bDot x y) ∧ (∀ x, Φ x ∈ rootsD ↔ x ∈ rootsD) ∧
      Φ stdA = rtv i j s t ∧ Φ stdB = rtv k l u v := by
  have hne : i ≠ j := ne_of_lt hij
  have hne' : k ≠ l := ne_of_lt hkl
  have hneg : ∀ a b : Bool, sgnB a * sgnB b = -1 → sgnB a = -sgnB b := by decide
  have hpar : ∀ a b c d : Bool, sgnB a * sgnB b + sgnB c * sgnB d ≠ -1 := by decide
  rw [rtv_dot] at h10
  by_cases hki : k = i
  · have hli : l ≠ i := fun h => hne' (hki.trans h.symm)
    by_cases hlj : l = j
    · rw [hki, hlj, rtv_left hne, rtv_right hne] at h10
      exact absurd h10 (hpar u s v t)
    · rw [hki, rtv_left hne, rtv_zero hli hlj, mul_zero, add_zero] at h10
      obtain ⟨Φ, h1, h2, e0, e1⟩ := aut_std_D hne (Ne.symm hli) (Ne.symm hlj) s t v
      refine ⟨Φ, h1, h2, by rw [e0, rtv_eq], ?_⟩
      rw [e1, rtv_eq, hki, hneg u s h10]
  · by_cases hkj : k = j
    · have hjl : j < l := by rw [← hkj]; exact hkl
      have hli : l ≠ i := (ne_of_lt (hij.trans hjl)).symm
      have hlj : l ≠ j := (ne_of_lt hjl).symm
      rw [hkj, rtv_right hne, rtv_zero hli hlj, mul_zero, add_zero] at h10
      obtain ⟨Φ, h1, h2, e0, e1⟩ := aut_std_D (Ne.symm hne) (Ne.symm hlj) (Ne.symm hli) t s v
      refine ⟨Φ, h1, h2, by rw [e0, rtv_eq]; exact add_comm _ _, ?_⟩
      rw [e1, rtv_eq, hkj, hneg u t h10]
    · rw [rtv_zero hki hkj, mul_zero, zero_add] at h10
      by_cases hli : l = i
      · rw [hli, rtv_left hne] at h10
        obtain ⟨Φ, h1, h2, e0, e1⟩ := aut_std_D hne (Ne.symm hki) (Ne.symm hkj) s t u
        refine ⟨Φ, h1, h2, by rw [e0, rtv_eq], ?_⟩
        rw [e1, rtv_eq, hli, hneg v s h10]
        exact add_comm _ _
      · by_cases hlj : l = j
        · rw [hlj, rtv_right hne] at h10
          obtain ⟨Φ, h1, h2, e0, e1⟩ := aut_std_D (Ne.symm hne) (Ne.symm hkj) (Ne.symm hki) t s u
          refine ⟨Φ, h1, h2, by rw [e0, rtv_eq]; exact add_comm _ _, ?_⟩
          rw [e1, rtv_eq, hlj, hneg v t h10]
          exact add_comm _ _
        · rw [rtv_zero hli hlj, mul_zero] at h10
          exact absurd h10 (by norm_num)

/-- **The signed permutations act transitively on the adjacent pairs of roots.** -/
theorem aut_pair_D {x0 x1 : Vz} (h0 : x0 ∈ rootsD) (h1 : x1 ∈ rootsD) (h10 : bDot x1 x0 = -1) :
    ∃ Φ : Vz ≃ Vz, (∀ x y, bDot (Φ x) (Φ y) = bDot x y) ∧ (∀ x, Φ x ∈ rootsD ↔ x ∈ rootsD) ∧
      Φ stdA = x0 ∧ Φ stdB = x1 := by
  obtain ⟨⟨⟨i, j, s, t⟩, hij⟩, rfl⟩ := mem_rootsD_iff.1 h0
  obtain ⟨⟨⟨k, l, u, v⟩, hkl⟩, rfl⟩ := mem_rootsD_iff.1 h1
  exact aut_rtv_D hij hkl s t u v h10

/-! ## 4. The standard pair, counted -/

/-- **56 roots are adjacent to `e₀ + e₁`.** -/
theorem adj_std : adjN rootsD bDot stdA = 56 := by decide +kernel

/-- **78 completions of `(e₀ + e₁, −e₀ + e₂)`**: `x₂, x₃` among the 27 roots adjacent to the first and orthogonal to the
second (`−e₀ − e₂` and `−e₁ ± eₖ`, `k ≥ 3`), with `x₂ ⊥ x₃`. -/
theorem comp_std : comp rootsD bDot stdA stdB = 78 := by
  rw [comp_eq_sum]
  have h : ∀ x2 : Vz, (rootsD.filter fun x3 => bDot x3 stdA = -1 ∧ bDot x3 stdB = 0 ∧ bDot x3 x2 = 0) =
      (rootsD.filter fun x3 => bDot x3 stdA = -1 ∧ bDot x3 stdB = 0).filter fun x3 => bDot x3 x2 = 0 := by
    intro x2
    ext x3
    simp only [Finset.mem_filter, and_assoc]
  refine (Finset.sum_congr rfl fun x2 _ => congrArg Finset.card (h x2)).trans ?_
  decide +kernel

end D16D4

open D16D4

/-- **The roots of `D16⁺ = latA d16Gen` are the images under the frame `f` of the vectors of norm 2 of `ℤ¹⁶`**, i.e.
of the 480 roots `±eᵢ ± eⱼ` of `D₁₆`: `x` is a root iff `x = Σ cᵢ fᵢ = Fm c` with `c · c = 2`. -/
theorem roots_d16_std (x : Fin 16 → ℚ) :
    (x ∈ latA d16Gen ∧ halfDot 16 x x = 2) ↔ ∃ c : Fin 16 → ℤ, c ⬝ᵥ c = 2 ∧ toQ 16 (Fm *ᵥ c) = x := by
  rw [roots_rootsD]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, mem_rootsD.1 hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, mem_rootsD.2 hc, rfl⟩

/-- **`D16⁺` has `2096640` `D₄`-frames** (`480 · 56 · 78`). -/
theorem rFrames_d16_D4 : rFrames (latA d16Gen) cartanD4 = 2096640 := by
  rw [rFrames_eq_cnt4 embD embD_injective bDot halfDot_embD rootsD (latA d16Gen) roots_rootsD]
  have hN : ∀ x0 ∈ rootsD, adjN rootsD bDot x0 = 56 := fun x0 hx0 => by
    obtain ⟨Φ, hb, hR, rfl⟩ := aut_root_D hx0
    rw [adjN_equiv Φ hb hR, adj_std]
  have hM : ∀ x0 ∈ rootsD, ∀ x1 ∈ rootsD, bDot x1 x0 = -1 → comp rootsD bDot x0 x1 = 78 :=
    fun x0 hx0 x1 hx1 h10 => by
      obtain ⟨Φ, hb, hR, rfl, rfl⟩ := aut_pair_D hx0 hx1 h10
      rw [comp_equiv Φ hb hR, comp_std]
  rw [cnt4_eq rootsD bDot hN hM, card_rootsD]

end RH.EichlerProof

#print axioms RH.EichlerProof.D16D4.mem_rootsD
#print axioms RH.EichlerProof.D16D4.roots_rootsD
#print axioms RH.EichlerProof.D16D4.aut_pair_D
#print axioms RH.EichlerProof.D16D4.adj_std
#print axioms RH.EichlerProof.D16D4.comp_std
#print axioms RH.EichlerProof.roots_d16_std
#print axioms RH.EichlerProof.rFrames_d16_D4
