import Mathlib
import Vendor.Whole.Dec24.D16Rung.TwoTable

/-!
# The second row of the rank-16 2-neighbour table, from `D16⁺` in frame coordinates

Tom, 2026-12-24: "Second row at 2 / Set up D16⁺ in frame coordinates and prove 12870 ／ 20025".

`certD` (`RH.D16Rung.TwoNeighbours`) is the frame basis of `D16⁺`: with `f₂ᵢ = e₂ᵢ + e₂ᵢ₊₁`, `f₂ᵢ₊₁ = e₂ᵢ − e₂ᵢ₊₁` (an
orthonormal frame for `½ x · y`) and `s = Σ e₂ᵢ = ½ Σ fᵢ`, its rows are `2f₀, s, f₀ + f₂, …, f₀ + f₁₅`, with Gram
`G₀₀ = G₁₁ = 4`, `G₀₁ = 1`, `G₀ⱼ = 2`, `G₁ⱼ = 1`, `Gⱼₖ = 1 + δⱼₖ` (`j, k ≥ 2`).

* **Transvections keep the form** (`qbar_add`, `qbar_Tr`): `q(c + λρ) = q(c) + λ² q(ρ) + λ b(c, ρ)`, so the transvection of
  a root preserves `q`.
* **The 14 tail coordinates are permuted by reflections** (`Tr_swap`, `class2_permC`, `qbar_permC`): `fᵢ − fⱼ` is a root
  and its transvection on `L/2L` swaps the coordinates `i, j`. So the class and the form of a line depend only on its
  type `(c₀, c₁, weight of c₂ … c₁₅)` (`exists_permC`, from `Set.powersetCard.isPretransitive`; `class2_congr`).
* **The 28 singular types** (`rep4_ok`, `class2_canon0`): 24 hold a vector with `½ a · a = 4` (`rep4Table`), so their
  2-neighbour is the reflection `s_a(D16⁺)`, not `E8 ⊕ E8` (`not_class2_of_norm4`); the four types `(a, 0, 7)`, `(a, 0, 8)`
  are one orbit of reflections with the line `cw`, whose 2-neighbour along `2gH` is Construction A of Hamming ⊕ Hamming
  itself (`nbr2_vH`, the adapted bases `KH`, `KG` of `nbr2_v2` with their roles exchanged).
* **The row** (`class2_certD_iff`, `count2_certD`): a singular line of `D16⁺/2` has a 2-neighbour isometric to `E8 ⊕ E8`
  exactly when `c₁ = 0` and its tail has weight 7 or 8, `2 (C(14,7) + C(14,8)) = 12870` lines; the other `20025` give
  `D16⁺`. With the first row (`RH.D16Rung.count2_certH`) this is the whole measured table (`latNbr_two`), so the glued
  genus `rank16 genusNbr` carries the lattices' own counts at every prime (`rank16_nbr_eq_latNbr`).
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RH.D16Rung

open Finset Matrix RH.OpenAIERH.Tensor RH.CodeLadder RH.GluedGenus RH.Rank16Holonomy RH.ShtukaFamily

/-! ## 1. Transvections keep the form -/

theorem qbar_add (G : Matrix (Fin 16) (Fin 16) ℤ) (c d : Fin 16 → ZMod 2) :
    qbar G (c + d) = qbar G c + qbar G d + c ⬝ᵥ ((up2 G + (up2 G)ᵀ) *ᵥ d) := by
  simp only [qbar, Matrix.mulVec_add, Matrix.add_mulVec, dotProduct_add, add_dotProduct, Matrix.mulVec_transpose]
  rw [dotProduct_comm c (d ᵥ* up2 G), ← Matrix.dotProduct_mulVec]
  ring

theorem qbar_smul (G : Matrix (Fin 16) (Fin 16) ℤ) (s : ZMod 2) (d : Fin 16 → ZMod 2) :
    qbar G (s • d) = s * s * qbar G d := by
  simp only [qbar, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- The polar form of `q` is `G mod 2`. -/
theorem Cert.Gm_eq {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (C : Cert gen) :
    C.G.map (Int.cast : ℤ → ZMod 2) = up2 C.G + (up2 C.G)ᵀ := by
  ext i j
  have h := congrFun (congrFun C.hU i) j
  simp only [Matrix.add_apply, Matrix.transpose_apply] at h
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.transpose_apply, up2]
  rw [h, Int.cast_add]

/-- **A root transvection preserves the form.** -/
theorem qbar_Tr {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (C : Cert gen) {ρ : Fin 16 → ℤ}
    (hρ : ρ ⬝ᵥ (C.G *ᵥ ρ) = 2) (c : Fin 16 → ZMod 2) : qbar C.G (Tr C ρ c) = qbar C.G c := by
  have h1 : ρ ⬝ᵥ (upZ C.G *ᵥ ρ) = 1 := by have := C.form_two ρ; omega
  have hqr : qbar C.G (fun i => (ρ i : ZMod 2)) = 1 := by rw [← C.qbar_cast, h1, Int.cast_one]
  unfold Tr
  rw [qbar_add, qbar_smul, hqr, ← C.Gm_eq, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  generalize c ⬝ᵥ (C.G.map (Int.cast : ℤ → ZMod 2) *ᵥ fun i => (ρ i : ZMod 2)) = l
  have key : ∀ x y : ZMod 2, x + y * y * 1 + y * y = x := by decide
  exact key _ _

/-! ## 2. Tails and their permutations -/

/-- The tail of a line: its 14 coordinates `c₂, …, c₁₅`, on `f₀ + f₂, …, f₀ + f₁₅`. -/
def tl (c : Fin 16 → ZMod 2) : Fin 14 → ZMod 2 := fun j => c (Fin.natAdd 2 j)

/-- The weight of the tail. -/
def wt (c : Fin 16 → ZMod 2) : ℕ := (univ.filter fun j : Fin 14 => tl c j = 1).card

theorem wt_le (c : Fin 16 → ZMod 2) : wt c ≤ 14 :=
  (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])

/-- A permutation of the 14 tail coordinates, on `Fin 16`. -/
def liftP (σ : Equiv.Perm (Fin 14)) (i : Fin 16) : Fin 16 :=
  Fin.addCases (m := 2) (n := 14) (motive := fun _ => Fin 16) (fun i => Fin.castAdd 14 i)
    (fun j => Fin.natAdd 2 (σ j)) i

/-- The line with its tail permuted. -/
def permC (σ : Equiv.Perm (Fin 14)) (c : Fin 16 → ZMod 2) : Fin 16 → ZMod 2 := fun i => c (liftP σ i)

theorem permC_castAdd (σ : Equiv.Perm (Fin 14)) (c : Fin 16 → ZMod 2) (i : Fin 2) :
    permC σ c (Fin.castAdd 14 i) = c (Fin.castAdd 14 i) := by
  simp only [permC, liftP, Fin.addCases_left]

theorem permC_natAdd (σ : Equiv.Perm (Fin 14)) (c : Fin 16 → ZMod 2) (j : Fin 14) :
    permC σ c (Fin.natAdd 2 j) = c (Fin.natAdd 2 (σ j)) := by
  simp only [permC, liftP, Fin.addCases_right]

theorem ext16 {c c' : Fin 16 → ZMod 2} (h0 : ∀ i : Fin 2, c (Fin.castAdd 14 i) = c' (Fin.castAdd 14 i))
    (h1 : ∀ j : Fin 14, c (Fin.natAdd 2 j) = c' (Fin.natAdd 2 j)) : c = c' := by
  funext i
  exact Fin.addCases (m := 2) (n := 14) (motive := fun i => c i = c' i) h0 h1 i

theorem permC_one (c : Fin 16 → ZMod 2) : permC 1 c = c :=
  ext16 (fun i => permC_castAdd _ _ _) (fun j => by simp only [permC_natAdd, Equiv.Perm.one_apply])

theorem permC_mul (σ τ : Equiv.Perm (Fin 14)) (c : Fin 16 → ZMod 2) :
    permC (σ * τ) c = permC τ (permC σ c) :=
  ext16 (fun i => by simp only [permC_castAdd]) (fun j => by simp only [permC_natAdd, Equiv.Perm.mul_apply])

theorem castAdd_ne_natAdd' (i : Fin 2) (x : Fin 14) : (Fin.castAdd 14 i : Fin 16) ≠ Fin.natAdd 2 x := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
  have := i.isLt
  omega

theorem natAdd2_eq (j x : Fin 14) : ((Fin.natAdd 2 j : Fin 16) = Fin.natAdd 2 x) ↔ j = x := by
  rw [Fin.ext_iff, Fin.ext_iff, Fin.val_natAdd, Fin.val_natAdd]
  omega

/-- The unit vectors of `ℤ¹⁶` and `𝔽₂¹⁶`. -/
def e16 (i : Fin 16) : Fin 16 → ℤ := Pi.single i 1
def z16 (i : Fin 16) : Fin 16 → ZMod 2 := Pi.single i 1

theorem z16_apply (i k : Fin 16) : z16 i k = if k = i then 1 else 0 := by
  simp only [z16, Pi.single_apply]

theorem dotProduct_z16 (c : Fin 16 → ZMod 2) (i : Fin 16) : c ⬝ᵥ z16 i = c i := by
  rw [z16, dotProduct_single, mul_one]

/-- The root `fᵢ − fⱼ = b₂₊ᵢ − b₂₊ⱼ` of `D16⁺`, in the frame basis. -/
def rt (x y : Fin 14) : Fin 16 → ℤ := e16 (Fin.natAdd 2 x) - e16 (Fin.natAdd 2 y)

theorem rt_norm : ∀ x y : Fin 14, x ≠ y → rt x y ⬝ᵥ (GD *ᵥ rt x y) = 2 := by decide +kernel

theorem rt_polar : ∀ x y : Fin 14, x ≠ y →
    GD.map (Int.cast : ℤ → ZMod 2) *ᵥ (fun i => (rt x y i : ZMod 2)) = fun i => (rt x y i : ZMod 2) := by
  decide +kernel

theorem rt_bar (x y : Fin 14) :
    (fun i => (rt x y i : ZMod 2)) = z16 (Fin.natAdd 2 x) + z16 (Fin.natAdd 2 y) := by
  funext i
  simp only [rt, e16, Pi.sub_apply, Pi.add_apply, z16_apply, Pi.single_apply]
  split_ifs <;> decide

/-- **The transvection of the root `fᵢ − fⱼ` swaps the tail coordinates `i` and `j`.** -/
theorem Tr_swap {x y : Fin 14} (hxy : x ≠ y) (c : Fin 16 → ZMod 2) :
    Tr certD (rt x y) c = permC (Equiv.swap x y) c := by
  have hp := rt_polar x y hxy
  unfold Tr
  rw [show certD.G = GD from rfl, hp, rt_bar, dotProduct_add, dotProduct_z16, dotProduct_z16]
  refine ext16 (fun i => ?_) (fun j => ?_)
  · rw [permC_castAdd]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z16_apply, if_neg (castAdd_ne_natAdd' i x),
      if_neg (castAdd_ne_natAdd' i y), add_zero, mul_zero]
  · rw [permC_natAdd]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z16_apply, natAdd2_eq]
    by_cases hx : j = x
    · rw [hx, if_pos rfl, if_neg hxy, Equiv.swap_apply_left]
      generalize c (Fin.natAdd 2 x) = a
      generalize c (Fin.natAdd 2 y) = b
      revert a b
      decide
    · by_cases hy : j = y
      · rw [hy, if_pos rfl, if_neg (Ne.symm hxy), Equiv.swap_apply_right]
        generalize c (Fin.natAdd 2 x) = a
        generalize c (Fin.natAdd 2 y) = b
        revert a b
        decide
      · rw [if_neg hx, if_neg hy, Equiv.swap_apply_of_ne_of_ne hx hy, add_zero, mul_zero, add_zero]

/-- **The class of a line is constant under permutations of its tail.** -/
theorem class2_permC (σ : Equiv.Perm (Fin 14)) : ∀ c, Class2 certD (permC σ c) ↔ Class2 certD c := by
  refine Equiv.Perm.swap_induction_on σ (fun c => by rw [permC_one]) (fun f x y hxy ih c => ?_)
  rw [permC_mul, ih, ← Tr_swap hxy]
  exact class2_Tr certD (rt_norm x y hxy) c

/-- So is its form. -/
theorem qbar_permC (σ : Equiv.Perm (Fin 14)) : ∀ c, qbar GD (permC σ c) = qbar GD c := by
  refine Equiv.Perm.swap_induction_on σ (fun c => by rw [permC_one]) (fun f x y hxy ih c => ?_)
  rw [permC_mul, ih, ← Tr_swap hxy]
  exact qbar_Tr certD (rt_norm x y hxy) c

open scoped Pointwise in
/-- **Two lines of the same type differ by a permutation of the tail** (`Set.powersetCard.isPretransitive`). -/
theorem exists_permC {c c' : Fin 16 → ZMod 2} (h0 : c 0 = c' 0) (h1 : c 1 = c' 1) (hw : wt c = wt c') :
    ∃ σ : Equiv.Perm (Fin 14), c' = permC σ c := by
  classical
  set s := univ.filter fun j : Fin 14 => tl c j = 1 with hs
  set t := univ.filter fun j : Fin 14 => tl c' j = 1 with ht
  have hst : t.card = s.card := hw.symm
  have := Set.powersetCard.isPretransitive (α := Fin 14) (n := s.card)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin 14))
    (⟨s, rfl⟩ : Set.powersetCard (Fin 14) s.card) ⟨t, hst⟩
  have hg' : g • s = t := by
    have := congrArg Subtype.val hg
    rwa [Set.powersetCard.coe_smul] at this
  refine ⟨g⁻¹, ext16 (fun i => ?_) (fun j => ?_)⟩
  · rw [permC_castAdd]
    fin_cases i
    · exact h0.symm
    · exact h1.symm
  · rw [permC_natAdd]
    have key : tl c' j = 1 ↔ tl c (g⁻¹ j) = 1 := by
      have h := Finset.inv_smul_mem_iff (a := g) (b := j) (s := s)
      rw [hg'] at h
      simpa only [hs, ht, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.smul_def] using h.symm
    have hz : ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b := by decide
    exact hz _ _ key

theorem class2_congr {c c' : Fin 16 → ZMod 2} (h0 : c 0 = c' 0) (h1 : c 1 = c' 1) (hw : wt c = wt c') :
    Class2 certD c ↔ Class2 certD c' := by
  obtain ⟨σ, rfl⟩ := exists_permC h0 h1 hw
  exact (class2_permC σ c).symm

theorem lines2_congr {c c' : Fin 16 → ZMod 2} (h0 : c 0 = c' 0) (h1 : c 1 = c' 1) (hw : wt c = wt c')
    (hc : c ∈ lines2 GD) : c' ∈ lines2 GD := by
  obtain ⟨σ, hσ⟩ := exists_permC h0 h1 hw
  obtain ⟨τ, hτ⟩ := exists_permC h0.symm h1.symm hw.symm
  have hz : permC τ (0 : Fin 16 → ZMod 2) = 0 := funext fun _ => rfl
  simp only [lines2, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  refine ⟨fun h => hc.1 ?_, ?_⟩
  · rw [hτ, h, hz]
  · rw [hσ, qbar_permC σ]
    exact hc.2

/-- The canonical line of type `(a, b, k)`: `c₀ = a`, `c₁ = b`, tail `1ᵏ 0¹⁴⁻ᵏ`. -/
def canon (a b : ZMod 2) (k : ℕ) : Fin 16 → ZMod 2 := fun i =>
  if i = 0 then a else if i = 1 then b else if (i : ℕ) < k + 2 then 1 else 0

theorem canon_wt : ∀ a b : ZMod 2, ∀ k : Fin 15, wt (canon a b k) = k := by decide +kernel

theorem sameType_canon (c : Fin 16 → ZMod 2) :
    c 0 = canon (c 0) (c 1) (wt c) 0 ∧ c 1 = canon (c 0) (c 1) (wt c) 1 ∧
      wt c = wt (canon (c 0) (c 1) (wt c)) :=
  ⟨by simp [canon], by simp [canon], (canon_wt (c 0) (c 1) ⟨wt c, by have := wt_le c; omega⟩).symm⟩

/-! ## 3. The 24 types with a vector of half-norm 4: `D16⁺` again -/

/-- A vector `α` with `½ αᵀ G α = 2` (`½ a · a = 4`) in the canonical class `(a, b, k)`, at index `a + 2b + 4k`; zero
where the class has none. -/
def rep4Table : List (List ℤ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-2, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-1, 0, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-2, -1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 1, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-3, -1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-4, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [5, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0], [6, 2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 0, -2], [5, 2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-5, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0], [6, 2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 0], [7, 2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, -2], [6, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-6, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [7, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]]

def rep4 (a b : ZMod 2) (k : ℕ) : Fin 16 → ℤ := fun i => (rep4Table.getD (a.val + 2 * b.val + 4 * k) []).getD i 0

set_option maxHeartbeats 4000000 in
/-- **Every singular canonical line outside the four types `(a, 0, 7)`, `(a, 0, 8)` holds a vector of half-norm 4.** -/
theorem rep4_ok : ∀ a b : ZMod 2, ∀ k : Fin 15, canon a b k ≠ 0 → qbar GD (canon a b k) = 0 →
    ¬ (b = 0 ∧ ((k : ℕ) = 7 ∨ (k : ℕ) = 8)) →
    rep4 a b k ⬝ᵥ (GD *ᵥ rep4 a b k) = 4 ∧ (fun i => (rep4 a b k i : ZMod 2)) = canon a b k := by
  decide +kernel

/-- A vector reducing to `c` mod 2 is `liftZ c` plus twice a lattice vector, in any certified basis. -/
theorem Cert.lift_of_mod {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (C : Cert gen) {α : Fin 16 → ℤ}
    {c : Fin 16 → ZMod 2} (hmod : (fun i => (α i : ZMod 2)) = c) :
    ∃ za ∈ constrA gen, α ᵥ* C.B = liftZ c ᵥ* C.B + (2 : ℤ) • za := by
  have hd : ∀ i, (2 : ℤ) ∣ α i - liftZ c i := fun i => by
    have h2 : ((α i - liftZ c i : ℤ) : ZMod 2) = 0 := by
      have := congrFun hmod i
      push_cast
      rw [this]
      simp [liftZ]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h2
  choose δ hδ using hd
  refine ⟨δ ᵥ* C.B, C.mem δ, ?_⟩
  have : α = liftZ c + (2 : ℤ) • δ := funext fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hδ i]
  rw [this, add_vecMul, smul_vecMul]

/-- **A line of `D16⁺/2` holding a vector of half-norm 4 has the 2-neighbour `s_a(D16⁺)`, not `E8 ⊕ E8`.** -/
theorem not_class2_of_norm4 {c : Fin 16 → ZMod 2} (α : Fin 16 → ℤ) (hα : α ⬝ᵥ (GD *ᵥ α) = 4)
    (hmod : (fun i => (α i : ZMod 2)) = c) : ¬ Class2 certD c := by
  rintro ⟨v, hv, hiso⟩
  have haa : (α ᵥ* certD.B) ⬝ᵥ (α ᵥ* certD.B) = 8 := by
    rw [certD.dot, show certD.G = GD from rfl, hα]; norm_num
  rw [nbr2_eq_refl4 certD (certD.lift_of_mod hmod) haa hv] at hiso
  have h4 : (4 : ℚ) ≠ 0 := by norm_num
  have hcq : toQ 16 (α ᵥ* certD.B) ⬝ᵥ toQ 16 (α ᵥ* certD.B) = 2 * (4 : ℚ) := by rw [toQ_dot, haa]; norm_num
  exact d16_not_e8e8 (IsIsom.trans ⟨refl (toQ 16 (α ᵥ* certD.B)) 4, refl_dot h4 hcq, rfl⟩ hiso)

/-! ## 4. The four types `(a, 0, 7)`, `(a, 0, 8)`: `E8 ⊕ E8` -/

/-- `gH = (0,1,0,1,0,1,0,1,0,…,0)`, the `0/1` lift of the Hamming ⊕ Hamming word `KH 7`, which is not a `d₁₆⁺` word. -/
def gH : Fin 16 → ℤ := ![0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The lift `v = 2gH`. -/
def vH : Fin 16 → ℤ := (2 : ℤ) • gH

/-- Its line in `L/2L`, in the frame basis: type `(0, 0, 8)`. -/
def cw : Fin 16 → ZMod 2 := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]

def dw : Fin 16 → ℤ := ![-3, -1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem vH_eq : vH = liftZ cw ᵥ* BD + (2 : ℤ) • (dw ᵥ* BD) := by decide +kernel

theorem lift_cw : IsLift2 certD cw vH := ⟨⟨dw ᵥ* BD, certD.mem dw, vH_eq⟩, ⟨1, by decide +kernel⟩⟩

theorem redN_gH : redN 16 gH = KH 7 := by decide +kernel
theorem KG_h : KG *ᵥ KH 7 = Pi.single 7 1 := by decide +kernel
theorem KH_h : KH *ᵥ KH 7 = 0 := by decide +kernel
theorem KH_eq : KH = KG + vecMulVec (Pi.single 7 1) (KH 7 - KG 7) := by decide +kernel
theorem single7_KH : (Pi.single 7 1 : Fin 8 → ZMod 2) ᵥ* KH = KH 7 := by decide +kernel

theorem gH_code : (Pi.single 7 1 ᵥ* A5) ᵥ* H2 = KH 7 := by
  rw [vecMul_vecMul, ← hKH', single7_KH]

theorem vecMul_KG_KH (b : Fin 8 → ZMod 2) (hb : b 7 = 0) : b ᵥ* KG = b ᵥ* KH := by
  rw [KH_eq, vecMul_add, vecMul_vecMulVec, dotProduct_single, hb, zero_mul, zero_smul, add_zero]

theorem dot_vH (y : Fin 16 → ℤ) : y ⬝ᵥ vH = 2 * (y ⬝ᵥ gH) := by
  rw [vH, dotProduct_smul, smul_eq_mul]

theorem two_dvd_gH_iff (y : Fin 16 → ℤ) : (2 : ℤ) ∣ y ⬝ᵥ gH ↔ redN 16 y ⬝ᵥ KH 7 = 0 := by
  rw [← redN_gH, ← redN_dot]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).symm

theorem half_vH : (2 : ℚ)⁻¹ • toQ 16 vH = toQ 16 gH := by
  rw [vH, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
  norm_num

theorem mem_Lv2_vH {y : Fin 16 → ℤ} (h : ∃ b : Fin 8 → ZMod 2, b 7 = 0 ∧ redN 16 y = b ᵥ* KH) :
    y ∈ Lv2 d16Gen vH := by
  obtain ⟨b, hb7, hb⟩ := h
  refine ⟨redN_toQ_mem.2 ?_, ?_⟩
  · rw [hb, ← vecMul_KG_KH b hb7, hKG', ← vecMul_vecMul]
    exact mem_rowCode.2 ⟨_, rfl⟩
  · rw [dot_vH]
    obtain ⟨t, ht⟩ := (two_dvd_gH_iff y).2 (by rw [hb, ← Matrix.dotProduct_mulVec, KH_h, dotProduct_zero])
    exact ⟨t, by rw [ht]; ring⟩

/-- **The 2-neighbour of `D16⁺` along `v = 2gH` is `E8 ⊕ E8` itself**, Construction A of Hamming ⊕ Hamming. -/
theorem nbr2_vH : nbr2 d16Gen vH = latA H2 := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rintro _ ⟨y, ⟨hy, hyv⟩, rfl⟩
      refine AddSubgroup.mem_map_of_mem _ (redN_toQ_mem.2 ?_)
      obtain ⟨a, ha⟩ := mem_rowCode.1 (redN_toQ_mem.1 hy)
      have hb : redN 16 y = (a ᵥ* A6) ᵥ* KG := by rw [← ha, hKG, ← vecMul_vecMul]
      have h2 : (2 : ℤ) ∣ y ⬝ᵥ gH := by
        obtain ⟨t, ht⟩ := hyv
        rw [dot_vH] at ht
        exact ⟨t, by linarith⟩
      have hb7 : (a ᵥ* A6) 7 = 0 := by
        have := (two_dvd_gH_iff y).1 h2
        rw [hb, ← Matrix.dotProduct_mulVec, KG_h, dotProduct_single, mul_one] at this
        exact this
      rw [hb, vecMul_KG_KH _ hb7, hKH', ← vecMul_vecMul]
      exact mem_rowCode.2 ⟨_, rfl⟩
    · rw [AddSubgroup.zmultiples_le, half_vH]
      refine AddSubgroup.mem_map_of_mem _ (redN_toQ_mem.2 ?_)
      rw [redN_gH]
      exact mem_rowCode.2 ⟨_, gH_code⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha⟩ := mem_rowCode.1 (redN_toQ_mem.1 hy)
    have hb : redN 16 y = (a ᵥ* A4) ᵥ* KH := by rw [← ha, hKH, ← vecMul_vecMul]
    rcases zmod2_cases ((a ᵥ* A4) 7) with h7 | h7
    · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_map_of_mem _ (mem_Lv2_vH ⟨_, h7, hb⟩))
    · have hy' : y - gH ∈ Lv2 d16Gen vH := by
        refine mem_Lv2_vH ⟨a ᵥ* A4 - Pi.single 7 1, by simp [h7], ?_⟩
        rw [map_sub, hb, redN_gH, sub_vecMul, single7_KH]
      have hsplit : toQ 16 y = toQ 16 (y - gH) + (2 : ℚ)⁻¹ • toQ 16 vH := by
        rw [half_vH, ← map_add, sub_add_cancel]
      rw [hsplit]
      exact add_mem (AddSubgroup.mem_sup_left (AddSubgroup.mem_map_of_mem _ hy'))
        (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _))

theorem isIsom_refl (A : AddSubgroup (Fin 16 → ℚ)) : IsIsom A A :=
  ⟨LinearMap.id, fun _ _ => rfl, by ext x; simp⟩

/-- **The line `cw` of `D16⁺/2` has a 2-neighbour isometric to `E8 ⊕ E8`.** -/
theorem class2_cw : Class2 certD cw := ⟨vH, lift_cw, by rw [nbr2_vH]; exact isIsom_refl _⟩

/-- The roots `b₈ = f₀ + f₈` and `b₀ − b₈ = f₀ − f₈`. -/
def rootA : Fin 16 → ℤ := e16 8
def rootB : Fin 16 → ℤ := e16 0 - e16 8

theorem rootA_norm : rootA ⬝ᵥ (GD *ᵥ rootA) = 2 := by decide +kernel
theorem rootB_norm : rootB ⬝ᵥ (GD *ᵥ rootB) = 2 := by decide +kernel

theorem type_cw : cw 0 = canon 0 0 8 0 ∧ cw 1 = canon 0 0 8 1 ∧ wt cw = wt (canon 0 0 8) := by decide +kernel
theorem type_w1 : Tr certD rootA cw 0 = canon 0 0 7 0 ∧ Tr certD rootA cw 1 = canon 0 0 7 1 ∧
    wt (Tr certD rootA cw) = wt (canon 0 0 7) := by decide +kernel
theorem type_w2 : Tr certD rootB cw 0 = canon 1 0 7 0 ∧ Tr certD rootB cw 1 = canon 1 0 7 1 ∧
    wt (Tr certD rootB cw) = wt (canon 1 0 7) := by decide +kernel
theorem type_w3 : Tr certD rootA (Tr certD rootB cw) 0 = canon 1 0 8 0 ∧
    Tr certD rootA (Tr certD rootB cw) 1 = canon 1 0 8 1 ∧
    wt (Tr certD rootA (Tr certD rootB cw)) = wt (canon 1 0 8) := by decide +kernel

/-- **The four types `(a, 0, 7)`, `(a, 0, 8)` are one orbit of reflections with `cw`: `E8 ⊕ E8`.** -/
theorem class2_canon0 (a : ZMod 2) (k : ℕ) (hk : k = 7 ∨ k = 8) : Class2 certD (canon a 0 k) := by
  have h1 : Class2 certD (Tr certD rootA cw) := (class2_Tr certD rootA_norm cw).2 class2_cw
  have h2 : Class2 certD (Tr certD rootB cw) := (class2_Tr certD rootB_norm cw).2 class2_cw
  have h3 : Class2 certD (Tr certD rootA (Tr certD rootB cw)) := (class2_Tr certD rootA_norm _).2 h2
  rcases zmod2_cases a with rfl | rfl <;> rcases hk with rfl | rfl
  · exact (class2_congr type_w1.1 type_w1.2.1 type_w1.2.2).1 h1
  · exact (class2_congr type_cw.1 type_cw.2.1 type_cw.2.2).1 class2_cw
  · exact (class2_congr type_w2.1 type_w2.2.1 type_w2.2.2).1 h2
  · exact (class2_congr type_w3.1 type_w3.2.1 type_w3.2.2).1 h3

theorem canon0_mem : ∀ a : ZMod 2, ∀ k : Fin 15, ((k : ℕ) = 7 ∨ (k : ℕ) = 8) →
    canon a 0 k ≠ 0 ∧ qbar GD (canon a 0 k) = 0 := by decide +kernel

theorem lines2_of_class0 {c : Fin 16 → ZMod 2} (h : c 1 = 0 ∧ (wt c = 7 ∨ wt c = 8)) : c ∈ lines2 GD := by
  have hst := sameType_canon c
  have hk : wt c < 15 := by have := wt_le c; omega
  have hm : canon (c 0) (c 1) (wt c) ∈ lines2 GD := by
    rw [h.1]
    simp only [lines2, Finset.mem_filter, Finset.mem_univ, true_and]
    exact canon0_mem (c 0) ⟨wt c, hk⟩ h.2
  exact lines2_congr hst.1.symm hst.2.1.symm hst.2.2.symm hm

/-! ## 5. The classes of the lines of `D16⁺/2`, and the row -/

/-- **The classes of the singular lines of `D16⁺/2`**: the 2-neighbour is isometric to `E8 ⊕ E8` exactly when `c₁ = 0`
and the tail has weight 7 or 8, and otherwise it is `D16⁺`. -/
theorem class2_certD_iff {c : Fin 16 → ZMod 2} (hc : c ∈ lines2 GD) :
    Class2 certD c ↔ (c 1 = 0 ∧ (wt c = 7 ∨ wt c = 8)) := by
  have hk : wt c < 15 := by have := wt_le c; omega
  have hst := sameType_canon c
  rw [class2_congr hst.1 hst.2.1 hst.2.2]
  have ht := lines2_congr hst.1 hst.2.1 hst.2.2 hc
  by_cases h : c 1 = 0 ∧ (wt c = 7 ∨ wt c = 8)
  · refine iff_of_true ?_ h
    rw [h.1]
    exact class2_canon0 (c 0) (wt c) h.2
  · refine iff_of_false ?_ h
    simp only [lines2, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨hα, hmod⟩ := rep4_ok (c 0) (c 1) ⟨wt c, hk⟩ ht.1 ht.2 h
    exact not_class2_of_norm4 _ hα hmod

/-- The tail support of a line. -/
def supp (c : Fin 16 → ZMod 2) : Finset (Fin 14) := univ.filter fun j => tl c j = 1

theorem mem_supp (c : Fin 16 → ZMod 2) (j : Fin 14) : j ∈ supp c ↔ c (Fin.natAdd 2 j) = 1 := by
  rw [supp, Finset.mem_filter]
  simp [tl]

/-- The line with `c₀ = a`, `c₁ = 0` and tail support `s`. -/
def mk0 (a : ZMod 2) (s : Finset (Fin 14)) : Fin 16 → ZMod 2 := fun i =>
  Fin.addCases (m := 2) (n := 14) (motive := fun _ => ZMod 2) ![a, 0] (fun j => if j ∈ s then 1 else 0) i

theorem mk0_castAdd (a : ZMod 2) (s : Finset (Fin 14)) (i : Fin 2) : mk0 a s (Fin.castAdd 14 i) = ![a, 0] i := by
  simp only [mk0, Fin.addCases_left]

theorem mk0_natAdd (a : ZMod 2) (s : Finset (Fin 14)) (j : Fin 14) :
    mk0 a s (Fin.natAdd 2 j) = if j ∈ s then 1 else 0 := by
  simp only [mk0, Fin.addCases_right]

theorem mk0_zero (a : ZMod 2) (s : Finset (Fin 14)) : mk0 a s 0 = a := by
  show mk0 a s (Fin.castAdd 14 0) = a
  rw [mk0_castAdd]
  rfl

theorem mk0_one (a : ZMod 2) (s : Finset (Fin 14)) : mk0 a s 1 = 0 := by
  show mk0 a s (Fin.castAdd 14 1) = 0
  rw [mk0_castAdd]
  rfl

theorem supp_mk0 (a : ZMod 2) (s : Finset (Fin 14)) : supp (mk0 a s) = s := by
  ext j
  simp only [supp, tl, Finset.mem_filter, Finset.mem_univ, true_and, mk0_natAdd]
  by_cases h : j ∈ s
  · simp only [h, if_true]
  · simp only [h, if_false, iff_false]
    decide

theorem card_target :
    ((univ : Finset (ZMod 2)) ×ˢ (powersetCard 7 (univ : Finset (Fin 14)) ∪ powersetCard 8 univ)).card = 12870 := by
  rw [card_product, card_union_of_disjoint, card_powersetCard, card_powersetCard, card_univ, card_univ, ZMod.card,
    Fintype.card_fin]
  · rfl
  · exact Finset.disjoint_left.2 fun s h1 h2 => by rw [mem_powersetCard] at h1 h2; omega

/-- **The second row, `E8 ⊕ E8` column**: `12870` singular lines of `D16⁺/2` have a 2-neighbour isometric to `E8 ⊕ E8`. -/
theorem count2_certD_zero : count2 certD 0 = 12870 := by
  classical
  have key : ∀ c ∈ lines2 certD.G, InClass2 certD c 0 ↔ (c 1 = 0 ∧ (wt c = 7 ∨ wt c = 8)) := by
    intro c hc
    rw [InClass2, if_pos rfl]
    exact class2_certD_iff hc
  unfold count2
  rw [Finset.filter_congr key, ← card_target]
  refine Finset.card_bij' (fun c _ => (c 0, supp c)) (fun p _ => mk0 p.1 p.2) ?_ ?_ ?_ ?_
  · intro c hc
    have hP := (Finset.mem_filter.1 hc).2
    refine Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard]
    rcases hP.2 with h | h
    · exact Or.inl ⟨Finset.subset_univ _, h⟩
    · exact Or.inr ⟨Finset.subset_univ _, h⟩
  · intro p hp
    have hs : p.2.card = 7 ∨ p.2.card = 8 := by
      have := (Finset.mem_product.1 hp).2
      rw [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard] at this
      exact this.imp And.right And.right
    have hw : wt (mk0 p.1 p.2) = p.2.card := by
      rw [show wt (mk0 p.1 p.2) = (supp (mk0 p.1 p.2)).card from rfl, supp_mk0]
    have hP : mk0 p.1 p.2 1 = 0 ∧ (wt (mk0 p.1 p.2) = 7 ∨ wt (mk0 p.1 p.2) = 8) := by
      rw [hw]
      exact ⟨mk0_one _ _, hs⟩
    exact Finset.mem_filter.2 ⟨lines2_of_class0 hP, hP⟩
  · intro c hc
    have h1 := (Finset.mem_filter.1 hc).2.1
    refine ext16 (fun i => ?_) (fun j => ?_)
    · rw [mk0_castAdd]
      fin_cases i
      · rfl
      · exact h1.symm
    · rw [mk0_natAdd]
      have hmem := mem_supp c j
      rcases zmod2_cases (c (Fin.natAdd 2 j)) with h | h
      · rw [if_neg (by rw [hmem, h]; decide), h]
      · rw [if_pos (hmem.2 h), h]
  · intro p _
    exact Prod.ext (mk0_zero p.1 p.2) (supp_mk0 p.1 p.2)

/-- **The second row of the 2-neighbour table, from the lattice**: `12870` lines of `D16⁺/2` have a 2-neighbour
isometric to `E8 ⊕ E8` and `20025` have `D16⁺`. -/
theorem count2_certD : count2 certD 0 = 12870 ∧ count2 certD 1 = 20025 := by
  have h := count2_row certD
  rw [count2_certD_zero, d16Neighbours_two] at h
  exact ⟨count2_certD_zero, by omega⟩

/-- The lattice's own second row is the measured one, `RH.GluedGenus.nbr16Two 1`. -/
theorem count2_certD_eq_measured : count2 certD 0 = nbr16Two 1 0 ∧ count2 certD 1 = nbr16Two 1 1 := by
  rw [count2_certD.1, count2_certD.2]
  exact ⟨rfl, rfl⟩

/-- **The whole 2-neighbour table of the genus of rank 16, from the lattices**: `latNbr 2 = nbr16Two`. -/
theorem latNbr_two : latNbr 2 = nbr16Two := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [latNbr, count2_certH, count2_certD, nbr16Two]

/-- **The glued genus of rank 16 carries the lattices' own neighbour counts at every prime**: at `2` the counts of
`(E8 ⊕ E8)/2` and `D16⁺/2` (`count2_certH`, `count2_certD`), at odd `p` the counts `genusNbr` of the `p`-neighbours. -/
theorem rank16_nbr_eq_latNbr (p : ℕ) : (rank16 genusNbr).nbr p = latNbr p := by
  by_cases hp : p = 2
  · subst hp
    show (if (2 : ℕ) = 2 then nbr16Two else genusNbr 2) = latNbr 2
    rw [if_pos rfl, latNbr_two]
  · show (if p = 2 then nbr16Two else genusNbr p) = latNbr p
    rw [if_neg hp, latNbr, if_neg hp]

/-- So reciprocity at 2 holds for the lattices' own table (`RH.GluedGenus.balancedAt_rank16_two`). -/
theorem balancedAt_lattices_two : BalancedAt (rank16 genusNbr) 2 := balancedAt_rank16_two genusNbr

end RH.D16Rung

#print axioms RH.D16Rung.qbar_add
#print axioms RH.D16Rung.qbar_smul
#print axioms RH.D16Rung.Cert.Gm_eq
#print axioms RH.D16Rung.qbar_Tr
#print axioms RH.D16Rung.wt_le
#print axioms RH.D16Rung.permC_castAdd
#print axioms RH.D16Rung.permC_natAdd
#print axioms RH.D16Rung.ext16
#print axioms RH.D16Rung.permC_one
#print axioms RH.D16Rung.permC_mul
#print axioms RH.D16Rung.castAdd_ne_natAdd'
#print axioms RH.D16Rung.natAdd2_eq
#print axioms RH.D16Rung.z16_apply
#print axioms RH.D16Rung.dotProduct_z16
#print axioms RH.D16Rung.rt_norm
#print axioms RH.D16Rung.rt_polar
#print axioms RH.D16Rung.rt_bar
#print axioms RH.D16Rung.Tr_swap
#print axioms RH.D16Rung.class2_permC
#print axioms RH.D16Rung.qbar_permC
#print axioms RH.D16Rung.exists_permC
#print axioms RH.D16Rung.class2_congr
#print axioms RH.D16Rung.lines2_congr
#print axioms RH.D16Rung.canon_wt
#print axioms RH.D16Rung.sameType_canon
#print axioms RH.D16Rung.rep4_ok
#print axioms RH.D16Rung.Cert.lift_of_mod
#print axioms RH.D16Rung.not_class2_of_norm4
#print axioms RH.D16Rung.vH_eq
#print axioms RH.D16Rung.lift_cw
#print axioms RH.D16Rung.redN_gH
#print axioms RH.D16Rung.KG_h
#print axioms RH.D16Rung.KH_h
#print axioms RH.D16Rung.KH_eq
#print axioms RH.D16Rung.single7_KH
#print axioms RH.D16Rung.gH_code
#print axioms RH.D16Rung.vecMul_KG_KH
#print axioms RH.D16Rung.dot_vH
#print axioms RH.D16Rung.two_dvd_gH_iff
#print axioms RH.D16Rung.half_vH
#print axioms RH.D16Rung.mem_Lv2_vH
#print axioms RH.D16Rung.nbr2_vH
#print axioms RH.D16Rung.isIsom_refl
#print axioms RH.D16Rung.class2_cw
#print axioms RH.D16Rung.rootA_norm
#print axioms RH.D16Rung.rootB_norm
#print axioms RH.D16Rung.type_cw
#print axioms RH.D16Rung.type_w1
#print axioms RH.D16Rung.type_w2
#print axioms RH.D16Rung.type_w3
#print axioms RH.D16Rung.class2_canon0
#print axioms RH.D16Rung.canon0_mem
#print axioms RH.D16Rung.lines2_of_class0
#print axioms RH.D16Rung.class2_certD_iff
#print axioms RH.D16Rung.mem_supp
#print axioms RH.D16Rung.mk0_castAdd
#print axioms RH.D16Rung.mk0_natAdd
#print axioms RH.D16Rung.mk0_zero
#print axioms RH.D16Rung.mk0_one
#print axioms RH.D16Rung.supp_mk0
#print axioms RH.D16Rung.card_target
#print axioms RH.D16Rung.count2_certD_zero
#print axioms RH.D16Rung.count2_certD
#print axioms RH.D16Rung.count2_certD_eq_measured
#print axioms RH.D16Rung.latNbr_two
#print axioms RH.D16Rung.rank16_nbr_eq_latNbr
#print axioms RH.D16Rung.balancedAt_lattices_two
