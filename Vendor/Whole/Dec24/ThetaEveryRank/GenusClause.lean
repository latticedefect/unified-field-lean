import Mathlib
import Vendor.Whole.Dec24.ThetaEveryRank.Rank32
import Vendor.Whole.Dec14.Rank24Ladder.Rank24Ladder
import Vendor.Whole.Dec15.GlobalShtuka.GlobalShtuka

/-!
# The theta clause of a genus of lattices

Tom, 2026-12-25. `RH.GlobalShtuka.IsGenusOfLattices G cls` asks `G.theta (cls L) m = #{x ∈ L : x · x = 4m}`.

* **`clause_iff_theta`**: if a row `t` is the coefficient list of a modular form `f` of weight `n/2`, the clause holds for `L` exactly
  when `Θ_L = f`, and exactly when it holds for `m ≤ n/24` (`clause_iff_first`). `theta_clause_iff`: the same for a whole table.
* **`row_eq_of_first`**: in a genus of lattices of any rank, two rows that agree for `m ≤ n/24` are equal.
* **Rank 32** (`row32`): in every genus of lattices of rank 32, `θ_i(m) = r_BW(m) + θ_i(1) a₁₆(m)`, so `θ_i(2) = 146880 + 216 θ_i(1)`: the
  row is its first entry. `exists_rootless_row`: the classes of `L32rm` and `L32qr` have the row `Θ_BW`.
* **The tree's rank-32 table**: `RH.GlobalShtuka.photonGenus k` has rank `8k`, so rank 32 at `k = 4`; the tree's other `GluedGenus`
  tables have ranks 2, 7, 8, 16, 24. Its theta row is `0`. `photonGenus_not_genus`: at every rank it is not a genus of lattices,
  whatever the class map, because the constant term of `Θ_L` is 1; `photonGenus_clause_false` is the clause at any one lattice.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThetaEveryRank

/- `GlobalShtuka` brings the grh-compact port's global `Classical.decEq`. -/
attribute [-instance] Classical.decEq Classical.propDecidable

open Complex UpperHalfPlane RH.GlobalShtuka
open scoped MatrixGroups ModularForm

/-- `EvenUni` is `RH.GlobalShtuka.IsEvenUnimodular`. -/
theorem evenUni_iff {n : ℕ} (L : AddSubgroup (Fin n → ℝ)) : EvenUni L ↔ IsEvenUnimodular L := Iff.rfl

variable {n : ℕ} {L : AddSubgroup (Fin n → ℝ)}

/-- **The theta clause at one lattice is an identity of modular forms**: for a row `t` that is the coefficient list of a form `f` of
weight `n/2`, `t m = #{x ∈ L : x · x = 4m}` for every `m` exactly when `Θ_L = f`. -/
theorem clause_iff_theta (hL : IsEvenUnimodular L) {w : ℤ} (hw : (n : ℤ) = 2 * w) (f : ModularForm 𝒮ℒ w) (t : ℕ → ℕ)
    (hf : ∀ m, (qExpansion 1 f).coeff m = (t m : ℂ)) :
    (∀ m, t m = Set.ncard {x | x ∈ L ∧ x ⬝ᵥ x = 4 * (m : ℝ)}) ↔ ∀ z : ℍ, Theta L z = f z := by
  have hL : EvenUni L := hL
  constructor
  · intro h z
    have he : latMF hL hw = f := latMF_eq_of_coeff hL hw f fun m _ => by
      rw [hf, h m]
      rfl
    rw [← latMF_apply hL hw, he]
  · intro h m
    have he : latMF hL hw = f := by
      ext z
      rw [latMF_apply, h]
    have := latMF_coeff hL hw m
    rw [he, hf] at this
    have h2 : t m = cnt L m := by exact_mod_cast this
    exact h2

/-- **The clause is finitely many counts**, `m ≤ n/24`. -/
theorem clause_iff_first (hL : IsEvenUnimodular L) {w : ℤ} (hw : (n : ℤ) = 2 * w) (f : ModularForm 𝒮ℒ w) (t : ℕ → ℕ)
    (hf : ∀ m, (qExpansion 1 f).coeff m = (t m : ℂ)) :
    (∀ m, t m = Set.ncard {x | x ∈ L ∧ x ⬝ᵥ x = 4 * (m : ℝ)}) ↔ ∀ m ≤ n / 24, t m = cnt L m := by
  have hL : EvenUni L := hL
  refine ⟨fun h m _ => h m, fun h => (clause_iff_theta hL hw f t hf).2 fun z => ?_⟩
  rw [← latMF_apply hL hw, latMF_eq_of_coeff hL hw f fun m hm => by rw [hf, h m hm]]

/-- **The theta clause of `IsGenusOfLattices` for a table whose rows are modular forms** `f i` of weight `n/2`: it holds exactly when
`Θ_L = f (cls L)` for every even unimodular `L`. -/
theorem theta_clause_iff (G : GluedGenus) (cls : AddSubgroup (Fin n → ℝ) → G.ι) {w : ℤ} (hw : (n : ℤ) = 2 * w)
    (f : G.ι → ModularForm 𝒮ℒ w) (hf : ∀ i m, (qExpansion 1 (f i)).coeff m = (G.theta i m : ℂ)) :
    (∀ L, IsEvenUnimodular L → ∀ m, G.theta (cls L) m = Set.ncard {x | x ∈ L ∧ x ⬝ᵥ x = 4 * (m : ℝ)}) ↔
      ∀ L, IsEvenUnimodular L → ∀ z : ℍ, Theta L z = f (cls L) z :=
  forall_congr' fun _ => forall_congr' fun hL => clause_iff_theta hL hw _ _ (hf _)

/-! ## Genera of lattices -/

/-- Every row of a genus of lattices is the count of a lattice of its class. -/
theorem row_is_count {G : GluedGenus} {cls : AddSubgroup (Fin n → ℝ) → G.ι} (h : IsGenusOfLattices G cls) (i : G.ι) :
    ∃ L : AddSubgroup (Fin n → ℝ), EvenUni L ∧ cls L = i ∧ ∀ m, G.theta i m = cnt L m := by
  obtain ⟨L, hL, hi⟩ := h.2.1 i
  exact ⟨L, hL, hi, fun m => by rw [← hi]; exact h.2.2.2.2.1 L hL m⟩

/-- **In a genus of lattices of any rank, two rows that agree for `m ≤ n/24` are equal.** -/
theorem row_eq_of_first {G : GluedGenus} {cls : AddSubgroup (Fin n → ℝ) → G.ι} (h : IsGenusOfLattices G cls)
    {i j : G.ι} (hij : ∀ m ≤ n / 24, G.theta i m = G.theta j m) : G.theta i = G.theta j := by
  obtain ⟨L, hL, -, h1⟩ := row_is_count h i
  obtain ⟨L', hL', -, h2⟩ := row_is_count h j
  funext m
  rw [h1, h2]
  exact (theta_eq_of_counts hL hL' fun m hm => by rw [← h1, ← h2, hij m hm]).2 m

open RH.LeechLock (ThetaBW f16) in
/-- **Every row of a genus of lattices of rank 32 is its first entry**: `θ_i(m) = r_BW(m) + θ_i(1) a₁₆(m)`, with `a₁₆` the
coefficients of `E₄Δ`; in particular `θ_i(2) = 146880 + 216 θ_i(1)`. -/
theorem row32 {G : GluedGenus} {cls : AddSubgroup (Fin 32 → ℝ) → G.ι} (h : IsGenusOfLattices G cls) (i : G.ι) :
    (∀ m, (G.theta i m : ℂ) = (qExpansion 1 ThetaBW).coeff m + (G.theta i 1 : ℂ) * (qExpansion 1 f16).coeff m) ∧
      G.theta i 2 = 146880 + 216 * G.theta i 1 := by
  obtain ⟨L, hL, -, h1⟩ := row_is_count h i
  refine ⟨fun m => ?_, by rw [h1, h1, second_shell32 hL]⟩
  have hw : ((32 : ℕ) : ℤ) = 2 * 16 := by norm_num
  have he : (⇑(latMF hL hw) : ℍ → ℂ) = ⇑ThetaBW + (cnt L 1 : ℂ) • ⇑f16 := by
    funext z
    rw [latMF_apply, theta32 hL]
    show _ = ThetaBW z + (cnt L 1 : ℂ) * (ModularForm.discriminant z * ModularForm.E₄ z)
    ring
  rw [h1, h1, ← latMF_coeff hL hw m, he,
    show ((cnt L 1 : ℂ) • ⇑f16 : ℍ → ℂ) = ⇑((cnt L 1 : ℂ) • f16) from rfl,
    ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL, map_add,
    show (⇑((cnt L 1 : ℂ) • f16) : ℍ → ℂ) = (cnt L 1 : ℂ) • ⇑f16 from rfl,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, map_smul, smul_eq_mul]

open RH.LeechLock (ThetaBW) in
open RH.RootlessRungs in
/-- **The classes of `L32rm` and `L32qr` have the row `Θ_BW`** in every genus of lattices of rank 32. -/
theorem exists_rootless_row {G : GluedGenus} {cls : AddSubgroup (Fin 32 → ℝ) → G.ι} (h : IsGenusOfLattices G cls)
    (m : ℕ) : (G.theta (cls (realOf (halfQ L32rm))) m : ℂ) = (qExpansion 1 ThetaBW).coeff m ∧
      (G.theta (cls (realOf (halfQ L32qr))) m : ℂ) = (qExpansion 1 ThetaBW).coeff m := by
  have key : ∀ L : AddSubgroup (Fin 32 → ℤ), EvenUnimodularRootless L →
      (G.theta (cls (realOf (halfQ L))) m : ℂ) = (qExpansion 1 ThetaBW).coeff m := by
    intro L hL
    have hE := evenUni_realOf (ratEvenUni_halfQ hL)
    rw [h.2.2.2.2.1 _ hE m]
    exact (rootless32 hE (cnt_one_halfQ hL)).2.1 m
  exact ⟨key _ rootless32_rm.1, key _ rootless32_qr.1⟩

/-! ## The photon table -/

/-- **The theta clause of the photon genus is false at every lattice**, every rank: its row is `0` and the constant term of `Θ_L` is `1`. -/
theorem photonGenus_clause_false (k a : ℕ) (ha : 0 < a) (hL : IsEvenUnimodular L) (i : (photonGenus k a ha).G.ι) :
    ¬ ∀ m, (photonGenus k a ha).G.theta i m = Set.ncard {x | x ∈ L ∧ x ⬝ᵥ x = 4 * (m : ℝ)} := by
  intro h
  have h0 : 0 = cnt L 0 := h 0
  rw [cnt_zero hL] at h0
  exact absurd h0 (by norm_num)

/-- **The photon genus is not a genus of lattices at any rank**, rank 32 (`k = 4`) included, whatever the class map. -/
theorem photonGenus_not_genus (k a : ℕ) (ha : 0 < a) (cls : AddSubgroup (Fin n → ℝ) → (photonGenus k a ha).G.ι) :
    ¬ IsGenusOfLattices (photonGenus k a ha).G cls := by
  intro h
  obtain ⟨L, hL, -, h1⟩ := row_is_count h (0 : Fin 1)
  exact photonGenus_clause_false k a ha hL (0 : Fin 1) h1

end RH.ThetaEveryRank

#print axioms RH.ThetaEveryRank.evenUni_iff
#print axioms RH.ThetaEveryRank.clause_iff_theta
#print axioms RH.ThetaEveryRank.clause_iff_first
#print axioms RH.ThetaEveryRank.theta_clause_iff
#print axioms RH.ThetaEveryRank.row_is_count
#print axioms RH.ThetaEveryRank.row_eq_of_first
#print axioms RH.ThetaEveryRank.row32
#print axioms RH.ThetaEveryRank.exists_rootless_row
#print axioms RH.ThetaEveryRank.photonGenus_clause_false
#print axioms RH.ThetaEveryRank.photonGenus_not_genus
