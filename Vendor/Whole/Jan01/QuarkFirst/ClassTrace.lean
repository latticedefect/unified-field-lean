import Vendor.Whole.Jan01.QuarkFirst.Steps
import Mathlib.Analysis.Matrix.Spectrum
import YmGapWick.SpecialUnitary

/-!
# Two elements of `SU(3)` with the same trace are conjugate

* `exists_diag`: every element of `SU(3)` is diagonal in some unitary frame. With `w` on the circle and no eigenvalue of `g`, `H = i (w + g)(w - g)⁻¹` is Hermitian, and
  where `H` is diagonal so is `g`, since `g (H + i) = w (H - i)` (Cayley).
* **`conj_of_trace`**: the trace fixes the three eigenvalues, because their product is `1` and they lie on the circle; so it fixes the class.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

noncomputable section

namespace RH.QuarkFirst

open StatementsV3
open scoped ComplexConjugate Matrix

/-- The tables as matrices. -/
abbrev M3 : Type := Matrix (Fin 3) (Fin 3) ℂ

/-- Some fourth root of one is no eigenvalue. -/
theorem exists_off (g : M3) : ∃ w : ℂ, w * conj w = 1 ∧ IsUnit (w • (1 : M3) - g).det := by
  by_contra hcon
  push Not at hcon
  have key : ∀ w : ℂ, w * conj w = 1 → g.charpoly.IsRoot w := fun w hw => by
    have h := hcon w hw
    rw [isUnit_iff_ne_zero, not_not] at h
    rw [Polynomial.IsRoot, Matrix.eval_charpoly, ← h]
    congr 2
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  have h0 : g.charpoly ≠ 0 := (Matrix.charpoly_monic g).ne_zero
  have hsub : ({1, -1, Complex.I, -Complex.I} : Finset ℂ) ⊆ g.charpoly.roots.toFinset := by
    intro w hw
    rw [Multiset.mem_toFinset, Polynomial.mem_roots h0]
    apply key
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> simp
  have h4 : ({1, -1, Complex.I, -Complex.I} : Finset ℂ).card = 4 := by
    have a1 : (1 : ℂ) ≠ -1 := by norm_num
    have a2 : (1 : ℂ) ≠ Complex.I := fun h => by have := congrArg Complex.re h; simp at this
    have a3 : (1 : ℂ) ≠ -Complex.I := fun h => by have := congrArg Complex.re h; simp at this
    have a4 : (-1 : ℂ) ≠ Complex.I := fun h => by have := congrArg Complex.re h; simp at this
    have a5 : (-1 : ℂ) ≠ -Complex.I := fun h => by have := congrArg Complex.re h; simp at this
    have a6 : Complex.I ≠ -Complex.I := fun h => by have := congrArg Complex.im h; norm_num at this
    rw [Finset.card_insert_of_notMem (by simp [a1, a2, a3]), Finset.card_insert_of_notMem (by simp [a4, a5]), Finset.card_insert_of_notMem (by simp [a6]),
      Finset.card_singleton]
  have h5 := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  rw [h4, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h5
  omega

/-- **Every element of `SU(3)` is diagonal in some unitary frame.** -/
theorem exists_diag (g : Su) : ∃ (V : M3) (d : Fin 3 → ℂ), V ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧ (g : M3) = V * Matrix.diagonal d * star V := by
  obtain ⟨w, hw, hu⟩ := exists_off (g : M3)
  set G : M3 := (g : M3) with hG
  have g1 : G * star G = 1 := mul_star_self' g
  have g2 : star G * G = 1 := star_mul_self' g
  set A : M3 := w • 1 - G with hA
  set B : M3 := w • 1 + G with hB
  set K : M3 := A⁻¹ with hK
  have k1 : A * K = 1 := Matrix.mul_nonsing_inv _ hu
  have k2 : K * A = 1 := Matrix.nonsing_inv_mul _ hu
  have sA : star A = conj w • 1 - star G := by rw [hA, star_sub, star_smul, star_one]; rfl
  have sB : star B = conj w • 1 + star G := by rw [hB, star_add, star_smul, star_one]; rfl
  set H : M3 := Complex.I • (B * K) with hH
  have hw' : conj w * w = 1 := by rw [mul_comm]; exact hw
  have e1 : star B * A = -(star A * B) := by
    rw [sA, sB, hA, hB]
    simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_sub, smul_smul, g2, hw, hw']
    module
  have sK : star A * star K = 1 := by rw [← star_mul, k2, star_one]
  have sK' : star K * star A = 1 := by rw [← star_mul, k1, star_one]
  have hherm : H.IsHermitian := by
    show star H = H
    have : star H = -Complex.I • (star K * star B) := by rw [hH, star_smul, star_mul]; simp
    rw [this, hH]
    have h1 : star K * star B = -(B * K) := by
      calc star K * star B = star K * (star B * A) * K := by rw [mul_assoc, mul_assoc, k1, mul_one]
        _ = -((star K * star A) * B * K) := by rw [e1]; noncomm_ring
        _ = _ := by rw [sK', one_mul]
    rw [h1]; simp
  have c1 : G * (H + Complex.I • 1) = w • (H - Complex.I • 1) := by
    have p1 : B + A = (2 * w) • 1 := by rw [hA, hB, two_mul, add_smul]; abel
    have p2 : B - A = (2 : ℂ) • G := by rw [hA, hB, two_smul]; abel
    have q1 : H + Complex.I • 1 = (Complex.I * (2 * w)) • K := by
      rw [hH, ← k1, ← smul_add, ← add_mul, p1, smul_mul_assoc, one_mul, smul_smul]
    have q2 : H - Complex.I • 1 = (Complex.I * 2) • (G * K) := by
      rw [hH, ← k1, ← smul_sub, ← sub_mul, p2, smul_mul_assoc, smul_smul]
    rw [q1, q2, mul_smul_comm, smul_smul]; congr 1; ring
  set V : M3 := (hherm.eigenvectorUnitary : M3) with hV
  have v1 : V * star V = 1 := Matrix.mem_unitaryGroup_iff.1 hherm.eigenvectorUnitary.2
  have v2 : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.1 hherm.eigenvectorUnitary.2
  set h : Fin 3 → ℂ := fun i => (hherm.eigenvalues i : ℂ) with hh
  have hs : H = V * Matrix.diagonal h * star V := by
    have := hherm.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at this
  set N : M3 := star V * G * V with hN
  have c2 : N * (Matrix.diagonal h + Complex.I • 1) = w • (Matrix.diagonal h - Complex.I • 1) := by
    have hD : Matrix.diagonal h = star V * H * V := by
      rw [hs]
      calc Matrix.diagonal h = (star V * V) * Matrix.diagonal h * (star V * V) := by rw [v2, one_mul, mul_one]
        _ = _ := by noncomm_ring
    have a1 : Matrix.diagonal h + Complex.I • 1 = star V * (H + Complex.I • 1) * V := by
      rw [mul_add, add_mul, ← hD, mul_smul_comm, mul_one, smul_mul_assoc, v2]
    have a2 : Matrix.diagonal h - Complex.I • 1 = star V * (H - Complex.I • 1) * V := by
      rw [mul_sub, sub_mul, ← hD, mul_smul_comm, mul_one, smul_mul_assoc, v2]
    rw [a1, a2, hN]
    calc star V * G * V * (star V * (H + Complex.I • 1) * V) = star V * G * (V * star V) * (H + Complex.I • 1) * V := by noncomm_ring
      _ = star V * (G * (H + Complex.I • 1)) * V := by rw [v1, mul_one]; noncomm_ring
      _ = _ := by rw [c1, mul_smul_comm, smul_mul_assoc]
  have hne : ∀ l, h l + Complex.I ≠ 0 := fun l h0 => by
    have := congrArg Complex.im h0
    simp [hh] at this
  have hNd : N = Matrix.diagonal fun l => w * (h l - Complex.I) / (h l + Complex.I) := by
    ext k l
    have h1 := congrFun (congrFun c2 k) l
    have h2 : (N * (Matrix.diagonal h + Complex.I • 1)) k l = N k l * (h l + Complex.I) := by
      have : (Matrix.diagonal h + Complex.I • 1 : M3) = Matrix.diagonal fun l => h l + Complex.I := by
        ext i j; by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      rw [this, Matrix.mul_diagonal]
    rw [h2] at h1
    by_cases hkl : k = l
    · subst hkl
      rw [Matrix.diagonal_apply_eq, eq_div_iff (hne k), h1]; simp
    · rw [Matrix.diagonal_apply_ne _ hkl]
      have h3 : (w • (Matrix.diagonal h - Complex.I • 1) : M3) k l = 0 := by simp [Matrix.diagonal_apply_ne _ hkl, Matrix.one_apply_ne hkl]
      rw [h3] at h1
      exact (mul_eq_zero.1 h1).resolve_right (hne l)
  refine ⟨V, fun l => w * (h l - Complex.I) / (h l + Complex.I), hherm.eigenvectorUnitary.2, ?_⟩
  rw [← hNd, hN]
  calc G = (V * star V) * G * (V * star V) := by rw [v1, one_mul, mul_one]
    _ = _ := by noncomm_ring

/-- Three numbers on the circle with product `1` are fixed by their sum, up to order. -/
theorem perm_of_sum {d e : Fin 3 → ℂ} (hd : ∀ i, d i * conj (d i) = 1) (he : ∀ i, e i * conj (e i) = 1) (pd : d 0 * d 1 * d 2 = 1) (pe : e 0 * e 1 * e 2 = 1)
    (hs : d 0 + d 1 + d 2 = e 0 + e 1 + e 2) : ∃ σ : Equiv.Perm (Fin 3), ∀ i, e i = d (σ i) := by
  have two : ∀ {d : Fin 3 → ℂ}, (∀ i, d i * conj (d i) = 1) → d 0 * d 1 * d 2 = 1 → d 1 * d 2 + d 0 * d 2 + d 0 * d 1 = conj (d 0 + d 1 + d 2) := fun {d} hd pd => by
    rw [map_add, map_add]
    linear_combination (conj (d 0)) * pd + (conj (d 1)) * pd + (conj (d 2)) * pd - (d 1 * d 2) * hd 0 - (d 0 * d 2) * hd 1 - (d 0 * d 1) * hd 2
  have h2 : d 1 * d 2 + d 0 * d 2 + d 0 * d 1 = e 1 * e 2 + e 0 * e 2 + e 0 * e 1 := by rw [two hd pd, two he pe, hs]
  have root : (e 0 - d 0) * (e 0 - d 1) * (e 0 - d 2) = 0 := by linear_combination (-(e 0) ^ 2) * hs + (e 0) * h2 - pd + pe
  have fin : ∀ a b c : Fin 3, ∀ σ : Equiv.Perm (Fin 3), σ 0 = a → σ 1 = b → σ 2 = c → e 0 = d a → e 1 = d b → e 2 = d c → ∃ σ : Equiv.Perm (Fin 3), ∀ i, e i = d (σ i) :=
    fun a b c σ h0 h1 h2 e0 e1 e2 => ⟨σ, fun i => by fin_cases i <;> [exact e0.trans (by rw [← h0]; rfl); exact e1.trans (by rw [← h1]; rfl); exact e2.trans (by rw [← h2]; rfl)]⟩
  have pair : ∀ x y : ℂ, e 1 + e 2 = x + y → e 1 * e 2 = x * y → (e 1 = x ∧ e 2 = y) ∨ (e 1 = y ∧ e 2 = x) := fun x y h3 h4 => by
    have h5 : (e 1 - x) * (e 1 - y) = 0 := by linear_combination (e 1) * h3 - h4
    rcases mul_eq_zero.1 h5 with h | h
    · exact Or.inl ⟨sub_eq_zero.1 h, by linear_combination h3 - h⟩
    · exact Or.inr ⟨sub_eq_zero.1 h, by linear_combination h3 - h⟩
  rcases mul_eq_zero.1 root with h | h
  · rcases mul_eq_zero.1 h with h | h
    · have h0 := sub_eq_zero.1 h
      rcases pair (d 1) (d 2) (by linear_combination -hs - h0) (by linear_combination -h2 - (e 1 + e 2) * h0 - d 0 * (-hs - h0)) with ⟨a, b⟩ | ⟨a, b⟩
      · exact fin 0 1 2 1 rfl rfl rfl h0 a b
      · exact fin 0 2 1 (Equiv.swap 1 2) (by decide) (by decide) (by decide) h0 a b
    · have h0 := sub_eq_zero.1 h
      rcases pair (d 0) (d 2) (by linear_combination -hs - h0) (by linear_combination -h2 - (e 1 + e 2) * h0 - d 1 * (-hs - h0)) with ⟨a, b⟩ | ⟨a, b⟩
      · exact fin 1 0 2 (Equiv.swap 0 1) (by decide) (by decide) (by decide) h0 a b
      · exact fin 1 2 0 (Equiv.swap 0 1 * Equiv.swap 1 2) (by decide) (by decide) (by decide) h0 a b
  · have h0 := sub_eq_zero.1 h
    rcases pair (d 0) (d 1) (by linear_combination -hs - h0) (by linear_combination -h2 - (e 1 + e 2) * h0 - d 2 * (-hs - h0)) with ⟨a, b⟩ | ⟨a, b⟩
    · exact fin 2 0 1 (Equiv.swap 0 1 * Equiv.swap 0 2) (by decide) (by decide) (by decide) h0 a b
    · exact fin 2 1 0 (Equiv.swap 0 2) (by decide) (by decide) (by decide) h0 a b

/-- What the frame says of the eigenvalues. -/
theorem diag_facts (g : Su) {V : M3} {d : Fin 3 → ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin 3) ℂ) (h : (g : M3) = V * Matrix.diagonal d * star V) :
    (∀ i, d i * conj (d i) = 1) ∧ d 0 * d 1 * d 2 = 1 ∧ tr3 g = d 0 + d 1 + d 2 := by
  have v1 : V * star V = 1 := Matrix.mem_unitaryGroup_iff.1 hV
  have v2 : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.1 hV
  refine ⟨fun i => ?_, ?_, ?_⟩
  · have h1 : Matrix.diagonal d * star (Matrix.diagonal d) = 1 := by
      have hD : Matrix.diagonal d = star V * (g : M3) * V := by
        rw [h]
        calc Matrix.diagonal d = (star V * V) * Matrix.diagonal d * (star V * V) := by rw [v2, one_mul, mul_one]
          _ = _ := by noncomm_ring
      rw [hD, star_mul, star_mul, star_star]
      calc star V * (g : M3) * V * (star V * (star (g : M3) * V)) = star V * (g : M3) * (V * star V) * star (g : M3) * V := by noncomm_ring
        _ = star V * ((g : M3) * star (g : M3)) * V := by rw [v1, mul_one]; noncomm_ring
        _ = 1 := by rw [mul_star_self', mul_one, v2]
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal] at h1
    have := congrFun (congrFun h1 i) i
    simpa using this
  · have h1 := det_one g
    rw [h, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, v1, Matrix.det_one, one_mul, Matrix.det_diagonal, Fin.prod_univ_three] at h1
    exact h1
  · have h1 : tr3 g = Matrix.trace (g : M3) := by rw [Matrix.trace_fin_three]; rfl
    rw [h1, h, Matrix.trace_mul_cycle, v2, one_mul, Matrix.trace_diagonal, Fin.sum_univ_three]

/-- **Two elements of `SU(3)` with the same trace are conjugate.** -/
theorem conj_of_trace {g h : Su} (ht : tr3 g = tr3 h) : ∃ u : Su, h = u * g * u⁻¹ := by
  obtain ⟨V, d, hV, hg⟩ := exists_diag g
  obtain ⟨W, e, hW, hh⟩ := exists_diag h
  obtain ⟨d1, d2, d3⟩ := diag_facts g hV hg
  obtain ⟨e1, e2, e3⟩ := diag_facts h hW hh
  obtain ⟨σ, hσ⟩ := perm_of_sum d1 e1 d2 e2 (by rw [← d3, ← e3, ht])
  have v2 : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.1 hV
  have v1 : V * star V = 1 := Matrix.mem_unitaryGroup_iff.1 hV
  have w1 : W * star W = 1 := Matrix.mem_unitaryGroup_iff.1 hW
  set P : M3 := Matrix.of fun k l => if l = σ k then (1 : ℂ) else 0 with hP
  have aP : ∀ k l, P k l = if l = σ k then (1 : ℂ) else 0 := fun _ _ => rfl
  have sP : ∀ k l, (star P) k l = if k = σ l then (1 : ℂ) else 0 := fun k l => by rw [Matrix.star_apply, aP]; split_ifs <;> simp
  have pD : ∀ x : Fin 3 → ℂ, P * Matrix.diagonal x * star P = Matrix.diagonal fun k => x (σ k) := fun x => by
    ext k l
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ k)]
    · rw [Matrix.mul_diagonal, aP, sP, if_pos rfl]
      by_cases hkl : k = l
      · subst hkl; simp
      · rw [Matrix.diagonal_apply_ne _ hkl, if_neg fun h => hkl (σ.injective h), mul_zero]
    · intro b _ hb; rw [Matrix.mul_diagonal, aP, if_neg hb, zero_mul, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have p1 : P * star P = 1 := by
    have := pD fun _ => 1
    rwa [show (Matrix.diagonal fun _ : Fin 3 => (1 : ℂ)) = 1 from Matrix.diagonal_one, mul_one] at this
  set U : M3 := W * P * star V with hU
  have hUU : U * star U = 1 := by
    rw [hU, star_mul, star_mul, star_star]
    calc W * P * star V * (V * (star P * star W)) = W * P * (star V * V) * star P * star W := by noncomm_ring
      _ = W * (P * star P) * star W := by rw [v2, mul_one]; noncomm_ring
      _ = 1 := by rw [p1, mul_one, w1]
  have hconj : U * (g : M3) * star U = (h : M3) := by
    have hde : (Matrix.diagonal fun k => d (σ k)) = Matrix.diagonal e := by congr 1; funext k; exact (hσ k).symm
    rw [hU, star_mul, star_mul, star_star, hg, hh, ← hde, ← pD d]
    calc W * P * star V * (V * Matrix.diagonal d * star V) * (V * (star P * star W)) =
        W * P * (star V * V) * Matrix.diagonal d * (star V * V) * star P * star W := by noncomm_ring
      _ = _ := by rw [v2, mul_one, mul_one]; noncomm_ring
  obtain ⟨c, -, hc, hdet⟩ := YangMills.SpecialUnitary.exists_scalar_det_one 2 U (Matrix.mem_unitaryGroup_iff.2 hUU)
  refine ⟨⟨c • U, Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2 ?_, hdet⟩⟩, Subtype.ext ?_⟩
  · rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hUU, hc, one_smul]
  · show (h : M3) = (c • U) * (g : M3) * star (c • U)
    rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hconj, hc, one_smul]

end RH.QuarkFirst
