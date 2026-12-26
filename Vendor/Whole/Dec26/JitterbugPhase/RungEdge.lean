import Vendor.Whole.Dec26.GrassmannCluster.Triality
import Theorems.Thm_RH_Connect_E8Arithmetic_mckay_marks

/-!
# Matter's edge up the Grassmannian ladder: `cos(π/h)`, and the ninth rung is the vacuum

Tom, 2026-12-26: "what does the ramajan bound do as we glue up the ladder what is happening geometriccally"; "Push and chase", on `Gr(3, 7)` and `Gr(3, 8)`.

The seed of `Gr(3, n)` is a diagram of vertices joined by arrows, and the tree has them by name: `Gr(3, 6)` is `D₄` (`gr36_star`, `companion_Bstar`), `Gr(3, 7)` is `E₆` (`gr47_typeE6`), `Gr(3, 8)` is `E₈` (`gr38_typeE8`), and `Gr(3, 9)` is `E₈` with two null directions (`gr39_elliptic_E8`).
A wave on the vertices hands its value on along each arrow (`hand C = 2 − C`). The edge of the seed is the most that any wave can keep (`Edge`), to be set against `2`.

* **`edge_of_pos`**: a wave of one sign is the edge. (Perron's argument, for a symmetric matrix.)
* **`rung_edges`**: on `Gr(3, 5)`, `Gr(3, 6)`, `Gr(3, 7)`, `Gr(3, 8)` the edge is `cos(π/3)`, `cos(π/6)`, `cos(π/12)`, `cos(π/30)` of `2`. The angles are `60°, 30°, 15°, 6°`. `rungs_rise`.
* **`closed_is_vacuum`**: close the diagram of a rung by the one vertex of McKay's and the edge is `2`: a wave is handed on whole, and it is McKay's marks (`mckay_marks`). So `2` is the vacuum of each rung.
* **`nine_is_vacuum`**: on `Gr(3, 9)` that happens by itself.

**What it teaches.** Going up the ladder a cell gets more neighbours, and matter can turn by a smaller angle at the least: from a sixth of a half turn on `Gr(3, 6)` to a thirtieth on `Gr(3, 8)`. The edge climbs to the vacuum and, unlike in the dimensions of the holes (`LightPlace.edge_closes`), it gets
there after a finite number of steps: at the ninth rung, where the Grassmannian stops being of finite type, the gap is gone.

**Triviality check.** That a Dynkin diagram has the edge `2cos(π/h)`, `h` its Coxeter number, is known; it is proved here for the four that are needed, and joined to the seeds and to the marks that the tree already had. The edge is read at the seed that shows the diagram and is not the same at every seed of
the cluster algebra: at the rectangle seeds of `Gr(3, 6)`, `Gr(3, 7)`, `Gr(3, 8)` it is `2.56`, `3.18`, `3.48` (run outside Lean). The form's sign, positive below the ninth rung and null on it, does not depend on the seed. "Matter" is here a wave on the vertices, not a Hecke eigenvalue at a prime.

What is not here: the rungs above the ninth, whose forms have negative directions (`ladder_step`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.JitterbugPhase

open Matrix Real RH.GrassmannCluster RH.Connect.E8Arithmetic

/-! ## The edge of a rung -/

/-- What a wave on the vertices of a seed hands to its neighbours, `2 − C`, one for each arrow. -/
def hand {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ := (2 - C).map (Int.cast : ℤ → ℝ)

/-- `μ` is the edge of the seed: a wave of one sign has it, and no wave has more. -/
def Edge {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (μ : ℝ) : Prop :=
  (∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ hand C *ᵥ v = μ • v) ∧ ∀ (l : ℝ) (w : Fin n → ℝ), w ≠ 0 → hand C *ᵥ w = l • w → |l| ≤ μ

/-- **A wave of one sign is the edge.** -/
theorem edge_of_pos {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hs : Cᵀ = C) (hn : (2 - C).map (fun x => if x = 1 then 1 else 0) = 2 - C) {μ : ℝ} {v : Fin n → ℝ} (hv : ∀ i, 0 < v i)
    (h : hand C *ᵥ v = μ • v) : Edge C μ := by
  refine ⟨⟨v, hv, h⟩, fun l w hw e => ?_⟩
  have h0 : ∀ i j, 0 ≤ hand C i j := fun i j => by
    rw [hand, map_apply, ← congrFun (congrFun hn i) j, map_apply]
    split_ifs <;> norm_num
  have hsy : ∀ i j, hand C i j = hand C j i := fun i j => by
    have : (2 - C)ᵀ = 2 - C := by rw [transpose_sub, hs]; congr 1; exact transpose_ofNat 2
    rw [hand, map_apply, map_apply, ← congrFun (congrFun this i) j, transpose_apply]
  have h1 : ∀ i, |l| * |w i| ≤ ∑ j, hand C i j * |w j| := fun i => by
    have e1 := congrFun e i
    rw [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at e1
    rw [← abs_mul, ← e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (h0 i j)]
  have h2 : ∑ i, v i * (|l| * |w i|) ≤ ∑ i, v i * ∑ j, hand C i j * |w j| := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h1 i) (hv i).le
  have h3 : ∑ i, v i * ∑ j, hand C i j * |w j| = ∑ j, μ * v j * |w j| := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e2 := congrFun h j
    rw [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at e2
    rw [← e2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hsy j i]; ring
  rw [h3] at h2
  have h4 : |l| * ∑ i, v i * |w i| ≤ μ * ∑ i, v i * |w i| := by
    rw [Finset.mul_sum, Finset.mul_sum]
    calc _ = ∑ i, v i * (|l| * |w i|) := Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := h2
      _ = _ := Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hw
  have h5 : 0 < ∑ i, v i * |w i| := Finset.sum_pos' (fun i _ => mul_nonneg (hv i).le (abs_nonneg _)) ⟨k, Finset.mem_univ _, mul_pos (hv k) (abs_pos.2 hk)⟩
  exact le_of_mul_le_mul_right h4 h5

/-- The names of the vertices do not matter. -/
theorem edge_perm {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (e : Fin n ≃ Fin n) {μ : ℝ} (h : Edge (C.submatrix e e) μ) : Edge C μ := by
  have key : ∀ w : Fin n → ℝ, hand (C.submatrix e e) *ᵥ (w ∘ e) = (hand C *ᵥ w) ∘ e := fun w => by
    funext i
    simp only [mulVec, dotProduct, Function.comp]
    rw [← e.sum_comp fun j => hand C (e i) j * w j]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (2 - C.submatrix e e) i j = (2 - C) (e i) (e j) := by
      rw [Matrix.sub_apply, Matrix.sub_apply, submatrix_apply]
      congr 1
      by_cases hij : i = j
      · subst hij; simp [ofNat_apply]
      · simp [ofNat_apply, hij]
    rw [hand, hand, map_apply, map_apply, this]
  obtain ⟨⟨v, hv, hm⟩, hu⟩ := h
  refine ⟨⟨v ∘ e.symm, fun i => hv _, ?_⟩, fun l w hw hl => hu l (w ∘ e) (fun h0 => hw ?_) (by rw [key, hl]; rfl)⟩
  · have := key (v ∘ e.symm)
    rw [show (v ∘ e.symm) ∘ e = v by funext i; simp] at this
    rw [this] at hm
    funext i
    have h1 := congrFun hm (e.symm i)
    simpa using h1
  · funext i
    have := congrFun h0 (e.symm i)
    simpa using this

/-! ## The four rungs below the vacuum -/

theorem edge_A2 : Edge !![2, -1; -1, 2] (2 * cos (π / 3)) := by
  refine edge_of_pos (v := ![1, 1]) (by decide) (by decide) (fun i => by fin_cases i; exacts [one_pos, one_pos]) ?_
  rw [cos_pi_div_three]
  funext i; fin_cases i <;> simp [hand, mulVec, dotProduct, Fin.sum_univ_succ, ofNat_apply]

theorem edge_D4 : Edge (CartanMatrix.D 4) (2 * cos (π / 6)) := by
  have hs : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  have h0 : 0 < √3 := sqrt_pos.2 (by norm_num)
  have e : hand (CartanMatrix.D 4) = !![0, 1, 0, 0; 1, 0, 1, 1; 0, 1, 0, 0; 0, 1, 0, 0] := by
    have : 2 - CartanMatrix.D 4 = !![0, 1, 0, 0; 1, 0, 1, 1; 0, 1, 0, 0; 0, 1, 0, 0] := by decide
    rw [hand, this]; ext i j; fin_cases i <;> fin_cases j <;> simp
  refine edge_of_pos (v := ![1, √3, 1, 1]) (by decide) (by decide) (fun i => by fin_cases i; exacts [one_pos, h0, one_pos, one_pos]) ?_
  rw [cos_pi_div_six, e]
  funext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ] <;> linarith

/-- `2cos(π/12)`: its square is `2 + √3`. -/
theorem cos_twelve : (2 * cos (π / 12)) ^ 2 = 2 + √3 := by
  have h := cos_sq (π / 12)
  rw [show 2 * (π / 12) = π / 6 by ring, cos_pi_div_six] at h
  rw [mul_pow, h]; ring

theorem edge_E6 : Edge CartanMatrix.E₆ (2 * cos (π / 12)) := by
  have hp := pi_pos
  have hc : 0 < cos (π / 12) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2 := cos_twelve
  have h3 : (√3) ^ 2 = 3 := sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √3 := sqrt_nonneg 3
  set m := 2 * cos (π / 12) with hm
  have h0 : 0 < m := by positivity
  have h1 : 1 < m ^ 2 := by linarith
  have key : m ^ 4 - 4 * m ^ 2 + 1 = 0 := by linear_combination (m ^ 2 - 2 + √3) * h2 + h3
  have e : hand CartanMatrix.E₆ = !![0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0; 1, 0, 0, 1, 0, 0; 0, 1, 1, 0, 1, 0; 0, 0, 0, 1, 0, 1; 0, 0, 0, 0, 1, 0] := by
    have : 2 - CartanMatrix.E₆ = !![0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0; 1, 0, 0, 1, 0, 0; 0, 1, 1, 0, 1, 0; 0, 0, 0, 1, 0, 1; 0, 0, 0, 0, 1, 0] := by decide
    rw [hand, this]; ext i j; fin_cases i <;> fin_cases j <;> simp
  refine edge_of_pos (v := ![m, m ^ 2 - 1, m ^ 2, m * (m ^ 2 - 1), m ^ 2, m]) (by decide) (by decide) (fun i => ?_) ?_
  · have a1 : 0 < m ^ 2 - 1 := by linarith
    fin_cases i; exacts [h0, a1, pow_pos h0 2, mul_pos h0 a1, pow_pos h0 2, h0]
  · rw [e]
    funext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ] <;> first | ring1 | linear_combination -key

/-- `2cos(π/30)` solves `t⁴ − 7t³ + 14t² − 8t + 1 = 0`, `t` its square, and `t > 3`. -/
theorem cos_thirty : 3 < (2 * cos (π / 30)) ^ 2 ∧ (2 * cos (π / 30)) ^ 8 - 7 * (2 * cos (π / 30)) ^ 6 + 14 * (2 * cos (π / 30)) ^ 4 - 8 * (2 * cos (π / 30)) ^ 2 + 1 = 0 := by
  have hp := pi_pos
  have hz : (2 * cos (π / 30)) ^ 2 = 2 * cos (π / 15) + 2 := by
    have h := cos_sq (π / 30)
    rw [show 2 * (π / 30) = π / 15 by ring] at h
    rw [mul_pow, h]; ring
  have h1 : 1 < 2 * cos (π / 15) := by
    have h := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ π / 15 by positivity) (by linarith) (show π / 15 < π / 3 by linarith)
    rw [cos_pi_div_three] at h; linarith
  have h5 : 16 * cos (π / 15) ^ 5 - 20 * cos (π / 15) ^ 3 + 5 * cos (π / 15) = 1 / 2 := by
    rw [← cos_pi_div_three, show π / 3 = 2 * (π / 15) + 3 * (π / 15) by ring, cos_add, cos_two_mul, cos_three_mul, sin_two_mul, sin_three_mul]
    linear_combination (6 * cos (π / 15) - 8 * cos (π / 15) * (sin (π / 15) ^ 2 + 1 - cos (π / 15) ^ 2)) * sin_sq_add_cos_sq (π / 15)
  generalize hzz : 2 * cos (π / 15) = z at *
  have hc : cos (π / 15) = z / 2 := by linarith
  rw [hc] at h5
  have h6 : (z - 1) * (z ^ 4 + z ^ 3 - 4 * z ^ 2 - 4 * z + 1) = 0 := by linear_combination 2 * h5
  have h7 := (mul_eq_zero.1 h6).resolve_left (by linarith)
  refine ⟨by linarith, ?_⟩
  generalize (2 * cos (π / 30)) = m at *
  have e : m ^ 8 - 7 * m ^ 6 + 14 * m ^ 4 - 8 * m ^ 2 + 1 = (m ^ 2) ^ 4 - 7 * (m ^ 2) ^ 3 + 14 * (m ^ 2) ^ 2 - 8 * m ^ 2 + 1 := by ring
  rw [e, hz]; linear_combination h7

theorem edge_E8 : Edge CartanMatrix.E₈ (2 * cos (π / 30)) := by
  have hp := pi_pos
  have hc : 0 < cos (π / 30) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  obtain ⟨h3, key⟩ := cos_thirty
  set m := 2 * cos (π / 30) with hm
  have h0 : 0 < m := by positivity
  have a1 : 0 < m ^ 2 - 1 := by linarith
  have a2 : 0 < m ^ 2 - 2 := by linarith
  have a3 : 0 < m ^ 4 - 3 * m ^ 2 + 1 := by nlinarith
  have e : hand CartanMatrix.E₈ = !![0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 1, 0, 0, 1, 0, 0, 0, 0; 0, 1, 1, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0, 1, 0; 0, 0, 0, 0, 0, 1, 0, 1; 0, 0, 0, 0, 0, 0, 1, 0] := by
    have : 2 - CartanMatrix.E₈ = !![0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 1, 0, 0, 1, 0, 0, 0, 0; 0, 1, 1, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0, 1, 0; 0, 0, 0, 0, 0, 1, 0, 1; 0, 0, 0, 0, 0, 0, 1, 0] := by decide
    rw [hand, this]; ext i j; fin_cases i <;> fin_cases j <;> simp
  refine edge_of_pos (v := ![m * (m ^ 4 - 3 * m ^ 2 + 1), (m ^ 2 - 1) * (m ^ 4 - 3 * m ^ 2 + 1), m ^ 2 * (m ^ 4 - 3 * m ^ 2 + 1), m * (m ^ 2 - 1) * (m ^ 4 - 3 * m ^ 2 + 1),
    m * (m ^ 2 - 1) * (m * (m ^ 2 - 2)), m * (m ^ 2 - 1) * (m ^ 2 - 1), m * (m ^ 2 - 1) * m, m * (m ^ 2 - 1)]) (by decide) (by decide) (fun i => ?_) ?_
  · have a4 := mul_pos h0 a1
    fin_cases i; exacts [mul_pos h0 a3, mul_pos a1 a3, mul_pos (pow_pos h0 2) a3, mul_pos a4 a3, mul_pos a4 (mul_pos h0 a2), mul_pos a4 a1, mul_pos a4 h0, a4]
  · rw [e]
    funext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ] <;> first | ring1 | linear_combination -key

/-- **The rungs of the Grassmannian ladder**, at the seeds where the cluster algebra shows its diagram: matter's edge on `Gr(3, 5)`, `Gr(3, 6)`, `Gr(3, 7)`, `Gr(3, 8)` is `cos(π/3)`, `cos(π/6)`, `cos(π/12)`, `cos(π/30)` of the vacuum's `2`. -/
theorem rung_edges : Edge (companion (grid 2 1)) (2 * cos (π / 3)) ∧ Edge (companion (mutateList [0, 3] (grid 2 2))) (2 * cos (π / 6)) ∧
    Edge (companion (mutateList [0, 1, 5] (grid 2 3))) (2 * cos (π / 12)) ∧ Edge (companion (mutateList [0, 1, 6, 7, 2, 3] (grid 2 4))) (2 * cos (π / 30)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show companion (grid 2 1) = !![2, -1; -1, 2] by decide]; exact edge_A2
  · rw [gr36_star]; exact edge_perm πD (by rw [companion_Bstar]; exact edge_D4)
  · exact edge_perm σ6 (by rw [show (companion (mutateList [0, 1, 5] (grid 2 3))).submatrix σ6 σ6 = CartanMatrix.E₆ by rw [path37]; decide]; exact edge_E6)
  · exact edge_perm σ8 (by rw [path38, companion_B6]; exact edge_E8)

/-! ## The vacuum -/

theorem edge_closed {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hs : Cᵀ = C) (hn : (2 - C).map (fun x => if x = 1 then 1 else 0) = 2 - C) {k : Fin n → ℤ} (hk : ∀ i, 0 < k i) (h : C *ᵥ k = 0) : Edge C 2 := by
  refine edge_of_pos hs hn (v := fun i => (k i : ℝ)) (fun i => by exact_mod_cast hk i) ?_
  have e : (2 - C) *ᵥ k = fun i => 2 * k i := by
    rw [sub_mulVec, h, sub_zero]
    funext i; rw [show (2 : Matrix (Fin n) (Fin n) ℤ) = (2 : ℤ) • 1 by ext a b; simp [ofNat_apply, one_apply], smul_mulVec, one_mulVec]; rfl
  funext i
  have := congrFun e i
  simp only [mulVec, dotProduct] at this ⊢
  simp only [hand, map_apply, Pi.smul_apply, smul_eq_mul]
  exact_mod_cast this

/-- **One more vertex and the rung is the vacuum**: the diagrams of `Gr(3, 6)`, `Gr(3, 7)`, `Gr(3, 8)`, each closed by the one vertex of McKay's, have the edge `2`, by the tree's `mckay_marks`. -/
theorem closed_is_vacuum : (Edge d4Aff 2 ∧ Edge e6Aff 2 ∧ Edge e8Aff 2) ∧ d4Aff.submatrix ![1, 0, 2, 3] ![1, 0, 2, 3] = CartanMatrix.D 4 ∧
    e6Aff.submatrix ![2, 5, 1, 0, 3, 4] ![2, 5, 1, 0, 3, 4] = CartanMatrix.E₆ ∧ e8Aff.submatrix ![3, 1, 2, 0, 4, 5, 6, 7] ![3, 1, 2, 0, 4, 5, 6, 7] = CartanMatrix.E₈ := by
  obtain ⟨h4, -, h6, -, -, -, h8, -⟩ := mckay_marks
  exact ⟨⟨edge_closed (by decide) (by decide) (by decide) h4, edge_closed (by decide) (by decide) (by decide) h6, edge_closed (by decide) (by decide) (by decide) h8⟩, by decide, by decide, by decide⟩

/-- **And `Gr(3, 9)` is there by itself**: on the form of `gr39_elliptic_E8` a wave is handed on whole. -/
theorem nine_is_vacuum : ∃ w : Fin 10 → ℝ, w ≠ 0 ∧ hand A39 *ᵥ w = (2 : ℝ) • w := by
  have h : (2 - A39) *ᵥ ![1, 0, 2, 3, 2, -1, 3, 4, 3, 1] = fun i => 2 * (![1, 0, 2, 3, 2, -1, 3, 4, 3, 1] : Fin 10 → ℤ) i := by decide
  refine ⟨fun i => ((![1, 0, 2, 3, 2, -1, 3, 4, 3, 1] : Fin 10 → ℤ) i : ℝ), fun h0 => ?_, ?_⟩
  · have := congrFun h0 0
    simp at this
  · funext i
    have := congrFun h i
    simp only [mulVec, dotProduct] at this ⊢
    simp only [hand, map_apply, Pi.smul_apply, smul_eq_mul]
    exact_mod_cast this

/-- **Up the ladder the edge rises to the vacuum.** -/
theorem rungs_rise : cos (π / 3) < cos (π / 6) ∧ cos (π / 6) < cos (π / 12) ∧ cos (π / 12) < cos (π / 30) ∧ cos (π / 30) < 1 := by
  have hp := pi_pos
  have h : ∀ {x y : ℝ}, 0 ≤ x → x < y → y ≤ π → cos y < cos x := fun h0 h1 h2 => cos_lt_cos_of_nonneg_of_le_pi h0 h2 h1
  exact ⟨h (by positivity) (by linarith) (by linarith), h (by positivity) (by linarith) (by linarith), h (by positivity) (by linarith) (by linarith),
    by rw [← cos_zero]; exact h le_rfl (by positivity) (by linarith)⟩

end RH.JitterbugPhase
