import Mathlib

/-!
# The two-log bound: Laurent's interpolation lemma

Blueprint `dag/plans/2026-12-27_two_logs_blueprint.md` §3 (M. Laurent, *Linear forms in two logarithms and interpolation
determinants*, Acta Arith. 66 (1994)). If `φ_1, …, φ_N` are entire with `|φ_i| ≤ M_i` on `|z| ≤ ρ`, and the points `ζ_j`
lie in `|z| ≤ r ≤ ρ`, then `|det(φ_i(ζ_j))| ≤ (r/ρ)^{N(N−1)/2} N! Π M_i`.

The route. `F(z) = det(φ_i(ζ_j z))` is entire and vanishes at `0` to order `T = N(N−1)/2`. The column map
`v(w) = (φ_i(w))_i` is `Σ_{n<T} wⁿ cₙ + w^T g(w)` with `g` entire (`exists_taylor_dslope`: `T` divided slopes at `0`).
Expanding the determinant of the transpose multilinearly in its rows, each term is `Π_j (ζ_j z)^{s_j}` times a determinant
whose row `j` is `c_{s_j}` (or `g(ζ_j z)` when `s_j = T`); two rows of the same order `n < T` are equal, and `N` distinct
orders sum to at least `T` (`triangle_le_sum_of_injective`). So `F = z^T G` with `G` entire (`exists_det_eq_pow_mul`).
On `|z| = ρ/r` every argument `ζ_j z` has `|ζ_j z| ≤ ρ`, so `|F| ≤ N! Π M_i` there (`norm_det_le_of_row_bound`); the
maximum modulus principle for `G` on the disc `|z| ≤ ρ/r ∋ 1` gives `|F(1)| = |G(1)| ≤ (r/ρ)^T N! Π M_i`.

* `interpolation_det_le`: Laurent's lemma.
* `clock_fun_bound`: the clock functions `z^k e^{l log 2 · z}` are bounded by `ρ^k 2^{lρ}` on `|z| ≤ ρ`.
* `interpolation_det_le_clock`: the lemma for the clock functions, `M_i = ρ^{k_i} 2^{l_i ρ}`.
-/

set_option autoImplicit false

namespace RH.TwoLogs

open Finset Metric

/-- **Distinct naturals.** `#t` distinct naturals sum to at least `0 + 1 + ⋯ + (#t − 1)`. -/
theorem sum_range_card_le_sum (t : Finset ℕ) : ∑ x ∈ range t.card, x ≤ ∑ x ∈ t, x := by
  induction t using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [card_insert_of_notMem has, sum_range_succ, sum_insert has]
    have hcard : s.card ≤ a := by
      have hsub : s ⊆ range a := fun x hx => mem_range.2 (ha x hx)
      simpa using card_le_card hsub
    omega

/-- **`N` distinct orders sum to at least `N(N−1)/2`.** An injective `s : Fin N → ℕ` has `Σ_j s_j ≥ N(N−1)/2`. -/
theorem triangle_le_sum_of_injective {N : ℕ} (s : Fin N → ℕ) (hs : Function.Injective s) :
    N * (N - 1) / 2 ≤ ∑ j, s j := by
  classical
  have h1 : ∑ j, s j = ∑ x ∈ univ.image s, x := by
    rw [sum_image (fun a _ b _ h => hs h)]
  have h2 : (univ.image s).card = N := by
    rw [card_image_of_injective _ hs, card_univ, Fintype.card_fin]
  calc N * (N - 1) / 2 = ∑ x ∈ range (univ.image s).card, x := by rw [h2, Finset.sum_range_id]
    _ ≤ ∑ x ∈ univ.image s, x := sum_range_card_le_sum _
    _ = ∑ j, s j := h1.symm

/-- **Taylor expansion with an entire remainder.** An entire `f : ℂ → E` is `Σ_{n<D} zⁿ cₙ + z^D g(z)` with `g` entire;
`g` is the `D`-th iterated divided slope `dslope` at `0`, entire by `Complex.differentiableOn_dslope`. -/
theorem exists_taylor_dslope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : ℂ → E) (hf : Differentiable ℂ f) (D : ℕ) :
    ∃ (c : ℕ → E) (g : ℂ → E), Differentiable ℂ g ∧
      ∀ z, f z = ∑ n ∈ range D, z ^ n • c n + z ^ D • g z := by
  induction D with
  | zero => exact ⟨0, f, hf, fun z => by simp⟩
  | succ D ih =>
    obtain ⟨c, g, hg, hfg⟩ := ih
    refine ⟨fun n => if n < D then c n else g 0, dslope g 0, ?_, fun z => ?_⟩
    · have h := (Complex.differentiableOn_dslope (s := Set.univ) (c := 0) Filter.univ_mem).2
        hg.differentiableOn
      exact differentiableOn_univ.1 h
    · have hsum : ∑ n ∈ range D, z ^ n • (if n < D then c n else g 0) = ∑ n ∈ range D, z ^ n • c n :=
        sum_congr rfl fun n hn => by rw [if_pos (mem_range.1 hn)]
      rw [hfg z, sum_range_succ]
      simp only [lt_irrefl, if_false, hsum]
      have hd : g z = g 0 + z • dslope g 0 z := by
        have h := sub_smul_dslope g 0 z
        rw [sub_zero] at h
        rw [h]
        abel
      rw [hd, smul_add, smul_smul, ← pow_succ]
      abel

/-- **A determinant with row bounds.** If every entry of row `i` has `|A_ij| ≤ M_i`, then `|det A| ≤ n! Π M_i`, from the
permutation expansion `Matrix.det_apply'`. -/
theorem norm_det_le_of_row_bound {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (M : n → ℝ)
    (hA : ∀ i j, ‖A i j‖ ≤ M i) : ‖A.det‖ ≤ (Fintype.card n).factorial * ∏ i, M i := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  calc ∑ σ : Equiv.Perm n, ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i‖
      ≤ ∑ _σ : Equiv.Perm n, ∏ i, M i := by
        refine sum_le_sum fun σ _ => ?_
        rw [norm_mul, norm_prod]
        have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hs, one_mul]
        calc ∏ i, ‖A (σ i) i‖ ≤ ∏ i, M (σ i) :=
              prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hA (σ i) i)
          _ = ∏ i, M i := Equiv.prod_comp σ M
    _ = (Fintype.card n).factorial * ∏ i, M i := by
        rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- A determinant of entire entries is entire, from `Matrix.det_apply`. The Alpöge port states the same as
`GlobalTheory.PerMove.differentiable_det` (`Ports/AlpogeRow0b/.../UnitaryExistence/DetOfTriangular.lean`); it is restated
here so that this file does not import that port's cone. -/
theorem differentiable_det_of_entries {n : Type*} [Fintype n] [DecidableEq n] (A : ℂ → Matrix n n ℂ)
    (hA : ∀ i j, Differentiable ℂ fun z => A z i j) : Differentiable ℂ fun z => (A z).det := by
  simp only [Matrix.det_apply]
  fun_prop

/-- **The order of vanishing at `0`.** For entire `φ_i` and any points `ζ_j`, `det(φ_i(ζ_j z)) = z^{N(N−1)/2} G(z)` with
`G` entire. -/
theorem exists_det_eq_pow_mul {N : ℕ} (φ : Fin N → ℂ → ℂ) (hφ : ∀ i, Differentiable ℂ (φ i)) (ζ : Fin N → ℂ) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      ∀ z, (Matrix.of fun i j => φ i (ζ j * z)).det = z ^ (N * (N - 1) / 2) * G z := by
  classical
  set T := N * (N - 1) / 2 with hT
  -- the column map `v(w) = (φ_i(w))_i` and its Taylor expansion to order `T`
  have hvd : Differentiable ℂ fun w (i : Fin N) => φ i w := differentiable_pi.2 hφ
  obtain ⟨c, g, hg, hvg⟩ := exists_taylor_dslope (fun w (i : Fin N) => φ i w) hvd T
  let e : Fin (T + 1) → ℂ → (Fin N → ℂ) := fun n w => if (n : ℕ) < T then c n else g w
  have hve : ∀ w, (fun i => φ i w) = ∑ n : Fin (T + 1), w ^ (n : ℕ) • e n w := by
    intro w
    rw [Fin.sum_univ_castSucc, hvg w]
    simp only [e, Fin.val_castSucc, Fin.is_lt, if_true, Fin.val_last, lt_irrefl, if_false]
    rw [Fin.sum_univ_eq_sum_range (fun n => w ^ n • c n) T]
  -- the minors `Q s z = det(e_{s_j}(ζ_j z))`
  let Q : (Fin N → Fin (T + 1)) → ℂ → ℂ := fun s z => (Matrix.of fun j i => e (s j) (ζ j * z) i).det
  have hQd : ∀ s, Differentiable ℂ (Q s) := by
    intro s
    apply differentiable_det_of_entries
    intro j i
    by_cases h : (s j : ℕ) < T
    · simp only [Matrix.of_apply, e, h, if_true]
      exact differentiable_const _
    · simp only [Matrix.of_apply, e, h, if_false]
      exact (differentiable_pi.1 hg i).comp ((differentiable_const _).mul differentiable_id)
  -- a minor of total order `< T` has two equal rows
  have hQ0 : ∀ s z, ∑ j, (s j : ℕ) < T → Q s z = 0 := by
    intro s z hsum
    have hlt : ∀ j, (s j : ℕ) < T := by
      intro j
      by_contra h
      have h1 : (s j : ℕ) ≤ ∑ j, (s j : ℕ) :=
        single_le_sum (f := fun j => (s j : ℕ)) (fun _ _ => Nat.zero_le _) (mem_univ j)
      omega
    have hni : ¬ Function.Injective fun j => (s j : ℕ) := by
      intro hinj
      have := triangle_le_sum_of_injective _ hinj
      omega
    obtain ⟨j, j', hjj, hne⟩ := Function.not_injective_iff.1 hni
    apply Matrix.det_zero_of_row_eq hne
    ext i
    have hs : s j = s j' := Fin.ext hjj
    simp only [Matrix.of_apply, e, hlt j', if_true, hs]
  refine ⟨fun z => ∑ s : Fin N → Fin (T + 1),
    (∏ j, ζ j ^ (s j : ℕ)) * z ^ ((∑ j, (s j : ℕ)) - T) * Q s z, ?_, ?_⟩
  · exact Differentiable.fun_sum fun s _ =>
      ((differentiable_const _).mul (differentiable_id.pow _)).mul (hQd s)
  · intro z
    -- the multilinear expansion
    have hdet : (Matrix.of fun i j => φ i (ζ j * z)).det =
        ∑ s : Fin N → Fin (T + 1), (∏ j, (ζ j * z) ^ (s j : ℕ)) * Q s z := by
      have h0 : (Matrix.of fun i j => φ i (ζ j * z)).det =
          Matrix.detRowAlternating (fun j => fun i => φ i (ζ j * z)) := by
        rw [← Matrix.det_transpose]
        rfl
      rw [h0, show (fun j => fun i => φ i (ζ j * z)) =
          fun j => ∑ n : Fin (T + 1), (ζ j * z) ^ (n : ℕ) • e n (ζ j * z) from funext fun j => hve _]
      have hms := (Matrix.detRowAlternating (n := Fin N) (R := ℂ)).toMultilinearMap.map_sum
        (fun j (n : Fin (T + 1)) => (ζ j * z) ^ (n : ℕ) • e n (ζ j * z))
      simp only [AlternatingMap.coe_multilinearMap] at hms
      rw [hms]
      refine sum_congr rfl fun s _ => ?_
      rw [AlternatingMap.map_smul_univ, smul_eq_mul]
      rfl
    rw [hdet, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have hp : ∏ j, (ζ j * z) ^ (s j : ℕ) = (∏ j, ζ j ^ (s j : ℕ)) * z ^ (∑ j, (s j : ℕ)) := by
      rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      exact prod_congr rfl fun j _ => mul_pow _ _ _
    rw [hp]
    by_cases hs : T ≤ ∑ j, (s j : ℕ)
    · have hz : z ^ (∑ j, (s j : ℕ)) = z ^ T * z ^ ((∑ j, (s j : ℕ)) - T) := by
        rw [← pow_add, Nat.add_sub_cancel' hs]
      rw [hz]
      ring
    · rw [hQ0 s z (by omega)]
      ring

/-- **Laurent's interpolation lemma** (blueprint §3). Let `φ_1, …, φ_N` be entire with `|φ_i(z)| ≤ M_i` on `|z| ≤ ρ`, and
`|ζ_j| ≤ r`, `0 < r ≤ ρ`. Then `|det(φ_i(ζ_j))| ≤ (r/ρ)^{N(N−1)/2} N! Π M_i`. -/
theorem interpolation_det_le {N : ℕ} (φ : Fin N → ℂ → ℂ) (hφ : ∀ i, Differentiable ℂ (φ i)) (ζ : Fin N → ℂ)
    {r ρ : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) (hζ : ∀ j, ‖ζ j‖ ≤ r) (M : Fin N → ℝ)
    (hM : ∀ i (z : ℂ), ‖z‖ ≤ ρ → ‖φ i z‖ ≤ M i) :
    ‖(Matrix.of fun i j => φ i (ζ j)).det‖ ≤ (r / ρ) ^ (N * (N - 1) / 2) * (N.factorial : ℝ) * ∏ i, M i := by
  obtain ⟨G, hG, hFG⟩ := exists_det_eq_pow_mul φ hφ ζ
  set T := N * (N - 1) / 2 with hT
  have hρ : 0 < ρ := hr.trans_le hrρ
  set R := ρ / r with hR
  have hR1 : 1 ≤ R := (one_le_div hr).2 hrρ
  have hR0 : 0 < R := by linarith
  -- `|F| ≤ N! Π M_i` on `|z| ≤ ρ/r`, since there `|ζ_j z| ≤ ρ`
  have hF : ∀ z : ℂ, ‖z‖ ≤ R → ‖(Matrix.of fun i j => φ i (ζ j * z)).det‖ ≤ N.factorial * ∏ i, M i := by
    intro z hz
    have h := norm_det_le_of_row_bound (Matrix.of fun i j => φ i (ζ j * z)) M (fun i j => by
      rw [Matrix.of_apply]
      apply hM
      rw [norm_mul]
      calc ‖ζ j‖ * ‖z‖ ≤ r * R := mul_le_mul (hζ j) hz (norm_nonneg _) hr.le
        _ = ρ := by rw [hR]; field_simp)
    simpa [Fintype.card_fin] using h
  -- so `|G| ≤ N! Π M_i / R^T` on the circle `|z| = R`
  have hGb : ∀ z ∈ frontier (ball (0 : ℂ) R), ‖G z‖ ≤ (N.factorial * ∏ i, M i) / R ^ T := by
    intro z hz
    rw [frontier_ball (0 : ℂ) hR0.ne', mem_sphere_zero_iff_norm] at hz
    have h1 := hF z hz.le
    rw [hFG z, norm_mul, norm_pow, hz] at h1
    rw [le_div_iff₀ (pow_pos hR0 T), mul_comm]
    exact h1
  -- maximum modulus at `1`
  have h1mem : (1 : ℂ) ∈ closure (ball (0 : ℂ) R) := by
    rw [closure_ball (0 : ℂ) hR0.ne', mem_closedBall_zero_iff, norm_one]
    exact hR1
  have hG1 := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hG.diffContOnCl hGb h1mem
  have hF1 := hFG 1
  simp only [mul_one, one_pow, one_mul] at hF1
  rw [hF1]
  calc ‖G 1‖ ≤ (N.factorial * ∏ i, M i) / R ^ T := hG1
    _ = (r / ρ) ^ T * N.factorial * ∏ i, M i := by
      rw [hR, div_pow, div_pow]
      field_simp

/-- **The clock functions.** `φ_{kl}(z) = z^k e^{l log 2 · z}` is bounded by `ρ^k 2^{lρ}` on `|z| ≤ ρ`. -/
theorem clock_fun_bound (k l : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (z : ℂ) (hz : ‖z‖ ≤ ρ) :
    ‖z ^ k * Complex.exp (l * Real.log 2 * z)‖ ≤ ρ ^ k * 2 ^ (l * ρ) := by
  rw [norm_mul, norm_pow, Complex.norm_exp]
  have hre : ((l : ℂ) * (Real.log 2 : ℂ) * z).re = l * Real.log 2 * z.re := by
    rw [show (l : ℂ) * (Real.log 2 : ℂ) = ((l * Real.log 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  have h2 : (2 : ℝ) ^ ((l : ℝ) * ρ) = Real.exp (l * Real.log 2 * ρ) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    ring_nf
  rw [h2, hre]
  apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz k) _ (Real.exp_pos _).le (pow_nonneg hρ k)
  apply Real.exp_le_exp.2
  have hl : 0 ≤ (l : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hzρ : z.re ≤ ρ := (Complex.re_le_norm z).trans hz
  exact mul_le_mul_of_nonneg_left hzρ hl

/-- **Laurent's lemma for the clock functions.** For rows `(k_i, l_i)`, points `|ζ_j| ≤ r`, `0 < r ≤ ρ`:
`|det(ζ_j^{k_i} e^{l_i log 2 · ζ_j})| ≤ (r/ρ)^{N(N−1)/2} N! Π_i ρ^{k_i} 2^{l_i ρ}`. -/
theorem interpolation_det_le_clock {N : ℕ} (k l : Fin N → ℕ) (ζ : Fin N → ℂ) {r ρ : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ)
    (hζ : ∀ j, ‖ζ j‖ ≤ r) :
    ‖(Matrix.of fun i j => ζ j ^ k i * Complex.exp (l i * Real.log 2 * ζ j)).det‖ ≤
      (r / ρ) ^ (N * (N - 1) / 2) * (N.factorial : ℝ) * ∏ i, (ρ ^ k i * 2 ^ ((l i : ℝ) * ρ)) :=
  interpolation_det_le (fun i z => z ^ k i * Complex.exp (l i * Real.log 2 * z))
    (fun i => by fun_prop) ζ hr hrρ hζ (fun i => ρ ^ k i * 2 ^ ((l i : ℝ) * ρ))
    (fun i z hz => clock_fun_bound (k i) (l i) (hr.le.trans hrρ) z hz)

end RH.TwoLogs
