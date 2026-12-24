import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-! # Track C Negative Control NC-3 (Sharp 1-Slice Seam UV Divergence) & Positive Control PC-1
1. Negative Control NC-3 (`sharp_seam_splice_uv_lower_bound`): even for a massive 4D lattice free
   boson (`M > 0`), the single-slice seam action expectation diverges as `Ω((2 L₀)³) → ∞` as `L₀ → ∞`.
2. Positive Control PC-1 (`massive_4d_continuum_purity_gt_79_80`): for a massive 4D continuum free
   boson at physical mass `M ≥ 12`, EVERY finite mode set `S ⊂ ℤ³` has purity `> 79 / 80` (`u₀ < 1/80`). -/
noncomputable section
namespace YMCentre.Unrestricted

/-- Negative Control NC-3: Even for a massive 4D lattice free boson of fixed physical mass `M > 0`,
each of the `(2 L₀)³` modes contributes `2 / (exp(2 ω_k) - 1) ≥ c₀ > 0` once `L₀ ≥ M`, so the sharp
1-slice seam action expectation diverges as `Ω((2 L₀)³) → ∞` in the continuum limit `a → 0`. -/
theorem sharp_seam_splice_uv_lower_bound {M : ℝ} (hM : 0 < M) {L₀ : ℕ} (hLM : M ≤ L₀) :
    let ω : (Fin 3 → Fin (2 * L₀)) → ℝ := fun k =>
      2 * Real.arsinh (Real.sqrt ((M / L₀) ^ 2 / 4 + ∑ j : Fin 3, Real.sin (Real.pi * ((k j).1 : ℝ) / (2 * L₀)) ^ 2))
    (2 * (2 * L₀ : ℝ) ^ 3) / (Real.exp (4 * Real.arsinh 2) - 1) ≤
      ∑ k : Fin 3 → Fin (2 * L₀), 2 / (Real.exp (2 * ω k) - 1) := by
  intro ω
  have hLpos : (0 : ℝ) < L₀ := lt_of_lt_of_le hM hLM
  have hterm : ∀ k : Fin 3 → Fin (2 * L₀), 2 / (Real.exp (4 * Real.arsinh 2) - 1) ≤ 2 / (Real.exp (2 * ω k) - 1) := fun k => by
    have hω_pos : 0 < ω k := mul_pos (by norm_num) (Real.arsinh_pos_iff.2 (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))))
    have hML : (M / L₀) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hLpos).2 hLM)
    have hsin : ∑ j : Fin 3, Real.sin (Real.pi * ((k j).1 : ℝ) / (2 * L₀)) ^ 2 ≤ 3 :=
      (Finset.sum_le_sum fun j _ => by have := Real.sin_sq_le_one (Real.pi * ((k j).1 : ℝ) / (2 * L₀)); exact this).trans (by simp)
    have hsq_le : Real.sqrt ((M / L₀) ^ 2 / 4 + ∑ j : Fin 3, Real.sin (Real.pi * ((k j).1 : ℝ) / (2 * L₀)) ^ 2) ≤ 2 :=
      (Real.sqrt_le_sqrt (show (M / L₀) ^ 2 / 4 + ∑ j : Fin 3, Real.sin (Real.pi * ((k j).1 : ℝ) / (2 * L₀)) ^ 2 ≤ 4 by linarith)).trans
        (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    have hω_le : ω k ≤ 2 * Real.arsinh 2 := mul_le_mul_of_nonneg_left (Real.arsinh_le_arsinh.2 hsq_le) (by norm_num)
    exact div_le_div_of_nonneg_left (by norm_num) (sub_pos.2 (Real.one_lt_exp_iff.2 (by linarith))) (sub_le_sub_right (Real.exp_le_exp.2 (by linarith)) 1)
  calc (2 * (2 * L₀ : ℝ) ^ 3) / (Real.exp (4 * Real.arsinh 2) - 1)
      = ((Fintype.card (Fin 3 → Fin (2 * L₀)) : ℕ) : ℝ) * (2 / (Real.exp (4 * Real.arsinh 2) - 1)) := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
    _ = ∑ _k : Fin 3 → Fin (2 * L₀), 2 / (Real.exp (4 * Real.arsinh 2) - 1) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ k : Fin 3 → Fin (2 * L₀), 2 / (Real.exp (2 * ω k) - 1) := Finset.sum_le_sum fun k _ => hterm k

private lemma prod_one_sub_ge {ι : Type*} (S : Finset ι) {a : ι → ℝ} (ha0 : ∀ i ∈ S, 0 ≤ a i) (ha1 : ∀ i ∈ S, a i ≤ 1) :
    1 - ∑ i ∈ S, a i ≤ ∏ i ∈ S, (1 - a i) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have h0 := ha0 x (Finset.mem_insert_self x s); have h1 := ha1 x (Finset.mem_insert_self x s)
    have his := ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi)) (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
    have hs0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_le_mul_of_nonneg_left his (show 0 ≤ 1 - a x by linarith), mul_nonneg h0 hs0]

/-- Positive Control PC-1: For a massive 4D continuum free boson at fixed physical scale `M ≥ 12`,
EVERY finite mode truncation `S ⊂ ℤ³` has purity `> 79 / 80` (`u₀ < 1/80` uniformly in the UV cutoff). -/
theorem massive_4d_continuum_purity_gt_79_80 {M : ℝ} (hM : 12 ≤ M) (S : Finset (Fin 3 → ℤ)) :
    79 / 80 < ∏ n ∈ S, Real.tanh (Real.sqrt (M ^ 2 + Real.pi ^ 2 * ∑ j : Fin 3, (n j : ℝ) ^ 2) / 2) := by
  let ω : (Fin 3 → ℤ) → ℝ := fun n => Real.sqrt (M ^ 2 + Real.pi ^ 2 * ∑ j : Fin 3, (n j : ℝ) ^ 2)
  have h1 : ∀ n, 1 - 2 * Real.exp (-ω n) ≤ Real.tanh (ω n / 2) := fun n => by
    have hpos : 0 < Real.exp (ω n) := Real.exp_pos _
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg (ω n), Real.exp_neg (ω n / 2)]
    have hp := Real.exp_pos (ω n / 2); have hsq : Real.exp (ω n / 2) * Real.exp (ω n / 2) = Real.exp (ω n) := by rw [← Real.exp_add]; congr 1; ring
    have hrew : ((Real.exp (ω n / 2) - (Real.exp (ω n / 2))⁻¹) / 2) / ((Real.exp (ω n / 2) + (Real.exp (ω n / 2))⁻¹) / 2) = 1 - 2 / (Real.exp (ω n) + 1) := by
      rw [← hsq]; field_simp [hp.ne', (show 0 < Real.exp (ω n / 2) ^ 2 + 1 by positivity).ne']; ring
    rw [hrew]; have : 2 / (Real.exp (ω n) + 1) ≤ 2 * (Real.exp (ω n))⁻¹ := by
      rw [div_le_iff₀ (by positivity), mul_assoc, inv_mul_eq_div, ← mul_div_assoc, le_div_iff₀ hpos]; nlinarith
    linarith
  have hlin : ∀ n : Fin 3 → ℤ, (9 / 10 : ℝ) * M + (1 / 2 : ℝ) * ∑ j : Fin 3, |(n j : ℝ)| ≤ ω n := fun n => by
    set s := ∑ j : Fin 3, |(n j : ℝ)|; have hcs : s ^ 2 ≤ 3 * ∑ j : Fin 3, (n j : ℝ) ^ 2 := by
      dsimp only [s]; simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg (|(n 0 : ℝ)| - |(n 1 : ℝ)|), sq_nonneg (|(n 1 : ℝ)| - |(n 2 : ℝ)|), sq_nonneg (|(n 2 : ℝ)| - |(n 0 : ℝ)|), sq_abs (n 0 : ℝ), sq_abs (n 1 : ℝ), sq_abs (n 2 : ℝ)]
    have hpi : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hsq : ((9 / 10 : ℝ) * M + (1 / 2 : ℝ) * s) ^ 2 ≤ M ^ 2 + Real.pi ^ 2 * ∑ j : Fin 3, (n j : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((19 : ℝ) * M - 45 * s), Finset.sum_nonneg (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => sq_nonneg (n j : ℝ))]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (9 / 10 : ℝ) * M + (1 / 2 : ℝ) * s)]; exact Real.sqrt_le_sqrt hsq
  have hsum1D : ∀ T : Finset ℤ, ∑ k ∈ T, Real.exp (-(1 / 2 : ℝ) * |(k : ℝ)|) ≤ 5 := fun T => by
    set q := Real.exp (-(1 / 2 : ℝ))
    have hq_le : q ≤ 2 / 3 := by
      have h := Real.add_one_le_exp (1 / 2 : ℝ); have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(1 / 2 : ℝ))).le
      rw [← Real.exp_add, show (1 / 2 : ℝ) + -(1 / 2 : ℝ) = 0 by norm_num, Real.exp_zero] at hmul; dsimp only [q]; linarith
    have hgeom : Summable fun m : ℕ => q ^ m := summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)
    have hrew : ∀ k : ℤ, Real.exp (-(1 / 2 : ℝ) * |(k : ℝ)|) = q ^ k.natAbs := fun k => by
      dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; rw [← Int.cast_abs (R := ℝ), Int.abs_eq_natAbs, Int.cast_natCast]; ring
    simp_rw [hrew]
    have hsharp : ∑ k ∈ T, q ^ k.natAbs ≤ 1 + 2 * (q * (1 - q)⁻¹) := by
      let N := T.sup Int.natAbs
      have hsub : T ⊆ insert (0 : ℤ) ((Finset.Ico 1 (N + 1)).image (fun m : ℕ => (m : ℤ)) ∪ (Finset.Ico 1 (N + 1)).image (fun m : ℕ => -(m : ℤ))) := fun k hk => by
        by_cases hk0 : k = 0; · exact Finset.mem_insert.2 (Or.inl hk0)
        have hpos : 1 ≤ k.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 hk0)
        have hle : k.natAbs < N + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) hk)
        apply Finset.mem_insert_of_mem; rcases Int.natAbs_eq k with h | h
        · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨k.natAbs, Finset.mem_Ico.2 ⟨hpos, hle⟩, h.symm⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨k.natAbs, Finset.mem_Ico.2 ⟨hpos, hle⟩, by linarith⟩)
      have h1' : ∑ k ∈ T, q ^ k.natAbs ≤ 1 + (∑ m ∈ Finset.Ico 1 (N + 1), q ^ m + ∑ m ∈ Finset.Ico 1 (N + 1), q ^ m) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg (Real.exp_pos _).le _).trans ?_
        have h0n : (0 : ℤ) ∉ (Finset.Ico 1 (N + 1)).image (fun m : ℕ => (m : ℤ)) ∪ (Finset.Ico 1 (N + 1)).image (fun m : ℕ => -(m : ℤ)) := by
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico]; push Not; exact ⟨fun m hm => by omega, fun m hm => by omega⟩
        rw [Finset.sum_insert h0n, Int.natAbs_zero, pow_zero]
        let A := (Finset.Ico 1 (N + 1)).image (fun m : ℕ => (m : ℤ)); let B := (Finset.Ico 1 (N + 1)).image (fun m : ℕ => -(m : ℤ))
        have hAB : ∑ k ∈ A ∪ B, q ^ k.natAbs ≤ ∑ k ∈ A, q ^ k.natAbs + ∑ k ∈ B, q ^ k.natAbs := by
          have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun k : ℤ => q ^ k.natAbs)
          have hinter : 0 ≤ ∑ k ∈ A ∩ B, q ^ k.natAbs := Finset.sum_nonneg fun _ _ => pow_nonneg (Real.exp_pos _).le _
          linarith
        refine add_le_add le_rfl (hAB.trans ?_)
        dsimp only [A, B]
        rw [Finset.sum_image (g := fun m : ℕ => (m : ℤ)) fun _ _ _ _ h => Int.natCast_inj.1 h,
            Finset.sum_image (g := fun m : ℕ => -(m : ℤ)) fun _ _ _ _ h => Int.natCast_inj.1 (neg_inj.1 h)]; simp
      have htail : ∑ m ∈ Finset.Ico 1 (N + 1), q ^ m ≤ q * (1 - q)⁻¹ := by
        have hshift : ∑ m ∈ Finset.Ico 1 (N + 1), q ^ m = q * ∑ m ∈ Finset.range N, q ^ m := by
          rw [Finset.mul_sum]; refine Finset.sum_bij (fun m _ => m - 1) (fun m hm => Finset.mem_range.2 (by have := Finset.mem_Ico.1 hm; omega))
            (fun m₁ hm₁ m₂ hm₂ h => by have := Finset.mem_Ico.1 hm₁; have := Finset.mem_Ico.1 hm₂; omega)
            (fun m hm => ⟨m + 1, Finset.mem_Ico.2 ⟨by omega, by have := Finset.mem_range.1 hm; omega⟩, by omega⟩)
            (fun m hm => by have := (Finset.mem_Ico.1 hm).1; rw [← pow_succ', Nat.sub_add_cancel this])
        rw [hshift, ← tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith)]
        exact mul_le_mul_of_nonneg_left (hgeom.sum_le_tsum (Finset.range N) fun _ _ => pow_nonneg (Real.exp_pos _).le _) (Real.exp_pos _).le
      linarith
    have hq2 : q * (1 - q)⁻¹ ≤ 2 := by rw [mul_inv_le_iff₀ (by linarith)]; linarith
    linarith
  have hsum3D : ∑ n ∈ S, 2 * Real.exp (-ω n) < 1 / 80 := by
    let T0 := S.image fun n => n 0; let T1 := S.image fun n => n 1; let T2 := S.image fun n => n 2
    have hsub : S ⊆ (T0 ×ˢ (T1 ×ˢ T2)).image fun t => ![t.1, t.2.1, t.2.2] := fun n hn =>
      Finset.mem_image.2 ⟨(n 0, n 1, n 2), Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hn, Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hn, Finset.mem_image_of_mem _ hn⟩⟩, funext fun j => by fin_cases j <;> rfl⟩
    have hbound : ∑ n ∈ S, 2 * Real.exp (-ω n) ≤ 250 * Real.exp (-(9 / 10 : ℝ) * M) := by
      have hle1 : ∑ n ∈ S, 2 * Real.exp (-ω n) ≤ ∑ n ∈ S, 2 * Real.exp (-(9 / 10 : ℝ) * M) * (Real.exp (-(1 / 2 : ℝ) * |(n 0 : ℝ)|) * Real.exp (-(1 / 2 : ℝ) * |(n 1 : ℝ)|) * Real.exp (-(1 / 2 : ℝ) * |(n 2 : ℝ)|)) :=
        Finset.sum_le_sum fun n _ => by
          have hex : Real.exp (-ω n) ≤ Real.exp (-((9 / 10 : ℝ) * M + (1 / 2 : ℝ) * ∑ j : Fin 3, |(n j : ℝ)|)) := Real.exp_le_exp.2 (neg_le_neg (hlin n))
          rw [show -((9 / 10 : ℝ) * M + (1 / 2 : ℝ) * ∑ j : Fin 3, |(n j : ℝ)|) = (-(9 / 10 : ℝ) * M) + (-(1 / 2 : ℝ) * |(n 0 : ℝ)| + -(1 / 2 : ℝ) * |(n 1 : ℝ)| + -(1 / 2 : ℝ) * |(n 2 : ℝ)|) by simp [Fin.sum_univ_three]; ring,
            Real.exp_add, Real.exp_add, Real.exp_add] at hex; linarith
      refine hle1.trans ?_; rw [← Finset.mul_sum]
      have hle2 : ∑ n ∈ S, (Real.exp (-(1 / 2 : ℝ) * |(n 0 : ℝ)|) * Real.exp (-(1 / 2 : ℝ) * |(n 1 : ℝ)|) * Real.exp (-(1 / 2 : ℝ) * |(n 2 : ℝ)|)) ≤ 125 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
        rw [Finset.sum_image (fun a _ b _ h => by
          have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
          simp at h0 h1 h2; exact Prod.ext h0 (Prod.ext h1 h2))]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        rw [Finset.sum_product]; simp_rw [Finset.sum_product, mul_assoc, ← Finset.mul_sum]
        have s0 := hsum1D T0; have s1 := hsum1D T1; have s2 := hsum1D T2
        have hnn : ∀ T : Finset ℤ, 0 ≤ ∑ k ∈ T, Real.exp (-(1 / 2 : ℝ) * |(k : ℝ)|) := fun T => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
        calc ∑ a ∈ T0, Real.exp (-(1 / 2 : ℝ) * |(a : ℝ)|) * ∑ b ∈ T1, Real.exp (-(1 / 2 : ℝ) * |(b : ℝ)|) * ∑ c ∈ T2, Real.exp (-(1 / 2 : ℝ) * |(c : ℝ)|)
            = (∑ a ∈ T0, Real.exp (-(1 / 2 : ℝ) * |(a : ℝ)|)) * ((∑ b ∈ T1, Real.exp (-(1 / 2 : ℝ) * |(b : ℝ)|)) * (∑ c ∈ T2, Real.exp (-(1 / 2 : ℝ) * |(c : ℝ)|))) := by rw [← Finset.sum_mul, ← Finset.sum_mul]
          _ ≤ 5 * (5 * 5) := mul_le_mul s0 (mul_le_mul s1 s2 (hnn T2) (by norm_num)) (mul_nonneg (hnn T1) (hnn T2)) (by norm_num)
          _ = 125 := by norm_num
      calc 2 * Real.exp (-(9 / 10 : ℝ) * M) * ∑ n ∈ S, _ ≤ 2 * Real.exp (-(9 / 10 : ℝ) * M) * 125 := mul_le_mul_of_nonneg_left hle2 (by positivity)
        _ = 250 * Real.exp (-(9 / 10 : ℝ) * M) := by ring
    have hexp_lt : Real.exp (-(9 / 10 : ℝ) * M) < 1 / 20000 := by
      have h10 : Real.exp (-(9 / 10 : ℝ) * M) ≤ Real.exp (-10 : ℝ) := Real.exp_le_exp.2 (by linarith)
      have he1 : (27 / 10 : ℝ) < Real.exp 1 := by
        have := Real.sum_le_exp_of_nonneg zero_le_one 5; simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
      have he10 : (20000 : ℝ) < Real.exp 10 := by
        have hpow : (27 / 10 : ℝ) ^ 10 < Real.exp 1 ^ 10 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at hpow; simp only [Nat.cast_ofNat, mul_one] at hpow; linarith [show (20000 : ℝ) < (27 / 10 : ℝ) ^ 10 by norm_num]
      calc Real.exp (-(9 / 10 : ℝ) * M) ≤ Real.exp (-10 : ℝ) := h10
        _ = (Real.exp 10)⁻¹ := Real.exp_neg 10
        _ < 1 / 20000 := by rw [one_div]; exact inv_strictAnti₀ (by norm_num) he10
    linarith
  have hprod : 1 - ∑ n ∈ S, 2 * Real.exp (-ω n) ≤ ∏ n ∈ S, Real.tanh (ω n / 2) := by
    have ha1 : ∀ n ∈ S, 2 * Real.exp (-ω n) ≤ 1 := fun n _ => by
      have h12 : (12 : ℝ) ≤ ω n := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12)]; exact Real.sqrt_le_sqrt (by nlinarith [Finset.sum_nonneg (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => sq_nonneg (n j : ℝ))])
      have he : 2 ≤ Real.exp 12 := by have := Real.add_one_le_exp (12 : ℝ); linarith
      have hmul := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h12)) (by norm_num : (0 : ℝ) ≤ 2)
      rw [Real.exp_neg 12] at hmul; exact hmul.trans (by rw [mul_inv_le_iff₀ (Real.exp_pos 12)]; linarith)
    exact (prod_one_sub_ge S (fun _ _ => by positivity) ha1).trans (Finset.prod_le_prod (fun n hn => by linarith [ha1 n hn]) fun n _ => h1 n)
  linarith
end YMCentre.Unrestricted
