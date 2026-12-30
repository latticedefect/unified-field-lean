import Vendor.Whole.Dec29.FractalFabric.ClogLimit
import Vendor.Whole.Dec29.DiracHands.Hands

/-!
# The cheapest clog has one hand, up to an error that goes to zero

Tom, 2026-12-29: "Yes, one-handed".

* **`cut_charge`**: the steps of `RH.ClogLimit.cut_bound`, with the charge in place of the cost: a calm field with two crossed units, read
  slice by slice from a good cut, is a field of unit links that costs half the field, and its charge is at least `16π² − (bigK/4) Λ`.
* **`cheapest_one_hand`**: for every `ε > 0`, on every block from some size on, the cheapest field with two crossed units on the double of
  the block (it costs at most `64π²`, `RH.ClogLimit.low_lift`, `clog_ceiling`), read from a good cut, has the defect of one of its two
  hands at most `ε` (`RH.DiracHands.hand_min_le`): its cost `en/2 ≤ 16π²` against a charge at least `16π² − ε`.

So the clog that sets the price `π²` lives in one hand of the Dirac spinor's group in the limit: by `RH.DiracHands.face_of_hand`, each
face's curl is its crossed face's, carried round the corner, up to `ε` in total.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ClogLimit

open Finset Real

section bound

variable {L : ℕ} [NeZero L] {w w' : ZMod L} {U : Site (2 * L) → Fin 4 → Q}

/-- **The charge of a calm field with two crossed units, read slice by slice from a good cut**: its links are units, it costs half
the field, and its charge is at least `16π²` less a small term. The steps of `cut_bound`, with the charge in place of the cost. -/
theorem cut_charge (h : Crossed L w w' U) (hL2 : 2 ≤ L) {S C : ℝ} (hS1 : 0 ≤ S) (hS : en (stp (2 * L)) U ≤ S) (hC : 1 ≤ C) (h4 : ∑ x, size (stp (2 * L)) U x ^ 4 ≤ C / (L : ℝ) ^ 4) (hΛ : root4 C L ≤ 1 / 1500) :
    ∃ t₀ : ZMod (2 * L), (∀ (z : (Fin 3 → ZMod (2 * L)) × ZMod L) (μ : Fin 4), ‖fld (pth U t₀) (bak U t₀ L) z μ‖ = 1) ∧
      en (stT (st3 (2 * L)) L) (fld (pth U t₀) (bak U t₀ L)) = en (stp (2 * L)) U / 2 ∧
      16 * π ^ 2 - bigK S C / 4 * root4 C L ≤ |charge (stT (st3 (2 * L)) L) (fld (pth U t₀) (bak U t₀ L))| := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  obtain ⟨t₀, G⟩ := good_cut h hS (by linarith) h4
  set Λ := root4 C L with hΛd
  set lam := seen U t₀ with hlam
  set c := pth U t₀ with hc
  set P := bak U t₀ L with hP
  set s := st3 (2 * L) with hs
  have hl : Loop s L c P lam Λ := pth_loop h t₀ G.small
  have hd : Deck w (c 0) P := pth_deck h t₀
  have l0 := hl.lam_nonneg s
  have Λ0 : 0 ≤ Λ := Real.sqrt_nonneg _
  have iL : 1 / (L : ℝ) ≤ Λ := by
    refine le_root4 (by linarith) (by positivity) ?_
    calc (1 / (L : ℝ)) ^ 4 ≤ (1 / (L : ℝ)) ^ 1 := pow_le_pow_of_le_one (by positivity) (by rw [div_le_one hL]; exact hL1) (by norm_num)
      _ = 1 / L := pow_one _
      _ ≤ C / L := by gcongr
  -- the first slice
  have cz : ∀ i j x, ‖curl s (c 0) i j x‖ = ‖curl (stp (2 * L)) U i.castSucc j.castSucc (put x t₀)‖ := fun i j x => by
    have := pth_curl h t₀ 0 i j x; rwa [Nat.cast_zero, add_zero] at this
  have f1 : ∀ x, first s c x ≤ size (stp (2 * L)) U (put x t₀) ^ 2 := fun x => by unfold first; simp only [cz]; exact slice_le _
  have F1 : ∑ x, first s c x ≤ 3 * S / (2 * L) := by
    have n1 : 0 ≤ ∑ x, size (stp (2 * L)) U (put x (t₀ - 1)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have n2 : 0 ≤ ∑ x, size (stp (2 * L)) U (put x (t₀ - 2)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith [sum_le_sum fun x (_ : x ∈ univ) => f1 x, G.one]
  obtain ⟨w4, w2⟩ := wide_pow (L := L) l0
  have W4 : ∑ x, wide s lam x ^ 4 ≤ 256 * (C / L) := w4.trans (mul_le_mul_of_nonneg_left G.four (by norm_num))
  have W2 : ∑ x, wide s lam x ^ 2 ≤ 8 * L * S := (w2.trans (mul_le_mul_of_nonneg_left G.two (by norm_num))).trans_eq (by ring)
  have rest : ∑ x, (first s c x + wide s lam x ^ 4 + wide s lam x ^ 2 / (L : ℝ) ^ 2) ≤ (19 * S / 2 + 256 * C) / L := by
    rw [sum_add_distrib, sum_add_distrib, ← sum_div]
    have e1 : (∑ x, wide s lam x ^ 2) / (L : ℝ) ^ 2 ≤ 8 * S / L := by
      calc _ ≤ 8 * L * S / (L : ℝ) ^ 2 := by gcongr
        _ = _ := by field_simp
    calc _ ≤ 3 * S / (2 * L) + 256 * (C / L) + 8 * S / L := add_le_add (add_le_add F1 W4) e1
      _ = _ := by field_simp; ring
  -- the cost of the path
  have sz : ∀ z : (Fin 3 → ZMod (2 * L)) × ZMod L, size (stT s L) (fld c P) z ^ 2 = size (stp (2 * L)) U (put z.1 (t₀ + (z.2.val : ZMod (2 * L)))) ^ 2 := pth_size h t₀ G.small
  have costP : ∑ z : (Fin 3 → ZMod (2 * L)) × ZMod L, size (stT s L) (fld c P) z ^ 2 = en (stp (2 * L)) U / 2 := by
    simp only [sz]
    rw [Fintype.sum_prod_type]
    have : ∀ x, ∑ t : ZMod L, size (stp (2 * L)) U (put x (t₀ + (t.val : ZMod (2 * L)))) ^ 2 = (∑ t, size (stp (2 * L)) U (put x t) ^ 2) / 2 := fun x => by
      rw [sum_val fun i => size (stp (2 * L)) U (put x (t₀ + (i : ZMod (2 * L)))) ^ 2, half_circle (g := fun t => size (stp (2 * L)) U (put x t) ^ 2) (fun t => by simp only [size_half h]) t₀]; ring
    simp only [this]
    rw [← sum_div, ← put_sum fun y => size (stp (2 * L)) U y ^ 2, sum_size]
  have flat : ∀ F : (Fin 3 → ZMod (2 * L)) → ℝ, ∑ z : (Fin 3 → ZMod (2 * L)) × ZMod L, F z.1 = L * ∑ x, F x := fun F => by
    rw [Fintype.sum_prod_type]; simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; rw [mul_sum]
  have R1 : ∑ z : (Fin 3 → ZMod (2 * L)) × ZMod L, reg s 300000 c P lam z ≤ 3 * S / 2 + 27 * 300000 ^ 2 * (19 * S / 2 + 256 * C) := by
    unfold reg
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, costP, flat fun x => first s c x + wide s lam x ^ 4 + wide s lam x ^ 2 / (L : ℝ) ^ 2]
    have e1 : (L : ℝ) * ∑ x, (first s c x + wide s lam x ^ 4 + wide s lam x ^ 2 / (L : ℝ) ^ 2) ≤ 19 * S / 2 + 256 * C := by
      calc _ ≤ (L : ℝ) * ((19 * S / 2 + 256 * C) / L) := mul_le_mul_of_nonneg_left rest hL.le
        _ = _ := by field_simp
    linarith
  -- the three slices at the cut
  have v1 : ((-1 : ZMod L)).val = L - 1 := by
    have : (-1 : ZMod L) = ((L - 1 : ℕ) : ZMod L) := by rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have v2 : ((-2 : ZMod L)).val = L - 2 := by
    have : (-2 : ZMod L) = ((L - 2 : ℕ) : ZMod L) := by rw [Nat.cast_sub hL2, ZMod.natCast_self]; simp
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have R2 : seam (L := L) (reg s 300000 c P lam) ≤ (9 * S / 2 + 81 * 300000 ^ 2 * (19 * S / 2 + 256 * C)) / L := by
    have e0 : ∀ x, size (stT s L) (fld c P) (x, 0) ^ 2 = size (stp (2 * L)) U (put x t₀) ^ 2 := fun x => by rw [sz]; simp
    have e1 : ∀ x, size (stT s L) (fld c P) (x, -1) ^ 2 = size (stp (2 * L)) U (put x (t₀ - 1)) ^ 2 := fun x => by
      rw [sz, ← size_half h x (t₀ - 1)]; congr 3
      show t₀ + (((-1 : ZMod L)).val : ZMod (2 * L)) = _; rw [v1, Nat.cast_sub (by omega)]; push_cast; ring
    have e2 : ∀ x, size (stT s L) (fld c P) (x, -2) ^ 2 = size (stp (2 * L)) U (put x (t₀ - 2)) ^ 2 := fun x => by
      rw [sz, ← size_half h x (t₀ - 2)]; congr 3
      show t₀ + (((-2 : ZMod L)).val : ZMod (2 * L)) = _; rw [v2, Nat.cast_sub hL2]; push_cast; ring
    have each : ∀ τ : ZMod L, ∑ x, reg s 300000 c P lam (x, τ) = 3 * ∑ x, size (stT s L) (fld c P) (x, τ) ^ 2 + 27 * 300000 ^ 2 * ∑ x, (first s c x + wide s lam x ^ 4 + wide s lam x ^ 2 / (L : ℝ) ^ 2) := fun τ => by
      unfold reg; rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    unfold seam
    rw [each, each, each]
    simp only [e0, e1, e2]
    calc _ = 3 * (∑ x, size (stp (2 * L)) U (put x t₀) ^ 2 + ∑ x, size (stp (2 * L)) U (put x (t₀ - 1)) ^ 2 + ∑ x, size (stp (2 * L)) U (put x (t₀ - 2)) ^ 2) + 81 * 300000 ^ 2 * ∑ x, (first s c x + wide s lam x ^ 4 + wide s lam x ^ 2 / (L : ℝ) ^ 2) := by ring
      _ ≤ 3 * (3 * S / (2 * L)) + 81 * 300000 ^ 2 * ((19 * S / 2 + 256 * C) / L) := add_le_add (mul_le_mul_of_nonneg_left G.one (by norm_num)) (mul_le_mul_of_nonneg_left rest (by norm_num))
      _ = _ := by field_simp; ring
  -- the straight slice
  have gΛ : ∀ y, size (stp (2 * L)) U y ≤ Λ := fun y => by
    refine le_root4 (by linarith) (size_nonneg _ _ _) (((single_le_sum (f := fun y => size (stp (2 * L)) U y ^ 4) (fun y _ => pow_nonneg (size_nonneg _ _ _) 4) (mem_univ y)).trans h4).trans ?_)
    refine div_le_div_of_nonneg_left (by linarith) hL ?_
    calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have wΛ : ∀ x, wide s lam x ≤ 4 * Λ := fun x => by
    unfold wide; rw [Fin.sum_univ_three]
    linarith [hl.small x, hl.small (x + s 0), hl.small (x + s 1), hl.small (x + s 2)]
  have sc : ∀ i j x, ‖curl s (str s (c 0) P) i j x‖ ≤ 12 * Λ := fun i j x => by
    have q1 := str_curl s hl hΛ i j x
    have q2 : ‖curl s (c 0) i j x‖ ≤ Λ := by rw [cz]; exact (curl_le_size _ U _ _ _).trans (gΛ _)
    have q3 : wide s lam x ^ 2 ≤ (4 * Λ) ^ 2 := pow_le_pow_left₀ (wide_nonneg s l0 x) (wΛ x) 2
    nlinarith
  have R3 : allb (L := L) c P ≤ 915 * S + 1887436800 * C := by
    unfold allb
    rw [flat fun x => ∑ a, ∑ b, bndy c P x a b ^ 2]
    have q : ∀ x, ∑ a, ∑ b, bndy c P x a b ^ 2 ≤ 512 * first s c x + 7372800 * wide s lam x ^ 4 + 294 * (lam x ^ 2 / (L : ℝ) ^ 2) := fun x => by
      have e1 : ∑ a, ∑ b, bndy c P x a b ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, (2 * ‖curl s (str s (c 0) P) i j x‖) ^ 2 + 2 * ∑ i : Fin 3, (|fall s P x i| / L) ^ 2 := by
        rw [Fin.sum_univ_castSucc (n := 3)]
        simp only [Fin.sum_univ_castSucc (n := 3) (f := fun b => bndy c P x _ b ^ 2)]
        unfold bndy
        simp only [Fin.snoc_castSucc, Fin.snoc_last, sum_add_distrib]
        ring
      rw [e1]
      have e2 : ∀ i j : Fin 3, (2 * ‖curl s (str s (c 0) P) i j x‖) ^ 2 ≤ 512 * ‖curl s (c 0) i j x‖ ^ 2 + 819200 * wide s lam x ^ 4 := fun i j => by
        have q1 := str_curl s hl hΛ i j x
        have q2 : ‖curl s (str s (c 0) P) i j x‖ ^ 2 ≤ (8 * ‖curl s (c 0) i j x‖ + 320 * wide s lam x ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) q1 2
        nlinarith [sq_nonneg (8 * ‖curl s (c 0) i j x‖ - 320 * wide s lam x ^ 2)]
      have e3 : ∀ i : Fin 3, (|fall s P x i| / L) ^ 2 ≤ 49 * (lam x ^ 2 / (L : ℝ) ^ 2) := fun i => by
        rw [div_pow]
        have q1 : |fall s P x i| ^ 2 ≤ (7 * lam x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (fall_le s hl x i) 2
        calc _ ≤ (7 * lam x) ^ 2 / (L : ℝ) ^ 2 := by gcongr
          _ = _ := by ring
      have t1 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 3))) => sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin 3))) => e2 i j
      have t2 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 3))) => e3 i
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at t1 t2
      have t3 : ∑ i, ∑ j, ‖curl s (c 0) i j x‖ ^ 2 = first s c x := rfl
      rw [t3] at t1
      push_cast at t1 t2
      linarith
    have q1 := sum_le_sum fun x (_ : x ∈ univ) => q x
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← sum_div] at q1
    have q2 : (∑ x, lam x ^ 2) / (L : ℝ) ^ 2 ≤ S / (2 * L) := by
      calc _ ≤ L * S / 2 / (L : ℝ) ^ 2 := by gcongr; exact G.two
        _ = _ := by field_simp
    calc _ ≤ (L : ℝ) * (512 * (3 * S / (2 * L)) + 7372800 * (256 * (C / L)) + 294 * (S / (2 * L))) := mul_le_mul_of_nonneg_left (q1.trans (by gcongr)) hL.le
      _ = _ := by field_simp; ring
  have t1 := loop_charge s hl hΛ
  have t2 := tally hl hΛ hd (ς := 12 * Λ) (by linarith) sc (by linarith)
  have hu : ∀ (z : (Fin 3 → ZMod (2 * L)) × ZMod L) (μ : Fin 4), ‖fld c P z μ‖ = 1 := fun z μ => by
    cases μ using Fin.lastCases with
    | last => rw [fld_time]; split_ifs; exacts [hl.pu _, norm_one]
    | cast k => rw [fld_space]; exact hl.cu _ _ _
  have hen : en (stT s L) (fld c P) = en (stp (2 * L)) U / 2 := by rw [← sum_size, costP]
  have t4 : |charge (stT s L) (wfl c P)| ≤ |charge (stT s L) (fld c P)| + |charge (stT s L) (wfl c P) - charge (stT s L) (fld c P)| := by
    have := abs_add_le (charge (stT s L) (fld c P)) (charge (stT s L) (wfl c P) - charge (stT s L) (fld c P))
    rwa [add_sub_cancel] at this
  set R₁ := 3 * S / 2 + 27 * 300000 ^ 2 * (19 * S / 2 + 256 * C) with hR₁
  set R₂ := 9 * S / 2 + 81 * 300000 ^ 2 * (19 * S / 2 + 256 * C) with hR₂
  set R₃ := 915 * S + 1887436800 * C with hR₃
  have R₂0 : 0 ≤ R₂ := by positivity
  have u1 : 243 * (540 * Λ) * ∑ z : (Fin 3 → ZMod (2 * L)) × ZMod L, reg s 300000 c P lam z ≤ 243 * (540 * Λ) * R₁ := mul_le_mul_of_nonneg_left R1 (by positivity)
  have u2 : seam (L := L) (reg s 300000 c P lam) ≤ R₂ * Λ := by
    refine R2.trans ?_
    calc R₂ / L = R₂ * (1 / L) := by ring
      _ ≤ R₂ * Λ := mul_le_mul_of_nonneg_left iL R₂0
  have u3 : 11 / 2 * (12 * Λ) * allb (L := L) c P ≤ 11 / 2 * (12 * Λ) * R₃ := mul_le_mul_of_nonneg_left R3 (by positivity)
  have t1' : |charge (stT s L) (wfl c P) - charge (stT s L) (fld c P)| ≤ 10 ^ 6 * (243 * (540 * Λ) * R₁ + 324 * (R₂ * Λ)) := t1.trans (by gcongr)
  have bk : bigK S C = 4 * (66 * R₃ + 10 ^ 6 * (131220 * R₁ + 324 * R₂)) := rfl
  refine ⟨t₀, hu, hen, ?_⟩
  rw [bk]
  linarith

end bound

open RH.Clog in
/-- **The cheapest clog has one hand, up to `ε`.** -/
theorem cheapest_one_hand {ε : ℝ} (hε : 0 < ε) : ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∃ V ∈ kin L, en (stp (2 * L)) V = low L ∧ low L ≤ 64 * π ^ 2 ∧
    ∃ t₀ : ZMod (2 * L), (∀ (z : (Fin 3 → ZMod (2 * L)) × ZMod L) (μ : Fin 4), ‖fld (pth V t₀) (bak V t₀ L) z μ‖ = 1) ∧
      en (stT (st3 (2 * L)) L) (fld (pth V t₀) (bak V t₀ L)) = low L / 2 ∧
      min (RH.DiracHands.hand (stT (st3 (2 * L)) L) 1 (fld (pth V t₀) (bak V t₀ L))) (RH.DiracHands.hand (stT (st3 (2 * L)) L) (-1) (fld (pth V t₀) (bak V t₀ L))) ≤ ε := by
  have hπ : 1 ≤ 64 * π ^ 2 := by nlinarith [pi_gt_three]
  have hS : ∀ (L : ℕ) [NeZero L], low L ≤ 64 * π ^ 2 := fun L _ => (low_lift (both L)).trans (by linarith [clog_ceiling (L := L)])
  obtain ⟨C, hC, L₁, _, hcalm⟩ := calm hπ hS fun L _ => ⟨lift (both L), 0, 0, lift_crossed _⟩
  set C' := max C 1 with hC'
  have t0 : Filter.Tendsto (fun L : ℕ => root4 C' L) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun L : ℕ => C' / (L : ℝ)) Filter.atTop (nhds 0) := tendsto_const_div_atTop_nhds_zero_nat C'
    have h2 := (Real.continuous_sqrt.comp Real.continuous_sqrt).tendsto 0 |>.comp h1
    simpa [root4, Function.comp_def] using h2
  have K0 : 0 < |bigK (64 * π ^ 2) C'| / 4 + 1 := by positivity
  obtain ⟨L₂, h2⟩ := (Filter.eventually_atTop.1 (t0.eventually (gt_mem_nhds (show (0 : ℝ) < min (1 / 1500) (ε / (|bigK (64 * π ^ 2) C'| / 4 + 1)) by positivity))))
  refine ⟨max (max L₁ 2) L₂, fun L _ hL => ?_⟩
  have l1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have l2 : 2 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have r := h2 L ((le_max_right _ _).trans hL)
  have r1 := r.le.trans (min_le_left _ _)
  have r2 := r.le.trans (min_le_right _ _)
  rw [le_div_iff₀ K0] at r2
  obtain ⟨V, ⟨w, w', hV⟩, hVe⟩ := exists_least (L := L) (NeZero.pos L) ⟨lift (both L), 0, 0, lift_crossed _⟩
  have h4 := (hcalm L l1 V ⟨w, w', hV⟩ hVe).2
  obtain ⟨t₀, hu, hen, hq⟩ := cut_charge hV l2 (S := 64 * π ^ 2) (C := C') (by positivity) (hVe.le.trans (hS L)) (le_max_right _ _) (h4.trans (by gcongr; exact le_max_left _ _)) r1
  refine ⟨V, ⟨w, w', hV⟩, hVe, hS L, t₀, hu, by rw [hen, hVe], ?_⟩
  have hm := RH.DiracHands.hand_min_le (stT (st3 (2 * L)) L) hu
  rw [hen, hVe] at hm
  have h6 : bigK (64 * π ^ 2) C' / 4 * root4 C' L ≤ ε := by
    have h7 : 0 ≤ root4 C' L := Real.sqrt_nonneg _
    calc _ ≤ (|bigK (64 * π ^ 2) C'| / 4 + 1) * root4 C' L := mul_le_mul_of_nonneg_right (by linarith [le_abs_self (bigK (64 * π ^ 2) C')]) h7
      _ = root4 C' L * (|bigK (64 * π ^ 2) C'| / 4 + 1) := mul_comm _ _
      _ ≤ _ := r2
  have hl := hS L
  linarith

end RH.ClogLimit

end

#print axioms RH.ClogLimit.cut_charge
#print axioms RH.ClogLimit.cheapest_one_hand
