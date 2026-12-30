import Vendor.Whole.Dec29.FractalFabric.Least

/-!
# The curl of a cheapest clog is spread over the block

Tom, 2026-12-29: "Reach π² / Try to prove the cheapest clog tends to π² as the block thickens", and "at one point it won't be smooth anymore at bedrock".

The least cost can only rise when a block is cut finer, and it stays under a bound; so from some size `K` on it hardly rises. Then a cheapest field on a finer block cannot hold much of its cost in a cube smaller than one arc of `K` (`cube_small`), and by `least_smooth` and `tame` the fourth powers of its curl sum to at most `C/L⁴`.

* **`calm`**. The bound is about steps: it says nothing below the size where it starts, and on a few steps a clog is a few flips.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClogLimit

open Finset

/-- The bound on the cost in one small cube. -/
def eps : ℝ := 1 / (360 * 2592)

section cube

variable {L : ℕ} [NeZero L]

lemma spot_at {R : ℕ} (y : Fin 4 → Fin R) (k : Fin 4) : spot (stp (2 * L)) y k = ((y k : ℕ) : ZMod (2 * L)) := by
  unfold spot
  rw [Finset.sum_apply]
  simp only [nstp]
  simp

lemma spot_val {R : ℕ} (hR : R ≤ L) (y : Fin 4 → Fin R) (k : Fin 4) : (spot (stp (2 * L)) y k).val = y k := by
  have := (y k).2
  rw [spot_at, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := NeZero.pos L; omega)]

lemma spot_inj {R : ℕ} (hR : R ≤ L) : Function.Injective fun y : Fin 4 → Fin R => spot (stp (2 * L)) y := fun a b h => by
  funext k
  have := congrArg (fun x : Site (2 * L) => (x k).val) h
  simp only [spot_val hR] at this
  exact Fin.ext this

lemma cube_le_in {R : ℕ} (hR : R ≤ L) (U : Site (2 * L) → Fin 4 → Q) (z : Site (2 * L)) : ∑ y : Fin 4 → Fin R, size (stp (2 * L)) U (z + spot (stp (2 * L)) y) ^ 2 ≤ enIn R z U := by
  have hi : Function.Injective fun y : Fin 4 → Fin R => z + spot (stp (2 * L)) y := fun a b h => spot_inj hR (add_left_cancel h)
  unfold enIn
  rw [← sum_image (s := univ) (g := fun y : Fin 4 → Fin R => z + spot (stp (2 * L)) y) (f := fun x => size (stp (2 * L)) U x ^ 2) fun a _ b _ h => hi h, ← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => sq_nonneg _
  obtain ⟨y, _, rfl⟩ := mem_image.1 hx
  refine mem_filter.2 ⟨mem_univ _, fun k => ?_⟩
  rw [Pi.add_apply, add_sub_cancel_left, spot_val hR]; exact (y k).2

lemma size_le_in {R : ℕ} (hR : 0 < R) (U : Site (2 * L) → Fin 4 → Q) (z : Site (2 * L)) : size (stp (2 * L)) U z ^ 2 ≤ enIn R z U := by
  have h := single_le_sum (f := fun x => if InCube R z x then size (stp (2 * L)) U x ^ 2 else 0) (fun x _ => by split_ifs <;> positivity) (mem_univ z)
  have hz : InCube R z z := fun i => by rw [sub_self, ZMod.val_zero]; exact hR
  simpa [enIn, hz] using h

lemma in_le (R : ℕ) (U : Site (2 * L) → Fin 4 → Q) (z : Site (2 * L)) : enIn R z U ≤ en (stp (2 * L)) U := by
  rw [← sum_size]; exact sum_le_sum fun x _ => by split_ifs <;> first | exact le_rfl | positivity

lemma in_nonneg (R : ℕ) (U : Site (2 * L) → Fin 4 → Q) (z : Site (2 * L)) : 0 ≤ enIn R z U := sum_nonneg fun x _ => by split_ifs <;> positivity

end cube

/-! ## The arithmetic of the choice -/

lemma choice {S s a η κ t r m : ℝ} (hS : 1 ≤ S) (hs : s ≤ S) (ha : 0 ≤ a) (has : a ≤ s) (hη : 0 < η) (hη1 : η ≤ 1) (hκ : κ = η / (8 * S)) (ht0 : 0 ≤ t) (ht : t ≤ η / (240 * S)) (hr : r ^ 2 ≤ κ * η / (32 * S))
    (hm : s - η / 4 < m) (h : m ≤ (1 + κ) * ((1 + t) ^ 4 * (s - a)) + (1 + 1 / κ) * ((1 + t) ^ 2 * r ^ 2 * a)) : a ≤ η := by
  have hS0 : 0 < S := by linarith
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one (by positivity)]; linarith
  have hκS : κ * S = η / 8 := by rw [hκ]; field_simp
  have ht1 : t ≤ 1 := ht.trans (by rw [div_le_one (by positivity)]; linarith)
  have htS : t * S ≤ η / 240 := by
    calc t * S ≤ η / (240 * S) * S := by gcongr
      _ = η / 240 := by field_simp
  have h4 : (1 + t) ^ 4 ≤ 1 + 15 * t := by nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht1), mul_nonneg (mul_nonneg ht0 ht0) (sub_nonneg.2 ht1), mul_nonneg (mul_nonneg (mul_nonneg ht0 ht0) ht0) (sub_nonneg.2 ht1)]
  have h5 : (1 + κ) * (1 + t) ^ 4 ≤ 1 + (κ + 30 * t) := by
    calc (1 + κ) * (1 + t) ^ 4 ≤ (1 + κ) * (1 + 15 * t) := by gcongr
      _ ≤ _ := by nlinarith
  have h6 : (1 + κ) * ((1 + t) ^ 4 * (s - a)) ≤ s - a + η / 4 := by
    calc (1 + κ) * ((1 + t) ^ 4 * (s - a)) = (1 + κ) * (1 + t) ^ 4 * (s - a) := by ring
      _ ≤ (1 + (κ + 30 * t)) * (s - a) := mul_le_mul_of_nonneg_right h5 (by linarith)
      _ = s - a + (κ + 30 * t) * (s - a) := by ring
      _ ≤ s - a + (κ + 30 * t) * S := by gcongr; linarith
      _ ≤ _ := by nlinarith
  have h7 : (1 + 1 / κ) * ((1 + t) ^ 2 * r ^ 2 * a) ≤ η / 4 := by
    have k1 : 1 + 1 / κ ≤ 2 / κ := by rw [show (2 : ℝ) / κ = 1 / κ + 1 / κ by ring]; gcongr; rw [le_div_iff₀ hκ0]; linarith
    have k2 : (1 + t) ^ 2 ≤ 4 := by nlinarith
    calc _ ≤ 2 / κ * (4 * (κ * η / (32 * S)) * S) := by gcongr; linarith
      _ = _ := by field_simp; norm_num
  linarith

/-- **A cheapest field on a large block is calm.** -/
theorem calm {S : ℝ} (hS1 : 1 ≤ S) (hS : ∀ (L : ℕ) [NeZero L], low L ≤ S) (hne : ∀ (L : ℕ) [NeZero L], (kin L).Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ U ∈ kin L, en (stp (2 * L)) U = low L →
      (∀ x, size (stp (2 * L)) U x ≤ 1 / 2) ∧ ∑ x, size (stp (2 * L)) U x ^ 4 ≤ C / (L : ℝ) ^ 4 := by
  have hS0 : 0 < S := by linarith
  set η : ℝ := eps ^ 2 with hη
  have hη0 : 0 < η := by rw [hη]; unfold eps; positivity
  have hη1 : η ≤ 1 := by rw [hη]; unfold eps; norm_num
  set f : ℕ → ℝ := fun n => low (n + 1) with hf
  have hb : BddAbove (Set.range f) := ⟨S, by rintro _ ⟨n, rfl⟩; exact hS (n + 1)⟩
  set s := sSup (Set.range f) with hs
  have hsS : s ≤ S := csSup_le (Set.range_nonempty f) (by rintro _ ⟨n, rfl⟩; exact hS (n + 1))
  have hlow : ∀ (L : ℕ) [NeZero L], low L ≤ s := fun L _ => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
    exact le_csSup hb ⟨n, rfl⟩
  obtain ⟨_, ⟨n0, rfl⟩, hK0⟩ := exists_lt_of_lt_csSup (Set.range_nonempty f) (show s - η / 4 < sSup (Set.range f) by linarith)
  set K := n0 + 1 with hK
  have hKpos : 0 < K := Nat.succ_pos _
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  set κ : ℝ := η / (8 * S) with hκ
  have hκ0 : 0 < κ := by positivity
  set M : ℝ := 32 * S / (κ * η) with hM
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one (by positivity)]; linarith
  have hM1 : 1 ≤ M := by rw [hM, le_div_iff₀ (by positivity)]; nlinarith
  set n : ℕ := ⌈K * M⌉₊ with hn
  have hnM : K * M ≤ n := Nat.le_ceil _
  have hnr : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnM
  have hnpos : 0 < n := by exact_mod_cast hnr
  refine ⟨1600 * S ^ 2 * (n : ℝ) ^ 4, by positivity, max (max K n) ⌈K * (240 * S / η)⌉₊, lt_of_lt_of_le hKpos ((le_max_left _ _).trans (le_max_left _ _)), fun L _ hL U hUk hUe => ?_⟩
  have hLpos : 0 < L := NeZero.pos L
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hKL : K ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hnL : n ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have htL : (K : ℝ) * (240 * S / η) ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL)
  obtain ⟨w, w', hC⟩ := hUk
  set R := L / n with hR
  have hR0 : 0 < R := Nat.div_pos hnL hnpos
  have hRL : R ≤ L := Nat.div_le_self _ _
  have hRn : (R : ℝ) ≤ L / n := Nat.cast_div_le
  have hin : ∀ z, enIn R z U ≤ η := fun z => by
    refine choice (S := S) (s := s) (κ := κ) (t := K / L) (r := K * R / L) (m := low K) hS1 hsS (in_nonneg R U z) ((in_le R U z).trans (hUe.le.trans (hlow L))) hη0 hη1 hκ (by positivity) ?_ ?_ hK0 ?_
    · rw [div_le_div_iff₀ hLr (by positivity)]
      calc (K : ℝ) * (240 * S) = K * (240 * S / η) * η := by field_simp
        _ ≤ L * η := by gcongr
        _ = η * L := mul_comm _ _
    · have h1 : (K : ℝ) * R / L ≤ 1 / M := by
        rw [div_le_div_iff₀ hLr (by positivity), one_mul]
        calc (K : ℝ) * R * M = K * M * R := by ring
          _ ≤ n * (L / n) := by gcongr
          _ = L := by field_simp
      calc (K * R / L : ℝ) ^ 2 ≤ (1 / M) ^ 2 := by gcongr
        _ = 1 / M * (1 / M) := sq _
        _ ≤ 1 * (1 / M) := by gcongr; rw [div_le_one (by positivity)]; exact hM1
        _ = κ * η / (32 * S) := by rw [hM]; field_simp
    · have h := spread (K := K) hC.unit hLpos hKpos hKL hκ0 R z (m := low K) fun o => low_le ⟨_, _, hC.coarse hLpos hKpos o⟩
      refine h.trans ?_
      have h2 : en (stp (2 * L)) U - enIn R z U ≤ s - enIn R z U := by rw [hUe]; linarith [hlow L]
      gcongr
  have he0 : 0 ≤ eps := by unfold eps; positivity
  have hsz : ∀ x, size (stp (2 * L)) U x ≤ eps := fun x => (pow_le_pow_iff_left₀ (size_nonneg _ _ _) he0 two_ne_zero).1 ((size_le_in hR0 U x).trans (hin x))
  have hhalf : ∀ x, size (stp (2 * L)) U x ≤ 1 / 2 := fun x => (hsz x).trans (by unfold eps; norm_num)
  have hc : ∀ μ ν x, ‖curl (stp (2 * L)) U μ ν x‖ ≤ 1 / 2 := fun μ ν x => (curl_le_size _ U μ ν x).trans (hhalf x)
  refine ⟨hhalf, ?_⟩
  have h := tame (stp (2 * L)) (u := size (stp (2 * L)) U) (fun x => size_nonneg _ _ _) hR0 (spot_inj hRL) (C := 2592) (ε := eps) (by norm_num) he0 (by unfold eps; norm_num)
    (fun ρ => least_smooth (stp (2 * L)) hC.unit hc ρ (by rw [hUe]; exact low_le ⟨w, w', hC.mid hc ρ⟩)) fun z => (cube_le_in hRL U z).trans (hin z)
  refine h.trans ?_
  rw [sum_size, hUe]
  have hR2 : (L : ℝ) / (2 * n) ≤ R := by
    have h1 : L < n * (R + 1) := by rw [hR]; exact Nat.lt_mul_div_succ L hnpos
    have h2 : (L : ℝ) < n * (R + 1) := by exact_mod_cast h1
    have h3 : (1 : ℝ) ≤ R := by exact_mod_cast hR0
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR0
  have hl2 : low L ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ low_nonneg (hS L) 2
  calc 100 * low L ^ 2 / (R : ℝ) ^ 4 ≤ 100 * S ^ 2 / ((L : ℝ) / (2 * n)) ^ 4 := by gcongr
    _ = _ := by field_simp; norm_num

end RH.ClogLimit

end

#print axioms RH.ClogLimit.calm
