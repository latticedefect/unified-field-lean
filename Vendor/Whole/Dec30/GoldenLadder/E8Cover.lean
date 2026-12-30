import Vendor.Whole.Nov18.H4Fold.H4Fold

/-!
# Every point of `ℝ⁸` is within `√(3/2)` of `E₈`, in Moxness's coordinates

Tom, 2026-12-30: "Prove the count at every split prime". The count rests on a division with remainder in the icosian ring, and that
rests on how far a point of space can be from `E₈`.

**What the tree had**, used here by name: Moxness's coordinates of the lattice, `toSRE` (twice the coordinates of a vector given in
simple-root coordinates), with `Σ (toSRE v)ₖ² = 4 vᵀE₈v` (`RH.Connect.H4Fold.toSRE_norm`).

* `IsE8Dbl w`: eight whole numbers of one parity with sum divisible by 4, twice a point of `E₈ = D₈ ∪ (D₈ + ½)`.
* **`exists_toSRE`**: every such `w` is `toSRE v` for a lattice vector `v` in simple-root coordinates (the inverse has denominators 2
  and 4, cleared by the parity). `toSRE_injective`, **`shell_finite`**: each shell `vᵀE₈v = c` is finite.
* `abs_round_add`: the distance to the nearest whole number and to the nearest half-integer add to `½`.
* **`e8_cover`**: every `z ∈ ℝ⁸` is within squared distance `3/2` of a point of `E₈`. Round to `ℤ⁸` and to `(ℤ + ½)⁸`, move the worst
  coordinate when the parity is wrong; the two squared distances add to at most `3`.

The true covering radius is `1` (squared); `3/2` is what the division in the icosian ring needs, with room to spare.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GoldenLadder

open RH.Connect.H4Fold CartanMatrix
open scoped Matrix

/-- Twice a point of `E₈` in Moxness's coordinates: eight whole numbers of one parity with sum divisible by 4. -/
def IsE8Dbl (w : Fin 8 → ℤ) : Prop := (∀ j, w j % 2 = w 0 % 2) ∧ (∑ j, w j) % 4 = 0

/-- **Every point of `E₈` is a lattice vector**: `w = toSRE v` with `v` whole. -/
theorem exists_toSRE {w : Fin 8 → ℤ} (hw : IsE8Dbl w) : ∃ v : Fin 8 → ℤ, toSRE v = w := by
  obtain ⟨hp, h4⟩ := hw
  have p1 := hp 1; have p2 := hp 2; have p3 := hp 3; have p4 := hp 4; have p5 := hp 5; have p6 := hp 6; have p7 := hp 7
  rw [Fin.sum_univ_eight] at h4
  refine ⟨![-w 7, (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 - w 6 - 5 * w 7) / 4,
    (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 - 7 * w 7) / 4, (w 0 + w 1 + w 2 + w 3 + w 4 - 5 * w 7) / 2,
    (w 0 + w 1 + w 2 + w 3 - 4 * w 7) / 2, (w 0 + w 1 + w 2 - 3 * w 7) / 2, (w 0 + w 1 - 2 * w 7) / 2, (w 0 - w 7) / 2], ?_⟩
  funext k
  fin_cases k <;> simp [toSRE, srm2, nodeMap, Fin.sum_univ_eight] <;> omega

theorem toSRE_injective : Function.Injective toSRE := by
  intro v v' h
  have e0 := congrFun h 0; have e1 := congrFun h 1; have e2 := congrFun h 2; have e3 := congrFun h 3
  have e4 := congrFun h 4; have e5 := congrFun h 5; have e6 := congrFun h 6; have e7 := congrFun h 7
  simp [toSRE, srm2, nodeMap, Fin.sum_univ_eight] at e0 e1 e2 e3 e4 e5 e6 e7
  funext i
  fin_cases i <;> simp <;> omega

/-- **Each shell of `E₈` is finite.** -/
theorem shell_finite (c : ℤ) : {v : Fin 8 → ℤ | v ⬝ᵥ (E₈ *ᵥ v) = c}.Finite := by
  apply Set.Finite.of_finite_image _ toSRE_injective.injOn
  apply (Set.finite_Icc (fun _ : Fin 8 => -(4 * |c|)) (fun _ => 4 * |c|)).subset
  rintro _ ⟨v, hv, rfl⟩
  have hn := toSRE_norm v
  rw [show v ⬝ᵥ (E₈ *ᵥ v) = c from hv] at hn
  have hk : ∀ k, toSRE v k ^ 2 ≤ 4 * |c| := fun k => by
    have h1 : toSRE v k ^ 2 ≤ ∑ j, toSRE v j ^ 2 :=
      Finset.single_le_sum (f := fun j => toSRE v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)
    linarith [le_abs_self c]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have h1 := Int.le_self_sq (-toSRE v k)
    have h2 := hk k
    rw [neg_sq] at h1
    show -(4 * |c|) ≤ toSRE v k
    linarith
  · have h1 := Int.le_self_sq (toSRE v k)
    have h2 := hk k
    show toSRE v k ≤ 4 * |c|
    linarith

/-- The distance to the nearest whole number and the distance to the nearest half-integer add to `½`. -/
theorem abs_round_add (x : ℝ) : |x - round x| + |x - 1 / 2 - round (x - 1 / 2)| = 1 / 2 := by
  have h1 := abs_sub_round x
  have h2 := abs_sub_round (x - 1 / 2)
  rw [abs_le] at h1 h2
  have e : (x - round x) - (x - 1 / 2 - round (x - 1 / 2)) = 1 / 2 - ((round x - round (x - 1 / 2) : ℤ) : ℝ) := by
    push_cast; ring
  have hk0 : ((round x - round (x - 1 / 2) : ℤ) : ℝ) > -1 := by linarith
  have hk1 : ((round x - round (x - 1 / 2) : ℤ) : ℝ) < 2 := by linarith
  have a : -1 < round x - round (x - 1 / 2) := by exact_mod_cast hk0
  have b : round x - round (x - 1 / 2) < 2 := by exact_mod_cast hk1
  have hk : round x - round (x - 1 / 2) = 0 ∨ round x - round (x - 1 / 2) = 1 := by omega
  rcases hk with h | h <;> rw [h] at e <;> push_cast at e
  · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- **Round to `ℤ + off`, and move the worst coordinate if the parity is wrong**: the squared distance grows by at most
`1 − 2|e_i|`, where `e_i` is the largest rounding error. -/
theorem parity_round (z : Fin 8 → ℝ) (off : ℝ) (i : Fin 8)
    (hi : ∀ j, |z j - off - round (z j - off)| ≤ |z i - off - round (z i - off)|) :
    ∃ c : Fin 8 → ℤ, (∑ j, c j) % 2 = 0 ∧
      ∑ j, (z j - ((c j : ℝ) + off)) ^ 2 ≤
        ∑ j, (z j - off - round (z j - off)) ^ 2 + 1 - 2 * |z i - off - round (z i - off)| := by
  have hb : |z i - off - round (z i - off)| ≤ 1 / 2 := abs_sub_round _
  have split : ∀ g : Fin 8 → ℝ, ∑ j, g j = g i + ∑ j ∈ Finset.univ.erase i, g j :=
    fun g => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  by_cases hpar : (∑ j, round (z j - off)) % 2 = 0
  · refine ⟨fun j => round (z j - off), hpar, ?_⟩
    have e : ∀ j, (z j - (((round (z j - off) : ℤ) : ℝ) + off)) ^ 2 = (z j - off - round (z j - off)) ^ 2 := fun j => by ring
    rw [Finset.sum_congr rfl (fun j _ => e j)]
    linarith
  · set s : ℤ := if 0 ≤ z i - off - round (z i - off) then 1 else -1 with hs
    refine ⟨fun j => round (z j - off) + if j = i then s else 0, ?_, ?_⟩
    · rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      rcases Int.emod_two_eq_zero_or_one (∑ j, round (z j - off)) with h | h
      · exact absurd h hpar
      · rw [hs]; split_ifs <;> omega
    · rw [split, split (fun j => (z j - off - round (z j - off)) ^ 2)]
      have rest : ∑ j ∈ Finset.univ.erase i, (z j - (((round (z j - off) + if j = i then s else 0 : ℤ) : ℝ) + off)) ^ 2 =
          ∑ j ∈ Finset.univ.erase i, (z j - off - round (z j - off)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [if_neg (Finset.ne_of_mem_erase hj)]
        push_cast; ring
      rw [rest]
      simp only [if_true]
      rw [hs]
      split_ifs with h0
      · rw [abs_of_nonneg h0]; push_cast; nlinarith
      · rw [abs_of_neg (not_le.1 h0)]; push_cast; nlinarith

/-- **Every point of `ℝ⁸` is within squared distance `3/2` of `E₈`**, in Moxness's coordinates: `w` is twice the nearby point. -/
theorem e8_cover (z : Fin 8 → ℝ) : ∃ w : Fin 8 → ℤ, IsE8Dbl w ∧ ∑ j, (z j - (w j : ℝ) / 2) ^ 2 ≤ 3 / 2 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |z j - 0 - round (z j - 0)|) Finset.univ_nonempty
  obtain ⟨i', -, hi'⟩ :=
    Finset.exists_max_image Finset.univ (fun j => |z j - 1 / 2 - round (z j - 1 / 2)|) Finset.univ_nonempty
  obtain ⟨c, hc, hdc⟩ := parity_round z 0 i (fun j => hi j (Finset.mem_univ j))
  obtain ⟨c', hc', hdc'⟩ := parity_round z (1 / 2) i' (fun j => hi' j (Finset.mem_univ j))
  simp only [sub_zero, add_zero] at hdc hi
  set m := |z i - round (z i)| with hmdef
  set m' := |z i' - 1 / 2 - round (z i' - 1 / 2)| with hm'def
  set S := ∑ j, |z j - round (z j)| with hSdef
  have hsum : ∀ j, |z j - round (z j)| + |z j - 1 / 2 - round (z j - 1 / 2)| = 1 / 2 := fun j => abs_round_add (z j)
  have hm : m ≤ 1 / 2 := abs_sub_round _
  have hm' : m' ≤ 1 / 2 := abs_sub_round _
  have hm0 : 0 ≤ m := abs_nonneg _
  have hm0' : 0 ≤ m' := abs_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hS4 : S ≤ 4 := by
    have : S ≤ ∑ _j : Fin 8, (1 / 2 : ℝ) := Finset.sum_le_sum (fun j _ => abs_sub_round _)
    norm_num at this; linarith
  have hA : ∑ j, (z j - round (z j)) ^ 2 ≤ m * S := by
    rw [hSdef, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have := hi j (Finset.mem_univ j)
    nlinarith [abs_nonneg (z j - round (z j)), sq_abs (z j - round (z j))]
  have hA' : ∑ j, (z j - 1 / 2 - round (z j - 1 / 2)) ^ 2 ≤ m' * (4 - S) := by
    have e4 : 4 - S = ∑ j, |z j - 1 / 2 - round (z j - 1 / 2)| := by
      have : ∑ j, |z j - 1 / 2 - round (z j - 1 / 2)| = ∑ j, (1 / 2 - |z j - round (z j)|) :=
        Finset.sum_congr rfl (fun j _ => by linarith [hsum j])
      rw [this, Finset.sum_sub_distrib]; simp [hSdef]; norm_num
    rw [e4, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have := hi' j (Finset.mem_univ j)
    nlinarith [abs_nonneg (z j - 1 / 2 - round (z j - 1 / 2)), sq_abs (z j - 1 / 2 - round (z j - 1 / 2))]
  have hab : (m - m') * (S - 2) ≤ 1 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 - (m - m') by linarith) (show (0 : ℝ) ≤ S by linarith),
      mul_nonneg (show (0 : ℝ) ≤ 1 / 2 + (m - m') by linarith) (show (0 : ℝ) ≤ 4 - S by linarith)]
  have total : ∑ j, (z j - (c j : ℝ)) ^ 2 + ∑ j, (z j - ((c' j : ℝ) + 1 / 2)) ^ 2 ≤ 3 := by nlinarith
  by_cases h1 : ∑ j, (z j - (c j : ℝ)) ^ 2 ≤ 3 / 2
  · refine ⟨fun j => 2 * c j, ⟨fun j => by show 2 * c j % 2 = 2 * c 0 % 2; omega, ?_⟩, ?_⟩
    · rw [← Finset.mul_sum]; omega
    · have e : ∀ j, (z j - ((2 * c j : ℤ) : ℝ) / 2) ^ 2 = (z j - (c j : ℝ)) ^ 2 := fun j => by push_cast; ring
      rw [Finset.sum_congr rfl (fun j _ => e j)]; exact h1
  · refine ⟨fun j => 2 * c' j + 1, ⟨fun j => by show (2 * c' j + 1) % 2 = (2 * c' 0 + 1) % 2; omega, ?_⟩, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; omega
    · have e : ∀ j, (z j - ((2 * c' j + 1 : ℤ) : ℝ) / 2) ^ 2 = (z j - ((c' j : ℝ) + 1 / 2)) ^ 2 := fun j => by
        push_cast; ring
      rw [Finset.sum_congr rfl (fun j _ => e j)]; linarith

end RH.GoldenLadder

end
