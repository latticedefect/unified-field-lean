import Vendor.Whole.Dec21.FrontierDeSitter.WindingTail
import Vendor.Whole.Dec21.FrontierDeSitter.MomentValues1
import Vendor.Whole.Dec21.FrontierDeSitter.MomentValues2

/-!
# The windings at the centre

The centre of the certified minimum (lengths over `2π`), the parts of each winding there, and the finite set of windings
inside the cut-off.

* `outside`: every winding not in the finite set `inside` is longer than `200`.
* `weight_bounds`: the kernel's integer weight is `2⁵⁰⁰ q^(−15/2)` up to a factor `1 + 1/8000000`.
* `moment_real`: the kernel's integers are the corresponding sums of real winding parts over `inside`.

Why it is here: it connects the kernel's integers to the winding sum of the potential, for
`RH.ReferenceWell.exists_deSitter_minimum`.
-/

set_option autoImplicit false

namespace RH.ReferenceWell

open Real

/-! ## The centre -/

/-- The centre: lengths over `2π`. -/
noncomputable def u0 : ℝ := 29492518 / 10 ^ 6
noncomputable def v0 : ℝ := 19515171 / 10 ^ 6
noncomputable def f0 : ℝ := 197912862 / 10 ^ 6
noncomputable def w0 : ℝ := 14839138 / 10 ^ 6
noncomputable def z0 : ℝ := 31272683 / 10 ^ 6

/-- The two components of a winding that the shear mixes. -/
noncomputable def compS (s : ℕ) : ℝ := w0 * ((s : ℝ) + 1 / 2)
noncomputable def compT (s : ℕ) (k : ℤ) : ℝ := f0 * (((s : ℝ) + 1 / 2) / 6 - k) - 8960 / 10 ^ 6 * ((s : ℝ) + 1 / 2)

/-- The six parts of a winding at the centre. -/
noncomputable def partR (j : ℕ × ℕ × ℕ × ℕ × ℤ) : Fin 6 → ℝ :=
  ![(u0 * (j.1 + 1 / 2)) ^ 2, (v0 * (j.2.1 + 1 / 2)) ^ 2, compT j.2.2.2.1 j.2.2.2.2 ^ 2, compS j.2.2.2.1 ^ 2,
    (z0 * (j.2.2.1 + 1 / 2)) ^ 2, compT j.2.2.2.1 j.2.2.2.2 * compS j.2.2.2.1]

/-- The squared length at the centre. -/
noncomputable def lenR (j : ℕ × ℕ × ℕ × ℕ × ℤ) : ℝ := ∑ i : Fin 5, partR j i.castSucc

theorem lenR_eq (j : ℕ × ℕ × ℕ × ℕ × ℤ) : lenR j = (u0 * (j.1 + 1 / 2)) ^ 2 + (v0 * (j.2.1 + 1 / 2)) ^ 2 +
    compT j.2.2.2.1 j.2.2.2.2 ^ 2 + compS j.2.2.2.1 ^ 2 + (z0 * (j.2.2.1 + 1 / 2)) ^ 2 := by
  simp only [lenR, Fin.sum_univ_five]
  rfl

/-- The centre as a reduced winding. -/
theorem lenR_redSq (j : ℕ × ℕ × ℕ × ℕ × ℤ) : lenR j =
    redSq u0 v0 z0 w0 f0 (fun s => -((s : ℝ) + 1 / 2) / 6 + 8960 / 10 ^ 6 * ((s : ℝ) + 1 / 2) / f0) j := by
  rw [lenR_eq, redSq, compS, compT]
  have : f0 ≠ 0 := by norm_num [f0]
  field_simp
  ring

theorem lenR_ge (j : ℕ × ℕ × ℕ × ℕ × ℤ) : 1 ≤ lenR j := by
  rw [lenR_eq]
  have h : (1 : ℝ) ≤ (u0 * (j.1 + 1 / 2)) ^ 2 := by
    have h1 : (1 : ℝ) ≤ u0 * (j.1 + 1 / 2) := by
      have : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
      norm_num [u0]
      linarith
    nlinarith
  nlinarith [sq_nonneg (v0 * ((j.2.1 : ℝ) + 1 / 2)), sq_nonneg (compT j.2.2.2.1 j.2.2.2.2), sq_nonneg (compS j.2.2.2.1),
    sq_nonneg (z0 * ((j.2.2.1 : ℝ) + 1 / 2))]

/-! ## The finite set -/

/-- The windings inside the cut-off. -/
def inside : Finset (ℕ × ℕ × ℕ × ℕ × ℤ) :=
  (Finset.range 7 ×ˢ (Finset.range 11 ×ˢ (Finset.range 7 ×ˢ (Finset.range 14 ×ˢ
    (Finset.range 4).map Nat.castEmbedding)))).filter
    fun j => len j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2.toNat ≤ cut

theorem len_cast (u v z s k : ℕ) : ((len u v z s k : ℤ) : ℝ) = 4 * 10 ^ 12 * lenR (u, v, z, s, (k : ℤ)) := by
  rw [lenR_eq]
  simp only [len, base, cU, cV, cZ, cS, cT, compS, compT, u0, v0, z0, w0, f0]
  push_cast
  ring

theorem part_cast (u v z s k : ℕ) (i : Fin 6) :
    ((part u v z s k i : ℤ) : ℝ) = 4 * 10 ^ 12 * partR (u, v, z, s, (k : ℤ)) i := by
  fin_cases i <;> simp only [part, partR, cU, cV, cZ, cS, cT, compS, compT, u0, v0, z0, w0, f0] <;> push_cast <;>
    simp <;> ring

theorem sum_inside (g : ℕ × ℕ × ℕ × ℕ × ℤ → ℝ) : ∑ j ∈ inside, g j =
    ∑ u ∈ Finset.range 7, ∑ v ∈ Finset.range 11, ∑ z ∈ Finset.range 7, ∑ s ∈ Finset.range 14, ∑ k ∈ Finset.range 4,
      if len u v z s k ≤ cut then g (u, v, z, s, (k : ℤ)) else 0 := by
  rw [inside, Finset.sum_filter]
  simp only [Finset.sum_product, Finset.sum_map, Nat.castEmbedding_apply, Int.toNat_natCast]

theorem mem_inside {j : ℕ × ℕ × ℕ × ℕ × ℤ} (h : j ∈ inside) : ∃ u v z s k : ℕ, j = (u, v, z, s, (k : ℤ)) ∧ u < 7 ∧ v < 11 ∧
    z < 7 ∧ s < 14 ∧ k < 4 ∧ len u v z s k ≤ cut := by
  obtain ⟨u, v, z, s, t⟩ := j
  simp only [inside, Finset.mem_filter, Finset.mem_product, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply] at h
  obtain ⟨⟨h1, h2, h3, h4, k, hk, rfl⟩, h5⟩ := h
  exact ⟨u, v, z, s, k, rfl, h1, h2, h3, h4, hk, by simpa using h5⟩

/-- Outside the finite set the winding is longer than `200`. -/
theorem outside {j : ℕ × ℕ × ℕ × ℕ × ℤ} (h : j ∉ inside) : 200 ^ 2 < lenR j := by
  by_contra hc
  push Not at hc
  apply h
  obtain ⟨u, v, z, s, t⟩ := j
  have hl := hc
  rw [lenR_eq] at hc
  simp only at hc
  have a1 := sq_nonneg (u0 * ((u : ℝ) + 1 / 2))
  have a2 := sq_nonneg (v0 * ((v : ℝ) + 1 / 2))
  have a3 := sq_nonneg (compT s t)
  have a4 := sq_nonneg (compS s)
  have a5 := sq_nonneg (z0 * ((z : ℝ) + 1 / 2))
  have b1 : u0 * ((u : ℝ) + 1 / 2) ≤ 200 := abs_le_of_sq_le_sq' (by linarith) (by norm_num) |>.2
  have b2 : v0 * ((v : ℝ) + 1 / 2) ≤ 200 := abs_le_of_sq_le_sq' (by linarith) (by norm_num) |>.2
  have b3 := abs_le_of_sq_le_sq' (show compT s t ^ 2 ≤ 200 ^ 2 by linarith) (by norm_num)
  have b4 : compS s ≤ 200 := abs_le_of_sq_le_sq' (by linarith) (by norm_num) |>.2
  have b5 : z0 * ((z : ℝ) + 1 / 2) ≤ 200 := abs_le_of_sq_le_sq' (by linarith) (by norm_num) |>.2
  have c1 : u < 7 := by
    have : (u : ℝ) < 7 := by norm_num [u0] at b1; linarith
    exact_mod_cast this
  have c2 : v < 11 := by
    have : (v : ℝ) < 11 := by norm_num [v0] at b2; linarith
    exact_mod_cast this
  have c4 : s < 14 := by
    have : (s : ℝ) < 14 := by norm_num [compS, w0] at b4; linarith
    exact_mod_cast this
  have c5 : z < 7 := by
    have : (z : ℝ) < 7 := by norm_num [z0] at b5; linarith
    exact_mod_cast this
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have s1 : (s : ℝ) ≤ 13 := by exact_mod_cast (by omega : s ≤ 13)
  have t1 : (-1 : ℤ) < t := by
    have : (-1 : ℝ) < t := by norm_num [compT, f0] at b3; linarith [b3.2]
    exact_mod_cast this
  have t2 : t < 4 := by
    have : (t : ℝ) < 4 := by norm_num [compT, f0] at b3; linarith [b3.1]
    exact_mod_cast this
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k := ⟨t.toNat, by omega⟩
  simp only [inside, Finset.mem_filter, Finset.mem_product, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply,
    Int.toNat_natCast]
  refine ⟨⟨c1, c2, c5, c4, k, by omega, rfl⟩, ?_⟩
  have h6 : ((len u v z s k : ℤ) : ℝ) ≤ ((cut : ℤ) : ℝ) := by
    rw [len_cast, cut]
    push_cast
    linarith
  exact_mod_cast h6

/-! ## The weights -/

/-- The kernel's weight of a winding inside the cut-off. -/
def wt (j : ℕ × ℕ × ℕ × ℕ × ℤ) : ℤ := weight (len j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2.toNat)

theorem good_root {u v z s k : ℕ} (hu : u < 7) (hv : v < 11) (hz : z < 7) (hs : s < 14) (hk : k < 4)
    (h : len u v z s k ≤ cut) : goodRoot (len u v z s k).toNat = true := by
  have hb : base u v z ≤ cut := by
    have : 0 ≤ cT s k * cT s k + cS s * cS s := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    unfold len at h
    linarith
  have h1 := (allTo_iff _ _).1 ((allTo_iff _ _).1 ((allTo_iff _ _).1 goodCells_true u hu) v hv) z hz
  simp only [hb, if_true] at h1
  have h2 := (allTo_iff _ _).1 ((allTo_iff _ _).1 h1 s hs) k hk
  simpa only [h, if_true] using h2

theorem weight_bounds {q : ℤ} (h1 : 1 ≤ q) (hc : q ≤ cut) (hg : goodRoot q.toNat = true) :
    2 ^ 500 * ((√(q : ℝ)) ^ 15)⁻¹ ≤ (weight q : ℝ) ∧
      (weight q : ℝ) ≤ (1 + 1 / 8000000) * (2 ^ 500 * ((√(q : ℝ)) ^ 15)⁻¹) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = n := ⟨q.toNat, by omega⟩
  rw [Int.toNat_natCast] at hg
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have hc' : (n : ℤ) ≤ 160000000000000000 := hc
  have hnc : (n : ℝ) ≤ 160000000000000000 := by exact_mod_cast hc'
  simp only [goodRoot, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨g1, g2⟩ := hg
  simp only [weight, Int.toNat_natCast, Int.cast_natCast]
  set r := root n with hr
  have g1' : (n : ℝ) ≤ (r : ℝ) * r := by exact_mod_cast g1
  have g2' : 16777216 * ((r : ℝ) * r) ≤ 16777217 * n := by exact_mod_cast g2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hs1 : 1 ≤ √(n : ℝ) := one_le_sqrt.2 hn1
  have hs0 : 0 < √(n : ℝ) := by linarith
  have hsq : √(n : ℝ) ^ 2 = n := sq_sqrt (by linarith)
  have l1 : √(n : ℝ) ≤ r := by rw [← sqrt_mul_self hr0]; exact sqrt_le_sqrt g1'
  have l2 : (r : ℝ) ≤ (1 + 1 / 16777216) * √(n : ℝ) := by
    refine abs_le_of_sq_le_sq' (a := (r : ℝ)) ?_ (by positivity) |>.2
    rw [mul_pow, hsq]
    nlinarith
  have e : 2 ^ 500 * ((√(n : ℝ)) ^ 15)⁻¹ = 2 ^ 500 * √(n : ℝ) / (n : ℝ) ^ 8 := by
    rw [← hsq]
    field_simp
    rw [sqrt_sq hs0.le]
  have hn8 : (0 : ℝ) < (n : ℝ) ^ 8 := by positivity
  have hnpos : 0 < n ^ 8 := by
    have : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
    positivity
  rw [e]
  push_cast
  constructor
  · have h3 : (2 ^ 500 * r : ℕ) < n ^ 8 * (2 ^ 500 * r / n ^ 8 + 1) := Nat.lt_mul_div_succ _ hnpos
    have h4 : (2 : ℝ) ^ 500 * r < (n : ℝ) ^ 8 * (((2 ^ 500 * r / n ^ 8 : ℕ) : ℝ) + 1) := by exact_mod_cast h3
    rw [div_le_iff₀ hn8]
    calc (2 : ℝ) ^ 500 * √(n : ℝ) ≤ 2 ^ 500 * r := mul_le_mul_of_nonneg_left l1 (by positivity)
      _ ≤ _ := by linarith
  · have h5 : ((2 ^ 500 * r / n ^ 8 : ℕ) : ℝ) ≤ 2 ^ 500 * r / (n : ℝ) ^ 8 := by
      have := @Nat.cast_div_le ℝ _ _ _ (2 ^ 500 * r) (n ^ 8)
      push_cast at this
      exact this
    have h6 : (1 : ℝ) ≤ 1 / 2 ^ 40 * (2 ^ 500 * √(n : ℝ) / (n : ℝ) ^ 8) := by
      have h7 : (n : ℝ) ^ 8 ≤ 160000000000000000 ^ 8 := pow_le_pow_left₀ (by linarith) hnc 8
      have h8 : (160000000000000000 : ℝ) ^ 8 ≤ 2 ^ 460 := by
        rw [show (2 : ℝ) ^ 460 = (2 ^ 230) ^ 2 by rw [← pow_mul]]
        norm_num
      rw [mul_div_assoc', one_le_div hn8]
      calc (n : ℝ) ^ 8 ≤ 2 ^ 460 * 1 := (h7.trans h8).trans (le_of_eq (mul_one _).symm)
        _ ≤ 2 ^ 460 * √(n : ℝ) := mul_le_mul_of_nonneg_left hs1 (by positivity)
        _ = _ := by
          rw [show (2 : ℝ) ^ 500 = 2 ^ 40 * 2 ^ 460 by rw [← pow_add], mul_assoc, ← mul_assoc (1 / (2 : ℝ) ^ 40), one_div,
            inv_mul_cancel₀ (by positivity), one_mul]
    have h9 : 2 ^ 500 * (r : ℝ) / (n : ℝ) ^ 8 ≤ (1 + 1 / 16777216) * (2 ^ 500 * √(n : ℝ) / (n : ℝ) ^ 8) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hn8]
      calc (2 : ℝ) ^ 500 * r ≤ 2 ^ 500 * ((1 + 1 / 16777216) * √(n : ℝ)) := mul_le_mul_of_nonneg_left l2 (by positivity)
        _ = _ := by ring
    have h10 : 0 ≤ 2 ^ 500 * √(n : ℝ) / (n : ℝ) ^ 8 := by positivity
    generalize 2 ^ 500 * √(n : ℝ) / (n : ℝ) ^ 8 = Y at h6 h9 h10 ⊢
    linarith

/-! ## The moments -/

/-- The kernel's moments. -/
def Mlit : Fin 6 → Fin 6 → ℤ :=
  ![![6250817445865677543381547869778480059313466251625671375191690176, 2886405061938663323204466354541104196733995599124379163786783024, 7629893009076308256325070608147611504649779192542075944338866416, 1545313800698495660407877739737883447756476393636944885311632320, 6871692173564938742301611223278976559254629860264163748221853680, 3433202068074314091660156376417195520461552068292939703803997152],
    ![2886405061938663323204466354541104196733995599124379163786783024, 2106783832206989289777280903705008097902554721642471353236998108, 3591600519847699589910952788167796921629872319427333247713343308, 727591670777027238680605442438801131958722657648983432281104176, 3238272234444129543018983189030074539329067048265594893983378892, 1616006746663408996867880156757755216892403365870859308349023384],
    ![7629893009076308256325070608147611504649779192542075944338866416, 3591600519847699589910952788167796921629872319427333247713343308, 9543513670843006016801402881422385974271183642581347543542993468, 1932970201940057674902412219836762291229283058777757593886045168, 8568448944414557503675645570236151298659426878361262577924931388, 4293761813570365545602527042702323431038941034723383613445898808],
    ![1545313800698495660407877739737883447756476393636944885311632320, 727591670777027238680605442438801131958722657648983432281104176, 1932970201940057674902412219836762291229283058777757593886045168, 394156789152697447259863048568619631539811030933584165571558336, 1735364266306170607718101608272052720214566722651695582980470000, 868729899980285301391516613104371067924226035907684196076582624],
    ![6871692173564938742301611223278976559254629860264163748221853680, 3238272234444129543018983189030074539329067048265594893983378892, 8568448944414557503675645570236151298659426878361262577924931388, 1735364266306170607718101608272052720214566722651695582980470000, 7811344246063425231197957623043810412195929689498276280051662012, 3855543611704922594884113800408865969763062279172900380604765688],
    ![3433202068074314091660156376417195520461552068292939703803997152, 1616006746663408996867880156757755216892403365870859308349023384, 4293761813570365545602527042702323431038941034723383613445898808, 868729899980285301391516613104371067924226035907684196076582624, 3855543611704922594884113800408865969763062279172900380604765688, 1932970201940057674902412219836762291229283058777757593886045168]]

theorem Mlit_eq : ∀ i k : Fin 6, moment i k = Mlit i k
  | 0, 0 => moment_00
  | 0, 1 => moment_01
  | 0, 2 => moment_02
  | 0, 3 => moment_03
  | 0, 4 => moment_04
  | 0, 5 => moment_05
  | 1, 0 => (moment_comm 1 0).trans moment_01
  | 1, 1 => moment_11
  | 1, 2 => moment_12
  | 1, 3 => moment_13
  | 1, 4 => moment_14
  | 1, 5 => moment_15
  | 2, 0 => (moment_comm 2 0).trans moment_02
  | 2, 1 => (moment_comm 2 1).trans moment_12
  | 2, 2 => moment_22
  | 2, 3 => moment_23
  | 2, 4 => moment_24
  | 2, 5 => moment_25
  | 3, 0 => (moment_comm 3 0).trans moment_03
  | 3, 1 => (moment_comm 3 1).trans moment_13
  | 3, 2 => (moment_comm 3 2).trans moment_23
  | 3, 3 => moment_33
  | 3, 4 => moment_34
  | 3, 5 => moment_35
  | 4, 0 => (moment_comm 4 0).trans moment_04
  | 4, 1 => (moment_comm 4 1).trans moment_14
  | 4, 2 => (moment_comm 4 2).trans moment_24
  | 4, 3 => (moment_comm 4 3).trans moment_34
  | 4, 4 => moment_44
  | 4, 5 => moment_45
  | 5, 0 => (moment_comm 5 0).trans moment_05
  | 5, 1 => (moment_comm 5 1).trans moment_15
  | 5, 2 => (moment_comm 5 2).trans moment_25
  | 5, 3 => (moment_comm 5 3).trans moment_35
  | 5, 4 => (moment_comm 5 4).trans moment_45
  | 5, 5 => moment_55

theorem moment_real (i k : Fin 6) :
    ((Mlit i k : ℤ) : ℝ) = ∑ j ∈ inside, (wt j : ℝ) * ((4 * 10 ^ 12) ^ 2 * (partR j i * partR j k)) := by
  rw [← Mlit_eq, sum_inside]
  simp only [moment, sumTo_eq]
  push_cast
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => ?_
  by_cases hb : base u v z ≤ cut
  · simp only [hb, if_true]
    push_cast
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k' _ => ?_
    unfold cell
    split_ifs with h
    · push_cast
      rw [part_cast, part_cast, wt]
      simp only [Int.toNat_natCast]
      ring
    · simp
  · simp only [hb, if_false]
    refine (Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun k' _ => ?_).symm
    rw [if_neg]
    intro h
    apply hb
    have : 0 ≤ cT s k' * cT s k' + cS s * cS s := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    unfold len at h
    linarith

end RH.ReferenceWell
