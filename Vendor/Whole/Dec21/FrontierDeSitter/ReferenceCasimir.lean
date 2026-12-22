import Vendor.Whole.Dec21.FrontierDeSitter.ReferenceCentre

/-!
# The Casimir sum near the centre

The winding sum at lengths and shear near the centre, against its value at the centre. `energy j` is the energy of the
winding `j` at the centre and `ratio a η j` its ratio at the displaced fields, `a` the five exponents of the lengths and `η`
the shear displacement.

* `energy_out`: the windings outside the finite set carry at most `tailBound`.
* `casimir_bound`: `∑ energy · (ratio − 1) ≤ jetForm a η + (23/10⁸) total + tailBound · ((12/11)A + 12|η|)`, where
  `jetForm` is the second-order form whose coefficients are the kernel's moments.
* `energy_sum`: the sum at the centre lies between the finite sum and the finite sum plus the tail, up to `2/10⁷`.

Why it is here: it replaces the infinite winding sum in the reference potential by a rational quadratic form with a proved
error, for `RH.ReferenceWell.exists_deSitter_minimum`.
-/

set_option autoImplicit false

namespace RH.ReferenceWell

open Real

local notation "Wd" => ℕ × ℕ × ℕ × ℕ × ℤ

/-! ## Energies at the centre -/

/-- The energy of a winding at the centre, in units of `10⁻¹⁵`. -/
noncomputable def energy (j : Wd) : ℝ := 16 * 10 ^ 15 * (945 / π ^ 6) * ((√(lenR j)) ^ 11)⁻¹

/-- The scale of the kernel's moments. -/
def gam : ℚ := 16 * 10 ^ 15 * (122869074033 / 125000000000) * (2 * 10 ^ 6) ^ 11 / 2 ^ 500

/-- The kernel's value for the energy of a winding. -/
noncomputable def est (j : Wd) : ℝ := (gam : ℝ) * ((wt j : ℝ) * ((4 * 10 ^ 12) ^ 2 * lenR j ^ 2))

/-- The second moments of the winding parts, weighted by energy. -/
def mom (i k : Fin 6) : ℚ := gam * Mlit i k

/-- The finite Casimir energy. -/
def total : ℚ := ∑ i : Fin 5, ∑ k : Fin 5, mom i.castSucc k.castSucc

/-- The bound on the energy of the windings outside the finite set. -/
noncomputable def tailBound : ℝ := 16 * 10 ^ 15 * (945 / π ^ 6) * (17 / 10 / (u0 * v0 * z0 * w0 * f0 * 200 ^ 6))

theorem casimir_num : (122869074033 / 125000000000 : ℝ) ≤ 945 / π ^ 6 ∧
    945 / π ^ 6 ≤ 122869074033 / 125000000000 * (1 + 1 / 10 ^ 9) := by
  have h1 := pow_le_pow_left₀ (by norm_num) pi_gt_d20.le 6
  have h2 := pow_le_pow_left₀ pi_pos.le pi_lt_d20.le 6
  have hp : 0 < π ^ 6 := by positivity
  constructor
  · rw [le_div_iff₀ hp]
    refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans ?_
    norm_num
  · rw [div_le_iff₀ hp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by norm_num))
    norm_num

theorem lenR_pos (j : Wd) : 0 < lenR j := lt_of_lt_of_le one_pos (lenR_ge j)

theorem energy_pos (j : Wd) : 0 < energy j := by
  have := sqrt_pos.2 (lenR_pos j)
  unfold energy
  positivity

theorem est_energy {j : Wd} (h : j ∈ inside) :
    est j ≤ (1 + 1 / 7000000) * energy j ∧ energy j ≤ (1 + 1 / 10 ^ 9) * est j := by
  obtain ⟨u, v, z, s, k, rfl, hu, hv, hz, hs, hk, hl⟩ := mem_inside h
  have hL := lenR_ge (u, v, z, s, (k : ℤ))
  have hL0 := lenR_pos (u, v, z, s, (k : ℤ))
  have hq := len_cast u v z s k
  have hq1 : 1 ≤ len u v z s k := by
    have : (1 : ℝ) ≤ ((len u v z s k : ℤ) : ℝ) := by rw [hq]; linarith
    exact_mod_cast this
  obtain ⟨w1, w2⟩ := weight_bounds hq1 hl (good_root hu hv hz hs hk hl)
  have hwt : wt (u, v, z, s, (k : ℤ)) = weight (len u v z s k) := by simp only [wt, Int.toNat_natCast]
  rw [est, energy, hwt]
  rw [hq] at w1 w2
  generalize lenR (u, v, z, s, (k : ℤ)) = L at *
  generalize (weight (len u v z s k) : ℝ) = W at *
  have hs : √(4 * 10 ^ 12 * L) = 2 * 10 ^ 6 * √L := by
    rw [show (4 * 10 ^ 12 : ℝ) = (2 * 10 ^ 6) ^ 2 by norm_num, sqrt_mul (by positivity), sqrt_sq (by norm_num)]
  rw [hs] at w1 w2
  have hsL : 0 < √L := sqrt_pos.2 hL0
  have hsq : √L ^ 2 = L := sq_sqrt hL0.le
  obtain ⟨c1, c2⟩ := casimir_num
  generalize 945 / π ^ 6 = c at *
  -- `Y = (2·10⁶ √L)⁻¹⁵`
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ((2 * 10 ^ 6 * √L) ^ 15)⁻¹ := ⟨_, rfl⟩
  have hY0 : 0 < Y := by rw [hY]; positivity
  rw [← hY] at w1 w2
  obtain ⟨τ, hτ⟩ : ∃ τ, W = 2 ^ 500 * τ := ⟨W / 2 ^ 500, by field_simp⟩
  have h2 : (0 : ℝ) < 2 ^ 500 := by positivity
  have t1 : Y ≤ τ := by rw [hτ] at w1; exact le_of_mul_le_mul_left w1 h2
  have t2 : τ ≤ (1 + 1 / 8000000) * Y := by
    rw [hτ, show (1 + 1 / 8000000) * (2 ^ 500 * Y) = 2 ^ 500 * ((1 + 1 / 8000000) * Y) by ring] at w2
    exact le_of_mul_le_mul_left w2 h2
  obtain ⟨B, hB⟩ : ∃ B, B = 16 * 10 ^ 15 * (2 * 10 ^ 6 : ℝ) ^ 11 * ((4 * 10 ^ 12) ^ 2 * L ^ 2) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have e1 : (gam : ℝ) * (W * ((4 * 10 ^ 12) ^ 2 * L ^ 2)) = B * (122869074033 / 125000000000 * τ) := by
    rw [hB, hτ, gam]
    push_cast
    field_simp
  have e2 : 16 * 10 ^ 15 * c * ((√L) ^ 11)⁻¹ = B * (c * Y) := by
    rw [hB, hY, ← hsq]
    rw [sqrt_sq hsL.le]
    field_simp
    norm_num
  rw [e1, e2]
  have t0 : 0 ≤ τ := hY0.le.trans t1
  constructor
  · rw [show (1 + 1 / 7000000) * (B * (c * Y)) = B * ((1 + 1 / 7000000) * (c * Y)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hB0
    calc 122869074033 / 125000000000 * τ ≤ c * τ := mul_le_mul_of_nonneg_right c1 t0
      _ ≤ c * ((1 + 1 / 8000000) * Y) := mul_le_mul_of_nonneg_left t2 (by linarith)
      _ ≤ _ := by
        have : 0 ≤ c * Y := mul_nonneg (by linarith) hY0.le
        nlinarith
  · rw [show (1 + 1 / 10 ^ 9) * (B * (122869074033 / 125000000000 * τ)) =
      B * (122869074033 / 125000000000 * (1 + 1 / 10 ^ 9) * τ) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hB0
    exact mul_le_mul c2 t1 hY0.le (by norm_num)

/-! ## Weights of the lengths -/

/-- The share of each squared component. -/
noncomputable def share (j : Wd) (i : Fin 5) : ℝ := partR j i.castSucc / lenR j

/-- The share of the mixed product. -/
noncomputable def mixed (j : Wd) : ℝ := partR j 5 / lenR j

theorem partR_nonneg (j : Wd) (i : Fin 5) : 0 ≤ partR j i.castSucc := by
  fin_cases i <;> exact sq_nonneg _

theorem share_nonneg (j : Wd) (i : Fin 5) : 0 ≤ share j i := div_nonneg (partR_nonneg j i) (lenR_pos j).le

theorem share_sum (j : Wd) : ∑ i, share j i = 1 := by
  simp only [share, ← Finset.sum_div]
  exact div_self (lenR_pos j).ne'

theorem mixed_le (j : Wd) : |mixed j| ≤ 1 / 2 := by
  rw [mixed, abs_div, abs_of_pos (lenR_pos j), div_le_iff₀ (lenR_pos j), lenR_eq]
  show |compT j.2.2.2.1 j.2.2.2.2 * compS j.2.2.2.1| ≤ _
  rw [abs_mul]
  nlinarith [sq_nonneg (|compT j.2.2.2.1 j.2.2.2.2| - |compS j.2.2.2.1|), sq_abs (compT j.2.2.2.1 j.2.2.2.2),
    sq_abs (compS j.2.2.2.1), sq_nonneg (u0 * ((j.1 : ℝ) + 1 / 2)), sq_nonneg (v0 * ((j.2.1 : ℝ) + 1 / 2)),
    sq_nonneg (z0 * ((j.2.2.1 : ℝ) + 1 / 2))]

/-- The ratio of a winding's energy at the displaced fields to that at the centre. -/
noncomputable def ratio (a : Fin 5 → ℝ) (η : ℝ) (j : Wd) : ℝ :=
  ((√(∑ i, share j i * exp (-(2 / 11) * a i) + exp (-(2 / 11) * a 2) * (2 * η * mixed j + η ^ 2 * share j 3))) ^ 11)⁻¹

theorem ratio_nonneg (a : Fin 5 → ℝ) (η : ℝ) (j : Wd) : 0 ≤ ratio a η j := by unfold ratio; positivity

/-! ## The second-order form -/

/-- The six exponents paired with the parts. -/
def expo (a : Fin 5 → ℝ) (η : ℝ) : Fin 6 → ℝ := ![a 0, a 1, a 2, a 3, a 4, -11 * η]

/-- The coefficient of the product of two parts. -/
noncomputable def coef (a : Fin 5 → ℝ) (η : ℝ) (i k : Fin 6) : ℝ :=
  (if k = 5 then 0 else expo a η i) + 13 / 22 * (expo a η i * expo a η k)
    - (if i = 5 ∨ k = 5 then 0 else (1 / 11 - 1 / 50) * expo a η i ^ 2) + (if i = 5 ∧ k ≠ 5 then 2 * η * a 2 else 0)

/-- The second-order form of the Casimir sum. -/
noncomputable def jetForm (a : Fin 5 → ℝ) (η : ℝ) : ℝ := ∑ i, ∑ k, (mom i k : ℝ) * coef a η i k

/-- The second-order expression of one winding. -/
noncomputable def jet (a : Fin 5 → ℝ) (η : ℝ) (j : Wd) : ℝ :=
  (∑ i, share j i * a i - 11 * η * mixed j) + 13 / 22 * (∑ i, share j i * a i - 11 * η * mixed j) ^ 2
    - (1 / 11 - 1 / 50) * ∑ i, share j i * a i ^ 2 + 2 * η * mixed j * a 2

theorem jet_parts (a : Fin 5 → ℝ) (η : ℝ) (j : Wd) :
    lenR j ^ 2 * jet a η j = ∑ i, ∑ k, partR j i * partR j k * coef a η i k := by
  have hL : lenR j = partR j 0 + partR j 1 + partR j 2 + partR j 3 + partR j 4 := by
    simp only [lenR, Fin.sum_univ_five]; rfl
  have hL0 := (lenR_pos j).ne'
  have hs : ∀ i : Fin 5, share j i = partR j i.castSucc / lenR j := fun _ => rfl
  have e : lenR j ^ 2 * jet a η j =
      lenR j * (partR j 0 * a 0 + partR j 1 * a 1 + partR j 2 * a 2 + partR j 3 * a 3 + partR j 4 * a 4
        - 11 * η * partR j 5)
      + 13 / 22 * (partR j 0 * a 0 + partR j 1 * a 1 + partR j 2 * a 2 + partR j 3 * a 3 + partR j 4 * a 4
        - 11 * η * partR j 5) ^ 2
      - (1 / 11 - 1 / 50) * lenR j * (partR j 0 * a 0 ^ 2 + partR j 1 * a 1 ^ 2 + partR j 2 * a 2 ^ 2
        + partR j 3 * a 3 ^ 2 + partR j 4 * a 4 ^ 2) + 2 * η * lenR j * partR j 5 * a 2 := by
    have c0 : (Fin.castSucc 0 : Fin 6) = 0 := rfl
    have c1 : (Fin.castSucc 1 : Fin 6) = 1 := rfl
    have c2 : (Fin.castSucc 2 : Fin 6) = 2 := rfl
    have c3 : (Fin.castSucc 3 : Fin 6) = 3 := rfl
    have c4 : (Fin.castSucc 4 : Fin 6) = 4 := rfl
    simp only [jet, mixed, hs, Fin.sum_univ_five, c0, c1, c2, c3, c4]
    field_simp
  rw [e, hL]
  have b0 : expo a η 0 = a 0 := rfl
  have b1 : expo a η 1 = a 1 := rfl
  have b2 : expo a η 2 = a 2 := rfl
  have b3 : expo a η 3 = a 3 := rfl
  have b4 : expo a η 4 = a 4 := rfl
  have b5 : expo a η 5 = -11 * η := rfl
  have n0 : ¬ (0 : Fin 6) = 5 := by decide
  have n1 : ¬ (1 : Fin 6) = 5 := by decide
  have n2 : ¬ (2 : Fin 6) = 5 := by decide
  have n3 : ¬ (3 : Fin 6) = 5 := by decide
  have n4 : ¬ (4 : Fin 6) = 5 := by decide
  simp only [Fin.sum_univ_six, coef, b0, b1, b2, b3, b4, b5, n0, n1, n2, n3, n4, if_true, if_false, or_true, true_or,
    or_false, false_and, and_false, true_and, not_true, not_false_iff, ne_eq]
  ring

theorem jetForm_eq (a : Fin 5 → ℝ) (η : ℝ) : ∑ j ∈ inside, est j * jet a η j = jetForm a η := by
  have h1 : ∀ j ∈ inside, est j * jet a η j =
      ∑ i, ∑ k, ((gam : ℝ) * ((wt j : ℝ) * ((4 * 10 ^ 12) ^ 2 * (partR j i * partR j k)))) * coef a η i k := by
    intro j _
    have : est j * jet a η j = (gam : ℝ) * ((wt j : ℝ) * (4 * 10 ^ 12) ^ 2) * (lenR j ^ 2 * jet a η j) := by
      rw [est]; ring
    rw [this, jet_parts, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← moment_real, mom]
  push_cast
  ring

theorem total_eq : ∑ j ∈ inside, est j = (total : ℝ) := by
  have h1 : ∀ j ∈ inside, est j = ∑ i : Fin 5, ∑ k : Fin 5,
      (gam : ℝ) * ((wt j : ℝ) * ((4 * 10 ^ 12) ^ 2 * (partR j i.castSucc * partR j k.castSucc))) := by
    intro j _
    rw [est, sq (lenR j)]
    conv_lhs => rw [lenR, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, total]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, ← moment_real, mom]
  push_cast
  ring

/-! ## The windings outside -/

/-- The energy outside the finite set. -/
noncomputable def out (j : Wd) : ℝ := if j ∈ inside then 0 else energy j

theorem out_nonneg (j : Wd) : 0 ≤ out j := by
  unfold out; split_ifs
  · exact le_rfl
  · exact (energy_pos j).le

theorem out_sum_le (A : Finset Wd) : ∑ j ∈ A, out j ≤ tailBound := by
  have h1 : ∑ j ∈ A, out j = ∑ j ∈ A.filter (· ∉ inside), energy j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j ∈ inside <;> simp [out, h]
  rw [h1]
  have h2 := winding_tail (u := u0) (v := v0) (z := z0) (w := w0) (f := f0) (R := 200) (by norm_num [u0])
    (by norm_num [v0]) (by norm_num [z0]) (by norm_num [w0]) (by norm_num [f0]) (by norm_num) (by norm_num [u0])
    (by norm_num [v0]) (by norm_num [z0]) (by norm_num [w0]) (by norm_num [f0])
    (fun s => -((s : ℝ) + 1 / 2) / 6 + 8960 / 10 ^ 6 * ((s : ℝ) + 1 / 2) / f0) (A.filter (· ∉ inside)) (by
      intro j hj
      rw [← lenR_redSq]
      exact outside (Finset.mem_filter.1 hj).2)
  simp only [← lenR_redSq] at h2
  simp only [energy, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem out_summable : Summable out := summable_of_sum_le out_nonneg out_sum_le

/-- **The windings outside the finite set carry at most `tailBound`.** -/
theorem energy_out : ∑' j, out j ≤ tailBound := out_summable.tsum_le_of_sum_le out_sum_le

theorem inside_hasSum (g : Wd → ℝ) : HasSum (fun j => if j ∈ inside then g j else 0) (∑ j ∈ inside, g j) := by
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _)
    (f := fun j => if j ∈ inside then g j else 0) (s := inside)
    (fun j hj => by simp [hj])
  rwa [Finset.sum_congr rfl fun j hj => by rw [if_pos hj]] at h

theorem energy_split (j : Wd) : energy j = (if j ∈ inside then energy j else 0) + out j := by
  by_cases h : j ∈ inside <;> simp [out, h]

theorem energy_summable : Summable energy := by
  have h := (inside_hasSum energy).summable.add out_summable
  exact h.congr fun j => (energy_split j).symm

theorem total_nonneg : (0 : ℝ) ≤ total := by
  rw [← total_eq]
  refine Finset.sum_nonneg fun j hj => ?_
  have h := (est_energy hj).2
  have h1 := energy_pos j
  by_contra hc
  push Not at hc
  nlinarith

/-- **The sum at the centre.** -/
theorem energy_sum : (1 - 2 / 10 ^ 7) * (total : ℝ) ≤ ∑' j, energy j ∧
    ∑' j, energy j ≤ (1 + 1 / 10 ^ 9) * (total : ℝ) + tailBound := by
  have h1 : ∑' j, energy j = ∑ j ∈ inside, energy j + ∑' j, out j := by
    rw [← (inside_hasSum energy).tsum_eq, ← (inside_hasSum energy).summable.tsum_add out_summable]
    exact tsum_congr energy_split
  have h2 : ∑ j ∈ inside, energy j ≤ (1 + 1 / 10 ^ 9) * (total : ℝ) := by
    rw [← total_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => (est_energy hj).2
  have h3 : (1 - 2 / 10 ^ 7) * (total : ℝ) ≤ ∑ j ∈ inside, energy j := by
    rw [← total_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have h4 := (est_energy hj).1
    have h5 := energy_pos j
    nlinarith
  have h4 : 0 ≤ ∑' j, out j := tsum_nonneg out_nonneg
  rw [h1]
  exact ⟨by linarith, by linarith [energy_out]⟩

/-! ## The bound -/

section Bound

variable {a : Fin 5 → ℝ} {η A : ℝ}

theorem jet_abs_le (ha : ∀ i, |a i| ≤ 1 / 40) (hη : |η| ≤ 1 / 20000) (j : Wd) : |jet a η j + 1 / 5000000| ≤ 1 / 10 := by
  have hm : |∑ i, share j i * a i| ≤ 1 / 40 := by
    calc _ ≤ ∑ i, |share j i * a i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, share j i * (1 / 40) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (share_nonneg j i)]
          exact mul_le_mul_of_nonneg_left (ha i) (share_nonneg j i)
      _ = 1 / 40 := by rw [← Finset.sum_mul, share_sum, one_mul]
  have hv0 : 0 ≤ ∑ i, share j i * a i ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (share_nonneg j i) (sq_nonneg _)
  have hv1 : ∑ i, share j i * a i ^ 2 ≤ 1 / 1600 := by
    calc _ ≤ ∑ i, share j i * (1 / 1600) := Finset.sum_le_sum fun i _ => by
          refine mul_le_mul_of_nonneg_left ?_ (share_nonneg j i)
          have := pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
          rw [sq_abs] at this
          linarith
      _ = 1 / 1600 := by rw [← Finset.sum_mul, share_sum, one_mul]
  have hc : |η * mixed j| ≤ 1 / 40000 := by
    rw [abs_mul]
    calc _ ≤ 1 / 20000 * (1 / 2) := mul_le_mul hη (mixed_le j) (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hd : |η * mixed j * a 2| ≤ 1 / 40000 * (1 / 40) := by
    rw [abs_mul]
    exact mul_le_mul hc (ha 2) (abs_nonneg _) (by norm_num)
  unfold jet
  generalize ∑ i, share j i * a i ^ 2 = v at *
  generalize ∑ i, share j i * a i = m at *
  rw [show 11 * η * mixed j = 11 * (η * mixed j) by ring, show 2 * η * mixed j * a 2 = 2 * (η * mixed j * a 2) by ring]
  generalize η * mixed j * a 2 = d at *
  generalize η * mixed j = c at *
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  have hn : |m - 11 * c| ≤ 1 / 30 := by rw [abs_le]; constructor <;> linarith
  have hn2 : (m - 11 * c) ^ 2 ≤ (1 / 30) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hn 2
  have hn0 := sq_nonneg (m - 11 * c)
  obtain ⟨n1, n2⟩ := abs_le.1 hn
  rw [abs_le]
  constructor <;> linarith

theorem ratio_le (ha : ∀ i, |a i| ≤ A) (hA : A ≤ 1 / 40) (hη : |η| ≤ 1 / 20000) (j : Wd) :
    ratio a η j ≤ 1 + 12 / 11 * A + 12 * |η| :=
  casimir_crude (share_nonneg j) (share_sum j) ha hA (mixed_le j) hη (share_nonneg j 3)

theorem energy_ratio_summable (ha : ∀ i, |a i| ≤ A) (hA : A ≤ 1 / 40) (hη : |η| ≤ 1 / 20000) :
    Summable fun j => energy j * ratio a η j :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (energy_pos j).le (ratio_nonneg a η j))
    (fun j => mul_le_mul_of_nonneg_left (ratio_le ha hA hη j) (energy_pos j).le) (energy_summable.mul_right _)

/-- **The Casimir sum near the centre.** -/
theorem casimir_bound (ha : ∀ i, |a i| ≤ A) (hA : A ≤ 1 / 40) (hη : |η| ≤ 1 / 20000) :
    ∑' j, energy j * ratio a η j - ∑' j, energy j ≤
      jetForm a η + 23 / 10 ^ 8 * (total : ℝ) + tailBound * (12 / 11 * A + 12 * |η|) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (ha 0)
  have ha' : ∀ i, |a i| ≤ 1 / 40 := fun i => (ha i).trans hA
  set C := 12 / 11 * A + 12 * |η| with hC
  have hC0 : 0 ≤ C := by positivity
  rw [← (energy_ratio_summable ha hA hη).tsum_sub energy_summable]
  have h1 : ∀ j, energy j * ratio a η j - energy j ≤
      (if j ∈ inside then est j * jet a η j + 23 / 10 ^ 8 * est j else 0) + out j * C := by
    intro j
    by_cases hj : j ∈ inside
    · simp only [out, hj, if_true, zero_mul, add_zero]
      have h2 : ratio a η j - 1 ≤ jet a η j + 1 / 5000000 := by
        have := casimir_jet (share_nonneg j) (share_sum j) ha' (mixed_le j) hη (share_nonneg j 3)
        unfold ratio jet
        linarith
      have h3 := jet_abs_le ha' hη j
      obtain ⟨x1, x2⟩ := abs_le.1 h3
      obtain ⟨e1, e2⟩ := est_energy hj
      have e0 := energy_pos j
      generalize jet a η j = X at *
      have h4 : energy j * ratio a η j - energy j ≤ energy j * (X + 1 / 5000000) := by nlinarith
      refine h4.trans ?_
      have h5 : energy j * (X + 1 / 5000000) - est j * (X + 1 / 5000000) ≤ 2 / 10 ^ 8 * est j := by
        have h6 : |energy j - est j| ≤ 2 / 10 ^ 7 * est j := by
          rw [abs_le]
          constructor <;> norm_num at e2 ⊢ <;> linarith
        have h7 : (energy j - est j) * (X + 1 / 5000000) ≤ 2 / 10 ^ 7 * est j * (1 / 10) := by
          calc _ ≤ |(energy j - est j) * (X + 1 / 5000000)| := le_abs_self _
            _ = |energy j - est j| * |X + 1 / 5000000| := abs_mul _ _
            _ ≤ _ := mul_le_mul h6 h3 (abs_nonneg _) ((abs_nonneg _).trans h6)
        linarith
      have h8 : 0 ≤ est j := by
        by_contra hc
        push Not at hc
        nlinarith
      linarith
    · simp only [out, hj, if_false, zero_add]
      have := mul_le_mul_of_nonneg_left (ratio_le ha hA hη j) (energy_pos j).le
      rw [hC]
      linarith
  have s1 := inside_hasSum fun j => est j * jet a η j + 23 / 10 ^ 8 * est j
  have s2 := out_summable.mul_right C
  refine (((energy_ratio_summable ha hA hη).sub energy_summable).tsum_le_tsum h1 (s1.summable.add s2)).trans ?_
  rw [s1.summable.tsum_add s2, s1.tsum_eq, tsum_mul_right, Finset.sum_add_distrib, jetForm_eq, ← Finset.mul_sum, total_eq]
  have := mul_le_mul_of_nonneg_right energy_out hC0
  linarith

end Bound

end RH.ReferenceWell
