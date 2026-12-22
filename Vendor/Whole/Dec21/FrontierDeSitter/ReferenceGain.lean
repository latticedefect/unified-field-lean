import Vendor.Whole.Dec21.FrontierDeSitter.ReferenceChart

/-!
# The lower bound for the reference potential near the centre

`gain`: in the new variables `y`, for `|y| ≤ 1/500` and small shears `d_x, d_y`, the potential in the chart minus its value
at the centre is, with the centring factor removed, at least
`(509/1000)|y|² − (25/10⁵)|y| − 42/10⁸ + 40(d_x² + d_y²) + (4/1000)b²`. `V0_bounds` brackets the value at the centre by the
rational number `E0`.

It joins the pieces: the classical part (`classic_ge`), the Casimir sum (`casimir_bound`), the stiff squares
(`square_jet`) and the kernel's quadratic form (`form_ge`).

Why it is here: positivity on the boundary of the neighbourhood, for `RH.ReferenceWell.exists_deSitter_minimum`.
-/

set_option autoImplicit false

namespace RH.ReferenceWell

open Real

/-! ## The value at the centre -/

/-- The value at the centre. -/
noncomputable def V0 : ℝ := val 0 0 0 0

theorem ev_zero (g : Fin 8 → ℚ) : ev g 0 = 0 := by simp [ev]

theorem ratio_zero (j : ℕ × ℕ × ℕ × ℕ × ℤ) : ratio (aa 0) ((0 : Fin 8 → ℝ) 7) j = 1 := by
  have h : ∀ i, aa 0 i = 0 := fun i => ev_zero _
  simp only [ratio, h, Pi.zero_apply, mul_zero, exp_zero, mul_one, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, share_sum, sqrt_one, one_pow, inv_one]

theorem V0_eq : V0 = K1 * (Dq : ℝ) ^ 2 + K6 * (dq : ℝ) ^ 2 + cW + c1 + c2 + c3 - ∑' j, energy j := by
  rw [V0, val, cl_zero]
  simp only [ratio_zero, mul_one]

theorem tail_num : tailBound ≤ 791 / 10 ^ 8 := by
  have h := casimir_num.2
  have h0 : 0 ≤ (17 / 10 / (u0 * v0 * z0 * w0 * f0 * 200 ^ 6) : ℝ) := by
    have := u0_pos; have := v0_pos; have := z0_pos; have := w0_pos; have := f0_pos
    positivity
  unfold tailBound
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) h0).trans ?_
  norm_num [u0, v0, z0, w0, f0]

theorem tail_nonneg : 0 ≤ tailBound := (tsum_nonneg out_nonneg).trans energy_out

/-- The constants over the reals. -/
theorem const_real : (0 : ℝ) < K1 ∧ (0 : ℝ) < K6 ∧ (0 : ℝ) < cW ∧ (0 : ℝ) < c1 ∧ (0 : ℝ) < c2 ∧ (0 : ℝ) < c3 ∧
    (0 : ℝ) ≤ Dq ∧ (Dq : ℝ) ≤ 1 / 1000 ∧ (1.029 / 1000 : ℝ) < E0 ∧ (E0 : ℝ) < 1.0292 / 1000 ∧ (total : ℝ) < 1.0191 ∧
    (1.019 : ℝ) < total ∧ (c1 : ℝ) + c2 < 35 / 100 ∧ (1200 : ℝ) < K6 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := const_bounds
  have k8 : ((Dq : ℚ) : ℝ) ≤ ((1 / 1000 : ℚ) : ℝ) := by exact_mod_cast h8
  have k9 : ((1.029 / 1000 : ℚ) : ℝ) < ((E0 : ℚ) : ℝ) := by exact_mod_cast h9
  have k10 : ((E0 : ℚ) : ℝ) < ((1.0292 / 1000 : ℚ) : ℝ) := by exact_mod_cast h10
  have k11 : ((total : ℚ) : ℝ) < ((1.0191 : ℚ) : ℝ) := by exact_mod_cast h11
  have k12 : ((1.019 : ℚ) : ℝ) < ((total : ℚ) : ℝ) := by exact_mod_cast h12
  have k13 : ((c1 + c2 : ℚ) : ℝ) < ((35 / 100 : ℚ) : ℝ) := by exact_mod_cast h13
  have k14 : ((1200 : ℚ) : ℝ) < ((K6 : ℚ) : ℝ) := by exact_mod_cast h14
  push_cast at k8 k9 k10 k11 k12 k13 k14
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4, by exact_mod_cast h5,
    by exact_mod_cast h6, by exact_mod_cast h7, k8, k9, k10, k11, k12, k13, k14⟩

theorem E0_real : (E0 : ℝ) = K1 * (Dq : ℝ) ^ 2 + K6 * (dq : ℝ) ^ 2 + cW + c1 + c2 + c3 - total := by
  simp only [E0]; push_cast; ring

theorem V0_bounds : (E0 : ℝ) - 792 / 10 ^ 8 ≤ V0 ∧ V0 ≤ E0 + 21 / 10 ^ 8 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, t1, t2, -, -⟩ := const_real
  obtain ⟨s1, s2⟩ := energy_sum
  have h := E0_real
  have hT := tail_num
  rw [V0_eq]
  constructor
  · norm_num at s2 hT ⊢; linarith
  · norm_num at s1 ⊢; linarith

/-! ## The lists as sums -/

theorem linForm_sum (z : Fin 8 → ℝ) : (linForm.map fun t => (t.1 : ℝ) * ev t.2 z).sum =
    -2 * K1 * Dq * ev sV z + K1 * (Dq : ℝ) ^ 2 * ev gA z + -2 * K6 * dq * ev hV z + K6 * (dq : ℝ) ^ 2 * ev gS z
      + cW * ev gW z + c1 * ev g1 z + c2 * ev g2 z + c3 * ev g3 z + E0 * ev ellV z
      - ∑ i : Fin 6, (mu i : ℝ) * ev (bV i) z := by
  simp only [linForm, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.map_ofFn, List.sum_ofFn, Function.comp_def]
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

theorem quadForm_sum (z : Fin 8 → ℝ) : (quadForm.map fun t => (t.1 : ℝ) * (ev t.2.1 z * ev t.2.2 z)).sum =
    19 / 20 * K1 * (ev sV z * ev sV z) + -2 * K1 * Dq * (ev sV z * ev gA z) + 19 / 20 * K6 * (ev hV z * ev hV z)
      + -2 * K6 * dq * (ev hV z * ev gS z) + 49 / 100 * cW * (ev gW z * ev gW z) + 49 / 100 * c1 * (ev g1 z * ev g1 z)
      + 49 / 100 * c2 * (ev g2 z * ev g2 z) + 49 / 100 * c3 * (ev g3 z * ev g3 z)
      + -(13 / 25) * E0 * (ev ellV z * ev ellV z) + -2 * mu 5 * (ev hV z * ev (bV 2) z)
      + ∑ i : Fin 5, (1 / 11 - 1 / 50) * (mu i.castSucc : ℝ) * (ev (bV i.castSucc) z * ev (bV i.castSucc) z)
      - ∑ i : Fin 6, ∑ k : Fin 6, 13 / 22 * (mom i k : ℝ) * (ev (bV i) z * ev (bV k) z) := by
  simp only [quadForm, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.map_ofFn, List.sum_ofFn, Function.comp_def, List.map_flatten, List.sum_flatten]
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

/-- The Casimir form is minus the corresponding entries of the two lists. -/
theorem jetForm_lists (z : Fin 8 → ℝ) : jetForm (aa z) (z 7) =
    ∑ i : Fin 6, (mu i : ℝ) * ev (bV i) z + 2 * mu 5 * (ev hV z * ev (bV 2) z)
      - ∑ i : Fin 5, (1 / 11 - 1 / 50) * (mu i.castSucc : ℝ) * (ev (bV i.castSucc) z * ev (bV i.castSucc) z)
      + ∑ i : Fin 6, ∑ k : Fin 6, 13 / 22 * (mom i k : ℝ) * (ev (bV i) z * ev (bV k) z) := by
  have n0 : ¬ (0 : Fin 6) = 5 := by decide
  have n1 : ¬ (1 : Fin 6) = 5 := by decide
  have n2 : ¬ (2 : Fin 6) = 5 := by decide
  have n3 : ¬ (3 : Fin 6) = 5 := by decide
  have n4 : ¬ (4 : Fin 6) = 5 := by decide
  have d0 : (Fin.castSucc 0 : Fin 6) = 0 := rfl
  have d1 : (Fin.castSucc 1 : Fin 6) = 1 := rfl
  have d2 : (Fin.castSucc 2 : Fin 6) = 2 := rfl
  have d3 : (Fin.castSucc 3 : Fin 6) = 3 := rfl
  have d4 : (Fin.castSucc 4 : Fin 6) = 4 := rfl
  have ha : aa z 2 = ev (bV 2) z := rfl
  simp only [jetForm, coef, expo_eq, ha, ev_h, mu, Fin.sum_univ_six, Fin.sum_univ_five, d0, d1, d2, d3, d4, n0, n1, n2, n3,
    n4, if_true, if_false, or_true, or_false, false_and, and_false, true_and, not_true, not_false_iff, ne_eq]
  push_cast
  ring

/-! ## The lower bound -/

/-- The bookkeeping of the lower bound, over plain real numbers. -/
theorem assemble {k1 k6 kW j1 j2 j3 D d E t V s A B W G1 G2 G3 l h ρ n J1 J2 J3 m a S C c P1 P2 eW e1 e2 e3 el X β T : ℝ}
    (hρ : 0 ≤ ρ)
    (hcl : P1 + P2 + kW * eW + (j1 * e1 + j2 * e2) * (1 - 1 / 2000000) + j3 * e3 + X + β ≤ c)
    (q1 : k1 * (D ^ 2 + D ^ 2 * A - 2 * D * s - 2 * D * (s * A) + 19 / 20 * s ^ 2) ≤ P1)
    (q2 : k6 * (d ^ 2 + d ^ 2 * B - 2 * d * h - 2 * d * (h * B) + 19 / 20 * h ^ 2) ≤ P2)
    (xW : kW * (W + 49 / 100 * W ^ 2) ≤ kW * (eW - 1)) (x1 : j1 * (G1 + 49 / 100 * G1 ^ 2) ≤ j1 * (e1 - 1))
    (x2 : j2 * (G2 + 49 / 100 * G2 ^ 2) ≤ j2 * (e2 - 1)) (x3 : j3 * (G3 + 49 / 100 * G3 ^ 2) ≤ j3 * (e3 - 1))
    (y1 : j1 * e1 ≤ j1 * (101 / 100)) (y2 : j2 * e2 ≤ j2 * (101 / 100)) (hc : j1 + j2 < 35 / 100)
    (xl : V * (el - 1) ≤ V * (-l + 13 / 25 * l ^ 2)) (hl1 : E * l - 792 / 10 ^ 8 * (78 / 5 * ρ) ≤ V * l)
    (hl2 : V * (13 / 25 * l ^ 2) ≤ E * (13 / 25 * l ^ 2) + 2 / 10 ^ 10)
    (hcas : C - S ≤ J1 + 2 * m * (h * a) - J2 + J3 + 23 / 10 ^ 8 * t + T) (hT : T ≤ 95 / 10 ^ 6 * ρ) (ht : t < 1.0191)
    (hV : V = k1 * D ^ 2 + k6 * d ^ 2 + kW + j1 + j2 + j3 - S)
    (fg : 509 / 1000 * n ≤ 19 / 20 * k1 * (s * s) + -2 * k1 * D * (s * A) + 19 / 20 * k6 * (h * h) + -2 * k6 * d * (h * B)
      + 49 / 100 * kW * (W * W) + 49 / 100 * j1 * (G1 * G1) + 49 / 100 * j2 * (G2 * G2) + 49 / 100 * j3 * (G3 * G3)
      + -(13 / 25) * E * (l * l) + -2 * m * (h * a) + J2 - J3)
    (fl : -(211 / 10 ^ 7 * ρ) ≤ -2 * k1 * D * s + k1 * D ^ 2 * A + -2 * k6 * d * h + k6 * d ^ 2 * B + kW * W + j1 * G1
      + j2 * G2 + j3 * G3 + E * l - J1) :
    509 / 1000 * n - 25 / 10 ^ 5 * ρ - 42 / 10 ^ 8 + X + β ≤ c - C - el * V := by
  norm_num at *
  linarith

section Near

variable {y : Fin 8 → ℝ}

theorem root_le (hy : nsq y ≤ (1 / 500) ^ 2) : √(nsq y) ≤ 1 / 500 := by
  rw [sqrt_le_left (by norm_num)]; exact hy

theorem near_z (hy : nsq y ≤ (1 / 500) ^ 2) (i : Fin 8) : |old y i| ≤ 13 / 2500 := by
  have h := norm_le (by norm_num) (norm_unit i) y
  have e : ev (fun m => if m = i then 1 else 0) (old y) = old y i := by
    rw [ev, Finset.sum_eq_single i (fun m _ hm => by simp [hm]) (fun hi => absurd (Finset.mem_univ i) hi)]
    simp
  rw [e] at h
  have := root_le hy
  push_cast at h
  linarith

theorem size_a (y : Fin 8 → ℝ) (i : Fin 5) : |aa (old y) i| ≤ 2691 / 250 * √(nsq y) := by
  have h := norm_le (by norm_num) (norm_bV i) y
  push_cast at h
  exact h

theorem size_h (y : Fin 8 → ℝ) : |old y 7| ≤ 207 / 10000 * √(nsq y) := by
  have h := norm_le (by norm_num) norm_h y
  rw [ev_h] at h
  push_cast at h
  exact h

theorem near_a (hy : nsq y ≤ (1 / 500) ^ 2) (i : Fin 5) : |aa (old y) i| ≤ 1 / 40 := by
  linarith [size_a y i, root_le hy]

theorem near_h (hy : nsq y ≤ (1 / 500) ^ 2) : |old y 7| ≤ 1 / 20000 := by
  linarith [size_h y, root_le hy]

theorem tail_small (hy : nsq y ≤ (1 / 500) ^ 2) :
    tailBound * (12 / 11 * (2691 / 250 * √(nsq y)) + 12 * |old y 7|) ≤ 95 / 10 ^ 6 * √(nsq y) := by
  have h0 := size_h y
  have hr := sqrt_nonneg (nsq y)
  have ht := tail_num
  have h7 := abs_nonneg (old y 7)
  generalize √(nsq y) = ρ at *
  generalize |old y 7| = c at *
  generalize tailBound = T at *
  have h1 : 12 / 11 * (2691 / 250 * ρ) + 12 * c ≤ 12 * ρ := by linarith
  have h2 : 0 ≤ 12 / 11 * (2691 / 250 * ρ) + 12 * c := by positivity
  calc _ ≤ 791 / 10 ^ 8 * (12 * ρ) := mul_le_mul ht h1 h2 (by norm_num)
    _ ≤ _ := by norm_num; linarith

theorem exp_small {G ρ : ℝ} (hρ : ρ ≤ 1 / 500) (hG : |G| ≤ 4 * ρ) : exp G ≤ 101 / 100 ∧ 9 / 10 ≤ exp G := by
  obtain ⟨g1, g2⟩ := abs_le.1 hG
  exact ⟨(exp_le_exp.2 (by linarith : G ≤ 1 / 125)).trans
    ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)), by linarith [add_one_le_exp G]⟩

theorem V0_nonneg : 0 ≤ V0 := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := const_real
  have := V0_bounds.1
  norm_num at this h ⊢
  linarith

theorem centring {l ρ : ℝ} (hρ : ρ ≤ 1 / 500) (hl : |l| ≤ 78 / 5 * ρ) :
    E0 * l - 792 / 10 ^ 8 * (78 / 5 * ρ) ≤ V0 * l ∧ V0 * (13 / 25 * l ^ 2) ≤ E0 * (13 / 25 * l ^ 2) + 2 / 10 ^ 10 := by
  obtain ⟨v1, v2⟩ := V0_bounds
  generalize (E0 : ℝ) = E at *
  generalize V0 = V at *
  constructor
  · have h1 : |V - E| ≤ 792 / 10 ^ 8 := by rw [abs_le]; constructor <;> norm_num at v1 v2 ⊢ <;> linarith
    have h2 : |(V - E) * l| ≤ 792 / 10 ^ 8 * (78 / 5 * ρ) := by
      rw [abs_mul]; exact mul_le_mul h1 hl (abs_nonneg _) (by norm_num)
    linarith [(abs_le.1 h2).1]
  · have h1 : l ^ 2 ≤ (39 / 1250) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    have h2 := mul_le_mul_of_nonneg_right v2 (by positivity : 0 ≤ 13 / 25 * l ^ 2)
    norm_num at h1 h2 ⊢
    linarith

/-- **The lower bound.** -/
theorem gain (hy : nsq y ≤ (1 / 500) ^ 2) {dx dy : ℝ} (hdx : |dx| ≤ 1 / 1000) (hdy : |dy| ≤ 1 / 1000) (b : ℝ) :
    509 / 1000 * nsq y - 25 / 10 ^ 5 * √(nsq y) - 42 / 10 ^ 8 + 40 * (dx ^ 2 + dy ^ 2) + 4 / 1000 * b ^ 2 ≤
      val (old y) dx dy b - exp (-ev ellV (old y)) * V0 := by
  have hr := root_le hy
  have hr0 := sqrt_nonneg (nsq y)
  obtain ⟨k1, k6, kw, kc1, kc2, kc3, kD0, kD1, -, -, kt1, -, kc, kk⟩ := const_real
  have fg := form_ge y
  have fl := (abs_le.1 (linear_le y)).1
  rw [quadForm_sum] at fg
  rw [linForm_sum] at fl
  have hz7 := near_h hy
  have hcl := classic_ge (z := old y) (fun i => (near_z hy i.castSucc).trans (by norm_num)) hz7 hdx hdy b
  have hcas := casimir_bound (a := aa (old y)) (η := old y 7) (A := 2691 / 250 * √(nsq y)) (size_a y) (by linarith) hz7
  have hT := tail_small hy
  rw [jetForm_lists] at hcas
  have bell := norm_le (by norm_num) norm_ell y
  have bs := norm_le (by norm_num) norm_s y
  have bA := norm_le (by norm_num) norm_gA y
  have bS := norm_le (by norm_num) norm_gS y
  have bW := norm_le (by norm_num) norm_gW y
  have b1 := norm_le (by norm_num) norm_g1 y
  have b2 := norm_le (by norm_num) norm_g2 y
  have b3 := norm_le (by norm_num) norm_g3 y
  push_cast at bell bs bA bS bW b1 b2 b3
  obtain ⟨hl1, hl2⟩ := centring hr bell
  have hd0 : (0 : ℝ) ≤ dq ∧ (dq : ℝ) ≤ 1 / 1000 := by rw [cast_d]; constructor <;> norm_num [d0]
  have q1 := mul_le_mul_of_nonneg_left (square_jet (G := ev gA (old y)) (s := ev sV (old y))
    (e := exp (ev sV (old y)) - 1) (Δ := (Dq : ℝ)) (by linarith) (by linarith) kD0 kD1
    (exp_defect (by linarith)).1 (exp_defect (by linarith)).2) k1.le
  have q2 := mul_le_mul_of_nonneg_left (square_jet (G := ev gS (old y)) (s := old y 7) (e := old y 7) (Δ := (dq : ℝ))
    (by linarith) (by linarith) hd0.1 hd0.2 le_rfl (by linarith [sq_nonneg (old y 7)])) k6.le
  have xW := mul_le_mul_of_nonneg_left (exp_sub_one_ge (G := ev gW (old y)) (by linarith)) kw.le
  have x1 := mul_le_mul_of_nonneg_left (exp_sub_one_ge (G := ev g1 (old y)) (by linarith)) kc1.le
  have x2 := mul_le_mul_of_nonneg_left (exp_sub_one_ge (G := ev g2 (old y)) (by linarith)) kc2.le
  have x3 := mul_le_mul_of_nonneg_left (exp_sub_one_ge (G := ev g3 (old y)) (by linarith)) kc3.le
  have y1 := mul_le_mul_of_nonneg_left (exp_small hr b1).1 kc1.le
  have y2 := mul_le_mul_of_nonneg_left (exp_small hr b2).1 kc2.le
  have xl := mul_le_mul_of_nonneg_left (exp_neg_sub_one_le (l := ev ellV (old y)) (by linarith)) V0_nonneg
  have xA : 40 * (dx ^ 2 + dy ^ 2) ≤ K6 / 25 * exp (ev gA (old y)) * (dx ^ 2 + dy ^ 2) := by
    refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (sq_nonneg _) (sq_nonneg _))
    calc (40 : ℝ) ≤ 1200 / 25 * (9 / 10) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) (exp_small hr bA).2 (by norm_num) (by linarith)
  rw [ev_h] at fg fl hcas
  have hfin := assemble hr0 hcl q1 q2 xW x1 x2 x3 y1 y2 kc xl hl1 hl2 hcas hT kt1 V0_eq fg fl
  rw [val]
  linarith

end Near

end RH.ReferenceWell
