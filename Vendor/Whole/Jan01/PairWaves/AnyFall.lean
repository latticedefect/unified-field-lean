import Vendor.Whole.Jan01.PairWaves.AnySpiral

/-!
# The whole fall, with any correction in the law

`Fall.lean`, with an energy that is Newton's and any smooth correction `η U`, in which the strength `η` may stand at every order, and with any continuous further parts `a`, `b` of the tide.

* `start_num`, `inside_energyU`, `inside_eighthU`: the start, the energy above the circle, the angular momentum.
* **`slow_nearU`**: for every `δ > 0` and `c` there are `C` and `σ₀` such that for `η + ε ≤ σ₀`, from a start within `c η` of the circle, and up to the part `1 − δ` of the time `5/(256 ε)`: the orbit is a circle up to `C (η + ε)`, and `L⁸ = 1 − (256/5) ε t` up to `C (η + ε)`.

**What it teaches.** The rate of the spiral does not depend on what the corrections are, as long as they keep an energy. `η` and `ε` are free of each other: the correction may be far larger than the tide.
**Triviality check.** It is the adiabatic argument, for a family of laws, with one bound for the whole time and for all small `η` and `ε` at once.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Set Filter Topology

/-- The most that an orbit has above its circle, over `η² + ε²`. -/
def startC (A c : ℝ) : ℝ := 20 * c ^ 2 + 4 * A ^ 2
def growC (A c : ℝ) : ℝ := 44 * A ^ 2 * startC A c + 11 * A ^ 2 * (16 * A ^ 2 + 1)
def topC (A c : ℝ) : ℝ := 2 * (startC A c + growC A c / (44 * A ^ 2) * (Real.exp (44 * A ^ 2) - 1)) + 8 * A ^ 2

theorem topC_pos {A : ℝ} (hA : 1 ≤ A) (c : ℝ) : 0 ≤ startC A c ∧ 0 ≤ growC A c / (44 * A ^ 2) ∧ 0 ≤ Real.exp (44 * A ^ 2) - 1 ∧ 8 ≤ topC A c := by
  have h0 : 0 ≤ Real.exp (44 * A ^ 2) - 1 := by linarith [Real.one_le_exp (by positivity : 0 ≤ 44 * A ^ 2)]
  have h1 : 0 ≤ startC A c := by unfold startC; positivity
  have h2 : 0 ≤ growC A c / (44 * A ^ 2) := by unfold growC; positivity
  refine ⟨h1, h2, h0, ?_⟩
  have := mul_nonneg h2 h0
  unfold topC; nlinarith

/-- The start, for numbers. -/
theorem start_num {c η k p l i : ℝ} (η0 : 0 ≤ η) (c0 : 0 ≤ c) (hc : c * η ≤ 1 / 2) (hk : |k - 1| ≤ c * η) (hp : |p| ≤ c * η) (hl : |l - 1| ≤ c * η) (li : l * i = 1) :
    above k p l i ≤ 13 * (c ^ 2 * η ^ 2) ∧ |l ^ 8 - 1| ≤ 140 * (c * η) := by
  obtain ⟨u, hu⟩ : ∃ u, u = c * η := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; positivity
  rw [← hu] at hc hk hp hl
  have e : c ^ 2 * η ^ 2 = u ^ 2 := by rw [hu]; ring
  rw [e, ← hu]
  have l1 := abs_le.1 hl; have k1 := abs_le.1 hk
  have l0 : 1 / 2 ≤ l := by linarith
  have i1 : |i - 1| ≤ 2 * u := by
    have : |l - 1| = l * |i - 1| := by
      have q := abs_mul l (i - 1)
      rwa [abs_of_pos (by linarith : 0 < l), mul_sub, li, mul_one, abs_sub_comm] at q
    nlinarith [abs_nonneg (i - 1)]
  have w : |l * k - i| ≤ 5 * u := by
    have a : |l * (k - 1)| ≤ 3 / 2 * u := by rw [abs_mul, abs_of_pos (by linarith : 0 < l)]; exact mul_le_mul (by linarith) hk (abs_nonneg _) (by norm_num)
    have x := abs_le.1 a; have y := abs_le.1 i1
    rw [abs_le]; constructor <;> linarith
  have p2 : p ^ 2 ≤ u ^ 2 := by rw [← sq_abs p]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  have w2 : (l * k - i) ^ 2 ≤ (5 * u) ^ 2 := by rw [← sq_abs (l * k - i)]; exact pow_le_pow_left₀ (abs_nonneg _) w 2
  refine ⟨by unfold above; nlinarith, ?_⟩
  have f : l ^ 8 - 1 = (l - 1) * (l ^ 7 + l ^ 6 + l ^ 5 + l ^ 4 + l ^ 3 + l ^ 2 + l + 1) := by ring
  have l2 : l ≤ 3 / 2 := by linarith
  have lp : ∀ n : ℕ, l ^ n ≤ (3 / 2) ^ n := fun n => pow_le_pow_left₀ (by linarith) l2 n
  have b : |l ^ 7 + l ^ 6 + l ^ 5 + l ^ 4 + l ^ 3 + l ^ 2 + l + 1| ≤ 140 := by
    have h7 := lp 7; have h6 := lp 6; have h5 := lp 5; have h4 := lp 4; have h3 := lp 3; have h2 := lp 2
    rw [abs_of_pos (by positivity)]
    norm_num at h7 h6 h5 h4 h3 h2 ⊢; linarith
  rw [f, abs_mul, mul_comm]
  exact mul_le_mul b hl (abs_nonneg _) (by norm_num)

section inside
variable {U a b : Four → ℝ} {δ A c η ε T τ : ℝ} {k p L j : ℝ → ℝ}

theorem six_box (hδ : 0 < δ) (hδ1 : δ < 1) (η0 : 0 ≤ η) (η1 : η ≤ 1) (e0 : 0 < ε) (e1 : ε ≤ 1) (h : SlowU U a b η ε T k p L j) {t : ℝ} (ht : t ∈ Ico 0 T) (q : Kept3 δ k p L j t) : ‖sixOf η ε k p L j t‖ ≤ reachD δ := by
  obtain ⟨q1, q2, q3⟩ := q
  obtain ⟨l0, lj⟩ := h.inv t ht
  obtain ⟨s2, s3, s4, s5⟩ := in_box hδ hδ1 q1 q2 q3 l0 lj
  have d := (reachD_ge hδ).1
  simp only [sixOf, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  exact ⟨by rw [abs_of_nonneg η0]; linarith, by rw [abs_of_pos e0]; linarith, s2, s5, s3, s4⟩

/-- **The energy above the circle stays at the second order.** -/
theorem inside_energyU (hU : Differentiable ℝ U) (hδ : 0 < δ) (hδ1 : δ < 1) (hb : AllUnder U a b (reachD δ) A) (η0 : 0 ≤ η) (η1 : η ≤ 1) (e0 : 0 < ε) (e1 : ε ≤ 1) (hT : ε * T ≤ 1) (c0 : 0 ≤ c) (hc : c * η ≤ 1 / 2)
    (h : SlowU U a b η ε T k p L j) (st : NearCircle c η k p L) (hτ : τ < T) (hQ : ∀ u ∈ Icc 0 τ, Kept3 δ k p L j u) :
    ∀ t ∈ Icc 0 τ, above (k t) (p t) (L t) (j t) ≤ topC A c * (η ^ 2 + ε ^ 2) := by
  have A1 := hb.one
  have A0 : 0 ≤ A := by linarith
  have s0 : 0 ≤ η ^ 2 + ε ^ 2 := by positivity
  have mem : ∀ {t}, t ∈ Icc 0 τ → t ∈ Ico 0 T := fun ht => ⟨ht.1, ht.2.trans_lt hτ⟩
  have box : ∀ t ∈ Icc 0 τ, ‖sixOf η ε k p L j t‖ ≤ reachD δ := fun t ht => six_box hδ hδ1 η0 η1 e0 e1 h (mem ht) (hQ t ht)
  have off : ∀ t ∈ Icc 0 τ, above (k t) (p t) (L t) (j t) ≤ 2 * aboveU U (sixOf η ε k p L j t) + 8 * A ^ 2 * (η ^ 2 + ε ^ 2) ∧ aboveU U (sixOf η ε k p L j t) ≤ 3 / 2 * above (k t) (p t) (L t) (j t) + 4 * A ^ 2 * (η ^ 2 + ε ^ 2) := fun t ht =>
    off_smallU A0 e0.le η0 (w := L t * k t - j t) rfl (hb.u _ _ _ _ _ _ (box t ht) (h.inv t (mem ht)).2).1 (hb.g _ (box t ht)).1 rfl
  have bd : ∀ t ∈ Icc 0 τ, _ := fun t ht => by
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := hb.m _ (box t ht)
    obtain ⟨-, d1, d2⟩ := hb.u _ _ _ _ _ _ (box t ht) (h.inv t (mem ht)).2
    exact nine (η := η) (ε := ε) A1 n1 n2 n3 n4 n5 n6 n7 n8 n9 d1 d2
  have t0 : ∀ t ∈ Icc 0 τ, (0 : ℝ) ∈ Icc 0 τ := fun t ht => ⟨le_rfl, ht.1.trans ht.2⟩
  have up := from_zero (y := fun t => aboveU U (sixOf η ε k p L j t) - startC A c * (η ^ 2 + ε ^ 2)) (τ := τ) (K := 44 * A ^ 2 * ε) (c := growC A c * (η ^ 2 + ε ^ 2) * ε) (by positivity)
    (fun t ht => (growU hU h (mem ht)).sub_const _)
  intro t ht
  have z0 : aboveU U (sixOf η ε k p L j 0) - startC A c * (η ^ 2 + ε ^ 2) ≤ 0 := by
    obtain ⟨a1, -⟩ := start_num η0 c0 hc st.1 st.2.1 st.2.2 (h.inv 0 (mem (t0 t ht))).2
    have o := (off 0 (t0 t ht)).2
    have : c ^ 2 * η ^ 2 ≤ c ^ 2 * (η ^ 2 + ε ^ 2) := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ε]) (sq_nonneg _)
    unfold startC; nlinarith
  have u := up z0 (fun s hs => by
    have b1 := (abs_le.1 (bd s hs)).2
    have o := (off s hs).1
    have ab : above (k s) (p s) (L s) (j s) = p s ^ 2 / 2 + (L s * k s - j s) ^ 2 / 2 := rfl
    have b2 := mul_le_mul_of_nonneg_left b1 e0.le
    refine b2.trans ?_
    have b3 : p s ^ 2 + (L s * k s - j s) ^ 2 + (η ^ 2 + ε ^ 2) ≤ 4 * aboveU U (sixOf η ε k p L j s) + (16 * A ^ 2 + 1) * (η ^ 2 + ε ^ 2) := by linarith
    have b4 := mul_le_mul_of_nonneg_left b3 (by positivity : 0 ≤ ε * (11 * A ^ 2))
    calc _ = ε * (11 * A ^ 2) * (p s ^ 2 + (L s * k s - j s) ^ 2 + (η ^ 2 + ε ^ 2)) := by ring
      _ ≤ _ := b4
      _ = _ := by unfold growC; ring) t ht
  have tε : ε * t ≤ 1 := (mul_le_mul_of_nonneg_left (ht.2.trans hτ.le) e0.le).trans hT
  obtain ⟨c1, c2, c3, c4⟩ := topC_pos A1 c
  have x : Real.exp (44 * A ^ 2 * ε * t) - 1 ≤ Real.exp (44 * A ^ 2) - 1 := by
    refine sub_le_sub_right (Real.exp_le_exp.2 ?_) _
    have := mul_le_mul_of_nonneg_left tε (by positivity : 0 ≤ 44 * A ^ 2)
    calc _ = 44 * A ^ 2 * (ε * t) := by ring
      _ ≤ _ := by linarith
  have y : growC A c * (η ^ 2 + ε ^ 2) * ε / (44 * A ^ 2 * ε) = growC A c / (44 * A ^ 2) * (η ^ 2 + ε ^ 2) := by field_simp
  rw [y] at u
  have z := u.trans (mul_le_mul_of_nonneg_left x (mul_nonneg c2 s0))
  have f := (off t ht).1
  calc _ ≤ _ := f
    _ ≤ 2 * (startC A c * (η ^ 2 + ε ^ 2) + growC A c / (44 * A ^ 2) * (η ^ 2 + ε ^ 2) * (Real.exp (44 * A ^ 2) - 1)) + 8 * A ^ 2 * (η ^ 2 + ε ^ 2) := by linarith
    _ = _ := by unfold topC; ring

/-- **The eighth power of the angular momentum falls evenly**, up to the first order. -/
theorem inside_eighthU (hU : Differentiable ℝ U) (hδ : 0 < δ) (hδ1 : δ < 1) (hb : AllUnder U a b (reachD δ) A) (η0 : 0 ≤ η) (η1 : η ≤ 1) (e0 : 0 < ε) (e1 : ε ≤ 1) (hT : ε * T ≤ 1) (c0 : 0 ≤ c) (hc : c * η ≤ 1 / 2)
    (h : SlowU U a b η ε T k p L j) (st : NearCircle c η k p L) (hτ : τ < T) (hQ : ∀ u ∈ Icc 0 τ, Kept3 δ k p L j u) :
    ∀ t ∈ Icc 0 τ, |L t ^ 8 - (1 - 256 / 5 * ε * t)| ≤ (140 * c + 3 * A * topC A c) * (η + ε) := by
  have A1 := hb.one
  have A0 : 0 ≤ A := by linarith
  have E8 := (topC_pos A1 c).2.2.2
  have eE := inside_energyU hU hδ hδ1 hb η0 η1 e0 e1 hT c0 hc h st hτ hQ
  have mem : ∀ {t}, t ∈ Icc 0 τ → t ∈ Ico 0 T := fun ht => ⟨ht.1, ht.2.trans_lt hτ⟩
  have σ0 : 0 ≤ η + ε := by linarith
  have bd : ∀ s ∈ Icc 0 τ, |ε * ((L s * k s - j s) * rest1 (k s) (L s) + p s * rest2 (k s) (L s) (p s) + η * (8 * L s ^ 7 * b (η, k s, p s, L s)))| ≤ 3 * A * topC A c * (η + ε) * ε := fun s hs => by
    obtain ⟨-, b5, b6, b7⟩ := hb.g _ (six_box hδ hδ1 η0 η1 e0 e1 h (mem hs) (hQ s hs))
    have q := eE s hs
    unfold above at q
    have p2 := sq_nonneg (p s); have w2 := sq_nonneg (L s * k s - j s)
    have E1 : 2 * (topC A c * (η ^ 2 + ε ^ 2)) ≤ (topC A c * (η + ε)) ^ 2 := by
      have e2 : η ^ 2 + ε ^ 2 ≤ (η + ε) ^ 2 := by nlinarith [mul_nonneg η0 e0.le]
      have e3 := mul_le_mul_of_nonneg_left e2 (by linarith : 0 ≤ topC A c)
      have e4 : 2 * (topC A c * (η + ε) ^ 2) ≤ topC A c * (topC A c * (η + ε) ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rw [mul_pow]; nlinarith
    have Ee : 0 ≤ topC A c * (η + ε) := mul_nonneg (by linarith) σ0
    have pb : |p s| ≤ topC A c * (η + ε) := abs_le_of_sq_le_sq (by linarith) Ee
    have wb : |L s * k s - j s| ≤ topC A c * (η + ε) := abs_le_of_sq_le_sq (by linarith) Ee
    have ηb : |η| ≤ topC A c * (η + ε) := by rw [abs_of_nonneg η0]; nlinarith
    rw [abs_mul, abs_of_pos e0]
    have r : ∀ {x m : ℝ}, |x| ≤ topC A c * (η + ε) → |m| ≤ A → |x * m| ≤ topC A c * (η + ε) * A := fun hx hm => by rw [abs_mul]; exact mul_le_mul hx hm (abs_nonneg _) Ee
    have r1 := abs_le.1 (r wb b5); have r2 := abs_le.1 (r pb b6); have r3 := abs_le.1 (r ηb b7)
    have rr : |(L s * k s - j s) * rest1 (k s) (L s) + p s * rest2 (k s) (L s) (p s) + η * (8 * L s ^ 7 * b (η, k s, p s, L s))| ≤ 3 * (topC A c * (η + ε) * A) := by
      rw [abs_le]
      simp only [sixOf, here] at r1 r2 r3
      constructor <;> linarith [r1.1, r1.2, r2.1, r2.2, r3.1, r3.2]
    exact (mul_le_mul_of_nonneg_left rr e0.le).trans (le_of_eq (by ring))
  intro t ht
  have z : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, ht.1.trans ht.2⟩
  have d := drifts (c := 3 * A * topC A c * (η + ε) * ε) (fun s hs => eighthU h hs) ht.1 (ht.2.trans_lt hτ) fun s hs => bd s ⟨hs.1, hs.2.le.trans ht.2⟩
  obtain ⟨-, a2⟩ := start_num η0 c0 hc st.1 st.2.1 st.2.2 (h.inv 0 (mem z)).2
  have tε : ε * t ≤ 1 := (mul_le_mul_of_nonneg_left (ht.2.trans hτ.le) e0.le).trans hT
  have m := mul_le_mul_of_nonneg_left tε (by have : 0 ≤ topC A c := by linarith
                                             positivity : 0 ≤ 3 * A * topC A c * (η + ε))
  have cη : 140 * (c * η) ≤ 140 * c * (η + ε) := by nlinarith [mul_nonneg c0 e0.le]
  have x1 := abs_le.1 d; have x2 := abs_le.1 a2
  simp only [mul_zero, add_zero] at x1
  have mm : 3 * A * topC A c * (η + ε) * ε * t ≤ 3 * A * topC A c * (η + ε) := by linarith
  rw [abs_le, add_mul]; constructor <;> linarith [x1.1, x1.2, x2.1, x2.2]
end inside

/-- **The fall with any correction in the law.** Let `U` be any smooth correction to Newton's energy, and `a`, `b` any continuous further parts of the tide. From a start near a circle the orbit stays a circle and shrinks at the
rate that Newton's energy asks for, up to `C (η + ε)`, over the whole time of the fall but its last part. -/
theorem slow_nearU {U a b : Four → ℝ} (hU : ContDiff ℝ 2 U) (ha : Continuous a) (hb : Continuous b) {δ c : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (c0 : 0 ≤ c) : ∃ C σ₀ : ℝ, 0 < C ∧ 0 < σ₀ ∧ ∀ η ε T : ℝ, 0 ≤ η → 0 < ε → η + ε ≤ σ₀ →
    ε * T ≤ (1 - δ) * (5 / 256) → ∀ k p L j : ℝ → ℝ, SlowU U a b η ε T k p L j → NearCircle c η k p L →
    ∀ t ∈ Ico 0 T, above (k t) (p t) (L t) (j t) ≤ C * (η + ε) ^ 2 ∧ |L t ^ 8 - (1 - 256 / 5 * ε * t)| ≤ C * (η + ε) ∧ δ / 2 ≤ L t ^ 8 ∧ L t ≤ 2 := by
  have D1 : 1 ≤ reachD δ := by linarith [(reachD_ge hδ).1]
  obtain ⟨A, hB⟩ := bounded_all hU ha hb D1
  have dU : Differentiable ℝ U := hU.differentiable (by norm_num)
  have A1 := hB.one
  have E8 := (topC_pos A1 c).2.2.2
  obtain ⟨C, hC⟩ : ∃ C, C = 140 * c + 3 * A * topC A c := ⟨_, rfl⟩
  have EC : topC A c ≤ C := by rw [hC]; nlinarith
  have C8 : 8 ≤ C := E8.trans EC
  refine ⟨C, min (δ / (4 * C)) (1 / (2 * (c + 1))), by linarith, by positivity, fun η ε T η0 e0 hσ hT k p L j h st => ?_⟩
  have σ1 : C * (η + ε) ≤ δ / 4 := by have := hσ.trans (min_le_left _ _); rw [le_div_iff₀ (by positivity)] at this; linarith
  have σ2 : (c + 1) * (η + ε) ≤ 1 / 2 := by have := hσ.trans (min_le_right _ _); rw [le_div_iff₀ (by positivity)] at this; linarith
  have σ0 : 0 < η + ε := by linarith
  have cσ : 0 ≤ c * (η + ε) := by positivity
  have hc : c * η ≤ 1 / 2 := by nlinarith [mul_nonneg c0 e0.le]
  have σ3 : η + ε ≤ 1 / 2 := by linarith
  have η1 : η ≤ 1 := by linarith
  have e1 : ε ≤ 1 := by linarith
  have hT1 : ε * T ≤ 1 := by nlinarith
  have d2 : 0 < 1 - δ / 2 := by linarith
  have sq2 : η ^ 2 + ε ^ 2 ≤ (η + ε) ^ 2 := by nlinarith [mul_nonneg η0 e0.le]
  have top2 : topC A c * (η ^ 2 + ε ^ 2) ≤ C * (η + ε) ^ 2 := mul_le_mul EC sq2 (by positivity) (by linarith)
  have small : C * (η + ε) ^ 2 ≤ δ / 8 := by
    have : C * (η + ε) ^ 2 = C * (η + ε) * (η + ε) := by ring
    rw [this]
    exact (mul_le_mul σ1 σ3 σ0.le (by positivity)).trans (le_of_eq (by ring))
  intro t ht
  have iff : ∀ u, max (2 * above (k u) (p u) (L u) (j u)) (max ((1 - L u ^ 8) / (1 - δ / 2)) (L u ^ 8 / 2)) ≤ 1 → Kept3 δ k p L j u := fun u hu => by
    simp only [max_le_iff, div_le_one d2] at hu; exact ⟨by linarith [hu.1], by linarith [hu.2.1], by linarith [hu.2.2]⟩
  have cF : ContinuousOn (fun u => max (2 * above (k u) (p u) (L u) (j u)) (max ((1 - L u ^ 8) / (1 - δ / 2)) (L u ^ 8 / 2))) (Icc 0 t) := by
    have c : ∀ {g g' : ℝ → ℝ}, (∀ s ∈ Ico 0 T, HasDerivWithinAt g (g' s) (Ici 0) s) → ContinuousOn g (Icc 0 t) := fun hg s hs => ((hg s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousWithinAt).mono fun u hu => hu.1
    have ck := c h.dk; have cp := c h.dp; have cL := c h.dL; have cj := c h.dj
    simp only [above]
    exact ContinuousOn.sup (by fun_prop) (ContinuousOn.sup (by fun_prop) (by fun_prop))
  have begin' : max (2 * above (k 0) (p 0) (L 0) (j 0)) (max ((1 - L 0 ^ 8) / (1 - δ / 2)) (L 0 ^ 8 / 2)) < 1 := by
    obtain ⟨a1, a2⟩ := start_num η0 c0 hc st.1 st.2.1 st.2.2 (h.inv 0 ⟨le_rfl, ht.1.trans_lt ht.2⟩).2
    have x := abs_le.1 a2
    have y : 140 * (c * η) ≤ δ / 4 := by
      refine le_trans ?_ σ1
      rw [hC]
      have : 0 ≤ 3 * A * topC A c * (η + ε) := by have : 0 ≤ topC A c := by linarith
                                                  positivity
      nlinarith [mul_nonneg c0 e0.le]
    have w : 13 * (c ^ 2 * η ^ 2) ≤ 1 / 4 := by
      have y' : c * η ≤ 1 / 560 := by linarith
      have : (c * η) ^ 2 ≤ (1 / 560) ^ 2 := pow_le_pow_left₀ (mul_nonneg c0 η0) y' 2
      rw [mul_pow] at this; norm_num at this ⊢; linarith
    simp only [max_lt_iff, div_lt_one d2]
    exact ⟨by linarith, by linarith [x.1], by linarith [x.2]⟩
  have good := stays cF begin' fun s hs hu => by
    have hsT := hs.2.trans_lt ht.2
    have hq : ∀ u ∈ Icc 0 s, Kept3 δ k p L j u := fun u hu' => iff u (hu u hu')
    have r1 := inside_energyU dU hδ hδ1 hB η0 η1 e0 e1 hT1 c0 hc h st hsT hq s (right_mem_Icc.2 hs.1)
    have r2 := abs_le.1 ((inside_eighthU dU hδ hδ1 hB η0 η1 e0 e1 hT1 c0 hc h st hsT hq s (right_mem_Icc.2 hs.1)).trans (le_of_eq (by rw [hC])) |>.trans σ1)
    have sT : ε * s ≤ (1 - δ) * (5 / 256) := (mul_le_mul_of_nonneg_left hsT.le e0.le).trans hT
    have s0 : 0 ≤ ε * s := mul_nonneg e0.le hs.1
    simp only [max_lt_iff, div_lt_one d2]
    exact ⟨by linarith, by linarith [r2.1], by linarith [r2.2]⟩
  have q : ∀ u ∈ Icc 0 t, Kept3 δ k p L j u := fun u hu => iff u (good u hu).le
  have r1 := inside_energyU dU hδ hδ1 hB η0 η1 e0 e1 hT1 c0 hc h st ht.2 q t (right_mem_Icc.2 ht.1)
  have r2 := inside_eighthU dU hδ hδ1 hB η0 η1 e0 e1 hT1 c0 hc h st ht.2 q t (right_mem_Icc.2 ht.1)
  have qt := q t (right_mem_Icc.2 ht.1)
  exact ⟨r1.trans top2, r2.trans (le_of_eq (by rw [hC])), qt.2.1, L_le_two qt.2.2⟩

end RH.PairWaves

end

#print axioms RH.PairWaves.start_num
#print axioms RH.PairWaves.inside_energyU
#print axioms RH.PairWaves.inside_eighthU
#print axioms RH.PairWaves.slow_nearU
