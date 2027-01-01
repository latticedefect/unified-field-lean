import Vendor.Whole.Dec31.ThesisCh10.Continuum

/-!
# Hopping on the face-centred lattice follows Schrödinger's equation, in any potential

**In plain words.** A particle hops between the cells of our lattice, each to its twelve neighbours, and feels any potential, also one that changes in time. Take any smooth solution of Schrödinger's equation in a box whose sides are joined. Start the hopping from the
values of that solution on the `n³` points of the box. Then at every later time the two differ, in the mean over the points, by at most `C t/n²`, with one `C` for all `n`.

* `hop a f y = (1/4a²) Σ_v (f(y + a v) − f(y))`, `v` the twelve neighbours `RH.ThesisCh10.Continuum.nb`. **`hop_near`**: it is the Laplacian up to `3 M a²`, `M` a bound of the fourth derivatives along the neighbours.
* `norm_stays`, **`close`**: two hopping states that start together and whose equations differ by at most `R` at each point differ by at most `R t` in the mean.
* **`lattice_follows`**: the theorem. `lattice_moves`: for a potential that does not change in time the hopping state exists, for every start.

The tree had the same limit for one plane wave and no potential (`symbol_rate`, `symbol_limit`), and the argument with the twelve neighbours is that of Tom's `01_schrodinger_from_fcc_hopping.sage` (thesis chapter 11).

**What it teaches.** The mass is the slowness of the hop: the rate of hopping is `1/(8 m a²)`. Nothing about quantum motion in space is added to the lattice; it is what hopping to twelve neighbours looks like from far away.

**What it is not.** The box has its sides joined, and the solution is taken as given and smooth: that there is one is not proved here. `i` and the rule `i ∂_t = H` are put in on the lattice. In all space and with no potential see `Free.lean`, where the solution is made.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SchrodingerJoin

open Finset Filter Topology RH.ThesisCh10.Continuum

/-! ## 1. The neighbours -/

/-- The twelve neighbours, in whole numbers. -/
def nbZ : Fin 12 → Fin 3 → ℤ :=
  ![![1, 1, 0], ![1, -1, 0], ![-1, 1, 0], ![-1, -1, 0], ![1, 0, 1], ![1, 0, -1], ![-1, 0, 1], ![-1, 0, -1],
    ![0, 1, 1], ![0, 1, -1], ![0, -1, 1], ![0, -1, -1]]

theorem nb_int (v : Fin 12) (i : Fin 3) : nb v i = (nbZ v i : ℝ) := by fin_cases v <;> fin_cases i <;> simp [nb, nbZ]

/-- The neighbour on the other side. -/
def opp : Fin 12 → Fin 12 := ![3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8]

theorem opp_opp (v : Fin 12) : opp (opp v) = v := by fin_cases v <;> rfl

theorem nbZ_opp (v : Fin 12) : nbZ (opp v) = -nbZ v := by funext i; fin_cases v <;> fin_cases i <;> rfl

theorem nb_opp (v : Fin 12) : nb (opp v) = -nb v := by
  funext i; rw [Pi.neg_apply, nb_int, nb_int, nbZ_opp, Pi.neg_apply]; push_cast; rfl

theorem sum_opp {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) : ∑ v, f (opp v) = ∑ v, f v :=
  Finset.sum_nbij' opp opp (by simp) (by simp) (by simp [opp_opp]) (by simp [opp_opp]) (by simp)

/-! ## 2. Space and time, and derivatives along a direction -/

/-- Time and a place. -/
abbrev Event := ℝ × (Fin 3 → ℝ)

/-- The derivative along `w`. -/
def along (w : Event) (f : Event → ℂ) (p : Event) : ℂ := fderiv ℝ f p w

/-- The unit step along the axis `i`. -/
def ax (i : Fin 3) : Event := (0, Pi.single i 1)

/-- The step to the neighbour `v`. -/
def st (v : Fin 12) : Event := (0, nb v)

/-- The Laplacian in space. -/
def lap (f : Event → ℂ) (p : Event) : ℂ := ∑ i, along (ax i) (along (ax i) f) p

/-- The hopping operator at the spacing `a`. -/
def hop (a : ℝ) (f : Event → ℂ) (p : Event) : ℂ := (1 / (4 * a ^ 2) : ℝ) * ∑ v, (f (p + a • st v) - f p)

theorem along_smooth {k : ℕ} {f : Event → ℂ} (h : ContDiff ℝ (k + 1 : ℕ) f) (w : Event) : ContDiff ℝ k (along w f) :=
  (h.fderiv_right (by push_cast; rfl)).clm_apply contDiff_const

theorem along_line {f : Event → ℂ} (h : ContDiff ℝ 1 f) (p w : Event) (s : ℝ) : HasDerivAt (fun s : ℝ => f (p + s • w)) (along w f (p + s • w)) s := by
  have h1 := (h.differentiable one_ne_zero (p + s • w)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => p + s • w) w s := by simpa using ((hasDerivAt_id s).smul_const w).const_add p
  exact h1.comp_hasDerivAt s h2

/-- The second derivative, as a form in two directions. -/
theorem along_two {f : Event → ℂ} (h : ContDiff ℝ 2 f) (w w' p : Event) : along w (along w' f) p = fderiv ℝ (fderiv ℝ f) p w w' := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) p := ((h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) p
  show fderiv ℝ (fun q => fderiv ℝ f q w') p w = _
  rw [fderiv_clm_apply h1 (differentiableAt_const _)]
  simp

theorem st_eq : ∀ v, st v = (nb v 0) • ax 0 + (nb v 1) • ax 1 + (nb v 2) • ax 2 := fun v => by
  refine Prod.ext (by simp [st, ax]) ?_
  funext i; fin_cases i <;> simp [st, ax]

/-- **The twelve second derivatives add up to eight Laplacians.** -/
theorem twelve {f : Event → ℂ} (h : ContDiff ℝ 2 f) (p : Event) : ∑ v, along (st v) (along (st v) f) p = 8 * lap f p := by
  simp only [lap, along_two h]
  generalize fderiv ℝ (fderiv ℝ f) p = B
  simp only [st_eq, map_add, map_smul, add_apply, smul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, nb]
  simp
  ring

/-! ## 3. The hop is the Laplacian -/

/-- A difference taken on both sides is the second derivative. -/
theorem both_sides {g0 g1 g2 g3 g4 : ℝ → ℂ} (h0 : ∀ s, HasDerivAt g0 (g1 s) s) (h1 : ∀ s, HasDerivAt g1 (g2 s) s) (h2 : ∀ s, HasDerivAt g2 (g3 s) s) (h3 : ∀ s, HasDerivAt g3 (g4 s) s)
    {M : ℝ} (hM : ∀ s, ‖g4 s‖ ≤ M) {a : ℝ} (ha : 0 ≤ a) : ‖g0 a + g0 (-a) - 2 * g0 0 - (a : ℂ) ^ 2 * g2 0‖ ≤ 2 * M * a ^ 4 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have neg : ∀ {u u' : ℝ → ℂ}, (∀ s, HasDerivAt u (u' s) s) → ∀ s, HasDerivAt (fun s => u (-s)) (-u' (-s)) s := fun {u u'} h s =>
    ((h (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by simp)
  -- one integration
  have step : ∀ {r r' : ℝ → ℂ} {C : ℝ}, (∀ s, HasDerivAt r (r' s) s) → r 0 = 0 → (∀ s ∈ Set.Icc 0 a, ‖r' s‖ ≤ C) → ∀ s ∈ Set.Icc 0 a, ‖r s‖ ≤ C * a := fun {r r' C} h z b s hs => by
    have hC : 0 ≤ C := (norm_nonneg _).trans (b 0 ⟨le_rfl, ha⟩)
    have := norm_image_sub_le_of_norm_deriv_le_segment' (fun x _ => (h x).hasDerivWithinAt) (fun x hx => b x ⟨hx.1, hx.2.le⟩) s hs
    rw [z, sub_zero, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left hs.2 hC)
  have b3 := step (r := fun s => g3 s - g3 (-s)) (fun s => (h3 s).sub (neg h3 s)) (by simp) (C := 2 * M) fun s _ => by
    rw [sub_neg_eq_add]; exact (norm_add_le _ _).trans (by linarith [hM s, hM (-s)])
  have b2 := step (r := fun s => g2 s + g2 (-s) - 2 * g2 0) (fun s => ((h2 s).add (neg h2 s)).sub_const _) (by simp; ring) fun s hs => by
    rw [← sub_eq_add_neg]; exact b3 s hs
  have b1 := step (r := fun s => g1 s - g1 (-s) - s * (2 * g2 0)) (fun s => ((h1 s).sub (neg h1 s)).sub (((hasDerivAt_id s).ofReal_comp).mul_const (2 * g2 0))) (by simp) fun s hs => by
    have := b2 s hs
    convert this using 2; simp
  have b0 := step (r := fun s => g0 s + g0 (-s) - 2 * g0 0 - (s : ℂ) ^ 2 * g2 0)
    (fun s => (((h0 s).add (neg h0 s)).sub_const _).sub ((((hasDerivAt_id s).ofReal_comp).pow 2).mul_const (g2 0))) (by simp; ring) fun s hs => by
    have := b1 s hs
    convert this using 2; simp; ring
  exact (b0 a ⟨ha, le_rfl⟩).trans (le_of_eq (by ring))

/-- **The hop is the Laplacian, up to `3 M a²`.** -/
theorem hop_near {f : Event → ℂ} (h : ContDiff ℝ 4 f) {M : ℝ} {p : Event}
    (hM : ∀ v (s : ℝ), ‖along (st v) (along (st v) (along (st v) (along (st v) f))) (p + s • st v)‖ ≤ M) {a : ℝ} (ha : 0 < a) : ‖hop a f p - lap f p‖ ≤ 3 * M * a ^ 2 := by
  have d1 : ∀ v, ContDiff ℝ 3 (along (st v) f) := fun v => along_smooth (k := 3) (by exact_mod_cast h) _
  have d2 : ∀ v, ContDiff ℝ 2 (along (st v) (along (st v) f)) := fun v => along_smooth (k := 2) (by exact_mod_cast d1 v) _
  have d3 : ∀ v, ContDiff ℝ 1 (along (st v) (along (st v) (along (st v) f))) := fun v => along_smooth (k := 1) (by exact_mod_cast d2 v) _
  have key : ∀ v, ‖f (p + a • st v) + f (p + (-a) • st v) - 2 * f p - (a : ℂ) ^ 2 * along (st v) (along (st v) f) p‖ ≤ 2 * M * a ^ 4 := fun v => by
    have := both_sides (fun s => along_line (h.of_le (by norm_num)) p (st v) s) (fun s => along_line ((d1 v).of_le (by norm_num)) p (st v) s)
      (fun s => along_line ((d2 v).of_le (by norm_num)) p (st v) s) (fun s => along_line (d3 v) p (st v) s) (hM v) ha.le
    simpa using this
  have hs : ∑ v, f (p + a • st v) = ∑ v, f (p + (-a) • st v) := by
    rw [← sum_opp]; refine Finset.sum_congr rfl fun v _ => ?_
    congr 2; refine Prod.ext (by simp [st]) ?_
    simp [st, nb_opp]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e : hop a f p - lap f p = (1 / (8 * (a : ℂ) ^ 2)) * ∑ v, (f (p + a • st v) + f (p + (-a) • st v) - 2 * f p - (a : ℂ) ^ 2 * along (st v) (along (st v) f) p) := by
    rw [hop]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hs, ← Finset.mul_sum, twelve (h.of_le (by norm_num))]
    push_cast; field_simp; ring
  rw [e, norm_mul]
  have n1 : ‖1 / (8 * (a : ℂ) ^ 2)‖ = 1 / (8 * a ^ 2) := by
    rw [show (1 / (8 * (a : ℂ) ^ 2)) = ((1 / (8 * a ^ 2) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [n1]
  calc _ ≤ 1 / (8 * a ^ 2) * ∑ _v : Fin 12, 2 * M * a ^ 4 := mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => key v)) (by positivity)
    _ = 3 * M * a ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp; ring

/-! ## 4. Two states that start together -/

section close
variable {X : Type*} [Fintype X]

/-- **Errors add up and do not grow.** Two states start together, one obeys `i ∂_t u = H u` and the other up to `R` at each point, `H` with real means and the same at both. Then in the mean they differ by at most `R t`. -/
theorem close [Nonempty X] {H : ℝ → (X → ℂ) → X → ℂ} (lin : ∀ t u w x, H t u x - H t w x = H t (fun y => u y - w y) x) (real : ∀ t e, (∑ x, star (e x) * H t e x).im = 0)
    {u w r : ℝ → X → ℂ} {T R : ℝ} (hR : 0 ≤ R) (h0 : ∀ x, u 0 x = w 0 x) (hu : ∀ t ∈ Set.Icc 0 T, ∀ x, HasDerivAt (fun s => u s x) (-Complex.I * H t (u t) x) t)
    (hw : ∀ t ∈ Set.Icc 0 T, ∀ x, HasDerivAt (fun s => w s x) (-Complex.I * H t (w t) x + r t x) t) (hr : ∀ t ∈ Set.Icc 0 T, ∀ x, ‖r t x‖ ≤ R) :
    ∀ t ∈ Set.Icc 0 T, √((∑ x, ‖u t x - w t x‖ ^ 2) / Fintype.card X) ≤ R * t := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t => ∑ x, ‖u t x - w t x‖ ^ 2 := ⟨_, rfl⟩
  have N0 : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have F0 : ∀ t, 0 ≤ F t := fun t => by rw [hF]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have dF : ∀ t ∈ Set.Icc 0 T, HasDerivAt F (-(2 * ∑ x, (star (u t x - w t x) * r t x).re)) t := fun t ht => by
    have h1 : ∀ x, HasDerivAt (fun s => ‖u s x - w s x‖ ^ 2) (2 * (star (u t x - w t x) * (-Complex.I * H t (fun y => u t y - w t y) x - r t x)).re) t := fun x => by
      have h2 := ((hu t ht x).sub (hw t ht x)).norm_sq
      refine h2.congr_deriv ?_
      rw [← lin, Complex.inner, Complex.star_def]
      congr 2; simp only [Pi.sub_apply]; ring
    rw [hF]
    refine (HasDerivAt.fun_sum fun x _ => h1 x).congr_deriv ?_
    have h3 := real t fun y => u t y - w t y
    rw [Complex.im_sum] at h3
    rw [← Finset.mul_sum, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h3]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_sub, Complex.sub_re, show star (u t x - w t x) * (-Complex.I * H t (fun y => u t y - w t y) x) = -Complex.I * (star (u t x - w t x) * H t (fun y => u t y - w t y) x) by ring]
    simp
    ring
  have bF : ∀ t ∈ Set.Icc 0 T, |2 * ∑ x, (star (u t x - w t x) * r t x).re| ≤ 2 * (R * √(Fintype.card X) * √(F t)) := fun t ht => by
    rw [abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ?_ two_pos.le
    have h1 : |∑ x, (star (u t x - w t x) * r t x).re| ≤ ∑ x, ‖u t x - w t x‖ * R := (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun x _ => by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_star]; exact mul_le_mul_of_nonneg_left (hr t ht x) (norm_nonneg _)
    have h2 : ∑ x, ‖u t x - w t x‖ ≤ √(Fintype.card X) * √(F t) := by
      rw [← Real.sqrt_mul N0.le]
      refine Real.le_sqrt_of_sq_le ?_
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset X)) (f := fun x => ‖u t x - w t x‖)
      rw [hF]; simpa using this
    rw [← Finset.sum_mul] at h1
    calc _ ≤ _ := h1
      _ ≤ √(Fintype.card X) * √(F t) * R := mul_le_mul_of_nonneg_right h2 hR
      _ = _ := by ring
  intro t ht
  have key : ∀ δ : ℝ, 0 < δ → √(F t) ≤ δ + R * √(Fintype.card X) * t := fun δ hδ => by
    have pos : ∀ s, 0 < F s + δ ^ 2 := fun s => by have := F0 s; positivity
    have dG : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt (fun s => √(F s + δ ^ 2)) (-(2 * ∑ x, (star (u s x - w s x) * r s x).re) / (2 * √(F s + δ ^ 2))) (Set.Icc 0 T) s := fun s hs =>
      (((dF s hs).add_const (δ ^ 2)).sqrt (pos s).ne').hasDerivWithinAt
    have bG := norm_image_sub_le_of_norm_deriv_le_segment' dG (C := R * √(Fintype.card X)) (fun s hs => by
      have hs' : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.le⟩
      have q : 0 < √(F s + δ ^ 2) := Real.sqrt_pos.2 (pos s)
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * √(F s + δ ^ 2)), div_le_iff₀ (by positivity)]
      refine (bF s hs').trans ?_
      have : √(F s) ≤ √(F s + δ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg δ])
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ R * √(Fintype.card X))
      linarith) t ht
    have z : F 0 = 0 := by rw [hF]; simp [h0]
    rw [z, zero_add, Real.sqrt_sq hδ.le, sub_zero] at bG
    have l : √(F t) ≤ √(F t + δ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg δ])
    linarith [(abs_le.1 (by rwa [Real.norm_eq_abs] at bG)).2]
  have fin : √(F t) ≤ R * √(Fintype.card X) * t := le_of_forall_pos_le_add fun δ hδ => by linarith [key δ hδ]
  have e : (∑ x, ‖u t x - w t x‖ ^ 2) = F t := by rw [hF]
  rw [e, Real.sqrt_div' _ N0.le, div_le_iff₀ (Real.sqrt_pos.2 N0)]
  linarith

end close

/-! ## 5. The box -/

/-- The points of the box, `n` on each side, the sides joined. -/
abbrev Site (n : ℕ) := Fin 3 → ZMod n

/-- The step to the neighbour `v`. -/
def hz (n : ℕ) (v : Fin 12) : Site n := fun i => (nbZ v i : ZMod n)

theorem hz_opp (n : ℕ) (v : Fin 12) : hz n (opp v) = -hz n v := by funext i; simp [hz, nbZ_opp]

/-- **The energy of the hopping particle** of mass `m` at the spacing `a`, in the potential `V`. -/
def en {n : ℕ} (m a : ℝ) (V : Site n → ℝ) (u : Site n → ℂ) (x : Site n) : ℂ :=
  -(1 / (2 * m) : ℝ) * ((1 / (4 * a ^ 2) : ℝ) * ∑ v, (u (x + hz n v) - u x)) + V x * u x

theorem en_sub {n : ℕ} (m a : ℝ) (V : Site n → ℝ) (u w : Site n → ℂ) (x : Site n) : en m a V u x - en m a V w x = en m a V (fun y => u y - w y) x := by
  simp only [en, Finset.sum_sub_distrib]; ring

/-- Its means are real. -/
theorem en_real {n : ℕ} [NeZero n] (m a : ℝ) (V : Site n → ℝ) (e : Site n → ℂ) : (∑ x, star (e x) * en m a V e x).im = 0 := by
  have h1 : star (∑ x, star (e x) * ∑ v, e (x + hz n v)) = ∑ x, star (e x) * ∑ v, e (x + hz n v) := by
    simp only [Finset.mul_sum, star_sum, star_mul', star_star]
    rw [Finset.sum_comm, Finset.sum_comm (s := univ) (t := univ) (f := fun x v => star (e x) * e (x + hz n v)), ← sum_opp]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight (hz n v))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [hz_opp, mul_comm]
  have h2 : (∑ x, star (e x) * ∑ v, e (x + hz n v)).im = 0 := by
    exact Complex.conj_eq_iff_im.1 h1
  have h3 : ∀ x, (star (e x) * e x) = ((‖e x‖ ^ 2 : ℝ) : ℂ) := fun x => by rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
  have h4 : ∑ x, star (e x) * en m a V e x = ((-(1 / (2 * m)) * (1 / (4 * a ^ 2)) : ℝ) : ℂ) * (∑ x, star (e x) * ∑ v, e (x + hz n v)) +
      ((∑ x, (12 * (1 / (2 * m) * (1 / (4 * a ^ 2))) + V x) * ‖e x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.ofReal_mul (12 * (1 / (2 * m) * (1 / (4 * a ^ 2))) + V x), ← h3, en, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [h4, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, h2]; simp

/-- **The hopping state exists**, for every start, when the potential does not change in time. -/
theorem lattice_moves {n : ℕ} [NeZero n] (m a : ℝ) (V : Site n → ℝ) (u₀ : Site n → ℂ) :
    ∃ u : ℝ → Site n → ℂ, u 0 = u₀ ∧ ∀ t x, HasDerivAt (fun s => u s x) (-Complex.I * en m a V (u t) x) t := by
  let A : (Site n → ℂ) →ₗ[ℂ] (Site n → ℂ) :=
    { toFun := fun u x => -Complex.I * en m a V u x
      map_add' := fun u w => by funext x; simp only [en, Pi.add_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
      map_smul' := fun c u => by funext x; simp only [en, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring }
  let B : (Site n → ℂ) →L[ℂ] (Site n → ℂ) := LinearMap.toContinuousLinearMap A
  refine ⟨fun t => NormedSpace.exp (t • B) u₀, (congrArg (fun C : (Site n → ℂ) →L[ℂ] (Site n → ℂ) => NormedSpace.exp C u₀) (zero_smul ℝ B)).trans (by simp only [NormedSpace.exp_zero]; rfl), fun t x => ?_⟩
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) B t)
  have h2 := (((ContinuousLinearMap.apply ℂ (Site n → ℂ) u₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h)
  exact (hasDerivAt_pi.1 h2) x

/-! ## 6. The theorem -/

/-- The point `x` of the box of side `L` at the time `t`. -/
def pos (L : ℝ) {n : ℕ} (t : ℝ) (x : Site n) : Event := (t, fun i => L / n * ((x i).val : ℝ))

theorem along_per {f : Event → ℂ} {c : Event} (h : Function.Periodic f c) (w : Event) : Function.Periodic (along w f) c := fun p => by
  show fderiv ℝ f (p + c) w = fderiv ℝ f p w
  rw [← fderiv_comp_add_right]
  congr 2; exact funext h

/-- A period in each direction is a period for every whole number of steps. -/
theorem per_all {α : Type*} {f : Event → α} {L : ℝ} (h : ∀ i, Function.Periodic f (L • ax i)) (z : Fin 3 → ℤ) (p : Event) : f (p + (0, fun i => L * z i)) = f p := by
  have h1 := (((h 0).zsmul (z 0)).add_period ((h 1).zsmul (z 1))).add_period ((h 2).zsmul (z 2))
  have e : ((0, fun i => L * z i) : Event) = z 0 • L • ax 0 + z 1 • L • ax 1 + z 2 • L • ax 2 := by
    refine Prod.ext (by simp [ax]) ?_
    funext i; fin_cases i <;> simp [ax, mul_comm]
  rw [e]; exact h1 p

/-- A step on the box is a step in space, up to whole turns round the box. -/
theorem step_pos {L : ℝ} {n : ℕ} [NeZero n] (t : ℝ) (x : Site n) (v : Fin 12) : ∃ z : Fin 3 → ℤ, pos L t (x + hz n v) = pos L t x + (L / n) • st v + (0, fun i => L * z i) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h : ∀ i, ∃ z : ℤ, (((x + hz n v) i).val : ℤ) = (x i).val + nbZ v i + n * z := fun i => by
    have e : ((((x + hz n v) i).val : ℤ) : ZMod n) = (((x i).val + nbZ v i : ℤ) : ZMod n) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; rfl
    obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e.symm
    exact ⟨z, by linarith⟩
  choose z hz using h
  refine ⟨z, Prod.ext (by simp [pos, st]) ?_⟩
  funext i
  have := congrArg (fun k : ℤ => (k : ℝ)) (hz i)
  push_cast at this
  simp only [pos, st, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nb_int] at this ⊢
  rw [this]; field_simp

/-- A continuous function with the period `L` in space is bounded over a stretch of time. -/
theorem bounded {f : Event → ℂ} (hf : Continuous f) {L : ℝ} (hL : 0 < L) (h : ∀ i, Function.Periodic f (L • ax i)) (T : ℝ) : ∃ M, 0 ≤ M ∧ ∀ p : Event, p.1 ∈ Set.Icc 0 T → ‖f p‖ ≤ M := by
  have hK : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Set.pi Set.univ fun _ : Fin 3 => Set.Icc (0 : ℝ) L) := isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun p hp => ?_⟩
  have e := per_all h (fun i => -⌊p.2 i / L⌋) p
  rw [← e]
  refine (hM _ ⟨by simpa using hp, fun i _ => ?_⟩).trans (le_max_left _ _)
  have h1 := Int.floor_le (p.2 i / L)
  have h2 := Int.lt_floor_add_one (p.2 i / L)
  rw [le_div_iff₀ hL] at h1
  rw [div_lt_iff₀ hL] at h2
  simp only [Prod.snd_add, Pi.add_apply]
  push_cast
  constructor <;> nlinarith

/-- **Hopping on our lattice follows Schrödinger's equation, in any potential.** Let `ψ` be a smooth solution of `i ∂_t ψ = −(1/2m) ∇² ψ + V ψ` in a box of side `L` with its sides joined, `V` any real function of time and place. There is one number `C` such that for every `n`, a particle
that hops between the neighbours of the lattice with `n` points on a side, in the same potential and from the same start, is at every time `t ≤ T` within `C t/n²` of `ψ`, in the mean over the points. -/
theorem lattice_follows {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (T : ℝ) {ψ : Event → ℂ} {V : Event → ℝ} (smooth : ContDiff ℝ 4 ψ) (per : ∀ i, Function.Periodic ψ (L • ax i))
    (sol : ∀ p : Event, p.1 ∈ Set.Icc 0 T → Complex.I * along (1, 0) ψ p = -(1 / (2 * m) : ℝ) * lap ψ p + V p * ψ p) :
    ∃ C, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (u : ℝ → Site n → ℂ), (∀ x, u 0 x = ψ (pos L 0 x)) →
      (∀ t ∈ Set.Icc 0 T, ∀ x, HasDerivAt (fun s => u s x) (-Complex.I * en m (L / n) (fun y => V (pos L t y)) (u t) x) t) →
      ∀ t ∈ Set.Icc 0 T, √((∑ x, ‖u t x - ψ (pos L t x)‖ ^ 2) / (n : ℝ) ^ 3) ≤ C * t / (n : ℝ) ^ 2 := by
  have c4 : ∀ v, Continuous (along (st v) (along (st v) (along (st v) (along (st v) ψ)))) := fun v =>
    (along_smooth (k := 0) (by exact_mod_cast along_smooth (k := 1) (by exact_mod_cast along_smooth (k := 2) (by exact_mod_cast along_smooth (k := 3) (by exact_mod_cast smooth) (st v)) (st v)) (st v)) (st v)).continuous
  have b4 : ∀ v, ∃ M, 0 ≤ M ∧ ∀ p : Event, p.1 ∈ Set.Icc 0 T → ‖along (st v) (along (st v) (along (st v) (along (st v) ψ))) p‖ ≤ M := fun v =>
    bounded (c4 v) hL (fun i => along_per (along_per (along_per (along_per (per i) _) _) _) _) T
  choose M M0 hM using b4
  have S0 : 0 ≤ ∑ v, M v := Finset.sum_nonneg fun v _ => M0 v
  refine ⟨1 / (2 * m) * (3 * (∑ v, M v) * L ^ 2), by positivity, fun n _ u h0 hu t ht => ?_⟩
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ha : 0 < L / n := by positivity
  have hopW : ∀ t x, (1 / (4 * (L / n) ^ 2) : ℝ) * ∑ v, (ψ (pos L t (x + hz n v)) - ψ (pos L t x)) = hop (L / n) ψ (pos L t x) := fun t x => by
    rw [hop]; congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    obtain ⟨z, e⟩ := step_pos (L := L) t x v
    rw [e, per_all per]
  have key := close (X := Site n) (H := fun t => en m (L / n) fun y => V (pos L t y)) (fun t u w x => en_sub _ _ _ u w x) (fun t e => en_real _ _ _ e)
    (u := u) (w := fun t x => ψ (pos L t x)) (r := fun t x => -Complex.I * ((1 / (2 * m) : ℝ) * (hop (L / n) ψ (pos L t x) - lap ψ (pos L t x)))) (T := T)
    (R := 1 / (2 * m) * (3 * (∑ v, M v) * (L / n) ^ 2)) (by positivity) h0 hu (fun t ht x => ?_) (fun t ht x => ?_) t ht
  · have e : (Fintype.card (Site n) : ℝ) = (n : ℝ) ^ 3 := by simp [Fintype.card_pi, ZMod.card]
    rw [e] at key
    refine key.trans (le_of_eq ?_)
    field_simp
  · have h1 := along_line (smooth.of_le (by norm_num)) (pos L 0 x) ((1, 0) : Event) t
    have e : ∀ s : ℝ, pos L 0 x + s • ((1, 0) : Event) = pos L s x := fun s => Prod.ext (by simp [pos]) (by simp [pos])
    simp only [e] at h1
    refine h1.congr_deriv ?_
    have h2 := sol (pos L t x) ht
    have h3 : along (1, 0) ψ (pos L t x) = -Complex.I * (Complex.I * along (1, 0) ψ (pos L t x)) := by rw [← mul_assoc, neg_mul, Complex.I_mul_I]; ring
    rw [h3, h2, en, hopW]; ring
  · rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (hop_near smooth (fun v s => ?_) ha) (by positivity)
    exact (hM v _ (by simpa [pos, st] using ht)).trans (Finset.single_le_sum (fun v _ => M0 v) (Finset.mem_univ v))

end RH.SchrodingerJoin

#print axioms RH.SchrodingerJoin.hop_near
#print axioms RH.SchrodingerJoin.close
#print axioms RH.SchrodingerJoin.lattice_moves
#print axioms RH.SchrodingerJoin.lattice_follows
