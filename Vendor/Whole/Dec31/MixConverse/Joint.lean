import Vendor.Whole.Dec31.MixConverse.Cut

/-!
# Fields known together put the state on the union of the paths

Fourth file of the converse for mixtures. At one time, let the means of all products of the fields tend to those of a mixture of paths `u i` with weights `w i`.

* **`on_union`**: the part of the state that is far from every path tends to zero.
* **`mass_apart`**: if some fields tell the path `i` from those outside a set `J`, then the part of the state away from the paths outside `J` has at least a fixed size, as soon as `w i > 0`.

The means of the fields one by one would not do: a state can agree with one path in one field and with another path in another field.
Why products are enough: a product of sums of `|e^{iΦ} − c|²` is a finite sum of products of fields.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.MixConverse

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit RH.GravityLaw.EinsteinLimit

open scoped Topology InnerProductSpace ComplexConjugate

variable {L : ℝ}

/-- The exponential of a field, as a function of the positions. -/
def ev (L : ℝ) (n : ℕ) (a : ℕ × Test L) (z : Fin (n + 1) → ℍ) : ℂ := Complex.exp ((smear L (fun _ => obsO) n a.1 a.2 z : ℂ) * Complex.I)
/-- Its value on a path. -/
def pv (L : ℝ) (u : ℝ → ℍ) (a : ℕ × Test L) : ℂ := Complex.exp (((∫ θ in (0 : ℝ)..L, a.2.1 θ * (obsO a.1).1 (u θ) : ℝ) : ℂ) * Complex.I)

theorem ev_norm (n : ℕ) (a : ℕ × Test L) (z : Fin (n + 1) → ℍ) : ‖ev L n a z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem pv_norm (u : ℝ → ℍ) (a : ℕ × Test L) : ‖pv L u a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem ev_cont (n : ℕ) (a : ℕ × Test L) : Continuous (ev L n a) := Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (smear L (fun _ => obsO) n a.1 a.2).continuous).mul continuous_const)

theorem conj_exp (r : ℝ) : conj (Complex.exp ((r : ℂ) * Complex.I)) = Complex.exp (((-r : ℝ) : ℂ) * Complex.I) := by rw [← Complex.exp_conj]; simp

theorem ev_neg (n : ℕ) (a : ℕ × Test L) (z : Fin (n + 1) → ℍ) : ev L n (a.1, -a.2) z = conj (ev L n a z) := by
  rw [ev, ev, conj_exp]
  congr 3
  rw [smear_apply, smear_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by show L / (n + 1) * (-(a.2.1 _)) * _ = _; ring

theorem pv_neg (u : ℝ → ℍ) (a : ℕ × Test L) : pv L u (a.1, -a.2) = conj (pv L u a) := by
  rw [pv, pv, conj_exp]
  congr 3
  rw [← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun θ _ => by show (-(a.2.1 θ)) * _ = _; ring

/-- The square of the distance of two numbers of modulus one. -/
theorem sq_dist {e c : ℂ} (he : ‖e‖ = 1) (hc : ‖c‖ = 1) : ((‖e - c‖ ^ 2 : ℝ) : ℂ) = 2 - conj c * e - c * conj e := by
  have h1 : e * conj e = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]; norm_num
  have h2 : c * conj c = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub]
  linear_combination h1 + h2

/-- The mean of a function of the positions. -/
def mean {n : ℕ} (g : (Fin (n + 1) → ℍ) → ℂ) (y : HN (n + 1)) : ℂ := ∫ z, g z * ((‖y z‖ ^ 2 : ℝ) : ℂ) ∂muN (n + 1)

theorem int_sq {n : ℕ} (y : HN n) : Integrable (fun z => ‖y z‖ ^ 2) (muN n) := (norm_sq_int (ae_eq_refl (y : (Fin n → ℍ) → ℂ))).2

theorem mean_int {n : ℕ} {g : (Fin (n + 1) → ℍ) → ℂ} (hg : Continuous g) {C : ℝ} (hC : ∀ z, ‖g z‖ ≤ C) (y : HN (n + 1)) : Integrable (fun z => g z * ((‖y z‖ ^ 2 : ℝ) : ℂ)) (muN (n + 1)) :=
  (int_sq y).ofReal.bdd_mul hg.aestronglyMeasurable (ae_of_all _ hC)

theorem prod_ev_norm (n : ℕ) (l : List (ℕ × Test L)) (z : Fin (n + 1) → ℍ) : ‖(l.map fun a => ev L n a z).prod‖ = 1 := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons, norm_mul, ev_norm, ih, one_mul]

theorem prod_ev_cont (n : ℕ) (l : List (ℕ × Test L)) : Continuous fun z : Fin (n + 1) → ℍ => (l.map fun a => ev L n a z).prod := by
  induction l with
  | nil => simpa using continuous_const
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (ev_cont n a).mul ih

variable {N : ℝ → ℕ} {ι : Type*} [Fintype ι]

/-- A family of functions of the positions whose products with fields have in the limit the mean over the paths. -/
structure Good (L : ℝ) (y : ∀ ħ, HN (N ħ + 1)) (w : ι → ℝ) (u : ι → ℝ → ℍ) (g : ∀ ħ, (Fin (N ħ + 1) → ℍ) → ℂ) (a : ι → ℂ) : Prop where
  cont : ∀ ħ, Continuous (g ħ)
  bd : ∃ C : ℝ, ∀ ħ z, ‖g ħ z‖ ≤ C
  lim : ∀ l : List (ℕ × Test L), Tendsto (fun ħ => mean (fun z => g ħ z * (l.map fun b => ev L (N ħ) b z).prod) (y ħ)) (𝓝[>] 0) (𝓝 (∑ i, (w i : ℂ) * (a i * (l.map (pv L (u i))).prod)))

namespace Good
variable {y : ∀ ħ, HN (N ħ + 1)} {w : ι → ℝ} {u : ι → ℝ → ℍ} {g g' : ∀ ħ, (Fin (N ħ + 1) → ℍ) → ℂ} {a a' : ι → ℂ}

theorem lin (h : Good L y w u g a) (h' : Good L y w u g' a') (α β : ℂ) : Good L y w u (fun ħ z => α * g ħ z + β * g' ħ z) fun i => α * a i + β * a' i := by
  obtain ⟨C, hC⟩ := h.bd
  obtain ⟨C', hC'⟩ := h'.bd
  refine ⟨fun ħ => (continuous_const.mul (h.cont ħ)).add (continuous_const.mul (h'.cont ħ)), ⟨‖α‖ * C + ‖β‖ * C', fun ħ z => (norm_add_le _ _).trans ?_⟩, fun l => ?_⟩
  · rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hC ħ z) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (hC' ħ z) (norm_nonneg _))
  · have h1 := ((h.lim l).const_mul α).add ((h'.lim l).const_mul β)
    refine (h1.congr fun ħ => ?_).congr' .rfl |>.trans_eq ?_
    · have i1 := mean_int (g := fun z => g ħ z * (l.map fun b => ev L (N ħ) b z).prod) ((h.cont ħ).mul (prod_ev_cont _ l)) (C := C) (fun z => by rw [norm_mul, prod_ev_norm, mul_one]; exact hC ħ z) (y ħ)
      have i2 := mean_int (g := fun z => g' ħ z * (l.map fun b => ev L (N ħ) b z).prod) ((h'.cont ħ).mul (prod_ev_cont _ l)) (C := C') (fun z => by rw [norm_mul, prod_ev_norm, mul_one]; exact hC' ħ z) (y ħ)
      rw [mean, mean, mean, ← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul α) (i2.const_mul β)]
      exact integral_congr_ae (ae_of_all _ fun z => by simp only; ring)
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

theorem mul_ev (h : Good L y w u g a) (b : ℕ × Test L) : Good L y w u (fun ħ z => g ħ z * ev L (N ħ) b z) fun i => a i * pv L (u i) b := by
  obtain ⟨C, hC⟩ := h.bd
  refine ⟨fun ħ => (h.cont ħ).mul (ev_cont _ b), ⟨C, fun ħ z => by rw [norm_mul, ev_norm, mul_one]; exact hC ħ z⟩, fun l => ?_⟩
  simpa only [List.map_cons, List.prod_cons, mul_assoc] using h.lim (b :: l)

theorem zero : Good L y w u (fun _ _ => 0) fun _ => 0 := ⟨fun _ => continuous_const, ⟨0, fun _ _ => by simp⟩, fun l => by simpa [mean] using tendsto_const_nhds⟩

/-- The square of the distance of a field from a number. -/
theorem mul_sq (h : Good L y w u g a) (b : ℕ × Test L) {c : ℂ} (hc : ‖c‖ = 1) : Good L y w u (fun ħ z => g ħ z * ((‖ev L (N ħ) b z - c‖ ^ 2 : ℝ) : ℂ)) fun i => a i * ((‖pv L (u i) b - c‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := (h.lin ((h.mul_ev b).lin (h.mul_ev (b.1, -b.2)) (conj c) c) 2 (-1))
  convert h1 using 3
  · rw [sq_dist (ev_norm _ _ _) hc, ev_neg]; ring
  · rw [sq_dist (pv_norm _ _) hc, pv_neg]; ring

theorem mul_sum (h : Good L y w u g a) {J : Type*} (s : Finset J) (F : J → ℕ × Test L) (c : J → ℂ) (hc : ∀ k, ‖c k‖ = 1) :
    Good L y w u (fun ħ z => g ħ z * ((∑ k ∈ s, ‖ev L (N ħ) (F k) z - c k‖ ^ 2 : ℝ) : ℂ)) fun i => a i * ((∑ k ∈ s, ‖pv L (u i) (F k) - c k‖ ^ 2 : ℝ) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (L := L) (y := y) (w := w) (u := u)
  | insert k s hk ih =>
    have h1 := (h.mul_sq (F k) (hc k)).lin ih 1 1
    convert h1 using 3
    · rw [Finset.sum_insert hk]; push_cast; ring
    · rw [Finset.sum_insert hk]; push_cast; ring

theorem prod_sum (h : Good L y w u (fun _ _ => 1) fun _ => 1) {J : Type*} {I : Type*} (R : Finset I) (s : I → Finset J) (F : I → J → ℕ × Test L) (c : I → J → ℂ) (hc : ∀ r k, ‖c r k‖ = 1) :
    Good L y w u (fun ħ z => ((∏ r ∈ R, ∑ k ∈ s r, ‖ev L (N ħ) (F r k) z - c r k‖ ^ 2 : ℝ) : ℂ)) fun i => ((∏ r ∈ R, ∑ k ∈ s r, ‖pv L (u i) (F r k) - c r k‖ ^ 2 : ℝ) : ℂ) := by
  classical
  induction R using Finset.induction_on with
  | empty => simpa using h
  | insert r R hr ih =>
    have h1 := ih.mul_sum (s r) (F r) (c r) (hc r)
    convert h1 using 3
    · rw [Finset.prod_insert hr, mul_comm]; push_cast; rfl
    · rw [Finset.prod_insert hr, mul_comm]; push_cast; rfl

/-- The limit as an integral of real functions. -/
theorem real_lim {G : ∀ ħ, (Fin (N ħ + 1) → ℍ) → ℝ} {b : ι → ℝ} (h : Good L y w u (fun ħ z => ((G ħ z : ℝ) : ℂ)) fun i => ((b i : ℝ) : ℂ)) :
    Tendsto (fun ħ => ∫ z, G ħ z * ‖y ħ z‖ ^ 2 ∂muN (N ħ + 1)) (𝓝[>] 0) (𝓝 (∑ i, w i * b i)) := by
  have h1 := (Complex.continuous_re.tendsto _).comp (h.lim [])
  have e : (∑ i, (w i : ℂ) * (((b i : ℝ) : ℂ) * (([] : List (ℕ × Test L)).map (pv L (u i))).prod)).re = ∑ i, w i * b i := by
    rw [Complex.re_sum]; exact Finset.sum_congr rfl fun i _ => by simp
  rw [e] at h1
  refine h1.congr fun ħ => ?_
  show (mean _ _).re = _
  simp only [mean, List.map_nil, List.prod_nil, mul_one, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, Complex.ofReal_re]
end Good

/-! ## 2. Near a path and far from it -/

/-- **Far from a path some field shows it.** -/
theorem detect (hL : 0 < L) {u : ℝ → ℍ} (hu : Continuous u) (hin : ∀ θ, u θ ∈ tile) {ρ : ℝ} (hρ : 0 < ρ) (M : ℝ) : ∃ (s : Finset (ℕ × ℝ)) (F : ℕ × ℝ → ℕ × Test L) (ε : ℝ), 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ z : Fin (n + 1) → ℍ, (∀ j, z j ∈ tile) →
    ((n : ℝ) + 1) * coupling z ≤ M → z ∈ far ρ (fun j : Fin (n + 1) => (u (j * (L / ((n : ℝ) + 1))) : ℂ)) → ε ≤ ∑ k ∈ s, ‖ev L n (F k) z - pv L u (F k)‖ ^ 2 := by
  obtain ⟨S, Q, r, d, hd, hdet⟩ := far_detect hL hu hin hρ M
  -- one scale for all the fields
  have hsc : ∀ a : ℕ × ℝ, ∃ s : ℝ, 0 < s ∧ ∀ (n : ℕ) (z : Fin (n + 1) → ℍ), s * |smear L (fun _ => obsO) n a.1 (bump hL a.2 r) z - ∫ θ in (0 : ℝ)..L, (bump hL a.2 r).1 θ * (obsO a.1).1 (u θ)| ≤ 1 := fun a => by
    obtain ⟨B, hB0, hB⟩ := test_bound hL (bump hL a.2 r)
    obtain ⟨c, hc⟩ : ∃ c, c = ∫ θ in (0 : ℝ)..L, (bump hL a.2 r).1 θ * (obsO a.1).1 (u θ) := ⟨_, rfl⟩
    refine ⟨1 / (L * B * ‖(obsO a.1).1‖ + |c| + 1), by positivity, fun n z => ?_⟩
    rw [← hc, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    have h1 : |smear L (fun _ => obsO) n a.1 (bump hL a.2 r) z| ≤ L * B * ‖(obsO a.1).1‖ := by
      rw [smear_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => (?_ : _ ≤ L / ((n : ℝ) + 1) * (B * ‖(obsO a.1).1‖))).trans (le_of_eq ?_))
      · rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < L / ((n : ℝ) + 1)), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hB _) ((obsO a.1).1.norm_coe_le_norm _) (abs_nonneg _) hB0) (by positivity)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp
    have h2 := abs_sub (smear L (fun _ => obsO) n a.1 (bump hL a.2 r) z) c
    linarith
  choose s hs hs1 using hsc
  have hmin : ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ S ×ˢ Q, ε ≤ (s a * d a.2 / 2) ^ 2 := by
    have hp : ∀ a ∈ S ×ˢ Q, 0 < (s a * d a.2 / 2) ^ 2 := fun a ha => by have := hs a; have := hd a.2 (Finset.mem_product.1 ha).2; positivity
    rcases (S ×ˢ Q).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun a ha => by rw [h] at ha; exact absurd ha (Finset.notMem_empty a)⟩
    · obtain ⟨a, ha, hm⟩ := (S ×ˢ Q).exists_min_image (fun a => (s a * d a.2 / 2) ^ 2) h
      exact ⟨_, hp a ha, hm⟩
  obtain ⟨ε, hε, hεm⟩ := hmin
  refine ⟨S ×ˢ Q, fun a => (a.1, s a • bump hL a.2 r), ε, hε, ?_⟩
  filter_upwards [hdet] with n hn z hz hM hfar
  obtain ⟨v, hv, q, hq, hD⟩ := hn z hz hM hfar
  have ha : (v, q) ∈ S ×ˢ Q := Finset.mem_product.2 ⟨hv, hq⟩
  refine ((hεm _ ha).trans ?_).trans (Finset.single_le_sum (f := fun k : ℕ × ℝ => ‖ev L n (k.1, s k • bump hL k.2 r) z - pv L u (k.1, s k • bump hL k.2 r)‖ ^ 2) (fun _ _ => sq_nonneg _) ha)
  have hsp := hs (v, q)
  have hdp := hd q hq
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  obtain ⟨X, hX⟩ : ∃ X, X = smear L (fun _ => obsO) n v (bump hL q r) z := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ θ in (0 : ℝ)..L, (bump hL q r).1 θ * (obsO v).1 (u θ) := ⟨_, rfl⟩
  have h1 := hs1 (v, q) n z
  simp only at h1
  rw [← hX, ← hc] at h1 hD
  have e1 : ev L n (v, s (v, q) • bump hL q r) z = Complex.exp (((s (v, q) * X : ℝ) : ℂ) * Complex.I) := by
    rw [ev, hX]; congr 3
    rw [smear_apply, smear_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by show L / (n + 1) * (s (v, q) * (bump hL q r).1 _) * _ = _; ring
  have e2 : pv L u (v, s (v, q) • bump hL q r) = Complex.exp (((s (v, q) * c : ℝ) : ℂ) * Complex.I) := by
    rw [pv, hc]; congr 3
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ => by show (s (v, q) * (bump hL q r).1 θ) * _ = _; ring
  have e3 : ‖ev L n (v, s (v, q) • bump hL q r) z - pv L u (v, s (v, q) • bump hL q r)‖ = ‖Complex.exp (Complex.I * ((s (v, q) * (X - c) : ℝ) : ℂ)) - 1‖ := by
    have : ev L n (v, s (v, q) • bump hL q r) z - pv L u (v, s (v, q) • bump hL q r) = pv L u (v, s (v, q) • bump hL q r) * (Complex.exp (Complex.I * ((s (v, q) * (X - c) : ℝ) : ℂ)) - 1) := by
      rw [e1, e2, mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [this, norm_mul, pv_norm, one_mul]
  have h2 := abs_le_two_mul_norm_exp (t := s (v, q) * (X - c)) (by rw [abs_mul, abs_of_pos hsp]; exact h1)
  rw [e3]
  rw [abs_mul, abs_of_pos hsp] at h2
  have := mul_le_mul_of_nonneg_left hD hsp.le
  simp only
  linarith

/-- **Near a path a field has the value of the path.** -/
theorem near_field (hL : 0 < L) {u : ℝ → ℍ} (hu : Continuous u) (a : ℕ × Test L) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n : ℕ in atTop, ∀ z : Fin (n + 1) → ℍ, z ∉ far ρ (fun j : Fin (n + 1) => (u (j * (L / ((n : ℝ) + 1))) : ℂ)) → ‖ev L n a z - pv L u a‖ ≤ ε := by
  obtain ⟨H, hH0, hH⟩ := test_bound hL a.2
  obtain ⟨ρ, hρ, hmod⟩ := modulus (obsO a.1).1.continuous ((isCompact_Icc (a := (0 : ℝ)) (b := L)).image hu) (show 0 < ε / (2 * (L * H + 1)) by positivity)
  have hr := (tendsto_riemann hL (a.2.2.1.continuous.mul ((obsO a.1).1.continuous.comp hu))).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hr] with n hn z hz
  have h0 : ∀ j : Fin (n + 1), ‖(z j : ℂ) - u (j * (L / ((n : ℝ) + 1)))‖ < ρ := fun j => not_le.1 fun h => hz ⟨j, h⟩
  have hle : ∀ s t : ℝ, ‖Complex.exp ((s : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I)‖ ≤ |s - t| := fun s t => by
    have e : Complex.exp ((s : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((s - t : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  refine (hle _ _).trans ?_
  have h1 : |smear L (fun _ => obsO) n a.1 a.2 z - ∑ i : Fin (n + 1), L / ((n : ℝ) + 1) * (a.2.1 (i * (L / (n + 1))) * (obsO a.1).1 (u (i * (L / (n + 1)))))| ≤ ε / 2 := by
    rw [smear_apply, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => (?_ : _ ≤ L / ((n : ℝ) + 1) * (H * (ε / (2 * (L * H + 1)))))).trans ?_)
    · rw [show L / ((n : ℝ) + 1) * a.2.1 (i * (L / (n + 1))) * (obsO a.1).1 (z i) - L / ((n : ℝ) + 1) * (a.2.1 (i * (L / (n + 1))) * (obsO a.1).1 (u (i * (L / (n + 1))))) =
        L / ((n : ℝ) + 1) * (a.2.1 (i * (L / (n + 1))) * ((obsO a.1).1 (z i) - (obsO a.1).1 (u (i * (L / (n + 1)))))) by ring, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < L / ((n : ℝ) + 1))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hH _) (hmod _ ⟨_, site_mem hL i, rfl⟩ _ (h0 i)).le (abs_nonneg _) hH0) (by positivity)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have e1 : ((n + 1 : ℕ) : ℝ) * (L / ((n : ℝ) + 1) * (H * (ε / (2 * (L * H + 1))))) = L * H * (ε / (2 * (L * H + 1))) := by push_cast; field_simp
      rw [e1, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hL.le hH0]
  have h2 := abs_sub_le (smear L (fun _ => obsO) n a.1 a.2 z) (∑ i : Fin (n + 1), L / ((n : ℝ) + 1) * (a.2.1 (i * (L / (n + 1))) * (obsO a.1).1 (u (i * (L / (n + 1)))))) (∫ θ in (0 : ℝ)..L, a.2.1 θ * (obsO a.1).1 (u θ))
  have h3 : |∑ i : Fin (n + 1), L / ((n : ℝ) + 1) * (a.2.1 (i * (L / (n + 1))) * (obsO a.1).1 (u (i * (L / (n + 1))))) - ∫ θ in (0 : ℝ)..L, a.2.1 θ * (obsO a.1).1 (u θ)| < ε / 2 := hn
  linarith

/-! ## 3. The state is on the union -/

/-- Far from every path of a set. -/
def bad (L : ℝ) (ρ : ℝ) (u : ι → ℝ → ℍ) (n : ℕ) : Set (Fin (n + 1) → ℍ) := ⋂ i, far ρ fun j : Fin (n + 1) => (u i (j * (L / ((n : ℝ) + 1))) : ℂ)
omit [Fintype ι] in
theorem meas_bad [Countable ι] (ρ : ℝ) (u : ι → ℝ → ℍ) (n : ℕ) : MeasurableSet (bad L ρ u n) := MeasurableSet.iInter fun _ => measurableSet_far _ _
/-- Near one of the paths of `R`. -/
def nearR (L : ℝ) (ρ : ℝ) (u : ι → ℝ → ℍ) (R : Finset ι) (n : ℕ) : Set (Fin (n + 1) → ℍ) := ⋃ i ∈ R, (far ρ fun j : Fin (n + 1) => (u i (j * (L / ((n : ℝ) + 1))) : ℂ))ᶜ
omit [Fintype ι] in
theorem meas_nearR (ρ : ℝ) (u : ι → ℝ → ℍ) (R : Finset ι) (n : ℕ) : MeasurableSet (nearR L ρ u R n) := Finset.measurableSet_biUnion _ fun _ _ => (measurableSet_far _ _).compl

theorem ind_sq {n : ℕ} {A : Set (Fin n → ℍ)} (hA : MeasurableSet A) (y : HN n) : ‖indV hA y‖ ^ 2 = ∫ z in A, ‖y z‖ ^ 2 ∂muN n := by
  rw [(norm_sq_int (indV_ae hA y)).1, ← integral_indicator hA]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ A
  · simp only [indicator_of_mem hz]
  · simp only [indicator_of_notMem hz, norm_zero]; norm_num

variable {y : ∀ ħ, HN (N ħ + 1)} {w : ι → ℝ} {u : ι → ℝ → ℍ}

/-- **The state is on the union of the paths.** -/
theorem on_union (hL : 0 < L) (hN : Tendsto N (𝓝[>] 0) atTop) (hu : ∀ i, Continuous (u i)) (hin : ∀ i θ, u i θ ∈ tile) (h1 : Good L y w u (fun _ _ => 1) fun _ => 1)
    {E : ℝ} (hE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∃ q : QN (N ħ + 1), embN (N ħ + 1) q = y ħ ∧ ((N ħ : ℝ) + 1) * meanV (y ħ) ≤ E) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun ħ => ‖indV (meas_bad (L := L) ρ u (N ħ)) (y ħ)‖) (𝓝[>] 0) (𝓝 0) := by
  classical
  refine Metric.tendsto_nhds.2 fun e he => ?_
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 4 * (|E| + 1) / e ^ 2 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  choose s F ε hε hdet using fun i => detect hL (hu i) (hin i) hρ M
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ∀ ħ, (Fin (N ħ + 1) → ℍ) → ℝ, Φ = fun ħ z => ∏ r ∈ (Finset.univ : Finset ι), ∑ k ∈ s r, ‖ev L (N ħ) (F r k) z - pv L (u r) (F r k)‖ ^ 2 := ⟨_, rfl⟩
  have hg := h1.prod_sum Finset.univ s F (fun r k => pv L (u r) (F r k)) fun _ _ => pv_norm _ _
  have hlim := hg.real_lim
  have hz : ∑ i, w i * ∏ r, ∑ k ∈ s r, ‖pv L (u i) (F r k) - pv L (u r) (F r k)‖ ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (Finset.sum_eq_zero fun k _ => by rw [sub_self, norm_zero]; norm_num), mul_zero]
  rw [hz] at hlim
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀, ε₀ = ∏ i, ε i := ⟨_, rfl⟩
  have hε₀0 : 0 < ε₀ := hε₀ ▸ Finset.prod_pos fun i _ => hε i
  have hsm := hlim.eventually (gt_mem_nhds (show 0 < ε₀ * (e ^ 2 / 4) by positivity))
  filter_upwards [hE, hsm, hN.eventually (eventually_all.2 hdet)] with ħ ⟨q, hq, hE'⟩ h2 h3
  obtain ⟨B, hBd⟩ : ∃ B : Set (Fin (N ħ + 1) → ℍ), B = {z | ε₀ ≤ Φ ħ z} := ⟨_, rfl⟩
  have hcΦ : Continuous (Φ ħ) := by
    rw [hΦ]; exact continuous_finsetProd _ fun r _ => continuous_finsetSum _ fun k _ => (((ev_cont _ _).sub continuous_const).norm).pow 2
  have hΦ0 : ∀ z, 0 ≤ Φ ħ z := fun z => by rw [hΦ]; exact Finset.prod_nonneg fun r _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hB : MeasurableSet B := hBd ▸ (isClosed_le continuous_const hcΦ).measurableSet
  have h4 := norm_sq_indV_le (y ħ) ({()} : Finset Unit) (meas_bad (L := L) ρ u (N ħ)) (measurableSet_coupling ((N ħ : ℝ) + 1) M) (fun _ => hB) (by
    filter_upwards [ae_mem_tile (N ħ + 1)] with z hz hzf
    by_cases hc : M < ((N ħ : ℝ) + 1) * coupling z
    · exact Or.inl hc
    · refine Or.inr ⟨(), Finset.mem_singleton_self _, ?_⟩
      rw [hBd, hΦ, hε₀]
      exact Finset.prod_le_prod (fun i _ => (hε i).le) fun i _ => h3 i z hz (not_lt.1 hc) (mem_iInter.1 hzf i))
  rw [Finset.sum_singleton] at h4
  have h5 : ‖indV (measurableSet_coupling ((N ħ : ℝ) + 1) M) (y ħ)‖ ^ 2 ≤ e ^ 2 / 4 := by
    have h5 := norm_sq_coupling_le q (k := (N ħ : ℝ) + 1) (M := M) (by positivity)
    rw [hq] at h5
    have h6 : M * (e ^ 2 / 4) = |E| + 1 := by rw [hM]; field_simp
    refine le_of_mul_le_mul_left ((h5.trans hE').trans ?_) hM0
    rw [h6]; linarith [le_abs_self E]
  have hb : ∃ C, ∀ z, ‖Φ ħ z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hg.bd
    exact ⟨C, fun z => by have := hC ħ z; rw [Complex.norm_real] at this; rw [hΦ]; exact this⟩
  obtain ⟨C, hC⟩ := hb
  have iΦ : Integrable (fun z => Φ ħ z * ‖y ħ z‖ ^ 2) (muN (N ħ + 1)) := (int_sq (y ħ)).bdd_mul hcΦ.aestronglyMeasurable (ae_of_all _ hC)
  have h6 : ε₀ * ‖indV hB (y ħ)‖ ^ 2 ≤ ∫ z, Φ ħ z * ‖y ħ z‖ ^ 2 ∂muN (N ħ + 1) := by
    rw [ind_sq, ← integral_const_mul]
    refine le_trans (setIntegral_mono_on ((int_sq (y ħ)).integrableOn.const_mul _) iΦ.integrableOn hB fun z hz => ?_) (setIntegral_le_integral iΦ (ae_of_all _ fun z => mul_nonneg (hΦ0 z) (sq_nonneg _)))
    exact mul_le_mul_of_nonneg_right (by rw [hBd] at hz; exact hz) (sq_nonneg _)
  have h7 : ‖indV hB (y ħ)‖ ^ 2 < e ^ 2 / 4 := by
    refine lt_of_mul_lt_mul_left (h6.trans_lt ?_) hε₀0.le
    rw [hΦ]; exact h2
  rw [dist_zero_right, norm_norm]
  refine lt_of_pow_lt_pow_left₀ 2 he.le ?_
  have : 0 < e ^ 2 := by positivity
  linarith

/-- **Away from the other paths there is a fixed part of the state.** -/
theorem mass_apart (hL : 0 < L) (hN : Tendsto N (𝓝[>] 0) atTop) (hu : ∀ i, Continuous (u i)) (h1 : Good L y w u (fun _ _ => 1) fun _ => 1) (hy : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖y ħ‖ ≤ 1) (hw : ∀ i, 0 ≤ w i) {i : ι} (hi : 0 < w i) (R : Finset ι)
    (hR : ∀ r ∈ R, ∃ a : ℕ × Test L, pv L (u i) a ≠ pv L (u r) a) :
    ∃ ρ m : ℝ, 0 < ρ ∧ 0 < m ∧ ∀ᶠ ħ in 𝓝[>] (0 : ℝ), m ≤ ‖y ħ - indV (meas_nearR (L := L) ρ u R (N ħ)) (y ħ)‖ ^ 2 := by
  classical
  have hR' : ∀ r, ∃ a : ℕ × Test L, r ∈ R → pv L (u i) a ≠ pv L (u r) a := fun r => by
    by_cases h : r ∈ R
    · obtain ⟨a, ha⟩ := hR r h; exact ⟨a, fun _ => ha⟩
    · exact ⟨(0, 0), fun h' => absurd h' h⟩
  choose a ha using hR'
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ∀ ħ, (Fin (N ħ + 1) → ℍ) → ℝ, Φ = fun ħ z => ∏ r ∈ R, ∑ k ∈ ({()} : Finset Unit), ‖ev L (N ħ) (a r) z - pv L (u r) (a r)‖ ^ 2 := ⟨_, rfl⟩
  have hlim := (h1.prod_sum R (fun _ => ({()} : Finset Unit)) (fun r _ => a r) (fun r _ => pv L (u r) (a r)) fun _ _ => pv_norm _ _).real_lim
  obtain ⟨c, hc⟩ : ∃ c, c = w i * ∏ r ∈ R, ∑ k ∈ ({()} : Finset Unit), ‖pv L (u i) (a r) - pv L (u r) (a r)‖ ^ 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    refine mul_pos hi (Finset.prod_pos fun r hr => ?_)
    rw [Finset.sum_singleton]
    have := norm_pos_iff.2 (sub_ne_zero.2 (ha r hr)); positivity
  have hcl : c ≤ ∑ k, w k * ∏ r ∈ R, ∑ _k ∈ ({()} : Finset Unit), ‖pv L (u k) (a r) - pv L (u r) (a r)‖ ^ 2 := by
    rw [hc]
    exact Finset.single_le_sum (f := fun k => w k * ∏ r ∈ R, ∑ _k ∈ ({()} : Finset Unit), ‖pv L (u k) (a r) - pv L (u r) (a r)‖ ^ 2)
      (fun k _ => mul_nonneg (hw k) (Finset.prod_nonneg fun r _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)) (Finset.mem_univ i)
  have hev := hlim.eventually (lt_mem_nhds (show c / 2 < _ from (half_lt_self hc0).trans_le hcl))
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℝ, m₀ = 4 ^ R.card := ⟨_, rfl⟩
  have hm₀1 : 1 ≤ m₀ := hm₀ ▸ one_le_pow₀ (by norm_num)
  obtain ⟨e, hed⟩ : ∃ e, e = min 1 (c / (4 * m₀)) := ⟨_, rfl⟩
  have he : 0 < e := by rw [hed]; positivity
  have he1 : e ≤ 1 := hed ▸ min_le_left _ _
  have he2 : e * m₀ ≤ c / 4 := by
    have := mul_le_mul_of_nonneg_right (hed ▸ min_le_right 1 (c / (4 * m₀)) : e ≤ c / (4 * m₀)) (by linarith : 0 ≤ m₀)
    refine this.trans (le_of_eq ?_); field_simp
  choose ρ hρ hnear using fun r => near_field hL (hu r) (a r) he
  have hmin : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ r, ρ₀ ≤ ρ r := by
    have : Nonempty ι := ⟨i⟩
    obtain ⟨r, hr⟩ := Finite.exists_min ρ
    exact ⟨ρ r, hρ r, hr⟩
  obtain ⟨ρ₀, hρ₀, hρm⟩ := hmin
  refine ⟨ρ₀, c / (4 * m₀), hρ₀, by positivity, ?_⟩
  filter_upwards [hev, hy, hN.eventually (eventually_all.2 hnear)] with ħ h2 h3 h4
  have h2 : c / 2 < ∫ z, Φ ħ z * ‖y ħ z‖ ^ 2 ∂muN (N ħ + 1) := by rw [hΦ]; exact h2
  have b4 : ∀ r z, ‖ev L (N ħ) (a r) z - pv L (u r) (a r)‖ ^ 2 ≤ 4 := fun r z => by
    have := norm_sub_le (ev L (N ħ) (a r) z) (pv L (u r) (a r))
    rw [ev_norm, pv_norm] at this
    nlinarith [norm_nonneg (ev L (N ħ) (a r) z - pv L (u r) (a r))]
  have hΦ0 : ∀ z, 0 ≤ Φ ħ z := fun z => by rw [hΦ]; exact Finset.prod_nonneg fun r _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hΦ1 : ∀ z, Φ ħ z ≤ m₀ := fun z => by
    rw [hΦ, hm₀, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun r _ => Finset.sum_nonneg fun k _ => sq_nonneg _) fun r _ => by rw [Finset.sum_singleton]; exact b4 r z
  have hΦ2 : ∀ z ∈ nearR L ρ₀ u R (N ħ), Φ ħ z ≤ e * m₀ := fun z hz => by
    obtain ⟨r, hr, hz⟩ := mem_iUnion₂.1 hz
    have h5 := h4 r z fun h => hz (far_mono (hρm r) _ h)
    have h6 : ∏ k ∈ R.erase r, ∑ _k ∈ ({()} : Finset Unit), ‖ev L (N ħ) (a k) z - pv L (u k) (a k)‖ ^ 2 ≤ m₀ := by
      have h6' : ∏ k ∈ R.erase r, ∑ _k ∈ ({()} : Finset Unit), ‖ev L (N ħ) (a k) z - pv L (u k) (a k)‖ ^ 2 ≤ ∏ _k ∈ R.erase r, (4 : ℝ) :=
        Finset.prod_le_prod (fun r _ => Finset.sum_nonneg fun k _ => sq_nonneg _) fun r _ => by rw [Finset.sum_singleton]; exact b4 r z
      refine h6'.trans ?_
      rw [Finset.prod_const, hm₀]; exact pow_le_pow_right₀ (by norm_num) (Finset.card_erase_le)
    have h7 : ‖ev L (N ħ) (a r) z - pv L (u r) (a r)‖ ^ 2 ≤ e := by nlinarith [norm_nonneg (ev L (N ħ) (a r) z - pv L (u r) (a r))]
    rw [hΦ]; simp only
    rw [← Finset.mul_prod_erase R _ hr, Finset.sum_singleton]
    exact mul_le_mul h7 h6 (Finset.prod_nonneg fun r _ => Finset.sum_nonneg fun k _ => sq_nonneg _) he.le
  have hcΦ : Continuous (Φ ħ) := by
    rw [hΦ]; exact continuous_finsetProd _ fun r _ => continuous_finsetSum _ fun k _ => (((ev_cont _ _).sub continuous_const).norm).pow 2
  have iΦ : Integrable (fun z => Φ ħ z * ‖y ħ z‖ ^ 2) (muN (N ħ + 1)) := (int_sq (y ħ)).bdd_mul (c := m₀) hcΦ.aestronglyMeasurable (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hΦ0 z)]; exact hΦ1 z)
  obtain ⟨A, hAd⟩ : ∃ A, A = nearR L ρ₀ u R (N ħ) := ⟨_, rfl⟩
  have hA : MeasurableSet A := hAd ▸ meas_nearR ρ₀ u R (N ħ)
  have h8 := norm_split hA (y ħ)
  have n1 : ‖y ħ‖ ^ 2 = ∫ z, ‖y ħ z‖ ^ 2 ∂muN (N ħ + 1) := (norm_sq_int (ae_eq_refl _)).1
  have h9 : ∫ z, Φ ħ z * ‖y ħ z‖ ^ 2 ∂muN (N ħ + 1) ≤ e * m₀ * ‖indV hA (y ħ)‖ ^ 2 + m₀ * (‖y ħ‖ ^ 2 - ‖indV hA (y ħ)‖ ^ 2) := by
    rw [ind_sq, n1, ← integral_add_compl hA iΦ, ← integral_add_compl hA (int_sq (y ħ)), add_sub_cancel_left, ← integral_const_mul, ← integral_const_mul]
    refine add_le_add (setIntegral_mono_on iΦ.integrableOn ((int_sq (y ħ)).integrableOn.const_mul _) hA fun z hz => mul_le_mul_of_nonneg_right (hΦ2 z (hAd ▸ hz)) (sq_nonneg _))
      (setIntegral_mono_on iΦ.integrableOn ((int_sq (y ħ)).integrableOn.const_mul _) hA.compl fun z _ => mul_le_mul_of_nonneg_right (hΦ1 z) (sq_nonneg _))
  have h10 : ‖indV hA (y ħ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ((norm_ind_le hA _).trans h3)
  have h11 : c / 4 ≤ m₀ * (‖y ħ‖ ^ 2 - ‖indV hA (y ħ)‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_left h10 (show 0 ≤ e * m₀ by positivity)
    linarith
  subst hAd
  rw [show c / (4 * m₀) = c / 4 / m₀ by field_simp, div_le_iff₀ (by linarith)]
  nlinarith [h8]

end RH.GravityLaw.MixConverse

#print axioms RH.GravityLaw.MixConverse.on_union
#print axioms RH.GravityLaw.MixConverse.mass_apart
