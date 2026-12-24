import Vendor.Whole.Dec23.RotorGap.Annulus

/-!
# Turning the inside of an annulus by a half-turn

* `ratio_of_curvature`: a positive `2π`-periodic function `Z` with `Z'' ≥ -δ Z`, `δ ≤ 1/10`, has `|Z 0 - Z π| ≤ 10 δ Z 0`.
* `half_turn`: for spins with three components or more, every `β` and `ε > 0` there is `N₀` such that on every annulus `N < rad < 2N`,
  `N ≥ N₀`, with couplings at most `β`, and for every configuration `p` of the fixed spins, turning the spins with `rad ≤ N` by a half-turn in the plane of
  the first two coordinates changes the partition function of the spins of the annulus by at most `ε` times itself.

Why it is here: a function of the inner spins that changes sign under the half-turn then has a mean at most `ε` times its bound, given
the spins outside: one annulus is one factor `ε` in the decay of the correlations.
-/

set_option autoImplicit false

namespace RH.RotorGap

open Filter Topology MeasureTheory RH.RotorLeeYang

/-! ## A function of one variable -/

theorem ratio_of_curvature {Z Z₁ Z₂ : ℝ → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 10) (hpos : ∀ t, 0 < Z t)
    (hper : ∀ t, Z (t + 2 * Real.pi) = Z t) (h1 : ∀ t, HasDerivAt Z (Z₁ t) t) (h2 : ∀ t, HasDerivAt Z₁ (Z₂ t) t)
    (hcurv : ∀ t, -(δ * Z t) ≤ Z₂ t) : |Z 0 - Z Real.pi| ≤ 10 * δ * Z 0 := by
  have hpi := Real.pi_pos
  have hc : Continuous Z := continuous_iff_continuousAt.2 fun t => (h1 t).continuousAt
  -- a maximum
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 (by linarith : (0 : ℝ) ≤ 2 * Real.pi)) hc.continuousOn
  have hP : Function.Periodic Z (2 * Real.pi) := hper
  have hglob : ∀ t, Z t ≤ Z t₀ := fun t => by
    obtain ⟨u, hu, hut⟩ := hP.exists_mem_Ico₀ (by linarith) t
    rw [hut]; exact hmax ⟨hu.1, hu.2.le⟩
  have hd0 : Z₁ t₀ = 0 := by
    have hl : IsLocalMax Z t₀ := Eventually.of_forall hglob
    exact hl.hasDerivAt_eq_zero (h1 t₀)
  set K := Z t₀ with hK
  have hKpos : 0 < K := hpos t₀
  -- the comparison parabola
  let g : ℝ → ℝ := fun t => Z t + δ * K / 2 * (t - t₀) ^ 2
  have hg : ∀ t, HasDerivAt g (Z₁ t + δ * K * (t - t₀)) t := fun t => by
    have h3 : HasDerivAt (fun t : ℝ => δ * K / 2 * (t - t₀) ^ 2) (δ * K / 2 * (2 * (t - t₀))) t := by
      have := (((hasDerivAt_id t).sub_const t₀).pow 2).const_mul (δ * K / 2)
      simpa using this
    exact ((h1 t).add h3).congr_deriv (by ring)
  have hg1 : Monotone fun t => Z₁ t + δ * K * (t - t₀) := by
    have hd : ∀ t, HasDerivAt (fun t => Z₁ t + δ * K * (t - t₀)) (Z₂ t + δ * K) t := fun t => by
      have h3 : HasDerivAt (fun t : ℝ => δ * K * (t - t₀)) (δ * K) t := by
        simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (δ * K)
      exact (h2 t).add h3
    refine monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => ?_
    rw [(hd t).deriv]
    have := hcurv t
    have := mul_le_mul_of_nonneg_left (hglob t) hδ0
    linarith
  have hlow : ∀ t, K ≤ g t := by
    intro t
    have hgt0 : g t₀ = K := by simp [g, hK]
    rw [← hgt0]
    have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
    have hz : Z₁ t₀ + δ * K * (t₀ - t₀) = 0 := by rw [hd0]; ring
    rcases le_total t₀ t with h | h
    · refine monotoneOn_of_deriv_nonneg (convex_Ici t₀) hgc.continuousOn (fun s _ => (hg s).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_) (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h) h
      rw [interior_Ici] at hs
      rw [(hg s).deriv, ← hz]; exact hg1 (le_of_lt hs)
    · refine antitoneOn_of_deriv_nonpos (convex_Iic t₀) hgc.continuousOn (fun s _ => (hg s).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_) (Set.mem_Iic.2 h) (Set.mem_Iic.2 le_rfl) h
      rw [interior_Iic] at hs
      rw [(hg s).deriv, ← hz]; exact hg1 (le_of_lt hs)
  have hclose : ∀ t, |t - t₀| ≤ Real.pi → K * (1 - 5 * δ) ≤ Z t := by
    intro t ht
    have h3 := hlow t
    simp only [g] at h3
    have h4 : (t - t₀) ^ 2 ≤ 10 := by
      rw [← sq_abs]
      have : |t - t₀| ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
      nlinarith [Real.pi_lt_d2]
    have h5 : δ * K / 2 * (t - t₀) ^ 2 ≤ δ * K / 2 * 10 := mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith
  have hall : ∀ t, |t - t₀| ≤ Real.pi ∨ |t + 2 * Real.pi - t₀| ≤ Real.pi → K * (1 - 5 * δ) ≤ Z t := by
    rintro t (ht | ht)
    · exact hclose t ht
    · rw [← hper t]; exact hclose _ ht
  have h0 : K * (1 - 5 * δ) ≤ Z 0 := by
    refine hall 0 ?_
    rcases le_total t₀ Real.pi with h | h
    · left; rw [abs_le]; constructor <;> linarith [ht₀.1]
    · right; rw [abs_le]; constructor <;> linarith [ht₀.2]
  have hp : K * (1 - 5 * δ) ≤ Z Real.pi := hall _ (Or.inl (by rw [abs_le]; constructor <;> linarith [ht₀.1, ht₀.2]))
  have h0' := hglob 0
  have hp' := hglob Real.pi
  have h6 : K / 2 ≤ Z 0 := by nlinarith
  have h7 : 5 * δ * K ≤ 10 * δ * Z 0 := by nlinarith
  rw [abs_le]; constructor <;> nlinarith

/-! ## The derivative of the partition function in the angle of the inner spins -/

variable {k m : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- The derivative of a mean when all the spins, fixed or not, are rotated. -/
theorem hasDerivAt_twist_int {i j : Fin (m + 2)} (hij : i ≠ j) (a : V → ℝ) {F F' : (V → Rotor m) → ℂ} (hF : Continuous F) (hF' : Continuous F')
    (hd : ∀ s t, HasDerivAt (fun t => F (twist hij a t s)) (F' (twist hij a t s)) t) (M : Finset V) (p : V → Rotor m) (t₀ : ℝ) :
    HasDerivAt (fun t => ∫ s, F (twist hij a t (splice M p s)) ∂spins V m) (∫ s, F' (twist hij a t₀ (splice M p s)) ∂spins V m) t₀ := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ s, ‖F' s‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF'.continuousOn
    exact ⟨C, fun s => hC s (Set.mem_univ s)⟩
  have hsp : ∀ t, Continuous fun s => twist hij a t (splice M p s) := fun t =>
    ((continuous_twist hij a).comp (continuous_const.prodMk (continuous_splice_right M p)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := spins V m) (F := fun t s => F (twist hij a t (splice M p s)))
    (F' := fun t s => F' (twist hij a t (splice M p s))) (x₀ := t₀) (bound := fun _ => C) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun t => (hF.comp (hsp t)).aestronglyMeasurable)
    ((hF.comp (hsp t₀)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hF'.comp (hsp t₀)).aestronglyMeasurable (Eventually.of_forall fun s t _ => hC _) (integrable_const C)
    (Eventually.of_forall fun s t _ => hd _ t)).2

theorem splice_twist_out {i j : Fin (m + 2)} (hij : i ≠ j) {M : Finset V} {a : V → ℝ} (ha : ∀ v ∈ M, a v = 0) (t : ℝ) (p s : V → Rotor m) :
    twist hij a t (splice M p s) = splice M (twist hij a t p) s := by
  funext v
  by_cases hv : v ∈ M
  · simp only [splice, twist, if_pos hv, ha v hv, mul_zero, turn_zero]
  · simp only [splice, twist, if_neg hv]

theorem mI_twist {i j : Fin (m + 2)} (hij : i ≠ j) (J : V → V → ℝ) {M : Finset V} {a : V → ℝ} (ha : ∀ v ∈ M, a v = 0) (t : ℝ) (p : V → Rotor m)
    (F : (V → Rotor m) → ℂ) : mI J M (twist hij a t p) F = ∫ s, F (twist hij a t (splice M p s)) * wt J (twist hij a t (splice M p s)) ∂spins V m := by
  simp only [mI, splice_twist_out hij ha]

theorem bf_dw_one (J : V → V → ℝ) (g : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (f : V → ℂ) (s : V → Rotor m) :
    bf J (dw g f fun _ _ => 1) s = cur J (grd f) g s := by
  simp only [cur, bf]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rfl
  · simp only [dw, grd, one_mul, mul_one, sub_smul]

theorem rder_cur (J : V → V → ℝ) {i j : Fin (m + 2)} (hij : i ≠ j) (a : V → ℝ) (h : V → V → ℂ) (s : V → Rotor m) (t : ℝ) :
    HasDerivAt (fun t => cur J h (gen i j) (twist hij a t s)) (cur J (grd (fun x => (a x : ℂ)) * h) (gen i j * gen i j) (twist hij a t s)) t := by
  refine (hasDerivAt_bf J hij a (fun x y => h x y • gen i j) s t).congr_deriv ?_
  simp only [cur, bf]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rfl
  · congr 3
    simp only [dw, grd, Pi.mul_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← sub_smul]; ring_nf

theorem rder_wt (J : V → V → ℝ) {i j : Fin (m + 2)} (hij : i ≠ j) (a : V → ℝ) (s : V → Rotor m) (t : ℝ) :
    HasDerivAt (fun t => wt J (twist hij a t s)) (cur J (grd fun x => (a x : ℂ)) (gen i j) (twist hij a t s) * wt J (twist hij a t s)) t := by
  have h1 := (hasDerivAt_bf J hij a (fun _ _ => 1) s t).cexp
  simp only [← wt_eq, bf_dw_one] at h1
  exact h1.congr_deriv (mul_comm _ _)

theorem turn_two_pi {i j : Fin (m + 2)} (hij : i ≠ j) (t : ℝ) (s : Rotor m) : turn hij (t + 2 * Real.pi) s = turn hij t s :=
  rotor_ext fun l => by rw [comp_turn, comp_turn, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-! ## The half-turn -/

variable {J : V → V → ℝ} {β : ℝ} {M : Finset V} {pos : V → ℤ × ℤ} {N : ℕ}

/-- One for the sites with `rad ≤ N`, zero elsewhere. -/
noncomputable def innerInd (pos : V → ℤ × ℤ) (N : ℕ) (v : V) : ℝ := if rad pos v ≤ N then 1 else 0

/-- The configuration with the spins at `rad ≤ N` turned by `π` in the plane of the first two coordinates. -/
noncomputable def halfTurn (pos : V → ℤ × ℤ) (N : ℕ) (p : V → Rotor (k + 1)) : V → Rotor (k + 1) := twist ne01 (innerInd pos N) Real.pi p

/-- **The partition function of an annulus hardly depends on the direction of the spins inside it.** -/
theorem half_turn {β : ℝ} (hβ : 0 ≤ β) {ε : ℝ} (hε : 0 < ε) : ∃ N₀ : ℕ, 8 ≤ N₀ ∧ ∀ N, N₀ ≤ N → ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (M : Finset V) (pos : V → ℤ × ℤ), Ann J β M pos N → ∀ p : V → Rotor (k + 1),
      |mR J M p (fun _ => 1) - mR J M (halfTurn pos N p) fun _ => 1| ≤ ε * mR J M p fun _ => 1 := by
  set δ := min (ε / 10) (1 / 10) with hδdef
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨N₀, hN₀, hresp⟩ := ang_resp_le hβ hδ0
  refine ⟨N₀, hN₀, fun N hN k V _ _ J M pos h p => ?_⟩
  have hN1 : 1 ≤ N := le_trans (by norm_num) (hN₀.trans hN)
  set a := innerInd pos N with ha
  have haM : ∀ v ∈ M, a v = 0 := fun v hv => if_neg (not_le.2 ((h.mem v).1 hv).1)
  let pt : ℝ → V → Rotor (k + 1) := fun t => twist ne01 a t p
  let G : V → V → ℂ := grd fun x => (a x : ℂ)
  let zc : ℝ → ℂ := fun t => mI J M (pt t) fun _ => 1
  let z1 : ℝ → ℂ := fun t => mI J M (pt t) (cur J G gC)
  let z2 : ℝ → ℂ := fun t => mI J M (pt t) fun s => cur J G gC s * cur J G gC s + cur J (G * G) (gC * gC) s
  have hz1 : ∀ t, HasDerivAt zc (z1 t) t := by
    intro t
    have h1 := hasDerivAt_twist_int (ne01 (k := k)) a (F := fun s => 1 * wt J s) (F' := fun s => cur J G gC s * wt J s) (by fun_prop) (by fun_prop)
      (fun s t => by simp only [one_mul]; exact rder_wt J ne01 a s t) M p t
    simp only [zc, z1, pt, mI_twist ne01 J haM]; exact h1
  have hz2 : ∀ t, HasDerivAt z1 (z2 t) t := by
    intro t
    have h1 := hasDerivAt_twist_int (ne01 (k := k)) a (F := fun s => cur J G gC s * wt J s)
      (F' := fun s => (cur J G gC s * cur J G gC s + cur J (G * G) (gC * gC) s) * wt J s) (by fun_prop) (by fun_prop)
      (fun s t => ((rder_cur J ne01 a G s t).mul (rder_wt J ne01 a s t)).congr_deriv (by
        have e : (gen 0 1 : Mat k) = gC := rfl
        simp only [e]; ring)) M p t
    simp only [z1, z2, pt, mI_twist ne01 J haM]; exact h1
  have hzr : ∀ t, (zc t).re = mR J M (pt t) fun _ => 1 := fun t => mI_re M J (pt t) continuous_const
  -- the second derivative is minus the response
  have hcurv : ∀ t, -(δ * (zc t).re) ≤ (z2 t).re := by
    intro t
    have h1 := hresp N hN k V J M pos h (pt t)
    have h2 : resp J M (pt t) (rk (dang pos N)) (rk (dang pos N)) = -z2 t := by
      have hoff : ∀ v ∉ M, (fun x => (ang pos N x : ℂ) - (a x : ℂ)) v = 0 := by
        intro v hv
        simp only
        rw [h.mem, not_and_or, not_lt, not_lt] at hv
        rcases hv with hv | hv
        · rw [ang_eq_one hN1 hv, ha, innerInd, if_pos hv, sub_self]
        · have h3 : ¬ rad pos v ≤ N := by omega
          rw [ang_eq_zero hN1 hv, ha, innerInd, if_neg h3, sub_self]
      have e : rk (dang pos N) = G + grd fun x => (ang pos N x : ℂ) - (a x : ℂ) := by
        funext x y; simp only [rk, dang, G, grd, Pi.add_apply]; push_cast; ring
      rw [e, resp_add_grd J M _ hoff, resp_comm, resp_add_grd J M _ hoff]; rfl
    rw [h2, Complex.neg_re] at h1
    rw [hzr]; linarith
  have hre : ∀ {f f' : ℝ → ℂ} {t : ℝ}, HasDerivAt f (f' t) t → HasDerivAt (fun t => (f t).re) (f' t).re t := fun {f f' t} hf => by
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hfin := ratio_of_curvature hδ0.le (min_le_right _ _) (Z := fun t => (zc t).re) (Z₁ := fun t => (z1 t).re) (Z₂ := fun t => (z2 t).re)
    (fun t => by rw [hzr]; exact mR_one_pos M J _) (fun t => by
      have : pt (t + 2 * Real.pi) = pt t := by
        funext v
        by_cases hv : rad pos v ≤ N
        · simp only [pt, twist, ha, innerInd, if_pos hv, mul_one, turn_two_pi]
        · simp only [pt, twist, ha, innerInd, if_neg hv, mul_zero]
      simp only [zc, this]) (fun t => hre (hz1 t)) (fun t => hre (hz2 t)) hcurv
  simp only [hzr] at hfin
  have hp0 : pt 0 = p := twist_zero ne01 a p
  rw [hp0] at hfin
  refine hfin.trans (mul_le_mul_of_nonneg_right ?_ (mR_one_pos M J p).le)
  have := min_le_left (ε / 10) (1 / 10)
  linarith

end RH.RotorGap
