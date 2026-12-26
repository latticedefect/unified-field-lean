import Vendor.Whole.Dec26.DiracTwistor.GlobalCut

/-!
# Every value has a name, and moves smoothly, at every spin

Tom, 2026-12-26: "larger spins, where neighbouring bands can touch".

* **`gv_cover`**: every value of the electron's constant is one of the named values `gv m j p`: with `gv_strictMono`, the names `j ∈ ℤ` and the values are matched one to one, in order, at every spin.
* `solutions_compact`: solutions of length one, for spins that converge, have a subsequence that converges to a solution.
* **`gv_deriv`**: `gv m j` is differentiable at every spin, with the slopes `−⟨S, Y S⟩` and `−⟨S, A S⟩`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Set MeasureTheory Filter Topology Polynomial
open scoped InnerProductSpace ComplexConjugate

/-! ## Solutions are limits of polynomial pairs -/

theorem polT_low (m : ℕ) (x : ℂ[X] × ℂ[X]) : ‖polι m x‖ ≤ ‖polι m (polT m x)‖ := by
  obtain ⟨n, hn⟩ := polF_cover x
  have := polF_finite n
  have h := stable_lower (polι_injective m) (T := polT m) (fun x y => green_inner (polPair m x) (polPair m y)) (polF n) (polT_mem m n) (l := 0) (δ := 1) zero_le_one (fun ν ⟨v, _, h0, h1⟩ => by
    obtain ⟨j, hj⟩ := polT_value m h0 h1
    have h2 : ν ^ 2 = ((j + m + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hj
    rw [sub_zero, ← Real.sqrt_sq_eq_abs, h2, Real.sqrt_sq (Nat.cast_nonneg _)]
    exact_mod_cast (by omega : 1 ≤ j + m + 1)) hn
  rwa [one_mul, Complex.ofReal_zero, zero_smul, sub_zero] at h

theorem polT_onto (m : ℕ) : Function.Surjective (polT m) := fun y => by
  obtain ⟨n, hn⟩ := polF_cover y
  have := polF_finite n
  have inj : Function.Injective ((polT m).restrict (polT_mem m n)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h := polT_low m x
    rw [show polT m (x : ℂ[X] × ℂ[X]) = 0 from congrArg Subtype.val hx, map_zero, norm_zero] at h
    exact Subtype.ext (polι_injective m (by rw [norm_le_zero_iff.1 h, ZeroMemClass.coe_zero, map_zero]))
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.1 inj ⟨y, hn⟩
  exact ⟨x, congrArg Subtype.val hx⟩

/-- A weak solution of `D S = f` is no longer than `f`. -/
theorem weak_norm (m : ℕ) {S f : Lp Two 2 angν} (h : ∀ x, ⟪polι m (polT m x), S⟫_ℂ = ⟪polι m x, f⟫_ℂ) : ‖S‖ ≤ ‖f‖ := by
  have weak : ∀ z : Lp Two 2 angν, ‖⟪z, S⟫_ℂ‖ ≤ ‖z‖ * ‖f‖ := fun z => isClosed_property (polι_dense m) (p := fun z => ‖⟪z, S⟫_ℂ‖ ≤ ‖z‖ * ‖f‖) (isClosed_le (by fun_prop) (by fun_prop)) (fun y => by
    obtain ⟨x, rfl⟩ := polT_onto m y
    rw [h]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (polT_low m x) (norm_nonneg _))) z
  have h1 := weak S
  rw [inner_self_eq_norm_sq_to_K, norm_pow] at h1
  simp only [Complex.coe_algebraMap, Complex.norm_real, norm_norm] at h1
  rcases (norm_nonneg S).eq_or_lt with h2 | h2
  · rw [← h2]; exact norm_nonneg _
  · nlinarith

/-- A weak solution is a limit of polynomial pairs together with its image. -/
theorem graph_dense (m : ℕ) {S f : Lp Two 2 angν} (h : ∀ x, ⟪polι m (polT m x), S⟫_ℂ = ⟪polι m x, f⟫_ℂ) {ε : ℝ} (hε : 0 < ε) : ∃ s, ‖polι m s - S‖ ≤ ε ∧ ‖polι m (polT m s) - f‖ ≤ ε := by
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := (polι_dense m).exists_dist_lt f hε
  obtain ⟨s, rfl⟩ := polT_onto m g
  rw [dist_eq_norm, norm_sub_rev] at hg
  refine ⟨s, (weak_norm m (f := polι m (polT m s) - f) fun x => ?_).trans hg.le, hg.le⟩
  rw [inner_sub_right, inner_sub_right, h]
  exact congrArg (· - _) (green_inner (polPair m x) (polPair m s))

/-! ## Every value has a name -/

theorem nu_abs (m : ℕ) (j : ℤ) : |(j : ℝ)| ≤ |nu m j| := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold nu
  split_ifs with h
  · have hj : (0 : ℝ) ≤ j := by exact_mod_cast h
    rw [abs_of_nonneg hj, abs_of_nonneg (by linarith)]; linarith
  · have hj : (j : ℝ) < 0 := by exact_mod_cast (not_le.1 h)
    rw [abs_of_neg hj, abs_of_neg (by linarith)]; linarith

/-- Near a value of the full problem there is a value in every large piece. -/
theorem near_named (m : ℕ) {p : ℝ × ℝ} {l : ℝ} {S : Lp Two 2 angν} (hS : UnitSol ((m : ℝ) + 1 / 2) p l S) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∃ j : ℤ, |named m j p n - l| ≤ ε := by
  have hB : ∀ x, ‖spinOp 1 p.1 p.2 x‖ ≤ ‖p‖ * ‖x‖ := fun x => (spinOp_norm 1 p.1 p.2 x).trans (by rw [pnorm])
  have h1 := hS.unit
  set c := 1 + |l| + ‖p‖ with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ > 0, δ ≤ 1 / 2 ∧ c * δ ≤ ε / 4 := ⟨min (1 / 2) (ε / (4 * c)), lt_min (by norm_num) (by positivity), min_le_left _ _, by
    calc c * min (1 / 2) (ε / (4 * c)) ≤ c * (ε / (4 * c)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc0.le
      _ = ε / 4 := by field_simp⟩
  obtain ⟨s, s1, s2⟩ := graph_dense m hS.sol hδ
  obtain ⟨n₀, hn₀⟩ := polF_cover s
  have hP := (tendsto_iff_norm_sub_tendsto_zero.1 (piece_proj m (spinOp 1 p.1 p.2 S))).eventually (gt_mem_nhds (by positivity : 0 < ε / 4))
  filter_upwards [hP, eventually_ge_atTop n₀] with n hn hnn
  have hsn : s ∈ polF n := polF_mono hnn hn₀
  set x := pieceEquiv m n ⟨s, hsn⟩ with hx
  have hxn : 1 / 2 ≤ ‖x‖ := by
    rw [Submodule.coe_norm, hx, pieceEquiv_coe]
    have : ‖S‖ ≤ ‖polι m s‖ + ‖polι m s - S‖ := by
      calc ‖S‖ = ‖polι m s - (polι m s - S)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    show 1 / 2 ≤ ‖polι m s‖
    linarith
  have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hxn; norm_num at hxn
  obtain ⟨ν, v, hv0, hv, hν⟩ := exists_value_near (cut_symm m n p) (l := l) (b := ε) hx0 (by
    rw [Submodule.coe_norm, Submodule.coe_sub, Submodule.coe_smul, hx, cut_apply, pieceEquiv_coe]
    have e : polι m (polT m s) - (piece m n).starProjection (spinOp 1 p.1 p.2 (polι m s)) - (l : ℂ) • polι m s =
        (polι m (polT m s) - ((l : ℂ) • S + spinOp 1 p.1 p.2 S)) - (l : ℂ) • (polι m s - S) - ((piece m n).starProjection (spinOp 1 p.1 p.2 S) - spinOp 1 p.1 p.2 S) -
          (piece m n).starProjection (spinOp 1 p.1 p.2 (polι m s - S)) := by simp only [map_sub, smul_sub]; abel
    show ‖polι m (polT m s) - (piece m n).starProjection (spinOp 1 p.1 p.2 (polι m s)) - (l : ℂ) • polι m s‖ ≤ _
    rw [e]
    have n1 : ‖(l : ℂ) • (polι m s - S)‖ ≤ |l| * δ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left s1 (abs_nonneg _)
    have n2 : ‖(piece m n).starProjection (spinOp 1 p.1 p.2 (polι m s - S))‖ ≤ ‖p‖ * δ := ((piece m n).norm_starProjection_apply_le _).trans ((hB _).trans (mul_le_mul_of_nonneg_left s1 (norm_nonneg _)))
    have n3 := (norm_sub_le _ ((piece m n).starProjection (spinOp 1 p.1 p.2 (polι m s - S)))).trans (add_le_add ((norm_sub_le (polι m (polT m s) - ((l : ℂ) • S + spinOp 1 p.1 p.2 S) - (l : ℂ) • (polι m s - S))
      ((piece m n).starProjection (spinOp 1 p.1 p.2 S) - spinOp 1 p.1 p.2 S)).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    refine n3.trans ?_
    have n4 : c * δ = δ + |l| * δ + ‖p‖ * δ := by rw [hc]; ring
    have n5 : ε * (1 / 2) ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_left hxn hε.le
    linarith)
  obtain ⟨i, hi⟩ := (cut_symm m n p).exists_eigenvalues_eq (piece_finrank m n) (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hv, hv0⟩)
  have hi' : cutVal m n p i = ν := Complex.ofReal_injective hi
  have hi2 := i.2
  refine ⟨(n : ℤ) - ((i : ℕ) : ℤ), ?_⟩
  have hj : -(n + 1 : ℤ) ≤ (n : ℤ) - ((i : ℕ) : ℤ) ∧ (n : ℤ) - ((i : ℕ) : ℤ) ≤ n := ⟨by omega, by omega⟩
  rw [named, dif_pos hj, show nth n ((n : ℤ) - ((i : ℕ) : ℤ)) hj = i from Fin.ext (by simp only [nth]; omega), hi']
  exact hν

/-- **Every value of the electron's constant has a name**, at every spin. -/
theorem gv_cover (m : ℕ) {p : ℝ × ℝ} {l : ℝ} {Sm Sp : ℝ → ℂ} (h : AngSol 1 p.1 (((m : ℝ) + 1 / 2 : ℝ) : ℂ) p.2 l Sm Sp) : ∃ j : ℤ, gv m j p = l := by
  obtain ⟨S, hS⟩ := h.unitSol
  by_contra hcon
  push Not at hcon
  -- only finitely many names can be near `l`
  obtain ⟨N, hN⟩ := exists_nat_gt (|l| + 1 + ‖p‖)
  let J : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  have hJ : ∀ (n : ℕ) (j : ℤ), |named m j p n - l| ≤ 1 → j ∈ J := fun n j hj => by
    have h1 := named_near m j p n
    have h2 : |nu m j| ≤ |l| + 1 + ‖p‖ := by
      have e : nu m j = l + (named m j p n - l) - (named m j p n - nu m j) := by ring
      rw [e]
      exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl hj)) h1)
    have h3 := ((nu_abs m j).trans h2).trans_lt hN
    obtain ⟨h4, h5⟩ := abs_lt.1 h3
    have h6 : (-(N : ℤ) : ℤ) < j := by exact_mod_cast h4
    have h7 : j < (N : ℤ) := by exact_mod_cast h5
    exact Finset.mem_Icc.2 ⟨h6.le, h7.le⟩
  obtain ⟨j₀, _, hmin⟩ := J.exists_min_image (fun j => |gv m j p - l|) ⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  set d := |gv m j₀ p - l| with hd
  have hd0 : 0 < d := abs_pos.2 (sub_ne_zero.2 (hcon j₀))
  have e1 : ∀ᶠ n : ℕ in (far : Filter ℕ), ∃ j : ℤ, |named m j p n - l| ≤ min 1 (d / 3) := far_le (near_named m hS (ε := min 1 (d / 3)) (by positivity))
  have e2 : ∀ᶠ n : ℕ in (far : Filter ℕ), ∀ j ∈ J, |named m j p n - gv m j p| < d / 3 := (Filter.eventually_all_finset J).2 fun j _ => by
    have := (gv_lim m j p).eventually (Metric.ball_mem_nhds (gv m j p) (by positivity : 0 < d / 3))
    exact this.mono fun n hn => by
      have hn : dist (named m j p n) (gv m j p) < d / 3 := hn
      rwa [Real.dist_eq] at hn
  obtain ⟨n, ⟨j, hj⟩, hn⟩ := (e1.and e2).exists
  have hjJ := hJ n j (hj.trans (min_le_left _ _))
  have h1 := hn j hjJ
  have h2 := hmin j hjJ
  have h3 : |gv m j p - l| ≤ |named m j p n - gv m j p| + |named m j p n - l| := by
    rw [show gv m j p - l = -(named m j p n - gv m j p) + (named m j p n - l) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  have h4 := hj.trans (min_le_right _ _)
  linarith

/-! ## The value moves smoothly -/

theorem gv_unit (m : ℕ) (j : ℤ) (p : ℝ × ℝ) : ∃ S, UnitSol ((m : ℝ) + 1 / 2) p (gv m j p) S := by
  obtain ⟨_, _, _, Sm, Sp, f, _⟩ := gv_vec m j p
  exact f.unitSol

/-- **Solutions for spins that converge have a subsequence that converges to a solution.** -/
theorem solutions_compact (m : ℕ) {p : ℕ → ℝ × ℝ} {l : ℕ → ℝ} {S : ℕ → Lp Two 2 angν} {p₀ : ℝ × ℝ} {l₀ : ℝ} (hp : Tendsto p atTop (𝓝 p₀)) (hl : Tendsto l atTop (𝓝 l₀)) (hS : ∀ i, UnitSol ((m : ℝ) + 1 / 2) (p i) (l i) (S i)) :
    ∃ (φ : ℕ → ℕ) (S₀ : Lp Two 2 angν), StrictMono φ ∧ Tendsto (S ∘ φ) atTop (𝓝 S₀) ∧ UnitSol ((m : ℝ) + 1 / 2) p₀ l₀ S₀ := by
  have hB : ∀ (q : ℝ × ℝ) x, ‖spinOp 1 q.1 q.2 x‖ ≤ ‖q‖ * ‖x‖ := fun q x => (spinOp_norm 1 q.1 q.2 x).trans (by rw [pnorm])
  have hε : ∀ i : ℕ, (0 : ℝ) < 1 / ((i : ℝ) + 1) := fun i => by positivity
  choose s s1 s2 using fun i => graph_dense m (hS i).sol (hε i)
  have hε1 : ∀ i : ℕ, 1 / ((i : ℝ) + 1) ≤ 1 := fun i => by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  obtain ⟨C, hC⟩ := (hl.abs.add hp.norm).bddAbove_range
  have hC' : ∀ i, |l i| + ‖p i‖ ≤ C := fun i => hC ⟨i, rfl⟩
  have hf : ∀ i, ‖(l i : ℂ) • S i + spinOp 1 (p i).1 (p i).2 (S i)‖ ≤ C := fun i => by
    refine (norm_add_le _ _).trans (le_trans (add_le_add ?_ ?_) (hC' i))
    · rw [norm_smul, (hS i).unit, mul_one, Complex.norm_real, Real.norm_eq_abs]
    · have := hB (p i) (S i); rwa [(hS i).unit, mul_one] at this
  have hmem : ∀ i, polι m (s i) ∈ closure {z : Lp Two 2 angν | ∃ y : ℂ[X] × ℂ[X], polι m y = z ∧ ‖polι m y‖ ≤ 2 ∧ ‖polι m (polT m y)‖ ≤ C + 1} := fun i => by
    refine subset_closure ⟨s i, rfl, ?_, ?_⟩
    · calc ‖polι m (s i)‖ = ‖(polι m (s i) - S i) + S i‖ := by rw [sub_add_cancel]
        _ ≤ 1 + 1 := (norm_add_le _ _).trans (add_le_add ((s1 i).trans (hε1 i)) (hS i).unit.le)
        _ = 2 := by norm_num
    · calc ‖polι m (polT m (s i))‖ = ‖(polι m (polT m (s i)) - ((l i : ℂ) • S i + spinOp 1 (p i).1 (p i).2 (S i))) + ((l i : ℂ) • S i + spinOp 1 (p i).1 (p i).2 (S i))‖ := by rw [sub_add_cancel]
        _ ≤ 1 + C := (norm_add_le _ _).trans (add_le_add ((s2 i).trans (hε1 i)) (hf i))
        _ = C + 1 := by ring
  obtain ⟨S₀, _, φ, hφ, hlim⟩ := (graph_compact m 2 (C + 1)).tendsto_subseq hmem
  have hε0 : Tendsto (fun i => 1 / (((φ i : ℕ) : ℝ) + 1)) atTop (𝓝 0) := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have h1 : Tendsto (S ∘ φ) atTop (𝓝 S₀) := by
    have h2 : Tendsto (fun i => polι m (s (φ i)) - S (φ i)) atTop (𝓝 0) := squeeze_zero_norm (fun i => s1 (φ i)) hε0
    have h3 := hlim.sub h2
    rw [sub_zero] at h3
    exact h3.congr fun i => by simp
  have hu : ‖S₀‖ = 1 := tendsto_nhds_unique h1.norm (by simp only [Function.comp_apply, (hS _).unit]; exact tendsto_const_nhds)
  -- the images
  have h2 : Tendsto (fun i => spinOp 1 (p (φ i)).1 (p (φ i)).2 (S (φ i))) atTop (𝓝 (spinOp 1 p₀.1 p₀.2 S₀)) := by
    have a1 : Tendsto (fun i => spinOp 1 p₀.1 p₀.2 (S (φ i))) atTop (𝓝 (spinOp 1 p₀.1 p₀.2 S₀)) := ((spinOp 1 p₀.1 p₀.2).continuous.tendsto S₀).comp h1
    have a2 : Tendsto (fun i => (spinOp 1 (p (φ i)).1 (p (φ i)).2 - spinOp 1 p₀.1 p₀.2) (S (φ i))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun i => ‖p (φ i) - p₀‖) (fun i => ?_) ((tendsto_iff_norm_sub_tendsto_zero.1 hp).comp hφ.tendsto_atTop)
      rw [spinOp_sub]
      have := hB (p (φ i) - p₀) (S (φ i))
      rwa [(hS _).unit, mul_one] at this
    have a3 := a1.add a2
    rw [add_zero] at a3
    exact a3.congr fun i => by rw [_root_.sub_apply]; abel
  have h3 : Tendsto (fun i => polι m (polT m (s (φ i)))) atTop (𝓝 ((l₀ : ℂ) • S₀ + spinOp 1 p₀.1 p₀.2 S₀)) := by
    have b1 : Tendsto (fun i => ((l (φ i) : ℝ) : ℂ) • S (φ i) + spinOp 1 (p (φ i)).1 (p (φ i)).2 (S (φ i))) atTop (𝓝 ((l₀ : ℂ) • S₀ + spinOp 1 p₀.1 p₀.2 S₀)) :=
      ((((Complex.continuous_ofReal.tendsto _).comp hl).comp hφ.tendsto_atTop).smul h1).add h2
    have b2 : Tendsto (fun i => polι m (polT m (s (φ i))) - (((l (φ i) : ℝ) : ℂ) • S (φ i) + spinOp 1 (p (φ i)).1 (p (φ i)).2 (S (φ i)))) atTop (𝓝 0) := squeeze_zero_norm (fun i => s2 (φ i)) hε0
    have b3 := b2.add b1
    rw [zero_add] at b3
    exact b3.congr fun i => by rw [sub_add_cancel]
  obtain ⟨Sm, Sp, f, hfS⟩ := closure_solution m (p := p₀) (l := l₀) (fun h => by rw [h, norm_zero] at hu; exact zero_ne_one hu) (mem_closure_of_tendsto (hlim.prodMk_nhds h3) (Eventually.of_forall fun i => ⟨s (φ i), rfl⟩))
  exact ⟨φ, S₀, hφ, h1, ⟨Sm, Sp, f, 1, by rw [one_smul]; exact hfS.symm⟩, hu⟩

theorem UnitSol.parallel {k : ℝ} {p : ℝ × ℝ} {l : ℝ} {S S' : Lp Two 2 angν} (h : UnitSol k p l S) (h' : UnitSol k p l S') : ∃ c : ℂ, S' = c • S := by
  obtain ⟨Sm, Sp, f, c, hc⟩ := h.ex
  obtain ⟨Sm', Sp', f', c', hc'⟩ := h'.ex
  obtain ⟨e, he⟩ := f.parallel f' rfl
  have hc0 : c ≠ 0 := fun h0 => by have := h.unit; rw [hc, h0, zero_smul, norm_zero] at this; exact zero_ne_one this
  refine ⟨c' * e * c⁻¹, ?_⟩
  rw [hc', he, hc, smul_smul, smul_smul, inv_mul_cancel_right₀ hc0]

theorem gv_continuous (m : ℕ) (j : ℤ) : Continuous (gv m j) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun p p' => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  exact gv_lipschitz m j p p'

/-- The solution turns continuously, up to a factor. -/
theorem turn_zero (m : ℕ) (j : ℤ) {p₀ : ℝ × ℝ} {S₀ : Lp Two 2 angν} (h₀ : UnitSol ((m : ℝ) + 1 / 2) p₀ (gv m j p₀) S₀) {S : ℝ × ℝ → Lp Two 2 angν} (hS : ∀ p, UnitSol ((m : ℝ) + 1 / 2) p (gv m j p) (S p)) :
    Tendsto (fun p => ‖S p - ⟪S₀, S p⟫_ℂ • S₀‖) (𝓝 p₀) (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, S₁, hφ, hlim, hS₁⟩ := solutions_compact m hns (((gv_continuous m j).tendsto p₀).comp hns) fun i => hS (ns i)
  obtain ⟨c, hc⟩ := h₀.parallel hS₁
  refine ⟨φ, ?_⟩
  have h1 : ⟪S₀, S₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h₀.unit]; norm_num
  have h2 := (hlim.sub ((Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := S₀)) hlim).smul_const S₀)).norm
  rw [hc, inner_smul_right, h1, mul_one, sub_self, norm_zero] at h2
  exact h2

/-- **The value is a differentiable function of the spin, everywhere.** -/
theorem gv_deriv (m : ℕ) (j : ℤ) {p₀ : ℝ × ℝ} {S₀ : Lp Two 2 angν} (h₀ : UnitSol ((m : ℝ) + 1 / 2) p₀ (gv m j p₀) S₀) : HasFDerivAt (gv m j) (slopeMap S₀) p₀ := by
  choose S hS using gv_unit m j
  have ht := turn_zero m j h₀ hS
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < ε / 2)))] with p hp
  set c := ⟪S₀, S p⟫_ℂ with hc
  set R := S p - c • S₀ with hR
  have hR1 : ‖R‖ < 1 / 2 := hp.trans_le (min_le_left _ _)
  have hR2 : ‖R‖ < ε / 2 := hp.trans_le (min_le_right _ _)
  have hSe : S p = c • S₀ + R := by rw [hR, add_sub_cancel]
  have hcn : 1 / 2 ≤ ‖c‖ := by
    have h1 : ‖S p‖ ≤ ‖c‖ + ‖R‖ := by
      conv_lhs => rw [hSe]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_smul, h₀.unit, mul_one]
    rw [(hS p).unit] at h1
    linarith
  have me := move_eq (spinOp_symm 1 p₀.1 p₀.2) (h₀.pairing (hS p))
  rw [spinOp_sub] at me
  set O := spinOp 1 (p - p₀).1 (p - p₀).2 with hO
  have e1 : ⟪S₀, O (S p)⟫_ℂ = c * ⟪S₀, O S₀⟫_ℂ + ⟪S₀, O R⟫_ℂ := by conv_lhs => rw [hSe, map_add, map_smul, inner_add_right, inner_smul_right]
  rw [← hc, e1] at me
  have e2 : c * (((gv m j p - gv m j p₀ : ℝ) : ℂ) + ⟪S₀, O S₀⟫_ℂ) = -⟪S₀, O R⟫_ℂ := by push_cast at me ⊢; linear_combination -me
  have b1 : ‖⟪S₀, O R⟫_ℂ‖ ≤ ‖p - p₀‖ * ‖R‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [h₀.unit, one_mul]
    exact (spinOp_norm 1 _ _ R).trans (by rw [pnorm])
  have b2 : 1 / 2 * ‖((gv m j p - gv m j p₀ : ℝ) : ℂ) + ⟪S₀, O S₀⟫_ℂ‖ ≤ ‖p - p₀‖ * ‖R‖ := by
    refine (mul_le_mul_of_nonneg_right hcn (norm_nonneg _)).trans ?_
    rw [← norm_mul, e2, norm_neg]; exact b1
  have b3 : ‖gv m j p - gv m j p₀ - slopeMap S₀ (p - p₀)‖ ≤ ‖((gv m j p - gv m j p₀ : ℝ) : ℂ) + ⟪S₀, O S₀⟫_ℂ‖ := by
    refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
    rw [Complex.add_re, Complex.ofReal_re, hO, spinOp_mean, slopeMap_apply, Real.norm_eq_abs]
    congr 1; ring
  have b4 : ‖p - p₀‖ * ‖R‖ ≤ ‖p - p₀‖ * (ε / 2) := mul_le_mul_of_nonneg_left hR2.le (norm_nonneg _)
  linarith

end RH.DiracTwistor
