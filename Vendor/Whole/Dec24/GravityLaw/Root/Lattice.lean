import Vendor.Whole.Dec24.GravityLaw.Root.Wave

/-!
# The lattice side of the quantised Gowdy wave map

* `gowdy_eps`, `gowdy_rate`: with the couplings `g = √ħ e^(τ/2)`, `c = e^(−τ)` of the classical wave map the Hamiltonian at the time `τ`,
  divided by `ħ`, is `(ħ(n+1)/2L) (ham(e^(−2τ)/ħ²) − λ_0)`: the coupling of neighbouring points is that of `lamN_decoupling`, derived from
  the source metric of the wave map.
* `gowdy_decouples`: its eigenvalues tend, as `τ → ∞`, to those of `n + 1` uncoupled billiards; `gRen_eps`, `gRen_decouples`: the same
  with any renormalisation `Z > 0`.
* `gRen_one`, `renormalised_one`: these are the couplings `gRen` with no renormalisation, which satisfies `Renormalised`.
* `frozen_flow`: with couplings that do not depend on the time the evolution of `RH.GravityLaw.ManyPoints` satisfies `IsLatticeFlow`.
* `exists_separating`: there are observables that distinguish the points of the table.

On the proof path: the clauses of `RH.GravityLaw.Root.RootII` about the finite theories can be met, and are those of the Gowdy metric.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Root

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints

open scoped Topology InnerProductSpace NNReal

/-! ## 1. The couplings of the Gowdy wave map -/

/-- The coupling `√ħ e^(τ/2)` of the wave map at the time `τ`. -/
def gCl (ħ : ℝ) (_ : ℕ) (τ : ℝ) : ℝ := √ħ * Real.exp (τ / 2)

/-- The lapse `e^(−τ)` of the wave map at the time `τ`. -/
def cCl (_ : ℝ) (_ : ℕ) (τ : ℝ) : ℝ := Real.exp (-τ)

theorem gCl_sq {ħ : ℝ} (h : 0 < ħ) (n : ℕ) (τ : ℝ) : gCl ħ n τ ^ 2 = ħ * Real.exp τ := by
  rw [gCl, mul_pow, Real.sq_sqrt h.le, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- **The coupling of neighbouring points is `e^(−2τ)/ħ²`.** -/
theorem gowdy_eps {ħ : ℝ} (h : 0 < ħ) (n : ℕ) (τ : ℝ) : eps (gCl ħ) n τ = Real.exp (-2 * τ) / ħ ^ 2 := by
  have e : gCl ħ n τ ^ 4 = (ħ * Real.exp τ) ^ 2 := by rw [← gCl_sq h n τ]; ring
  rw [eps, epsL, e, mul_pow, ← Real.exp_nat_mul, mul_inv, ← Real.exp_neg, div_eq_mul_inv, mul_comm]
  congr 2
  push_cast
  ring

/-- **The rate is `ħ/2a`**, `a = L/(n + 1)` the spacing, at every time. -/
theorem gowdy_rate {ħ L : ℝ} (h : 0 < ħ) (hL : 0 < L) (n : ℕ) (τ : ℝ) :
    rate L (gCl ħ) (cCl ħ) n τ = ħ * ((n : ℝ) + 1) / (2 * L) := by
  rw [rate, scaleL, cCl, gCl_sq h, Real.coe_toNNReal _ (by positivity)]
  have e : Real.exp (-τ) * Real.exp τ = 1 := by rw [← Real.exp_add]; simp
  linear_combination ħ * ((n : ℝ) + 1) / (2 * L) * e

/-- **Decoupling at the singularity.** The eigenvalues of the Hamiltonian of the quantised wave map on `n + 1` points tend, as `τ → ∞`,
to those of `n + 1` independent billiards. -/
theorem gowdy_decouples {κ : Type*} (T : WaveSystem κ) {ħ : ℝ} (h : 0 < ħ) (n k : ℕ) :
    Tendsto (fun τ => lamN T (n + 1) k (eps (gCl ħ) n τ)) atTop (𝓝 (lamN T (n + 1) k 0)) := by
  refine (lamN_tendsto_zero T (n + 1) k).comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun τ => eps_nonneg _ _ _⟩)
  have h1 : Tendsto (fun τ : ℝ => Real.exp (-2 * τ) / ħ ^ 2) atTop (𝓝 (0 / ħ ^ 2)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).div_const _
  rw [zero_div] at h1
  exact h1.congr fun τ => (gowdy_eps h n τ).symm

theorem gRen_sq {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (n : ℕ) (hn : 0 ≤ ħ * Z ħ n) (τ : ℝ) :
    gRen Z ħ n τ ^ 2 = ħ * Z ħ n * Real.exp τ := by
  rw [gRen, mul_pow, Real.sq_sqrt hn, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- **With a renormalisation the coupling of neighbouring points is `e^(−2τ)/(ħZ)²`.** -/
theorem gRen_eps {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (n : ℕ) (hn : 0 ≤ ħ * Z ħ n) (τ : ℝ) :
    eps (gRen Z ħ) n τ = Real.exp (-2 * τ) / (ħ * Z ħ n) ^ 2 := by
  have e : gRen Z ħ n τ ^ 4 = (ħ * Z ħ n * Real.exp τ) ^ 2 := by
    rw [show gRen Z ħ n τ ^ 4 = (gRen Z ħ n τ ^ 2) ^ 2 by ring, gRen, mul_pow, Real.sq_sqrt hn, ← Real.exp_nat_mul]
    congr 3
    push_cast
    ring
  rw [eps, epsL, e, mul_pow, ← Real.exp_nat_mul, mul_inv, ← Real.exp_neg, div_eq_mul_inv, mul_comm]
  congr 2
  push_cast
  ring

/-- **Decoupling at the singularity, for every renormalisation.** With `ħ > 0` and `Z ħ n > 0` the eigenvalues of the Hamiltonian on
`n + 1` points tend, as `τ → ∞`, to those of `n + 1` independent billiards. -/
theorem gRen_decouples {κ : Type*} (T : WaveSystem κ) {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (n k : ℕ) (hn : 0 < ħ * Z ħ n) :
    Tendsto (fun τ => lamN T (n + 1) k (eps (gRen Z ħ) n τ)) atTop (𝓝 (lamN T (n + 1) k 0)) := by
  refine (lamN_tendsto_zero T (n + 1) k).comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun τ => eps_nonneg _ _ _⟩)
  have h1 : Tendsto (fun τ : ℝ => Real.exp (-2 * τ) / (ħ * Z ħ n) ^ 2) atTop (𝓝 (0 / (ħ * Z ħ n) ^ 2)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).div_const _
  rw [zero_div] at h1
  exact h1.congr fun τ => (gRen_eps n hn.le τ).symm

/-- With no renormalisation the coupling `gRen` is that of the classical wave map. -/
theorem gRen_one : gRen (fun _ _ => 1) = gCl := by
  funext ħ n τ
  simp [gRen, gCl]

/-- No renormalisation, `Z = 1` and `A = f`, satisfies `Renormalised`: the clause can be met. -/
theorem renormalised_one (f : ℕ → Obs) : Renormalised (fun _ _ => 1) (fun _ _ => f) f where
  Z_pos _ _ _ := one_pos
  Z_classical ε hε := ⟨1, one_pos, fun _ _ _ _ => by simpa using hε⟩
  A_classical ε hε := ⟨1, one_pos, fun _ _ _ _ _ _ => by simpa using hε⟩

/-! ## 2. The evolution with frozen couplings -/

section frozen

variable {κ : Type*} (T : WaveSystem κ)

/-- In the basis of eigenvectors the Hamiltonian multiplies the coefficients by the eigenvalues. -/
theorem repr_ham (N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 ≤ ε) (x : (ham T N hε).domain) (j : ℕ) :
    (eigB T N hε).repr (ham T N hε x) j = (lamN T N j ε : ℂ) * (eigB T N hε).repr (x : HN N) j := by
  obtain ⟨h, e⟩ := eigB_eigen T N hε j
  have hs : ⟪ham T N hε ⟨eigB T N hε j, h⟩, (x : HN N)⟫_ℂ = ⟪eigB T N hε j, ham T N hε x⟫_ℂ :=
    op_formalAdjoint _ _ ⟨eigB T N hε j, h⟩ x
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, ← hs, e, inner_smul_left, Complex.conj_ofReal]

variable (L : ℝ) (g c : ℕ → ℝ) (n : ℕ)

/-- The frequencies of the evolution with the couplings `g n`, `c n`. -/
def freq (j : ℕ) : ℝ :=
  rate L (fun m _ => g m) (fun m _ => c m) n 0 * (lamN T (n + 1) j (epsL g n) - lamN T (n + 1) 0 (epsL g n))

/-- **With couplings that do not depend on the time `IsLatticeFlow` is satisfied** by the unitary group of the Hamiltonian. -/
theorem frozen_flow : IsLatticeFlow T L (fun m _ => g m) (fun m _ => c m) n
    fun τ σ => Evolution.flow (eigB T (n + 1) (epsL_nonneg g n)) (freq T L g c n) (τ - σ) where
  refl τ := by rw [sub_self, Evolution.flow_zero]
  comp ρ σ τ := by rw [← Evolution.flow_add]; congr 1; ring
  continuous σ x := (Evolution.continuous_flow _ _ x).comp (continuous_id.sub continuous_const)
  schrodinger σ x F τ := by
    obtain ⟨h, -⟩ := ham_core T (n + 1) (eps_nonneg (fun m _ => g m) n τ) F
    refine ⟨h, ?_⟩
    set b := eigB T (n + 1) (epsL_nonneg g n)
    set r := rate L (fun m _ => g m) (fun m _ => c m) n 0 with hr
    set u : HN (n + 1) := cv none F
    set Hu : HN (n + 1) := ham T (n + 1) (epsL_nonneg g n) ⟨u, h⟩
    set l0 := lamN T (n + 1) 0 (epsL g n)
    have hH : ∀ j, b.repr Hu j = (lamN T (n + 1) j (epsL g n) : ℂ) * b.repr u j := fun j =>
      repr_ham T (n + 1) (epsL_nonneg g n) ⟨u, h⟩ j
    obtain ⟨hd, e⟩ := Evolution.gen_of_coef b (freq T L g c n) (f := u) (g := (r : ℂ) • (Hu - (l0 : ℂ) • u)) fun j => by
      rw [Evolution.repr_smul', map_sub, lp.coeFn_sub, Pi.sub_apply, Evolution.repr_smul', hH, freq]
      push_cast
      ring
    have h1 := Evolution.hasDerivAt_flow b (freq T L g c n) ⟨u, hd⟩ (-(τ - σ))
    rw [e] at h1
    have h2 : HasDerivAt (fun t : ℝ => -(t - σ)) (-1) τ := ((hasDerivAt_id τ).sub_const σ).neg
    have h3 := (h1.scomp τ h2).inner ℂ (hasDerivAt_const τ x)
    have move : ∀ (t : ℝ) (y : HN (n + 1)), ⟪Evolution.flow b (freq T L g c n) (-t) y, x⟫_ℂ =
        ⟪y, Evolution.flow b (freq T L g c n) t x⟫_ℂ := fun t y => by
      rw [← (Evolution.flow b (freq T L g c n) t).inner_map_map]
      congr 1
      have := congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S y) (Evolution.flow_add b (freq T L g c n) t (-t))
      rw [add_neg_cancel, Evolution.flow_zero] at this
      exact this.symm
    have h4 : (fun t => ⟪u, Evolution.flow b (freq T L g c n) (t - σ) x⟫_ℂ) =
        fun t => ⟪((fun s : ℝ => Evolution.flow b (freq T L g c n) s u) ∘ fun t => -(t - σ)) t, x⟫_ℂ := funext fun t => (move _ _).symm
    show HasDerivAt (fun t => ⟪u, Evolution.flow b (freq T L g c n) (t - σ) x⟫_ℂ) _ τ
    rw [h4]
    refine h3.congr_deriv ?_
    rw [inner_zero_right, zero_add, _root_.neg_smul, one_smul, _root_.neg_smul, neg_neg, inner_smul_left, move, inner_smul_left, inner_sub_left,
      inner_smul_left, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    rfl

end frozen

/-! ## 3. Observables that distinguish the points of the table -/

/-- The distance to the orbit of `a` under the reflection group, cut off at `1`. -/
def orbObs (a : ℍ) : Obs := by
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun z => min (Metric.infDist z (range fun g : W => g • a)) 1)
    ((Metric.continuous_infDist_pt _).min continuous_const) 1 fun z => ?_, fun g z => ?_⟩
  · rw [Real.norm_of_nonneg (le_min Metric.infDist_nonneg zero_le_one)]
    exact min_le_right _ _
  · show min (Metric.infDist (g • z) _) 1 = min (Metric.infDist z _) 1
    congr 1
    have h : (fun z : ℍ => g • z) '' (range fun k : W => k • a) = range fun k : W => k • a := by
      ext y
      constructor
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨g * k, mul_smul _ _ _⟩
      · rintro ⟨k, rfl⟩
        exact ⟨(g⁻¹ * k) • a, ⟨g⁻¹ * k, rfl⟩, by simp only [mul_smul, smul_inv_smul]⟩
    conv_lhs => rw [← h]
    exact Metric.infDist_image (Isometry.of_dist_eq fun z w => dist_smul g z w)

theorem orbObs_apply (a z : ℍ) : (orbObs a).1 z = min (Metric.infDist z (range fun g : W => g • a)) 1 := rfl

/-- **Countably many observables distinguish the points of the table.** -/
theorem exists_separating : ∃ f : ℕ → Obs, Separating f := by
  refine ⟨fun v => orbObs (TopologicalSpace.denseSeq ℍ v), fun z hz w hw hne => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_tile w hw
  obtain ⟨r', hr', hball'⟩ := Metric.isOpen_iff.1 isOpen_tile z hz
  have hd : 0 < dist z w := dist_pos.2 hne
  set ρ := min (min (r / 2) (r' / 2)) (min (dist z w / 3) (1 / 2)) with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨v, hv⟩ := (TopologicalSpace.denseRange_denseSeq ℍ).exists_dist_lt z hρ0
  set a := TopologicalSpace.denseSeq ℍ v
  have k1 : ρ ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : ρ ≤ r' / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : ρ ≤ dist z w / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have k4 : ρ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have ha : a ∈ tile := hball' (by rw [Metric.mem_ball, dist_comm]; linarith)
  have hne' : (range fun g : W => g • a).Nonempty := range_nonempty _
  have h1 : Metric.infDist z (range fun g : W => g • a) < ρ :=
    (Metric.infDist_le_dist_of_mem (show a ∈ range fun g : W => g • a from ⟨1, one_smul _ _⟩)).trans_lt hv
  have h2 : ρ ≤ Metric.infDist w (range fun g : W => g • a) := by
    refine (Metric.le_infDist hne').2 ?_
    rintro _ ⟨g, rfl⟩
    by_contra hlt
    push Not at hlt
    have hm : g • a ∈ tile := hball (by rw [Metric.mem_ball, dist_comm]; linarith)
    have hg := eq_one_of_mem_tile ha hm
    simp only [hg, one_smul] at hlt
    have := dist_triangle z a w
    rw [dist_comm a w] at this
    linarith
  refine ⟨v, ?_⟩
  rw [orbObs_apply, orbObs_apply, min_eq_left (h1.le.trans (k4.trans (by norm_num)))]
  exact (h1.trans_le (le_min h2 (k4.trans (by norm_num)))).ne

end RH.GravityLaw.Root
