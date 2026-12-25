import Vendor.Whole.Dec25.RootIILimit.GibbsLattice
import Vendor.Whole.Dec25.RootIILimit.GibbsConvex

/-!
# The first law of the thermal states of the lattice, with the coupling changing

`thermV ε t = ∑_k thermW k · ⟨V⟩_k`, the thermal mean of `V = ∑ d(z_i, z_{i+1})²`, `⟨V⟩_k` its mean in the level `k`.

* **`peierls`**: `Tr e^{−t'H(ε')}` is at least `∑_k e^{−t' ⟨e_k, H(ε') e_k⟩}`, `e_k` the eigenvectors at another coupling `ε`. `plane_le`: so the partition function, as a function of the
  inverse temperature and the coupling, lies above its tangent plane at every point.
* `hasDerivAt_circleZ_eps`: `∂_ε circleZ = −t · circleZ · thermV`, for `ε > 0`: the plane from below, `circleZ_second_diff` (`GibbsConvex.lean`) from above. No derivative of a level is used.
* **`hasDerivAt_circleZ_path`**: the partition function is differentiable along every differentiable path in the plane of `t > 0`, `ε > 0`.
* **`thermal_first_law`**: along every such path `d log thermZ = −Q dt − t (⟨V⟩ − ⟨V⟩_lowest) dε`, `Q` the thermal heat; and for the entropy `S`: `S` has the derivative `s` exactly when
  `Q` has the derivative `s/t + (⟨V⟩ − ⟨V⟩_lowest) ε'`: **`dQ = T dS + work`**.
* **`gowdy_thermal_first_law`**: for the couplings `ε = e^{−2τ}/(ħZ)²` and the rate `ρ = ħZ(n+1)/2L` of the Gowdy lattice at any differentiable temperature `Θ(τ) > 0`:
  `d(ρQ)/dτ = Θ dS/dτ − 2ρε(⟨V⟩ − ⟨V⟩_lowest)`. The last term is the one of `gowdy_first_law` (`FlipLaw.lean`) with the thermal mean in the place of the mean in the evolved state: there it
  is the whole change of the heat.

**What is assumed.** Nothing for `d log thermZ`. That `Q` (equivalently `S`) is differentiable along a path on which the coupling changes is not proved in this file: the law is stated as an
equivalence. It is proved in `GibbsSmooth.lean`, which has the law with nothing assumed (`thermal_first_law'`, `gowdy_thermal_first_law'`). That the thermal states are what the evolution makes of a state is not claimed.
**Triviality.** `peierls` and `plane_le` hold for any `H₀ + εV` with compact resolvent and a finite partition function. The bound from above uses the path integral of the lattice.

Used by name: `form_shift`, `hasDerivWithinAt_lowest`, `eigSpec`, `meanV` (`FlipHeat.lean`), `hasSum_form` (`FlipForm.lean`), `hasSum_circleZ` (`CircleTrace.lean`), `GibbsLattice.lean`,
`GibbsConvex.lean`. New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Set Filter RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit.Gibbs
open RH.GravityLaw.CircleBox (circleZ hasSum_circleZ circleZ_pos)

open scoped Topology InnerProductSpace

/-- A function between two functions with the same value and the same derivative at a point has that derivative there. -/
theorem hasDerivAt_of_between {f l u : ℝ → ℝ} {x d : ℝ} (hl : HasDerivAt l d x) (hu : HasDerivAt u d x) (h1 : l x = f x) (h2 : u x = f x)
    (h : ∀ᶠ y in 𝓝 x, l y ≤ f y ∧ f y ≤ u y) : HasDerivAt f d x := by
  rw [hasDerivAt_iff_isLittleO] at hl hu ⊢
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1 ?_) (hl.norm_left.add hu.norm_left)
  filter_upwards [h] with y hy
  rw [one_mul, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, h1, h2, abs_le]
  constructor
  · linarith [neg_abs_le (l y - f x - (y - x) • d), abs_nonneg (u y - f x - (y - x) • d)]
  · linarith [le_abs_self (u y - f x - (y - x) • d), abs_nonneg (l y - f x - (y - x) • d)]

variable {κ : Type*} (T : WaveSystem κ) (n : ℕ)

/-- The mean of the coupling in the level `k` (`0` for `ε < 0`). -/
def levV (ε : ℝ) (k : ℕ) : ℝ := if h : 0 ≤ ε then meanV (eigB T (n + 1) h k) else 0

/-- **The thermal mean of the coupling.** -/
def thermV (ε t : ℝ) : ℝ := ∑' k, thermW T n ε t k * levV T n ε k

variable {n} {ε : ℝ} (hε : 0 ≤ ε)
include hε

theorem levV_eq (k : ℕ) : levV T n ε k = meanV (eigB T (n + 1) hε k) := dif_pos hε

theorem levV_nonneg (k : ℕ) : 0 ≤ levV T n ε k := by rw [levV_eq T hε]; exact meanV_nonneg _

/-- The form of an eigenvector at its own coupling. -/
theorem form_eig (k : ℕ) : (⟪(eigSpec T n hε).φ k, formM (n + 1) ε ((eigSpec T n hε).φ k)⟫_ℂ).re = 1 + lamN T (n + 1) k ε := by
  rw [(eigSpec T n hε).inner_φ, if_pos rfl, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_re]; rfl

theorem levV_le (k : ℕ) : levV T n ε k ≤ ‖coupOp (n + 1)‖ * (1 + lamN T (n + 1) k ε) := by
  set q := (eigSpec T n hε).φ k with hq
  have h0 : embN (n + 1) q = eigB T (n + 1) hε k := (eigSpec T n hε).emb_φ k
  rw [levV_eq T hε, ← h0, ← re_coup, ← form_eig T hε k]
  calc _ ≤ ‖⟪q, coupOp (n + 1) q⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖q‖ * (‖coupOp (n + 1)‖ * ‖q‖) := (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((coupOp (n + 1)).le_opNorm q) (norm_nonneg _))
    _ = ‖coupOp (n + 1)‖ * ‖q‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_sq_le_inner (one_le_formM (n + 1) hε) q) (ContinuousLinearMap.opNorm_nonneg _)

theorem hasSum_thermV {t : ℝ} (ht : 0 < t) : HasSum (fun k => thermW T n ε t k * levV T n ε k) (thermV T n ε t) := by
  have he := levels_lattice T n hε
  refine (Summable.of_nonneg_of_le (fun k => mul_nonneg (gW_pos he ht k).le (levV_nonneg T hε k)) (fun k => ?_)
    (((hasSum_gW he ht).summable.mul_left (1 + lamN T (n + 1) 0 ε)).add (hasSum_gQ he ht).summable |>.mul_left ‖coupOp (n + 1)‖)).hasSum
  refine (mul_le_mul_of_nonneg_left (levV_le T hε k) (gW_pos he ht k).le).trans (le_of_eq ?_)
  rw [levN]; ring

/-- The mean energy at the coupling `ε'` of the level `k` of the coupling `ε`. -/
theorem energy_other {ε' : ℝ} (hε' : 0 ≤ ε') (k : ℕ) :
    HasSum (fun j => lamN T (n + 1) j ε' * ‖⟪eigB T (n + 1) hε' j, eigB T (n + 1) hε k⟫_ℂ‖ ^ 2) (lamN T (n + 1) k ε + (ε' - ε) * levV T n ε k) := by
  have h0 : embN (n + 1) ((eigSpec T n hε).φ k) = eigB T (n + 1) hε k := (eigSpec T n hε).emb_φ k
  have h1 := hasSum_form (eigSpec T n hε') (one_le_formM (n + 1) hε') ((eigSpec T n hε).φ k)
  have h2 := hasSum_norm_sq T n hε' (eigB T (n + 1) hε k)
  rw [form_shift ε' ε, form_eig T hε, h0, ← levV_eq T hε] at h1
  rw [(eigB T (n + 1) hε).orthonormal.1 k, one_pow] at h2
  have h3 := h1.sub h2
  rw [show 1 + lamN T (n + 1) k ε + (ε' - ε) * levV T n ε k - 1 = lamN T (n + 1) k ε + (ε' - ε) * levV T n ε k by ring] at h3
  refine h3.congr_fun fun j => ?_
  show _ = (1 + lamN T (n + 1) j ε') * ‖⟪eigB T (n + 1) hε' j, embN (n + 1) ((eigSpec T n hε).φ k)⟫_ℂ‖ ^ 2 - _
  rw [h0]; ring

/-- **Peierls' inequality**: the partition function at `(t', ε')` is at least the sum of `e^{−t' ⟨e_k, H(ε') e_k⟩}` over the eigenvectors at any other coupling. -/
theorem peierls {ε' t' : ℝ} (hε' : 0 ≤ ε') (ht' : 0 < t') :
    Summable (fun k => Real.exp (-(t' * (lamN T (n + 1) k ε + (ε' - ε) * levV T n ε k)))) ∧
      ∑' k, Real.exp (-(t' * (lamN T (n + 1) k ε + (ε' - ε) * levV T n ε k))) ≤ circleZ T ε' t' (n + 1) := by
  set m : ℕ → ℝ := fun k => lamN T (n + 1) k ε + (ε' - ε) * levV T n ε k with hm
  set p : ℕ → ℕ → ℝ := fun k j => ‖⟪eigB T (n + 1) hε' j, eigB T (n + 1) hε k⟫_ℂ‖ ^ 2 with hp
  have hp0 : ∀ k j, 0 ≤ p k j := fun k j => sq_nonneg _
  have hZ := hasSum_circleZ T (n + 1) hε' ht'
  have h1 : ∀ k, HasSum (p k) 1 := fun k => by
    have := hasSum_norm_sq T n hε' (eigB T (n + 1) hε k)
    rwa [(eigB T (n + 1) hε).orthonormal.1 k, one_pow] at this
  have h2 : ∀ j (s : Finset ℕ), ∑ k ∈ s, p k j ≤ 1 := fun j s => by
    have := hasSum_norm_sq T n hε (eigB T (n + 1) hε' j)
    rw [(eigB T (n + 1) hε').orthonormal.1 j, one_pow] at this
    refine (Finset.sum_le_sum fun k _ => ?_).trans (sum_le_hasSum s (fun k _ => sq_nonneg _) this)
    simp only [hp]; rw [norm_inner_symm]
  have h3 : ∀ k, Summable fun j => p k j * Real.exp (-(t' * lamN T (n + 1) j ε')) := fun k =>
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hp0 k j) (Real.exp_pos _).le)
      (fun j => mul_le_of_le_one_left (Real.exp_pos _).le (le_hasSum (h1 k) j fun i _ => hp0 k i)) hZ.summable
  have h4 : ∀ k, Real.exp (-(t' * m k)) ≤ ∑' j, p k j * Real.exp (-(t' * lamN T (n + 1) j ε')) := fun k => by
    have a := (((h1 k).mul_left (1 + t' * m k)).sub ((energy_other T (n := n) hε hε' k).mul_left t')).mul_left (Real.exp (-(t' * m k)))
    rw [show Real.exp (-(t' * m k)) * ((1 + t' * m k) * 1 - t' * (lamN T (n + 1) k ε + (ε' - ε) * levV T n ε k)) = Real.exp (-(t' * m k)) by
      simp only [hm]; ring] at a
    refine hasSum_le (fun j => ?_) a (h3 k).hasSum
    have b := Real.add_one_le_exp (t' * m k - t' * lamN T (n + 1) j ε')
    have c : Real.exp (-(t' * lamN T (n + 1) j ε')) = Real.exp (-(t' * m k)) * Real.exp (t' * m k - t' * lamN T (n + 1) j ε') := by
      rw [← Real.exp_add]; congr 1; ring
    rw [c]
    have d := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (hp0 k j)) (Real.exp_pos (-(t' * m k))).le
    refine le_trans (le_of_eq ?_) (d.trans (le_of_eq ?_)) <;> simp only [hp] <;> ring
  have h5 : ∀ s : Finset ℕ, ∑ k ∈ s, Real.exp (-(t' * m k)) ≤ circleZ T ε' t' (n + 1) := fun s => by
    refine (Finset.sum_le_sum fun k _ => h4 k).trans ?_
    rw [← Summable.tsum_finsetSum fun k _ => h3 k, ← hZ.tsum_eq]
    refine (summable_sum fun k _ => h3 k).tsum_le_tsum (fun j => ?_) hZ.summable
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (h2 j s)
  have h6 : Summable fun k => Real.exp (-(t' * m k)) := summable_of_sum_le (fun k => (Real.exp_pos _).le) h5
  exact ⟨h6, h6.tsum_le_of_sum_le h5⟩

theorem circleZ_mul_thermW {t : ℝ} (ht : 0 < t) (k : ℕ) : circleZ T ε t (n + 1) * thermW T n ε t k = Real.exp (-(t * lamN T (n + 1) k ε)) := by
  have a := thermZ_eq T n hε ht
  have b := gZ_pos (levels_lattice T n hε) ht
  rw [thermW, gW, ← mul_div_assoc, div_eq_iff b.ne']
  change _ = _ * thermZ T n ε t
  rw [a, levN, show -(t * (lamN T (n + 1) k ε - lamN T (n + 1) 0 ε)) = -(t * lamN T (n + 1) k ε) + t * lamN T (n + 1) 0 ε by ring, Real.exp_add]
  ring

/-- **The partition function lies above its tangent plane** at every point: in the inverse temperature with slope minus the mean energy, in the coupling with slope `−t ⟨V⟩`. -/
theorem plane_le {ε' t t' : ℝ} (ht : 0 < t) (hε' : 0 ≤ ε') (ht' : 0 < t') :
    circleZ T ε t (n + 1) * (1 - (t' - t) * (thermQ T n ε t + lamN T (n + 1) 0 ε) - t' * (ε' - ε) * thermV T n ε t) ≤ circleZ T ε' t' (n + 1) := by
  have he := levels_lattice T n hε
  obtain ⟨h1, h2⟩ := peierls T (n := n) hε hε' ht'
  refine le_trans ?_ h2
  set Z := circleZ T ε t (n + 1) with hZ
  have hw : ∀ k, Z * thermW T n ε t k = Real.exp (-(t * lamN T (n + 1) k ε)) := circleZ_mul_thermW T hε ht
  have hs := (((hasSum_gW he ht).mul_left (1 - (t' - t) * lamN T (n + 1) 0 ε)).sub ((hasSum_gQ he ht).mul_left (t' - t))).sub
    ((hasSum_thermV T (n := n) hε ht).mul_left (t' * (ε' - ε))) |>.mul_left Z
  refine le_trans (le_of_eq ?_) (hasSum_le (fun k => ?_) hs h1.hasSum)
  · rw [thermQ]; ring
  · have b := Real.add_one_le_exp (t * lamN T (n + 1) k ε - t' * (lamN T (n + 1) k ε + (ε' - ε) * levV T n ε k))
    have c : Real.exp (-(t' * (lamN T (n + 1) k ε + (ε' - ε) * levV T n ε k))) = Z * thermW T n ε t k *
        Real.exp (t * lamN T (n + 1) k ε - t' * (lamN T (n + 1) k ε + (ε' - ε) * levV T n ε k)) := by
      rw [hw, ← Real.exp_add]; congr 1; ring
    rw [c]
    have d := mul_le_mul_of_nonneg_left b (show 0 ≤ Z * thermW T n ε t k by rw [hw]; exact (Real.exp_pos _).le)
    refine le_trans (le_of_eq ?_) d
    change Z * ((1 - (t' - t) * lamN T (n + 1) 0 ε) * thermW T n ε t k - (t' - t) * (levN T n ε k * thermW T n ε t k) -
      t' * (ε' - ε) * (thermW T n ε t k * levV T n ε k)) = _
    rw [levN]; ring

/-! ## The derivatives -/

/-- At a fixed coupling. -/
theorem hasDerivAt_circleZ_time {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => circleZ T ε s (n + 1)) (-(circleZ T ε t (n + 1) * (thermQ T n ε t + lamN T (n + 1) 0 ε))) t := by
  have h1 := hasDerivAt_log_gZ (levels_lattice T n hε) ht
  have h2 : HasDerivAt (fun s => Real.exp (Real.log (thermZ T n ε s) - s * lamN T (n + 1) 0 ε))
      (Real.exp (Real.log (thermZ T n ε t) - t * lamN T (n + 1) 0 ε) * (-thermQ T n ε t - 1 * lamN T (n + 1) 0 ε)) t :=
    (h1.sub ((hasDerivAt_id t).mul_const _)).exp
  have e : ∀ s, 0 < s → circleZ T ε s (n + 1) = Real.exp (Real.log (thermZ T n ε s) - s * lamN T (n + 1) 0 ε) := fun s hs => by
    rw [Real.exp_sub, Real.exp_log (one_pos.trans_le (one_le_thermZ T n hε hs)), thermZ_eq T n hε hs, mul_div_assoc, div_self (Real.exp_pos _).ne', mul_one]
  refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds ht] with s hs using e s hs
  · rw [← e t ht]; ring

omit hε in
/-- **The partition function is differentiable in the coupling**, with derivative `−t Z ⟨V⟩`. -/
theorem hasDerivAt_circleZ_eps (hε : 0 < ε) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun a => circleZ T a t (n + 1)) (-(circleZ T ε t (n + 1) * (t * thermV T n ε t))) ε := by
  obtain ⟨K, hK⟩ := circleZ_second_diff T ht (n + 1) hε
  set Z := circleZ T ε t (n + 1) with hZ
  set B := Z * (t * thermV T n ε t) with hB
  have low : ∀ a, 0 ≤ a → Z - (a - ε) * B ≤ circleZ T a t (n + 1) := fun a ha => by
    refine le_trans (le_of_eq ?_) (plane_le T (n := n) hε.le ht ha ht)
    rw [hB, ← hZ]; ring
  have d1 : HasDerivAt (fun a : ℝ => a - ε) 1 ε := (hasDerivAt_id ε).sub_const ε
  refine hasDerivAt_of_between (l := fun a => Z - (a - ε) * B) (u := fun a => Z - (a - ε) * B + K * (a - ε) ^ 2)
    (((d1.mul_const B).const_sub Z).congr_deriv (by ring))
    ((((d1.mul_const B).const_sub Z).add ((d1.pow 2).const_mul K)).congr_deriv (by simp)) (by simp [hZ]) (by simp [hZ]) ?_
  filter_upwards [Metric.closedBall_mem_nhds ε (half_pos hε)] with a ha
  rw [Metric.mem_closedBall, Real.dist_eq] at ha
  have ha' := abs_le.1 ha
  refine ⟨low a (by linarith), ?_⟩
  have h1 := hK (a - ε) ha
  have h2 := low (ε - (a - ε)) (by linarith)
  rw [add_sub_cancel] at h1
  linarith

omit hε in
/-- **The partition function is differentiable along every differentiable path** of inverse temperatures `t > 0` and couplings `ε > 0`. -/
theorem hasDerivAt_circleZ_path {t ε : ℝ → ℝ} {t' ε' τ : ℝ} (ht : HasDerivAt t t' τ) (hε : HasDerivAt ε ε' τ) (t0 : 0 < t τ) (e0 : 0 < ε τ) :
    HasDerivAt (fun s => circleZ T (ε s) (t s) (n + 1))
      (-(circleZ T (ε τ) (t τ) (n + 1) * ((thermQ T n (ε τ) (t τ) + lamN T (n + 1) 0 (ε τ)) * t' + t τ * thermV T n (ε τ) (t τ) * ε'))) τ := by
  set Z := circleZ T (ε τ) (t τ) (n + 1) with hZ
  set A := thermQ T n (ε τ) (t τ) + lamN T (n + 1) 0 (ε τ) with hA
  set B := thermV T n (ε τ) (t τ) with hB
  -- the two points whose middle is `(t s, ε s)` in the coordinates `(t, tε)`
  set c : ℝ → ℝ := fun s => (ε s - ε τ) * t s / t τ with hc
  have dc : HasDerivAt c ε' τ := (((hε.sub_const (ε τ)).mul ht).div_const (t τ)).congr_deriv (by simp only [sub_self, zero_mul, add_zero]; field_simp)
  have c0 : c τ = 0 := by simp [hc]
  have dt2 : HasDerivAt (fun s => t τ + 2 * (t s - t τ)) (2 * t') τ := ((ht.sub_const (t τ)).const_mul 2).const_add _
  have de2 : HasDerivAt (fun s => ε τ + 2 * c s) (2 * ε') τ := (dc.const_mul 2).const_add _
  have u1 : HasDerivAt (fun s => circleZ T (ε τ) (t τ + 2 * (t s - t τ)) (n + 1)) (-(Z * A) * (2 * t')) τ := by
    refine HasDerivAt.comp (h₂ := fun a => circleZ T (ε τ) a (n + 1)) τ ?_ dt2
    rw [sub_self, mul_zero, add_zero]; exact hasDerivAt_circleZ_time T e0.le t0
  have u2 : HasDerivAt (fun s => circleZ T (ε τ + 2 * c s) (t τ) (n + 1)) (-(Z * (t τ * B)) * (2 * ε')) τ := by
    refine HasDerivAt.comp (h₂ := fun a => circleZ T a (t τ) (n + 1)) τ ?_ de2
    rw [c0, mul_zero, add_zero]; exact hasDerivAt_circleZ_eps T e0 t0
  have dl : HasDerivAt (fun s => Z * (1 - (t s - t τ) * A - t s * (ε s - ε τ) * B)) (-(Z * (A * t' + t τ * B * ε'))) τ :=
    ((((ht.sub_const (t τ)).mul_const A).const_sub 1).sub ((ht.mul (hε.sub_const (ε τ))).mul_const B) |>.const_mul Z).congr_deriv (by
      simp only [sub_self, mul_zero, zero_add]; ring)
  refine hasDerivAt_of_between dl (u := fun s => (circleZ T (ε τ) (t τ + 2 * (t s - t τ)) (n + 1) + circleZ T (ε τ + 2 * c s) (t τ) (n + 1)) / 2)
    (((u1.add u2).div_const 2).congr_deriv (by ring)) (by simp [hZ]) (by simp [c0]) ?_
  filter_upwards [ht.continuousAt.eventually (lt_mem_nhds t0), hε.continuousAt.eventually (lt_mem_nhds e0),
    dt2.continuousAt.eventually (lt_mem_nhds (show 0 < t τ + 2 * (t τ - t τ) by simpa using t0)),
    de2.continuousAt.eventually (lt_mem_nhds (show 0 < ε τ + 2 * c τ by simpa [c0] using e0))] with s s1 s2 s3 s4
  refine ⟨plane_le T (n := n) e0.le t0 s2.le s1, ?_⟩
  have p1 := plane_le T (n := n) s2.le s1 e0.le s3
  have p2 := plane_le T (n := n) s2.le s1 s4.le t0
  have e : t τ * (ε τ + 2 * c s - ε s) = (t τ + 2 * (t s - t τ)) * (ε s - ε τ) := by
    simp only [hc]; field_simp; ring
  rw [e] at p2
  rw [le_div_iff₀ two_pos]
  refine le_trans (le_of_eq ?_) (add_le_add p1 p2)
  ring

/-! ## The first law -/

omit hε in
/-- **The first law of the thermal states of the lattice**: `d log thermZ = −Q dt − t(⟨V⟩ − ⟨V⟩_lowest) dε` along every differentiable path with `t, ε > 0`, and
**`dQ = T dS + (⟨V⟩ − ⟨V⟩_lowest) dε`**, `T = 1/t`: the heat has the derivative `s/t + (⟨V⟩ − ⟨V⟩_lowest) ε'` exactly when the entropy has the derivative `s`. -/
theorem thermal_first_law {t ε : ℝ → ℝ} {t' ε' τ : ℝ} (ht : HasDerivAt t t' τ) (hε : HasDerivAt ε ε' τ) (t0 : 0 < t τ) (e0 : 0 < ε τ) :
    HasDerivAt (fun s => Real.log (thermZ T n (ε s) (t s)))
      (-(thermQ T n (ε τ) (t τ) * t') - t τ * ((thermV T n (ε τ) (t τ) - meanV (vac T (n + 1) e0.le)) * ε')) τ ∧
    ∀ s : ℝ, HasDerivAt (fun s => thermS T n (ε s) (t s)) s τ ↔
      HasDerivAt (fun s => thermQ T n (ε s) (t s)) (1 / t τ * s + (thermV T n (ε τ) (t τ) - meanV (vac T (n + 1) e0.le)) * ε') τ := by
  have ev : ∀ᶠ s in 𝓝 τ, 0 < t s ∧ 0 < ε s :=
    (ht.continuousAt.eventually (lt_mem_nhds t0)).and (hε.continuousAt.eventually (lt_mem_nhds e0))
  have hZ0 := circleZ_pos T (n + 1) e0.le t0
  have d1 := (hasDerivAt_circleZ_path T (n := n) ht hε t0 e0).log hZ0.ne'
  have d2 : HasDerivAt (fun s => lamN T (n + 1) 0 (ε s)) (meanV (vac T (n + 1) e0.le) * ε') τ :=
    ((hasDerivWithinAt_lowest T n e0.le).hasDerivAt (Ici_mem_nhds e0)).comp τ hε
  have h1 : HasDerivAt (fun s => Real.log (thermZ T n (ε s) (t s)))
      (-(thermQ T n (ε τ) (t τ) * t') - t τ * ((thermV T n (ε τ) (t τ) - meanV (vac T (n + 1) e0.le)) * ε')) τ := by
    refine ((d1.add (ht.mul d2)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [ev] with s hs
      rw [thermZ_eq T n hs.2.le hs.1, Real.log_mul (circleZ_pos T (n + 1) hs.2.le hs.1).ne' (Real.exp_pos _).ne', Real.log_exp]; rfl
    · rw [neg_div, mul_div_cancel_left₀ _ hZ0.ne']; ring
  refine ⟨h1, fun s => ⟨fun hS => ?_, fun hQ => ?_⟩⟩
  · refine (((hS.sub h1).div ht t0.ne').congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [ev] with r hr
      have a := (thermal_dQ T n hr.2.le hr.1).1
      show _ = (thermS T n (ε r) (t r) - Real.log (thermZ T n (ε r) (t r))) / t r
      rw [a, add_sub_cancel_right, mul_div_cancel_left₀ _ hr.1.ne']
    · have a := (thermal_dQ T n e0.le t0).1
      simp only [Pi.sub_apply]
      rw [a]; field_simp; ring
  · refine (((ht.mul hQ).add h1).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [ev] with r hr
      exact (thermal_dQ T n hr.2.le hr.1).1
    · field_simp; ring

omit hε in
/-- **The first law of the thermal states of the Gowdy lattice**: with the rate `ρ = ħZ(n+1)/2L`, the couplings `ε(τ) = e^{−2τ}/(ħZ)²` and any differentiable temperature `Θ(τ) > 0`, the
heat `ρQ` changes by the temperature times the change of the entropy and by the work `−2ρε(⟨V⟩ − ⟨V⟩_lowest)`. -/
theorem gowdy_thermal_first_law {ħ Z L : ℝ} (hZ : 0 < ħ * Z) (hL : 0 < L) {Θ : ℝ → ℝ} {Θ' τ : ℝ} (hΘ : HasDerivAt Θ Θ' τ) (h0 : 0 < Θ τ) :
    let ρ := ħ * Z * ((n : ℝ) + 1) / (2 * L)
    let ε := fun s : ℝ => Real.exp (-2 * s) / (ħ * Z) ^ 2
    ∀ (he : 0 ≤ ε τ) (s : ℝ), HasDerivAt (fun r => thermS T n (ε r) (ρ / Θ r)) s τ ↔
      HasDerivAt (fun r => ρ * thermQ T n (ε r) (ρ / Θ r))
        (Θ τ * s - 2 * (ρ * ε τ * (thermV T n (ε τ) (ρ / Θ τ) - meanV (vac T (n + 1) he)))) τ := by
  intro ρ ε he s
  have hρ : 0 < ρ := by positivity
  have e0 : 0 < ε τ := by positivity
  have hε : HasDerivAt ε (-2 * ε τ) τ := ((((hasDerivAt_id τ).const_mul (-2)).exp).div_const _).congr_deriv (by simp only [ε, id]; ring)
  have ht : HasDerivAt (fun r => ρ / Θ r) (-(ρ * Θ') / Θ τ ^ 2) τ :=
    ((hasDerivAt_const τ ρ).div hΘ h0.ne').congr_deriv (by ring)
  rw [(thermal_first_law T (n := n) ht hε (div_pos hρ h0) e0).2 s]
  constructor
  · intro h
    refine (h.const_mul ρ).congr_deriv ?_
    field_simp; ring
  · intro h
    have h1 := h.const_mul ρ⁻¹
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).congr_deriv ?_
    · show _ = ρ⁻¹ * (ρ * _); rw [inv_mul_cancel_left₀ hρ.ne']
    · field_simp; ring

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.peierls
#print axioms RH.GravityLaw.RootIILimit.plane_le
#print axioms RH.GravityLaw.RootIILimit.hasDerivAt_circleZ_eps
#print axioms RH.GravityLaw.RootIILimit.hasDerivAt_circleZ_path
#print axioms RH.GravityLaw.RootIILimit.thermal_first_law
#print axioms RH.GravityLaw.RootIILimit.gowdy_thermal_first_law
