import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Geometry
import Vendor.Whole.Dec24.GravityLaw.WeylLaw.Upper

/-!
# Products of Hecke waves: the uncoupled states of `N` points

`WaveSystem κ` is a Hilbert basis of `L²` of the table made of odd Hecke waves `ψ_k`, `k : κ`, with their spectral
parameters `s_k` and Hecke eigenvalues. For `J : Fin N → κ`, `waveF J (z) = ∏_i ψ_{J i}(z_i)`.

* `lapAt_waveF`, `lap_sum_waveF`: `−y_i²Δ_i waveF = s(1 − s) waveF`, `s = s_{J i}`, so the sum of the `N` Laplacians has
  the eigenvalue `∑_i s_{J i}(1 − s_{J i})`.
* `waveF_wall`: it vanishes when any point is on a wall. `waveF_orthogonal`: distinct tuples are orthogonal.
* `heckeAt_waveF`: it is an eigenfunction of the Hecke operator `T_p` acting at any one point, with eigenvalue
  `λ_p` of the wave there.
* `waveBasis`: the products are a Hilbert basis of `HN N`.
* `finite_ev`, `finite_evN`: finitely many products have total eigenvalue below any bound.

On the proof path: the uncoupled spectrum that the coupled one tends to at the singularity.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound

open scoped ENNReal ComplexConjugate Real InnerProductSpace

variable {N : ℕ}

/-! ## 1. One point -/

/-- **A Hilbert basis of `L²` of the table made of odd Hecke waves.** -/
structure WaveSystem (κ : Type*) where
  /-- the basis -/
  b : HilbertBasis κ ℂ H
  /-- the waves -/
  ψ : κ → ℂ → ℂ
  /-- the spectral parameters -/
  s : κ → ℂ
  /-- the Hecke eigenvalues -/
  lam : κ → ℕ → ℂ
  wave : ∀ k, HeckeWave (ψ k) (s k) (lam k)
  rep : ∀ k, (b k : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => ψ k z

section one

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam)
include h

theorem wave_c2 : ContDiffOn ℝ 2 ψ upper := by exact_mod_cast h.smooth 2

theorem wave_c1 : ContDiffOn ℝ 1 ψ upper := by exact_mod_cast h.smooth 1

theorem memLp_wave : MemLp (fun z : ℍ => ψ z) 2 muT := by
  refine ⟨h.continuous_upper.aestronglyMeasurable, lt_top_iff_ne_top.2 fun htop => h.lintegral_tile_ne_top ?_⟩
  have e := eLpNorm_sq (fun z : ℍ => ψ z) muT
  rw [htop, ENNReal.top_pow two_ne_zero] at e
  exact e.symm

theorem memLp_dwave {D : ℝ × ℝ → ℂ} (hD : ContinuousOn D {p | 0 < p.2}) (hle : ∀ p, ‖D p‖ ^ 2 ≤ energy ψ p) :
    MemLp (fun z : ℍ => (z.im : ℂ) * D (z.re, z.im)) 2 muT := by
  have hc : Continuous fun z : ℍ => (z.im : ℂ) * D (z.re, z.im) :=
    (Complex.continuous_ofReal.comp continuous_im).mul
      (hD.comp_continuous (continuous_re.prodMk continuous_im) fun z => z.im_pos)
  refine ⟨hc.aestronglyMeasurable, lt_top_iff_ne_top.2 fun htop => ?_⟩
  have e := eLpNorm_sq (fun z : ℍ => (z.im : ℂ) * D (z.re, z.im)) muT
  rw [htop, ENNReal.top_pow two_ne_zero] at e
  have e2 := lintegral_tile_grad hD
  have e3 : ∫⁻ z : ℍ, (ENNReal.ofReal z.im * ‖D (z.re, z.im)‖ₑ) ^ 2 ∂muT = ⊤ := by
    rw [e]
    refine lintegral_congr fun z => ?_
    rw [enorm_mul]
    congr 2
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg z.im_pos.le]
  refine lintegral_energy_ne_top h.finite_energy (top_le_iff.1 ?_)
  rw [← e3, ← e2]
  exact lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hle p)

end one

/-! ## 2. Products -/

namespace WaveSystem

variable {κ : Type*} (T : WaveSystem κ)

/-- The product of waves `∏_i ψ_{J i}(z_i)`. -/
def waveF (J : Fin N → κ) (z : Fin N → ℂ) : ℂ := ∏ i, T.ψ (J i) (z i)

/-- The product of the waves at the other points. -/
def rest (J : Fin N → κ) (i : Fin N) (z : Fin N → ℂ) : ℂ := ∏ k ∈ Finset.univ.erase i, T.ψ (J k) (z k)

theorem sl_waveF (J : Fin N → κ) (z : Fin N → ℂ) (i : Fin N) :
    sl (T.waveF J) z i = fun w => T.rest J i z * T.ψ (J i) w := by
  funext w
  rw [sl, waveF, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, mul_comm, rest]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

theorem waveF_eq (J : Fin N → κ) (z : Fin N → ℂ) (i : Fin N) : T.waveF J z = T.rest J i z * T.ψ (J i) (z i) := by
  rw [waveF, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm, rest]

theorem hypLap_const_mul (c : ℂ) (ψ : ℂ → ℂ) (z : ℂ) :
    RH.Paths.Scattering.hypLap (fun w => c * ψ w) z = c * RH.Paths.Scattering.hypLap ψ z := by
  simp only [RH.Paths.Scattering.hypLap, deriv_const_mul_field]
  ring

/-- **The product is an eigenfunction of the Laplacian at each point.** -/
theorem lapAt_waveF (J : Fin N → κ) (i : Fin N) (z : Fin N → ℍ) :
    lapAt i (T.waveF J) z = RH.SelbergHalf.lap 2 (T.s (J i)) * T.waveF J (cz z) := by
  rw [lapAt, sl_waveF, hypLap_const_mul, (T.wave (J i)).lap, T.waveF_eq J (cz z) i]
  simp only [cz]
  ring

/-- **The product is an eigenfunction of the sum of the `N` hyperbolic Laplacians, with eigenvalue
`∑_i s_{J i}(1 − s_{J i})`.** -/
theorem lap_sum_waveF (J : Fin N → κ) (z : Fin N → ℍ) :
    ∑ i, lapAt i (T.waveF J) z = (∑ i, T.s (J i) * (1 - T.s (J i))) * T.waveF J (cz z) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lapAt_waveF, RH.SelbergHalf.lap]
  norm_num

/-- **The product vanishes when any point is on a wall**, wherever the others are. -/
theorem waveF_wall (J : Fin N → κ) (i : Fin N) (z : Fin N → ℂ) : Walls (sl (T.waveF J) z i) := by
  intro x y h1 h2 h3 h4 h5
  rw [sl_waveF]
  show _ * T.ψ (J i) _ = 0
  rw [(T.wave (J i)).walls x y h1 h2 h3 h4 h5, mul_zero]

/-- The Hecke operator `T_p` of the tree acting at the point `i`. -/
def _root_.RH.GravityLaw.ManyPoints.heckeAt (i : Fin N) (p : ℕ) [Fact p.Prime] (F : (Fin N → ℂ) → ℂ)
    (z : Fin N → ℍ) : ℂ :=
  heckeOp p (fun w : ℍ => F (cz (Function.update z i w))) (z i)

/-- **The product is an eigenfunction of every Hecke operator at every point**, with the eigenvalue of the wave there. -/
theorem heckeAt_waveF (J : Fin N → κ) (i : Fin N) (p : ℕ) [Fact p.Prime] (z : Fin N → ℍ) :
    heckeAt i p (T.waveF J) z = T.lam (J i) p * T.waveF J (cz z) := by
  have e : (fun w : ℍ => T.waveF J (cz (Function.update z i w))) = fun w : ℍ => T.rest J i (cz z) * T.ψ (J i) w := by
    funext w
    rw [F_update (T.waveF J), sl_waveF]
  rw [heckeAt, e, heckeOp_smul, (T.wave (J i)).heckeOp_eq p, T.waveF_eq J (cz z) i]
  simp only [cz]
  ring

/-- **The products of waves are a Hilbert basis of the state space of `N` points.** -/
def waveBasis (N : ℕ) : HilbertBasis (Fin N → κ) ℂ (HN N) := prodBasis fun _ => T.b

theorem waveBasis_ae (J : Fin N → κ) :
    (T.waveBasis N J : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => T.waveF J (cz z) := by
  rw [waveBasis, prodBasis_apply]
  exact prodVec_ae_of _ fun i => T.rep (J i)

/-- **Products for distinct tuples are orthogonal**, and each has norm `1`. -/
theorem waveF_orthogonal [DecidableEq κ] (J K : Fin N → κ) :
    ∫ z, conj (T.waveF J (cz z)) * T.waveF K (cz z) ∂muN N = if J = K then 1 else 0 := by
  rw [← orthonormal_iff_ite.1 (T.waveBasis N).orthonormal J K, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [T.waveBasis_ae J, T.waveBasis_ae K] with z h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

/-! ## 3. Products are in the core -/

theorem contDiffOn_waveF (J : Fin N → κ) : ContDiffOn ℝ 2 (T.waveF J) (upN N) := by
  refine contDiffOn_prod fun i _ => ?_
  exact (wave_c2 (T.wave (J i))).comp (contDiff_apply ℝ ℂ i).contDiffOn fun z hz => hz i

theorem memLp_update (J : Fin N → κ) (i : Fin N) {g : ℍ → ℂ} (hg : MemLp g 2 muT) :
    MemLp (fun z : Fin N → ℍ => T.rest J i (cz z) * g (z i)) 2 (muN N) := by
  have h := memLp_prod (f := Function.update (fun (k : Fin N) (w : ℍ) => T.ψ (J k) w) i g) fun k => by
    by_cases hk : k = i
    · subst hk; rw [Function.update_self]; exact hg
    · rw [Function.update_of_ne hk]; exact memLp_wave (T.wave (J k))
  refine (memLp_congr_ae (ae_of_all _ fun z => ?_)).1 h
  show ∏ k, Function.update (fun (k : Fin N) (w : ℍ) => T.ψ (J k) w) i g k (z k) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, mul_comm, rest]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]; rfl

/-- **The products of waves are in the core of the energy form.** -/
theorem isCore_waveF (J : Fin N → κ) : IsCore (T.waveF J) where
  smooth := T.contDiffOn_waveF J
  walls i z _ := T.waveF_wall J i (cz z)
  mem := memLp_prod fun i => memLp_wave (T.wave (J i))
  memx i := by
    have hw := T.wave (J i)
    have h := T.memLp_update J i (memLp_dwave hw (continuousOn_px (wave_c1 hw)) fun p => by
      unfold energy; nlinarith [sq_nonneg ‖py (T.ψ (J i)) p‖])
    refine (memLp_congr_ae (ae_of_all _ fun z => ?_)).1 h
    simp only [Dx, sl_waveF, px, deriv_const_mul_field]
    ring
  memy i := by
    have hw := T.wave (J i)
    have h := T.memLp_update J i (memLp_dwave hw (continuousOn_py (wave_c1 hw)) fun p => by
      unfold energy; nlinarith [sq_nonneg ‖px (T.ψ (J i)) p‖])
    refine (memLp_congr_ae (ae_of_all _ fun z => ?_)).1 h
    simp only [Dy, sl_waveF, py, deriv_const_mul_field]
    ring
  meml i := by
    have h : MemLp (fun z : Fin N → ℍ => T.waveF J (cz z)) 2 (muN N) := memLp_prod fun i => memLp_wave (T.wave (J i))
    refine (memLp_congr_ae (ae_of_all _ fun z => ?_)).1 (h.const_mul (RH.SelbergHalf.lap 2 (T.s (J i))))
    exact (T.lapAt_waveF J i z).symm

/-- The product as an element of the core. -/
def waveC (J : Fin N → κ) : Core N := ⟨T.waveF J, T.isCore_waveF J⟩

theorem cv_waveC (J : Fin N → κ) : cv none (T.waveC J) = T.waveBasis N J :=
  Lp.ext ((cv_ae none (T.waveC J)).trans (T.waveBasis_ae J).symm)

/-- The eigenvalue `¼ + (Im s_k)²` of the wave `k`. -/
def ev (k : κ) : ℝ := WeylLaw.ev (T.s k)

theorem ev_eq (k : κ) : RH.SelbergHalf.lap 2 (T.s k) = (T.ev k : ℂ) := WeylLaw.lap_eq_ev (T.wave k).half

theorem ev_pos (k : κ) : 0 < T.ev k := by unfold ev WeylLaw.ev; positivity

/-- The eigenvalue of the product: `∑_i (¼ + (Im s_{J i})²)`. -/
def evN (J : Fin N → κ) : ℝ := ∑ i, T.ev (J i)

theorem evN_eq (J : Fin N → κ) : ((T.evN J : ℝ) : ℂ) = ∑ i, T.s (J i) * (1 - T.s (J i)) := by
  rw [evN]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ev_eq, RH.SelbergHalf.lap]
  norm_num

theorem lv_waveC (J : Fin N → κ) (i : Fin N) : lv i (T.waveC J) = (T.ev (J i) : ℂ) • T.waveBasis N J := by
  refine Lp.ext ?_
  filter_upwards [lv_ae i (T.waveC J), T.waveBasis_ae J, Lp.coeFn_smul (T.ev (J i) : ℂ) (T.waveBasis N J)]
    with z h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul, ← ev_eq]
  exact T.lapAt_waveF J i z

theorem embN_waveC (J : Fin N → κ) : embN N (toQ (T.waveC J)) = T.waveBasis N J := T.cv_waveC J

/-- **The products are weak eigenvectors of the energy form**: `⟪u, Ψ_J⟫ + E(u, Ψ_J) = (1 + λ_J) ⟪u, Ψ_J⟫`. -/
theorem weak_eigen (J : Fin N → κ) (u : QN N) :
    ⟪u, toQ (T.waveC J)⟫_ℂ = (1 + (T.evN J : ℝ) : ℂ) * ⟪embN N u, T.waveBasis N J⟫_ℂ := by
  rw [inner_toQ, cv_waveC, inner_add_right, inner_sum]
  simp only [lv_waveC, inner_smul_right]
  rw [← Finset.sum_mul, evN]
  push_cast
  ring

/-! ## 4. Finitely many states below any energy -/

/-- **Finitely many waves of the basis have eigenvalue at most `R`.** -/
theorem finite_ev (R : ℝ) : {k | T.ev k ≤ R}.Finite := by
  set L : ℝ := max R 0 + 1 with hL
  obtain ⟨J, hJ⟩ := exists_nat_gt (max L 1)
  have hJ1 : 1 < (J : ℝ) := (le_max_right _ _).trans_lt hJ
  have hJL : L < (J : ℝ) := (le_max_left _ _).trans_lt hJ
  have hJ0 : 0 < J := by exact_mod_cast lt_trans one_pos hJ1
  have hMJ : ((1 : ℕ) : ℝ) ^ 2 * L ≤ π ^ 2 * (J : ℝ) ^ 2 := by
    have h1 : 1 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
    have h2 : (J : ℝ) ≤ (J : ℝ) ^ 2 := by nlinarith
    have h3 : (J : ℝ) ^ 2 ≤ π ^ 2 * (J : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) h1
    push_cast
    linarith
  by_contra hinf
  obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq (show {k | T.ev k ≤ R}.Infinite from hinf)
    (WeylLaw.upCount 1 J L + 1)
  have := WeylLaw.card_le_upper T.b T.wave T.rep one_pos hJ0 hMJ F fun i hi => by
    have h1 : T.ev i ≤ R := hF hi
    show T.ev i < L
    linarith [le_max_left R 0]
  omega

/-- **Finitely many products have total eigenvalue at most `R`.** -/
theorem finite_evN (R : ℝ) : {J : Fin N → κ | T.evN J ≤ R}.Finite := by
  refine (Set.Finite.pi (fun _ : Fin N => T.finite_ev R)).subset fun J hJ i _ => ?_
  have h1 : T.evN J ≤ R := hJ
  exact (Finset.single_le_sum (f := fun i => T.ev (J i)) (fun k _ => (T.ev_pos _).le) (Finset.mem_univ i)).trans h1

end WaveSystem

end RH.GravityLaw.ManyPoints
