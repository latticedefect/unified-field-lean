import Vendor.Whole.Dec30.EinsteinLimit.Dist
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Bumps

/-!
# Real coordinates of a configuration, and the derivatives of a Gaussian packet

`N` points of the plane have `2N` real coordinates, numbered by `Fin N × Bool`: `(i, true)` is `Re ξ_i`, `(i, false)` is `Im ξ_i`.

* `crd`, `bv`: the coordinates and the basis vectors. `sum_lapAt`: the sum of the hyperbolic Laplacians in these coordinates.
* `phs ħ S β p M ξ = (S + p·ξ + ½ ξ·Mξ)/ħ + β`: the phase of a packet; `mom p M j ξ = p_j + (Mξ)_j`: its momentum. `pk = χ e^{i phs}`: the packet with a cut-off `χ`.
* **`pk_second`**: the second derivative of the packet along a basis vector.
* **`pk_time`**: the derivative in the time along moving data.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter UpperHalfPlane RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.Root

open scoped Topology ContDiff

variable {N : ℕ}

/-! ## 1. Coordinates -/

/-- The real coordinates of a configuration, as a linear map. -/
def crdL (j : Fin N × Bool) : (Fin N → ℂ) →L[ℝ] ℝ := (if j.2 then Complex.reCLM else Complex.imCLM) ∘L ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) j.1

/-- The coordinate number `j`. -/
def crd (j : Fin N × Bool) (ξ : Fin N → ℂ) : ℝ := crdL j ξ

theorem crd_true (i : Fin N) (ξ : Fin N → ℂ) : crd (i, true) ξ = (ξ i).re := rfl

theorem crd_false (i : Fin N) (ξ : Fin N → ℂ) : crd (i, false) ξ = (ξ i).im := rfl

/-- The basis vectors. -/
def bv (j : Fin N × Bool) : Fin N → ℂ := Pi.single j.1 (if j.2 then 1 else Complex.I)

theorem bv_true (i : Fin N) : bv (i, true) = Pi.single i 1 := rfl

theorem bv_false (i : Fin N) : bv (i, false) = Pi.single i Complex.I := rfl

theorem crd_bv (j k : Fin N × Bool) : crd j (bv k) = if j = k then 1 else 0 := by
  obtain ⟨i, a⟩ := j
  obtain ⟨l, b⟩ := k
  by_cases h : i = l
  · subst h
    cases a <;> cases b <;> simp [crd, crdL, bv]
  · have h' : ¬ ((i, a) = (l, b)) := fun e => h (congrArg Prod.fst e)
    rw [if_neg h']
    cases a <;> simp [crd, crdL, bv, h]

theorem crd_add (j : Fin N × Bool) (ξ ζ : Fin N → ℂ) : crd j (ξ + ζ) = crd j ξ + crd j ζ := map_add _ _ _

theorem crd_sub (j : Fin N × Bool) (ξ ζ : Fin N → ℂ) : crd j (ξ - ζ) = crd j ξ - crd j ζ := map_sub _ _ _

theorem sum_bool {M : Type*} [AddCommMonoid M] (f : Fin N × Bool → M) : ∑ j, f j = ∑ i, (f (i, true) + f (i, false)) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Fintype.sum_bool _

theorem sum_crd_bv (ξ : Fin N → ℂ) : ∑ j, crd j ξ • bv j = ξ := by
  rw [sum_bool]
  funext k
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · simp only [Pi.add_apply, Pi.smul_apply, bv_true, bv_false, crd_true, crd_false, Pi.single_eq_same, Complex.real_smul, mul_one]
    exact Complex.re_add_im _
  · intro b _ hb
    simp [bv_true, bv_false, hb.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem abs_crd_le (j : Fin N × Bool) (ξ : Fin N → ℂ) : |crd j ξ| ≤ ‖ξ‖ := by
  obtain ⟨i, a⟩ := j
  cases a
  · exact (Complex.abs_im_le_norm _).trans (norm_le_pi_norm ξ i)
  · exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm ξ i)

/-- The maximum norm is at most the Euclidean one. -/
theorem norm_sq_le_sum (ξ : Fin N → ℂ) : ‖ξ‖ ^ 2 ≤ ∑ j, crd j ξ ^ 2 := by
  have h0 : 0 ≤ ∑ j, crd j ξ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ‖ξ‖ ≤ √(∑ j, crd j ξ ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sum_bool, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have := Finset.single_le_sum (f := fun i => crd (i, true) ξ ^ 2 + crd (i, false) ξ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
    refine le_trans (le_of_eq ?_) this
    simp only [crd_true, crd_false]; ring
  calc _ ≤ √(∑ j, crd j ξ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = _ := Real.sq_sqrt h0

/-- **The hyperbolic Laplacians in the coordinates.** -/
theorem sum_lapAt {F : (Fin N → ℂ) → ℂ} (h : ContDiff ℝ 2 F) (z : Fin N → ℍ) :
    ∑ i, lapAt i F z = -∑ j : Fin N × Bool, ((cz z j.1).im : ℂ) ^ 2 * fderiv ℝ (fun ζ => fderiv ℝ F ζ (bv j)) (cz z) (bv j) := by
  rw [sum_bool, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lapAt_eq h.contDiffOn]
  show _ = -(((z i).im : ℂ) ^ 2 * _ + ((z i).im : ℂ) ^ 2 * _)
  rw [bv_true, bv_false]
  ring

/-! ## 2. The phase -/

variable (ħ : ℝ) (S β : ℂ) (p : Fin N × Bool → ℝ) (M : Fin N × Bool → Fin N × Bool → ℂ)

/-- The phase of a packet. -/
def phs (ξ : Fin N → ℂ) : ℂ := (S + ∑ j, (p j : ℂ) * (crd j ξ : ℂ) + 1 / 2 * ∑ j, ∑ k, (crd j ξ : ℂ) * M j k * (crd k ξ : ℂ)) / (ħ : ℂ) + β

/-- The momentum of a packet at `ξ`. -/
def mom (j : Fin N × Bool) (ξ : Fin N → ℂ) : ℂ := (p j : ℂ) + ∑ k, M j k * (crd k ξ : ℂ)

theorem hasDerivAt_crd_line (k : Fin N × Bool) (ξ v : Fin N → ℂ) (s : ℝ) : HasDerivAt (fun s : ℝ => ((crd k (ξ + s • v) : ℝ) : ℂ)) (crd k v : ℂ) s := by
  have h : ∀ s : ℝ, crd k (ξ + s • v) = crd k ξ + s * crd k v := fun s => by
    rw [crd_add]; congr 1; exact (crdL k).map_smul s v
  simp only [h]
  exact ((((hasDerivAt_id s).mul_const _).const_add _).congr_deriv (one_mul _)).ofReal_comp

theorem contDiff_crd {n : WithTop ℕ∞} (j : Fin N × Bool) : ContDiff ℝ n fun ξ : Fin N → ℂ => ((crd j ξ : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (crdL j).contDiff

theorem contDiff_phs {n : WithTop ℕ∞} : ContDiff ℝ n (phs ħ S β p M) := by
  unfold phs
  refine ContDiff.add (ContDiff.div_const (ContDiff.add (contDiff_const.add ?_) (contDiff_const.mul ?_)) _) contDiff_const
  · exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_crd j)
  · exact ContDiff.sum fun j _ => ContDiff.sum fun k _ => ((contDiff_crd j).mul contDiff_const).mul (contDiff_crd k)

theorem contDiff_mom {n : WithTop ℕ∞} (j : Fin N × Bool) : ContDiff ℝ n (mom p M j) := by
  unfold mom
  exact contDiff_const.add (ContDiff.sum fun k _ => contDiff_const.mul (contDiff_crd k))

theorem fderiv_line {F : (Fin N → ℂ) → ℂ} {ξ v : Fin N → ℂ} (hF : DifferentiableAt ℝ F ξ) {d : ℂ} (h : HasDerivAt (fun s : ℝ => F (ξ + s • v)) d 0) :
    fderiv ℝ F ξ v = d := by
  have a : HasDerivAt (fun s : ℝ => ξ + s • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
  have b : HasFDerivAt F (fderiv ℝ F ξ) (ξ + (0 : ℝ) • v) := by simpa using hF.hasFDerivAt
  exact (b.comp_hasDerivAt (0 : ℝ) a).unique h

theorem line_zero (ξ v : Fin N → ℂ) : ξ + (0 : ℝ) • v = ξ := by simp

theorem hasDerivAt_crd_bv (k j : Fin N × Bool) (ξ : Fin N → ℂ) : HasDerivAt (fun s : ℝ => ((crd k (ξ + s • bv j) : ℝ) : ℂ)) (if k = j then 1 else 0) 0 :=
  (hasDerivAt_crd_line k ξ (bv j) 0).congr_deriv (by rw [crd_bv]; split_ifs <;> simp)

theorem hasDerivAt_mom (i j : Fin N × Bool) (ξ : Fin N → ℂ) : HasDerivAt (fun s : ℝ => mom p M i (ξ + s • bv j)) (M i j) 0 := by
  have h := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hasDerivAt_crd_bv k j ξ).const_mul (M i k)).const_add (p i : ℂ)
  refine h.congr_deriv ?_
  simp [Finset.sum_ite_eq']

variable {M}

theorem hasDerivAt_phs (hM : ∀ j k, M j k = M k j) (j : Fin N × Bool) (ξ : Fin N → ℂ) :
    HasDerivAt (fun s : ℝ => phs ħ S β p M (ξ + s • bv j)) (mom p M j ξ / (ħ : ℂ)) 0 := by
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hasDerivAt_crd_bv k j ξ).const_mul (p k : ℂ)
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    ((hasDerivAt_crd_bv i j ξ).mul_const (M i k)).mul (hasDerivAt_crd_bv k j ξ)
  have h := (((h1.const_add S).add (h2.const_mul (1 / 2 : ℂ))).div_const (ħ : ℂ)).add_const β
  refine h.congr_deriv ?_
  congr 1
  simp only [line_zero, mom]
  have e1 : ∑ i, ((if i = j then (1 : ℂ) else 0) * ∑ k, M i k * (crd k ξ : ℂ)) = ∑ k, M j k * (crd k ξ : ℂ) := by simp
  have e2 : ∑ i, ∑ k, (((if i = j then (1 : ℂ) else 0) * M i k) * (crd k ξ : ℂ) + (crd i ξ : ℂ) * M i k * (if k = j then 1 else 0)) =
      2 * ∑ k, M j k * (crd k ξ : ℂ) := by
    simp only [Finset.sum_add_distrib]
    rw [two_mul]
    congr 1
    · rw [← e1]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, hM i j]; ring
  rw [e2]
  simp

/-! ## 3. The packet -/

variable (M) (χ : (Fin N → ℂ) → ℝ)

/-- **A packet**: a cut-off times `e^{i phs}`. -/
def pk (ξ : Fin N → ℂ) : ℂ := (χ ξ : ℂ) * Complex.exp (Complex.I * phs ħ S β p M ξ)

variable {χ}

theorem contDiff_pk {n : WithTop ℕ∞} (hχ : ContDiff ℝ n χ) : ContDiff ℝ n (pk ħ S β p M χ) :=
  (Complex.ofRealCLM.contDiff.comp hχ).mul (Complex.contDiff_exp.comp (contDiff_const.mul (contDiff_phs ħ S β p M)))

variable {M}

theorem hasDerivAt_cut {f : (Fin N → ℂ) → ℝ} (hf : Differentiable ℝ f) (ξ v : Fin N → ℂ) : HasDerivAt (fun s : ℝ => ((f (ξ + s • v) : ℝ) : ℂ)) ((fderiv ℝ f ξ v : ℝ) : ℂ) 0 := by
  have a : HasDerivAt (fun s : ℝ => ξ + s • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
  have b : HasFDerivAt f (fderiv ℝ f ξ) (ξ + (0 : ℝ) • v) := by simpa using (hf ξ).hasFDerivAt
  exact (b.comp_hasDerivAt (0 : ℝ) a).ofReal_comp

theorem hasDerivAt_expPhs (hM : ∀ j k, M j k = M k j) (j : Fin N × Bool) (ξ : Fin N → ℂ) :
    HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * phs ħ S β p M (ξ + s • bv j)))
      (Complex.exp (Complex.I * phs ħ S β p M ξ) * (Complex.I * (mom p M j ξ / (ħ : ℂ)))) 0 := by
  have := ((hasDerivAt_phs ħ S β p hM j ξ).const_mul Complex.I).cexp
  simpa only [line_zero] using this

theorem pk_first (hM : ∀ j k, M j k = M k j) (hχ : ContDiff ℝ 2 χ) (j : Fin N × Bool) (ξ : Fin N → ℂ) :
    fderiv ℝ (pk ħ S β p M χ) ξ (bv j) = ((fderiv ℝ χ ξ (bv j) : ℝ) + (χ ξ : ℂ) * (Complex.I * (mom p M j ξ / (ħ : ℂ)))) * Complex.exp (Complex.I * phs ħ S β p M ξ) := by
  refine fderiv_line ((contDiff_pk ħ S β p M hχ).differentiable two_ne_zero ξ) ?_
  have h := (hasDerivAt_cut (hχ.differentiable two_ne_zero) ξ (bv j)).mul (hasDerivAt_expPhs ħ S β p hM j ξ)
  refine h.congr_deriv ?_
  rw [line_zero]
  ring

/-- **The second derivative of a packet along a basis vector.** -/
theorem pk_second (hM : ∀ j k, M j k = M k j) (hχ : ContDiff ℝ 2 χ) (j : Fin N × Bool) (ξ : Fin N → ℂ) :
    fderiv ℝ (fun ζ => fderiv ℝ (pk ħ S β p M χ) ζ (bv j)) ξ (bv j) =
      ((fderiv ℝ (fun ζ => fderiv ℝ χ ζ (bv j)) ξ (bv j) : ℝ) + 2 * (fderiv ℝ χ ξ (bv j) : ℝ) * (Complex.I * (mom p M j ξ / (ħ : ℂ))) +
        (χ ξ : ℂ) * (Complex.I * (M j j / (ħ : ℂ)) - (mom p M j ξ / (ħ : ℂ)) ^ 2)) * Complex.exp (Complex.I * phs ħ S β p M ξ) := by
  have h1 : ContDiff ℝ 1 fun ζ => fderiv ℝ χ ζ (bv j) := (hχ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have h2 : ContDiff ℝ 1 fun ζ => fderiv ℝ (pk ħ S β p M χ) ζ (bv j) := ((contDiff_pk ħ S β p M hχ).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  refine fderiv_line (h2.differentiable one_ne_zero ξ) ?_
  simp only [pk_first ħ S β p hM hχ]
  have h := ((hasDerivAt_cut (h1.differentiable one_ne_zero) ξ (bv j)).add ((hasDerivAt_cut (hχ.differentiable two_ne_zero) ξ (bv j)).mul
    (((hasDerivAt_mom p M j j ξ).div_const (ħ : ℂ)).const_mul Complex.I))).mul (hasDerivAt_expPhs ħ S β p hM j ξ)
  refine h.congr_deriv ?_
  simp only [line_zero, Pi.add_apply, Pi.mul_apply]
  linear_combination ((χ ξ : ℂ) * (mom p M j ξ / (ħ : ℂ)) ^ 2 * Complex.exp (Complex.I * phs ħ S β p M ξ)) * Complex.I_sq

/-- **The derivative of a packet in the time**, along moving data. -/
theorem pk_time {S β : ℝ → ℂ} {p : ℝ → Fin N × Bool → ℝ} {M : ℝ → Fin N × Bool → Fin N × Bool → ℂ} {q : ℝ → Fin N → ℂ} {t : ℝ} {S' β' : ℂ} {p' : Fin N × Bool → ℝ}
    {M' : Fin N × Bool → Fin N × Bool → ℂ} {q' : Fin N → ℂ} (hS : HasDerivAt S S' t) (hβ : HasDerivAt β β' t) (hp : ∀ j, HasDerivAt (fun t => p t j) (p' j) t)
    (hM : ∀ j k, HasDerivAt (fun t => M t j k) (M' j k) t) (hq : HasDerivAt q q' t) (hs : ∀ j k, M t j k = M t k j) (hχ : ContDiff ℝ 2 χ) (ζ : Fin N → ℂ) :
    HasDerivAt (fun t => pk ħ (S t) (β t) (p t) (M t) χ (ζ - q t))
      ((-(fderiv ℝ χ (ζ - q t) q' : ℝ) + (χ (ζ - q t) : ℂ) * (Complex.I * ((S' + ∑ j, (p' j : ℂ) * (crd j (ζ - q t) : ℂ) - ∑ j, (crd j q' : ℂ) * mom (p t) (M t) j (ζ - q t) +
        1 / 2 * ∑ j, ∑ k, (crd j (ζ - q t) : ℂ) * M' j k * (crd k (ζ - q t) : ℂ)) / (ħ : ℂ) + β'))) * Complex.exp (Complex.I * phs ħ (S t) (β t) (p t) (M t) (ζ - q t))) t := by
  have hξ : HasDerivAt (fun t => ζ - q t) (-q') t := hq.const_sub ζ
  have hX : ∀ j, HasDerivAt (fun t => ((crd j (ζ - q t) : ℝ) : ℂ)) (-(crd j q' : ℂ)) t := fun j => by
    have := ((crdL j).hasFDerivAt.comp_hasDerivAt t hξ).ofReal_comp
    refine this.congr_deriv ?_
    rw [map_neg]; push_cast; rfl
  have h4 : HasDerivAt (fun t => ((χ (ζ - q t) : ℝ) : ℂ)) (-(fderiv ℝ χ (ζ - q t) q' : ℝ)) t := by
    have := (((hχ.differentiable two_ne_zero) (ζ - q t)).hasFDerivAt.comp_hasDerivAt t hξ).ofReal_comp
    refine this.congr_deriv ?_
    rw [map_neg]; push_cast; rfl
  have e1 : ∑ j, ((p' j : ℂ) * (crd j (ζ - q t) : ℂ) + (p t j : ℂ) * -(crd j q' : ℂ)) = ∑ j, (p' j : ℂ) * (crd j (ζ - q t) : ℂ) - ∑ j, (crd j q' : ℂ) * (p t j : ℂ) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, ∑ k, ((-(crd j q' : ℂ) * M t j k + (crd j (ζ - q t) : ℂ) * M' j k) * (crd k (ζ - q t) : ℂ) + (crd j (ζ - q t) : ℂ) * M t j k * -(crd k q' : ℂ)) =
      ∑ j, ∑ k, (crd j (ζ - q t) : ℂ) * M' j k * (crd k (ζ - q t) : ℂ) - 2 * ∑ j, (crd j q' : ℂ) * ∑ k, M t j k * (crd k (ζ - q t) : ℂ) := by
    have e3 : ∑ j, ∑ k, (crd j (ζ - q t) : ℂ) * M t j k * (crd k q' : ℂ) = ∑ j, (crd j q' : ℂ) * ∑ k, M t j k * (crd k (ζ - q t) : ℂ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hs k j]; ring
    have e4 : ∑ j, ∑ k, (crd j q' : ℂ) * M t j k * (crd k (ζ - q t) : ℂ) = ∑ j, (crd j q' : ℂ) * ∑ k, M t j k * (crd k (ζ - q t) : ℂ) :=
      Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [two_mul]
    nth_rw 1 [← e4]
    rw [← e3, ← sub_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e5 : ∑ j, (crd j q' : ℂ) * mom (p t) (M t) j (ζ - q t) = ∑ j, (crd j q' : ℂ) * (p t j : ℂ) + ∑ j, (crd j q' : ℂ) * ∑ k, M t j k * (crd k (ζ - q t) : ℂ) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by rw [mom]; ring
  have h1 : HasDerivAt (fun t => ∑ j, (p t j : ℂ) * ((crd j (ζ - q t) : ℝ) : ℂ)) (∑ j, (p' j : ℂ) * (crd j (ζ - q t) : ℂ) - ∑ j, (crd j q' : ℂ) * (p t j : ℂ)) t :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => ((hp j).ofReal_comp).mul (hX j)).congr_deriv e1
  have h2 : HasDerivAt (fun t => ∑ j, ∑ k, ((crd j (ζ - q t) : ℝ) : ℂ) * M t j k * ((crd k (ζ - q t) : ℝ) : ℂ))
      (∑ j, ∑ k, (crd j (ζ - q t) : ℂ) * M' j k * (crd k (ζ - q t) : ℂ) - 2 * ∑ j, (crd j q' : ℂ) * ∑ k, M t j k * (crd k (ζ - q t) : ℂ)) t :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => HasDerivAt.fun_sum (u := Finset.univ) fun k _ => ((hX j).mul (hM j k)).mul (hX k)).congr_deriv e2
  have h3 := (((hS.add h1).add (h2.const_mul (1 / 2 : ℂ))).div_const (ħ : ℂ)).add hβ
  refine (h4.mul (h3.const_mul Complex.I).cexp).congr_deriv ?_
  rw [e5]
  simp only [phs, Pi.add_apply]
  ring

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.pk_second
#print axioms RH.GravityLaw.EinsteinLimit.pk_time
