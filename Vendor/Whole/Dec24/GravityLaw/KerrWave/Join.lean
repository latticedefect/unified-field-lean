import Vendor.Whole.Dec24.GravityLaw.KerrWave.Hidden
import Vendor.Whole.Dec18.TurokCmHartnollMp.SelbergHalf

/-!
# `s(1 − s)` from the Kerr metric

* `sig_mul_waveOpC_eq_casimir`: on every function that is `C²` at a point outside the outer horizon,
  `Σ □Φ = C Φ + Δ_{S²} Φ − (Σ + 2M(r + 2M)) ∂_t²Φ`, with `C` the Casimir of the hidden symmetry acting at fixed `θ` and `Δ_{S²}` the
  Laplacian of the round sphere. On functions that do not depend on `t` there is no third term.
* `cas_of_lowest`: a function killed by `V₁` with `V₀Φ = sΦ` has Casimir eigenvalue `s(s − 1) = −lap 2 s`, by the brackets alone.
* `cas_weight`: for every complex `s` the function `weight M a s = (((r₊ − r₋)/(r − r₋)) e^{2π(T_L + T_R)φ − t/2M})^s` is one, for both
  triples; it is a mode whose radial factor solves the near-region radial equation (`nearRadialOp_weight`).
* `casimir_eq_neg_lap_iff`: `l(l + 1) = −lap 2 s` iff `s = l + 1` or `s = −l`.
* `static_separation`: for modes with `w = 0` the Kerr wave equation is the eigenvalue equation of the Casimir with eigenvalue
  `−lap 2 s`, for some complex `s`, and the angular equation with eigenvalue `lap 2 s`; no term is dropped.

On the proof path: `RH.SelbergHalf.lap 2 s = s(1 − s)` is the eigenvalue of the record's waves on the modular table; here it is minus
the eigenvalue of an operator computed from the Kerr metric.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrWave

open Matrix RH.GravityLaw.Calculus RH.GravityLaw.Horizon Filter RH.KerrComplexTime RH.KerrCFT
open scoped Topology
open RH.SelbergHalf (lap)

variable {M a : ℝ}

/-! ## The four-dimensional operator at fixed `θ` -/

/-- The slice of fixed `θ`: `(t, r, φ) ↦ (t, r, θ, φ)`. -/
def slice (θ : ℝ) (u : Coord 3) : Coord 4 := ![u 0, u 1, θ, u 2]

/-- The place of the coordinates `(t, r, φ)` among `(t, r, θ, φ)`. -/
def place : Fin 3 → Fin 4 := ![0, 1, 3]

theorem slice_update (θ : ℝ) (u : Coord 3) (i : Fin 3) (x : ℝ) :
    slice θ (Function.update u i x) = Function.update (slice θ u) (place i) x := by
  funext k
  fin_cases i <;> fin_cases k <;> simp [slice, place, Function.update]

theorem slice_place (θ : ℝ) (u : Coord 3) (i : Fin 3) : slice θ u (place i) = u i := by
  fin_cases i <;> simp [slice, place]

theorem contDiff_slice (θ : ℝ) : ContDiff ℝ 2 (slice θ) := by
  refine contDiff_pi.2 fun k => ?_
  fin_cases k <;> simp [slice] <;> fun_prop

theorem coordPartial_slice {Φ : Coord 4 → ℂ} {θ : ℝ} {u : Coord 3} (hΦ : DifferentiableAt ℝ Φ (slice θ u)) (i : Fin 3) :
    coordPartial i (fun v => Φ (slice θ v)) u = coordPartial (place i) Φ (slice θ u) := by
  have h1 : DifferentiableAt ℝ (fun v => Φ (slice θ v)) u :=
    DifferentiableAt.comp (g := Φ) u hΦ ((contDiff_slice θ).differentiable (by norm_num) u)
  rw [coordPartial_eq_deriv_update h1, coordPartial_eq_deriv_update hΦ]
  simp only [slice_update, slice_place]

theorem coordPartial_slice_two {Φ : Coord 4 → ℂ} {θ : ℝ} {u : Coord 3} (hΦ : ContDiffAt ℝ 2 Φ (slice θ u)) (i j : Fin 3) :
    coordPartial i (coordPartial j fun v => Φ (slice θ v)) u =
      coordPartial (place i) (coordPartial (place j) Φ) (slice θ u) := by
  have e : coordPartial j (fun v => Φ (slice θ v)) =ᶠ[𝓝 u] fun v => coordPartial (place j) Φ (slice θ v) :=
    ((contDiff_slice θ).continuous.continuousAt.eventually (eventually_differentiableAt hΦ)).mono fun v hv =>
      coordPartial_slice hv j
  rw [coordPartial_congr e, coordPartial_slice (differentiableAt_coordPartial hΦ _)]

/-- The Laplacian of the round sphere in `(θ, φ)`. -/
def sphereOp (Φ : Coord 4 → ℂ) (p : Coord 4) : ℂ :=
  coordPartial 2 (coordPartial 2 Φ) p + ((Real.cos (p 2) / Real.sin (p 2) : ℝ) : ℂ) * coordPartial 2 Φ p +
    ((1 / Real.sin (p 2) ^ 2 : ℝ) : ℂ) * coordPartial 3 (coordPartial 3 Φ) p

/-- **The wave operator of the Kerr metric is the Casimir of the hidden conformal symmetry, the Laplacian of the sphere, and one
term in `∂_t²`**: `Σ □Φ = C Φ + Δ_{S²} Φ − (Σ + 2M(r + 2M)) ∂_t²Φ` outside the outer horizon. -/
theorem sig_mul_waveOpC_eq_casimir (h : SubExtremal M a) {p : Coord 4} (hr : rp M a < p 1) (hs : Real.sin (p 2) ≠ 0)
    {Φ : Coord 4 → ℂ} (hΦ : ContDiffAt ℝ 2 Φ p) :
    (Sig a (p 1) (p 2) : ℂ) * waveOpC (kerrBL M a) Φ p =
      cas (cms1 M a) (cms0 M a) (cmsm M a) (fun u => Φ (slice (p 2) u)) ![p 0, p 1, p 3] + sphereOp Φ p -
        ((Sig a (p 1) (p 2) + 2 * M * (p 1 + 2 * M) : ℝ) : ℂ) * coordPartial 0 (coordPartial 0 Φ) p := by
  have hD := h.Del_pos hr
  have hr0 : 0 < p 1 := by
    have h1 := h.D_pos; have h2 := h.mass
    unfold rp at hr; linarith
  have hdom : p ∈ kerrDomain M a := ⟨(Sig_pos hr0 _ _).ne', hD.ne', hs⟩
  have hu : (![p 0, p 1, p 3] : Coord 3) ∈ outside M a := hr
  have eu : slice (p 2) ![p 0, p 1, p 3] = p := by funext k; fin_cases k <;> simp [slice]
  have hΦ' : ContDiffAt ℝ 2 Φ (slice (p 2) ![p 0, p 1, p 3]) := by rwa [eu]
  have hc : ContDiffAt ℝ 2 (fun u => Φ (slice (p 2) u)) ![p 0, p 1, p 3] :=
    ContDiffAt.comp (g := Φ) _ hΦ' (contDiff_slice _).contDiffAt
  obtain ⟨ha2, n1, n2, n3⟩ := h.near_vars hu
  have k0 : (![p 0, p 1, p 3] : Coord 3) 1 = p 1 := rfl
  have q1 := coordPartial_slice (hΦ'.differentiableAt (by norm_num)) 1
  have q11 := coordPartial_slice_two hΦ' 1 1
  have q00 := coordPartial_slice_two hΦ' 0 0
  have q02 := coordPartial_slice_two hΦ' 0 2
  have q22 := coordPartial_slice_two hΦ' 2 2
  rw [eu] at q1 q11 q00 q02 q22
  simp only [place, cons_val_zero, cons_val_one, cons_val] at q1 q11 q00 q02 q22
  rw [sig_mul_waveOpC hdom hΦ, cas_cms_eq_nearOp h hu hc, nearOp, partial_Del_mul hc, act_horizonV _ hc, act_horizonV _ hc,
    q1, q11, q00, q02, q22, sphereOp, k0]
  rw [k0] at n1 n2
  have hsc : a ^ 2 * Real.sin (p 2) ^ 2 = p 1 ^ 2 + a ^ 2 - Sig a (p 1) (p 2) := by
    unfold Sig; linear_combination a ^ 2 * Real.sin_sq_add_cos_sq (p 2)
  have c00 : (p 1 ^ 2 + a ^ 2) ^ 2 / Del M a (p 1) - a ^ 2 * Real.sin (p 2) ^ 2 =
      (2 * M * rp M a) ^ 2 / ((p 1 - rp M a) * (rp M a - rm M a)) - (2 * M * rm M a) ^ 2 / ((p 1 - rm M a) * (rp M a - rm M a)) +
        (Sig a (p 1) (p 2) + 2 * M * (p 1 + 2 * M)) := by
    rw [hsc, h.Del_factor]
    unfold rp rm at *
    generalize D M a = d at *
    generalize Sig a (p 1) (p 2) = S at *
    generalize p 1 = r at *
    field_simp
    rw [ha2]; ring
  have c03 : 4 * M * a * p 1 / Del M a (p 1) =
      2 * (2 * M * rp M a * a) / ((p 1 - rp M a) * (rp M a - rm M a)) -
        2 * (2 * M * rm M a * a) / ((p 1 - rm M a) * (rp M a - rm M a)) := by
    rw [h.Del_factor]
    unfold rp rm at *
    generalize D M a = d at *
    generalize p 1 = r at *
    field_simp
    ring
  have c33 : a ^ 2 / Del M a (p 1) =
      a ^ 2 / ((p 1 - rp M a) * (rp M a - rm M a)) - a ^ 2 / ((p 1 - rm M a) * (rp M a - rm M a)) := by
    rw [h.Del_factor]
    unfold rp rm at *
    generalize D M a = d at *
    generalize p 1 = r at *
    field_simp
    ring
  rw [c00, c03, c33]
  push_cast
  ring

/-- **The two first-order operators of the near region are the generators of the two horizons**: `2Mr_± ∂_t + a ∂_φ` is
`(r_±² + a²)(∂_t + Ω_± ∂_φ)` with the tree's angular velocities `Ω₊ = omp`, `Ω₋ = omm`. -/
theorem horizonV_eq (h : SubExtremal M a) (u : Coord 3) :
    horizonV M a (rp M a) u = (rp M a ^ 2 + a ^ 2) • ![1, 0, omp M a] ∧
      horizonV M a (rm M a) u = (rm M a ^ 2 + a ^ 2) • ![1, 0, omm M a] := by
  have h1 := h.D_sq
  have ha : 0 < a ^ 2 := by have := h.spin; positivity
  have n1 : rp M a ^ 2 + a ^ 2 ≠ 0 := by positivity
  have n2 : rm M a ^ 2 + a ^ 2 ≠ 0 := by positivity
  have e1 : 2 * M * rp M a = rp M a ^ 2 + a ^ 2 := by unfold rp; linear_combination -h1
  have e2 : 2 * M * rm M a = rm M a ^ 2 + a ^ 2 := by unfold rm; linear_combination -h1
  constructor <;> funext k <;> fin_cases k <;> simp [horizonV, e1, e2, omp, omm, mul_div_cancel₀, n1, n2]

/-! ## Lowest-weight functions -/

/-- **`s(s − 1)` from the brackets**: if `V₁, V₀, V₋₁` satisfy `[V₋₁, V₁] = −2V₀` at `p`, and near `p` the function `Φ` is killed by `V₁`
and `V₀Φ = sΦ`, then the Casimir of `Φ` is `−lap 2 s = −s(1 − s)` times `Φ`. -/
theorem cas_of_lowest {V1 V0 Vm : Coord 3 → Coord 3} {Φ : Coord 3 → ℂ} {p : Coord 3} {s : ℂ} (h1 : DiffAt V1 p) (h0 : DiffAt V0 p)
    (hm : DiffAt Vm p) (hb : lieBr Vm V1 p = (-2 : ℝ) • V0 p) (hΦ : ContDiffAt ℝ 2 Φ p) (k1 : act V1 Φ =ᶠ[𝓝 p] fun _ => 0)
    (k0 : act V0 Φ =ᶠ[𝓝 p] fun q => s * Φ q) : cas V1 V0 Vm Φ p = -lap 2 s * Φ p := by
  have c1 := act_comm hm h1 hΦ
  have c2 : act (lieBr Vm V1) Φ p = -2 * act V0 Φ p := by
    simp only [act, hb, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    push_cast; ring
  have c3 : act Vm (act V1 Φ) p = 0 := by
    simp only [act] at k1 ⊢
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coordPartial_congr k1, coordPartial_const, mul_zero]
  have c4 : act V0 (act V0 Φ) p = s * act V0 Φ p := by
    show ∑ i, (V0 p i : ℂ) * coordPartial i (act V0 Φ) p = s * ∑ i, (V0 p i : ℂ) * coordPartial i Φ p
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coordPartial_congr k0, coordPartial_const_mulC s (hΦ.differentiableAt (by norm_num))]
    ring
  rw [c2, c3, k0.eq_of_nhds] at c1
  rw [k0.eq_of_nhds] at c4
  rw [cas, opH_opH h0 hΦ, opH_opH hm hΦ, opH_opH h1 hΦ, c3, c4, lap]
  push_cast
  linear_combination (1 / 2 : ℂ) * c1

/-- The exponent `log((r₊ − r₋)/(r − r₋)) + 2π(T_L + T_R)φ − t/2M`. -/
def weightLog (M a : ℝ) (p : Coord 3) : ℝ :=
  Real.log ((rp M a - rm M a) / (p 1 - rm M a)) + 2 * Real.pi * (tL M a + tR M a) * p 2 - p 0 / (2 * M)

/-- `(((r₊ − r₋)/(r − r₋)) e^{2π(T_L + T_R)φ − t/2M})^s`. -/
def weight (M a : ℝ) (s : ℂ) (p : Coord 3) : ℂ := Complex.exp (s * weightLog M a p)

theorem weight_ne_zero (M a : ℝ) (s : ℂ) (p : Coord 3) : weight M a s p ≠ 0 := Complex.exp_ne_zero _

variable {p : Coord 3}

theorem SubExtremal.sub_rm_pos (h : SubExtremal M a) (hp : p ∈ outside M a) : 0 < rp M a - rm M a ∧ 0 < p 1 - rm M a := by
  have hD := h.D_pos
  have hp' : rp M a < p 1 := hp
  have h1 : rp M a - rm M a = 2 * D M a := by unfold rp rm; ring
  constructor <;> linarith

theorem contDiffAt_weightLog (h : SubExtremal M a) (hp : p ∈ outside M a) : ContDiffAt ℝ 2 (weightLog M a) p := by
  obtain ⟨h1, h2⟩ := h.sub_rm_pos hp
  have e : ContDiffAt ℝ 2 (fun q : Coord 3 => (rp M a - rm M a) / (q 1 - rm M a)) p :=
    contDiffAt_const.div (by fun_prop) h2.ne'
  exact ((e.log (div_pos h1 h2).ne').add (by fun_prop)).sub (by fun_prop)

theorem contDiffAt_weight (h : SubExtremal M a) (hp : p ∈ outside M a) (s : ℂ) : ContDiffAt ℝ 2 (weight M a s) p :=
  (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p (contDiffAt_weightLog h hp))).cexp

theorem partial_weightLog (h : SubExtremal M a) (hp : p ∈ outside M a) :
    coordPartial 0 (weightLog M a) p = -(1 / (2 * M)) ∧ coordPartial 1 (weightLog M a) p = -(1 / (p 1 - rm M a)) ∧
      coordPartial 2 (weightLog M a) p = 2 * Real.pi * (tL M a + tR M a) := by
  obtain ⟨h1, h2⟩ := h.sub_rm_pos hp
  have hl : HasDerivAt (fun x : ℝ => Real.log ((rp M a - rm M a) / (x - rm M a))) (-(1 / (p 1 - rm M a))) (p 1) := by
    have h3 : HasDerivAt (fun x : ℝ => x - rm M a) 1 (p 1) := (hasDerivAt_id (p 1)).sub_const _
    refine (((hasDerivAt_const (p 1) (rp M a - rm M a)).div h3 h2.ne').log (div_pos h1 h2).ne').congr_deriv ?_
    have := h1.ne'; have := h2.ne'
    simp only [Pi.div_apply]
    field_simp
    ring
  have d1 : DifferentiableAt ℝ (fun q : Coord 3 => Real.log ((rp M a - rm M a) / (q 1 - rm M a))) p :=
    DifferentiableAt.comp (f := fun q : Coord 3 => q 1) (g := fun x : ℝ => Real.log ((rp M a - rm M a) / (x - rm M a))) p
      hl.differentiableAt (by fun_prop)
  have key : ∀ i, coordPartial i (weightLog M a) p = (if i = 1 then -(1 / (p 1 - rm M a)) else 0) +
      2 * Real.pi * (tL M a + tR M a) * (if i = 2 then 1 else 0) - (if i = 0 then 1 else 0) / (2 * M) := by
    intro i
    unfold weightLog
    rw [coordPartial_sub (d1.fun_add (by fun_prop)) (by fun_prop), coordPartial_add d1 (by fun_prop), coordPartial_const_mul,
      coordPartial_div_const, coordPartial_coord, coordPartial_coord,
      coordPartial_coord_fun (fun x : ℝ => Real.log ((rp M a - rm M a) / (x - rm M a))) i 1 p, hl.deriv]
  refine ⟨?_, ?_, ?_⟩ <;> rw [key] <;> simp

theorem partial_weight (h : SubExtremal M a) (hp : p ∈ outside M a) (s : ℂ) (i : Fin 3) :
    coordPartial i (weight M a s) p = ((coordPartial i (weightLog M a) p : ℝ) : ℂ) * (s * weight M a s p) := by
  have := coordPartial_comp (φ := fun x : ℝ => Complex.exp (s * x)) (f := weightLog M a) (p := p)
    (hasDerivAt_cexp_mul _ _).differentiableAt ((contDiffAt_weightLog h hp).differentiableAt (by norm_num)) i
  rw [(hasDerivAt_cexp_mul _ _).deriv, Complex.real_smul] at this
  exact this

/-- A vector field on `weight` multiplies it by `s` times its value on the exponent. -/
theorem act_weight (h : SubExtremal M a) (hp : p ∈ outside M a) (s : ℂ) (V : Coord 3 → Coord 3) :
    act V (weight M a s) p = ((V p 0 * -(1 / (2 * M)) + V p 1 * -(1 / (p 1 - rm M a)) +
      V p 2 * (2 * Real.pi * (tL M a + tR M a)) : ℝ) : ℂ) * (s * weight M a s p) := by
  obtain ⟨e0, e1, e2⟩ := partial_weightLog h hp
  simp only [act, partial_weight h hp, Fin.sum_univ_three, e0, e1, e2]
  push_cast
  ring

theorem act_cms_weight (h : SubExtremal M a) (hp : p ∈ outside M a) (s : ℂ) :
    act (cms1 M a) (weight M a s) p = 0 ∧ act (cms0 M a) (weight M a s) p = s * weight M a s p ∧
      act (cmsBar1 M a) (weight M a s) p = 0 ∧ act (cmsBar0 M) (weight M a s) p = s * weight M a s p := by
  have hD := h.D_pos.ne'
  have hM := h.mass.ne'
  have ha := h.spin
  obtain ⟨-, hrm⟩ := h.sub_rm_pos hp
  have hΔ := h.Del_pos hp
  have hs := (Real.sqrt_pos.2 hΔ).ne'
  have hss : √(Del M a (p 1)) ^ 2 = (p 1 - rm M a) * (p 1 - rp M a) := (Real.sq_sqrt hΔ.le).trans (h.Del_factor _)
  have hsq := h.D_sq
  have e1 : 1 / (2 * Real.pi * tR M a) = a / D M a := by rw [h.two_pi_tR, one_div_div]
  have e2 : 2 * Real.pi * (tL M a + tR M a) = (M + D M a) / a := by
    rw [mul_add, h.two_pi_tL, h.two_pi_tR]; ring
  have e3 : 2 * tL M a / tR M a = 2 * (M / D M a) := by rw [mul_div_assoc, h.ratio]
  have hrm' := hrm.ne'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [act_weight h hp, e2]
  · have : cms1 M a p 0 * -(1 / (2 * M)) + cms1 M a p 1 * -(1 / (p 1 - rm M a)) + cms1 M a p 2 * ((M + D M a) / a) = 0 := by
      simp only [cms1, e1, e3, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, cons_val]
      unfold rm rp at *
      generalize √(Del M a (p 1)) = σ at *
      generalize Real.exp _ = E at *
      generalize D M a = d at *
      generalize p 1 = r at *
      field_simp
      rw [hss]
      linear_combination E * (r - (M - d)) * hsq
    rw [this]; simp
  · have : cms0 M a p 0 * -(1 / (2 * M)) + cms0 M a p 1 * -(1 / (p 1 - rm M a)) + cms0 M a p 2 * ((M + D M a) / a) = 1 := by
      simp only [cms0, e1, h.ratio, cons_val_zero, cons_val_one, cons_val]
      generalize D M a = d at *
      field_simp
      ring
    rw [this]; simp
  · have : cmsBar1 M a p 0 * -(1 / (2 * M)) + cmsBar1 M a p 1 * -(1 / (p 1 - rm M a)) + cmsBar1 M a p 2 * ((M + D M a) / a) = 0 := by
      simp only [cmsBar1, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, cons_val]
      unfold rm rp at *
      generalize √(Del M a (p 1)) = σ at *
      generalize Real.exp _ = E at *
      generalize D M a = d at *
      generalize p 1 = r at *
      field_simp
      rw [hss]
      ring
    rw [this]; simp
  · have : cmsBar0 M p 0 * -(1 / (2 * M)) + cmsBar0 M p 1 * -(1 / (p 1 - rm M a)) + cmsBar0 M p 2 * ((M + D M a) / a) = 1 := by
      simp only [cmsBar0, cons_val_zero, cons_val_one, cons_val]
      field_simp
      ring
    rw [this]; simp

/-- **For every complex `s` the Kerr hole has a function with Casimir eigenvalue `−lap 2 s = −s(1 − s)`**, for both triples and for the
near-region operator. -/
theorem cas_weight (h : SubExtremal M a) (hp : p ∈ outside M a) (s : ℂ) :
    cas (cms1 M a) (cms0 M a) (cmsm M a) (weight M a s) p = -lap 2 s * weight M a s p ∧
      cas (cmsBar1 M a) (cmsBar0 M) (cmsBarm M a) (weight M a s) p = -lap 2 s * weight M a s p ∧
      nearOp M a (weight M a s) p = -lap 2 s * weight M a s p := by
  have hC := contDiffAt_weight h hp s
  have hn := (isOpen_outside M a).mem_nhds hp
  obtain ⟨d1, d0, dm⟩ := diffAt_cms h hp
  have h1 : cas (cms1 M a) (cms0 M a) (cmsm M a) (weight M a s) p = -lap 2 s * weight M a s p :=
    cas_of_lowest d1 d0 dm (lieBr_cms h hp).2.2 hC (eventually_of_mem hn fun q hq => (act_cms_weight h hq s).1)
      (eventually_of_mem hn fun q hq => (act_cms_weight h hq s).2.1)
  obtain ⟨b1, b0, bm⟩ := diffAt_cmsBar h hp
  have h2 : cas (cmsBar1 M a) (cmsBar0 M) (cmsBarm M a) (weight M a s) p = -lap 2 s * weight M a s p :=
    cas_of_lowest b1 b0 bm (lieBr_cmsBar h hp).2.2 hC (eventually_of_mem hn fun q hq => (act_cms_weight h hq s).2.2.1)
      (eventually_of_mem hn fun q hq => (act_cms_weight h hq s).2.2.2)
  exact ⟨h1, h2, by rw [← cas_cms_eq_nearOp h hp hC, h1]⟩

/-- The radial factor `((r₊ − r₋)/(r − r₋))^s`. -/
def weightR (M a : ℝ) (s : ℂ) (r : ℝ) : ℂ := Complex.exp (s * (Real.log ((rp M a - rm M a) / (r - rm M a)) : ℝ))

/-- `weight` is a mode, of frequency `−is/2M` and azimuthal number `−2πi(T_L + T_R)s`. -/
theorem weight_eq_mode (M a : ℝ) (s : ℂ) : weight M a s =
    mode3 (-Complex.I * s / (2 * M)) (-Complex.I * (2 * Real.pi * (tL M a + tR M a)) * s) (weightR M a s) := by
  funext p
  rw [weight, mode3, weightR, ← Complex.exp_add, ← Complex.exp_add, weightLog]
  congr 1
  push_cast
  linear_combination (-(s / (2 * M) * p 0) + 2 * Real.pi * (tL M a + tR M a) * s * p 2) * Complex.I_sq

/-- **Its radial factor solves the near-region radial equation of the Kerr metric with separation constant `−lap 2 s`.** -/
theorem nearRadialOp_weight (h : SubExtremal M a) (s : ℂ) {r : ℝ} (hr : rp M a < r) :
    nearRadialOp M a (-Complex.I * s / (2 * M)) (-Complex.I * (2 * Real.pi * (tL M a + tR M a)) * s) (weightR M a s) r =
      -lap 2 s * weightR M a s r := by
  have hu : (![0, r, 0] : Coord 3) ∈ outside M a := hr
  obtain ⟨h1, h2⟩ := h.sub_rm_pos hu
  have hR : ContDiffAt ℝ 2 (weightR M a s) r := by
    have e : ContDiffAt ℝ 2 (fun x : ℝ => (rp M a - rm M a) / (x - rm M a)) r :=
      contDiffAt_const.div (by fun_prop) h2.ne'
    exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp r (e.log (div_pos h1 h2).ne'))).cexp
  have k := (cas_weight h hu s).2.2
  rw [weight_eq_mode, nearOp_mode3 (p := ![0, r, 0]) hR] at k
  simpa [mode3] using k

/-- At `s = ½ + iν` the eigenvalue is `−(¼ + ν²)`. -/
theorem cas_weight_half (h : SubExtremal M a) (hp : p ∈ outside M a) (ν : ℝ) :
    cas (cms1 M a) (cms0 M a) (cmsm M a) (weight M a (1 / 2 + ν * Complex.I)) p =
      -((1 / 4 + ν ^ 2 : ℝ) : ℂ) * weight M a (1 / 2 + ν * Complex.I) p := by
  rw [(cas_weight h hp _).1, lap]
  push_cast
  linear_combination ((ν : ℂ) ^ 2 * weight M a (1 / 2 + ν * Complex.I) p) * Complex.I_sq

/-! ## `l(l + 1)` and `s(1 − s)` -/

/-- **The exact relation**: `l(l + 1) = −lap 2 s` iff `s = l + 1` or `s = −l`. -/
theorem casimir_eq_neg_lap_iff (l s : ℂ) : l * (l + 1) = -lap 2 s ↔ s = l + 1 ∨ s = -l := by
  have e : l * (l + 1) + lap 2 s = -((s - (l + 1)) * (s + l)) := by unfold lap; push_cast; ring
  rw [← sub_eq_zero, sub_neg_eq_add, e, neg_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Every complex number is `−lap 2 s` for some `s`. -/
theorem exists_neg_lap (K : ℂ) : ∃ s : ℂ, K = -lap 2 s := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 4 + K) (n := 2) (by norm_num)
  refine ⟨1 / 2 + z, ?_⟩
  unfold lap
  push_cast
  linear_combination -hz

/-- **For static modes nothing is dropped**: at `w = 0` the radial operator is the near-region one. -/
theorem radialOp_static (h : SubExtremal M a) (m : ℂ) (R : ℝ → ℂ) {r : ℝ} (hr : rp M a < r) :
    radialOp M a 0 m R r = nearRadialOp M a 0 m R r := by
  rw [radialOp_eq_near h 0 m R hr]; ring

/-- **The static wave equation of the Kerr metric is the eigenvalue equation of the Casimir.** A mode with `w = 0` solves `□Φ = 0` outside
the outer horizon and over `θ ∈ J` iff for some complex `s` its `(t, r, φ)` factor has Casimir eigenvalue `−lap 2 s = −s(1 − s)` and its
angular factor has eigenvalue `lap 2 s`. -/
theorem static_separation (h : SubExtremal M a) {m : ℂ} {R S : ℝ → ℂ} {J : Set ℝ} (hJ : ∀ θ ∈ J, Real.sin θ ≠ 0)
    (hR : ∀ r, rp M a < r → ContDiffAt ℝ 2 R r) (hS : ∀ θ ∈ J, ContDiffAt ℝ 2 S θ) (hR0 : ∃ r, rp M a < r ∧ R r ≠ 0)
    (hS0 : ∃ θ ∈ J, S θ ≠ 0) :
    (∀ p : Coord 4, rp M a < p 1 → p 2 ∈ J → waveOpC (kerrBL M a) (mode 0 m R S) p = 0) ↔
      ∃ s : ℂ, (∀ u ∈ outside M a, cas (cms1 M a) (cms0 M a) (cmsm M a) (mode3 0 m R) u = -lap 2 s * mode3 0 m R u) ∧
        ∀ θ ∈ J, angularOp a 0 m S θ = lap 2 s * S θ := by
  have hdom : ∀ r ∈ Set.Ioi (rp M a), ∀ θ ∈ J, Sig a r θ ≠ 0 ∧ Del M a r ≠ 0 ∧ Real.sin θ ≠ 0 := by
    intro r hr θ hθ
    have h1 := h.D_pos; have h2 := h.mass
    have hr' : rp M a < r := hr
    have hr0 : 0 < r := by unfold rp at hr'; linarith
    exact ⟨(Sig_pos hr0 _ _).ne', (h.Del_pos hr).ne', hJ θ hθ⟩
  have rad : ∀ K : ℂ, (∀ r ∈ Set.Ioi (rp M a), radialOp M a 0 m R r = K * R r) ↔
      ∀ u ∈ outside M a, cas (cms1 M a) (cms0 M a) (cmsm M a) (mode3 0 m R) u = K * mode3 0 m R u := by
    intro K
    have key : ∀ u ∈ outside M a, cas (cms1 M a) (cms0 M a) (cmsm M a) (mode3 0 m R) u =
        Complex.exp (-Complex.I * 0 * u 0) * Complex.exp (Complex.I * m * u 2) * radialOp M a 0 m R (u 1) := by
      intro u hu
      rw [cas_cms_eq_nearOp h hu (contDiffAt_mode3 (hR _ hu)), nearOp_mode3 (hR _ hu), mode3, radialOp_static h m R hu]
    constructor
    · intro h1 u hu
      rw [key u hu, h1 _ hu, mode3]; ring
    · intro h1 r hr
      have h2 := h1 ![0, r, 0] hr
      rw [key _ hr, mode3] at h2
      simpa using h2
  refine (separation (I := Set.Ioi (rp M a)) hdom hR hS hR0 hS0).trans ?_
  constructor
  · rintro ⟨K, h1, h2⟩
    obtain ⟨s, rfl⟩ := exists_neg_lap K
    exact ⟨s, (rad _).1 h1, fun θ hθ => by rw [h2 θ hθ, neg_neg]⟩
  · rintro ⟨s, h1, h2⟩
    exact ⟨-lap 2 s, (rad _).2 h1, fun θ hθ => by rw [h2 θ hθ, neg_neg]⟩

end RH.GravityLaw.KerrWave
