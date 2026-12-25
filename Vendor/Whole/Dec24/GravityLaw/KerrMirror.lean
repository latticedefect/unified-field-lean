import Vendor.Whole.Dec24.GravityLaw.KerrInterior
import Vendor.Whole.Nov07.KerrComplexTime

/-!
# The inner wedge of the rotating hole, the reflection of the interior, and its zero flux

`KerrInterior.lean` treats the outer wedge `u < θ < π − u` of the interior of the Kerr hole, `r − M = k cos u`,
`k = √(M² − a²)`. Here is the inner wedge `π − u < θ < u`, which ends on the inner horizon `r₋ = M − k`. Under `u ↦ π − u`,
`θ ↦ π − θ` it has the same area time `τ = −log(k sin u sin θ)` and the same `Z = k cos u cos θ`, so its chart is on the same
`wedge k`, with `r = 2M − rK` (`rIn`) and `cos θ = −cK` (`cIn`).

* `rIn_eq_neg`, `kerrPin_eq`, `kerrQin_eq`, `kerrLamIn_eq`: `rIn M k = −rK (−M) k`, and the fields of the inner wedge of the
  hole of mass `M` are the functions `kerrP`, `kerrQ`, `kerrLam` of `KerrInterior.lean` at mass `−M`: Kerr's metric is unchanged
  under `(M, r) ↦ (−M, −r)`. So the lemmas there that hold for every `M` are used as they are.
* **`pullback_eq_gowdy_in`**: Kerr's metric pulled back through `chartIn M k` is the Gowdy metric of `kerrPin`, `kerrQin`,
  `kerrLamIn`.
* `chartIn_isLocalChange`: the chart is a smooth change of coordinates with nonzero Jacobian.
* **`kerr_inner_isVacuum`**, **`kerr_inner_fieldEquations`**: that metric is vacuum; `kerrPin`, `kerrQin` solve the two Gowdy
  field equations on `wedge k`, and `kerrLamIn` the two equations for `λ`.
* `chartIn_covers`: the chart reaches every `(u, θ)` with `π − u < θ < u < π`; `kerr_inner_area`: `e^(−τ)` is the area of the
  torus there.
* `inner_end_eq_rm`, `tendsto_rIn`, `tendsto_rK`: at fixed `Z`, as `τ → ∞`, `r` tends to the inner horizon `rm M a` in the inner
  wedge and to the outer horizon `rp M a` in the outer wedge.
* **`al_mirror`**, **`be_mirror`**: the reflection `Z ↦ −Z` exchanges the two null angles `al = θ − u` and `be = θ + u` of the
  chart, `al ↦ π − be`, `be ↦ π − al`; so `u` is unchanged (`uK_mirror`) and `θ ↦ π − θ` (`thK_mirror`).
* `mirror_mem_wedge`, **`kerrP_mirror`**, **`kerrQ_mirror`**, **`kerrLam_mirror`** and the same for the inner fields: the
  reflection `Z ↦ −Z`, that is `θ ↦ π − θ`, preserves `wedge k` and the fields.
* **`kerr_flux_zero`**, **`kerr_inner_flux_zero`**: the flux of the hole over every symmetric interval of `Z` vanishes. It is
  `λ(τ, Z₀) − λ(τ, −Z₀)` (`flux_integral_eq_zero`), as in `total_flux_zero` of `Root/Theory.lean`, with the reflection in place
  of the period.

What is not here: the two wedges `θ < min(u, π − u)` and `θ > max(u, π − u)` at the axis, where the area of the torus is a space
coordinate, the lines `θ = u` and `θ = π − u` between the wedges, and the identification of `kerrQin`, `kerrPin` with the shape
`torusX`, `torusY` of the torus.

On the proof path: with `KerrInterior.lean` both parts of the interior where the area of the torus is a time are solutions of the
Gowdy field equations with zero total flux.
-/

set_option autoImplicit false

-- As in `KerrInterior.lean`: a port in the import chain makes these global instances.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.KerrMirror

open Real RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Covariance RH.GravityLaw.Gowdy RH.GravityLaw.KerrVacuum
open RH.GravityLaw.KerrInterior
open scoped Matrix Topology

variable {M a k : ℝ} {q : Coord 2}

/-! ## 1. The inner wedge: the radius, the angle and the fields -/

/-- `r` on the inner wedge, as a function of `(τ, Z)`. -/
def rIn (M k : ℝ) (q : Coord 2) : ℝ := 2 * M - rK M k q

/-- `cos θ` on the inner wedge, as a function of `(τ, Z)`. -/
def cIn (k : ℝ) (q : Coord 2) : ℝ := -cK k q

/-- The field `P` on the inner wedge: `e^(−τ) e^P = g_φφ`. -/
def kerrPin (M a k : ℝ) (q : Coord 2) : ℝ := log (gff M a (rIn M k q) (cIn k q)) + q 0

/-- The field `Q` on the inner wedge: `g_tφ / g_φφ`. -/
def kerrQin (M a k : ℝ) (q : Coord 2) : ℝ := gtf M a (rIn M k q) (cIn k q) / gff M a (rIn M k q) (cIn k q)

/-- The conformal factor `e^((τ−λ)/2)` on the inner wedge. -/
def kerrWin (M a k : ℝ) (q : Coord 2) : ℝ :=
  (rIn M k q ^ 2 + a ^ 2 * cIn k q ^ 2) / (k ^ 2 * sin (al k q) * sin (be k q))

/-- The field `λ` on the inner wedge. -/
def kerrLamIn (M a k : ℝ) (q : Coord 2) : ℝ := q 0 - 2 * log (kerrWin M a k q)

/-- `r = M − k cos u` with the `u` of the outer wedge. -/
theorem rIn_eq (M k : ℝ) (q : Coord 2) : rIn M k q = M - k * cos (uK k q) := by
  unfold rIn rK
  ring

/-- **The inner wedge of mass `M` is the outer wedge of mass `−M`**, with `r` replaced by `−r`. -/
theorem rIn_eq_neg (M k : ℝ) (q : Coord 2) : rIn M k q = -rK (-M) k q := by
  unfold rIn rK
  ring

theorem gtt_neg (M a r c : ℝ) : gtt M a (-r) (-c) = gtt (-M) a r c := by
  simp only [gtt, neg_sq, mul_neg, neg_mul]

theorem gtf_neg (M a r c : ℝ) : gtf M a (-r) (-c) = gtf (-M) a r c := by
  simp only [gtf, neg_sq, mul_neg, neg_mul]

theorem gff_neg (M a r c : ℝ) : gff M a (-r) (-c) = gff (-M) a r c := by
  simp only [gff, neg_sq, mul_neg, neg_mul]

theorem grr_neg (M a r c : ℝ) : grr M a (-r) (-c) = grr (-M) a r c := by
  simp only [grr, neg_sq, mul_neg, neg_mul]

theorem gcc_neg (a r c : ℝ) : gcc a (-r) (-c) = gcc a r c := by
  simp only [gcc, neg_sq]

theorem kerrPin_eq (M a k : ℝ) : kerrPin M a k = kerrP (-M) a k := by
  funext q
  unfold kerrPin kerrP cIn
  rw [rIn_eq_neg, gff_neg]

theorem kerrQin_eq (M a k : ℝ) : kerrQin M a k = kerrQ (-M) a k := by
  funext q
  unfold kerrQin kerrQ cIn
  rw [rIn_eq_neg, gff_neg, gtf_neg]

theorem kerrWin_eq (M a k : ℝ) : kerrWin M a k = kerrW (-M) a k := by
  funext q
  unfold kerrWin kerrW cIn
  rw [rIn_eq_neg, neg_sq, neg_sq]

theorem kerrLamIn_eq (M a k : ℝ) : kerrLamIn M a k = kerrLam (-M) a k := by
  funext q
  unfold kerrLamIn kerrLam
  rw [kerrWin_eq]

/-! ## 2. Positivity on the inner wedge -/

theorem hkM_neg (hkM : k ^ 2 = M ^ 2 - a ^ 2) : k ^ 2 = (-M) ^ 2 - a ^ 2 := by rw [neg_sq, hkM]

theorem rIn_pos (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ wedge k) : 0 < rIn M k q := by
  obtain ⟨-, -, hsu, -, -, -, -⟩ := trig hk hq
  have h1 : k ≤ M := by nlinarith [sq_nonneg a]
  have h2 : cos (uK k q) < 1 := by nlinarith [sin_sq_add_cos_sq (uK k q), mul_pos hsu hsu]
  rw [rIn_eq]
  nlinarith

theorem sig_pos_neg (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ wedge k) :
    0 < rK (-M) k q ^ 2 + a ^ 2 * cK k q ^ 2 := by
  have hr := rIn_pos hM hk hkM hq
  have e : rK (-M) k q ^ 2 = rIn M k q ^ 2 := by rw [rIn_eq_neg, neg_sq]
  rw [e]
  positivity

theorem gff_pos_neg (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ wedge k) :
    0 < gff (-M) a (rK (-M) k q) (cK k q) := by
  obtain ⟨-, -, -, -, hst, -, -⟩ := trig hk hq
  have hr := rIn_pos hM hk hkM hq
  have hS := sig_pos_neg hM hk hkM hq
  have e1 : 2 * -M * rK (-M) k q = 2 * M * rIn M k q := by rw [rIn_eq_neg]; ring
  have e2 : rK (-M) k q ^ 2 = rIn M k q ^ 2 := by rw [rIn_eq_neg, neg_sq]
  unfold gff
  rw [hV, e1]
  have h1 : 0 ≤ a ^ 2 * (2 * M * rIn M k q) * sin (thK k q) ^ 2 / (rK (-M) k q ^ 2 + a ^ 2 * cK k q ^ 2) :=
    div_nonneg (by positivity) hS.le
  have h2 : 0 < rK (-M) k q ^ 2 + a ^ 2 := by rw [e2]; positivity
  exact mul_pos (pow_pos hst 2) (by linarith)

theorem kerrW_pos_neg (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ wedge k) :
    0 < kerrW (-M) a k q := by
  obtain ⟨hsa, hsb, -, -, -, -, -⟩ := trig hk hq
  exact div_pos (sig_pos_neg hM hk hkM hq) (mul_pos (mul_pos (pow_pos hk 2) hsa) hsb)

/-- The determinant of the symmetry block is the square of the area. -/
theorem killing_det_neg (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ wedge k) :
    gtt (-M) a (rK (-M) k q) (cK k q) * gff (-M) a (rK (-M) k q) (cK k q) - gtf (-M) a (rK (-M) k q) (cK k q) ^ 2 =
      exp (-q 0) ^ 2 := by
  obtain ⟨-, -, -, -, -, hR, -⟩ := trig hk hq
  rw [killing_algebra (-M) a _ _ (sig_pos_neg hM hk hkM hq).ne', hDelta (hkM_neg hkM) q, hV, hR]
  ring

/-! ## 3. The chart of the inner wedge -/

/-- The area-time chart of the inner wedge: `(τ, Z, σ, δ) ↦ (t, r, c, φ) = (δ, 2M − rK, −cK, σ)`. -/
def chartIn (M k : ℝ) : Coord 4 → Coord 4 := fun p => ![p 3, rIn M k (base p), cIn k (base p), p 2]

theorem contDiffAt_rIn (M : ℝ) (hk : 0 < k) (hq : q ∈ wedge k) {m : WithTop ℕ∞} : ContDiffAt ℝ m (rIn M k) q :=
  contDiffAt_const.sub (contDiffAt_rK M hk hq)

theorem contDiffAt_cIn (hk : 0 < k) (hq : q ∈ wedge k) {m : WithTop ℕ∞} : ContDiffAt ℝ m (cIn k) q :=
  (contDiffAt_cK hk hq).neg

theorem partial_rIn (M k : ℝ) (q : Coord 2) (i : Fin 2) : coordPartial i (rIn M k) q = -coordPartial i (rK (-M) k) q := by
  rw [show rIn M k = fun x => -rK (-M) k x from funext (rIn_eq_neg M k), coordPartial_neg]

theorem partial_cIn (k : ℝ) (q : Coord 2) (i : Fin 2) : coordPartial i (cIn k) q = -coordPartial i (cK k) q := by
  show coordPartial i (fun x => -cK k x) q = _
  rw [coordPartial_neg]

theorem jacobian_chartIn (M : ℝ) (hk : 0 < k) {p : Coord 4} (hp : base p ∈ wedge k) :
    jacobian (chartIn M k) p = jac (-coordPartial 0 (rK (-M) k) (base p)) (-coordPartial 1 (rK (-M) k) (base p))
      (-coordPartial 0 (cK k) (base p)) (-coordPartial 1 (cK k) (base p)) := by
  rw [← partial_rIn, ← partial_rIn, ← partial_cIn, ← partial_cIn]
  ext b i
  have hr := (hasPD_base (F := rIn M k) (p := p)
    ((contDiffAt_rIn M hk hp (m := 1)).differentiableAt one_ne_zero)).part i
  have hc := (hasPD_base (F := cIn k) (p := p)
    ((contDiffAt_cIn hk hp (m := 1)).differentiableAt one_ne_zero)).part i
  revert b
  refine all4 ?_ ?_ ?_ ?_
  · refine (coordPartial_coord i 3 p).trans ?_
    fin_cases i <;> simp [jac]
  · refine hr.trans ?_
    fin_cases i <;> simp [jac]
  · refine hc.trans ?_
    fin_cases i <;> simp [jac]
  · refine (coordPartial_coord i 2 p).trans ?_
    fin_cases i <;> simp [jac]

theorem kerrCos_chartIn (M a k : ℝ) (p : Coord 4) :
    kerrCos M a (chartIn M k p) =
      !![gtt (-M) a (rK (-M) k (base p)) (cK k (base p)), 0, 0, gtf (-M) a (rK (-M) k (base p)) (cK k (base p));
         0, grr (-M) a (rK (-M) k (base p)) (cK k (base p)), 0, 0;
         0, 0, gcc a (rK (-M) k (base p)) (cK k (base p)), 0;
         gtf (-M) a (rK (-M) k (base p)) (cK k (base p)), 0, 0, gff (-M) a (rK (-M) k (base p)) (cK k (base p))] := by
  rw [← gtt_neg, ← gtf_neg, ← gff_neg, ← grr_neg, ← gcc_neg, ← rIn_eq_neg]
  rfl

/-- **Kerr's metric in the area-time chart of the inner wedge is a Gowdy metric.** -/
theorem pullback_eq_gowdy_in (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) {p : Coord 4}
    (hp : base p ∈ wedge k) :
    gowdy (kerrPin M a k) (kerrQin M a k) (kerrLamIn M a k) p = pullback (chartIn M k) (kerrCos M a) p := by
  rw [kerrPin_eq, kerrQin_eq, kerrLamIn_eq]
  obtain ⟨c1, c2, c3⟩ := conformal_block (M := -M) (a := a) hk (hkM_neg hkM) hp
  have hF := gff_pos_neg hM hk hkM hp
  have hdet := killing_det_neg hM hk hkM hp
  have hW := kerrW_pos_neg hM hk hkM hp
  have hEX : exp (-p 0) * exp (p 0) = 1 := by
    rw [← exp_add]
    simp
  have hP : exp (kerrP (-M) a k (base p)) = gff (-M) a (rK (-M) k (base p)) (cK k (base p)) * exp (p 0) := by
    show exp (log (gff (-M) a (rK (-M) k (base p)) (cK k (base p))) + p 0) = _
    rw [exp_add, exp_log hF]
  have hPn : exp (-kerrP (-M) a k (base p)) = exp (-p 0) / gff (-M) a (rK (-M) k (base p)) (cK k (base p)) := by
    rw [exp_neg, hP, mul_inv, ← exp_neg]
    ring
  obtain ⟨k1, k2, k3⟩ := killing_entries hEX hF hdet
  have e11 : exp ((p 0 - kerrLam (-M) a k (base p)) / 2) = kerrW (-M) a k (base p) := by
    show exp ((p 0 - (p 0 - 2 * log (kerrW (-M) a k (base p)))) / 2) = _
    rw [show (p 0 - (p 0 - 2 * log (kerrW (-M) a k (base p)))) / 2 = log (kerrW (-M) a k (base p)) by ring, exp_log hW]
  have E00 : -(exp ((p 0 - kerrLam (-M) a k (base p)) / 2) * exp (-2 * p 0)) =
      grr (-M) a (rK (-M) k (base p)) (cK k (base p)) * (-coordPartial 0 (rK (-M) k) (base p)) ^ 2 +
        gcc a (rK (-M) k (base p)) (cK k (base p)) * (-coordPartial 0 (cK k) (base p)) ^ 2 := by
    rw [e11, Gowdy.exp_neg_two, neg_sq, neg_sq]
    exact c1.symm
  have E01 : grr (-M) a (rK (-M) k (base p)) (cK k (base p)) * -coordPartial 0 (rK (-M) k) (base p) *
        -coordPartial 1 (rK (-M) k) (base p) +
      gcc a (rK (-M) k (base p)) (cK k (base p)) * -coordPartial 0 (cK k) (base p) * -coordPartial 1 (cK k) (base p) =
      0 := by
    linear_combination c2
  have E11 : exp ((p 0 - kerrLam (-M) a k (base p)) / 2) =
      grr (-M) a (rK (-M) k (base p)) (cK k (base p)) * (-coordPartial 1 (rK (-M) k) (base p)) ^ 2 +
        gcc a (rK (-M) k (base p)) (cK k (base p)) * (-coordPartial 1 (cK k) (base p)) ^ 2 := by
    rw [e11, neg_sq, neg_sq]
    exact c3.symm
  have E22 : exp (-p 0) * exp (kerrP (-M) a k (base p)) = gff (-M) a (rK (-M) k (base p)) (cK k (base p)) := by
    rw [hP]
    exact k1
  have E23 : exp (-p 0) * (exp (kerrP (-M) a k (base p)) * kerrQ (-M) a k (base p)) =
      gtf (-M) a (rK (-M) k (base p)) (cK k (base p)) := by
    rw [hP]
    exact k2
  have E33 : exp (-p 0) * (exp (kerrP (-M) a k (base p)) * kerrQ (-M) a k (base p) ^ 2 +
      exp (-kerrP (-M) a k (base p))) = gtt (-M) a (rK (-M) k (base p)) (cK k (base p)) := by
    rw [hP, hPn]
    exact k3
  show _ = (jacobian (chartIn M k) p)ᵀ * kerrCos M a (chartIn M k p) * jacobian (chartIn M k) p
  rw [gowdy_apply, jacobian_chartIn M hk hp, kerrCos_chartIn, block_pullback, E00, E11, E22, E23, E33, E01]

theorem chartIn_mapsTo (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) :
    Set.MapsTo (chartIn M k) (base ⁻¹' wedge k) (ansatzDomain a (kerrH M)) := by
  intro p hp
  have hq : base p ∈ wedge k := hp
  obtain ⟨-, -, hsu, -, hst, -, -⟩ := trig hk hq
  have h1 : (-cos (thK k (base p))) ^ 2 < 1 := by
    nlinarith [sin_sq_add_cos_sq (thK k (base p)), mul_pos hst hst]
  have h2 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h1)
  refine ⟨?_, ?_, h2.1, h2.2⟩
  · show rIn M k (base p) ^ 2 + a ^ 2 * cIn k (base p) ^ 2 ≠ 0
    have hr := rIn_pos hM hk hkM hq
    positivity
  · show rIn M k (base p) ^ 2 + a ^ 2 - 2 * M * rIn M k (base p) ≠ 0
    have e : rIn M k (base p) ^ 2 + a ^ 2 - 2 * M * rIn M k (base p) = -(k ^ 2 * sin (uK k (base p)) ^ 2) := by
      rw [← hDelta hkM]
      unfold rIn
      ring
    rw [e]
    exact neg_ne_zero.2 (mul_pos (pow_pos hk 2) (pow_pos hsu 2)).ne'

theorem contDiffAt_chartIn (M : ℝ) (hk : 0 < k) {p : Coord 4} (hq : base p ∈ wedge k) :
    ContDiffAt ℝ 3 (chartIn M k) p := by
  have h0 : ContDiffAt ℝ 3 (fun x : Coord 4 => x 3) p := contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (3 : Fin 4) p
  have h1 : ContDiffAt ℝ 3 (fun x : Coord 4 => rIn M k (base x)) p :=
    (contDiffAt_rIn M hk hq).comp p (contDiffAt_base p)
  have h2 : ContDiffAt ℝ 3 (fun x : Coord 4 => cIn k (base x)) p := (contDiffAt_cIn hk hq).comp p (contDiffAt_base p)
  have h3 : ContDiffAt ℝ 3 (fun x : Coord 4 => x 2) p := contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (2 : Fin 4) p
  exact contDiffAt_pi.2 (all4 h0 h1 h2 h3)

theorem chartIn_det_ne (M : ℝ) (hk : 0 < k) {p : Coord 4} (hq : base p ∈ wedge k) :
    (jacobian (chartIn M k) p).det ≠ 0 := by
  obtain ⟨hsa, hsb, hsu, -, hst, -, -⟩ := trig hk hq
  obtain ⟨p1, p2, p3, p4⟩ := partials (-M) hk hq
  have hk0 := hk.ne'
  have ha0 := hsa.ne'
  have hb0 := hsb.ne'
  rw [jacobian_chartIn M hk hq]
  refine jac_det_ne ?_
  have e : -coordPartial 0 (rK (-M) k) (base p) * -coordPartial 1 (cK k) (base p) -
      -coordPartial 1 (rK (-M) k) (base p) * -coordPartial 0 (cK k) (base p) =
      exp (-(base p) 0) * sin (uK k (base p)) * sin (thK k (base p)) /
        (k * sin (al k (base p)) * sin (be k (base p))) := by
    rw [p1, p2, p3, p4]
    field_simp
    ring
  rw [e]
  exact (div_pos (mul_pos (mul_pos (exp_pos _) hsu) hst) (mul_pos (mul_pos hk hsa) hsb)).ne'

/-- **The chart of the inner wedge is a smooth change of coordinates with nonzero Jacobian.** -/
theorem chartIn_isLocalChange (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) :
    IsLocalChange (chartIn M k) (base ⁻¹' wedge k) (ansatzDomain a (kerrH M)) where
  isOpen_source := (isOpen_wedge k).preimage continuous_base
  isOpen_target := isOpen_ansatzDomain (continuous_kerrH M) a
  mapsTo := chartIn_mapsTo hM hk hkM
  smooth _ hp := contDiffAt_chartIn M hk hp
  det_ne _ hp := chartIn_det_ne M hk hp

/-! ## 4. The field equations on the inner wedge -/

theorem contDiffAt_gff_in (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ wedge k)
    {m : WithTop ℕ∞} : ContDiffAt ℝ m (fun x : Coord 2 => gff (-M) a (rK (-M) k x) (cK k x)) q := by
  have hr : ContDiffAt ℝ m (rK (-M) k) q := contDiffAt_rK (-M) hk hq
  have hc : ContDiffAt ℝ m (cK k) q := contDiffAt_cK hk hq
  have hS : ContDiffAt ℝ m (fun x : Coord 2 => rK (-M) k x ^ 2 + a ^ 2 * cK k x ^ 2) q :=
    (hr.pow 2).add (contDiffAt_const.mul (hc.pow 2))
  have hv : ContDiffAt ℝ m (fun x : Coord 2 => 1 - cK k x ^ 2) q := contDiffAt_const.sub (hc.pow 2)
  exact hv.mul (((hr.pow 2).add contDiffAt_const).add
    (((contDiffAt_const.mul (contDiffAt_const.mul hr)).mul hv).div hS (sig_pos_neg hM hk hkM hq).ne'))

theorem contDiffAt_gtf_in (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ wedge k)
    {m : WithTop ℕ∞} : ContDiffAt ℝ m (fun x : Coord 2 => gtf (-M) a (rK (-M) k x) (cK k x)) q := by
  have hr : ContDiffAt ℝ m (rK (-M) k) q := contDiffAt_rK (-M) hk hq
  have hc : ContDiffAt ℝ m (cK k) q := contDiffAt_cK hk hq
  have hS : ContDiffAt ℝ m (fun x : Coord 2 => rK (-M) k x ^ 2 + a ^ 2 * cK k x ^ 2) q :=
    (hr.pow 2).add (contDiffAt_const.mul (hc.pow 2))
  have hv : ContDiffAt ℝ m (fun x : Coord 2 => 1 - cK k x ^ 2) q := contDiffAt_const.sub (hc.pow 2)
  exact (((contDiffAt_const.mul (contDiffAt_const.mul hr)).mul hv).neg).div hS (sig_pos_neg hM hk hkM hq).ne'

theorem contDiffAt_kerrPin (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ wedge k)
    {m : WithTop ℕ∞} : ContDiffAt ℝ m (kerrPin M a k) q := by
  rw [kerrPin_eq]
  exact ((contDiffAt_gff_in hM hk hkM hq).log (gff_pos_neg hM hk hkM hq).ne').add (contDiffAt_c0 q)

theorem contDiffAt_kerrQin (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ wedge k)
    {m : WithTop ℕ∞} : ContDiffAt ℝ m (kerrQin M a k) q := by
  rw [kerrQin_eq]
  exact (contDiffAt_gtf_in hM hk hkM hq).div (contDiffAt_gff_in hM hk hkM hq) (gff_pos_neg hM hk hkM hq).ne'

theorem contDiffAt_kerrLamIn (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ wedge k)
    {m : WithTop ℕ∞} : ContDiffAt ℝ m (kerrLamIn M a k) q := by
  rw [kerrLamIn_eq]
  exact (contDiffAt_c0 q).sub
    (contDiffAt_const.mul ((contDiffAt_kerrW (-M) a hk hq).log (kerrW_pos_neg hM hk hkM hq).ne'))

/-- **The inner wedge in the area-time chart solves Einstein's vacuum equations**, as the Gowdy metric of `kerrPin`, `kerrQin`,
`kerrLamIn`. -/
theorem kerr_inner_isVacuum (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) :
    IsVacuum (gowdy (kerrPin M a k) (kerrQin M a k) (kerrLamIn M a k)) (base ⁻¹' wedge k) := by
  have hφ := chartIn_isLocalChange hM hk hkM
  have hg : IsMetricOn (kerrCos M a) (ansatzDomain a (kerrH M)) :=
    kerrAnsatz_isMetricOn (contDiff_const.mul contDiff_id) a
  rw [isVacuum_congr hφ.isOpen_source fun p hp => pullback_eq_gowdy_in hM hk hkM hp, isVacuum_pullback_iff hφ hg]
  rintro _ ⟨p, hp, rfl⟩
  exact kerr_isVacuum M a _ (hφ.mapsTo hp)

/-- **The inner wedge of the rotating hole solves the two Gowdy field equations**, and `kerrLamIn` the two equations for `λ`, on
`wedge k`. -/
theorem kerr_inner_fieldEquations (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) :
    FieldEquations (kerrPin M a k) (kerrQin M a k) (wedge k) ∧
      LambdaEquations (kerrPin M a k) (kerrQin M a k) (kerrLamIn M a k) (wedge k) :=
  (gowdy_isVacuum_iff (isOpen_wedge k) (fun _ hq => contDiffAt_kerrPin hM hk hkM hq)
    (fun _ hq => contDiffAt_kerrQin hM hk hkM hq) (fun _ hq => contDiffAt_kerrLamIn hM hk hkM hq)).1
    (kerr_inner_isVacuum hM hk hkM)

/-! ## 5. What the chart reaches, the area, and the inner horizon -/

/-- **The chart covers the inner wedge**: every `(u, θ)` with `π − u < θ < u < π`, that is `r = M + k cos u` in `(M − k, M)` and
`|cos θ| < (M − r)/k`. -/
theorem chartIn_covers (M : ℝ) (hk : 0 < k) {u θ : ℝ} (hu : u < π) (huθ : π - u < θ) (hθ : θ < u) :
    ∃ q ∈ wedge k, π - uK k q = u ∧ π - thK k q = θ ∧ rIn M k q = M + k * cos u ∧ cIn k q = cos θ ∧
      exp (-q 0) = k * sin u * sin θ := by
  obtain ⟨q, hq, h1, h2, h3, h4, h5⟩ := chart_covers M hk (u := π - u) (θ := π - θ) (by linarith) (by linarith)
    (by linarith)
  rw [cos_pi_sub] at h3 h4
  rw [sin_pi_sub, sin_pi_sub] at h5
  refine ⟨q, hq, by rw [h1]; ring, by rw [h2]; ring, ?_, ?_, h5⟩
  · unfold rIn
    rw [h3]
    ring
  · unfold cIn
    rw [h4, neg_neg]

open RH.GravityLaw.KerrTorus RH.HeckeHoles in
/-- **`e^(−τ)` is the area of the symmetry torus** on the inner wedge, at `r = 2M − rK`, `θ = π − thK`. -/
theorem kerr_inner_area (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ wedge k) :
    torusArea M a (rIn M k q) (π - thK k q) = exp (-q 0) := by
  have h := kerr_chart_area (M := M) hk hkM hq
  have hD : kerrDelta M a (rIn M k q) = kerrDelta M a (rK M k q) := by
    unfold kerrDelta rIn
    ring
  unfold torusArea at h ⊢
  rw [hD, sin_pi_sub, h]

/-- **The end of the inner wedge is the inner horizon**: `2M − (M + k) = r₋`. -/
theorem inner_end_eq_rm (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) : 2 * M - (M + k) = RH.KerrComplexTime.rm M a := by
  unfold RH.KerrComplexTime.rm RH.KerrComplexTime.D
  rw [← hkM, Real.sqrt_sq hk.le]
  ring

/-- The end of the outer wedge is the outer horizon. -/
theorem outer_end_eq_rp (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) : M + k = RH.KerrComplexTime.rp M a := by
  unfold RH.KerrComplexTime.rp RH.KerrComplexTime.D
  rw [← hkM, Real.sqrt_sq hk.le]

/-- **As `τ → ∞` at fixed `Z` the outer wedge tends to the outer horizon.** -/
theorem tendsto_rK (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (Z : ℝ) :
    Filter.Tendsto (fun τ => rK M k (pt τ Z)) Filter.atTop (𝓝 (RH.KerrComplexTime.rp M a)) := by
  have h0 : Filter.Tendsto (fun τ : ℝ => exp (-τ)) Filter.atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  let F : ℝ → ℝ := fun s => M + k * cos ((arccos ((Z - s) / k) - arccos ((Z + s) / k)) / 2)
  have hF : Continuous F := by
    have c1 : Continuous fun s : ℝ => arccos ((Z - s) / k) := Real.continuous_arccos.comp (by fun_prop)
    have c2 : Continuous fun s : ℝ => arccos ((Z + s) / k) := Real.continuous_arccos.comp (by fun_prop)
    exact continuous_const.add (continuous_const.mul (Real.continuous_cos.comp ((c1.sub c2).div_const 2)))
  have hF0 : F 0 = RH.KerrComplexTime.rp M a := by
    rw [← outer_end_eq_rp hk hkM]
    simp [F]
  rw [← hF0]
  exact (hF.tendsto 0).comp h0

/-- **As `τ → ∞` at fixed `Z` the inner wedge tends to the inner horizon.** -/
theorem tendsto_rIn (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (Z : ℝ) :
    Filter.Tendsto (fun τ => rIn M k (pt τ Z)) Filter.atTop (𝓝 (RH.KerrComplexTime.rm M a)) := by
  rw [← inner_end_eq_rm hk hkM, outer_end_eq_rp hk hkM]
  exact tendsto_const_nhds.sub (tendsto_rK hk hkM Z)

/-! ## 6. The reflection `θ ↦ π − θ` -/

theorem mirror_mem_wedge (hq : q ∈ wedge k) : (![q 0, -q 1] : Coord 2) ∈ wedge k := by
  obtain ⟨h1, h2⟩ := hq
  constructor
  · show -k < -q 1 - exp (-q 0)
    linarith
  · show -q 1 + exp (-q 0) < k
    linarith

/-- **The reflection exchanges the two null angles.** `al = θ − u` depends only on `Z + e^(−τ)` and `be = θ + u` only on
`Z − e^(−τ)`: they are the two null coordinates of the `(τ, Z)` plane. `Z ↦ −Z` sends `al` to `π − be`. -/
theorem al_mirror (k : ℝ) (q : Coord 2) : al k ![q 0, -q 1] = π - be k q := by
  have e : Af k ![q 0, -q 1] = -Bf k q := by
    show (-q 1 + exp (-q 0)) / k = -((q 1 - exp (-q 0)) / k)
    ring
  unfold al be
  rw [e, arccos_neg]

/-- **The reflection exchanges the two null angles**: `Z ↦ −Z` sends `be` to `π − al`. -/
theorem be_mirror (k : ℝ) (q : Coord 2) : be k ![q 0, -q 1] = π - al k q := by
  have e : Bf k ![q 0, -q 1] = -Af k q := by
    show (-q 1 - exp (-q 0)) / k = -((q 1 + exp (-q 0)) / k)
    ring
  unfold al be
  rw [e, arccos_neg]

/-- The reflection leaves `u`, hence `r`, unchanged. -/
theorem uK_mirror (k : ℝ) (q : Coord 2) : uK k ![q 0, -q 1] = uK k q := by
  unfold uK
  rw [al_mirror, be_mirror]
  ring

/-- `Z ↦ −Z` is `θ ↦ π − θ`. -/
theorem thK_mirror (k : ℝ) (q : Coord 2) : thK k ![q 0, -q 1] = π - thK k q := by
  unfold thK
  rw [al_mirror, be_mirror]
  ring

theorem rK_mirror (M k : ℝ) (q : Coord 2) : rK M k ![q 0, -q 1] = rK M k q := by
  unfold rK
  rw [uK_mirror]

theorem cK_mirror (k : ℝ) (q : Coord 2) : cK k ![q 0, -q 1] = -cK k q := by
  unfold cK
  rw [thK_mirror, cos_pi_sub]

/-- **`P` is even in `Z`.** -/
theorem kerrP_mirror (M a k : ℝ) (q : Coord 2) : kerrP M a k ![q 0, -q 1] = kerrP M a k q := by
  unfold kerrP
  rw [rK_mirror, cK_mirror]
  simp only [gff, neg_sq, Matrix.cons_val_zero]

/-- **`Q` is even in `Z`.** -/
theorem kerrQ_mirror (M a k : ℝ) (q : Coord 2) : kerrQ M a k ![q 0, -q 1] = kerrQ M a k q := by
  unfold kerrQ
  rw [rK_mirror, cK_mirror]
  simp only [gff, gtf, neg_sq]

theorem kerrW_mirror (M a k : ℝ) (q : Coord 2) : kerrW M a k ![q 0, -q 1] = kerrW M a k q := by
  unfold kerrW
  rw [rK_mirror, cK_mirror, al_mirror, be_mirror, sin_pi_sub, sin_pi_sub, neg_sq]
  congr 1
  ring

/-- **`λ` is even in `Z`.** -/
theorem kerrLam_mirror (M a k : ℝ) (q : Coord 2) : kerrLam M a k ![q 0, -q 1] = kerrLam M a k q := by
  unfold kerrLam
  rw [kerrW_mirror]
  simp only [Matrix.cons_val_zero]

/-- `P` of the inner wedge is even in `Z`. -/
theorem kerrPin_mirror (M a k : ℝ) (q : Coord 2) : kerrPin M a k ![q 0, -q 1] = kerrPin M a k q := by
  rw [kerrPin_eq, kerrP_mirror]

/-- `Q` of the inner wedge is even in `Z`. -/
theorem kerrQin_mirror (M a k : ℝ) (q : Coord 2) : kerrQin M a k ![q 0, -q 1] = kerrQin M a k q := by
  rw [kerrQin_eq, kerrQ_mirror]

/-- `λ` of the inner wedge is even in `Z`. -/
theorem kerrLamIn_mirror (M a k : ℝ) (q : Coord 2) : kerrLamIn M a k ![q 0, -q 1] = kerrLamIn M a k q := by
  rw [kerrLamIn_eq, kerrLam_mirror]

/-! ## 7. The flux -/

/-- `λ(τ, Z₁) − λ(τ, Z₀)` is the flux between `Z₀` and `Z₁`, for every solution of the `λ` equations on a set that contains the
segment. -/
theorem flux_integral_eq {P Q lam : Coord 2 → ℝ} {V : Set (Coord 2)} {τ Z₀ Z₁ : ℝ}
    (smL : ∀ r ∈ V, ContDiffAt ℝ 2 lam r) (hlam : LambdaEquations P Q lam V) (hV : ∀ z ∈ Set.uIcc Z₀ Z₁, pt τ z ∈ V) :
    ∫ z in Z₀..Z₁, flux P Q (pt τ z) = lam (pt τ Z₁) - lam (pt τ Z₀) := by
  have hpt : Continuous fun z : ℝ => pt τ z :=
    continuous_pi fun i => by
      fin_cases i
      · exact continuous_const
      · exact continuous_id
  have hc : ContinuousOn (fun z => coordPartial 1 lam (pt τ z)) (Set.uIcc Z₀ Z₁) := fun z hz => by
    have h1 : ContinuousAt (fderiv ℝ lam) (pt τ z) :=
      ((smL _ (hV z hz)).fderiv_right (m := 1) (by norm_num)).continuousAt
    have h2 : ContinuousAt (fun r => coordPartial 1 lam r) (pt τ z) := h1.clm_apply continuousAt_const
    exact (h2.comp (f := fun z : ℝ => pt τ z) hpt.continuousAt).continuousWithinAt
  rw [intervalIntegral.integral_congr fun z hz => ((hlam _ (hV z hz)).2).symm]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z hz => hasDerivAt_theta ((smL _ (hV z hz)).differentiableAt (by norm_num))) hc.intervalIntegrable

theorem segment_mem_wedge {τ Z₀ : ℝ} (h0 : 0 ≤ Z₀) (hZ : Z₀ + exp (-τ) < k) :
    ∀ z ∈ Set.uIcc (-Z₀) Z₀, pt τ z ∈ wedge k := by
  intro z hz
  rw [Set.uIcc_of_le (by linarith)] at hz
  obtain ⟨h1, h2⟩ := hz
  constructor
  · show -k < z - exp (-τ)
    linarith
  · show z + exp (-τ) < k
    linarith

/-- For a `λ` even in `Z` the flux over a symmetric interval vanishes. -/
theorem flux_integral_eq_zero {P Q lam : Coord 2 → ℝ} {τ Z₀ : ℝ} (smL : ∀ r ∈ wedge k, ContDiffAt ℝ 2 lam r)
    (hlam : LambdaEquations P Q lam (wedge k)) (hev : ∀ q : Coord 2, lam ![q 0, -q 1] = lam q) (h0 : 0 ≤ Z₀)
    (hZ : Z₀ + exp (-τ) < k) : ∫ z in (-Z₀)..Z₀, flux P Q (pt τ z) = 0 := by
  rw [flux_integral_eq smL hlam (segment_mem_wedge h0 hZ)]
  have h : lam (pt τ (-Z₀)) = lam (pt τ Z₀) := hev (pt τ Z₀)
  rw [h, sub_self]

/-- **The flux of the hole vanishes** over every symmetric interval of `Z` in the outer wedge. -/
theorem kerr_flux_zero (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) {τ Z₀ : ℝ} (h0 : 0 ≤ Z₀)
    (hZ : Z₀ + Real.exp (-τ) < k) :
    ∫ z in (-Z₀)..Z₀, RH.GravityLaw.Gowdy.flux (kerrP M a k) (kerrQ M a k) (pt τ z) = 0 :=
  flux_integral_eq_zero (fun _ hq => contDiffAt_kerrLam a hM hk hq) (kerr_interior_fieldEquations hM hk hkM).2
    (kerrLam_mirror M a k) h0 hZ

/-- **The flux of the hole vanishes** over every symmetric interval of `Z` in the inner wedge. -/
theorem kerr_inner_flux_zero (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) {τ Z₀ : ℝ} (h0 : 0 ≤ Z₀)
    (hZ : Z₀ + Real.exp (-τ) < k) :
    ∫ z in (-Z₀)..Z₀, RH.GravityLaw.Gowdy.flux (kerrPin M a k) (kerrQin M a k) (pt τ z) = 0 :=
  flux_integral_eq_zero (fun _ hq => contDiffAt_kerrLamIn hM hk hkM hq) (kerr_inner_fieldEquations hM hk hkM).2
    (kerrLamIn_mirror M a k) h0 hZ

end RH.GravityLaw.KerrMirror
