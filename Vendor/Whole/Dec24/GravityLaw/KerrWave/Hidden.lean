import Vendor.Whole.Dec24.GravityLaw.KerrWave.Fields
import Vendor.Whole.Dec14.KerrCFT.KerrCFT

/-!
# The hidden conformal symmetry of the Kerr metric

The six vector fields of Castro, Maloney and Strominger (arXiv:1004.0996) on `(t, r, φ)`, outside the outer horizon, written with the
tree's temperatures `RH.KerrCFT.tL`, `tR`: `cms1`, `cms0`, `cmsm` with `2πT_R` in the exponential and `cmsBar1`, `cmsBar0`, `cmsBarm` with
`2πT_L`. The operators are `H = i V` (`opH`).

* `cms_brackets`, `cmsBar_brackets`: `[H₀, H_{±1}] = ∓ i H_{±1}`, `[H₋₁, H₁] = −2i H₀` for each triple; `cms_commute`: the triples
  commute.
* `cas_cms_eq_nearOp`, `cas_cmsBar_eq_nearOp`: both Casimirs are the operator `nearOp`, which is `∂_r(Δ ∂_r)` and the squares of the
  two horizon generators `2Mr_± ∂_t + a ∂_φ` over `(r − r_±)(r₊ − r₋)`.
* `radialOp_eq_near`: the radial operator of the Kerr wave equation is the one of `nearOp` plus the function
  `(r² + 2M(r + 2M)) w² + a²w² − 2amw`. The near region drops `(r² + 2M(r + 2M)) w²`; the rest is constant and goes into the
  separation constant.

On the proof path: it derives the temperatures `tL`, `tR`, definitions in `RH.KerrCFT`, from the wave equation of the metric: they are
the numbers with which its near-region operator is a Casimir.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrWave

open Matrix RH.GravityLaw.Calculus RH.GravityLaw.Horizon Filter RH.KerrComplexTime RH.KerrCFT
open scoped Topology

variable {M a : ℝ} {Φ : Coord 3 → ℂ} {p : Coord 3}

/-! ## The six fields -/

/-- `e^{−2πT_R φ} (√Δ ∂_r + (1/2πT_R)(r − M)/√Δ ∂_φ + (2T_L/T_R)(Mr − a²)/√Δ ∂_t)`. -/
def cms1 (M a : ℝ) : Coord 3 → Coord 3 := fun p => Real.exp (-(2 * Real.pi * tR M a * p 2)) •
  ![2 * tL M a / tR M a * ((M * p 1 - a ^ 2) / √(Del M a (p 1))), √(Del M a (p 1)),
    1 / (2 * Real.pi * tR M a) * ((p 1 - M) / √(Del M a (p 1)))]

/-- `(1/2πT_R) ∂_φ + 2M (T_L/T_R) ∂_t`. -/
def cms0 (M a : ℝ) : Coord 3 → Coord 3 := fun _ => ![2 * M * (tL M a / tR M a), 0, 1 / (2 * Real.pi * tR M a)]

/-- `e^{2πT_R φ} (−√Δ ∂_r + (1/2πT_R)(r − M)/√Δ ∂_φ + (2T_L/T_R)(Mr − a²)/√Δ ∂_t)`. -/
def cmsm (M a : ℝ) : Coord 3 → Coord 3 := fun p => Real.exp (2 * Real.pi * tR M a * p 2) •
  ![2 * tL M a / tR M a * ((M * p 1 - a ^ 2) / √(Del M a (p 1))), -√(Del M a (p 1)),
    1 / (2 * Real.pi * tR M a) * ((p 1 - M) / √(Del M a (p 1)))]

/-- `e^{−2πT_L φ + t/2M} (√Δ ∂_r − a/√Δ ∂_φ − 2Mr/√Δ ∂_t)`. -/
def cmsBar1 (M a : ℝ) : Coord 3 → Coord 3 := fun p => Real.exp (-(2 * Real.pi * tL M a * p 2) + p 0 / (2 * M)) •
  ![-(2 * M * p 1 / √(Del M a (p 1))), √(Del M a (p 1)), -(a / √(Del M a (p 1)))]

/-- `−2M ∂_t`. -/
def cmsBar0 (M : ℝ) : Coord 3 → Coord 3 := fun _ => ![-(2 * M), 0, 0]

/-- `e^{2πT_L φ − t/2M} (−√Δ ∂_r − a/√Δ ∂_φ − 2Mr/√Δ ∂_t)`. -/
def cmsBarm (M a : ℝ) : Coord 3 → Coord 3 := fun p => Real.exp (2 * Real.pi * tL M a * p 2 - p 0 / (2 * M)) •
  ![-(2 * M * p 1 / √(Del M a (p 1))), -√(Del M a (p 1)), -(a / √(Del M a (p 1)))]

/-- A rotating hole with two horizons: `0 < M`, `a ≠ 0`, `a² < M²`. -/
structure SubExtremal (M a : ℝ) : Prop where
  mass : 0 < M
  spin : a ≠ 0
  sub : a ^ 2 < M ^ 2

/-- The points `(t, r, φ)` outside the outer horizon. -/
def outside (M a : ℝ) : Set (Coord 3) := {p | rp M a < p 1}

theorem outside_nonempty (M a : ℝ) : (outside M a).Nonempty := ⟨![0, rp M a + 1, 0], by simp [outside]⟩

theorem isOpen_outside (M a : ℝ) : IsOpen (outside M a) := isOpen_lt continuous_const (continuous_apply 1)

namespace SubExtremal

variable (h : SubExtremal M a)
include h

theorem D_pos : 0 < D M a := Real.sqrt_pos.2 (by linarith [h.sub])

theorem D_sq : D M a ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt (by linarith [h.sub])

theorem Del_factor (r : ℝ) : Del M a r = (r - rm M a) * (r - rp M a) := by
  unfold Del rp rm; linear_combination -h.D_sq

theorem Del_pos {r : ℝ} (hr : rp M a < r) : 0 < Del M a r := by
  rw [h.Del_factor]
  have := h.D_pos
  have h1 : rm M a < rp M a := by unfold rp rm; linarith
  exact mul_pos (by linarith) (by linarith)

/-- `2πT_R = √(M² − a²)/a`. -/
theorem two_pi_tR : 2 * Real.pi * tR M a = D M a / a := by
  have := h.spin
  unfold tR rp rm; field_simp; ring

/-- `2πT_L = M/a`. -/
theorem two_pi_tL : 2 * Real.pi * tL M a = M / a := by
  have := h.spin
  unfold tL rp rm; field_simp; ring

theorem ratio : tL M a / tR M a = M / D M a := by
  have h1 := h.two_pi_tR
  have h2 := h.two_pi_tL
  have := h.D_pos.ne'
  have := h.spin
  have hπ := Real.pi_pos.ne'
  have e : tL M a / tR M a = (2 * Real.pi * tL M a) / (2 * Real.pi * tR M a) := by
    rw [mul_div_mul_left _ _ (by positivity)]
  rw [e, h1, h2]; field_simp

end SubExtremal

/-! ## They are two instances of the triples of `Fields` -/

theorem cms1_eq (M a : ℝ) : cms1 M a = fam M a 0 (2 * Real.pi * tR M a) (2 * M * (tL M a / tR M a)) (1 / (2 * Real.pi * tR M a))
    (-(2 * a ^ 2 * (tL M a / tR M a))) (-(M * (1 / (2 * Real.pi * tR M a)))) 1 := by
  funext p k
  have e : -1 * (0 * p 0 + 2 * Real.pi * tR M a * p 2) = -(2 * Real.pi * tR M a * p 2) := by ring
  simp only [cms1, fam, e]
  fin_cases k <;> simp <;> ring_nf <;> simp

theorem cmsm_eq (M a : ℝ) : cmsm M a = fam M a 0 (2 * Real.pi * tR M a) (2 * M * (tL M a / tR M a)) (1 / (2 * Real.pi * tR M a))
    (-(2 * a ^ 2 * (tL M a / tR M a))) (-(M * (1 / (2 * Real.pi * tR M a)))) (-1) := by
  funext p k
  have e : -(-1) * (0 * p 0 + 2 * Real.pi * tR M a * p 2) = 2 * Real.pi * tR M a * p 2 := by ring
  simp only [cmsm, fam, e]
  fin_cases k <;> simp <;> ring_nf <;> simp

theorem cmsBar1_eq (M a : ℝ) : cmsBar1 M a = fam M a (-(1 / (2 * M))) (2 * Real.pi * tL M a) (-(2 * M)) 0 0 (-a) 1 := by
  funext p k
  have e : -1 * (-(1 / (2 * M)) * p 0 + 2 * Real.pi * tL M a * p 2) = -(2 * Real.pi * tL M a * p 2) + p 0 / (2 * M) := by ring
  simp only [cmsBar1, fam, e]
  fin_cases k <;> simp <;> ring_nf <;> simp

theorem cmsBarm_eq (M a : ℝ) : cmsBarm M a = fam M a (-(1 / (2 * M))) (2 * Real.pi * tL M a) (-(2 * M)) 0 0 (-a) (-1) := by
  funext p k
  have e : -(-1) * (-(1 / (2 * M)) * p 0 + 2 * Real.pi * tL M a * p 2) = 2 * Real.pi * tL M a * p 2 - p 0 / (2 * M) := by ring
  simp only [cmsBarm, fam, e]
  fin_cases k <;> simp <;> ring_nf <;> simp

theorem SubExtremal.cond (h : SubExtremal M a) :
    (0 * (2 * M * (tL M a / tR M a)) + 2 * Real.pi * tR M a * (1 / (2 * Real.pi * tR M a)) = 1 ∧
      0 * (-(2 * a ^ 2 * (tL M a / tR M a))) + 2 * Real.pi * tR M a * (-(M * (1 / (2 * Real.pi * tR M a)))) = -M) ∧
    (-(1 / (2 * M)) * (-(2 * M)) + 2 * Real.pi * tL M a * 0 = 1 ∧ -(1 / (2 * M)) * 0 + 2 * Real.pi * tL M a * (-a) = -M) := by
  have h1 : 2 * Real.pi * tR M a ≠ 0 := by rw [h.two_pi_tR]; exact div_ne_zero h.D_pos.ne' h.spin
  have h2 := h.mass.ne'
  have h3 := h.spin
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [zero_mul, zero_add, mul_one_div_cancel h1]
  · rw [zero_mul, zero_add, mul_neg, mul_left_comm, mul_one_div_cancel h1, mul_one]
  · field_simp; simp
  · rw [h.two_pi_tL]; field_simp; simp

/-! ## The brackets -/

/-- **The first triple closes into `sl(2, ℝ)`**: `[V₀, V₁] = −V₁`, `[V₀, V₋₁] = V₋₁`, `[V₋₁, V₁] = −2V₀` as vector fields. -/
theorem lieBr_cms (h : SubExtremal M a) (hp : p ∈ outside M a) :
    lieBr (cms0 M a) (cms1 M a) p = (-1 : ℝ) • cms1 M a p ∧ lieBr (cms0 M a) (cmsm M a) p = (1 : ℝ) • cmsm M a p ∧
      lieBr (cmsm M a) (cms1 M a) p = (-2 : ℝ) • cms0 M a p := by
  have hD := h.Del_pos hp
  obtain ⟨⟨h1, h2⟩, -⟩ := h.cond
  rw [cms1_eq, cmsm_eq]
  refine ⟨lieBr_famZero_fam hD h1, ?_, lieBr_fam_fam hD h1 h2⟩
  have := lieBr_famZero_fam (ε := -1) (v0 := -(2 * a ^ 2 * (tL M a / tR M a))) (v2 := -(M * (1 / (2 * Real.pi * tR M a)))) hD h1
  rwa [neg_neg] at this

/-- **The second triple closes into `sl(2, ℝ)`.** -/
theorem lieBr_cmsBar (h : SubExtremal M a) (hp : p ∈ outside M a) :
    lieBr (cmsBar0 M) (cmsBar1 M a) p = (-1 : ℝ) • cmsBar1 M a p ∧
      lieBr (cmsBar0 M) (cmsBarm M a) p = (1 : ℝ) • cmsBarm M a p ∧
      lieBr (cmsBarm M a) (cmsBar1 M a) p = (-2 : ℝ) • cmsBar0 M p := by
  have hD := h.Del_pos hp
  obtain ⟨-, h1, h2⟩ := h.cond
  rw [cmsBar1_eq, cmsBarm_eq]
  refine ⟨lieBr_famZero_fam hD h1, ?_, lieBr_fam_fam hD h1 h2⟩
  have := lieBr_famZero_fam (ε := -1) (v0 := 0) (v2 := -a) hD h1
  rwa [neg_neg] at this

theorem diffAt_cms (h : SubExtremal M a) (hp : p ∈ outside M a) :
    DiffAt (cms1 M a) p ∧ DiffAt (cms0 M a) p ∧ DiffAt (cmsm M a) p := by
  rw [cms1_eq, cmsm_eq]
  exact ⟨diffAt_fam (h.Del_pos hp), diffAt_famZero, diffAt_fam (h.Del_pos hp)⟩

theorem diffAt_cmsBar (h : SubExtremal M a) (hp : p ∈ outside M a) :
    DiffAt (cmsBar1 M a) p ∧ DiffAt (cmsBar0 M) p ∧ DiffAt (cmsBarm M a) p := by
  rw [cmsBar1_eq, cmsBarm_eq]
  exact ⟨diffAt_fam (h.Del_pos hp), diffAt_famZero, diffAt_fam (h.Del_pos hp)⟩

/-- **`[H₀, H₁] = −iH₁`, `[H₀, H₋₁] = iH₋₁`, `[H₋₁, H₁] = −2iH₀`** on functions that are `C²` at the point. -/
theorem cms_brackets (h : SubExtremal M a) (hp : p ∈ outside M a) (hΦ : ContDiffAt ℝ 2 Φ p) :
    opH (cms0 M a) (opH (cms1 M a) Φ) p - opH (cms1 M a) (opH (cms0 M a) Φ) p = -Complex.I * opH (cms1 M a) Φ p ∧
      opH (cms0 M a) (opH (cmsm M a) Φ) p - opH (cmsm M a) (opH (cms0 M a) Φ) p = Complex.I * opH (cmsm M a) Φ p ∧
      opH (cmsm M a) (opH (cms1 M a) Φ) p - opH (cms1 M a) (opH (cmsm M a) Φ) p = -2 * Complex.I * opH (cms0 M a) Φ p := by
  obtain ⟨d1, d0, dm⟩ := diffAt_cms h hp
  obtain ⟨b1, b2, b3⟩ := lieBr_cms h hp
  refine ⟨?_, ?_, ?_⟩
  · rw [opH_comm d0 d1 hΦ b1]; push_cast; ring
  · rw [opH_comm d0 dm hΦ b2]; push_cast; ring
  · rw [opH_comm dm d1 hΦ b3]; push_cast; ring

/-- **The same brackets for the barred triple.** -/
theorem cmsBar_brackets (h : SubExtremal M a) (hp : p ∈ outside M a) (hΦ : ContDiffAt ℝ 2 Φ p) :
    opH (cmsBar0 M) (opH (cmsBar1 M a) Φ) p - opH (cmsBar1 M a) (opH (cmsBar0 M) Φ) p = -Complex.I * opH (cmsBar1 M a) Φ p ∧
      opH (cmsBar0 M) (opH (cmsBarm M a) Φ) p - opH (cmsBarm M a) (opH (cmsBar0 M) Φ) p = Complex.I * opH (cmsBarm M a) Φ p ∧
      opH (cmsBarm M a) (opH (cmsBar1 M a) Φ) p - opH (cmsBar1 M a) (opH (cmsBarm M a) Φ) p =
        -2 * Complex.I * opH (cmsBar0 M) Φ p := by
  obtain ⟨d1, d0, dm⟩ := diffAt_cmsBar h hp
  obtain ⟨b1, b2, b3⟩ := lieBr_cmsBar h hp
  refine ⟨?_, ?_, ?_⟩
  · rw [opH_comm d0 d1 hΦ b1]; push_cast; ring
  · rw [opH_comm d0 dm hΦ b2]; push_cast; ring
  · rw [opH_comm dm d1 hΦ b3]; push_cast; ring

/-! ## The two triples commute -/

theorem lieBr_zero_fam {α β u0 u2 v0 v2 c0 c2 ε : ℝ} (h : 0 < Del M a (p 1)) (h1 : α * c0 + β * c2 = 0) :
    lieBr (famZero c0 c2) (fam M a α β u0 u2 v0 v2 ε) p = 0 := by
  funext k
  obtain ⟨-, d0, d1, d2⟩ := fam_partials (α := α) (β := β) (u0 := u0) (u2 := u2) (v0 := v0) (v2 := v2) (ε := ε) h k
  simp only [lieBr, Fin.sum_univ_three, partial_famZero, d0, d1, d2, Pi.zero_apply]
  simp only [famZero, cons_val_zero, cons_val_one, cons_val]
  linear_combination (-ε * fam M a α β u0 u2 v0 v2 ε p k) * h1

/-- Two fields of two families commute at `p` when `α·x' + β·y' = α'·x + β'·y = c` there and the four identities below hold, `x, y` and
`x', y'` being the numerators of their `∂_t` and `∂_φ` components. -/
theorem lieBr_fam_cross {α β u0 u2 v0 v2 α' β' u0' u2' v0' v2' ε ε' c : ℝ} (h : 0 < Del M a (p 1)) (hε : ε ^ 2 = 1)
    (hε' : ε' ^ 2 = 1) (hL : α * (u0' * p 1 + v0') + β * (u2' * p 1 + v2') = c) (hL' : α' * (u0 * p 1 + v0) + β' * (u2 * p 1 + v2) = c)
    (h1 : u0' * Del M a (p 1) - (u0' * p 1 + v0') * (p 1 - M) + c * (u0 * p 1 + v0) = 0)
    (h2 : u2' * Del M a (p 1) - (u2' * p 1 + v2') * (p 1 - M) + c * (u2 * p 1 + v2) = 0)
    (h3 : u0 * Del M a (p 1) - (u0 * p 1 + v0) * (p 1 - M) + c * (u0' * p 1 + v0') = 0)
    (h4 : u2 * Del M a (p 1) - (u2 * p 1 + v2) * (p 1 - M) + c * (u2' * p 1 + v2') = 0) :
    lieBr (fam M a α β u0 u2 v0 v2 ε) (fam M a α' β' u0' u2' v0' v2' ε') p = 0 := by
  have hs := Real.sqrt_pos.2 h
  have hss : √(Del M a (p 1)) ^ 2 = Del M a (p 1) := Real.sq_sqrt h.le
  funext k
  obtain ⟨-, d0, d1, d2⟩ := fam_partials (α := α) (β := β) (u0 := u0) (u2 := u2) (v0 := v0) (v2 := v2) (ε := ε) h k
  obtain ⟨-, e0, e1, e2⟩ := fam_partials (α := α') (β := β') (u0 := u0') (u2 := u2') (v0 := v0') (v2 := v2') (ε := ε') h k
  simp only [lieBr, Fin.sum_univ_three, d0, d1, d2, e0, e1, e2, Pi.zero_apply]
  simp only [fam, famD, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, cons_val]
  rw [← hss] at h1 h2 h3 h4
  generalize Real.exp (-ε * (α * p 0 + β * p 2)) = E at *
  generalize Real.exp (-ε' * (α' * p 0 + β' * p 2)) = F at *
  generalize √(Del M a (p 1)) = s at *
  generalize p 1 = r at *
  fin_cases k <;> simp <;> field_simp
  · linear_combination (E * F) * (ε * h1 - ε' * h3 - ε' * (u0' * r + v0') * hL' + ε * (u0 * r + v0) * hL)
  · linear_combination (E * F) * (ε ^ 2 * hL - ε' ^ 2 * hL' + c * hε - c * hε')
  · linear_combination (E * F) * (ε * h2 - ε' * h4 - ε' * (u2' * r + v2') * hL' + ε * (u2 * r + v2) * hL)

/-- **The two triples commute**: the nine brackets of a field of the first with a field of the second vanish. -/
theorem lieBr_cms_cmsBar (h : SubExtremal M a) (hp : p ∈ outside M a) :
    ∀ V ∈ ({cms1 M a, cms0 M a, cmsm M a} : Set (Coord 3 → Coord 3)),
      ∀ W ∈ ({cmsBar1 M a, cmsBar0 M, cmsBarm M a} : Set (Coord 3 → Coord 3)), lieBr V W p = 0 := by
  have hD := h.Del_pos hp
  have hDne := h.D_pos.ne'
  have hMne := h.mass.ne'
  have hane := h.spin
  have hsq := h.D_sq
  have e1 : 1 / (2 * Real.pi * tR M a) = a / D M a := by rw [h.two_pi_tR, one_div_div]
  have anti : ∀ V W : Coord 3 → Coord 3, lieBr V W p = 0 → lieBr W V p = 0 := by
    intro V W h0
    funext k
    have := congrFun h0 k
    simp only [lieBr, Fin.sum_univ_three, Pi.zero_apply] at this ⊢
    linarith
  have cr : ∀ ε ε' : ℝ, ε ^ 2 = 1 → ε' ^ 2 = 1 →
      lieBr (fam M a 0 (2 * Real.pi * tR M a) (2 * M * (tL M a / tR M a)) (1 / (2 * Real.pi * tR M a))
        (-(2 * a ^ 2 * (tL M a / tR M a))) (-(M * (1 / (2 * Real.pi * tR M a)))) ε)
        (fam M a (-(1 / (2 * M))) (2 * Real.pi * tL M a) (-(2 * M)) 0 0 (-a) ε') p = 0 := by
    intro ε ε' hε hε'
    have hDel : Del M a (p 1) = p 1 ^ 2 - 2 * M * p 1 + a ^ 2 := rfl
    refine lieBr_fam_cross (c := -D M a) hD hε hε' ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [e1, h.ratio, h.two_pi_tR, h.two_pi_tL, hDel] <;> generalize D M a = d at * <;> field_simp
    · ring
    · linear_combination (-1 : ℝ) * hsq
    · ring
    · ring
    · linear_combination (2 * M * p 1) * hsq
    · linear_combination (-1 : ℝ) * hsq
  have z1 : ∀ ε : ℝ, lieBr (famZero (2 * M * (tL M a / tR M a)) (1 / (2 * Real.pi * tR M a)))
      (fam M a (-(1 / (2 * M))) (2 * Real.pi * tL M a) (-(2 * M)) 0 0 (-a) ε) p = 0 := fun ε => by
    refine lieBr_zero_fam hD ?_
    rw [e1, h.ratio, h.two_pi_tL]; field_simp; ring
  have z2 : ∀ ε : ℝ, lieBr (famZero (-(2 * M)) 0) (fam M a 0 (2 * Real.pi * tR M a) (2 * M * (tL M a / tR M a))
      (1 / (2 * Real.pi * tR M a)) (-(2 * a ^ 2 * (tL M a / tR M a))) (-(M * (1 / (2 * Real.pi * tR M a)))) ε) p = 0 := fun ε =>
    lieBr_zero_fam hD (by ring)
  have o1 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have o2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have z0 : lieBr (cms0 M a) (cmsBar0 M) p = 0 := by
    funext k
    simp only [lieBr, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [show coordPartial i (fun q => cmsBar0 M q k) p = 0 from coordPartial_const _ _ _,
      show coordPartial i (fun q => cms0 M a q k) p = 0 from coordPartial_const _ _ _]
    ring
  rw [cms1_eq, cmsm_eq, cmsBar1_eq, cmsBarm_eq]
  rintro V (rfl | rfl | rfl) W (rfl | rfl | rfl)
  · exact cr _ _ o1 o1
  · exact anti _ _ (z2 _)
  · exact cr _ _ o1 o2
  · exact z1 _
  · exact z0
  · exact z1 _
  · exact cr _ _ o2 o1
  · exact anti _ _ (z2 _)
  · exact cr _ _ o2 o2

/-- **The operators of the two triples commute** on functions that are `C²` at the point. -/
theorem cms_commute (h : SubExtremal M a) (hp : p ∈ outside M a) (hΦ : ContDiffAt ℝ 2 Φ p) :
    ∀ V ∈ ({cms1 M a, cms0 M a, cmsm M a} : Set (Coord 3 → Coord 3)),
      ∀ W ∈ ({cmsBar1 M a, cmsBar0 M, cmsBarm M a} : Set (Coord 3 → Coord 3)), opH V (opH W Φ) p = opH W (opH V Φ) p := by
  intro V hV W hW
  obtain ⟨d1, d0, dm⟩ := diffAt_cms h hp
  obtain ⟨b1, b0, bm⟩ := diffAt_cmsBar h hp
  have dV : DiffAt V p := by rcases hV with rfl | rfl | rfl <;> assumption
  have dW : DiffAt W p := by rcases hW with rfl | rfl | rfl <;> assumption
  have := opH_comm (Z := 0) (c := 0) dV dW hΦ (by rw [lieBr_cms_cmsBar h hp V hV W hW]; simp)
  rw [Complex.ofReal_zero, mul_zero, zero_mul] at this
  exact sub_eq_zero.1 this

/-! ## The near-region operator -/

/-- The horizon generator `2Mρ ∂_t + a ∂_φ` for the horizon `r = ρ`. -/
def horizonV (M a ρ : ℝ) : Coord 3 → Coord 3 := fun _ => ![2 * M * ρ, 0, a]

/-- The near-region operator
`∂_r(Δ ∂_rΦ) − (2Mr₊∂_t + a∂_φ)²Φ/((r − r₊)(r₊ − r₋)) + (2Mr₋∂_t + a∂_φ)²Φ/((r − r₋)(r₊ − r₋))`. -/
def nearOp (M a : ℝ) (Φ : Coord 3 → ℂ) (p : Coord 3) : ℂ :=
  coordPartial 1 (fun q => (Del M a (q 1) : ℂ) * coordPartial 1 Φ q) p
    - act (horizonV M a (rp M a)) (act (horizonV M a (rp M a)) Φ) p / (((p 1 - rp M a) * (rp M a - rm M a) : ℝ) : ℂ)
    + act (horizonV M a (rm M a)) (act (horizonV M a (rm M a)) Φ) p / (((p 1 - rm M a) * (rp M a - rm M a) : ℝ) : ℂ)

theorem act_horizonV (ρ : ℝ) (hΦ : ContDiffAt ℝ 2 Φ p) : act (horizonV M a ρ) (act (horizonV M a ρ) Φ) p =
    ((2 * M * ρ) ^ 2 : ℝ) * coordPartial 0 (coordPartial 0 Φ) p + ((2 * (2 * M * ρ * a) : ℝ) : ℂ) * coordPartial 0 (coordPartial 2 Φ) p +
      ((a ^ 2 : ℝ) : ℂ) * coordPartial 2 (coordPartial 2 Φ) p := by
  have hd : DiffAt (horizonV M a ρ) p := fun _ => differentiableAt_const _
  have hz : ∀ i k, coordPartial i (fun q => horizonV M a ρ q k) p = 0 := fun i k => coordPartial_const _ _ _
  rw [act_act hd hΦ]
  simp only [hz, Fin.sum_univ_three, horizonV, cons_val_zero, cons_val_one, cons_val]
  rw [coordPartial_comm hΦ 2 0]
  push_cast
  ring

theorem partial_Del_mul (hΦ : ContDiffAt ℝ 2 Φ p) : coordPartial 1 (fun q => (Del M a (q 1) : ℂ) * coordPartial 1 Φ q) p =
    (Del M a (p 1) : ℂ) * coordPartial 1 (coordPartial 1 Φ) p + ((2 * p 1 - 2 * M : ℝ) : ℂ) * coordPartial 1 Φ p := by
  have hd : HasDerivAt (fun x : ℝ => (Del M a x : ℂ)) ((2 * p 1 - 2 * M : ℝ) : ℂ) (p 1) := (hasDerivAt_Del M a (p 1)).ofReal_comp
  rw [coordPartial_mulC (differentiableAt_coord (f := fun x : ℝ => (Del M a x : ℂ)) 1 hd.differentiableAt)
    (differentiableAt_coordPartial hΦ 1), coordPartial_coord_fun (fun x : ℝ => (Del M a x : ℂ)) 1 1 p, hd.deriv]
  simp
  ring

/-- A triple whose coefficients agree with the horizon generators has the near-region operator as its Casimir. -/
theorem cas_eq_nearOp {α β u0 u2 v0 v2 : ℝ} (h : 0 < Del M a (p 1)) (h1 : α * u0 + β * u2 = 1) (h2 : α * v0 + β * v2 = -M)
    (hΦ : ContDiffAt ℝ 2 Φ p)
    (c0 : u0 ^ 2 - (u0 * p 1 + v0) ^ 2 / Del M a (p 1) = -((2 * M * rp M a) ^ 2 / ((p 1 - rp M a) * (rp M a - rm M a))) +
      (2 * M * rm M a) ^ 2 / ((p 1 - rm M a) * (rp M a - rm M a)))
    (c1 : 2 * (u0 * u2 - (u0 * p 1 + v0) * (u2 * p 1 + v2) / Del M a (p 1)) =
      -(2 * (2 * M * rp M a * a) / ((p 1 - rp M a) * (rp M a - rm M a))) +
      2 * (2 * M * rm M a * a) / ((p 1 - rm M a) * (rp M a - rm M a)))
    (c2 : u2 ^ 2 - (u2 * p 1 + v2) ^ 2 / Del M a (p 1) = -(a ^ 2 / ((p 1 - rp M a) * (rp M a - rm M a))) +
      a ^ 2 / ((p 1 - rm M a) * (rp M a - rm M a))) :
    cas (fam M a α β u0 u2 v0 v2 1) (famZero u0 u2) (fam M a α β u0 u2 v0 v2 (-1)) Φ p = nearOp M a Φ p := by
  rw [cas_fam h h1 h2 hΦ, c0, c1, c2, nearOp, partial_Del_mul hΦ, act_horizonV _ hΦ, act_horizonV _ hΦ]
  push_cast
  ring

theorem SubExtremal.near_vars (h : SubExtremal M a) (hp : p ∈ outside M a) :
    a ^ 2 = M ^ 2 - D M a ^ 2 ∧ p 1 - rp M a ≠ 0 ∧ p 1 - rm M a ≠ 0 ∧ rp M a - rm M a ≠ 0 := by
  have hD := h.D_pos
  have hp' : rp M a < p 1 := hp
  have h1 : rp M a - rm M a = 2 * D M a := by unfold rp rm; ring
  refine ⟨by linarith [h.D_sq], (sub_pos.2 hp').ne', ?_, by rw [h1]; positivity⟩
  have : 0 < p 1 - rm M a := by linarith
  exact this.ne'

/-- **The Casimir of the first triple is the near-region operator.** -/
theorem cas_cms_eq_nearOp (h : SubExtremal M a) (hp : p ∈ outside M a) (hΦ : ContDiffAt ℝ 2 Φ p) :
    cas (cms1 M a) (cms0 M a) (cmsm M a) Φ p = nearOp M a Φ p := by
  obtain ⟨⟨h1, h2⟩, -⟩ := h.cond
  obtain ⟨ha2, n1, n2, n3⟩ := h.near_vars hp
  have hDne := h.D_pos.ne'
  have e1 : 1 / (2 * Real.pi * tR M a) = a / D M a := by rw [h.two_pi_tR, one_div_div]
  rw [cms1_eq, cmsm_eq]
  refine cas_eq_nearOp (h.Del_pos hp) h1 h2 hΦ ?_ ?_ ?_ <;> rw [h.Del_factor] <;> simp only [e1, h.ratio] <;>
    unfold rp rm at * <;> generalize D M a = d at * <;> generalize p 1 = r at * <;> field_simp <;> (try rw [ha2]) <;> ring

/-- **The Casimir of the second triple is the same operator.** -/
theorem cas_cmsBar_eq_nearOp (h : SubExtremal M a) (hp : p ∈ outside M a) (hΦ : ContDiffAt ℝ 2 Φ p) :
    cas (cmsBar1 M a) (cmsBar0 M) (cmsBarm M a) Φ p = nearOp M a Φ p := by
  obtain ⟨-, h1, h2⟩ := h.cond
  obtain ⟨ha2, n1, n2, n3⟩ := h.near_vars hp
  have hDne := h.D_pos.ne'
  rw [cmsBar1_eq, cmsBarm_eq]
  refine cas_eq_nearOp (h.Del_pos hp) h1 h2 hΦ ?_ ?_ ?_ <;> rw [h.Del_factor] <;>
    unfold rp rm at * <;> generalize D M a = d at * <;> generalize p 1 = r at * <;> field_simp <;> ring

/-! ## On modes: the radial operator of the Kerr wave equation -/

/-- The mode `e^{−iwt} e^{imφ} R(r)`. -/
def mode3 (w m : ℂ) (R : ℝ → ℂ) (p : Coord 3) : ℂ :=
  Complex.exp (-Complex.I * w * p 0) * Complex.exp (Complex.I * m * p 2) * R (p 1)

/-- The near-region radial operator
`d/dr(Δ R') + ((2Mr₊w − am)²/((r − r₊)(r₊ − r₋)) − (2Mr₋w − am)²/((r − r₋)(r₊ − r₋))) R`. -/
def nearRadialOp (M a : ℝ) (w m : ℂ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  deriv (fun x : ℝ => (Del M a x : ℂ) * deriv R x) r +
    ((2 * M * rp M a * w - a * m) ^ 2 / (((r - rp M a) * (rp M a - rm M a) : ℝ) : ℂ) -
      (2 * M * rm M a * w - a * m) ^ 2 / (((r - rm M a) * (rp M a - rm M a) : ℝ) : ℂ)) * R r

/-- **What the near region drops**: `radialOp = nearRadialOp + (r² + 2M(r + 2M)) w² + (a²w² − 2amw)`. The bracket is constant and is
absorbed in the separation constant; the function `(r² + 2M(r + 2M)) w²` is the term dropped. -/
theorem radialOp_eq_near (h : SubExtremal M a) (w m : ℂ) (R : ℝ → ℂ) {r : ℝ} (hr : rp M a < r) :
    radialOp M a w m R r = nearRadialOp M a w m R r +
      (((r : ℂ) ^ 2 + 2 * M * (r + 2 * M)) * w ^ 2 + ((a : ℂ) ^ 2 * w ^ 2 - 2 * a * m * w)) * R r := by
  obtain ⟨ha2, n1, n2, n3⟩ := h.near_vars (p := ![0, r, 0]) hr
  have n1' : (r : ℂ) - rp M a ≠ 0 := by exact_mod_cast n1
  have n2' : (r : ℂ) - rm M a ≠ 0 := by exact_mod_cast n2
  have n3' : (rp M a : ℂ) - rm M a ≠ 0 := by exact_mod_cast n3
  have ha2' : (a : ℂ) ^ 2 = M ^ 2 - (D M a : ℂ) ^ 2 := by exact_mod_cast ha2
  have key : (((r : ℂ) ^ 2 + (a : ℂ) ^ 2) * w - a * m) ^ 2 / (Del M a r : ℂ) =
      (2 * M * rp M a * w - a * m) ^ 2 / (((r - rp M a) * (rp M a - rm M a) : ℝ) : ℂ) -
      (2 * M * rm M a * w - a * m) ^ 2 / (((r - rm M a) * (rp M a - rm M a) : ℝ) : ℂ) +
      (((r : ℂ) ^ 2 + 2 * M * (r + 2 * M)) * w ^ 2 + ((a : ℂ) ^ 2 * w ^ 2 - 2 * a * m * w)) := by
    rw [h.Del_factor]
    unfold rp rm at *
    push_cast at *
    generalize (D M a : ℂ) = d at *
    rw [div_sub_div _ _ (mul_ne_zero n1' n3') (mul_ne_zero n2' n3'), div_add' _ _ _ (mul_ne_zero (mul_ne_zero n1' n3')
      (mul_ne_zero n2' n3')), div_eq_div_iff (mul_ne_zero n2' n1') (mul_ne_zero (mul_ne_zero n1' n3') (mul_ne_zero n2' n3'))]
    have e : ∀ X : ℂ, ((r : ℂ) ^ 2 + (a : ℂ) ^ 2) * w - X = ((r : ℂ) ^ 2 + (M ^ 2 - d ^ 2)) * w - X := by intro X; rw [ha2']
    rw [e, ha2']
    ring
  rw [radialOp, nearRadialOp, key]
  ring

/-- **The dropped term is small in the near region**: if `|w| r ≤ ε` and `|w| M ≤ ε` it has modulus at most `7ε²`. -/
theorem dropped_le {w : ℂ} {r ε : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M) (h1 : ‖w‖ * r ≤ ε) (h2 : ‖w‖ * M ≤ ε) :
    ‖((r : ℂ) ^ 2 + 2 * M * (r + 2 * M)) * w ^ 2‖ ≤ 7 * ε ^ 2 := by
  have e : ((r : ℂ) ^ 2 + 2 * M * (r + 2 * M)) = ((r ^ 2 + 2 * M * (r + 2 * M) : ℝ) : ℂ) := by push_cast; ring
  rw [e, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h3 : 0 ≤ ‖w‖ * r := by positivity
  have h4 : 0 ≤ ‖w‖ * M := by positivity
  have h5 := mul_le_mul h1 h1 h3 (h3.trans h1)
  have h6 := mul_le_mul h2 h2 h4 (h4.trans h2)
  have h7 := mul_le_mul h1 h2 h4 (h3.trans h1)
  nlinarith

variable {w m : ℂ} {R : ℝ → ℂ}

theorem coordPartial_mode3 (hR : DifferentiableAt ℝ R (p 1)) :
    DifferentiableAt ℝ (mode3 w m R) p ∧ coordPartial 0 (mode3 w m R) p = -Complex.I * w * mode3 w m R p ∧
      coordPartial 1 (mode3 w m R) p = mode3 w m (deriv R) p ∧
      coordPartial 2 (mode3 w m R) p = Complex.I * m * mode3 w m R p := by
  have h0 : DifferentiableAt ℝ (fun q : Coord 3 => Complex.exp (-Complex.I * w * q 0)) p :=
    differentiableAt_coord (f := fun x : ℝ => Complex.exp (-Complex.I * w * x)) 0 (hasDerivAt_cexp_mul _ _).differentiableAt
  have h2 : DifferentiableAt ℝ (fun q : Coord 3 => Complex.exp (Complex.I * m * q 2)) p :=
    differentiableAt_coord (f := fun x : ℝ => Complex.exp (Complex.I * m * x)) 2 (hasDerivAt_cexp_mul _ _).differentiableAt
  have hR' := differentiableAt_coord (p := p) 1 hR
  have key : ∀ i, coordPartial i (mode3 w m R) p =
      ((if i = 0 then -Complex.I * w * Complex.exp (-Complex.I * w * p 0) else 0) * Complex.exp (Complex.I * m * p 2) +
        Complex.exp (-Complex.I * w * p 0) * (if i = 2 then Complex.I * m * Complex.exp (Complex.I * m * p 2) else 0)) * R (p 1) +
      Complex.exp (-Complex.I * w * p 0) * Complex.exp (Complex.I * m * p 2) * (if i = 1 then deriv R (p 1) else 0) := by
    intro i
    unfold mode3
    rw [coordPartial_mulC (h0.fun_mul h2) hR', coordPartial_mulC h0 h2,
      coordPartial_coord_fun (fun x : ℝ => Complex.exp (-Complex.I * w * x)) i 0 p,
      coordPartial_coord_fun (fun x : ℝ => Complex.exp (Complex.I * m * x)) i 2 p,
      coordPartial_coord_fun R i 1 p, (hasDerivAt_cexp_mul _ _).deriv, (hasDerivAt_cexp_mul _ _).deriv]
  refine ⟨(h0.fun_mul h2).fun_mul hR', ?_, ?_, ?_⟩ <;> rw [key] <;> simp [mode3] <;> ring

theorem contDiffAt_mode3 (hR : ContDiffAt ℝ 2 R (p 1)) : ContDiffAt ℝ 2 (mode3 w m R) p :=
  ((contDiffAt_coord (f := fun x : ℝ => Complex.exp (-Complex.I * w * x)) 0 (contDiffAt_cexp_mul _ _)).mul
    (contDiffAt_coord (f := fun x : ℝ => Complex.exp (Complex.I * m * x)) 2 (contDiffAt_cexp_mul _ _))).mul
    (contDiffAt_coord 1 hR)

/-- **On a mode the near-region operator is the near-region radial operator.** -/
theorem nearOp_mode3 (hR : ContDiffAt ℝ 2 R (p 1)) : nearOp M a (mode3 w m R) p = mode3 w m (nearRadialOp M a w m R) p := by
  have dR := hR.differentiableAt (by norm_num)
  have ev : ∀ᶠ q : Coord 3 in 𝓝 p, DifferentiableAt ℝ R (q 1) :=
    (continuous_apply (1 : Fin 3)).continuousAt.eventually
      ((hR.eventually (by simp)).mono fun _ hq => hq.differentiableAt (by norm_num))
  obtain ⟨dM, m0, m1, m2⟩ := coordPartial_mode3 (w := w) (m := m) dR
  have e0 : coordPartial 0 (mode3 w m R) =ᶠ[𝓝 p] fun q => -Complex.I * w * mode3 w m R q :=
    ev.mono fun q hq => (coordPartial_mode3 hq).2.1
  have e1 : coordPartial 1 (mode3 w m R) =ᶠ[𝓝 p] mode3 w m (deriv R) := ev.mono fun q hq => (coordPartial_mode3 hq).2.2.1
  have e2 : coordPartial 2 (mode3 w m R) =ᶠ[𝓝 p] fun q => Complex.I * m * mode3 w m R q :=
    ev.mono fun q hq => (coordPartial_mode3 hq).2.2.2
  have hΦ := contDiffAt_mode3 (w := w) (m := m) hR
  rw [nearOp, partial_Del_mul hΦ, act_horizonV _ hΦ, act_horizonV _ hΦ, coordPartial_congr e0, coordPartial_congr e1,
    coordPartial_congr e2, coordPartial_congr e2, coordPartial_const_mulC _ dM, coordPartial_const_mulC _ dM,
    coordPartial_const_mulC _ dM, (coordPartial_mode3 (differentiableAt_deriv hR)).2.2.1, m0, m1, m2]
  simp only [mode3, nearRadialOp, deriv_Del_mul M a hR]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

end RH.GravityLaw.KerrWave
