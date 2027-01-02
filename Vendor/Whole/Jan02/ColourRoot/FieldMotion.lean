import Vendor.Whole.Jan02.ColourRoot.Classical

/-!
# The field's own equations in a closed universe

`yangMills_colour_iff`: for `A = Σ φ_i(t) σ^i T_i` on the closed universe with the sides `X_i = e^(2b_i)`, the Yang–Mills equations are
`π_i' = X_j B_j φ_k + X_k B_k φ_j − X_i B_i`, `π_i = φ_i'/X_i`, `B_i = φ_i − φ_j φ_k`.
`field_hamilton`: they are the motion of the energy `½ Σ X_i (π_i² + B_i²)`, the one in the constraint of `einstein_colour_iff`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ColourRoot

open Filter Topology
open RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.BianchiNine RH.MatterFlow
open RH.GaugeUniverse (Triplet strength raised IsYangMillsOn)
open Real (exp sin cos)
open scoped Matrix

/-! ## 1. The field with its indices raised -/

/-- The field of the colour `i` with its indices raised, as a density, in the coordinates: `P` the electric and `B` the magnetic part. -/
def tabA (i : Fin 3) (P B : ℝ → ℝ) (μ ν : Fin 4) : Coord 4 → ℝ := match i with
  | 0 => match μ, ν with
    | 0, 1 => fun q => P (q 0) * sin (q 1) * cos (q 3)
    | 0, 2 => fun q => P (q 0) * (fun _ => 1) (q 1) * sin (q 3)
    | 0, 3 => fun q => (fun t => -P t) (q 0) * cos (q 1) * sin (q 3)
    | 1, 0 => fun q => (fun t => -P t) (q 0) * sin (q 1) * cos (q 3)
    | 2, 0 => fun q => (fun t => -P t) (q 0) * (fun _ => 1) (q 1) * sin (q 3)
    | 3, 0 => fun q => P (q 0) * cos (q 1) * sin (q 3)
    | 1, 3 => fun q => B (q 0) * sin (q 1) * sin (q 3)
    | 3, 1 => fun q => (fun t => -B t) (q 0) * sin (q 1) * sin (q 3)
    | 2, 3 => fun q => (fun t => -B t) (q 0) * (fun _ => 1) (q 1) * cos (q 3)
    | 3, 2 => fun q => B (q 0) * (fun _ => 1) (q 1) * cos (q 3)
    | _, _ => fun _ => 0
  | 1 => match μ, ν with
    | 0, 1 => fun q => (fun t => -P t) (q 0) * sin (q 1) * sin (q 3)
    | 0, 2 => fun q => P (q 0) * (fun _ => 1) (q 1) * cos (q 3)
    | 0, 3 => fun q => (fun t => -P t) (q 0) * cos (q 1) * cos (q 3)
    | 1, 0 => fun q => P (q 0) * sin (q 1) * sin (q 3)
    | 2, 0 => fun q => (fun t => -P t) (q 0) * (fun _ => 1) (q 1) * cos (q 3)
    | 3, 0 => fun q => P (q 0) * cos (q 1) * cos (q 3)
    | 1, 3 => fun q => B (q 0) * sin (q 1) * cos (q 3)
    | 3, 1 => fun q => (fun t => -B t) (q 0) * sin (q 1) * cos (q 3)
    | 2, 3 => fun q => B (q 0) * (fun _ => 1) (q 1) * sin (q 3)
    | 3, 2 => fun q => (fun t => -B t) (q 0) * (fun _ => 1) (q 1) * sin (q 3)
    | _, _ => fun _ => 0
  | 2 => match μ, ν with
    | 0, 3 => fun q => P (q 0) * sin (q 1) * (fun _ => 1) (q 3)
    | 3, 0 => fun q => (fun t => -P t) (q 0) * sin (q 1) * (fun _ => 1) (q 3)
    | 1, 2 => fun q => (fun t => -B t) (q 0) * (fun _ => 1) (q 1) * (fun _ => 1) (q 3)
    | 2, 1 => fun q => B (q 0) * (fun _ => 1) (q 1) * (fun _ => 1) (q 3)
    | 1, 3 => fun q => B (q 0) * cos (q 1) * (fun _ => 1) (q 3)
    | 3, 1 => fun q => (fun t => -B t) (q 0) * cos (q 1) * (fun _ => 1) (q 3)
    | _, _ => fun _ => 0

theorem tabA_eq (i : Fin 3) (P B : ℝ → ℝ) {q : Coord 4} (hs : sin (q 1) ≠ 0) (μ ν : Fin 4) :
    tabA i P B μ ν q = sin (q 1) * (frameVec q * bx i (P (q 0)) (B (q 0)) * (frameVec q)ᵀ) μ ν := by
  have t := Real.sin_sq_add_cos_sq (q 3)
  fin_cases i <;> fin_cases μ <;> fin_cases ν <;> simp [tabA, frameVec, bx, Matrix.mul_apply, Fin.sum_univ_four] <;> (try field_simp) <;> (try grind)

/-- The direction of the side `i`, times `sin θ`. -/
def dirA (i : Fin 3) (x : Coord 4) : Fin 4 → ℝ :=
  ![![0, sin (x 1) * cos (x 3), sin (x 3), -(cos (x 1) * sin (x 3))], ![0, -(sin (x 1) * sin (x 3)), cos (x 3), -(cos (x 1) * cos (x 3))], ![0, 0, 0, sin (x 1)]] i

/-- **The divergence of the field** is `(P' − B)` times the direction of its side. -/
theorem div_tabA (i : Fin 3) {P B : ℝ → ℝ} {x : Coord 4} (hP : DifferentiableAt ℝ P (x 0)) (hB : DifferentiableAt ℝ B (x 0)) (ν : Fin 4) :
    ∑ μ, coordPartial μ (tabA i P B μ ν) x = (deriv P (x 0) - B (x 0)) * dirA i x ν := by
  have hs : ∀ t, DifferentiableAt ℝ sin t := fun t => Real.differentiableAt_sin
  have hc : ∀ t, DifferentiableAt ℝ cos t := fun t => Real.differentiableAt_cos
  have h1 : ∀ t, DifferentiableAt ℝ (fun _ : ℝ => (1 : ℝ)) t := fun t => differentiableAt_const _
  have hP' : DifferentiableAt ℝ (fun t => -P t) (x 0) := hP.fun_neg
  have hB' : DifferentiableAt ℝ (fun t => -B t) (x 0) := hB.fun_neg
  have dP : deriv (fun t => -P t) (x 0) = -deriv P (x 0) := deriv.fun_neg
  have dB : deriv (fun t => -B t) (x 0) = -deriv B (x 0) := deriv.fun_neg
  have z : ∀ l, coordPartial l (fun _ : Coord 4 => (0 : ℝ)) x = 0 := fun l => coordPartial_const _ _ _
  have three : ∀ {T U V : ℝ → ℝ}, DifferentiableAt ℝ T (x 0) → (∀ t, DifferentiableAt ℝ U t) → (∀ t, DifferentiableAt ℝ V t) → ∀ l : Fin 4,
      coordPartial l (fun q : Coord 4 => T (q 0) * U (q 1) * V (q 3)) x = (if l = 0 then deriv T (x 0) else 0) * U (x 1) * V (x 3) +
        T (x 0) * (if l = 1 then deriv U (x 1) else 0) * V (x 3) + T (x 0) * U (x 1) * (if l = 3 then deriv V (x 3) else 0) := fun hT hU hV l => pd_three hT (hU _) (hV _) l
  rw [Fin.sum_univ_four]
  fin_cases i <;> fin_cases ν <;> simp only [tabA, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    (simp only [z, three hP hs hc, three hP hc hs, three hP hs hs, three hP hc hc, three hP h1 hs, three hP h1 hc, three hP hs h1, three hP' hs hc, three hP' hc hs,
      three hP' hs hs, three hP' hc hc, three hP' h1 hs, three hP' h1 hc, three hP' hs h1, three hB hs hs, three hB hs hc, three hB h1 hs, three hB h1 hc, three hB h1 h1,
      three hB hc h1, three hB' hs hs, three hB' hs hc, three hB' h1 hs, three hB' h1 hc, three hB' h1 h1, three hB' hc h1, dP, dB]) <;>
    simp [dirA, Real.deriv_sin, Real.deriv_cos] <;> (try ring)

/-- What the colours do to each other. -/
theorem cross_tabA (i : Fin 3) (φ : Fin 3 → ℝ → ℝ) (P B : Fin 3 → ℝ → ℝ) (x : Coord 4) (ν : Fin 4) :
    ∑ μ, GaugeUniverse.cross (fun a => alongAll φ a μ x) (fun a => tabA a (P a) (B a) μ ν x) i =
      (φ (i + 1) (x 0) * B (i + 2) (x 0) + φ (i + 2) (x 0) * B (i + 1) (x 0)) * dirA i x ν := by
  have t := Real.sin_sq_add_cos_sq (x 3)
  rw [Fin.sum_univ_four]
  fin_cases i <;> fin_cases ν <;>
    simp [GaugeUniverse.cross, alongAll, tabA, dirA, coframe, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl] <;> grind

theorem bx_scale (D : Fin 4 → ℝ) (hD : ∀ a, D a ≠ 0) (i : Fin 3) (E B : ℝ) :
    Matrix.diagonal (fun a => (D a)⁻¹) * bx i E B * Matrix.diagonal (fun a => (D a)⁻¹) = bx i (E / (D 0 * D i.succ)) (B / (D (i + 1).succ * D (i + 2).succ)) := by
  have h0 := hD 0
  have h1 := hD 1
  have h2 := hD 2
  have h3 := hD 3
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have e1 : (Fin.succ (0 : Fin 3)) = (1 : Fin 4) := rfl
  have e2 : (Fin.succ (1 : Fin 3)) = (2 : Fin 4) := rfl
  have e3 : (Fin.succ (2 : Fin 3)) = (3 : Fin 4) := rfl
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [bx, e1, e2, e3, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] <;> field_simp

/-- **The raised field on the closed universe**: `−π_i` and `X_i B_i`, up to the sign of `sin θ`. -/
theorem raised_all {b φ : Fin 3 → ℝ → ℝ} {q : Coord 4} (hs : sin (q 1) ≠ 0) (h : ∀ i, DifferentiableAt ℝ (φ i) (q 0)) (i : Fin 3) (μ ν : Fin 4) :
    raised (mixmasterMetric b) (alongAll φ) i μ ν q = |sin (q 1)| / sin (q 1) * tabA i (fun t => -fluxA b φ i t) (fun t => exp (2 * b i t) * magA φ i t) μ ν q := by
  set D := gw b (q 0) with hDdef
  have hD := gw_ne b (q 0)
  have hg := metric_fr b q
  have hdet : √|(mixmasterMetric b q).det| = |sin (q 1)| * √|D 0 * D 1 * D 2 * D 3| := by rw [hg, det_fr, abs_mul, Real.sqrt_mul (abs_nonneg _), abs_pow, Real.sqrt_sq (abs_nonneg _)]
  set M := bx i (deriv (φ i) (q 0)) (magA φ i (q 0)) with hM
  have e2 : ∑ α, ∑ β, inverseMetric (mixmasterMetric b) q μ α * inverseMetric (mixmasterMetric b) q ν β * strength (alongAll φ) i α β q =
      ((fr D q)⁻¹ * ((coframe q)ᵀ * M * coframe q) * ((fr D q)⁻¹)ᵀ) μ ν := by
    have e1 : ∀ α β, strength (alongAll φ) i α β q = ((coframe q)ᵀ * M * coframe q) α β := fun α β => strength_all h i α β
    simp only [e1, inverseMetric, hg]
    generalize (coframe q)ᵀ * M * coframe q = F
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have c1 := coframe_mul_frameVec hs
  have c2 : (frameVec q)ᵀ * (coframe q)ᵀ = 1 := by rw [← Matrix.transpose_mul, c1, Matrix.transpose_one]
  have e4 : (fr D q)⁻¹ * ((coframe q)ᵀ * M * coframe q) * ((fr D q)⁻¹)ᵀ =
      frameVec q * bx i (deriv (φ i) (q 0) / (D 0 * D i.succ)) (magA φ i (q 0) / (D (i + 1).succ * D (i + 2).succ)) * (frameVec q)ᵀ := by
    rw [← bx_scale D hD, inv_fr hs hD]
    calc _ = frameVec q * Matrix.diagonal (fun a => (D a)⁻¹) * ((frameVec q)ᵀ * (coframe q)ᵀ) * M * (coframe q * frameVec q) * Matrix.diagonal (fun a => (D a)⁻¹) * (frameVec q)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]; rfl
      _ = _ := by rw [c1, c2]; simp only [Matrix.mul_one, Matrix.mul_assoc]; rfl
  rw [raised, hdet, e2, e4, tabA_eq i _ _ hs]
  obtain ⟨g0, g1, g2, g3⟩ := gw_zero b (q 0)
  have p0 := Real.exp_pos (2 * b 0 (q 0))
  have p1 := Real.exp_pos (2 * b 1 (q 0))
  have p2 := Real.exp_pos (2 * b 2 (q 0))
  have hZ : √|D 0 * D 1 * D 2 * D 3| = exp (2 * b 0 (q 0)) * exp (2 * b 1 (q 0)) * exp (2 * b 2 (q 0)) := by
    rw [hDdef, g0, g1, g2, g3, show -(exp (2 * b 0 (q 0)) * exp (2 * b 1 (q 0)) * exp (2 * b 2 (q 0))) * exp (2 * b 0 (q 0)) * exp (2 * b 1 (q 0)) * exp (2 * b 2 (q 0)) =
      -(exp (2 * b 0 (q 0)) * exp (2 * b 1 (q 0)) * exp (2 * b 2 (q 0))) ^ 2 by ring, abs_neg, abs_sq, Real.sqrt_sq (by positivity)]
  have bm : ∀ c E B, ∀ M N : Matrix (Fin 4) (Fin 4) ℝ, c * (M * bx i E B * N) μ ν = (M * bx i (c * E) (c * B) * N) μ ν := fun c E B M N => by
    have e : bx i (c * E) (c * B) = c • bx i E B := by ext k j; fin_cases i <;> fin_cases k <;> fin_cases j <;> simp [bx]
    rw [e, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  have a1 : √|D 0 * D 1 * D 2 * D 3| * (deriv (φ i) (q 0) / (D 0 * D i.succ)) = -fluxA b φ i (q 0) := by
    have gi : D i.succ = exp (2 * b i (q 0)) := by rw [hDdef]; fin_cases i <;> [exact g1; exact g2; exact g3]
    rw [hZ, gi, hDdef, g0, fluxA]; field_simp
  have a2 : √|D 0 * D 1 * D 2 * D 3| * (magA φ i (q 0) / (D (i + 1).succ * D (i + 2).succ)) = exp (2 * b i (q 0)) * magA φ i (q 0) := by
    rw [hZ, hDdef]
    fin_cases i
    · show _ * (_ / (gw b (q 0) 2 * gw b (q 0) 3)) = _
      rw [g2, g3]; simp only [Fin.zero_eta]; field_simp
    · show _ * (_ / (gw b (q 0) 3 * gw b (q 0) 1)) = _
      rw [g1, g3]; simp only [Fin.mk_one]; field_simp
    · show _ * (_ / (gw b (q 0) 1 * gw b (q 0) 2)) = _
      rw [g1, g2]; simp only [Fin.reduceFinMk]; field_simp
  rw [mul_assoc, bm, a1, a2]; field_simp

/-! ## 2. The equations -/

section motion

variable {b φ : Fin 3 → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hb : ∀ i, ContDiffOn ℝ 2 (b i) I) (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) I)
include hI hb hφ

theorem diff_all {t : ℝ} (ht : t ∈ I) (i : Fin 3) :
    DifferentiableAt ℝ (φ i) t ∧ DifferentiableAt ℝ (fluxA b φ i) t ∧ DifferentiableAt ℝ (fun t => exp (2 * b i t) * magA φ i t) t := by
  have hn := hI.mem_nhds ht
  have h1 : ∀ i, DifferentiableAt ℝ (φ i) t := fun i => ((hφ i).contDiffAt hn).differentiableAt (by norm_num)
  have h2 := RH.GravityLaw.Kasner.differentiableAt_deriv ((hφ i).contDiffAt hn)
  have h3 : DifferentiableAt ℝ (fun t => exp (2 * b i t)) t := ((((hb i).contDiffAt hn).differentiableAt (by norm_num)).const_mul 2).exp
  have h4 : DifferentiableAt ℝ (fun t => magA φ i t) t := (h1 i).fun_sub ((h1 (i + 1)).fun_mul (h1 (i + 2)))
  exact ⟨h1 i, h2.fun_div h3 (Real.exp_ne_zero _), h3.fun_mul h4⟩

/-- **The Yang–Mills equations of the field in the closed universe.** -/
theorem yangMills_colour_iff : IsYangMillsOn (mixmasterMetric b) (alongAll φ) (eulerSlab I) ↔ ∀ t ∈ I, ∀ i,
    deriv (fluxA b φ i) t = φ (i + 1) t * (exp (2 * b (i + 2) t) * magA φ (i + 2) t) + φ (i + 2) t * (exp (2 * b (i + 1) t) * magA φ (i + 1) t) - exp (2 * b i t) * magA φ i t := by
  rw [← forall_eulerSlab]
  refine forall₂_congr fun x hx => ?_
  have hd := diff_all hI hb hφ hx.1
  have near : ∀ᶠ q : Coord 4 in 𝓝 x, (sin (q 1) ≠ 0 ∧ |sin (q 1)| / sin (q 1) = |sin (x 1)| / sin (x 1)) ∧ q 0 ∈ I :=
    (sign_near hx.2).and ((continuous_apply (0 : Fin 4)).continuousAt.eventually (hI.mem_nhds hx.1))
  set s := |sin (x 1)| / sin (x 1) with hsdef
  have hσ : s ≠ 0 := div_ne_zero (abs_ne_zero.2 hx.2) hx.2
  have hr : ∀ (i : Fin 3) (μ ν : Fin 4), raised (mixmasterMetric b) (alongAll φ) i μ ν =ᶠ[𝓝 x]
      fun q => s * tabA i (fun t => -fluxA b φ i t) (fun t => exp (2 * b i t) * magA φ i t) μ ν q := fun i μ ν => by
    filter_upwards [near] with q hq
    rw [raised_all hq.1.1 (fun i => (diff_all hI hb hφ hq.2 i).1), hq.1.2]
  have hsum : ∀ (i : Fin 3) (ν : Fin 4), ∑ μ, (coordPartial μ (raised (mixmasterMetric b) (alongAll φ) i μ ν) x +
      GaugeUniverse.cross (fun a => alongAll φ a μ x) (fun a => raised (mixmasterMetric b) (alongAll φ) a μ ν x) i) =
      s * ((-deriv (fluxA b φ i) (x 0) - exp (2 * b i (x 0)) * magA φ i (x 0) + (φ (i + 1) (x 0) * (exp (2 * b (i + 2) (x 0)) * magA φ (i + 2) (x 0)) +
        φ (i + 2) (x 0) * (exp (2 * b (i + 1) (x 0)) * magA φ (i + 1) (x 0)))) * dirA i x ν) := fun i ν => by
    have d := div_tabA i (P := fun t => -fluxA b φ i t) (B := fun t => exp (2 * b i t) * magA φ i t) (x := x) (hd i).2.1.fun_neg (hd i).2.2 ν
    rw [deriv.fun_neg] at d
    have c := cross_tabA i φ (fun i t => -fluxA b φ i t) (fun i t => exp (2 * b i t) * magA φ i t) x ν
    rw [add_mul, mul_add, ← d, ← c, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    congr 1
    · rw [coordPartial_congr (hr i μ ν)]
      exact coordPartial_const_mul _ _ _ _
    · simp only [(hr _ μ ν).eq_of_nhds, GaugeUniverse.cross]; ring
  simp only [hsum]
  have hdir : ∀ i, ∃ ν, dirA i x ν ≠ 0 := fun i => by
    have t := Real.sin_sq_add_cos_sq (x 3)
    fin_cases i
    · by_cases c0 : cos (x 3) = 0
      · refine ⟨2, fun h => ?_⟩
        have h' : sin (x 3) = 0 := h
        rw [c0, h'] at t; norm_num at t
      · exact ⟨1, mul_ne_zero hx.2 c0⟩
    · by_cases c0 : cos (x 3) = 0
      · refine ⟨1, fun h => ?_⟩
        have h' : -(sin (x 1) * sin (x 3)) = 0 := h
        have h2 : sin (x 3) = 0 := (mul_eq_zero.1 (neg_eq_zero.1 h')).resolve_left hx.2
        rw [c0, h2] at t; norm_num at t
      · exact ⟨2, c0⟩
    · exact ⟨3, hx.2⟩
  constructor
  · intro h i
    obtain ⟨ν, hν⟩ := hdir i
    have h1 := (mul_eq_zero.1 ((mul_eq_zero.1 (h i ν)).resolve_left hσ)).resolve_right hν
    linarith
  · intro h i ν
    rw [h i]; ring

end motion

/-- The energy of the field at one point, for sides held at `X`: the one in the constraint. -/
def fieldEnergy (X π φ : Fin 3 → ℝ) : ℝ := ∑ i, X i * (π i ^ 2 + mag i φ ^ 2) / 2

/-- **The equations are the motion of that energy**: its slope along `π_i` is `X_i π_i`, along `φ_i` it is less the force. -/
theorem field_hamilton (X π φ : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun h : ℝ => fieldEnergy X (Function.update π i (π i + h)) φ) (X i * π i) 0 ∧
      HasDerivAt (fun h : ℝ => fieldEnergy X π (Function.update φ i (φ i + h)))
        (-(φ (i + 1) * (X (i + 2) * mag (i + 2) φ) + φ (i + 2) * (X (i + 1) * mag (i + 1) φ) - X i * mag i φ)) 0 := by
  have poly : ∀ a b c : ℝ, HasDerivAt (fun h : ℝ => a + b * h + c * h ^ 2) b 0 := fun a b c => by
    have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a).add (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul c)
    refine h1.congr_deriv ?_
    simp
  constructor
  · refine (poly (fieldEnergy X π φ) (X i * π i) (X i / 2)).congr_of_eventuallyEq (.of_forall fun h => ?_)
    fin_cases i <;> simp [fieldEnergy, Fin.sum_univ_three, Function.update] <;> ring
  · refine (poly (fieldEnergy X π φ) _ ((X i + X (i + 1) * φ (i + 2) ^ 2 + X (i + 2) * φ (i + 1) ^ 2) / 2)).congr_of_eventuallyEq (.of_forall fun h => ?_)
    fin_cases i <;> simp [fieldEnergy, Fin.sum_univ_three, Function.update, mag, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] <;> ring

end RH.ColourRoot

end

#print axioms RH.ColourRoot.yangMills_colour_iff
#print axioms RH.ColourRoot.field_hamilton
