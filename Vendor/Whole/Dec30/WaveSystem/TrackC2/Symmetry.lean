import Vendor.Whole.Dec30.WaveSystem.EisensteinLine
import Vendor.Whole.Dec21.BilliardBound.Table

/-!
# The Eisenstein series is invariant under the reflection group of the table, and so satisfies Neumann conditions

Track C2 of the wave system, layer L2b.

**Tree hits used by name.**

| file | name | statement |
|---|---|---|
| `Vendor/Whole/Dec22/HartnollAdelic/EisensteinTheta.lean` | `latQ`, `latTheta`, `latPair`, `eisStar` | `E*(z, s) = Λ_{(Θ_z, Θ_z)}(s)/2`, `Θ_z(t) = ∑_{(m,n)} e^{−πt|mz+n|²/y}` |
| `Vendor/Whole/Dec30/WaveSystem/EisensteinLine.lean` | `eisCont` | `E(z, s) = E*(z, s)/Λ(2s)` |
| `Vendor/Whole/Dec21/BilliardBound/Table.lean` | `px`, `py`, `upper`, `mem_upper`, `hasDerivAt_px`, `px_eq`, `py_eq` | partial derivatives at `x + iy` |

Searched first (`rg` over `Vendor`, `Theorems`, `Definitions`, `Ports/OpenaiErh/OAI` for `latQ.*smul`, `latTheta.*smul`,
`eisStar.*smul`, `eisensteinE.*smul`, `modular_T`, `modular_S`): the tree has no invariance lemma for `latTheta`, `eisStar` or
`eisensteinE`; it is proved here by reindexing `ℤ²`.

**Here.**
* `latQ_T`, `latQ_S`, `latQ_J`: `Q_{z+1}(m, n) = Q_z(m, m + n)`, `Q_{−1/z}(m, n) = Q_z(n, −m)`, `Q_{−z̄}(m, n) = Q_z(−m, n)`.
* `eisStar_T`, `eisStar_S`, `eisStar_J`: `E*(·, s)` is invariant under `z ↦ z + 1`, `z ↦ −1/z`, `z ↦ −z̄`.
* `Es s w = E(w, s)` as a function of `w ∈ ℂ`; `Es_add_one`, `Es_neg_inv`, `Es_neg_conj` on the upper half plane.
* `Sym F`: those three symmetries. **Neumann conditions**: `px_zero` (`∂ₓF = 0` on `x = 0`), `px_half` (on `x = ½`),
  `radial_zero` (`x ∂ₓF + y ∂ᵧF = 0` on `|z| = 1`).
* `integral_half`: for a symmetric continuous `F`, `∫₀^{½} F(x + iy) dx = ½ ∫₀¹ F(x + iy) dx`.

**What is not here.** Green's identity (`GreenNeumann.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackC2

open Complex Real MeasureTheory Set Filter
open scoped Topology
open UpperHalfPlane hiding I
open RH.Paths.Scattering (latQ latTheta latPair eisStar)
open RH.WaveSystem (eisCont)
open RH.BilliardBound (px py upper isOpen_upper mem_upper hasDerivAt_px px_eq py_eq)

open scoped ComplexConjugate MatrixGroups

/-! ## 1. Reindexing the lattice -/

theorem coe_T_smul (z : ℍ) : ((ModularGroup.T • z : ℍ) : ℂ) = z + 1 := by
  rw [modular_T_smul, coe_vadd]; push_cast; ring

theorem coe_S_smul (z : ℍ) : ((ModularGroup.S • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
  rw [modular_S_smul]
  show ((-(z : ℂ))⁻¹) = _
  rw [inv_neg]

theorem im_T_smul (z : ℍ) : (ModularGroup.T • z).im = z.im := by
  rw [← coe_im, coe_T_smul]; simp

theorem im_S_smul (z : ℍ) : (ModularGroup.S • z).im = z.im / Complex.normSq (z : ℂ) := by
  rw [← coe_im, coe_S_smul, Complex.neg_im, Complex.inv_im, neg_div, neg_neg, coe_im]

theorem im_J_smul (z : ℍ) : (J • z).im = z.im := by
  rw [← coe_im, coe_J_smul]; simp

theorem latQ_T (z : ℍ) (p : ℤ × ℤ) : latQ (ModularGroup.T • z) p = latQ z (p.1, p.1 + p.2) := by
  unfold latQ
  rw [coe_T_smul, im_T_smul]
  congr 2
  push_cast
  ring

theorem latQ_J (z : ℍ) (p : ℤ × ℤ) : latQ (J • z) p = latQ z (-p.1, p.2) := by
  unfold latQ
  rw [coe_J_smul, im_J_smul]
  congr 1
  rw [← Complex.normSq_conj]
  congr 1
  simp only [map_add, map_mul, map_neg, Complex.conj_conj, map_intCast]
  push_cast
  ring

theorem latQ_S (z : ℍ) (p : ℤ × ℤ) : latQ (ModularGroup.S • z) p = latQ z (p.2, -p.1) := by
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hn : Complex.normSq (z : ℂ) ≠ 0 := (Complex.normSq_pos.2 hz).ne'
  have hy : z.im ≠ 0 := z.im_pos.ne'
  unfold latQ
  rw [coe_S_smul, im_S_smul]
  have e : (p.1 : ℂ) * -(z : ℂ)⁻¹ + p.2 = ((p.2 : ℂ) * z + ((-p.1 : ℤ) : ℂ)) * (z : ℂ)⁻¹ := by
    push_cast; field_simp; ring
  rw [e, Complex.normSq_mul, Complex.normSq_inv]
  field_simp

/-- `(m, n) ↦ (m, m + n)`. -/
def eT : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- `(m, n) ↦ (n, −m)`. -/
def eS : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, -p.1)
  invFun p := (-p.2, p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- `(m, n) ↦ (−m, n)`. -/
def eJ : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (-p.1, p.2)
  invFun p := (-p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem latTheta_congr {z z' : ℍ} (e : ℤ × ℤ ≃ ℤ × ℤ) (h : ∀ p, latQ z' p = latQ z (e p)) :
    latTheta z' = latTheta z := by
  funext t
  unfold latTheta
  simp_rw [h]
  exact e.tsum_eq (fun p => ((rexp (-π * t * latQ z p) : ℝ) : ℂ))

theorem eisStar_congr {z z' : ℍ} (h : latTheta z' = latTheta z) (s : ℂ) : eisStar z' s = eisStar z s := by
  simp [eisStar, WeakFEPair.Λ, WeakFEPair.Λ₀, WeakFEPair.f_modif, latPair, h]

theorem eisStar_T (z : ℍ) (s : ℂ) : eisStar (ModularGroup.T • z) s = eisStar z s :=
  eisStar_congr (latTheta_congr eT (latQ_T z)) s

theorem eisStar_S (z : ℍ) (s : ℂ) : eisStar (ModularGroup.S • z) s = eisStar z s :=
  eisStar_congr (latTheta_congr eS (latQ_S z)) s

theorem eisStar_J (z : ℍ) (s : ℂ) : eisStar (J • z) s = eisStar z s :=
  eisStar_congr (latTheta_congr eJ (latQ_J z)) s

/-! ## 2. The Eisenstein series as a function on `ℂ` -/

/-- `E(w, s)` as a function of `w ∈ ℂ` (Lean's value off the upper half plane is irrelevant). -/
def Es (s : ℂ) (w : ℂ) : ℂ := eisCont (ofComplex w) s

theorem Es_coe (s : ℂ) (z : ℍ) : Es s z = eisCont z s := by
  rw [Es, ofComplex_apply]

theorem ofComplex_eq {w : ℂ} (hw : w ∈ upper) : ofComplex w = ⟨w, hw⟩ := ofComplex_apply_of_im_pos hw

theorem Es_add_one (s : ℂ) {w : ℂ} (hw : w ∈ upper) : Es s (w + 1) = Es s w := by
  have hw1 : w + 1 ∈ upper := by simpa [upper] using hw
  have e : ofComplex (w + 1) = ModularGroup.T • ofComplex w := by
    apply UpperHalfPlane.ext
    rw [coe_T_smul, ofComplex_eq hw, ofComplex_eq hw1]
  rw [Es, Es, e, eisCont, eisCont, eisStar_T]

theorem Es_neg_inv (s : ℂ) {w : ℂ} (hw : w ∈ upper) : Es s (-w⁻¹) = Es s w := by
  have hw1 : -w⁻¹ ∈ upper := by
    have := (⟨w, hw⟩ : ℍ).im_inv_neg_coe_pos
    simpa [upper] using this
  have e : ofComplex (-w⁻¹) = ModularGroup.S • ofComplex w := by
    apply UpperHalfPlane.ext
    rw [coe_S_smul, ofComplex_eq hw, ofComplex_eq hw1]
  rw [Es, Es, e, eisCont, eisCont, eisStar_S]

theorem Es_neg_conj (s : ℂ) {w : ℂ} (hw : w ∈ upper) : Es s (-conj w) = Es s w := by
  have hw1 : -conj w ∈ upper := by simpa [upper] using hw
  have e : ofComplex (-conj w) = J • ofComplex w := by
    apply UpperHalfPlane.ext
    rw [coe_J_smul, ofComplex_eq hw, ofComplex_eq hw1]
  rw [Es, Es, e, eisCont, eisCont, eisStar_J]

/-- The three symmetries of the table's reflection group, on the upper half plane. -/
structure Sym (F : ℂ → ℂ) : Prop where
  add_one : ∀ w ∈ upper, F (w + 1) = F w
  neg_inv : ∀ w ∈ upper, F (-w⁻¹) = F w
  neg_conj : ∀ w ∈ upper, F (-conj w) = F w

theorem sym_Es (s : ℂ) : Sym (Es s) := ⟨fun _ hw => Es_add_one s hw, fun _ hw => Es_neg_inv s hw,
  fun _ hw => Es_neg_conj s hw⟩

/-! ## 3. Neumann conditions on the three walls -/

variable {F : ℂ → ℂ}

theorem Sym.reflect_half (h : Sym F) {x y : ℝ} (hy : 0 < y) :
    F (((1 - x : ℝ) : ℂ) + y * I) = F (x + y * I) := by
  have hw : (x + y * I : ℂ) ∈ upper := mem_upper hy
  have e : (((1 - x : ℝ) : ℂ) + y * I) = -conj (x + y * I : ℂ) + 1 := by
    apply Complex.ext <;> simp <;> ring
  rw [e, h.add_one _ (by simpa [upper] using hw), h.neg_conj _ hw]

theorem Sym.reflect_zero (h : Sym F) {x y : ℝ} (hy : 0 < y) : F (((-x : ℝ) : ℂ) + y * I) = F (x + y * I) := by
  have e : (((-x : ℝ) : ℂ) + y * I) = -conj (x + y * I : ℂ) := by apply Complex.ext <;> simp
  rw [e, h.neg_conj _ (mem_upper hy)]

/-- `F(1/w̄) = F(w)`: the inversion in the unit circle. -/
theorem Sym.inv_conj (h : Sym F) {w : ℂ} (hw : w ∈ upper) : F (conj w)⁻¹ = F w := by
  have hw1 : -w⁻¹ ∈ upper := by
    have := (⟨w, hw⟩ : ℍ).im_inv_neg_coe_pos
    simpa [upper] using this
  have e : (conj w)⁻¹ = -conj (-w⁻¹) := by simp
  rw [e, h.neg_conj _ hw1, h.neg_inv _ hw]

/-- **Neumann condition on `x = 0`.** -/
theorem px_zero (hc : ContDiffOn ℝ 1 F upper) (h : Sym F) {y : ℝ} (hy : 0 < y) : px F (0, y) = 0 := by
  have hd := hasDerivAt_px hc hy 0
  have hf : (fun x : ℝ => F (x + y * I)) ∘ (fun x : ℝ => -x) = fun x : ℝ => F (x + y * I) :=
    funext fun x => h.reflect_zero (x := x) hy
  have hd2 : HasDerivAt ((fun x : ℝ => F (x + y * I)) ∘ (fun x : ℝ => -x)) ((-1 : ℝ) • px F (-0, y)) 0 :=
    (hasDerivAt_px hc hy (-0)).scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  rw [hf] at hd2
  have := hd.unique hd2
  rw [neg_zero, neg_one_smul] at this
  exact CharZero.eq_neg_self_iff.1 this

/-- **Neumann condition on `x = ½`.** -/
theorem px_half (hc : ContDiffOn ℝ 1 F upper) (h : Sym F) {y : ℝ} (hy : 0 < y) : px F (1 / 2, y) = 0 := by
  have hd := hasDerivAt_px hc hy (1 / 2)
  have hf : (fun x : ℝ => F (x + y * I)) ∘ (fun x : ℝ => 1 - x) = fun x : ℝ => F (x + y * I) :=
    funext fun x => h.reflect_half (x := x) hy
  have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) (1 / 2 : ℝ) := by
    simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub 1
  have hd2 : HasDerivAt ((fun x : ℝ => F (x + y * I)) ∘ (fun x : ℝ => 1 - x)) ((-1 : ℝ) • px F (1 - 1 / 2, y))
      (1 / 2) := (hasDerivAt_px hc hy (1 - 1 / 2)).scomp (1 / 2 : ℝ) h1
  rw [hf] at hd2
  have := hd.unique hd2
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, neg_one_smul] at this
  exact CharZero.eq_neg_self_iff.1 this

/-- **Neumann condition on the unit circle**: the radial derivative `x ∂ₓF + y ∂ᵧF` vanishes. -/
theorem radial_zero (hc : ContDiffOn ℝ 1 F upper) (h : Sym F) {x y : ℝ} (hy : 0 < y) (hxy : x ^ 2 + y ^ 2 = 1) :
    (x : ℂ) * px F (x, y) + (y : ℂ) * py F (x, y) = 0 := by
  set z₀ : ℂ := x + y * I with hz₀
  have hz : z₀ ∈ upper := mem_upper hy
  have hn : Complex.normSq z₀ = 1 := by rw [hz₀, Complex.normSq_add_mul_I, hxy]
  have hd : HasFDerivAt F (fderiv ℝ F z₀) z₀ :=
    ((hc.differentiableOn one_ne_zero).differentiableAt (isOpen_upper.mem_nhds hz)).hasFDerivAt
  have hr : HasDerivAt (fun r : ℝ => (r : ℂ) * z₀) z₀ 1 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).mul_const z₀
  have hg : HasDerivAt (fun r : ℝ => F ((r : ℂ) * z₀)) (fderiv ℝ F z₀ z₀) 1 :=
    hd.comp_hasDerivAt_of_eq (1 : ℝ) hr (by simp)
  have hinv : HasDerivAt (fun r : ℝ => r⁻¹) (-1) (1 : ℝ) := by simpa using hasDerivAt_inv (one_ne_zero (α := ℝ))
  have hg' : HasDerivAt (fun r : ℝ => F ((r : ℂ) * z₀)) (fderiv ℝ F z₀ z₀) ((fun r : ℝ => r⁻¹) 1) := by
    rw [show (fun r : ℝ => r⁻¹) 1 = 1 by norm_num]; exact hg
  have hg2 := hg'.scomp (1 : ℝ) hinv
  have heq : ((fun r : ℝ => F ((r : ℂ) * z₀)) ∘ fun r : ℝ => r⁻¹) =ᶠ[𝓝 1] fun r : ℝ => F ((r : ℂ) * z₀) := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with r hr0
    have hrz : (r : ℂ) * z₀ ∈ upper := by
      show 0 < ((r : ℂ) * z₀).im
      have : ((r : ℂ) * z₀).im = r * y := by simp [hz₀]
      rw [this]; exact mul_pos hr0 hy
    show F (((r⁻¹ : ℝ) : ℂ) * z₀) = _
    rw [← h.inv_conj hrz]
    congr 1
    rw [map_mul, Complex.conj_ofReal, mul_inv]
    have hzi : (conj z₀)⁻¹ = z₀ := by
      rw [Complex.inv_def, Complex.normSq_conj, hn, Complex.conj_conj]; simp
    rw [hzi]; push_cast; ring
  have hu := hg.unique (hg2.congr_of_eventuallyEq heq.symm)
  rw [neg_one_smul] at hu
  have h0 : fderiv ℝ F z₀ z₀ = 0 := CharZero.eq_neg_self_iff.1 hu
  have hlin : fderiv ℝ F z₀ z₀ = (x : ℂ) * fderiv ℝ F z₀ 1 + (y : ℂ) * fderiv ℝ F z₀ I := by
    have e : z₀ = (x : ℝ) • (1 : ℂ) + (y : ℝ) • I := by rw [hz₀]; simp [Complex.real_smul]
    have := congrArg (fderiv ℝ F z₀) e
    rw [this, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  rw [px_eq hc (p := (x, y)) hy, py_eq hc (p := (x, y)) hy]
  show (x : ℂ) * fderiv ℝ F z₀ 1 + (y : ℂ) * fderiv ℝ F z₀ I = 0
  rw [← hlin, h0]

/-! ## 4. Half a period -/

/-- For a symmetric `F` continuous on the upper half plane, `∫₀^{½} F(x + iy) dx = ½ ∫₀¹ F(x + iy) dx`. -/
theorem integral_half (h : Sym F) (hc : ContinuousOn F upper) {y : ℝ} (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1 / 2, F (x + y * I) = (1 / 2) * ∫ x in (0 : ℝ)..1, F (x + y * I) := by
  have hcont : Continuous fun x : ℝ => F (x + y * I) := by
    rw [← continuousOn_univ]
    exact hc.comp (by fun_prop) fun x _ => mem_upper hy
  have h1 : ∫ x in (1 / 2 : ℝ)..1, F (x + y * I) = ∫ x in (0 : ℝ)..1 / 2, F (x + y * I) := by
    have := intervalIntegral.integral_comp_sub_left (fun x : ℝ => F (x + y * I)) (a := (0 : ℝ)) (b := 1 / 2) (1 : ℝ)
    norm_num at this
    rw [← this]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simpa using h.reflect_half (x := x) hy
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := 0) (b := 1 / 2) (c := 1)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  rw [← hsplit, h1]
  ring

end RH.WaveSystem.TrackC2
