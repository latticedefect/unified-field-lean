import Vendor.Whole.Jan01.OnTheWall.Observe

/-!
# The law of the current near a wall, at one point of the lattice

Fifth file on universes that lie on a wall. The comparison of energies of `UnfoldedOnly/Law.lean`, with the motion along the wall in place of a motion inside the table.

* `Ct`: the cut-offs with room for the motion. `wW`, `wV`: the bonds of the configuration moved back, and their derivative, divided by `1 + V`.
* `sU s`: the vector `θu` with the point `j` moved along the wall, on the form domain. `dU`: its derivative at `s = 0`.
* **`lawW`**: if `frm ε (v, u) = ⟪v, g⟫` for all `v`, then `2 Re ⟪dU u, θ g + cm u⟫ = −ε ∫ (k·∇_j V) |θu|²`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.OnTheWall

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow RH.GravityLaw.UnfoldedOnly
open RH.GravityLaw.EinsteinLimit (cpl cpl_cz contDiffOn_cpl)

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real ContDiff

variable {N : ℕ} {c : ℝ} {σ : W} {D : Set ℍ}

/-- The cut-offs near the wall with room for the motion. -/
structure Ct (c : ℝ) (σ : W) (D : Set ℍ) (χ χ₂ : ℂ → ℝ) (K K₂ : Set ℍ) (s₀ C : ℝ) (K' : Set ℍ) : Prop where
  wl : Wl c σ D
  one : SiteW σ D χ K
  two : SiteW σ D χ₂ K₂
  sub : K ⊆ K₂
  eq_one : ∀ z ∈ K, χ₂ (z : ℍ) = 1
  nonneg : ∀ z, 0 ≤ χ₂ z
  le_one : ∀ z, χ₂ z ≤ 1
  rm : Rm c D K₂ s₀ C K'

/-- **The change of the coupling when the points move a little.** -/
theorem coup_move {z z' : Cf N} {C s : ℝ} (hC : 0 ≤ C) (hs : |s| ≤ 1) (h : ∀ i, dist (z' i) (z i) ≤ C * |s|) : |coupling z' - coupling z| ≤ ((N + 1 : ℕ) * (2 * C + 4 * C ^ 2) + 2 * C) * |s| * (1 + coupling z) := by
  have hs0 := abs_nonneg s
  have h1 : ∀ i, |gap i z' ^ 2 - gap i z ^ 2| ≤ (2 * C + 4 * C ^ 2) * |s| + 2 * C * |s| * gap i z ^ 2 := fun i => by
    have h2 : |gap i z' - gap i z| ≤ 2 * (C * |s|) := by
      have h3 := dist_dist_dist_le (z' i) (z' (finRotate (N + 1) i)) (z i) (z (finRotate (N + 1) i))
      rw [Real.dist_eq] at h3
      have a := h i
      have b := h (finRotate (N + 1) i)
      show |dist _ _ - dist _ _| ≤ _
      linarith
    have h3 : 0 ≤ gap i z := dist_nonneg
    obtain ⟨d, hd⟩ : ∃ d, d = gap i z' - gap i z := ⟨_, rfl⟩
    have e : gap i z' ^ 2 - gap i z ^ 2 = 2 * gap i z * d + d ^ 2 := by rw [hd]; ring
    rw [← hd] at h2
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * gap i z), abs_of_nonneg (sq_nonneg d), ← sq_abs d]
    have h4 : 2 * gap i z ≤ 1 + gap i z ^ 2 := by nlinarith [sq_nonneg (gap i z - 1)]
    have h5 : |d| ^ 2 ≤ 4 * C ^ 2 * |s| := by
      calc |d| ^ 2 ≤ (2 * (C * |s|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        _ = 4 * C ^ 2 * |s| * |s| := by ring
        _ ≤ 4 * C ^ 2 * |s| * 1 := by gcongr
        _ = _ := by ring
    have h6 : 2 * gap i z * |d| ≤ (1 + gap i z ^ 2) * (2 * (C * |s|)) := mul_le_mul h4 h2 (abs_nonneg _) (by positivity)
    nlinarith
  calc |coupling z' - coupling z| = |∑ i, (gap i z' ^ 2 - gap i z ^ 2)| := by rw [coupling, coupling, Finset.sum_sub_distrib]
    _ ≤ ∑ i, |gap i z' ^ 2 - gap i z ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ((2 * C + 4 * C ^ 2) * |s| + 2 * C * |s| * gap i z ^ 2) := Finset.sum_le_sum fun i _ => h1 i
    _ = (N + 1 : ℕ) * ((2 * C + 4 * C ^ 2) * |s|) + 2 * C * |s| * coupling z := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, coupling]
    _ ≤ _ := by
      have a1 := coupling_nn z
      have a2 : 0 ≤ ((N + 1 : ℕ) : ℝ) * ((2 * C + 4 * C ^ 2) * |s|) * coupling z := by positivity
      have a3 : 0 ≤ 2 * C * |s| := by positivity
      nlinarith

/-- The derivative of the coupling when the point `j` moves along the wall. -/
def dV (c : ℝ) (j : Fin (N + 1)) : Cf N → ℝ := kf c j cpl

theorem cpl_c1 : ContDiffOn ℝ 1 (cpl (N := N + 1)) (upN (N + 1)) := contDiffOn_cpl one_ne_zero

theorem hasDerivAt_dV (j : Fin (N + 1)) (s : ℝ) (z : Cf N) : HasDerivAt (fun s => coupling (slj c j s z)) (dV c j (slj c j s z)) s :=
  (hasDerivAt_kf (c := c) (j := j) cpl_c1 s z).congr_of_eventuallyEq (.of_forall fun s => (cpl_cz _).symm)

section weight

variable {χ χ₂ : ℂ → ℝ} {K K₂ K' : Set ℍ} {s₀ C : ℝ} (hc : Ct c σ D χ χ₂ K K₂ s₀ C K') (j : Fin (N + 1))

/-- A real function with the cut-off, as a complex one. -/
def cutR (χ₂ : ℂ → ℝ) (j : Fin (N + 1)) (G : Cf N → ℝ) (z : Cf N) : ℂ := ((χ₂ (z j) * G z : ℝ) : ℂ)

include hc

theorem Ct.rmK : Rm c D K s₀ C K' := ⟨hc.rm.pos, hc.rm.le_one, hc.rm.nonneg, hc.rm.cpt, hc.rm.sub, fun s hs z hz => hc.rm.keep s hs z (hc.sub hz)⟩

theorem cutR_ev {G : Cf N → ℝ} (hG : ∀ z, G (σ • z) = G z) (z : Cf N) : cutR χ₂ j G (σ • z) = (((fun _ => 1 : W → ℝ) σ : ℝ) : ℂ) * cutR χ₂ j G z := by
  simp only [cutR]; rw [show (σ • z) j = σ • z j from rfl, hc.two.even, hG]; simp

theorem cutR_off {G : Cf N → ℝ} (z : Cf N) (hz : z j ∉ K₂) : cutR χ₂ j G z = 0 := by rw [cutR, hc.two.off _ hz, zero_mul, Complex.ofReal_zero]

theorem cutR_cont {G : Cf N → ℝ} (cG : Continuous G) : Continuous (cutR χ₂ j G) :=
  Complex.continuous_ofReal.comp ((hc.two.smooth.continuous.comp (UpperHalfPlane.continuous_coe.comp (continuous_apply j))).mul cG)

theorem xr_of {G : Cf N → ℝ} (hG : ∀ z, G (σ • z) = G z) {g : W} {z : Cf N} (hg : g • z ∈ dset D j) : xt D (fun _ => 1) j (cutR χ₂ j G) z = ((χ₂ ((g • z) j) * G (g • z) : ℝ) : ℂ) := by
  rw [xt_of hc.wl sg_one (fun z _ => cutR_ev hc j hG z) hg, cutR]; simp

theorem xr_cont {G : Cf N → ℝ} (hG : ∀ z, G (σ • z) = G z) (cG : Continuous G) : Continuous (xt D (fun _ => 1) j (cutR χ₂ j G)) :=
  continuous_xt hc.wl sg_one (fun z _ => cutR_ev hc j hG z) hc.two.cpt hc.two.sub (cutR_off hc j) (cutR_cont hc j cG)

omit hc in
theorem one_coup (z : Cf N) : (1 + (coupling z : ℂ)) ≠ 0 := by have := coupling_nn z; exact_mod_cast (by positivity : (1 + coupling z) ≠ 0)

omit hc in
theorem norm_div_coup (a : ℂ) (z : Cf N) : ‖a / (1 + (coupling z : ℂ))‖ = ‖a‖ / (1 + coupling z) := by
  have := coupling_nn z
  rw [norm_div]; congr 1
  rw [show (1 + (coupling z : ℂ)) = ((1 + coupling z : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem coup_back (s : ℝ) (z : Cf N) : coupling (slj c j (-s) (σ • z)) = coupling (slj c j (-s) z) := by rw [slj_comm hc.wl]; exact coupling_smul σ _

theorem dV_ev (z : Cf N) : dV c j (σ • z) = dV c j z := by
  have h := kf_ev (c := c) (j := j) hc.wl cpl_c1 (a := (1 : ℝ)) (fun z => by rw [cpl_cz, cpl_cz, one_smul]; exact coupling_smul σ z) z
  rwa [one_smul] at h

/-- The weight of the bonds of the configuration moved back. -/
def wW (s : ℝ) : C(Cf N, ℂ) := ⟨fun z => xt D (fun _ => 1) j (cutR χ₂ j fun z => coupling (slj c j (-s) z)) z / (1 + (coupling z : ℂ)),
  (xr_cont hc j (coup_back hc j s) (continuous_couplingN.comp (continuous_slj' (-s)))).div (continuous_const.add (Complex.continuous_ofReal.comp continuous_couplingN)) one_coup⟩

/-- The weight of the derivative of the bonds. -/
def wV : C(Cf N, ℂ) := ⟨fun z => xt D (fun _ => 1) j (cutR χ₂ j (dV c j)) z / (1 + (coupling z : ℂ)),
  (xr_cont hc j (dV_ev hc j) (continuous_kf cpl_c1)).div (continuous_const.add (Complex.continuous_ofReal.comp continuous_couplingN)) one_coup⟩

theorem wW_ap (s : ℝ) (z : Cf N) : wW hc j s z = xt D (fun _ => 1) j (cutR χ₂ j fun z => coupling (slj c j (-s) z)) z / (1 + (coupling z : ℂ)) := rfl

theorem wV_ap (z : Cf N) : wV hc j z = xt D (fun _ => 1) j (cutR χ₂ j (dV c j)) z / (1 + (coupling z : ℂ)) := rfl

omit hc in
/-- The constant of the change of the coupling. -/
def QN (N : ℕ) (C : ℝ) : ℝ := (N + 1 : ℕ) * (2 * C + 4 * C ^ 2) + 2 * C

theorem QN_nonneg : 0 ≤ QN N C := by have := hc.rm.nonneg; unfold QN; positivity

theorem wW_sub {s : ℝ} (hs : |s| ≤ s₀) (z : Cf N) : ‖wW hc j s z - wW hc j 0 z‖ ≤ QN N C * |s| := by
  have hV := coupling_nn z
  have hB := QN_nonneg (N := N) hc
  rw [wW_ap, wW_ap, ← sub_div, norm_div_coup, div_le_iff₀ (by positivity)]
  by_cases h : ∃ g : W, g • z ∈ dset D j
  · obtain ⟨g, hg⟩ := h
    rw [xr_of hc j (coup_back hc j s) hg, xr_of hc j (coup_back hc j 0) hg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (hc.nonneg _), neg_zero, slj_zero]
    by_cases hz : (g • z) j ∈ K₂
    · have h1 := coup_move (z := g • z) (z' := slj c j (-s) (g • z)) (s := s) hc.rm.nonneg (hs.trans hc.rm.le_one) fun i => by
        by_cases hi : i = j
        · rw [hi, slj_self]; have := (hc.rm.keep (-s) (by rwa [abs_neg]) _ hz).2; rwa [abs_neg] at this
        · rw [slj_ne hi, dist_self]; have := hc.rm.nonneg; positivity
      rw [show coupling (g • z) = coupling z from coupling_smul g z] at h1 ⊢
      exact (mul_le_of_le_one_left (abs_nonneg _) (hc.le_one _)).trans h1
    · rw [hc.two.off _ hz, zero_mul]; positivity
  · rw [xt_not h, xt_not h, sub_self, norm_zero]; positivity

theorem wW_zero (z : Cf N) : ‖wW hc j 0 z‖ ≤ 1 := by
  have hV := coupling_nn z
  rw [wW_ap, norm_div_coup, div_le_iff₀ (by positivity), one_mul]
  by_cases h : ∃ g : W, g • z ∈ dset D j
  · obtain ⟨g, hg⟩ := h
    rw [xr_of hc j (coup_back hc j 0) hg, neg_zero, slj_zero, show coupling (g • z) = coupling z from coupling_smul g z, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc.nonneg _), abs_of_nonneg hV]
    have := mul_le_of_le_one_left hV (hc.le_one ((g • z) j))
    linarith
  · rw [xt_not h, norm_zero]; positivity

theorem wW_le {s : ℝ} (hs : |s| ≤ s₀) (z : Cf N) : ‖wW hc j s z‖ ≤ 1 + QN N C := by
  have h1 := wW_sub hc j hs z
  have h2 := wW_zero hc j z
  have h3 := norm_add_le (wW hc j s z - wW hc j 0 z) (wW hc j 0 z)
  rw [sub_add_cancel] at h3
  have h4 := mul_le_mul_of_nonneg_left (hs.trans hc.rm.le_one) (QN_nonneg (N := N) hc)
  linarith

/-- **The derivative of the weight.** -/
theorem wW_deriv (z : Cf N) : HasDerivAt (fun s => wW hc j s z) (-wV hc j z) 0 := by
  have key : HasDerivAt (fun s => xt D (fun _ => 1) j (cutR χ₂ j fun z => coupling (slj c j (-s) z)) z) (-xt D (fun _ => 1) j (cutR χ₂ j (dV c j)) z) 0 := by
    by_cases h : ∃ g : W, g • z ∈ dset D j
    · obtain ⟨g, hg⟩ := h
      have ex : ∀ s, xt D (fun _ => 1) j (cutR χ₂ j fun z => coupling (slj c j (-s) z)) z = ((χ₂ ((g • z) j) * coupling (slj c j (-s) (g • z)) : ℝ) : ℂ) := fun s => xr_of (G := fun z => coupling (slj c j (-s) z)) hc j (coup_back hc j s) hg
      rw [xr_of hc j (dV_ev hc j) hg]
      have h1 := hasDerivAt_dV (c := c) j (-(0 : ℝ)) (g • z)
      have h2 : HasDerivAt (fun s => coupling (slj c j (-s) (g • z))) (-dV c j (g • z)) 0 := by
        have := HasDerivAt.comp (0 : ℝ) h1 (hasDerivAt_neg (0 : ℝ))
        rw [neg_zero, slj_zero] at this
        exact this.congr_deriv (by ring)
      refine (((h2.const_mul (χ₂ ((g • z) j))).ofReal_comp).congr_of_eventuallyEq (.of_forall ex)).congr_deriv ?_
      push_cast; ring
    · simp only [xt_not h, neg_zero]; exact hasDerivAt_const _ _
  refine (key.div_const _).congr_deriv ?_
  rw [wV_ap, neg_div]

theorem wV_le (z : Cf N) : ‖wV hc j z‖ ≤ QN N C := by
  rw [← norm_neg]
  refine (wW_deriv hc j z).le_of_lip' (QN_nonneg (N := N) hc) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc.rm.pos] with s hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  rw [sub_zero, Real.norm_eq_abs]
  exact wW_sub hc j hs.le z

/-! ## The moved vector -/

variable {B : ℝ} (h : Inv (fun z : Cf N => rt D χ (z j)) B)

theorem mulC_eq (F : CoreU (N + 1)) : (h.mulC F).1 = xt D chi j (VF χ j F.1) := by
  funext z
  show (rt D χ (z j) : ℂ) * F.1 z = _
  by_cases hz : ∃ g : W, g • z ∈ dset D j
  · obtain ⟨g, hg⟩ := hz
    rw [xt_of hc.wl sg_chi (fun z _ => VW_ev hc.wl hc.one j F z) hg, rt_of hc.wl hc.one (show g • z j ∈ D from hg), VF, show F.1 (g • z) = (chi g : ℂ) * F.1 z from IsCoreU.odd F.2 g z]
    show _ = (chi g : ℂ) * ((χ (g • z j : ℍ) : ℂ) * _)
    linear_combination (-(χ (g • z j : ℍ) : ℂ) * F.1 z) * chi_sq' g
  · rw [xt_not hz, rt_not (D := D) (ψ := χ) (ζ := z j) fun ⟨g, hg⟩ => hz ⟨g, hg⟩, Complex.ofReal_zero, zero_mul]

/-- At `s = 0` it is the product with the cut-off. -/
theorem tS_zero (F : CoreU (N + 1)) : tS hc.wl hc.one hc.rmK j 0 F = h.mulC F := by
  refine Subtype.ext ?_
  rw [tS_val _ _ _ _ _ (by rw [abs_zero]; exact hc.rm.pos.le), mulC_eq hc j h]
  simp only [slj_zero]

theorem z_le : |(0 : ℝ)| ≤ s₀ := by rw [abs_zero]; exact hc.rm.pos.le

theorem cW_norm (F : CoreU (N + 1)) {s : ℝ} (hs : |s| ≤ s₀) : ‖embU N 1 (toQU 1 (tS hc.wl hc.one hc.rmK j s F))‖ ^ 2 = ‖embU N 1 (h.mulQ (toQU 1 F))‖ ^ 2 := by
  rw [h.mulQ_toQU, ← tS_zero hc j h]
  exact (tS_norm hc.wl hc.one hc.rmK j F hs).trans (tS_norm hc.wl hc.one hc.rmK j F (z_le hc)).symm

theorem cW_grad (F : CoreU (N + 1)) {s : ℝ} (hs : |s| ≤ s₀) (i : Fin (N + 1)) : ∑ b, ‖gradU i b (toQU 1 (tS hc.wl hc.one hc.rmK j s F))‖ ^ 2 = ∑ b, ‖gradU i b (h.mulQ (toQU 1 F))‖ ^ 2 := by
  rw [h.mulQ_toQU, ← tS_zero hc j h, tS_grad hc.wl hc.one hc.rmK j F hs, tS_grad hc.wl hc.one hc.rmK j F (z_le hc)]

/-- **The bonds of the moved function.** -/
theorem cW_pot (F : CoreU (N + 1)) {s : ℝ} (hs : |s| ≤ s₀) : ∑ i, ‖gapC N i (toQU 1 (tS hc.wl hc.one hc.rmK j s F))‖ ^ 2 = wq (wW hc j s) _ (wW_le hc j hs) (h.mulQ (toQU 1 F)) := by
  rw [tS_pot hc.wl hc.one hc.rmK j F hs, (wq_int (wW_le hc j hs) _).2]
  have hV := c2_VW hc.wl hc.one j F
  have e0 := mulC_eq hc j h F
  have hC : IsCoreU (h.mulC F).1 := (h.mulC F).2
  have cG : Continuous fun z : Cf N => coupling (slj c j (-s) z) := continuous_couplingN.comp (continuous_slj' (-s))
  have cX := xr_cont hc j (coup_back hc j s) cG
  have e1 : ∫ z, (wW hc j s z).re * (1 + coupling z) * ‖embU N 1 (h.mulQ (toQU 1 F)) z‖ ^ 2 ∂muU N = ∫ z, (xt D (fun _ => 1) j (cutR χ₂ j fun z => coupling (slj c j (-s) z)) z).re * ‖(h.mulC F).1 z‖ ^ 2 ∂muU N := by
    have a : (embU N 1 (h.mulQ (toQU 1 F)) : Cf N → ℂ) =ᵐ[muU N] (h.mulC F).1 := by rw [h.mulQ_toQU]; exact stU_ae _
    refine integral_congr_ae (a.mono fun z hz => ?_)
    have hV := coupling_nn z
    simp only [hz]
    congr 1
    show (_ / (1 + (coupling z : ℂ))).re * _ = _
    rw [show (1 + (coupling z : ℂ)) = ((1 + coupling z : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
    field_simp
  rw [e1]
  have k := xt_int hc.wl (j := j) (f := fun z => coupling (slj c j (-s) z) * ‖VF χ j F.1 z‖ ^ 2) (h := fun z => (xt D (fun _ => 1) j (cutR χ₂ j fun z => coupling (slj c j (-s) z)) z).re * ‖(h.mulC F).1 z‖ ^ 2)
    (cG.mul (hV.c1.continuous.norm.pow 2)) ((Complex.continuous_re.comp cX).mul (hC.smooth.c1.continuous.norm.pow 2)) (fun z => mul_nonneg (coupling_nn _) (by positivity)) (fun z => mul_nonneg ?_ (by positivity))
    (fun z hz => by rw [VW_off hc.wl hc.one j F z fun h => hz (hc.one.sub h)]; simp) (fun z g hg => ?_) fun z hz => ?_
  · rw [k]; ring
  · by_cases hz : ∃ g : W, g • z ∈ dset D j
    · obtain ⟨g, hg⟩ := hz
      rw [xr_of hc j (coup_back hc j s) hg, Complex.ofReal_re]; exact mul_nonneg (hc.nonneg _) (coupling_nn _)
    · rw [xt_not hz, Complex.zero_re]
  · rw [xr_of hc j (coup_back hc j s) hg, Complex.ofReal_re, e0, xt_of hc.wl sg_chi (fun z _ => VW_ev hc.wl hc.one j F z) hg, norm_mul, norm_chi, one_mul]
    by_cases hz : (g • z) j ∈ K
    · rw [hc.eq_one _ hz, one_mul]
    · rw [VW_off hc.wl hc.one j F _ hz]; simp
  · rw [xt_not hz]; simp

theorem sU_bound {s : ℝ} (hs : |s| ≤ s₀) (F : CoreU (N + 1)) : ‖toQU 1 (tS hc.wl hc.one hc.rmK j s F)‖ ≤ (1 + (1 + QN N C)) * ‖h.mulQ‖ * ‖toQU 1 F‖ := by
  obtain ⟨b, hb⟩ : ∃ b, b = 1 + QN N C := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by have := QN_nonneg (N := N) hc; linarith
  obtain ⟨v, hv⟩ : ∃ v, v = h.mulQ (toQU 1 F) := ⟨_, rfl⟩
  have h1 : ‖toQU 1 (tS hc.wl hc.one hc.rmK j s F)‖ ^ 2 ≤ ((1 + b) * ‖v‖) ^ 2 := by
    rw [norm_parts, cW_pot hc j h F hs, cW_norm hc j h F hs, Finset.sum_congr rfl fun i _ => cW_grad hc j h F hs i, ← hv]
    have a3 := (le_abs_self _).trans (wq_le (wW_le hc j hs) v)
    obtain ⟨Wq, hWq⟩ : ∃ x, x = wq (wW hc j s) _ (wW_le hc j hs) v := ⟨_, rfl⟩
    rw [← hWq] at a3 ⊢
    rw [← hb] at a3
    rw [mul_pow, norm_parts v]
    exact parts_arith (sq_nonneg _) (grad_nonneg v) (Finset.sum_nonneg fun _ _ => by positivity) hb1 a3
  have h2 := le_of_sq_le_sq h1 (by positivity)
  have h3 : ‖v‖ ≤ ‖h.mulQ‖ * ‖toQU 1 F‖ := hv ▸ h.mulQ.le_opNorm _
  rw [← hb, mul_assoc]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

/-- **The cut-off vector with the point `j` moved along the wall, on the form domain.** -/
def sU (s : ℝ) : QU N 1 →L[ℂ] QU N 1 := (toQU 1 ∘ₗ tS hc.wl hc.one hc.rmK j s).extendOfNorm (toQU 1)

include h in
theorem sU_toQU {s : ℝ} (hs : |s| ≤ s₀) (F : CoreU (N + 1)) : sU hc j s (toQU 1 F) = toQU 1 (tS hc.wl hc.one hc.rmK j s F) :=
  LinearMap.extendOfNorm_eq (f := toQU 1 ∘ₗ tS hc.wl hc.one hc.rmK j s) (e := toQU 1) (dense_toQU 1) ⟨_, sU_bound hc j h hs⟩ F

theorem sU_zero (u : QU N 1) : sU hc j 0 u = h.mulQ u :=
  ext_Q (sU hc j 0).continuous h.mulQ.continuous (fun F => by rw [sU_toQU hc j h (z_le hc), tS_zero hc j h, h.mulQ_toQU]) u

theorem sU_grad {s : ℝ} (hs : |s| ≤ s₀) (u : QU N 1) (i : Fin (N + 1)) : ∑ b, ‖gradU i b (sU hc j s u)‖ ^ 2 = ∑ b, ‖gradU i b (h.mulQ u)‖ ^ 2 :=
  ext_Q (f := fun u => ∑ b, ‖gradU i b (sU hc j s u)‖ ^ 2) (g := fun u => ∑ b, ‖gradU i b (h.mulQ u)‖ ^ 2) (by fun_prop) (by fun_prop)
    (fun F => by simp only [sU_toQU hc j h hs F]; exact cW_grad hc j h F hs i) u

theorem sU_norm {s : ℝ} (hs : |s| ≤ s₀) (u : QU N 1) : ‖embU N 1 (sU hc j s u)‖ = ‖embU N 1 (h.mulQ u)‖ :=
  ext_Q (f := fun u => ‖embU N 1 (sU hc j s u)‖) (g := fun u => ‖embU N 1 (h.mulQ u)‖) (by fun_prop) (by fun_prop)
    (fun F => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [sU_toQU hc j h hs F]; exact cW_norm hc j h F hs)) u

theorem sU_pot {s : ℝ} (hs : |s| ≤ s₀) (u : QU N 1) : ∑ i, ‖gapC N i (sU hc j s u)‖ ^ 2 = wq (wW hc j s) _ (wW_le hc j hs) (h.mulQ u) :=
  ext_Q (f := fun u => ∑ i, ‖gapC N i (sU hc j s u)‖ ^ 2) (g := fun u => wq (wW hc j s) _ (wW_le hc j hs) (h.mulQ u)) (by fun_prop) ((continuous_wq _ _ _).comp h.mulQ.continuous)
    (fun F => by simp only [sU_toQU hc j h hs F]; exact cW_pot hc j h F hs) u

/-- The product of two moved vectors. -/
theorem sU_inner {s : ℝ} (hs : |s| ≤ s₀) (a b : QU N 1) : ⟪embU N 1 (sU hc j s a), embU N 1 (sU hc j s b)⟫_ℂ = ⟪embU N 1 (h.mulQ a), embU N 1 (h.mulQ b)⟫_ℂ := by
  have k : ∀ c' : ℂ, ‖embU N 1 (sU hc j s a) + c' • embU N 1 (sU hc j s b)‖ = ‖embU N 1 (h.mulQ a) + c' • embU N 1 (h.mulQ b)‖ := fun c' => by
    have := sU_norm hc j h hs (a + c' • b)
    simpa only [map_add, map_smul] using this
  have k' : ∀ c' : ℂ, ‖embU N 1 (sU hc j s a) - c' • embU N 1 (sU hc j s b)‖ = ‖embU N 1 (h.mulQ a) - c' • embU N 1 (h.mulQ b)‖ := fun c' => by
    have := sU_norm hc j h hs (a - c' • b)
    simpa only [map_sub, map_smul] using this
  have k1 := k 1
  have k2 := k' 1
  have k3 := k Complex.I
  have k4 := k' Complex.I
  simp only [one_smul] at k1 k2
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ), inner_eq_sum_norm_sq_div_four (𝕜 := ℂ)]
  simp only [RCLike.I_to_complex, k1, k2, k3, k4]

/-! ## The derivative -/

variable {fk : Bool → C(Cf N, ℂ)} {Cc : ℝ} (hcc : ∀ b z, ‖fk b z‖ ≤ Cc)

omit hc in
/-- **The derivative along the motion**, a bounded map from the form domain into the states. -/
def dU (hcc : ∀ b z, ‖fk b z‖ ≤ Cc) : QU N 1 →L[ℂ] HU N := ∑ b, bmul (fk b) Cc (hcc b) ∘L gradU j b ∘L h.mulQ

omit hc in
theorem dU_eq (u : QU N 1) : dU j h hcc u = ∑ b, bmul (fk b) Cc (hcc b) (gradU j b (h.mulQ u)) := by simp [dU]

omit hc in
theorem Cc_nn (hcc : ∀ b z, ‖fk b z‖ ≤ Cc) : 0 ≤ Cc := (norm_nonneg _).trans (hcc true fun _ => UpperHalfPlane.I)

omit hc in
/-- **Its size is that of the gradient.** -/
theorem dU_le (u : QU N 1) : ‖dU j h hcc u‖ ^ 2 ≤ 2 * Cc ^ 2 * ∑ b, ‖gradU j b (h.mulQ u)‖ ^ 2 := by
  have h0 := Cc_nn hcc
  rw [dU_eq, Fintype.sum_bool, Fintype.sum_bool]
  have a1 := norm_bmul_le (fk true) (hcc true) (gradU j true (h.mulQ u))
  have a2 := norm_bmul_le (fk false) (hcc false) (gradU j false (h.mulQ u))
  have a3 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add a1 a2)) 2
  refine a3.trans ?_
  nlinarith [sq_nonneg (Cc * ‖gradU j true (h.mulQ u)‖ - Cc * ‖gradU j false (h.mulQ u)‖)]

variable (hfe : ∀ (F : CoreU (N + 1)) z, xt D chi j (kV c χ j F.1) z = ∑ b, fk b z * DD (dir b) j (xt D chi j (VF χ j F.1)) z)
include hfe

theorem dS'_eq (F : CoreU (N + 1)) : dS' c D χ j F 0 = dU j h hcc (toQU 1 F) := by
  have hz : |(0 : ℝ)| < s₀ := by rw [abs_zero]; exact hc.rm.pos
  obtain ⟨Kf, hKf, h1⟩ := exists_kf hc.wl hc.one hc.rmK j F
  have m := xt_memLp (V := fun z => kV c χ j F.1 (slj c j 0 z)) hc.wl (fun z => by rw [slj_comm hc.wl, kV_ev hc.wl hc.one]) hc.rm.cpt hc.rm.sub (kV_off hc.wl hc.one hc.rmK j F (fun s hs z => VW_mv_off hc.wl hc.one hc.rmK j F hs z) hz) hKf (kV_off hc.wl hc.one hc.rmK j F (fun s hs z => h1 s hs z) hz) ((continuous_kV hc.wl hc.one j F).comp (continuous_slj' 0))
  have g : ∀ b, (gradU j b (h.mulQ (toQU 1 F)) : Cf N → ℂ) =ᵐ[muU N] DD (dir b) j (xt D chi j (VF χ j F.1)) := fun b => by
    rw [h.mulQ_toQU, ← mulC_eq hc j h]; exact cvU_ae 1 (Sum.inl (some (j, b))) _
  refine Lp.ext ?_
  rw [dU_eq, Fintype.sum_bool]
  filter_upwards [toH_ae m, Lp.coeFn_add (bmul (fk true) Cc (hcc true) (gradU j true (h.mulQ (toQU 1 F)))) (bmul (fk false) Cc (hcc false) (gradU j false (h.mulQ (toQU 1 F)))), bmul_ae (fk true) (hcc true) (gradU j true (h.mulQ (toQU 1 F))), bmul_ae (fk false) (hcc false) (gradU j false (h.mulQ (toQU 1 F))), g true, g false] with z a1 a2 a3 a4 a5 a6
  rw [a2, Pi.add_apply, a3, a4, a5, a6]
  refine Eq.trans a1 ?_
  simp only [slj_zero]
  exact (hfe F z).trans (Fintype.sum_bool _)

omit h in
include h in
theorem step_le (u : QU N 1) {s : ℝ} (hs : |s| < s₀) : ‖embU N 1 (sU hc j s u) - embU N 1 (h.mulQ u)‖ ≤ ‖dU j h hcc u‖ * |s| := by
  have hcl : IsClosed {u : QU N 1 | ‖embU N 1 (sU hc j s u) - embU N 1 (h.mulQ u)‖ ≤ ‖dU j h hcc u‖ * |s|} := isClosed_le (by fun_prop) (by fun_prop)
  refine (dense_toQU (N := N) 1).induction_on (p := fun u => ‖embU N 1 (sU hc j s u) - embU N 1 (h.mulQ u)‖ ≤ ‖dU j h hcc u‖ * |s|) u hcl fun F => ?_
  have h1 := tS_step hc.wl hc.one hc.rmK j F hs
  rw [tS_zero hc j h, dS'_eq hc j h hcc hfe] at h1
  rw [sU_toQU hc j h hs.le F, h.mulQ_toQU]
  exact h1

omit hfe in
/-- The quotient of the moved vector. -/
def qo (u : QU N 1) (s : ℝ) : HU N := ((s : ℂ)⁻¹) • (embU N 1 (sU hc j s u) - embU N 1 (h.mulQ u))

theorem qo_le (u : QU N 1) {s : ℝ} (hs : |s| < s₀) : ‖qo hc j h u s‖ ≤ ‖dU j h hcc u‖ := by
  rw [qo, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  have h1 := step_le hc j h hcc hfe u hs
  rcases (abs_nonneg s).eq_or_lt with h0 | h0
  · have h00 : |s|⁻¹ = 0 := by rw [← h0, inv_zero]
    rw [h00, zero_mul]; exact norm_nonneg _
  · rw [inv_mul_le_iff₀ h0]; linarith

/-- **The quotients tend to the derivative**, for every vector of the form domain. -/
theorem tendsto_dU (u : QU N 1) : Tendsto (qo hc j h u) (𝓝[≠] 0) (𝓝 (dU j h hcc u)) := by
  have hz : |(0 : ℝ)| < s₀ := by rw [abs_zero]; exact hc.rm.pos
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * ‖dU j h hcc‖ + 1 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨F, hF⟩ := Metric.denseRange_iff.1 (dense_toQU (N := N) 1) u (ε / (2 * M)) (by positivity)
  rw [dist_eq_norm] at hF
  have h1 := hasDerivAt_iff_tendsto_slope.1 (tS_deriv hc.wl hc.one hc.rmK j F hz)
  have h2 := Metric.tendsto_nhds.1 h1 (ε / 2) (by positivity)
  have h3 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), |s| < s₀ := nhdsWithin_le_nhds (by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc.rm.pos] with s hs
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hs)
  filter_upwards [h2, h3] with s a b
  have e1 : slope (fun s => stU (tS hc.wl hc.one hc.rmK j s F)) 0 s = qo hc j h (toQU 1 F) s := by
    rw [slope_def_module, sub_zero, qo, sU_toQU hc j h b.le, tS_zero hc j h, h.mulQ_toQU, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    push_cast; rfl
  rw [e1, dS'_eq hc j h hcc hfe, dist_eq_norm] at a
  rw [dist_eq_norm]
  have e2 : qo hc j h u s - dU j h hcc u = qo hc j h (u - toQU 1 F) s + (qo hc j h (toQU 1 F) s - dU j h hcc (toQU 1 F)) - dU j h hcc (u - toQU 1 F) := by
    have : qo hc j h (u - toQU 1 F) s = qo hc j h u s - qo hc j h (toQU 1 F) s := by simp only [qo, map_sub]; module
    rw [this, map_sub]; abel
  have b1 := qo_le hc j h hcc hfe (u - toQU 1 F) b
  have b2 := (dU j h hcc).le_opNorm (u - toQU 1 F)
  have b4 : M * ‖u - toQU 1 F‖ ≤ ε / 2 := by
    have := (lt_div_iff₀ (by positivity)).1 hF
    nlinarith
  rw [e2]
  refine (norm_sub_le _ _).trans_lt ((add_le_add_left (norm_add_le _ _) _).trans_lt ?_)
  have : M * ‖u - toQU 1 F‖ = 2 * (‖dU j h hcc‖ * ‖u - toQU 1 F‖) + ‖u - toQU 1 F‖ := by rw [hM]; ring
  have := norm_nonneg (u - toQU 1 F)
  linarith

/-- **The derivative is antisymmetric.** -/
theorem dU_anti (a b : QU N 1) : ⟪dU j h hcc a, embU N 1 (h.mulQ b)⟫_ℂ = -⟪embU N 1 (h.mulQ a), dU j h hcc b⟫_ℂ := by
  have ne : (𝓝[≠] (0 : ℝ)).NeBot := inferInstance
  have t1 := (tendsto_dU hc j h hcc hfe a).inner (𝕜 := ℂ) (tendsto_const_nhds (x := embU N 1 (h.mulQ b)))
  have t2 := (tendsto_const_nhds (x := embU N 1 (h.mulQ a)) (f := 𝓝[≠] (0 : ℝ))).inner (𝕜 := ℂ) (tendsto_dU hc j h hcc hfe b)
  have t3 : Tendsto (fun s : ℝ => (s : ℂ) * ⟪qo hc j h a s, qo hc j h b s⟫_ℂ) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝 0) (𝓝 ((0 : ℝ) : ℂ)) := Complex.continuous_ofReal.tendsto 0
      rw [Complex.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using h0.mul ((tendsto_dU hc j h hcc hfe a).inner (𝕜 := ℂ) (tendsto_dU hc j h hcc hfe b))
  have key : ∀ᶠ s : ℝ in 𝓝[≠] 0, ⟪qo hc j h a s, embU N 1 (h.mulQ b)⟫_ℂ + ⟪embU N 1 (h.mulQ a), qo hc j h b s⟫_ℂ + (s : ℂ) * ⟪qo hc j h a s, qo hc j h b s⟫_ℂ = 0 := by
    have h3 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), |s| < s₀ := nhdsWithin_le_nhds (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc.rm.pos] with s hs
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hs)
    filter_upwards [h3, self_mem_nhdsWithin] with s hs hne
    have hne' : (s : ℂ) ≠ 0 := by exact_mod_cast hne
    have k := sU_inner hc j h hs.le a b
    simp only [qo, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, map_inv₀, Complex.conj_ofReal, k]
    field_simp
    ring
  have t4 := tendsto_nhds_unique ((t1.add t2).add t3) (tendsto_const_nhds.congr' (key.mono fun s hs => hs.symm))
  rw [add_zero] at t4
  exact eq_neg_of_add_eq_zero_left t4

/-! ## The law -/

/-- **The law of the current at the point `j`, along the wall.** -/
theorem lawW {B' : ℝ} (h' : ∀ i z, ‖h.lp i z‖ ≤ B') {ε : ℝ} (hε : 0 ≤ ε) {u : QU N 1} {g : HU N} (hu : ∀ v, frm ε v u = ⟪embU N 1 v, g⟫_ℂ) :
    2 * (⟪dU j h hcc u, bmul h.fn B h.fn_le g + h.cm h' u⟫_ℂ).re = -(ε * wq (wV hc j) _ (wV_le hc j) (h.mulQ u)) := by
  obtain ⟨g', hg'⟩ : ∃ g', g' = bmul h.fn B h.fn_le g + h.cm h' u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = h.mulQ u := ⟨_, rfl⟩
  rw [← hg', ← hv]
  have hfr : ∀ x, frm ε x v = ⟪embU N 1 x, g'⟫_ℂ := fun x => by
    rw [hv, frm_mul h h', hu, h.mulQ_none, bmul_symm _ _ h.fn_real, hg', inner_add_right]
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℝ, p = fun s => 2 * (⟪qo hc j h u s, g'⟫_ℂ).re := ⟨_, rfl⟩
  have tp : Tendsto p (𝓝[≠] 0) (𝓝 (2 * (⟪dU j h hcc u, g'⟫_ℂ).re)) := by
    rw [hp]; exact ((Complex.continuous_re.tendsto _).comp ((tendsto_dU hc j h hcc hfe u).inner (𝕜 := ℂ) tendsto_const_nhds)).const_mul 2
  let x : ℝ → C(Cf N, ℂ) := fun s => open Classical in if |s| ≤ s₀ then ⟨fun z => ((s⁻¹ : ℝ) : ℂ) * (wW hc j s z - wW hc j 0 z), by fun_prop⟩ else 0
  have hw : ∀ s z, ‖x s z‖ ≤ QN N C := fun s z => by
    have hB := QN_nonneg (N := N) hc
    simp only [x]
    split_ifs with hs
    · show ‖((s⁻¹ : ℝ) : ℂ) * (wW hc j s z - wW hc j 0 z)‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
      rcases (abs_nonneg s).eq_or_lt with h0 | h0
      · rw [← h0, inv_zero, zero_mul]; exact hB
      · rw [inv_mul_le_iff₀ h0, mul_comm]; exact wW_sub hc j hs z
    · show ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]; exact hB
  let wm : C(Cf N, ℂ) := -wV hc j
  have hwm : ∀ z, ‖wm z‖ ≤ QN N C := fun z => by show ‖-wV hc j z‖ ≤ _; rw [norm_neg]; exact wV_le hc j z
  have near : ∀ᶠ s in 𝓝[≠] (0 : ℝ), |s| < s₀ := nhdsWithin_le_nhds (by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc.rm.pos] with s hs
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hs)
  have tw : Tendsto (fun s => wq (x s) _ (hw s) v) (𝓝[≠] 0) (𝓝 (wq wm _ hwm v)) := by
    refine tendsto_wq hw hwm (fun z => ?_) v
    refine (hasDerivAt_iff_tendsto_slope.1 (wW_deriv hc j z)).congr' ?_
    filter_upwards [near] with s hs
    simp only [x, if_pos hs.le]
    rw [slope_def_module, sub_zero, RCLike.real_smul_eq_coe_smul (K := ℂ)]; rfl
  have em : wq wm _ hwm v = -wq (wV hc j) _ (wV_le hc j) v := by
    have z0 : ∀ z, ‖(0 : C(Cf N, ℂ)) z‖ ≤ 0 := fun z => by show ‖(0 : ℂ)‖ ≤ 0; rw [norm_zero]
    have h0 : wq (0 : C(Cf N, ℂ)) 0 z0 v = 0 := by have := wq_le z0 v; rw [zero_mul] at this; exact abs_nonpos_iff.1 this
    have := wq_lin (wV_le hc j) z0 hwm (a := -1) (fun z => by show -wV hc j z = _ * (_ - (0 : ℂ)); push_cast; ring) v
    rw [this, h0]; ring
  have cmp : ∀ s, |s| < s₀ → s ≠ 0 → (0 < s → p s ≤ ε * wq (x s) _ (hw s) v) ∧ (s < 0 → ε * wq (x s) _ (hw s) v ≤ p s) := fun s hs hne => by
    obtain ⟨a, ha⟩ : ∃ a, a = sU hc j s u := ⟨_, rfl⟩
    have e1 := en_sub ε a v
    have e2 : en ε a - en ε v = ε * (wq (wW hc j s) _ (wW_le hc j hs.le) v - wq (wW hc j 0) _ (wW_le hc j (z_le hc)) v) := by
      have b1 : ∑ i, ‖gapC N i v‖ ^ 2 = wq (wW hc j 0) _ (wW_le hc j (z_le hc)) v := by
        have := sU_pot hc j h (z_le hc) u
        rwa [sU_zero hc j h, ← hv] at this
      have b2 : ∑ i, ‖gapC N i a‖ ^ 2 = wq (wW hc j s) _ (wW_le hc j hs.le) v := by rw [ha, hv]; exact sU_pot hc j h hs.le u
      have b3 : ∑ i, ∑ b, ‖gradU i b a‖ ^ 2 = ∑ i, ∑ b, ‖gradU i b v‖ ^ 2 := Finset.sum_congr rfl fun i _ => by rw [ha, hv]; exact sU_grad hc j h hs.le u i
      rw [en, en, b3, b2, b1]; ring
    have e3 : wq (x s) _ (hw s) v = s⁻¹ * (wq (wW hc j s) _ (wW_le hc j hs.le) v - wq (wW hc j 0) _ (wW_le hc j (z_le hc)) v) :=
      wq_lin (wW_le hc j hs.le) (wW_le hc j (z_le hc)) (hw s) (fun z => by simp only [x, if_pos hs.le]; rfl) v
    have e4 : p s = s⁻¹ * (2 * (frm ε (a - v) v).re) := by
      rw [hp, hfr]
      show 2 * (⟪qo hc j h u s, g'⟫_ℂ).re = _
      rw [qo, inner_smul_left, map_inv₀, Complex.conj_ofReal, ← Complex.ofReal_inv, Complex.re_ofReal_mul, map_sub, ha, hv]; ring
    have e5 := en_nonneg hε (a - v)
    have e6 : 2 * (frm ε (a - v) v).re ≤ ε * (wq (wW hc j s) _ (wW_le hc j hs.le) v - wq (wW hc j 0) _ (wW_le hc j (z_le hc)) v) := by rw [← e2]; linarith
    have e7 : ε * wq (x s) _ (hw s) v = s⁻¹ * (ε * (wq (wW hc j s) _ (wW_le hc j hs.le) v - wq (wW hc j 0) _ (wW_le hc j (z_le hc)) v)) := by rw [e3]; ring
    rw [e4, e7]
    exact ⟨fun h0 => mul_le_mul_of_nonneg_left e6 (inv_nonneg.2 h0.le), fun h0 => mul_le_mul_of_nonpos_left e6 (inv_nonpos.2 h0.le)⟩
  have tw' := tw.const_mul ε
  rw [em] at tw'
  have hpos : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun s hs => ne_of_gt hs
  have hneg : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun s hs => ne_of_lt hs
  have i1 : 2 * (⟪dU j h hcc u, g'⟫_ℂ).re ≤ ε * -wq (wV hc j) _ (wV_le hc j) v := le_of_tendsto_of_tendsto (tp.mono_left hpos) (tw'.mono_left hpos) (by
    filter_upwards [hpos near, self_mem_nhdsWithin] with s hs h0 using (cmp s hs (ne_of_gt h0)).1 h0)
  have i2 : ε * -wq (wV hc j) _ (wV_le hc j) v ≤ 2 * (⟪dU j h hcc u, g'⟫_ℂ).re := le_of_tendsto_of_tendsto (tw'.mono_left hneg) (tp.mono_left hneg) (by
    filter_upwards [hneg near, self_mem_nhdsWithin] with s hs h0 using (cmp s hs (ne_of_lt h0)).2 h0)
  linarith

end weight

end RH.GravityLaw.OnTheWall

#print axioms RH.GravityLaw.OnTheWall.dU_anti
#print axioms RH.GravityLaw.OnTheWall.lawW
