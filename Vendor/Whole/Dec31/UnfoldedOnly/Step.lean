import Vendor.Whole.Dec31.UnfoldedOnly.Snap
import Vendor.Whole.Dec31.UnfoldedOnly.FluxArc
import Vendor.Whole.Dec31.UnfoldedOnly.Conc
import Vendor.Whole.Dec30.EinsteinLimit.OnlyStep

/-!
# The data of the tested law, and its constants

Nineteenth file of the second half of Root II on the unfolded lattice. `Loc` collects the path, the cut-off, the arcs, the field and the test function.

* `consts`: the constants, which depend on these only.
* `comb_near`: the combination of the three site functions near the path and everywhere.
* `err = ρ + 1/(n + 1) + √(E/μ) + √f + f + r`: the error at one time, where `f` is what is far and `r` the error of the sum over the arc.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow
open RH.GravityLaw.EinsteinLimit (dens₀ CutF Path cur dθ dt im_tileC coe_mem_tileC hasDerivAt_dθ)
open RH.GravityLaw.RootIILimit (test_bound)

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real ContDiff

theorem Inv.mono {N : ℕ} {φ : Cf N → ℝ} {B B' : ℝ} (h : Inv φ B) (hB : B ≤ B') : Inv φ B' := ⟨h.smooth, h.inv, fun z => (h.bd z).trans hB, fun i b z => (h.grad i b z).trans hB⟩

theorem SnU.mono {L ħ : ℝ} {n : ℕ} {t : ℝ} {ϑ : Cf n → ℝ} {Bϑ : ℝ} {hϑ : Far ϑ Bϑ} {u p : QU n 1} {E f ν E' f' ν' : ℝ} (h : SnU L ħ n t hϑ u p E f ν) (hE : E ≤ E') (hf : f ≤ f') (hν : ν ≤ ν') : SnU L ħ n t hϑ u p E' f' ν' :=
  ⟨h.unit, h.kin.trans hE, h.pot.trans hE, h.mass.trans hf, h.far.trans hf, h.fkin.trans hf, h.fpot.trans hf, h.drv.trans hν⟩

/-- The path, the cut-off, the arcs, the field and the test function. -/
structure Loc (L σ τ : ℝ) (w : ℝ × ℝ → ℂ) (χ χ₂ : ℂ → ℝ) (K K₂ : Set ℍ) (U : Set ℂ) (α β s₀ C₀ ρ₁ A₀ A₁ B₀ B₁ : ℝ) (h : Test L) : Prop where
  hL : 0 < L
  hσ : σ < τ
  hw : Path L σ τ w
  cut : Cut χ χ₂ K K₂ α β s₀ C₀
  hχ : CutF χ U
  hρ : 0 < ρ₁
  nbhd : ∀ t ∈ Icc σ τ, ∀ θ, ∀ z : ℂ, ‖z - w (t, θ)‖ ≤ ρ₁ → z ∈ U
  arc : Arc L A₀ A₁ B₀ B₁
  supp : ∀ x ∈ Icc 0 L, x ∉ Icc B₀ B₁ → h.1 x = 0

/-- The place of the point `j`. -/
def pls (L : ℝ) (n : ℕ) (j : Fin (n + 1)) : ℝ := (j : ℝ) * (L / ((n : ℝ) + 1))

/-- What is far, as used: `2 μ e + (1 + 12 G²) κ (n + 1)`. -/
def farN (L ħ : ℝ) (n : ℕ) (μ G e : ℝ) : ℝ := 2 * μ * e + (1 + 12 * G ^ 2) * (kap L ħ n * ((n : ℝ) + 1))

/-- The error of the sum over the arc. -/
def rie (L : ℝ) (n : ℕ) (h : Test L) (α β : ℝ) (w : ℝ × ℝ → ℂ) (t : ℝ) : ℝ :=
  |(∫ θ in (0 : ℝ)..L, h.1 θ * cur α β (w (t, θ)) (dt w (t, θ))) - ∑ j : Fin (n + 1), L / ((n : ℝ) + 1) * (h.1 (pls L n j) * cur α β (w (t, pls L n j)) (dt w (t, pls L n j)))|

/-- The error at one time. -/
def err (n : ℕ) (ρ s r N : ℝ) : ℝ := ρ + 1 / ((n : ℝ) + 1) + N + s + s ^ 2 + r

theorem pls_mem {L : ℝ} (hL : 0 < L) {n : ℕ} (j : Fin (n + 1)) : pls L n j ∈ Icc 0 L := EinsteinLimit.site_mem hL j

section loc

variable {L σ τ : ℝ} {w : ℝ × ℝ → ℂ} {χ χ₂ : ℂ → ℝ} {K K₂ : Set ℍ} {U : Set ℂ} {α β s₀ C₀ ρ₁ A₀ A₁ B₀ B₁ : ℝ} {h : Test L}

theorem Loc.inJ (hl : Loc L σ τ w χ χ₂ K K₂ U α β s₀ C₀ ρ₁ A₀ A₁ B₀ B₁ h) {n : ℕ} {j : Fin (n + 1)} (hj : h.1 (pls L n j) ≠ 0) : j ∈ arcJ L n A₀ A₁ := by
  have h1 : pls L n j ∈ Icc B₀ B₁ := by by_contra h1; exact hj (hl.supp _ (pls_mem hl.hL j) h1)
  exact mem_arcJ.2 ⟨hl.arc.b.le.trans h1.1, h1.2.trans hl.arc.d.le⟩

/-- **The constants.** -/
theorem consts (hl : Loc L σ τ w χ χ₂ K K₂ U α β s₀ C₀ ρ₁ A₀ A₁ B₀ B₁ h) : ∃ R H Cc Cd Q I₀ : ℝ, 1 ≤ R ∧ 0 ≤ H ∧ 0 ≤ Cc ∧ 0 ≤ Cd ∧ 0 ≤ Q ∧ 0 ≤ I₀ ∧ (∀ x, |h.1 x| ≤ H) ∧
    ∀ t ∈ Icc σ τ, (∀ θ, 3 / 4 ≤ (w (t, θ)).im ∧ ‖w (t, θ)‖ ≤ R ∧ (∀ k, |ck α β k (w (t, θ))| ≤ Cc) ∧ (∀ k, |fderiv ℝ (ck α β k) (w (t, θ)) (dt w (t, θ))| ≤ Cd) ∧ |cur α β (w (t, θ)) (dt w (t, θ))| ≤ Q) ∧
      |∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * cur α β (w (t, θ)) (dθ w (t, θ))| ≤ I₀ ∧ |∫ θ in (0 : ℝ)..L, h.1 θ * cur α β (w (t, θ)) (dt w (t, θ))| ≤ I₀ := by
  have hL := hl.hL
  have hw := hl.hw
  have hKc : IsCompact (Icc σ τ ×ˢ Icc 0 L) := isCompact_Icc.prod isCompact_Icc
  have hsub : Icc σ τ ×ˢ Icc 0 L ⊆ Icc σ τ ×ˢ (univ : Set ℝ) := prod_mono_right (subset_univ _)
  have per : ∀ t ∈ Icc σ τ, ∀ θ, ∃ y ∈ Icc (0 : ℝ) L, w (t, θ) = w (t, y) ∧ dt w (t, θ) = dt w (t, y) := fun t ht θ => by
    have p1 : Function.Periodic (fun θ => w (t, θ)) L := fun θ => hw.periodic t ht θ
    have p2 : Function.Periodic (fun θ => dt w (t, θ)) L := fun θ => by
      have d1 : ∀ θ, HasDerivWithinAt (fun s => w (s, θ)) (dt w (t, θ)) (Icc σ τ) t := fun θ =>
        (((hw.smooth (t, θ) ht).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t θ))).hasDerivWithinAt
      have d2 := (d1 (θ + L)).congr (f₁ := fun s => w (s, θ)) (fun s hs => (hw.periodic s hs θ).symm) (hw.periodic t ht θ).symm
      exact (uniqueDiffOn_Icc hl.hσ t ht).eq_deriv _ d2 (d1 θ)
    obtain ⟨n, hn⟩ : ∃ n : ℤ, θ - n • L ∈ Ico (0 : ℝ) L := by
      obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico hL θ 0
      exact ⟨n, by simpa using hn⟩
    exact ⟨θ - n • L, Ico_subset_Icc_self hn, (p1.sub_zsmul_eq n).symm, (p2.sub_zsmul_eq n).symm⟩
  have bd : ∀ {E : Type} [NormedAddCommGroup E] {f : ℝ × ℝ → E}, ContinuousOn f (Icc σ τ ×ˢ univ) → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc σ τ, ∀ θ ∈ Icc (0 : ℝ) L, ‖f (t, θ)‖ ≤ C := fun hf => by
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hf.mono hsub)
    exact ⟨max C 0, le_max_right _ _, fun t ht θ hθ => (hC (t, θ) ⟨ht, hθ⟩).trans (le_max_left _ _)⟩
  have imp : ∀ r ∈ Icc σ τ ×ˢ (univ : Set ℝ), w r ∈ {z : ℂ | z.im ≠ 0} := fun r hr => (hw.im_pos hr.1 r.2).ne'
  have ho : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
  obtain ⟨R, hR0, hR⟩ := bd hw.cont
  have c1 : ∀ k, ContinuousOn (fun r => ck α β k (w r)) (Icc σ τ ×ˢ univ) := fun k => (ck_smoothOn α β k).continuousOn.comp hw.cont imp
  have c2 : ∀ k, ContinuousOn (fun r => fderiv ℝ (ck α β k) (w r) (dt w r)) (Icc σ τ ×ˢ univ) := fun k =>
    (((ck_smoothOn α β k).continuousOn_fderiv_of_isOpen ho le_rfl).comp hw.cont imp).clm_apply (hw.cont_deriv (1, 0))
  choose a ha0 ha using fun k => bd (c1 k)
  choose b hb0 hb using fun k => bd (c2 k)
  obtain ⟨Q, hQ0, hQ⟩ := bd (hw.cont_cur α β (1, 0))
  obtain ⟨H, hH0, hH⟩ := test_bound hL h
  have hi : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc σ τ) → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc σ τ, |f t| ≤ C := fun hf => by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    exact ⟨max C 0, le_max_right _ _, fun t ht => (hC t ht).trans (le_max_left _ _)⟩
  obtain ⟨I₁, hI₁, j1⟩ := hi (hw.cont_int hL α β (0, 1) (Test.D h).2.1.continuous)
  obtain ⟨I₂, hI₂, j2⟩ := hi (hw.cont_int hL α β (1, 0) h.2.1.continuous)
  refine ⟨R + 1, H, ∑ k, a k, ∑ k, b k, Q, I₁ + I₂, by linarith, hH0, Finset.sum_nonneg fun k _ => ha0 k, Finset.sum_nonneg fun k _ => hb0 k, hQ0, by positivity, hH, fun t ht => ⟨fun θ => ?_, (j1 t ht).trans (by linarith), (j2 t ht).trans (by linarith)⟩⟩
  obtain ⟨y, hy, e1, e2⟩ := per t ht θ
  rw [e1, e2]
  exact ⟨im_tileC (hw.inside t ht y), (hR t ht y hy).trans (by linarith), fun k => (ha k t ht y hy).trans (Finset.single_le_sum (fun k _ => ha0 k) (Finset.mem_univ k)),
    fun k => (hb k t ht y hy).trans (Finset.single_le_sum (fun k _ => hb0 k) (Finset.mem_univ k)), hQ t ht y hy⟩

theorem fk_inv {χ : ℂ → ℝ} {K : Set ℍ} (hχ : SiteF χ K) : ∃ Bf : ℝ, 0 ≤ Bf ∧ ∀ (N : ℕ) (j : Fin (N + 1)) (k : Fin 3), Inv (tg j (siteU (N := N) (fk χ k) j)) Bf := by
  choose B B' h0 _ h1 using fun k => exists_site (siteF_fk hχ k)
  refine ⟨∑ k, B k, Finset.sum_nonneg fun k _ => h0 k, fun N j k => ?_⟩
  obtain ⟨h, -⟩ := h1 k N j
  exact h.mono (Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ k))

/-- **The mean of the position, pointwise**: a combination of the three site functions near the path and everywhere. -/
theorem comb_near {n : ℕ} {χ : ℂ → ℝ} {U : Set ℂ} (hχ : ∀ z ∈ U, χ z = 1) {Bf : ℝ} (hk : ∀ (j : Fin (n + 1)) (k : Fin 3), Inv (tg j (siteU (N := n) (fk χ k) j)) Bf) {ϑ : Cf n → ℝ} {j : Fin (n + 1)} {u : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hn : ∀ z, ϑ z ≠ 1 → ∃ g : W, g • z j ∈ tile ∧ ((g • z j : ℍ) : ℂ) ∈ U ∧ ‖((g • z j : ℍ) : ℂ) - u‖ ≤ ρ) (c : Fin 3 → ℝ) {x D X : ℝ} (hc : ∀ k, |c k| ≤ D) (hx : |x| ≤ X) (e : ∑ k, c k * gk k u = x) (z : Cf n) :
    |∑ k, c k * tg j (siteU (fk χ k) j) z - x| ≤ 2 * D * ρ + (3 * D * Bf + X) * ϑ z ^ 2 := by
  have D0 : 0 ≤ D := (abs_nonneg _).trans (hc 0)
  have X0 : 0 ≤ X := (abs_nonneg _).trans hx
  have B0 : 0 ≤ Bf := (hk j 0).nonneg
  by_cases hz : ϑ z = 1
  · rw [hz]
    have a1 : |∑ k, c k * tg j (siteU (fk χ k) j) z| ≤ 3 * D * Bf := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => show |c k * tg j (siteU (fk χ k) j) z| ≤ D * Bf by rw [abs_mul]; exact mul_le_mul (hc k) ((hk j k).bd z) (abs_nonneg _) D0).trans (le_of_eq ?_))
      simp; ring
    have a2 := abs_sub (∑ k, c k * tg j (siteU (fk χ k) j) z) x
    have a3 : 0 ≤ 2 * D * ρ := by positivity
    linarith
  · obtain ⟨g, g1, g2, g3⟩ := hn z hz
    have hg : g • z ∈ gset j := g1
    have e1 : ∀ k, tg j (siteU (fk χ k) j) z = gk k ((g • z j : ℍ) : ℂ) := fun k => by
      rw [tg_of_mem hg]
      show χ ((g • z j : ℍ) : ℂ) ^ 2 * gk k ((g • z j : ℍ) : ℂ) = _
      rw [hχ _ g2]; ring
    simp only [e1]
    rw [ck_lin c _ u, e, add_sub_cancel_left]
    have b1 : |c 0 * (((g • z j : ℍ) : ℂ) - u).re| ≤ D * ρ := by rw [abs_mul]; exact mul_le_mul (hc 0) ((Complex.abs_re_le_norm _).trans g3) (abs_nonneg _) D0
    have b2 : |c 1 * (((g • z j : ℍ) : ℂ) - u).im| ≤ D * ρ := by rw [abs_mul]; exact mul_le_mul (hc 1) ((Complex.abs_im_le_norm _).trans g3) (abs_nonneg _) D0
    have b3 := abs_add_le (c 0 * (((g • z j : ℍ) : ℂ) - u).re) (c 1 * (((g • z j : ℍ) : ℂ) - u).im)
    have b4 : 0 ≤ (3 * D * Bf + X) * ϑ z ^ 2 := by positivity
    linarith

end loc

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.consts
#print axioms RH.GravityLaw.UnfoldedOnly.comb_near
