import Vendor.Whole.Dec23.CubeGlue.CubeFlux

/-!
# The 4D partition function is a sum over fluxes

`Face L` is the set of faces of the periodic lattice `(ℤ/L)⁴` and `wilsonPartitionFunction 2 L β` the partition function of its Wilson action.

* **`flux_sum`**: for `β > 0` and every `L` it is, up to the constant `(e^{−β} Z_β)^{#faces}`, the absolutely convergent sum over all assignments
  `k : Face L → ℕ` of a flux to each face, with weight `∏_p (k_p + 1) κ_{k_p}(β)` times `fluxAmp k`, the integral of `∏_p χ_{k_p}` over all links.
* **`flux_even`**: an assignment contributes only if the fluxes of the faces that meet at a link have an even sum, at every link: the odd fluxes form
  closed surfaces.
* **`fluxAmp_cube`**: on assignments that vanish outside the six faces of one cube, `fluxAmp` is `1/(a + 1)⁴` if the six fluxes are equal to `a`, and
  zero otherwise.

Why it is here: it puts the gluing of `RH.CubeGlue.cube_flux` and `RH.CubeGlue.four_cubes` inside the partition function of the 4D Wilson action. For a
general assignment `fluxAmp` is an integral and not a product over cubes.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CubeGlue

open MeasureTheory StatementsV3 YMCentre.Toy2D RH.YangMillsTheta
open YMIRBasin.ConcreteHaar (negOne)
open YMCentre.Compactified (halfReTr)

/-! ## Products of series -/

/-- A finite product of absolutely convergent series over `ι` is a series over the choices of one term from each. -/
def ProdSeries (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] : Prop := ∀ f : ι → ℕ → 𝕜, (∀ i, Summable fun k => ‖f i k‖) →
  (Summable fun k : ι → ℕ => ∏ i, ‖f i (k i)‖) ∧ HasSum (fun k : ι → ℕ => ∏ i, f i (k i)) (∏ i, ∑' k, f i k)

variable {𝕜 : Type} [RCLike 𝕜]

theorem prodSeries_equiv (α γ : Type) [Fintype γ] (e : α ≃ γ) (ih : @ProdSeries 𝕜 _ α (Fintype.ofEquiv γ e.symm)) : ProdSeries 𝕜 γ := by
  intro f hf
  letI := Fintype.ofEquiv γ e.symm
  obtain ⟨h1, h2⟩ := ih (fun a => f (e a)) fun a => hf (e a)
  let E : (γ → ℕ) ≃ (α → ℕ) := e.symm.arrowCongr (Equiv.refl ℕ)
  have hE : ∀ (k : γ → ℕ) (a : α), E k a = k (e a) := fun k a => rfl
  constructor
  · refine ((E.summable_iff (f := fun k : α → ℕ => ∏ a, ‖f (e a) (k a)‖)).2 h1).congr fun k => ?_
    simp only [Function.comp_apply, hE]; exact Equiv.prod_comp e fun b => ‖f b (k b)‖
  · have h := (E.hasSum_iff (f := fun k : α → ℕ => ∏ a, f (e a) (k a))).2 h2
    rw [Equiv.prod_comp e fun b => ∑' k, f b k] at h
    refine h.congr_fun fun k => ?_
    simp only [Function.comp_apply, hE]; exact (Equiv.prod_comp e fun b => f b (k b)).symm

theorem prodSeries_empty : ProdSeries 𝕜 PEmpty := by
  intro f _
  refine ⟨(hasSum_fintype _).summable, ?_⟩
  convert hasSum_fintype (fun k : PEmpty → ℕ => ∏ i, f i (k i)) using 1
  simp

theorem prod_two {γ : Type} {u : ℕ → 𝕜} {v : γ → 𝕜} {s : 𝕜} (hu : Summable fun n => ‖u n‖) (hv : Summable fun k => ‖v k‖) (h : HasSum v s) :
    (Summable fun x : ℕ × γ => ‖u x.1‖ * ‖v x.2‖) ∧ HasSum (fun x : ℕ × γ => u x.1 * v x.2) ((∑' n, u n) * s) := by
  have hp : Summable fun x : ℕ × γ => ‖u x.1‖ * ‖v x.2‖ :=
    Summable.mul_of_nonneg (f := fun n => ‖u n‖) (g := fun k => ‖v k‖) hu hv (fun n => norm_nonneg (u n)) fun k => norm_nonneg (v k)
  have hq : Summable fun x : ℕ × γ => u x.1 * v x.2 := Summable.of_norm (hp.congr fun x => (norm_mul _ _).symm)
  have h0 : HasSum u (∑' n, u n) := (Summable.of_norm hu).hasSum
  exact ⟨hp, HasSum.mul h0 h hq⟩

/-- A choice for each element of `Option α` is a choice for `none` and one for each element of `α`. -/
def optChoice (α : Type) : (Option α → ℕ) ≃ ℕ × (α → ℕ) where
  toFun k := (k none, fun a => k (some a))
  invFun x o := o.elim x.1 x.2
  left_inv k := by funext o; cases o <;> rfl
  right_inv x := rfl

theorem prodSeries_option (α : Type) [Fintype α] (ih : ProdSeries 𝕜 α) : ProdSeries 𝕜 (Option α) := by
  intro f hf
  obtain ⟨h1, h2⟩ := ih (fun a => f (some a)) fun a => hf (some a)
  have h1' : Summable fun k : α → ℕ => ‖∏ a, f (some a) (k a)‖ := h1.congr fun k => (norm_prod _ _).symm
  have h3 := prod_two (u := f none) (v := fun k : α → ℕ => ∏ a, f (some a) (k a)) (hf none) h1' h2
  have e1 : (fun k : Option α → ℕ => ∏ i, ‖f i (k i)‖)
      = (fun x : ℕ × (α → ℕ) => ‖f none x.1‖ * ‖∏ a, f (some a) (x.2 a)‖) ∘ optChoice α := by
    funext k
    rw [Fintype.prod_option, Function.comp_apply, norm_prod]; rfl
  have e2 : (fun k : Option α → ℕ => ∏ i, f i (k i)) = (fun x : ℕ × (α → ℕ) => f none x.1 * ∏ a, f (some a) (x.2 a)) ∘ optChoice α := by
    funext k
    rw [Fintype.prod_option]; rfl
  constructor
  · rw [e1]; exact (Equiv.summable_iff (optChoice α)).2 h3.1
  · rw [e2, Fintype.prod_option]; exact (Equiv.hasSum_iff (optChoice α)).2 h3.2

theorem prodSeries (ι : Type) [Fintype ι] : ProdSeries 𝕜 ι :=
  Fintype.induction_empty_option (P := fun α _ => ProdSeries 𝕜 α) prodSeries_equiv prodSeries_empty prodSeries_option ι

/-! ## The sum over fluxes -/

variable {N L : ℕ}

/-- A face of the lattice: a site and two directions in order. -/
abbrev Face (L : ℕ) : Type := LatticeSite L × {p : Fin 4 × Fin 4 // p.1 < p.2}

/-- The holonomy of a face. -/
def hol (U : LatticeConfig N L) (p : Face L) : SUN N := plaquetteHolonomy U p.1 p.2.1.1 p.2.1.2

theorem continuous_face (p : Face L) : Continuous fun U : LatticeConfig N L => hol U p := continuous_hol p.1 p.2.1.1 p.2.1.2

variable [NeZero L]

/-- The integral over all links of the characters of all faces, with flux `k p` through the face `p`. -/
def fluxAmp (k : Face L → ℕ) : ℝ := ∫ U, ∏ p, chiK (k p) (hol U p) ∂latticeHaar 2 L

/-- The Wilson weight, face by face. -/
theorem wilson_weight (β : ℝ) (U : LatticeConfig 2 L) :
    Real.exp (-wilsonAction 2 L β U) = Real.exp (-β) ^ Fintype.card (Face L) * ∏ p, plaqWeight β (hol U p) := by
  have h1 : ∑ x : LatticeSite L, localWilsonDensity 2 L U x = ∑ p : Face L, (1 - halfReTr (hol U p)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 := Finset.sum_subtype (F := inferInstance) (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2) (p := fun p => p.1 < p.2) (by simp)
      fun p => 1 - halfReTr (plaquetteHolonomy U x p.1 p.2)
    rw [Finset.sum_filter, Fintype.sum_prod_type] at h2
    refine Eq.trans ?_ h2
    simp only [localWilsonDensity, Finset.sum_filter]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by simp [halfReTr]
  unfold plaqWeight
  rw [wilsonAction, h1, ← Real.exp_sum, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- **The 4D partition function is a sum over fluxes through its faces.** -/
theorem flux_sum {β : ℝ} (hβ : 0 < β) :
    HasSum (fun k : Face L → ℕ => (∏ p, ((k p : ℝ) + 1) * kappa β (k p)) * fluxAmp k)
      (wilsonPartitionFunction 2 L β / (Real.exp (-β) * Zβ β) ^ Fintype.card (Face L)) := by
  have hc : ∀ k : Face L → ℕ, Continuous fun U : LatticeConfig 2 L => ∏ p, aW β (k p) * chiK (k p) (hol U p) := fun k =>
    continuous_finsetProd _ fun p _ => continuous_const.mul ((continuous_chiK _).comp (continuous_face p))
  have hb : ∀ (k : Face L → ℕ) (U : LatticeConfig 2 L), ‖∏ p, aW β (k p) * chiK (k p) (hol U p)‖ ≤ ∏ p, ‖aW β (k p) * 3 ^ k p‖ := fun k U => by
    rw [norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun p _ => ?_
    rw [Real.norm_eq_abs (aW β (k p) * 3 ^ k p), abs_mul (aW β (k p)) (3 ^ k p), abs_of_nonneg (show (0 : ℝ) ≤ 3 ^ k p by positivity)]
    exact norm_aW_chiK_le (k p) _
  have hs := (prodSeries (Face L) (fun _ k => aW β k * 3 ^ k) fun _ => (summable_aW hβ).congr fun k => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 3 ^ k by positivity)]).1
  have h := hasSum_integral_of_summable_integral_norm (μ := latticeHaar 2 L)
    (F := fun (k : Face L → ℕ) (U : LatticeConfig 2 L) => ∏ p, aW β (k p) * chiK (k p) (hol U p))
    (fun k => integrable_of_continuous_of_compact _ (hc k))
    (Summable.of_nonneg_of_le (fun k => integral_nonneg fun U => norm_nonneg _) (fun k => integral_norm_le_of_le _ (hb k)) hs)
  have e1 : ∀ U : LatticeConfig 2 L, ∑' k : Face L → ℕ, ∏ p, aW β (k p) * chiK (k p) (hol U p) = ∏ p, plaqWeight β (hol U p) := fun U => by
    have := (prodSeries (Face L) (fun p k => aW β k * chiK k (hol U p)) fun p =>
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_aW_chiK_le k _) (summable_aW hβ)).2.tsum_eq
    rw [this]
    exact Finset.prod_congr rfl fun p _ => (hasSum_plaqWeight hβ _).tsum_eq
  simp only [e1] at h
  have hZ : wilsonPartitionFunction 2 L β = Real.exp (-β) ^ Fintype.card (Face L) * ∫ U, ∏ p, plaqWeight β (hol U p) ∂latticeHaar 2 L := by
    rw [wilsonPartitionFunction, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun U => wilson_weight β U)
  have hne : Zβ β ^ Fintype.card (Face L) ≠ 0 := pow_ne_zero _ (Zβ_pos β).ne'
  have hne' : Real.exp (-β) ^ Fintype.card (Face L) ≠ 0 := pow_ne_zero _ (Real.exp_pos _).ne'
  have h' := h.div_const (Zβ β ^ Fintype.card (Face L))
  rw [hZ, mul_pow, mul_div_mul_left _ _ hne']
  refine h'.congr_fun fun k => ?_
  have e2 : ∀ U : LatticeConfig 2 L, ∏ p, aW β (k p) * chiK (k p) (hol U p) = (∏ p, aW β (k p)) * ∏ p, chiK (k p) (hol U p) := fun U =>
    Finset.prod_mul_distrib
  simp only [e2]
  rw [integral_const_mul, fluxAmp, mul_div_right_comm]
  congr 1
  rw [eq_div_iff hne, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => by rw [aW_eq_kappa]; ring

/-! ## The fluxes at a link -/

/-- How many times the link `l` is on the boundary of the face `p`. -/
def meets (p : Face L) (l : Link L) : ℕ :=
  (if (p.1, p.2.1.1) = l then 1 else 0) + (if (latticeShift p.1 p.2.1.1, p.2.1.2) = l then 1 else 0)
    + (if (latticeShift p.1 p.2.1.2, p.2.1.1) = l then 1 else 0) + if (p.1, p.2.1.2) = l then 1 else 0

theorem negOne_comm (g : SUN 2) (e : ℕ) : g * negOne ^ e = negOne ^ e * g := by
  have h : Commute g negOne := Subtype.ext (by simp [negOne])
  exact (h.pow_right e).eq

theorem negOne_pow_inv (e : ℕ) : (negOne ^ e)⁻¹ = negOne ^ e := by
  have h : negOne * negOne = (1 : SUN 2) := Subtype.ext (by simp [negOne])
  rw [← inv_pow, inv_eq_of_mul_eq_one_left h]

/-- Changing the sign of a link changes the sign of the faces that meet it. -/
theorem hol_flip (U : LatticeConfig 2 L) (l : Link L) (p : Face L) : hol (setLink U l (negOne * U l.1 l.2)) p = negOne ^ meets p l * hol U p := by
  have h : ∀ y ν, setLink U l (negOne * U l.1 l.2) y ν = negOne ^ (if (y, ν) = l then 1 else 0) * U y ν := fun y ν => by
    by_cases hl : (y, ν) = l
    · subst hl; simp [setLink]
    · simp [setLink, hl]
  simp only [hol, plaquetteHolonomy, h, meets, mul_inv_rev, negOne_pow_inv, pow_add]
  generalize (if (p.1, p.2.1.1) = l then 1 else 0) = a
  generalize (if (latticeShift p.1 p.2.1.1, p.2.1.2) = l then 1 else 0) = b
  generalize (if (latticeShift p.1 p.2.1.2, p.2.1.1) = l then 1 else 0) = c
  generalize (if (p.1, p.2.1.2) = l then 1 else 0) = d
  generalize U p.1 p.2.1.1 = A
  generalize U (latticeShift p.1 p.2.1.1) p.2.1.2 = B
  generalize (U (latticeShift p.1 p.2.1.2) p.2.1.1)⁻¹ = C
  generalize (U p.1 p.2.1.2)⁻¹ = D
  calc negOne ^ a * A * (negOne ^ b * B) * (C * negOne ^ c) * (D * negOne ^ d)
      = negOne ^ a * (A * negOne ^ b) * B * (C * negOne ^ c) * (D * negOne ^ d) := by group
    _ = negOne ^ a * negOne ^ b * (A * B * C * negOne ^ c) * (D * negOne ^ d) := by rw [negOne_comm A b]; group
    _ = negOne ^ a * negOne ^ b * negOne ^ c * (A * B * C * D * negOne ^ d) := by rw [negOne_comm (A * B * C) c]; group
    _ = _ := by rw [negOne_comm (A * B * C * D) d]; group

/-- **Flux is conserved modulo two at every link**: an assignment contributes only if the fluxes that meet at each link have an even sum. -/
theorem flux_even {k : Face L → ℕ} (h : fluxAmp k ≠ 0) (l : Link L) : Even (∑ p, k p * meets p l) := by
  by_contra hodd
  refine h ?_
  have hc : Continuous fun U : LatticeConfig 2 L => ∏ p, chiK (k p) (hol U p) :=
    continuous_finsetProd _ fun p _ => (continuous_chiK _).comp (continuous_face p)
  have h1 := integral_mulLink l hc negOne
  have h2 : ∀ U : LatticeConfig 2 L, ∏ p, chiK (k p) (hol (setLink U l (negOne * U l.1 l.2)) p) = -∏ p, chiK (k p) (hol U p) := fun U => by
    simp only [hol_flip, chiK_negOne_pow_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, (Nat.not_even_iff_odd.1 hodd).neg_one_pow, neg_one_mul]
  simp only [h2, integral_neg] at h1
  have h3 : -fluxAmp k = fluxAmp k := h1
  linarith

/-! ## One cube -/

/-- **The amplitude of a cube.** If the flux vanishes outside the six faces of the cube at `x` in the directions `μ < ν < ρ`, the amplitude is
`1/(a + 1)⁴` when the six fluxes are equal to `a`, and zero otherwise. -/
theorem fluxAmp_cube (hL : 2 ≤ L) (x : LatticeSite L) {μ ν ρ : Fin 4} (h12 : μ < ν) (h23 : ν < ρ) {k : Face L → ℕ}
    (hk : ∀ p : Face L, p ≠ (latticeShift x ρ, ⟨(μ, ν), h12⟩) → p ≠ (x, ⟨(μ, ρ), h12.trans h23⟩) → p ≠ (latticeShift x μ, ⟨(ν, ρ), h23⟩) →
      p ≠ (latticeShift x ν, ⟨(μ, ρ), h12.trans h23⟩) → p ≠ (x, ⟨(ν, ρ), h23⟩) → p ≠ (x, ⟨(μ, ν), h12⟩) → k p = 0) :
    fluxAmp k = if (k (latticeShift x ρ, ⟨(μ, ν), h12⟩) = k (x, ⟨(μ, ρ), h12.trans h23⟩)
        ∧ k (latticeShift x ρ, ⟨(μ, ν), h12⟩) = k (latticeShift x μ, ⟨(ν, ρ), h23⟩)
        ∧ k (latticeShift x ρ, ⟨(μ, ν), h12⟩) = k (latticeShift x ν, ⟨(μ, ρ), h12.trans h23⟩)
        ∧ k (latticeShift x ρ, ⟨(μ, ν), h12⟩) = k (x, ⟨(ν, ρ), h23⟩)) ∧ k (latticeShift x ρ, ⟨(μ, ν), h12⟩) = k (x, ⟨(μ, ν), h12⟩)
      then 1 / ((k (latticeShift x ρ, ⟨(μ, ν), h12⟩) : ℝ) + 1) ^ 4 else 0 := by
  rw [← cube_flux hL h12.ne (h12.trans h23).ne h23.ne x, fluxAmp]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  have s1 := shift_ne hL x ρ
  have s2 := shift_ne hL x μ
  have s3 := shift_ne hL x ν
  have n1 := h12.ne
  have n2 := h23.ne
  have n3 := (h12.trans h23).ne
  let S : Finset (Face L) := {(latticeShift x ρ, ⟨(μ, ν), h12⟩), (x, ⟨(μ, ρ), h12.trans h23⟩), (latticeShift x μ, ⟨(ν, ρ), h23⟩),
    (latticeShift x ν, ⟨(μ, ρ), h12.trans h23⟩), (x, ⟨(ν, ρ), h23⟩), (x, ⟨(μ, ν), h12⟩)}
  have hS : ∏ p ∈ S, chiK (k p) (hol U p) = ∏ p, chiK (k p) (hol U p) := by
    refine Finset.prod_subset (Finset.subset_univ _) fun p _ hp => ?_
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    rw [hk p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2, chiK_zero]
  simp only
  rw [← hS]
  simp only [S]
  rw [Finset.prod_insert, Finset.prod_insert, Finset.prod_insert, Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton]
  · rfl
  all_goals simp [Prod.ext_iff, s1, s2, s3, s1.symm, s2.symm, s3.symm, n1, n2, n3, n1.symm, n2.symm, n3.symm]

end RH.CubeGlue
