import Vendor.Whole.Jan01.ThesisCh11.Closes
import Vendor.Whole.Jan01.ClosedSums.Closed

/-!
# The chance to be at a place of the network changes only by what goes along the ways

**Tom's idea** (thesis, chapter 11, §11.2.4): chances are kept because the motion `e^{−itB}` of the network is unitary in the masses of its places.

That is a law of the whole. Here is the law at each place. Let `H` be a real matrix on the places with `m_i H_ij = m_j H_ji`, and `ψ` a wave that moves by `ψ' = −i H ψ`. `H` may be the step `B` of the network, as in the chapter, or the energy `N − B`.

* `flux`: what goes from `i` to `j`: `−2 m_i H_ij Im(ψ̄_i ψ_j)`. `flux_back`: from `j` to `i` it is the opposite.
* **`network_current`**: `m_i |ψ_i|²` changes at each place by what flows in less what flows out (`RH.ClosedSums.div`, over all pairs of places).
* **`network_balanced`**: nothing goes where there is no way, and the changes add up to zero over each joined piece. **`network_keeps`**: so the whole `Σ m_i |ψ_i|²` is kept.
* **`flip_moves`**, **`flip_current`**: the chapter's motion `e^{−itB₂(167)}ψ` moves by this law, with the masses of 167. `RH.ThesisCh11.flip_born` is its sum over the whole.

**What was there**, used by name: `RH.ClosedSums.balanced_div`, the one law behind what a closed space cannot hold; `RH.ThesisCh11.detailed_balance`. The same law on the crystal is `RH.NightSpace.HopCurrent.hop_current`: its hop is a real matrix of the same kind, and this theorem asks for no crystal. That the one follows from the other is not put in Lean here.

**What it teaches.** A particle on the network of supersingular curves cannot leave one curve and be at another without having gone along the isogenies between them. The masses are what makes the flow out of one end of a way the flow into the other.

**Triviality check.** One line at each place, `∂_t |ψ|² = 2 Im(ψ̄ Hψ)`, and the tree's `balanced_div`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightQuantum.NetworkCurrent

open Matrix Finset RH.ClosedSums
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] (m : ι → ℝ) (H : Matrix ι ι ℝ)

/-- **What goes from `i` to `j`.** -/
def flux (ψ : ι → ℂ) (e : ι × ι) : ℝ := -(2 * m e.1 * H e.1 e.2 * (conj (ψ e.1) * ψ e.2).im)

variable {m H} (hb : ∀ i j, m i * H i j = m j * H j i)

include hb

omit [Fintype ι] in
/-- From the other end it is the opposite. -/
theorem flux_back (ψ : ι → ℂ) (i j : ι) : flux m H ψ (j, i) = -flux m H ψ (i, j) := by
  have h1 : (conj (ψ j) * ψ i).im = -(conj (ψ i) * ψ j).im := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have h2 := hb i j
  simp only [flux, h1]
  linear_combination (-2 * (conj (ψ i) * ψ j).im) * h2

/-- What flows out of a place less what flows in is what goes along its ways, counted with half from each end. -/
theorem div_flux (ψ : ι → ℂ) (i : ι) : div Prod.fst Prod.snd (fun e => flux m H ψ e / 2) i = ∑ j, flux m H ψ (i, j) := by
  classical
  simp only [div, Fintype.sum_prod_type, sum_sub_distrib]
  have a : ∑ x, ∑ y, (if x = i then flux m H ψ (x, y) / 2 else 0) = ∑ y, flux m H ψ (i, y) / 2 := by
    rw [sum_comm]; exact sum_congr rfl fun y _ => by rw [sum_ite_eq' univ i, if_pos (mem_univ i)]
  have b : ∑ x, ∑ y, (if y = i then flux m H ψ (x, y) / 2 else 0) = -∑ y, flux m H ψ (i, y) / 2 := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun x _ => by rw [sum_ite_eq' univ i, if_pos (mem_univ i), flux_back hb ψ i x]; ring
  calc _ = ∑ y, flux m H ψ (i, y) / 2 - -∑ y, flux m H ψ (i, y) / 2 := by
        have k := congrArg₂ (fun x y : ℝ => x - y) a b
        convert k
    _ = _ := by rw [sub_neg_eq_add, ← sum_add_distrib]; exact sum_congr rfl fun y _ => by ring

/-- **The chance at each place changes by what flows in less what flows out.** -/
theorem network_current {ψ : ℝ → ι → ℂ} {t : ℝ} (hψ : ∀ i, HasDerivAt (fun s => ψ s i) (-Complex.I * ∑ j, (H i j : ℂ) * ψ t j) t) (i : ι) :
    HasDerivAt (fun s => m i * ‖ψ s i‖ ^ 2) (-div Prod.fst Prod.snd (fun e => flux m H (ψ t) e / 2) i) t := by
  refine ((hψ i).norm_sq.const_mul (m i)).congr_deriv ?_
  rw [div_flux hb, Complex.inner]
  have e : conj (ψ t i) * (-Complex.I * ∑ j, (H i j : ℂ) * ψ t j) = -Complex.I * ∑ j, (H i j : ℂ) * (conj (ψ t i) * ψ t j) := by
    rw [mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun j _ => by ring
  have r : (-Complex.I * ∑ j, (H i j : ℂ) * (conj (ψ t i) * ψ t j)).re = ∑ j, H i j * (conj (ψ t i) * ψ t j).im := by
    have : ∀ z : ℂ, (-Complex.I * z).re = z.im := fun z => by simp
    rw [this, Complex.im_sum]; exact sum_congr rfl fun j _ => by rw [Complex.im_ofReal_mul]
  rw [mul_comm (-Complex.I * ∑ j, (H i j : ℂ) * ψ t j), e, r]
  simp only [flux, sum_neg_distrib, neg_neg]
  rw [← mul_assoc, mul_sum]
  exact sum_congr rfl fun j _ => by ring

omit hb in
/-- **The changes add up to zero over each joined piece of the network.** -/
theorem network_balanced (ψ : ι → ℂ) : Balanced Prod.fst Prod.snd {e : ι × ι | H e.1 e.2 ≠ 0} (div Prod.fst Prod.snd fun e => flux m H ψ e / 2) :=
  balanced_div fun e he => by
    have h : H e.1 e.2 = 0 := not_not.1 he
    rw [flux, h]; ring

/-- **The whole is kept.** -/
theorem network_keeps {ψ : ℝ → ι → ℂ} {t : ℝ} (hψ : ∀ i, HasDerivAt (fun s => ψ s i) (-Complex.I * ∑ j, (H i j : ℂ) * ψ t j) t) :
    HasDerivAt (fun s => ∑ i, m i * ‖ψ s i‖ ^ 2) 0 t := by
  have h := HasDerivAt.fun_sum fun i (_ : i ∈ univ) => network_current hb hψ i
  refine h.congr_deriv ?_
  simp only [div_flux hb, sum_neg_distrib]
  have a : ∑ i, ∑ j, flux m H (ψ t) (i, j) = -∑ i, ∑ j, flux m H (ψ t) (i, j) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => flux_back hb _ i j
  linarith

omit hb

/-! ## The chapter's motion at 167 -/

open RH.ThesisCh11.Closes

/-- The step at 2 over the real numbers. -/
def B2 : Matrix (Fin 15) (Fin 15) ℝ := RH.Connect.BrandtGolden.brandt167.map (Int.cast : ℤ → ℝ)

/-- The chapter's motion of a wave. -/
def flip (ψ : Fin 15 → ℂ) (t : ℝ) : Fin 15 → ℂ := NormedSpace.exp ((-(t : ℂ) * Complex.I) • Bc) *ᵥ ψ

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra in
/-- **The chapter's motion is a motion by this law.** -/
theorem flip_moves (ψ : Fin 15 → ℂ) (t : ℝ) (i : Fin 15) : HasDerivAt (fun s => flip ψ s i) (-Complex.I * ∑ j, (B2 i j : ℂ) * flip ψ t j) t := by
  have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • (-Complex.I • Bc))) ((-Complex.I • Bc) * NormedSpace.exp ((t : ℂ) • (-Complex.I • Bc))) t :=
    (HasDerivAt.scomp t (hasDerivAt_exp_smul_const' (𝕂 := ℂ) (-Complex.I • Bc) (t : ℂ)) (hasDerivAt_id t).ofReal_comp).congr_deriv (by rw [Complex.ofReal_one, one_smul]; rfl)
  have e : ∀ s : ℝ, (-(s : ℂ) * Complex.I) • Bc = (s : ℂ) • (-Complex.I • Bc) := fun s => by rw [smul_smul]; congr 1; ring
  let L : Matrix (Fin 15) (Fin 15) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M => (M *ᵥ ψ) i
      map_add' := fun M N => by rw [add_mulVec]; rfl
      map_smul' := fun c M => by rw [smul_mulVec]; rfl }
  have h2 := L.hasFDerivAt.comp_hasDerivAt t h1
  have f : (fun s => flip ψ s i) = L ∘ fun s : ℝ => NormedSpace.exp ((s : ℂ) • (-Complex.I • Bc)) := funext fun s => by
    show (NormedSpace.exp ((-(s : ℂ) * Complex.I) • Bc) *ᵥ ψ) i = _
    rw [e]; rfl
  rw [f]
  refine h2.congr_deriv ?_
  show (((-Complex.I • Bc) * NormedSpace.exp ((t : ℂ) • (-Complex.I • Bc))) *ᵥ ψ) i = _
  rw [Matrix.smul_mul, smul_mulVec, ← mulVec_mulVec, ← e, Pi.smul_apply, smul_eq_mul]
  congr 1

/-- **At 167**: the chance at each curve, with its mass, changes only along the isogenies. -/
theorem flip_current (ψ : Fin 15 → ℂ) (t : ℝ) (i : Fin 15) :
    HasDerivAt (fun s => wR i * ‖flip ψ s i‖ ^ 2) (-div Prod.fst Prod.snd (fun e => flux wR B2 (flip ψ t) e / 2) i) t :=
  network_current (fun i j => by
    have := RH.ThesisCh11.detailed_balance i j
    simp only [wR, B2, Matrix.map_apply]
    exact_mod_cast this) (flip_moves ψ t) i

end RH.NightQuantum.NetworkCurrent

#print axioms RH.NightQuantum.NetworkCurrent.flux_back
#print axioms RH.NightQuantum.NetworkCurrent.network_current
#print axioms RH.NightQuantum.NetworkCurrent.network_balanced
#print axioms RH.NightQuantum.NetworkCurrent.network_keeps
#print axioms RH.NightQuantum.NetworkCurrent.flip_moves
#print axioms RH.NightQuantum.NetworkCurrent.flip_current
