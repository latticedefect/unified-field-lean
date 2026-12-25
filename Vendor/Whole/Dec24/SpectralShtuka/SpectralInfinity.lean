import Vendor.Whole.Dec24.SpectralShtuka.SpectralLegs
import OAI.NumberTheory.Transcendence.Arith.Place.Product
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-!
# SpectralInfinity: Beal's archimedean terms `j` and `fee` on the shtuka

The archimedean side of OpenAI's Beal spectral inequality (`OAI.NumberTheory.Beal.Spectral`): for an input `s`, each
embedding `σ : K → ℂ` gives the metric `Xi σ = 1 + Tᴴ T` on `ℂ²`, `T` the rows of `s.L` under `σ`;
`j = 𝔼_σ ½ log det Xi σ`, and at a finite place `v` the flag's fee
`S v = 𝔼_σ fee(Xi σ)`, `fee M = ¼ log det M + ½ log (α M⁻¹ α)` (Tom: "chase the archimedean terms j and fee too").

* **`fee` is a slope deficit at `∞`.** With `α^⊥ = (−α₁, α₀)`, the vector of the flag's `cross` (`cross_eq_dot`),
  `α M⁻¹ α = (α^⊥ M α^⊥)/det M` (`quad_inv`), so `fee M = ½ log ‖α^⊥ M α^⊥‖ − ¼ log ‖det M‖` (`fee_eq`): the log length
  of `α^⊥` in the metric minus half the log covolume `½ log det M`. It does not see a scalar rescaling of the metric
  (`fee_smul_one`), as a slope deficit should not.
* **On Beal's metric the length of `α^⊥` is the size of `cross` on the rows.** `Xi σ` is positive definite
  (`Xi_posDef`) and `α^⊥ Xi α^⊥ = |α^⊥|² + Σ_r |σ(cross(L_r))|²` (`perp_Xi_perp`); the slot rows are the Galois
  conjugates of the input, `cross(L_{slot τ}) = τ(cross x)` (`cross_slot`). So
  `fee(Xi σ) ≥ log |σ τ(cross x)| − ¼ log det Xi σ` (`fee_Xi_ge`) and `S v ≥ 𝔼_σ log |σ(cross x)| − j/2`
  (`S_ge`).
* **The product formula joins the finite fit to the archimedean terms.** For `c ∈ 𝓞_K` and any finite place
  `v`, `𝔼_σ log |σ c| ≥ −weight_v log |c|_v` (`expect_log_ge`; OpenAI's `Place.product_formula`, `Place.finsum_split`,
  `Emb.expect_place`, `FinPlace.abv_le_one`); Beal's fit at `v` gives `−log |cross x|_v ≥ c_v` (`fits_le_neg_log`).
  Hence, for every number field, every input and every finite place with `cross x ≠ 0`:
  `weight_v · c_v ≤ S v + j/2` (`weight_mul_c_le`): the leg's drop in degree at `v` is paid for by the archimedean
  slope deficit and half the archimedean degree. At `ℚ`, with `c_v = k log p`: `k log p ≤ S v + j/2`
  (`level_le_rat`), for an input lying in the flag's lattice `flagLattice` (`fits_mem`).
* **`j` and the balance at `∞`.** For the scalar metric `c⁻¹ · 1` on forms, the tree's `∞` scale `c` on points,
  `j = −log c` (`j_scalar`), and the flags' modification `flagsInf` is balanced with `∞` as a leg exactly when
  `j = Σ_v w_v`, Beal's total finite weight (`flagsInf_balancedInf_iff_j`).
-/

set_option autoImplicit false

namespace RH.SpectralShtuka

open RH.AbsoluteShtuka RH.CdBalance RH.BsdRank OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Matrix NumberField
open scoped BigOperators ComplexOrder

/-! ## 12. `fee` is a slope deficit at `∞` -/

section Fee

variable (F : Spectral.Flag)

/-- The vector of the flag's `cross`: `α^⊥ = (−α₁, α₀)`. -/
def perp : Fin 2 → ℤ := ![-(F.mat 0 1), F.mat 0 0]

/-- `α^⊥` in `ℂ²`. -/
def perpC : Fin 2 → ℂ := fun i => (perp F i : ℂ)

/-- **`cross` is the dot product with `α^⊥`.** -/
theorem cross_eq_dot {R : Type*} [CommRing R] (z : Fin 2 → R) :
    F.cross z = (fun i => (perp F i : R)) ⬝ᵥ z := by
  simp [Spectral.Flag.cross, perp, dotProduct, Fin.sum_univ_two]
  ring

/-- `|α^⊥|² = α₀² + α₁² ≥ 1`: the flag's line is a nonzero integer vector. -/
theorem one_le_normSq_alpha : (1 : ℤ) ≤ F.mat 0 0 ^ 2 + F.mat 0 1 ^ 2 := by
  have h := det_eq F
  by_contra hlt
  have h0 : F.mat 0 0 = 0 ∧ F.mat 0 1 = 0 := by
    constructor <;> nlinarith [sq_nonneg (F.mat 0 0), sq_nonneg (F.mat 0 1)]
  rw [h0.1, h0.2] at h
  simp at h

/-- **The inverse metric on `α` is the metric on `α^⊥` over the determinant.** -/
theorem quad_inv (M : Matrix (Fin 2) (Fin 2) ℂ) (hd : M.det ≠ 0) (a : Fin 2 → ℂ) :
    (a ᵥ* M⁻¹) ⬝ᵥ a = (![-a 1, a 0] ⬝ᵥ (M *ᵥ ![-a 1, a 0])) / M.det := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply]
  field_simp
  ring

theorem perpC_eq : ![-((F.mat 0 1 : ℤ) : ℂ), ((F.mat 0 0 : ℤ) : ℂ)] = perpC F := by
  funext i
  fin_cases i <;> simp [perpC, perp]

/-- **`fee` is a slope deficit at `∞`**: `fee M = ½ log ‖α^⊥ M α^⊥‖ − ¼ log ‖det M‖`. -/
theorem fee_eq (M : Matrix (Fin 2) (Fin 2) ℂ) (hd : M.det ≠ 0) (hq : perpC F ⬝ᵥ (M *ᵥ perpC F) ≠ 0) :
    F.fee M = Real.log ‖perpC F ⬝ᵥ (M *ᵥ perpC F)‖ / 2 - Real.log ‖M.det‖ / 4 := by
  have hq' := quad_inv M hd (fun i => ((F.mat 0 i : ℤ) : ℂ))
  rw [perpC_eq] at hq'
  rw [Spectral.Flag.fee]
  rw [hq', norm_div, Real.log_div (norm_ne_zero_iff.2 hq) (norm_ne_zero_iff.2 hd)]
  ring

/-- **`fee` does not see a scalar rescaling of the metric**: `fee(c · 1) = ½ log |α|²`. -/
theorem fee_smul_one (c : ℂ) (hc : c ≠ 0) :
    F.fee (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = Real.log ((F.mat 0 0 ^ 2 + F.mat 0 1 ^ 2 : ℤ) : ℝ) / 2 := by
  have hpos : (0 : ℝ) < ((F.mat 0 0 ^ 2 + F.mat 0 1 ^ 2 : ℤ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le one_pos (one_le_normSq_alpha F)
  have hq : perpC F ⬝ᵥ ((c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ perpC F) =
      c * (((F.mat 0 0 ^ 2 + F.mat 0 1 ^ 2 : ℤ) : ℝ) : ℂ) := by
    simp [perpC, perp, dotProduct, Fin.sum_univ_two, Matrix.smul_mulVec, Matrix.one_mulVec]
    ring
  have hd : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = c ^ 2 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hq0 : c * (((F.mat 0 0 ^ 2 + F.mat 0 1 ^ 2 : ℤ) : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero hc (by exact_mod_cast hpos.ne')
  rw [fee_eq F _ (by rw [hd]; exact pow_ne_zero 2 hc) (by rw [hq]; exact hq0), hq, hd, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hpos.le,
    Real.log_mul (norm_ne_zero_iff.2 hc) hpos.ne', Real.log_pow]
  push_cast
  ring

end Fee

/-! ## 13. Beal's metric `Xi` on the cross vector -/

section Xi

variable {K : Type} [Field K] [NumberField K] (s : Spectral.Input K) (σ : K →+* ℂ) (F : Spectral.Flag)

theorem Xi_eq : s.Xi σ = 1 + (s.L.map fun x => σ x)ᴴ * (s.L.map fun x => σ x) := rfl

/-- **Beal's metric is positive definite.** -/
theorem Xi_posDef : (s.Xi σ).PosDef := by
  rw [Xi_eq]
  exact Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self _)

theorem det_Xi_ne_zero : (s.Xi σ).det ≠ 0 := (Xi_posDef s σ).det_pos.ne'

theorem star_perpC : star (perpC F) = perpC F := by
  funext i
  simp [perpC]

theorem mulVec_perpC (r : Fin s.m ⊕ Fin 2) :
    ((s.L.map fun x => σ x) *ᵥ perpC F) r = σ (F.cross fun i => (s.L r i : K)) := by
  rw [cross_eq_dot]
  simp only [Matrix.mulVec, dotProduct, perpC, Fin.sum_univ_two, Matrix.map_apply, map_add, map_mul, map_intCast]
  ring

/-- **On Beal's metric, `α^⊥` has length² `|α^⊥|² + Σ_r |σ(cross(L_r))|²`.** -/
theorem perp_Xi_perp :
    perpC F ⬝ᵥ (s.Xi σ *ᵥ perpC F) =
      (((F.mat 0 0 ^ 2 + F.mat 0 1 ^ 2 : ℤ) : ℝ) +
        ∑ r, Complex.normSq (σ (F.cross fun i => (s.L r i : K))) : ℝ) := by
  rw [Xi_eq, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_perpC]
  have h1 : perpC F ⬝ᵥ perpC F = (((F.mat 0 0 ^ 2 + F.mat 0 1 ^ 2 : ℤ) : ℝ) : ℂ) := by
    simp [perpC, perp, dotProduct, Fin.sum_univ_two]
    ring
  have h2 : star ((s.L.map fun x => σ x) *ᵥ perpC F) ⬝ᵥ ((s.L.map fun x => σ x) *ᵥ perpC F) =
      ((∑ r, Complex.normSq (σ (F.cross fun i => (s.L r i : K))) : ℝ) : ℂ) := by
    rw [dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Pi.star_apply, mulVec_perpC, Complex.normSq_eq_conj_mul_self]
    rfl
  rw [h1, h2]
  push_cast
  ring

/-- The real length² of `α^⊥` in Beal's metric. -/
noncomputable def quadXi : ℝ :=
  ((F.mat 0 0 ^ 2 + F.mat 0 1 ^ 2 : ℤ) : ℝ) + ∑ r, Complex.normSq (σ (F.cross fun i => (s.L r i : K)))

theorem one_le_quadXi : 1 ≤ quadXi s σ F := by
  have h1 : (1 : ℝ) ≤ ((F.mat 0 0 ^ 2 + F.mat 0 1 ^ 2 : ℤ) : ℝ) := by exact_mod_cast one_le_normSq_alpha F
  have h2 : 0 ≤ ∑ r, Complex.normSq (σ (F.cross fun i => (s.L r i : K))) :=
    Finset.sum_nonneg fun r _ => Complex.normSq_nonneg _
  unfold quadXi
  linarith

/-- **`fee` on Beal's metric**: `fee(Xi σ) = ½ log(|α^⊥|² + Σ_r |σ(cross(L_r))|²) − ¼ log ‖det Xi σ‖`. -/
theorem fee_Xi : F.fee (s.Xi σ) = Real.log (quadXi s σ F) / 2 - Real.log ‖(s.Xi σ).det‖ / 4 := by
  have hq : perpC F ⬝ᵥ (s.Xi σ *ᵥ perpC F) = (quadXi s σ F : ℂ) := by rw [perp_Xi_perp]; rfl
  have hpos : 0 < quadXi s σ F := lt_of_lt_of_le one_pos (one_le_quadXi s σ F)
  rw [fee_eq F _ (det_Xi_ne_zero s σ) (by rw [hq]; exact_mod_cast hpos.ne'), hq, Complex.norm_real,
    Real.norm_of_nonneg hpos.le]

/-- **The slot rows are the Galois conjugates of the input**: `cross(L_{slot τ}) = τ(cross x)`. -/
theorem cross_slot (τ : Gal(K/ℚ)) :
    F.cross (fun i => (s.L (s.slot τ) i : K)) = τ (F.cross fun i => (s.x i : K)) := by
  have h := s.slot_eq τ
  simp only [Spectral.Flag.cross, map_sub, map_mul, map_intCast]
  rw [h 0, h 1]

/-- **`fee` bounds the size of the input's cross at `∞`**: `fee(Xi σ) ≥ log |σ τ(cross x)| − ¼ log ‖det Xi σ‖`. -/
theorem fee_Xi_ge (τ : Gal(K/ℚ)) (hc : F.cross (fun i => (s.x i : K)) ≠ 0) :
    Real.log ‖σ (τ (F.cross fun i => (s.x i : K)))‖ - Real.log ‖(s.Xi σ).det‖ / 4 ≤ F.fee (s.Xi σ) := by
  rw [fee_Xi]
  have hne : σ (τ (F.cross fun i => (s.x i : K))) ≠ 0 := by
    rw [map_ne_zero, map_ne_zero]; exact hc
  have hn : 0 < ‖σ (τ (F.cross fun i => (s.x i : K)))‖ := norm_pos_iff.2 hne
  have hle : ‖σ (τ (F.cross fun i => (s.x i : K)))‖ ^ 2 ≤ quadXi s σ F := by
    have hterm : Complex.normSq (σ (F.cross fun i => (s.L (s.slot τ) i : K))) ≤
        ∑ r, Complex.normSq (σ (F.cross fun i => (s.L r i : K))) :=
      Finset.single_le_sum (f := fun r => Complex.normSq (σ (F.cross fun i => (s.L r i : K))))
        (fun r _ => Complex.normSq_nonneg _) (Finset.mem_univ (s.slot τ))
    rw [cross_slot, Complex.normSq_eq_norm_sq] at hterm
    have h1 : (0 : ℝ) ≤ ((F.mat 0 0 ^ 2 + F.mat 0 1 ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast le_trans zero_le_one (one_le_normSq_alpha F)
    unfold quadXi
    linarith
  have hlog : 2 * Real.log ‖σ (τ (F.cross fun i => (s.x i : K)))‖ ≤ Real.log (quadXi s σ F) := by
    have e : Real.log (‖σ (τ (F.cross fun i => (s.x i : K)))‖ ^ 2) =
        2 * Real.log ‖σ (τ (F.cross fun i => (s.x i : K)))‖ := by
      rw [Real.log_pow]; norm_num
    rw [← e]
    exact Real.log_le_log (pow_pos hn 2) hle
  linarith

/-- **Beal's `S v` bounds the input's cross at `∞` on average**: `S v ≥ 𝔼_σ log |σ(cross x)| − j/2`. -/
theorem S_ge (v : FinPlace K) (hc : (s.flag v).cross (fun i => (s.x i : K)) ≠ 0) :
    (𝔼 σ : K →+* ℂ, Real.log ‖σ ((s.flag v).cross fun i => (s.x i : K))‖) - s.j / 2 ≤ s.S v := by
  have h : ∀ σ : K →+* ℂ, Real.log ‖σ ((s.flag v).cross fun i => (s.x i : K))‖ -
      Real.log ‖(s.Xi σ).det‖ / 4 ≤ (s.flag v).fee (s.Xi σ) := fun σ => by
    simpa using fee_Xi_ge s σ (s.flag v) 1 hc
  have hj : s.j / 2 = 𝔼 σ : K →+* ℂ, Real.log ‖(s.Xi σ).det‖ / 4 := by
    rw [Spectral.Input.j, Finset.expect_div]
    congr 1
    funext σ
    ring
  rw [hj, ← Finset.expect_sub_distrib, Spectral.Input.S]
  exact Finset.expect_le_expect fun σ _ => h σ

end Xi

/-! ## 14. The product formula joins the finite fit to the archimedean terms -/

section ProductFormula

variable {K : Type} [Field K] [NumberField K]

/-- `𝔼_σ log |σ c|` is the weighted sum over the infinite places. -/
theorem expect_log_eq (c : K) :
    (𝔼 σ : K →+* ℂ, Real.log ‖σ c‖) =
      ∑ w : InfinitePlace K, (Place.inf w).weight * Real.log ((Place.inf w).abv c) := by
  have h := Emb.expect_place (K := K) none (fun v => Real.log (v.abv c))
  have hg : Function.HasFiniteSupport (fun v : Place K =>
      if v.base = none then v.weight * Real.log (v.abv c) else 0) := by
    refine (Set.Finite.subset (s := Set.range Place.inf) (Set.finite_range _) ?_)
    intro v hv
    cases v with
    | inf w => exact ⟨w, rfl⟩
    | fin u => exact absurd (if_neg (by simp [Place.base])) hv
  rw [Place.finsum_split hg] at h
  simp only [Place.base_inf, if_true, Place.base_fin, reduceCtorEq, if_false, finsum_zero, add_zero] at h
  exact (Finset.expect_congr rfl fun σ _ => rfl).trans h

/-- **The product formula from `∞`.** For an algebraic integer `c` and a finite place `v`,
`𝔼_σ log |σ c| ≥ −weight_v log |c|_v`: the other finite places only add. -/
theorem expect_log_ge (c : 𝓞 K) (v : FinPlace K) :
    -((Place.fin v).weight * Real.log (v.abv (c : K))) ≤ 𝔼 σ : K →+* ℂ, Real.log ‖σ (c : K)‖ := by
  have hf : Function.HasFiniteSupport (fun u : Place K => u.weight * Real.log (u.abv (c : K))) :=
    (Filter.eventually_cofinite.mp (Place.eventually_log (c : K))).subset fun u hu h0 => hu (by simp [h0])
  have hpf := Place.product_formula (c : K)
  rw [Place.finsum_split hf] at hpf
  rw [expect_log_eq]
  have hnp : ∀ u : FinPlace K, 0 ≤ -((Place.fin u).weight * Real.log ((Place.fin u).abv (c : K))) := fun u => by
    have hw := (Place.fin u).weight_pos
    have hl : Real.log ((Place.fin u).abv (c : K)) ≤ 0 :=
      Real.log_nonpos ((Place.fin u).abv.nonneg _) (u.abv_le_one c)
    nlinarith
  have hsub : (Function.support fun u : FinPlace K => -((Place.fin u).weight * Real.log ((Place.fin u).abv (c : K))))
      ⊆ Place.fin ⁻¹' (Function.support fun u : Place K => u.weight * Real.log (u.abv (c : K))) := by
    intro u hu
    simpa using hu
  have hfin : Function.HasFiniteSupport
      fun u : FinPlace K => -((Place.fin u).weight * Real.log ((Place.fin u).abv (c : K))) :=
    (Set.Finite.preimage Place.fin_injective.injOn hf).subset hsub
  have hsingle := single_le_finsum v hfin hnp
  rw [finsum_neg_distrib] at hsingle
  have key : -((Place.fin v).weight * Real.log ((Place.fin v).abv (c : K))) ≤
      ∑ w : InfinitePlace K, (Place.inf w).weight * Real.log ((Place.inf w).abv (c : K)) := by
    linarith
  exact key

/-- The `p` of a place's `p`-adic size: `p^{−c/log p} = e^{−c}`. -/
theorem rpow_neg_div_log {p : ℕ} (hp : 1 < p) (c : ℝ) : (p : ℝ) ^ (-(c / Real.log p)) = Real.exp (-c) := by
  have hlog : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hp)).ne'
  rw [Real.rpow_def_of_pos (by exact_mod_cast (zero_lt_one.trans hp))]
  congr 1
  field_simp

/-- **Beal's fit at a finite place makes the input's cross small there**: `−log |cross x|_v ≥ c_v`. -/
theorem fits_le_neg_log (F : Spectral.Flag) (v : FinPlace K) (x : Fin 2 → 𝓞 K)
    (h : F.Fits v (fun i => (x i : K))) (hc : F.cross (fun i => (x i : K)) ≠ 0) :
    F.c ≤ -Real.log (v.abv (F.cross fun i => (x i : K))) := by
  have hv := h.2.val
  rw [VBound, FinPlace.norm_embedding, Spectral.Flag.slope, map_div₀,
    rpow_neg_div_log v.resPrime.property.one_lt] at hv
  have hpiv : F.pivot (fun i => (x i : K)) = ((F.pivot x : 𝓞 K) : K) := by
    simp [Spectral.Flag.pivot]
  have hpl : v.abv (F.pivot fun i => (x i : K)) ≤ 1 := by rw [hpiv]; exact v.abv_le_one _
  have hpp : 0 < v.abv (F.pivot fun i => (x i : K)) := v.abv.pos h.1
  have hcp : 0 < v.abv (F.cross fun i => (x i : K)) := v.abv.pos hc
  rw [div_le_iff₀ hpp] at hv
  have hle : v.abv (F.cross fun i => (x i : K)) ≤ Real.exp (-F.c) := by
    nlinarith [Real.exp_pos (-F.c)]
  have := Real.log_le_log hcp hle
  rw [Real.log_exp] at this
  linarith

/-- **The leg is paid for at `∞`.** For every number field, every Beal input and every finite place `v` at which the
input's cross is nonzero: `weight_v · c_v ≤ S v + j/2`. The fit's drop in degree at `v` is bounded by the archimedean
slope deficit `S v` and half the archimedean degree `j`, by the product formula. -/
theorem weight_mul_c_le (s : Spectral.Input K) (v : FinPlace K)
    (hc : (s.flag v).cross (fun i => (s.x i : K)) ≠ 0) :
    (Place.fin v).weight * (s.flag v).c ≤ s.S v + s.j / 2 := by
  set F := s.flag v
  have hcross : F.cross (fun i => (s.x i : K)) = ((F.cross s.x : 𝓞 K) : K) := by
    simp [Spectral.Flag.cross]
  have hfit := fits_le_neg_log F v s.x (s.fits v) hc
  have hpf := expect_log_ge (F.cross s.x) v
  rw [← hcross] at hpf
  have hS := S_ge s v hc
  have hw := (Place.fin v).weight_pos
  have : (Place.fin v).weight * F.c ≤ -((Place.fin v).weight * Real.log (v.abv (F.cross fun i => (s.x i : K)))) := by
    nlinarith
  linarith

/-- **At `ℚ`**: with the fit's weight `c_v = k log p`, `k log p ≤ S v + j/2`. -/
theorem level_le_rat (s : Spectral.Input ℚ) (v : FinPlace ℚ) (k : ℕ) (hck : (s.flag v).c = k * Real.log v.resPrime.val)
    (hc : (s.flag v).cross (fun i => (s.x i : ℚ)) ≠ 0) :
    k * Real.log v.resPrime.val ≤ s.S v + s.j / 2 := by
  have h := weight_mul_c_le s v hc
  rw [show (Place.fin v).weight = 1 from weight_rat v, one_mul, hck] at h
  exact h

end ProductFormula

/-! ## 15. `j` and the balance at `∞` -/

section Balance

/-- **`j` of a scalar metric**: for the metric `c⁻¹ · 1` on forms, `½ log ‖det‖ = −log c`. -/
theorem j_scalar (c : ℝ) (hc : 0 < c) :
    Real.log ‖(((c : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ / 2 = -Real.log c := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, norm_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hc.le, Real.log_pow, Real.log_inv]
  push_cast
  ring

/-- **The flags are balanced with `∞` as a leg exactly when `j` is the total finite weight.** With the scalar metric
`c⁻¹ · 1` on forms (the tree's scale `c` at `∞` on points) and `w_v = k_v log p_v`, the modification `flagsInf` is balanced
exactly when Beal's `j` equals `Σ_v w_v`. -/
theorem flagsInf_balancedInf_iff_j (flag : FinPlace ℚ → Spectral.Flag) (k : FinPlace ℚ → ℕ)
    (S : Finset (FinPlace ℚ)) (hw : ∀ v ∈ S, (flag v).w = k v * Real.log (pr v)) (c : ℝ) (hc : 0 < c) :
    (flagsInf flag k S c hc).BalancedInf ↔
      Real.log ‖(((c : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ / 2 = ∑ v ∈ S, (flag v).w := by
  rw [flagsInf_balancedInf_iff flag k S hw c hc, j_scalar c hc]
  constructor
  · rintro rfl
    rw [Real.log_exp]
    ring
  · intro h
    rw [← Real.exp_log hc]
    congr 1
    linarith

end Balance

end RH.SpectralShtuka
