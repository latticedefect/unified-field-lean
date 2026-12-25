import Mathlib
import Vendor.Whole.Dec24.ThetaEveryRank.Weighted

/-!
# Hecke's theorem at every rank

Tom, 2026-12-25. For every `n` and every even unimodular `L ⊂ ℝⁿ` for `½ x · y` (`EvenUni`, the tree's
`RH.GlobalShtuka.IsEvenUnimodular` word for word), `n = 8k` and `Θ_L(τ) = Σ_{x ∈ L} e^{πiτ (x · x)/2}` is a modular form of
weight `4k` for `SL₂(ℤ)` whose `q^m` coefficient is `#{x ∈ L : x · x = 4m}` (`hecke_every_rank`).

* `hecke_submodule`: the same for a lattice of `EuclideanSpace ℝ (Fin n)` in the corpus' terms (`EvenNormSq`, `Unimodular`).
* `cpow_half`: the automorphy factor `(τ/i)^{n/2}` of `thetaSeries_transform_S` is `τ^{n/2}`, from `8 ∣ n`
  (`RH.WittSixteen.RankN.dvd_eight_of_theta`).
* `latMF`, `latMF_apply`, `latMF_coeff`: the form, its values and its coefficients, at any weight `w` with `n = 2w`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThetaEveryRank

open SPPort.SpherePacking.RankN SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify RH.WittSixteen.RankN
open Complex UpperHalfPlane
open scoped RealInnerProductSpace MatrixGroups ModularForm CongruenceSubgroup

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- `(τ/i)^{n/2} = τ^{n/2}` when `8 ∣ n`. -/
theorem cpow_half (h8 : 8 ∣ n) {w : ℤ} (hw : (n : ℤ) = 2 * w) (τ : ℂ) :
    (τ / Complex.I) ^ ((n : ℂ) / 2) = τ ^ w := by
  obtain ⟨k, rfl⟩ := h8
  obtain rfl : w = ((4 * k : ℕ) : ℤ) := by push_cast at hw ⊢; omega
  rw [show ((8 * k : ℕ) : ℂ) / 2 = ((4 * k : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast, div_pow,
    pow_mul Complex.I 4 k, Complex.I_pow_four, one_pow, div_one, zpow_natCast]

/-! ## 1. Lattices of `EuclideanSpace ℝ (Fin n)` -/

theorem one_bound (v : ℝⁿ) : ‖(1 : ℂ)‖ ≤ 1 * (1 + ‖v‖ ^ 2) := by
  rw [norm_one, one_mul]
  nlinarith [sq_nonneg ‖v‖]

/-- **Hecke's theorem at every rank**, for a lattice of `EuclideanSpace ℝ (Fin n)`. -/
theorem hecke_submodule (L₀ : Submodule ℤ ℝⁿ) [DiscreteTopology L₀] [IsZLattice ℝ L₀] (hE : EvenNormSq L₀)
    (hU : Unimodular L₀) {w : ℤ} (hw : (n : ℤ) = 2 * w) :
    ∃ f : ModularForm 𝒮ℒ w, (∀ z : ℍ, f z = thetaSeries L₀ z) ∧
      ∀ m, (qExpansion 1 f).coeff m = ((shell L₀ m).card : ℂ) := by
  have h8 : 8 ∣ n := dvd_eight_of_theta L₀ hE hU
  obtain ⟨f, hf, hc⟩ := exists_modularForm (wSeries L₀ fun _ => 1) w (wSeries_add_one L₀ hE)
    (fun τ hτ => by rw [wSeries_one, wSeries_one, theta_S L₀ hE hU hτ, cpow_half h8 hw])
    (wSeries_differentiableAt L₀ one_bound) (hasSum_wSeries L₀ hE one_bound)
  exact ⟨f, fun z => by rw [hf, wSeries_one], fun m => by rw [hc]; simp⟩

/-! ## 2. Lattices of `ℝⁿ` for `½ x · y` -/

/-- `L` is even unimodular for `½ x · y`: `RH.GlobalShtuka.IsEvenUnimodular`, word for word. -/
def EvenUni (L : AddSubgroup (Fin n → ℝ)) : Prop :=
  (∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z) ∧ ∀ x : Fin n → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L

/-- The number of `x ∈ L` with `x · x = 4m`. -/
def cnt (L : AddSubgroup (Fin n → ℝ)) (m : ℕ) : ℕ := Set.ncard {x | x ∈ L ∧ x ⬝ᵥ x = 4 * (m : ℝ)}

/-- `Θ_L(τ) = Σ_{x ∈ L} e^{πiτ (x · x)/2}`. -/
def Theta (L : AddSubgroup (Fin n → ℝ)) (τ : ℂ) : ℂ :=
  ∑' x : L, Complex.exp ((Real.pi : ℂ) * Complex.I * ((((x : Fin n → ℝ) ⬝ᵥ (x : Fin n → ℝ)) / 2 : ℝ) : ℂ) * τ)

variable {L : AddSubgroup (Fin n → ℝ)}

theorem theta_eq_series (L : AddSubgroup (Fin n → ℝ)) (τ : ℂ) : Theta L τ = thetaSeries (latRR L) τ := by
  let e : L ≃ latRR L := Equiv.ofBijective (fun x => ⟨embRL (x : Fin n → ℝ), embRL_mem_latRR x.2⟩)
    ⟨fun x y h => Subtype.ext (embRL_injective (congrArg Subtype.val h)), fun v => by
      obtain ⟨x, hx, h⟩ := mem_latRR.1 v.2
      exact ⟨⟨x, hx⟩, Subtype.ext h⟩⟩
  rw [Theta, thetaSeries, ← e.tsum_eq]
  refine tsum_congr fun x => ?_
  show _ = Complex.exp ((Real.pi : ℂ) * Complex.I * ((‖embRL (x : Fin n → ℝ)‖ ^ 2 : ℝ) : ℂ) * τ)
  rw [norm_embRL_sq]

theorem image_shell (L : AddSubgroup (Fin n → ℝ)) [DiscreteTopology (latRR L)] (m : ℕ) :
    embRL '' {x | x ∈ L ∧ x ⬝ᵥ x = 4 * (m : ℝ)} = (shell (latRR L) m : Set ℝⁿ) := by
  ext v
  rw [Finset.mem_coe, mem_shell]
  constructor
  · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
    refine ⟨embRL_mem_latRR hx, ?_⟩
    rw [norm_embRL_sq, hn]
    ring
  · rintro ⟨hv, hn⟩
    obtain ⟨x, hx, rfl⟩ := mem_latRR.1 hv
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    rw [norm_embRL_sq] at hn
    linarith

theorem card_shell (L : AddSubgroup (Fin n → ℝ)) [DiscreteTopology (latRR L)] (m : ℕ) :
    (shell (latRR L) m).card = cnt L m := by
  rw [cnt, ← Set.ncard_image_of_injective _ embRL_injective, image_shell, Set.ncard_coe_finset]

theorem count_finite (hL : EvenUni L) (m : ℕ) : {x | x ∈ L ∧ x ⬝ᵥ x = 4 * (m : ℝ)}.Finite := by
  have := discreteTopology_latRR hL.1
  have h : (embRL '' {x | x ∈ L ∧ x ⬝ᵥ x = 4 * (m : ℝ)}).Finite := by
    rw [image_shell]
    exact Finset.finite_toSet _
  exact h.of_finite_image embRL_injective.injOn

theorem cnt_zero (hL : EvenUni L) : cnt L 0 = 1 := by
  have := discreteTopology_latRR hL.1
  rw [← card_shell, shell_zero, Finset.card_singleton]

/-- **`8 ∣ n`**, every `n` (`n = 0` included). -/
theorem rank_dvd (hL : EvenUni L) : 8 ∣ n := by
  have := discreteTopology_latRR hL.1
  have := isZLattice_latRR hL.1 hL.2
  exact dvd_eight_of_theta (latRR L) (evenNormSq_latRR hL.1) (unimodular_latRR hL.1 hL.2)

/-- **Hecke's theorem**, at any weight `w` with `n = 2w`. -/
theorem hecke (hL : EvenUni L) {w : ℤ} (hw : (n : ℤ) = 2 * w) :
    ∃ f : ModularForm 𝒮ℒ w, (∀ z : ℍ, f z = Theta L z) ∧ ∀ m, (qExpansion 1 f).coeff m = (cnt L m : ℂ) := by
  have := discreteTopology_latRR hL.1
  have := isZLattice_latRR hL.1 hL.2
  obtain ⟨f, hf, hc⟩ := hecke_submodule (latRR L) (evenNormSq_latRR hL.1) (unimodular_latRR hL.1 hL.2) hw
  exact ⟨f, fun z => by rw [hf, theta_eq_series], fun m => by rw [hc, card_shell]⟩

/-- **Hecke's theorem at every rank.** For every `n` and every even unimodular `L ⊂ ℝⁿ`, `n = 8k` and `Θ_L` is a modular
form of weight `4k` for `Γ(1)`, with `q^m` coefficient `#{x ∈ L : x · x = 4m}` and constant term `1`. -/
theorem hecke_every_rank (hL : EvenUni L) :
    ∃ k : ℕ, n = 8 * k ∧ ∃ f : ModularForm Γ(1) (4 * (k : ℤ)),
      (∀ z : ℍ, f z = Theta L z) ∧
      (∀ m : ℕ, (qExpansion 1 f).coeff m = (Set.ncard {x | x ∈ L ∧ x ⬝ᵥ x = 4 * (m : ℝ)} : ℂ)) ∧
      (qExpansion 1 f).coeff 0 = 1 := by
  obtain ⟨k, hk⟩ := rank_dvd hL
  have h := hecke hL (w := 4 * (k : ℤ)) (by rw [hk]; push_cast; ring)
  rw [← CongruenceSubgroup.Gamma_one_coe_eq_SL] at h
  obtain ⟨f, hf, hc⟩ := h
  exact ⟨k, hk, f, hf, hc, by rw [hc, cnt_zero hL, Nat.cast_one]⟩

/-- The theta form of `L` at weight `w = n/2`. -/
def latMF (hL : EvenUni L) {w : ℤ} (hw : (n : ℤ) = 2 * w) : ModularForm 𝒮ℒ w := (hecke hL hw).choose

theorem latMF_apply (hL : EvenUni L) {w : ℤ} (hw : (n : ℤ) = 2 * w) (z : ℍ) : latMF hL hw z = Theta L z :=
  (hecke hL hw).choose_spec.1 z

theorem latMF_coeff (hL : EvenUni L) {w : ℤ} (hw : (n : ℤ) = 2 * w) (m : ℕ) :
    (qExpansion 1 (latMF hL hw)).coeff m = (cnt L m : ℂ) := (hecke hL hw).choose_spec.2 m

end RH.ThetaEveryRank

#print axioms RH.ThetaEveryRank.cpow_half
#print axioms RH.ThetaEveryRank.one_bound
#print axioms RH.ThetaEveryRank.hecke_submodule
#print axioms RH.ThetaEveryRank.theta_eq_series
#print axioms RH.ThetaEveryRank.image_shell
#print axioms RH.ThetaEveryRank.card_shell
#print axioms RH.ThetaEveryRank.count_finite
#print axioms RH.ThetaEveryRank.cnt_zero
#print axioms RH.ThetaEveryRank.rank_dvd
#print axioms RH.ThetaEveryRank.hecke
#print axioms RH.ThetaEveryRank.hecke_every_rank
#print axioms RH.ThetaEveryRank.latMF_apply
#print axioms RH.ThetaEveryRank.latMF_coeff
