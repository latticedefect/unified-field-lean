import Mathlib
import Vendor.Whole.Dec24.WittSixteen.RankEight.ThetaN

/-!
# Weighted theta series at every rank, and the modular form of a pair of laws

Tom, 2026-12-25 (Hecke's theorem at every rank). The rank-8, 16 and 24 copies of the Sphere-Packing corpus each prove
the modular-form layer at one weight. This file has it once, for every `n`, on the dimension-generic transform layer
`WittSixteen/RankEight/SPn/`.

* **`exists_modularForm`**: a function `F` on `ℍ` with `F(τ + 1) = F(τ)`, `F(−1/τ) = τ^w F(τ)`, holomorphic, with a
  `q`-expansion `Σ a_m q^m`, is a modular form of weight `w` for `SL₂(ℤ)` with coefficients `a_m`.
* **`wSeries L c`**: `Σ_{v ∈ L} c(v) e^{πiτ‖v‖²}` for a coefficient with `‖c(v)‖ ≤ K (1 + ‖v‖²)`. It is holomorphic
  (`wSeries_differentiableAt`), and for `L` even its `q^m` coefficient is the finite sum of `c` over the shell
  `‖v‖² = 2m` (`hasSum_wSeries`). `c = 1` is the theta series, `c(v) = ⟨v, a⟩² − ⟨v, b⟩²` the harmonic one.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThetaEveryRank

open SPPort.SpherePacking.RankN SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify RH.WittSixteen.RankN
open Complex UpperHalfPlane
open scoped RealInnerProductSpace MatrixGroups ModularForm Manifold

/-! ## 1. A modular form from the two laws -/

theorem slash_T_of_periodic (F : ℂ → ℂ) (w : ℤ) (hT : ∀ τ : ℂ, F (τ + 1) = F τ) :
    (fun z : ℍ => F z) ∣[w] ModularGroup.T = fun z : ℍ => F z := by
  funext τ
  rw [ModularForm.slash_action_eq'_iff, UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
  have h10 : ((ModularGroup.T 1 0 : ℤ) : ℂ) = 0 := by simp [ModularGroup.T]
  have h11 : ((ModularGroup.T 1 1 : ℤ) : ℂ) = 1 := by simp [ModularGroup.T]
  rw [h10, h11]
  push_cast
  rw [add_comm, hT]
  simp

theorem slash_S_of_law (F : ℂ → ℂ) (w : ℤ) (hS : ∀ τ : ℂ, 0 < τ.im → F (-1 / τ) = τ ^ w * F τ) :
    (fun z : ℍ => F z) ∣[w] ModularGroup.S = fun z : ℍ => F z := by
  funext τ
  rw [ModularForm.slash_action_eq'_iff, UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk]
  have h10 : ((ModularGroup.S 1 0 : ℤ) : ℂ) = 1 := by simp [ModularGroup.S]
  have h11 : ((ModularGroup.S 1 1 : ℤ) : ℂ) = 0 := by simp [ModularGroup.S]
  rw [h10, h11, show (-(τ : ℂ))⁻¹ = -1 / τ by rw [inv_neg, neg_div, one_div], hS _ τ.im_pos, one_mul, add_zero]

/-- **A modular form from its two laws and its `q`-expansion.** -/
theorem exists_modularForm (F : ℂ → ℂ) (w : ℤ) (hT : ∀ τ : ℂ, F (τ + 1) = F τ)
    (hS : ∀ τ : ℂ, 0 < τ.im → F (-1 / τ) = τ ^ w * F τ)
    (hd : ∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℂ F τ) {a : ℕ → ℂ}
    (hq : ∀ τ : ℍ, HasSum (fun m : ℕ => a m • Function.Periodic.qParam 1 (τ : ℂ) ^ m) (F τ)) :
    ∃ f : ModularForm 𝒮ℒ w, (∀ z : ℍ, f z = F z) ∧ ∀ m, (qExpansion 1 f).coeff m = a m := by
  have hsl : ∀ γ : SL(2, ℤ), (fun z : ℍ => F z) ∣[w] γ = fun z : ℍ => F z := fun γ =>
    SlashInvariantForm.slash_action_generators_SL2Z (slash_S_of_law F w hS) (slash_T_of_periodic F w hT) γ
  let f : ModularForm 𝒮ℒ w :=
    { toFun := fun z : ℍ => F z
      slash_action_eq' := fun A hA => by
        obtain ⟨A, rfl⟩ := hA
        exact hsl A
      holo' := by
        rw [UpperHalfPlane.mdifferentiable_iff]
        refine DifferentiableOn.congr (f := F) (fun z hz => (hd z hz).differentiableWithinAt) fun z hz => ?_
        simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
      bdd_at_cusps' := fun hc => by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hsl γ]
        exact UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion one_pos hq }
  exact ⟨f, fun _ => rfl, fun m =>
    (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL (f := f) hq m).symm⟩

/-! ## 2. Weighted theta series -/

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

variable (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n) → ℂ)

/-- `c(v) e^{πiτ‖v‖²}`. -/
def wTerm (τ : ℂ) (z : L) : ℂ := c (z : ℝⁿ) * thetaTerm L τ z

/-- `Σ_{v ∈ L} c(v) e^{πiτ‖v‖²}`. -/
def wSeries (τ : ℂ) : ℂ := ∑' z : L, wTerm L c τ z

theorem wSeries_one (τ : ℂ) : wSeries L (fun _ => 1) τ = thetaSeries L τ :=
  tsum_congr fun _ => one_mul _

theorem mul_exp_le {y : ℝ} (hy : 0 < y) {s : ℝ} (hs : 0 ≤ s) :
    (1 + s) * Real.exp (-Real.pi * s * y) ≤ (1 + 2 / (Real.pi * y)) * Real.exp (-Real.pi * s * (y / 2)) := by
  have hpy : 0 < Real.pi * y := mul_pos Real.pi_pos hy
  have h1 : Real.pi * y / 2 * s + 1 ≤ Real.exp (Real.pi * y / 2 * s) := Real.add_one_le_exp _
  have hsplit : Real.exp (-Real.pi * s * y) =
      Real.exp (-(Real.pi * y / 2 * s)) * Real.exp (-Real.pi * s * (y / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have hC : 0 ≤ 1 + 2 / (Real.pi * y) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hC)
  have h2 : 2 / (Real.pi * y) * (Real.pi * y / 2 * s) = s := by field_simp
  have h3 : 0 ≤ Real.pi * y / 2 * s := by positivity
  have h4 : 0 ≤ 2 / (Real.pi * y) := by positivity
  nlinarith

variable {c} {K : ℝ}

/-- **The weighted terms are dominated by a Gaussian**, uniformly on `Im τ ≥ y`. -/
theorem norm_wTerm_le (hc : ∀ v, ‖c v‖ ≤ K * (1 + ‖v‖ ^ 2)) {y : ℝ} (hy : 0 < y) {τ : ℂ} (hτ : y ≤ τ.im) (z : L) :
    ‖wTerm L c τ z‖ ≤ K * (1 + 2 / (Real.pi * y)) * Real.exp (-Real.pi * (‖(z : ℝⁿ)‖ ^ 2) * (y / 2)) := by
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (hc 0)
  have hs : 0 ≤ ‖(z : ℝⁿ)‖ ^ 2 := by positivity
  have hθ : ‖thetaTerm L τ z‖ ≤ Real.exp (-Real.pi * (‖(z : ℝⁿ)‖ ^ 2) * y) := by
    rw [norm_thetaTerm]
    apply Real.exp_le_exp.2
    have : 0 ≤ Real.pi * ‖(z : ℝⁿ)‖ ^ 2 := by positivity
    nlinarith
  rw [wTerm, norm_mul]
  calc ‖c (z : ℝⁿ)‖ * ‖thetaTerm L τ z‖
      ≤ (K * (1 + ‖(z : ℝⁿ)‖ ^ 2)) * Real.exp (-Real.pi * (‖(z : ℝⁿ)‖ ^ 2) * y) :=
        mul_le_mul (hc _) hθ (norm_nonneg _) (by positivity)
    _ = K * ((1 + ‖(z : ℝⁿ)‖ ^ 2) * Real.exp (-Real.pi * (‖(z : ℝⁿ)‖ ^ 2) * y)) := by ring
    _ ≤ K * ((1 + 2 / (Real.pi * y)) * Real.exp (-Real.pi * (‖(z : ℝⁿ)‖ ^ 2) * (y / 2))) :=
        mul_le_mul_of_nonneg_left (mul_exp_le hy hs) hK
    _ = _ := by ring

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem summable_majorant (K : ℝ) {y : ℝ} (hy : 0 < y) :
    Summable fun z : L => K * (1 + 2 / (Real.pi * y)) * Real.exp (-Real.pi * (‖(z : ℝⁿ)‖ ^ 2) * (y / 2)) := by
  have h := (summable_thetaTerm (L := L) (τ := (Complex.I : ℂ) * ((y / 2 : ℝ) : ℂ))
    (by simpa using hy)).norm
  refine Summable.mul_left _ (h.congr fun z => ?_)
  rw [norm_thetaTerm]
  simp

theorem summable_wTerm (hc : ∀ v, ‖c v‖ ≤ K * (1 + ‖v‖ ^ 2)) {τ : ℂ} (hτ : 0 < τ.im) : Summable (wTerm L c τ) :=
  Summable.of_norm_bounded (summable_majorant L K hτ) (norm_wTerm_le L hc hτ le_rfl)

theorem wSeries_differentiableAt (hc : ∀ v, ‖c v‖ ≤ K * (1 + ‖v‖ ^ 2)) (z : ℂ) (hz : 0 < z.im) :
    DifferentiableAt ℂ (wSeries L c) z := by
  have hy : 0 < z.im / 2 := by linarith
  let U : Set ℂ := {w : ℂ | z.im / 2 < w.im}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hzU : z ∈ U := by show z.im / 2 < z.im; linarith
  have hterm : ∀ x : L, DifferentiableOn ℂ (fun w : ℂ => wTerm L c w x) U := by
    intro x
    unfold wTerm thetaTerm
    fun_prop
  exact ((Complex.differentiableOn_tsum_of_summable_norm (summable_majorant L K hy) hterm hUopen
    fun x w hw => norm_wTerm_le L hc hy (le_of_lt hw) x) z hzU).differentiableAt (hUopen.mem_nhds hzU)

/-! ## 3. The shells and the `q`-expansion -/

omit [IsZLattice ℝ L] in
theorem shell_finite (m : ℕ) : {v : ℝⁿ | v ∈ L ∧ ‖v‖ ^ 2 = 2 * (m : ℝ)}.Finite := by
  refine (finite_shell_norm_le (L := L) (R := 2 * (m : ℝ) + 1)).subset ?_
  rintro v ⟨hv, h⟩
  refine ⟨hv, ?_⟩
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [norm_nonneg v]

/-- The shell `‖v‖² = 2m` of a lattice, as a finite set. -/
def shell (m : ℕ) : Finset ℝⁿ := (shell_finite L m).toFinset

omit [IsZLattice ℝ L] in
theorem mem_shell {m : ℕ} {v : ℝⁿ} : v ∈ shell L m ↔ v ∈ L ∧ ‖v‖ ^ 2 = 2 * (m : ℝ) := by
  rw [shell, Set.Finite.mem_toFinset]
  rfl

omit [IsZLattice ℝ L] in
theorem shell_zero : shell L 0 = {0} := by
  ext v
  rw [mem_shell, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    simpa using h
  · rintro rfl
    simp

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem thetaTerm_eq_qParam {m : ℕ} {z : L} (h : ‖(z : ℝⁿ)‖ ^ 2 = 2 * (m : ℝ)) (τ : ℂ) :
    thetaTerm L τ z = Function.Periodic.qParam 1 τ ^ m := by
  rw [Function.Periodic.qParam, thetaTerm, h, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem thetaTerm_add_one (hE : EvenNormSq L) (τ : ℂ) (z : L) : thetaTerm L (τ + 1) z = thetaTerm L τ z := by
  obtain ⟨m, hm⟩ := hE z z.2
  rw [thetaTerm_eq_qParam L hm, thetaTerm_eq_qParam L hm]
  congr 1
  rw [Function.Periodic.qParam, Function.Periodic.qParam,
    show 2 * (Real.pi : ℂ) * Complex.I * (τ + 1) / ((1 : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * τ / ((1 : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem wSeries_add_one (hE : EvenNormSq L) (τ : ℂ) : wSeries L c (τ + 1) = wSeries L c τ :=
  tsum_congr fun z => by rw [wTerm, wTerm, thetaTerm_add_one L hE]

/-- **The `q`-expansion of a weighted theta series**: the `q^m` coefficient is the sum of the weight over the shell. -/
theorem hasSum_wSeries (hE : EvenNormSq L) (hc : ∀ v, ‖c v‖ ≤ K * (1 + ‖v‖ ^ 2)) (τ : ℍ) :
    HasSum (fun m : ℕ => (∑ v ∈ shell L m, c v) • Function.Periodic.qParam 1 (τ : ℂ) ^ m) (wSeries L c τ) := by
  choose f hf using fun x : L => hE x x.2
  have h := ((summable_wTerm L hc τ.im_pos).hasSum).tsum_fiberwise f
  refine h.congr_fun fun m => ?_
  have h1 : ∀ b : (f ⁻¹' {m}), wTerm L c τ b = c ((b : L) : ℝⁿ) * Function.Periodic.qParam 1 (τ : ℂ) ^ m := by
    rintro ⟨b, hb⟩
    have hb' : f b = m := hb
    rw [wTerm, thetaTerm_eq_qParam L (m := m) (by rw [hf b, hb'])]
  rw [tsum_congr h1, tsum_mul_right, smul_eq_mul]
  congr 1
  let e : (f ⁻¹' {m}) ≃ {v // v ∈ shell L m} :=
    ⟨fun y => ⟨y.1.1, (mem_shell L).2 ⟨y.1.2, by
        have hy : f y.1 = m := y.2
        rw [hf y.1, hy]⟩⟩,
      fun y => ⟨⟨y.1, ((mem_shell L).1 y.2).1⟩, by
        have h2 := (hf ⟨y.1, ((mem_shell L).1 y.2).1⟩).symm.trans ((mem_shell L).1 y.2).2
        have h3 : (f ⟨y.1, ((mem_shell L).1 y.2).1⟩ : ℝ) = m := by linarith
        exact (by exact_mod_cast h3 : f ⟨y.1, ((mem_shell L).1 y.2).1⟩ = m)⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [← Finset.tsum_subtype (shell L m) c, ← e.tsum_eq]
  rfl

end RH.ThetaEveryRank

#print axioms RH.ThetaEveryRank.exists_modularForm
#print axioms RH.ThetaEveryRank.wSeries_one
#print axioms RH.ThetaEveryRank.slash_T_of_periodic
#print axioms RH.ThetaEveryRank.slash_S_of_law
#print axioms RH.ThetaEveryRank.mul_exp_le
#print axioms RH.ThetaEveryRank.norm_wTerm_le
#print axioms RH.ThetaEveryRank.summable_majorant
#print axioms RH.ThetaEveryRank.summable_wTerm
#print axioms RH.ThetaEveryRank.wSeries_differentiableAt
#print axioms RH.ThetaEveryRank.shell_finite
#print axioms RH.ThetaEveryRank.mem_shell
#print axioms RH.ThetaEveryRank.shell_zero
#print axioms RH.ThetaEveryRank.thetaTerm_eq_qParam
#print axioms RH.ThetaEveryRank.thetaTerm_add_one
#print axioms RH.ThetaEveryRank.wSeries_add_one
#print axioms RH.ThetaEveryRank.hasSum_wSeries
