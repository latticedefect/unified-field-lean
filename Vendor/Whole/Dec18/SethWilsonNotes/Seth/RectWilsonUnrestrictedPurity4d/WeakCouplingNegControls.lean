import Vendor.Whole.Dec18.SethWilsonNotes.Seth.CoupledPurityDoubling4d.CoupledPurityDoubling4D
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-! # Track C Formal Negative Controls NC-1 (Gate K1 Massless / Small-Volume) & NC-2 (Compact `U(1)` Rotor)
1. Exact harmonic-oscillator `PosSpectrum` (`oscSpectrum ω`, `purity L = Real.tanh (ω * L / 2)`).
2. Negative Control NC-1 (Gate K1 / massless 4D lattice free boson, 2-pol Maxwell `U(1)`, 6-pol
   perturbative small-volume `SU(2)`): uniformly in ALL `L₀ ≥ 2`, `P ≤ (23/25)^(6 * n_pol)`, so
   `u₀ > 63/100 > 50/80` for 4D Maxwell `U(1)` and `u₀ > 95/100` for perturbative `SU(2)`.
3. Negative Control NC-2 (compact 4D `U(1)` flat-connection 3-rotor zero modes): exact `PosSpectrum`
   proving `P_rotor(β, L₀)^3 ≤ (1 + (3/2) * ⌊√β⌋)⁻³ ≤ 8/125` for all `β ≥ 1`, ALL `L₀ ≥ 1` (`→ 0` as `β → ∞`). -/
noncomputable section
open YMCentre.IR.CoupledPurityDoubling4D (PosSpectrum)
namespace YMCentre.Unrestricted

/-! ### 1. Exact Harmonic-Oscillator Spectrum & Purity `tanh(ω L / 2)` -/
/-- Single bosonic harmonic oscillator of frequency `ω > 0` (`λ_n = exp(-ω (n + 1/2))`). -/
def oscSpectrum (ω : ℝ) (hω : 0 < ω) : PosSpectrum where
  lam n := Real.exp (-ω * ((n : ℝ) + 1 / 2))
  lam_nonneg _ := (Real.exp_pos _).le
  lam_antitone i j hij := Real.exp_le_exp.2 (by have : (i : ℝ) ≤ j := Nat.cast_le.2 hij; nlinarith)
  lam0_pos := Real.exp_pos _
  summable_lam := by
    have hr : Real.exp (-ω) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hrew : (fun n : ℕ => Real.exp (-ω * ((n : ℝ) + 1 / 2))) = fun n => Real.exp (-ω / 2) * Real.exp (-ω) ^ n := funext fun n => by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [hrew]; exact (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left _

theorem oscSpectrum_Z (ω : ℝ) (hω : 0 < ω) {L : ℕ} (hL : 1 ≤ L) :
    (oscSpectrum ω hω).Z L = Real.exp (-ω * L / 2) / (1 - Real.exp (-ω * L)) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hrew : (fun n : ℕ => (oscSpectrum ω hω).lam n ^ L) = fun n => Real.exp (-ω * L / 2) * Real.exp (-ω * L) ^ n := funext fun n => by
    change Real.exp (-ω * ((n : ℝ) + 1 / 2)) ^ L = _
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  unfold PosSpectrum.Z; rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by nlinarith)), ← div_eq_mul_inv]

theorem oscSpectrum_purity (ω : ℝ) (hω : 0 < ω) {L : ℕ} (hL : 1 ≤ L) :
    (oscSpectrum ω hω).purity L = Real.tanh (ω * L / 2) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have h2L : (1 : ℕ) ≤ 2 * L := by omega
  unfold PosSpectrum.purity; rw [oscSpectrum_Z ω hω h2L, oscSpectrum_Z ω hω hL]
  have he1 : Real.exp (-ω * ((2 * L : ℕ) : ℝ) / 2) = Real.exp (-ω * L / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have he2 : Real.exp (-ω * ((2 * L : ℕ) : ℝ)) = Real.exp (-ω * L) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hne1 : 1 - Real.exp (-ω * L) ≠ 0 := (sub_pos.2 (Real.exp_lt_one_iff.2 (by nlinarith))).ne'
  have hne2 : 1 + Real.exp (-ω * L) ≠ 0 := (add_pos zero_lt_one (Real.exp_pos _)).ne'
  have hne3 : Real.exp (-ω * L / 2) ≠ 0 := (Real.exp_pos _).ne'
  rw [he1, he2, show 1 - Real.exp (-ω * L) ^ 2 = (1 - Real.exp (-ω * L)) * (1 + Real.exp (-ω * L)) by ring, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have he3 : Real.exp (-(ω * L / 2)) = (Real.exp (ω * L / 2))⁻¹ := Real.exp_neg _
  have he4 : Real.exp (-ω * L) = (Real.exp (ω * L / 2))⁻¹ ^ 2 := by rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
  rw [he3, he4]; field_simp [hne1, hne2, hne3, (Real.exp_pos (ω * L / 2)).ne']

/-! ### 2. Negative Control NC-1: Massless 4D Lattice Free Boson / Maxwell `U(1)` / Small-Volume Perturbative `SU(2)` -/
/-- Exact 4D lattice massless dispersion `ω_a(k) = 2 arsinh(√(∑_j sin²(π k_j / (2 L₀))))`. -/
def latMasslessDisp (L₀ : ℕ) (k : Fin 3 → ℕ) : ℝ :=
  2 * Real.arsinh (Real.sqrt (∑ j : Fin 3, Real.sin (Real.pi * (k j : ℝ) / (2 * L₀)) ^ 2))

private lemma arsinh_le_self {x : ℝ} (hx : 0 ≤ x) : Real.arsinh x ≤ x := by
  have hsinh : x ≤ Real.sinh x := by
    rw [Real.sinh_eq]
    have h1 : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
      have := Real.sum_le_exp_of_nonneg hx 3; simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
    have h2 : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
      have hmul : (1 + x + x ^ 2 / 2) * Real.exp (-x) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x)).le; rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      have hpos : 0 < 1 + x + x ^ 2 / 2 := by positivity
      nlinarith [sq_nonneg x, Real.exp_pos (-x), mul_nonneg (sq_nonneg x) (show 0 ≤ x ^ 2 / 2 by positivity)]
    linarith
  exact (Real.arsinh_le_arsinh.2 hsinh).trans_eq (Real.arsinh_sinh x)

private lemma tanh_pi_div_two_lt : Real.tanh (Real.pi / 2) < 23 / 25 := by
  have he1 : Real.exp 1 < 272 / 100 := Real.exp_one_lt_d9.trans (by norm_num)
  have he015 : Real.exp (15 / 100 : ℝ) ≤ 20 / 17 := by
    have h := Real.add_one_le_exp (-15 / 100 : ℝ)
    have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (15 / 100)).le
    rw [← Real.exp_add, show (-15 / 100 : ℝ) + 15 / 100 = 0 by norm_num, Real.exp_zero] at hmul; linarith
  have hepi : Real.exp Real.pi < 24 := by
    have h1 : Real.exp Real.pi < Real.exp (3 + 15 / 100 : ℝ) := Real.exp_lt_exp.2 (by linarith [Real.pi_lt_d2])
    rw [Real.exp_add, show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul] at h1
    have h3 : Real.exp 1 ^ 3 < (272 / 100 : ℝ) ^ 3 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    have h4 : Real.exp 1 ^ 3 * Real.exp (15 / 100) < (272 / 100 : ℝ) ^ 3 * (20 / 17) :=
      (mul_lt_mul_of_pos_right h3 (Real.exp_pos (15 / 100))).trans_le (mul_le_mul_of_nonneg_left he015 (by positivity))
    linarith [show (272 / 100 : ℝ) ^ 3 * (20 / 17) < 24 by norm_num]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hmul : Real.exp (Real.pi / 2) * Real.exp (Real.pi / 2) = Real.exp Real.pi := by rw [← Real.exp_add]; congr 1; ring
  have hneg : Real.exp (-(Real.pi / 2)) = (Real.exp (Real.pi / 2))⁻¹ := Real.exp_neg _
  have hp := Real.exp_pos (Real.pi / 2)
  rw [hneg, div_lt_iff₀ (by positivity : 0 < (Real.exp (Real.pi / 2) + (Real.exp (Real.pi / 2))⁻¹) / 2)]
  have hinv : Real.exp (Real.pi / 2) * (Real.exp (Real.pi / 2))⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  nlinarith [mul_pos hp (Real.exp_pos Real.pi), mul_le_mul_of_nonneg_right hepi.le (inv_pos.2 hp).le]

private lemma tanh_mono {a b : ℝ} (hab : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.sinh_eq, Real.cosh_eq]
  have ha := Real.exp_pos a; have hb := Real.exp_pos b
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : Real.exp (-a) = (Real.exp a)⁻¹ := Real.exp_neg a; have h2 : Real.exp (-b) = (Real.exp b)⁻¹ := Real.exp_neg b
  have hle : Real.exp a ≤ Real.exp b := Real.exp_le_exp.2 hab
  rw [h1, h2]; field_simp [ha.ne', hb.ne']; nlinarith

/-- Product purity of all nonzero massless 4D lattice modes (`n_pol` polarizations) on `(2 L₀)³ × L₀`. -/
def massless4DPurity (L₀ n_pol : ℕ) : ℝ :=
  (∏ k ∈ (Finset.univ : Finset (Fin 3 → Fin (2 * L₀))).filter (fun k => ∃ j, (k j).1 ≠ 0),
    Real.tanh (latMasslessDisp L₀ (fun j => (k j).1) * L₀ / 2)) ^ n_pol

/-- Negative Control NC-1: Uniformly for ALL `L₀ ≥ 2`, the 6 fundamental nonzero modes cap the massless
4D lattice purity at `(23/25)^(6 * n_pol)` (Gate K1: `n_pol = 2` Maxwell `U(1)` gives `u₀ > 63/100 > 50/80`;
`n_pol = 6` perturbative small-volume `SU(2)` gives `u₀ > 95/100`). -/
theorem massless_4d_lattice_purity_le {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (n_pol : ℕ) :
    massless4DPurity L₀ n_pol ≤ (23 / 25 : ℝ) ^ (6 * n_pol) := by
  let S : Finset (Fin 3 → Fin (2 * L₀)) := (Finset.univ : Finset (Fin 3 → Fin (2 * L₀))).filter (fun k => ∃ j, (k j).1 ≠ 0)
  let f : (Fin 3 → Fin (2 * L₀)) → ℝ := fun k => Real.tanh (latMasslessDisp L₀ (fun j => (k j).1) * L₀ / 2)
  have hf_nn : ∀ k, 0 ≤ f k := fun k => by
    have hd : 0 ≤ latMasslessDisp L₀ (fun j => (k j).1) := mul_nonneg (by norm_num) (Real.arsinh_nonneg_iff.2 (Real.sqrt_nonneg _))
    have h0 : (0 : ℝ) = Real.tanh 0 := by simp [Real.tanh_eq_sinh_div_cosh]
    rw [h0]; exact tanh_mono (by positivity)
  have hf_le1 : ∀ k, f k ≤ 1 := fun k => (Real.tanh_lt_one _).le
  let ePos : Fin 3 → (Fin 3 → Fin (2 * L₀)) := fun i j => if j = i then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let eNeg : Fin 3 → (Fin 3 → Fin (2 * L₀)) := fun i j => if j = i then ⟨2 * L₀ - 1, by omega⟩ else ⟨0, by omega⟩
  let F6 : Finset (Fin 3 → Fin (2 * L₀)) := Finset.univ.image ePos ∪ Finset.univ.image eNeg
  have hF6_sub : F6 ⊆ S := fun k hk => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    rcases Finset.mem_union.1 hk with h | h <;> rcases Finset.mem_image.1 h with ⟨i, _, rfl⟩
    · exact ⟨i, by simp [ePos]⟩
    · exact ⟨i, by simp [eNeg]; omega⟩⟩
  have hF6_card : F6.card = 6 := by
    have hinj1 : Function.Injective ePos := fun i j h => by by_contra hne; have := congrArg (fun g : Fin 3 → Fin (2 * L₀) => (g i).1) h; simp [ePos, hne] at this
    have hinj2 : Function.Injective eNeg := fun i j h => by by_contra hne; have := congrArg (fun g : Fin 3 → Fin (2 * L₀) => (g i).1) h; simp [eNeg, hne] at this; omega
    have hdisj : Disjoint (Finset.univ.image ePos) (Finset.univ.image eNeg) := Finset.disjoint_left.2 fun k h1 h2 => by
      rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩; rcases Finset.mem_image.1 h2 with ⟨j, _, heq⟩
      have := congrArg (fun g : Fin 3 → Fin (2 * L₀) => (g i).1) heq
      by_cases hij : i = j <;> simp [ePos, eNeg, hij] at this; omega
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2]; decide
  have hfund : ∀ k ∈ F6, f k ≤ 23 / 25 := fun k hk => by
    have hdisp : latMasslessDisp L₀ (fun j => (k j).1) * L₀ ≤ Real.pi := by
      have hsin : ∑ j : Fin 3, Real.sin (Real.pi * ((k j).1 : ℝ) / (2 * L₀)) ^ 2 = Real.sin (Real.pi / (2 * L₀)) ^ 2 := by
        rcases Finset.mem_union.1 hk with h | h <;> rcases Finset.mem_image.1 h with ⟨i, _, rfl⟩
        · rw [Finset.sum_eq_single i (fun j _ hji => by simp [ePos, hji]) (fun h => (h (Finset.mem_univ i)).elim)]; simp [ePos]
        · rw [Finset.sum_eq_single i (fun j _ hji => by simp [eNeg, hji]) (fun h => (h (Finset.mem_univ i)).elim)]
          simp only [eNeg, ↓reduceIte]; have hcast : ((2 * L₀ - 1 : ℕ) : ℝ) = 2 * (L₀ : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [hcast, show Real.pi * (2 * (L₀ : ℝ) - 1) / (2 * (L₀ : ℝ)) = Real.pi - Real.pi / (2 * (L₀ : ℝ)) by field_simp [(show (0 : ℝ) < L₀ by positivity).ne'], Real.sin_pi_sub]
      have h2L : (1 : ℝ) ≤ 2 * (L₀ : ℝ) := by have : (2 : ℝ) ≤ L₀ := Nat.cast_le.2 hL₀; linarith
      have harg_le : Real.pi / (2 * (L₀ : ℝ)) ≤ Real.pi := div_le_self Real.pi_pos.le h2L
      have hsin_nn : 0 ≤ Real.sin (Real.pi / (2 * (L₀ : ℝ))) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) harg_le
      unfold latMasslessDisp; rw [hsin, Real.sqrt_sq hsin_nn]
      have h1 : Real.arsinh (Real.sin (Real.pi / (2 * (L₀ : ℝ)))) ≤ Real.pi / (2 * (L₀ : ℝ)) :=
        (arsinh_le_self hsin_nn).trans (Real.sin_le (by positivity))
      calc 2 * Real.arsinh (Real.sin (Real.pi / (2 * (L₀ : ℝ)))) * L₀ ≤ 2 * (Real.pi / (2 * (L₀ : ℝ))) * L₀ := by nlinarith
        _ = Real.pi := by field_simp [(show (0 : ℝ) < L₀ by positivity).ne']
    exact (tanh_mono (by linarith)).trans tanh_pi_div_two_lt.le
  have hprod1 : ∏ k ∈ S, f k ≤ (23 / 25 : ℝ) ^ 6 := by
    have hsplit : ∏ k ∈ S, f k = (∏ k ∈ F6, f k) * ∏ k ∈ S \ F6, f k := (Finset.prod_sdiff hF6_sub).symm.trans (mul_comm _ _)
    rw [hsplit]
    have htail : ∏ k ∈ S \ F6, f k ≤ 1 := Finset.prod_le_one (fun k _ => hf_nn k) fun k _ => hf_le1 k
    have hF : ∏ k ∈ F6, f k ≤ (23 / 25 : ℝ) ^ 6 := by
      calc ∏ k ∈ F6, f k ≤ ∏ _k ∈ F6, (23 / 25 : ℝ) := Finset.prod_le_prod (fun k _ => hf_nn k) hfund
        _ = (23 / 25 : ℝ) ^ 6 := by rw [Finset.prod_const, hF6_card]
    exact (mul_le_of_le_one_right (Finset.prod_nonneg fun k _ => hf_nn k) htail).trans hF
  unfold massless4DPurity; rw [pow_mul]
  exact pow_le_pow_left₀ (Finset.prod_nonneg fun k _ => hf_nn k) hprod1 n_pol

theorem maxwell_u1_purity_deficit_gt {L₀ : ℕ} (hL₀ : 2 ≤ L₀) : 63 / 100 < 1 - massless4DPurity L₀ 2 := by
  have h := massless_4d_lattice_purity_le hL₀ 2; norm_num at h; linarith

theorem pert_su2_small_vol_purity_deficit_gt {L₀ : ℕ} (hL₀ : 2 ≤ L₀) : 95 / 100 < 1 - massless4DPurity L₀ 6 := by
  have h := massless_4d_lattice_purity_le hL₀ 6; norm_num at h; linarith

/-! ### 3. Negative Control NC-2: Compact 4D `U(1)` Flat-Connection 3-Rotor Zero Modes -/
/-- Nondecreasing charge-squared enumeration of `ℤ`: `0, 1, 1, 4, 4, 9, 9, ...`. -/
def rotorChargeSq (n : ℕ) : ℕ := ((n + 1) / 2) ^ 2

/-- Compact `U(1)` flat-connection rotor spectrum (`E_q L₀ = q² / (4 β)`, independent of `L₀`). -/
def compactU1RotorSpectrum (β : ℝ) (hβ : 0 < β) (L₀ : ℕ) (hL₀ : 1 ≤ L₀) : PosSpectrum where
  lam n := Real.exp (-(rotorChargeSq n : ℝ) / (4 * β * L₀))
  lam_nonneg _ := (Real.exp_pos _).le
  lam_antitone i j hij := Real.exp_le_exp.2 (by
    have hL : (0 : ℝ) < 4 * β * L₀ := mul_pos (mul_pos (by norm_num) hβ) (Nat.cast_pos.2 (by omega))
    exact div_le_div_of_nonneg_right (neg_le_neg (Nat.cast_le.2 (Nat.pow_le_pow_left (Nat.div_le_div_right (by omega)) 2))) hL.le)
  lam0_pos := Real.exp_pos _
  summable_lam := by
    have hL : (0 : ℝ) < 4 * β * L₀ := mul_pos (mul_pos (by norm_num) hβ) (Nat.cast_pos.2 (by omega))
    set r := Real.exp (-(1 : ℝ) / (4 * β * L₀))
    have hr : r < 1 := Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by norm_num) hL)
    have hle : ∀ n : ℕ, Real.exp (-(rotorChargeSq n : ℝ) / (4 * β * L₀)) ≤ r ^ ((n + 1) / 2) := fun n => by
      dsimp only [r]; rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 (by
        have hq : ((n + 1) / 2 : ℕ) ≤ rotorChargeSq n := by unfold rotorChargeSq; exact Nat.le_self_pow (by decide) _
        have hqR : (((n + 1) / 2 : ℕ) : ℝ) ≤ (rotorChargeSq n : ℝ) := Nat.cast_le.2 hq
        rw [mul_div_assoc', mul_neg_one]; exact div_le_div_of_nonneg_right (by linarith) hL.le)
    have hs : Summable fun n : ℕ => r ^ ((n + 1) / 2) := by
      have h2 : ∀ n : ℕ, r ^ ((n + 1) / 2) ≤ (Real.sqrt r) ^ n := fun n => by
        have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt (Real.exp_pos _).le
        have hle' : r ^ ((n + 1) / 2) = Real.sqrt r ^ (2 * ((n + 1) / 2)) := by rw [pow_mul, hsq]
        rw [hle']; exact pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 hr.le) (by omega)
      exact Summable.of_nonneg_of_le (fun _ => pow_nonneg (Real.exp_pos _).le _) h2
        (summable_geometric_of_lt_one (Real.sqrt_nonneg _) (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (Real.exp_pos _).le hr))
    exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle hs

/-- Negative Control NC-2: For ALL `β ≥ 1` and ALL `L₀ ≥ 1`, the 3 compact `U(1)` flat-connection rotor
zero modes satisfy `P_rotor(β, L₀) ≤ (1 + (3/2) ⌊√β⌋)⁻¹ ≤ 2/5`, hence `P_rotor^3 ≤ 8/125` (`→ 0` as `β → ∞`). -/
theorem compact_u1_rotor_purity_le {β : ℝ} (hβ : 1 ≤ β) {L₀ : ℕ} (hL₀ : 1 ≤ L₀) :
    let P := (compactU1RotorSpectrum β (by linarith) L₀ hL₀).purity L₀
    P ≤ (1 + (3 / 2 : ℝ) * (Nat.floor (Real.sqrt β) : ℝ))⁻¹ ∧ P ^ 3 ≤ 8 / 125 := by
  intro P; set s := compactU1RotorSpectrum β (by linarith) L₀ hL₀
  have hL : (0 : ℝ) < L₀ := Nat.cast_pos.2 (by omega)
  have hlam1 : ∀ n, s.lam n ≤ 1 := fun n => (Real.exp_le_exp.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) (by positivity))).trans_eq Real.exp_zero
  have hZ2_le : s.Z (2 * L₀) ≤ s.Z L₀ := (s.summable_pow (by omega)).tsum_le_tsum (fun n => by
    rw [two_mul, pow_add]; exact mul_le_of_le_one_right (pow_nonneg (s.lam_nonneg n) L₀) (pow_le_one₀ (s.lam_nonneg n) (hlam1 n))) (s.summable_pow hL₀)
  have hP_le : P ≤ (s.Z L₀)⁻¹ := by
    change s.Z (2 * L₀) / s.Z L₀ ^ 2 ≤ _; rw [sq, div_mul_eq_div_div, div_le_iff₀ (s.Z_pos hL₀), inv_mul_cancel₀ (s.Z_pos hL₀).ne']
    exact (div_le_one (s.Z_pos hL₀)).2 hZ2_le
  set K := Nat.floor (Real.sqrt β)
  have hterm_eq : ∀ n, s.lam n ^ L₀ = Real.exp (-(rotorChargeSq n : ℝ) / (4 * β)) := fun n => by
    change Real.exp (-(rotorChargeSq n : ℝ) / (4 * β * L₀)) ^ L₀ = _; rw [← Real.exp_nat_mul]; congr 1; field_simp [hL.ne']
  have hZ1_ge : 1 + (3 / 2 : ℝ) * (K : ℝ) ≤ s.Z L₀ := by
    have hsub := (s.summable_pow hL₀).sum_le_tsum (Finset.range (2 * K + 1)) fun n _ => pow_nonneg (s.lam_nonneg n) L₀
    refine le_trans ?_ hsub
    have h0 : s.lam 0 ^ L₀ = 1 := by rw [hterm_eq]; simp [rotorChargeSq]
    have hpos : ∀ n ∈ Finset.Ico 1 (2 * K + 1), (3 / 4 : ℝ) ≤ s.lam n ^ L₀ := fun n hn => by
      rw [hterm_eq]; have hleK : ((n + 1) / 2 : ℕ) ≤ K := by have := (Finset.mem_Ico.1 hn).2; omega
      have hKsq : (K : ℝ) ^ 2 ≤ β := by have := Nat.floor_le (Real.sqrt_nonneg β); nlinarith [Real.sq_sqrt (show 0 ≤ β by linarith)]
      have hq : (rotorChargeSq n : ℝ) ≤ β := by unfold rotorChargeSq; push_cast; exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 hleK) 2).trans hKsq
      have h1 : -(1 / 4 : ℝ) ≤ -(rotorChargeSq n : ℝ) / (4 * β) := by
        rw [neg_div]; exact neg_le_neg (by rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 4)]; nlinarith)
      exact (by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))] : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ))).trans (Real.exp_le_exp.2 h1)
    have hsplit : Finset.range (2 * K + 1) = insert 0 (Finset.Ico 1 (2 * K + 1)) := by ext n; simp; omega
    rw [hsplit, Finset.sum_insert (by simp), h0]
    have hsum : (3 / 2 : ℝ) * (K : ℝ) ≤ ∑ n ∈ Finset.Ico 1 (2 * K + 1), s.lam n ^ L₀ := by
      calc (3 / 2 : ℝ) * (K : ℝ) = ((2 * K : ℕ) : ℝ) * (3 / 4 : ℝ) := by push_cast; ring
        _ = ∑ _n ∈ Finset.Ico 1 (2 * K + 1), (3 / 4 : ℝ) := by simp [Nat.card_Ico]
        _ ≤ ∑ n ∈ Finset.Ico 1 (2 * K + 1), s.lam n ^ L₀ := Finset.sum_le_sum hpos
    linarith
  have h1K : 1 ≤ K := (Nat.one_le_floor_iff (Real.sqrt β)).2 (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hβ)
  have h1KR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast h1K
  have hden : (5 / 2 : ℝ) ≤ 1 + (3 / 2 : ℝ) * (K : ℝ) := by linarith
  have h1 : P ≤ (1 + (3 / 2 : ℝ) * (K : ℝ))⁻¹ := hP_le.trans (inv_anti₀ (by linarith) hZ1_ge)
  have h2 : P ≤ 2 / 5 := h1.trans ((inv_anti₀ (by norm_num) hden).trans (by norm_num))
  exact ⟨h1, (pow_le_pow_left₀ (s.purity_pos hL₀).le h2 3).trans (by norm_num)⟩
end YMCentre.Unrestricted
