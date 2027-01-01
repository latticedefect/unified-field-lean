import Vendor.Whole.Dec25.RootIILimit.HeatDrop
import Vendor.Whole.Dec25.RootIILimit.GibbsWork

/-!
# The work identity of the lattice of tables, for warm starts

Tom, 2026-12-31: "Write it", on the one piece of Mostaque's thermal files that the tree did not have.

**What the tree had**, used here by name. For the lowest state: what the running coupling can put in (`heat_ceiling`, `sudden_heat`). For one state: the first law along the evolution and that the energy falls (`gowdy_first_law`,
`energy_two_sided`). For the thermal states: the first law along a path of couplings (`gowdy_thermal_first_law'`), and Peierls' inequality. Nothing said what the evolution does to a thermal start.

**The set-up.** Draw a level `j` of the coupling `ε` with its thermal probability, carry it by a unitary `U`, and measure the level `k` at the coupling `ε'`. `jump U j k` is the probability of `k`. The work is the difference of the two energies.

* `hasSum_jump`, `hasSum_jump_from`: the probabilities `jump U j k` sum to one over `k` and over `j`.
* **`work_identity`**: for every unitary `U` the mean of `e^{−(t'λ'_k − tλ_j)}` is `Z(ε', t')/Z(ε, t)`, `Z` the tree's `circleZ`. `U` does not enter the answer.
* **`second_law`**: so the mean of `t'λ'_k − tλ_j`, where it exists, is at least `log Z(ε, t) − log Z(ε', t')`. `sudden_law`: with `U = 1`, `log Z(ε') ≥ log Z(ε) − t (ε' − ε)⟨V⟩`, the log form of `plane_le`.
* **`gowdy_work_identity`**: for the evolution of the Gowdy lattice from `σ` to `τ`, with the rate `ρ = ħZ(n+1)/2L`, at a temperature `ϑ`: the mean of `e^{−W/ϑ}` is the ratio of the partition functions.
* **`gowdy_second_law`**: toward the singularity the mean work `W` exists and `−ϑ log (Z_τ/Z_σ) ≤ W ≤ 0`, and it is at least `−(1 − e^{−2(τ−σ)})` of the mean energy at the start. **`gowdy_second_law_back`**: away from the singularity `W ≥ 0`, it
  is at least the change of the free energy, and at most `e^{2(σ−τ)} − 1` times the mean energy at the start.

**What it teaches.** The first law of the thermal states follows states that stay thermal. The evolution does not keep them thermal, and the identity does not ask it to: one average over what the evolution really does gives the free energy of a
thermal state the lattice never has to reach. What the lattice gives up on the way to the singularity is at most its drop of free energy.

**Triviality check.** `work_identity` is the double sum in the other order; it holds for any two operators with discrete spectrum and finite partition functions (Jarzynski 1997; for quantum levels Kurchan, Tasaki 2000), and only the unitarity of the
evolution enters. What is about the lattice is that the partition functions are finite and that the mean work exists, from `energy_two_sided`.

**What it is not.** The start is a mixture of levels, not one vector with thermal probabilities (`exists_thermal_state`): for such a vector the terms between the levels do not drop out. No limit `n → ∞` and no metric is taken. It does not touch
the gap of Yang–Mills.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.LatticeWork

open Set Filter RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit RH.GravityLaw.RootIILimit.Gibbs
open RH.GravityLaw.CircleBox (circleZ hasSum_circleZ circleZ_pos)

open scoped Topology InnerProductSpace

/-! ## 1. Sums over pairs -/

/-- Nonnegative terms, summed by rows. -/
theorem hasSum_pairs {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {s : ℝ} (h0 : ∀ j k, 0 ≤ f j k) (h1 : ∀ j, HasSum (f j) (g j)) (h2 : HasSum g s) :
    HasSum (fun p : ℕ × ℕ => f p.1 p.2) s := by
  have hs : Summable fun p : ℕ × ℕ => f p.1 p.2 :=
    (summable_prod_of_nonneg fun p => h0 p.1 p.2).2 ⟨fun j => (h1 j).summable, h2.summable.congr fun j => (h1 j).tsum_eq.symm⟩
  have h3 := hs.hasSum.prod_fiberwise h1
  rw [← h3.unique h2]; exact hs.hasSum

/-- Nonnegative terms, summed by columns. -/
theorem hasSum_pairs_swap {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {s : ℝ} (h0 : ∀ j k, 0 ≤ f j k) (h1 : ∀ k, HasSum (fun j => f j k) (g k)) (h2 : HasSum g s) :
    HasSum (fun p : ℕ × ℕ => f p.1 p.2) s :=
  (Equiv.prodComm ℕ ℕ).hasSum_iff.1 (hasSum_pairs (f := fun k j => f j k) (fun k j => h0 j k) h1 h2)

variable {κ : Type*} (T : WaveSystem κ) {n : ℕ}

/-! ## 2. The jumps -/

/-- The probability that the level `j` of the coupling `ε`, carried by `U`, is found in the level `k` of the coupling `ε'`. -/
def jump {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (U : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (j k : ℕ) : ℝ := levW T n hε' (U (eigB T (n + 1) hε j)) k

/-- The mean energy of the thermal probabilities, without the rate. -/
def thermE (n : ℕ) (ε t : ℝ) : ℝ := thermQ T n ε t + lamN T (n + 1) 0 ε

section any

variable {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (U : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1))

theorem jump_nonneg (j k : ℕ) : 0 ≤ jump T hε hε' U j k := sq_nonneg _

theorem norm_carried (j : ℕ) : ‖U (eigB T (n + 1) hε j)‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map]; exact (eigB T (n + 1) hε).orthonormal.1 j

/-- Something is found. -/
theorem hasSum_jump (j : ℕ) : HasSum (jump T hε hε' U j) 1 := hasSum_levW T n hε' (norm_carried T hε U j)

/-- **Every level is reached with total probability one**: this is where the evolution is unitary. -/
theorem hasSum_jump_from (k : ℕ) : HasSum (fun j => jump T hε hε' U j k) 1 := by
  have h := hasSum_norm_sq T n hε (U.symm (eigB T (n + 1) hε' k))
  rw [LinearIsometryEquiv.norm_map, (eigB T (n + 1) hε').orthonormal.1 k, one_pow] at h
  refine h.congr_fun fun j => ?_
  rw [jump, levW, norm_inner_symm, ← U.symm.inner_map_map, U.symm_apply_apply]

include hε in
theorem lam_nonneg (k : ℕ) : 0 ≤ lamN T (n + 1) k ε := le_trans (by positivity) (lamN_lower_bound T (n + 1) hε k)

include hε in
theorem thermW_nonneg {t : ℝ} (ht : 0 < t) (j : ℕ) : 0 ≤ thermW T n ε t j := (gW_pos (levels_lattice T n hε) ht j).le

include hε in
theorem hasSum_thermW {t : ℝ} (ht : 0 < t) : HasSum (thermW T n ε t) 1 := hasSum_gW (levels_lattice T n hε) ht

include hε in
theorem hasSum_thermE {t : ℝ} (ht : 0 < t) : HasSum (fun j => thermW T n ε t j * lamN T (n + 1) j ε) (thermE T n ε t) := by
  have h := (hasSum_gQ (levels_lattice T n hε) ht).add ((hasSum_thermW T (n := n) hε ht).mul_left (lamN T (n + 1) 0 ε))
  rw [mul_one] at h
  refine h.congr_fun fun j => ?_
  change _ = levN T n ε j * thermW T n ε t j + _
  rw [levN]; ring

/-- The pairs of levels have total probability one. -/
theorem hasSum_prob {t : ℝ} (ht : 0 < t) : HasSum (fun p : ℕ × ℕ => thermW T n ε t p.1 * jump T hε hε' U p.1 p.2) 1 := by
  refine hasSum_pairs (fun j k => mul_nonneg (thermW_nonneg T hε ht j) (jump_nonneg T hε hε' U j k)) (fun j => (hasSum_jump T hε hε' U j).mul_left _) ?_
  simpa using hasSum_thermW T hε ht

/-! ## 3. The identity -/

/-- **The work identity.** Draw a level `j` of the coupling `ε` with its thermal probability at `t`, carry it by any unitary, and find the level `k` of the coupling `ε'`. The mean of `e^{−(t'λ'_k − tλ_j)}` is the ratio of the partition
functions, whatever the unitary is. -/
theorem work_identity {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') :
    HasSum (fun p : ℕ × ℕ => thermW T n ε t p.1 * jump T hε hε' U p.1 p.2 * Real.exp (-(t' * lamN T (n + 1) p.2 ε' - t * lamN T (n + 1) p.1 ε)))
      (circleZ T ε' t' (n + 1) / circleZ T ε t (n + 1)) := by
  have hZ := circleZ_pos T (n + 1) hε ht
  refine hasSum_pairs_swap (f := fun j k => thermW T n ε t j * jump T hε hε' U j k * Real.exp (-(t' * lamN T (n + 1) k ε' - t * lamN T (n + 1) j ε)))
    (fun j k => mul_nonneg (mul_nonneg (thermW_nonneg T hε ht j) (jump_nonneg T hε hε' U j k)) (Real.exp_pos _).le) (fun k => ?_)
    ((hasSum_circleZ T (n + 1) hε' ht').div_const _)
  have h := (hasSum_jump_from T hε hε' U k).mul_left (Real.exp (-(t' * lamN T (n + 1) k ε')) / circleZ T ε t (n + 1))
  rw [mul_one] at h
  refine h.congr_fun fun j => ?_
  have e : thermW T n ε t j = Real.exp (-(t * lamN T (n + 1) j ε)) / circleZ T ε t (n + 1) := by
    rw [eq_div_iff hZ.ne', mul_comm]; exact circleZ_mul_thermW T hε ht j
  have e2 : Real.exp (-(t' * lamN T (n + 1) k ε')) = Real.exp (-(t * lamN T (n + 1) j ε)) * Real.exp (-(t' * lamN T (n + 1) k ε' - t * lamN T (n + 1) j ε)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e, e2]; ring

/-- **The second law**: the mean of `t'λ'_k − tλ_j`, where it exists, is at least `log Z(ε, t) − log Z(ε', t')`. -/
theorem second_law {t t' m : ℝ} (ht : 0 < t) (ht' : 0 < t')
    (hm : HasSum (fun p : ℕ × ℕ => thermW T n ε t p.1 * jump T hε hε' U p.1 p.2 * (t' * lamN T (n + 1) p.2 ε' - t * lamN T (n + 1) p.1 ε)) m) :
    Real.log (circleZ T ε t (n + 1)) - Real.log (circleZ T ε' t' (n + 1)) ≤ m := by
  have hZ := circleZ_pos T (n + 1) hε ht
  have hZ' := circleZ_pos T (n + 1) hε' ht'
  have h1 := (((hasSum_prob T hε hε' U ht).mul_left (1 + m)).sub hm).mul_left (Real.exp (-m))
  have h2 := hasSum_le (fun p => ?_) h1 (work_identity T hε hε' U ht ht')
  · rw [show Real.exp (-m) * ((1 + m) * 1 - m) = Real.exp (-m) by ring] at h2
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp, Real.log_div hZ'.ne' hZ.ne'] at h3
    linarith
  · set w := t' * lamN T (n + 1) p.2 ε' - t * lamN T (n + 1) p.1 ε
    have b := Real.add_one_le_exp (m - w)
    have c : Real.exp (-w) = Real.exp (-m) * Real.exp (m - w) := by rw [← Real.exp_add]; congr 1; ring
    have q0 : 0 ≤ thermW T n ε t p.1 * jump T hε hε' U p.1 p.2 := mul_nonneg (thermW_nonneg T hε ht _) (jump_nonneg T hε hε' U _ _)
    rw [c]
    have d := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b q0) (Real.exp_pos (-m)).le
    refine le_trans (le_of_eq ?_) (d.trans (le_of_eq ?_)) <;> ring

/-- The mean work from the mean energies of the carried levels. -/
theorem hasSum_work {t t' M : ℝ} (ht : 0 < t) {E : ℕ → ℝ} (hE : ∀ j, HasSum (fun k => lamN T (n + 1) k ε' * jump T hε hε' U j k) (E j))
    (hM : HasSum (fun j => thermW T n ε t j * E j) M) :
    HasSum (fun p : ℕ × ℕ => thermW T n ε t p.1 * jump T hε hε' U p.1 p.2 * (t' * lamN T (n + 1) p.2 ε' - t * lamN T (n + 1) p.1 ε)) (t' * M - t * thermE T n ε t) := by
  have a := hasSum_pairs (f := fun j k => thermW T n ε t j * (lamN T (n + 1) k ε' * jump T hε hε' U j k))
    (fun j k => mul_nonneg (thermW_nonneg T hε ht j) (mul_nonneg (lam_nonneg T hε' k) (jump_nonneg T hε hε' U j k))) (fun j => (hE j).mul_left _) hM
  have b := hasSum_pairs (f := fun j k => thermW T n ε t j * lamN T (n + 1) j ε * jump T hε hε' U j k)
    (fun j k => mul_nonneg (mul_nonneg (thermW_nonneg T hε ht j) (lam_nonneg T hε j)) (jump_nonneg T hε hε' U j k))
    (fun j => (hasSum_jump T hε hε' U j).mul_left _) (by simpa using hasSum_thermE T hε ht)
  refine ((a.mul_left t').sub (b.mul_left t)).congr_fun fun p => ?_
  ring

include hε hε' in
/-- **A sudden change of the coupling**: `log Z` lies above its tangent in the coupling, `log Z(ε') ≥ log Z(ε) − t (ε' − ε) ⟨V⟩`. -/
theorem sudden_law {t : ℝ} (ht : 0 < t) : Real.log (circleZ T ε t (n + 1)) - t * ((ε' - ε) * thermV T n ε t) ≤ Real.log (circleZ T ε' t (n + 1)) := by
  have hE : ∀ j, HasSum (fun k => lamN T (n + 1) k ε' * jump T hε hε' (LinearIsometryEquiv.refl ℂ (HN (n + 1))) j k) (lamN T (n + 1) j ε + (ε' - ε) * levV T n ε j) :=
    fun j => energy_other T (n := n) hε hε' j
  have hM : HasSum (fun j => thermW T n ε t j * (lamN T (n + 1) j ε + (ε' - ε) * levV T n ε j)) (thermE T n ε t + (ε' - ε) * thermV T n ε t) :=
    ((hasSum_thermE T hε ht).add ((hasSum_thermV T (n := n) hε ht).mul_left (ε' - ε))).congr_fun fun j => by ring
  have h := second_law T hε hε' _ ht ht (hasSum_work T hε hε' _ (t' := t) ht hE hM)
  linarith

end any

/-! ## 4. The Gowdy lattice -/

/-- The mean energy of a state of the form domain, over the levels. -/
theorem hasSum_energy {ε : ℝ} (hε : 0 ≤ ε) {q : QN (n + 1)} (hq : ‖embN (n + 1) q‖ = 1) :
    HasSum (fun k => lamN T (n + 1) k ε * levW T n hε (embN (n + 1) q) k) (energyN (n + 1) ε q) := by
  have h := (hasSum_heat T n hε q).add ((hasSum_levW T n hε hq).mul_left (lamN T (n + 1) 0 ε))
  rw [show enN T n ε q + lamN T (n + 1) 0 ε * 1 = energyN (n + 1) ε q by rw [enN, hq]; ring] at h
  refine h.congr_fun fun k => ?_
  rw [levN]; ring

variable {L : ℝ} {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hn : 0 < ħ * Z ħ n) (hL : 0 < L) {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
include hn hL

/-- **The work identity of the Gowdy lattice.** Levels of the time `σ`, thermal at the temperature `ϑ`, carried to the time `τ`: with `W` the change of the energy, rate included, the mean of `e^{−W/ϑ}` is the ratio of the partition functions of
the two times at that temperature. Of the evolution only its unitarity is used. -/
theorem gowdy_work_identity (σ τ : ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    let ρ := ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L)
    HasSum (fun p : ℕ × ℕ => thermW T n (eps (gRen Z ħ) n σ) (ρ / ϑ) p.1 * jump T (eps_nonneg (gRen Z ħ) n σ) (eps_nonneg (gRen Z ħ) n τ) (V τ σ) p.1 p.2 *
        Real.exp (-((ρ * lamN T (n + 1) p.2 (eps (gRen Z ħ) n τ) - ρ * lamN T (n + 1) p.1 (eps (gRen Z ħ) n σ)) / ϑ)))
      (circleZ T (eps (gRen Z ħ) n τ) (ρ / ϑ) (n + 1) / circleZ T (eps (gRen Z ħ) n σ) (ρ / ϑ) (n + 1)) := by
  intro ρ
  have ht : 0 < ρ / ϑ := by positivity
  refine (work_identity T (eps_nonneg (gRen Z ħ) n σ) (eps_nonneg (gRen Z ħ) n τ) (V τ σ) ht ht).congr_fun fun p => ?_
  congr 2; ring

variable (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V)
include hV

/-- The levels of the time `σ`, carried to `τ`: their energy, and its bounds on both sides. -/
theorem carried_energy (σ τ : ℝ) : ∃ E : ℕ → ℝ,
    (∀ j, HasSum (fun k => lamN T (n + 1) k (eps (gRen Z ħ) n τ) * jump T (eps_nonneg (gRen Z ħ) n σ) (eps_nonneg (gRen Z ħ) n τ) (V τ σ) j k) (E j)) ∧
    (σ ≤ τ → ∀ j, Real.exp (-2 * (τ - σ)) * lamN T (n + 1) j (eps (gRen Z ħ) n σ) ≤ E j ∧ E j ≤ lamN T (n + 1) j (eps (gRen Z ħ) n σ)) ∧
    (τ ≤ σ → ∀ j, lamN T (n + 1) j (eps (gRen Z ħ) n σ) ≤ E j ∧ E j ≤ Real.exp (2 * (σ - τ)) * lamN T (n + 1) j (eps (gRen Z ħ) n σ)) := by
  have hσ := eps_nonneg (gRen Z ħ) n σ
  have hτ := eps_nonneg (gRen Z ħ) n τ
  have h0 : ∀ j, embN (n + 1) ((eigSpec T n hσ).φ j) = eigB T (n + 1) hσ j := (eigSpec T n hσ).emb_φ
  have nb : ∀ j, ‖eigB T (n + 1) hσ j‖ = 1 := (eigB T (n + 1) hσ).orthonormal.1
  have hp : ∀ j, ∃ q : ℝ → QN (n + 1), ∀ s, embN (n + 1) (q s) = V s σ (eigB T (n + 1) hσ j) := fun j => by
    obtain ⟨q, hq⟩ := gowdy_path T hn hL hV σ ((eigSpec T n hσ).φ j)
    exact ⟨q, fun s => by rw [hq, h0]⟩
  choose q hq using hp
  have e0 : ∀ j, energyN (n + 1) (eps (gRen Z ħ) n σ) (q j σ) = lamN T (n + 1) j (eps (gRen Z ħ) n σ) := fun j => by
    have h1 : q j σ = (eigSpec T n hσ).φ j := embN_injective (by rw [hq, hV.refl, h0]; rfl)
    rw [h1, ← re_inner_formM, form_eig T hσ, h0, nb]; ring
  refine ⟨fun j => energyN (n + 1) (eps (gRen Z ħ) n τ) (q j τ), fun j => ?_, fun h j => ?_, fun h j => ?_⟩
  · have h1 := hasSum_energy T hτ (q := q j τ) (by rw [hq, LinearIsometryEquiv.norm_map, nb])
    rw [hq] at h1; exact h1
  · have h1 := energy_two_sided T hn hL hV (nb j) (hq j) h
    rwa [e0] at h1
  · have h1 := energy_two_sided T hn hL hV (nb j) (hq j) h
    rw [e0] at h1
    refine ⟨h1.2, ?_⟩
    have h2 := mul_le_mul_of_nonneg_left h1.1 (Real.exp_pos (2 * (σ - τ))).le
    rwa [← mul_assoc, ← Real.exp_add, show 2 * (σ - τ) + -2 * (σ - τ) = 0 by ring, Real.exp_zero, one_mul] at h2

/-- The mean work at a temperature, from bounds `a λ_j ≤ E_j ≤ b λ_j` of the carried energies. -/
theorem work_between (σ τ : ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ) {E : ℕ → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hE : ∀ j, HasSum (fun k => lamN T (n + 1) k (eps (gRen Z ħ) n τ) * jump T (eps_nonneg (gRen Z ħ) n σ) (eps_nonneg (gRen Z ħ) n τ) (V τ σ) j k) (E j))
    (hb : ∀ j, a * lamN T (n + 1) j (eps (gRen Z ħ) n σ) ≤ E j ∧ E j ≤ b * lamN T (n + 1) j (eps (gRen Z ħ) n σ)) :
    let ρ := ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L)
    ∃ W : ℝ, HasSum (fun p : ℕ × ℕ => thermW T n (eps (gRen Z ħ) n σ) (ρ / ϑ) p.1 * jump T (eps_nonneg (gRen Z ħ) n σ) (eps_nonneg (gRen Z ħ) n τ) (V τ σ) p.1 p.2 *
        (ρ * lamN T (n + 1) p.2 (eps (gRen Z ħ) n τ) - ρ * lamN T (n + 1) p.1 (eps (gRen Z ħ) n σ))) W ∧
      -(ϑ * Real.log (circleZ T (eps (gRen Z ħ) n τ) (ρ / ϑ) (n + 1) / circleZ T (eps (gRen Z ħ) n σ) (ρ / ϑ) (n + 1))) ≤ W ∧
      (a - 1) * (ρ * thermE T n (eps (gRen Z ħ) n σ) (ρ / ϑ)) ≤ W ∧ W ≤ (b - 1) * (ρ * thermE T n (eps (gRen Z ħ) n σ) (ρ / ϑ)) := by
  intro ρ
  have hρ : 0 < ρ := by positivity
  have hσ := eps_nonneg (gRen Z ħ) n σ
  have hτ := eps_nonneg (gRen Z ħ) n τ
  have ht : 0 < ρ / ϑ := by positivity
  have hU := hasSum_thermE T (n := n) hσ ht
  have hw := thermW_nonneg T (n := n) hσ ht
  have hM : Summable fun j => thermW T n (eps (gRen Z ħ) n σ) (ρ / ϑ) j * E j :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hw j) ((mul_nonneg ha (lam_nonneg T hσ j)).trans (hb j).1))
      (fun j => (mul_le_mul_of_nonneg_left (hb j).2 (hw j)).trans (le_of_eq (by ring))) (hU.summable.mul_left b)
  obtain ⟨M, hM⟩ := hM
  have l1 : a * thermE T n (eps (gRen Z ħ) n σ) (ρ / ϑ) ≤ M :=
    hasSum_le (fun j => (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (hb j).1 (hw j))) (hU.mul_left a) hM
  have l2 : M ≤ b * thermE T n (eps (gRen Z ħ) n σ) (ρ / ϑ) :=
    hasSum_le (fun j => (mul_le_mul_of_nonneg_left (hb j).2 (hw j)).trans (le_of_eq (by ring))) hM (hU.mul_left b)
  have h1 := hasSum_work T hσ hτ (V τ σ) (t' := ρ / ϑ) ht hE hM
  have h2 := second_law T hσ hτ (V τ σ) ht ht h1
  have h3 := h1.mul_left ϑ
  have e : ϑ * (ρ / ϑ * M - ρ / ϑ * thermE T n (eps (gRen Z ħ) n σ) (ρ / ϑ)) = ρ * M - ρ * thermE T n (eps (gRen Z ħ) n σ) (ρ / ϑ) := by
    have := mul_div_cancel₀ ρ hϑ.ne'
    linear_combination (M - thermE T n (eps (gRen Z ħ) n σ) (ρ / ϑ)) * this
  refine ⟨_, h3.congr_fun fun p => ?_, ?_, ?_, ?_⟩
  · field_simp
  · rw [Real.log_div (circleZ_pos T (n + 1) hτ ht).ne' (circleZ_pos T (n + 1) hσ ht).ne']
    have := mul_le_mul_of_nonneg_left h2 hϑ.le
    linarith
  · rw [e]; have := mul_le_mul_of_nonneg_left l1 hρ.le; linarith
  · rw [e]; have := mul_le_mul_of_nonneg_left l2 hρ.le; linarith

/-- **The second law of the Gowdy lattice, toward the singularity.** For levels of the time `σ` thermal at the temperature `ϑ` and carried to a time `τ ≥ σ`, the mean work `W` exists, is at least the change of the free energy, is not positive, and
is at least `−(1 − e^{−2(τ−σ)})` times the mean energy at the start. -/
theorem gowdy_second_law {σ τ : ℝ} (h : σ ≤ τ) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    let ρ := ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L)
    ∃ W : ℝ, HasSum (fun p : ℕ × ℕ => thermW T n (eps (gRen Z ħ) n σ) (ρ / ϑ) p.1 * jump T (eps_nonneg (gRen Z ħ) n σ) (eps_nonneg (gRen Z ħ) n τ) (V τ σ) p.1 p.2 *
        (ρ * lamN T (n + 1) p.2 (eps (gRen Z ħ) n τ) - ρ * lamN T (n + 1) p.1 (eps (gRen Z ħ) n σ))) W ∧
      -(ϑ * Real.log (circleZ T (eps (gRen Z ħ) n τ) (ρ / ϑ) (n + 1) / circleZ T (eps (gRen Z ħ) n σ) (ρ / ϑ) (n + 1))) ≤ W ∧
      -((1 - Real.exp (-2 * (τ - σ))) * (ρ * thermE T n (eps (gRen Z ħ) n σ) (ρ / ϑ))) ≤ W ∧ W ≤ 0 := by
  intro ρ
  obtain ⟨E, hE, h1, -⟩ := carried_energy T hn hL hV σ τ
  obtain ⟨W, w1, w2, w3, w4⟩ := work_between T hn hL hV σ τ hϑ (a := Real.exp (-2 * (τ - σ))) (b := 1) (Real.exp_pos _).le hE
    (fun j => ⟨(h1 h j).1, by rw [one_mul]; exact (h1 h j).2⟩)
  refine ⟨W, w1, w2, le_trans (le_of_eq (by ring)) w3, ?_⟩
  rwa [sub_self, zero_mul] at w4

/-- **The second law away from the singularity**, `τ ≤ σ`: work is done on the lattice, at least the change of the free energy and at most `e^{2(σ−τ)} − 1` times the mean energy at the start. -/
theorem gowdy_second_law_back {σ τ : ℝ} (h : τ ≤ σ) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    let ρ := ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L)
    ∃ W : ℝ, HasSum (fun p : ℕ × ℕ => thermW T n (eps (gRen Z ħ) n σ) (ρ / ϑ) p.1 * jump T (eps_nonneg (gRen Z ħ) n σ) (eps_nonneg (gRen Z ħ) n τ) (V τ σ) p.1 p.2 *
        (ρ * lamN T (n + 1) p.2 (eps (gRen Z ħ) n τ) - ρ * lamN T (n + 1) p.1 (eps (gRen Z ħ) n σ))) W ∧
      -(ϑ * Real.log (circleZ T (eps (gRen Z ħ) n τ) (ρ / ϑ) (n + 1) / circleZ T (eps (gRen Z ħ) n σ) (ρ / ϑ) (n + 1))) ≤ W ∧
      0 ≤ W ∧ W ≤ (Real.exp (2 * (σ - τ)) - 1) * (ρ * thermE T n (eps (gRen Z ħ) n σ) (ρ / ϑ)) := by
  intro ρ
  obtain ⟨E, hE, -, h1⟩ := carried_energy T hn hL hV σ τ
  obtain ⟨W, w1, w2, w3, w4⟩ := work_between T hn hL hV σ τ hϑ (a := 1) (b := Real.exp (2 * (σ - τ))) one_pos.le hE
    (fun j => ⟨by rw [one_mul]; exact (h1 h j).1, (h1 h j).2⟩)
  refine ⟨W, w1, w2, ?_, w4⟩
  rwa [sub_self, zero_mul] at w3

end RH.LatticeWork

#print axioms RH.LatticeWork.hasSum_jump_from
#print axioms RH.LatticeWork.work_identity
#print axioms RH.LatticeWork.second_law
#print axioms RH.LatticeWork.sudden_law
#print axioms RH.LatticeWork.gowdy_work_identity
#print axioms RH.LatticeWork.gowdy_second_law
#print axioms RH.LatticeWork.gowdy_second_law_back
