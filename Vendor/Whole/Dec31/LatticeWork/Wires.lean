import Vendor.Whole.Dec31.LatticeWork.Work

/-!
# The work identity wired to the lattice's entropy, temperature, heat and flips

Tom, 2026-12-31: "so wire it up". `Work.lean` has one average over what the evolution does to a thermal start. Here it is joined, by name, to what the tree says of the thermal states: `thermal_dQ` (`S = tQ + log Z`), `existsUnique_thermQ` (a heat
has one temperature), `heat_ceiling` and `gap_flip_le_heat`.

Levels of the coupling `ε`, thermal at `t`, are carried by a unitary `U` and read at the coupling `ε'`. `H` is the mean heat after that, above the lowest level of `ε'`, without the rate.

* **`start_entropy_le`**: `S(ε, t) ≤ t' H + log thermZ(ε', t')` for every `t' > 0`: Gibbs' inequality (`flipEntropy_le`) for the carried mixture, with the entropy it had at the start.
* `heat_pos`: `H > 0`: a unitary cannot bring all the levels to the lowest one.
* **`entropy_rises`**: there is exactly one `t' > 0` at which the thermal heat of `ε'` is `H`, and `S(ε, t) ≤ S(ε', t')`: **the thermal entropy at the energy the lattice has does not fall**, whatever the unitary.
* `mean_flips`: `gap · (mean probability of having flipped) ≤ H`.
* **`gowdy_entropy_rises`**: so for the evolution of the Gowdy lattice, from any time to any other, toward the singularity or away from it. **`gowdy_warm_ceiling`**: toward the singularity `H ≤ Q(σ) + (λ_0(σ) − λ_0(τ))`, the ceiling `heat_ceiling` with
  the heat of the start added, and the same bounds the mean flips.

**What it teaches.** The entropy does not pick a direction of time. Start the lattice thermal at any moment and go either way: if it were to settle at the energy it then has, it would have at least the entropy it began with. The
unitary evolution keeps the entropy of the mixture; what rises is the entropy of the thermal state with its energy. The direction is picked by the light cone and the work (Tom, 2026-12-31: "the time crystal light cone is aligned with gravity
though"): toward the singularity the cone closes (`RH.GravityLaw.Root.cone_lt`), the coupling `e^{−2τ}/(ħZ)²` is the square of the cone's speed `e^{−τ}` over `(ħZ)²` (`gRen_eps`), and the mean work is `≤ 0` there and `≥ 0` the other way
(`gowdy_second_law`, `gowdy_second_law_back`).

**Triviality check.** `entropy_rises` is `second_law` at two temperatures and the existence of the second one. It holds for any two operators with discrete spectrum, simple lowest level and finite partition functions. The lattice's own are `gapN_pos`, `hasSum_circleZ`
and, for the heat, `energy_two_sided`.

**What it is not.** That the lattice does settle: nothing here brings it to thermal probabilities. `S` of the later time is not the entropy of the carried mixture. Nothing is uniform in the number of points: `UniformFlips` and `UniformFlipEntropy` stay named.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.LatticeWork

open Set Filter RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit RH.GravityLaw.RootIILimit.Gibbs
open RH.GravityLaw.CircleBox (circleZ hasSum_circleZ circleZ_pos)

open scoped Topology InnerProductSpace

variable {κ : Type*} (T : WaveSystem κ) {n : ℕ}

section any

variable {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (U : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1))

include hε in
theorem log_circleZ {t : ℝ} (ht : 0 < t) : Real.log (circleZ T ε t (n + 1)) = Real.log (thermZ T n ε t) - t * lamN T (n + 1) 0 ε := by
  rw [thermZ_eq T n hε ht, Real.log_mul (circleZ_pos T (n + 1) hε ht).ne' (Real.exp_pos _).ne', Real.log_exp]; ring

variable {E : ℕ → ℝ} {M t : ℝ} (ht : 0 < t) (hE : ∀ j, HasSum (fun k => lamN T (n + 1) k ε' * jump T hε hε' U j k) (E j))
  (hM : HasSum (fun j => thermW T n ε t j * E j) M)

/-- The heat of one carried level. -/
theorem hasSum_heat_one {j : ℕ} {e : ℝ} (h : HasSum (fun k => lamN T (n + 1) k ε' * jump T hε hε' U j k) e) :
    HasSum (fun k => levN T n ε' k * jump T hε hε' U j k) (e - lamN T (n + 1) 0 ε') := by
  have h1 := h.sub ((hasSum_jump T hε hε' U j).mul_left (lamN T (n + 1) 0 ε'))
  rw [mul_one] at h1
  refine h1.congr_fun fun k => ?_
  rw [levN]; ring

include ht hE hM

/-- **The entropy of the start is at most `t'` times the heat of the end plus `log thermZ` there**, at every `t' > 0`. -/
theorem start_entropy_le {t' : ℝ} (ht' : 0 < t') : thermS T n ε t ≤ t' * (M - lamN T (n + 1) 0 ε') + Real.log (thermZ T n ε' t') := by
  have h := second_law T hε hε' U ht ht' (hasSum_work T hε hε' U (t' := t') ht hE hM)
  rw [log_circleZ T hε ht, log_circleZ T hε' ht', thermE] at h
  rw [(thermal_dQ T n hε ht).1]
  linarith

/-- The mean heat of the end, over the levels of the start. -/
theorem hasSum_mean_heat : HasSum (fun j => thermW T n ε t j * (E j - lamN T (n + 1) 0 ε')) (M - lamN T (n + 1) 0 ε') := by
  have h := hM.sub ((hasSum_thermW T (n := n) hε ht).mul_right (lamN T (n + 1) 0 ε'))
  rw [one_mul] at h
  exact h.congr_fun fun j => by ring

/-- **The lattice stays warm**: no unitary brings all the levels to the lowest one. -/
theorem heat_pos : 0 < M - lamN T (n + 1) 0 ε' := by
  have he := levels_lattice T n hε'
  have hH := hasSum_mean_heat T hε hε' U ht hE hM
  have e0 : ∀ j, 0 ≤ E j - lamN T (n + 1) 0 ε' := fun j =>
    (hasSum_heat_one T hε hε' U (hE j)).nonneg fun k => mul_nonneg (he.nonneg k) (jump_nonneg T hε hε' U j k)
  have w0 : ∀ j, 0 < thermW T n ε t j := gW_pos (levels_lattice T n hε) ht
  have h0 : ∀ j, 0 ≤ thermW T n ε t j * (E j - lamN T (n + 1) 0 ε') := fun j => mul_nonneg (w0 j).le (e0 j)
  rcases (hH.nonneg h0).eq_or_lt with h | h
  · exfalso
    rw [← h, hasSum_zero_iff_of_nonneg h0] at hH
    have one : ∀ j, jump T hε hε' U j 0 = 1 := fun j => by
      have h1 : E j - lamN T (n + 1) 0 ε' = 0 := (mul_eq_zero.1 (congrFun hH j)).resolve_left (w0 j).ne'
      have h2 := hasSum_heat_one T hε hε' U (hE j)
      rw [h1, hasSum_zero_iff_of_nonneg fun k => mul_nonneg (he.nonneg k) (jump_nonneg T hε hε' U j k)] at h2
      have h3 : ∀ k, k ≠ 0 → jump T hε hε' U j k = 0 := fun k hk => by
        refine (mul_eq_zero.1 (congrFun h2 k)).resolve_left (ne_of_gt ?_)
        have g := gapN_pos T n hε'
        have m := lamN_mono T (n + 1) hε' (Nat.one_le_iff_ne_zero.2 hk)
        rw [← levN_one, levN] at g
        rw [levN]; linarith
      exact (hasSum_single 0 h3).unique (hasSum_jump T hε hε' U j)
    have h4 := sum_le_hasSum {0, 1} (fun j _ => jump_nonneg T hε hε' U j 0) (hasSum_jump_from T hε hε' U 0)
    rw [Finset.sum_pair zero_ne_one, one, one] at h4
    linarith
  · exact h

/-- **The thermal entropy at the energy the lattice has does not fall.** The mean heat of the end is the thermal heat of the coupling `ε'` at exactly one `t' > 0`, and the thermal entropy there is at least the entropy of the start. -/
theorem entropy_rises : ∃! t' : ℝ, 0 < t' ∧ thermQ T n ε' t' = M - lamN T (n + 1) 0 ε' ∧ thermS T n ε t ≤ thermS T n ε' t' := by
  obtain ⟨t', ⟨h1, h2⟩, h3⟩ := existsUnique_thermQ T n hε' (heat_pos T hε hε' U ht hE hM)
  refine ⟨t', ⟨h1, h2, ?_⟩, fun s hs => h3 s ⟨hs.1, hs.2.1⟩⟩
  rw [(thermal_dQ T n hε' h1).1, h2]
  exact start_entropy_le T hε hε' U ht hE hM h1

/-- **The flips**: the gap of the end times the mean probability of having flipped is at most the mean heat. -/
theorem mean_flips : ∃ P : ℝ, HasSum (fun j => thermW T n ε t j * flipProb T n hε' (U (eigB T (n + 1) hε j))) P ∧
    gapN T n ε' * P ≤ M - lamN T (n + 1) 0 ε' := by
  have w0 := thermW_nonneg T (n := n) hε ht
  have hf : ∀ j, flipProb T n hε' (U (eigB T (n + 1) hε j)) = 1 - jump T hε hε' U j 0 := fun j => rfl
  have f0 : ∀ j, 0 ≤ flipProb T n hε' (U (eigB T (n + 1) hε j)) := fun j => flipProb_nonneg T hε' (norm_carried T hε U j)
  have f1 : ∀ j, flipProb T n hε' (U (eigB T (n + 1) hε j)) ≤ 1 := fun j => by
    rw [hf]; linarith [jump_nonneg T hε hε' U j 0]
  obtain ⟨P, hP⟩ : Summable fun j => thermW T n ε t j * flipProb T n hε' (U (eigB T (n + 1) hε j)) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (w0 j) (f0 j)) (fun j => mul_le_of_le_one_right (w0 j) (f1 j)) (hasSum_thermW T (n := n) hε ht).summable
  refine ⟨P, hP, hasSum_le (fun j => ?_) (hP.mul_left (gapN T n ε')) (hasSum_mean_heat T hε hε' U ht hE hM)⟩
  have h1 := ((hasSum_jump T hε hε' U j).sub (hasSum_ite_eq 0 (jump T hε hε' U j 0))).mul_left (gapN T n ε')
  have h2 := hasSum_le (fun k => ?_) h1 (hasSum_heat_one T hε hε' U (hE j))
  · rw [← hf] at h2
    calc _ = thermW T n ε t j * (gapN T n ε' * flipProb T n hε' (U (eigB T (n + 1) hε j))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (w0 j)
  · by_cases hk : k = 0
    · subst hk; simp [(levels_lattice T n hε').zero]
    · rw [if_neg hk, sub_zero]
      refine mul_le_mul_of_nonneg_right ?_ (jump_nonneg T hε hε' U j k)
      have m := lamN_mono T (n + 1) hε' (Nat.one_le_iff_ne_zero.2 hk)
      rw [← levN_one, levN, levN]; linarith

end any

/-! ## The Gowdy lattice -/

variable {L : ℝ} {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hn : 0 < ħ * Z ħ n) (hL : 0 < L) {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
  (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V)
include hn hL hV

/-- The mean energy of the carried levels exists, at every pair of times. -/
theorem exists_mean (σ τ : ℝ) {t : ℝ} (ht : 0 < t) : ∃ (E : ℕ → ℝ) (M : ℝ),
    (∀ j, HasSum (fun k => lamN T (n + 1) k (eps (gRen Z ħ) n τ) * jump T (eps_nonneg (gRen Z ħ) n σ) (eps_nonneg (gRen Z ħ) n τ) (V τ σ) j k) (E j)) ∧
    HasSum (fun j => thermW T n (eps (gRen Z ħ) n σ) t j * E j) M ∧ (σ ≤ τ → M ≤ thermE T n (eps (gRen Z ħ) n σ) t) := by
  have hσ := eps_nonneg (gRen Z ħ) n σ
  have hτ := eps_nonneg (gRen Z ħ) n τ
  have hw := thermW_nonneg T (n := n) hσ ht
  have hU := hasSum_thermE T (n := n) hσ ht
  obtain ⟨E, hE, h1, h2⟩ := carried_energy T hn hL hV σ τ
  have e0 : ∀ j, 0 ≤ E j := fun j => (hE j).nonneg fun k => mul_nonneg (lam_nonneg T hτ k) (jump_nonneg T hσ hτ (V τ σ) j k)
  have hb : ∃ b : ℝ, ∀ j, E j ≤ b * lamN T (n + 1) j (eps (gRen Z ħ) n σ) := by
    rcases le_total σ τ with h | h
    · exact ⟨1, fun j => by rw [one_mul]; exact (h1 h j).2⟩
    · exact ⟨_, fun j => (h2 h j).2⟩
  obtain ⟨b, hb⟩ := hb
  obtain ⟨M, hM⟩ : Summable fun j => thermW T n (eps (gRen Z ħ) n σ) t j * E j :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hw j) (e0 j)) (fun j => (mul_le_mul_of_nonneg_left (hb j) (hw j)).trans (le_of_eq (by ring))) (hU.summable.mul_left b)
  exact ⟨E, M, hE, hM, fun h => hasSum_le (fun j => mul_le_mul_of_nonneg_left (h1 h j).2 (hw j)) hM hU⟩

/-- **The entropy of the Gowdy lattice does not fall, in either direction of time.** Levels of the time `σ`, thermal at `t` (the rate over the temperature), carried to any time `τ`: their mean heat `H > 0` is the thermal heat of the time `τ` at
exactly one `t'`, and the thermal entropy there is at least that of the start. -/
theorem gowdy_entropy_rises (σ τ : ℝ) {t : ℝ} (ht : 0 < t) : ∃ H : ℝ, 0 < H ∧
    HasSum (fun p : ℕ × ℕ => thermW T n (eps (gRen Z ħ) n σ) t p.1 * jump T (eps_nonneg (gRen Z ħ) n σ) (eps_nonneg (gRen Z ħ) n τ) (V τ σ) p.1 p.2 * levN T n (eps (gRen Z ħ) n τ) p.2) H ∧
    ∃! t' : ℝ, 0 < t' ∧ thermQ T n (eps (gRen Z ħ) n τ) t' = H ∧ thermS T n (eps (gRen Z ħ) n σ) t ≤ thermS T n (eps (gRen Z ħ) n τ) t' := by
  have hσ := eps_nonneg (gRen Z ħ) n σ
  have hτ := eps_nonneg (gRen Z ħ) n τ
  obtain ⟨E, M, hE, hM, -⟩ := exists_mean T hn hL hV σ τ ht
  refine ⟨_, heat_pos T hσ hτ (V τ σ) ht hE hM, ?_, entropy_rises T hσ hτ (V τ σ) ht hE hM⟩
  refine (hasSum_pairs (f := fun j k => thermW T n (eps (gRen Z ħ) n σ) t j * (levN T n (eps (gRen Z ħ) n τ) k * jump T hσ hτ (V τ σ) j k))
    (fun j k => mul_nonneg (thermW_nonneg T hσ ht j) (mul_nonneg ((levels_lattice T n hτ).nonneg k) (jump_nonneg T hσ hτ (V τ σ) j k)))
    (fun j => (hasSum_heat_one T hσ hτ (V τ σ) (hE j)).mul_left _) (hasSum_mean_heat T hσ hτ (V τ σ) ht hE hM)).congr_fun fun p => ?_
  ring

/-- **The ceiling of the heat for a warm start**, toward the singularity: the mean heat is at most the heat of the start plus the drop of the lowest energy, and the gap times the mean probability of having flipped is at most the same. With no heat at the
start it is the bound of `heat_ceiling`. -/
theorem gowdy_warm_ceiling {σ τ : ℝ} (h : σ ≤ τ) {t : ℝ} (ht : 0 < t) : ∃ H P : ℝ,
    HasSum (fun p : ℕ × ℕ => thermW T n (eps (gRen Z ħ) n σ) t p.1 * jump T (eps_nonneg (gRen Z ħ) n σ) (eps_nonneg (gRen Z ħ) n τ) (V τ σ) p.1 p.2 * levN T n (eps (gRen Z ħ) n τ) p.2) H ∧
    HasSum (fun j => thermW T n (eps (gRen Z ħ) n σ) t j * flipProb T n (eps_nonneg (gRen Z ħ) n τ) (V τ σ (eigB T (n + 1) (eps_nonneg (gRen Z ħ) n σ) j))) P ∧
    gapN T n (eps (gRen Z ħ) n τ) * P ≤ H ∧
    H ≤ thermQ T n (eps (gRen Z ħ) n σ) t + (lamN T (n + 1) 0 (eps (gRen Z ħ) n σ) - lamN T (n + 1) 0 (eps (gRen Z ħ) n τ)) := by
  have hσ := eps_nonneg (gRen Z ħ) n σ
  have hτ := eps_nonneg (gRen Z ħ) n τ
  obtain ⟨E, M, hE, hM, h1⟩ := exists_mean T hn hL hV σ τ ht
  obtain ⟨P, hP, h2⟩ := mean_flips T hσ hτ (V τ σ) ht hE hM
  refine ⟨_, P, ?_, hP, h2, ?_⟩
  · refine (hasSum_pairs (f := fun j k => thermW T n (eps (gRen Z ħ) n σ) t j * (levN T n (eps (gRen Z ħ) n τ) k * jump T hσ hτ (V τ σ) j k))
      (fun j k => mul_nonneg (thermW_nonneg T hσ ht j) (mul_nonneg ((levels_lattice T n hτ).nonneg k) (jump_nonneg T hσ hτ (V τ σ) j k)))
      (fun j => (hasSum_heat_one T hσ hτ (V τ σ) (hE j)).mul_left _) (hasSum_mean_heat T hσ hτ (V τ σ) ht hE hM)).congr_fun fun p => ?_
    ring
  · have := h1 h
    rw [thermE] at this
    linarith

end RH.LatticeWork

#print axioms RH.LatticeWork.start_entropy_le
#print axioms RH.LatticeWork.heat_pos
#print axioms RH.LatticeWork.entropy_rises
#print axioms RH.LatticeWork.mean_flips
#print axioms RH.LatticeWork.gowdy_entropy_rises
#print axioms RH.LatticeWork.gowdy_warm_ceiling
