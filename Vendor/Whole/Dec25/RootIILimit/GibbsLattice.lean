import Vendor.Whole.Dec25.RootIILimit.GibbsSum
import Vendor.Whole.Dec25.RootIILimit.FlipHeat
import Vendor.Whole.Dec25.CircleBox.CircleTrace

/-!
# Temperature, entropy and heat on the lattice

For the Hamiltonian of `n + 1` points of the table at the coupling `ε ≥ 0`, before the rate. `levN k = λ_k − λ_0`, `levW x k = |⟨e_k, x⟩|²` the probability of the level `k` in the state `x`,
`flipEntropy x = ∑ −p_k log p_k`, `thermZ t = ∑ e^{−t (λ_k − λ_0)}`. The heat is the tree's `enN`.

* `thermZ_eq`: `thermZ t = circleZ · e^{t λ_0}`, `circleZ` the partition function of the one-box method.
* **`flipEntropy_le`**: for every state of norm `1` of the form domain and every `t > 0`, `flipEntropy ≤ t · heat + log thermZ(t)`. **`flipEntropy_eq_iff`**: equality exactly when the
  probabilities of the levels are the thermal ones. **`exists_thermal_state`**: there is such a state in the form domain, at every `t`, so the bound is attained.
* **`free_energy_le`**: with a rate `ρ > 0` in front of the Hamiltonian, `−T log thermZ(ρ/T) ≤ ρ · heat − T · flipEntropy` for every `T > 0`. `gowdy_entropy_le`: at the rate
  `ρ = ħZ(n+1)/2L` of the Gowdy lattice: `t = ρ/T` has one factor `n + 1`.
* **`thermal_dQ`**: along the thermal probabilities `Q = −(log thermZ)'`, `S = t Q + log thermZ`, `S' = t Q'`, `Q' < 0`.
* **`exists_temperature`**: a state that has flipped has heat equal to the thermal heat at exactly one `t > 0`, and its entropy is at most the thermal entropy there.
* **`flip_heat_entropy`**: for every state of norm `1` and every `t > 0`, `h(flipProb) ≤ flipEntropy ≤ t · heat + log thermZ(t)` and `gap · flipProb ≤ heat`, `h` the two-outcome entropy.
  `thermal_flipProb`: in a thermal state `flipProb = 1 − 1/thermZ`. **`heat_without_entropy`**: the state `e_1` has flipped with probability `1`, has the heat `gap` and entropy `0`; so the heat
  and the flips are not bounded by the entropy.

**Triviality.** Everything but `gapN > 0` and the convergence of the partition function holds for any operator with discrete spectrum and finite partition function (`GibbsSum.lean`). What is
about the lattice: that `∑ e^{−tλ_k}` converges (`hasSum_circleZ`, from Weyl's law), that the lowest level is simple (`gapN_pos`), and that the heat, the partition function and the flips are
the tree's own. The state is pure: `flipEntropy` is the entropy of the outcome of a measurement of the level, not von Neumann's entropy, which is `0`. No dynamics is used: nothing here
says that the evolution brings a state to thermal probabilities.

Used by name: `heat_hasSum`, `hasSum_norm_sq`, `flipProb`, `gap_flip_le_heat`, `heat_eq_zero_iff`, `eigSpec` (`FlipHeat.lean`), `gapN_pos` (`SeedGap.lean`), `hasSum_circleZ`
(`CircleBox/CircleTrace.lean`), `Spectral` (`ManyPoints/Eigenvalues.lean`), `GibbsSum.lean`. New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Set Filter RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit.Gibbs

open scoped Topology InnerProductSpace

/-! ## 0. A state with given coefficients -/

section state

universe w

variable {Q : Type*} {H : Type w} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Coefficients with a finite form belong to a vector of the form domain. -/
theorem exists_of_coeff {j : FormEmb Q H} {M : Q →L[ℂ] Q} (S : Spectral j M) (hM : 1 ≤ M) {c : ℕ → ℂ}
    (hc : Summable fun k => (1 + S.lam k) * ‖c k‖ ^ 2) : ∃ q : Q, ∀ k, ⟪S.e k, j.emb q⟫_ℂ = c k := by
  have ha0 : ∀ k, 0 ≤ (1 + S.lam k) * ‖c k‖ ^ 2 := fun k => by have := S.nonneg hM k; positivity
  have hww : ∀ s : Finset ℕ, ⟪∑ k ∈ s, c k • S.φ k, M (∑ k ∈ s, c k • S.φ k)⟫_ℂ = ((∑ k ∈ s, (1 + S.lam k) * ‖c k‖ ^ 2 : ℝ) : ℂ) := fun s => by
    have h1 : ∀ k ∈ s, ⟪∑ k ∈ s, c k • S.φ k, M (S.φ k)⟫_ℂ = (1 + S.lam k : ℂ) * (starRingEnd ℂ) (c k) := fun k hk => by
      rw [sum_inner, Finset.sum_eq_single k]
      · rw [inner_smul_left, S.inner_φ, if_pos rfl]; ring
      · intro m _ hm
        rw [inner_smul_left, S.inner_φ, if_neg hm, mul_zero]
      · exact fun h => absurd hk h
    conv_lhs => rw [show M (∑ k ∈ s, c k • S.φ k) = ∑ k ∈ s, c k • M (S.φ k) by simp only [map_sum, map_smul]]
    rw [inner_sum]
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [inner_smul_right, h1 k hk, ← Complex.mul_conj']
    ring
  have sw : Summable fun k => c k • S.φ k := by
    rw [summable_iff_vanishing_norm]
    intro δ hδ
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hc (δ ^ 2) (by positivity)
    refine ⟨s, fun t ht => ?_⟩
    have h1 := hs t ht
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => ha0 k)] at h1
    have h2 := norm_sq_le_inner hM (∑ k ∈ t, c k • S.φ k)
    rw [hww, Complex.ofReal_re] at h2
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le (h2.trans_lt h1)
  obtain ⟨W, hW⟩ := sw
  refine ⟨W, fun k => ?_⟩
  have t1 : HasSum (fun m => c m • S.e m) (j.emb W) := by
    have := hW.mapL j.emb
    simpa only [map_smul, S.emb_φ] using this
  have t2 := t1.mapL (innerSL ℂ (S.e k))
  have on := orthonormal_iff_ite.1 S.e.orthonormal
  have t3 : HasSum (fun m => innerSL ℂ (S.e k) (c m • S.e m)) (c k) := by
    refine (hasSum_ite_eq k (c k)).congr_fun fun m => ?_
    rw [innerSL_apply_apply, inner_smul_right, on]
    by_cases h : m = k
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
  exact t2.unique t3

end state

variable {κ : Type*} (T : WaveSystem κ) (n : ℕ)

/-! ## 1. The levels, the entropy of the flips and the partition function -/

/-- The levels above the lowest one. -/
def levN (ε : ℝ) (k : ℕ) : ℝ := lamN T (n + 1) k ε - lamN T (n + 1) 0 ε

/-- The probability of the level `k` in the state `x`. -/
def levW {ε : ℝ} (hε : 0 ≤ ε) (x : HN (n + 1)) (k : ℕ) : ℝ := ‖⟪eigB T (n + 1) hε k, x⟫_ℂ‖ ^ 2

/-- **The entropy of the flips**: of the probabilities of the levels. -/
def flipEntropy {ε : ℝ} (hε : 0 ≤ ε) (x : HN (n + 1)) : ℝ := ent (levW T n hε x)

/-- **The thermal sum over the levels above the lowest one.** -/
def thermZ (ε t : ℝ) : ℝ := gZ (levN T n ε) t

/-- The thermal probability of the level `k`. -/
def thermW (ε t : ℝ) (k : ℕ) : ℝ := gW (levN T n ε) t k

/-- The thermal heat. -/
def thermQ (ε t : ℝ) : ℝ := gQ (levN T n ε) t

/-- The thermal entropy. -/
def thermS (ε t : ℝ) : ℝ := ent (thermW T n ε t)

theorem levN_one (ε : ℝ) : levN T n ε 1 = gapN T n ε := rfl

variable {ε : ℝ} (hε : 0 ≤ ε)
include hε

theorem levels_lattice : Levels (levN T n ε) where
  zero := sub_self _
  nonneg k := sub_nonneg.2 (lamN_mono T (n + 1) hε (Nat.zero_le k))
  summable t ht := by
    refine ((CircleBox.hasSum_circleZ T (n + 1) hε ht).summable.mul_right (Real.exp (t * lamN T (n + 1) 0 ε))).congr fun k => ?_
    rw [← Real.exp_add, levN]; congr 1; ring

/-- **The thermal sum is the partition function of the one-box method**, with the lowest level taken out. -/
theorem thermZ_eq {t : ℝ} (ht : 0 < t) : thermZ T n ε t = CircleBox.circleZ T ε t (n + 1) * Real.exp (t * lamN T (n + 1) 0 ε) := by
  refine ((CircleBox.hasSum_circleZ T (n + 1) hε ht).mul_right (Real.exp (t * lamN T (n + 1) 0 ε))).tsum_eq.symm.trans ?_ |>.symm
  refine tsum_congr fun k => ?_
  rw [← Real.exp_add, levN]; congr 1; ring

theorem one_le_thermZ {t : ℝ} (ht : 0 < t) : 1 ≤ thermZ T n ε t := one_le_gZ (levels_lattice T n hε) ht

theorem levW_nonneg (x : HN (n + 1)) (k : ℕ) : 0 ≤ levW T n hε x k := sq_nonneg _

theorem hasSum_levW {x : HN (n + 1)} (hx : ‖x‖ = 1) : HasSum (levW T n hε x) 1 := by
  have := hasSum_norm_sq T n hε x
  rwa [hx, one_pow] at this

theorem hasSum_heat (q : QN (n + 1)) : HasSum (fun k => levN T n ε k * levW T n hε (embN (n + 1) q) k) (enN T n ε q) := heat_hasSum T n hε q

/-! ## 2. Gibbs' inequality -/

/-- **Temperature, entropy and heat.** For every state of norm `1` in the form domain and every `t > 0` the entropy of the flips converges and is at most `t` times the heat plus the logarithm
of the partition function. -/
theorem flipEntropy_le {t : ℝ} (ht : 0 < t) {q : QN (n + 1)} (hq : ‖embN (n + 1) q‖ = 1) :
    Summable (fun k => Real.negMulLog (levW T n hε (embN (n + 1) q) k)) ∧
      flipEntropy T n hε (embN (n + 1) q) ≤ t * enN T n ε q + Real.log (thermZ T n ε t) :=
  gibbs_le (levels_lattice T n hε) ht (levW_nonneg T n hε _) (hasSum_levW T n hε hq) (hasSum_heat T n hε q)

/-- **Equality holds exactly for the thermal probabilities.** -/
theorem flipEntropy_eq_iff {t : ℝ} (ht : 0 < t) {q : QN (n + 1)} (hq : ‖embN (n + 1) q‖ = 1) :
    flipEntropy T n hε (embN (n + 1) q) = t * enN T n ε q + Real.log (thermZ T n ε t) ↔ ∀ k, levW T n hε (embN (n + 1) q) k = thermW T n ε t k :=
  gibbs_eq_iff (levels_lattice T n hε) ht (levW_nonneg T n hε _) (hasSum_levW T n hε hq) (hasSum_heat T n hε q)

/-- **Heat less temperature times entropy is at least the free energy**, with the rate `ρ` in front of the Hamiltonian: `t = ρ/T`. -/
theorem free_energy_le {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ) {q : QN (n + 1)} (hq : ‖embN (n + 1) q‖ = 1) :
    -(τ * Real.log (thermZ T n ε (ρ / τ))) ≤ ρ * enN T n ε q - τ * flipEntropy T n hε (embN (n + 1) q) := by
  have h := mul_le_mul_of_nonneg_left (flipEntropy_le T n hε (div_pos hρ hτ) hq).2 hτ.le
  have e : τ * (ρ / τ * enN T n ε q + Real.log (thermZ T n ε (ρ / τ))) = ρ * enN T n ε q + τ * Real.log (thermZ T n ε (ρ / τ)) := by
    field_simp
  rw [e] at h
  linarith

/-- The same at the rate `ħZ(n+1)/2L` of `gowdy_first_law` (`FlipLaw.lean`): at the temperature `τ` the entropy is at most `heat/τ + log thermZ`, the heat with its rate, and the partition
function is taken at `t = ħZ(n+1)/(2Lτ)`. -/
theorem gowdy_entropy_le {ħ Z L τ : ℝ} (h1 : 0 < ħ * Z) (hL : 0 < L) (hτ : 0 < τ) {q : QN (n + 1)} (hq : ‖embN (n + 1) q‖ = 1) :
    let ρ := ħ * Z * ((n : ℝ) + 1) / (2 * L)
    flipEntropy T n hε (embN (n + 1) q) ≤ ρ * enN T n ε q / τ + Real.log (thermZ T n ε (ħ * Z * ((n : ℝ) + 1) / (2 * L * τ))) := by
  intro ρ
  have hρ : 0 < ρ := by positivity
  have h := (flipEntropy_le T n hε (div_pos hρ hτ) hq).2
  have e : ħ * Z * ((n : ℝ) + 1) / (2 * L * τ) = ρ / τ := by rw [← div_div]
  rw [e]
  refine h.trans (le_of_eq ?_)
  ring

/-- **The bound is attained**: at every `t > 0` there is a state of the form domain with the thermal probabilities. -/
theorem exists_thermal_state {t : ℝ} (ht : 0 < t) : ∃ q : QN (n + 1), ‖embN (n + 1) q‖ = 1 ∧ (∀ k, levW T n hε (embN (n + 1) q) k = thermW T n ε t k) ∧
    enN T n ε q = thermQ T n ε t ∧ flipEntropy T n hε (embN (n + 1) q) = thermS T n ε t := by
  have he := levels_lattice T n hε
  have hw := hasSum_gW he ht
  have hsq : ∀ k, ‖((√(thermW T n ε t k) : ℝ) : ℂ)‖ ^ 2 = thermW T n ε t k := fun k => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (show 0 ≤ thermW T n ε t k from (gW_pos he ht k).le)]
  obtain ⟨q, hq⟩ := exists_of_coeff (eigSpec T n hε) (one_le_formM (n + 1) hε) (c := fun k => ((√(thermW T n ε t k) : ℝ) : ℂ)) (by
    refine ((hw.summable.mul_left (1 + lamN T (n + 1) 0 ε)).add (hasSum_gQ he ht).summable).congr fun k => ?_
    rw [hsq]
    show _ = (1 + lamN T (n + 1) k ε) * gW (levN T n ε) t k
    rw [levN]; ring)
  have h1 : ∀ k, levW T n hε (embN (n + 1) q) k = thermW T n ε t k := fun k => by
    rw [← hsq k]; exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (hq k)
  refine ⟨q, ?_, h1, ?_, by rw [flipEntropy, funext h1, thermS]⟩
  · have h2 := (hasSum_norm_sq T n hε (embN (n + 1) q)).unique (hw.congr_fun h1)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  · exact (hasSum_heat T n hε q).unique ((hasSum_gQ he ht).congr_fun fun k => by rw [h1]; rfl)

/-! ## 3. `dQ = T dS` -/

/-- **`dQ = T dS` on the lattice**, `T = 1/t`: along the thermal probabilities the entropy is `t Q + log thermZ`, the heat is minus the derivative of `log thermZ`, the heat and the entropy are
differentiable in `t` with `S' = t Q'`, and `Q' < 0`. -/
theorem thermal_dQ {t : ℝ} (ht : 0 < t) : thermS T n ε t = t * thermQ T n ε t + Real.log (thermZ T n ε t) ∧
    HasDerivAt (fun t => Real.log (thermZ T n ε t)) (-thermQ T n ε t) t ∧
    ∃ Q' : ℝ, HasDerivAt (thermQ T n ε) Q' t ∧ HasDerivAt (thermS T n ε) (t * Q') t ∧ Q' < 0 := by
  have he := levels_lattice T n hε
  exact ⟨ent_gW he ht, hasDerivAt_log_gZ he ht, _, hasDerivAt_gQ he ht, hasDerivAt_gS he ht, neg_neg_of_pos (gVar_pos he ht (gapN_pos T n hε))⟩

theorem thermQ_strictAnti : StrictAntiOn (thermQ T n ε) (Ioi 0) := gQ_strictAnti (levels_lattice T n hε) (gapN_pos T n hε)

/-- **The temperature of a heat.** -/
theorem existsUnique_thermQ {Q : ℝ} (hQ : 0 < Q) : ∃! t, 0 < t ∧ thermQ T n ε t = Q := existsUnique_temperature (levels_lattice T n hε) (gapN_pos T n hε) hQ

/-- **A state that has flipped has one temperature**, that of its heat, and its entropy is at most the thermal entropy at that temperature, with equality only for the thermal probabilities. -/
theorem exists_temperature {q : QN (n + 1)} (hq : ‖embN (n + 1) q‖ = 1) (hf : 0 < flipProb T n hε (embN (n + 1) q)) :
    ∃! t, 0 < t ∧ thermQ T n ε t = enN T n ε q ∧ flipEntropy T n hε (embN (n + 1) q) ≤ thermS T n ε t ∧
      (flipEntropy T n hε (embN (n + 1) q) = thermS T n ε t ↔ ∀ k, levW T n hε (embN (n + 1) q) k = thermW T n ε t k) := by
  have h0 : 0 < enN T n ε q := (mul_pos (gapN_pos T n hε) hf).trans_le (gap_flip_le_heat T hε hq)
  obtain ⟨t, ⟨ht, h1⟩, h2⟩ := existsUnique_thermQ T n hε h0
  have h3 := hasSum_heat T n hε q
  rw [← h1] at h3
  obtain ⟨h4, h5⟩ := ent_le_thermal (levels_lattice T n hε) ht (levW_nonneg T n hε _) (hasSum_levW T n hε hq) h3
  exact ⟨t, ⟨ht, h1, h4, h5⟩, fun s hs => h2 s ⟨hs.1, hs.2.1⟩⟩

/-! ## 4. The flips -/

/-- **The flips, the heat and the entropy of any state**: the two-outcome entropy of having flipped is at most the entropy of the flips, which is at most `t` times the heat plus `log thermZ(t)`
at every `t`, and the gap times the probability of having flipped is at most the heat. -/
theorem flip_heat_entropy {t : ℝ} (ht : 0 < t) {q : QN (n + 1)} (hq : ‖embN (n + 1) q‖ = 1) :
    Real.binEntropy (flipProb T n hε (embN (n + 1) q)) ≤ flipEntropy T n hε (embN (n + 1) q) ∧
    flipEntropy T n hε (embN (n + 1) q) ≤ t * enN T n ε q + Real.log (thermZ T n ε t) ∧
    gapN T n ε * flipProb T n hε (embN (n + 1) q) ≤ enN T n ε q := by
  obtain ⟨h1, h2⟩ := flipEntropy_le T n hε ht hq
  exact ⟨binEntropy_le_ent (levW_nonneg T n hε _) (hasSum_levW T n hε hq) h1, h2, gap_flip_le_heat T hε hq⟩

/-- In a state with the thermal probabilities the probability of having flipped is `1 − 1/thermZ`. -/
theorem thermal_flipProb {t : ℝ} (ht : 0 < t) {x : HN (n + 1)} (hx : ∀ k, levW T n hε x k = thermW T n ε t k) : flipProb T n hε x = 1 - 1 / thermZ T n ε t := by
  have h : ‖⟪vac T (n + 1) hε, x⟫_ℂ‖ ^ 2 = thermW T n ε t 0 := hx 0
  rw [flipProb, h, thermW, gW_zero (levels_lattice T n hε) ht, thermZ]

/-- **Heat and flips without entropy**: the first excited level has flipped with probability `1`, its heat is the gap and its entropy is `0`. -/
theorem heat_without_entropy : ∃ q : QN (n + 1), ‖embN (n + 1) q‖ = 1 ∧ flipProb T n hε (embN (n + 1) q) = 1 ∧ enN T n ε q = gapN T n ε ∧
    flipEntropy T n hε (embN (n + 1) q) = 0 := by
  have on := orthonormal_iff_ite.1 (eigB T (n + 1) hε).orthonormal
  obtain ⟨q, hq⟩ : ∃ q, embN (n + 1) q = eigB T (n + 1) hε 1 := ⟨(eigSpec T n hε).φ 1, (eigSpec T n hε).emb_φ 1⟩
  have h1 : ∀ k, levW T n hε (embN (n + 1) q) k = if k = 1 then 1 else 0 := fun k => by
    rw [levW, hq, on]; split_ifs <;> simp
  refine ⟨q, by rw [hq]; exact (eigB T (n + 1) hε).orthonormal.1 1, ?_, ?_, ?_⟩
  · have h : ‖⟪vac T (n + 1) hε, embN (n + 1) q⟫_ℂ‖ ^ 2 = 0 := (h1 0).trans (if_neg zero_ne_one)
    rw [flipProb, h, sub_zero]
  · refine (hasSum_heat T n hε q).unique ((hasSum_ite_eq 1 (gapN T n ε)).congr_fun fun k => ?_)
    rw [h1]
    by_cases h : k = 1
    · subst h; simp [levN_one]
    · simp [h]
  · rw [flipEntropy, ent]
    refine (tsum_congr fun k => ?_).trans tsum_zero
    rw [h1]; split_ifs <;> simp

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.thermZ_eq
#print axioms RH.GravityLaw.RootIILimit.flipEntropy_le
#print axioms RH.GravityLaw.RootIILimit.flipEntropy_eq_iff
#print axioms RH.GravityLaw.RootIILimit.free_energy_le
#print axioms RH.GravityLaw.RootIILimit.gowdy_entropy_le
#print axioms RH.GravityLaw.RootIILimit.exists_thermal_state
#print axioms RH.GravityLaw.RootIILimit.thermal_dQ
#print axioms RH.GravityLaw.RootIILimit.exists_temperature
#print axioms RH.GravityLaw.RootIILimit.flip_heat_entropy
#print axioms RH.GravityLaw.RootIILimit.thermal_flipProb
#print axioms RH.GravityLaw.RootIILimit.heat_without_entropy
