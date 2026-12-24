import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements
import Mathlib.Tactic

/-!
# Statements V3 content (1/6): the target forces a pure `SU(2)` lattice statement

`wE_lin4`, `renorm_connected` (the vacuum subtraction `c_k` cancels from connected correlators;
`z_k` enters as `z_k ^ 2`), `hilbert_gram_is_su2_lattice_limit` (every OS Gram entry of every
`WightmanMassGapQFT N` is a limit of concrete `SU(N)` Wilson Haar expectations, so a free field
cannot be substituted), `renormalized_cov_tendsto`, `package_forces_lattice_profile` and
`clay_su2_forces_pure_lattice_statement`.

**What remains (read first).** `YMSpec.V3Content.clay_su2_forces_pure_lattice_statement`
(`YMSpec/V3Content.lean`) proves that `StatementsV3.ClayYangMillsSU2` implies a statement about
the concrete `SU(2)` Wilson lattice measure alone: there exist a schedule `β_k → ∞`, `a_k → 0`,
`L_k a_k → ∞` and `z_k > 0` such that for every `d ≠ 0` the renormalised plaquette-density
covariance `z_k ^ 2 · Cov_{β_k, L_k}(s(0), s(⌊d / a_k⌋ e_0))` converges to a profile `ℓ(d)` with
`ℓ(1) > 0` and `|ℓ(d)| ≤ C e^{-m d}` for `d ≥ 1`, `m > 0`. This weak-coupling scaling profile
with a gap for the `SU(2)` Wilson measure is OPEN. Every proof of the V3 target must establish it
(the converse implication is not claimed). The theorems here are facts about the target statement
(properties every inhabitant must have); none proves anything about Yang–Mills.

Provenance: Claude's adversarial probe `scratch/claude/v3_attack/V3AttackProbe.lean` (sha256
`66a10eca…`, kernel-checked `logs/claude_v3_attack_20261121T153029Z.log`). Proofs verbatim except:
`import Statements` (was `StatementsV3Candidate`), namespace `YMSpec.V3Content` (was
`V3AttackProbe`), `P.nonGaussian_actionObs.1` (was `P.nontrivial_interaction.1`; the field was
renamed in V3), and `#print axioms` moved to `lean/scripts/check_lean.sh`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMSpec.V3Content

open StatementsV3 MeasureTheory Filter

/-! ## 0. Linearity of `wilsonExpectation` on continuous observables -/

section Linearity

variable {N L : ℕ} [NeZero L] (β : ℝ)

theorem wE_lin4 (p q r s : ℝ) (F G H : LatticeConfig N L → ℝ)
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H) :
    wilsonExpectation N L β (fun U => p * F U + q * G U + r * H U + s) =
      p * wilsonExpectation N L β F + q * wilsonExpectation N L β G +
        r * wilsonExpectation N L β H + s := by
  have hS : Continuous (wilsonAction N L β) := wilsonAction_continuous N L β
  have hw : Continuous (fun U : LatticeConfig N L => Real.exp (-wilsonAction N L β U)) :=
    Real.continuous_exp.comp hS.neg
  have hInt : ∀ f : LatticeConfig N L → ℝ, Continuous f → Integrable f (latticeHaar N L) :=
    fun f hf => hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ : wilsonPartitionFunction N L β ≠ 0 := (wilsonPartitionFunction_pos N L β).ne'
  have hZdef : ∫ U, Real.exp (-wilsonAction N L β U) ∂(latticeHaar N L) =
      wilsonPartitionFunction N L β := rfl
  have e : (∫ U, (p * F U + q * G U + r * H U + s) * Real.exp (-wilsonAction N L β U)
        ∂(latticeHaar N L)) =
      p * (∫ U, F U * Real.exp (-wilsonAction N L β U) ∂(latticeHaar N L)) +
      q * (∫ U, G U * Real.exp (-wilsonAction N L β U) ∂(latticeHaar N L)) +
      r * (∫ U, H U * Real.exp (-wilsonAction N L β U) ∂(latticeHaar N L)) +
      s * wilsonPartitionFunction N L β := by
    rw [← hZdef, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul, ← integral_add, ← integral_add, ← integral_add]
    · congr 1
      funext U
      ring
    all_goals exact hInt _ (by fun_prop)
  simp only [wilsonExpectation]
  rw [e, add_div, add_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc, mul_div_assoc,
    div_self hZ, mul_one]

/-- The vacuum subtraction `c` cancels from the connected correlator and `z` enters as `z ^ 2`. -/
theorem renorm_connected (z c : ℝ) (A B : LatticeConfig N L → ℝ)
    (hA : Continuous A) (hB : Continuous B) :
    wilsonExpectation N L β (fun U => z * (A U - c) * (z * (B U - c))) -
        wilsonExpectation N L β (fun U => z * (A U - c)) *
          wilsonExpectation N L β (fun U => z * (B U - c)) =
      z ^ 2 * (wilsonExpectation N L β (fun U => A U * B U) -
        wilsonExpectation N L β A * wilsonExpectation N L β B) := by
  have h2 : wilsonExpectation N L β (fun U => z * (A U - c) * (z * (B U - c))) =
      z ^ 2 * wilsonExpectation N L β (fun U => A U * B U) +
        (-(z ^ 2 * c)) * wilsonExpectation N L β A +
        (-(z ^ 2 * c)) * wilsonExpectation N L β B + z ^ 2 * c ^ 2 := by
    rw [← wE_lin4 β (z ^ 2) (-(z ^ 2 * c)) (-(z ^ 2 * c)) (z ^ 2 * c ^ 2)
      (fun U => A U * B U) A B (hA.mul hB) hA hB]
    congr 1
    funext U
    ring
  have hA1 : wilsonExpectation N L β (fun U => z * (A U - c)) =
      z * wilsonExpectation N L β A + 0 * wilsonExpectation N L β A +
        0 * wilsonExpectation N L β A + (-(z * c)) := by
    rw [← wE_lin4 β z 0 0 (-(z * c)) A A A hA hA hA]
    congr 1
    funext U
    ring
  have hB1 : wilsonExpectation N L β (fun U => z * (B U - c)) =
      z * wilsonExpectation N L β B + 0 * wilsonExpectation N L β B +
        0 * wilsonExpectation N L β B + (-(z * c)) := by
    rw [← wE_lin4 β z 0 0 (-(z * c)) B B B hB hB hB]
    congr 1
    funext U
    ring
  rw [h2, hA1, hB1]
  ring

end Linearity

/-! ## 1. Free-field test: the Hilbert Gram matrix is a limit of `SU(N)` Wilson expectations -/

lemma timeReflect_timeReflect (x : Spacetime4D) : timeReflect (timeReflect x) = x := by
  funext μ
  by_cases h : μ = 0
  · subst h
    simp [timeReflect]
  · simp [timeReflect, Function.update_of_ne h]

lemma timeReflect_apply_zero (x : Spacetime4D) : timeReflect x 0 = -x 0 := by
  simp [timeReflect]

lemma append_reflect_injective {r₁ r₂ : ℕ} (xs₁ : Fin r₁ → Spacetime4D)
    (xs₂ : Fin r₂ → Spacetime4D)
    (h₁ : Function.Injective xs₁) (hp₁ : ∀ i, 0 < xs₁ i 0)
    (h₂ : Function.Injective xs₂) (hp₂ : ∀ j, 0 < xs₂ j 0) :
    Function.Injective (Fin.append (timeReflect ∘ xs₁) xs₂) := by
  have hT : Function.Injective timeReflect :=
    Function.LeftInverse.injective timeReflect_timeReflect
  intro i j hij
  revert hij
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro hij
      rw [Fin.append_left, Fin.append_left] at hij
      rw [h₁ (hT hij)]
    · intro hij
      rw [Fin.append_left, Fin.append_right] at hij
      have h0 := congrFun hij 0
      rw [Function.comp_apply, timeReflect_apply_zero] at h0
      exfalso
      linarith [hp₁ i, hp₂ j]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro hij
      rw [Fin.append_right, Fin.append_left] at hij
      have h0 := congrFun hij 0
      rw [Function.comp_apply, timeReflect_apply_zero] at h0
      exfalso
      linarith [hp₁ j, hp₂ i]
    · intro hij
      rw [Fin.append_right, Fin.append_right] at hij
      rw [h₂ hij]

/-- **Free-field test.** For every inhabitant `W`, every OS Gram entry of `W.HilbertState` is
the limit of concrete `SU(N)` Wilson Haar expectations of the lattice observables, along the
package's own schedule. With `os_span_dense`, this pins `W.HilbertState` to the OS completion of
the `SU(N)` lattice limit. A free field can enter only if the `SU(N)` Wilson measure itself
converges to it. -/
theorem hilbert_gram_is_su2_lattice_limit {N : ℕ} (W : WightmanMassGapQFT N)
    (r₁ r₂ : ℕ) (ops₁ : Fin r₁ → W.osData.Obs) (ops₂ : Fin r₂ → W.osData.Obs)
    (xs₁ : Fin r₁ → Spacetime4D) (xs₂ : Fin r₂ → Spacetime4D)
    (h₁ : Function.Injective xs₁) (hp₁ : ∀ i, 0 < xs₁ i 0)
    (h₂ : Function.Injective xs₂) (hp₂ : ∀ j, 0 < xs₂ j 0) :
    Tendsto
      (fun k => @wilsonExpectation N (W.osData.L_k k) ⟨(W.osData.L_pos k).ne'⟩ (W.osData.β_k k)
        (fun U => ∏ i : Fin (r₁ + r₂),
          W.osData.latObs k (Fin.append (W.osData.obsReflect ∘ ops₁) ops₂ i)
            (continuumToLattice (W.osData.L_k k) (W.osData.a_k k)
              (Fin.append (timeReflect ∘ xs₁) xs₂ i)) U))
      atTop (nhds (inner ℝ (W.osState r₁ ops₁ xs₁) (W.osState r₂ ops₂ xs₂))) := by
  rw [W.os_inner_product r₁ r₂ ops₁ ops₂ xs₁ xs₂ h₁ hp₁ h₂ hp₂]
  exact W.osData.schwinger_from_wilson _ _ _
    (append_reflect_injective xs₁ xs₂ h₁ hp₁ h₂ hp₂)

/-! ## 2. Pure-lattice content forced by any inhabitant -/

/-- Concrete `SU(N)` Wilson covariance of the plaquette action density at two lattice sites. -/
def latticeCov (N L : ℕ) (hL : 0 < L) (β : ℝ) (y y' : LatticeSite L) : ℝ :=
  @wilsonExpectation N L ⟨hL.ne'⟩ β
      (fun U => localWilsonDensity N L U y * localWilsonDensity N L U y') -
    @wilsonExpectation N L ⟨hL.ne'⟩ β (fun U => localWilsonDensity N L U y) *
      @wilsonExpectation N L ⟨hL.ne'⟩ β (fun U => localWilsonDensity N L U y')

lemma pair_injective {a b : Spacetime4D} (hab : a ≠ b) :
    Function.Injective (![a, b] : Fin 2 → Spacetime4D) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hab (by simpa using hij)).elim
  · exact (hab (by simpa using hij.symm)).elim
  · rfl

lemma zero_ne_timePoint {d : ℝ} (hd : d ≠ 0) : (0 : Spacetime4D) ≠ euclideanTimePoint d := by
  intro h
  have h0 : euclideanTimePoint d 0 = (0 : Spacetime4D) 0 := (congrFun h 0).symm
  simp [euclideanTimePoint] at h0
  exact hd h0

lemma norm_zero_sub_timePoint {d : ℝ} (hd : 0 ≤ d) :
    ‖(0 : Spacetime4D) - euclideanTimePoint d‖ = d := by
  rw [zero_sub, norm_neg, euclideanTimePoint, Pi.norm_single, Real.norm_eq_abs, abs_of_nonneg hd]

/-- Each renormalised connected 2-point function of `actionObs` is the limit of `z_k ^ 2` times a
concrete `SU(N)` Wilson plaquette-density covariance; `c_k` has cancelled. -/
theorem renormalized_cov_tendsto {N : ℕ} (P : EuclideanOSPackage N) (x y : Spacetime4D)
    (hxy : x ≠ y) :
    Tendsto (fun k => P.z_k k ^ 2 * latticeCov N (P.L_k k) (P.L_pos k) (P.β_k k)
        (continuumToLattice (P.L_k k) (P.a_k k) x) (continuumToLattice (P.L_k k) (P.a_k k) y))
      atTop (nhds (connectedPair P.schwingerN P.actionObs x y)) := by
  have h2 := P.schwinger_from_wilson 2 ![P.actionObs, P.actionObs] ![x, y] (pair_injective hxy)
  have h1x := P.schwinger_from_wilson 1 ![P.actionObs] ![x] (Function.injective_of_subsingleton _)
  have h1y := P.schwinger_from_wilson 1 ![P.actionObs] ![y] (Function.injective_of_subsingleton _)
  refine (h2.sub (h1x.mul h1y)).congr' (Eventually.of_forall fun k => ?_)
  have : NeZero (P.L_k k) := ⟨(P.L_pos k).ne'⟩
  simp only [Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    P.actionObs_latObs]
  unfold latticeCov
  exact renorm_connected (P.β_k k) (P.z_k k) (P.c_k k)
    (fun U => localWilsonDensity N (P.L_k k) U (continuumToLattice (P.L_k k) (P.a_k k) x))
    (fun U => localWilsonDensity N (P.L_k k) U (continuumToLattice (P.L_k k) (P.a_k k) y))
    (localWilsonDensity_continuous _ _ _) (localWilsonDensity_continuous _ _ _)

/-- Every `EuclideanOSPackage` forces a nontrivial, exponentially clustering scaling profile of the
concrete `SU(N)` plaquette-density covariance, with one common renormalisation `z_k`. -/
theorem package_forces_lattice_profile {N : ℕ} (P : EuclideanOSPackage N) :
    ∃ (ℓ : ℝ → ℝ) (C m : ℝ), 0 < ℓ 1 ∧ 0 ≤ C ∧ 0 < m ∧
      (∀ d : ℝ, 1 ≤ d → |ℓ d| ≤ C * Real.exp (-m * d)) ∧
      ∀ d : ℝ, d ≠ 0 →
        Tendsto (fun k => P.z_k k ^ 2 * latticeCov N (P.L_k k) (P.L_pos k) (P.β_k k)
            (continuumToLattice (P.L_k k) (P.a_k k) 0)
            (continuumToLattice (P.L_k k) (P.a_k k) (euclideanTimePoint d)))
          atTop (nhds (ℓ d)) := by
  obtain ⟨C, hC, hclust⟩ := P.os4_exponential_clustering P.actionObs
  refine ⟨fun d => connectedPair P.schwingerN P.actionObs 0 (euclideanTimePoint d), C,
    P.massGap, P.nonGaussian_actionObs.1, hC, P.massGap_pos, ?_, ?_⟩
  · intro d hd
    have hn := norm_zero_sub_timePoint (show (0 : ℝ) ≤ d by linarith)
    have h := hclust 0 (euclideanTimePoint d) (by rw [hn]; exact hd)
    rwa [hn] at h
  · intro d hd
    exact renormalized_cov_tendsto P 0 _ (zero_ne_timePoint hd)

/-- **Content extraction.** `ClayYangMillsSU2` implies a statement about the concrete `SU(2)`
Wilson lattice measure alone. -/
theorem clay_su2_forces_pure_lattice_statement (h : ClayYangMillsSU2) :
    ∃ (L : ℕ → ℕ) (hL : ∀ k, 0 < L k) (a β z : ℕ → ℝ) (ℓ : ℝ → ℝ) (C m : ℝ),
      Tendsto a atTop (nhds 0) ∧ Tendsto (fun k => (L k : ℝ) * a k) atTop atTop ∧
      Tendsto β atTop atTop ∧ (∀ k, 0 < z k) ∧ 0 < ℓ 1 ∧ 0 ≤ C ∧ 0 < m ∧
      (∀ d : ℝ, 1 ≤ d → |ℓ d| ≤ C * Real.exp (-m * d)) ∧
      ∀ d : ℝ, d ≠ 0 →
        Tendsto (fun k => z k ^ 2 * latticeCov 2 (L k) (hL k) (β k)
            (continuumToLattice (L k) (a k) 0)
            (continuumToLattice (L k) (a k) (euclideanTimePoint d)))
          atTop (nhds (ℓ d)) := by
  obtain ⟨_, ⟨W⟩⟩ := h
  obtain ⟨ℓ, C, m, h1, hC, hm, hdec, hlim⟩ := package_forces_lattice_profile W.osData
  exact ⟨_, W.osData.L_pos, _, _, _, ℓ, C, m, W.osData.a_tendsto_zero,
    W.osData.phys_vol_tendsto_top, W.osData.beta_tendsto_top, W.osData.z_pos, h1, hC, hm, hdec,
    hlim⟩

end YMSpec.V3Content

end
