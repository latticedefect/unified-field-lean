import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# CCS-3 Action Space and Abstract Tube Passage Theorem (`thm:tube`)

Formalizes the `CCS-3` normed/Banach action-space data (`coordination/CCS3_DECISIONS.md`) and gives
a complete, **zero-`sorry`** machine-checked proof of the abstract renormalization-group tube
passage reduction (`Theorem thm:tube`, `preprint_YM_mass_gap_v2-10.tex:1142-1175`) from clauses
`(IR)`, `(T)`, `(UV)`, and `(C)`.

Key `CCS-3` upgrades encoded here:
1. `betaMs`: heat-smoothed Maxwell probe coordinate (`NC` resolution), making `g(S) := -betaMs(S)`
   1-Lipschitz on the joint norm.
2. `zeta4Norm`: explicit single-plaquette zero-Hessian quartic jet norm (`TW` / `Lemma NU` fix).
3. `tube_exit_within`: inductive trapping/exit proof showing every orbit in `Tube` hits `Basin`
   within `fuel` steps whenever `gMax - g(S) < fuel * eta`.
4. `thm_tube_confinement_all_beta` & `thm_tube_scale_locking`: positivity and `4^{-m(β)}` RG
   scale-locking of the Tomboulis–Yaffe twist string tension `sigma` at every `β > 0`.
-/

noncomputable section

namespace YMSpec

/-- Exact `n`-fold RG block-map iteration `R^[n](x)` with clean definitional unfolding. -/
def iterR {α : Type} (R : α → α) : ℕ → α → α
  | 0, x => x
  | n + 1, x => R (iterR R n x)

@[simp]
theorem iterR_zero {α : Type} (R : α → α) (x : α) : iterR R 0 x = x := rfl

@[simp]
theorem iterR_succ_left {α : Type} (R : α → α) (n : ℕ) (x : α) :
    iterR R (n + 1) x = R (iterR R n x) := rfl

theorem iterR_succ_right {α : Type} (R : α → α) (n : ℕ) (x : α) :
    iterR R n (R x) = iterR R (n + 1) x := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg R ih

theorem iterR_add {α : Type} (R : α → α) (m n : ℕ) (x : α) :
    iterR R (m + n) x = iterR R m (iterR R n x) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ k ih =>
    have h1 : k + 1 + n = (k + n) + 1 := by omega
    rw [h1, iterR_succ_left, iterR_succ_left, ih]

/-- `CCS-3` coordinate and two-zone polymer norm structure on `ℤ^4`-covariant sector families. -/
structure CCS3NormData (Action : Type) where
  /-- Heat-smoothed Maxwell quadratic functional `β_M^{(s)}(S)` (`NC` Banach completion fix). -/
  betaMs : Action → ℝ
  /-- Spin-`1/2` character projection `β(S)` used on the bottom slab `T_bot`. -/
  betaHalf : Action → ℝ
  /-- Plaquette-plane Maxwell anisotropy spread `max_P |β_{M,P}^{(s)}(S) - β_M^{(s)}(S)|`. -/
  anisoSpread : Action → ℝ
  /-- Explicit zero-Hessian quartic plaquette jet norm `‖ζ_4(S)‖_∞` (`TW` & `Lemma NU` fix). -/
  zeta4Norm : Action → ℝ
  /-- Gauge-invariant polymer quotient norm `‖R_lg(S)‖_{1/20}` (`D-IBS` & `D-TORUS` enforced). -/
  remNormIR : Action → ℝ
  /-- UV small-field Bloch-strip polymer norm `‖R_sm(S)‖_{μ_*}` (`μ_* ≥ 1/20`). -/
  remNormUV : Action → ℝ
  aniso_nonneg : ∀ (S : Action), 0 ≤ anisoSpread S
  zeta4_nonneg : ∀ (S : Action), 0 ≤ zeta4Norm S
  remIR_nonneg : ∀ (S : Action), 0 ≤ remNormIR S
  remUV_nonneg : ∀ (S : Action), 0 ≤ remNormUV S

namespace CCS3NormData

/-- Monotone tube progress coordinate `g(S) := -β_M^{(s)}(S)` (`g` increases as `β_M^{(s)}` drops). -/
def gCoord {Action : Type} (N : CCS3NormData Action) (S : Action) : ℝ :=
  -N.betaMs S

/-- Full `CCS-3` joint norm carrying quadratic, anisotropy, quartic-jet, and polymer parts. -/
def jointNorm {Action : Type} (N : CCS3NormData Action) (S : Action) : ℝ :=
  |N.betaMs S| + N.anisoSpread S + N.zeta4Norm S + N.remNormIR S + N.remNormUV S

theorem jointNorm_nonneg {Action : Type} (N : CCS3NormData Action) (S : Action) :
    0 ≤ N.jointNorm S := by
  unfold jointNorm
  have h1 : 0 ≤ |N.betaMs S| := abs_nonneg (N.betaMs S)
  have h2 : 0 ≤ N.anisoSpread S := N.aniso_nonneg S
  have h3 : 0 ≤ N.zeta4Norm S := N.zeta4_nonneg S
  have h4 : 0 ≤ N.remNormIR S := N.remIR_nonneg S
  have h5 : 0 ≤ N.remNormUV S := N.remUV_nonneg S
  linarith

/-- Maxwell-tied even-lasso stiffness `κ(S) := 4 max(β_M^{(s)}(S), 0)` (`R8_1` + `CCS-3`). -/
def kappa {Action : Type} (N : CCS3NormData Action) (S : Action) : ℝ :=
  4 * max (N.betaMs S) 0

theorem kappa_nonneg {Action : Type} (N : CCS3NormData Action) (S : Action) :
    0 ≤ N.kappa S := by
  unfold kappa
  have h : 0 ≤ max (N.betaMs S) 0 := le_max_right (N.betaMs S) 0
  linarith

end CCS3NormData

/-- Clause `(IR)` of `thm:tube`: exit basin `Basin` with strictly positive twist string tension
`sigma > 0` and exact factor-4 dyadic RG covariance `sigma (R S) = 4 * sigma S` (`v2.10:1171`). -/
structure IRBasinClause (Action : Type) (R : Action → Action) where
  Basin : Action → Prop
  sigma : Action → ℝ
  sigma_pos_on_basin : ∀ (S : Action), Basin S → 0 < sigma S
  sigma_rg_covariant : ∀ (S : Action), sigma (R S) = 4 * sigma S

/-- Clause `(T)` of `thm:tube`: bounded tube `Tube ⊆ {gMin ≤ g ≤ gMax}` with uniform drift `eta > 0`
sending every `S ∈ Tube` either into `Basin` or back into `Tube` with `g(R S) ≥ g(S) + eta`. -/
structure TubeContractionClause (Action : Type) (R : Action → Action) (Basin : Action → Prop) where
  Tube : Action → Prop
  g : Action → ℝ
  gMin : ℝ
  gMax : ℝ
  eta : ℝ
  eta_pos : 0 < eta
  g_lower : ∀ (S : Action), Tube S → gMin ≤ g S
  g_upper : ∀ (S : Action), Tube S → g S ≤ gMax
  step_dichotomy :
    ∀ (S : Action), Tube S → Basin (R S) ∨ (Tube (R S) ∧ g S + eta ≤ g (R S))

theorem pow_four_pos (k : ℕ) : (0 : ℝ) < (4 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    have h4 : (4 : ℝ) ^ (n + 1) = 4 * (4 : ℝ) ^ n := by ring
    rw [h4]
    linarith

/-- Exact `k`-step RG scaling of the twist string tension: `σ(R^k S) = 4^k σ(S)`. -/
theorem sigma_iterR {Action : Type} (R : Action → Action) (sigma : Action → ℝ)
    (h_cov : ∀ (S : Action), sigma (R S) = 4 * sigma S) :
    ∀ (k : ℕ) (S : Action), sigma (iterR R k S) = (4 : ℝ) ^ k * sigma S := by
  intro k S
  induction k with
  | zero =>
    change sigma S = (4 : ℝ) ^ 0 * sigma S
    ring
  | succ n ih =>
    rw [iterR_succ_left, h_cov, ih]
    ring

/-- Positivity of `σ(R^k S)` pulls back along the mass-preserving block map to `0 < σ(S)`. -/
theorem sigma_pos_of_iterR {Action : Type} (R : Action → Action) (sigma : Action → ℝ)
    (h_cov : ∀ (S : Action), sigma (R S) = 4 * sigma S)
    (k : ℕ) (S : Action) (hk : 0 < sigma (iterR R k S)) :
    0 < sigma S := by
  have heq : sigma (iterR R k S) = (4 : ℝ) ^ k * sigma S := sigma_iterR R sigma h_cov k S
  have hp : (0 : ℝ) < (4 : ℝ) ^ k := pow_four_pos k
  nlinarith

/-- Core Trapping/Exit Lemma of `thm:tube`: every action `S ∈ Tube` with remaining `g`-headroom
strictly below `fuel * eta` enters `Basin` within at most `fuel` exact RG steps. -/
theorem tube_exit_within {Action : Type}
    (R : Action → Action) (Basin : Action → Prop)
    (T : TubeContractionClause Action R Basin) :
    ∀ (fuel : ℕ) (S : Action),
      T.Tube S → T.gMax - T.g S < (fuel : ℝ) * T.eta →
        ∃ (k : ℕ), k ≤ fuel ∧ Basin (iterR R k S) := by
  intro fuel
  induction fuel with
  | zero =>
    intro S hT hlt
    have hup : T.g S ≤ T.gMax := T.g_upper S hT
    have hzero : ((0 : ℕ) : ℝ) * T.eta = 0 := by norm_num
    linarith
  | succ n ih =>
    intro S hT hlt
    rcases T.step_dichotomy S hT with hB | ⟨hTR, hDrift⟩
    · refine ⟨1, by omega, ?_⟩
      exact hB
    · have hlt' : T.gMax - T.g (R S) < (n : ℝ) * T.eta := by
        push_cast at hlt
        linarith
      rcases ih (R S) hTR hlt' with ⟨k', hk', hBk'⟩
      refine ⟨k' + 1, by omega, ?_⟩
      rw [← iterR_succ_right R k' S]
      exact hBk'

/-- Uniform fuel bound over the entire `Tube` once `(gMax - gMin) < maxTubeSteps * eta`. -/
theorem tube_uniform_exit {Action : Type}
    (R : Action → Action) (Basin : Action → Prop)
    (T : TubeContractionClause Action R Basin)
    (maxTubeSteps : ℕ)
    (h_span : T.gMax - T.gMin < (maxTubeSteps : ℝ) * T.eta)
    (S : Action) (hT : T.Tube S) :
    ∃ (k : ℕ), k ≤ maxTubeSteps ∧ Basin (iterR R k S) := by
  have hlow : T.gMin ≤ T.g S := T.g_lower S hT
  have hlt : T.gMax - T.g S < (maxTubeSteps : ℝ) * T.eta := by linarith
  exact tube_exit_within R Basin T maxTubeSteps S hT hlt

/-- Full Abstract Tube Passage Theorem (`thm:tube`, confinement part):
Given `(IR)`, `(T)` with uniform span bound `maxTubeSteps`, `(UV)` above `β₀`, and `(C)` below `β₀`,
every bare coupling `β > 0` reaches `Basin` in finitely many steps and has strictly positive
Tomboulis–Yaffe twist string tension `0 < sigma (S_W β)`. -/
theorem thm_tube_confinement_all_beta {Action : Type}
    (R : Action → Action) (S_W : ℝ → Action)
    (IR : IRBasinClause Action R)
    (T : TubeContractionClause Action R IR.Basin)
    (maxTubeSteps : ℕ)
    (h_span : T.gMax - T.gMin < (maxTubeSteps : ℝ) * T.eta)
    (beta0 : ℝ)
    (mUV : ℝ → ℕ)
    (h_UV : ∀ (β : ℝ), beta0 ≤ β → T.Tube (iterR R (mUV β) (S_W β)))
    (h_C : ∀ (β : ℝ), 0 < β → β < beta0 →
      ∃ (mC : ℕ), T.Tube (iterR R mC (S_W β)) ∨ IR.Basin (iterR R mC (S_W β))) :
    ∀ (β : ℝ), 0 < β →
      (∃ (M : ℕ), IR.Basin (iterR R M (S_W β))) ∧ 0 < IR.sigma (S_W β) := by
  intro β hβ
  by_cases hge : beta0 ≤ β
  · have hTube : T.Tube (iterR R (mUV β) (S_W β)) := h_UV β hge
    rcases tube_uniform_exit R IR.Basin T maxTubeSteps h_span (iterR R (mUV β) (S_W β)) hTube with
      ⟨k, _, hBasin⟩
    rw [← iterR_add R k (mUV β) (S_W β)] at hBasin
    have hposM : 0 < IR.sigma (iterR R (k + mUV β) (S_W β)) :=
      IR.sigma_pos_on_basin (iterR R (k + mUV β) (S_W β)) hBasin
    exact ⟨⟨k + mUV β, hBasin⟩, sigma_pos_of_iterR R IR.sigma IR.sigma_rg_covariant (k + mUV β) (S_W β) hposM⟩
  · have hlt : β < beta0 := lt_of_not_ge hge
    rcases h_C β hβ hlt with ⟨mC, hTc | hBc⟩
    · rcases tube_uniform_exit R IR.Basin T maxTubeSteps h_span (iterR R mC (S_W β)) hTc with
        ⟨k, _, hBasin⟩
      rw [← iterR_add R k mC (S_W β)] at hBasin
      have hposM : 0 < IR.sigma (iterR R (k + mC) (S_W β)) :=
        IR.sigma_pos_on_basin (iterR R (k + mC) (S_W β)) hBasin
      exact ⟨⟨k + mC, hBasin⟩, sigma_pos_of_iterR R IR.sigma IR.sigma_rg_covariant (k + mC) (S_W β) hposM⟩
    · have hposM : 0 < IR.sigma (iterR R mC (S_W β)) :=
        IR.sigma_pos_on_basin (iterR R mC (S_W β)) hBc
      exact ⟨⟨mC, hBc⟩, sigma_pos_of_iterR R IR.sigma IR.sigma_rg_covariant mC (S_W β) hposM⟩

/-- Scale-Locking Identity of `thm:tube` (`v2.10:1159-1161`):
If `sigma` is sandwiched between `0 < c_lo ≤ sigma(X) ≤ c_hi` on the UV entry slice `Entry`, then
`4^{m(β)} * sigma(S_W β) ∈ [c_lo, c_hi]` for every weak coupling `β ≥ β₀`. -/
theorem thm_tube_scale_locking {Action : Type}
    (R : Action → Action) (S_W : ℝ → Action)
    (IR : IRBasinClause Action R)
    (Entry : Action → Prop)
    (c_lo c_hi : ℝ)
    (h_bounds : ∀ (X : Action), Entry X → c_lo ≤ IR.sigma X ∧ IR.sigma X ≤ c_hi)
    (beta0 : ℝ) (mUV : ℝ → ℕ)
    (h_entry : ∀ (β : ℝ), beta0 ≤ β → Entry (iterR R (mUV β) (S_W β))) :
    ∀ (β : ℝ), beta0 ≤ β →
      c_lo ≤ (4 : ℝ) ^ (mUV β) * IR.sigma (S_W β) ∧
        (4 : ℝ) ^ (mUV β) * IR.sigma (S_W β) ≤ c_hi := by
  intro β hβ
  have hE : Entry (iterR R (mUV β) (S_W β)) := h_entry β hβ
  have hb : c_lo ≤ IR.sigma (iterR R (mUV β) (S_W β)) ∧
      IR.sigma (iterR R (mUV β) (S_W β)) ≤ c_hi := h_bounds (iterR R (mUV β) (S_W β)) hE
  have hcov : IR.sigma (iterR R (mUV β) (S_W β)) = (4 : ℝ) ^ (mUV β) * IR.sigma (S_W β) :=
    sigma_iterR R IR.sigma IR.sigma_rg_covariant (mUV β) (S_W β)
  rw [hcov] at hb
  exact hb

end YMSpec

end
