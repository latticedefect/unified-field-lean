import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Alpöge-Style `SChain` / `ErrWindows` Multiscale UV Renormalization Group Chain

Formalizes the modular multiscale UV induction pattern (`coordination/WORKFLOW.md` §2) so that
long-chain weak-coupling RG control (`O-UV`) and sawtooth-free continuum scaling (`O-CONT`) factor
into small, fast-compiling single-step contracts with **zero `sorry`**.

Proved structural theorems in this file:
1. `err_window_chain`: modular `SChain` window propagation across `N` RG steps from single-step
   window compatibility.
2. `uv_remainder_uniform_bound`: uniform multiscale transverse polymer remainder bound
   `r_j ≤ src / (1 - ρ)` across arbitrarily many RG steps (`N` unbounded) whenever `0 ≤ ρ < 1`
   (e.g. Maxwell-tied variance contraction `ρ = 5/8`, `v2.10:1337`).
3. `uv_coupling_bracket`: explicit two-sided running coupling bracket across `N` steps from
   1-loop asymptotic freedom drift `c₁ < 0` (`c₁^HK = -0.905520`, `c₁^W = -1.158708`) plus step
   error `err`.
4. `sawtooth_free_scale_split`: algebraic continuous initial blocking exponent identity
   `(1 + s) + (m - 1) = N_*` with `1 + s ∈ [1, 2)` (`b₀(β) = 2^{1+s} ∈ [2, 4)`), eliminating the
   `R7_3` `1`-periodic `(N_*(β) mod 1)` sawtooth obstruction in `O-CONT`.
-/

noncomputable section

namespace YMSpec

/-- `n`-step iteration of an abstract UV state transition `step`. -/
def iterStep {State : Type} (step : State → State) : ℕ → State → State
  | 0, st => st
  | n + 1, st => step (iterStep step n st)

@[simp]
theorem iterStep_zero {State : Type} (step : State → State) (st : State) :
    iterStep step 0 st = st := rfl

@[simp]
theorem iterStep_succ {State : Type} (step : State → State) (n : ℕ) (st : State) :
    iterStep step (n + 1) st = step (iterStep step n st) := rfl

/-- Finite-dimensional summary coordinates tracked along the `YMUVChain` multiscale induction. -/
structure UVWindowState where
  /-- Heat-smoothed Maxwell coupling `β_M^{(s)}` at the current RG scale. -/
  betaM : ℝ
  /-- Plaquette anisotropy spread `max_P |β_{M,P}^{(s)} - β_M^{(s)}|`. -/
  aniso : ℝ
  /-- Zero-Hessian quartic plaquette jet coordinate norm `‖ζ_4‖_∞`. -/
  zeta4 : ℝ
  /-- Small/large-field polymer remainder norm `‖R_rem‖_{μ_*}` (`μ_* ≥ 1/20`). -/
  remUV : ℝ

/-- Inductive box predicate (`ErrWindow`) at RG scale index `j`. -/
structure ErrWindowBox where
  betaLo : ℝ
  betaHi : ℝ
  anisoCap : ℝ
  zeta4Cap : ℝ
  remCap : ℝ

/-- Membership of a `UVWindowState` inside an `ErrWindowBox`. -/
def InErrWindow (B : ErrWindowBox) (st : UVWindowState) : Prop :=
  B.betaLo ≤ st.betaM ∧ st.betaM ≤ B.betaHi ∧
    0 ≤ st.aniso ∧ st.aniso ≤ B.anisoCap ∧
    0 ≤ st.zeta4 ∧ st.zeta4 ≤ B.zeta4Cap ∧
    0 ≤ st.remUV ∧ st.remUV ≤ B.remCap

/-- Alpöge-style `SChain` induction theorem: if initial state `st₀` satisfies window `W 0` and each
atomic step `j < N` maps `W j` into `W (j + 1)`, then every iterate `j ≤ N` stays in `W j`. -/
theorem err_window_chain {State : Type} (step : State → State)
    (W : ℕ → State → Prop) (N : ℕ) (st₀ : State)
    (h0 : W 0 st₀)
    (hstep : ∀ (j : ℕ) (st : State), j < N → W j st → W (j + 1) (step st)) :
    ∀ (j : ℕ), j ≤ N → W j (iterStep step j st₀) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact h0
  | succ k ih =>
    intro hk
    have hk_lt : k < N := by omega
    have hk_le : k ≤ N := by omega
    exact hstep k (iterStep step k st₀) hk_lt (ih hk_le)

/-- Uniform Multiscale Remainder Envelope Theorem:
If irrelevant polymer remainders contract by factor `0 ≤ ρ < 1` per RG step with perturbative
source `src ≥ 0` (`r (j + 1) ≤ ρ * r j + src`), then `r j ≤ src / (1 - ρ)` holds uniformly for
all `j ≤ N` with zero accumulation blowup. -/
theorem uv_remainder_uniform_bound
    (r : ℕ → ℝ) (N : ℕ) (ρ src : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h0 : r 0 ≤ src / (1 - ρ))
    (hstep : ∀ (j : ℕ), j < N → r (j + 1) ≤ ρ * r j + src) :
    ∀ (j : ℕ), j ≤ N → r j ≤ src / (1 - ρ) := by
  have hne : 1 - ρ ≠ 0 := by linarith
  have hfix : (1 - ρ) * (src / (1 - ρ)) = src := by field_simp
  have hiden : ρ * (src / (1 - ρ)) + (1 - ρ) * (src / (1 - ρ)) = src / (1 - ρ) := by ring
  rw [hfix] at hiden
  intro j
  induction j with
  | zero =>
    intro _
    exact h0
  | succ k ih =>
    intro hk
    have hk_lt : k < N := by omega
    have hk_le : k ≤ N := by omega
    have hik : r k ≤ src / (1 - ρ) := ih hk_le
    have hmul : ρ * r k ≤ ρ * (src / (1 - ρ)) := mul_le_mul_of_nonneg_left hik hρ0
    have hst : r (k + 1) ≤ ρ * r k + src := hstep k hk_lt
    linarith

/-- Two-Sided Multiscale Running Coupling Bracket:
If one-step drift satisfies `c1 - err ≤ beta(j+1) - beta(j) ≤ c1 + err` for all `j < N`, then
`beta(N)` is bracketed within `beta(0) + N * (c1 ± err)`. -/
theorem uv_coupling_bracket
    (beta : ℕ → ℝ) (N : ℕ) (c1 err : ℝ)
    (hstep : ∀ (j : ℕ), j < N →
      c1 - err ≤ beta (j + 1) - beta j ∧ beta (j + 1) - beta j ≤ c1 + err) :
    ∀ (j : ℕ), j ≤ N →
      beta 0 + (j : ℝ) * (c1 - err) ≤ beta j ∧
        beta j ≤ beta 0 + (j : ℝ) * (c1 + err) := by
  intro j
  induction j with
  | zero =>
    intro _
    have hz1 : ((0 : ℕ) : ℝ) * (c1 - err) = 0 := by norm_num
    have hz2 : ((0 : ℕ) : ℝ) * (c1 + err) = 0 := by norm_num
    constructor <;> linarith
  | succ k ih =>
    intro hk
    have hk_lt : k < N := by omega
    have hk_le : k ≤ N := by omega
    rcases ih hk_le with ⟨hlo, hhi⟩
    rcases hstep k hk_lt with ⟨hd_lo, hd_hi⟩
    constructor
    · push_cast
      linarith
    · push_cast
      linarith

/-- Sawtooth-Free Continuous Initial Scale Decomposition (`D-CONT`, `CCS3_DECISIONS.md`):
Given any continuous weak-coupling target scale `N_star ≥ 1` decomposed as `N_star = (m : ℝ) + s`
with integer `m ≥ 1` and fractional part `s ∈ [0, 1)`, choosing initial continuous blocking
exponent `e₀ := 1 + s ∈ [1, 2)` (so `b₀ = 2^{e₀} ∈ [2, 4)`) followed by `m - 1` dyadic factor-2
steps reproduces total log₂-scale `e₀ + ((m - 1 : ℕ) : ℝ) = N_star` identically, with zero
`(N_star mod 1)` sawtooth discontinuity. -/
theorem sawtooth_free_scale_split
    (N_star s : ℝ) (m : ℕ)
    (hm : 1 ≤ m)
    (hs0 : 0 ≤ s) (hs1 : s < 1)
    (h_decomp : N_star = (m : ℝ) + s) :
    let e0 : ℝ := 1 + s
    1 ≤ e0 ∧ e0 < 2 ∧ e0 + ((m - 1 : ℕ) : ℝ) = N_star := by
  dsimp only
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    have hm1 : (m - 1) + 1 = m := by omega
    have hcast : (((m - 1) + 1 : ℕ) : ℝ) = (m : ℝ) := congrArg Nat.cast hm1
    push_cast at hcast
    linarith
  refine ⟨by linarith, by linarith, ?_⟩
  linarith

end YMSpec

end
