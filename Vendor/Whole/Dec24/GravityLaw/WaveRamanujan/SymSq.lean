import Vendor.Whole.Dec22.HartnollAdelic.SymSqCompleted
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The completed symmetric square of an odd Hecke wave across `w = 0, 1`

`HeckeWave.symSqΛ C₁ w = 2R(w)/(|C₁|² ξ(w))` (`SymSqCompleted.lean`) is holomorphic off `0`, `1` and the zeros of `ξ`,
with `Λ(Sym², 1 − w) = Λ(Sym², w)` and `Λ(Sym², w) → ‖ψ‖²_tile/|C₁|²` at `1`.

* `symSq_extend`: there is `F` equal to `symSqΛ` off `{0, 1}`, with `F(0) = F(1) = ‖ψ‖²_tile/|C₁|²`, holomorphic at `0`, at
  `1` and at every `w` with `ξ(w) ≠ 0`: the singularities at `0` and `1` are removable (the limit at `1`, the reflection
  for `0`).
* `SymSqEntire`: the statement that `symSqΛ` agrees, off `0`, `1` and the zeros of `ξ`, with an entire function. By
  `symSq_extend` what it adds is holomorphy at the zeros of `ξ`.
-/

set_option autoImplicit false

namespace RH.GravityLaw.WaveRamanujan

open RH.BilliardBound Complex Filter Topology Function

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- **The completed symmetric square across `0` and `1`.** For every odd Hecke wave there are `C₁ ≠ 0`, `b` (Hecke's
recursion, `b(p) = λ_p/√p`) and `F` with `F = symSqΛ C₁` off `{0, 1}`, `F = Γ_ℝ(σ)Γ_ℝ(σ+2ν)Γ_ℝ(σ−2ν) L(Sym² b, σ)` for
real `σ > 1`, `F(1 − w) = F(w)`, `F(1) = ‖ψ‖²_tile/|C₁|²`, holomorphic at `0`, `1` and wherever `ξ ≠ 0`. On the path: the
symmetric square's continuation, with its only open points the zeros of `ξ`. -/
theorem symSq_extend (h : HeckeWave ψ s lam) :
    ∃ (C₁ : ℂ) (b : ℕ → ℂ) (F : ℂ → ℂ), C₁ ≠ 0 ∧ HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      (∀ w : ℂ, w ≠ 0 → w ≠ 1 → F w = h.symSqΛ C₁ w) ∧
      (∀ σ : ℝ, 1 < σ → F σ = gammaSym (s - 1 / 2) σ * symSqL b σ) ∧
      (∀ w : ℂ, F (1 - w) = F w) ∧ F 1 = (rsM ψ : ℂ) / ((‖C₁‖ ^ 2 : ℝ) : ℂ) ∧
      ∀ w : ℂ, (w = 0 ∨ w = 1 ∨ completedRiemannZeta w ≠ 0) → DifferentiableAt ℂ F w := by
  obtain ⟨C₁, b, hC1, hHR, -, hbp, -, hσ, hfe, hd, hlim⟩ := h.symSq_completed
  set f := h.symSqΛ C₁ with hf
  set L : ℂ := (rsM ψ : ℂ) / ((‖C₁‖ ^ 2 : ℝ) : ℂ) with hL
  set F₁ : ℂ → ℂ := update f 1 L with hF₁
  set F : ℂ → ℂ := update F₁ 0 L with hF
  have h10 : (1 : ℂ) ≠ 0 := one_ne_zero
  -- `F₁` is holomorphic at `1`
  have hev : ∀ᶠ w in 𝓝 (1 : ℂ), w ∈ ({1}ᶜ : Set ℂ) → (w - 1) * completedRiemannZeta w ≠ 0 :=
    eventually_nhdsWithin_iff.1 (completedRiemannZeta_residue_one.eventually_ne one_ne_zero)
  have hev0 : ∀ᶠ w in 𝓝 (1 : ℂ), w ≠ 0 := isOpen_ne.mem_nhds h10
  set S : Set ℂ := {w | (w ∈ ({1}ᶜ : Set ℂ) → (w - 1) * completedRiemannZeta w ≠ 0) ∧ w ≠ 0} with hS
  have hSn : S ∈ 𝓝 (1 : ℂ) := hev.and hev0
  have hdf : ∀ w : ℂ, w ≠ 1 → DifferentiableAt ℂ f w → DifferentiableAt ℂ F₁ w := fun w hw hfw =>
    hfw.congr_of_eventuallyEq (by
      filter_upwards [isOpen_ne.mem_nhds hw] with v hv
      simp [hF₁, update_of_ne hv])
  have hF₁1 : DifferentiableAt ℂ F₁ 1 := by
    have hon : DifferentiableOn ℂ F₁ S := by
      refine (differentiableOn_compl_singleton_and_continuousAt_iff hSn).1 ⟨fun w hw => ?_, ?_⟩
      · have hw1 : w ≠ 1 := hw.2
        have hξ : completedRiemannZeta w ≠ 0 := fun h0 => hw.1.1 hw1 (by rw [h0, mul_zero])
        exact (hdf w hw1 (hd w hw.1.2 hw1 hξ)).differentiableWithinAt
      · rw [hF₁, continuousAt_update_same]
        exact hlim
    exact hon.differentiableAt hSn
  have hval : ∀ w : ℂ, w ≠ 0 → w ≠ 1 → F w = f w := fun w h0 h1 => by
    rw [hF, update_of_ne h0, hF₁, update_of_ne h1]
  have hF0 : F 0 = L := by simp [hF]
  have hF1v : F 1 = L := by rw [hF, update_of_ne one_ne_zero, hF₁, update_self]
  have hrefl : ∀ w : ℂ, F (1 - w) = F w := by
    intro w
    by_cases hw0 : w = 0
    · subst hw0; rw [sub_zero, hF0, hF1v]
    · by_cases hw1 : w = 1
      · subst hw1; rw [sub_self, hF0, hF1v]
      · have h' : 1 - w ≠ 1 := fun h' => hw0 (by linear_combination -h')
        have h'' : 1 - w ≠ 0 := fun h' => hw1 (by linear_combination -h')
        rw [hval _ h'' h', hval _ hw0 hw1, hfe]
  have hF1 : DifferentiableAt ℂ F 1 :=
    hF₁1.congr_of_eventuallyEq (by
      filter_upwards [isOpen_ne.mem_nhds h10] with v hv
      simp [hF, update_of_ne hv])
  have hF0d : DifferentiableAt ℂ F 0 := by
    have hc : DifferentiableAt ℂ (fun w : ℂ => F (1 - w)) 0 :=
      (show DifferentiableAt ℂ F (1 - 0) by simpa using hF1).comp (0 : ℂ) (by fun_prop)
    have e : (fun w : ℂ => F (1 - w)) = F := funext hrefl
    rwa [e] at hc
  refine ⟨C₁, b, F, hC1, hHR, hbp, hval, fun σ hσ1 => ?_, hrefl, hF1v, fun w hw => ?_⟩
  · have h0 : (σ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : σ ≠ 0)
    have h1 : (σ : ℂ) ≠ 1 := by exact_mod_cast (by linarith : σ ≠ 1)
    rw [hval _ h0 h1, hσ σ hσ1]
  · by_cases hw0 : w = 0
    · subst hw0; exact hF0d
    · by_cases hw1 : w = 1
      · subst hw1; exact hF1
      · have hξ : completedRiemannZeta w ≠ 0 := by
          rcases hw with h | h | h
          · exact absurd h hw0
          · exact absurd h hw1
          · exact h
        refine (hd w hw0 hw1 hξ).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ne.mem_nhds hw0, isOpen_ne.mem_nhds hw1] with v hv0 hv1
        exact hval v hv0 hv1

/-- **The completed symmetric square is entire**: for every odd Hecke wave and every `C₁ ≠ 0`, some entire function equals
`symSqΛ C₁` at every `w ∉ {0, 1}` with `ξ(w) ≠ 0`. On the path: Gelbart–Jacquet's lift of the wave to `GL₃`, the input
of the trivial bound on its symmetric square. -/
def SymSqEntire : Prop :=
  ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ) (h : HeckeWave ψ s lam) (C₁ : ℂ), C₁ ≠ 0 →
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ w : ℂ, w ≠ 0 → w ≠ 1 → completedRiemannZeta w ≠ 0 → F w = h.symSqΛ C₁ w

end RH.GravityLaw.WaveRamanujan
