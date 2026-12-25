import Vendor.Whole.Dec25.HurwitzWalk.Ramanujan
import Vendor.Whole.Dec18.TurokCmHartnollMp.HeckeHoles

/-!
# The Hurwitz walk, W3: `RamanujanAtTwo` in the shapes the tree already uses

**Used by name.** `Ramanujan.lean`: `RamanujanAtTwo`, `rpow_eq_sqrt_pow`; `Unitary.lean`: `norm_eigenval_eq_abs_re`,
`eigenval_ofReal_re`. `RH.HeckeHoles.kerrDelta`,
`RH.HeckeHoles.hole_two_horizons_iff`, `RH.HeckeHoles.hole_no_horizon_iff`
(`Vendor/Whole/Dec18/TurokCmHartnollMp/HeckeHoles.lean`).

**Here (new)**, at every prime `p` (the eigenvalue `λ = λ_a(p)` real, `q = p^{n+1}`), each an equivalence with
`RamanujanAtTwo n p`, so each holds exactly when it does:
* `ramanujanAtTwo_iff_sq`: `λ² ≤ 4p^{n+1}` on every invariant eigenvector;
* **`ramanujanAtTwo_iff_angle`**: `λ = 2 p^{(n+1)/2} cos θ` for a real angle `θ`;
* **`ramanujanAtTwo_iff_roots`**: every complex root of `x² − λx + p^{n+1}` has modulus `p^{(n+1)/2}`
  (`roots_norm_iff`: for real `l` and `q > 0`, all roots of `z² − lz + q` have `|z| = √q` iff `l² ≤ 4q`);
* `ramanujanAtTwo_iff_local_rh` (in `LocalRH.lean`, split off for memory): every zero of the normalized local factor
  `1 − (λ/p^{n/2}) p^{−s} + p p^{−2s}` lies on `Re s = ½`;
* **`ramanujanAtTwo_iff_no_two_horizons`**: the hole `M = λ/4`, `a = √q/2` of `RH.HeckeHoles` has no two real horizons.

**What the tree has for any case of it, and what it lacks.** The tree's Ramanujan at every prime level
(`RH.FltInputs.ramanujan_every_level`) is weight 2 on the supersingular places of level `p`: here weight `n + 2 ≥ 3`
(`n ≥ 1`), and weight 2 at level 2 has no cusp form at all (`invDim 0`, spin 0 is the Eisenstein row, `Photon.lean`).
Deligne's bound for `τ` (`RH.Rank16Holonomy.DeligneBound`, a node) is weight 12 at level 1: `n = 10` here, where the units
fix no form (`invDim 10 = 0`): the Hurwitz order sees the newforms of level 2 only (the quaternion algebra ramified at
`2, ∞`), and `Δ(z)`, `Δ(2z)` are old. So no theorem of the tree proves `RamanujanAtTwo n p` for a non-vacuous `n`; what is
proved is the vacuous cases and the instances at `p = 3` (`Ramanujan.lean`). The missing input is Deligne's theorem
for the newforms of level 2 and weight `n + 2` (Eichler–Shimura–Deligne, or Ihara for the Hurwitz order).
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.HurwitzWalk

open RH.EichlerHurwitz RH.EichlerLink RH.DLadder.Four Finset

/-- The bound squared: `‖λ_a(p)‖ ≤ 2 p^{(n+1)/2}` iff `λ² ≤ 4 p^{n+1}`. -/
theorem norm_le_iff_sq (n : ℕ) (a : Idx n) (p : ℕ) :
    ‖eigenval n a p‖ ≤ 2 * (p : ℝ) ^ (((n : ℝ) + 1) / 2) ↔ (eigenval n a p).re ^ 2 ≤ 4 * (p : ℝ) ^ (n + 1) := by
  rw [norm_eigenval_eq_abs_re, rpow_eq_sqrt_pow]
  have hc : 0 ≤ 2 * Real.sqrt p ^ (n + 1) := by positivity
  rw [← sq_le_sq₀ (abs_nonneg _) hc, sq_abs, mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  norm_num

/-- **Squared form.** -/
theorem ramanujanAtTwo_iff_sq (n p : ℕ) :
    RamanujanAtTwo n p ↔ ∀ a : Idx n, eigenval n a 1 = 1 → (eigenval n a p).re ^ 2 ≤ 4 * (p : ℝ) ^ (n + 1) :=
  forall₂_congr fun a _ => norm_le_iff_sq n a p

/-! ## The real angle -/

/-- **The real angle**: at a prime, `RamanujanAtTwo n p` holds exactly when every invariant eigenvalue is
`2 p^{(n+1)/2} cos θ` for a real `θ`. -/
theorem ramanujanAtTwo_iff_angle (n : ℕ) {p : ℕ} (hp : p.Prime) :
    RamanujanAtTwo n p ↔ ∀ a : Idx n, eigenval n a 1 = 1 →
      ∃ θ : ℝ, eigenval n a p = ((2 * (p : ℝ) ^ (((n : ℝ) + 1) / 2) * Real.cos θ : ℝ) : ℂ) := by
  have hR : 0 < 2 * (p : ℝ) ^ (((n : ℝ) + 1) / 2) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  set R := 2 * (p : ℝ) ^ (((n : ℝ) + 1) / 2)
  refine forall₂_congr fun a _ => ?_
  rw [norm_eigenval_eq_abs_re]
  set x := (eigenval n a p).re
  have hx : eigenval n a p = (x : ℂ) := (eigenval_ofReal_re n a p).symm
  rw [hx]
  constructor
  · intro h
    refine ⟨Real.arccos (x / R), ?_⟩
    rw [Real.cos_arccos]
    · congr 1; field_simp
    · rw [le_div_iff₀ hR]; linarith [neg_abs_le x]
    · rw [div_le_iff₀ hR]; linarith [le_abs_self x]
  · rintro ⟨θ, hθ⟩
    have := Complex.ofReal_injective hθ
    rw [this, abs_mul, abs_of_pos hR]
    exact mul_le_of_le_one_right hR.le (Real.abs_cos_le_one θ)

/-! ## The Frobenius roots -/

/-- **All roots of `z² − lz + q` (`l` real, `q > 0`) have modulus `√q` iff `l² ≤ 4q`.** -/
theorem roots_norm_iff (l q : ℝ) (hq : 0 < q) :
    (∀ z : ℂ, z ^ 2 - (l : ℂ) * z + (q : ℂ) = 0 → ‖z‖ = Real.sqrt q) ↔ l ^ 2 ≤ 4 * q := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    set d := Real.sqrt (l ^ 2 - 4 * q)
    have hd2 : d ^ 2 = l ^ 2 - 4 * q := Real.sq_sqrt (by linarith)
    have hd : 0 < d := Real.sqrt_pos.mpr (by linarith)
    have hroot : ∀ r : ℝ, r ^ 2 - l * r + q = 0 → |r| = Real.sqrt q := by
      intro r hr
      have := h (r : ℂ) (by exact_mod_cast hr)
      rwa [Complex.norm_real, Real.norm_eq_abs] at this
    have h1 := hroot ((l + d) / 2) (by linear_combination (1 / 4 : ℝ) * hd2)
    have h2 := hroot ((l - d) / 2) (by linear_combination (1 / 4 : ℝ) * hd2)
    have h12 : |(l + d) / 2| = |(l - d) / 2| := h1.trans h2.symm
    rcases abs_eq_abs.mp h12 with e | e
    · linarith
    · have hl : l = 0 := by linarith
      rw [hl] at hc
      linarith
  · intro h z hz
    obtain ⟨x, y⟩ := z
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp [pow_two] at hre him
    have hn : x * x + y * y = q := by
      by_cases hy : y = 0
      · subst hy
        have : (2 * x - l) ^ 2 = l ^ 2 - 4 * q := by nlinarith
        nlinarith [sq_nonneg (2 * x - l)]
      · have hx : 2 * x = l := by
          have : y * (2 * x - l) = 0 := by linarith
          have := (mul_eq_zero.mp this).resolve_left hy
          linarith
        rw [← hx] at hre
        linarith
    rw [Complex.norm_def, Complex.normSq_mk, hn]

/-- **The Frobenius roots on the circle**: at a prime, `RamanujanAtTwo n p` holds exactly when for every invariant
eigenvalue `λ` every complex root of `x² − λx + p^{n+1}` has modulus `p^{(n+1)/2}`. -/
theorem ramanujanAtTwo_iff_roots (n : ℕ) {p : ℕ} (hp : p.Prime) :
    RamanujanAtTwo n p ↔ ∀ a : Idx n, eigenval n a 1 = 1 →
      ∀ z : ℂ, z ^ 2 - eigenval n a p * z + ((p : ℂ) ^ (n + 1)) = 0 →
        ‖z‖ = (p : ℝ) ^ (((n : ℝ) + 1) / 2) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ (n + 1) := pow_pos (by exact_mod_cast hp.pos) _
  rw [ramanujanAtTwo_iff_sq]
  refine forall₂_congr fun a _ => ?_
  have e : Real.sqrt ((p : ℝ) ^ (n + 1)) = Real.sqrt p ^ (n + 1) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Real.sqrt_nonneg _) _),
      ← mul_pow, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [← roots_norm_iff _ _ hq, eigenval_ofReal_re, rpow_eq_sqrt_pow, ← e]
  push_cast
  rfl

/-! ## The black hole of the eigenvalue -/

/-- **No two real horizons**: at a prime, `RamanujanAtTwo n p` holds exactly when for every invariant eigenvalue `λ` the
hole `M = λ/4`, `a = √(p^{n+1})/2` of `RH.HeckeHoles` does not have two distinct real horizons. -/
theorem ramanujanAtTwo_iff_no_two_horizons (n p : ℕ) :
    RamanujanAtTwo n p ↔ ∀ a : Idx n, eigenval n a 1 = 1 →
      ¬ ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧
        RH.HeckeHoles.kerrDelta ((eigenval n a p).re / 4) (Real.sqrt ((p : ℝ) ^ (n + 1)) / 2) r₁ = 0 ∧
        RH.HeckeHoles.kerrDelta ((eigenval n a p).re / 4) (Real.sqrt ((p : ℝ) ^ (n + 1)) / 2) r₂ = 0 := by
  rw [ramanujanAtTwo_iff_sq]
  refine forall₂_congr fun a _ => ?_
  rw [RH.HeckeHoles.hole_two_horizons_iff (by positivity), not_lt]

end RH.HurwitzWalk

#print axioms RH.HurwitzWalk.norm_le_iff_sq
#print axioms RH.HurwitzWalk.ramanujanAtTwo_iff_sq
#print axioms RH.HurwitzWalk.ramanujanAtTwo_iff_angle
#print axioms RH.HurwitzWalk.roots_norm_iff
#print axioms RH.HurwitzWalk.ramanujanAtTwo_iff_roots
#print axioms RH.HurwitzWalk.ramanujanAtTwo_iff_no_two_horizons
