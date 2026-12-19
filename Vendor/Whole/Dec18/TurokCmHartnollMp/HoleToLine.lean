import Vendor.Whole.Dec18.TurokCmHartnollMp.RootlessCount
import Vendor.Whole.Dec12.OpenaiErh.ERHDoors

/-!
# From the hole to the critical line: the rank-32 rung built from ℤ, and RH on its lock

One chain, each step a theorem of the tree:
* **ℤ upward**: Construction A on the tensor powers of the hole gives `ℤ`, `ℤ[i]`, the Hurwitz rung (24 units) and
  `E₈` (240) (`RH.CodeDescent.units_tower`).
* **The hole**: the code is the 5-fold tensor power of OpenAI's `hole` (`code_eq_tpow`), whose rows with signs are
  `RM(1, 5)` (`code_rows`).
* **The doubling**: `RM(2, 5)` is Plotkin's `(u | u + v)` of `RM(2, 4)` and `RM(1, 4)` (`RH.CodeDescent.plotkin`); it
  is the record's rank-32 code (`rowCode_monGen`, `constrA_monGen_two_five`).
* **The glue**: `𝟙/(2√2)` on its Construction A gives a rootless even unimodular rank-32 lattice: 64 roots before, none
  after (`RH.RootlessRungs.rootless32_rm`).
* **The shell**: 146880 vectors of norm 4, `Θ_BW`'s `q²` coefficient, and none of norm 2, its `q¹`
  (`RH.RootlessCount.rm_theta_two`).
* **The line**: RH, proved in the tree (`RH.OpenAIERH.riemannHypothesis`), puts the 3617 lock on `Re s = ½`
  (`RH.LeechLock.riemannHypothesis_iff_bwLockSum`): every zero in the strip of `Z_BW + (16320/3617) L(E₄Δ)`. At rank 24
  the same for Leech, rootless with 196560 minimal vectors, and the 691 lock.
-/

set_option autoImplicit false

namespace RH.HoleToLine

open Matrix RH.OpenAIERH.Tensor RH.CodeDescent RH.CodeLadder RH.RootlessRungs RH.RootlessCount
open RH.LeechLock (ThetaLeech ThetaBW BWLockSumOnLine LeechLockSumOnLine)

/-- **The 3617 lock is on the line**: RH, proved in the tree, gives it. -/
theorem bwLock_on_line : BWLockSumOnLine :=
  RH.LeechLock.riemannHypothesis_iff_bwLockSum.mp RH.OpenAIERH.riemannHypothesis

/-- **The 691 lock is on the line.** -/
theorem leechLock_on_line : LeechLockSumOnLine :=
  RH.LeechLock.riemannHypothesis_iff_leechLockSum.mp RH.OpenAIERH.riemannHypothesis

/-- **From the hole to the line at rank 32.** -/
theorem hole_to_line_32 :
    -- ℤ upward: ℤ, ℤ[i], Hurwitz, E₈
    ({y | y ∈ lam 0 ∧ y ⬝ᵥ y = 1}.ncard = 2 ∧ {y | y ∈ lam 1 ∧ y ⬝ᵥ y = 1}.ncard = 4 ∧
      {y | y ∈ lam 2 ∧ y ⬝ᵥ y = 2}.ncard = 24 ∧ {y | y ∈ lam 3 ∧ y ⬝ᵥ y = 4}.ncard = 240) ∧
    -- the hole: the 5-fold tensor power, its rows `RM(1, 5)`
    (∀ a x : Cube 5, code ℚ 5 (a, x) = OAI.NumberTheory.Transcendence.Tensor.tpow (hole ℚ) 5 (fun i => (a i, x i))) ∧
    (∀ w : (Fin 5 → ZMod 2) → ZMod 2,
      w ∈ RMc 1 5 ↔ ∃ (a : Cube 5) (s : ZMod 2), ∀ x : Cube 5, sgn ℚ (w (toZ x)) = sgn ℚ s * code ℚ 5 (a, x)) ∧
    -- the doubling: `RM(2, 5) = (RM(2, 4) | RM(2, 4) + RM(1, 4))`, the record's rank-32 code
    (∀ w : (Fin 5 → ZMod 2) → ZMod 2, w ∈ RMc 2 5 ↔
      ∃ u ∈ RMc 2 4, ∃ v ∈ RMc 1 4, ∀ p, w (Fin.cons 0 p) = u p ∧ w (Fin.cons 1 p) = u p + v p) ∧
    rowCode (monGen 2 5) = (RMc 2 5).map (toWord 5) ∧ constrA (monGen 2 5) = constrA rmGenF ∧
    -- the glue: rootless, 64 roots before and none after
    EvenUnimodularRootless L32rm ∧
    {y : Fin 32 → ℤ | y ∈ constrA rmGenF ∧ y ⬝ᵥ y = 4}.ncard = 64 ∧
    {z : Fin 32 → ℤ | z ∈ L32rm ∧ z ⬝ᵥ z = 16} = ∅ ∧
    -- the shell: `Θ_BW`'s `q¹` and `q²`
    ((({z : Fin 32 → ℤ | z ∈ L32rm ∧ z ⬝ᵥ z = 16}.ncard : ℕ) : ℂ) = (UpperHalfPlane.qExpansion 1 ThetaBW).coeff 1 ∧
      (({z : Fin 32 → ℤ | z ∈ L32rm ∧ z ⬝ᵥ z = 32}.ncard : ℕ) : ℂ) = (UpperHalfPlane.qExpansion 1 ThetaBW).coeff 2) ∧
    {z : Fin 32 → ℤ | z ∈ L32rm ∧ z ⬝ᵥ z = 32}.ncard = 146880 ∧
    -- the line
    BWLockSumOnLine :=
  ⟨units_tower, fun a x => code_eq_tpow ℚ 5 a x, code_rows ℚ 5, plotkin 1 4, rowCode_monGen 2 5,
    constrA_monGen_two_five, rootless32_rm.1, rootless32_rm.2.1, rootless32_rm.2.2, rm_theta_two, rm_shell_ncard,
    bwLock_on_line⟩

/-- **Both rootless rungs on the line**: Leech at 24 (no roots, 196560 minimal vectors, the 691 lock) and the glued
`RM(2, 5)` lattice at 32 (no roots, 146880, the 3617 lock), with the `QR(31)` lattice beside it. -/
theorem rootless_rungs_on_line :
    ({v : EuclideanSpace ℝ (Fin 24) | v ∈ RH.LeechLattice.Λ ∧ ‖v‖ ^ 2 = 2} = ∅ ∧
      (UpperHalfPlane.qExpansion 1 ThetaLeech).coeff 2 = 196560 ∧ LeechLockSumOnLine) ∧
    (EvenUnimodularRootless L32rm ∧ {z : Fin 32 → ℤ | z ∈ L32rm ∧ z ⬝ᵥ z = 32}.ncard = 146880 ∧
      EvenUnimodularRootless L32qr ∧ {z : Fin 32 → ℤ | z ∈ L32qr ∧ z ⬝ᵥ z = 32}.ncard = 146880 ∧
      BWLockSumOnLine) :=
  ⟨⟨RH.LeechLattice.leech_no_roots, RH.ZetaLadder.leech_two_ladder.1, leechLock_on_line⟩,
    ⟨rootless32_rm.1, rm_shell_ncard, rootless32_qr.1, qr_shell_ncard, bwLock_on_line⟩⟩

end RH.HoleToLine
