import Vendor.Whole.Dec27.BW32Clifford.Hadamard
import Vendor.Whole.Dec24.ThetaEveryRank.Rank32
import Vendor.Whole.Dec18.TurokCmHartnollMp.HoleToLine

/-!
# BW₃₂: the tree's rootless lattice, its Construction D, and its 5-qubit Clifford symmetry

Tom, 2026-12-27: "I feel our lean work is light on the 32d", "so why not prove it lean without certs", "so do that".

The tree had the rank-32 lattice `L32rm` (Koch–Venkov's `Λ(RM(2, 5))`, `RH.RootlessRungs`), its 146880 norm-4 vectors
(`RH.RootlessCount`), its theta series `Θ_BW` (`RH.ThetaEveryRank.rootless_theta`), and the 3617 lock on the critical
line (`RH.HoleToLine.bwLock_on_line`). It did not have the lattice's name or its symmetry. `bw32_clifford` puts them
together:

1. **It is the Barnes–Wall lattice.** For every qubit `k`, `J_k(RM(1, 5) + 2 RM(3, 5) + 4ℤ³²) = L32rm`, where `J_k` is
   `√2` times the Hadamard gate on qubit `k` (`J_bwD`).
2. **The parabolic part of the real Clifford group `𝒞₅` acts on it**: the 5-qubit Pauli group (`X_a`, `Z_b`, with the
   commutation rule of `2₊^{1+10}`, acting faithfully), every diagonal Clifford gate `(−1)^{q(x)}`, `q ∈ RM(2, 5)`, and
   `AGL(5, 2)`.
3. **So does `h ⊗ h`**, orthogonal and an involution, by Construction D at two qubits.
4. **The Pauli-fixed `√2·BW₃₂`**: `M = J₀(L32rm)` lies between `2L32rm` and `L32rm`, is the same for every qubit, is
   fixed by every `X_a`, `Z_b` and by `h ⊗ h`, and `J₀` doubles the form.
5. **And what the tree knew of `L32rm` is now about `BW₃₂`**: theta series `Θ_BW`, 146880 minimal vectors, and the 3617
   lock `ζ(s)ζ(s − 15) = L(s, E₄Δ) + (3617/16320) Z_BW(s)` with its zeros in the strip on `Re s = ½`.

Sources (`literature/papers/`): Nebe–Rains–Sloane, *The invariants of the Clifford groups* (arXiv:math/0001038),
Definition 2.1 and Theorem 2.2; Nebe–Rains–Sloane, *A simple construction for the Barnes–Wall lattices*
(arXiv:math/0207186); Koch–Venkov 1989/1991 for `Λ(C)`, cited through the Nebe–Sloane catalogue entry `KV32RM`
("LAMBDA(RM)=BW32", `|Aut| = 2³¹·3⁵·5²·7·17·31`). The group order is the catalogue's, not proved here.
-/

set_option autoImplicit false

namespace RH.BW32Clifford

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.CodeDescent RH.RootlessRungs RH.ThetaEveryRank
open RH.LeechLock (ThetaBW BWLockSumOnLine)

/-- **The flag is proper**: `𝟙` is a norm-4 vector of `L32rm` not in `M`; `J₀ w = 𝟙` would give `w · w = 16`, below the
minimum 32 of the rootless lattice. -/
theorem ones_not_flag : onesV 32 ∈ L32rm ∧ onesV 32 ∉ flag := by
  have hmin := rootless32_rm.1.2.2.2
  have h1 : onesV 32 ∈ L32rm :=
    mem_L32rm.2 ⟨0, ⟨by simp, by simp⟩, Or.inr (by funext x; simp [glV, onesV])⟩
  refine ⟨h1, ?_⟩
  rintro ⟨w, hw, hJw⟩
  have hJw' : J 0 w = onesV 32 := hJw
  have hdot := J_dot 0 w w
  rw [hJw'] at hdot
  have h32 : onesV 32 ⬝ᵥ onesV 32 = 32 := by simp [onesV, dotProduct]
  have hw0 : w ≠ 0 := by
    rintro rfl
    have h0 : J 0 0 = 0 := (Jhom 0).map_zero
    rw [h0] at hJw'
    have := congrFun hJw' 0
    simp [onesV] at this
  have := hmin w hw hw0
  omega

/-- **BW₃₂ in the tree: its Construction D, its 5-qubit Clifford symmetry, the Pauli-fixed `√2·BW₃₂`, and the joins to
`Θ_BW`, 146880 and the 3617 lock.** -/
theorem bw32_clifford :
    -- 1. Construction D, turned by `J_k`, is `L32rm`
    (∀ k : Fin 5, bwD.map (Jhom k) = L32rm) ∧
    -- 2. the Pauli group, faithful, with the extraspecial commutation rule
    (∀ (a b : Fin 5 → ZMod 2) (z : Fin 32 → ℤ), z ∈ L32rm → pX a z ∈ L32rm ∧ pZ b z ∈ L32rm) ∧
    (∀ (a b : Fin 5 → ZMod 2) (v : Fin 32 → ℤ), pX a (pZ b v) = sgnZ (dot5 b a) • pZ b (pX a v)) ∧
    (∀ (a b : Fin 5 → ZMod 2) (c : ℤ), (∀ v, pX a (pZ b v) = c • v) → a = 0 ∧ b = 0) ∧
    --    the diagonal Clifford gates and `AGL(5, 2)`
    (∀ q ∈ W 2, ∀ z ∈ L32rm, (fun x => (1 - 2 * ((q x).val : ℤ)) * z x) ∈ L32rm) ∧
    (∀ φ : Equiv.Perm (Fin 5 → ZMod 2), (∀ i, ∃ a s, ∀ p, φ p i = aff a s p) →
      ∀ z ∈ L32rm, (fun x => z (onPts φ x)) ∈ L32rm) ∧
    -- 3. `h ⊗ h`
    (∀ z ∈ L32rm, hh z ∈ L32rm ∧ hh (hh z) = z ∧ hh (pX (ek 0) z) = pZ (ek 0) (hh z)) ∧
    (∀ z ∈ L32rm, ∀ z' ∈ L32rm, hh z ⬝ᵥ hh z' = z ⬝ᵥ z') ∧
    -- 4. the Pauli-fixed `√2·BW₃₂`
    (flag ≤ L32rm ∧ (∀ z ∈ L32rm, (2 : ℤ) • z ∈ flag) ∧ (∀ k, L32rm.map (Jhom k) = flag) ∧
      (∀ a, ∀ m ∈ flag, pX a m ∈ flag) ∧ (∀ b, ∀ m ∈ flag, pZ b m ∈ flag) ∧ (∀ m ∈ flag, hh m ∈ flag) ∧
      (∀ u v : Fin 32 → ℤ, J 0 u ⬝ᵥ J 0 v = 2 * (u ⬝ᵥ v)) ∧ (onesV 32 ∈ L32rm ∧ onesV 32 ∉ flag)) ∧
    -- 5. what the tree knew of `L32rm`
    ((∀ τ : UpperHalfPlane, Theta (realOf (halfQ L32rm)) τ = ThetaBW τ) ∧
      {z : Fin 32 → ℤ | z ∈ L32rm ∧ z ⬝ᵥ z = 32}.ncard = 146880 ∧ BWLockSumOnLine) :=
  ⟨J_bwD,
    fun a b _ hz => ⟨pX_mem a hz, pZ_mem b hz⟩,
    pX_pZ, pauli_faithful,
    fun _ hq _ hz => diag_mem hq hz,
    fun φ hφ _ hz => agl_mem φ hφ hz,
    fun _ hz => ⟨hh_mem hz, hh_hh hz, hh_pX0 hz⟩,
    fun _ hz _ hz' => hh_dot hz hz',
    ⟨flag_le, fun _ hz => two_le_flag hz, flag_eq, fun a _ hm => flag_pX a hm, fun b _ hm => flag_pZ b hm,
      fun _ hm => flag_hh hm, J_dot 0, ones_not_flag⟩,
    ⟨(rootless_theta rootless32_rm.1).1, RH.RootlessCount.rm_shell_ncard, RH.HoleToLine.bwLock_on_line⟩⟩

end RH.BW32Clifford

#print axioms RH.BW32Clifford.bw32_clifford
#print axioms RH.BW32Clifford.J_bwD
#print axioms RH.BW32Clifford.glueL_perm
#print axioms RH.BW32Clifford.glueL_sign
#print axioms RH.BW32Clifford.hh_mem
#print axioms RH.BW32Clifford.flag_eq
#print axioms RH.BW32Clifford.ones_not_flag
#print axioms RH.BW32Clifford.RMc_comp_aff
#print axioms RH.BW32Clifford.deriv_mem
#print axioms RH.BW32Clifford.sum_mul_eq_zero
