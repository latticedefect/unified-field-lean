import Vendor.Whole.Dec14.FreyStitch.Deuring
import Vendor.FLT.Definitions.Def_FLTPrelim_Modularity
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_forall_nsmul_eq_zero_iff_hasseInvariant_eq_zero
import Vendor.FLT.Theorems.Thm_ModularCurve_ssJSet_eq_ssJSetHasse
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_hasseInvariant_pow_mul_delta_pow_eq_of_j_eq

/-!
# Hasse over `𝔽_q`: `p ∣ a(W)` exactly when the Hasse invariant at `p` vanishes

Tom, 2026-12-29: "Prove TowerShape". Plan: `dag/plans/2026-12-29_towershape_supersingular_found.md`, part (a).

For an elliptic curve `W` over a finite field `K` of characteristic `p ≠ 2`, `q = #K = pⁿ`:

* `intCast_traceOfFrobenius`: `a(W) = H_q(W)` in `K` (the tree's `RH.FreyStitch.natCard_points`, `#W(K) ≡ 1 − H_q(W)`);
* `hasseInvariant_pow_succ`: `H_{p^{k+1}} = H_p · H_{p^k}^p` over any ring of characteristic `p`: the `p`-th power of a
  polynomial is its Frobenius-twisted expansion (Mathlib's `Polynomial.map_frobenius_expand`), and the coefficient at
  `p^{k+1} − 1` sees only the coefficient of `f^{(p−1)/2}` at `p − 1`. This is `RH.OggShtuka.hasseInvariant_pow_succ`
  (over `𝔽_p`, where the twist is trivial) for every field;
* **`dvd_traceOfFrobenius_iff`**: `p ∣ a(W) ↔ H_p(W) = 0`;
* `hasse_eq_zero_iff_noTorsion`: `H_p(W) = 0` exactly when `W` has no point of order `p` over `𝔽̄_q` (the Fermat tree's
  `forall_nsmul_eq_zero_iff_hasseInvariant_eq_zero`);
* **`hasse_eq_zero_iff_mem_ssJSet`**: `H_p(W) = 0` exactly when `j(W)` is in the Fermat tree's supersingular set
  `ssJSet p 𝔽̄_q` (`ssJSet_eq_ssJSetHasse`, and `hasseInvariant_pow_mul_delta_pow_eq_of_j_eq`: over a separably closed
  field the vanishing of `H_p` depends only on `j`).
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial

namespace RH.SupersingularQ

/-- **The Hasse invariant commutes with ring maps** (as `RH.OggShtuka.hasseInvariant_map`). -/
theorem hasseInvariant_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (W : WeierstrassCurve R)
    (q : ℕ) : (W.map f).hasseInvariant q = f (W.hasseInvariant q) := by
  have h : (W.map f).twoTorsionPolynomial = W.twoTorsionPolynomial.map f := by
    ext <;> simp only [WeierstrassCurve.twoTorsionPolynomial, Cubic.map, WeierstrassCurve.map_b₂,
      WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, map_mul, map_ofNat]
  rw [WeierstrassCurve.hasseInvariant, WeierstrassCurve.hasseInvariant, h, Cubic.map_toPoly, ← Polynomial.map_pow,
    Polynomial.coeff_map]

theorem natDegree_twoTorsion_le {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    W.twoTorsionPolynomial.toPoly.natDegree ≤ 3 := by
  simp only [Cubic.toPoly]
  compute_degree

/-- `(p^{k+1} − 1)/2 = (p − 1)/2 + p (pᵏ − 1)/2` for odd `p`. -/
theorem half_pow_succ {p : ℕ} (hp : Odd p) (k : ℕ) :
    (p ^ (k + 1) - 1) / 2 = (p - 1) / 2 + p * ((p ^ k - 1) / 2) := by
  obtain ⟨s, hs⟩ : Odd (p ^ k) := hp.pow
  obtain ⟨r, hr⟩ := hp
  rw [pow_succ, hs, hr]
  generalize hsr : s * r = t
  have key : (2 * s + 1) * (2 * r + 1) = 4 * t + 2 * s + 2 * r + 1 := by rw [← hsr]; ring
  have key2 : (2 * r + 1) * ((2 * s + 1 - 1) / 2) = 2 * t + s := by
    rw [show 2 * s + 1 - 1 = 2 * s by omega, Nat.mul_div_cancel_left s (by norm_num : 0 < 2), ← hsr]; ring
  rw [key, key2]
  omega

/-- **`H_{p^{k+1}} = H_p · H_{pᵏ}^p`** over any commutative ring of odd prime characteristic `p`. -/
theorem hasseInvariant_pow_succ {R : Type*} [CommRing R] {p : ℕ} [hp : Fact p.Prime] [CharP R p] (hp2 : p ≠ 2)
    (W : WeierstrassCurve R) (k : ℕ) :
    W.hasseInvariant (p ^ (k + 1)) = W.hasseInvariant p * W.hasseInvariant (p ^ k) ^ p := by
  have hp0 : 0 < p := hp.out.pos
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have hp1 : 1 ≤ p := hp0
  have hpow : p ≤ p ^ (k + 1) := Nat.le_self_pow (by omega) p
  have hg : (W.twoTorsionPolynomial.toPoly ^ ((p - 1) / 2)).natDegree ≤ 3 * ((p - 1) / 2) :=
    natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (natDegree_twoTorsion_le W)).trans_eq (mul_comm _ 3))
  simp only [WeierstrassCurve.hasseInvariant]
  rw [half_pow_succ hodd k, pow_add W.twoTorsionPolynomial.toPoly, pow_mul' W.twoTorsionPolynomial.toPoly p,
    ← map_frobenius_expand p (W.twoTorsionPolynomial.toPoly ^ ((p ^ k - 1) / 2)), Polynomial.coeff_mul,
    Finset.sum_eq_single (p - 1, p ^ (k + 1) - p)]
  · have hmul : p ^ (k + 1) - p = p * (p ^ k - 1) := by
      rw [pow_succ', Nat.mul_sub_one]
    dsimp only
    rw [hmul, Polynomial.coeff_map, Polynomial.coeff_expand_mul' hp0, frobenius_def]
  · rintro ⟨j, l⟩ hjl hne
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hjl
    dsimp only
    rw [Polynomial.coeff_map, Polynomial.coeff_expand hp0]
    split_ifs with hl
    · have hj1 : p ∣ j + 1 := by
        have hsum : l + (j + 1) = p ^ (k + 1) := by omega
        have : p ∣ l + (j + 1) := by rw [hsum]; exact dvd_pow_self p (by omega)
        exact (Nat.dvd_add_right hl).mp this
      have hjne : j ≠ p - 1 := by
        intro hj
        apply hne
        rw [hj]
        congr 1
        omega
      have h2p : 2 * p ≤ j + 1 := by
        obtain ⟨c, hc⟩ := hj1
        rcases c with _ | _ | c
        · omega
        · exfalso; apply hjne; omega
        · nlinarith
      have h3 : 3 * ((p - 1) / 2) < j := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg h3), zero_mul]
    · rw [map_zero, mul_zero]
  · intro h
    exfalso
    apply h
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    dsimp only
    omega

/-- **`H_{pᵏ} = 0 ↔ H_p = 0`** over a field of odd characteristic `p`, `k ≥ 1`. -/
theorem hasseInvariant_pow_eq_zero_iff {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] (hp2 : p ≠ 2)
    (W : WeierstrassCurve K) : ∀ (k : ℕ), 1 ≤ k → (W.hasseInvariant (p ^ k) = 0 ↔ W.hasseInvariant p = 0)
  | 0, h => absurd h (by norm_num)
  | 1, _ => by rw [pow_one]
  | k + 2, _ => by
    rw [hasseInvariant_pow_succ hp2 W (k + 1), mul_eq_zero, pow_eq_zero_iff hp.out.ne_zero,
      hasseInvariant_pow_eq_zero_iff hp2 W (k + 1) (by omega), or_self]

/-- **`a(W) = H_q(W)` in `K`**, `q = #K` (`RH.FreyStitch.natCard_points`). -/
theorem intCast_traceOfFrobenius {K : Type*} [Field K] [Fintype K] (hK : ringChar K ≠ 2)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    ((W.traceOfFrobenius : ℤ) : K) = W.hasseInvariant (Fintype.card K) := by
  have h := RH.FreyStitch.natCard_points hK W
  unfold WeierstrassCurve.traceOfFrobenius WeierstrassCurve.card
  push_cast
  rw [h, Nat.card_eq_fintype_card (α := K), FiniteField.cast_card_eq_zero]
  ring

/-- **Hasse over `𝔽_q`**: `p ∣ a(W) ↔ H_p(W) = 0`. -/
theorem dvd_traceOfFrobenius_iff {K : Type*} [Field K] [Fintype K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    (hp2 : p ≠ 2) (W : WeierstrassCurve K) [W.IsElliptic] :
    (p : ℤ) ∣ W.traceOfFrobenius ↔ W.hasseInvariant p = 0 := by
  have hK : ringChar K ≠ 2 := by rw [ringChar.eq K p]; exact hp2
  rw [← CharP.intCast_eq_zero_iff K p, intCast_traceOfFrobenius hK W]
  obtain ⟨n, -, hn⟩ := FiniteField.card K p
  rw [hn]
  exact hasseInvariant_pow_eq_zero_iff hp2 W n n.pos

/-- **Over a separably closed field, `H_p = 0` depends only on `j`** (the Fermat tree's
`hasseInvariant_pow_mul_delta_pow_eq_of_j_eq`). -/
theorem hasse_eq_zero_iff_of_j_eq {L : Type*} [Field L] [IsSepClosed L] {p : ℕ} [Fact p.Prime] [CharP L p]
    (W W' : WeierstrassCurve L) [W.IsElliptic] [W'.IsElliptic] (h : W.j = W'.j) :
    W.hasseInvariant p = 0 ↔ W'.hasseInvariant p = 0 := by
  have e := WeierstrassCurve.hasseInvariant_pow_mul_delta_pow_eq_of_j_eq p W W' h
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have hΔ' : W'.Δ ≠ 0 := W'.isUnit_Δ.ne_zero
  constructor
  · intro hH
    rw [hH, zero_pow (by norm_num), zero_mul] at e
    exact (pow_eq_zero_iff (by norm_num)).1 ((mul_eq_zero.1 e.symm).resolve_right (pow_ne_zero _ hΔ))
  · intro hH
    rw [hH, zero_pow (by norm_num), zero_mul] at e
    exact (pow_eq_zero_iff (by norm_num)).1 ((mul_eq_zero.1 e).resolve_right (pow_ne_zero _ hΔ'))

theorem charP_algebraicClosure (K : Type*) [Field K] (p : ℕ) [CharP K p] : CharP (AlgebraicClosure K) p :=
  charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p

/-- **`H_p(W) = 0` exactly when `W` has no point of order `p` over `𝔽̄`** (the Fermat tree's
`forall_nsmul_eq_zero_iff_hasseInvariant_eq_zero`). -/
theorem hasse_eq_zero_iff_noTorsion {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2)
    [DecidableEq (AlgebraicClosure K)] (W : WeierstrassCurve K) [W.IsElliptic] :
    W.hasseInvariant p = 0 ↔
      ∀ P : (W.baseChange (AlgebraicClosure K)).toAffine.Point, p • P = 0 → P = 0 := by
  haveI := charP_algebraicClosure K p
  haveI : (W.baseChange (AlgebraicClosure K)).IsElliptic :=
    WeierstrassCurve.instIsEllipticMap W (algebraMap K (AlgebraicClosure K))
  rw [WeierstrassCurve.forall_nsmul_eq_zero_iff_hasseInvariant_eq_zero p hp2 (W.baseChange (AlgebraicClosure K)),
    WeierstrassCurve.baseChange, hasseInvariant_map, map_eq_zero_iff _ (algebraMap K _).injective]

/-- **`H_p(W) = 0` exactly when `j(W)` is supersingular in `𝔽̄`**, in the Fermat tree's `ssJSet`. -/
theorem hasse_eq_zero_iff_mem_ssJSet {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2)
    [DecidableEq (AlgebraicClosure K)] (W : WeierstrassCurve K) [W.IsElliptic] :
    W.hasseInvariant p = 0 ↔
      algebraMap K (AlgebraicClosure K) W.j ∈ ModularCurve.ssJSet p (AlgebraicClosure K) := by
  haveI := charP_algebraicClosure K p
  rw [ModularCurve.ssJSet_eq_ssJSetHasse p hp2 (AlgebraicClosure K)]
  have hj : (W.map (algebraMap K (AlgebraicClosure K))).j = algebraMap K (AlgebraicClosure K) W.j :=
    WeierstrassCurve.map_j W _
  rw [ModularCurve.ssJSetHasse, Set.mem_ofPred_eq]
  constructor
  · intro hH W' _ hW'
    rw [← hasse_eq_zero_iff_of_j_eq (p := p) (W.map (algebraMap K (AlgebraicClosure K))) W' (hj.trans hW'.symm),
      hasseInvariant_map, hH, map_zero]
  · intro h
    have := h (W.map (algebraMap K (AlgebraicClosure K))) hj
    rwa [hasseInvariant_map, map_eq_zero_iff _ (algebraMap K _).injective] at this

end RH.SupersingularQ
