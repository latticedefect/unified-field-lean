import Vendor.Whole.Dec28.DensityFabric.PhotonRank

/-!
# The photon is the split Kummer extension; each prime of monodromy adds one to its order

Mined from OpenAI's release of 31 December 2026, "The arithmetic tensor curve", paper IX ("Higgs bundles, logarithmic
connections, and orders of vanishing"): Theorem 14.1, Examples 8.4 and 14.2.

**Theirs.** For a connection `M` on the curve, `dim Ext¹_S(1, M) − dim Hom(1, M) = ord_{s=0} L_S(M^!, s)`, the finite
`L`-function of the Tate dual with the places of `S` omitted. The Kummer extension of `1` by the Tate line `T` built from
`p` has monodromy at `p` with coefficient `ord_p(p) = 1` (Example 8.4). For the extension with monodromy at two primes
`p, q` (Example 14.2), `L(M^!, s) = ζ(s) ζ(s + 1)(1 − p^{−s})(1 − q^{−s})`, of order `1` at `0`; the split sum `1 ⊕ T`
gives `ζ(s) ζ(s + 1)`, of order `−1 = 0 − dim Hom(1, 1 ⊕ T)`.

**Ours.** With `s = u − 1` these are the tree's photon functions (`RH.DensityFabric`, `PhotonRank.lean`):
`ζ(s) ζ(s + 1) = photonL u`, and `1 − q^{−s} = plusFactor q u`. So the photon `photonL` is the split extension, and the photon
at level `q`, `photonLevel q`, is the Kummer extension of `q`.

**Proved here.**
* **`kummer_order`**: for every finite set `S` of primes, `photonL · ∏_{q ∈ S} plusFactor q` is meromorphic at `1` with order
  exactly `|S| − 1`.
* **`kummer_order_empty`** (`|S| = 0`: the photon's pole, order `−1`), **`kummer_order_single`** (`|S| = 1`: the tree's
  `photonLevel_order`, order `0`), **`kummer_order_pair`** (`|S| = 2`: OpenAI's Example 14.2, order `1`).

**What it teaches.** The photon's pole is `−dim Hom(1, 1 ⊕ T)`: the photon is the split extension, whose one invariant
line gives the `−1`. Each prime at which a Kummer class has monodromy removes one channel of charge `+1` from the photon and
adds one to the order, i.e. one dimension of `Ext¹ − Hom`. The tree's "the `+1` of `rank + 1` is the photon condensing"
(`rank_plus_one_photon`) is OpenAI's order formula in its smallest case.

**Not proved here.** The reading of these orders as `dim Ext¹ − dim Hom` is OpenAI's Theorem 14.1 and is not in this file:
only the analytic orders are. The change of variable `s = u − 1` is stated in words, not as a lemma.
-/

set_option autoImplicit false

noncomputable section

namespace RH.KummerPhoton

open RH.DensityFabric

/-- **The Tate dual's `L`-function of the Kummer extension of `1` by `T` with monodromy at the primes of `S`**, in the
photon's variable: `ζ(s) ζ(s − 1) ∏_{q ∈ S} (1 − q^{1−s})`. -/
def kummerL (S : Finset ℕ) (s : ℂ) : ℂ := photonL s * ∏ q ∈ S, plusFactor (q : ℝ) s

theorem kummerL_empty : kummerL ∅ = photonL := by
  funext s; simp [kummerL]

theorem kummerL_insert {a : ℕ} {S : Finset ℕ} (ha : a ∉ S) :
    kummerL (insert a S) = kummerL S * plusFactor (a : ℝ) := by
  funext s
  simp only [kummerL, Finset.prod_insert ha, Pi.mul_apply]
  ring

/-- **Each prime of monodromy adds one**: the order at `1` is `|S| − 1`. -/
theorem kummer_order (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    MeromorphicAt (kummerL S) 1 ∧
      meromorphicOrderAt (kummerL S) 1 = (((S.card : ℤ) - 1 : ℤ) : WithTop ℤ) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [kummerL_empty]
    simpa using photonL_order
  | insert a S ha ih =>
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨hm, ho⟩ := ih hS'
    have hq : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (hS a (Finset.mem_insert_self a S)).one_lt
    obtain ⟨hFa, hFo⟩ := plusFactor_order hq
    rw [kummerL_insert ha]
    refine ⟨hm.mul hFa.meromorphicAt, ?_⟩
    rw [meromorphicOrderAt_mul hm hFa.meromorphicAt, ho, hFo, ← WithTop.coe_add, Finset.card_insert_of_notMem ha]
    congr 1
    push_cast
    ring

/-- `|S| = 0`: the photon's simple pole. -/
theorem kummer_order_empty : meromorphicOrderAt (kummerL ∅) 1 = ((-1 : ℤ) : WithTop ℤ) := by
  simpa using (kummer_order ∅ (by simp)).2

/-- `|S| = 1`: the Kummer extension of one prime is the photon at level `q`, with no pole. -/
theorem kummer_order_single {q : ℕ} (hq : q.Prime) :
    kummerL {q} = photonLevel (q : ℝ) ∧ meromorphicOrderAt (kummerL {q}) 1 = ((0 : ℤ) : WithTop ℤ) := by
  refine ⟨?_, ?_⟩
  · funext s; simp [kummerL, photonLevel]
  · simpa using (kummer_order {q} (by simpa using hq)).2

/-- `|S| = 2`: OpenAI's Example 14.2, `ζ(s) ζ(s + 1)(1 − p^{−s})(1 − q^{−s})` of order `1` (here in the photon's variable). -/
theorem kummer_order_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    meromorphicOrderAt (kummerL {p, q}) 1 = ((1 : ℤ) : WithTop ℤ) := by
  have h := (kummer_order {p, q} (by simp [hp, hq])).2
  rw [Finset.card_pair hpq] at h
  simpa using h

end RH.KummerPhoton

#print axioms RH.KummerPhoton.kummer_order
#print axioms RH.KummerPhoton.kummer_order_empty
#print axioms RH.KummerPhoton.kummer_order_single
#print axioms RH.KummerPhoton.kummer_order_pair
