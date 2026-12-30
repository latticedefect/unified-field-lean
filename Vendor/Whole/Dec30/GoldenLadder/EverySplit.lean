import Vendor.Whole.Dec30.GoldenLadder.PrimeCount
import Vendor.Whole.Dec30.GoldenLadder.Lengths

/-!
# `120 (p + 1)²` icosians of squared length `p`, at every split prime

Tom, 2026-12-30: "Prove the count at every split prime".

**What the tree had**, used here by name: the count at each prime of `ℤ[φ]` (`card_T`, `PrimeCount.lean`), with its factorisation
(`cover`) and its dichotomy (`assoc_or_coprime`); the root and the prime element above `p` (`exists_root`, `exists_prime_elem`,
`GoldenPrime.lean`); the 120 units (`card_Tn_one`); the ladder of shells (`rung_count_odd`, `Lengths.lean`); the counts by the kernel
at 11, 19, 29 (`RH.SeedShell.norm_eleven_ncard`, `norm_nineteen_ncard`, `norm_twentynine_ncard`), now cases of this one.

* **`count_split`**: for a prime `p ≡ ±1 (mod 5)`, the icosians of reduced norm `p` are `120 (p + 1)²`: each is a step above `q`
  times a step above `q̄`, `p = q q̄`, and the fibre of the product is one orbit of the 120 units.
* **`split_count`**: the same for the icosians of squared length `p` as real quaternions, the form of `norm_eleven_ncard`.
* `lucas_odd_mod5`: every odd Lucas number is `±1` modulo 5. **`prime_rung`**: on every odd rung `m` whose Lucas number `L_m` is a
  prime `p`, the shell `F(2m)` of `E₈` in the golden window has `120 (p + 1)²` points; at `m = 5, 7, 11` that is shell 55, 377 and
  17711, with 12², 30² and 200² copies of the 600-cell.

**What it teaches.** The `p + 1` is the number of points of the projective line over `F_p`: the steps above one prime of `ℤ[φ]` are
the lines of `F_p²`, each killed by exactly one orbit of 120 (`card_A`). The square is the two primes above `p`, apart, so the count
is a product. That the icosian ring has one class, the reason no correction appears, is here as a division with remainder whose
remainder is controlled by the covering radius of `E₈` (`exists_near`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GoldenLadder

open GoldenIcosian RH.Connect.H4Fold RH.SeedShell Real CartanMatrix
open scoped Matrix

local notation "φ" => goldenRatio
local notation "ψ" => goldenConj

theorem normN_conjZ (z : Z2) : normN (conjZ z) = normN z := by simp only [normN, conjZ]; ring

/-- The other prime above `p`: the conjugate root and the conjugate generator. -/
def GPrime.bar {p : ℕ} (P : GPrime p) : GPrime p where
  r := 1 - P.r
  q := conjZ P.q
  hr := by linear_combination P.hr
  hq := by rw [normN_conjZ, P.hq]
  hq0 := by rw [rdp_conjZ, P.hq0]
  hpos := by rw [gold_conjZ]; exact P.hpos'
  hpos' := by rw [gold'_conjZ]; exact P.hpos

theorem cancel_gold {a b c : Z2} (hc : 0 < gold c) (h : cm a c = cm b c) : a = b := by
  apply gold_injective
  have := congrArg gold h
  rw [gold_cm, gold_cm] at this
  exact mul_right_cancel₀ hc.ne' this

variable {p : ℕ} [hp : Fact p.Prime]

/-- **The icosians of reduced norm `p` are `120 (p + 1)²`.** -/
theorem count_split (P : GPrime p) (hp2 : p ≠ 2) (hp5 : p ≠ 5) : (Tn ((p : ℤ), 0)).card = 120 * (p + 1) ^ 2 := by
  classical
  set Q := P.bar with hQ
  have hTq := card_T P hp2 hp5
  have hTq' := card_T Q hp2 hp5
  have hpq : cm P.q Q.q = ((p : ℤ), 0) := by rw [hQ]; show cm P.q (conjZ P.q) = _; rw [cm_conjZ, P.hq]
  have hmaps : ∀ yg ∈ Tn P.q ×ˢ Tn Q.q, yg.1 * yg.2 ∈ Tn ((p : ℤ), 0) := by
    intro yg hyg
    rw [Finset.mem_product, mem_Tn, mem_Tn] at hyg
    rw [mem_Tn, nrdZ_mul, hyg.1, hyg.2, hpq]
  have hfib : ∀ x ∈ Tn ((p : ℤ), 0), ((Tn P.q ×ˢ Tn Q.q).filter (fun yg : IR × IR => yg.1 * yg.2 = x)).card = 120 := by
    intro x hx
    have hxn := mem_Tn.1 hx
    -- a first factorisation
    have hrx : rdp Q.r (nrdZ x) = 0 := by rw [hxn]; simp [rdp]
    obtain ⟨y₀, g₀, hg₀, hx₀⟩ := cover Q hp2 hp5 x hrx
    have hy₀ : nrdZ y₀ = P.q := by
      apply cancel_gold Q.hpos
      rw [← hg₀, ← nrdZ_mul, ← hx₀, hxn, hg₀, hpq]
    have hg0 := nrdZ_ne_zero Q hg₀
    have e : (Tn P.q ×ˢ Tn Q.q).filter (fun yg : IR × IR => yg.1 * yg.2 = x) =
        (Tn (1, 0)).image (fun c => (y₀ * hstar c, c * g₀)) := by
      ext ⟨y, g⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, mem_Tn, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hy, hg⟩, hyg⟩
        rcases assoc_or_coprime Q hg₀ hg with ⟨c, hc, hgc⟩ | ⟨a, b, h1⟩
        · refine ⟨c, hc, ?_, hgc.symm⟩
          have hcc : c * hstar c = 1 := by rw [self_mul_hstar, hc, scl_one]
          have h2 : (y * c) * g₀ = y₀ * g₀ := by rw [mul_assoc, ← hgc, hyg, hx₀]
          have h3 := mul_right_cancel_IR hg0 h2
          rw [← h3, mul_assoc, hcc, mul_one]
        · exfalso
          -- then `q̄` divides `x`
          have e1 : g₀ * hstar x = scl Q.q * hstar y₀ := by
            rw [hx₀, hstar_mul, ← mul_assoc, self_mul_hstar, hg₀]
          have e2 : g * hstar x = scl Q.q * hstar y := by
            rw [← hyg, hstar_mul, ← mul_assoc, self_mul_hstar, hg]
          have hsx : hstar x = scl Q.q * (a * hstar y₀ + b * hstar y) := by
            calc hstar x = (a * g₀ + b * g) * hstar x := by rw [← h1, one_mul]
              _ = a * (g₀ * hstar x) + b * (g * hstar x) := by noncomm_ring
              _ = _ := by rw [e1, e2, scl_central, scl_central, mul_add]
          set W := a * hstar y₀ + b * hstar y
          have hxW : x = hstar W * scl Q.q := by rw [← hstar_hstar x, hsx, hstar_mul, hstar_scl]
          have hn := congrArg nrdZ hxW
          rw [nrdZ_mul, nrdZ_scl, hxn, ← hpq, ← cm_assoc] at hn
          have hqW : P.q = cm (nrdZ (hstar W)) Q.q := cancel_gold Q.hpos hn
          have hNW : normN (nrdZ (hstar W)) = 1 := by
            have := congrArg normN hqW
            rw [normN_cm, P.hq, Q.hq] at this
            have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
            exact mul_right_cancel₀ hp0 (by linarith)
          have hrW : rdp P.r (nrdZ (hstar W)) = 0 := by
            have := congrArg (rdp P.r) hqW
            rw [rdp_cm P.hr, P.hq0] at this
            have hne : rdp P.r Q.q ≠ 0 := by
              rw [hQ]; show rdp P.r (conjZ P.q) ≠ 0
              have := rdp_conjZ (1 - P.r) P.q
              rw [sub_sub_cancel] at this
              rw [this]; exact P.other hp5
            exact (mul_eq_zero.1 this.symm).resolve_right hne
          have h1' := normN_mod P.hr (nrdZ (hstar W))
          rw [hNW, hrW, zero_mul] at h1'
          simp at h1'
      · rintro ⟨c, hc, rfl, rfl⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [nrdZ_mul, nrdZ_hstar, hc, hy₀]; exact Prod.ext (by simp [cm]) (by simp [cm])
        · rw [nrdZ_mul, hc, hg₀]; exact Prod.ext (by simp [cm]) (by simp [cm])
        · have hcc : hstar c * c = 1 := by rw [hstar_mul_self, hc, scl_one]
          rw [mul_assoc, ← mul_assoc (hstar c), hcc, one_mul, hx₀]
    rw [e, Finset.card_image_of_injective _ (fun c c' h => mul_right_cancel_IR hg0 (congrArg Prod.snd h)), card_Tn_one]
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_product, hTq, hTq'] at hcard
  have : 120 * (Tn ((p : ℤ), 0)).card = 120 * (120 * (p + 1) ^ 2) := by rw [mul_comm, ← hcard]; ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) this

/-- **At every split prime**: the icosians of squared length `p` are `120 (p + 1)²`. -/
theorem split_count (p : ℕ) [Fact p.Prime] (h5 : p % 5 = 1 ∨ p % 5 = 4) :
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = p}.ncard = 120 * (p + 1) ^ 2 := by
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hp5 : p ≠ 5 := by rintro rfl; omega
  obtain ⟨r, hr⟩ := exists_root p h5
  obtain ⟨q, hq, hq0, hpos, hpos'⟩ := exists_prime_elem p hr
  let P : GPrime p := ⟨r, q, hr, hq, hq0, hpos, hpos'⟩
  rw [← count_split P hp2 hp5, ← Set.ncard_coe_finset]
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext t
  simp only [Set.mem_image, Finset.mem_coe, mem_Tn, Set.mem_setOf_eq]
  constructor
  · rintro ⟨ht, hn⟩
    refine ⟨⟨t, ht⟩, ?_, rfl⟩
    apply gold_injective
    rw [gold_nrdZ]
    simp [gold, hn]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨mem_ring x, ?_⟩
    rw [← gold_nrdZ, hx]
    simp [gold]

/-! ### Every prime rung of the ladder -/

theorem lucas_add_two (n : ℕ) : lucas (n + 2) = lucas (n + 1) + lucas n := by rw [lucas]

/-- Every Lucas number of odd index is `±1` modulo 5. -/
theorem lucas_odd_mod5 (n : ℕ) : lucas (2 * n + 1) % 5 = 1 ∨ lucas (2 * n + 1) % 5 = 4 := by
  have step : ∀ k : ℕ, lucas (4 * k + 2) = lucas (4 * k + 1) + lucas (4 * k) ∧
      lucas (4 * k + 3) = lucas (4 * k + 2) + lucas (4 * k + 1) ∧
      lucas (4 * k + 4) = lucas (4 * k + 3) + lucas (4 * k + 2) ∧
      lucas (4 * k + 5) = lucas (4 * k + 4) + lucas (4 * k + 3) := by
    intro k
    have h2 := lucas_add_two (4 * k)
    have h3 := lucas_add_two (4 * k + 1)
    have h4 := lucas_add_two (4 * k + 2)
    have h5 := lucas_add_two (4 * k + 3)
    rw [show 4 * k + 1 + 2 = 4 * k + 3 by ring, show 4 * k + 1 + 1 = 4 * k + 2 by ring] at h3
    rw [show 4 * k + 2 + 2 = 4 * k + 4 by ring, show 4 * k + 2 + 1 = 4 * k + 3 by ring] at h4
    rw [show 4 * k + 3 + 2 = 4 * k + 5 by ring, show 4 * k + 3 + 1 = 4 * k + 4 by ring] at h5
    exact ⟨h2, h3, h4, h5⟩
  have key : ∀ k : ℕ, lucas (4 * k) % 5 = 2 ∧ lucas (4 * k + 1) % 5 = 1 := by
    intro k
    induction k with
    | zero => exact ⟨by decide, by decide⟩
    | succ k ih =>
      obtain ⟨e2, e3, e4, e5⟩ := step k
      rw [show 4 * (k + 1) = 4 * k + 4 by ring, show 4 * k + 4 + 1 = 4 * k + 5 by ring]
      omega
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · left; rw [show 2 * (2 * k) + 1 = 4 * k + 1 by ring]; exact (key k).2
  · right
    rw [show 2 * (2 * k + 1) + 1 = 4 * k + 3 by ring]
    obtain ⟨e2, e3, -, -⟩ := step k
    have := key k
    omega

/-- **Every prime rung**: on an odd rung `m` whose Lucas number is a prime `p`, the shell `F(2m)` of `E₈` in the golden window has
`120 (p + 1)²` points. -/
theorem prime_rung {m : ℕ} (hm : Odd m) (p : ℕ) [Fact p.Prime] (hL : lucas m = p) :
    {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * m) ∧ across v < φ⁻¹}.ncard = 120 * (p + 1) ^ 2 := by
  rw [rung_count_odd hm, hL]
  have h5 : p % 5 = 1 ∨ p % 5 = 4 := by
    obtain ⟨n, rfl⟩ := hm
    have := lucas_odd_mod5 n
    rw [hL] at this
    omega
  have := split_count p h5
  push_cast
  exact this

end RH.GoldenLadder

end
