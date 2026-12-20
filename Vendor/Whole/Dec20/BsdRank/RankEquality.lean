import Mathlib
import Vendor.Whole.Dec19.MordellWeil.RankDoor

/-!
# The rank statement of Birch and Swinnerton-Dyer, on the tree's rank and height

`HasMeromorphicContinuation` and `WeakBSD` are the two definitions of OpenAI's statement of the rank conjecture
(`WeierstrassCurve.Affine.NumberField.WeakBSD` in openai/math), word for word, on Mathlib's
`WeierstrassCurve.LSeries`. `WeakBSD E` says: some meromorphic `L` on `ℂ` agrees with the `L`-series of `E` right of
`3/2`, and its order at `1` is `Module.finrank ℤ E.Point`.

What this file proves, with `WeakBSD` as the named hypothesis and nothing else assumed:

* `order_unique`: two meromorphic continuations of the same `L`-series have the same order at `1`, so the analytic
  rank does not depend on the continuation chosen;
* `order_eq_rank`: on `y² = x³ + Ax + B` over `ℚ`, the order at `1` of every continuation is `RH.MordellWeil.rank A B`;
* `card_le_order_of_linearIndependent`: `m` independent rational points force order at least `m` (the paper's
  "vanishing from points"), through the Mordell–Weil theorem of the tree;
* `order_pos_iff_exists_canon_pos`: the continuation vanishes at `1` exactly when some rational point has positive
  canonical height;
* `order_eq_zero_iff_forall_canon_eq_zero`: it does not vanish at `1` exactly when the canonical height is
  identically zero, i.e. `E(ℚ)` is finite.

On the proof path: `RH.MordellWeil.rank` and `canon` are the arithmetic side the tree already has; this is the join
of that side to the analytic side, with the one input a route to BSD has to supply named as `WeakBSD`.
-/

set_option autoImplicit false

namespace RH.BsdRank

open WeierstrassCurve Alpoge.Corollaries RH.MordellWeil Filter Topology

section Statement

variable {K : Type*} [Field K] [NumberField K]

/-- `L` is a meromorphic continuation of the `L`-series of `E`: meromorphic on `ℂ` and equal to `E.LSeries` on
`re s > 3/2`. The analytic rank is read off such an `L`. -/
def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

/-- The rank statement of Birch and Swinnerton-Dyer for `E`: the `L`-series has a meromorphic continuation whose
order at `1` is the Mordell–Weil rank. It is the open input of every theorem below. -/
def WeakBSD [DecidableEq K] (E : Affine K) : Prop :=
  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

/-- Two meromorphic continuations of the `L`-series of `E` have the same order at `1`. This makes the analytic
rank a number attached to `E`, so `WeakBSD` fixes the order of every continuation and not of one. -/
theorem order_unique {E : WeierstrassCurve K} {L₁ L₂ : ℂ → ℂ} (h₁ : HasMeromorphicContinuation E L₁)
    (h₂ : HasMeromorphicContinuation E L₂) : meromorphicOrderAt L₁ 1 = meromorphicOrderAt L₂ 1 := by
  have hf : Meromorphic (L₁ - L₂) := fun x => (h₁.1 x).sub (h₂.1 x)
  have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {s : ℂ | 3 / 2 < s.re} := by simp; norm_num
  have hzero : ∀ᶠ z in 𝓝 (2 : ℂ), (L₁ - L₂) z = 0 := by
    filter_upwards [hopen.mem_nhds h2] with z hz
    simp [h₁.2 z hz, h₂.2 z hz]
  have htop2 : meromorphicOrderAt (L₁ - L₂) 2 = ⊤ :=
    meromorphicOrderAt_eq_top_iff.2 (hzero.filter_mono nhdsWithin_le_nhds)
  have htop1 : meromorphicOrderAt (L₁ - L₂) 1 = ⊤ := by
    by_contra h
    exact (hf.exists_meromorphicOrderAt_ne_top_iff_forall.1 ⟨1, h⟩) 2 htop2
  refine meromorphicOrderAt_congr ?_
  filter_upwards [meromorphicOrderAt_eq_top_iff.1 htop1] with z hz
  simpa [sub_eq_zero] using hz

end Statement

variable {A B : ℤ}

/-- Under `WeakBSD`, every meromorphic continuation of the `L`-series of `y² = x³ + Ax + B` has order
`RH.MordellWeil.rank A B` at `1`: the tree's rank is the analytic rank. -/
theorem order_eq_rank (h : WeakBSD (shortWeierstrass A B).toAffine) {L : ℂ → ℂ}
    (hL : HasMeromorphicContinuation (shortWeierstrass A B) L) :
    meromorphicOrderAt L 1 = (rank A B : ℤ) := by
  obtain ⟨L₀, hL₀, h₀⟩ := h
  rw [order_unique hL hL₀, h₀]
  rfl

/-- **Vanishing from points.** Under `WeakBSD`, `m` rational points of `y² = x³ + Ax + B` independent over `ℤ`
force a zero of order at least `m` at `1`. The Mordell–Weil theorem of the tree is what bounds `m` by the rank. -/
theorem card_le_order_of_linearIndependent (hd : negCubicDiscr A B ≠ 0)
    (h : WeakBSD (shortWeierstrass A B).toAffine) {L : ℂ → ℂ}
    (hL : HasMeromorphicContinuation (shortWeierstrass A B) L) {m : ℕ}
    {v : Fin m → ShortWeierstrassPoint A B} (hv : LinearIndependent ℤ v) :
    ((m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt L 1 := by
  have : AddGroup.FG (ShortWeierstrassPoint A B) := fg_shortWeierstrass hd
  have : Module.Finite ℤ (ShortWeierstrassPoint A B) := Module.Finite.iff_addGroup_fg.2 inferInstance
  have hle : m ≤ rank A B := by simpa [rank] using hv.fintype_card_le_finrank
  rw [order_eq_rank h hL]
  exact_mod_cast hle

/-- The rank of `y² = x³ + Ax + B` is zero exactly when the canonical height vanishes on every rational point. -/
theorem rank_eq_zero_iff_forall_canon_eq_zero (hd : negCubicDiscr A B ≠ 0) :
    rank A B = 0 ↔ ∀ P : ShortWeierstrassPoint A B, canon P = 0 := by
  have : AddGroup.FG (ShortWeierstrassPoint A B) := fg_shortWeierstrass hd
  have : Module.Finite ℤ (ShortWeierstrassPoint A B) := Module.Finite.iff_addGroup_fg.2 inferInstance
  rw [rank, Module.finrank_eq_zero_iff_isTorsion]
  constructor
  · intro ht P
    rw [canon_eq_zero_iff hd]
    obtain ⟨a, ha⟩ := @ht P
    have ha0 : (a : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero a
    rw [isOfFinAddOrder_iff_zsmul_eq_zero]
    exact ⟨a, ha0, ha⟩
  · intro hc P
    obtain ⟨n, hn0, hn⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.1 ((canon_eq_zero_iff hd P).1 (hc P))
    exact ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn0⟩, hn⟩

/-- **The central value and the canonical height.** Under `WeakBSD`, a continuation of the `L`-series of
`y² = x³ + Ax + B` has order zero at `1` exactly when the canonical height is identically zero. -/
theorem order_eq_zero_iff_forall_canon_eq_zero (hd : negCubicDiscr A B ≠ 0)
    (h : WeakBSD (shortWeierstrass A B).toAffine) {L : ℂ → ℂ}
    (hL : HasMeromorphicContinuation (shortWeierstrass A B) L) :
    meromorphicOrderAt L 1 = 0 ↔ ∀ P : ShortWeierstrassPoint A B, canon P = 0 := by
  rw [order_eq_rank h hL, ← rank_eq_zero_iff_forall_canon_eq_zero hd]
  exact_mod_cast Iff.rfl

/-- **Points from vanishing, at order one.** Under `WeakBSD`, a continuation of the `L`-series of
`y² = x³ + Ax + B` vanishes at `1` exactly when some rational point has positive canonical height. -/
theorem order_pos_iff_exists_canon_pos (hd : negCubicDiscr A B ≠ 0)
    (h : WeakBSD (shortWeierstrass A B).toAffine) {L : ℂ → ℂ}
    (hL : HasMeromorphicContinuation (shortWeierstrass A B) L) :
    0 < meromorphicOrderAt L 1 ↔ ∃ P : ShortWeierstrassPoint A B, 0 < canon P := by
  have hz := rank_eq_zero_iff_forall_canon_eq_zero (A := A) (B := B) hd
  rw [order_eq_rank h hL]
  constructor
  · intro hpos
    have hne : rank A B ≠ 0 := by
      intro h0
      rw [h0] at hpos
      exact lt_irrefl _ hpos
    by_contra hex
    exact hne (hz.2 fun P => le_antisymm (not_lt.1 fun hP => hex ⟨P, hP⟩) (canon_nonneg hd P))
  · rintro ⟨P, hP⟩
    have hne : rank A B ≠ 0 := fun h0 => hP.ne' (hz.1 h0 P)
    exact_mod_cast Nat.pos_of_ne_zero hne

end RH.BsdRank
