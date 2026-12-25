import Vendor.Whole.Dec25.CongruentNumbers.TernaryFF
import Vendor.Whole.Dec25.CongruentNumbers.TunnellCounts

/-!
# Eichler's commutation relation for a diagonal ternary form

`Q = a x² + b y² + c z²` on `ℤ³` (`a, b, c ≥ 1`), `p` an odd prime with `p ∤ abc`, `r(n) = #{x : Q(x) = n}` (`diagCount`).
For an isotropic `v ≠ 0` of `𝔽_p³`, the `p`-neighbour `L_v` of `ℤ³` has `p L_v = {x : x ≡ t v (p), B(v, x) ≡ 0 (p²)}`; its vectors
of norm `n` are counted by `nbrCount v n`: the `x` of norm `p²n` with `x mod p` a nonzero multiple of `v`, and the `x'` of norm
`n` with `B(v, x') ≡ 0 (p)` (for those `x = p x'`).

**`sum_nbrCount`** (Eichler's commutation relation): summed over the nonzero isotropic `v` of `𝔽_p³` (each neighbour `p − 1`
times),
`Σ_v nbrCount v n = (p − 1) (r(p²n) + χ(−abc n) r(n) + p r(n/p²))`.

The proof counts each `x` by the `v` it belongs to: a vector of norm `p²n` not divisible by `p` lies on one line (`p − 1` vectors
`v`); a vector `x'` of norm `n` with `x' mod p ≠ 0` is orthogonal to `p − 1 + (p − 1) χ(−abc n)` isotropic `v ≠ 0`
(`card_ternary_plane_zero`); one with `x' ≡ 0` to all `p² − 1` (`card_ternary_zero`).
-/

set_option autoImplicit false

namespace RH.CongruentNumber

open Finset

section Eichler

variable (p : ℕ) [Fact p.Prime] (a b c : ℕ)

local notation "χ" => quadraticChar (ZMod p)

/-- `r(n) = #{x ∈ ℤ³ : a x² + b y² + c z² = n}`. -/
noncomputable def diagCount (n : ℕ) : ℕ :=
  ((tripleBox n).filter fun x => (a : ℤ) * x.1 ^ 2 + b * x.2.1 ^ 2 + c * x.2.2 ^ 2 = n).card

/-- Reduction mod `p`. -/
def redp (x : ℤ × ℤ × ℤ) : ZMod p × ZMod p × ZMod p := ((x.1 : ZMod p), (x.2.1 : ZMod p), (x.2.2 : ZMod p))

/-- `Q mod p`. -/
def qbar (v : ZMod p × ZMod p × ZMod p) : ZMod p := a * v.1 ^ 2 + b * v.2.1 ^ 2 + c * v.2.2 ^ 2

/-- Half the polar form mod `p`. -/
def bbar (v w : ZMod p × ZMod p × ZMod p) : ZMod p := a * w.1 * v.1 + b * w.2.1 * v.2.1 + c * w.2.2 * v.2.2

/-- The nonzero isotropic vectors of `𝔽_p³`. -/
noncomputable def isoStar : Finset (ZMod p × ZMod p × ZMod p) := univ.filter fun v => v ≠ 0 ∧ qbar p a b c v = 0

/-- The vectors of norm `n` of the `p`-neighbour attached to the isotropic `v`. -/
noncomputable def nbrCount (v : ZMod p × ZMod p × ZMod p) (n : ℕ) : ℕ :=
  ((tripleBox (p ^ 2 * n)).filter fun x => (a : ℤ) * x.1 ^ 2 + b * x.2.1 ^ 2 + c * x.2.2 ^ 2 = ((p ^ 2 * n : ℕ) : ℤ) ∧
      (redp p x ≠ 0 ∧ ∃ t : ZMod p, t ≠ 0 ∧ redp p x = t • v)).card +
  ((tripleBox n).filter fun x => (a : ℤ) * x.1 ^ 2 + b * x.2.1 ^ 2 + c * x.2.2 ^ 2 = n ∧
      bbar p a b c v (redp p x) = 0).card

variable {p a b c}

theorem mem_tripleBox_diag (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) {m : ℕ} {x : ℤ × ℤ × ℤ}
    (h : (a : ℤ) * x.1 ^ 2 + b * x.2.1 ^ 2 + c * x.2.2 ^ 2 = m) : x ∈ tripleBox m := by
  have h1 := sq_nonneg x.1
  have h2 := sq_nonneg x.2.1
  have h3 := sq_nonneg x.2.2
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  simp only [tripleBox, mem_product]
  refine ⟨mem_Icc_of_sq_le ?_, mem_Icc_of_sq_le ?_, mem_Icc_of_sq_le ?_⟩ <;> nlinarith

theorem redp_eq_zero {x : ℤ × ℤ × ℤ} :
    redp p x = 0 ↔ (p : ℤ) ∣ x.1 ∧ (p : ℤ) ∣ x.2.1 ∧ (p : ℤ) ∣ x.2.2 := by
  simp only [redp, Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem qbar_redp (x : ℤ × ℤ × ℤ) :
    qbar p a b c (redp p x) = (((a : ℤ) * x.1 ^ 2 + b * x.2.1 ^ 2 + c * x.2.2 ^ 2 : ℤ) : ZMod p) := by
  simp only [qbar, redp]; push_cast; ring

/-- The vectors of norm `p² m` divisible by `p` are `p` times the vectors of norm `m`. -/
theorem card_redp_zero (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (m : ℕ) :
    ((tripleBox (p ^ 2 * m)).filter fun x => (a : ℤ) * x.1 ^ 2 + b * x.2.1 ^ 2 + c * x.2.2 ^ 2 = ((p ^ 2 * m : ℕ) : ℤ) ∧
      redp p x = 0).card = diagCount a b c m := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  symm
  apply card_nbij' (fun x => ((p : ℤ) * x.1, (p : ℤ) * x.2.1, (p : ℤ) * x.2.2))
    (fun x => (x.1 / p, x.2.1 / p, x.2.2 / p))
  · rintro ⟨x, y, z⟩ hv
    simp only [mem_coe, mem_filter] at hv ⊢
    have e : (a : ℤ) * (p * x) ^ 2 + b * (p * y) ^ 2 + c * (p * z) ^ 2 = ((p ^ 2 * m : ℕ) : ℤ) := by
      push_cast; rw [← hv.2]; ring
    refine ⟨mem_tripleBox_diag ha hb hc e, e, ?_⟩
    rw [redp_eq_zero]
    exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩
  · rintro ⟨x, y, z⟩ hv
    simp only [mem_coe, mem_filter] at hv ⊢
    obtain ⟨-, he, hz⟩ := hv
    rw [redp_eq_zero] at hz
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩⟩ := hz
    simp only [Int.mul_ediv_cancel_left _ hp0]
    have e : (a : ℤ) * x' ^ 2 + b * y' ^ 2 + c * z' ^ 2 = m := by
      have hp2 : ((p : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 hp0
      apply mul_left_cancel₀ hp2
      push_cast at he
      linear_combination he
    exact ⟨mem_tripleBox_diag ha hb hc e, e⟩
  · rintro ⟨x, y, z⟩ _
    simp [Int.mul_ediv_cancel_left _ hp0]
  · rintro ⟨x, y, z⟩ hv
    simp only [mem_coe, mem_filter] at hv
    obtain ⟨-, -, hz⟩ := hv
    rw [redp_eq_zero] at hz
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩⟩ := hz
    simp [Int.mul_ediv_cancel_left _ hp0]

theorem qbar_smul (s : ZMod p) (w : ZMod p × ZMod p × ZMod p) : qbar p a b c (s • w) = s ^ 2 * qbar p a b c w := by
  simp only [qbar, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- A nonzero isotropic `w` is a nonzero multiple of exactly `p − 1` vectors of `isoStar`. -/
theorem card_line (w : ZMod p × ZMod p × ZMod p) (hw : w ≠ 0) (hq : qbar p a b c w = 0) :
    ((isoStar p a b c).filter fun v => ∃ t : ZMod p, t ≠ 0 ∧ w = t • v).card = p - 1 := by
  have e : ((isoStar p a b c).filter fun v => ∃ t : ZMod p, t ≠ 0 ∧ w = t • v) =
      (univ.erase (0 : ZMod p)).image fun s => s • w := by
    ext v
    simp only [isoStar, mem_filter, mem_univ, true_and, mem_image, mem_erase, ne_eq, and_true]
    constructor
    · rintro ⟨-, t, ht, rfl⟩
      exact ⟨t⁻¹, inv_ne_zero ht, by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨⟨smul_ne_zero hs hw, by rw [qbar_smul, hq, mul_zero]⟩, s⁻¹, inv_ne_zero hs, ?_⟩
      rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
  rw [e, card_image_of_injective _ (smul_left_injective _ hw), card_erase_of_mem (mem_univ _), card_univ, ZMod.card]

variable (hp : p ≠ 2) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hpabc : ¬ p ∣ a * b * c)
include hp ha hb hc hpabc

theorem abc_ne_zero : (a : ZMod p) ≠ 0 ∧ (b : ZMod p) ≠ 0 ∧ (c : ZMod p) ≠ 0 := by
  refine ⟨fun h => hpabc ?_, fun h => hpabc ?_, fun h => hpabc ?_⟩
  · rw [ZMod.natCast_eq_zero_iff] at h; exact (h.mul_right b).mul_right c
  · rw [ZMod.natCast_eq_zero_iff] at h; exact (h.mul_left a).mul_right c
  · rw [ZMod.natCast_eq_zero_iff] at h; exact h.mul_left (a * b)

/-- `#isoStar = p² − 1`. -/
theorem card_isoStar : ((isoStar p a b c).card : ℤ) = (p : ℤ) ^ 2 - 1 := by
  obtain ⟨ha', hb', hc'⟩ := abc_ne_zero hp ha hb hc hpabc
  have e : isoStar p a b c = (univ.filter fun v : ZMod p × ZMod p × ZMod p => qbar p a b c v = 0).erase 0 := by
    ext v; simp only [isoStar, mem_filter, mem_univ, true_and, mem_erase]
  have h0 : (0 : ZMod p × ZMod p × ZMod p) ∈ univ.filter fun v => qbar p a b c v = 0 := by
    rw [mem_filter]; exact ⟨mem_univ _, by simp [qbar]⟩
  have hc0 : ((univ.filter fun v => qbar p a b c v = 0).card : ℤ) = (p : ℤ) ^ 2 := card_ternary_zero hp ha' hb' hc'
  have h1 : 1 ≤ (univ.filter fun v : ZMod p × ZMod p × ZMod p => qbar p a b c v = 0).card := card_pos.2 ⟨0, h0⟩
  rw [e, card_erase_of_mem h0, Nat.cast_sub h1, hc0, Nat.cast_one]

/-- The isotropic `v ≠ 0` with `B(v, w) = 0`, for `w ≠ 0`: `(p − 1)(1 + χ(−abc Q(w)))`. -/
theorem card_isoStar_perp (w : ZMod p × ZMod p × ZMod p) (hw : w ≠ 0) :
    (((isoStar p a b c).filter fun v => bbar p a b c v w = 0).card : ℤ) =
      (p - 1) * (1 + χ (-((a : ZMod p) * b * c) * qbar p a b c w)) := by
  obtain ⟨ha', hb', hc'⟩ := abc_ne_zero hp ha hb hc hpabc
  have hw' : w.1 ≠ 0 ∨ w.2.1 ≠ 0 ∨ w.2.2 ≠ 0 := by
    by_contra h; push Not at h; exact hw (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
  have e : (isoStar p a b c).filter (fun v => bbar p a b c v w = 0) =
      (univ.filter fun v : ZMod p × ZMod p × ZMod p => (a : ZMod p) * v.1 ^ 2 + b * v.2.1 ^ 2 + c * v.2.2 ^ 2 = 0 ∧
        a * w.1 * v.1 + b * w.2.1 * v.2.1 + c * w.2.2 * v.2.2 = 0).erase 0 := by
    ext v
    unfold isoStar qbar bbar
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    tauto
  have h0 : (0 : ZMod p × ZMod p × ZMod p) ∈ univ.filter fun v : ZMod p × ZMod p × ZMod p =>
      (a : ZMod p) * v.1 ^ 2 + b * v.2.1 ^ 2 + c * v.2.2 ^ 2 = 0 ∧ a * w.1 * v.1 + b * w.2.1 * v.2.1 + c * w.2.2 * v.2.2 = 0 := by
    rw [mem_filter]; exact ⟨mem_univ _, by simp, by simp⟩
  rw [e, card_erase_of_mem h0]
  have h1 := card_pos.2 ⟨0, h0⟩
  push_cast [Nat.one_le_iff_ne_zero.2 h1.ne']
  rw [card_ternary_plane_zero hp ha' hb' hc' hw']
  simp only [qbar]
  ring

/-- **Eichler's commutation relation** for `a x² + b y² + c z²`: summed over the nonzero isotropic `v` of `𝔽_p³`, the
neighbour counts are `(p − 1) (r(p²n) + χ(−abc n) r(n) + p r(n/p²))`. -/
theorem sum_nbrCount (n : ℕ) :
    ∑ v ∈ isoStar p a b c, (nbrCount p a b c v n : ℤ) =
      (p - 1 : ℤ) * (diagCount a b c (p ^ 2 * n) + χ (-((a : ZMod p) * b * c) * n) * diagCount a b c n +
        (if p ^ 2 ∣ n then (p : ℤ) * diagCount a b c (n / p ^ 2) else 0)) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  -- the two families of vectors
  set F := (tripleBox (p ^ 2 * n)).filter fun x : ℤ × ℤ × ℤ =>
    (a : ℤ) * x.1 ^ 2 + b * x.2.1 ^ 2 + c * x.2.2 ^ 2 = ((p ^ 2 * n : ℕ) : ℤ) with hF
  set S1 := F.filter fun x => redp p x ≠ 0 with hS1
  set S2 := (tripleBox n).filter fun x : ℤ × ℤ × ℤ => (a : ℤ) * x.1 ^ 2 + b * x.2.1 ^ 2 + c * x.2.2 ^ 2 = n with hS2
  have hA : ∀ v, ((tripleBox (p ^ 2 * n)).filter fun x : ℤ × ℤ × ℤ =>
      (a : ℤ) * x.1 ^ 2 + b * x.2.1 ^ 2 + c * x.2.2 ^ 2 = ((p ^ 2 * n : ℕ) : ℤ) ∧
        (redp p x ≠ 0 ∧ ∃ t : ZMod p, t ≠ 0 ∧ redp p x = t • v)) =
      S1.filter fun x => ∃ t : ZMod p, t ≠ 0 ∧ redp p x = t • v := by
    intro v; rw [hS1, hF, filter_filter, filter_filter]
  have hB : ∀ v, ((tripleBox n).filter fun x : ℤ × ℤ × ℤ =>
      (a : ℤ) * x.1 ^ 2 + b * x.2.1 ^ 2 + c * x.2.2 ^ 2 = n ∧ bbar p a b c v (redp p x) = 0) =
      S2.filter fun x => bbar p a b c v (redp p x) = 0 := by
    intro v; rw [hS2, filter_filter]
  simp only [nbrCount, hA, hB, Nat.cast_add, sum_add_distrib]
  -- first family: each vector lies on `p − 1` vectors `v`
  have h1 : ∑ v ∈ isoStar p a b c, ((S1.filter fun x => ∃ t : ZMod p, t ≠ 0 ∧ redp p x = t • v).card : ℤ) =
      ((p : ℤ) - 1) * S1.card := by
    simp_rw [card_filter]
    push_cast
    rw [sum_comm]
    have hx : ∀ x ∈ S1, (∑ v ∈ isoStar p a b c, if ∃ t : ZMod p, t ≠ 0 ∧ redp p x = t • v then (1 : ℤ) else 0) =
        (p : ℤ) - 1 := by
      intro x hx
      rw [hS1, hF, mem_filter, mem_filter] at hx
      rw [sum_boole, card_line (redp p x) hx.2 (by
        rw [qbar_redp, hx.1.2, Int.cast_natCast, ZMod.natCast_eq_zero_iff]; exact dvd_mul_of_dvd_left (dvd_pow_self p two_ne_zero) n)]
      push_cast [hp1]
      ring
    rw [sum_congr rfl hx, sum_const, nsmul_eq_mul]
    ring
  -- `#S1 = r(p²n) − r(n)`
  have hS1card : (S1.card : ℤ) = diagCount a b c (p ^ 2 * n) - diagCount a b c n := by
    have := card_filter_add_card_filter_not (s := F) (fun x => redp p x ≠ 0)
    have h0 : (F.filter fun x => ¬ redp p x ≠ 0).card = diagCount a b c n := by
      rw [← card_redp_zero (p := p) ha hb hc n, hF, filter_filter]
      congr 1
      exact filter_congr fun x _ => by simp
    rw [h0] at this
    have hFc : F.card = diagCount a b c (p ^ 2 * n) := by rw [hF, diagCount]
    rw [hFc] at this
    rw [hS1]
    omega
  -- second family: each vector of norm `n` is orthogonal to `(p − 1)(1 + χ)` or `p² − 1` vectors `v`
  set z := (S2.filter fun x => redp p x = 0).card with hzdef
  have hz : (z : ℤ) = if p ^ 2 ∣ n then (diagCount a b c (n / p ^ 2) : ℤ) else 0 := by
    rw [hzdef]
    split_ifs with hdvd
    · obtain ⟨m, hm⟩ := hdvd
      have hm' : n / p ^ 2 = m := by rw [hm, Nat.mul_div_cancel_left m (by positivity)]
      rw [hm', ← card_redp_zero (p := p) ha hb hc m, hS2]
      subst hm
      rw [filter_filter]
    · rw [card_eq_zero.2]
      · rfl
      rw [filter_eq_empty_iff]
      intro x hx hz
      rw [hS2, mem_filter] at hx
      rw [redp_eq_zero] at hz
      obtain ⟨⟨x1, h1⟩, ⟨x2, h2⟩, ⟨x3, h3⟩⟩ := hz
      apply hdvd
      have : ((p ^ 2 : ℕ) : ℤ) ∣ (n : ℤ) := ⟨a * x1 ^ 2 + b * x2 ^ 2 + c * x3 ^ 2, by
        rw [← hx.2, h1, h2, h3]; push_cast; ring⟩
      exact_mod_cast this
  have h2 : ∑ v ∈ isoStar p a b c, ((S2.filter fun x => bbar p a b c v (redp p x) = 0).card : ℤ) =
      ((p : ℤ) - 1) * (1 + χ (-((a : ZMod p) * b * c) * n)) * (S2.card - z) + ((p : ℤ) ^ 2 - 1) * z := by
    simp_rw [card_filter]
    push_cast
    rw [sum_comm]
    have hx : ∀ x ∈ S2, (∑ v ∈ isoStar p a b c, if bbar p a b c v (redp p x) = 0 then (1 : ℤ) else 0) =
        if redp p x = 0 then (p : ℤ) ^ 2 - 1 else ((p : ℤ) - 1) * (1 + χ (-((a : ZMod p) * b * c) * n)) := by
      intro x hx
      rw [sum_boole]
      split_ifs with h0
      · rw [h0, ← card_isoStar hp ha hb hc hpabc]
        congr 2
        exact filter_true_of_mem fun v _ => by simp [bbar]
      · rw [card_isoStar_perp hp ha hb hc hpabc (redp p x) h0, qbar_redp]
        rw [hS2, mem_filter] at hx
        rw [hx.2]
        push_cast
        ring
    rw [sum_congr rfl hx, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc := card_filter_add_card_filter_not (s := S2) (fun x => redp p x = 0)
    have : ((S2.filter fun x => ¬ redp p x = 0).card : ℤ) = S2.card - z := by
      rw [hzdef]; omega
    rw [this, ← hzdef]
    ring
  rw [h1, h2, hS1card, hz]
  have hS2c : S2.card = diagCount a b c n := by rw [hS2, diagCount]
  rw [hS2c]
  split_ifs with hdvd
  · have hn : (n : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact (dvd_pow_self p two_ne_zero).trans hdvd
    rw [hn, mul_zero, MulChar.map_zero]
    ring
  · ring

end Eichler

end RH.CongruentNumber
