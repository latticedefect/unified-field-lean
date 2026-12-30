import Vendor.Whole.Dec29.TwistedTorus.Growing
import Vendor.Whole.Dec29.FractalFabric.ClogString

/-!
# Swaps grow fourfold when the two long sides double, and what is left of the growth step is the thickness

Tom, 2026-12-30: "its' frobieus h/2 is the RH line ... if the swap is going on faster then the defect can fall back to the line... there you go mass. the pairs",
"its literally like putting something into stable orbit", then "Attack the growth step: Try to prove swaps gain at each doubling once the box is large for its coupling".

A swap is the tree's clog, two crossed units of 't Hooft flux (`RH.Clog.crossed`). `RH.ClogStep.no_uniform_step` says that on the cube `L⁴` there is no gain with one constant for every size, and every bound on the cube loses a power
of `L`. Here the doubling is taken direction by direction, on the torus `t × a × l × l` with one unit of flux through the small square `l × l` (`RH.TwistedTorus`).

The number of swaps is `n(t, a) = ½ log (Z₊/Z₋)`, `Z₊` and `Z₋` the partition functions of the states without and with a unit of electric flux along `a`. It is the `n` with `tanh n = Z(crossed)/Z(one unit)` (`swaps_eq_artanh`), as in `RH.ClogStep.count`.
Each `Z±` is a sum of powers of the eigenvalues of a transfer operator in either long direction, so when a long side doubles `log Z±` doubles up to the purity of that sector, and the purity error is squared at each doubling.

* **`pass_both`**: there is one `K` such that for every `l ≥ 1` and `β ≥ K l⁶⁶` both flux sectors of the torus pass the one-box criterion at a length below `128 l²`. (`RH.TwistedTorus.pass_growing` is the sector with no flux.)
* **`quadruple`**: where both pass at the length `2ⁱ`, `|n(2M, 2M) − 4 n(M, M)| ≤ 2^{−2^{j−i}}/26` at `M = 2ʲ`, `j > i`.
* `swaps_floor`: at every coupling `n(t, a) ≥ ½ t e^{−2βl²}`, by `RH.TwistedTorus.flux_ratio`. The error falls faster than any such floor.
* **`long_doubling`**, with no hypothesis: for every `l ≥ 1`, `β ≥ K l⁶⁶`, `r ≥ 0` and `M = 2ʲ ≥ 512 l² (β l² + r)`, `|n(2M, 2M) − 4 n(M, M)| ≤ e^{−r} n(M, M)`. **`long_gain`**: so there is a gain of at least `3` at each such doubling, however
  weak the coupling.
* **`density_close`**, `density_pos`: `n(M, M) = κ M²` up to `2^{−2^{j−i}}/78`, with one number `κ = density l β > 0` for each thickness: swaps have a density on the long sheet.
* **`full_step`**, **`thickness_decides`**: when all four sides double, the number of swaps is multiplied by `4 κ(2l)/κ(l)` in the limit of long sides. It gains exactly when `κ(2l) > κ(l)/4`.

**What it teaches.** Four of the sixteen new places come from the two long directions, for nothing. The growth step does not need swaps to become denser when the fabric gets thicker. It needs them not to thin out by a factor of four. Four is what
light does: by hand, a unit of electric flux of light in a tube `l × l` costs `1/(2βl²)` for each unit of length, so its density falls by exactly `4` and all four directions together give `1` (the tree has the last as `RH.TwistedTorus.light_price`). The long
directions do not tell gluons from light. All of the difference, and all that is open, is in the thickness.

**What it is not.** Not the growth step and not the gap. `κ(2l) > κ(l)/4` is **open**. It cannot hold at every `l` and `β`: at a fixed `l` the price of a swap goes up with the thickness and `κ(2l)/κ(l)` should fall to `0` as `β` grows, the reason behind
`no_uniform_step`. By the computed prices it can start at about `l = 1.6 β^{1/4}`, and `pass_both` stops at a small multiple of `β^{1/66}`, so between the two powers there is not yet a box that passes. Nothing here moves the range `β ≤ 11/25`.

**Triviality check.** That `log Tr Tᵗ` is linear in `t` for long `t` is the definition of a lowest energy, and for one `a`, `l` and `β` it needs no estimate. The content is the uniformity: one `K` for all `l` and `β`, both long sides at once, and an error that beats the
number itself, which is of the order `e^{−π²β}`. An error of any fixed size, or one that falls like a power of `M`, would say nothing about so small a number.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SwapGrowth

open MeasureTheory StatementsV3 Filter Topology Real RH.TransferOperator RH.OneBox RH.ToricCode RH.TwistedTorus

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-! ## Two sums of powers -/

section two

variable {P Q : ℕ → ℕ → ℝ}

/-- Half the logarithm of the ratio of two partition functions. -/
def num (P Q : ℕ → ℕ → ℝ) (t a : ℕ) : ℝ := (log (P t a) - log (Q t a)) / 2

lemma log_two_le {x y v : ℝ} (hx : 0 < x) (hy : 0 < y) (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2) (h1 : 1 - v ≤ y / x ^ 2) (h2 : y ≤ x ^ 2) : -(2 * v) ≤ log y - 2 * log x ∧ log y - 2 * log x ≤ 0 := by
  have hx2 : 0 < x ^ 2 := pow_pos hx 2
  have e : log y - 2 * log x = log (y / x ^ 2) := by rw [log_div hy.ne' hx2.ne', log_pow]; push_cast; ring
  have hq : 0 < y / x ^ 2 := div_pos hy hx2
  rw [e]
  refine ⟨?_, log_nonpos hq.le ((div_le_one hx2).2 h2)⟩
  have h3 : 0 < 1 - v := by linarith
  have h4 := one_sub_inv_le_log_of_pos h3
  have h5 := log_le_log h3 h1
  have h6 : (1 - v)⁻¹ ≤ 1 + 2 * v := by
    rw [inv_le_iff_one_le_mul₀ h3]; nlinarith
  linarith

/-- **One direction doubled**: the number doubles, up to the impurity of the two sums. -/
lemma num_double (hP : Box2 P) (hQ : Box2 Q) {n a : ℕ} (hn : 2 ≤ n) (ha : 2 ≤ a) {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2) (hp : 1 - v ≤ P (2 * n) a / P n a ^ 2) (hq : 1 - v ≤ Q (2 * n) a / Q n a ^ 2) :
    |num P Q (2 * n) a - 2 * num P Q n a| ≤ v := by
  obtain ⟨p1, p2⟩ := log_two_le (hP.pos n a hn ha) (hP.pos (2 * n) a (by omega) ha) hv0 hv hp ((hP.spec a ha).sq_le hn)
  obtain ⟨q1, q2⟩ := log_two_le (hQ.pos n a hn ha) (hQ.pos (2 * n) a (by omega) ha) hv0 hv hq ((hQ.spec a ha).sq_le hn)
  unfold num
  rw [abs_le]
  constructor <;> linarith

lemma num_swap (hP : Box2 P) (hQ : Box2 Q) {t a : ℕ} (ht : 2 ≤ t) (ha : 2 ≤ a) : num P Q t a = num P Q a t := by
  unfold num; rw [hP.swap t a ht ha, hQ.swap t a ht ha]

/-- The two purities at the scale after `2ᵏ L₀`, time first and then the other side. -/
lemma two_pure {Z : ℕ → ℕ → ℝ} (h : Box2 Z) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (h0 : 1 - 1 / 160 ≤ Z (2 * L₀) (2 * L₀) / Z L₀ (2 * L₀) ^ 2) (k : ℕ) :
    1 - (1 / 2 : ℝ) ^ 2 ^ (k + 1) / 80 ≤ Z (2 * (2 * (2 ^ k * L₀))) (2 * (2 ^ k * L₀)) / Z (2 * (2 ^ k * L₀)) (2 * (2 ^ k * L₀)) ^ 2 ∧
      1 - (1 / 2 : ℝ) ^ 2 ^ (k + 1) / 80 ≤ Z (2 * (2 * (2 ^ k * L₀))) (2 * (2 * (2 ^ k * L₀))) / Z (2 * (2 ^ k * L₀)) (2 * (2 * (2 ^ k * L₀))) ^ 2 := by
  have a0 := h.scales hL₀ (u := 1 / 160) (by norm_num) (by norm_num) h0 k
  have a1 := h.scales hL₀ (u := 1 / 160) (by norm_num) (by norm_num) h0 (k + 1)
  rw [show (80 * (1 / 160) : ℝ) = 1 / 2 by norm_num] at a0 a1
  have hm : 2 ≤ 2 ^ k * L₀ := hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  set m := 2 ^ k * L₀ with hmd
  have e : 2 ^ (k + 1) * L₀ = 2 * m := by rw [hmd]; ring
  rw [e] at a1
  have hd0 : (0 : ℝ) ≤ (1 / 2) ^ 2 ^ k := by positivity
  have hd1 : ((1 : ℝ) / 2) ^ 2 ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ed : ((1 : ℝ) / 2) ^ 2 ^ (k + 1) = ((1 / 2) ^ 2 ^ k) ^ 2 := by rw [← pow_mul, pow_succ]
  constructor
  · have b := (h.spec (2 * m) (by omega)).double hm (h.pos m (2 * m) hm (by omega)) (h.pos (2 * m) (2 * m) (by omega) (by omega)) (v := 1 / 80 * (1 / 2) ^ 2 ^ k) (by linarith) a0
    refine le_trans ?_ b
    rw [ed]; nlinarith [sq_nonneg (((1 : ℝ) / 2) ^ 2 ^ k)]
  · refine le_trans (le_of_eq ?_) a1
    ring

/-- **Both directions doubled**: the number is multiplied by four, up to an error that is squared at each doubling. -/
theorem num_four (hP : Box2 P) (hQ : Box2 Q) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (hp : 1 - 1 / 160 ≤ P (2 * L₀) (2 * L₀) / P L₀ (2 * L₀) ^ 2) (hq : 1 - 1 / 160 ≤ Q (2 * L₀) (2 * L₀) / Q L₀ (2 * L₀) ^ 2) (k : ℕ) :
    |num P Q (2 * (2 * (2 ^ k * L₀))) (2 * (2 * (2 ^ k * L₀))) - 4 * num P Q (2 * (2 ^ k * L₀)) (2 * (2 ^ k * L₀))| ≤ (1 / 2 : ℝ) ^ 2 ^ (k + 1) / 26 := by
  obtain ⟨p1, p2⟩ := two_pure hP hL₀ hp k
  obtain ⟨q1, q2⟩ := two_pure hQ hL₀ hq k
  have hm : 2 ≤ 2 ^ k * L₀ := hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  set m := 2 ^ k * L₀
  set d := ((1 : ℝ) / 2) ^ 2 ^ (k + 1) with hd
  have hd0 : 0 ≤ d := by positivity
  have hd1 : d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have a1 := num_double hP hQ (n := 2 * m) (a := 2 * m) (by omega) (by omega) (v := d / 80) (by linarith) (by linarith) p1 q1
  have a2 := num_double hP hQ (n := 2 * m) (a := 2 * (2 * m)) (by omega) (by omega) (v := d / 80) (by linarith) (by linarith) p2 q2
  rw [num_swap hP hQ (t := 2 * m) (a := 2 * (2 * m)) (by omega) (by omega)] at a2
  rw [abs_le] at a1 a2 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end two

/-! ## The swaps of the twisted torus -/

variable {l : ℕ} {β : ℝ}

/-- **The number of swaps** on `t × a × l × l` with one unit of flux through `l × l`: half the logarithm of the partition function without electric flux along `a` over the one with a unit of it. -/
def swaps (l : ℕ) (β : ℝ) (t a : ℕ) : ℝ := num (Zs l β 1) (Zs l β (-1)) t a

/-- Both flux sectors pass the one-box criterion at the length `L₀`. -/
def PassBoth (β : ℝ) (l L₀ : ℕ) : Prop := ∀ s : ℝ, s * s = 1 → 0 < Zs l β s L₀ (2 * L₀) ∧ 1 - 1 / 160 ≤ Zs l β s (2 * L₀) (2 * L₀) / Zs l β s L₀ (2 * L₀) ^ 2

theorem PassBoth.box {L₀ : ℕ} (h : PassBoth β l L₀) (hβ : 0 ≤ β) (hL₀ : 2 ≤ L₀) {s : ℝ} (hs : s * s = 1) : Box2 (Zs l β s) where
  pos _ _ ht ha := pos_everywhere (fun a _ => Zs_spec hβ hs a) (fun t a ht ha => Zs_swap β hs (by omega) (by omega)) hL₀ (by omega : 2 ≤ 2 * L₀) (h s hs).1 ht ha
  spec a _ := Zs_spec hβ hs a
  swap t a ht ha := Zs_swap β hs (by omega) (by omega)

/-- It is the `n` with `tanh n` the weight of two crossed units against one, as `RH.ClogStep.count`. -/
theorem swaps_eq_artanh {t a : ℕ} (ht : 1 ≤ t) (hp : 0 < Zs l β 1 t a) (hm : 0 < Zs l β (-1) t a) : swaps l β t a = artanh (Z1 l β t a / Z0 l β t a) := by
  have e1 := Zs_eq (l := l) β (s := 1) (by norm_num) ht a
  have e2 := Zs_eq (l := l) β (s := -1) (by norm_num) ht a
  have h0 : 0 < Z0 l β t a := by linarith
  have h3 : (1 + Z1 l β t a / Z0 l β t a) / (1 - Z1 l β t a / Z0 l β t a) = Zs l β 1 t a / Zs l β (-1) t a := by
    have h4 : 1 - Z1 l β t a / Z0 l β t a = 2 * Zs l β (-1) t a / Z0 l β t a := by rw [e2]; field_simp; ring
    have h5 : 1 + Z1 l β t a / Z0 l β t a = 2 * Zs l β 1 t a / Z0 l β t a := by rw [e1]; field_simp
    rw [h4, h5]; field_simp
  unfold swaps num
  rw [← log_div hp.ne' hm.ne', ← h3, artanh_eq_half_log]
  · ring
  · constructor
    · rw [le_div_iff₀ h0]; linarith
    · rw [div_le_one h0]; linarith

/-- **A floor at every coupling**: a swap costs no more than the `2βl²` of the thinnest one. -/
theorem swaps_floor (hβ : 0 ≤ β) {t a : ℕ} (ht : 1 ≤ t) (hp : 0 < Zs l β 1 t a) (hm : 0 < Zs l β (-1) t a) : t * exp (-(2 * (β * (l * l)))) / 2 ≤ swaps l β t a := by
  have hc : 0 ≤ β * ((l : ℝ) * l) := by positivity
  obtain ⟨t0, t1⟩ := RH.ClogString.tanh_cost hc
  have h1 := (flux_ratio (l := l) hβ ht a).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t0 t1 t) hp.le)
  have h2 := log_le_log hm h1
  rw [← exp_nat_mul, log_mul (exp_pos _).ne' hp.ne', log_exp] at h2
  unfold swaps num
  linarith

theorem swaps_pos (hβ : 0 ≤ β) {t a : ℕ} (ht : 1 ≤ t) (hp : 0 < Zs l β 1 t a) (hm : 0 < Zs l β (-1) t a) : 0 < swaps l β t a :=
  lt_of_lt_of_le (by have : (0 : ℝ) < t := by exact_mod_cast ht
                     positivity) (swaps_floor hβ ht hp hm)

/-- **The long sides doubled**: the number of swaps is multiplied by four, up to `2^{−2^{j−i}}/26`. -/
theorem quadruple (hβ : 0 ≤ β) {i : ℕ} (hi : 1 ≤ i) (h : PassBoth β l (2 ^ i)) {j : ℕ} (hj : i + 1 ≤ j) :
    |swaps l β (2 ^ (j + 1)) (2 ^ (j + 1)) - 4 * swaps l β (2 ^ j) (2 ^ j)| ≤ (1 / 2 : ℝ) ^ 2 ^ (j - i) / 26 := by
  have h2 : 2 ≤ 2 ^ i := by calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have := num_four (h.box hβ h2 (s := 1) (by norm_num)) (h.box hβ h2 (s := -1) (by norm_num)) h2 (h 1 (by norm_num)).2 (h (-1) (by norm_num)).2 k
  have e1 : 2 * (2 ^ k * 2 ^ i) = 2 ^ (i + 1 + k) := by ring
  have e2 : i + 1 + k - i = k + 1 := by omega
  rw [e1, show 2 * 2 ^ (i + 1 + k) = 2 ^ (i + 1 + k + 1) by ring] at this
  rw [e2]; exact this

/-! ## Both sectors pass at weak coupling, with one constant for every `l` -/

/-- **Both sectors pass**, for `β ≥ K (2a + l)³³` at every length `a ≥ 64 l²`. The steps of `RH.TwistedTorus.pass_explicit`; the second unit of flux enters as an error, so its sign does not matter. -/
theorem pass_both_explicit : ∃ K : ℝ, 1 ≤ K ∧ ∀ l a : ℕ, 1 ≤ l → 64 * l ^ 2 ≤ a → ∀ β, K * ((2 * a + l : ℕ) : ℝ) ^ 33 ≤ β → PassBoth β l a := by
  obtain ⟨K, hK, h⟩ := box_explicit (ε := 1 / 20000) (by norm_num) (by norm_num)
  refine ⟨K, hK, fun l a hl ha β hβ s hs => ?_⟩
  have i1 : NeZero l := ⟨by omega⟩
  have ha1 : 1 ≤ a := le_trans (by nlinarith) ha
  have i2 : NeZero a := ⟨by omega⟩
  have i3 : NeZero (2 * a) := ⟨by omega⟩
  have hβ0 : 0 < β := by
    have : (1 : ℝ) ≤ ((2 * a + l : ℕ) : ℝ) ^ 33 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * a + l))
    nlinarith
  have m1 : ∀ μ, side a (2 * a) l μ ≤ 2 * a + l := fun μ => by fin_cases μ <;> (simp [side]; try omega)
  have m2 : ∀ μ, side (2 * a) (2 * a) l μ ≤ 2 * a + l := fun μ => by fin_cases μ <;> simp [side]
  obtain ⟨a1, a2⟩ := h a (2 * a) l (2 * a + l) m1 β hβ
  obtain ⟨b1, b2⟩ := h (2 * a) (2 * a) l (2 * a + l) m2 β hβ
  have hp := wave_pure ha
  set N := Fintype.card (BX a (2 * a) l) with hN
  have hN2 : Fintype.card (BX (2 * a) (2 * a) l) = N * 2 := by simp only [hN, Fintype.card_prod, Fintype.card_fin]; ring
  rw [hN2] at b1 b2
  have hw : 0 < wS β ^ N := pow_pos (mul_pos (pow_pos (sqrt_pos.2 hβ0) _) (pow_pos (gam_pos hβ0) _)) N
  have L1 := Lim_pos (t := a) (a := 2 * a) (l := l)
  have hL : Lim (2 * a) (2 * a) l = detB a (2 * a) l ^ 2 / detB (2 * a) (2 * a) l * Lim a (2 * a) l ^ 2 / 2 := by
    have D1 := detB_pos (t := a) (a := 2 * a) (l := l)
    have D2 := detB_pos (t := 2 * a) (a := 2 * a) (l := l)
    unfold Lim
    rw [hN2, ← hN, pow_mul]
    field_simp
  set P := detB a (2 * a) l ^ 2 / detB (2 * a) (2 * a) l
  set L := Lim a (2 * a) l
  rw [hL] at b1 b2
  have z1 : 0 ≤ wS β ^ (N * 2) * Z1 l β (2 * a) (2 * a) := mul_nonneg (by rw [pow_mul]; positivity) (by rw [Z1_eq_Zb']; exact integral_nonneg fun _ => (exp_pos _).le)
  have z1' : 0 ≤ wS β ^ N * Z1 l β a (2 * a) := mul_nonneg hw.le (by rw [Z1_eq_Zb']; exact integral_nonneg fun _ => (exp_pos _).le)
  obtain ⟨a3, a4⟩ := abs_le.1 a1
  obtain ⟨b3, -⟩ := abs_le.1 b1
  have e1 := Zs_eq (l := l) β hs ha1 (2 * a)
  have e2 := Zs_eq (l := l) β hs (show 1 ≤ 2 * a by omega) (2 * a)
  set X₁ := wS β ^ N * Zs l β s a (2 * a) with hX₁
  set X₂ := wS β ^ (N * 2) * Zs l β s (2 * a) (2 * a) with hX₂
  have hP0 : 0 < P := by linarith
  have s1 : |s| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg s) zero_le_one, sq_abs, sq, hs]; norm_num
  have f1 : X₁ = (wS β ^ N * Z0 l β a (2 * a) + s * (wS β ^ N * Z1 l β a (2 * a))) / 2 := by rw [hX₁, e1]; ring
  have f2 : X₂ = (wS β ^ (N * 2) * Z0 l β (2 * a) (2 * a) + s * (wS β ^ (N * 2) * Z1 l β (2 * a) (2 * a))) / 2 := by rw [hX₂, e2]; ring
  have g1 := abs_le.1 (show |s * (wS β ^ N * Z1 l β a (2 * a))| ≤ 2 * (1 / 20000) * L by rw [abs_mul, s1, one_mul, abs_of_nonneg z1']; exact a2)
  have g2 := abs_le.1 (show |s * (wS β ^ (N * 2) * Z1 l β (2 * a) (2 * a))| ≤ 2 * (1 / 20000) * (P * L ^ 2 / 2) by rw [abs_mul, s1, one_mul, abs_of_nonneg z1]; exact b2)
  have x1 : X₁ ≤ (1 + 13 / 20000) * L / 2 := by rw [f1]; linarith [g1.2]
  have x1' : 0 < X₁ := by rw [f1]; linarith [g1.1]
  have x2 : (1 - 13 / 20000) * (P * L ^ 2 / 2) / 2 ≤ X₂ := by rw [f2]; linarith [g2.1]
  refine ⟨(mul_pos_iff_of_pos_left hw).1 x1', ?_⟩
  have e3 : Zs l β s (2 * a) (2 * a) / Zs l β s a (2 * a) ^ 2 = X₂ / X₁ ^ 2 := by
    rw [hX₁, hX₂, pow_mul, mul_pow, mul_div_mul_left _ _ (pow_pos hw 2).ne']
  rw [e3, le_div_iff₀ (pow_pos x1' 2)]
  have x3 : X₁ ^ 2 ≤ ((1 + 13 / 20000) * L / 2) ^ 2 := pow_le_pow_left₀ x1'.le x1 2
  have x4 : (1 - 1 / 320) * L ^ 2 ≤ P * L ^ 2 := mul_le_mul_of_nonneg_right hp (sq_nonneg L)
  have x5 : 0 < L ^ 2 := pow_pos L1 2
  have x6 : ((1 + 13 / 20000) * L / 2) ^ 2 = (1 + 13 / 20000) ^ 2 / 4 * L ^ 2 := by ring
  have x7 : (1 - 13 / 20000) * (P * L ^ 2 / 2) / 2 = (1 - 13 / 20000) / 4 * (P * L ^ 2) := by ring
  rw [x6] at x3
  rw [x7] at x2
  linarith

/-- **Both sectors pass from `β₀(l) = K l⁶⁶` on**, at a length `2ⁱ` between `64 l²` and `128 l²`, with one `K` for every `l`. -/
theorem pass_both : ∃ K : ℝ, 1 ≤ K ∧ ∀ l : ℕ, 1 ≤ l → ∀ β, K * (l : ℝ) ^ 66 ≤ β → ∃ i : ℕ, 64 * l ^ 2 ≤ 2 ^ i ∧ 2 ^ i < 128 * l ^ 2 ∧ PassBoth β l (2 ^ i) := by
  obtain ⟨K, hK, h⟩ := pass_both_explicit
  refine ⟨K * 257 ^ 33, one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (by norm_num)), fun l hl β hβ => ?_⟩
  have hl2 : 1 ≤ l ^ 2 := Nat.one_le_pow _ _ hl
  have hex : ∃ i, 64 * l ^ 2 ≤ 2 ^ i := ⟨64 * l ^ 2, (Nat.lt_two_pow_self).le⟩
  classical
  set i := Nat.find hex with hi
  have h1 : 64 * l ^ 2 ≤ 2 ^ i := Nat.find_spec hex
  have h3 : i ≠ 0 := fun h0 => by rw [h0, pow_zero] at h1; omega
  have h4 : 2 ^ (i - 1) < 64 * l ^ 2 := not_le.1 (Nat.find_min hex (by omega))
  have h5 : 2 ^ i < 128 * l ^ 2 := by
    have : 2 ^ i = 2 * 2 ^ (i - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have h6 : 2 * 2 ^ i + l ≤ 257 * l ^ 2 := by have : l ≤ l ^ 2 := Nat.le_self_pow (by norm_num) l; omega
  refine ⟨i, h1, h5, h l (2 ^ i) hl h1 β (le_trans ?_ hβ)⟩
  have h8 : ((2 * 2 ^ i + l : ℕ) : ℝ) ≤ 257 * (l : ℝ) ^ 2 := by exact_mod_cast h6
  calc K * ((2 * 2 ^ i + l : ℕ) : ℝ) ^ 33 ≤ K * (257 * (l : ℝ) ^ 2) ^ 33 := by gcongr
    _ = K * 257 ^ 33 * (l : ℝ) ^ 66 := by rw [mul_pow, ← pow_mul, mul_assoc]

/-! ## The gain of the long sides, with no hypothesis -/

lemma half_pow_le {n : ℕ} {x : ℝ} (h : 2 * x ≤ n) : (1 / 2 : ℝ) ^ n ≤ exp (-x) := by
  have h1 : (1 / 2 : ℝ) = exp (-log 2) := by rw [exp_neg, exp_log two_pos]; norm_num
  rw [h1, ← exp_nat_mul, exp_le_exp]
  have h2 := log_two_gt_d9
  have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- **When the two long sides double, the number of swaps is multiplied by four**, up to the fraction `e^{−r}` of itself, at every thickness `l`, every coupling `β ≥ K l⁶⁶` and every length `M = 2ʲ ≥ 512 l² (βl² + r)`. One `K` serves every `l` and `β`. -/
theorem long_doubling : ∃ K : ℝ, 1 ≤ K ∧ ∀ l : ℕ, 1 ≤ l → ∀ β, K * (l : ℝ) ^ 66 ≤ β → ∀ r : ℝ, 0 ≤ r → ∀ j : ℕ, 512 * (l : ℝ) ^ 2 * (β * l ^ 2 + r) ≤ 2 ^ j →
    0 < swaps l β (2 ^ j) (2 ^ j) ∧ |swaps l β (2 ^ (j + 1)) (2 ^ (j + 1)) - 4 * swaps l β (2 ^ j) (2 ^ j)| ≤ exp (-r) * swaps l β (2 ^ j) (2 ^ j) := by
  obtain ⟨K, hK, h⟩ := pass_both
  refine ⟨K, hK, fun l hl β hβ r hr j hj => ?_⟩
  obtain ⟨i, i1, i2, hi⟩ := h l hl β hβ
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl2 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hβ1 : 1 ≤ β := le_trans (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hl1)) hβ
  have hβ0 : 0 ≤ β := by linarith
  have i2' : (2 : ℝ) ^ i < 128 * (l : ℝ) ^ 2 := by exact_mod_cast i2
  have hc : 1 ≤ β * (l : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hβ1 hl2
  have hi1 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [h0, pow_zero] at i1; have := Nat.one_le_pow 2 l hl; omega
    · exact h0
  -- the length is many times the length at which the sectors pass
  have hlt : (2 : ℝ) ^ i * (4 * (β * l ^ 2 + r)) ≤ 2 ^ j := by
    refine le_trans ?_ hj
    nlinarith [mul_le_mul_of_nonneg_right i2'.le (show 0 ≤ 4 * (β * (l : ℝ) ^ 2 + r) by linarith)]
  have hij : i + 1 ≤ j := by
    have h0 : (2 : ℝ) ^ i < 2 ^ j := lt_of_lt_of_le (by nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) i]) hlt
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h0
  have hN : 4 * (β * (l : ℝ) ^ 2 + r) ≤ ((2 ^ (j - i) : ℕ) : ℝ) := by
    have e : (2 : ℝ) ^ j = 2 ^ i * 2 ^ (j - i) := by rw [← pow_add]; congr 1; omega
    rw [e] at hlt
    push_cast
    exact le_of_mul_le_mul_left hlt (pow_pos two_pos i)
  have hi2 : 2 ≤ 2 ^ i := by calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi1
  have hj2 : 2 ≤ 2 ^ j := by calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  have pp := (hi.box hβ0 hi2 (s := 1) (by norm_num)).pos _ _ hj2 hj2
  have pm := (hi.box hβ0 hi2 (s := -1) (by norm_num)).pos _ _ hj2 hj2
  have fl := swaps_floor hβ0 (show 1 ≤ 2 ^ j by omega) pp pm
  refine ⟨swaps_pos hβ0 (by omega) pp pm, (quadruple hβ0 hi1 hi hij).trans ?_⟩
  have h1 : (1 / 2 : ℝ) ^ 2 ^ (j - i) ≤ exp (-(2 * (β * l ^ 2 + r))) := half_pow_le (by linarith)
  have h2 : exp (-(2 * (β * l ^ 2 + r))) ≤ exp (-r) * exp (-(2 * (β * (l * l)))) := by
    rw [← exp_add, exp_le_exp]; nlinarith
  have h3 : exp (-(2 * (β * ((l : ℝ) * l)))) / 26 ≤ swaps l β (2 ^ j) (2 ^ j) := by
    refine le_trans ?_ fl
    have : (1 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 ^ j)
    nlinarith [exp_pos (-(2 * (β * ((l : ℝ) * l))))]
  calc (1 / 2 : ℝ) ^ 2 ^ (j - i) / 26 ≤ exp (-r) * exp (-(2 * (β * (l * l)))) / 26 := by linarith
    _ = exp (-r) * (exp (-(2 * (β * (l * l)))) / 26) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (exp_pos _).le

/-- **Swaps gain at each doubling of the long sides**, by at least three and at most five, however weak the coupling. -/
theorem long_gain : ∃ K : ℝ, 1 ≤ K ∧ ∀ l : ℕ, 1 ≤ l → ∀ β, K * (l : ℝ) ^ 66 ≤ β → ∀ j : ℕ, 512 * β * (l : ℝ) ^ 4 ≤ 2 ^ j →
    0 < swaps l β (2 ^ j) (2 ^ j) ∧ 3 * swaps l β (2 ^ j) (2 ^ j) ≤ swaps l β (2 ^ (j + 1)) (2 ^ (j + 1)) ∧ swaps l β (2 ^ (j + 1)) (2 ^ (j + 1)) ≤ 5 * swaps l β (2 ^ j) (2 ^ j) := by
  obtain ⟨K, hK, h⟩ := long_doubling
  refine ⟨K, hK, fun l hl β hβ j hj => ?_⟩
  obtain ⟨h1, h2⟩ := h l hl β hβ 0 le_rfl j (le_trans (le_of_eq (by ring)) hj)
  rw [neg_zero, exp_zero, one_mul, abs_le] at h2
  exact ⟨h1, by linarith [h2.1], by linarith [h2.2]⟩

/-! ## The density of swaps on the long sheet -/

/-- **The density of swaps** at the thickness `l`: their number on `M × M` over `M²`, for `M = 2ʲ → ∞`. -/
def density (l : ℕ) (β : ℝ) : ℝ := limUnder atTop fun j : ℕ => swaps l β (2 ^ j) (2 ^ j) / (4 : ℝ) ^ j

/-- One doubling moves the number per unit of area by next to nothing. -/
lemma rate_step (hβ : 0 ≤ β) {i : ℕ} (hi : 1 ≤ i) (h : PassBoth β l (2 ^ i)) {j : ℕ} (hj : i + 1 ≤ j) (n : ℕ) :
    dist (swaps l β (2 ^ (j + n)) (2 ^ (j + n)) / (4 : ℝ) ^ (j + n)) (swaps l β (2 ^ (j + (n + 1))) (2 ^ (j + (n + 1))) / (4 : ℝ) ^ (j + (n + 1))) ≤ (1 / 2 : ℝ) ^ 2 ^ (j - i) / (104 * 4 ^ j) * (1 / 4) ^ n := by
  have a := quadruple hβ hi h (show i + 1 ≤ j + n by omega)
  have b : (1 / 2 : ℝ) ^ 2 ^ (j + n - i) ≤ (1 / 2) ^ 2 ^ (j - i) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have p : (0 : ℝ) < 4 ^ (j + n) := by positivity
  rw [← add_assoc, dist_comm, dist_eq_norm, norm_eq_abs]
  have e : swaps l β (2 ^ (j + n + 1)) (2 ^ (j + n + 1)) / (4 : ℝ) ^ (j + n + 1) - swaps l β (2 ^ (j + n)) (2 ^ (j + n)) / (4 : ℝ) ^ (j + n) =
      (swaps l β (2 ^ (j + n + 1)) (2 ^ (j + n + 1)) - 4 * swaps l β (2 ^ (j + n)) (2 ^ (j + n))) / (4 * 4 ^ (j + n)) := by
    rw [pow_succ (4 : ℝ) (j + n)]; field_simp
  rw [e, abs_div, abs_of_pos (show (0 : ℝ) < 4 * 4 ^ (j + n) by positivity), div_le_iff₀ (by positivity)]
  refine a.trans ?_
  have e2 : (1 / 2 : ℝ) ^ 2 ^ (j - i) / (104 * 4 ^ j) * (1 / 4) ^ n * (4 * 4 ^ (j + n)) = (1 / 2 : ℝ) ^ 2 ^ (j - i) / 26 := by
    rw [pow_add, one_div_pow (4 : ℝ) n]; field_simp; norm_num
  rw [e2]; linarith

theorem density_tendsto (hβ : 0 ≤ β) {i : ℕ} (hi : 1 ≤ i) (h : PassBoth β l (2 ^ i)) : Tendsto (fun j : ℕ => swaps l β (2 ^ j) (2 ^ j) / (4 : ℝ) ^ j) atTop (𝓝 (density l β)) := by
  have c := cauchySeq_of_le_geometric (1 / 4 : ℝ) _ (by norm_num) (rate_step hβ hi h (le_refl (i + 1)))
  obtain ⟨κ, hκ⟩ := cauchySeq_tendsto_of_complete c
  have h1 : Tendsto (fun j : ℕ => swaps l β (2 ^ j) (2 ^ j) / (4 : ℝ) ^ j) atTop (𝓝 κ) := by
    rw [← tendsto_add_atTop_iff_nat (i + 1)]
    exact hκ.congr fun n => by rw [add_comm (i + 1) n]
  rwa [density, h1.limUnder_eq]

/-- **The number of swaps is their density times the area**, up to `2^{−2^{j−i}}/78`. -/
theorem density_close (hβ : 0 ≤ β) {i : ℕ} (hi : 1 ≤ i) (h : PassBoth β l (2 ^ i)) {j : ℕ} (hj : i + 1 ≤ j) : |swaps l β (2 ^ j) (2 ^ j) - density l β * 4 ^ j| ≤ (1 / 2 : ℝ) ^ 2 ^ (j - i) / 78 := by
  have t : Tendsto (fun n : ℕ => swaps l β (2 ^ (j + n)) (2 ^ (j + n)) / (4 : ℝ) ^ (j + n)) atTop (𝓝 (density l β)) := by
    have := (tendsto_add_atTop_iff_nat j).2 (density_tendsto hβ hi h)
    exact this.congr fun n => by rw [add_comm j n]
  have a := dist_le_of_le_geometric_of_tendsto₀ (1 / 4 : ℝ) _ (by norm_num) (rate_step hβ hi h hj) t
  rw [add_zero, dist_eq_norm, norm_eq_abs] at a
  have p : (0 : ℝ) < 4 ^ j := by positivity
  have e : swaps l β (2 ^ j) (2 ^ j) - density l β * 4 ^ j = (swaps l β (2 ^ j) (2 ^ j) / 4 ^ j - density l β) * 4 ^ j := by field_simp
  rw [e, abs_mul, abs_of_pos p]
  refine (mul_le_mul_of_nonneg_right a p.le).trans (le_of_eq ?_)
  field_simp; norm_num

/-- **It is positive at every coupling.** -/
theorem density_pos (hβ : 0 ≤ β) {i : ℕ} (hi : 1 ≤ i) (h : PassBoth β l (2 ^ i)) : 0 < density l β := by
  have hi2 : 2 ≤ 2 ^ i := by calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
  have hE := exp_pos (-(2 * (β * ((l : ℝ) * l))))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / exp (-(2 * (β * ((l : ℝ) * l))))) (by norm_num : (1 : ℝ) < 2)
  rw [div_lt_iff₀ hE] at hn
  set j := n + (i + 1) with hj
  have hj2 : 2 ≤ 2 ^ j := by calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  have fl := swaps_floor hβ (show 1 ≤ 2 ^ j by omega) ((h.box hβ hi2 (s := 1) (by norm_num)).pos _ _ hj2 hj2) ((h.box hβ hi2 (s := -1) (by norm_num)).pos _ _ hj2 hj2)
  have cl := abs_le.1 (density_close hβ hi h (show i + 1 ≤ j by omega))
  have d1 : ((1 : ℝ) / 2) ^ 2 ^ (j - i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h1 : (2 : ℝ) ^ n ≤ ((2 ^ j : ℕ) : ℝ) := by push_cast; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 := mul_le_mul_of_nonneg_right h1 hE.le
  have h3 : 0 < density l β * 4 ^ j := by linarith [cl.2]
  exact (mul_pos_iff_of_pos_right (by positivity)).1 h3

/-! ## What is left is the thickness -/

/-- **All four sides doubled**: the number of swaps is multiplied by `4 κ(2l)/κ(l)` in the limit of long sides. -/
theorem full_step (hβ : 0 ≤ β) {i i' : ℕ} (hi : 1 ≤ i) (h : PassBoth β l (2 ^ i)) (hi' : 1 ≤ i') (h' : PassBoth β (2 * l) (2 ^ i')) :
    Tendsto (fun j : ℕ => swaps (2 * l) β (2 ^ (j + 1)) (2 ^ (j + 1)) / swaps l β (2 ^ j) (2 ^ j)) atTop (𝓝 (4 * density (2 * l) β / density l β)) := by
  have a := (tendsto_add_atTop_iff_nat 1).2 (density_tendsto hβ hi' h')
  have b := (a.const_mul 4).div (density_tendsto hβ hi h) (density_pos hβ hi h).ne'
  refine b.congr fun j => ?_
  have p : (4 : ℝ) ^ j ≠ 0 := by positivity
  show 4 * (swaps (2 * l) β (2 ^ (j + 1)) (2 ^ (j + 1)) / 4 ^ (j + 1)) / (swaps l β (2 ^ j) (2 ^ j) / 4 ^ j) = _
  rw [pow_succ (4 : ℝ) j]
  field_simp

/-- **The thickness decides**: with all four sides doubled, swaps gain the factor `lam` on every long enough block when `lam κ(l) < 4 κ(2l)`, and fall short of it on every long enough block when `4 κ(2l) < lam κ(l)`. -/
theorem thickness_decides (hβ : 0 ≤ β) {i i' : ℕ} (hi : 1 ≤ i) (h : PassBoth β l (2 ^ i)) (hi' : 1 ≤ i') (h' : PassBoth β (2 * l) (2 ^ i')) (lam : ℝ) :
    (lam * density l β < 4 * density (2 * l) β → ∀ᶠ j : ℕ in atTop, lam * swaps l β (2 ^ j) (2 ^ j) < swaps (2 * l) β (2 ^ (j + 1)) (2 ^ (j + 1))) ∧
      (4 * density (2 * l) β < lam * density l β → ∀ᶠ j : ℕ in atTop, swaps (2 * l) β (2 ^ (j + 1)) (2 ^ (j + 1)) < lam * swaps l β (2 ^ j) (2 ^ j)) := by
  have hi2 : 2 ≤ 2 ^ i := by calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
  have hp : ∀ᶠ j : ℕ in atTop, 0 < swaps l β (2 ^ j) (2 ^ j) := (eventually_ge_atTop 1).mono fun j hj => by
    have hj2 : 2 ≤ 2 ^ j := by calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    exact swaps_pos hβ (by omega) ((h.box hβ hi2 (s := 1) (by norm_num)).pos _ _ hj2 hj2) ((h.box hβ hi2 (s := -1) (by norm_num)).pos _ _ hj2 hj2)
  have hd := density_pos hβ hi h
  have T := full_step hβ hi h hi' h'
  constructor
  · intro hl
    filter_upwards [hp, T.eventually (lt_mem_nhds ((lt_div_iff₀ hd).2 hl))] with j h1 h2
    exact (lt_div_iff₀ h1).1 h2
  · intro hl
    filter_upwards [hp, T.eventually (gt_mem_nhds ((div_lt_iff₀ hd).2 hl))] with j h1 h2
    exact (div_lt_iff₀ h1).1 h2

end RH.SwapGrowth

end

#print axioms RH.SwapGrowth.num_four
#print axioms RH.SwapGrowth.swaps_eq_artanh
#print axioms RH.SwapGrowth.swaps_floor
#print axioms RH.SwapGrowth.quadruple
#print axioms RH.SwapGrowth.pass_both
#print axioms RH.SwapGrowth.long_doubling
#print axioms RH.SwapGrowth.long_gain
#print axioms RH.SwapGrowth.density_close
#print axioms RH.SwapGrowth.density_pos
#print axioms RH.SwapGrowth.full_step
#print axioms RH.SwapGrowth.thickness_decides
