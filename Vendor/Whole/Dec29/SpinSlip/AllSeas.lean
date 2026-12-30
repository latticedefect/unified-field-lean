import Vendor.Whole.Dec29.SpinSlip.SeaValue

/-!
# All the seas: the bound with every charged particle in it, and why a count cannot give `α` at rest

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29, on all the `α` work). The theorems are proved mathematics. No value of `α` is derived.

Tom, 2026-12-29: "I want to know all the 3": the three ideas for light's strength at the cut. This is the third, "All the seas".

**What the tree had**, used here by name: the electron's sea, its share `restShift` in closed form (`restShift_closed`), `running_proved`, `sea_bound`, `no_value_follows`.

**What goes in now.** Any number of seas, the `i`-th with the mass `m i` and the weight `w i`, the square of its charge times its colours: `1` for a lepton, `4/3` for a quark of charge `2/3`, `1/3` for one of `−1/3`. To one loop their answers to a weak field add (`seas`).
* **`seas_rest`**: at rest `1/α` is the strength without the seas and the sum of their shares. **`seas_run`**: the running is the sum of the tree's.
* **`share_scale`**, **`lighter_more`**: a share depends on the cut over the mass alone, so a lighter particle has the larger one.
* **`seas_bound`**: if light without the seas has no negative energy, `1/α` at rest is at least the sum of the shares. Every new sea makes it sharper (`more_seas`).
* **`seas_count`**: read the other way it bounds the seas: `N` of them, none heavier than `M` and none with a weight under `w₀`, need `N w₀ restShift M P ≤ 1/α`.
* **`mass_counts`**: put a sea of mass `M` in place of one of mass `m`, with the same light at short distances: `1/α` at rest falls by `(2/3π) log(M/m)` as the cut is taken away.
* **`seas_every`**: every value at rest is still allowed.

**In numbers, outside Lean.** Pairs up to Planck's energy: electron `10.8`, muon `9.6`, tau `9.0`, together `29.4`; the quarks with their colours about `45`, their masses in the seas not well defined; all about `74`. The W is left out: it answers the other way, and is no Dirac sea. So `α ≤ 1/74`, and the measured `1/137.04` keeps it. The bound is short by `63`,
and that is what light must have without the seas.
* Of seas like the electron's no more than `12` would fit under the measured `137.04`.
* With a muon twice as heavy, and nothing else changed at Planck's scale, `1/α` at rest would be `136.89`.

**What it teaches.** The seas sharpen the bound and select nothing. And `mass_counts` says what kind of number `137.036` is: it has the mass of every charged particle in it. A count of cells or primes that gives `137.036` and does not know the muon's mass cannot be its reason. What a reason has to give is the strength at the short end.

**Put in:** the masses and the charges; that the seas' answers add; no negative energy without the seas, for the bound.

**Triviality check.** The sum of what is proved for one. `mass_counts` is the difference of two logarithms, and is the content.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinSlip

open Real Set MeasureTheory Filter Topology RH.RunningElectron

variable {ι : Type*} [Fintype ι] {w m : ι → ℝ}

/-- `1/α` as the field with the wave vector `q` sees it, with all the seas: the strength `b` without them, and what each answers. -/
def seas (w m : ι → ℝ) (b P q : ℝ) : ℝ := b + ∑ i, w i * seen 0 (m i) P q

/-- The seas' share at rest. -/
def seasShare (w m : ι → ℝ) (P : ℝ) : ℝ := ∑ i, w i * restShift (m i) P

/-- **At rest.** -/
theorem seas_rest (hm : ∀ i, 0 < m i) {P : ℝ} (hP : 0 ≤ P) (b : ℝ) : Tendsto (seas w m b P) (𝓝[≠] 0) (𝓝 (b + seasShare w m P)) := by
  have h := (tendsto_finset_sum Finset.univ fun i _ => (seen_rest (hm i) hP 0).const_mul (w i)).const_add b
  simp only [zero_add] at h
  exact h

/-- **The running is the sum of the tree's**: the value at rest held at `a`, a wave vector `q`, and the cut taken away. -/
theorem seas_run (hm : ∀ i, 0 < m i) {q : ℝ} (hq : 0 < q) (a : ℝ) :
    Tendsto (fun P => seas w m (a - seasShare w m P) P q) atTop (𝓝 (a - ∑ i, w i * (2 / π * loop (arsinh (q / (2 * m i)))))) := by
  have h1 : ∀ i, Tendsto (fun P => seen 0 (m i) P q - restShift (m i) P) atTop (𝓝 (-(2 / π * loop (arsinh (q / (2 * m i)))))) := fun i => by
    have hmi := hm i
    have hη : 0 < 2 * arsinh (q / (2 * m i)) := mul_pos two_pos (arsinh_pos_iff.2 (by positivity))
    have h := (running_proved hmi 0 hη).2
    rw [invAlpha, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), sinh_arsinh, zero_sub, mul_div_cancel₀ _ (by positivity)] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with P hP
    rw [seen_eq hmi hP hq.ne', seen_eq hmi hP hq.ne']; ring
  have h2 := (tendsto_finset_sum Finset.univ fun i _ => (h1 i).const_mul (w i)).const_add a
  have e : a + ∑ i, w i * -(2 / π * loop (arsinh (q / (2 * m i)))) = a - ∑ i, w i * (2 / π * loop (arsinh (q / (2 * m i)))) := by
    simp only [mul_neg, Finset.sum_neg_distrib]; ring
  rw [e] at h2
  refine h2.congr fun P => ?_
  simp only [seas, seasShare, mul_sub, Finset.sum_sub_distrib]; ring

/-! ## The shares -/

/-- **A share depends on the cut over the mass alone.** -/
theorem share_scale {m : ℝ} (hm : 0 < m) (P : ℝ) : restShift m P = restShift 1 (P / m) := by
  have e : quick m P = quick 1 (P / m) := by
    have h : en m P = m * en 1 (P / m) := by
      rw [en, en, show m ^ 2 + P ^ 2 = m ^ 2 * (1 ^ 2 + (P / m) ^ 2) by field_simp, sqrt_mul (sq_nonneg m), sqrt_sq hm.le]
    have := (en_pos one_pos (P / m)).ne'
    rw [quick, quick, h]; field_simp
  rw [restShift_closed hm, restShift_closed one_pos, e, div_one]

/-- **A lighter particle has the larger share.** -/
theorem lighter_more {m M : ℝ} (hm : 0 < m) (h : m < M) {P : ℝ} (hP : 0 < P) : restShift M P < restShift m P := by
  have hM := hm.trans h
  rw [share_scale hm, share_scale hM]
  exact restShift_mono one_pos (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity)) (div_lt_div_of_pos_left hP hm h)

theorem share_pos {m : ℝ} (hm : 0 < m) {P : ℝ} (hP : 0 < P) : 0 < restShift m P := by
  rw [← restShift_zero m]; exact restShift_mono hm (mem_Ici.2 le_rfl) (mem_Ici.2 hP.le) hP

/-! ## The bound -/

/-- `1/α` at rest is `a`, with the strength `b` without the seas at the cut `P`. -/
def RestIs (w m : ι → ℝ) (b P a : ℝ) : Prop := Tendsto (seas w m b P) (𝓝[≠] 0) (𝓝 a)

theorem restIs_iff (hm : ∀ i, 0 < m i) {P : ℝ} (hP : 0 ≤ P) {a b : ℝ} : RestIs w m b P a ↔ a = b + seasShare w m P :=
  ⟨fun h => tendsto_nhds_unique h (seas_rest hm hP b), fun h => h ▸ seas_rest hm hP b⟩

/-- **The bound with all the seas.** -/
theorem seas_bound (hm : ∀ i, 0 < m i) {P : ℝ} (hP : 0 ≤ P) {a b : ℝ} (h : RestIs w m b P a) (hb : 0 ≤ b) : seasShare w m P ≤ a := by
  rw [(restIs_iff hm hP).1 h]; linarith

/-- **Every sea makes it sharper**: any part of the seas has at most the share of all, and less if a sea with weight is left out. -/
theorem more_seas (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, 0 < m i) {P : ℝ} (hP : 0 < P) (S : Finset ι) :
    ∑ i ∈ S, w i * restShift (m i) P ≤ seasShare w m P ∧ ((∃ i ∉ S, 0 < w i) → ∑ i ∈ S, w i * restShift (m i) P < seasShare w m P) := by
  have h0 : ∀ i, 0 ≤ w i * restShift (m i) P := fun i => mul_nonneg (hw i) (share_pos (hm i) hP).le
  refine ⟨Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ => h0 i, ?_⟩
  rintro ⟨i, hi, hwi⟩
  exact Finset.sum_lt_sum_of_subset (Finset.subset_univ S) (Finset.mem_univ i) hi (mul_pos hwi (share_pos (hm i) hP)) fun j _ _ => h0 j

/-- **How many seas there can be**: with `1/α = a` at rest, and no negative energy without them. -/
theorem seas_count (hm : ∀ i, 0 < m i) {P : ℝ} (hP : 0 < P) {a b : ℝ} (h : RestIs w m b P a) (hb : 0 ≤ b) {w₀ M : ℝ} (h0 : 0 < w₀) (hw : ∀ i, w₀ ≤ w i) (hM : ∀ i, m i ≤ M) :
    Fintype.card ι * (w₀ * restShift M P) ≤ a := by
  refine le_trans ?_ (seas_bound hm hP.le h hb)
  have h1 : ∀ i ∈ Finset.univ, w₀ * restShift M P ≤ w i * restShift (m i) P := fun i _ => by
    have hs : restShift M P ≤ restShift (m i) P := by
      rcases (hM i).eq_or_lt with e | e
      · rw [e]
      · exact (lighter_more (hm i) e hP).le
    exact mul_le_mul (hw i) hs (share_pos ((hm i).trans_le (hM i)) hP).le (h0.le.trans (hw i))
  have h2 := Finset.card_nsmul_le_sum Finset.univ (fun i => w i * restShift (m i) P) _ h1
  rwa [nsmul_eq_mul] at h2

/-! ## The masses count -/

theorem arsinh_log {m : ℝ} (hm : 0 < m) : Tendsto (fun P => arsinh (P / m) - log P) atTop (𝓝 (log (2 / m))) := by
  have h1 : Tendsto (fun P : ℝ => 1 / m + √((1 / P) ^ 2 + (1 / m) ^ 2)) atTop (𝓝 (2 / m)) := by
    have h := ((((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).pow 2).add_const ((1 / m) ^ 2)).sqrt.const_add (1 / m)
    rw [zero_pow two_ne_zero, zero_add, sqrt_sq (by positivity)] at h
    rw [show 2 / m = 1 / m + 1 / m by ring]; exact h
  refine (h1.log (by positivity)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with P hP
  have e : P / m + √(1 + (P / m) ^ 2) = P * (1 / m + √((1 / P) ^ 2 + (1 / m) ^ 2)) := by
    rw [show 1 + (P / m) ^ 2 = P ^ 2 * ((1 / P) ^ 2 + (1 / m) ^ 2) by field_simp, sqrt_mul (sq_nonneg P), sqrt_sq hP.le]; ring
  rw [arsinh, e, log_mul hP.ne' (by positivity)]; ring

/-- **The value at rest has every mass in it**: a sea of mass `M` in place of one of mass `m`, all else at short distances the same, changes `1/α` at rest by `(2/3π) log(M/m)`. -/
theorem mass_counts {m M : ℝ} (hm : 0 < m) (hM : 0 < M) : Tendsto (fun P => restShift m P - restShift M P) atTop (𝓝 (2 / (3 * π) * log (M / m))) := by
  have hq : ∀ {μ : ℝ}, 0 < μ → Tendsto (fun P => 2 / (3 * π) * quick μ P - quick μ P ^ 3 / (9 * π)) atTop (𝓝 (2 / (3 * π) * 1 - 1 ^ 3 / (9 * π))) := fun h =>
    ((quick_top h).const_mul _).sub (((quick_top h).pow 3).div_const _)
  have h := (((arsinh_log hm).sub (arsinh_log hM)).const_mul (2 / (3 * π))).sub ((hq hm).sub (hq hM))
  have e : 2 / (3 * π) * (log (2 / m) - log (2 / M)) - (2 / (3 * π) * 1 - 1 ^ 3 / (9 * π) - (2 / (3 * π) * 1 - 1 ^ 3 / (9 * π))) = 2 / (3 * π) * log (M / m) := by
    rw [log_div two_ne_zero hm.ne', log_div two_ne_zero hM.ne', log_div hM.ne' hm.ne']; ring
  rw [e] at h
  refine h.congr fun P => ?_
  rw [restShift_closed hm, restShift_closed hM]; ring

/-- So two worlds with the same light at short distances and one mass different have different values at rest: past some cut, whatever the rest of the seas. -/
theorem masses_differ {m M : ℝ} (hm : 0 < m) (h : m < M) : 0 < 2 / (3 * π) * log (M / m) ∧ ∀ P, 0 < P → ∀ b, b + restShift M P ≠ b + restShift m P :=
  ⟨mul_pos (by positivity) (log_pos ((one_lt_div hm).2 h)), fun P hP b e => (lighter_more hm h hP).ne (add_left_cancel e)⟩

/-- **Every value at rest is still allowed**, so the seas select none. -/
theorem seas_every (hm : ∀ i, 0 < m i) {P : ℝ} (hP : 0 ≤ P) : (∀ a, ∃ b, RestIs w m b P a) ∧ ¬∃ a₀, ∀ b a, RestIs w m b P a → a = a₀ := by
  have h1 : ∀ a, RestIs w m (a - seasShare w m P) P a := fun a => (restIs_iff hm hP).2 (by ring)
  refine ⟨fun a => ⟨_, h1 a⟩, ?_⟩
  rintro ⟨a₀, h⟩
  have := h _ _ (h1 (a₀ + 1)); linarith

end RH.SpinSlip

end
