import Vendor.Whole.Dec31.FamilyCoupling.Signs

/-!
# The matter roots and the moves of the gauge roots

* `Matter x`: the 81 roots of `(27, 3)`, three families of 27 (`fam a`), of which `Generations.lean` shows that each holds a generation. `Gauge r`: the roots of the group that keeps them, `neutral` (`E₆`) and `colourA2` (the `SU(3)` that counts families).
* `val`: a gauge root has with a matter root the inner product `−1, 0, 1`. **`step`**: at `−1`, and only there (`step_iff`), it moves the matter root to another.
* **`top_first`**, **`top_second`**: a matter root that no simple gauge root raises is `x₀`; one that together with `x₀` can be completed, and that no simple root at right angles to `x₀` raises, is `y₀`. No list of 81 is made: the simple roots order the coordinates.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FamilyCoupling

open Finset RH.GluedGenus RH.ThesisCh8

/-- The family of a matter root: which of the first three coordinates is the large one. -/
def fam (a : Fin 3) (x : V8) : Prop :=
  (![x 0 = x 1 + 2 ∧ x 0 = x 2 + 2, x 1 = x 0 + 2 ∧ x 1 = x 2 + 2, x 2 = x 0 + 2 ∧ x 2 = x 1 + 2] : Fin 3 → Prop) a

/-- The 81 matter roots `(27, 3)`. -/
def Matter (x : V8) : Prop := x ∈ e8RootsDbl ∧ ∃ a, fam a x

/-- The roots of `E₆` and of the `SU(3)` of the families. -/
def Gauge (r : V8) : Prop := r ∈ neutral ∨ r ∈ colourA2

theorem matter_cases {x : V8} (h : Matter x) : (x 0 = x 1 + 2 ∧ x 0 = x 2 + 2) ∨ (x 1 = x 0 + 2 ∧ x 1 = x 2 + 2) ∨ (x 2 = x 0 + 2 ∧ x 2 = x 1 + 2) := by
  obtain ⟨a, ha⟩ := h.2
  fin_cases a
  · exact Or.inl ha
  · exact Or.inr (Or.inl ha)
  · exact Or.inr (Or.inr ha)

theorem matter_of {x : V8} (h : x ∈ e8RootsDbl) (c : (x 0 = x 1 + 2 ∧ x 0 = x 2 + 2) ∨ (x 1 = x 0 + 2 ∧ x 1 = x 2 + 2) ∨ (x 2 = x 0 + 2 ∧ x 2 = x 1 + 2)) : Matter x := by
  rcases c with c | c | c
  · exact ⟨h, 0, c⟩
  · exact ⟨h, 1, c⟩
  · exact ⟨h, 2, c⟩

theorem Matter.lat {x : V8} (h : Matter x) : Lat x := ((root_iff x).1 h.1).1
theorem Matter.norm {x : V8} (h : Matter x) : ip x x = 8 := ((root_iff x).1 h.1).2
theorem Gauge.root {r : V8} (h : Gauge r) : r ∈ e8RootsDbl := by rcases h with h | h <;> exact (mem_filter.1 h).1
theorem Gauge.lat {r : V8} (h : Gauge r) : Lat r := ((root_iff r).1 h.root).1
theorem Gauge.norm {r : V8} (h : Gauge r) : ip r r = 8 := ((root_iff r).1 h.root).2

theorem Gauge.neg {r : V8} (h : Gauge r) : Gauge (-r) := by
  have k : -r ∈ e8RootsDbl := (root_iff _).2 ⟨lat_neg h.lat, by rw [ip_neg_left, ip_neg_right, neg_neg, h.norm]⟩
  rcases h with h | h
  · refine Or.inl (mem_filter.2 ⟨k, ?_⟩); have := (mem_filter.1 h).2; simp only [Pi.neg_apply]; omega
  · refine Or.inr (mem_filter.2 ⟨k, ?_⟩); have := (mem_filter.1 h).2; simp only [Pi.neg_apply]; omega

theorem eq_of_ip {x y : V8} (hx : ip x x = 8) (hy : ip y y = 8) (h : ip x y = 8) : x = y := by
  have e : ∑ i, (x i - y i) ^ 2 = 0 := by
    have : ∑ i, (x i - y i) ^ 2 = ip x x - 2 * ip x y + ip y y := by
      simp only [ip, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [this, hx, hy, h]; norm_num
  funext i
  have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i - y i)).1 e i (mem_univ i)
  have := pow_eq_zero_iff (two_ne_zero) |>.1 this
  omega

/-- A gauge root is not a matter root. -/
theorem gauge_not_matter {r x : V8} (hr : Gauge r) (hx : Matter x) : r ≠ x := by
  rintro rfl
  have c := matter_cases hx
  rcases hr with h | h <;> have := (mem_filter.1 h).2 <;> omega

/-- A gauge root and a matter root meet at `60°`, `90°` or `120°`. -/
theorem val {r x : V8} (hr : Gauge r) (hx : Matter x) : ip r x = -4 ∨ ip r x = 0 ∨ ip r x = 4 := by
  have h := e8_inner_values_vendored r hr.root x hx.1
  have p : ip r x ≠ 8 := fun e => gauge_not_matter hr hx (eq_of_ip hr.norm hx.norm e)
  have m : ip r x ≠ -8 := fun e => gauge_not_matter hr.neg hx (eq_of_ip hr.neg.norm hx.norm (by rw [ip_neg_left, e]; norm_num))
  change ip r x ∈ _ at h
  simp only [mem_insert, mem_singleton] at h
  rcases h with h | h | h | h | h
  · exact absurd h p
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact absurd h m

/-- **A gauge root at `120°` moves a matter root to a matter root.** -/
theorem step {r x : V8} (hr : Gauge r) (hx : Matter x) (h : ip r x = -4) : Matter (x + r) := by
  have k : x + r ∈ e8RootsDbl := (root_iff _).2 ⟨lat_add hx.lat hr.lat, by
    rw [ip_add_left, ip_add_right, ip_add_right, hx.norm, hr.norm, ip_comm x r, h]; norm_num⟩
  refine matter_of k ?_
  have c := matter_cases hx
  simp only [Pi.add_apply]
  rcases hr with g | g
  · have := (mem_filter.1 g).2; omega
  · have q := (mem_filter.1 g).2
    have l := ((root_iff r).1 (mem_filter.1 g).1)
    have n := l.2
    have e1 := l.1.1 1; have e2 := l.1.1 2; have e3 := l.1.1 3
    rw [ip_expand] at h n
    obtain ⟨q3, q4, q5, q6, q7, qs⟩ := q
    simp only [q3, q4, q5, q6, q7, zero_mul, mul_zero, add_zero] at h n
    have b : ∀ u v w : ℤ, u * u + v * v + w * w = 8 → u % 2 = 0 → u = -2 ∨ u = 0 ∨ u = 2 := fun u v w s p => by
      have : u ≤ 2 := by nlinarith [mul_self_nonneg v, mul_self_nonneg w]
      have : -2 ≤ u := by nlinarith [mul_self_nonneg v, mul_self_nonneg w]
      omega
    have r0 := b (r 0) (r 1) (r 2) n (by omega)
    have r1 := b (r 1) (r 0) (r 2) (by linarith) (by omega)
    have r2 := b (r 2) (r 0) (r 1) (by linarith) (by omega)
    rcases r0 with a0 | a0 | a0 <;> rcases r1 with a1 | a1 | a1 <;> rcases r2 with a2 | a2 | a2 <;> rw [a0, a1, a2] at h n qs ⊢ <;> omega

theorem step_iff {r x : V8} (hr : Gauge r) (hx : Matter x) : Matter (x + r) ↔ ip r x = -4 := by
  refine ⟨fun h => ?_, step hr hx⟩
  have n := h.norm
  rw [ip_add_left, ip_add_right, ip_add_right, hx.norm, hr.norm, ip_comm x r] at n
  omega

/-- The simple roots of `SU(3) × E₆`. -/
def simple : Fin 8 → V8 := ![![2, -2, 0, 0, 0, 0, 0, 0], ![0, 2, -2, 0, 0, 0, 0, 0], ![0, 0, 0, 2, -2, 0, 0, 0], ![0, 0, 0, 0, 2, -2, 0, 0], ![0, 0, 0, 0, 0, 2, -2, 0], ![0, 0, 0, 0, 0, 0, 2, -2],
  ![0, 0, 0, 0, 0, 0, 2, 2], ![1, 1, 1, -1, -1, -1, -1, 1]]

/-- A lattice vector and its norm, read off its eight entries. -/
theorem root_of {x : V8} (p : ∀ i, x i % 2 = x 0 % 2) (s : (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7) % 4 = 0)
    (n : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5 + x 6 * x 6 + x 7 * x 7 = 8) : x ∈ e8RootsDbl :=
  (root_iff _).2 ⟨⟨p, by rw [Fin.sum_univ_eight]; exact s⟩, by rw [ip_expand]; exact n⟩

theorem simple_root (k : Fin 8) : simple k ∈ e8RootsDbl := by
  fin_cases k <;> exact root_of (by decide) (by decide) (by decide)

theorem gauge_e6 {r : V8} (h : r ∈ e8RootsDbl) (c : r 0 = r 1 ∧ r 1 = r 2) : Gauge r := Or.inl (mem_filter.2 ⟨h, c⟩)

theorem gauge_a2 {r : V8} (h : r ∈ e8RootsDbl) (c : r 3 = 0 ∧ r 4 = 0 ∧ r 5 = 0 ∧ r 6 = 0 ∧ r 7 = 0 ∧ r 0 + r 1 + r 2 = 0) : Gauge r := Or.inr (mem_filter.2 ⟨h, c⟩)

theorem simple_gauge (k : Fin 8) : Gauge (simple k) := by
  fin_cases k
  · exact gauge_a2 (simple_root 0) (by decide)
  · exact gauge_a2 (simple_root 1) (by decide)
  · exact gauge_e6 (simple_root 2) (by decide)
  · exact gauge_e6 (simple_root 3) (by decide)
  · exact gauge_e6 (simple_root 4) (by decide)
  · exact gauge_e6 (simple_root 5) (by decide)
  · exact gauge_e6 (simple_root 6) (by decide)
  · exact gauge_e6 (simple_root 7) (by decide)

/-- The highest matter root, and the highest one that meets it at `120°`. -/
def x₀ : V8 := ![2, 0, 0, 2, 0, 0, 0, 0]
def y₀ : V8 := ![0, 2, 0, -2, 0, 0, 0, 0]

/-- The entries of a root are all `±1`, or all `0, ±2` with their squares. -/
theorem entries {x : V8} (h : x ∈ e8RootsDbl) : (∀ i, x i = 1 ∨ x i = -1) ∨ ∀ i, (x i = 0 ∧ x i * x i = 0) ∨ (x i = 2 ∧ x i * x i = 4) ∨ (x i = -2 ∧ x i * x i = 4) := by
  rcases mem_union.1 h with h | h
  · right; intro i
    have := Fintype.mem_piFinset.1 (mem_filter.1 h).1 i
    simp only [mem_insert, mem_singleton] at this
    rcases this with e | e | e <;> rw [e] <;> norm_num
  · left; intro i
    have := Fintype.mem_piFinset.1 (mem_filter.1 h).1 i
    simp only [mem_insert, mem_singleton] at this
    exact this.symm

theorem simple_ip (x : V8) : ip (simple 0) x = 2 * x 0 - 2 * x 1 ∧ ip (simple 1) x = 2 * x 1 - 2 * x 2 ∧ ip (simple 2) x = 2 * x 3 - 2 * x 4 ∧ ip (simple 3) x = 2 * x 4 - 2 * x 5 ∧ ip (simple 4) x = 2 * x 5 - 2 * x 6 ∧
    ip (simple 5) x = 2 * x 6 - 2 * x 7 ∧ ip (simple 6) x = 2 * x 6 + 2 * x 7 ∧ ip (simple 7) x = x 0 + x 1 + x 2 - x 3 - x 4 - x 5 - x 6 + x 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [ip_expand]
  · show (2 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (0 : ℤ) * x 2 + (0 : ℤ) * x 3 + (0 : ℤ) * x 4 + (0 : ℤ) * x 5 + (0 : ℤ) * x 6 + (0 : ℤ) * x 7 = _; ring
  · show (0 : ℤ) * x 0 + (2 : ℤ) * x 1 + (-2 : ℤ) * x 2 + (0 : ℤ) * x 3 + (0 : ℤ) * x 4 + (0 : ℤ) * x 5 + (0 : ℤ) * x 6 + (0 : ℤ) * x 7 = _; ring
  · show (0 : ℤ) * x 0 + (0 : ℤ) * x 1 + (0 : ℤ) * x 2 + (2 : ℤ) * x 3 + (-2 : ℤ) * x 4 + (0 : ℤ) * x 5 + (0 : ℤ) * x 6 + (0 : ℤ) * x 7 = _; ring
  · show (0 : ℤ) * x 0 + (0 : ℤ) * x 1 + (0 : ℤ) * x 2 + (0 : ℤ) * x 3 + (2 : ℤ) * x 4 + (-2 : ℤ) * x 5 + (0 : ℤ) * x 6 + (0 : ℤ) * x 7 = _; ring
  · show (0 : ℤ) * x 0 + (0 : ℤ) * x 1 + (0 : ℤ) * x 2 + (0 : ℤ) * x 3 + (0 : ℤ) * x 4 + (2 : ℤ) * x 5 + (-2 : ℤ) * x 6 + (0 : ℤ) * x 7 = _; ring
  · show (0 : ℤ) * x 0 + (0 : ℤ) * x 1 + (0 : ℤ) * x 2 + (0 : ℤ) * x 3 + (0 : ℤ) * x 4 + (0 : ℤ) * x 5 + (2 : ℤ) * x 6 + (-2 : ℤ) * x 7 = _; ring
  · show (0 : ℤ) * x 0 + (0 : ℤ) * x 1 + (0 : ℤ) * x 2 + (0 : ℤ) * x 3 + (0 : ℤ) * x 4 + (0 : ℤ) * x 5 + (2 : ℤ) * x 6 + (2 : ℤ) * x 7 = _; ring
  · show (1 : ℤ) * x 0 + (1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (-1 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 7 = _; ring

/-- The arithmetic of `top_first`. -/
theorem top_first_aux {a b c d e f g h : ℤ} (o1 : b ≤ a) (o2 : c ≤ b) (o3 : e ≤ d) (o4 : f ≤ e) (o5 : g ≤ f) (o6 : h ≤ g) (o7 : -h ≤ g) (o8 : d + e + f + g - h ≤ a + b + c)
    (fm : a = b + 2 ∧ a = c + 2 ∨ b = a + 2 ∧ b = c + 2 ∨ c = a + 2 ∧ c = b + 2) (n : a * a + b * b + c * c + d * d + e * e + f * f + g * g + h * h = 8)
    (t : (∀ w ∈ [a, b, c, d, e, f, g, h], w = 1 ∨ w = -1) ∨ ∀ w ∈ [a, b, c, d, e, f, g, h], w = 0 ∨ w = 2 ∨ w = -2) : a = 2 ∧ b = 0 ∧ c = 0 ∧ d = 2 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 := by
  have f1 : b = a - 2 ∧ c = a - 2 := by omega
  obtain ⟨rfl, rfl⟩ := f1
  clear fm o1 o2
  rcases t with t | t
  · exfalso
    have ta := t a (by simp); have tb := t (a - 2) (by simp); have tg := t g (by simp); have th := t h (by simp)
    clear t n
    have : a = 1 := by omega
    subst this
    have : g = 1 := by omega
    omega
  · have ta := t a (by simp); have tb := t (a - 2) (by simp); have td := t d (by simp); have te := t e (by simp); have tf := t f (by simp); have tg := t g (by simp)
    clear t
    have ha : a = 2 := by
      have : a = 2 ∨ a = 0 := by omega
      rcases this with q | q
      · exact q
      · exfalso; clear n; omega
    subst ha
    have hg : g = 0 := by clear n; omega
    subst hg
    have hh : h = 0 := by clear n; omega
    subst hh
    have hf : f = 0 := by clear n; omega
    subst hf
    have he : e = 0 := by clear n; omega
    subst he
    have hd : d = 2 := by
      rcases td with q | q | q
      · subst q; norm_num at n
      · exact q
      · exfalso; clear n; omega
    exact ⟨rfl, by norm_num, by norm_num, hd, rfl, rfl, rfl, rfl⟩

/-- The arithmetic of `top_second`. -/
theorem top_second_aux {a b c d e f g h : ℤ} (o2 : c ≤ b) (o4 : f ≤ e) (o5 : g ≤ f) (o6 : h ≤ g) (o7 : -h ≤ g) (o8 : d + e + f + g - h ≤ a + b + c) (z : a + d = -2)
    (fm : a = b + 2 ∧ a = c + 2 ∨ b = a + 2 ∧ b = c + 2 ∨ c = a + 2 ∧ c = b + 2) (n : a * a + b * b + c * c + d * d + e * e + f * f + g * g + h * h = 8)
    (t : (∀ w ∈ [a, b, c, d, e, f, g, h], w = 1 ∨ w = -1) ∨ ∀ w ∈ [a, b, c, d, e, f, g, h], w = 0 ∨ w = 2 ∨ w = -2) : a = 0 ∧ b = 2 ∧ c = 0 ∧ d = -2 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 := by
  obtain rfl : d = -2 - a := by omega
  rcases t with t | t
  · exfalso
    have ta := t a (by simp); have tb := t b (by simp); have td := t (-2 - a) (by simp); have tg := t g (by simp); have th := t h (by simp)
    clear t n
    have : a = -1 := by omega
    subst this
    have : g = 1 := by omega
    omega
  · have ta := t a (by simp); have tb := t b (by simp); have td := t (-2 - a) (by simp)
    clear t
    have ha : a = 0 := by
      rcases ta with q | q | q
      · exact q
      · exfalso; clear n; omega
      · exfalso; clear n; omega
    subst ha
    have hb : b = 2 ∧ c = 0 := by clear n; omega
    obtain ⟨rfl, rfl⟩ := hb
    have he : e * e = 0 := by nlinarith [mul_self_nonneg e, mul_self_nonneg f, mul_self_nonneg g, mul_self_nonneg h]
    have hf : f * f = 0 := by nlinarith [mul_self_nonneg e, mul_self_nonneg f, mul_self_nonneg g, mul_self_nonneg h]
    have hg : g * g = 0 := by nlinarith [mul_self_nonneg e, mul_self_nonneg f, mul_self_nonneg g, mul_self_nonneg h]
    have hh : h * h = 0 := by nlinarith [mul_self_nonneg e, mul_self_nonneg f, mul_self_nonneg g, mul_self_nonneg h]
    exact ⟨rfl, rfl, rfl, by norm_num, mul_self_eq_zero.1 he, mul_self_eq_zero.1 hf, mul_self_eq_zero.1 hg, mul_self_eq_zero.1 hh⟩

theorem entries' {x : V8} (h : x ∈ e8RootsDbl) : (∀ w ∈ [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7], w = 1 ∨ w = -1) ∨ ∀ w ∈ [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7], w = 0 ∨ w = 2 ∨ w = -2 := by
  rcases entries h with e | e
  · left; intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with r | r | r | r | r | r | r | r <;> rw [r] <;> exact e _
  · right; intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have e' : ∀ i, x i = 0 ∨ x i = 2 ∨ x i = -2 := fun i => by rcases e i with q | q | q <;> simp [q.1]
    rcases hw with r | r | r | r | r | r | r | r <;> rw [r] <;> exact e' _

/-- **A matter root that no simple root raises is `x₀`.** -/
theorem top_first {x : V8} (hx : Matter x) (h : ∀ k, ip (simple k) x ≠ -4) : x = x₀ := by
  have v := fun k => (val (simple_gauge k) hx).resolve_left (h k)
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := simple_ip x
  have v0 := v 0; have v1 := v 1; have v2 := v 2; have v3 := v 3; have v4 := v 4; have v5 := v 5; have v6 := v 6; have v7 := v 7
  rw [s0] at v0; rw [s1] at v1; rw [s2] at v2; rw [s3] at v3; rw [s4] at v4; rw [s5] at v5; rw [s6] at v6; rw [s7] at v7
  have c := matter_cases hx
  have n := hx.norm
  rw [ip_expand] at n
  have goal := top_first_aux (a := x 0) (b := x 1) (c := x 2) (d := x 3) (e := x 4) (f := x 5) (g := x 6) (h := x 7) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c n (entries' hx.1)
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := goal
  funext i; fin_cases i <;> simp [x₀, g0, g1, g2, g3, g4, g5, g6, g7]

/-- **The second one is `y₀`.** -/
theorem top_second {y : V8} (hy : Matter y) (h0 : ip x₀ y = -4) (h : ∀ k, ip (simple k) x₀ = 0 → ip (simple k) y ≠ -4) : y = y₀ := by
  have o : ip (simple 1) x₀ = 0 ∧ ip (simple 3) x₀ = 0 ∧ ip (simple 4) x₀ = 0 ∧ ip (simple 5) x₀ = 0 ∧ ip (simple 6) x₀ = 0 ∧ ip (simple 7) x₀ = 0 := by decide
  have v := fun k (hk : ip (simple k) x₀ = 0) => (val (simple_gauge k) hy).resolve_left (h k hk)
  obtain ⟨-, s1, -, s3, s4, s5, s6, s7⟩ := simple_ip y
  have v1 := v 1 o.1; have v3 := v 3 o.2.1; have v4 := v 4 o.2.2.1; have v5 := v 5 o.2.2.2.1; have v6 := v 6 o.2.2.2.2.1; have v7 := v 7 o.2.2.2.2.2
  rw [s1] at v1; rw [s3] at v3; rw [s4] at v4; rw [s5] at v5; rw [s6] at v6; rw [s7] at v7
  have c := matter_cases hy
  have n := hy.norm
  rw [ip_expand] at n
  have z : 2 * y 0 + 2 * y 3 = -4 := by rw [← h0, ip_expand]; simp [x₀]
  have goal := top_second_aux (a := y 0) (b := y 1) (c := y 2) (d := y 3) (e := y 4) (f := y 5) (g := y 6) (h := y 7) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c n (entries' hy.1)
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := goal
  funext i; fin_cases i <;> simp [y₀, g0, g1, g2, g3, g4, g5, g6, g7]

/-- A height that every simple root raises by 2, and that is at most 44 on roots. -/
def height (x : V8) : ℤ := 5 * x 0 + 4 * x 1 + 3 * x 2 + 4 * x 3 + 3 * x 4 + 2 * x 5 + x 6

theorem height_simple (x : V8) (k : Fin 8) : height (x + simple k) = height x + 2 := by
  have e : height (simple k) = 2 := by revert k; decide
  rw [← e]; simp only [height, Pi.add_apply]; ring

theorem height_le {x : V8} (h : x ∈ e8RootsDbl) : height x ≤ 44 := by
  have b : ∀ i, x i ≤ 2 := fun i => by rcases entries h with e | e <;> have := e i <;> omega
  have := b 0; have := b 1; have := b 2; have := b 3; have := b 4; have := b 5; have := b 6
  unfold height; omega

end RH.FamilyCoupling
