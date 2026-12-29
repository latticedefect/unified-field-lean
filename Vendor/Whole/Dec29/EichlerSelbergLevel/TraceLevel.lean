import Vendor.Whole.Dec29.EichlerSelberg.TraceSide

/-!
# Property (C) at every level: the trace of `T̃_n` on `V_w`

Popa–Zagier's `T̃` (`RH.EichlerSelberg.Tt`) at determinant `n`. Everything in `RH.EichlerSelberg.TraceSide` except the
hyperbolic part already holds for every `n > 0`: `Φ_Tt` (the conjugate differences cancel), `Φ_E` (the elliptic part is
`24 Σ_{t² < 4n} h_w(t, n) H(4n − t²)`). Here the split hyperbolic part at det `n`:

* `Hr_support_level`: `H` at det `n` is supported on `(a b; 0 d)`, `ad = n`, `0 ≤ b ≤ d − a`;
* `Φ_H_level`: `Σ_{det M = n} H(M) h_w(tr M, n) = 12 Σ_{ad = n, a < d} (d^{w+1} − a^{w+1}) + 2(w + 1) [n = a²] a^w`
  (weights `12` inside, `6` at `b = 0` and `b = d − a`, `2` for the scalar matrix);
* **`trace_V_level`**: `tr(T̃_n | V_w) = 24(−Σ_t h_w(t, n) H(4n − t²) + Σ_{a<d}(d^{w+1} − a^{w+1})) + 4(w + 1)[n = a²] a^w`;
* **`trace_W_level`**: the same on the period polynomials `W_w` (`trace_W_eq_trace_V`, even `w ≥ 2`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerSelbergLevel

open RH.EichlerSelberg Polynomial Mat RH.LefschetzTau

/-- `Σ_{ad = n, a < d} (d^{w+1} − a^{w+1})`. -/
def hypC (w n : ℕ) : ℂ := ∑ a ∈ n.divisors.filter (fun a => a < n / a), (((n / a : ℕ) : ℂ) ^ (w + 1) - (a : ℂ) ^ (w + 1))

/-- `[n = a²] a^w`, as a sum over the divisors `a` with `a · a = n`. -/
def sqC (w n : ℕ) : ℂ := ∑ a ∈ n.divisors.filter (fun a => a * a = n), (a : ℂ) ^ w

/-- **The support of `H` at determinant `n`**: `(a b; 0 d)` with `ad = n`, `a ≤ d`, `0 ≤ b ≤ d − a`. -/
theorem Hr_support_level {n : ℕ} {M : Mat} (hd : M.det = n) (hH : Hr M ≠ 0) :
    ∃ a b : ℕ, a ∈ n.divisors ∧ a ≤ n / a ∧ b ≤ n / a - a ∧ M = ⟨a, b, 0, ((n / a : ℕ) : ℤ)⟩ := by
  obtain ⟨a, b, c, d⟩ := M
  simp only [Mat.det] at hd
  simp only [Hr] at hH
  split_ifs at hH with h1 h2 h3 h4 <;> try exact absurd rfl hH
  subst h1
  simp only [mul_zero, sub_zero] at hd
  have hb0 : 0 ≤ b := by omega
  have had : a ≤ d := by omega
  have hd0 : 0 < d := by omega
  have hn0 : n ≠ 0 := by
    intro h; rw [h] at hd; push_cast at hd
    have : 0 < a * d := mul_pos h2 hd0
    omega
  have hmul : n = d.toNat * a.toNat := by
    have : ((d.toNat * a.toNat : ℕ) : ℤ) = a * d := by
      push_cast; rw [Int.toNat_of_nonneg h2.le, Int.toNat_of_nonneg hd0.le]; ring
    exact_mod_cast (hd.symm.trans this.symm)
  have hq : n / a.toNat = d.toNat := Nat.div_eq_of_eq_mul_left (by omega) hmul
  have ha' : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg h2.le
  have hd' : ((d.toNat : ℕ) : ℤ) = d := Int.toNat_of_nonneg hd0.le
  have hb' : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb0
  refine ⟨a.toNat, b.toNat, Nat.mem_divisors.2 ⟨⟨d.toNat, by rw [hmul]; ring⟩, hn0⟩, by omega, by omega, ?_⟩
  rw [hq, ha', hd', hb']

/-- `Σ_{b ≤ d − a} wNest(a − d, −b, 0)`: `12(d − a)` for `a < d`. -/
theorem sum_wNest_lt {a d : ℕ} (h : a < d) :
    ∑ b ∈ Finset.range (d - a + 1), wNest ((a : ℤ) - d) (-(b : ℤ)) 0 = 12 * ((d : ℤ) - a) := by
  have h2 := sum_wNest_hyp (d - a + 1) (by omega)
  have e : (1 : ℤ) - ((d - a + 1 : ℕ) : ℤ) = (a : ℤ) - d := by push_cast [Nat.cast_sub h.le]; ring
  rw [e] at h2
  rw [h2]; push_cast [Nat.cast_sub h.le]; ring

/-- The value of `H` at `(a b; 0 d)`, `0 ≤ b ≤ d − a`. -/
theorem Hr_val {a b d : ℕ} (ha : 0 < a) (hb : b ≤ d - a) (had : a ≤ d) :
    Hr ⟨a, b, 0, d⟩ = wNest ((a : ℤ) - d) (-(b : ℤ)) 0 := by
  simp only [Hr]
  rw [if_pos trivial, if_pos (by exact_mod_cast ha), if_pos (by omega), if_pos (by omega)]

/-- `(d − a) h_w(a + d, ad) = d^{w+1} − a^{w+1}`. -/
theorem hyp_value_level (w a d : ℕ) :
    ((d : ℂ) - a) * (symTrace w ((a : ℤ) + d) ((a * d : ℕ) : ℤ) : ℂ) = (d : ℂ) ^ (w + 1) - (a : ℂ) ^ (w + 1) := by
  rw [symTrace_cast ((a : ℤ) + d) ((a * d : ℕ) : ℤ) (d : ℂ) (a : ℂ) (by push_cast; ring) (by push_cast; ring) w]
  rw [mul_comm, Finset.sum_mul]
  have : ∀ i ∈ Finset.range (w + 1), (d : ℂ) ^ i * (a : ℂ) ^ (w - i) * ((d : ℂ) - a) =
      ((d : ℂ) ^ (i + 1) * (a : ℂ) ^ (w - i)) - (d : ℂ) ^ i * (a : ℂ) ^ (w - i + 1) := by
    intro i _; ring
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib]
  -- telescoping
  have key : ∀ k : ℕ, ∀ v : ℕ, k ≤ v + 1 →
      ∑ i ∈ Finset.range k, ((d : ℂ) ^ (i + 1) * (a : ℂ) ^ (v - i) - (d : ℂ) ^ i * (a : ℂ) ^ (v - i + 1)) =
        (d : ℂ) ^ k * (a : ℂ) ^ (v + 1 - k) - (a : ℂ) ^ (v + 1) := by
    intro k
    induction k with
    | zero => intro v _; simp
    | succ k ih =>
      intro v hk
      rw [Finset.sum_range_succ, ih v (by omega)]
      rw [show v - k + 1 = v + 1 - k by omega, show v + 1 - (k + 1) = v - k by omega]
      ring
  rw [← Finset.sum_sub_distrib, key (w + 1) w le_rfl]
  simp

/-- `h_w(2a, a²) = (w + 1) a^w`. -/
theorem scalar_value (w a : ℕ) :
    (symTrace w ((a : ℤ) + a) ((a * a : ℕ) : ℤ) : ℂ) = ((w : ℂ) + 1) * (a : ℂ) ^ w := by
  rw [symTrace_cast ((a : ℤ) + a) ((a * a : ℕ) : ℤ) (a : ℂ) (a : ℂ) (by push_cast; ring) (by push_cast; ring) w]
  have : ∀ i ∈ Finset.range (w + 1), (a : ℂ) ^ i * (a : ℂ) ^ (w - i) = (a : ℂ) ^ w := by
    intro i hi
    rw [← pow_add]; congr 1; have := Finset.mem_range.1 hi; omega
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

/-- **The hyperbolic part at level `n`**:
`Σ_{det M = n} H(M) h_w(tr M, n) = 12 Σ_{ad = n, a < d}(d^{w+1} − a^{w+1}) + 2(w + 1)[n = a²] a^w`. -/
theorem Φ_H_level (w n : ℕ) :
    Φ w n Hr = 12 * hypC w n + 2 * ((w : ℂ) + 1) * sqC w n := by
  set S : Finset (Σ _ : ℕ, ℕ) := (n.divisors.filter fun a => a ≤ n / a).sigma fun a => Finset.range (n / a - a + 1)
    with hS
  set f : (Σ _ : ℕ, ℕ) → Mat := fun x => ⟨x.1, x.2, 0, ((n / x.1 : ℕ) : ℤ)⟩ with hf
  have hinj : Set.InjOn f (S : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
    simp only [hf, Mat.mk.injEq, Nat.cast_inj] at h
    obtain ⟨h1, h2, -, -⟩ := h
    subst h1; subst h2; rfl
  unfold Φ
  rw [finsum_eq_sum_of_support_subset _ (s := S.image f) (fun M hM => by
      have := support_Φ_subset w n Hr hM
      obtain ⟨a, b, ha, hle, hb, rfl⟩ := Hr_support_level this.1 this.2
      exact Finset.mem_image.2 ⟨⟨a, b⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨ha, hle⟩,
        Finset.mem_range.2 (by show b < n / a - a + 1; omega)⟩, rfl⟩),
    Finset.sum_image hinj, hS, Finset.sum_sigma]
  -- the value at `(a b; 0 d)`
  have hval : ∀ a ∈ n.divisors.filter (fun a => a ≤ n / a), ∀ b ∈ Finset.range (n / a - a + 1),
      (if (f ⟨a, b⟩).det = (n : ℤ) then ((Hr (f ⟨a, b⟩) : ℤ) : ℂ) * (symTrace w (f ⟨a, b⟩).tr n : ℂ) else 0) =
        ((wNest ((a : ℤ) - (n / a : ℕ)) (-(b : ℤ)) 0 : ℤ) : ℂ) *
          (symTrace w ((a : ℤ) + (n / a : ℕ)) ((a * (n / a) : ℕ) : ℤ) : ℂ) := by
    intro a ha b hb
    obtain ⟨ha, hle⟩ := Finset.mem_filter.1 ha
    have hb' := Finset.mem_range.1 hb
    have ha0 : 0 < a := Nat.pos_of_mem_divisors ha
    have hmul : a * (n / a) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
    have hdet : (f ⟨a, b⟩).det = (n : ℤ) := by
      simp only [hf, Mat.det]; push_cast; rw [mul_zero, sub_zero]; exact_mod_cast hmul
    rw [if_pos hdet]
    simp only [hf]
    rw [Hr_val ha0 (by omega) hle]
    simp only [Mat.tr, hmul]
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl (hval a ha)]
  simp only [← Finset.sum_mul]
  -- split `a ≤ d` into `a < d` and `a = d`
  have hsplit : n.divisors.filter (fun a => a ≤ n / a) =
      n.divisors.filter (fun a => a < n / a) ∪ n.divisors.filter (fun a => a * a = n) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨ha, hle⟩
      rcases lt_or_eq_of_le hle with h | h
      · exact Or.inl ⟨ha, h⟩
      · refine Or.inr ⟨ha, ?_⟩
        calc a * a = a * (n / a) := by rw [← h]
          _ = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
    · rintro (⟨ha, h⟩ | ⟨ha, h⟩)
      · exact ⟨ha, h.le⟩
      · refine ⟨ha, ?_⟩
        have ha0 : 0 < a := Nat.pos_of_mem_divisors ha
        rw [← h, Nat.mul_div_cancel _ ha0]
  have hdisj : Disjoint (n.divisors.filter (fun a => a < n / a)) (n.divisors.filter (fun a => a * a = n)) := by
    rw [Finset.disjoint_filter]
    intro a ha h1 h2
    have ha0 : 0 < a := Nat.pos_of_mem_divisors ha
    rw [← h2, Nat.mul_div_cancel _ ha0] at h1
    exact lt_irrefl _ h1
  rw [hsplit, Finset.sum_union hdisj]
  unfold hypC sqC
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨ha, hlt⟩ := Finset.mem_filter.1 ha
    rw [← Int.cast_sum, sum_wNest_lt hlt, ← hyp_value_level w a (n / a)]
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    ring
  · refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨ha, hsq⟩ := Finset.mem_filter.1 ha
    have ha0 : 0 < a := Nat.pos_of_mem_divisors ha
    have hq : n / a = a := by rw [← hsq, Nat.mul_div_cancel _ ha0]
    rw [hq, Nat.sub_self, zero_add, Finset.sum_range_one]
    simp only [Nat.cast_zero, neg_zero, sub_self]
    rw [show wNest 0 0 0 = 2 by decide, scalar_value]
    push_cast; ring

/-- **Property (C) at level `n`**: `tr(T̃_n | V_w) = 24(−Σ_t h_w(t, n) H(4n − t²) + Σ_{ad=n, a<d}(d^{w+1} − a^{w+1}))
+ 4(w + 1)[n = a²] a^w` (`T̃` times `24`), for every `n > 0` and even `w`. -/
theorem trace_V_level (w : ℕ) (hw : Even w) {n : ℕ} (hn : 0 < n) :
    LinearMap.trace ℂ _ (hk w n Tt) =
      24 * (-((RH.WeilES.weightedClassSum n w : ℚ) : ℂ) + hypC w n) + 4 * ((w : ℂ) + 1) * sqC w n := by
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  rw [trace_hk w hn0.ne' (finAt_Tt hn0), Φ_Tt w hw hn0, Φ_E w hw n hn,
    Φ_sym w hw (finAt_of_boxed bound_H hn0), Φ_H_level w n]
  ring

/-- **The trace of `T̃_n` on the period polynomials `W_w`**, every `n > 0`, even `w ≥ 2`. -/
theorem trace_W_level (w : ℕ) (hw : Even w) (hw0 : w ≠ 0) {n : ℕ} (hn : 0 < n) :
    LinearMap.trace ℂ (Asub w ⊓ Bsub w : Submodule ℂ (degreeLT ℂ (w + 1)))
      ((hk w n Tt).restrict (mapsTo_inf (maps_A_B w (by exact_mod_cast hn.ne') hw (by exact_mod_cast hn))
        (maps_B_A w (by exact_mod_cast hn.ne') hw (by exact_mod_cast hn)))) =
      24 * (-((RH.WeilES.weightedClassSum n w : ℚ) : ℂ) + hypC w n) + 4 * ((w : ℂ) + 1) * sqC w n := by
  rw [← trace_W_eq_trace_V w (by exact_mod_cast hn.ne') hw hw0 (by exact_mod_cast hn), trace_V_level w hw hn]

end RH.EichlerSelbergLevel
