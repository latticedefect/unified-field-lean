import Vendor.Whole.Dec31.MeetIntegers.Orbits

/-!
# The scaling flow on the subgroups of `ℝ`: its closed orbits are the primes

Tom, 2026-12-31: "start on the map between the geometries".

A *point* is a subgroup `x R` of `ℝ`, `x ≠ 0`, `R` a subring of `ℚ` (`IsPoint`). Time `t` multiplies it by `e^t` (`flow`). No prime is mentioned.

* `mem_per`: the periods of `x R` are the logarithms of the positive units of `R`.
* **`closed_iff`**: the orbit of `x R` is closed, with period exactly `ℓ > 0`, if and only if `R = ℤ[1/p]` for a prime `p` and `ℓ = log p`. For `R = ℤ` nothing returns; for two primes in the denominators the periods `log p` and `log q` have no common measure, and the orbit does not close.
* **`lattices`**: so the closed orbits of this flow are an `OrbitSystem`: each has length `log p`, two of the same length are one orbit, and every prime is one. For constantterm/gln's flow the same three statements are the hypothesis; here they are proved.

It is the description of the points of Connes and Consani's scaling site (rank one subgroups of `ℝ`, the orbit `ℝ₊/p^ℤ` of `ℤ[1/p]`), written out by hand. Credit to them for the picture.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers

/-- `c H`. -/
def mulR (c : ℝ) (H : AddSubgroup ℝ) : AddSubgroup ℝ := H.map (AddMonoidHom.mulLeft c)

/-- Time `t` multiplies by `e^t`. -/
def flow (t : ℝ) (H : AddSubgroup ℝ) : AddSubgroup ℝ := mulR (Real.exp t) H

/-- `x R`. -/
def gen (x : ℝ) (R : Subring ℚ) : AddSubgroup ℝ := R.toAddSubgroup.map ((AddMonoidHom.mulLeft x).comp (Rat.castHom ℝ).toAddMonoidHom)

theorem mem_gen {x y : ℝ} {R : Subring ℚ} : y ∈ gen x R ↔ ∃ r ∈ R, x * (r : ℝ) = y := Iff.rfl

theorem mem_mulR {c y : ℝ} {H : AddSubgroup ℝ} : y ∈ mulR c H ↔ ∃ h ∈ H, c * h = y := Iff.rfl

theorem flow_zero (H : AddSubgroup ℝ) : flow 0 H = H := by ext y; simp [flow, mem_mulR]

theorem flow_add (s t : ℝ) (H : AddSubgroup ℝ) : flow (s + t) H = flow s (flow t H) := by
  ext y
  simp only [flow, mem_mulR, exists_exists_and_eq_and, Real.exp_add, mul_assoc]

theorem flow_gen (t x : ℝ) (R : Subring ℚ) : flow t (gen x R) = gen (Real.exp t * x) R := by
  ext y
  simp only [flow, mem_mulR, mem_gen, exists_exists_and_eq_and, mul_assoc]

theorem gen_neg (x : ℝ) (R : Subring ℚ) : gen (-x) R = gen x R := by
  ext y
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨-r, R.neg_mem hr, by show x * ((-r : ℚ) : ℝ) = -x * (r : ℝ); push_cast; ring⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨-r, R.neg_mem hr, by show -x * ((-r : ℚ) : ℝ) = x * (r : ℝ); push_cast; ring⟩

/-- Every point is `e^t R`. -/
theorem gen_eq_flow {x : ℝ} (hx : x ≠ 0) (R : Subring ℚ) : gen x R = flow (Real.log |x|) (gen 1 R) := by
  rw [flow_gen, mul_one, Real.exp_log (abs_pos.2 hx)]
  rcases abs_choice x with h | h <;> rw [h]
  rw [gen_neg]

/-- The periods. -/
def per (H : AddSubgroup ℝ) : AddSubgroup ℝ where
  carrier := {t | flow t H = H}
  zero_mem' := flow_zero H
  add_mem' {s t} hs ht := by
    show flow (s + t) H = H
    rw [flow_add, show flow t H = H from ht]; exact hs
  neg_mem' {t} ht := by
    show flow (-t) H = H
    conv_lhs => rw [← show flow t H = H from ht]
    rw [← flow_add, neg_add_cancel, flow_zero]

theorem mem_per_iff {t : ℝ} {H : AddSubgroup ℝ} : t ∈ per H ↔ flow t H = H := Iff.rfl

theorem flow_neg_flow (s : ℝ) (H : AddSubgroup ℝ) : flow (-s) (flow s H) = H := by rw [← flow_add, neg_add_cancel, flow_zero]

/-- The periods are the same all along the orbit. -/
theorem per_flow (s : ℝ) (H : AddSubgroup ℝ) : per (flow s H) = per H := by
  ext t
  rw [mem_per_iff, mem_per_iff, ← flow_add, add_comm, flow_add]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg (flow (-s)) h
  rwa [flow_neg_flow, flow_neg_flow] at this

/-- **The periods of `x R` are the logarithms of the positive units of `R`.** -/
theorem mem_per {t x : ℝ} (hx : x ≠ 0) {R : Subring ℚ} : t ∈ per (gen x R) ↔ ∃ u : ℚ, u ∈ R ∧ u⁻¹ ∈ R ∧ Real.exp t = u := by
  rw [mem_per_iff, flow_gen]
  constructor
  · intro h
    obtain ⟨u, hu, h1⟩ := mem_gen.1 (h ▸ mem_gen.2 ⟨1, R.one_mem, rfl⟩ : Real.exp t * x * ((1 : ℚ) : ℝ) ∈ gen x R)
    obtain ⟨w, hw, h2⟩ := mem_gen.1 (h.symm ▸ mem_gen.2 ⟨1, R.one_mem, rfl⟩ : x * ((1 : ℚ) : ℝ) ∈ gen (Real.exp t * x) R)
    have e1 : Real.exp t = u := mul_left_cancel₀ hx (by rw [h1]; push_cast; ring)
    have e2 : Real.exp t * (w : ℝ) = 1 := mul_left_cancel₀ hx (by linear_combination h2 + (1 : ℝ) * (by push_cast; ring : x * ((1 : ℚ) : ℝ) = x * 1))
    refine ⟨u, hu, ?_, e1⟩
    have e3 : u * w = 1 := by rw [e1] at e2; exact_mod_cast e2
    rwa [inv_eq_of_mul_eq_one_right e3]
  · rintro ⟨u, hu, hu', e⟩
    have h0 : (u : ℝ) ≠ 0 := e ▸ (Real.exp_pos t).ne'
    ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨u * r, R.mul_mem hu hr, by show x * ((u * r : ℚ) : ℝ) = Real.exp t * x * (r : ℝ); rw [e]; push_cast; ring⟩
    · rintro ⟨r, hr, rfl⟩
      refine ⟨u⁻¹ * r, R.mul_mem hu' hr, ?_⟩
      show Real.exp t * x * ((u⁻¹ * r : ℚ) : ℝ) = x * r
      rw [e]; push_cast; field_simp

/-! ## The ring `ℤ[1/p]` -/

/-- `ℤ[1/p]`. -/
def away (p : ℕ) (_hp : p.Prime) : Subring ℚ where
  carrier := {r | ∃ (k : ℕ) (n : ℤ), r * (p : ℚ) ^ k = n}
  mul_mem' := by rintro a b ⟨k, n, h⟩ ⟨l, m, h'⟩; exact ⟨k + l, n * m, by push_cast; rw [← h, ← h']; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by rintro a b ⟨k, n, h⟩ ⟨l, m, h'⟩; exact ⟨k + l, n * p ^ l + m * p ^ k, by push_cast; rw [← h, ← h']; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by rintro a ⟨k, n, h⟩; exact ⟨k, -n, by push_cast; rw [← h]; ring⟩

theorem mem_away {p : ℕ} (hp : p.Prime) {r : ℚ} : r ∈ away p hp ↔ ∃ (k : ℕ) (n : ℤ), r * (p : ℚ) ^ k = n := Iff.rfl

theorem p_mem {p : ℕ} (hp : p.Prime) : (p : ℚ) ∈ away p hp ∧ (p : ℚ)⁻¹ ∈ away p hp :=
  ⟨⟨0, p, by simp⟩, ⟨1, 1, by rw [pow_one, inv_mul_cancel₀ (by exact_mod_cast hp.ne_zero)]; simp⟩⟩

/-- The denominator of an element of a subring of `ℚ` is a unit there. -/
theorem den_inv_mem {R : Subring ℚ} {r : ℚ} (hr : r ∈ R) : ((r.den : ℕ) : ℚ)⁻¹ ∈ R := by
  have h : IsCoprime r.num (r.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 r.reduced
  obtain ⟨a, b, hab⟩ := h
  have hd : ((r.den : ℕ) : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have e : ((r.den : ℕ) : ℚ)⁻¹ = (a : ℚ) * r + b := by
    have h1 : (a : ℚ) * r.num + b * (r.den : ℕ) = 1 := by exact_mod_cast hab
    have h2 : r * (r.den : ℕ) = r.num := Rat.mul_den_eq_num r
    rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_iff_eq_inv, ← one_div, eq_div_iff hd]
    linear_combination h1 + (a : ℚ) * h2
  rw [e]; exact R.add_mem (R.mul_mem (intCast_mem R a) hr) (intCast_mem R b)

/-- A divisor of a number that is a unit is a unit. -/
theorem inv_mem_of_dvd {R : Subring ℚ} {m n : ℕ} (hmn : m ∣ n) (hn : n ≠ 0) (h : (n : ℚ)⁻¹ ∈ R) : (m : ℚ)⁻¹ ∈ R := by
  obtain ⟨k, rfl⟩ := hmn
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hn
  have hk : (k : ℚ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul hn
  have e : (m : ℚ)⁻¹ = (k : ℚ) * ((m * k : ℕ) : ℚ)⁻¹ := by push_cast; field_simp
  rw [e]; exact R.mul_mem (natCast_mem R k) h

/-- If `p` is a unit of `R`, `log p` is a period. -/
theorem log_mem_per {R : Subring ℚ} {p : ℕ} (hp : p.Prime) (h : (p : ℚ)⁻¹ ∈ R) {x : ℝ} (hx : x ≠ 0) : Real.log p ∈ per (gen x R) :=
  (mem_per hx).2 ⟨p, natCast_mem R p, h, by rw [Real.exp_log (by exact_mod_cast hp.pos)]; simp⟩

/-- Two primes whose logarithms are multiples of one number are equal. -/
theorem prime_eq_of_log {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {ℓ : ℝ} (h1 : Real.log p ∈ AddSubgroup.zmultiples ℓ) (h2 : Real.log q ∈ AddSubgroup.zmultiples ℓ) : p = q := by
  obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.1 h1
  obtain ⟨b, hb⟩ := AddSubgroup.mem_zmultiples_iff.1 h2
  rw [zsmul_eq_mul] at ha hb
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha; exact hlp.ne ha
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb; exact hlq.ne hb
  have h3 : (b.natAbs : ℝ) * Real.log p = (a.natAbs : ℝ) * Real.log q := by
    have h4 : (b : ℝ) * Real.log p = a * Real.log q := by rw [← ha, ← hb]; ring
    have h5 := congrArg abs h4
    rwa [abs_mul, abs_mul, abs_of_pos hlp, abs_of_pos hlq, ← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.cast_natCast, Int.cast_natCast] at h5
  rw [← Real.log_pow, ← Real.log_pow] at h3
  have h6 : p ^ b.natAbs = q ^ a.natAbs := by
    have := Real.log_injOn_pos (Set.mem_Ioi.2 (by have := hp.pos; positivity)) (Set.mem_Ioi.2 (by have := hq.pos; positivity)) h3
    exact_mod_cast this
  exact (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow (h6 ▸ dvd_pow_self p (Int.natAbs_ne_zero.2 hb0)))

/-- The orbit of `H` is closed, and `ℓ` is its period. -/
def Closed (H : AddSubgroup ℝ) (ℓ : ℝ) : Prop := 0 < ℓ ∧ per H = AddSubgroup.zmultiples ℓ

theorem Closed.unique {H : AddSubgroup ℝ} {ℓ ℓ' : ℝ} (h : Closed H ℓ) (h' : Closed H ℓ') : ℓ = ℓ' := by
  have h1 : ℓ ∈ AddSubgroup.zmultiples ℓ' := h'.2 ▸ h.2 ▸ AddSubgroup.mem_zmultiples ℓ
  have h2 : ℓ' ∈ AddSubgroup.zmultiples ℓ := h.2 ▸ h'.2 ▸ AddSubgroup.mem_zmultiples ℓ'
  have key : ∀ {a b : ℝ}, 0 < a → 0 < b → a ∈ AddSubgroup.zmultiples b → b ≤ a := fun {a b} ha hb h => by
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 h
    rw [zsmul_eq_mul] at hn
    have hn0 : (0 : ℝ) < n := by by_contra hc; push Not at hc; nlinarith
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by exact_mod_cast hn0 : (0 : ℤ) < n)
    nlinarith
  exact le_antisymm (key h'.1 h.1 h2) (key h.1 h'.1 h1)

/-- The periods of `x ℤ[1/p]` are the multiples of `log p`. -/
theorem closed_away {p : ℕ} (hp : p.Prime) {x : ℝ} (hx : x ≠ 0) : Closed (gen x (away p hp)) (Real.log p) := by
  refine ⟨Real.log_pos (by exact_mod_cast hp.one_lt), le_antisymm (fun t ht => ?_) ((AddSubgroup.zmultiples_le_of_mem (log_mem_per hp (p_mem hp).2 hx)))⟩
  obtain ⟨u, ⟨k, n, hn⟩, ⟨l, m, hm⟩, e⟩ := (mem_per hx).1 ht
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hu : 0 < u := by have := Real.exp_pos t; rw [e] at this; exact_mod_cast this
  have h1 : n * m = (p : ℤ) ^ (k + l) := by
    have : (n : ℚ) * m = (p : ℚ) ^ (k + l) := by rw [← hn, ← hm, pow_add]; field_simp
    exact_mod_cast this
  have hn0 : 0 < n := by have : (0 : ℚ) < n := hn ▸ by positivity
                         exact_mod_cast this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 (show n.natAbs ∣ p ^ (k + l) by
    have := Int.natAbs_dvd_natAbs.2 (Dvd.intro m h1); rwa [Int.natAbs_pow, Int.natAbs_natCast] at this)
  have h2 : (n : ℚ) = (p : ℚ) ^ j := by
    have : (n : ℤ) = (p : ℤ) ^ j := by rw [← Int.natAbs_of_nonneg hn0.le, hj]; push_cast; rfl
    exact_mod_cast this
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨(j : ℤ) - k, ?_⟩
  have h3 : (u : ℝ) * (p : ℝ) ^ k = (p : ℝ) ^ j := by exact_mod_cast hn.trans h2
  have h4 := congrArg Real.log h3
  rw [Real.log_mul (by exact_mod_cast hu.ne') (by have := hp.pos; positivity), Real.log_pow, Real.log_pow, ← e, Real.log_exp] at h4
  rw [zsmul_eq_mul]; push_cast; linarith

/-- **The closed orbits of the scaling flow are the primes**: `x R` returns after a shortest time `ℓ > 0`, its periods being the multiples of `ℓ`, exactly when `R = ℤ[1/p]` and `ℓ = log p` for a prime `p`. -/
theorem closed_iff {x : ℝ} (hx : x ≠ 0) (R : Subring ℚ) (ℓ : ℝ) : Closed (gen x R) ℓ ↔ ∃ (p : ℕ) (hp : p.Prime), R = away p hp ∧ ℓ = Real.log p := by
  constructor
  · intro h
    -- every prime that is a unit of `R` has its logarithm among the periods
    have hall : ∀ {p q : ℕ}, p.Prime → q.Prime → (p : ℚ)⁻¹ ∈ R → (q : ℚ)⁻¹ ∈ R → p = q := fun hp hq h1 h2 =>
      prime_eq_of_log hp hq (h.2 ▸ log_mem_per hp h1 hx) (h.2 ▸ log_mem_per hq h2 hx)
    -- there is one
    obtain ⟨u, hu, hu', e⟩ := (mem_per hx).1 (h.2 ▸ AddSubgroup.mem_zmultiples ℓ : ℓ ∈ per (gen x R))
    have hu0 : 0 < u := by have := Real.exp_pos ℓ; rw [e] at this; exact_mod_cast this
    have hu1 : u ≠ 1 := by
      rintro rfl
      rw [Rat.cast_one, Real.exp_eq_one_iff] at e; exact h.1.ne' e
    obtain ⟨p, hp, hpR⟩ : ∃ p : ℕ, p.Prime ∧ (p : ℚ)⁻¹ ∈ R := by
      have hd := den_inv_mem hu
      have hd' := den_inv_mem hu'
      by_cases h1 : u.den = 1
      · by_cases h2 : (u⁻¹).den = 1
        · exfalso
          have a1 : ((u.num : ℤ) : ℚ) = u := Rat.coe_int_num_of_den_eq_one h1
          have a2 : (((u⁻¹).num : ℤ) : ℚ) = u⁻¹ := Rat.coe_int_num_of_den_eq_one h2
          have a3 : u.num * (u⁻¹).num = 1 := by
            have : ((u.num : ℤ) : ℚ) * (((u⁻¹).num : ℤ) : ℚ) = 1 := by rw [a1, a2, mul_inv_cancel₀ hu0.ne']
            exact_mod_cast this
          have a4 : 0 < u.num := Rat.num_pos.2 hu0
          rcases Int.eq_one_or_neg_one_of_mul_eq_one a3 with a5 | a5
          · exact hu1 (by rw [← a1, a5]; simp)
          · omega
        · obtain ⟨p, hp, hd2⟩ := Nat.exists_prime_and_dvd h2
          exact ⟨p, hp, inv_mem_of_dvd hd2 (Rat.den_ne_zero _) hd'⟩
      · obtain ⟨p, hp, hd2⟩ := Nat.exists_prime_and_dvd h1
        exact ⟨p, hp, inv_mem_of_dvd hd2 (Rat.den_ne_zero _) hd⟩
    have hR : R = away p hp := by
      ext r
      constructor
      · intro hr
        have hpow : ∃ k, r.den = p ^ k := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd r.den_ne_zero fun {q} hq hqd => (hall hq hp (inv_mem_of_dvd hqd r.den_ne_zero (den_inv_mem hr)) hpR)⟩
        obtain ⟨k, hk⟩ := hpow
        exact ⟨k, r.num, by rw [← Rat.mul_den_eq_num r, hk]; push_cast; rfl⟩
      · rintro ⟨k, n, hn⟩
        have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have e1 : r = n * ((p : ℚ)⁻¹) ^ k := by rw [← hn, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ hp0)]
        rw [e1]; exact R.mul_mem (intCast_mem R n) (R.pow_mem hpR k)
    refine ⟨p, hp, hR, h.unique ?_⟩
    rw [hR]; exact closed_away hp hx
  · rintro ⟨p, hp, rfl, rfl⟩
    exact closed_away hp hx

/-! ## The closed orbits as an orbit system -/

/-- A point: `x R`, `x ≠ 0`, `R` a subring of `ℚ`. -/
def IsPoint (H : AddSubgroup ℝ) : Prop := ∃ x : ℝ, x ≠ 0 ∧ ∃ R : Subring ℚ, H = gen x R

/-- The points whose orbit is closed. -/
def ClosedPoint : Type := {H : AddSubgroup ℝ // IsPoint H ∧ ∃ ℓ, Closed H ℓ}

/-- Two closed points on one orbit. -/
instance orbitSetoid : Setoid ClosedPoint where
  r H H' := ∃ t, H'.1 = flow t H.1
  iseqv := ⟨fun H => ⟨0, (flow_zero _).symm⟩, fun ⟨t, h⟩ => ⟨-t, by rw [h, ← flow_add, neg_add_cancel, flow_zero]⟩, fun ⟨t, h⟩ ⟨s, h'⟩ => ⟨s + t, by rw [h', h, flow_add]⟩⟩

def ClosedPoint.len (H : ClosedPoint) : ℝ := H.2.2.choose

theorem ClosedPoint.closed (H : ClosedPoint) : Closed H.1 H.len := H.2.2.choose_spec

theorem ClosedPoint.len_congr {H H' : ClosedPoint} (h : H ≈ H') : H.len = H'.len := by
  obtain ⟨t, ht⟩ := h
  refine H.closed.unique ⟨H'.closed.1, ?_⟩
  rw [← H'.closed.2, ht, per_flow]

/-- `ℤ[1/p]`, as a closed point. -/
def base (p : ℕ) (hp : p.Prime) : ClosedPoint := ⟨gen 1 (away p hp), ⟨1, one_ne_zero, _, rfl⟩, _, closed_away hp one_ne_zero⟩

theorem base_len {p : ℕ} (hp : p.Prime) : (base p hp).len = Real.log p := (base p hp).closed.unique (closed_away hp one_ne_zero)

/-- Every closed point is on the orbit of `ℤ[1/p]`, `log p` its period. -/
theorem ClosedPoint.on_base (H : ClosedPoint) : ∃ (p : ℕ) (hp : p.Prime), H.len = Real.log p ∧ base p hp ≈ H := by
  obtain ⟨x, hx, R, hR⟩ := H.2.1
  obtain ⟨p, hp, h1, h2⟩ := (closed_iff hx R H.len).1 (hR ▸ H.closed)
  exact ⟨p, hp, h2, Real.log |x|, by rw [hR, h1]; exact gen_eq_flow hx _⟩

/-- **The closed orbits of the scaling flow are an orbit system**, with every prime. -/
def lattices : OrbitSystem where
  Orbit := Quotient orbitSetoid
  len := Quotient.lift ClosedPoint.len fun _ _ => ClosedPoint.len_congr
  p₀ := 0
  prime v := by
    induction v using Quotient.inductionOn with
    | h H => obtain ⟨p, hp, h, -⟩ := H.on_base; exact ⟨p, hp, h⟩
  orbit v v' := by
    induction v using Quotient.inductionOn with
    | h H =>
      induction v' using Quotient.inductionOn with
      | h H' =>
        intro h
        obtain ⟨p, hp, h1, h2⟩ := H.on_base
        obtain ⟨p', hp', h1', h2'⟩ := H'.on_base
        have h3 : Real.log p = Real.log p' := h1.symm.trans (h.trans h1')
        have h4 : p = p' := by exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.2 (by exact_mod_cast hp.pos)) (Set.mem_Ioi.2 (by exact_mod_cast hp'.pos)) h3
        subst h4
        exact Quotient.sound (Setoid.trans (Setoid.symm h2) h2')
  exists_orbit p hp _ := ⟨⟦base p hp⟧, base_len hp⟩

end RH.MeetIntegers

end

#print axioms RH.MeetIntegers.closed_iff
#print axioms RH.MeetIntegers.lattices
