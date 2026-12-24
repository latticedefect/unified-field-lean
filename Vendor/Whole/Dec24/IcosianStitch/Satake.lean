import Vendor.Whole.Dec24.IcosianStitch.ComputedLevels
import Vendor.Whole.Nov21.IcosianTower.TowerDilation
import Vendor.Whole.Nov19.PinnedReading

/-!
# The icosian operator at 3: Satake exponents on the line, and the tower at the inert prime 3

`RH.QueensKerr.IcoLevel.family` is the Hecke operator at the prime `3` of `ℚ(√5)`, of norm `9`, at every icosian level. Under
its bound of Ramanujan a matter eigenvalue `λ` has `λ² ≤ 36`, so a Satake exponent `ρ` with `9^ρ + 9^{1−ρ} = λ` is within
the bound `PairWithin 9` and on the line `Re ρ = ½`: the predicate `RH.BoundGivesHeat.rh_iff_pairsWithin` puts on the zeros
of `ξ`.

Up the cyclotomic `ℤ₅`-tower of `RH.IcosianTower`, `3` stays inert as `2` does: `3` is a primitive root modulo every `5^{n+1}`
(`three_order`, `three_inert`), so the prime above `3` in layer `n` has norm `9^{5ⁿ}` (`layerNorm3`). The pair of a zero at
that norm is the `5ⁿ`-th rung of its pair at `9` (`heckePair_layer3`, from `heckePair_pow`), and RH holds exactly when every
zero of `ξ` is within the bound at every layer (`rh_iff_tower3_pairsWithin`), as `RH.TowerDilation.rh_iff_tower_pairsWithin`
says at the prime `2`. The icosian eigenvalue is within the bound at every layer (`icosian_tower_three`), and so is each of
its Satake exponents (`icosian_layer_pairWithin`). At the levels `31`, `41`, `61` the bound is
`RH.IcosianStitch.ramanujan_level31` …, so these hold there with no input.
-/

set_option autoImplicit false

noncomputable section

namespace RH.IcosianStitch

open RH.QueensKerr RH.BoundGivesHeat RH.IcosianTower

/-! ## The bound at `3` on every level -/

section Level

variable {R : Type} [CommRing R] [Finite R] (L : IcoLevel R) (hR : L.family.Ramanujan)
  {v : L.steps.Cls → ℝ} {lam : ℝ} (hv : ∀ i, ∑ j, (L.family.count i j : ℝ) * v j = lam * v i)
  (hperp : ∑ i, L.family.mass i * v i = 0) (hne : v ≠ 0)
include hR hv hperp hne

/-- **A matter eigenvalue of the icosian operator at `3` has `λ² ≤ 36`**, under the level's bound of Ramanujan: `4q` at
`q = 9`. It is the input of the Satake reading and of the tower at `3`. -/
theorem lam_sq_le : lam ^ 2 ≤ 36 := by
  have h := RH.HeckeTouch.cusp_sq_le_vendored L.family hR v lam hv hperp hne
  rw [IcoLevel.family_q] at h
  norm_num at h
  linarith

theorem abs_lam_le : |lam| ≤ 6 := by
  have h := lam_sq_le L hR hv hperp hne
  exact abs_le.2 ⟨by nlinarith [sq_nonneg (lam + 6)], by nlinarith [sq_nonneg (lam - 6)]⟩

end Level

/-- **The Satake points are on the line**, for any norm `q > 1`: a real pair `q^ρ + q^{1−ρ}` within `2√q` puts `ρ` on
`Re ρ = ½`. It is `RH.PinnedReading.satake_on_line` with `1 < q` in place of `q.Prime`, so that it applies at the norm `9`
of the inert prime `3`. -/
theorem satake_on_line' {q : ℕ} (hq : 1 < q) (ρ : ℂ) (μ : ℝ) (hμ : |μ| ≤ 2 * Real.sqrt q)
    (h : heckePair q ρ = μ) : ρ.re = 1 / 2 := by
  have hq0 : 0 < q := by omega
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have hs0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by exact_mod_cast hq0)
  by_contra hne
  have hδ : (ρ.re - 1 / 2) * Real.log q ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne) hL.ne'
  have hsh : Real.sinh ((ρ.re - 1 / 2) * Real.log q) ≠ 0 := by
    rwa [Ne, Real.sinh_eq_zero]
  have him := RH.PinnedReading.im_heckePair hq0 ρ
  rw [h, Complex.ofReal_im] at him
  have hsin : Real.sin (ρ.im * Real.log q) = 0 := by
    have : 2 * Real.sqrt q * Real.sinh ((ρ.re - 1 / 2) * Real.log q) ≠ 0 := by positivity
    exact (mul_eq_zero.mp him.symm).resolve_left this
  have hcos : Real.cos (ρ.im * Real.log q) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (ρ.im * Real.log q); rw [hsin] at this; linarith
  have hn := normSq_heckePair hq0 ρ
  rw [h, Complex.normSq_ofReal, hcos] at hn
  have hμ2 : μ * μ ≤ 4 * q := by
    have := mul_self_le_mul_self (abs_nonneg μ) hμ
    rw [abs_mul_abs_self] at this
    have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg q)
    nlinarith
  have hsh2 : 0 < Real.sinh ((ρ.re - 1 / 2) * Real.log q) ^ 2 := by positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  nlinarith

/-- **The icosian Satake exponents are on the line**: under the level's bound of Ramanujan, a `ρ` with `9^ρ + 9^{1−ρ} = λ`
for a matter eigenvalue `λ` of the operator at `3` is within the bound at `9` and has `Re ρ = ½`. It joins
`RH.QueensKerr.IcoLevel.family` to `RH.BoundGivesHeat.PairWithin`, the predicate that `rh_iff_pairsWithin` puts on the zeros
of `ξ`. -/
theorem icosian_satake {R : Type} [CommRing R] [Finite R] (L : IcoLevel R) (hR : L.family.Ramanujan)
    {v : L.steps.Cls → ℝ} {lam : ℝ} (hv : ∀ i, ∑ j, (L.family.count i j : ℝ) * v j = lam * v i)
    (hperp : ∑ i, L.family.mass i * v i = 0) (hne : v ≠ 0) {ρ : ℂ} (hρ : heckePair 9 ρ = lam) :
    PairWithin 9 ρ ∧ ρ.re = 1 / 2 := by
  have habs : |lam| ≤ 2 * Real.sqrt ((9 : ℕ) : ℝ) := by
    rw [Nat.cast_ofNat, sqrt_nine]
    linarith [abs_lam_le L hR hv hperp hne]
  have hre := satake_on_line' (by norm_num) ρ lam habs hρ
  exact ⟨pairWithin_onLine (by norm_num) hre, hre⟩

/-! ## The prime `3` up the `ℤ₅`-tower -/

/-- `5^{n+1}` divides `81^{5ⁿ} − 1` exactly (lifting the exponent: `81 − 1 = 5 · 16`). -/
theorem v5_eightyone (n : ℕ) : padicValNat 5 (81 ^ (5 ^ n) - 1 ^ (5 ^ n)) = n + 1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [padicValNat.pow_sub_pow (p := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pow_ne_zero _ (by norm_num))]
  rw [padicValNat.prime_pow, show (81 - 1 : ℕ) = 5 * 16 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd (by norm_num)]
  ring

/-- `5^{n+1}` divides `9^{5ⁿ} + 1` exactly (lifting the exponent: `9 + 1 = 5 · 2`). -/
theorem v5_nine (n : ℕ) : padicValNat 5 (9 ^ (5 ^ n) + 1 ^ (5 ^ n)) = n + 1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [padicValNat.pow_add_pow (p := 5) (by decide) (by norm_num) (by norm_num) (Odd.pow (by decide)),
    padicValNat.prime_pow, show (9 + 1 : ℕ) = 5 * 2 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd (by norm_num)]
  ring

theorem three_pow_full (n : ℕ) : (3 : ZMod (5 ^ (n + 1))) ^ (4 * 5 ^ n) = 1 := by
  have hd : 5 ^ (n + 1) ∣ 81 ^ (5 ^ n) - 1 := by
    have := pow_padicValNat_dvd (p := 5) (n := 81 ^ (5 ^ n) - 1 ^ (5 ^ n))
    rw [v5_eightyone, one_pow] at this
    exact this
  have h1 : 1 ≤ 81 ^ (5 ^ n) := Nat.one_le_pow _ _ (by norm_num)
  have := (ZMod.natCast_eq_zero_iff _ _).2 hd
  rw [Nat.cast_sub h1, Nat.cast_pow, sub_eq_zero] at this
  rw [pow_mul, show (3 : ZMod (5 ^ (n + 1))) ^ 4 = 81 by norm_num]
  exact_mod_cast this

theorem three_pow_half (n : ℕ) : (3 : ZMod (5 ^ (n + 1))) ^ (2 * 5 ^ n) = -1 := by
  have hd : 5 ^ (n + 1) ∣ 9 ^ (5 ^ n) + 1 := by
    have := pow_padicValNat_dvd (p := 5) (n := 9 ^ (5 ^ n) + 1 ^ (5 ^ n))
    rw [v5_nine, one_pow] at this
    exact this
  have := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at this
  rw [pow_mul, show (3 : ZMod (5 ^ (n + 1))) ^ 2 = 9 by norm_num]
  exact eq_neg_of_add_eq_zero_left this

/-- **3 is a primitive root mod `5^{n+1}`, for every `n`.** With `RH.IcosianTower.two_order` it makes `3` inert in every layer
of the tower. -/
theorem three_order (n : ℕ) : orderOf (3 : ZMod (5 ^ (n + 1))) = 4 * 5 ^ n := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by positivity) (three_pow_full n) fun p hp hpd => ?_
  have hp25 : p = 2 ∨ p = 5 := by
    rcases (Nat.Prime.dvd_mul hp).1 hpd with h | h
    · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h))
    · right; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 (hp.dvd_of_dvd_pow h)
  rcases hp25 with rfl | rfl
  · rw [show 4 * 5 ^ n / 2 = 2 * 5 ^ n by omega, three_pow_half]
    exact neg_one_ne_one_layer n
  · intro h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
      rcases n with _ | m
      · exact absurd hpd (by norm_num)
      · exact ⟨m, rfl⟩
    rw [show 4 * 5 ^ (m + 1) / 5 = 4 * 5 ^ m by rw [pow_succ]; omega, pow_mul,
      show (3 : ZMod (5 ^ (m + 1 + 1))) ^ 4 = 81 by norm_num] at h
    have h81 : ((81 ^ (5 ^ m) - 1 : ℕ) : ZMod (5 ^ (m + 1 + 1))) = 0 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num)), Nat.cast_pow]; push_cast; rw [h, sub_self]
    have hd := (ZMod.natCast_eq_zero_iff _ _).1 h81
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have hne : 81 ^ (5 ^ m) - 1 ≠ 0 := by
      have : 1 < 81 ^ (5 ^ m) := Nat.one_lt_pow (pow_ne_zero _ (by norm_num)) (by norm_num)
      omega
    have hle := (padicValNat_dvd_iff_le hne).1 hd
    have hv := v5_eightyone m
    rw [one_pow] at hv
    omega

/-- **3 stays inert up the tower**: no power `3^k` with `0 < k < 2·5ⁿ` is `±1` mod `5^{n+1}`, so the class of `3` in the
Galois group `(ℤ/5^{n+1})ˣ/{±1}` of the layer has order `2·5ⁿ`, the degree, and the prime above `3` has norm `3^{2·5ⁿ}`. -/
theorem three_inert (n k : ℕ) (hk : 0 < k) (hk' : k < 2 * 5 ^ n) :
    (3 : ZMod (5 ^ (n + 1))) ^ k ≠ 1 ∧ (3 : ZMod (5 ^ (n + 1))) ^ k ≠ -1 := by
  have key : ∀ y : ZMod (5 ^ (n + 1)), y ^ 2 = 1 → (3 : ZMod (5 ^ (n + 1))) ^ k = y → False := by
    intro y hy h
    have h2 : (3 : ZMod (5 ^ (n + 1))) ^ (2 * k) = 1 := by rw [mul_comm, pow_mul, h, hy]
    have := orderOf_dvd_of_pow_eq_one h2
    rw [three_order] at this
    obtain ⟨c, hc⟩ := this
    have : 2 * 5 ^ n ∣ k := ⟨c, Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (by rw [hc]; ring)⟩
    exact absurd (Nat.le_of_dvd hk this) (by omega)
  exact ⟨fun h => key 1 (one_pow _) h, fun h => key (-1) (by ring) h⟩

/-- The norm `9^{5ⁿ} = 3^{2·5ⁿ}` of the inert prime above `3` in layer `n`. -/
def layerNorm3 (n : ℕ) : ℕ := 9 ^ (5 ^ n)

theorem one_lt_layerNorm3 (n : ℕ) : 1 < layerNorm3 n :=
  Nat.one_lt_pow (pow_ne_zero _ (by norm_num)) (by norm_num)

/-- **A zero's pair at a power of a norm is a rung of its pair**: `N^{mρ} + N^{m(1−ρ)} = dk (N^ρ + N^{1−ρ}) N m`. It is
`RH.TowerDilation.heckePair_layer` for any norm `N` and exponent `m`. -/
theorem heckePair_pow (N m : ℕ) (hN : 0 < N) (ρ : ℂ) :
    heckePair (N ^ m) ρ = dk (heckePair N ρ) (N : ℂ) m := by
  have key : ∀ z : ℂ, ((N ^ m : ℕ) : ℂ) ^ z = (((N : ℕ) : ℂ) ^ z) ^ m := by
    intro z
    rw [cpow_nat_eq_exp (by positivity), cpow_nat_eq_exp hN, ← Complex.exp_nat_mul]
    congr 1
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  have hab : ((N : ℕ) : ℂ) ^ ρ * ((N : ℕ) : ℂ) ^ (1 - ρ) = N := by
    rw [← Complex.cpow_add _ _ (by exact_mod_cast hN.ne')]
    simp
  have h := pw_eq_dk (((N : ℕ) : ℂ) ^ ρ) (((N : ℕ) : ℂ) ^ (1 - ρ)) m
  rw [hab] at h
  unfold heckePair
  rw [← h, key ρ, key (1 - ρ)]
  rfl

/-- **The zero's pair at the layer's prime above `3` is the `5ⁿ`-th rung of its pair at `9`.** -/
theorem heckePair_layer3 (ρ : ℂ) (n : ℕ) : heckePair (layerNorm3 n) ρ = dk (heckePair 9 ρ) (9 : ℂ) (5 ^ n) := by
  have h := heckePair_pow 9 (5 ^ n) (by norm_num) ρ
  rw [Nat.cast_ofNat] at h
  exact h

/-- **The tower at `3` decides**: Mathlib's `RiemannHypothesis` holds exactly when every zero of `ξ` is within the Ramanujan
bound at the prime above `3` of every layer, `|N^ρ + N^{1−ρ}|² ≤ 4N` for `N = 9^{5ⁿ}`. It is
`RH.TowerDilation.rh_iff_tower_pairsWithin` at the inert prime `3` in place of `2`. -/
theorem rh_iff_tower3_pairsWithin :
    _root_.RiemannHypothesis ↔ ∀ u : RH.Thesis.Xi.XiZeros, ∀ n : ℕ, PairWithin (layerNorm3 n) u.val := by
  constructor
  · intro hRH u n
    obtain ⟨hz, h0, h1⟩ := (RH.Thesis.Xi.xi_zero_iff u.val).1 u.property
    have hre : u.val.re = 1 / 2 := by
      refine hRH u.val hz ?_ ?_
      · rintro ⟨k, hk⟩
        have := congrArg Complex.re hk
        simp at this
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      · rintro h'
        rw [h'] at h1; norm_num at h1
    exact pairWithin_onLine (by have := one_lt_layerNorm3 n; omega) hre
  · intro h
    apply RH.riemann_hypothesis_of_zeta_ne_zero
    intro s hs hz
    have hs1 : s.re < 1 := by
      by_contra hge; exact riemannZeta_ne_zero_of_one_le_re (not_lt.1 hge) hz
    have hxi : RH.Thesis.Xi.xi s = 0 := (RH.Thesis.Xi.xi_zero_iff s).2 ⟨hz, by linarith, hs1⟩
    set δ := s.re - 1 / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have hl9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (δ * Real.log 9))
    have h5 : (n : ℝ) ≤ (5 ^ n : ℕ) := by
      have : n < 5 ^ n := Nat.lt_pow_self (by norm_num)
      exact_mod_cast this.le
    have hband : 1 ≤ |s.re - 1 / 2| * Real.log (layerNorm3 n) := by
      rw [← hδ, abs_of_pos hδ0]
      have e : Real.log (layerNorm3 n) = (5 ^ n : ℕ) * Real.log 9 := by
        unfold layerNorm3
        rw [Nat.cast_pow, Real.log_pow]
        push_cast
        ring
      rw [e]
      have h1 : 1 / (δ * Real.log 9) < (5 ^ n : ℕ) := lt_of_lt_of_le hn h5
      rw [div_lt_iff₀ (by positivity)] at h1
      nlinarith
    exact not_pairWithin_of_band (one_lt_layerNorm3 n) hband (h ⟨s, hxi⟩ n)

section Level

variable {R : Type} [CommRing R] [Finite R] (L : IcoLevel R) (hR : L.family.Ramanujan)
  {v : L.steps.Cls → ℝ} {lam : ℝ} (hv : ∀ i, ∑ j, (L.family.count i j : ℝ) * v j = lam * v i)
  (hperp : ∑ i, L.family.mass i * v i = 0) (hne : v ≠ 0)
include hR hv hperp hne

/-- **The icosian eigenvalue at `3` is within the bound at every layer**: under the level's bound of Ramanujan, the rung
`dk λ 9 5ⁿ`, the eigenvalue at the inert prime above `3` of layer `n`, has square at most `4 · 9^{5ⁿ}`. It is the bound at
`3` of `RH.QueensKerr.IcoLevel.family` carried up the tower of `RH.IcosianTower`, as `tower_of_level_bound` carries the bound
at `2`. -/
theorem icosian_tower_three (n : ℕ) : dk lam 9 (5 ^ n) ^ 2 ≤ 4 * 9 ^ (5 ^ n) :=
  dk_sq_le lam 9 (by norm_num) (by linarith [lam_sq_le L hR hv hperp hne]) (5 ^ n)

/-- **Each icosian Satake exponent is within the bound at every layer**: a `ρ` with `9^ρ + 9^{1−ρ} = λ` has
`PairWithin (9^{5ⁿ}) ρ` for every `n`, the condition `rh_iff_tower3_pairsWithin` asks of the zeros of `ξ`. -/
theorem icosian_layer_pairWithin {ρ : ℂ} (hρ : heckePair 9 ρ = lam) (n : ℕ) : PairWithin (layerNorm3 n) ρ := by
  unfold PairWithin
  rw [heckePair_layer3, hρ]
  have e : dk ((lam : ℝ) : ℂ) (9 : ℂ) (5 ^ n) = ((dk lam 9 (5 ^ n) : ℝ) : ℂ) := by
    have := dk_map Complex.ofRealHom lam 9 (5 ^ n)
    simp only [Complex.ofRealHom_eq_coe] at this
    rw [this]
    norm_num
  rw [e, Complex.normSq_ofReal, ← sq]
  have h := icosian_tower_three L hR hv hperp hne n
  unfold layerNorm3
  push_cast
  exact h

end Level

/-! ## At the computed levels, with no input -/

/-- **The Satake exponents of the level `31` are on the line.** -/
theorem satake_level31 {v : level31.steps.Cls → ℝ} {lam : ℝ}
    (hv : ∀ i, ∑ j, (level31.family.count i j : ℝ) * v j = lam * v i) (hperp : ∑ i, level31.family.mass i * v i = 0)
    (hne : v ≠ 0) {ρ : ℂ} (hρ : heckePair 9 ρ = lam) : PairWithin 9 ρ ∧ ρ.re = 1 / 2 :=
  icosian_satake level31 ramanujan_level31 hv hperp hne hρ

/-- **The Satake exponents of the level `41` are on the line.** -/
theorem satake_level41 {v : level41.steps.Cls → ℝ} {lam : ℝ}
    (hv : ∀ i, ∑ j, (level41.family.count i j : ℝ) * v j = lam * v i) (hperp : ∑ i, level41.family.mass i * v i = 0)
    (hne : v ≠ 0) {ρ : ℂ} (hρ : heckePair 9 ρ = lam) : PairWithin 9 ρ ∧ ρ.re = 1 / 2 :=
  icosian_satake level41 ramanujan_level41 hv hperp hne hρ

/-- **The Satake exponents of the level `61` are on the line.** -/
theorem satake_level61 {v : level61.steps.Cls → ℝ} {lam : ℝ}
    (hv : ∀ i, ∑ j, (level61.family.count i j : ℝ) * v j = lam * v i) (hperp : ∑ i, level61.family.mass i * v i = 0)
    (hne : v ≠ 0) {ρ : ℂ} (hρ : heckePair 9 ρ = lam) : PairWithin 9 ρ ∧ ρ.re = 1 / 2 :=
  icosian_satake level61 ramanujan_level61 hv hperp hne hρ

/-- **The level `31` up the tower at `3`**: every Satake exponent of its matter is within the bound at every layer. -/
theorem tower_level31 {v : level31.steps.Cls → ℝ} {lam : ℝ}
    (hv : ∀ i, ∑ j, (level31.family.count i j : ℝ) * v j = lam * v i) (hperp : ∑ i, level31.family.mass i * v i = 0)
    (hne : v ≠ 0) {ρ : ℂ} (hρ : heckePair 9 ρ = lam) (n : ℕ) : PairWithin (layerNorm3 n) ρ :=
  icosian_layer_pairWithin level31 ramanujan_level31 hv hperp hne hρ n

/-- **The level `41` up the tower at `3`.** -/
theorem tower_level41 {v : level41.steps.Cls → ℝ} {lam : ℝ}
    (hv : ∀ i, ∑ j, (level41.family.count i j : ℝ) * v j = lam * v i) (hperp : ∑ i, level41.family.mass i * v i = 0)
    (hne : v ≠ 0) {ρ : ℂ} (hρ : heckePair 9 ρ = lam) (n : ℕ) : PairWithin (layerNorm3 n) ρ :=
  icosian_layer_pairWithin level41 ramanujan_level41 hv hperp hne hρ n

/-- **The level `61` up the tower at `3`.** -/
theorem tower_level61 {v : level61.steps.Cls → ℝ} {lam : ℝ}
    (hv : ∀ i, ∑ j, (level61.family.count i j : ℝ) * v j = lam * v i) (hperp : ∑ i, level61.family.mass i * v i = 0)
    (hne : v ≠ 0) {ρ : ℂ} (hρ : heckePair 9 ρ = lam) (n : ℕ) : PairWithin (layerNorm3 n) ρ :=
  icosian_layer_pairWithin level61 ramanujan_level61 hv hperp hne hρ n

end RH.IcosianStitch
