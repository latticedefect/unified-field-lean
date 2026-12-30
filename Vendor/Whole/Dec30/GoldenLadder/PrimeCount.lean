import Vendor.Whole.Dec30.GoldenLadder.GoldenPrime
import Vendor.Nov02.DLadderFour

/-!
# `120 (p + 1)` icosians of reduced norm `q`, for each prime `q` of `ℤ[φ]` above a split prime `p`

**What the tree had**, used here by name: the Hurwitz version of this count, `RH.DLadder.Four.card_S_prime_vendored`
(`#S(p) = 24 (p + 1)`), whose proof is followed step by step, with its matrix map `RH.DLadder.Four.phi0` (`ℍ(K) → M₂(K)` from
`σ² + τ² = −1`), `phi0_det`, `phi0_eq_zero`, `phi0_surj` and `card_ker_matrix`; division in the icosian ring (`exists_divide`, `bezout`,
`Icosians.lean`); the prime element and division by it (`exists_prime_elem`, `zdiv`, `tot_pos_unit`, `GoldenPrime.lean`); the reading of
an icosian modulo the prime (`toH`, `toH_mulRaw`, `normSq_toH`, `dies_iff`, `divideP`, `SplitCount.lean`); the 120 unit icosians
(`GoldenIcosian.Uset_ncard_vendored`, `RH.SeedShell.unit_of_norm_one`); the finiteness of the shells of `E₈` (`shell_finite`).

* `GPrime p`: a root `r` of `x² = x + 1` modulo `p` and `q ∈ ℤ[φ]` with `N(q) = p`, vanishing at `r`, positive at both places.
* **`rho`**: the icosians modulo the prime, a ring map onto the quaternions over `ZMod p`; `Phi`, on to `2 × 2` matrices, with
  `det Φ(x) = nrd(x)` modulo the prime.
* **`gcd_cases`**: the right gcd of `x` and `q`, when the prime divides `nrd x`, is a step of norm `q` or `q` itself.
* **`cover`**: then `x = y g` with `nrd g = q`. **`assoc_or_coprime`**: two steps are unit multiples or generate the unit ideal.
* **`card_A`**: each nonzero vector of `F_p²` is killed by exactly one unit orbit of steps, 120 of them.
* **`card_T`**: there are `120 (p + 1)` icosians of reduced norm `q`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GoldenLadder

open GoldenIcosian RH.Connect.H4Fold RH.SeedShell Real CartanMatrix
open scoped Matrix

local notation "φ" => goldenRatio
local notation "ψ" => goldenConj

/-- A prime of `ℤ[φ]` above `p`: a root `r` of `x² = x + 1` modulo `p`, and a generator `q`, positive at both real places. -/
structure GPrime (p : ℕ) where
  r : ZMod p
  q : Z2
  hr : r ^ 2 = r + 1
  hq : normN q = p
  hq0 : rdp r q = 0
  hpos : 0 < gold q
  hpos' : 0 < gold' q

variable {p : ℕ} [hp : Fact p.Prime] (P : GPrime p)

theorem two_ne (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)

theorem GPrime.hr' : (1 - P.r) ^ 2 = (1 - P.r) + 1 := by linear_combination P.hr

include P in
theorem p_odd (hp2 : p ≠ 2) : ∃ k : ℤ, (p : ℤ) = 2 * k + 1 := by
  obtain ⟨k, hk⟩ := hp.out.odd_of_ne_two hp2
  exact ⟨k, by rw [hk]; push_cast; ring⟩

/-- **`q` does not vanish at the other root.** -/
theorem GPrime.other (hp5 : p ≠ 5) : rdp (1 - P.r) P.q ≠ 0 := by
  intro h0
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro h
    have : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_five).1 this)
  have hsq : (2 * P.r - 1) ^ 2 = 5 := by linear_combination 4 * P.hr
  have h2r : 2 * P.r - 1 ≠ 0 := fun h => h5 (by rw [← hsq, h]; ring)
  have h1 := P.hq0
  simp only [rdp] at h1 h0
  have hb : ((P.q.2 : ℤ) : ZMod p) = 0 := by
    have : ((P.q.2 : ℤ) : ZMod p) * (2 * P.r - 1) = 0 := by linear_combination h1 - h0
    exact (mul_eq_zero.1 this).resolve_right h2r
  have ha : ((P.q.1 : ℤ) : ZMod p) = 0 := by rw [hb, zero_mul, add_zero] at h1; exact h1
  obtain ⟨a, ha'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ha
  obtain ⟨b, hb'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hb
  have hN := P.hq
  simp only [normN] at hN
  rw [ha', hb'] at hN
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.out.one_lt
  have : (p : ℤ) * (a ^ 2 + a * b - b ^ 2) = 1 := by
    have hp0 : (p : ℤ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hp0; linear_combination hN
  have := Int.eq_one_of_mul_eq_one_right (by positivity) this
  omega

/-! ### The icosians modulo the prime -/

theorem toH_twice {r : ZMod p} (w : Q8) : toH r w.twice = (2 : ZMod p) • toH r w := by
  ext
  · show rdp r (w.x0 + w.x0) = 2 * rdp r w.x0; rw [rdp_add]; ring
  · show rdp r (w.x1 + w.x1) = 2 * rdp r w.x1; rw [rdp_add]; ring
  · show rdp r (w.x2 + w.x2) = 2 * rdp r w.x2; rw [rdp_add]; ring
  · show rdp r (w.x3 + w.x3) = 2 * rdp r w.x3; rw [rdp_add]; ring

theorem toH_add {r : ZMod p} (w w' : Q8) : toH r (w.add w') = toH r w + toH r w' := by
  ext
  · show rdp r (w.x0 + w'.x0) = rdp r w.x0 + rdp r w'.x0; exact rdp_add _ _ _
  · show rdp r (w.x1 + w'.x1) = rdp r w.x1 + rdp r w'.x1; exact rdp_add _ _ _
  · show rdp r (w.x2 + w'.x2) = rdp r w.x2 + rdp r w'.x2; exact rdp_add _ _ _
  · show rdp r (w.x3 + w'.x3) = rdp r w.x3 + rdp r w'.x3; exact rdp_add _ _ _

theorem toH_zq {r : ZMod p} : toH r zq = 0 := by
  ext
  · show rdp r 0 = 0; simp [rdp]
  · show rdp r 0 = 0; simp [rdp]
  · show rdp r 0 = 0; simp [rdp]
  · show rdp r 0 = 0; simp [rdp]

/-- **The icosians modulo the prime of `r`**, a ring map to the quaternions over `ZMod p`. -/
def rho (hp2 : p ≠ 2) : IR →+* Quaternion (ZMod p) where
  toFun x := (2 : ZMod p)⁻¹ • toH P.r (rep x)
  map_one' := by
    show (2 : ZMod p)⁻¹ • toH P.r (rep 1) = 1
    rw [rep_one]
    have h2 := two_ne hp2
    ext
    · show (2 : ZMod p)⁻¹ * rdp P.r one = 1; simp [rdp, one, h2]
    · show (2 : ZMod p)⁻¹ * rdp P.r zero = 0; simp [rdp, zero]
    · show (2 : ZMod p)⁻¹ * rdp P.r zero = 0; simp [rdp, zero]
    · show (2 : ZMod p)⁻¹ * rdp P.r zero = 0; simp [rdp, zero]
  map_mul' x y := by
    show (2 : ZMod p)⁻¹ • toH P.r (rep (x * y)) = ((2 : ZMod p)⁻¹ • toH P.r (rep x)) * ((2 : ZMod p)⁻¹ • toH P.r (rep y))
    have h := congrArg (toH P.r) (rep_mul x y)
    rw [toH_mulRaw P.hr, toH_twice] at h
    rw [smul_mul_smul_comm, ← h, smul_smul]
    congr 1
    field_simp [two_ne hp2]
  map_zero' := by show (2 : ZMod p)⁻¹ • toH P.r (rep 0) = 0; rw [rep_zero, toH_zq, smul_zero]
  map_add' x y := by
    show (2 : ZMod p)⁻¹ • toH P.r (rep (x + y)) = (2 : ZMod p)⁻¹ • toH P.r (rep x) + (2 : ZMod p)⁻¹ • toH P.r (rep y)
    rw [rep_add, toH_add, smul_add]

theorem rho_apply (hp2 : p ≠ 2) (x : IR) : rho P hp2 x = (2 : ZMod p)⁻¹ • toH P.r (rep x) := rfl

theorem normSq_rho (hp2 : p ≠ 2) (x : IR) : Quaternion.normSq (rho P hp2 x) = rdp P.r (nrdZ x) := by
  rw [rho_apply, Quaternion.normSq_smul, normSq_toH P.hr, nrdRaw_eq]
  have h2 := two_ne hp2
  simp only [rdp]; push_cast
  field_simp; ring

theorem rep_scl (z : Z2) : rep (scl z) = ⟨(2 * z.1, 2 * z.2), 0, 0, 0⟩ := by
  apply rep_eq
  rw [coe_scl]
  ext
  · show cv φ (2 * z.1, 2 * z.2) = gold z; simp only [cv, gold]; push_cast; ring
  · show cv φ (0 : Z2) = 0; simp [cv]
  · show cv φ (0 : Z2) = 0; simp [cv]
  · show cv φ (0 : Z2) = 0; simp [cv]

theorem rho_scl (hp2 : p ≠ 2) (z : Z2) : rho P hp2 (scl z) = ((rdp P.r z : ZMod p) : Quaternion (ZMod p)) := by
  rw [rho_apply, rep_scl]
  have h2 := two_ne hp2
  ext
  · show (2 : ZMod p)⁻¹ * rdp P.r (2 * z.1, 2 * z.2) = rdp P.r z
    simp only [rdp]; push_cast; field_simp
  · show (2 : ZMod p)⁻¹ * rdp P.r 0 = 0; simp [rdp]
  · show (2 : ZMod p)⁻¹ * rdp P.r 0 = 0; simp [rdp]
  · show (2 : ZMod p)⁻¹ * rdp P.r 0 = 0; simp [rdp]

/-- **What dies modulo the prime is a multiple of `q`.** -/
theorem rho_eq_zero (hp2 : p ≠ 2) (hp5 : p ≠ 5) {x : IR} (h : rho P hp2 x = 0) : ∃ w : IR, x = scl P.q * w := by
  have h2 := two_ne hp2
  have ht : toH P.r (rep x) = 0 := by
    rw [rho_apply] at h; exact (smul_eq_zero.1 h).resolve_left (inv_ne_zero h2)
  have hd : DiesP P.r (rep x) := (dies_iff _ _).2 ht
  obtain ⟨k, hk⟩ := p_odd P hp2
  have hq : cm (conjZ P.q) P.q = ((p : ℤ), 0) := by rw [cm_comm, cm_conjZ, P.hq]
  obtain ⟨w, hw, hxw⟩ := divideP (fun z hz => zdiv p hp5 P.hr P.hq P.hq0 hz) hq hk (by rw [R_rep]; exact mem_ring x) hd
  refine ⟨⟨R φ w, hw⟩, Subtype.ext ?_⟩
  push_cast
  rw [← R_rep x, hxw, coe_scl, Quaternion.coe_mul_eq_smul]

/-- **Every quaternion over `ZMod p` is the image of an icosian.** -/
theorem rho_surj (hp2 : p ≠ 2) (Q : Quaternion (ZMod p)) : ∃ x : IR, rho P hp2 x = Q := by
  let w : Q8 := ⟨(((Q.re.val : ℕ) : ℤ), 0), (((Q.imI.val : ℕ) : ℤ), 0), (((Q.imJ.val : ℕ) : ℤ), 0), (((Q.imK.val : ℕ) : ℤ), 0)⟩
  refine ⟨⟨R φ w.twice, twice_mem w⟩, ?_⟩
  rw [rho_apply, rep_eq (x := ⟨R φ w.twice, twice_mem w⟩) rfl, toH_twice, smul_smul, inv_mul_cancel₀ (two_ne hp2), one_smul]
  ext <;> simp [toH, rdp, w]

variable (σ τ : ZMod p) (hst : σ ^ 2 + τ ^ 2 = -1)

/-- **The icosians modulo the prime, as `2 × 2` matrices.** -/
def Phi (hp2 : p ≠ 2) : IR →+* Matrix (Fin 2) (Fin 2) (ZMod p) := (RH.DLadder.Four.phi0 σ τ hst).comp (rho P hp2)

theorem Phi_det (hp2 : p ≠ 2) (x : IR) : (Phi P σ τ hst hp2 x).det = rdp P.r (nrdZ x) := by
  simp only [Phi, RingHom.comp_apply]; rw [RH.DLadder.Four.phi0_det, normSq_rho]

theorem Phi_surj (hp2 : p ≠ 2) (M : Matrix (Fin 2) (Fin 2) (ZMod p)) : ∃ x : IR, Phi P σ τ hst hp2 x = M := by
  obtain ⟨Q, hQ⟩ := RH.DLadder.Four.phi0_surj (two_ne hp2) σ τ hst M
  obtain ⟨x, hx⟩ := rho_surj P hp2 Q
  exact ⟨x, by simp only [Phi, RingHom.comp_apply, hx, hQ]⟩

theorem Phi_scl (hp2 : p ≠ 2) : Phi P σ τ hst hp2 (scl P.q) = 0 := by
  simp only [Phi, RingHom.comp_apply, rho_scl, P.hq0]; simp

theorem nrdZ_ne_of_dvd (hp5 : p ≠ 5) {g w : IR} (hg : nrdZ g = P.q) (hw : g = scl P.q * w) : False := by
  have h := congrArg normN (congrArg nrdZ hw)
  rw [hg, nrdZ_mul, nrdZ_scl, normN_cm, normN_cm, P.hq] at h
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (p : ℤ) ≠ 0 := by positivity
  have : (p : ℤ) * (normN (nrdZ w)) = 1 := by apply mul_left_cancel₀ hp0; linear_combination -h
  have := Int.eq_one_of_mul_eq_one_right (by positivity) this
  omega

theorem Phi_ne_zero (hp2 : p ≠ 2) (hp5 : p ≠ 5) {g : IR} (hg : nrdZ g = P.q) : Phi P σ τ hst hp2 g ≠ 0 := by
  intro h
  have h0 : rho P hp2 g = 0 := RH.DLadder.Four.phi0_eq_zero (two_ne hp2) σ τ hst _ h
  obtain ⟨w, hw⟩ := rho_eq_zero P hp2 hp5 h0
  exact nrdZ_ne_of_dvd P hp5 hg hw

/-! ### The scalar units `φᵏ` -/

theorem zpow_smul_mem : ∀ k : ℤ, (φ ^ k) • (1 : Quaternion ℝ) ∈ icosianRing := by
  intro k
  induction k using Int.induction_on with
  | zero => simpa using one_mem_ring
  | succ n ih =>
    rw [zpow_add_one₀ goldenRatio_ne_zero, mul_comm, mul_smul]; exact phi_smul_mem ih
  | pred n ih =>
    rw [zpow_sub_one₀ goldenRatio_ne_zero, mul_comm, mul_smul]; exact phi_inv_smul_mem ih

/-- The scalar unit `φᵏ`. -/
def uscl (k : ℤ) : IR := ⟨(φ ^ k) • (1 : Quaternion ℝ), zpow_smul_mem k⟩

theorem coe_uscl (k : ℤ) : ((uscl k : IR) : Quaternion ℝ) = ((φ ^ k : ℝ) : Quaternion ℝ) := by
  show (φ ^ k) • (1 : Quaternion ℝ) = _
  rw [← Quaternion.coe_mul_eq_smul, mul_one]

theorem uscl_mul_neg (k : ℤ) : uscl k * uscl (-k) = 1 :=
  Subtype.ext (by push_cast; rw [coe_uscl, coe_uscl, ← Quaternion.coe_mul, ← zpow_add₀ goldenRatio_ne_zero]; simp)

theorem sq_zpow_phi (m : ℤ) : (φ ^ m) ^ 2 = (φ ^ 2) ^ m := by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast φ 2, ← zpow_mul, mul_comm]

theorem scl_central (z : Z2) (a b : IR) : a * (scl z * b) = scl z * (a * b) := by
  rw [← mul_assoc, ← scl_comm, mul_assoc]

theorem hstar_scl (z : Z2) : hstar (scl z) = scl z := Subtype.ext (by rw [coe_hstar, coe_scl, Quaternion.star_coe])

theorem normSq_pos' {a : Quaternion ℝ} (h : a ≠ 0) : 0 < Quaternion.normSq a :=
  lt_of_le_of_ne Quaternion.normSq_nonneg (fun h0 => h (Quaternion.normSq_eq_zero.1 h0.symm))

/-! ### The right gcd with `q` -/

theorem NI_scl_q : NI (scl P.q) = p * p := by
  have h := NI_int (scl P.q)
  rw [nrdZ_scl, normN_cm, P.hq] at h
  exact_mod_cast h

theorem normN_of_NI {x : IR} {n : ℕ} (h : NI x = n) : normN (nrdZ x) = n := by rw [← NI_int, h]

/-- **The right gcd of `x` and `q`**, when the prime divides `nrd x`: a step of norm `q`, or `q` itself. -/
theorem gcd_cases (hp5 : p ≠ 5) (x : IR) (hx : rdp P.r (nrdZ x) = 0) :
    (∃ y g : IR, nrdZ g = P.q ∧ x = y * g) ∨ ∃ w : IR, x = w * scl P.q := by
  obtain ⟨d, a, b, u, v, hd, hxu, hqv⟩ := bezout _ x (scl P.q) rfl
  have hNq := NI_scl_q P
  have hNd : NI d ∣ p ^ 2 := ⟨NI v, by rw [pow_two, ← hNq, hqv, NI_mul, mul_comm]⟩
  obtain ⟨i, hi, hdi⟩ := (Nat.dvd_prime_pow hp.out).1 hNd
  have hp1 := hp.out.one_lt
  interval_cases i
  · -- `N d = 1`: impossible
    exfalso
    have hn1 : normN (nrdZ d) = 1 := normN_of_NI (by simpa using hdi)
    obtain ⟨he, -⟩ := inv_of_normN_one hn1
    set e := scl (conjZ (nrdZ d)) * hstar d
    have h1 : (1 : IR) = (e * a) * x + (e * b) * scl P.q := by rw [← he, hd]; noncomm_ring
    obtain ⟨m, hm⟩ := zdiv p hp5 P.hr P.hq P.hq0 hx
    have hxx : x * hstar x = scl P.q * scl m := by rw [self_mul_hstar, hm, scl_mul]
    have hsx : hstar x = scl P.q * ((e * a) * scl m + (e * b) * hstar x) := by
      calc hstar x = ((e * a) * x + (e * b) * scl P.q) * hstar x := by rw [← h1, one_mul]
        _ = (e * a) * (x * hstar x) + (e * b) * (scl P.q * hstar x) := by noncomm_ring
        _ = _ := by rw [hxx, scl_central, scl_central, mul_add]
    set W := (e * a) * scl m + (e * b) * hstar x
    have hx2 : x = hstar W * scl P.q := by
      rw [← hstar_hstar x, hsx, hstar_mul, hstar_scl]
    have h3 : (1 : IR) = ((e * a) * hstar W + e * b) * scl P.q := by
      rw [h1]; nth_rewrite 1 [hx2]; noncomm_ring
    have h4 := congrArg NI h3
    rw [NI_one, NI_mul, hNq] at h4
    rcases Nat.eq_zero_or_pos (NI ((e * a) * hstar W + e * b)) with h5 | h5
    · rw [h5] at h4; omega
    · nlinarith
  · -- `N d = p`: a step
    left
    have hdp : NI d = p := by simpa using hdi
    have hn : normN (nrdZ d) = p := normN_of_NI hdp
    have hd0 : d ≠ 0 := by
      intro h; rw [h, (NI_eq_zero 0).2 rfl] at hdp; exact hp.out.ne_zero hdp.symm
    have hvd : cm (nrdZ v) (nrdZ d) = cm P.q P.q := by rw [← nrdZ_mul, ← hqv, nrdZ_scl]
    have hother : rdp (1 - P.r) (nrdZ d) ≠ 0 := by
      intro h0
      have := congrArg (rdp (1 - P.r)) hvd
      rw [rdp_cm P.hr', rdp_cm P.hr', h0, mul_zero] at this
      exact P.other hp5 (mul_self_eq_zero.1 this.symm)
    have hrd : rdp P.r (nrdZ d) = 0 := by
      have h := normN_mod P.hr (nrdZ d)
      rw [hn] at h
      have hz : (((p : ℕ) : ℤ) : ZMod p) = 0 := by simp
      rw [hz] at h
      exact (mul_eq_zero.1 h.symm).resolve_right hother
    obtain ⟨ε, hε⟩ := zdiv p hp5 P.hr P.hq P.hq0 hrd
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hε1 : normN ε = 1 := by
      have h := congrArg normN hε
      rw [normN_cm, hn, P.hq] at h
      exact mul_left_cancel₀ hp0 (by linarith)
    have hgd : 0 < gold (nrdZ d) := by
      rw [gold_nrdZ]; exact normSq_pos' (fun h => hd0 (Subtype.ext h))
    have hεpos : 0 < gold ε := by
      have h1 : gold (nrdZ d) = gold P.q * gold ε := by rw [hε, gold_cm]
      by_contra hc; push Not at hc
      have := mul_nonpos_of_nonneg_of_nonpos P.hpos.le hc
      linarith
    obtain ⟨k, hk⟩ := tot_pos_unit hε1 hεpos
    refine ⟨u * uscl k, uscl (-k) * d, ?_, ?_⟩
    · apply gold_injective
      rw [gold_nrdZ]
      push_cast
      rw [map_mul, coe_uscl, Quaternion.normSq_coe, ← gold_nrdZ, hε, gold_cm, hk, sq_zpow_phi]
      have : (φ ^ 2) ^ (-k) * (φ ^ 2) ^ k = 1 := by
        rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (pow_ne_zero 2 goldenRatio_ne_zero))]
      calc (φ ^ 2) ^ (-k) * (gold P.q * (φ ^ 2) ^ k) = gold P.q * ((φ ^ 2) ^ (-k) * (φ ^ 2) ^ k) := by ring
        _ = gold P.q := by rw [this, mul_one]
    · rw [mul_assoc, ← mul_assoc (uscl k), uscl_mul_neg, one_mul]; exact hxu
  · -- `N d = p²`: `q` itself
    right
    have hv : NI v = 1 := by
      have h := congrArg NI hqv
      rw [NI_mul, hNq, show NI d = p ^ 2 from hdi] at h
      have h2 : p * p * NI v = p * p * 1 := by nlinarith
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.out.pos hp.out.pos) h2
    obtain ⟨hev, -⟩ := inv_of_normN_one (normN_of_NI hv)
    set e := scl (conjZ (nrdZ v)) * hstar v
    have hde : d = e * scl P.q := by rw [hqv, ← mul_assoc, hev, one_mul]
    exact ⟨u * e, by rw [hxu, hde, ← mul_assoc]⟩

/-- **There is an icosian of reduced norm `q`.** -/
theorem exists_norm_q (hp2 : p ≠ 2) (hp5 : p ≠ 5) : ∃ g : IR, nrdZ g = P.q := by
  obtain ⟨σ, τ, hst⟩ := ZMod.sq_add_sq p (-1)
  obtain ⟨x, hx⟩ := Phi_surj P σ τ hst hp2 !![1, 0; 0, 0]
  have hdet : rdp P.r (nrdZ x) = 0 := by rw [← Phi_det P σ τ hst hp2, hx]; simp [Matrix.det_fin_two_of]
  rcases gcd_cases P hp5 x hdet with ⟨y, g, hg, -⟩ | ⟨w, hw⟩
  · exact ⟨g, hg⟩
  · exfalso
    have h : Phi P σ τ hst hp2 x = 0 := by rw [hw, map_mul, Phi_scl, mul_zero]
    rw [hx] at h
    have := congrFun (congrFun h 0) 0
    simp at this

/-- **If the prime divides `nrd x`, then `x` has a right factor of norm `q`.** -/
theorem cover (hp2 : p ≠ 2) (hp5 : p ≠ 5) (x : IR) (hx : rdp P.r (nrdZ x) = 0) : ∃ y g : IR, nrdZ g = P.q ∧ x = y * g := by
  rcases gcd_cases P hp5 x hx with h | ⟨w, hw⟩
  · exact h
  · obtain ⟨g₀, hg₀⟩ := exists_norm_q P hp2 hp5
    exact ⟨w * hstar g₀, g₀, hg₀, by rw [hw, mul_assoc, hstar_mul_self, hg₀]⟩

/-- **Two steps of norm `q` are unit multiples of each other, or generate the unit left ideal.** -/
theorem assoc_or_coprime {g g' : IR} (hg : nrdZ g = P.q) (hg' : nrdZ g' = P.q) :
    (∃ c : IR, nrdZ c = (1, 0) ∧ g' = c * g) ∨ ∃ a b : IR, 1 = a * g + b * g' := by
  obtain ⟨d, a, b, u, v, hd, hgu, hgv⟩ := bezout _ g g' rfl
  have hNg : NI g = p := by have := NI_int g; rw [hg, P.hq] at this; exact_mod_cast this
  have h1 : NI d ∣ p := ⟨NI u, by rw [← hNg, hgu, NI_mul, mul_comm]⟩
  rcases (Nat.dvd_prime hp.out).1 h1 with h | h
  · right
    obtain ⟨he, -⟩ := inv_of_normN_one (normN_of_NI h)
    exact ⟨(scl (conjZ (nrdZ d)) * hstar d) * a, (scl (conjZ (nrdZ d)) * hstar d) * b, by rw [← he, hd]; noncomm_ring⟩
  · left
    have hu : NI u = 1 := by
      have := congrArg NI hgu
      rw [NI_mul, hNg, h] at this
      exact Nat.eq_of_mul_eq_mul_right hp.out.pos (by linarith : NI u * p = 1 * p)
    have hv : NI v = 1 := by
      have := congrArg NI hgv
      have hNg' : NI g' = p := by have := NI_int g'; rw [hg', P.hq] at this; exact_mod_cast this
      rw [NI_mul, hNg', h] at this
      exact Nat.eq_of_mul_eq_mul_right hp.out.pos (by linarith : NI v * p = 1 * p)
    have hu1 := normN_of_NI hu
    obtain ⟨heu, -⟩ := inv_of_normN_one hu1
    set eu := scl (conjZ (nrdZ u)) * hstar u
    have hd0 : 0 < gold (nrdZ d) := by
      have hdp : NI d = p := h
      have hd0 : d ≠ 0 := by intro h0; rw [h0, (NI_eq_zero 0).2 rfl] at hdp; exact hp.out.ne_zero hdp.symm
      rw [gold_nrdZ]; exact normSq_pos' (fun h0 => hd0 (Subtype.ext h0))
    have huv : gold (nrdZ u) = gold (nrdZ v) := by
      have e1 : gold (nrdZ g) = gold (nrdZ u) * gold (nrdZ d) := by rw [hgu, nrdZ_mul, gold_cm]
      have e2 : gold (nrdZ g') = gold (nrdZ v) * gold (nrdZ d) := by rw [hgv, nrdZ_mul, gold_cm]
      rw [hg] at e1; rw [hg'] at e2
      exact mul_right_cancel₀ hd0.ne' (e1.symm.trans e2)
    refine ⟨v * eu, ?_, ?_⟩
    · apply gold_injective
      rw [nrdZ_mul, nrdZ_mul, nrdZ_scl, nrdZ_hstar, gold_cm, gold_cm, gold_cm, gold_conjZ, gold_one, ← huv]
      have h2 : gold (nrdZ u) * gold' (nrdZ u) = 1 := by rw [gold_mul_gold', hu1]; norm_num
      calc gold (nrdZ u) * (gold' (nrdZ u) * gold' (nrdZ u) * gold (nrdZ u))
          = (gold (nrdZ u) * gold' (nrdZ u)) ^ 2 := by ring
        _ = 1 := by rw [h2]; norm_num
    · calc g' = v * d := hgv
        _ = v * (eu * u) * d := by rw [heu, mul_one]
        _ = v * eu * g := by rw [hgu]; noncomm_ring

/-! ### The finite sets of icosians of one reduced norm -/

theorem vecOf_injective : Function.Injective vecOf := fun x y h =>
  Subtype.ext (by rw [← R_rep x, ← R_rep y, rep, rep, h])

theorem qi_vecOf (x : IR) : vecOf x ⬝ᵥ (E₈ *ᵥ vecOf x) = 2 * (nrdZ x).1 := by
  have h1 := nrd_fst_fold (vecOf x)
  have h2 := nrdRaw_eq x
  change (rep x).nrdRaw.1 = _ at h1
  rw [h2] at h1
  simp only at h1
  show RH.DLadder.Qi (vecOf x) = _
  omega

theorem finite_nrd (z : Z2) : {x : IR | nrdZ x = z}.Finite := by
  apply ((shell_finite (2 * z.1)).preimage vecOf_injective.injOn).subset
  intro x hx
  simp only [Set.mem_preimage, Set.mem_setOf_eq]
  rw [qi_vecOf, show nrdZ x = z from hx]

/-- The icosians of reduced norm `z`. -/
def Tn (z : Z2) : Finset IR := (finite_nrd z).toFinset

theorem mem_Tn {z : Z2} {x : IR} : x ∈ Tn z ↔ nrdZ x = z := by simp [Tn]

/-- **The 120 units.** -/
theorem card_Tn_one : (Tn (1, 0)).card = 120 := by
  have h : ((Tn (1, 0) : Finset IR) : Set IR) = {x | nrdZ x = (1, 0)} := by ext; simp [mem_Tn]
  rw [← Set.ncard_coe_finset, h, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  have e : (Subtype.val '' {x : IR | nrdZ x = (1, 0)}) = Uset φ := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 : Quaternion.normSq (x : Quaternion ℝ) = 1 := by
        rw [← gold_nrdZ, show nrdZ x = (1, 0) from hx, gold_one]
      exact unit_of_norm_one (mem_ring x) h1
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨R φ u, unit_mem hu⟩, ?_, rfl⟩
      show nrdZ ⟨R φ u, unit_mem hu⟩ = (1, 0)
      apply gold_injective
      rw [gold_nrdZ, gold_one]
      exact units_normSq_one_vendored φ goldenRatio_sq u hu
  rw [e, Uset_ncard_vendored]

/-! ### The count -/

theorem mul_right_cancel_IR {a b g : IR} (hg : g ≠ 0) (h : a * g = b * g) : a = b := by
  have hg' : (g : Quaternion ℝ) ≠ 0 := fun h0 => hg (Subtype.ext h0)
  exact Subtype.ext (mul_right_cancel₀ hg' (by have := congrArg Subtype.val h; push_cast at this; exact this))

theorem nrdZ_ne_zero {g : IR} (hg : nrdZ g = P.q) : g ≠ 0 := by
  intro h
  have := P.hpos
  rw [← hg, gold_nrdZ, h] at this
  simp at this

theorem card_ker_Phi (hp2 : p ≠ 2) (hp5 : p ≠ 5) {g : IR} (hg : nrdZ g = P.q) :
    (Finset.univ.filter (fun v : Fin 2 → ZMod p => (Phi P σ τ hst hp2 g).mulVec v = 0)).card = p := by
  apply RH.DLadder.Four.card_ker_matrix _ (Phi_ne_zero P σ τ hst hp2 hp5 hg)
  rw [Phi_det, hg, P.hq0]

/-- **Each nonzero vector is killed by exactly one unit orbit of steps: 120 of them.** -/
theorem card_A (hp2 : p ≠ 2) (hp5 : p ≠ 5) (v : Fin 2 → ZMod p) (hv : v ≠ 0) :
    ((Tn P.q).filter (fun g : IR => (Phi P σ τ hst hp2 g).mulVec v = 0)).card = 120 := by
  classical
  have hex : ∃ g₀ ∈ Tn P.q, (Phi P σ τ hst hp2 g₀).mulVec v = 0 := by
    obtain ⟨x, hx⟩ := Phi_surj P σ τ hst hp2 !![v 1, -v 0; 0, 0]
    have hdetx : rdp P.r (nrdZ x) = 0 := by
      rw [← Phi_det P σ τ hst hp2, hx]; simp [Matrix.det_fin_two_of]
    obtain ⟨y, g, hg, hxy⟩ := cover P hp2 hp5 x hdetx
    refine ⟨g, mem_Tn.2 hg, ?_⟩
    have hNne : (!![v 1, -v 0; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)) ≠ 0 := by
      intro h
      apply hv
      have h00 := congrFun (congrFun h 0) 0
      have h01 := congrFun (congrFun h 0) 1
      simp at h00 h01
      ext i; fin_cases i <;> simp [h00, h01]
    have hNdet : (!![v 1, -v 0; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 0 := by simp [Matrix.det_fin_two_of]
    have hKx := RH.DLadder.Four.card_ker_matrix _ hNne hNdet
    have hKg := card_ker_Phi P σ τ hst hp2 hp5 hg
    have hsub : Finset.univ.filter (fun w : Fin 2 → ZMod p => (Phi P σ τ hst hp2 g).mulVec w = 0) ⊆
        Finset.univ.filter (fun w : Fin 2 → ZMod p => (!![v 1, -v 0; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec w = 0) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [← hx, hxy, map_mul, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hKx, hKg])
    have hvmem : v ∈ Finset.univ.filter
        (fun w : Fin 2 → ZMod p => (!![v 1, -v 0; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec w = 0) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    rw [← heq] at hvmem
    simpa using hvmem
  obtain ⟨g₀, hg₀, hv₀⟩ := hex
  have hg₀n := mem_Tn.1 hg₀
  have hg0 := nrdZ_ne_zero P hg₀n
  have e : (Tn P.q).filter (fun g : IR => (Phi P σ τ hst hp2 g).mulVec v = 0) = (Tn (1, 0)).image (fun c => c * g₀) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hg, hgv⟩
      rcases assoc_or_coprime P hg₀n (mem_Tn.1 hg) with ⟨c, hc, hgc⟩ | ⟨a, b, h1⟩
      · exact ⟨c, mem_Tn.2 hc, hgc.symm⟩
      · exfalso
        apply hv
        have := congrArg (fun z : IR => (Phi P σ τ hst hp2 z).mulVec v) h1
        simp only [map_one, Matrix.one_mulVec, map_add, map_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
          hv₀, hgv, Matrix.mulVec_zero, add_zero] at this
        exact this
    · rintro ⟨c, hc, rfl⟩
      refine ⟨mem_Tn.2 (by rw [nrdZ_mul, mem_Tn.1 hc, hg₀n]; exact Prod.ext (by simp [cm]) (by simp [cm])), ?_⟩
      rw [map_mul, ← Matrix.mulVec_mulVec, hv₀, Matrix.mulVec_zero]
  rw [e, Finset.card_image_of_injective _ (fun c c' h => mul_right_cancel_IR hg0 h), card_Tn_one]

/-- **`120 (p + 1)` icosians of reduced norm `q`.** -/
theorem card_T (hp2 : p ≠ 2) (hp5 : p ≠ 5) : (Tn P.q).card = 120 * (p + 1) := by
  classical
  obtain ⟨σ, τ, hst⟩ := ZMod.sq_add_sq p (-1)
  let Vnz : Finset (Fin 2 → ZMod p) := Finset.univ.filter (fun v => v ≠ 0)
  have hVnz : Vnz.card = p ^ 2 - 1 := by
    have h1 : (Finset.univ : Finset (Fin 2 → ZMod p)).card = p ^ 2 := by simp [ZMod.card]
    have h2' : Vnz = (Finset.univ : Finset (Fin 2 → ZMod p)).erase 0 := by ext v; simp [Vnz]
    rw [h2', Finset.card_erase_of_mem (Finset.mem_univ _), h1]
  have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := Tn P.q) (t := Vnz) (fun (g : IR) (v : Fin 2 → ZMod p) => (Phi P σ τ hst hp2 g).mulVec v = 0)
  have hL : ∀ g ∈ Tn P.q, (Finset.bipartiteAbove (fun (g : IR) (v : Fin 2 → ZMod p) =>
      (Phi P σ τ hst hp2 g).mulVec v = 0) Vnz g).card = p - 1 := by
    intro g hg
    have hK := card_ker_Phi P σ τ hst hp2 hp5 (mem_Tn.1 hg)
    have e : Finset.bipartiteAbove (fun (g : IR) (v : Fin 2 → ZMod p) => (Phi P σ τ hst hp2 g).mulVec v = 0) Vnz g =
        (Finset.univ.filter (fun v : Fin 2 → ZMod p => (Phi P σ τ hst hp2 g).mulVec v = 0)).erase 0 := by
      ext v; simp [Finset.bipartiteAbove, Vnz, and_comm]
    rw [e, Finset.card_erase_of_mem (by simp), hK]
  have hR : ∀ v ∈ Vnz, (Finset.bipartiteBelow (fun (g : IR) (v : Fin 2 → ZMod p) =>
      (Phi P σ τ hst hp2 g).mulVec v = 0) (Tn P.q) v).card = 120 := by
    intro v hv
    have hv0 : v ≠ 0 := by simpa [Vnz] using hv
    exact card_A P σ τ hst hp2 hp5 v hv0
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_const, Finset.sum_const, smul_eq_mul,
    smul_eq_mul, hVnz] at key
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hle : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.out.pos
  have hne : ((p : ℤ) - 1) ≠ 0 := by have := hp.out.two_le; omega
  have key' : ((Tn P.q).card : ℤ) * ((p : ℤ) - 1) = 120 * ((p : ℤ) ^ 2 - 1) := by
    have := congrArg (Nat.cast : ℕ → ℤ) key
    push_cast [Nat.cast_sub hp1, Nat.cast_sub hle] at this
    linarith
  have : ((Tn P.q).card : ℤ) = 120 * ((p : ℤ) + 1) := by
    apply mul_right_cancel₀ hne
    linear_combination key'
  exact_mod_cast this

end RH.GoldenLadder

end
