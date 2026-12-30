import Vendor.Whole.Dec27.SeedShell.ShellFiftyFive

/-!
# Icosians of norm a split prime: two steps and a unit

**What the tree had**, used here by name: at the prime 11, every icosian of squared length 11 is `(2 + ζ)(2 + ξ²) u` for one pair
of fifth-turns and one unit, and there are `120 · 12 · 12` of them (`RH.SeedShell.norm_eleven`, `norm_eleven_ncard`, with the
division `factor`, the collision test `point_inj`, and the facts `gold`, `scale`, `R_scale`, `gold_cm`, `gold_smul_mem`,
`twice_mem`, `conj_mul_mem`, `normSq_R`, `gold_injective`, `unit_of_norm_one`, `unit_mem`, `star_mem`, `mem_iff`); the fold of
`E₈` onto the icosian ring (`RH.Connect.H4Fold.icosianRing`, `icosianRing_mul_mem`).

That proof is written for 11 only. Here it is written once for every rational prime `p` that splits in `ℤ[φ]` as `p = q_A q_B`:

* `rdp`, `DiesP`, `KillsP`: an icosian read modulo the prime of `ℤ[φ]` at a root `r` of `x² = x + 1` modulo `p`.
* **`null_of_chart`**: a list of lines meets every null vector modulo `p` once it meets the null vectors of three charts,
  `(1, b, c, d)`, `(0, 1, c, d)`, `(0, 0, 1, d)`; the check is `p³ + p² + p` cases, not `p⁴`.
* **`dies_cancel`**: modulo a prime of `ℤ[φ]`, the icosians reduce to quaternions over `ZMod p`, and a right factor whose norm is a
  unit there cancels (`toH`, `toH_mulRaw`, `normSq_toH`).
* `SplitPrime p`: the finite data of a split prime: the two roots, the two factors with their division rules, the two lists of
  steps, and the finite checks on them.
* **`SplitPrime.norm_split`**, **`SplitPrime.norm_ncard`**: every icosian of squared length `p` is `a b u` for one step `a` of the
  first kind, one `b` of the second and one unit `u`, and there are `120 · |S_A| · |S_B|` of them.

**What it teaches.** The count at a split prime is a product because the two primes above it are apart: modulo one of them a step of
the other kind is invertible, so it cannot hide a collision. The finite part is the same three checks at every prime: the steps
cover the null lines, two steps of one kind never agree modulo their prime, and the norm of the other kind is a unit there.

**Triviality check.** `null_of_chart` is scaling by the first coordinate that is not zero; `dies_cancel` is `x b b̄ = N(b) x`. The
work is the division and collision argument of `ShellFiftyFive.lean`, carried over from 11 to every split prime.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GoldenLadder

open GoldenIcosian RH.Connect.H4Fold RH.SeedShell Real

local notation "φ" => goldenRatio

/-! ### Reading modulo a prime above `p` -/

section Mod

variable {p : ℕ}

/-- `a + bφ` read modulo `p` at a root `r` of `x² = x + 1`. -/
def rdp (r : ZMod p) (z : Z2) : ZMod p := z.1 + z.2 * r

theorem rdp_add (r : ZMod p) (x y : Z2) : rdp r (x + y) = rdp r x + rdp r y := by
  simp only [rdp, Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem rdp_sub (r : ZMod p) (x y : Z2) : rdp r (x - y) = rdp r x - rdp r y := by
  simp only [rdp, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

theorem rdp_neg (r : ZMod p) (x : Z2) : rdp r (-x) = -rdp r x := by
  simp only [rdp, Prod.fst_neg, Prod.snd_neg]; push_cast; ring

theorem rdp_cm {r : ZMod p} (hr : r ^ 2 = r + 1) (x y : Z2) : rdp r (cm x y) = rdp r x * rdp r y := by
  simp only [rdp, cm]; push_cast; linear_combination (-(x.2 : ZMod p) * y.2) * hr

/-- All four coordinates vanish modulo the prime of `r`. -/
def DiesP (r : ZMod p) (x : Q8) : Prop := rdp r x.x0 = 0 ∧ rdp r x.x1 = 0 ∧ rdp r x.x2 = 0 ∧ rdp r x.x3 = 0

instance (r : ZMod p) (x : Q8) : Decidable (DiesP r x) := by unfold DiesP; infer_instance

/-- `s̄ x` vanishes, in coordinates modulo `p`. -/
def KillsP (s : ZMod p × ZMod p × ZMod p × ZMod p) (a b c d : ZMod p) : Prop :=
  s.1 * a + s.2.1 * b + s.2.2.1 * c + s.2.2.2 * d = 0 ∧ s.1 * b - s.2.1 * a - s.2.2.1 * d + s.2.2.2 * c = 0 ∧
    s.1 * c + s.2.1 * d - s.2.2.1 * a - s.2.2.2 * b = 0 ∧ s.1 * d - s.2.1 * c + s.2.2.1 * b - s.2.2.2 * a = 0

instance (s : ZMod p × ZMod p × ZMod p × ZMod p) (a b c d : ZMod p) : Decidable (KillsP s a b c d) := by
  unfold KillsP; infer_instance

/-- An icosian modulo the prime of `r`. -/
def rdqp (r : ZMod p) (x : Q8) : ZMod p × ZMod p × ZMod p × ZMod p := (rdp r x.x0, rdp r x.x1, rdp r x.x2, rdp r x.x3)

theorem kills_smul (s : ZMod p × ZMod p × ZMod p × ZMod p) (l a b c d : ZMod p) (h : KillsP s a b c d) :
    KillsP s (l * a) (l * b) (l * c) (l * d) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ⟨by linear_combination l * h0, by linear_combination l * h1, by linear_combination l * h2, by linear_combination l * h3⟩

theorem kills_zero (s : ZMod p × ZMod p × ZMod p × ZMod p) : KillsP s 0 0 0 0 := by
  simp only [KillsP, mul_zero, sub_zero, add_zero, and_self]

/-- **Three charts are enough**: lines that kill the null vectors `(1, b, c, d)`, `(0, 1, c, d)` and `(0, 0, 1, d)` kill every null
vector, since a null vector is a multiple of one of those and the conditions are linear. -/
theorem null_of_chart [Fact p.Prime] {S : List (ZMod p × ZMod p × ZMod p × ZMod p)} (hS : S ≠ [])
    (h1 : ∀ b c d : ZMod p, 1 + b * b + c * c + d * d = 0 → ∃ s ∈ S, KillsP s 1 b c d)
    (h2 : ∀ c d : ZMod p, 1 + c * c + d * d = 0 → ∃ s ∈ S, KillsP s 0 1 c d)
    (h3 : ∀ d : ZMod p, 1 + d * d = 0 → ∃ s ∈ S, KillsP s 0 0 1 d) :
    ∀ a b c d : ZMod p, a * a + b * b + c * c + d * d = 0 → ∃ s ∈ S, KillsP s a b c d := by
  intro a b c d h
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      by_cases hc : c = 0
      · subst hc
        have hd : d = 0 := mul_self_eq_zero.1 (by linear_combination h)
        subst hd
        obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil S hS
        exact ⟨s, hs, kills_zero s⟩
      · obtain ⟨s, hs, hk⟩ := h3 (d * c⁻¹) (by field_simp; linear_combination h)
        refine ⟨s, hs, ?_⟩
        have e : c * (d * c⁻¹) = d := by field_simp
        have := kills_smul s c 0 0 1 (d * c⁻¹) hk
        rwa [mul_zero, mul_one, e] at this
    · obtain ⟨s, hs, hk⟩ := h2 (c * b⁻¹) (d * b⁻¹) (by field_simp; linear_combination h)
      refine ⟨s, hs, ?_⟩
      have e1 : b * (c * b⁻¹) = c := by field_simp
      have e2 : b * (d * b⁻¹) = d := by field_simp
      have := kills_smul s b 0 1 (c * b⁻¹) (d * b⁻¹) hk
      rwa [mul_zero, mul_one, e1, e2] at this
  · obtain ⟨s, hs, hk⟩ := h1 (b * a⁻¹) (c * a⁻¹) (d * a⁻¹) (by field_simp; linear_combination h)
    refine ⟨s, hs, ?_⟩
    have e1 : a * (b * a⁻¹) = b := by field_simp
    have e2 : a * (c * a⁻¹) = c := by field_simp
    have e3 : a * (d * a⁻¹) = d := by field_simp
    have := kills_smul s a 1 (b * a⁻¹) (c * a⁻¹) (d * a⁻¹) hk
    rwa [mul_one, e1, e2, e3] at this

/-! ### The icosians modulo a prime of `ℤ[φ]` are quaternions over `ZMod p` -/

/-- The icosian `x` read modulo the prime of `r`, as a quaternion over `ZMod p`. -/
def toH (r : ZMod p) (x : Q8) : Quaternion (ZMod p) := ⟨rdp r x.x0, rdp r x.x1, rdp r x.x2, rdp r x.x3⟩

theorem toH_mulRaw {r : ZMod p} (hr : r ^ 2 = r + 1) (x y : Q8) : toH r (x.mulRaw y) = toH r x * toH r y := by
  ext
  · rw [Quaternion.re_mul]; simp only [toH, Q8.mulRaw, rdp_add, rdp_sub, rdp_cm hr]
  · rw [Quaternion.imI_mul]; simp only [toH, Q8.mulRaw, rdp_add, rdp_sub, rdp_cm hr]
  · rw [Quaternion.imJ_mul]; simp only [toH, Q8.mulRaw, rdp_add, rdp_sub, rdp_cm hr]
  · rw [Quaternion.imK_mul]; simp only [toH, Q8.mulRaw, rdp_add, rdp_sub, rdp_cm hr]

theorem normSq_toH {r : ZMod p} (hr : r ^ 2 = r + 1) (x : Q8) : Quaternion.normSq (toH r x) = rdp r x.nrdRaw := by
  rw [Quaternion.normSq_def']
  simp only [toH, Q8.nrdRaw, rdp_add, rdp_cm hr]; ring

theorem dies_iff (r : ZMod p) (x : Q8) : DiesP r x ↔ toH r x = 0 := by
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    ext
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro h
    exact ⟨congrArg QuaternionAlgebra.re h, congrArg QuaternionAlgebra.imI h, congrArg QuaternionAlgebra.imJ h,
      congrArg QuaternionAlgebra.imK h⟩

/-- **A right factor of unit norm cancels** modulo a prime of `ℤ[φ]`: `x b b̄ = N(b) x`. -/
theorem dies_cancel [Fact p.Prime] {r : ZMod p} (hr : r ^ 2 = r + 1) {x b : Q8} (hb : rdp r b.nrdRaw ≠ 0)
    (h : DiesP r (x.mulRaw b)) : DiesP r x := by
  rw [dies_iff] at h ⊢
  rw [toH_mulRaw hr] at h
  have e : toH r x * (toH r b * star (toH r b)) = 0 := by rw [← mul_assoc, h, zero_mul]
  rw [Quaternion.self_mul_star, normSq_toH hr, Quaternion.mul_coe_eq_smul] at e
  exact (smul_eq_zero.1 e).resolve_left hb

end Mod

/-! ### Dividing by a prime above `p` -/

section Divide

variable {p : ℕ}

/-- An icosian that dies modulo the prime `q` above `p` is `q` times an icosian. -/
theorem divideP {r : ZMod p} {q q' : Z2} (hdiv : ∀ z, rdp r z = 0 → ∃ w, z = cm q w) (hq : cm q' q = ((p : ℤ), 0))
    {k : ℤ} (hk : (p : ℤ) = 2 * k + 1) {x : Q8} (hx : R φ x ∈ icosianRing) (hd : DiesP r x) :
    ∃ w, R φ w ∈ icosianRing ∧ R φ x = gold q • R φ w := by
  obtain ⟨w0, h0⟩ := hdiv _ hd.1
  obtain ⟨w1, h1⟩ := hdiv _ hd.2.1
  obtain ⟨w2, h2⟩ := hdiv _ hd.2.2.1
  obtain ⟨w3, h3⟩ := hdiv _ hd.2.2.2
  have hxw : x = scale q ⟨w0, w1, w2, w3⟩ := by cases x; simp only [scale] at *; subst h0 h1 h2 h3; rfl
  refine ⟨⟨w0, w1, w2, w3⟩, ?_, by rw [hxw, R_scale]⟩
  have hp : gold q' * gold q = p := by rw [← gold_cm, hq]; simp [gold]
  have m1 := gold_smul_mem q' hx
  rw [hxw, R_scale, smul_smul, hp] at m1
  have m2 := twice_mem ⟨w0, w1, w2, w3⟩
  rw [R_twice_vendored] at m2
  have hk' : (p : ℝ) - (k : ℝ) * 2 = 1 := by
    have := congrArg (Int.cast : ℤ → ℝ) hk; push_cast at this; linarith
  have e : R φ ⟨w0, w1, w2, w3⟩ = (p : ℝ) • R φ ⟨w0, w1, w2, w3⟩ - (k : ℤ) • ((2 : ℝ) • R φ ⟨w0, w1, w2, w3⟩) := by
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, ← sub_smul, hk', one_smul]
  rw [e]
  exact sub_mem m1 (AddSubgroup.zsmul_mem _ m2 _)

theorem dies_of_twiceP [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) {r : ZMod p} {x : Q8} (h : DiesP r x.twice) : DiesP r x := by
  have key : ∀ z : Z2, rdp r (z + z) = 0 → rdp r z = 0 := fun z hz => by
    rw [rdp_add, ← two_mul] at hz
    exact (mul_eq_zero.1 hz).resolve_left h2
  exact ⟨key _ h.1, key _ h.2.1, key _ h.2.2.1, key _ h.2.2.2⟩

/-- **One division.** If the prime divides the squared length of an icosian, one of the steps divides it from the left. -/
theorem factorP [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) {r : ZMod p} (hr : r ^ 2 = r + 1) {q q' : Z2}
    (hdiv : ∀ z, rdp r z = 0 → ∃ w, z = cm q w) (hq : cm q' q = ((p : ℤ), 0)) {k : ℤ} (hk : (p : ℤ) = 2 * k + 1) {S : List Q8}
    (hS : ∀ s ∈ S, R φ s ∈ icosianRing) (hN : ∀ s ∈ S, s.nrdRaw = cm (4, 0) q)
    (hnull : ∀ a b c d : ZMod p, a * a + b * b + c * c + d * d = 0 → ∃ s ∈ S.map (rdqp r), KillsP s a b c d) {x : Q8}
    (hx : R φ x ∈ icosianRing) (h0 : rdp r x.nrdRaw = 0) : ∃ s ∈ S, ∃ w, R φ w ∈ icosianRing ∧ R φ x = R φ s * R φ w := by
  have hsum : rdp r x.x0 * rdp r x.x0 + rdp r x.x1 * rdp r x.x1 + rdp r x.x2 * rdp r x.x2 + rdp r x.x3 * rdp r x.x3 = 0 := by
    rw [← h0]; simp only [Q8.nrdRaw, rdp_add, rdp_cm hr]
  obtain ⟨_, hs', hk'⟩ := hnull _ _ _ _ hsum
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hs'
  obtain ⟨t, ht, htw⟩ := conj_mul_mem (hS s hs) hx
  have hd : DiesP r t := by
    apply dies_of_twiceP h2
    rw [htw]
    obtain ⟨k0, k1, k2, k3⟩ := hk'
    simp only [rdqp] at k0 k1 k2 k3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Q8.mulRaw, Q8.conj, rdp_add, rdp_sub, rdp_cm hr, rdp_neg]
    · rw [← k0]; ring
    · rw [← k1]; ring
    · rw [← k2]; ring
    · rw [← k3]; ring
  have htm : R φ t ∈ icosianRing := by rw [ht]; exact icosianRing_mul_mem (star_mem (hS s hs)) hx
  obtain ⟨w, hw, hwt⟩ := divideP hdiv hq hk htm hd
  refine ⟨s, hs, w, hw, ?_⟩
  have hp : gold q' * gold q = p := by rw [← gold_cm, hq]; simp [gold]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hq0 : gold q ≠ 0 := fun h => by rw [h, mul_zero] at hp; exact hp0 hp.symm
  have hns : Quaternion.normSq (R φ s) = gold q := by rw [normSq_R, hN s hs, gold_cm]; simp [gold]
  apply smul_right_injective (Quaternion ℝ) hq0
  show gold q • R φ x = gold q • (R φ s * R φ w)
  rw [← mul_smul_comm, ← hwt, ht, ← mul_assoc, Quaternion.self_mul_star, hns, Quaternion.coe_mul_eq_smul]

theorem dies_of_smulP {r : ZMod p} (hr : r ^ 2 = r + 1) {q : Z2} (hq : rdp r q = 0) {x w : Q8} (h : R φ x = gold q • R φ w) :
    DiesP r x := by
  rw [← R_scale] at h
  rw [R_injective_phi_vendored h]
  simp only [DiesP, scale, rdp_cm hr, hq, zero_mul, and_self]

/-- If `a b = a' y` with `y` an icosian, then `ā' a b` dies modulo the prime of `a'`. -/
theorem dies_AP {r : ZMod p} (hr : r ^ 2 = r + 1) {a a' b : Q8} (h0 : rdp r a'.nrdRaw = 0) {y : Quaternion ℝ}
    (hy : y ∈ icosianRing) (h : R φ a * R φ b = R φ a' * y) : DiesP r ((a'.conj.mulRaw a).mulRaw b) := by
  obtain ⟨v, hv⟩ := (mem_iff y).1 hy
  refine dies_of_smulP hr h0 (w := (foldZ (toSRE v)).half) ?_
  rw [hv, R_mulRaw_vendored _ goldenRatio_sq, R_mulRaw_vendored _ goldenRatio_sq, R_conj_vendored, smul_mul_assoc, smul_smul,
    mul_assoc, h, ← mul_assoc (star (R φ a')), Quaternion.star_mul_self, Quaternion.coe_mul_eq_smul, smul_smul, normSq_R]
  congr 1; ring

/-- If `b = b' y` with `y` an icosian, then `b̄' b` dies modulo the prime of `b'`. -/
theorem dies_BP [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) {r : ZMod p} (hr : r ^ 2 = r + 1) {b b' : Q8} (h0 : rdp r b'.nrdRaw = 0)
    {y : Quaternion ℝ} (hy : y ∈ icosianRing) (h : R φ b = R φ b' * y) : DiesP r (b'.conj.mulRaw b) := by
  obtain ⟨v, hv⟩ := (mem_iff y).1 hy
  apply dies_of_twiceP h2
  refine dies_of_smulP hr h0 (w := (foldZ (toSRE v)).half) ?_
  rw [hv, R_twice_vendored, R_mulRaw_vendored _ goldenRatio_sq, R_conj_vendored, h, ← mul_assoc, Quaternion.star_mul_self,
    Quaternion.coe_mul_eq_smul, smul_smul, smul_smul, normSq_R]
  congr 1; ring

end Divide

/-! ### The steps: two and a multiple of a unit -/

theorem R_addInt (x : Q8) : R φ (addInt 2 x) = R φ x + R φ one0 + R φ one0 := by
  rw [← R_add_vendored, ← R_add_vendored]
  congr 1
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩ := x
  simp only [addInt, Q8.add, one0, one, zero, Q8.mk.injEq, Prod.mk_add_mk, Prod.mk.injEq]
  omega

/-- `2 + c u`, with `c` in `ℤ[φ]` and `u` a unit icosian, is an icosian. -/
theorem addStep_mem (c : Z2) {u : Q8} (hu : u ∈ units) : R φ (addInt 2 (scale c u)) ∈ icosianRing := by
  have h1 : R φ one0 ∈ icosianRing := unit_mem (by decide +kernel)
  rw [R_addInt]
  exact add_mem (add_mem (by rw [R_scale]; exact gold_smul_mem c (unit_mem hu)) h1) h1

/-! ### A split prime -/

/-- The finite data at a prime `p = N(q_A) = N(q_B)` that splits in `ℤ[φ]`: the roots `r_A`, `r_B` of `x² = x + 1` modulo `p` at which
`q_A`, `q_B` vanish, the division by each, the steps of each kind, and the checks: the steps cover the null lines modulo their prime,
two steps of one kind never agree there, and a step of the second kind has a norm that is a unit modulo the first prime. -/
structure SplitPrime (p : ℕ) where
  prime : p.Prime
  k : ℤ
  hk : (p : ℤ) = 2 * k + 1
  two : (2 : ZMod p) ≠ 0
  rA : ZMod p
  rB : ZMod p
  hrA : rA ^ 2 = rA + 1
  hrB : rB ^ 2 = rB + 1
  qA : Z2
  qB : Z2
  hq : cm qB qA = ((p : ℤ), 0)
  hqA : rdp rA qA = 0
  hqB : rdp rB qB = 0
  divA : ∀ z, rdp rA z = 0 → ∃ w, z = cm qA w
  divB : ∀ z, rdp rB z = 0 → ∃ w, z = cm qB w
  SA : List Q8
  SB : List Q8
  memA : ∀ s ∈ SA, R φ s ∈ icosianRing
  memB : ∀ s ∈ SB, R φ s ∈ icosianRing
  nA : ∀ s ∈ SA, s.nrdRaw = cm (4, 0) qA
  nB : ∀ s ∈ SB, s.nrdRaw = cm (4, 0) qB
  nullA : ∀ a b c d : ZMod p, a * a + b * b + c * c + d * d = 0 → ∃ s ∈ SA.map (rdqp rA), KillsP s a b c d
  nullB : ∀ a b c d : ZMod p, a * a + b * b + c * c + d * d = 0 → ∃ s ∈ SB.map (rdqp rB), KillsP s a b c d
  apartA : ∀ a ∈ SA, ∀ a' ∈ SA, DiesP rA (a'.conj.mulRaw a) → a = a'
  apartB : ∀ b ∈ SB, ∀ b' ∈ SB, DiesP rB (b'.conj.mulRaw b) → b = b'
  crossA : ∀ b ∈ SB, rdp rA b.nrdRaw ≠ 0
  ndA : SA.Nodup
  ndB : SB.Nodup

/-- The triples: a step of each kind and a unit. -/
def triplesP (SA SB : List Q8) : Finset (Q8 × Q8 × Q8) := SA.toFinset ×ˢ (SB.toFinset ×ˢ units.toFinset)

theorem mem_triplesP (SA SB : List Q8) (x : Q8 × Q8 × Q8) : x ∈ triplesP SA SB ↔ x.1 ∈ SA ∧ x.2.1 ∈ SB ∧ x.2.2 ∈ units := by
  simp [triplesP, Finset.mem_product]

theorem triplesP_card {SA SB : List Q8} (hA : SA.Nodup) (hB : SB.Nodup) :
    (triplesP SA SB).card = 120 * (SA.length * SB.length) := by
  rw [triplesP, Finset.card_product, Finset.card_product, List.toFinset_card_of_nodup hA, List.toFinset_card_of_nodup hB,
    List.toFinset_card_of_nodup units_nodup_vendored, units_length_vendored]
  ring

namespace SplitPrime

variable {p : ℕ} (D : SplitPrime p)

theorem hq' : cm D.qA D.qB = ((p : ℤ), 0) := by
  rw [← D.hq]; exact Prod.ext (by simp only [cm]; ring) (by simp only [cm]; ring)

theorem g4 : gold (4, 0) = 4 := by simp [gold]

theorem gold_AB : gold D.qA * gold D.qB = p := by rw [← gold_cm, D.hq']; simp [gold]

include D in
theorem p_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 D.prime.ne_zero

theorem goldA_ne : gold D.qA ≠ 0 := fun h => by have := D.gold_AB; rw [h, zero_mul] at this; exact D.p_ne this.symm

theorem goldB_ne : gold D.qB ≠ 0 := fun h => by have := D.gold_AB; rw [h, mul_zero] at this; exact D.p_ne this.symm

theorem normA {s : Q8} (hs : s ∈ D.SA) : Quaternion.normSq (R φ s) = gold D.qA := by
  rw [normSq_R, D.nA s hs, gold_cm, g4]; ring

theorem normB {s : Q8} (hs : s ∈ D.SB) : Quaternion.normSq (R φ s) = gold D.qB := by
  rw [normSq_R, D.nB s hs, gold_cm, g4]; ring

theorem rdA {s : Q8} (hs : s ∈ D.SA) : rdp D.rA s.nrdRaw = 0 := by rw [D.nA s hs, rdp_cm D.hrA, D.hqA, mul_zero]

theorem rdB {s : Q8} (hs : s ∈ D.SB) : rdp D.rB s.nrdRaw = 0 := by rw [D.nB s hs, rdp_cm D.hrB, D.hqB, mul_zero]

/-- **Every icosian of squared length `p` is a step of each kind and a unit.** -/
theorem norm_split :
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = p} = point '' (triplesP D.SA D.SB : Set (Q8 × Q8 × Q8)) := by
  have := Fact.mk D.prime
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    obtain ⟨v, rfl⟩ := (mem_iff x).1 hx
    have gp : gold (4 * (p : ℤ), 0) = 4 * p := by simp [gold]
    have n1 : (foldZ (toSRE v)).half.nrdRaw = (4 * (p : ℤ), 0) :=
      gold_injective (by rw [normSq_R] at hn; rw [gp]; linarith)
    have r1 : rdp D.rA (foldZ (toSRE v)).half.nrdRaw = 0 := by rw [n1]; simp [rdp]
    obtain ⟨a, ha, w, hw, e1⟩ := factorP D.two D.hrA D.divA D.hq D.hk D.memA D.nA D.nullA hx r1
    have hw2 : Quaternion.normSq (R φ w) = gold D.qB := by
      rw [e1, map_mul, D.normA ha] at hn
      exact mul_left_cancel₀ D.goldA_ne (hn.trans D.gold_AB.symm)
    have n2 : w.nrdRaw = cm (4, 0) D.qB := gold_injective (by rw [normSq_R] at hw2; rw [gold_cm, g4]; linarith)
    obtain ⟨b, hb, z, hz, e2⟩ :=
      factorP D.two D.hrB D.divB D.hq' D.hk D.memB D.nB D.nullB hw (by rw [n2, rdp_cm D.hrB, D.hqB, mul_zero])
    have hz1 : Quaternion.normSq (R φ z) = 1 := by
      rw [e2, map_mul, D.normB hb] at hw2
      exact mul_left_cancel₀ D.goldB_ne (by rw [hw2, mul_one])
    obtain ⟨u, hu, e3⟩ := unit_of_norm_one hz hz1
    refine ⟨(a, b, u), (mem_triplesP _ _ _).2 ⟨ha, hb, hu⟩, ?_⟩
    show R φ a * R φ b * R φ u = _
    rw [e1, e2, e3, mul_assoc]
  · rintro ⟨⟨a, b, u⟩, h, rfl⟩
    obtain ⟨ha, hb, hu⟩ := (mem_triplesP _ _ _).1 h
    refine ⟨icosianRing_mul_mem (icosianRing_mul_mem (D.memA a ha) (D.memB b hb)) (unit_mem hu), ?_⟩
    show Quaternion.normSq (R φ a * R φ b * R φ u) = p
    rw [map_mul, map_mul, D.normA ha, D.normB hb, units_normSq_one_vendored φ goldenRatio_sq u hu, mul_one, D.gold_AB]

/-- **One step of each kind and one unit only.** -/
theorem point_inj {a b u a' b' u' : Q8} (ha : a ∈ D.SA) (hb : b ∈ D.SB) (hu : u ∈ units) (ha' : a' ∈ D.SA) (hb' : b' ∈ D.SB)
    (hu' : u' ∈ units) (he : R φ a * R φ b * R φ u = R φ a' * R φ b' * R φ u') : a = a' ∧ b = b' ∧ u = u' := by
  have := Fact.mk D.prime
  have hU : R φ u * star (R φ u) = 1 := by
    rw [Quaternion.self_mul_star, units_normSq_one_vendored φ goldenRatio_sq u hu, Quaternion.coe_one]
  have hm : R φ u' * star (R φ u) ∈ icosianRing := icosianRing_mul_mem (unit_mem hu') (star_mem (unit_mem hu))
  have cancel : ∀ x y : Quaternion ℝ, x * R φ u = y * R φ u' → x = y * (R φ u' * star (R φ u)) := fun x y h => by
    rw [← mul_assoc, ← h, mul_assoc, hU, mul_one]
  have hA : a = a' := by
    refine D.apartA a ha a' ha' (dies_cancel D.hrA (D.crossA b hb)
      (dies_AP D.hrA (D.rdA ha') (icosianRing_mul_mem (D.memB b' hb') hm) ?_))
    rw [cancel _ _ he, mul_assoc]
  subst hA
  have ha0 : R φ a ≠ 0 := ne_zero_of_normSq (D.normA ha) D.goldA_ne
  have he2 : R φ b * R φ u = R φ b' * R φ u' := mul_left_cancel₀ ha0 (by rw [← mul_assoc, ← mul_assoc]; exact he)
  have hB : b = b' := D.apartB b hb b' hb' (dies_BP D.two D.hrB (D.rdB hb') hm (cancel _ _ he2))
  subst hB
  have hb0 : R φ b ≠ 0 := ne_zero_of_normSq (D.normB hb) D.goldB_ne
  exact ⟨rfl, rfl, R_injective_phi_vendored (mul_left_cancel₀ hb0 he2)⟩

theorem point_injOn : Set.InjOn point (triplesP D.SA D.SB : Set (Q8 × Q8 × Q8)) := by
  rintro ⟨a, b, u⟩ h ⟨a', b', u'⟩ h' he
  have h1 := (mem_triplesP _ _ _).1 h
  have h2 := (mem_triplesP _ _ _).1 h'
  obtain ⟨e1, e2, e3⟩ := D.point_inj h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2 he
  exact Prod.ext e1 (Prod.ext e2 e3)

/-- **The count at a split prime**: `120 · |S_A| · |S_B|` icosians of squared length `p`, all of them. -/
theorem norm_ncard :
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = p}.ncard = 120 * (D.SA.length * D.SB.length) := by
  rw [D.norm_split, D.point_injOn.ncard_image, Set.ncard_coe_finset, triplesP_card D.ndA D.ndB]

end SplitPrime

end RH.GoldenLadder

end
