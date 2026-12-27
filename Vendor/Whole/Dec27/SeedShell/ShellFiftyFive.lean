import Vendor.Whole.Dec27.SeedShell.FifthTurns

/-!
# Shell 55 of the golden crystal is the icosahedron's vertices taken twice: `120 · 12 · 12`

Tom, 2026-12-27: "with the gluing of the amplituhedron do we get the 55, 144 from shellings?", "can you figure it out geometrically
mathematically", "prove it in lean and wire it".

**What the tree had**, used here by name: the 120 unit icosians (`GoldenIcosian.units`, a group: `Uset_mul_closed_vendored`), the fold of `E₈`
onto the icosian ring (`RH.Connect.H4Fold.foldHom_range`, `foldHom_injective`), its clock, the step by `φ` (`clock_boost`), the list of roots
(`fold_roots_perm`, `RH.E8Hodge.roots_eq_rootList`), and the split of the second shell by hand (`second_shell`). `.lake/ym_gap/YMGap/IcosianOperators.lean`
has `1440 = 120 · 12` icosians at the prime `3 + φ` (`halfSteps_count`) and leaves open that they are all.

**What is here.**
* `fifths`: the twelve unit icosians `ζ` that turn by a fifth, one for each vertex of the icosahedron. `stepA`, `stepB`: the twelve `2 + ζ`, of squared
  length `3 + 2φ`, and the twelve `2 + ζ²`, of squared length `5 − 2φ`. The two lengths multiply to 11.
* **`norm_eleven`**: every icosian of squared length 11 is `(2 + ζ)(2 + ξ²) u` for exactly one pair of vertices `ζ, ξ` and one unit `u`.
  **`norm_eleven_ncard`**: there are `120 · (12 · 12)` of them. Not only a list: the count is complete.
* **`shell_fifty_five`**: the shell `vᵀ E₈ v = 2 · 55` of `E₈`, cut by the golden window (squared length less than `1/φ` in the space across), has
  `120 · (12 · 12)` points: `144` copies of the 600-cell. This is Moody and Weiss's example (1994), proved here without their formula.

**How it goes.** 11 splits in `ℤ[φ]`: `φ` is 4 or 8 modulo 11. Read modulo one of the two primes, an icosian whose squared length the prime divides is a
null vector of four numbers modulo 11, and one of the twelve `2 + ζ` divides it from the left (`null_A`, `null_B` of `FifthTurns.lean`).
Divide twice, and a unit is left (`unit_of_norm_one`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.SeedShell

open GoldenIcosian RH.Connect.H4Fold Real CartanMatrix
open scoped Matrix

local notation "φ" => goldenRatio
local notation "ψ" => goldenConj

/-! ### The icosian ring: closed under the mirror, the step by `φ` and halving -/

/-- `c = a + bφ` as a real number. -/
def gold (c : Z2) : ℝ := c.1 + c.2 * φ

/-- `c · p`. -/
def scale (c : Z2) (p : Q8) : Q8 := ⟨cm c p.x0, cm c p.x1, cm c p.x2, cm c p.x3⟩

theorem cv_phi (z : Z2) : cv φ z = gold z / 2 := rfl

theorem R_scale (c : Z2) (p : Q8) : R φ (scale c p) = gold c • R φ p := by
  ext <;> simp only [R_re_vendored, R_imI_vendored, R_imJ_vendored, R_imK_vendored, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
    Quaternion.imK_smul, scale, cv_cm_vendored φ goldenRatio_sq, smul_eq_mul, cv_phi c] <;> ring

theorem gold_cm (x y : Z2) : gold (cm x y) = gold x * gold y := by
  have h := cv_cm_vendored φ goldenRatio_sq x y
  rw [cv_phi, cv_phi, cv_phi] at h; linarith

theorem unit_mem {u : Q8} (hu : u ∈ units) : R φ u ∈ icosianRing := AddSubgroup.subset_closure ⟨u, hu, rfl⟩

theorem star_mem {x : Quaternion ℝ} (hx : x ∈ icosianRing) : star x ∈ icosianRing := by
  induction hx using AddSubgroup.closure_induction with
  | mem u hu => exact AddSubgroup.subset_closure (Uset_star_closed_vendored _ u hu)
  | zero => simp
  | add y z _ _ hy hz => rw [star_add]; exact add_mem hy hz
  | neg y _ hy => rw [star_neg]; exact neg_mem hy

theorem mem_iff (x : Quaternion ℝ) : x ∈ icosianRing ↔ ∃ v : Fin 8 → ℤ, R φ (foldZ (toSRE v)).half = x := by
  rw [← foldHom_range]; rfl

theorem phi_smul_mem {x : Quaternion ℝ} (hx : x ∈ icosianRing) : φ • x ∈ icosianRing := by
  obtain ⟨v, rfl⟩ := (mem_iff x).1 hx
  exact (mem_iff _).2 ⟨clock *ᵥ v, (clock_boost v).2.2.1⟩

theorem gold_smul_mem (c : Z2) {x : Quaternion ℝ} (hx : x ∈ icosianRing) : gold c • x ∈ icosianRing := by
  have h : gold c • x = c.1 • x + c.2 • (φ • x) := by
    rw [gold, add_smul, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
  rw [h]
  exact add_mem (AddSubgroup.zsmul_mem _ hx _) (AddSubgroup.zsmul_mem _ (phi_smul_mem hx) _)

/-- Everything with whole coordinates in `ℤ[φ]` is in the ring. -/
theorem twice_mem (p : Q8) : R φ p.twice ∈ icosianRing := by
  have e : p.twice = (((scale p.x0 ⟨(2, 0), (0, 0), (0, 0), (0, 0)⟩).add (scale p.x1 ⟨(0, 0), (2, 0), (0, 0), (0, 0)⟩)).add
      (scale p.x2 ⟨(0, 0), (0, 0), (2, 0), (0, 0)⟩)).add (scale p.x3 ⟨(0, 0), (0, 0), (0, 0), (2, 0)⟩) := by
    obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩, ⟨d, d'⟩⟩ := p
    simp only [Q8.twice, Q8.add, scale, cm, Prod.mk_add_mk, Q8.mk.injEq, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ring
  rw [e, R_add_vendored, R_add_vendored, R_add_vendored, R_scale, R_scale, R_scale, R_scale]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> exact gold_smul_mem _ (unit_mem (by decide +kernel))

theorem step_mem : (∀ s ∈ stepA, R φ s ∈ icosianRing) ∧ ∀ s ∈ stepB, R φ s ∈ icosianRing := by
  have h : ∀ z ∈ units, R φ ((one0.add one0).add z) ∈ icosianRing := fun z hz => by
    rw [R_add_vendored, R_add_vendored]
    exact add_mem (add_mem (unit_mem (by decide +kernel)) (unit_mem (by decide +kernel))) (unit_mem hz)
  constructor
  · intro s hs; obtain ⟨z, hz, rfl⟩ := step_sum.1 s hs; exact h z hz
  · intro s hs; obtain ⟨z, hz, rfl⟩ := step_sum.2 s hs; exact h z hz

theorem normSq_R (p : Q8) : Quaternion.normSq (R φ p) = gold p.nrdRaw / 4 := by
  rw [R_nrd_vendored φ goldenRatio_sq, cv_phi]; ring

theorem gold_injective : Function.Injective gold := fun x y h => cv_injective_phi_vendored (by rw [cv_phi, cv_phi, h])

/-- **A unit is one of the 120**: an icosian of squared length 1 is a unit icosian. -/
theorem unit_of_norm_one {x : Quaternion ℝ} (hx : x ∈ icosianRing) (h1 : Quaternion.normSq x = 1) : ∃ u ∈ units, R φ u = x := by
  obtain ⟨v, rfl⟩ := (mem_iff x).1 hx
  have hn : (foldZ (toSRE v)).half.nrdRaw = (4, 0) := gold_injective (by rw [normSq_R] at h1; simp only [gold] at h1 ⊢; push_cast; linarith)
  have hQ : v ⬝ᵥ (E₈ *ᵥ v) = 2 := by
    have h := nrd_fst_fold v
    rw [hn] at h
    have : RH.DLadder.Qi v = 2 := by simp only at h; omega
    exact this
  have hv : v ∈ RH.E8Hodge.rootList := by
    have : v ∈ {v : Fin 8 → ℤ | v ⬝ᵥ (E₈ *ᵥ v) = 2} := hQ
    rwa [RH.E8Hodge.roots_eq_rootList] at this
  have hr : (foldZ (toSRE v)).half ∈ roots := fold_roots_perm.subset (List.mem_map_of_mem hv)
  simp only [roots, List.mem_append, List.mem_map] at hr
  rcases hr with hu | ⟨u, hu, he⟩
  · exact ⟨_, hu, rfl⟩
  · exfalso
    rw [← he, R_mulPhi_vendored _ goldenRatio_sq, Quaternion.normSq_smul, units_normSq_one_vendored φ goldenRatio_sq u hu, goldenRatio_sq] at h1
    linarith [goldenRatio_pos]

/-! ### Dividing by a prime above 11 -/

theorem div_four (z : Z2) (h : rd 4 z = 0) : ∃ w, z = cm (3, 2) w := by
  have h' : ((z.1 + z.2 * 4 : ℤ) : ZMod 11) = 0 := by simpa [rd] using h
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).1 h'
  refine ⟨(5 * k - 2 * z.2, -2 * k + z.2), ?_⟩
  push_cast at hk
  ext <;> simp only [cm] <;> linarith

theorem div_eight (z : Z2) (h : rd 8 z = 0) : ∃ w, z = cm (5, -2) w := by
  have h' : ((z.1 + z.2 * 8 : ℤ) : ZMod 11) = 0 := by simpa [rd] using h
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).1 h'
  refine ⟨(3 * k - 2 * z.2, 2 * k - z.2), ?_⟩
  push_cast at hk
  ext <;> simp only [cm] <;> linarith

/-- An icosian that dies modulo a prime above 11 is a multiple of it, and the quotient is an icosian. -/
theorem divide {r : ZMod 11} {q q' : Z2} (hdiv : ∀ z, rd r z = 0 → ∃ w, z = cm q w) (hq : cm q' q = (11, 0)) {p : Q8} (hp : R φ p ∈ icosianRing)
    (hd : Dies r p) : ∃ w, R φ w ∈ icosianRing ∧ R φ p = gold q • R φ w := by
  obtain ⟨w0, h0⟩ := hdiv _ hd.1
  obtain ⟨w1, h1⟩ := hdiv _ hd.2.1
  obtain ⟨w2, h2⟩ := hdiv _ hd.2.2.1
  obtain ⟨w3, h3⟩ := hdiv _ hd.2.2.2
  have hpw : p = scale q ⟨w0, w1, w2, w3⟩ := by cases p; simp only [scale] at *; subst h0 h1 h2 h3; rfl
  refine ⟨⟨w0, w1, w2, w3⟩, ?_, by rw [hpw, R_scale]⟩
  have h11 : gold q' * gold q = 11 := by rw [← gold_cm, hq]; simp [gold]
  have m1 := gold_smul_mem q' hp
  rw [hpw, R_scale, smul_smul, h11] at m1
  have m2 := twice_mem ⟨w0, w1, w2, w3⟩
  rw [R_twice_vendored] at m2
  have e : R φ ⟨w0, w1, w2, w3⟩ = (11 : ℝ) • R φ ⟨w0, w1, w2, w3⟩ - (5 : ℤ) • ((2 : ℝ) • R φ ⟨w0, w1, w2, w3⟩) := by
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, ← sub_smul]; norm_num
  rw [e]
  exact sub_mem m1 (AddSubgroup.zsmul_mem _ m2 _)

/-- `s̄ p`, as an icosian. -/
theorem conj_mul_mem {s p : Q8} (hs : R φ s ∈ icosianRing) (hp : R φ p ∈ icosianRing) :
    ∃ q : Q8, R φ q = star (R φ s) * R φ p ∧ q.twice = s.conj.mulRaw p := by
  obtain ⟨v, hv⟩ := (mem_iff _).1 (icosianRing_mul_mem (star_mem hs) hp)
  refine ⟨_, hv, R_injective_phi_vendored ?_⟩
  rw [R_twice_vendored, hv, R_mulRaw_vendored _ goldenRatio_sq, R_conj_vendored]

theorem two_ne_mod : (2 : ZMod 11) ≠ 0 := by decide

theorem dies_of_twice {r : ZMod 11} {q : Q8} (h : Dies r q.twice) : Dies r q := by
  have key : ∀ z : Z2, rd r (z + z) = 0 → rd r z = 0 := fun z hz => by
    rw [rd_add, ← two_mul] at hz
    haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    exact (mul_eq_zero.1 hz).resolve_left two_ne_mod
  exact ⟨key _ h.1, key _ h.2.1, key _ h.2.2.1, key _ h.2.2.2⟩

/-- **One division.** If the prime divides the squared length of an icosian, one of the twelve steps divides the icosian from the left. -/
theorem factor {r : ZMod 11} (hr : r ^ 2 = r + 1) {q q' : Z2} (hdiv : ∀ z, rd r z = 0 → ∃ w, z = cm q w) (hq : cm q' q = (11, 0)) {S : List Q8}
    (hS : ∀ s ∈ S, R φ s ∈ icosianRing) (hN : ∀ s ∈ S, s.nrdRaw = cm (4, 0) q)
    (hnull : ∀ a b c d : ZMod 11, a * a + b * b + c * c + d * d = 0 → ∃ s ∈ S.map (rdQ r), Kills s a b c d) {p : Q8} (hp : R φ p ∈ icosianRing)
    (h0 : rd r p.nrdRaw = 0) : ∃ s ∈ S, ∃ w, R φ w ∈ icosianRing ∧ R φ p = R φ s * R φ w := by
  have hsum : rd r p.x0 * rd r p.x0 + rd r p.x1 * rd r p.x1 + rd r p.x2 * rd r p.x2 + rd r p.x3 * rd r p.x3 = 0 := by
    rw [← h0]; simp only [Q8.nrdRaw, rd_add, rd_cm hr]
  obtain ⟨_, hs', hk⟩ := hnull _ _ _ _ hsum
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hs'
  obtain ⟨t, ht, htw⟩ := conj_mul_mem (hS s hs) hp
  have hd : Dies r t := by
    apply dies_of_twice
    rw [htw]
    obtain ⟨k0, k1, k2, k3⟩ := hk
    simp only [rdQ] at k0 k1 k2 k3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Q8.mulRaw, Q8.conj, rd_add, rd_sub, rd_cm hr, rd_neg]
    · rw [← k0]; ring
    · rw [← k1]; ring
    · rw [← k2]; ring
    · rw [← k3]; ring
  have htm : R φ t ∈ icosianRing := by rw [ht]; exact icosianRing_mul_mem (star_mem (hS s hs)) hp
  obtain ⟨w, hw, hwt⟩ := divide hdiv hq htm hd
  refine ⟨s, hs, w, hw, ?_⟩
  have h11 : gold q' * gold q = 11 := by rw [← gold_cm, hq]; simp [gold]
  have hq0 : gold q ≠ 0 := fun h => by rw [h, mul_zero] at h11; norm_num at h11
  have hns : Quaternion.normSq (R φ s) = gold q := by rw [normSq_R, hN s hs, gold_cm]; simp [gold]
  apply smul_right_injective (Quaternion ℝ) hq0
  show gold q • R φ p = gold q • (R φ s * R φ w)
  rw [← mul_smul_comm, ← hwt, ht, ← mul_assoc, Quaternion.self_mul_star, hns, Quaternion.coe_mul_eq_smul]

theorem factor_A {p : Q8} (hp : R φ p ∈ icosianRing) (h0 : rd 4 p.nrdRaw = 0) : ∃ s ∈ stepA, ∃ w, R φ w ∈ icosianRing ∧ R φ p = R φ s * R φ w :=
  factor (by decide) div_four (q' := (5, -2)) (by decide) step_mem.1 (fun s hs => by rw [steps_norm.1 s hs]; decide) null_A hp h0

theorem factor_B {p : Q8} (hp : R φ p ∈ icosianRing) (h0 : rd 8 p.nrdRaw = 0) : ∃ s ∈ stepB, ∃ w, R φ w ∈ icosianRing ∧ R φ p = R φ s * R φ w :=
  factor (by decide) div_eight (q' := (3, 2)) (by decide) step_mem.2 (fun s hs => by rw [steps_norm.2 s hs]; decide) null_B hp h0

/-! ### Squared length 11 -/

theorem normA {s : Q8} (hs : s ∈ stepA) : Quaternion.normSq (R φ s) = 3 + 2 * φ := by
  rw [normSq_R, steps_norm.1 s hs]; simp only [gold]; push_cast; ring

theorem normB {s : Q8} (hs : s ∈ stepB) : Quaternion.normSq (R φ s) = 5 - 2 * φ := by
  rw [normSq_R, steps_norm.2 s hs]; simp only [gold]; push_cast; ring

theorem eleven_splits : (3 + 2 * φ) * (5 - 2 * φ) = 11 := by linear_combination (-4 : ℝ) * goldenRatio_sq

/-- The icosian of two vertices and a unit: `(2 + ζ)(2 + ξ²) u`. -/
def point (x : Q8 × Q8 × Q8) : Quaternion ℝ := R φ x.1 * R φ x.2.1 * R φ x.2.2

/-- The `12 · 12 · 120` triples. -/
def triples : Finset (Q8 × Q8 × Q8) := stepA.toFinset ×ˢ (stepB.toFinset ×ˢ units.toFinset)

theorem triples_card : triples.card = 120 * (12 * 12) := by
  rw [triples, Finset.card_product, Finset.card_product, List.toFinset_card_of_nodup fifths_twelve.2.2.1,
    List.toFinset_card_of_nodup fifths_twelve.2.2.2, List.toFinset_card_of_nodup units_nodup_vendored, units_length_vendored, stepA, stepB,
    List.length_map, List.length_map, fifths_twelve.1]

theorem mem_triples (x : Q8 × Q8 × Q8) : x ∈ triples ↔ x.1 ∈ stepA ∧ x.2.1 ∈ stepB ∧ x.2.2 ∈ units := by
  simp [triples, Finset.mem_product]

/-- **Every icosian of squared length 11 is a pair of vertices and a unit.** -/
theorem norm_eleven : {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 11} = point '' (triples : Set (Q8 × Q8 × Q8)) := by
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    obtain ⟨v, rfl⟩ := (mem_iff x).1 hx
    have n1 : (foldZ (toSRE v)).half.nrdRaw = (44, 0) := gold_injective (by rw [normSq_R] at hn; simp only [gold] at hn ⊢; push_cast; linarith)
    obtain ⟨a, ha, w, hw, e1⟩ := factor_A hx (by rw [n1]; decide)
    have hpos : (3 + 2 * φ) ≠ 0 := by have := goldenRatio_pos; positivity
    have hw2 : Quaternion.normSq (R φ w) = 5 - 2 * φ := by
      rw [e1, map_mul, normA ha, ← eleven_splits] at hn
      exact mul_left_cancel₀ hpos hn
    have n2 : w.nrdRaw = (20, -8) := gold_injective (by rw [normSq_R] at hw2; simp only [gold] at hw2 ⊢; push_cast; linarith)
    obtain ⟨b, hb, z, hz, e2⟩ := factor_B hw (by rw [n2]; decide)
    have hpos' : (5 - 2 * φ) ≠ 0 := fun h => by have := eleven_splits; rw [h, mul_zero] at this; norm_num at this
    have hz1 : Quaternion.normSq (R φ z) = 1 := by
      rw [e2, map_mul, normB hb] at hw2
      exact mul_left_cancel₀ hpos' (by rw [hw2, mul_one])
    obtain ⟨u, hu, e3⟩ := unit_of_norm_one hz hz1
    refine ⟨(a, b, u), (mem_triples _).2 ⟨ha, hb, hu⟩, ?_⟩
    show R φ a * R φ b * R φ u = _
    rw [e1, e2, e3, mul_assoc]
  · rintro ⟨⟨a, b, u⟩, h, rfl⟩
    obtain ⟨ha, hb, hu⟩ := (mem_triples _).1 h
    refine ⟨icosianRing_mul_mem (icosianRing_mul_mem (step_mem.1 a ha) (step_mem.2 b hb)) (unit_mem hu), ?_⟩
    show Quaternion.normSq (R φ a * R φ b * R φ u) = 11
    rw [map_mul, map_mul, normA ha, normB hb, units_normSq_one_vendored φ goldenRatio_sq u hu, mul_one, eleven_splits]

theorem ne_zero_of_normSq {x : Quaternion ℝ} {c : ℝ} (h : Quaternion.normSq x = c) (hc : c ≠ 0) : x ≠ 0 := fun h0 => hc (by rw [← h, h0, map_zero])

/-- If `y = gold q • R w` with `w` an icosian, its integer coordinates die modulo the prime of `q`. -/
theorem dies_of_smul {r : ZMod 11} (hr : r ^ 2 = r + 1) {q : Z2} (hq : rd r q = 0) {p w : Q8} (h : R φ p = gold q • R φ w) : Dies r p := by
  rw [← R_scale] at h
  rw [R_injective_phi_vendored h]
  simp only [Dies, scale, rd_cm hr, hq, zero_mul, and_self]

theorem rd_twelve : rd 4 (12, 8) = 0 ∧ rd 8 (10, -4) = 0 ∧ (4 : ZMod 11) ^ 2 = 4 + 1 ∧ (8 : ZMod 11) ^ 2 = 8 + 1 := by decide

theorem gold_twelve : gold (12, 8) = 4 * (3 + 2 * φ) ∧ gold (10, -4) = 2 * (5 - 2 * φ) := by
  constructor <;> (simp only [gold]; push_cast; ring)

/-- If `a x = a' y` with `x = R b`, `y` icosians, the product `ā' a b` dies modulo the prime of the first kind. -/
theorem dies_A {a a' b : Q8} (ha' : a' ∈ stepA) {y : Quaternion ℝ} (hy : y ∈ icosianRing) (h : R φ a * R φ b = R φ a' * y) :
    Dies 4 ((a'.conj.mulRaw a).mulRaw b) := by
  obtain ⟨v, hv⟩ := (mem_iff y).1 hy
  refine dies_of_smul rd_twelve.2.2.1 rd_twelve.1 (w := (foldZ (toSRE v)).half) ?_
  rw [hv, R_mulRaw_vendored _ goldenRatio_sq, R_mulRaw_vendored _ goldenRatio_sq, R_conj_vendored, smul_mul_assoc, smul_smul, mul_assoc, h,
    ← mul_assoc (star (R φ a')), Quaternion.star_mul_self, normA ha', Quaternion.coe_mul_eq_smul, smul_smul, gold_twelve.1]
  norm_num

theorem dies_B {b b' : Q8} (hb' : b' ∈ stepB) {y : Quaternion ℝ} (hy : y ∈ icosianRing) (h : R φ b = R φ b' * y) : Dies 8 (b'.conj.mulRaw b) := by
  obtain ⟨v, hv⟩ := (mem_iff y).1 hy
  refine dies_of_smul rd_twelve.2.2.2 rd_twelve.2.1 (w := (foldZ (toSRE v)).half) ?_
  rw [hv, R_mulRaw_vendored _ goldenRatio_sq, R_conj_vendored, h, ← mul_assoc (star (R φ b')), Quaternion.star_mul_self, normB hb',
    Quaternion.coe_mul_eq_smul, smul_smul, gold_twelve.2]

theorem fiveSub_ne : (5 - 2 * φ) ≠ 0 := fun h => by have := eleven_splits; rw [h, mul_zero] at this; norm_num at this

/-- **One pair of vertices and one unit only.** -/
theorem point_inj {a b u a' b' u' : Q8} (ha : a ∈ stepA) (hb : b ∈ stepB) (hu : u ∈ units) (ha' : a' ∈ stepA) (hb' : b' ∈ stepB) (hu' : u' ∈ units)
    (he : R φ a * R φ b * R φ u = R φ a' * R φ b' * R φ u') : a = a' ∧ b = b' ∧ u = u' := by
  have hU : R φ u * star (R φ u) = 1 := by
    rw [Quaternion.self_mul_star, units_normSq_one_vendored φ goldenRatio_sq u hu, Quaternion.coe_one]
  have hm : R φ u' * star (R φ u) ∈ icosianRing := icosianRing_mul_mem (unit_mem hu') (star_mem (unit_mem hu))
  have cancel : ∀ x y : Quaternion ℝ, x * R φ u = y * R φ u' → x = y * (R φ u' * star (R φ u)) := fun x y h => by
    rw [← mul_assoc, ← h, mul_assoc, hU, mul_one]
  have hA : a = a' := by
    refine apart_A a ha a' ha' b hb (dies_A ha' (icosianRing_mul_mem (step_mem.2 b' hb') hm) ?_)
    rw [cancel _ _ he, mul_assoc]
  subst hA
  have ha0 : R φ a ≠ 0 := ne_zero_of_normSq (normA ha) (by have := goldenRatio_pos; positivity)
  have he2 : R φ b * R φ u = R φ b' * R φ u' := mul_left_cancel₀ ha0 (by rw [← mul_assoc, ← mul_assoc]; exact he)
  have hB : b = b' := apart_B b hb b' hb' (dies_B hb' hm (cancel _ _ he2))
  subst hB
  have hb0 : R φ b ≠ 0 := ne_zero_of_normSq (normB hb) fiveSub_ne
  exact ⟨rfl, rfl, R_injective_phi_vendored (mul_left_cancel₀ hb0 he2)⟩

theorem point_injOn : Set.InjOn point (triples : Set (Q8 × Q8 × Q8)) := by
  rintro ⟨a, b, u⟩ h ⟨a', b', u'⟩ h' he
  have h1 := (mem_triples _).1 h
  have h2 := (mem_triples _).1 h'
  obtain ⟨e1, e2, e3⟩ := point_inj h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2 he
  exact Prod.ext e1 (Prod.ext e2 e3)

/-- **There are `120 · 144` icosians of squared length 11**, all of them counted. -/
theorem norm_eleven_ncard : {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 11}.ncard = 120 * (12 * 12) := by
  rw [norm_eleven, point_injOn.ncard_image, Set.ncard_coe_finset, triples_card]

/-! ### Shell 55 -/

/-- The icosian of a lattice vector `v` of `E₈`, in integer coordinates. -/
def ico (v : Fin 8 → ℤ) : Q8 := (foldZ (toSRE v)).half

/-- Its squared length in the space across, where `φ` is read as `ψ = −1/φ`. -/
def across (v : Fin 8 → ℤ) : ℝ := Quaternion.normSq (R ψ (ico v))

theorem even_norm (v : Fin 8 → ℤ) : ∃ k : ℤ, RH.DLadder.Qi v = 2 * k := by
  refine ⟨v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2 - v 0 * v 2 - v 1 * v 3 - v 2 * v 3 - v 3 * v 4 - v 4 * v 5 -
    v 5 * v 6 - v 6 * v 7, ?_⟩
  simp [RH.DLadder.Qi, dotProduct, Matrix.mulVec, Fin.sum_univ_eight, CartanMatrix.E₈]
  ring

/-- **The two squared lengths**: `n + mφ` and `n + mψ`, `n` half the `E₈` norm and `m` a whole number. -/
theorem two_lengths (v : Fin 8 → ℤ) {n : ℤ} (hn : RH.DLadder.Qi v = 2 * n) :
    ∃ m : ℤ, (ico v).nrdRaw = (4 * n, 4 * m) ∧ across v = n + m * ψ := by
  have h1 := nrd_fst_fold v
  have h2 := nrd_fst_fold (clock *ᵥ v)
  have hc : (foldZ (toSRE (clock *ᵥ v))).half.nrdRaw = cm (1, 1) (ico v).nrdRaw := by
    apply gold_injective
    have e := normSq_R (foldZ (toSRE (clock *ᵥ v))).half
    have e2 : R φ (foldZ (toSRE (clock *ᵥ v))).half = φ • R φ (ico v) := (clock_boost v).2.2.1
    rw [e2, Quaternion.normSq_smul, normSq_R] at e
    rw [gold_cm]
    have : gold (1, 1) = φ ^ 2 := by rw [goldenRatio_sq]; simp [gold]; ring
    rw [this]; linarith
  rw [hc] at h2
  obtain ⟨k, hk⟩ := even_norm (clock *ᵥ v)
  have h1' : (ico v).nrdRaw.1 = 4 * n := by unfold ico; rw [h1, hn]; ring
  have h2' : (ico v).nrdRaw.2 = 4 * (k - n) := by simp only [cm] at h2; omega
  refine ⟨k - n, Prod.ext h1' h2', ?_⟩
  rw [across, R_nrd_vendored ψ goldenConj_sq, cv, h1', h2']; push_cast; ring

theorem psi_eleven : (55 : ℝ) + 89 * ψ < 0 := by
  have h : (55 : ℝ) + 89 * ψ = ψ ^ 11 := by
    have h2 := goldenConj_sq
    have h4 : ψ ^ 4 = 3 * ψ + 2 := by linear_combination (ψ ^ 2 + ψ + 2) * h2
    have h8 : ψ ^ 8 = 21 * ψ + 13 := by linear_combination (ψ ^ 4 + 3 * ψ + 2) * h4 + 9 * h2
    have h3 : ψ ^ 3 = 2 * ψ + 1 := by linear_combination (ψ + 1) * h2
    linear_combination (-ψ ^ 3) * h8 - (21 * ψ + 13) * h3 - 42 * h2
  rw [h]; exact Odd.pow_neg (by decide) goldenConj_neg

theorem gold_six : (55 : ℝ) + 88 * φ = (φ ^ 3) ^ 2 * 11 := by
  have h2 := goldenRatio_sq
  have h3 : φ ^ 3 = 2 * φ + 1 := by linear_combination (φ + 1) * h2
  rw [h3]; linear_combination (-44 : ℝ) * h2

theorem psi_six : (0 : ℝ) < 55 + 88 * ψ := by
  have h2 := goldenConj_sq
  have h3 : ψ ^ 3 = 2 * ψ + 1 := by linear_combination (ψ + 1) * h2
  have h : (55 : ℝ) + 88 * ψ = (ψ ^ 3) ^ 2 * 11 := by rw [h3]; linear_combination (-44 : ℝ) * h2
  rw [h]; have := goldenConj_ne_zero; positivity

/-- **What the window lets through at shell 55** is the one length `55 + 88φ = 11 φ⁶`. -/
theorem window_fifty_five (v : Fin 8 → ℤ) :
    (RH.DLadder.Qi v = 2 * 55 ∧ across v < φ⁻¹) ↔ Quaternion.normSq (R φ (ico v)) = (φ ^ 3) ^ 2 * 11 := by
  have hψ := goldenConj_neg
  have hinv : φ⁻¹ = -ψ := inv_goldenRatio
  constructor
  · rintro ⟨hn, hw⟩
    obtain ⟨m, h1, h2⟩ := two_lengths v hn
    have h0 : 0 ≤ across v := Quaternion.normSq_nonneg
    rw [h2] at h0 hw
    rw [hinv] at hw
    push_cast at h0 hw
    have m1 : m < 89 := by
      by_contra hc
      have : (89 : ℝ) ≤ m := by exact_mod_cast not_lt.1 hc
      nlinarith [psi_eleven]
    have m2 : 87 < m := by
      by_contra hc
      have : (m : ℝ) ≤ 87 := by exact_mod_cast not_lt.1 hc
      nlinarith [psi_six]
    obtain rfl : m = 88 := by omega
    rw [normSq_R, h1, ← gold_six]; simp only [gold]; push_cast; ring
  · intro h
    have hr : (ico v).nrdRaw = (220, 352) := gold_injective (by rw [normSq_R, ← gold_six] at h; simp only [gold] at h ⊢; push_cast; linarith)
    have hq : RH.DLadder.Qi v = 2 * 55 := by
      have h1 := nrd_fst_fold v
      change (ico v).nrdRaw.1 = _ at h1
      rw [hr] at h1; simp only at h1; omega
    refine ⟨hq, ?_⟩
    rw [across, R_nrd_vendored ψ goldenConj_sq, cv, hr, hinv]
    push_cast; linarith [psi_eleven]

theorem phi_inv_smul_mem {x : Quaternion ℝ} (hx : x ∈ icosianRing) : φ⁻¹ • x ∈ icosianRing := by
  have h : φ⁻¹ • x = φ • x - x := by rw [inv_gold_eq, sub_smul, one_smul]
  rw [h]; exact sub_mem (phi_smul_mem hx) hx

/-- **Shell 55 of the golden crystal**: the vectors of `E₈` of norm `2 · 55` whose squared length across is less than `1/φ` number
`120 · (12 · 12) = 17280`: one copy of the 600-cell for each ordered pair of vertices of the icosahedron. -/
theorem shell_fifty_five : {v : Fin 8 → ℤ | v ⬝ᵥ (E₈ *ᵥ v) = 2 * 55 ∧ across v < φ⁻¹}.ncard = 120 * (12 * 12) := by
  rw [← norm_eleven_ncard]
  have hφ : φ ^ 3 ≠ 0 := pow_ne_zero _ goldenRatio_ne_zero
  have hinj : Function.Injective fun x : Quaternion ℝ => φ ^ 3 • x := smul_right_injective _ hφ
  rw [← Set.ncard_image_of_injective _ foldHom_injective, ← Set.ncard_image_of_injective {x | x ∈ icosianRing ∧ Quaternion.normSq x = 11} hinj]
  congr 1
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h := (window_fifty_five v).1 hv
    refine ⟨(φ ^ 3)⁻¹ • R φ (ico v), ⟨?_, ?_⟩, ?_⟩
    · have hm : R φ (ico v) ∈ icosianRing := (mem_iff _).2 ⟨v, rfl⟩
      have e : (φ ^ 3)⁻¹ • R φ (ico v) = φ⁻¹ • (φ⁻¹ • (φ⁻¹ • R φ (ico v))) := by
        rw [smul_smul, smul_smul, ← inv_pow, pow_succ, pow_two, mul_assoc]
      rw [e]; exact phi_inv_smul_mem (phi_inv_smul_mem (phi_inv_smul_mem hm))
    · rw [Quaternion.normSq_smul, h]; field_simp
    · show φ ^ 3 • ((φ ^ 3)⁻¹ • R φ (ico v)) = _
      rw [smul_smul, mul_inv_cancel₀ hφ, one_smul]; rfl
  · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
    have hm : φ ^ 3 • y ∈ icosianRing := by
      have e : φ ^ 3 • y = φ • (φ • (φ • y)) := by rw [smul_smul, smul_smul]; congr 1; ring
      rw [e]; exact phi_smul_mem (phi_smul_mem (phi_smul_mem hy))
    obtain ⟨v, hv⟩ := (mem_iff _).1 hm
    refine ⟨v, (window_fifty_five v).2 ?_, hv⟩
    show Quaternion.normSq (R φ (foldZ (toSRE v)).half) = _
    rw [hv, Quaternion.normSq_smul, hn]

end RH.SeedShell

end
