import Vendor.Whole.Jan01.ShrinkingPair.PairMaking

/-!
# What the light must bring to make a pair: two rest masses, and a little more for the nucleus

Tom, 2027-01-01: "prove you need the energy requreiments I think we did this in the derivation chain". `docs/DERIVATION_CHAIN_CLEAN.md` §2.3.9 states it: `E ≥ 2 m_e c² = 1.022 MeV`, the rest is the motion of the pair, a nucleus takes the momentum, and back again two rays of 0.511 MeV, opposite. Here each is a theorem, from nothing but that energy and momentum add up, at any place near the bodies of `Balanced.lean`; energies are those a body at rest at that place measures (`seen`), and masses are in the same units.

* **`mass_adds`**: bodies together have at least the sum of their masses.
* **`light_must_bring`**: a ray that makes a pair of masses `m` at a nucleus of mass `M` at rest brings at least `2m + 2m²/M`. **`light_pays_iff`**: and with so much it can be done, so that is the exact border.
* **`more_than_two`**: always more than `2m`; **`heavy_nucleus`**: and for a heavy nucleus no more than that. At another electron it is `4m` (`at_an_electron`).
* **`excess_is_motion`**: what the ray brings above `2m` is the energy of motion of the three, to the last bit.
* **`two_rays`**: two rays make a pair only if `E E' ≥ m²`. **`rest_gives_two`**: a pair at rest that turns into two rays gives each the energy `m`, in opposite directions. `PairMaking.light_needs_a_partner`: one ray does neither.

**What it teaches.** The 1.022 MeV is not a property of the field or the nucleus. It is that mass is the length of energy and momentum together, and that such lengths, when added, only grow.

**Triviality check.** The reversed triangle inequality. Known since 1934. New in the tree, and the exact border with the nucleus moving.

**Not here.** How often light of enough energy does it (Bethe and Heitler). Why the mass is 0.511 MeV, for which §2.3.9 has its cells.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.LightPays

open Filter Topology RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised RH.ShrinkingPair.Weyl RH.ShrinkingPair.Balanced RH.ShrinkingPair.PairMaking

/-- The energy of `k` for a body at rest at the place. -/
def seen (V : Coord 3 → ℝ) (q k : Coord 4) : ℝ := k 0 / V (space q)

/-- The momentum of `k` there. -/
def felt (V : Coord 3 → ℝ) (q k : Coord 4) (l : Fin 3) : ℝ := V (space q) * k l.succ

/-- Something with the energy `E` and the momentum `p` there. -/
def make (V : Coord 3 → ℝ) (q : Coord 4) (E : ℝ) (p : Fin 3 → ℝ) : Coord 4 := Fin.cons (V (space q) * E) fun l => (V (space q))⁻¹ * p l

section place
variable {V : Coord 3 → ℝ} {q : Coord 4}

theorem quad_seen (h0 : 0 < V (space q)) (k : Coord 4) : quad (rest V) q k = -seen V q k ^ 2 + ∑ l, felt V q k l ^ 2 := quad_eq h0 k

theorem seen_make (h0 : 0 < V (space q)) (E : ℝ) (p : Fin 3 → ℝ) : seen V q (make V q E p) = E ∧ felt V q (make V q E p) = p := by
  have hn := h0.ne'
  constructor
  · show V (space q) * E / V (space q) = E; field_simp
  · funext l; show V (space q) * ((V (space q))⁻¹ * p l) = p l; field_simp

theorem seen_add (k k' : Coord 4) : seen V q (k + k') = seen V q k + seen V q k' := add_div _ _ _

theorem felt_add (k k' : Coord 4) : felt V q (k + k') = felt V q k + felt V q k' := funext fun l => mul_add _ _ _

/-- What is seen and felt determines it. -/
theorem ext_seen (h0 : 0 < V (space q)) {k k' : Coord 4} (h : seen V q k = seen V q k') (h' : felt V q k = felt V q k') : k = k' := by
  funext i
  refine Fin.cases ?_ (fun l => ?_) i
  · exact (div_left_inj' h0.ne').1 h
  · exact mul_left_cancel₀ h0.ne' (congrFun h' l)

/-- A body of mass `m`: its energy is positive, and the length of energy and momentum is `m`. -/
def IsMass (V : Coord 3 → ℝ) (q : Coord 4) (m : ℝ) (k : Coord 4) : Prop := 0 < seen V q k ∧ quad (rest V) q k = -m ^ 2

/-- A ray of light. -/
def IsLight (V : Coord 3 → ℝ) (q : Coord 4) (k : Coord 4) : Prop := 0 < seen V q k ∧ quad (rest V) q k = 0

/-- A body of mass `M` at rest. -/
def still (V : Coord 3 → ℝ) (q : Coord 4) (M : ℝ) : Coord 4 := make V q M 0

theorem cauchy3 (x y : Fin 3 → ℝ) : (∑ l, x l * y l) ^ 2 ≤ (∑ l, x l ^ 2) * ∑ l, y l ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- **Masses add up to at least their sum.** -/
theorem mass_adds (h0 : 0 < V (space q)) {m m' : ℝ} (hm : 0 ≤ m) (hm' : 0 ≤ m') {k k' : Coord 4} (k0 : 0 < seen V q k) (k0' : 0 < seen V q k') (h : quad (rest V) q k ≤ -m ^ 2) (h' : quad (rest V) q k' ≤ -m' ^ 2) :
    0 < seen V q (k + k') ∧ quad (rest V) q (k + k') ≤ -(m + m') ^ 2 := by
  refine ⟨by rw [seen_add]; exact add_pos k0 k0', ?_⟩
  rw [quad_seen h0] at h h' ⊢
  rw [seen_add, felt_add]
  have e : ∑ l, (felt V q k + felt V q k') l ^ 2 = ∑ l, felt V q k l ^ 2 + 2 * (∑ l, felt V q k l * felt V q k' l) + ∑ l, felt V q k' l ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [Pi.add_apply]; ring
  rw [e]
  have c := cauchy3 (felt V q k) (felt V q k')
  have s1 : 0 ≤ ∑ l, felt V q k l ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
  have s2 : 0 ≤ ∑ l, felt V q k' l ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
  generalize ∑ l, felt V q k l ^ 2 = P at *
  generalize ∑ l, felt V q k' l ^ 2 = Q at *
  generalize ∑ l, felt V q k l * felt V q k' l = R at *
  generalize seen V q k = a at *
  generalize seen V q k' = b at *
  have key : m * m' + R ≤ a * b := by
    refine le_of_sq_le_sq ?_ (mul_pos k0 k0').le
    have h1 : (m ^ 2 + P) * (m' ^ 2 + Q) ≤ a ^ 2 * b ^ 2 := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h2 : 2 * (m * m') * R ≤ m ^ 2 * Q + m' ^ 2 * P := by
      have h3 : (2 * (m * m') * R) ^ 2 ≤ (m ^ 2 * Q + m' ^ 2 * P) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left c (sq_nonneg (m * m')), sq_nonneg (m ^ 2 * Q - m' ^ 2 * P)]
      exact le_of_sq_le_sq h3 (by positivity)
    nlinarith
  nlinarith

/-- The length of a ray and a body at rest together. -/
theorem quad_ray_still (h0 : 0 < V (space q)) {k : Coord 4} (hk : quad (rest V) q k = 0) (M : ℝ) : quad (rest V) q (k + still V q M) = -(M ^ 2 + 2 * M * seen V q k) := by
  rw [quad_seen h0] at hk ⊢
  rw [seen_add, felt_add, still, (seen_make h0 M 0).1, (seen_make h0 M 0).2, add_zero]
  linarith

/-! ## 1. The price -/

/-- **What a ray must bring to make a pair at a nucleus at rest**: at least `2m + 2m²/M`. -/
theorem light_must_bring (h0 : 0 < V (space q)) {m M : ℝ} (hm : 0 ≤ m) (hM : 0 < M) {k u v n : Coord 4} (hk : IsLight V q k) (hu : IsMass V q m u) (hv : IsMass V q m v) (hn : IsMass V q M n) (h : k + still V q M = u + v + n) :
    2 * m + 2 * m ^ 2 / M ≤ seen V q k := by
  have h1 := mass_adds h0 hm hm hu.1 hv.1 hu.2.le hv.2.le
  have h2 := mass_adds h0 (add_nonneg hm hm) hM.le h1.1 hn.1 h1.2 hn.2.le
  rw [← h, quad_ray_still h0 hk.2] at h2
  have h3 : 2 * m + 2 * m ^ 2 / M = (2 * m * M + 2 * m ^ 2) / M := by field_simp
  rw [h3, div_le_iff₀ hM]
  nlinarith [h2.2]

/-- **Always more than two rest masses.** -/
theorem more_than_two (h0 : 0 < V (space q)) {m M : ℝ} (hm : 0 < m) (hM : 0 < M) {k u v n : Coord 4} (hk : IsLight V q k) (hu : IsMass V q m u) (hv : IsMass V q m v) (hn : IsMass V q M n) (h : k + still V q M = u + v + n) : 2 * m < seen V q k := by
  have h1 := light_must_bring h0 hm.le hM hk hu hv hn h
  have h2 : 0 < 2 * m ^ 2 / M := by positivity
  linarith

/-- A ray along the first axis. -/
def ray (V : Coord 3 → ℝ) (q : Coord 4) (E : ℝ) : Coord 4 := make V q E ![E, 0, 0]

/-- **The exact border**: a ray of energy `E` can make a pair at a nucleus at rest if and only if `E ≥ 2m + 2m²/M`. -/
theorem light_pays_iff (h0 : 0 < V (space q)) {m M E : ℝ} (hm : 0 < m) (hM : 0 < M) (hE : 0 < E) :
    (∃ u v n, IsMass V q m u ∧ IsMass V q m v ∧ IsMass V q M n ∧ ray V q E + still V q M = u + v + n) ↔ 2 * m + 2 * m ^ 2 / M ≤ E := by
  have sE := seen_make h0 E ![E, 0, 0]
  have hray : IsLight V q (ray V q E) := by
    refine ⟨by rw [ray, sE.1]; exact hE, ?_⟩
    rw [quad_seen h0, ray, sE.1, sE.2, Fin.sum_univ_three]; simp
  constructor
  · rintro ⟨u, v, n, hu, hv, hn, h⟩
    have := light_must_bring h0 hm.le hM hray hu hv hn h
    rwa [ray, sE.1] at this
  · intro h
    have h3 : 2 * m + 2 * m ^ 2 / M = (2 * m * M + 2 * m ^ 2) / M := by field_simp
    rw [h3, div_le_iff₀ hM] at h
    set W := √(M ^ 2 + 2 * M * E) with hW
    have W2 : W ^ 2 = M ^ 2 + 2 * M * E := Real.sq_sqrt (by positivity)
    have W0 : 0 < W := Real.sqrt_pos.2 (by positivity)
    have WM : 2 * m + M ≤ W := le_of_sq_le_sq (by rw [W2]; nlinarith) W0.le
    have hWn := W0.ne'
    have hmn := hm.ne'
    set a := (W - M) / (2 * m) with ha
    have a1 : 1 ≤ a := by rw [ha, le_div_iff₀ (by positivity)]; linarith
    have b2 : √(a ^ 2 - 1) ^ 2 = a ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    set b := √(a ^ 2 - 1)
    have part : ∀ s : ℝ, s ^ 2 = 1 → IsMass V q m (make V q (m * (a * ((E + M) / W))) ![m * (a * (E / W)), m * (s * b), 0]) := fun s hs => by
      obtain ⟨p1, p2⟩ := seen_make h0 (m * (a * ((E + M) / W))) ![m * (a * (E / W)), m * (s * b), 0]
      refine ⟨by rw [p1]; positivity, ?_⟩
      rw [quad_seen h0, p1, p2, Fin.sum_univ_three]
      show -(m * (a * ((E + M) / W))) ^ 2 + ((m * (a * (E / W))) ^ 2 + (m * (s * b)) ^ 2 + 0 ^ 2) = -m ^ 2
      have e1 : ((E + M) / W) ^ 2 - (E / W) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← sub_div, W2, div_eq_one_iff_eq (by positivity)]; ring
      linear_combination (-(m ^ 2 * a ^ 2)) * e1 + m ^ 2 * b ^ 2 * hs + m ^ 2 * b2
    refine ⟨_, _, make V q (M * ((E + M) / W)) ![M * (E / W), 0, 0], part 1 (by norm_num), part (-1) (by norm_num), ?_, ?_⟩
    · obtain ⟨p1, p2⟩ := seen_make h0 (M * ((E + M) / W)) ![M * (E / W), 0, 0]
      refine ⟨by rw [p1]; positivity, ?_⟩
      rw [quad_seen h0, p1, p2, Fin.sum_univ_three]
      show -(M * ((E + M) / W)) ^ 2 + ((M * (E / W)) ^ 2 + 0 ^ 2 + 0 ^ 2) = -M ^ 2
      have e1 : ((E + M) / W) ^ 2 - (E / W) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← sub_div, W2, div_eq_one_iff_eq (by positivity)]; ring
      linear_combination (-(M ^ 2)) * e1
    · have aW : 2 * m * a + M = W := by rw [ha]; field_simp; ring
      refine ext_seen h0 ?_ ?_
      · simp only [seen_add, ray, still, (seen_make h0 _ _).1]
        have : m * (a * ((E + M) / W)) + m * (a * ((E + M) / W)) + M * ((E + M) / W) = (2 * m * a + M) * ((E + M) / W) := by ring
        rw [this, aW]; field_simp
      · simp only [felt_add, ray, still, (seen_make h0 _ _).2]
        funext l
        fin_cases l
        · show E + 0 = m * (a * (E / W)) + m * (a * (E / W)) + M * (E / W)
          have : m * (a * (E / W)) + m * (a * (E / W)) + M * (E / W) = (2 * m * a + M) * (E / W) := by ring
          rw [this, aW]; field_simp; ring
        · show (0 : ℝ) + 0 = m * (1 * b) + m * (-1 * b) + 0
          ring
        · show (0 : ℝ) + 0 = 0 + 0 + 0
          ring

/-- **At a heavy nucleus it is two rest masses.** -/
theorem heavy_nucleus (m : ℝ) : Tendsto (fun M => 2 * m + 2 * m ^ 2 / M) atTop (𝓝 (2 * m)) := by
  simpa using (tendsto_const_nhds (x := 2 * m)).add ((tendsto_const_nhds (x := 2 * m ^ 2)).div_atTop tendsto_id)

/-- At another electron it is four. -/
theorem at_an_electron {m : ℝ} (hm : 0 < m) : 2 * m + 2 * m ^ 2 / m = 4 * m := by field_simp; ring

/-- A body has at least the energy of its mass. -/
theorem mass_le_seen (h0 : 0 < V (space q)) {m : ℝ} {k : Coord 4} (hk : IsMass V q m k) : m ≤ seen V q k := by
  obtain ⟨h1, h2⟩ := hk
  rw [quad_seen h0] at h2
  have s : 0 ≤ ∑ l, felt V q k l ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
  exact le_of_sq_le_sq (by linarith) h1.le

/-- **What is above two rest masses is motion**: of the electron, the positron and the nucleus, none of it less than zero. -/
theorem excess_is_motion (h0 : 0 < V (space q)) {m M : ℝ} {k u v n : Coord 4} (hu : IsMass V q m u) (hv : IsMass V q m v) (hn : IsMass V q M n) (h : k + still V q M = u + v + n) :
    seen V q k - 2 * m = (seen V q u - m) + (seen V q v - m) + (seen V q n - M) ∧ 0 ≤ seen V q u - m ∧ 0 ≤ seen V q v - m ∧ 0 ≤ seen V q n - M := by
  refine ⟨?_, sub_nonneg.2 (mass_le_seen h0 hu), sub_nonneg.2 (mass_le_seen h0 hv), sub_nonneg.2 (mass_le_seen h0 hn)⟩
  have h1 := congrArg (seen V q) h
  simp only [seen_add, still, (seen_make h0 _ _).1] at h1
  linarith

/-! ## 2. Two rays, and the way back -/

/-- **Two rays make a pair only if the product of their energies is at least `m²`.** -/
theorem two_rays (h0 : 0 < V (space q)) {m : ℝ} (hm : 0 ≤ m) {k k' u v : Coord 4} (hk : IsLight V q k) (hk' : IsLight V q k') (hu : IsMass V q m u) (hv : IsMass V q m v) (h : k + k' = u + v) : m ^ 2 ≤ seen V q k * seen V q k' := by
  have h1 := (mass_adds h0 hm hm hu.1 hv.1 hu.2.le hv.2.le).2
  rw [← h, quad_seen h0, seen_add, felt_add] at h1
  have a := hk.2
  have b := hk'.2
  rw [quad_seen h0] at a b
  have e : ∑ l, (felt V q k + felt V q k') l ^ 2 = ∑ l, felt V q k l ^ 2 + 2 * (∑ l, felt V q k l * felt V q k' l) + ∑ l, felt V q k' l ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [Pi.add_apply]; ring
  rw [e] at h1
  have c := cauchy3 (felt V q k) (felt V q k')
  rw [show ∑ l, felt V q k l ^ 2 = seen V q k ^ 2 by linarith, show ∑ l, felt V q k' l ^ 2 = seen V q k' ^ 2 by linarith, ← mul_pow] at c
  have d := neg_le_of_abs_le (abs_le_of_sq_le_sq c (mul_pos hk.1 hk'.1).le)
  rw [show ∑ l, felt V q k l ^ 2 = seen V q k ^ 2 by linarith, show ∑ l, felt V q k' l ^ 2 = seen V q k' ^ 2 by linarith] at h1
  nlinarith

/-- **A pair at rest gives two rays of one rest mass each, in opposite directions.** -/
theorem rest_gives_two (h0 : 0 < V (space q)) {m : ℝ} (hm : 0 < m) {k k' : Coord 4} (hk : IsLight V q k) (hk' : IsLight V q k') (h : k + k' = still V q m + still V q m) : seen V q k = m ∧ seen V q k' = m ∧ felt V q k' = -felt V q k := by
  have h1 := congrArg (seen V q) h
  have h2 := congrArg (felt V q) h
  simp only [seen_add, still, (seen_make h0 _ _).1] at h1
  simp only [felt_add, still, (seen_make h0 _ _).2, add_zero] at h2
  have h3 : felt V q k' = -felt V q k := eq_neg_of_add_eq_zero_right h2
  have a := hk.2
  have b := hk'.2
  rw [quad_seen h0] at a b
  rw [h3] at b
  simp only [Pi.neg_apply, neg_sq] at b
  have h4 : (seen V q k - seen V q k') * (seen V q k + seen V q k') = 0 := by linear_combination b - a
  have h5 : seen V q k - seen V q k' = 0 := (mul_eq_zero.1 h4).resolve_right (add_pos hk.1 hk'.1).ne'
  exact ⟨by linarith, by linarith, h3⟩

end place

end RH.ShrinkingPair.LightPays

end

#print axioms RH.ShrinkingPair.LightPays.mass_adds
#print axioms RH.ShrinkingPair.LightPays.light_must_bring
#print axioms RH.ShrinkingPair.LightPays.more_than_two
#print axioms RH.ShrinkingPair.LightPays.light_pays_iff
#print axioms RH.ShrinkingPair.LightPays.heavy_nucleus
#print axioms RH.ShrinkingPair.LightPays.excess_is_motion
#print axioms RH.ShrinkingPair.LightPays.two_rays
#print axioms RH.ShrinkingPair.LightPays.rest_gives_two
