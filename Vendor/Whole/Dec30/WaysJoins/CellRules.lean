import Vendor.Whole.Dec30.WaysJoins.ForcedRegge

/-!
# The laws of one strain on the cells that the units keep

Tom, 2026-12-30: "see if we can use the mechanism of number theory frobiewus and get to the physics", "the split is frobius around the circle".

* `Law`: a law for one number at each hole: finitely many points with a weight each, the same for points that Hurwitz's units exchange, from the left or from the right. `Law.Wave`: a strain `E` that obeys `Σ w(z) E(Y + z) = 0` at every hole and only takes on a phase from site to site.
* **`Law.cond_of_wave`**: a wave of a law lies on its condition, a 3×3 determinant in the sums over the three classes of holes and over the sites.
* `Law.round`: the second moment of every class is round. **`law_meets`**: if the sites weigh as much as a class of holes, the condition is one of those of `Forced.lean`. That balance is what leaves free a strain with one number on each class of holes and the sum 0, as `(1, −1, 0)`; a strain that is the same on all three classes is not free.
* **`law_forced`**: so for every such law with weight at the sites, and with different inertias of the sites and of a class of holes, there is one number `m`, and in every direction its waves at `1 + s q²` have `s₀² = m (split3 n)²`.
* `reggeLaw`, `reggeLaw_numbers`: the law that the strain obeys under Regge's rule (`strain_law`), 8 at the hole and 1 at each of the 24 units.

**What it teaches.** `TogetherFirst` need not be asked for: every such law has it, since its second moments are round.

**Triviality check.** The weights are only asked to be kept. The points of a rung need not be one orbit of the units.
**Not covered.** Laws that mix the two differences of a cell's three lengths, which `ω` turns into each other: here there is one number at each hole, and a weight does not see the class.
**Not shown.** That a law has waves near the light cone at all; for the law of an odd rung `m` with `N(m) ≠ 0` it is `rung_waves` in `RungWaves.lean`, where `Law.wave_iff` is the converse of `Law.cond_of_wave`. The number can be 0: 12 on the 24 units, 1 on the 96 quaternions of norm 3 and 128 at the hole have `m = 0` and two real waves in the four directions tried (computed), so at this order they run together.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open Filter Topology Asymptotics
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. A law by its weights -/

/-- A point of the lattice of sites and holes, in half units: four even numbers or four odd ones. -/
def isPoint (z : V4) : Prop := z 0 % 2 = z 1 % 2 ∧ z 1 % 2 = z 2 % 2 ∧ z 2 % 2 = z 3 % 2

/-- The six maps of the points that go with `units6`: `(g K)·z = K·(g' z)`. -/
def backI (z : V4) : V4 := ![z 1, -z 0, z 3, -z 2]
def backJ (z : V4) : V4 := ![z 2, -z 3, -z 0, z 1]
def backW (z : V4) : V4 := ![(z 0 + z 1 + z 2 + z 3) / 2, (-z 0 + z 1 + z 2 - z 3) / 2, (-z 0 - z 1 + z 2 + z 3) / 2, (-z 0 + z 1 - z 2 + z 3) / 2]
def backI' (z : V4) : V4 := ![z 1, -z 0, -z 3, z 2]
def backJ' (z : V4) : V4 := ![z 2, z 3, -z 0, -z 1]
def backW' (z : V4) : V4 := ![(z 0 + z 1 + z 2 + z 3) / 2, (-z 0 + z 1 - z 2 + z 3) / 2, (-z 0 + z 1 + z 2 - z 3) / 2, (-z 0 - z 1 + z 2 + z 3) / 2]

/-- **A law for the strain of the cells**: finitely many points `Z`, each with a weight, the same for points that Hurwitz's units exchange, from the left or from the right. The strain at a hole `Y` and its neighbours obey `Σ w(z) E(Y + z) = 0`. Regge's rule is `8` at 0 and `1` on the 24 units (`strain_law`). -/
structure Law where
  Z : Finset V4
  w : V4 → ℂ
  point : ∀ z ∈ Z, isPoint z
  kept : ∀ g ∈ [backI, backJ, backW, backI', backJ', backW'], ∀ z ∈ Z, g z ∈ Z ∧ w (g z) = w z

/-- The sum of a function over the points of a law of one class: `none` for the sites, `d` for the holes of the class `d`. -/
def Law.sum (L : Law) (f : V4 → ℂ) (d : Option (Fin 3)) : ℂ := ∑ z ∈ L.Z, if (if onSite z then none else some (kind z)) = d then L.w z * f z else 0

/-- The condition for a wave: the determinant of the matrix with the sum over the sites on the diagonal and those over the third class beside it. -/
def Law.cond (L : Law) (K : Fin 4 → ℂ) : ℂ := (L.sum (phase K) none) ^ 3 - L.sum (phase K) none * ((L.sum (phase K) (some 0)) ^ 2 + (L.sum (phase K) (some 1)) ^ 2 + (L.sum (phase K) (some 2)) ^ 2) + 2 * L.sum (phase K) (some 0) * L.sum (phase K) (some 1) * L.sum (phase K) (some 2)

/-- **A wave of a law**: a strain `E` that from site to site only takes on the phase of `K`, that is 0 at the sites and not at every hole, and that obeys the law at every hole. -/
def Law.Wave (L : Law) (K : Fin 4 → ℂ) : Prop := ∃ E : V4 → ℂ, (∀ {x}, even4 x → ∀ Y, E (x + x + Y) = phase K (x + x) * E Y) ∧ (∀ {Y}, onSite Y → E Y = 0) ∧ (∀ Y, isHole Y → ∑ z ∈ L.Z, L.w z * E (Y + z) = 0) ∧ ∃ Y, isHole Y ∧ E Y ≠ 0

theorem three_classes : ∀ c : Fin 3, c ≠ c + 1 ∧ c ≠ c + 2 ∧ c + 1 ≠ c + 2 ∧ -c - (c + 1) = c + 2 ∧ -c - (c + 2) = c + 1 ∧ ∀ d, d ≠ c → d = c + 1 ∨ d = c + 2 := by decide

set_option maxHeartbeats 1600000 in
theorem point_step (c : Fin 3) {z : V4} (hz : isPoint z) : (onSite z → ¬ onSite (spine c + z) ∧ kind (spine c + z) = c) ∧
    (¬ onSite z → kind z = c → onSite (spine c + z)) ∧ (¬ onSite z → kind z ≠ c → ¬ onSite (spine c + z) ∧ kind (spine c + z) = -c - kind z) ∧ isPoint (spine c + z) := by
  obtain ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩, ⟨c0, c1, c2, c3⟩⟩ := spine_vals
  obtain ⟨h1, h2, h3⟩ := hz
  have e0 : ∀ i, (spine c + z) i = spine c i + z i := fun _ => rfl
  simp only [onSite, isPoint, e0]
  by_cases p : z 0 % 2 = 0
  · by_cases s : (z 0 + z 1 + z 2 + z 3) % 4 = 0
    · -- a site
      refine ⟨fun h => ⟨?_, ?_⟩, fun h => absurd ⟨p, by omega, by omega, by omega, s⟩ h, fun h => absurd ⟨p, by omega, by omega, by omega, s⟩ h, ?_⟩
      · fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3] <;> omega
      · simp only [kind, e0]
        fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3]
        · rw [if_pos (by omega)]
        · rw [if_neg (by omega), if_pos (by omega)]
        · rw [if_neg (by omega), if_neg (by omega)]
      · fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3] <;> omega
    · have k : kind z = 0 := by rw [kind, if_pos p]
      rw [k]
      refine ⟨fun h => absurd h.2.2.2.2 s, fun _ h => ?_, fun _ h => ⟨?_, ?_⟩, ?_⟩
      · subst h; simp only [a0, a1, a2, a3]; omega
      · fin_cases c
        · exact absurd rfl h
        · simp only [Fin.mk_one, b0, b1, b2, b3]; omega
        · simp only [Fin.reduceFinMk, c0, c1, c2, c3]; omega
      · simp only [kind, e0]; fin_cases c
        · exact absurd rfl h
        · simp only [Fin.mk_one, b0, b1, b2, b3]; rw [if_neg (by omega), if_neg (by omega)]; decide
        · simp only [Fin.reduceFinMk, c0, c1, c2, c3]; rw [if_neg (by omega), if_pos (by omega)]; decide
      · fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3] <;> omega
  · by_cases s : (z 0 + z 1 + z 2 + z 3) % 4 = 0
    · have k : kind z = 1 := by rw [kind, if_neg p, if_pos s]
      rw [k]
      refine ⟨fun h => absurd h.1 p, fun _ h => ?_, fun _ h => ⟨?_, ?_⟩, ?_⟩
      · subst h; simp only [b0, b1, b2, b3]; omega
      · fin_cases c
        · simp only [Fin.zero_eta, a0, a1, a2, a3]; omega
        · exact absurd rfl h
        · simp only [Fin.reduceFinMk, c0, c1, c2, c3]; omega
      · simp only [kind, e0]; fin_cases c
        · simp only [Fin.zero_eta, a0, a1, a2, a3]; rw [if_neg (by omega), if_neg (by omega)]; decide
        · exact absurd rfl h
        · simp only [Fin.reduceFinMk, c0, c1, c2, c3]; rw [if_pos (by omega)]; decide
      · fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3] <;> omega
    · have k : kind z = 2 := by rw [kind, if_neg p, if_neg s]
      rw [k]
      refine ⟨fun h => absurd h.1 p, fun _ h => ?_, fun _ h => ⟨?_, ?_⟩, ?_⟩
      · subst h; simp only [c0, c1, c2, c3]; omega
      · fin_cases c
        · simp only [Fin.zero_eta, a0, a1, a2, a3]; omega
        · simp only [Fin.mk_one, b0, b1, b2, b3]; omega
        · exact absurd rfl h
      · simp only [kind, e0]; fin_cases c
        · simp only [Fin.zero_eta, a0, a1, a2, a3]; rw [if_neg (by omega), if_pos (by omega)]; decide
        · simp only [Fin.mk_one, b0, b1, b2, b3]; rw [if_pos (by omega)]; decide
        · exact absurd rfl h
      · fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3] <;> omega

set_option maxHeartbeats 1000000 in
/-- **A wave of such a law lies on its condition.** -/
theorem Law.cond_of_wave (L : Law) {K : Fin 4 → ℂ} {E : V4 → ℂ} (wave : ∀ {x}, even4 x → ∀ Y, E (x + x + Y) = phase K (x + x) * E Y) (site : ∀ {Y}, onSite Y → E Y = 0)
    (law : ∀ Y, isHole Y → ∑ z ∈ L.Z, L.w z * E (Y + z) = 0) (some : ∃ Y, isHole Y ∧ E Y ≠ 0) : L.cond K = 0 := by
  let B : Fin 3 → ℂ := fun c => E (spine c) / phase K (spine c)
  have e : ∀ {Y}, isPoint Y → ¬ onSite Y → E Y = B (kind Y) * phase K Y := fun {Y} hp o => by
    obtain ⟨x, hx, hY⟩ := hole_of hp o
    generalize kind Y = c at hY ⊢
    rw [hY, wave hx, phase_add K (x + x) (spine c)]; simp only [B]
    have := phase_ne K (spine c); field_simp
  have z0 : even4 0 := by simp [even4]
  have pt : ∀ c, isPoint (spine c) := by unfold isPoint; decide
  have ks : ∀ c, kind (spine c) = c := fun c => by have := (kind_spine z0 c).1; simpa using this
  let N : Matrix (Fin 3) (Fin 3) ℂ := !![L.sum (phase K) none, L.sum (phase K) (Option.some 2), L.sum (phase K) (Option.some 1); L.sum (phase K) (Option.some 2), L.sum (phase K) none, L.sum (phase K) (Option.some 0);
    L.sum (phase K) (Option.some 1), L.sum (phase K) (Option.some 0), L.sum (phase K) none]
  have term : ∀ c, ∀ z ∈ L.Z, L.w z * E (spine c + z) = phase K (spine c) * ((if (if onSite z then none else Option.some (kind z)) = none then L.w z * phase K z else 0) * B c +
      ((if (if onSite z then none else Option.some (kind z)) = Option.some (c + 1) then L.w z * phase K z else 0) * B (c + 2) + (if (if onSite z then none else Option.some (kind z)) = Option.some (c + 2) then L.w z * phase K z else 0) * B (c + 1))) := fun c z hz => by
    obtain ⟨s1, s2, s3, s4⟩ := point_step c (L.point z hz)
    by_cases o : onSite z
    · obtain ⟨a, b⟩ := s1 o
      rw [e s4 a, b, phase_add]; simp only [if_pos o, reduceCtorEq, if_true, if_false, zero_mul, add_zero]; ring
    · simp only [if_neg o, reduceCtorEq, if_false, Option.some.injEq, zero_mul, zero_add]
      by_cases k : kind z = c
      · rw [site (s2 o k), k, if_neg (three_classes c).1, if_neg (three_classes c).2.1]; ring
      · obtain ⟨a, b⟩ := s3 o k
        rw [e s4 a, b, phase_add]
        have : kind z = c + 1 ∨ kind z = c + 2 := (three_classes c).2.2.2.2.2 _ k
        rcases this with d | d
        · rw [d, if_pos rfl, if_neg (three_classes c).2.2.1, (three_classes c).2.2.2.1]; ring
        · rw [d, if_neg (three_classes c).2.2.1.symm, if_pos rfl, (three_classes c).2.2.2.2.1]; ring
  have row : ∀ c, L.sum (phase K) none * B c + (L.sum (phase K) (Option.some (c + 1)) * B (c + 2) + L.sum (phase K) (Option.some (c + 2)) * B (c + 1)) = 0 := fun c => by
    have h := law (spine c) ⟨0, z0, c, by simp⟩
    rw [Finset.sum_congr rfl (term c), ← Finset.mul_sum] at h
    have h := (mul_eq_zero.1 h).resolve_left (phase_ne _ _)
    simp only [Law.sum, Finset.sum_mul, ← Finset.sum_add_distrib]; exact h
  have k : N.mulVec B = 0 := by
    funext c
    have := row c
    fin_cases c <;> simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this ⊢ <;> linear_combination this
  obtain ⟨Y, ⟨x, hx, c, rfl⟩, ne⟩ := some
  have B0 : B ≠ 0 := fun b => ne (by
    have := congrFun b c
    have q : E (spine c) = 0 := by simpa [B, phase_ne] using this
    rw [wave hx, q, mul_zero])
  have d := Matrix.exists_mulVec_eq_zero_iff.1 ⟨B, B0, k⟩
  rw [Matrix.det_fin_three] at d; simp [N] at d
  rw [Law.cond]; linear_combination d

/-! ## 2. Such a condition is kept by the units -/

theorem half_cast {x : ℤ} (h : x % 2 = 0) : ((x / 2 : ℤ) : ℂ) = x / 2 := by
  have : x / 2 * 2 = x := by omega
  have c : ((x / 2 : ℤ) : ℂ) * 2 = x := by exact_mod_cast this
  linear_combination c / 2

/-- A map of the points that keeps the sites, adds `s` to the class of a hole, and exchanges points one to one. -/
def Good (b : V4 → V4) (s : Fin 3) : Prop := (∀ z, isPoint z → (onSite (b z) ↔ onSite z) ∧ (¬ onSite z → kind (b z) = kind z + s)) ∧ ∀ y z, isPoint y → isPoint z → b y = b z → y = z

theorem kind_same {y z : V4} (p : y 0 % 2 = 0 ↔ z 0 % 2 = 0) (q : z 0 % 2 ≠ 0 → ((y 0 + y 1 + y 2 + y 3) % 4 = 0 ↔ (z 0 + z 1 + z 2 + z 3) % 4 = 0)) : kind y = kind z := by
  unfold kind
  by_cases h : z 0 % 2 = 0
  · rw [if_pos h, if_pos (p.2 h)]
  · rw [if_neg h, if_neg fun k => h (p.1 k)]
    by_cases k : (z 0 + z 1 + z 2 + z 3) % 4 = 0
    · rw [if_pos k, if_pos ((q h).2 k)]
    · rw [if_neg k, if_neg fun l => k ((q h).1 l)]

theorem kind_two {y z : V4} (a : z 0 % 2 = 0 → y 0 % 2 ≠ 0 ∧ (y 0 + y 1 + y 2 + y 3) % 4 ≠ 0) (b : z 0 % 2 ≠ 0 → (z 0 + z 1 + z 2 + z 3) % 4 = 0 → y 0 % 2 = 0)
    (c : z 0 % 2 ≠ 0 → (z 0 + z 1 + z 2 + z 3) % 4 ≠ 0 → y 0 % 2 ≠ 0 ∧ (y 0 + y 1 + y 2 + y 3) % 4 = 0) : kind y = kind z + 2 := by
  unfold kind
  by_cases h : z 0 % 2 = 0
  · rw [if_pos h, if_neg (a h).1, if_neg (a h).2]; rfl
  · by_cases k : (z 0 + z 1 + z 2 + z 3) % 4 = 0
    · rw [if_neg h, if_pos k, if_pos (b h k)]; rfl
    · rw [if_neg h, if_neg k, if_neg (c h k).1, if_pos (c h k).2]; rfl

theorem good_I : Good backI 0 := by
  refine ⟨fun z hz => ?_, fun y z hy hz h => ?_⟩
  · unfold isPoint at hz
    have e0 : backI z 0 = z 1 := rfl
    have e1 : backI z 1 = -z 0 := rfl
    have e2 : backI z 2 = z 3 := rfl
    have e3 : backI z 3 = -z 2 := rfl
    refine ⟨by unfold onSite; omega, fun h => ?_⟩
    unfold onSite at h
    rw [add_zero]; exact kind_same (by omega) (by omega)
  · unfold isPoint at hy hz
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
    have e0 : backI z 0 = z 1 := rfl
    have e1 : backI z 1 = -z 0 := rfl
    have e2 : backI z 2 = z 3 := rfl
    have e3 : backI z 3 = -z 2 := rfl
    have f0 : backI y 0 = y 1 := rfl
    have f1 : backI y 1 = -y 0 := rfl
    have f2 : backI y 2 = y 3 := rfl
    have f3 : backI y 3 = -y 2 := rfl
    funext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

theorem good_J : Good backJ 0 := by
  refine ⟨fun z hz => ?_, fun y z hy hz h => ?_⟩
  · unfold isPoint at hz
    have e0 : backJ z 0 = z 2 := rfl
    have e1 : backJ z 1 = -z 3 := rfl
    have e2 : backJ z 2 = -z 0 := rfl
    have e3 : backJ z 3 = z 1 := rfl
    refine ⟨by unfold onSite; omega, fun h => ?_⟩
    unfold onSite at h
    rw [add_zero]; exact kind_same (by omega) (by omega)
  · unfold isPoint at hy hz
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
    have e0 : backJ z 0 = z 2 := rfl
    have e1 : backJ z 1 = -z 3 := rfl
    have e2 : backJ z 2 = -z 0 := rfl
    have e3 : backJ z 3 = z 1 := rfl
    have f0 : backJ y 0 = y 2 := rfl
    have f1 : backJ y 1 = -y 3 := rfl
    have f2 : backJ y 2 = -y 0 := rfl
    have f3 : backJ y 3 = y 1 := rfl
    funext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

theorem good_W : Good backW 2 := by
  refine ⟨fun z hz => ?_, fun y z hy hz h => ?_⟩
  · obtain ⟨p1, p2, p3⟩ := hz
    have fin : ∀ u0 u1 u2 u3 : ℤ, backW z 0 = u0 → backW z 1 = u1 → backW z 2 = u2 → backW z 3 = u3 → ((u0 % 2 = 0 ∧ u1 % 2 = 0 ∧ u2 % 2 = 0 ∧ u3 % 2 = 0 ∧ (u0 + u1 + u2 + u3) % 4 = 0) ↔ onSite z) →
        (¬ onSite z → (z 0 % 2 = 0 → u0 % 2 ≠ 0 ∧ (u0 + u1 + u2 + u3) % 4 ≠ 0) ∧ (z 0 % 2 ≠ 0 → (z 0 + z 1 + z 2 + z 3) % 4 = 0 → u0 % 2 = 0) ∧ (z 0 % 2 ≠ 0 → (z 0 + z 1 + z 2 + z 3) % 4 ≠ 0 → u0 % 2 ≠ 0 ∧ (u0 + u1 + u2 + u3) % 4 = 0)) →
        (onSite (backW z) ↔ onSite z) ∧ (¬ onSite z → kind (backW z) = kind z + 2) := by
      rintro _ _ _ _ rfl rfl rfl rfl a k
      exact ⟨a, fun o => kind_two (k o).1 (k o).2.1 (k o).2.2⟩
    rcases Int.emod_two_eq_zero_or_one (z 0) with p | p
    · obtain ⟨a0, h0⟩ : ∃ a, z 0 = 2 * a := ⟨z 0 / 2, by omega⟩; obtain ⟨a1, h1⟩ : ∃ a, z 1 = 2 * a := ⟨z 1 / 2, by omega⟩; obtain ⟨a2, h2⟩ : ∃ a, z 2 = 2 * a := ⟨z 2 / 2, by omega⟩; obtain ⟨a3, h3⟩ : ∃ a, z 3 = 2 * a := ⟨z 3 / 2, by omega⟩
      clear p p1 p2 p3
      refine fin (a0 + a1 + a2 + a3) (-a0 + a1 + a2 - a3) (-a0 - a1 + a2 + a3) (-a0 + a1 - a2 + a3) ?_ ?_ ?_ ?_ ?_ ?_
      · show (z 0 + z 1 + z 2 + z 3) / 2 = _; rw [h0, h1, h2, h3]; omega
      · show (-z 0 + z 1 + z 2 - z 3) / 2 = _; rw [h0, h1, h2, h3]; omega
      · show (-z 0 - z 1 + z 2 + z 3) / 2 = _; rw [h0, h1, h2, h3]; omega
      · show (-z 0 + z 1 - z 2 + z 3) / 2 = _; rw [h0, h1, h2, h3]; omega
      · unfold onSite; rw [h0, h1, h2, h3]; clear h0 h1 h2 h3 fin; constructor <;> rintro ⟨q0, q1, q2, q3, q4⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
      · unfold onSite; rw [h0, h1, h2, h3]; clear h0 h1 h2 h3 fin; intro o; refine ⟨fun q => ⟨?_, ?_⟩, fun q r => ?_, fun q r => ⟨?_, ?_⟩⟩ <;> omega
    · obtain ⟨a0, h0⟩ : ∃ a, z 0 = 2 * a + 1 := ⟨z 0 / 2, by omega⟩; obtain ⟨a1, h1⟩ : ∃ a, z 1 = 2 * a + 1 := ⟨z 1 / 2, by omega⟩; obtain ⟨a2, h2⟩ : ∃ a, z 2 = 2 * a + 1 := ⟨z 2 / 2, by omega⟩; obtain ⟨a3, h3⟩ : ∃ a, z 3 = 2 * a + 1 := ⟨z 3 / 2, by omega⟩
      clear p p1 p2 p3
      refine fin (a0 + a1 + a2 + a3 + 2) (-a0 + a1 + a2 - a3) (-a0 - a1 + a2 + a3) (-a0 + a1 - a2 + a3) ?_ ?_ ?_ ?_ ?_ ?_
      · show (z 0 + z 1 + z 2 + z 3) / 2 = _; rw [h0, h1, h2, h3]; omega
      · show (-z 0 + z 1 + z 2 - z 3) / 2 = _; rw [h0, h1, h2, h3]; omega
      · show (-z 0 - z 1 + z 2 + z 3) / 2 = _; rw [h0, h1, h2, h3]; omega
      · show (-z 0 + z 1 - z 2 + z 3) / 2 = _; rw [h0, h1, h2, h3]; omega
      · unfold onSite; rw [h0, h1, h2, h3]; clear h0 h1 h2 h3 fin; constructor <;> rintro ⟨q0, q1, q2, q3, q4⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
      · unfold onSite; rw [h0, h1, h2, h3]; clear h0 h1 h2 h3 fin; intro o; refine ⟨fun q => ⟨?_, ?_⟩, fun q r => ?_, fun q r => ⟨?_, ?_⟩⟩ <;> omega
  · obtain ⟨a1, a2, a3⟩ := hz; obtain ⟨b1, b2, b3⟩ := hy
    have g0 : y 0 + y 1 + y 2 + y 3 = z 0 + z 1 + z 2 + z 3 := by
      have k : (y 0 + y 1 + y 2 + y 3) / 2 = (z 0 + z 1 + z 2 + z 3) / 2 := congrFun h 0
      omega
    have g1 : -y 0 + y 1 + y 2 - y 3 = -z 0 + z 1 + z 2 - z 3 := by
      have k : (-y 0 + y 1 + y 2 - y 3) / 2 = (-z 0 + z 1 + z 2 - z 3) / 2 := congrFun h 1
      omega
    have g2 : -y 0 - y 1 + y 2 + y 3 = -z 0 - z 1 + z 2 + z 3 := by
      have k : (-y 0 - y 1 + y 2 + y 3) / 2 = (-z 0 - z 1 + z 2 + z 3) / 2 := congrFun h 2
      omega
    have g3 : -y 0 + y 1 - y 2 + y 3 = -z 0 + z 1 - z 2 + z 3 := by
      have k : (-y 0 + y 1 - y 2 + y 3) / 2 = (-z 0 + z 1 - z 2 + z 3) / 2 := congrFun h 3
      omega
    clear h a1 a2 a3 b1 b2 b3; funext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

theorem good_I' : Good backI' 0 := by
  refine ⟨fun z hz => ?_, fun y z hy hz h => ?_⟩
  · unfold isPoint at hz
    have e0 : backI' z 0 = z 1 := rfl
    have e1 : backI' z 1 = -z 0 := rfl
    have e2 : backI' z 2 = -z 3 := rfl
    have e3 : backI' z 3 = z 2 := rfl
    refine ⟨by unfold onSite; omega, fun h => ?_⟩
    unfold onSite at h
    rw [add_zero]; exact kind_same (by omega) (by omega)
  · unfold isPoint at hy hz
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
    have e0 : backI' z 0 = z 1 := rfl
    have e1 : backI' z 1 = -z 0 := rfl
    have e2 : backI' z 2 = -z 3 := rfl
    have e3 : backI' z 3 = z 2 := rfl
    have f0 : backI' y 0 = y 1 := rfl
    have f1 : backI' y 1 = -y 0 := rfl
    have f2 : backI' y 2 = -y 3 := rfl
    have f3 : backI' y 3 = y 2 := rfl
    funext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

theorem good_J' : Good backJ' 0 := by
  refine ⟨fun z hz => ?_, fun y z hy hz h => ?_⟩
  · unfold isPoint at hz
    have e0 : backJ' z 0 = z 2 := rfl
    have e1 : backJ' z 1 = z 3 := rfl
    have e2 : backJ' z 2 = -z 0 := rfl
    have e3 : backJ' z 3 = -z 1 := rfl
    refine ⟨by unfold onSite; omega, fun h => ?_⟩
    unfold onSite at h
    rw [add_zero]; exact kind_same (by omega) (by omega)
  · unfold isPoint at hy hz
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
    have e0 : backJ' z 0 = z 2 := rfl
    have e1 : backJ' z 1 = z 3 := rfl
    have e2 : backJ' z 2 = -z 0 := rfl
    have e3 : backJ' z 3 = -z 1 := rfl
    have f0 : backJ' y 0 = y 2 := rfl
    have f1 : backJ' y 1 = y 3 := rfl
    have f2 : backJ' y 2 = -y 0 := rfl
    have f3 : backJ' y 3 = -y 1 := rfl
    funext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

theorem good_W' : Good backW' 2 := by
  refine ⟨fun z hz => ?_, fun y z hy hz h => ?_⟩
  · obtain ⟨p1, p2, p3⟩ := hz
    have fin : ∀ u0 u1 u2 u3 : ℤ, backW' z 0 = u0 → backW' z 1 = u1 → backW' z 2 = u2 → backW' z 3 = u3 → ((u0 % 2 = 0 ∧ u1 % 2 = 0 ∧ u2 % 2 = 0 ∧ u3 % 2 = 0 ∧ (u0 + u1 + u2 + u3) % 4 = 0) ↔ onSite z) →
        (¬ onSite z → (z 0 % 2 = 0 → u0 % 2 ≠ 0 ∧ (u0 + u1 + u2 + u3) % 4 ≠ 0) ∧ (z 0 % 2 ≠ 0 → (z 0 + z 1 + z 2 + z 3) % 4 = 0 → u0 % 2 = 0) ∧ (z 0 % 2 ≠ 0 → (z 0 + z 1 + z 2 + z 3) % 4 ≠ 0 → u0 % 2 ≠ 0 ∧ (u0 + u1 + u2 + u3) % 4 = 0)) →
        (onSite (backW' z) ↔ onSite z) ∧ (¬ onSite z → kind (backW' z) = kind z + 2) := by
      rintro _ _ _ _ rfl rfl rfl rfl a k
      exact ⟨a, fun o => kind_two (k o).1 (k o).2.1 (k o).2.2⟩
    rcases Int.emod_two_eq_zero_or_one (z 0) with p | p
    · obtain ⟨a0, h0⟩ : ∃ a, z 0 = 2 * a := ⟨z 0 / 2, by omega⟩; obtain ⟨a1, h1⟩ : ∃ a, z 1 = 2 * a := ⟨z 1 / 2, by omega⟩; obtain ⟨a2, h2⟩ : ∃ a, z 2 = 2 * a := ⟨z 2 / 2, by omega⟩; obtain ⟨a3, h3⟩ : ∃ a, z 3 = 2 * a := ⟨z 3 / 2, by omega⟩
      clear p p1 p2 p3
      refine fin (a0 + a1 + a2 + a3) (-a0 + a1 - a2 + a3) (-a0 + a1 + a2 - a3) (-a0 - a1 + a2 + a3) ?_ ?_ ?_ ?_ ?_ ?_
      · show (z 0 + z 1 + z 2 + z 3) / 2 = _; rw [h0, h1, h2, h3]; omega
      · show (-z 0 + z 1 - z 2 + z 3) / 2 = _; rw [h0, h1, h2, h3]; omega
      · show (-z 0 + z 1 + z 2 - z 3) / 2 = _; rw [h0, h1, h2, h3]; omega
      · show (-z 0 - z 1 + z 2 + z 3) / 2 = _; rw [h0, h1, h2, h3]; omega
      · unfold onSite; rw [h0, h1, h2, h3]; clear h0 h1 h2 h3 fin; constructor <;> rintro ⟨q0, q1, q2, q3, q4⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
      · unfold onSite; rw [h0, h1, h2, h3]; clear h0 h1 h2 h3 fin; intro o; refine ⟨fun q => ⟨?_, ?_⟩, fun q r => ?_, fun q r => ⟨?_, ?_⟩⟩ <;> omega
    · obtain ⟨a0, h0⟩ : ∃ a, z 0 = 2 * a + 1 := ⟨z 0 / 2, by omega⟩; obtain ⟨a1, h1⟩ : ∃ a, z 1 = 2 * a + 1 := ⟨z 1 / 2, by omega⟩; obtain ⟨a2, h2⟩ : ∃ a, z 2 = 2 * a + 1 := ⟨z 2 / 2, by omega⟩; obtain ⟨a3, h3⟩ : ∃ a, z 3 = 2 * a + 1 := ⟨z 3 / 2, by omega⟩
      clear p p1 p2 p3
      refine fin (a0 + a1 + a2 + a3 + 2) (-a0 + a1 - a2 + a3) (-a0 + a1 + a2 - a3) (-a0 - a1 + a2 + a3) ?_ ?_ ?_ ?_ ?_ ?_
      · show (z 0 + z 1 + z 2 + z 3) / 2 = _; rw [h0, h1, h2, h3]; omega
      · show (-z 0 + z 1 - z 2 + z 3) / 2 = _; rw [h0, h1, h2, h3]; omega
      · show (-z 0 + z 1 + z 2 - z 3) / 2 = _; rw [h0, h1, h2, h3]; omega
      · show (-z 0 - z 1 + z 2 + z 3) / 2 = _; rw [h0, h1, h2, h3]; omega
      · unfold onSite; rw [h0, h1, h2, h3]; clear h0 h1 h2 h3 fin; constructor <;> rintro ⟨q0, q1, q2, q3, q4⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
      · unfold onSite; rw [h0, h1, h2, h3]; clear h0 h1 h2 h3 fin; intro o; refine ⟨fun q => ⟨?_, ?_⟩, fun q r => ?_, fun q r => ⟨?_, ?_⟩⟩ <;> omega
  · obtain ⟨a1, a2, a3⟩ := hz; obtain ⟨b1, b2, b3⟩ := hy
    have g0 : y 0 + y 1 + y 2 + y 3 = z 0 + z 1 + z 2 + z 3 := by
      have k : (y 0 + y 1 + y 2 + y 3) / 2 = (z 0 + z 1 + z 2 + z 3) / 2 := congrFun h 0
      omega
    have g1 : -y 0 + y 1 - y 2 + y 3 = -z 0 + z 1 - z 2 + z 3 := by
      have k : (-y 0 + y 1 - y 2 + y 3) / 2 = (-z 0 + z 1 - z 2 + z 3) / 2 := congrFun h 1
      omega
    have g2 : -y 0 + y 1 + y 2 - y 3 = -z 0 + z 1 + z 2 - z 3 := by
      have k : (-y 0 + y 1 + y 2 - y 3) / 2 = (-z 0 + z 1 + z 2 - z 3) / 2 := congrFun h 2
      omega
    have g3 : -y 0 - y 1 + y 2 + y 3 = -z 0 - z 1 + z 2 + z 3 := by
      have k : (-y 0 - y 1 + y 2 + y 3) / 2 = (-z 0 - z 1 + z 2 + z 3) / 2 := congrFun h 3
      omega
    clear h a1 a2 a3 b1 b2 b3; funext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

/-- Each map of `units6` with its map of the points: `(g K)·z = K·(b z)`. -/
theorem units_line_back : ∀ g ∈ units6, ∃ b ∈ [backI, backJ, backW, backI', backJ', backW'], ∃ s : Fin 3, (∀ K z, isPoint z → ∑ i, g K i * (z i : ℂ) / 2 = ∑ i, K i * (b z i : ℂ) / 2) ∧ Good b s := by
  have par : ∀ z, isPoint z → (z 0 + z 1 + z 2 + z 3) % 2 = 0 ∧ (-z 0 + z 1 + z 2 - z 3) % 2 = 0 ∧ (-z 0 - z 1 + z 2 + z 3) % 2 = 0 ∧ (-z 0 + z 1 - z 2 + z 3) % 2 = 0 := fun z hz => by unfold isPoint at hz; omega
  intro g hg
  simp only [units6, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨backI, by simp, 0, fun K z _ => by rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp [leftI, backI]; ring, good_I⟩
  · exact ⟨backJ, by simp, 0, fun K z _ => by rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp [leftJ, backJ]; ring, good_J⟩
  · refine ⟨backW, by simp, 2, fun K z hz => ?_, good_W⟩
    obtain ⟨p0, p1, p2, p3⟩ := par z hz
    rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp only [leftW, backW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [half_cast p0, half_cast p1, half_cast p2, half_cast p3]; push_cast; ring
  · exact ⟨backI', by simp, 0, fun K z _ => by rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp [rightI, backI']; ring, good_I'⟩
  · exact ⟨backJ', by simp, 0, fun K z _ => by rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp [rightJ, backJ']; ring, good_J'⟩
  · refine ⟨backW', by simp, 2, fun K z hz => ?_, good_W'⟩
    obtain ⟨p0, p1, p2, p3⟩ := par z hz
    rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp only [rightW, backW', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [half_cast p0, half_cast p1, half_cast p2, half_cast p3]; push_cast; ring

/-- What a map of `units6` does to a phase. -/
theorem units_back : ∀ g ∈ units6, ∃ b ∈ [backI, backJ, backW, backI', backJ', backW'], ∃ s : Fin 3, (∀ K z, isPoint z → phase (g K) z = phase K (b z)) ∧ Good b s := fun g hg => by
  obtain ⟨b, hb, s, h, gd⟩ := units_line_back g hg
  exact ⟨b, hb, s, fun K z hz => by rw [phase, phase, h K z hz], gd⟩

/-- The sums of a law over a class after the points were exchanged. -/
theorem Law.sum_back (L : Law) {b : V4 → V4} (hb : b ∈ [backI, backJ, backW, backI', backJ', backW']) {s : Fin 3} (hg : Good b s) (f : V4 → ℂ) : L.sum (fun z => f (b z)) none = L.sum f none ∧ ∀ d, L.sum (fun z => f (b z)) (some d) = L.sum f (some (d + s)) := by
  obtain ⟨hk, inj⟩ := hg
  have m : ∀ z ∈ L.Z, b z ∈ L.Z := fun z hz => (L.kept b hb z hz).1
  have i : Set.InjOn b L.Z := fun y hy z hz h => inj y z (L.point y hy) (L.point z hz) h
  have sj : Set.SurjOn b L.Z L.Z := Finset.surjOn_of_injOn_of_card_le b m i le_rfl
  constructor
  · refine Finset.sum_nbij b m i sj fun z hz => ?_
    obtain ⟨a, -⟩ := hk z (L.point z hz)
    rw [(L.kept b hb z hz).2]
    by_cases o : onSite z
    · rw [if_pos o, if_pos (a.2 o)]
    · rw [if_neg o, if_neg fun h => o (a.1 h)]; simp
  · intro d
    refine Finset.sum_nbij b m i sj fun z hz => ?_
    obtain ⟨a, c⟩ := hk z (L.point z hz)
    rw [(L.kept b hb z hz).2]
    by_cases o : onSite z
    · rw [if_pos o, if_pos (a.2 o)]; simp
    · rw [if_neg o, if_neg fun h => o (a.1 h), c o]; simp only [Option.some.injEq, add_left_inj]

theorem Law.cond_kept (L : Law) : Kept L.cond := fun g hg K => by
  obtain ⟨b, hb, s, hp, gd⟩ := units_back g hg
  obtain ⟨n0, n1⟩ := L.sum_back hb gd (phase K)
  have e : ∀ d, L.sum (phase (g K)) d = L.sum (fun z => phase K (b z)) d := fun d => Finset.sum_congr rfl fun z hz => by rw [hp K z (L.point z hz)]
  simp only [Law.cond, e, n0, n1]
  fin_cases s
  · simp
  · show _ - _ * (L.sum (phase K) (some 1) ^ 2 + L.sum (phase K) (some 2) ^ 2 + L.sum (phase K) (some 0) ^ 2) + 2 * L.sum (phase K) (some 1) * L.sum (phase K) (some 2) * L.sum (phase K) (some 0) = _; ring
  · show _ - _ * (L.sum (phase K) (some 2) ^ 2 + L.sum (phase K) (some 0) ^ 2 + L.sum (phase K) (some 1) ^ 2) + 2 * L.sum (phase K) (some 2) * L.sum (phase K) (some 0) * L.sum (phase K) (some 1) = _; ring

/-! ## 3. Long waves of such a law -/

/-- The weight of a class, and the weight times the square of the distance. -/
def Law.mass (L : Law) (d : Option (Fin 3)) : ℂ := L.sum (fun _ => 1) d
def Law.inertia (L : Law) (d : Option (Fin 3)) : ℂ := L.sum (fun z => ∑ i, (z i : ℂ) ^ 2) d

theorem Law.sum_even (L : Law) (f : V4 → ℂ) (d : Option (Fin 3)) : L.sum (fun z => f (backI z)) d = L.sum f d ∧ L.sum (fun z => f (backJ z)) d = L.sum f d := by
  cases d with
  | none => exact ⟨(L.sum_back (by simp) good_I f).1, (L.sum_back (by simp) good_J f).1⟩
  | some d => exact ⟨by simpa using (L.sum_back (by simp) good_I f).2 d, by simpa using (L.sum_back (by simp) good_J f).2 d⟩

theorem Law.sum_add (L : Law) (f g : V4 → ℂ) (d : Option (Fin 3)) : L.sum (fun z => f z + g z) d = L.sum f d + L.sum g d := by
  simp only [Law.sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring

theorem Law.sum_mul (L : Law) (c : ℂ) (f : V4 → ℂ) (d : Option (Fin 3)) : L.sum (fun z => c * f z) d = c * L.sum f d := by
  simp only [Law.sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring

/-- **The second moment is round**: the units turn every point into a frame. -/
theorem Law.round (L : Law) (K : Fin 4 → ℂ) (d : Option (Fin 3)) : L.sum (fun z => (∑ i, K i * (z i : ℂ) / 2) ^ 2) d = (∑ i, K i ^ 2) * L.inertia d / 16 := by
  let f : V4 → ℂ := fun z => (∑ i, K i * (z i : ℂ) / 2) ^ 2
  have a := (L.sum_even f d).1; have b := (L.sum_even f d).2; have c := (L.sum_even (fun z => f (backI z)) d).2
  have s : L.sum (fun z => (f z + f (backI z)) + (f (backJ z) + f (backI (backJ z)))) d = 4 * L.sum f d := by
    rw [L.sum_add, L.sum_add, L.sum_add, a, b, c, a]; ring
  have r : ∀ z : V4, (f z + f (backI z)) + (f (backJ z) + f (backI (backJ z))) = (∑ i, K i ^ 2) / 4 * ∑ i, (z i : ℂ) ^ 2 := fun z => by
    simp only [f, Fin.sum_univ_four]; simp [backI, backJ]; ring
  simp only [r] at s
  rw [L.sum_mul] at s; show L.sum f d = _; rw [Law.inertia]; linear_combination -s / 4

theorem Law.long (L : Law) (K : Fin 4 → ℂ) (d : Option (Fin 3)) : (fun t : ℂ => L.sum (phase (t • K)) d - (L.mass d - t ^ 2 * (∑ i, K i ^ 2) * L.inertia d / 32)) =O[𝓝 0] fun t => t ^ 4 := by
  have c4 : ∀ x : ℂ, (fun t : ℂ => Complex.cos (t * x) - (1 - (t * x) ^ 2 / 2)) =O[𝓝 0] fun t => t ^ 4 := fun x => by
    have l : Tendsto (fun t : ℂ => ‖t * x‖) (𝓝 0) (𝓝 0) := by
      have c : Continuous fun t : ℂ => ‖t * x‖ := by fun_prop
      simpa using c.tendsto 0
    refine IsBigO.of_bound (‖x‖ ^ 4 * (5 / 96)) ?_
    filter_upwards [l.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht
    refine (Complex.cos_bound ht).trans (le_of_eq ?_)
    rw [norm_mul, norm_pow]; ring
  -- by pairs, the phase is a cosine
  have cs : ∀ t : ℂ, L.sum (phase (t • K)) d = L.sum (fun z => Complex.cos (t * ∑ i, K i * (z i : ℂ) / 2)) d := fun t => by
    have a := (L.sum_even (phase (t • K)) d).1; have b := (L.sum_even (fun z => phase (t • K) (backI z)) d).1
    have s : L.sum (fun z => phase (t • K) z + phase (t • K) (backI (backI z))) d = 2 * L.sum (phase (t • K)) d := by rw [L.sum_add, b, a]; ring
    have r : ∀ z : V4, phase (t • K) z + phase (t • K) (backI (backI z)) = 2 * Complex.cos (t * ∑ i, K i * (z i : ℂ) / 2) := fun z => by
      rw [Complex.two_cos, phase, phase]; congr 2
      · rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      · simp only [Fin.sum_univ_four]; simp [backI]; ring
    simp only [r] at s
    rw [L.sum_mul] at s; exact (mul_left_cancel₀ two_ne_zero s).symm
  have ex : ∀ t : ℂ, L.sum (phase (t • K)) d - (L.mass d - t ^ 2 * (∑ i, K i ^ 2) * L.inertia d / 32) = ∑ z ∈ L.Z, (if (if onSite z then none else some (kind z)) = d then L.w z else 0) * (Complex.cos (t * ∑ i, K i * (z i : ℂ) / 2) - (1 - (t * ∑ i, K i * (z i : ℂ) / 2) ^ 2 / 2)) := fun t => by
    have m : L.mass d - t ^ 2 * (∑ i, K i ^ 2) * L.inertia d / 32 = L.sum (fun z => 1 + -(t ^ 2 / 2) * (∑ i, K i * (z i : ℂ) / 2) ^ 2) d := by
      rw [L.sum_add, L.sum_mul, L.round, Law.mass]; ring
    rw [cs, m]; simp only [Law.sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
  simp only [ex]
  exact IsBigO.fun_sum fun z _ => (c4 _).const_mul_left _

theorem Law.same (L : Law) (d : Fin 3) : L.mass (some d) = L.mass (some 0) ∧ L.inertia (some d) = L.inertia (some 0) := by
  have par : ∀ z, isPoint z → (z 0 + z 1 + z 2 + z 3) % 2 = 0 ∧ (-z 0 + z 1 + z 2 - z 3) % 2 = 0 ∧ (-z 0 - z 1 + z 2 + z 3) % 2 = 0 ∧ (-z 0 + z 1 - z 2 + z 3) % 2 = 0 := fun z hz => by unfold isPoint at hz; omega
  have a := (L.sum_back (by simp) good_W fun _ => 1).2
  have nz : ∀ z ∈ L.Z, ∑ i, ((backW z i : ℤ) : ℂ) ^ 2 = ∑ i, (z i : ℂ) ^ 2 := fun z hz => by
    obtain ⟨p0, p1, p2, p3⟩ := par z (L.point z hz)
    simp only [Fin.sum_univ_four, backW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [half_cast p0, half_cast p1, half_cast p2, half_cast p3]; push_cast; ring
  have c : ∀ d, L.inertia (some d) = L.inertia (some (d + 2)) := fun d => by
    rw [Law.inertia, Law.inertia, ← (L.sum_back (by simp) good_W fun z => ∑ i, (z i : ℂ) ^ 2).2 d]
    exact Finset.sum_congr rfl fun z hz => by simp only [nz z hz]
  have m : ∀ d, L.mass (some d) = L.mass (some (d + 2)) := a
  have m1 := m 1; have c1 := c 1; have m2 := m 0; have c2 := c 0
  fin_cases d
  · exact ⟨rfl, rfl⟩
  · exact ⟨m1, c1⟩
  · exact ⟨m2.symm, c2.symm⟩

/-- **Every such law meets the conditions of `forced`**, if the sites weigh as much as a class of holes: then a strain with one number on each class and the sum 0 is not pulled back. -/
theorem law_meets (L : Law) (bal : L.mass none = L.mass (some 0)) : AnalyticAt ℂ L.cond 0 ∧ Kept L.cond ∧ TwoAtLight L.cond (3 * L.mass none * ((L.inertia (some 0) - L.inertia none) / 32) ^ 2) ∧ TogetherFirst L.cond := by
  have key : ∀ K : Fin 4 → ℂ, ∀ d : Fin 3, (fun t : ℂ => L.sum (phase (t • K)) none - L.sum (phase (t • K)) (some d) - t ^ 2 * ((∑ i, K i ^ 2) * ((L.inertia (some 0) - L.inertia none) / 32))) =O[𝓝 0] fun t => t ^ 4 := fun K d => by
    refine ((L.long K none).sub (L.long K (some d))).congr_left fun t => ?_
    rw [(L.same d).1, (L.same d).2, ← bal]; ring
  have bdd : ∀ K : Fin 4 → ℂ, (fun t : ℂ => L.sum (phase (t • K)) none) =O[𝓝 0] fun _ => (1 : ℂ) := fun K => by
    have c : Continuous fun t : ℂ => L.sum (phase (t • K)) none := by
      have ps : ∀ z : V4, Continuous fun t : ℂ => phase (t • K) z := fun z => by
        simp only [phase, Pi.smul_apply, smul_eq_mul]; fun_prop
      simp only [Law.sum]; refine continuous_finsetSum _ fun z _ => ?_
      split_ifs <;> first | exact continuous_const.mul (ps z) | exact continuous_const
    exact (c.tendsto 0).isBigO_one ℂ
  have shape : ∀ K : Fin 4 → ℂ, L.cond K = L.sum (phase K) none * (2 * ((L.sum (phase K) none - L.sum (phase K) (some 0)) * (L.sum (phase K) none - L.sum (phase K) (some 1)) + (L.sum (phase K) none - L.sum (phase K) (some 1)) * (L.sum (phase K) none - L.sum (phase K) (some 2)) +
      (L.sum (phase K) none - L.sum (phase K) (some 2)) * (L.sum (phase K) none - L.sum (phase K) (some 0))) - ((L.sum (phase K) none - L.sum (phase K) (some 0)) ^ 2 + (L.sum (phase K) none - L.sum (phase K) (some 1)) ^ 2 + (L.sum (phase K) none - L.sum (phase K) (some 2)) ^ 2)) -
      2 * (L.sum (phase K) none - L.sum (phase K) (some 0)) * (L.sum (phase K) none - L.sum (phase K) (some 1)) * (L.sum (phase K) none - L.sum (phase K) (some 2)) := fun K => by rw [Law.cond]; ring
  refine ⟨?_, L.cond_kept, fun K => ?_, fun K hK => ?_⟩
  · have ps : ∀ z : V4, AnalyticAt ℂ (fun K : Fin 4 → ℂ => phase K z) 0 := fun z => by
      have p : ∀ i : Fin 4, AnalyticAt ℂ (fun K : Fin 4 → ℂ => K i) 0 := fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i).analyticAt 0
      have q : AnalyticAt ℂ (fun K : Fin 4 → ℂ => Complex.I * ∑ i, K i * (z i : ℂ) / 2) 0 := by
        refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun i _ => ?_)
        exact ((p i).mul (analyticAt_const (v := (z i : ℂ) / 2))).congr (Eventually.of_forall fun K => by simp only [Pi.mul_apply]; ring)
      exact AnalyticAt.comp (g := Complex.exp) (f := fun K : Fin 4 → ℂ => Complex.I * ∑ i, K i * (z i : ℂ) / 2) (Complex.differentiable_exp.analyticAt _) q
    have sm : ∀ d, AnalyticAt ℂ (fun K : Fin 4 → ℂ => L.sum (phase K) d) 0 := fun d => by
      simp only [Law.sum]; refine Finset.analyticAt_fun_sum _ fun z _ => ?_
      split_ifs <;> first | exact analyticAt_const.mul (ps z) | exact analyticAt_const
    exact (((sm none).pow 3).sub ((sm none).mul ((((sm (some 0)).pow 2).add ((sm (some 1)).pow 2)).add ((sm (some 2)).pow 2)))).add (((analyticAt_const.mul (sm (some 0))).mul (sm (some 1))).mul (sm (some 2)))
  · set k := (L.inertia (some 0) - L.inertia none) / 32 with hk
    set T := ∑ i, K i ^ 2 with hT
    -- `x d = t² T k + r d`, `r = O(t⁴)`, and the weight of the sites is `mass + O(t²)`
    have r := key K
    have u : (fun t : ℂ => t ^ 2 * (T * k)) =O[𝓝 0] fun t => t ^ 2 := ((isBigO_refl (fun t : ℂ => t ^ 2) (𝓝 0)).const_mul_left (T * k)).congr_left fun t => by ring
    have x : ∀ d, (fun t : ℂ => L.sum (phase (t • K)) none - L.sum (phase (t • K)) (some d)) =O[𝓝 0] fun t => t ^ 2 := fun d =>
      (((r d).trans (pow_big (by norm_num))).add u).congr_left fun t => by ring
    have a : (fun t : ℂ => L.sum (phase (t • K)) none - L.mass none) =O[𝓝 0] fun t => t ^ 2 := by
      have v : (fun t : ℂ => t ^ 2 * (T * L.inertia none / 32)) =O[𝓝 0] fun t => t ^ 2 := ((isBigO_refl (fun t : ℂ => t ^ 2) (𝓝 0)).const_mul_left (T * L.inertia none / 32)).congr_left fun t => by ring
      exact (((L.long K none).trans (pow_big (by norm_num))).sub v).congr_left fun t => by ring
    have pr : ∀ i j, (fun t : ℂ => (L.sum (phase (t • K)) none - L.sum (phase (t • K)) (some i)) * (L.sum (phase (t • K)) none - L.sum (phase (t • K)) (some j)) - (t ^ 2 * (T * k)) ^ 2) =O[𝓝 0] fun t => t ^ 6 := fun i j => by
      have a1 := ((r i).mul (x j)).congr_right fun t => (pow_add t 4 2).symm
      have a2 := (u.mul (r j)).congr_right fun t => (pow_add t 2 4).symm
      exact (a1.add a2).congr_left fun t => by ring
    have b1 := (((bdd K).mul (((((pr 0 1).add (pr 1 2)).add (pr 2 0)).const_mul_left 2).sub (((pr 0 0).add (pr 1 1)).add (pr 2 2)))).congr_right fun t => one_mul _).trans (pow_big (show 5 ≤ 6 by norm_num))
    have b2 := ((a.mul ((u.mul u).const_mul_left 3)).congr_right fun t => show t ^ 2 * (t ^ 2 * t ^ 2) = t ^ 6 by ring).trans (pow_big (show 5 ≤ 6 by norm_num))
    have b3 := ((((x 0).mul (x 1)).mul (x 2)).const_mul_left 2 |>.congr_right fun t => show t ^ 2 * t ^ 2 * t ^ 2 = t ^ 6 by ring).trans (pow_big (show 5 ≤ 6 by norm_num))
    refine ((b1.add b2).sub b3).congr_left fun t => ?_
    rw [shape]; ring
  · have x : ∀ d, (fun t : ℂ => L.sum (phase (t • K)) none - L.sum (phase (t • K)) (some d)) =O[𝓝 0] fun t => t ^ 4 := fun d => (key K d).congr_left fun t => by rw [hK]; ring
    have pr : ∀ i j, (fun t : ℂ => (L.sum (phase (t • K)) none - L.sum (phase (t • K)) (some i)) * (L.sum (phase (t • K)) none - L.sum (phase (t • K)) (some j))) =O[𝓝 0] fun t => t ^ 8 := fun i j => ((x i).mul (x j)).congr_right fun t => (pow_add t 4 4).symm
    have b1 := (((bdd K).mul (((((pr 0 1).add (pr 1 2)).add (pr 2 0)).const_mul_left 2).sub (((pr 0 0).add (pr 1 1)).add (pr 2 2)))).congr_right fun t => one_mul _).trans (pow_big (show 7 ≤ 8 by norm_num))
    have b3 := ((((x 0).mul (x 1)).mul (x 2)).const_mul_left 2 |>.congr_right fun t => show t ^ 4 * t ^ 4 * t ^ 4 = t ^ 12 by ring).trans (pow_big (show 7 ≤ 12 by norm_num))
    refine (b1.sub b3).congr_left fun t => ?_
    rw [shape]; ring

/-- **For every such law the splitting is this one.** Let the sites weigh as much as a class of holes, let them weigh something, and let the two inertias differ. Then there is one number `m` for the law, and in every direction: if waves of the law run at `1 + s q²`, `s` going to `s0`, then `s0² = m (split3 n)²`. -/
theorem law_forced (L : Law) (bal : L.mass none = L.mass (some 0)) (m0 : L.mass none ≠ 0) (i0 : L.inertia (some 0) ≠ L.inertia none) :
    ∃ m : ℂ, ∀ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 → ∀ (s : ℝ → ℝ) (s0 : ℝ), Tendsto s (𝓝[>] 0) (𝓝 s0) →
      (∀ᶠ q in 𝓝[>] (0 : ℝ), L.Wave (inTime (q * (1 + s q * q ^ 2)) (ray q n))) →
      (s0 : ℂ) ^ 2 = m * split3 n ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := law_meets L bal
  have c0 : 3 * L.mass none * ((L.inertia (some 0) - L.inertia none) / 32) ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero three_ne_zero m0) (pow_ne_zero 2 (div_ne_zero (sub_ne_zero.2 i0) (by norm_num)))
  obtain ⟨m, hm⟩ := forced_waves h1 h2 c0 h3 h4
  refine ⟨m, fun n hn s s0 hs w => hm n hn s s0 hs ?_⟩
  filter_upwards [w] with q hq
  obtain ⟨E, a, b, c, d⟩ := hq
  exact L.cond_of_wave a b c d

/-- **Regge's rule gives such a law** (`strain_law`): 8 at the hole itself, and 1 at each of Hurwitz's 24 units. -/
def reggeLaw : Law where
  Z := insert 0 RH.ThesisCh8.hurw
  w := fun z => if z = 0 then 8 else 1
  point := by unfold isPoint; decide +kernel
  kept := by
    have a : ∀ g ∈ [backI, backJ, backW, backI', backJ', backW'], ∀ z ∈ insert 0 RH.ThesisCh8.hurw, g z ∈ insert 0 RH.ThesisCh8.hurw ∧ (g z = 0 ↔ z = 0) := by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    intro g hg z hz
    obtain ⟨h, e⟩ := a g hg z hz
    exact ⟨h, by simp only [e]⟩

/-- For it the masses are 8 and 8, the inertias 0 and 32. -/
theorem reggeLaw_numbers : reggeLaw.mass none = 8 ∧ reggeLaw.mass (some 0) = 8 ∧ reggeLaw.inertia none = 0 ∧ reggeLaw.inertia (some 0) = 32 := by
  have z : (0 : V4) ∉ RH.ThesisCh8.hurw := by decide +kernel
  have n : ∀ z ∈ RH.ThesisCh8.hurw, ¬ onSite z := by decide +kernel
  have q : ∀ z ∈ RH.ThesisCh8.hurw, z ≠ 0 := by decide +kernel
  have q2 : ∀ z ∈ RH.ThesisCh8.hurw, ∑ i, z i ^ 2 = 4 := by decide +kernel
  have q2' : ∀ z ∈ RH.ThesisCh8.hurw, ∑ i, (z i : ℂ) ^ 2 = 4 := fun z hz => by exact_mod_cast q2 z hz
  have c : (RH.ThesisCh8.hurw.filter fun z => kind z = 0).card = 8 := by decide +kernel
  have o : onSite 0 := by decide
  have s : ∀ (f : V4 → ℂ) d, reggeLaw.sum f d = (if none = d then 8 * f 0 else 0) + ∑ z ∈ RH.ThesisCh8.hurw, if some (kind z) = d then f z else 0 := fun f d => by
    show ∑ z ∈ insert 0 RH.ThesisCh8.hurw, _ = _
    rw [Finset.sum_insert z, if_pos o]; refine congrArg₂ (· + ·) ?_ ?_
    · show (if none = d then (if (0 : V4) = 0 then (8 : ℂ) else 1) * f 0 else 0) = _; rw [if_pos rfl]
    · refine Finset.sum_congr rfl fun y hy => ?_
      show (if (if onSite y then none else some (kind y)) = d then (if y = 0 then (8 : ℂ) else 1) * f y else 0) = _
      rw [if_neg (n y hy), if_neg (q y hy), one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Law.mass, s]; simp
  · rw [Law.mass, s]; simp only [reduceCtorEq, if_false, zero_add, Option.some.injEq]; rw [← Finset.sum_filter, Finset.sum_const, c]; norm_num
  · rw [Law.inertia, s]; simp
  · rw [Law.inertia, s]; simp only [reduceCtorEq, if_false, zero_add, Option.some.injEq]
    rw [← Finset.sum_filter, Finset.sum_congr rfl fun z hz => q2' z (Finset.mem_filter.1 hz).1, Finset.sum_const, c]; norm_num

end RH.WaysJoins
