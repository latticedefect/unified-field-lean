import Vendor.Whole.Dec30.MassRule.MassRule
import Vendor.Whole.Dec24.PlaneJoins.AE3Star

/-!
# The bounces of a universe are the mirrors of the crystal of light, and every displacement that is not faster than light is, after some bounces, a path of coloured light

Tom, 2027-01-02: "there is also a lot of patterns we have, the balance, things relativistic equations =". Three forms of the tree are one form here.

**What the tree had**, used by name. The crystal of coloured light, its interval and the mass rule `4(rg + gb + br)` (`RH.ColourStack`, `RH.MassRule`). The walls of the billiard near a singularity, their reflections and the DeWitt form `β₁β₂ + β₂β₃ + β₃β₁` of the three sides of space (`RH.WallLattice.wall3`, `reflect3`, `dewitt`).
The same walls as the lattice `A₁ ⊕ U` with its reflections (`RH.PlaneJoins.a1`, `beta3`, `reflU`, `reflect3_0`, `reflect3_1`, `reflect3_2`; `RH.D16Rung.formU`, `plusU`).

* `sides x`: the numbers of red, green and blue steps of a displacement, as the three sides of space. **`interval_is_dewitt`**: the interval is four times the DeWitt form of the sides. `chamber_iff`: a universe is on the billiard's table exactly if `0 ≤ r ≤ g ≤ b`.
* **`crystal_is_lattice`**: the crystal is `A₁ ⊕ U`, all of it and nothing else: `toU x = (r, −(r + b), r + g)` is a bijection of its places with the whole numbers of `A₁ ⊕ U`. **`interval_is_form`**: and its interval is `−2` times the form there.
* `bounce`: the three mirrors: two exchange two colours, one turns the red steps back in time. **`bounce_is_wall`**: they are the three walls of the billiard. **`bounce_is_mirror`**: they are the reflections of `A₁ ⊕ U` in its three simple roots. `bounce_fcc`, `bounce_interval`: they keep the crystal and every interval.
* **`causal_is_path`**: every place of the crystal that is ahead in time and not faster than light is carried by finitely many bounces onto the table, to `r` red, `g` green and `b` blue steps with `0 ≤ r ≤ g ≤ b`. **`causal_is_light_path`**: so to the end of a path of coloured light whose steps all go forward in time.
* **`light_is_one_colour`**: a displacement as fast as light goes to steps of one colour.
* **`no_neighbour`**: `A₁` has no neighbour at any prime in Kneser's sense: what his step asks for (`RH.D16Rung.map_nbrIso`) is never there. One line of space has no direction of light in it, also not modulo a prime, so a prime cannot step there by his rule.

**What it teaches.** The mirrors of the crystal of light are gravity's bounces. Up to them there is no motion below the speed of light that is not made of light going forward in three colours, and light itself is one colour. The billiard's table is the order of the three colours.

**Triviality check.** `causal_is_path` is Gauss's reduction of binary quadratic forms, known, in the form with three numbers that Selling and Conway use; each bounce at the first wall lowers the height. The two forms are the same polynomial. New are the map, that the crystal is the whole lattice, and that the mirrors agree by name.

**What it is not.** That the three colours are the three sides of space is a reading: the theorem is that the two have one form and one group of mirrors. That the end on the table is the only one is not proved here. Kneser's step at a prime does not act on this crystal (`no_neighbour`); Hecke's does, as a boost by `log p` (`FrobeniusTurns.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.BouncePaths

open RH.ColourStack RH.MassRule RH.WallLattice RH.PlaneJoins RH.D16Rung

/-! ## 1. One form -/

/-- The numbers of red, green and blue steps of a displacement, read as the three sides of space. -/
def sides (x : Disp) : Fin 3 → ℝ := ![((x 0 : ℝ) + x 1 - x 2) / 2, ((x 0 : ℝ) + x 2 - x 1) / 2, ((x 1 : ℝ) + x 2 - x 0) / 2]

theorem sides_rgb (r g b : ℤ) : sides (rgb r g b) = ![(r : ℝ), g, b] := by
  rw [rgb_eq]
  ext i
  fin_cases i <;> simp [sides] <;> ring

/-- **The interval of the crystal is four times the DeWitt form of the three sides.** -/
theorem interval_is_dewitt (x : Disp) : (interval x : ℝ) = 4 * dewitt (sides x) := by
  simp only [interval, dewitt, sides, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring

/-- **The billiard's table is the order of the colours.** -/
theorem chamber_iff (r g b : ℤ) : (∀ i, 0 ≤ on3 (wall3 i) (sides (rgb r g b))) ↔ 0 ≤ r ∧ r ≤ g ∧ g ≤ b := by
  rw [sides_rgb]
  have e0 : on3 (wall3 0) ![(r : ℝ), g, b] = ((2 * r : ℤ) : ℝ) := by simp [on3, wall3, Fin.sum_univ_three]
  have e1 : on3 (wall3 1) ![(r : ℝ), g, b] = ((g - r : ℤ) : ℝ) := by simp [on3, wall3, Fin.sum_univ_three]; ring
  have e2 : on3 (wall3 2) ![(r : ℝ), g, b] = ((b - g : ℤ) : ℝ) := by simp [on3, wall3, Fin.sum_univ_three]; ring
  have h : (∀ i, 0 ≤ on3 (wall3 i) ![(r : ℝ), g, b]) ↔ 0 ≤ on3 (wall3 0) ![(r : ℝ), g, b] ∧ 0 ≤ on3 (wall3 1) ![(r : ℝ), g, b] ∧ 0 ≤ on3 (wall3 2) ![(r : ℝ), g, b] :=
    ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h i => by fin_cases i; exacts [h.1, h.2.1, h.2.2]⟩
  rw [h, e0, e1, e2, Int.cast_nonneg_iff, Int.cast_nonneg_iff, Int.cast_nonneg_iff]
  omega

/-! ## 2. The crystal is the lattice `A₁ ⊕ U` -/

/-- A displacement as a vector of `A₁ ⊕ U`. -/
def toU (x : Disp) : ℚ × ℚ × ℚ := (((x 0 : ℚ) + x 1 - x 2) / 2, -x 1, x 0)

theorem toU_rgb (r g b : ℤ) : toU (rgb r g b) = ((r : ℚ), -((r : ℚ) + b), (r : ℚ) + g) := by
  rw [rgb_eq]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [toU]
  ring

/-- The tree's map from `A₁ ⊕ U` to the three sides is the one of the colours. -/
theorem beta3_toU (x : Disp) : beta3 (toU x) = sides x := by
  ext i
  fin_cases i <;> simp [beta3, toU, sides] <;> ring

/-- **The interval of the crystal is `−2` times the form of `A₁ ⊕ U`.** -/
theorem interval_is_form (x : Disp) : (interval x : ℚ) = -2 * formU a1 (toU x) (toU x) := by
  simp only [interval, formU, a1_apply, toU]; push_cast; ring

theorem toU_injective : Function.Injective toU := by
  intro x y h
  simp only [toU, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e0 : x 0 = y 0 := by exact_mod_cast h3
  have e1 : x 1 = y 1 := by exact_mod_cast neg_injective h2
  have e2 : x 2 = y 2 := by
    have : (x 2 : ℚ) = y 2 := by rw [e0, e1] at h1; linarith
    exact_mod_cast this
  ext i; fin_cases i
  exacts [e0, e1, e2]

/-- **The crystal is `A₁ ⊕ U`, the whole lattice**: a displacement is a place of the crystal exactly if its vector is whole, and every whole vector comes from one. -/
theorem crystal_is_lattice : (∀ x, Fcc x ↔ toU x ∈ plusU intQ) ∧ ∀ X ∈ plusU intQ, ∃ x, Fcc x ∧ toU x = X := by
  constructor
  · intro x
    constructor
    · intro h
      obtain ⟨⟨r, g, b⟩, hx, -⟩ := rgb_unique h
      simp only at hx
      rw [hx, toU_rgb, mem_plusU]
      exact ⟨mem_intQ.2 ⟨r, rfl⟩, ⟨-(r + b), by push_cast; ring⟩, ⟨r + g, by push_cast; ring⟩⟩
    · intro h
      obtain ⟨r, hr⟩ := mem_intQ.1 (mem_plusU.1 h).1
      simp only [toU] at hr
      have : (2 * r : ℤ) = x 0 + x 1 - x 2 := by
        have : (2 * r : ℚ) = (x 0 : ℚ) + x 1 - x 2 := by rw [hr]; ring
        exact_mod_cast this
      unfold Fcc; omega
  · rintro ⟨x, a, b⟩ h
    obtain ⟨h1, ⟨m, hm⟩, n, hn⟩ := mem_plusU.1 h
    obtain ⟨r, hr⟩ := mem_intQ.1 h1
    simp only at hm hn hr
    refine ⟨rgb r (n - r) (-m - r), rgb_fcc _ _ _, ?_⟩
    rw [toU_rgb, ← hr, ← hm, ← hn]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> push_cast <;> ring

/-- **`A₁` has no neighbour at any prime**: no whole `v`, `y` are as `RH.D16Rung.map_nbrIso` asks, `2v²` a multiple of `2p²` and `2yv` one more than a multiple of `p`. -/
theorem no_neighbour {p : ℕ} (hp : p.Prime) {v y : ℚ} (hv : v ∈ intQ) (hy : y ∈ intQ) {t z : ℤ} (hyv : a1 y v = 1 + p * t) (hvv : a1 v v = 2 * p ^ 2 * z) : False := by
  obtain ⟨v, rfl⟩ := mem_intQ.1 hv
  obtain ⟨y, rfl⟩ := mem_intQ.1 hy
  rw [a1_apply] at hyv hvv
  have h1 : 2 * y * v = 1 + p * t := by exact_mod_cast hyv
  have h2 : v ^ 2 = p * (p * z) := by
    have : (2 * v * v : ℤ) = 2 * p ^ 2 * z := by exact_mod_cast hvv
    linarith
  obtain ⟨k, rfl⟩ := (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow ⟨_, h2⟩
  have h3 : (p : ℤ) ∣ 1 := ⟨2 * y * k - t, by linear_combination -h1⟩
  exact (Nat.prime_iff_prime_int.1 hp).not_unit (isUnit_of_dvd_one h3)

/-! ## 3. The bounces -/

/-- **The three mirrors of the crystal**: the red steps turned back in time, red and green exchanged, green and blue exchanged. -/
def bounce (i : Fin 3) (x : Disp) : Disp := ![![x 0, x 1, 2 * x 0 + 2 * x 1 - x 2], ![x 0, x 2, x 1], ![x 1, x 0, x 2]] i

theorem bounce_zero (r g b : ℤ) : bounce 0 (rgb r g b) = rgb (-r) (g + 2 * r) (b + 2 * r) := by
  rw [rgb_eq, rgb_eq]; ext i; fin_cases i <;> simp [bounce] <;> ring

theorem bounce_one (r g b : ℤ) : bounce 1 (rgb r g b) = rgb g r b := by
  rw [rgb_eq, rgb_eq]; ext i; fin_cases i <;> simp [bounce] <;> ring

theorem bounce_two (r g b : ℤ) : bounce 2 (rgb r g b) = rgb r b g := by
  rw [rgb_eq, rgb_eq]; ext i; fin_cases i <;> simp [bounce] <;> ring

/-- **They are the three walls of the billiard.** -/
theorem bounce_is_wall (i : Fin 3) (x : Disp) : sides (bounce i x) = reflect3 (wall3 i) (sides x) := by
  have hn : (pairD 3 (wall3 i) (wall3 i) : ℝ) = 2 := by rw [wall3_norm]; norm_num
  ext j
  unfold reflect3
  rw [hn]
  fin_cases i <;> fin_cases j <;> simp [bounce, sides, on3, wall3, Fin.sum_univ_three] <;> ring

/-- The three simple roots of the billiard in `A₁ ⊕ U`. -/
def root : Fin 3 → ℚ × ℚ × ℚ := ![(1, 0, 0), (-1, 1, 0), (0, -1, -1)]

/-- **They are the reflections of `A₁ ⊕ U` in its three simple roots.** -/
theorem bounce_is_mirror (i : Fin 3) (x : Disp) : toU (bounce i x) = reflU a1 (root i) (toU x) := by
  fin_cases i <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [bounce, toU, root, reflU, formU, a1_apply] <;> ring

theorem bounce_fcc {x : Disp} (i : Fin 3) (h : Fcc x) : Fcc (bounce i x) := by
  unfold Fcc at *
  fin_cases i <;> simp [bounce] <;> omega

/-- A bounce keeps every interval. From `dewitt_reflect`. -/
theorem bounce_interval (i : Fin 3) (x : Disp) : interval (bounce i x) = interval x := by
  have h := interval_is_dewitt (bounce i x)
  rw [bounce_is_wall, dewitt_reflect, ← interval_is_dewitt] at h
  exact_mod_cast h

/-- A row of bounces, the last of the list first. -/
def carry (w : List (Fin 3)) (x : Disp) : Disp := w.foldr bounce x

theorem carry_append (w v : List (Fin 3)) (x : Disp) : carry (w ++ v) x = carry w (carry v x) := List.foldr_append

theorem carry_interval (w : List (Fin 3)) (x : Disp) : interval (carry w x) = interval x := by
  induction w with
  | nil => rfl
  | cons i w ih => exact (bounce_interval i _).trans ih

/-! ## 4. Every displacement below the speed of light is made of light -/

/-- Two bounces put the colours in order. -/
theorem in_order (r g b : ℤ) : ∃ (w : List (Fin 3)) (r' g' b' : ℤ), carry w (rgb r g b) = rgb r' g' b' ∧ r' ≤ g' ∧ g' ≤ b' ∧ r' + g' + b' = r + g + b := by
  rcases le_total r g with h1 | h1 <;> rcases le_total g b with h2 | h2 <;> rcases le_total r b with h3 | h3
  · exact ⟨[], r, g, b, rfl, h1, h2, rfl⟩
  · exact ⟨[], r, g, b, rfl, h1, h2, rfl⟩
  · exact ⟨[2], r, b, g, bounce_two _ _ _, h3, h2, by ring⟩
  · exact ⟨[1, 2], b, r, g, by simp only [carry, List.foldr_cons, List.foldr_nil, bounce_two, bounce_one], h3, h1, by ring⟩
  · exact ⟨[1], g, r, b, bounce_one _ _ _, h1, h3, by ring⟩
  · exact ⟨[2, 1], g, b, r, by simp only [carry, List.foldr_cons, List.foldr_nil, bounce_two, bounce_one], h2, h3, by ring⟩
  · exact ⟨[2, 1, 2], b, g, r, by simp only [carry, List.foldr_cons, List.foldr_nil, bounce_two, bounce_one], h2, h1, by ring⟩
  · exact ⟨[2, 1, 2], b, g, r, by simp only [carry, List.foldr_cons, List.foldr_nil, bounce_two, bounce_one], h2, h1, by ring⟩

theorem descent (n : ℕ) : ∀ r g b : ℤ, 0 ≤ r * g + g * b + b * r → 0 < r + g + b → r + g + b ≤ n →
    ∃ (w : List (Fin 3)) (r' g' b' : ℤ), carry w (rgb r g b) = rgb r' g' b' ∧ 0 ≤ r' ∧ r' ≤ g' ∧ g' ≤ b' := by
  induction n with
  | zero => intro r g b _ h1 h2; push_cast at h2; omega
  | succ n ih =>
    intro r g b h0 h1 h2
    obtain ⟨w, r', g', b', hw, h3, h4, h5⟩ := in_order r g b
    by_cases hr : 0 ≤ r'
    · exact ⟨w, r', g', b', hw, hr, h3, h4⟩
    push Not at hr
    have hi := carry_interval w (rgb r g b)
    rw [hw, interval_rgb, interval_rgb] at hi
    have h6 : 0 ≤ r' * g' + g' * b' + b' * r' := by linarith
    have hs : 0 < g' + b' := by linarith
    have h7 : -(4 * r') ≤ g' + b' := by
      refine le_of_mul_le_mul_right ?_ hs
      nlinarith [sq_nonneg (g' - b')]
    obtain ⟨v, a, c, e, hv, ha, hc, he⟩ := ih (-r') (g' + 2 * r') (b' + 2 * r') (by linarith) (by linarith) (by push_cast at h2; omega)
    refine ⟨v ++ [0] ++ w, a, c, e, ?_, ha, hc, he⟩
    rw [carry_append, carry_append, hw]
    show carry v (bounce 0 (rgb r' g' b')) = _
    rw [bounce_zero, hv]

/-- **Every place of the crystal that is ahead in time and not faster than light comes onto the billiard's table after finitely many bounces.** -/
theorem causal_is_path {x : Disp} (hx : Fcc x) (h0 : 0 ≤ interval x) (ht : 0 < height x) :
    ∃ (w : List (Fin 3)) (r g b : ℤ), carry w x = rgb r g b ∧ 0 ≤ r ∧ r ≤ g ∧ g ≤ b := by
  obtain ⟨⟨r, g, b⟩, rfl, -⟩ := rgb_unique hx
  simp only at *
  rw [interval_rgb] at h0
  rw [height_rgb] at ht
  exact descent (r + g + b).toNat r g b (by linarith) ht (by omega)

/-- The end of `r` red, `g` green and `b` blue steps is the end of a path of steps up. -/
theorem rgb_is_path {r g b : ℤ} (hr : 0 ≤ r) (hg : 0 ≤ g) (hb : 0 ≤ b) :
    ∃ (n : ℕ) (s : Fin n → Disp), (∀ j, s j ∈ up) ∧ rgb r g b = ∑ j, s j := by
  let s : Fin r.toNat ⊕ Fin g.toNat ⊕ Fin b.toNat → Disp := Sum.elim (fun _ => red) (Sum.elim (fun _ => green) fun _ => blue)
  have hs : ∀ j, s j ∈ up := by
    rw [up_eq]
    rintro (j | j | j) <;> simp [s]
  have e : ∑ j, s j = rgb r g b := by
    simp only [s, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, rgb, ← natCast_zsmul,
      Int.toNat_of_nonneg hr, Int.toNat_of_nonneg hg, Int.toNat_of_nonneg hb, add_assoc]
  let f := Fintype.equivFin (Fin r.toNat ⊕ Fin g.toNat ⊕ Fin b.toNat)
  exact ⟨_, s ∘ f.symm, fun j => hs _, by rw [← e]; exact (Equiv.sum_comp f.symm s).symm⟩

/-- **Every motion below the speed of light is, after some bounces, a path of coloured light that only goes forward in time.** -/
theorem causal_is_light_path {x : Disp} (hx : Fcc x) (h0 : 0 ≤ interval x) (ht : 0 < height x) :
    ∃ (w : List (Fin 3)) (n : ℕ) (s : Fin n → Disp), (∀ j, s j ∈ up) ∧ carry w x = ∑ j, s j := by
  obtain ⟨w, r, g, b, h, h1, h2, h3⟩ := causal_is_path hx h0 ht
  obtain ⟨n, s, hs, e⟩ := rgb_is_path h1 (h1.trans h2) ((h1.trans h2).trans h3)
  exact ⟨w, n, s, hs, h.trans e⟩

/-- **A motion as fast as light is, after some bounces, steps of one colour.** -/
theorem light_is_one_colour {x : Disp} (hx : Fcc x) (h0 : interval x = 0) (ht : 0 < height x) :
    ∃ (w : List (Fin 3)) (b : ℤ), 0 ≤ b ∧ carry w x = b • blue := by
  obtain ⟨w, r, g, b, h, h1, h2, h3⟩ := causal_is_path hx h0.ge ht
  have hi := carry_interval w x
  rw [h, interval_rgb, h0] at hi
  have hg : g = 0 := by
    by_contra hne
    have : 0 < g := lt_of_le_of_ne (h1.trans h2) (Ne.symm hne)
    nlinarith [mul_pos this (this.trans_le h3), mul_nonneg h1 this.le, mul_nonneg h1 (this.trans_le h3).le]
  subst hg
  obtain rfl : r = 0 := le_antisymm h2 h1
  exact ⟨w, b, h3, by rw [h]; simp [rgb]⟩

end RH.NightLight.BouncePaths

#print axioms RH.NightLight.BouncePaths.interval_is_dewitt
#print axioms RH.NightLight.BouncePaths.chamber_iff
#print axioms RH.NightLight.BouncePaths.interval_is_form
#print axioms RH.NightLight.BouncePaths.crystal_is_lattice
#print axioms RH.NightLight.BouncePaths.no_neighbour
#print axioms RH.NightLight.BouncePaths.bounce_is_wall
#print axioms RH.NightLight.BouncePaths.bounce_is_mirror
#print axioms RH.NightLight.BouncePaths.causal_is_path
#print axioms RH.NightLight.BouncePaths.causal_is_light_path
#print axioms RH.NightLight.BouncePaths.light_is_one_colour
