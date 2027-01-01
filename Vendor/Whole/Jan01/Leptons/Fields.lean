import Vendor.Whole.Jan01.FourColours.Seven

/-!
# Who has the charges of the electron, and why the lepton is a fourth colour of the down quark

**In plain words.** `RH.FourColours.down_two` found two down quarks in each family of `E₈`: `d` and a heavy partner `D`. Here are the leptons of the same family.

* `leps`, `antileps`: the electron `e` of the weak doublet and its partner `E`, and the two fields of charge `+1`. **`lepton_all`**: no other matter root of the first family has the charge `−1`, and no other the charge `+1`.
* `neut`: five fields with no charge and no colour: `ν`, `ν^c`, the two neutral members `N`, `N^c` of the weak doublets of the 10, and the singlet `S`. **`neutral_all`**: there are no others.
* **`same_higgs`**: the neutral Higgs field that joins `leps i` to `antileps j` is the one that joins the down quark `downs j` to the antiquark `downAntis i`. So the four Higgs values that enter the down quarks enter the charged leptons, and no others.
* `lq c`: three roots, one for each colour, that take the antiquark of that colour to the electron (`lq_moves`). Together with the colour roots they are the roots of an `SU(4)` on the places 3, 5, 6, 7.
* **`neutral_iff_four`**: a matter root has no charge and no colour exactly when it is at right angles to all of that `SU(4)`. So no values of the 27's neutral fields can break it: with such Higgs fields alone, keeping colour and electric charge means keeping `SU(4)`.

**What it teaches.** Electric charge is one of the generators of this `SU(4)`, `6Q = 3y₃ − (y₅ + y₆ + y₇)`. What is blind to charge and colour is blind to the whole `SU(4)`, and for it the electron is the anti-down quark in a fourth colour.

**Another `SU(4)`.** `Dec30/ThesisCh8/Generations.lean` and the thesis (§8, Pati and Salam) have the `SU(4)` whose roots are `±e_i ± e_j` on the places 5, 6, 7; there the fourth colour carries `B − L`. This one is on four places and has the electric charge in it.

**What it is not.** Nature's unbroken group is `SU(3) × U(1)`, not `SU(4)`: so Higgs fields of the 27 alone do not describe it. That is a known fact of `E₆` models; the Lean here is for the tree's own roots.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Leptons

open Finset Matrix RH.GluedGenus RH.ThesisCh8
open RH.FamilyCoupling RH.FourColours

/-- The fields of charge `−1`: the electron of the `16` and its partner of the `10`. -/
def leps : Fin 2 → V8 := ![![1, -1, -1, -1, -1, 1, 1, 1], ![2, 0, 0, -2, 0, 0, 0, 0]]
/-- The fields of charge `+1`. -/
def antileps : Fin 2 → V8 := ![![1, -1, -1, 1, -1, -1, -1, -1], ![2, 0, 0, 2, 0, 0, 0, 0]]
/-- The five fields without charge and colour: `ν`, `ν^c`, `N`, `S`, `N^c`. -/
def neut : Fin 5 → V8 := ![![1, -1, -1, 1, 1, 1, 1, 1], ![1, -1, -1, -1, 1, -1, -1, -1], ![2, 0, 0, 0, 2, 0, 0, 0], ![0, -2, -2, 0, 0, 0, 0, 0], ![2, 0, 0, 0, -2, 0, 0, 0]]

theorem matter_zero {x : V8} (p : ∀ i, x i % 2 = x 0 % 2) (s : (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7) % 4 = 0)
    (n : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5 + x 6 * x 6 + x 7 * x 7 = 8) (f : x 0 = x 1 + 2 ∧ x 0 = x 2 + 2) : Matter x ∧ fam 0 x :=
  ⟨⟨root_of p s n, 0, f⟩, f⟩

theorem leps_matter (i : Fin 2) : Matter (leps i) ∧ fam 0 (leps i) := by
  fin_cases i <;> exact matter_zero (by decide) (by decide) (by decide) (by decide)
theorem antileps_matter (i : Fin 2) : Matter (antileps i) ∧ fam 0 (antileps i) := by
  fin_cases i <;> exact matter_zero (by decide) (by decide) (by decide) (by decide)
theorem neut_matter (i : Fin 5) : Matter (neut i) ∧ fam 0 (neut i) := by
  fin_cases i <;> exact matter_zero (by decide) (by decide) (by decide) (by decide)

/-- Six times the charge, as a whole number. -/
def six (x : V8) : ℤ := 3 * x 3 - (x 5 + x 6 + x 7)

theorem charge_six (x : V8) (n : ℤ) : charge x = n / 6 ↔ six x = n := by
  rw [charge_apply, div_left_inj' (by norm_num)]
  constructor <;> intro h
  · unfold six; exact_mod_cast h
  · rw [← h]; unfold six; push_cast; ring

/-- A matter root of the first family in coordinates: a spinor, a vector with one more place filled, or the singlet. -/
theorem shapes {x : V8} (hx : Matter x) (fx : fam 0 x) :
    (x 0 = 1 ∧ x 1 = -1 ∧ x 2 = -1 ∧ ∀ i, x i = 1 ∨ x i = -1) ∨
    (x 0 = 2 ∧ x 1 = 0 ∧ x 2 = 0 ∧ |x 3| + |x 4| + |x 5| + |x 6| + |x 7| = 2 ∧ ∀ i, x i = 0 ∨ x i = 2 ∨ x i = -2) ∨
    x = neut 3 := by
  rcases fam_zero_cases hx fx with ⟨a, b, c, h⟩ | ⟨h, -⟩
  · exact Or.inl ⟨a, b, c, h⟩
  · right
    rcases shape_of hx with e | ⟨e, n⟩
    · exfalso; have := e 0; omega
    · rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a, b, c] at n <;> norm_num at n
      · exact Or.inl ⟨a, b, c, by linarith, e⟩
      · right
        have p3 := abs_nonneg (x 3); have p4 := abs_nonneg (x 4); have p5 := abs_nonneg (x 5); have p6 := abs_nonneg (x 6); have p7 := abs_nonneg (x 7)
        have z : x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 7 = 0 := by
          refine ⟨abs_eq_zero.1 ?_, abs_eq_zero.1 ?_, abs_eq_zero.1 ?_, abs_eq_zero.1 ?_, abs_eq_zero.1 ?_⟩ <;> linarith
        funext i; fin_cases i <;> simp [neut, a, b, c, z]

theorem abs_cases' {a : ℤ} (h : a = 0 ∨ a = 2 ∨ a = -2) : (|a| = 0 ∧ a = 0) ∨ (|a| = 2 ∧ a = 2) ∨ (|a| = 2 ∧ a = -2) := by
  rcases h with q | q | q <;> rw [q] <;> norm_num

/-- **Who has the electron's charge**: in each family exactly two fields, and two with the opposite charge. -/
theorem lepton_all {x : V8} (hx : Matter x) (fx : fam 0 x) : (charge x = -1 ↔ x = leps 0 ∨ x = leps 1) ∧ (charge x = 1 ↔ x = antileps 0 ∨ x = antileps 1) := by
  have c1 : charge x = -1 ↔ six x = -6 := by rw [← charge_six]; norm_num
  have c2 : charge x = 1 ↔ six x = 6 := by rw [← charge_six]; norm_num
  have back : six (leps 0) = -6 ∧ six (leps 1) = -6 ∧ six (antileps 0) = 6 ∧ six (antileps 1) = 6 := by decide
  rw [c1, c2]
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · unfold six at h
    have l := hx.lat.2
    rw [Fin.sum_univ_eight] at l
    rcases shapes hx fx with ⟨a, b, c, e⟩ | ⟨a, b, c, n, e⟩ | rfl
    · left
      have e3 := e 3; have e4 := e 4; have e5 := e 5; have e6 := e 6; have e7 := e 7
      clear e
      have z : x 3 = -1 ∧ x 5 = 1 ∧ x 6 = 1 ∧ x 7 = 1 ∧ x 4 = -1 := by omega
      funext i; fin_cases i <;> simp [leps, a, b, c, z]
    · right
      have e3 := abs_cases' (e 3); have e4 := abs_cases' (e 4); have e5 := abs_cases' (e 5); have e6 := abs_cases' (e 6); have e7 := abs_cases' (e 7)
      clear e
      have z : x 3 = -2 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 7 = 0 ∧ x 4 = 0 := by
        have p4 := abs_nonneg (x 4); have p5 := abs_nonneg (x 5); have p6 := abs_nonneg (x 6); have p7 := abs_nonneg (x 7)
        have q3 : x 3 = -2 := by
          rcases e3 with q | q | q
          · exfalso; have a5 := neg_abs_le (x 5); have a6 := neg_abs_le (x 6); have a7 := neg_abs_le (x 7); have b5 := le_abs_self (x 5); have b6 := le_abs_self (x 6); have b7 := le_abs_self (x 7)
            clear e4 e5 e6 e7; omega
          · exfalso; have b5 := le_abs_self (x 5); have b6 := le_abs_self (x 6); have b7 := le_abs_self (x 7)
            clear e4 e5 e6 e7; omega
          · exact q.2
        rw [q3] at n; norm_num at n
        exact ⟨q3, abs_eq_zero.1 (by linarith), abs_eq_zero.1 (by linarith), abs_eq_zero.1 (by linarith), abs_eq_zero.1 (by linarith)⟩
      funext i; fin_cases i <;> simp [leps, a, b, c, z]
    · exact absurd h (by decide)
  · rintro (rfl | rfl)
    · exact back.1
    · exact back.2.1
  · unfold six at h
    have l := hx.lat.2
    rw [Fin.sum_univ_eight] at l
    rcases shapes hx fx with ⟨a, b, c, e⟩ | ⟨a, b, c, n, e⟩ | rfl
    · left
      have e3 := e 3; have e4 := e 4; have e5 := e 5; have e6 := e 6; have e7 := e 7
      clear e
      have z : x 3 = 1 ∧ x 5 = -1 ∧ x 6 = -1 ∧ x 7 = -1 ∧ x 4 = -1 := by omega
      funext i; fin_cases i <;> simp [antileps, a, b, c, z]
    · right
      have e3 := abs_cases' (e 3)
      clear e
      have z : x 3 = 2 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 7 = 0 ∧ x 4 = 0 := by
        have p4 := abs_nonneg (x 4); have p5 := abs_nonneg (x 5); have p6 := abs_nonneg (x 6); have p7 := abs_nonneg (x 7)
        have a5 := neg_abs_le (x 5); have a6 := neg_abs_le (x 6); have a7 := neg_abs_le (x 7)
        have q3 : x 3 = 2 := by
          rcases e3 with q | q | q
          · exfalso; omega
          · exact q.2
          · exfalso; omega
        rw [q3] at n; norm_num at n
        exact ⟨q3, abs_eq_zero.1 (by linarith), abs_eq_zero.1 (by linarith), abs_eq_zero.1 (by linarith), abs_eq_zero.1 (by linarith)⟩
      funext i; fin_cases i <;> simp [antileps, a, b, c, z]
    · exact absurd h (by decide)
  · rintro (rfl | rfl)
    · exact back.2.2.1
    · exact back.2.2.2

/-- **The neutral fields**: no charge and no colour, in each family exactly five. -/
theorem neutral_all {x : V8} (hx : Matter x) (fx : fam 0 x) : (charge x = 0 ∧ x 5 = x 6 ∧ x 6 = x 7) ↔ ∃ k, x = neut k := by
  have c1 : charge x = 0 ↔ six x = 0 := by rw [← charge_six]; norm_num
  rw [c1]
  constructor
  · rintro ⟨h, h5, h6⟩
    unfold six at h
    have l := hx.lat.2
    rw [Fin.sum_univ_eight] at l
    rcases shapes hx fx with ⟨a, b, c, e⟩ | ⟨a, b, c, n, e⟩ | rfl
    · have e3 := e 3; have e4 := e 4; have e5 := e 5
      clear e
      have z : x 4 = 1 ∧ ((x 3 = 1 ∧ x 5 = 1 ∧ x 6 = 1 ∧ x 7 = 1) ∨ (x 3 = -1 ∧ x 5 = -1 ∧ x 6 = -1 ∧ x 7 = -1)) := by omega
      rcases z with ⟨z4, z | z⟩
      · exact ⟨0, by funext i; fin_cases i <;> simp [neut, a, b, c, z, z4]⟩
      · exact ⟨1, by funext i; fin_cases i <;> simp [neut, a, b, c, z, z4]⟩
    · have q : x 3 = x 5 := by omega
      have p4 := abs_nonneg (x 4); have p5 := abs_nonneg (x 5)
      rw [q, ← h6, ← h5] at n
      have z5 : x 5 = 0 := by rcases abs_cases' (e 5) with r | r | r <;> [exact r.2; (exfalso; omega); (exfalso; omega)]
      rw [z5] at n; norm_num at n
      have r : x 3 = 0 ∧ x 6 = 0 ∧ x 7 = 0 := by omega
      rcases abs_cases' (e 4) with s | s | s
      · exfalso; omega
      · exact ⟨2, by funext i; fin_cases i <;> simp [neut, a, b, c, z5, r, s]⟩
      · exact ⟨4, by funext i; fin_cases i <;> simp [neut, a, b, c, z5, r, s]⟩
    · exact ⟨3, rfl⟩
  · rintro ⟨k, rfl⟩
    clear hx fx c1
    revert k; decide

/-! ## The Higgs fields are the same -/

theorem higgs_neut (i j : Fin 2) : neutralHiggs i j = neut (![![2, 0], ![1, 3]] i j) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- **The Higgs field of the leptons `i, j` is that of the down quarks `j, i`**: the two pairs have the same sum, and the sum of three fields in three families is zero. -/
theorem same_higgs (i j : Fin 2) : leps i + antileps j = downAntis i + downs j ∧ leps i + sh 0 + (antileps j + sh 1) + (neutralHiggs j i + sh 2) = 0 := by
  revert i j; decide

/-- No other neutral field joins them, whatever the families: the charges of `SU(3) × SO(10)` do not add up. -/
theorem only_higgs (i j : Fin 2) (k : Fin 5) (h : neut k ≠ neutralHiggs j i) (a b c : Fin 3) : ¬ Flat (leps i + sh a + (antileps j + sh b) + (neut k + sh c)) := by
  unfold Flat
  revert i j k a b c; decide

/-! ## The fourth colour -/

/-- The root that takes an antiquark of the colour `c` to a lepton. -/
def lq : Fin 3 → V8 := ![![0, 0, 0, -2, 0, 2, 0, 0], ![0, 0, 0, -2, 0, 0, 2, 0], ![0, 0, 0, -2, 0, 0, 0, 2]]

theorem lq_small (c : Fin 3) : small (lq c) := by
  refine ⟨Or.inl (mem_filter.2 ⟨?_, ?_⟩), ?_⟩
  · fin_cases c <;> exact root_of (by decide) (by decide) (by decide)
  · revert c; decide
  · revert c; decide

/-- **One step takes the anti-down quarks to the electrons, and the positrons to the down quarks.** -/
theorem lq_moves (i : Fin 2) : leps i = downAntis i + lq 0 ∧ downs i = antileps i + lq 0 := by
  revert i; decide

/-- The roots of the `SU(4)` on the places 3, 5, 6, 7. -/
def Four (r : V8) : Prop := r ∈ e8RootsDbl ∧ r 0 = 0 ∧ r 1 = 0 ∧ r 2 = 0 ∧ r 4 = 0 ∧ r 3 + r 5 + r 6 + r 7 = 0

/-- **Neutral means blind to the `SU(4)`**: a matter root has no charge and no colour exactly when every root of the `SU(4)` is at right angles to it. -/
theorem neutral_iff_four (z : V8) : (charge z = 0 ∧ z 5 = z 6 ∧ z 6 = z 7) ↔ ∀ r, Four r → ip r z = 0 := by
  have c1 : charge z = 0 ↔ six z = 0 := by rw [← charge_six]; norm_num
  rw [c1]
  constructor
  · rintro ⟨h, h5, h6⟩ r ⟨-, r0, r1, r2, r4, s⟩
    unfold six at h
    have h3 : z 3 = z 7 := by omega
    rw [ip_expand, r0, r1, r2, r4, h3, h5, h6]
    linear_combination z 7 * s
  · intro h
    have f : ∀ c, ip (lq c) z = 0 := fun c => h _ ⟨(lq_small c).1.root, by revert c; decide⟩
    have f0 := f 0; have f1 := f 1; have f2 := f 2
    rw [ip_expand] at f0 f1 f2
    simp [lq] at f0 f1 f2
    unfold six
    omega

/-- So no step of the `SU(4)` moves a neutral field, in any family. -/
theorem four_still {r z : V8} (hr : Four r) (hz : Matter z) (h : charge z = 0 ∧ z 5 = z 6 ∧ z 6 = z 7) : ¬ Matter (z + r) := fun m => by
  have g : Gauge r := gauge_e6 hr.1 ⟨by rw [hr.2.1, hr.2.2.1], by rw [hr.2.2.1, hr.2.2.2.1]⟩
  have := (step_iff g hz).1 m
  rw [(neutral_iff_four z).1 h r hr] at this
  norm_num at this

end RH.Leptons
