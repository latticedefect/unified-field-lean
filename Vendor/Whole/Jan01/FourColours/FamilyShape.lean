import Vendor.Whole.Jan01.FourColours.Frame
import Vendor.Whole.Dec31.FamilyCoupling.Broken

/-!
# What the family symmetry alone says of the masses

**In plain words.** `RH.FamilyCoupling.one_coupling` uses all of `SU(3) × E₆` and leaves one number; `masses` then gives the three families the squared masses `0, m², m²`. Break `E₆` and there are more numbers. Which part of the result was `E₆`'s, and which was the families'?

* **`volume_only`**: a table `t a b c` on three families that the steps of the family `SU(3)` keep is a number times the volume `ε_abc`. Nothing else is asked; that the charges add up is not assumed, it follows.
* `FamilyKept T`: a coupling of three matter fields kept by the steps of the family `SU(3)`, and by nothing else. **`family_shape`**: for any three matter roots `x, y, z` of the first family, whatever their other charges, `T` on their copies in the families `a, b, c` is `± g(x, y, z) ε_abc`, with signs that are signs of the three fields and `g` any number.
* **`three_families`**: so a coupling that is not zero has one field of each family.
* **`any_higgs`**, **`one_pair_levels`**: take one pair of fields `x, y`, and any number of Higgs fields `z`, each with any values in the three families. The mass matrix is `vol w` up to signs of the fields, `w` the sum of what they give; its squared masses are `0, m², m²`, `m² = ∑ |w_c|²`. So more Higgs fields with different charges change nothing, which `Masses.lean` had left open.
* **`up_alone`**: in the 27 there is one field of charge `2/3` for each colour, and one of charge `−2/3`. So, while colour and electric charge are kept, the up quarks are one pair, and **`up_quarks`**: as long as the family `SU(3)` keeps the coupling, one up quark has no mass and the other two have the same, whatever else is broken.
* **`down_two`**, **`down_escapes`**: for charge `−1/3` there are two, `d` and the vector-like `D`. Their mass matrix is six by six, of four blocks `vol`, and the rule of two equal masses is gone: with `E₈`'s own one coupling, and fitting Higgs values, no down quark is massless.

**What it teaches.** The levels `0, m, m` belong to the family symmetry and to a field that stands alone with its charges, not to `E₆`. So three different up quarks need the family symmetry broken in the coupling itself; the down quarks, and the leptons, which have partners too, do not.

**Triviality check.** `volume_only` is that three triplets of `SU(3)` have one invariant. The signs of `E₈` are what has to be carried along. `down_escapes` corrects the reading that three different masses always need the family symmetry broken: that holds for the up quarks.

**What is not here.** That the Higgs values needed in `down_escapes` are ones a potential would choose. The values of the masses. Loops. In numbers, not in Lean: with the blocks that mix `D` a hundred times larger, three light levels remain and they are all different.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FourColours

open Finset Matrix RH.GluedGenus RH.ThesisCh8
open RH.FamilyCoupling

/-! ## 1. Three families have one invariant -/

/-- **Three triplets have one invariant**: a table that every step `j → i` of the families keeps is a number times the volume. -/
theorem volume_only {t : Fin 3 → Fin 3 → Fin 3 → ℂ}
    (h : ∀ i j, i ≠ j → ∀ a b c, (if a = j then t i b c else 0) + (if b = j then t a i c else 0) + (if c = j then t a b i else 0) = 0) (a b c : Fin 3) :
    t a b c = vol (Pi.single c 1) a b * t 0 1 2 := by
  have other : ∀ i k : Fin 3, ∃ j, i ≠ j ∧ k ≠ j := by decide
  have z1 : ∀ i k, t i i k = 0 := fun i k => by
    obtain ⟨j, h1, h2⟩ := other i k
    simpa [h1, h2] using h i j h1 j i k
  have z2 : ∀ i k, t i k i = 0 := fun i k => by
    obtain ⟨j, h1, h2⟩ := other i k
    simpa [h1, h2] using h i j h1 j k i
  have z3 : ∀ i k, t k i i = 0 := fun i k => by
    obtain ⟨j, h1, h2⟩ := other i k
    simpa [h1, h2] using h i j h1 k j i
  have s1 : ∀ i j k, i ≠ j → k ≠ j → t i j k + t j i k = 0 := fun i j k h1 h2 => by simpa [h2] using h i j h1 j j k
  have s2 : ∀ i j k, i ≠ j → k ≠ j → t k i j + t k j i = 0 := fun i j k h1 h2 => by simpa [h2] using h i j h1 k j j
  have a1 := s1 0 1 2 (by decide) (by decide)
  have a2 := s2 1 2 0 (by decide) (by decide)
  have a3 := s2 0 2 1 (by decide) (by decide)
  have a4 := s1 0 2 1 (by decide) (by decide)
  have a5 := s2 0 1 2 (by decide) (by decide)
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [vol, z1, z2, z3] <;>
    first
    | linear_combination a1
    | linear_combination a2
    | linear_combination a4 - a2
    | linear_combination a3 - a1
    | linear_combination a5 - a4 + a2

/-! ## 2. The couplings that the family symmetry keeps -/

/-- **A coupling that the family `SU(3)` keeps**, whatever else is broken. -/
def FamilyKept (T : V8 → V8 → V8 → ℂ) : Prop := ∀ r ∈ colourA2, ∀ x y z, Matter x → Matter y → Matter z → turned T r x y z = 0

/-- What `SU(3) × E₆` keeps, the families keep. -/
theorem Kept.family {T : V8 → V8 → V8 → ℂ} (K : Kept T) : FamilyKept T := fun r hr => K.turn r (Or.inr hr)

/-- The step from the family `j` to the family `i`. -/
theorem step_mem {i j : Fin 3} (h : i ≠ j) : sh i - sh j ∈ colourA2 := by
  have r : sh i - sh j ∈ e8RootsDbl := by
    revert h; fin_cases i <;> fin_cases j <;> intro h <;> first | exact absurd rfl h | exact root_of (by decide) (by decide) (by decide)
  exact mem_filter.2 ⟨r, by clear r h; revert i j; decide⟩

/-- It moves a field of the family `a` exactly if `a = j`. -/
theorem step_moves {x : V8} (hx : Matter x) (fx : fam 0 x) {i j : Fin 3} (h : i ≠ j) (a : Fin 3) : Matter (x + sh a + (sh i - sh j)) ↔ a = j := by
  rw [step_iff (Or.inr (step_mem h)) (copy hx fx a), ip_expand]
  obtain ⟨h1, h2⟩ := fx
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | (fin_cases a <;> simp [sh] <;> omega)

theorem sgn_neg_left {x y : V8} (hx : Lat x) (hy : Lat y) : sgn (-x) y = sgn x y := by
  have h := sgn_add_left hx (lat_neg hx) hy
  have z : sgn (x + -x) y = 1 := by rw [add_neg_cancel, sgn, show form 0 y = 0 by simp [form]]; simp
  rw [z] at h
  linear_combination -sgn x y * h - sgn (-x) y * sgn_sq x y

/-- The sign of the field `x` in the family `a`. -/
def fieldSign (x : V8) (a : Fin 3) : ℂ := sgn (sh a) x

theorem fieldSign_sq (x : V8) (a : Fin 3) : fieldSign x a * fieldSign x a = 1 := sgn_sq _ _

/-- **The shape that the families give**: for any three matter roots of the first family, whatever their other charges. -/
theorem family_shape {T : V8 → V8 → V8 → ℂ} (K : FamilyKept T) {x y z : V8} (hx : Matter x) (hy : Matter y) (hz : Matter z) (fx : fam 0 x) (fy : fam 0 y) (fz : fam 0 z) :
    ∃ g : ℂ, ∀ a b c, T (x + sh a) (y + sh b) (z + sh c) = fieldSign x a * fieldSign y b * fieldSign z c * vol (Pi.single c 1) a b * g := by
  let t : Fin 3 → Fin 3 → Fin 3 → ℂ := fun a b c => fieldSign x a * fieldSign y b * fieldSign z c * T (x + sh a) (y + sh b) (z + sh c)
  have key : ∀ i j, i ≠ j → ∀ a b c, (if a = j then t i b c else 0) + (if b = j then t a i c else 0) + (if c = j then t a b i else 0) = 0 := by
    intro i j h a b c
    have e := K _ (step_mem h) _ _ _ (copy hx fx a) (copy hy fy b) (copy hz fz c)
    have lr : Lat (sh i - sh j) := Gauge.lat (Or.inr (step_mem h))
    have mv : ∀ w : V8, w + sh j + (sh i - sh j) = w + sh i := fun w => by abel
    have sg : ∀ {w : V8}, Lat w → fieldSign w j * sgn (sh i - sh j) (w + sh j) = fieldSign w i * sgn (sh i - sh j) (sh j) := fun {w} hw => by
      rw [sgn_add_right lr hw (lat_sh j), sub_eq_add_neg, sgn_add_left (lat_sh i) (lat_neg (lat_sh j)) hw, sgn_neg_left (lat_sh j) hw]
      unfold fieldSign
      linear_combination sgn (sh i) w * sgn (sh i + -sh j) (sh j) * sgn_sq (sh j) w
    have sq := sgn_sq (sh i - sh j) (sh j)
    unfold turned at e
    simp only [step_moves hx fx h, step_moves hy fy h, step_moves hz fz h] at e
    have k : sgn (sh i - sh j) (sh j) * ((if a = j then t i b c else 0) + (if b = j then t a i c else 0) + (if c = j then t a b i else 0)) =
        fieldSign x a * fieldSign y b * fieldSign z c * ((if a = j then sgn (sh i - sh j) (x + sh a) * T (x + sh a + (sh i - sh j)) (y + sh b) (z + sh c) else 0) +
          (if b = j then sgn (sh i - sh j) (y + sh b) * T (x + sh a) (y + sh b + (sh i - sh j)) (z + sh c) else 0) +
          (if c = j then sgn (sh i - sh j) (z + sh c) * T (x + sh a) (y + sh b) (z + sh c + (sh i - sh j)) else 0)) := by
      have p1 : sgn (sh i - sh j) (sh j) * (if a = j then t i b c else 0) = fieldSign x a * fieldSign y b * fieldSign z c * (if a = j then sgn (sh i - sh j) (x + sh a) * T (x + sh a + (sh i - sh j)) (y + sh b) (z + sh c) else 0) := by
        split_ifs with q
        · subst q; rw [mv]; simp only [t]; linear_combination -(fieldSign y b * fieldSign z c * T (x + sh i) (y + sh b) (z + sh c)) * sg hx.lat
        · simp
      have p2 : sgn (sh i - sh j) (sh j) * (if b = j then t a i c else 0) = fieldSign x a * fieldSign y b * fieldSign z c * (if b = j then sgn (sh i - sh j) (y + sh b) * T (x + sh a) (y + sh b + (sh i - sh j)) (z + sh c) else 0) := by
        split_ifs with q
        · subst q; rw [mv]; simp only [t]; linear_combination -(fieldSign x a * fieldSign z c * T (x + sh a) (y + sh i) (z + sh c)) * sg hy.lat
        · simp
      have p3 : sgn (sh i - sh j) (sh j) * (if c = j then t a b i else 0) = fieldSign x a * fieldSign y b * fieldSign z c * (if c = j then sgn (sh i - sh j) (z + sh c) * T (x + sh a) (y + sh b) (z + sh c + (sh i - sh j)) else 0) := by
        split_ifs with q
        · subst q; rw [mv]; simp only [t]; linear_combination -(fieldSign x a * fieldSign y b * T (x + sh a) (y + sh b) (z + sh i)) * sg hz.lat
        · simp
      rw [mul_add, mul_add, p1, p2, p3]; ring
    rw [e, mul_zero] at k
    exact (mul_eq_zero.1 k).resolve_left (sgn_ne _ _)
  refine ⟨t 0 1 2, fun a b c => ?_⟩
  have v := volume_only key a b c
  have q1 := fieldSign_sq x a; have q2 := fieldSign_sq y b; have q3 := fieldSign_sq z c
  have w : fieldSign x a * fieldSign y b * fieldSign z c * t a b c = T (x + sh a) (y + sh b) (z + sh c) := by
    simp only [t]
    calc _ = (fieldSign x a * fieldSign x a) * (fieldSign y b * fieldSign y b) * (fieldSign z c * fieldSign z c) * T (x + sh a) (y + sh b) (z + sh c) := by ring
      _ = _ := by rw [q1, q2, q3]; ring
  rw [← w, v]; ring

/-- Every matter root is the copy of one in the first family. -/
theorem from_first {x : V8} (hx : Matter x) {a : Fin 3} (fx : fam a x) : ∃ u, Matter u ∧ fam 0 u ∧ x = u + sh a := by
  by_cases e : a = 0
  · subst e; exact ⟨x, hx, fx, (add_zero x).symm⟩
  · have g : Gauge (-sh a) := (sh_gauge e).neg
    refine ⟨x + -sh a, step g hx ?_, ?_, by abel⟩
    · rw [ip_expand]; fin_cases a
      · exact absurd rfl e
      · simp [fam] at fx; simp [sh]; omega
      · simp [fam] at fx; simp [sh]; omega
    · fin_cases a
      · exact absurd rfl e
      · simp [fam] at fx; simp [fam, sh]; omega
      · simp [fam] at fx; simp [fam, sh]; omega

/-- **One field of each family**, from the family symmetry alone. -/
theorem three_families {T : V8 → V8 → V8 → ℂ} (K : FamilyKept T) {x y z : V8} (hx : Matter x) (hy : Matter y) (hz : Matter z) {a b c : Fin 3} (fx : fam a x) (fy : fam b y) (fz : fam c z)
    (h : T x y z ≠ 0) : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  obtain ⟨u, hu, fu, rfl⟩ := from_first hx fx
  obtain ⟨v, hv, fv, rfl⟩ := from_first hy fy
  obtain ⟨w, hw, fw, rfl⟩ := from_first hz fz
  obtain ⟨g, hg⟩ := family_shape K hu hv hw fu fv fw
  rw [hg] at h
  have : vol (Pi.single c 1) a b ≠ 0 := fun e => h (by rw [e]; ring)
  have all : ∀ a b c : Fin 3, ¬ (a ≠ b ∧ b ≠ c ∧ a ≠ c) → vol (Pi.single c 1) a b = 0 := by
    intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [vol]
  by_contra q
  exact this (all a b c q)

/-! ## 3. One pair of fields and any Higgs fields -/

/-- The mass matrix of the pair `x, y` for several Higgs fields, each with its values in the three families. -/
def higgsMatrix {ι : Type} [Fintype ι] (T : V8 → V8 → V8 → ℂ) (x y : V8) (z : ι → V8) (v : ι → Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ := ∑ h, massMatrix T x y (z h) (v h)

/-- **Any Higgs values give `vol w`**, up to signs of the two fields. -/
theorem any_higgs {ι : Type} [Fintype ι] {T : V8 → V8 → V8 → ℂ} (K : FamilyKept T) {x y : V8} (hx : Matter x) (hy : Matter y) (fx : fam 0 x) (fy : fam 0 y)
    {z : ι → V8} (hz : ∀ h, Matter (z h)) (fz : ∀ h, fam 0 (z h)) (v : ι → Fin 3 → ℂ) :
    ∃ w : Fin 3 → ℂ, higgsMatrix T x y z v = diagonal (fieldSign x) * vol w * diagonal (fieldSign y) := by
  choose g hg using fun h => family_shape K hx hy (hz h) fx fy (fz h)
  refine ⟨fun c => ∑ h, v h c * fieldSign (z h) c * g h, ?_⟩
  ext a b
  simp only [higgsMatrix, Matrix.sum_apply, massMatrix, of_apply, hg, diagonal_mul, mul_diagonal]
  have s : ∀ w : Fin 3 → ℂ, vol w a b = ∑ c, w c * vol (Pi.single c 1) a b := fun w => by
    fin_cases a <;> fin_cases b <;> simp [vol, Fin.sum_univ_three]
  rw [s, mul_sum, sum_mul, sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_mul, mul_sum, sum_mul]
  exact sum_congr rfl fun h _ => by ring

/-- `vol w` between signs has the squared levels `0, m², m²`. -/
theorem vol_levels {d e : Fin 3 → ℂ} (hd : ∀ a, d a = 1 ∨ d a = -1) (he : ∀ a, e a = 1 ∨ e a = -1) (w : Fin 3 → ℂ) :
    let M := diagonal d * vol w * diagonal e
    let m : ℂ := ∑ c, w c * star (w c)
    M.det = 0 ∧ (M * Mᴴ).trace = 2 * m ∧ M * Mᴴ * (M * Mᴴ) = m • (M * Mᴴ) := by
  have pm : ∀ {p q : ℂ}, (p = 1 ∨ p = -1) → (q = 1 ∨ q = -1) → (p * q = 1 ∨ p * q = -1) ∧ (-(p * q) = 1 ∨ -(p * q) = -1) := by
    rintro p q (rfl | rfl) (rfl | rfl) <;> norm_num
  have sq : ∀ {p : ℂ}, (p = 1 ∨ p = -1) → p * p = 1 := by rintro p (rfl | rfl) <;> norm_num
  have key := volume_matrix (s := 1) (v := w) (e := ![d 0 * e 1, d 1 * e 2, d 2 * e 0, -(d 0 * e 2), -(d 2 * e 1), -(d 1 * e 0)])
    (fun i => by
      fin_cases i
      · exact (pm (hd 0) (he 1)).1
      · exact (pm (hd 1) (he 2)).1
      · exact (pm (hd 2) (he 0)).1
      · exact (pm (hd 0) (he 2)).2
      · exact (pm (hd 2) (he 1)).2
      · exact (pm (hd 1) (he 0)).2)
    (by
      have a0 := sq (hd 0); have a1 := sq (hd 1); have a2 := sq (hd 2); have b0 := sq (he 0); have b1 := sq (he 1); have b2 := sq (he 2)
      show d 0 * e 1 * (d 1 * e 2) * (d 2 * e 0) * (-(d 0 * e 2) * -(d 2 * e 1) * -(d 1 * e 0)) = -1
      calc _ = -((d 0 * d 0) * (d 1 * d 1) * (d 2 * d 2) * (e 0 * e 0) * (e 1 * e 1) * (e 2 * e 2)) := by ring
        _ = -1 := by rw [a0, a1, a2, b0, b1, b2]; norm_num)
  have eM : diagonal d * vol w * diagonal e = !![0, 1 * ((d 0 * e 1) * w 2), 1 * (-(d 0 * e 2) * w 1); 1 * (-(d 1 * e 0) * w 2), 0, 1 * ((d 1 * e 2) * w 0); 1 * ((d 2 * e 0) * w 1), 1 * (-(d 2 * e 1) * w 0), 0] := by
    ext a b
    rw [mul_diagonal, diagonal_mul]
    fin_cases a <;> fin_cases b <;> simp [vol] <;> ring
  intro M m
  simp only [M, m, eM]
  simpa using key

theorem fieldSign_cases (x : V8) (a : Fin 3) : fieldSign x a = 1 ∨ fieldSign x a = -1 := sgn_cases _ _

/-- **One pair of fields has the squared masses `0, m², m²`**, for every coupling that the families keep and any Higgs fields with any values. -/
theorem one_pair_levels {ι : Type} [Fintype ι] {T : V8 → V8 → V8 → ℂ} (K : FamilyKept T) {x y : V8} (hx : Matter x) (hy : Matter y) (fx : fam 0 x) (fy : fam 0 y)
    {z : ι → V8} (hz : ∀ h, Matter (z h)) (fz : ∀ h, fam 0 (z h)) (v : ι → Fin 3 → ℂ) :
    let M := higgsMatrix T x y z v
    ∃ m : ℂ, M.det = 0 ∧ (M * Mᴴ).trace = 2 * m ∧ M * Mᴴ * (M * Mᴴ) = m • (M * Mᴴ) ∧ ∀ (μ : ℂ) (u : Fin 3 → ℂ), u ≠ 0 → (M * Mᴴ) *ᵥ u = μ • u → μ = 0 ∨ μ = m := by
  obtain ⟨w, hw⟩ := any_higgs K hx hy fx fy hz fz v
  intro M
  simp only [M, hw]
  obtain ⟨h1, h2, h3⟩ := vol_levels (fieldSign_cases x) (fieldSign_cases y) w
  exact ⟨_, h1, h2, h3, fun μ u hu k => squared_mass h3 hu k⟩

/-! ## 4. The up quark stands alone, the down quark does not -/

theorem fam_zero_cases {x : V8} (hx : Matter x) (fx : fam 0 x) : (x 0 = 1 ∧ x 1 = -1 ∧ x 2 = -1 ∧ ∀ i, x i = 1 ∨ x i = -1) ∨
    ((x 0 = 2 ∧ x 1 = 0 ∧ x 2 = 0 ∨ x 0 = 0 ∧ x 1 = -2 ∧ x 2 = -2) ∧ ∀ i, (x i = 0 ∧ x i * x i = 0) ∨ (x i = 2 ∧ x i * x i = 4) ∨ (x i = -2 ∧ x i * x i = 4)) := by
  obtain ⟨f1, f2⟩ : x 0 = x 1 + 2 ∧ x 0 = x 2 + 2 := fx
  rcases entries hx.1 with e | e
  · left; have := e 0; have := e 1; exact ⟨by omega, by omega, by omega, e⟩
  · right
    have a := e 0; have b := e 1
    exact ⟨by rcases a with a | a | a <;> rcases b with b | b | b <;> omega, e⟩

/-- **The up quark stands alone**: two matter roots of one family with charge `2/3` and the same colour places are equal, and so for charge `−2/3`. -/
theorem up_alone {x y : V8} (hx : Matter x) (hy : Matter y) (fx : fam 0 x) (fy : fam 0 y) {q : ℚ} (hq : q = 2 / 3 ∨ q = -2 / 3) (qx : charge x = q) (qy : charge y = q)
    (c : x 5 = y 5 ∧ x 6 = y 6 ∧ x 7 = y 7) : x = y := by
  have key : ∀ {w : V8}, Matter w → fam 0 w → ∀ s : ℤ, (s = 4 ∨ s = -4) → 3 * w 3 - (w 5 + w 6 + w 7) = s → w 0 = 1 ∧ w 1 = -1 ∧ w 2 = -1 ∧ 4 * w 3 = s ∧ w 4 = 1 := by
    intro w hw fw s hs e
    have n := hw.norm
    rw [ip_expand] at n
    have l := hw.lat.2
    rw [Fin.sum_univ_eight] at l
    rcases fam_zero_cases hw fw with ⟨a0, a1, a2, h⟩ | ⟨a, h⟩
    · have h3 := h 3; have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
      clear h n
      omega
    · exfalso
      have h3 := h 3; have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
      clear h
      rcases a with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;> rw [a0, a1, a2] at n <;>
        generalize w 3 * w 3 = m3 at * <;> generalize w 4 * w 4 = m4 at * <;> generalize w 5 * w 5 = m5 at * <;> generalize w 6 * w 6 = m6 at * <;> generalize w 7 * w 7 = m7 at * <;> omega
  have toInt : ∀ w : V8, charge w = q → 3 * w 3 - (w 5 + w 6 + w 7) = (6 * q).num := fun w h => by
    rw [charge_apply] at h
    have : ((3 * w 3 - (w 5 + w 6 + w 7) : ℤ) : ℚ) = 6 * q := by push_cast; rw [← h]; ring
    rw [← this]; exact (Rat.num_intCast _).symm
  have hs : (6 * q).num = 4 ∨ (6 * q).num = -4 := by rcases hq with rfl | rfl <;> norm_num
  obtain ⟨x0, x1, x2, x3, x4⟩ := key hx fx _ hs (toInt x qx)
  obtain ⟨y0, y1, y2, y3, y4⟩ := key hy fy _ hs (toInt y qy)
  obtain ⟨c5, c6, c7⟩ := c
  funext i
  fin_cases i
  · exact x0.trans y0.symm
  · exact x1.trans y1.symm
  · exact x2.trans y2.symm
  · show x 3 = y 3; omega
  · exact x4.trans y4.symm
  · exact c5
  · exact c6
  · exact c7

/-- An up quark of the first family, left-handed, and its anti-up quark, in the first colour. -/
def upQuark : V8 := ![1, -1, -1, 1, 1, 1, -1, -1]
def upAnti : V8 := ![1, -1, -1, -1, 1, -1, 1, 1]

theorem up_matter : (Matter upQuark ∧ fam 0 upQuark ∧ charge upQuark = 2 / 3) ∧ (Matter upAnti ∧ fam 0 upAnti ∧ charge upAnti = -2 / 3) := by
  refine ⟨⟨⟨root_of (by decide) (by decide) (by decide), 0, by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩,
    ⟨⟨root_of (by decide) (by decide) (by decide), 0, by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩⟩
  · rw [charge_apply]; simp [upQuark]; norm_num
  · rw [charge_apply]; simp [upAnti]; norm_num

/-- **The up quarks**: while the family `SU(3)` keeps the coupling, whatever else is broken and whatever the Higgs fields, the three up quarks have the squared masses `0, m², m²`. By `up_alone` this is their whole mass matrix, as long as colour and electric charge are kept. -/
theorem up_quarks {ι : Type} [Fintype ι] {T : V8 → V8 → V8 → ℂ} (K : FamilyKept T) {z : ι → V8} (hz : ∀ h, Matter (z h)) (fz : ∀ h, fam 0 (z h)) (v : ι → Fin 3 → ℂ) :
    let M := higgsMatrix T upQuark upAnti z v
    ∃ m : ℂ, M.det = 0 ∧ (M * Mᴴ).trace = 2 * m ∧ M * Mᴴ * (M * Mᴴ) = m • (M * Mᴴ) ∧ ∀ (μ : ℂ) (u : Fin 3 → ℂ), u ≠ 0 → (M * Mᴴ) *ᵥ u = μ • u → μ = 0 ∨ μ = m :=
  one_pair_levels K up_matter.1.1 up_matter.2.1 up_matter.1.2.1 up_matter.2.2.1 hz fz v

/-- The two fields of charge `−1/3`, `d` of the weak doublet and the vector-like `D`, and the two of charge `1/3`, in the first colour and the first family. -/
def downs : Fin 2 → V8 := ![![1, -1, -1, -1, -1, 1, -1, -1], ![2, 0, 0, 0, 0, 2, 0, 0]]
def downAntis : Fin 2 → V8 := ![![1, -1, -1, 1, -1, -1, 1, 1], ![2, 0, 0, 0, 0, -2, 0, 0]]

/-- The Higgs field without colour and charge that joins `downs i` to `downAntis j`: a weak doublet, two of the kind of a neutrino, and the singlet. -/
def neutralHiggs (i j : Fin 2) : V8 := ![![![2, 0, 0, 0, 2, 0, 0, 0], ![1, -1, -1, 1, 1, 1, 1, 1]], ![![1, -1, -1, -1, 1, -1, -1, -1], ![0, -2, -2, 0, 0, 0, 0, 0]]] i j

/-- **The down quark has a partner**: two fields with the same family, colour and charge. -/
theorem down_two : (∀ i, Matter (downs i) ∧ fam 0 (downs i) ∧ charge (downs i) = -1 / 3) ∧ (∀ j, Matter (downAntis j) ∧ fam 0 (downAntis j) ∧ charge (downAntis j) = 1 / 3) ∧
    (∀ i j, Matter (neutralHiggs i j) ∧ fam 0 (neutralHiggs i j) ∧ charge (neutralHiggs i j) = 0) ∧ downs 0 ≠ downs 1 ∧ downAntis 0 ≠ downAntis 1 := by
  refine ⟨fun i => ?_, fun j => ?_, fun i j => ?_, by decide, by decide⟩
  · fin_cases i
    · refine ⟨⟨root_of (by decide) (by decide) (by decide), 0, by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
      rw [charge_apply]; simp [downs]; norm_num
    · refine ⟨⟨root_of (by decide) (by decide) (by decide), 0, by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
      rw [charge_apply]; simp [downs]; norm_num
  · fin_cases j
    · refine ⟨⟨root_of (by decide) (by decide) (by decide), 0, by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
      rw [charge_apply]; simp [downAntis]; norm_num
    · refine ⟨⟨root_of (by decide) (by decide) (by decide), 0, by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
      rw [charge_apply]; simp [downAntis]; norm_num
  · fin_cases i <;> fin_cases j <;>
      · refine ⟨⟨root_of (by decide) (by decide) (by decide), 0, by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
        rw [charge_apply]; simp [neutralHiggs] <;> norm_num

/-- The mass matrix of the six down quarks, `d` and `D` in three families, for the values `v i j` of the four neutral Higgs fields. -/
def downMatrix (T : V8 → V8 → V8 → ℂ) (v : Fin 2 → Fin 2 → Fin 3 → ℂ) : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ :=
  of fun p q => massMatrix T (downs p.1) (downAntis q.1) (neutralHiggs p.1 q.1) (v p.1 q.1) p.2 q.2

/-- The four blocks `vol w`. -/
def blocks (w : Fin 2 → Fin 2 → Fin 3 → ℂ) : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ := of fun p q => vol (w p.1 q.1) p.2 q.2

/-- **The four blocks are free**: with `E₈`'s own coupling every choice of `w` comes from some Higgs values, up to signs of the fields. -/
theorem down_blocks (w : Fin 2 → Fin 2 → Fin 3 → ℂ) : ∃ v, downMatrix coupling v =
    diagonal (fun p : Fin 2 × Fin 3 => fieldSign (downs p.1) p.2) * blocks w * diagonal fun q : Fin 2 × Fin 3 => fieldSign (downAntis q.1) q.2 := by
  obtain ⟨hd, hD, hz, -, -⟩ := down_two
  have K : FamilyKept coupling := Kept.family coupling_kept
  choose g hg using fun i j => family_shape K (hd i).1 (hD j).1 (hz i j).1 (hd i).2.1 (hD j).2.1 (hz i j).2.1
  have hs : ∀ i j, downs i + sh 0 + (downAntis j + sh 1) + (neutralHiggs i j + sh 2) = 0 := by decide
  have g0 : ∀ i j, g i j ≠ 0 := fun i j h => by
    have := hg i j 0 1 2
    rw [h, mul_zero, coupling, if_pos (hs i j)] at this
    exact sgn_ne _ _ this
  refine ⟨fun i j c => w i j c * fieldSign (neutralHiggs i j) c * (g i j)⁻¹, ?_⟩
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [mul_diagonal, diagonal_mul]
  simp only [downMatrix, blocks, massMatrix, of_apply, hg]
  have s : ∀ w : Fin 3 → ℂ, vol w a b = ∑ c, w c * vol (Pi.single c 1) a b := fun w => by
    fin_cases a <;> fin_cases b <;> simp [vol, Fin.sum_univ_three]
  rw [s, mul_sum, sum_mul]
  refine sum_congr rfl fun c _ => ?_
  have q := fieldSign_sq (neutralHiggs i j) c
  have r : (g i j)⁻¹ * g i j = 1 := inv_mul_cancel₀ (g0 i j)
  calc _ = w i j c * (fieldSign (neutralHiggs i j) c * fieldSign (neutralHiggs i j) c) * ((g i j)⁻¹ * g i j) * (fieldSign (downs i) a * vol (Pi.single c 1) a b * fieldSign (downAntis j) b) := by ring
    _ = _ := by rw [q, r]; ring

/-- One unit of each of the four Higgs fields, in the families `1; 2; 2; 3`. -/
def unitHiggs : Fin 2 → Fin 2 → Fin 3 → ℂ := ![![![1, 0, 0], ![0, 1, 0]], ![![0, 1, 0], ![0, 0, 1]]]

/-- **The down quarks escape the rule.** With `E₈`'s own one coupling, every part of `SU(3) × E₆` kept in it, there are values of the four neutral Higgs fields for which the squared masses of the down quarks are at least three different numbers and none is zero: here `1`, `φ²` and `φ⁻²`, with `φ² = φ + 1` and `φ⁻² = 2 − φ`. -/
theorem down_escapes : ∃ v, let M := downMatrix coupling v
    M.det ≠ 0 ∧ ∀ μ ∈ ({1, (Real.goldenRatio : ℂ) + 1, 2 - (Real.goldenRatio : ℂ)} : Set ℂ), ∃ u : Fin 2 × Fin 3 → ℂ, u ≠ 0 ∧ (M * Mᴴ) *ᵥ u = μ • u := by
  obtain ⟨v, hv⟩ := down_blocks unitHiggs
  refine ⟨v, ?_⟩
  intro M
  simp only [M, hv]
  set d : Fin 2 × Fin 3 → ℂ := fun p => fieldSign (downs p.1) p.2
  set e : Fin 2 × Fin 3 → ℂ := fun p => fieldSign (downAntis p.1) p.2
  have pm : ∀ {p : ℂ}, (p = 1 ∨ p = -1) → p * p = 1 ∧ star p = p ∧ p ≠ 0 := by rintro p (rfl | rfl) <;> norm_num
  have hd := fun p => pm (fieldSign_cases (downs (p : Fin 2 × Fin 3).1) p.2)
  have he := fun p => pm (fieldSign_cases (downAntis (p : Fin 2 × Fin 3).1) p.2)
  have dd : diagonal d * diagonal d = 1 := by rw [diagonal_mul_diagonal, ← diagonal_one]; exact congrArg _ (funext fun p => (hd p).1)
  have ee : diagonal e * (diagonal e)ᴴ = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext fun p => by rw [Pi.star_apply, (he p).2.1]; exact (he p).1)
  have ds : (diagonal d)ᴴ = diagonal d := by rw [diagonal_conjTranspose]; exact congrArg _ (funext fun p => (hd p).2.1)
  -- the six rows of the blocks
  have row : ∀ u : Fin 2 × Fin 3 → ℂ, blocks unitHiggs *ᵥ u = fun p => ![![-u (1, 2), u (0, 2), -u (0, 1) + u (1, 0)], ![-u (0, 2) + u (1, 1), -u (1, 0), u (0, 0)]] p.1 p.2 := fun u => by
    funext ⟨i, a⟩
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, blocks, of_apply]
    fin_cases i <;> fin_cases a <;> simp [vol, unitHiggs]
  have col : ∀ u : Fin 2 × Fin 3 → ℂ, (blocks unitHiggs)ᴴ *ᵥ u = fun p => ![![u (1, 2), -u (0, 2), u (0, 1) - u (1, 0)], ![u (0, 2) - u (1, 1), u (1, 0), -u (0, 0)]] p.1 p.2 := fun u => by
    funext ⟨i, a⟩
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, blocks, of_apply, conjTranspose_apply]
    fin_cases i <;> fin_cases a <;> simp [vol, unitHiggs] <;> ring
  constructor
  · rw [det_mul, det_mul, det_diagonal, det_diagonal]
    refine mul_ne_zero (mul_ne_zero (prod_ne_zero_iff.2 fun p _ => (hd p).2.2) fun h => ?_) (prod_ne_zero_iff.2 fun p _ => (he p).2.2)
    obtain ⟨u, hu, h0⟩ := exists_mulVec_eq_zero_iff.2 h
    rw [row] at h0
    have z := fun i a => congrFun h0 (i, a)
    have z00 := z 0 0; have z01 := z 0 1; have z02 := z 0 2; have z10 := z 1 0; have z11 := z 1 1; have z12 := z 1 2
    simp at z00 z01 z02 z10 z11 z12
    refine hu (funext fun ⟨i, a⟩ => ?_)
    fin_cases i <;> fin_cases a <;> simp
    · exact z12
    · linear_combination z11 * 0 - z02 + z11
    · exact z01
    · exact z11
    · linear_combination z10 + z01
    · exact z00
  · have P : ∀ (u : Fin 2 × Fin 3 → ℂ) (μ : ℂ), (blocks unitHiggs * (blocks unitHiggs)ᴴ) *ᵥ u = μ • u →
        (diagonal d * blocks unitHiggs * diagonal e * (diagonal d * blocks unitHiggs * diagonal e)ᴴ) *ᵥ (diagonal d *ᵥ u) = μ • (diagonal d *ᵥ u) := fun u μ h => by
      have : diagonal d * blocks unitHiggs * diagonal e * (diagonal d * blocks unitHiggs * diagonal e)ᴴ = diagonal d * (blocks unitHiggs * (blocks unitHiggs)ᴴ) * diagonal d := by
        rw [conjTranspose_mul, conjTranspose_mul, ds]
        calc _ = diagonal d * blocks unitHiggs * (diagonal e * (diagonal e)ᴴ) * ((blocks unitHiggs)ᴴ * diagonal d) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [ee, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [this, mulVec_mulVec, Matrix.mul_assoc, dd, Matrix.mul_one, ← mulVec_mulVec, h, mulVec_smul]
    have nz : ∀ u : Fin 2 × Fin 3 → ℂ, u ≠ 0 → diagonal d *ᵥ u ≠ 0 := fun u hu h => hu (by
      have := congrArg (diagonal d *ᵥ ·) h
      simpa only [mulVec_mulVec, dd, one_mulVec, mulVec_zero] using this)
    have g2 : (Real.goldenRatio : ℂ) ^ 2 = Real.goldenRatio + 1 := by exact_mod_cast Real.goldenRatio_sq
    have pair : ∀ μ : ℂ, μ ^ 2 - 3 * μ + 1 = 0 → ∃ u : Fin 2 × Fin 3 → ℂ, u ≠ 0 ∧ (blocks unitHiggs * (blocks unitHiggs)ᴴ) *ᵥ u = μ • u := fun μ h => by
      refine ⟨fun p => ![![0, 1, 0], ![1 - μ, 0, 0]] p.1 p.2, fun h => by simpa using congrFun h (0, 1), ?_⟩
      rw [← mulVec_mulVec, col, row]
      funext ⟨i, a⟩
      fin_cases i <;> fin_cases a <;> simp
      linear_combination h
    intro μ hμ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ
    have : ∃ u : Fin 2 × Fin 3 → ℂ, u ≠ 0 ∧ (blocks unitHiggs * (blocks unitHiggs)ᴴ) *ᵥ u = μ • u := by
      rcases hμ with rfl | rfl | rfl
      · refine ⟨fun p => ![![1, 0, 0], ![0, 0, 0]] p.1 p.2, fun h => by simpa using congrFun h (0, 0), ?_⟩
        rw [← mulVec_mulVec, col, row]
        funext ⟨i, a⟩
        fin_cases i <;> fin_cases a <;> simp
      · exact pair _ (by linear_combination g2)
      · exact pair _ (by linear_combination g2)
    obtain ⟨u, hu, h⟩ := this
    exact ⟨_, nz u hu, P u μ h⟩

end RH.FourColours
