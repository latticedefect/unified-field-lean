import Vendor.Whole.Dec31.RootTriangle.TrialityColours
import Vendor.Whole.Dec31.FamilyCoupling.Signs

/-!
# The mirror of the average is the reflection in a root of `E₈`, and in our colours it trades time for the centre of the star

**In plain words.** Take `n` numbers and send each to itself less twice the average: the average changes its sign and the differences stay. This is the reflection in the vector of all halves, whose length² is `n/4`. Ask when it keeps the lattice
"all entries of one kind, whole or half, with an even sum" (`D_n` with its half-spin glue).

* **`keeps_iff`**: for `n ≥ 1` exactly when `n` divides `8`: at `1, 2, 4, 8`. There the length² of the vector of halves is `¼, ½, 1, 2`. Only at eight is that vector a root (`halves_root_iff`).
* **`mirror_eq`**, `ones_root`: at eight the map is the reflection `refl ones` in a root of the tree's `E₈` (`RH.GluedGenus.InE8Dbl`, doubled coordinates). **`crosses_iff`**: it carries a vector from one half of `E₈ = D₈ ∪ (D₈ + ½)` to the other exactly when
  its sum is `2` mod `4` (doubled: `4` mod `8`).
* **`mean_of_means`**: for `D · m` numbers, `m` in each of `D` rows, the mirror acts on the `D` row sums as their own mirror, and leaves the differences inside a row alone. So the mirror of eight is the mirror of four on the sums of pairs.
* **`split`**: an isometry of `E₈` over `ℤ` (`split_lat`, `split_ip`, `split_back`, `back_split`) from the eight coordinates, as four rows of two, onto `RH.ColourTime.frame`: the sum of row `a` goes to the frame vector `a` of sign `+`, the difference to that of sign `−`
  (`split_frame`). Row `0` is time, rows `1, 2, 3` are the colours. So `8 = 4 · 2` is (three colours and time) · (two signs).
* **`split_mirror`**: through it the mirror is the reflection in `planeRoots 1 = ½(time₊ + the three colours₊)`, a root of one `D₄`, in the plane that triality fixes (`fixed_planes_are_time`).
* **`mirror_time`**: it sends `time₊` to the centre of the star, `node₊`. **`mirror_colour`**: each colour₊ to half of itself less time and the other two. `mirror_minus`: everything of sign `−` stays. **`mirror_tri`**: it commutes with triality. `mirror_glue`: it keeps the
  glue class, so it does not exchange the two `D₄`.
* **`axis_not_frame`**: the eight coordinate axes are not themselves the eight of `ColourTime`: nothing that keeps lengths takes a lattice vector on an axis to a multiple of a frame vector (`√2` is not rational). The eight of `ColourTime` are the sums and differences of pairs of axes.

The question, and the statement that the lattice is kept for `n > 4` only at `n = 8` (`closed_iff`), are from github.com/emad-ii/physics, `Reflection/Return.lean`. The divisors `1, 2, 4`, the isometry and what the mirror does to time and colours are not there.

**Triviality check.** A reflection in a root keeps a root lattice; that part is standard. What is found is which root it is: the isometry was fixed by the frame and its signs, before the mirror was carried across.
-/

set_option autoImplicit false

namespace RH.EightReflection

open Finset RH.GluedGenus RH.LisiTriality RH.ColourTime RH.RootTriangle RH.GrassmannCluster
open RH.FamilyCoupling (V8 ip ip_expand)

/-! ## 1. The mirror of the average, at every width -/

/-- The lattice of `n` numbers, doubled: all of one parity, with a sum divisible by four. -/
def Lat (n : ℕ) (x : Fin n → ℤ) : Prop := (∀ i j, x i % 2 = x j % 2) ∧ (∑ i, x i) % 4 = 0

/-- `y` is `x` less twice its average. -/
def IsMirror {n : ℕ} (x y : Fin n → ℤ) : Prop := ∀ i, (n : ℤ) * (y i - x i) = -2 * ∑ j, x j

/-- The mirror of the average keeps the lattice of width `n`. -/
def Keeps (n : ℕ) : Prop := ∀ x, Lat n x → ∃ y, Lat n y ∧ IsMirror x y

/-- **The mirror of the average keeps the lattice exactly at the widths `1, 2, 4, 8`.** -/
theorem keeps_iff {n : ℕ} (hn : 1 ≤ n) : Keeps n ↔ n ∣ 8 := by
  constructor
  · intro h
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · obtain rfl : n = 1 := by omega
      exact one_dvd _
    · let a : Fin n := ⟨0, by omega⟩
      let b : Fin n := ⟨1, by omega⟩
      let x : Fin n → ℤ := fun i => (if i = a then 2 else 0) + (if i = b then 2 else 0)
      have hs : ∑ i, x i = 4 := by simp [x, sum_add_distrib]
      obtain ⟨y, -, hy⟩ := h x ⟨fun i j => by simp only [x]; split_ifs <;> rfl, by rw [hs]; rfl⟩
      have := hy a
      rw [hs] at this
      have d : (n : ℤ) ∣ 8 := ⟨x a - y a, by linear_combination this⟩
      exact_mod_cast d
  · rintro ⟨k, hk⟩ x ⟨hp, hs⟩
    obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hs
    have hk' : (n : ℤ) * k = 8 := by exact_mod_cast hk.symm
    refine ⟨fun i => x i - t * k, ⟨fun i j => ?_, ?_⟩, fun i => ?_⟩
    · have := hp i j
      show (x i - t * k) % 2 = (x j - t * k) % 2
      omega
    · have : ∑ i, (x i - t * k) = 4 * (-t) := by
        rw [sum_sub_distrib, ht, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        linear_combination (-t) * hk'
      rw [this]; omega
    · rw [ht]; linear_combination (-t) * hk'

/-- The vector of halves has length² `n/4`: a root, length² `2`, exactly at eight. -/
theorem halves_root_iff (n : ℕ) : ∑ _i : Fin n, ((1 : ℚ) / 2) ^ 2 = 2 ↔ n = 8 := by
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  constructor
  · intro h
    have : (n : ℚ) = 8 := by linarith
    exact_mod_cast this
  · rintro rfl; norm_num

/-- The mirror of the average, over the rationals. -/
def avgMirror {ι : Type*} [Fintype ι] (x : ι → ℚ) : ι → ℚ := fun i => x i - 2 / Fintype.card ι * ∑ j, x j

/-- **The mirror acts on the sums of the rows as their own mirror, and leaves the differences inside a row alone.** -/
theorem mean_of_means {D m : ℕ} (hm : m ≠ 0) (x : Fin D × Fin m → ℚ) :
    (fun a => ∑ j, avgMirror x (a, j)) = avgMirror (fun a => ∑ j, x (a, j)) ∧
      ∀ a j k, avgMirror x (a, j) - avgMirror x (a, k) = x (a, j) - x (a, k) := by
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  refine ⟨funext fun a => ?_, fun a j k => by simp only [avgMirror]; ring⟩
  have hD : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact a.elim0)
  simp only [avgMirror, sum_sub_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Fintype.sum_prod_type]
  push_cast
  field_simp

/-! ## 2. At eight it is a reflection in a root of `E₈` -/

/-- The reflection in the root `r`, in doubled coordinates: `y ↦ y − (y · r) r`, and `y · r` is a quarter of `ip y r`. -/
def refl (r y : V8) : V8 := fun i => y i - ip y r / 4 * r i

/-- The vector of all halves, doubled. -/
def ones : V8 := fun _ => 1

theorem ones_root : ones ∈ e8RootsDbl := by
  rw [RH.FamilyCoupling.root_iff]; unfold RH.FamilyCoupling.Lat InE8Dbl; decide

theorem lat_eight (x : V8) : Lat 8 x ↔ InE8Dbl x :=
  and_congr ⟨fun h i => h i 0, fun h i j => (h i).trans (h j).symm⟩ Iff.rfl

/-- **At eight the mirror of the average is the reflection in the root of all halves.** -/
theorem mirror_eq {x : V8} (hx : InE8Dbl x) (y : V8) : IsMirror x y ↔ y = refl ones x := by
  have hs := hx.2
  have e : ip x ones = ∑ i, x i := by simp [ip, ones]
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  simp only [refl, e, ones]
  push_cast
  omega

/-- **It crosses between the two halves of `E₈ = D₈ ∪ (D₈ + ½)` exactly when the sum is `4` mod `8`.** -/
theorem crosses_iff {x : V8} (hx : InE8Dbl x) (i : Fin 8) : refl ones x i % 2 ≠ x i % 2 ↔ (∑ j, x j) % 8 = 4 := by
  have hs := hx.2
  have e : ip x ones = ∑ i, x i := by simp [ip, ones]
  simp only [refl, e, ones]
  omega

/-! ## 3. Four rows of two: three colours and time, each with a sign -/

/-- Twice the isometry, on rows `a` and signs: coordinates `a` and `a + 4` are row `a`. -/
def splitNum (x : V8) : V8 := ![-(x 0 + x 4) + (x 2 + x 6), -(x 1 + x 5) + (x 3 + x 7), (x 1 + x 5) + (x 3 + x 7), -(x 0 + x 4) - (x 2 + x 6),
  -(x 1 - x 5) + (x 3 - x 7), -(x 0 - x 4) + (x 2 - x 6), (x 0 - x 4) + (x 2 - x 6), -(x 1 - x 5) - (x 3 - x 7)]

/-- **The isometry from the eight coordinates, four rows of two, to the colours and time of `RH.ColourTime`.** -/
def split (x : V8) : V8 := fun i => splitNum x i / 2

/-- Twice the way back. -/
def backNum (y : V8) : V8 := ![-y 0 - y 3 - y 5 + y 6, -y 1 + y 2 - y 4 - y 7, y 0 - y 3 + y 5 + y 6, y 1 + y 2 + y 4 - y 7,
  -y 0 - y 3 + y 5 - y 6, -y 1 + y 2 + y 4 + y 7, y 0 - y 3 - y 5 - y 6, y 1 + y 2 - y 4 + y 7]

/-- The way back. -/
def back (y : V8) : V8 := fun i => backNum y i / 2

theorem two_split {x : V8} (hx : InE8Dbl x) (i : Fin 8) : 2 * split x i = splitNum x i := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hs⟩ := inE8Dbl_coords hx
  fin_cases i <;> simp [split, splitNum] <;> omega

theorem two_back {y : V8} (hy : InE8Dbl y) (i : Fin 8) : 2 * back y i = backNum y i := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hs⟩ := inE8Dbl_coords hy
  fin_cases i <;> simp [back, backNum] <;> omega

/-- The sum of row `a` goes to the frame vector `a` of sign `+`, the difference to that of sign `−`. -/
theorem split_frame (a : Fin 4) :
    split (Pi.single (Fin.castLE (by norm_num) a) 2 + Pi.single (Fin.natAdd 4 a) 2) = frame 0 a ∧
      split (Pi.single (Fin.castLE (by norm_num) a) 2 - Pi.single (Fin.natAdd 4 a) 2) = frame 1 a := by
  fin_cases a <;> decide

/-- The form of a lattice vector: one number, seven even gaps, and an even sum of half the gaps. -/
theorem lat_form {x : V8} (hx : InE8Dbl x) : ∃ c a1 a2 a3 a4 a5 a6 s : ℤ,
    x = ![c, c + 2 * a1, c + 2 * a2, c + 2 * a3, c + 2 * a4, c + 2 * a5, c + 2 * a6, c + 2 * (2 * s - a1 - a2 - a3 - a4 - a5 - a6)] := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hs⟩ := inE8Dbl_coords hx
  obtain ⟨a1, e1⟩ := even_gap h1; obtain ⟨a2, e2⟩ := even_gap h2; obtain ⟨a3, e3⟩ := even_gap h3; obtain ⟨a4, e4⟩ := even_gap h4
  obtain ⟨a5, e5⟩ := even_gap h5; obtain ⟨a6, e6⟩ := even_gap h6; obtain ⟨a7, e7⟩ := even_gap h7
  have : ∃ s, a7 = 2 * s - a1 - a2 - a3 - a4 - a5 - a6 := ⟨(a1 + a2 + a3 + a4 + a5 + a6 + a7) / 2, by omega⟩
  obtain ⟨s, e⟩ := this
  refine ⟨x 0, a1, a2, a3, a4, a5, a6, s, funext fun i => ?_⟩
  fin_cases i
  exacts [rfl, e1, e2, e3, e4, e5, e6, by rw [← e]; exact e7]

/-- **The isometry sends `E₈` into `E₈`.** -/
theorem split_lat {x : V8} (hx : InE8Dbl x) : InE8Dbl (split x) := by
  have e := two_split hx
  obtain ⟨c, a1, a2, a3, a4, a5, a6, s, rfl⟩ := lat_form hx
  have v : split ![c, c + 2 * a1, c + 2 * a2, c + 2 * a3, c + 2 * a4, c + 2 * a5, c + 2 * a6, c + 2 * (2 * s - a1 - a2 - a3 - a4 - a5 - a6)] =
      ![-a4 + a2 + a6, 2 * s - 2 * a1 - a2 - a4 - 2 * a5 - a6, 2 * c + 2 * s - a2 - a4 - a6, -2 * c - a4 - a2 - a6,
        -2 * s + 2 * a3 + a2 + a4 + 2 * a5 + a6, a4 + a2 - a6, -a4 + a2 - a6, 2 * s - 2 * a1 - 2 * a3 - a2 - a4 - a6] := by
    funext i
    have := e i
    refine mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) (this.trans ?_)
    fin_cases i <;> simp [splitNum] <;> ring
  rw [v]
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp <;> omega
  · simp [Fin.sum_univ_eight]; omega

theorem back_lat {y : V8} (hy : InE8Dbl y) : InE8Dbl (back y) := by
  have e := two_back hy
  obtain ⟨c, a1, a2, a3, a4, a5, a6, s, rfl⟩ := lat_form hy
  have v : back ![c, c + 2 * a1, c + 2 * a2, c + 2 * a3, c + 2 * a4, c + 2 * a5, c + 2 * a6, c + 2 * (2 * s - a1 - a2 - a3 - a4 - a5 - a6)] =
      ![-c - a3 - a5 + a6, -c - 2 * s + 2 * a2 + a3 + a5 + a6, c - a3 + a5 + a6, c - 2 * s + 2 * a1 + 2 * a2 + a3 + 2 * a4 + a5 + a6,
        -c - a3 + a5 - a6, c + 2 * s - 2 * a1 - a3 - a5 - a6, -c - a3 - a5 - a6, c + 2 * s - a3 - 2 * a4 - a5 - a6] := by
    funext i
    have := e i
    refine mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) (this.trans ?_)
    fin_cases i <;> simp [backNum] <;> ring
  rw [v]
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp <;> omega
  · simp [Fin.sum_univ_eight]; omega

theorem back_split {x : V8} (hx : InE8Dbl x) : back (split x) = x := by
  have e := two_split hx
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4; have e5 := e 5; have e6 := e 6; have e7 := e 7
  simp only [splitNum, Matrix.cons_val] at e0 e1 e2 e3 e4 e5 e6 e7
  funext i
  fin_cases i <;> simp only [back, backNum, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> omega

theorem split_back {y : V8} (hy : InE8Dbl y) : split (back y) = y := by
  have e := two_back hy
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4; have e5 := e 5; have e6 := e 6; have e7 := e 7
  simp only [backNum, Matrix.cons_val] at e0 e1 e2 e3 e4 e5 e6 e7
  funext i
  fin_cases i <;> simp only [split, splitNum, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> omega

/-- **It keeps every product of two vectors**, so lengths and angles. -/
theorem split_ip {x z : V8} (hx : InE8Dbl x) (hz : InE8Dbl z) : ip (split x) (split z) = ip x z := by
  have k : 4 * ip (split x) (split z) = ∑ i, splitNum x i * splitNum z i := by
    rw [ip, mul_sum]; exact sum_congr rfl fun i _ => by rw [← two_split hx, ← two_split hz]; ring
  have : 4 * ip (split x) (split z) = 4 * ip x z := by
    rw [k, ip_expand, Fin.sum_univ_eight]; simp only [splitNum, Matrix.cons_val]; ring
  omega

/-! ## 4. What the mirror does to time and to the colours -/

/-- The mirror's root in the colours and time: half of `time₊` and the three colours₊, the second root of a plane that triality fixes. -/
theorem split_ones : split ones = planeRoots 1 ∧ 2 • planeRoots 1 = time 0 + colour 0 0 + colour 0 1 + colour 0 2 := by decide

/-- **Through the isometry the mirror of the average is the reflection in `planeRoots 1`.** -/
theorem split_mirror {x : V8} (hx : InE8Dbl x) : split (refl ones x) = refl (planeRoots 1) (split x) := by
  have hs := inE8Dbl_coords hx
  have e := two_split hx
  have e2 := e 2; have e3 := e 3
  simp only [splitNum, Matrix.cons_val] at e2 e3
  obtain ⟨t, ht⟩ : ∃ t, ip x ones / 4 = t := ⟨_, rfl⟩
  have ht' : ip x ones = 4 * t := by
    have := hs.2.2.2.2.2.2.2
    rw [ip_expand] at ht ⊢; simp only [ones, mul_one] at ht ⊢; omega
  have hr : ip (split x) (planeRoots 1) = 4 * t := by
    have p0 : planeRoots 1 = ![0, 0, 2, -2, 0, 0, 0, 0] := rfl
    rw [← ht', ip_expand, ip_expand, p0]
    simp only [ones, Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, mul_one, zero_add, add_zero]
    linarith
  rw [show refl ones x = fun j => x j - t * ones j from funext fun j => by rw [refl, ht]]
  funext i
  have ei := e i
  simp only [refl, hr, Int.mul_ediv_cancel_left t (by norm_num : (4 : ℤ) ≠ 0)]
  have h1 : splitNum (fun i => x i - t * ones i) i = splitNum x i - t * (2 * planeRoots 1 i) := by
    fin_cases i <;> simp [splitNum, planeRoots, ones] <;> ring
  show splitNum (fun i => x i - t * ones i) i / 2 = _
  rw [h1, ← ei]
  have h2 : 2 * split x i - t * (2 * planeRoots 1 i) = 2 * (split x i - t * planeRoots 1 i) := by ring
  rw [h2, Int.mul_ediv_cancel_left _ (by norm_num)]

/-- **The mirror sends time to the centre of the star**, and the centre to time. -/
theorem mirror_time : refl (planeRoots 1) (time 0) = node 0 ∧ refl (planeRoots 1) (node 0) = time 0 := by decide

/-- **Each colour goes to half of itself less time and the other two.** -/
theorem mirror_colour (c : Fin 3) : 2 • refl (planeRoots 1) (colour 0 c) = colour 0 c - time 0 - colour 0 (c + 1) - colour 0 (c + 2) := by
  revert c; decide

/-- Time and the colours of sign `−` stay. -/
theorem mirror_minus (a : Fin 4) : refl (planeRoots 1) (frame 1 a) = frame 1 a := by revert a; decide

/-- It keeps the glue class of `E₈` over `D₄ ⊕ D₄`, and leaves the coordinates of the second `D₄` alone. -/
theorem mirror_glue (y : V8) : glueClass (refl (planeRoots 1) y) = glueClass y ∧ ∀ i : Fin 4, refl (planeRoots 1) y (Fin.natAdd 4 i) = y (Fin.natAdd 4 i) := by
  refine ⟨?_, fun i => ?_⟩
  · simp only [glueClass, refl, show planeRoots 1 = ![0, 0, 2, -2, 0, 0, 0, 0] from rfl, Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, sub_zero]
    congr 3; ring
  · fin_cases i <;> simp [refl, planeRoots]

/-- **It commutes with triality.** -/
theorem mirror_tri {y : V8} (hy : InE8Dbl y) : tri (refl (planeRoots 1) y) = refl (planeRoots 1) (tri y) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := two_mul_tri_explicit hy
  have p0 : planeRoots 1 = ![0, 0, 2, -2, 0, 0, 0, 0] := rfl
  have q : ip (tri y) (planeRoots 1) = ip y (planeRoots 1) := by
    rw [ip_expand, ip_expand, p0]
    simp only [Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, zero_add, add_zero]
    linarith
  obtain ⟨t, ht⟩ : ∃ t, ip y (planeRoots 1) / 4 = t := ⟨_, rfl⟩
  rw [show refl (planeRoots 1) y = fun j => y j - t * planeRoots 1 j from funext fun j => by rw [refl, ht],
    show refl (planeRoots 1) (tri y) = fun j => tri y j - t * planeRoots 1 j from funext fun j => by rw [refl, q, ht]]
  funext i
  fin_cases i <;> simp [tri, triNum, p0] at a0 a1 a2 a3 a4 a5 a6 a7 ⊢ <;> omega

/-- **The coordinate axes are not the eight of `ColourTime`**: a map that keeps lengths takes no lattice vector on an axis, but zero, to a multiple of a frame vector. -/
theorem axis_not_frame (A : V8 → V8) (hA : ∀ x, InE8Dbl x → ip (A x) (A x) = ip x x) (i : Fin 8) (c k : ℤ) (σ : Fin 2) (a : Fin 4)
    (hx : InE8Dbl (Pi.single i c)) (h : A (Pi.single i c) = k • frame σ a) : c = 0 := by
  have n1 : ip (Pi.single i c) (Pi.single i c) = c * c := by simp [ip, Pi.single_apply]
  have n2 : ip (k • frame σ a) (k • frame σ a) = 8 * (k * k) := by
    have f : ip (frame σ a) (frame σ a) = 8 := by have := frame_dot σ σ a a; rwa [if_pos ⟨rfl, rfl⟩] at this
    have : ip (k • frame σ a) (k • frame σ a) = k * k * ip (frame σ a) (frame σ a) := by
      simp only [ip, mul_sum, Pi.smul_apply, smul_eq_mul]; exact sum_congr rfl fun _ _ => by ring
    rw [this, f]; ring
  have e := hA _ hx
  rw [h, n1, n2] at e
  by_contra hc
  have d : (2 * k) ^ 2 ∣ c ^ 2 := ⟨2, by rw [pow_two c, ← e]; ring⟩
  obtain ⟨m, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 d
  have hk : k ≠ 0 := by rintro rfl; simp at hc
  have m2 : m * m = 2 := by
    have : k * k * (m * m) = k * k * 2 := by linarith
    exact mul_left_cancel₀ (mul_ne_zero hk hk) this
  have u : m < 2 := by nlinarith
  have l : -2 < m := by nlinarith
  interval_cases m <;> omega

end RH.EightReflection

#print axioms RH.EightReflection.keeps_iff
#print axioms RH.EightReflection.halves_root_iff
#print axioms RH.EightReflection.mean_of_means
#print axioms RH.EightReflection.ones_root
#print axioms RH.EightReflection.mirror_eq
#print axioms RH.EightReflection.crosses_iff
#print axioms RH.EightReflection.split_frame
#print axioms RH.EightReflection.split_lat
#print axioms RH.EightReflection.back_lat
#print axioms RH.EightReflection.back_split
#print axioms RH.EightReflection.split_back
#print axioms RH.EightReflection.split_ip
#print axioms RH.EightReflection.split_ones
#print axioms RH.EightReflection.split_mirror
#print axioms RH.EightReflection.mirror_time
#print axioms RH.EightReflection.mirror_colour
#print axioms RH.EightReflection.mirror_minus
#print axioms RH.EightReflection.mirror_glue
#print axioms RH.EightReflection.mirror_tri
#print axioms RH.EightReflection.axis_not_frame
