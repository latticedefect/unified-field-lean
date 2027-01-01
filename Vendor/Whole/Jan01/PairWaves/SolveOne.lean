import Vendor.Whole.Jan01.PairWaves.SolveTable

/-!
# The one identity of whole numbers behind `Solve.lean`

**`one_link`**: link by link, the curvature of what the rule makes, less `wide`, less a move, is 0 at the way `(0, 1, 1, 0)`. About 20,000 entries. A link is one whole number below `2²⁰` (`enc`), the turned rows are read off the digits (`codeI`), and the entries of one link are brought together by halves (`nil2`), so the kernel only adds and divides single numbers.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open RH.ThesisDirac RH.WaysJoins RH.ThesisCh8
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. Adding up by halves -/

/-- Every place adds up to 0: the list is parted by one digit of the place after the other. -/
def nil2 : ℕ → List (ℕ × ℤ) → Bool
  | _, [] => true
  | 0, e :: L => (e :: L).all (fun a => Nat.beq a.1 e.1) && decide (((e :: L).map fun a => a.2).sum = 0)
  | n + 1, e :: L => nil2 n ((e :: L).filter fun a => Nat.beq (a.1 / 2 ^ n % 2) 0) && nil2 n ((e :: L).filter fun a => !Nat.beq (a.1 / 2 ^ n % 2) 0)

theorem evF_filter {A : Type*} [CommRing A] (f : ℕ → A) (p : ℕ × ℤ → Bool) (L : List (ℕ × ℤ)) : evF f L = evF f (L.filter p) + evF f (L.filter fun a => !p a) := by
  induction L with
  | nil => simp [evF]
  | cons a L ih =>
    have c : ∀ (M : List (ℕ × ℤ)), evF f (a :: M) = (a.2 : A) * f a.1 + evF f M := fun _ => by simp [evF]
    by_cases h : p a = true
    · rw [List.filter_cons_of_pos h, List.filter_cons_of_neg (by simp [h]), c, c, ih]; ring
    · rw [List.filter_cons_of_neg h, List.filter_cons_of_pos (by simpa using h), c, c, ih]; ring

theorem evF_nil2 {A : Type*} [CommRing A] (f : ℕ → A) : ∀ (n : ℕ) (L : List (ℕ × ℤ)), nil2 n L = true → evF f L = 0 := by
  intro n
  induction n with
  | zero =>
    intro L h
    cases L with
    | nil => simp [evF]
    | cons e L =>
      rw [nil2, Bool.and_eq_true] at h
      have z : ∀ a ∈ e :: L, a.1 = e.1 := fun a ha => Nat.eq_of_beq_eq_true (List.all_eq_true.1 h.1 a ha)
      have s := of_decide_eq_true h.2
      have all : ∀ M : List (ℕ × ℤ), (∀ a ∈ M, a.1 = e.1) → evF f M = (((M.map fun e => e.2).sum : ℤ) : A) * f e.1 := fun M => by
        induction M with
        | nil => intro _; simp [evF]
        | cons a M ih =>
          intro hz
          have c : evF f (a :: M) = (a.2 : A) * f a.1 + evF f M := by simp [evF]
          rw [c, ih fun b hb => hz b (List.mem_cons_of_mem _ hb), hz a List.mem_cons_self]
          simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul]
      rw [all _ z, s]; simp
  | succ n ih =>
    intro L h
    cases L with
    | nil => simp [evF]
    | cons e L =>
      rw [nil2, Bool.and_eq_true] at h
      rw [evF_filter f (fun a => Nat.beq (a.1 / 2 ^ n % 2) 0), ih _ h.1, ih _ h.2, add_zero]

/-! ## 2. Links as whole numbers -/

/-- A link near the origin as one whole number. -/
def enc (e : V4 × V4) : ℕ := (e.1 0 + 4 + 9 * (e.1 1 + 4) + 81 * (e.1 2 + 4) + 729 * (e.1 3 + 4) + 6561 * (e.2 0 + 1 + 3 * (e.2 1 + 1) + 9 * (e.2 2 + 1) + 27 * (e.2 3 + 1))).toNat

/-- And back. -/
def dec (n : ℕ) : V4 × V4 := (![((n % 9 : ℕ) : ℤ) - 4, ((n / 9 % 9 : ℕ) : ℤ) - 4, ((n / 81 % 9 : ℕ) : ℤ) - 4, ((n / 729 % 9 : ℕ) : ℤ) - 4],
  ![((n / 6561 % 3 : ℕ) : ℤ) - 1, ((n / 19683 % 3 : ℕ) : ℤ) - 1, ((n / 59049 % 3 : ℕ) : ℤ) - 1, ((n / 177147 % 3 : ℕ) : ℤ) - 1])

/-- Near enough to be coded. -/
def Small (e : V4 × V4) : Prop := (∀ i, -4 ≤ e.1 i ∧ e.1 i ≤ 4) ∧ ∀ i, -1 ≤ e.2 i ∧ e.2 i ≤ 1

theorem dec_enc {e : V4 × V4} (h : Small e) : dec (enc e) = e := by
  obtain ⟨hx, hu⟩ := h
  obtain ⟨a0, h0⟩ := Int.eq_ofNat_of_zero_le (by linarith [(hx 0).1] : 0 ≤ e.1 0 + 4)
  obtain ⟨a1, h1⟩ := Int.eq_ofNat_of_zero_le (by linarith [(hx 1).1] : 0 ≤ e.1 1 + 4)
  obtain ⟨a2, h2⟩ := Int.eq_ofNat_of_zero_le (by linarith [(hx 2).1] : 0 ≤ e.1 2 + 4)
  obtain ⟨a3, h3⟩ := Int.eq_ofNat_of_zero_le (by linarith [(hx 3).1] : 0 ≤ e.1 3 + 4)
  obtain ⟨b0, k0⟩ := Int.eq_ofNat_of_zero_le (by linarith [(hu 0).1] : 0 ≤ e.2 0 + 1)
  obtain ⟨b1, k1⟩ := Int.eq_ofNat_of_zero_le (by linarith [(hu 1).1] : 0 ≤ e.2 1 + 1)
  obtain ⟨b2, k2⟩ := Int.eq_ofNat_of_zero_le (by linarith [(hu 2).1] : 0 ≤ e.2 2 + 1)
  obtain ⟨b3, k3⟩ := Int.eq_ofNat_of_zero_le (by linarith [(hu 3).1] : 0 ≤ e.2 3 + 1)
  have l0 := (hx 0).2; have l1 := (hx 1).2; have l2 := (hx 2).2; have l3 := (hx 3).2
  have m0 := (hu 0).2; have m1 := (hu 1).2; have m2 := (hu 2).2; have m3 := (hu 3).2
  have n : enc e = a0 + 9 * a1 + 81 * a2 + 729 * a3 + 6561 * (b0 + 3 * b1 + 9 * b2 + 27 * b3) := by
    rw [enc, h0, h1, h2, h3, k0, k1, k2, k3]; omega
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i
    · show (((enc e) % 9 : ℕ) : ℤ) - 4 = e.1 0; omega
    · show (((enc e) / 9 % 9 : ℕ) : ℤ) - 4 = e.1 1; omega
    · show (((enc e) / 81 % 9 : ℕ) : ℤ) - 4 = e.1 2; omega
    · show (((enc e) / 729 % 9 : ℕ) : ℤ) - 4 = e.1 3; omega
  · fin_cases i
    · show (((enc e) / 6561 % 3 : ℕ) : ℤ) - 1 = e.2 0; omega
    · show (((enc e) / 19683 % 3 : ℕ) : ℤ) - 1 = e.2 1; omega
    · show (((enc e) / 59049 % 3 : ℕ) : ℤ) - 1 = e.2 2; omega
    · show (((enc e) / 177147 % 3 : ℕ) : ℤ) - 1 = e.2 3; omega

/-! ## 3. The identity -/

/-- The 41 terms of the curvature at `v0`: for each of the four axes the axis it is read from, its sign and the place (4 added), and twice the number. -/
def itemL : List ((ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) × ℤ) := [
  ((0, false, 4), (1, false, 4), (2, false, 4), (3, false, 4), 16), ((1, true, 4), (0, false, 4), (2, false, 4), (3, false, 4), -4), ((1, false, 3), (2, false, 4), (0, false, 5), (3, false, 4), -4), ((1, true, 4), (2, false, 4), (0, false, 4), (3, false, 4), -4),
  ((1, false, 3), (0, false, 5), (2, false, 4), (3, false, 4), -4), ((0, false, 4), (3, false, 4), (1, false, 4), (2, true, 4), -4), ((0, false, 4), (1, false, 4), (3, false, 5), (2, false, 3), -4), ((0, false, 4), (3, false, 4), (1, false, 4), (2, false, 4), -4),
  ((0, false, 4), (1, false, 4), (3, false, 5), (2, true, 5), -4), ((0, false, 4), (1, false, 4), (3, false, 4), (2, true, 4), -4), ((0, false, 4), (3, false, 5), (1, false, 4), (2, false, 3), -4), ((0, false, 4), (1, false, 4), (3, false, 4), (2, false, 4), -4),
  ((0, false, 4), (3, false, 5), (1, false, 4), (2, true, 5), -4), ((1, false, 4), (0, false, 4), (2, false, 4), (3, false, 4), -4), ((1, true, 5), (2, false, 4), (0, false, 5), (3, false, 4), -4), ((1, false, 4), (2, false, 4), (0, false, 4), (3, false, 4), -4),
  ((1, true, 5), (0, false, 5), (2, false, 4), (3, false, 4), -4), ((0, false, 3), (1, false, 4), (2, true, 5), (3, false, 4), 2), ((1, false, 3), (0, false, 4), (3, false, 5), (2, true, 4), 2), ((1, false, 3), (0, false, 4), (3, false, 5), (2, false, 4), 2),
  ((0, false, 3), (1, true, 5), (2, false, 4), (3, false, 4), 2), ((1, false, 3), (0, false, 5), (3, false, 4), (2, true, 4), 2), ((1, false, 3), (0, false, 5), (3, false, 4), (2, false, 4), 2), ((1, true, 4), (0, false, 4), (3, false, 5), (2, false, 3), 2),
  ((0, false, 4), (1, false, 4), (2, true, 5), (3, false, 3), 2), ((1, false, 4), (0, false, 4), (3, false, 5), (2, false, 3), 2), ((1, true, 4), (0, false, 4), (3, false, 5), (2, true, 5), 2), ((0, false, 4), (1, false, 4), (2, true, 5), (3, false, 5), 2),
  ((1, false, 4), (0, false, 4), (3, false, 5), (2, true, 5), 2), ((1, true, 4), (0, false, 5), (3, false, 4), (2, false, 3), 2), ((0, false, 4), (1, true, 5), (2, false, 4), (3, false, 3), 2), ((1, false, 4), (0, false, 5), (3, false, 4), (2, false, 3), 2),
  ((1, true, 4), (0, false, 5), (3, false, 4), (2, true, 5), 2), ((0, false, 4), (1, true, 5), (2, false, 4), (3, false, 5), 2), ((1, false, 4), (0, false, 5), (3, false, 4), (2, true, 5), 2), ((1, true, 5), (0, false, 4), (3, false, 5), (2, true, 4), 2),
  ((1, true, 5), (0, false, 4), (3, false, 5), (2, false, 4), 2), ((0, false, 5), (1, false, 4), (2, true, 5), (3, false, 4), 2), ((1, true, 5), (0, false, 5), (3, false, 4), (2, true, 4), 2), ((1, true, 5), (0, false, 5), (3, false, 4), (2, false, 4), 2),
  ((0, false, 5), (1, true, 5), (2, false, 4), (3, false, 4), 2)]

def cI (b : Bool) (q d : ℕ) : ℕ := if b then q + 4 - d else q + d - 4
def cW (b : Bool) (d : ℕ) : ℕ := if b then 5 - d else d - 3

/-- The number of a link of the row, turned and put in its place. -/
def codeI (a b c d : ℕ × Bool × ℕ) (n : ℕ) : ℕ :=
  cI a.2.1 a.2.2 (n / 9 ^ a.1 % 9) + 9 * cI b.2.1 b.2.2 (n / 9 ^ b.1 % 9) + 81 * cI c.2.1 c.2.2 (n / 9 ^ c.1 % 9) + 729 * cI d.2.1 d.2.2 (n / 9 ^ d.1 % 9) +
    6561 * (cW a.2.1 (n / 9 ^ (a.1 + 4) % 9) + 3 * cW b.2.1 (n / 9 ^ (b.1 + 4) % 9) + 9 * cW c.2.1 (n / 9 ^ (c.1 + 4) % 9) + 27 * cW d.2.1 (n / 9 ^ (d.1 + 4) % 9))

/-- What the curvature makes of the rule. -/
def bigL : List (ℕ × ℤ) := itemL.flatMap fun e => rowN.map fun r => (codeI e.1 e.2.1 e.2.2.1 e.2.2.2.1 r.1, e.2.2.2.2 * r.2)

/-- The load itself, its sum over the 24 and over the 96, each link from both ends. -/
def wideL : List ((V4 × V4) × ℤ) := ((0, v0), -1536) :: ((v0, -v0), -1536) :: (wayL.flatMap fun w => [((w, v0), 96), ((w + v0, -v0), 96)]) ++ sixL.flatMap fun s => [((s, v0), -8), ((s + v0, -v0), -8)]

/-- The move, each link from both ends. -/
def shiftL : List ((V4 × V4) × ℤ) := moveF.flatMap fun m => wayL.flatMap fun w => [((m.1, w), -gramL m.2 w), ((m.1 + w, -w), -gramL m.2 w)]

def oneL : List (ℕ × ℤ) := bigL ++ (wideL ++ shiftL).map fun e => (enc e.1, e.2)

def even1 (a : ℕ × ℤ) : Bool := Nat.beq (a.1 % 2) 0
def even2 (a : ℕ × ℤ) : Bool := Nat.beq (a.1 / 2 % 2) 0

theorem quarter_a : nil2 20 ((oneL.filter even1).filter even2) = true := by decide +kernel
theorem quarter_b : nil2 20 ((oneL.filter even1).filter fun a => !even2 a) = true := by decide +kernel
theorem quarter_c : nil2 20 ((oneL.filter fun a => !even1 a).filter even2) = true := by decide +kernel
theorem quarter_d : nil2 20 ((oneL.filter fun a => !even1 a).filter fun a => !even2 a) = true := by decide +kernel

/-- **The identity**, link by link, in whole numbers. -/
theorem one_link {A : Type*} [CommRing A] (f : ℕ → A) : evF f oneL = 0 := by
  rw [evF_filter f even1, evF_filter f even2, evF_filter f even2 (oneL.filter fun a => !even1 a), evF_nil2 f 20 _ quarter_a, evF_nil2 f 20 _ quarter_b, evF_nil2 f 20 _ quarter_c, evF_nil2 f 20 _ quarter_d]; simp

end RH.PairWaves

end

#print axioms RH.PairWaves.one_link
