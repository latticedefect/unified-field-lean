import Vendor.Whole.Dec23.CubeGlue.TetracodeRoots
import Theorems.Thm_Thermo47_mem_A2shell
import Theorems.Thm_Thermo47_mem_D3shell

/-!
# `x² + y² + z²` on the face-centred cubic lattice: the packing's shells and ym_gap's cube orbits

Defined twice, and no file named both:
* `Thermo47.nrm`, `D3shell`, `cuboct` (`Definitions/Def_RH_Lattice_ThermoPacking.lean`): the cubic close packing, its shells for
  `n ≤ 15`, its twelve contacts.
* `YangMills.CubeSkeleton.norm3`, `fccShell`, `cube48`, `fccOrbitCount` (`.lake/ym_gap/YMGap/CubeA1gFcc.lean:62–155`): the plaquette
  letters of a time slice, and the orbits of the cube's 48 moves on the shells. Not in the build; restated here verbatim in
  `RH.TwinObjects.Cube`.

**The same object**: `norm3_eq_nrm` (`rfl`), `mem_fccShell_iff`, `fccShell_eq_D3shell` (`n ≤ 15`), `letters_eq_cuboct`: the plaquette
letters of a slice are the twelve contacts of the packing.

**A step ym_gap lists as not proved, proved**: its header says "not proved: that the orbits are labelled by the ordered absolute values
at every norm (checked by the kernel on the eight shells up to `16`, and at `18`)".
* **`orbit_iff`**: two vectors are in one orbit of `cube48` exactly when their ordered absolute values agree, for every vector.
* `orbit_labels`: for even `n` the labels that occur on the shell of norm `n` are all `a ≥ b ≥ c ≥ 0` with `a² + b² + c² = n`;
  **`fccOrbitCount_eq`**: `fccOrbitCount n` is the number of orbits on the shell of norm `n`, for every `n`.

**From three sides**: `letters_colour`: of the twelve plaquette letters, the six with coordinate sum `0` are the quark and antiquark
states of `RH.ColourGlue` (`(a, b) ↦ (a, b, −a − b)`), the hexagonal layer of the packing.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinObjects

open Finset

/-! ## ym_gap's definitions, verbatim -/

namespace Cube

/-- `YangMills.CubeSkeleton.V3`. -/
abbrev V3 := ℤ × ℤ × ℤ

/-- `YangMills.CubeSkeleton.norm3` (`.lake/ym_gap/YMGap/CubeA1gFcc.lean:65`). -/
def norm3 (x : V3) : ℤ := x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2

/-- `YangMills.CubeSkeleton.box3`. -/
def box3 : List ℤ := [-4, -3, -2, -1, 0, 1, 2, 3, 4]

/-- `YangMills.CubeSkeleton.fccShell`. -/
def fccShell (n : ℤ) : List V3 :=
  (box3.product (box3.product box3)).filter fun x => decide ((x.1 + x.2.1 + x.2.2) % 2 = 0 ∧ norm3 x = n)

/-- `YangMills.CubeSkeleton.perms3`. -/
def perms3 : List (V3 → V3) :=
  [fun x => x, fun x => (x.1, x.2.2, x.2.1), fun x => (x.2.1, x.1, x.2.2), fun x => (x.2.1, x.2.2, x.1),
    fun x => (x.2.2, x.1, x.2.1), fun x => (x.2.2, x.2.1, x.1)]

/-- `YangMills.CubeSkeleton.signs3`. -/
def signs3 : List (V3 → V3) :=
  [1, -1].flatMap fun s1 : ℤ => [1, -1].flatMap fun s2 : ℤ => [1, -1].map fun s3 : ℤ =>
    fun x : V3 => (s1 * x.1, s2 * x.2.1, s3 * x.2.2)

/-- `YangMills.CubeSkeleton.cube48`. -/
def cube48 : List (V3 → V3) := signs3.flatMap fun s => perms3.map fun p => s ∘ p

/-- `YangMills.CubeSkeleton.fccOrbitCount`. -/
def fccOrbitCount (n : ℕ) : ℕ :=
  if n % 2 = 0 then
    ((List.range (n + 1)).flatMap fun a => (List.range (a + 1)).flatMap fun b =>
      (List.range (b + 1)).filter fun c => decide (a * a + b * b + c * c = n)).length
  else 0

end Cube

open RH.TwinObjects.Cube

/-! ## The same object -/

theorem norm3_eq_nrm : norm3 = Thermo47.nrm := rfl

theorem norm3_bound {x : V3} {n : ℤ} (h : norm3 x = n) (hn : n < 25) :
    (-4 ≤ x.1 ∧ x.1 ≤ 4) ∧ (-4 ≤ x.2.1 ∧ x.2.1 ≤ 4) ∧ (-4 ≤ x.2.2 ∧ x.2.2 ≤ 4) := by
  unfold norm3 at h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2]

theorem mem_box3 {a : ℤ} : a ∈ box3 ↔ -4 ≤ a ∧ a ≤ 4 := by
  simp only [box3, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- ym_gap's shell is the shell of the lattice, for `n < 25`. -/
theorem mem_fccShell_iff {x : V3} {n : ℤ} (hn : n < 25) :
    x ∈ fccShell n ↔ (x.1 + x.2.1 + x.2.2) % 2 = 0 ∧ norm3 x = n := by
  unfold fccShell
  rw [List.mem_filter, decide_eq_true_eq]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨h1, h2, h3⟩ := norm3_bound h.2 hn
  exact List.mem_product.2 ⟨mem_box3.2 h1, List.mem_product.2 ⟨mem_box3.2 h2, mem_box3.2 h3⟩⟩

/-- **The two lists of shells agree**, for `n ≤ 15`. -/
theorem fccShell_eq_D3shell {n : ℤ} (hn : n ≤ 15) (x : V3) : x ∈ fccShell n ↔ x ∈ Thermo47.D3shell n := by
  rw [mem_fccShell_iff (by omega), Thermo47.mem_D3shell n hn, norm3_eq_nrm, Thermo47.ssum, and_comm]

/-- **The plaquette letters of a time slice are the twelve contacts of the close packing.** -/
theorem letters_eq_cuboct (x : V3) : x ∈ fccShell 2 ↔ x ∈ Thermo47.cuboct := by
  rw [fccShell_eq_D3shell (by norm_num), show Thermo47.D3shell 2 = Thermo47.cuboct by decide +kernel]

/-- **Six of the twelve letters are the quark and the antiquark states**: those of coordinate sum `0`. -/
theorem letters_colour (x : V3) : (x ∈ fccShell 2 ∧ x.1 + x.2.1 + x.2.2 = 0) ↔
    ∃ z ∈ RH.ColourGlue.states 1 ∪ RH.ColourGlue.states 2, x = (z.1, z.2, -z.1 - z.2) := by
  rw [show RH.ColourGlue.states 1 ∪ RH.ColourGlue.states 2 = Thermo47.A2shell 1 by decide +kernel]
  simp only [Thermo47.mem_A2shell 1 (by norm_num), mem_fccShell_iff (show (2 : ℤ) < 25 by norm_num), Thermo47.Nhex, norm3]
  constructor
  · rintro ⟨⟨-, h⟩, h0⟩
    have h3 : x.2.2 = -x.1 - x.2.1 := by linarith
    refine ⟨(x.1, x.2.1), ?_, Prod.ext rfl (Prod.ext rfl h3)⟩
    rw [h3] at h
    simp only
    linarith [show x.1 ^ 2 + x.2.1 ^ 2 + (-x.1 - x.2.1) ^ 2 = 2 * (x.1 ^ 2 + x.1 * x.2.1 + x.2.1 ^ 2) by ring]
  · rintro ⟨z, h, rfl⟩
    refine ⟨⟨by simp only; omega, ?_⟩, by simp only; ring⟩
    simp only
    linear_combination 2 * h

/-! ## The orbits of the cube, at every norm -/

/-- Three numbers in order: the largest, the middle, the smallest. -/
def sort3 (a b c : ℕ) : ℕ × ℕ × ℕ := (max a (max b c), a + b + c - max a (max b c) - min a (min b c), min a (min b c))

theorem sort3_swap (a b c : ℕ) : sort3 a b c = sort3 b a c := by
  unfold sort3; rw [max_left_comm, min_left_comm, add_comm a b]

theorem sort3_swap' (a b c : ℕ) : sort3 a b c = sort3 a c b := by
  unfold sort3; rw [max_comm b c, min_comm b c, add_right_comm]

theorem sort3_of_le {a b c : ℕ} (h1 : c ≤ b) (h2 : b ≤ a) : sort3 a b c = (a, b, c) := by
  unfold sort3
  rw [max_eq_left h1, max_eq_left h2, min_eq_right h1, min_eq_right (h1.trans h2)]
  rw [show a + b + c - a - c = b by omega]

/-- The six orders. -/
theorem sort3_cases (a b c : ℕ) :
    (sort3 a b c = (a, b, c) ∧ c ≤ b ∧ b ≤ a) ∨ (sort3 a b c = (a, c, b) ∧ b ≤ c ∧ c ≤ a) ∨
    (sort3 a b c = (b, a, c) ∧ c ≤ a ∧ a ≤ b) ∨ (sort3 a b c = (b, c, a) ∧ a ≤ c ∧ c ≤ b) ∨
    (sort3 a b c = (c, a, b) ∧ b ≤ a ∧ a ≤ c) ∨ (sort3 a b c = (c, b, a) ∧ a ≤ b ∧ b ≤ c) := by
  rcases le_total a b with h | h <;> rcases le_total b c with h' | h'
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [sort3_swap, sort3_swap', sort3_swap, sort3_of_le h h'], h, h'⟩))))
  · rcases le_total a c with h'' | h''
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [sort3_swap, sort3_swap', sort3_of_le h'' h'], h'', h'⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [sort3_swap, sort3_of_le h'' h], h'', h⟩))
  · rcases le_total a c with h'' | h''
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [sort3_swap', sort3_swap, sort3_of_le h h''], h, h''⟩))))
    · exact Or.inr (Or.inl ⟨by rw [sort3_swap', sort3_of_le h' h''], h', h''⟩)
  · exact Or.inl ⟨sort3_of_le h' h, h', h⟩

/-- The absolute values of the coordinates, in order: the largest, the middle, the smallest. -/
def label (x : V3) : ℕ × ℕ × ℕ := sort3 x.1.natAbs x.2.1.natAbs x.2.2.natAbs

theorem mem_cube48 {g : V3 → V3} : g ∈ cube48 ↔ ∃ s1 ∈ [(1 : ℤ), -1], ∃ s2 ∈ [(1 : ℤ), -1], ∃ s3 ∈ [(1 : ℤ), -1], ∃ p ∈ perms3,
    g = fun x => (s1 * (p x).1, s2 * (p x).2.1, s3 * (p x).2.2) := by
  simp only [cube48, signs3, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨s, ⟨s1, h1, s2, h2, s3, h3, rfl⟩, p, hp, rfl⟩
    exact ⟨s1, h1, s2, h2, s3, h3, p, hp, rfl⟩
  · rintro ⟨s1, h1, s2, h2, s3, h3, p, hp, rfl⟩
    exact ⟨_, ⟨s1, h1, s2, h2, s3, h3, rfl⟩, p, hp, rfl⟩

theorem natAbs_sign {s : ℤ} (hs : s ∈ [(1 : ℤ), -1]) (t : ℤ) : (s * t).natAbs = t.natAbs := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> simp

/-- The cube keeps the label. -/
theorem label_cube {g : V3 → V3} (hg : g ∈ cube48) (x : V3) : label (g x) = label x := by
  obtain ⟨s1, h1, s2, h2, s3, h3, p, hp, rfl⟩ := mem_cube48.1 hg
  simp only [label, natAbs_sign h1, natAbs_sign h2, natAbs_sign h3]
  simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact sort3_swap' _ _ _
  · exact sort3_swap _ _ _
  · exact (sort3_swap' _ _ _).trans (sort3_swap _ _ _)
  · exact (sort3_swap _ _ _).trans (sort3_swap' _ _ _)
  · exact (sort3_swap _ _ _).trans ((sort3_swap' _ _ _).trans (sort3_swap _ _ _))

theorem exists_sign {a b : ℤ} (h : a.natAbs = b.natAbs) : ∃ s ∈ [(1 : ℤ), -1], a = s * b := by
  rcases Int.natAbs_eq_natAbs_iff.1 h with h | h
  · exact ⟨1, by simp, by rw [h, one_mul]⟩
  · exact ⟨-1, by simp, by rw [h]; ring⟩

/-- **Two vectors are in one orbit of the cube exactly when their ordered absolute values agree**, at every norm. -/
theorem orbit_iff (x y : V3) : (∃ g ∈ cube48, g x = y) ↔ label x = label y := by
  constructor
  · rintro ⟨g, hg, rfl⟩; exact (label_cube hg x).symm
  · intro h
    have build : ∀ p ∈ perms3, y.1.natAbs = (p x).1.natAbs → y.2.1.natAbs = (p x).2.1.natAbs →
        y.2.2.natAbs = (p x).2.2.natAbs → ∃ g ∈ cube48, g x = y := by
      intro p hp e1 e2 e3
      obtain ⟨s1, h1, k1⟩ := exists_sign e1
      obtain ⟨s2, h2, k2⟩ := exists_sign e2
      obtain ⟨s3, h3, k3⟩ := exists_sign e3
      exact ⟨_, mem_cube48.2 ⟨s1, h1, s2, h2, s3, h3, p, hp, rfl⟩, Prod.ext k1.symm (Prod.ext k2.symm k3.symm)⟩
    have cases6 : ∀ a b c a' b' c' : ℕ, sort3 a b c = sort3 a' b' c' →
        (a' = a ∧ b' = b ∧ c' = c) ∨ (a' = a ∧ b' = c ∧ c' = b) ∨ (a' = b ∧ b' = a ∧ c' = c) ∨
        (a' = b ∧ b' = c ∧ c' = a) ∨ (a' = c ∧ b' = a ∧ c' = b) ∨ (a' = c ∧ b' = b ∧ c' = a) := by
      intro a b c a' b' c' h
      rcases sort3_cases a b c with e | e | e | e | e | e <;> rcases sort3_cases a' b' c' with e' | e' | e' | e' | e' | e' <;>
        (rw [e.1, e'.1] at h
         simp only [Prod.mk.injEq] at h
         obtain ⟨h1, h2, h3⟩ := h
         subst h1 h2 h3
         simp)
    rcases cases6 _ _ _ _ _ _ h with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact build (fun x => x) (by simp [perms3]) a b c
    · exact build (fun x => (x.1, x.2.2, x.2.1)) (by simp [perms3]) a b c
    · exact build (fun x => (x.2.1, x.1, x.2.2)) (by simp [perms3]) a b c
    · exact build (fun x => (x.2.1, x.2.2, x.1)) (by simp [perms3]) a b c
    · exact build (fun x => (x.2.2, x.1, x.2.1)) (by simp [perms3]) a b c
    · exact build (fun x => (x.2.2, x.2.1, x.1)) (by simp [perms3]) a b c

/-- The ordered triples of norm `n`. -/
def triples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).filter fun t =>
    t.2.1 ≤ t.1 ∧ t.2.2 ≤ t.2.1 ∧ t.1 * t.1 + t.2.1 * t.2.1 + t.2.2 * t.2.2 = n

theorem mem_triples {n : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ triples n ↔ t.2.1 ≤ t.1 ∧ t.2.2 ≤ t.2.1 ∧ t.1 * t.1 + t.2.1 * t.2.1 + t.2.2 * t.2.2 = n := by
  unfold triples
  rw [mem_filter, mem_product, mem_product, mem_range, mem_range, mem_range]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨h1, h2, h3⟩ := h
  have := Nat.le_mul_self t.1
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem label_spec (x : V3) : (label x).2.1 ≤ (label x).1 ∧ (label x).2.2 ≤ (label x).2.1 ∧
    (((label x).1 * (label x).1 + (label x).2.1 * (label x).2.1 + (label x).2.2 * (label x).2.2 : ℕ) : ℤ) = norm3 x := by
  have hs : (((x.1.natAbs * x.1.natAbs + x.2.1.natAbs * x.2.1.natAbs + x.2.2.natAbs * x.2.2.natAbs : ℕ)) : ℤ) = norm3 x := by
    rw [Nat.cast_add, Nat.cast_add, Int.natAbs_mul_self, Int.natAbs_mul_self, Int.natAbs_mul_self, norm3]; ring
  rw [← hs, label]
  rcases sort3_cases x.1.natAbs x.2.1.natAbs x.2.2.natAbs with e | e | e | e | e | e <;> rw [e.1] <;>
    exact ⟨e.2.2, e.2.1, by push_cast; ring⟩

/-- **The labels on the shell of an even norm are all the ordered triples of that norm.** -/
theorem orbit_labels {n : ℕ} (hn : n % 2 = 0) :
    label '' {x : V3 | (x.1 + x.2.1 + x.2.2) % 2 = 0 ∧ norm3 x = n} = triples n := by
  ext t
  rw [Set.mem_image, mem_coe, mem_triples]
  constructor
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩
    obtain ⟨h1, h2, h3⟩ := label_spec x
    exact ⟨h1, h2, by rw [hx] at h3; exact_mod_cast h3⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨a, b, c⟩ := t
    simp only at h1 h2 h3
    refine ⟨((a : ℤ), (b : ℤ), (c : ℤ)), ⟨?_, ?_⟩, ?_⟩
    · have ha := Nat.mul_mod a a 2
      have hb := Nat.mul_mod b b 2
      have hc := Nat.mul_mod c c 2
      have ha' : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb' : b % 2 = 0 ∨ b % 2 = 1 := by omega
      have hc' : c % 2 = 0 ∨ c % 2 = 1 := by omega
      simp only
      rcases ha' with e1 | e1 <;> rcases hb' with e2 | e2 <;> rcases hc' with e3 | e3 <;>
        simp only [e1, e2, e3] at ha hb hc <;> omega
    · simp only [norm3]
      have : ((a * a + b * b + c * c : ℕ) : ℤ) = n := by rw [h3]
      push_cast at this; linarith
    · simp only [label, Int.natAbs_natCast]; exact sort3_of_le h2 h1

theorem fccOrbitCount_eq_triples {n : ℕ} (hn : n % 2 = 0) : fccOrbitCount n = (triples n).card := by
  have h1 : fccOrbitCount n = ∑ a ∈ range (n + 1), ∑ b ∈ range (a + 1),
      ((range (b + 1)).filter fun c => a * a + b * b + c * c = n).card := by
    unfold fccOrbitCount
    rw [if_pos hn, List.length_flatMap]
    simp only [List.length_flatMap]
    rfl
  rw [h1]
  simp only [← card_sigma]
  refine card_bij (fun t _ => (t.1, t.2.1, t.2.2)) (fun t ht => ?_) (fun t _ u _ e => ?_) fun t ht => ?_
  · simp only [mem_sigma, mem_range, mem_filter] at ht
    exact mem_triples.2 ⟨by simp only; omega, by simp only; omega, ht.2.2.2⟩
  · obtain ⟨a, b, c⟩ := t
    obtain ⟨a', b', c'⟩ := u
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    rfl
  · obtain ⟨h1, h2, h3⟩ := mem_triples.1 ht
    refine ⟨⟨t.1, t.2.1, t.2.2⟩, ?_, rfl⟩
    simp only [mem_sigma, mem_range, mem_filter]
    have := Nat.le_mul_self t.1
    exact ⟨by nlinarith, by omega, by omega, h3⟩

/-- **`fccOrbitCount n` is the number of orbits of the cube on the shell of norm `n` of the face-centred cubic lattice**, for every
`n`: the orbits are the values of `label` (`orbit_iff`). -/
theorem fccOrbitCount_eq (n : ℕ) :
    fccOrbitCount n = (label '' {x : V3 | (x.1 + x.2.1 + x.2.2) % 2 = 0 ∧ norm3 x = n}).ncard := by
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · rw [orbit_labels hn, Set.ncard_coe_finset, fccOrbitCount_eq_triples hn]
  · have he : {x : V3 | (x.1 + x.2.1 + x.2.2) % 2 = 0 ∧ norm3 x = n} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨h1, h2⟩ := hx
      unfold norm3 at h2
      have e : ∀ t : ℤ, t ^ 2 % 2 = t % 2 := fun t => by
        rcases Int.emod_two_eq_zero_or_one t with h | h <;> simp [pow_two, Int.mul_emod, h]
      have e1 := e x.1; have e2 := e x.2.1; have e3 := e x.2.2
      omega
    rw [he, Set.image_empty, Set.ncard_empty, fccOrbitCount, if_neg (by omega)]

end RH.TwinObjects

#print axioms RH.TwinObjects.norm3_eq_nrm
#print axioms RH.TwinObjects.fccShell_eq_D3shell
#print axioms RH.TwinObjects.letters_eq_cuboct
#print axioms RH.TwinObjects.letters_colour
#print axioms RH.TwinObjects.orbit_iff
#print axioms RH.TwinObjects.orbit_labels
#print axioms RH.TwinObjects.fccOrbitCount_eq
