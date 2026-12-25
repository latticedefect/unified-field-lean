import Vendor.Whole.Dec25.ToricCode.EdgeCode

/-!
# The 4D lattice code is the tensor square of the toric code

`RH.CubeGlue.faceCode R L` is the code of the words on the faces of `(ℤ/L)⁴` that obey the rule at every link.
`RH.ToricCode.edgeCode R L` is the code of the words on the edges of `(ℤ/L)²` that obey the rule at every site. Write a
site of the 4D lattice as a pair of sites of the 2D lattice, its first two coordinates and its last two (`join`). Then a
face of the 4D lattice is one of three kinds: a face of the first lattice at a site of the second (the pair `p01`), an edge
of the first times an edge of the second (the four pairs `mixed μ ν`), or a site of the first at a face of the second
(`p23`): `1 + 4 + 1 = 6` pairs of directions. A link is an edge of one lattice at a site of the other.

* **`rule_first`**, **`rule_second`**: for every word on the faces, the rule of `RH.CubeGlue` at a link is the tensor
  differential of the two 2D maps of `EdgeCode`: at an edge of the first lattice and a site of the second it is `bdy₂` of
  the face-and-site part in the first variable plus `bdy₁` of the edge-and-edge part in the second; at a site of the
  first and an edge of the second it is minus `bdy₁` of the edge-and-edge part in the first variable plus `bdy₂` of the
  site-and-face part in the second. So `faceCode` is the kernel of `∂ ⊗ 1 ± 1 ⊗ ∂`.
* `cross c c'`: the product of two words on the edges, on the edge-times-edge faces. `rule_cross_first`,
  `rule_cross_second`: its rule is `c ⊗ ∂c'` and `−∂c ⊗ c'`. **`cross_mem`**: the product of two codewords of the toric code
  is a codeword of the 4D code.
* `crossFP f g`, `crossPF g f`: a word on the faces of one lattice times a word on the sites of the other.
  `crossFP_mem`, `crossPF_mem`: a codeword when the word on the faces has no boundary.

Why it is here: it is the join between the tree's 4D lattice code (`Vendor/Whole/Dec23/CubeGlue/LatticeCode.lean`: `rule`,
`rule_eq`, `alt`, `mem_faceCode`, used by name) and the 2D code of H. Zhou's lecture *Toric and Surface Codes in Space and
Time* (MIT 6.S980 Lecture 5, 2026-09-24). The six classes and the distance in this form are in
`Vendor.Whole.Dec25.ToricCode.TensorPlanes`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open StatementsV3 RH.CubeGlue

variable {R : Type} [CommRing R] {L : ℕ}

/-! ## A site of the 4D lattice is a pair of sites of the 2D lattice -/

/-- The site of `(ℤ/L)⁴` with first two coordinates `u` and last two `w`. -/
def join (u w : Site L) : LatticeSite L := ![u.1, u.2, w.1, w.2]

/-- The first two coordinates of a site of `(ℤ/L)⁴`. -/
def fst4 (x : LatticeSite L) : Site L := (x 0, x 1)

/-- The last two coordinates of a site of `(ℤ/L)⁴`. -/
def snd4 (x : LatticeSite L) : Site L := (x 2, x 3)

theorem join_fst_snd (x : LatticeSite L) : join (fst4 x) (snd4 x) = x := by
  funext i; fin_cases i <;> rfl

@[simp] theorem fst4_join (u w : Site L) : fst4 (join u w) = u := rfl

@[simp] theorem snd4_join (u w : Site L) : snd4 (join u w) = w := rfl

theorem back_join_zero (a b : ZMod L) (w : Site L) : back (join (a, b) w) 0 = join (a - 1, b) w := by
  funext i; fin_cases i <;> simp [back, join]

theorem back_join_one (a b : ZMod L) (w : Site L) : back (join (a, b) w) 1 = join (a, b - 1) w := by
  funext i; fin_cases i <;> simp [back, join]

theorem back_join_two (u : Site L) (a b : ZMod L) : back (join u (a, b)) 2 = join u (a - 1, b) := by
  funext i; fin_cases i <;> simp [back, join]

theorem back_join_three (u : Site L) (a b : ZMod L) : back (join u (a, b)) 3 = join u (a, b - 1) := by
  funext i; fin_cases i <;> simp [back, join]

/-- A direction of the first lattice, as a direction of the 4D lattice. -/
def lift1 (μ : Fin 2) : Fin 4 := if μ = 0 then 0 else 1

/-- A direction of the second lattice, as a direction of the 4D lattice. -/
def lift2 (ν : Fin 2) : Fin 4 := if ν = 0 then 2 else 3

/-- The pair of directions of the first lattice: a face of the first lattice at a site of the second. -/
def p01 : Pair := ⟨(0, 1), by decide⟩

/-- The pair of directions of the second lattice: a site of the first lattice at a face of the second. -/
def p23 : Pair := ⟨(2, 3), by decide⟩

/-- A direction of each lattice: an edge of the first lattice times an edge of the second. -/
def mixed (μ ν : Fin 2) : Pair := ⟨(lift1 μ, lift2 ν), by unfold lift1 lift2; split_ifs <;> decide⟩

/-- A direction of the 4D lattice is a direction of the first lattice or of the second. -/
theorem link_cases (ρ : Fin 4) : (∃ μ : Fin 2, ρ = lift1 μ) ∨ ∃ ν : Fin 2, ρ = lift2 ν := by
  revert ρ; decide

/-! ## Products of words -/

/-- A direction of the 4D lattice among the first two, as a direction of the first lattice. -/
def lo (i : Fin 4) : Fin 2 := if i = 0 then 0 else 1

/-- A direction of the 4D lattice among the last two, as a direction of the second lattice. -/
def hi (i : Fin 4) : Fin 2 := if i = 2 then 0 else 1

/-- **The product of two words on the edges**: on the face spanned by an edge of the first lattice and an edge of the
second, the product of the two values; zero on the other faces. -/
def cross (c c' : Edge L → R) : Face L → R := fun p =>
  if p.2.1.1 < 2 ∧ 2 ≤ p.2.1.2 then c (fst4 p.1, lo p.2.1.1) * c' (snd4 p.1, hi p.2.1.2) else 0

theorem cross_mixed (c c' : Edge L → R) (u w : Site L) (μ ν : Fin 2) :
    cross c c' (join u w, mixed μ ν) = c (u, μ) * c' (w, ν) := by
  fin_cases μ <;> fin_cases ν <;> simp [cross, mixed, lift1, lift2, lo, hi]

theorem cross_p01 (c c' : Edge L → R) (x : LatticeSite L) : cross c c' (x, p01) = 0 := by
  simp [cross, p01]

theorem cross_p23 (c c' : Edge L → R) (x : LatticeSite L) : cross c c' (x, p23) = 0 := by
  simp [cross, p23]

/-- A word on the faces of the first lattice times a word on the sites of the second, on the faces of the pair `p01`. -/
def crossFP (f g : Site L → R) : Face L → R := fun p => if p.2 = p01 then f (fst4 p.1) * g (snd4 p.1) else 0

/-- A word on the sites of the first lattice times a word on the faces of the second, on the faces of the pair `p23`. -/
def crossPF (g f : Site L → R) : Face L → R := fun p => if p.2 = p23 then g (fst4 p.1) * f (snd4 p.1) else 0

theorem mixed_ne_p01 (μ ν : Fin 2) : mixed μ ν ≠ p01 := by revert μ ν; decide

theorem mixed_ne_p23 (μ ν : Fin 2) : mixed μ ν ≠ p23 := by revert μ ν; decide

theorem p23_ne_p01 : p23 ≠ p01 := by decide

theorem crossFP_p01 (f g : Site L → R) (u w : Site L) : crossFP f g (join u w, p01) = f u * g w := by
  simp [crossFP]

theorem crossFP_mixed (f g : Site L → R) (x : LatticeSite L) (μ ν : Fin 2) : crossFP f g (x, mixed μ ν) = 0 := by
  simp [crossFP, mixed_ne_p01]

theorem crossFP_p23 (f g : Site L → R) (x : LatticeSite L) : crossFP f g (x, p23) = 0 := by
  simp [crossFP, p23_ne_p01]

theorem crossPF_p23 (g f : Site L → R) (u w : Site L) : crossPF g f (join u w, p23) = g u * f w := by
  simp [crossPF]

theorem crossPF_mixed (g f : Site L → R) (x : LatticeSite L) (μ ν : Fin 2) : crossPF g f (x, mixed μ ν) = 0 := by
  simp [crossPF, mixed_ne_p23]

theorem crossPF_p01 (g f : Site L → R) (x : LatticeSite L) : crossPF g f (x, p01) = 0 := by
  simp [crossPF, p23_ne_p01.symm]

variable [NeZero L]

/-! ## The rule at a link is the tensor differential -/

/-- **The rule at an edge of the first lattice and a site of the second**: the boundary, in the first lattice, of the part
of the word on the faces of the first lattice, plus the rule at the site of the second lattice of the part on the products
of edges. -/
theorem rule_first (C : Face L → R) (u w : Site L) (μ : Fin 2) :
    rule (join u w, lift1 μ) C
      = bdy₂ (fun u' => C (join u' w, p01)) (u, μ) + bdy₁ (fun e' => C (join u e'.1, mixed μ e'.2)) w := by
  obtain ⟨a, b⟩ := u
  obtain ⟨a', b'⟩ := w
  rw [rule_apply, rule_eq, bdy₁_apply]
  fin_cases μ
  · simp [Fin.sum_univ_four, alt, lift1, lift2, mixed, p01, back_join_one, back_join_two, back_join_three, bdy₂_zero]
    ring
  · simp [Fin.sum_univ_four, alt, lift1, lift2, mixed, p01, back_join_zero, back_join_two, back_join_three, bdy₂_one]
    ring

/-- **The rule at a site of the first lattice and an edge of the second**: minus the rule at the site of the first lattice
of the part of the word on the products of edges, plus the boundary, in the second lattice, of the part on the faces of the
second lattice. -/
theorem rule_second (C : Face L → R) (u w : Site L) (ν : Fin 2) :
    rule (join u w, lift2 ν) C
      = -bdy₁ (fun e => C (join e.1 w, mixed e.2 ν)) u + bdy₂ (fun w' => C (join u w', p23)) (w, ν) := by
  obtain ⟨a, b⟩ := u
  obtain ⟨a', b'⟩ := w
  rw [rule_apply, rule_eq, bdy₁_apply]
  fin_cases ν
  · simp [Fin.sum_univ_four, alt, lift1, lift2, mixed, p23, back_join_zero, back_join_one, back_join_three, bdy₂_zero]
    ring
  · simp [Fin.sum_univ_four, alt, lift1, lift2, mixed, p23, back_join_zero, back_join_one, back_join_two, bdy₂_one]
    ring

/-- A word obeys the rule at every link when it does at the edges of the first lattice and at the edges of the second. -/
theorem mem_faceCode_of_rule {C : Face L → R} (h1 : ∀ u w μ, rule (join u w, lift1 μ) C = 0)
    (h2 : ∀ u w ν, rule (join u w, lift2 ν) C = 0) : C ∈ faceCode R L := by
  rw [mem_faceCode]
  rintro ⟨x, ρ⟩
  rw [← rule_apply]
  rcases link_cases ρ with ⟨μ, rfl⟩ | ⟨ν, rfl⟩
  · have := h1 (fst4 x) (snd4 x) μ
    rwa [join_fst_snd] at this
  · have := h2 (fst4 x) (snd4 x) ν
    rwa [join_fst_snd] at this

/-! ## The rule of a product -/

/-- The rule of a product at an edge of the first lattice: the first word there times the rule of the second word. -/
theorem rule_cross_first (c c' : Edge L → R) (u w : Site L) (μ : Fin 2) :
    rule (join u w, lift1 μ) (cross c c') = c (u, μ) * bdy₁ c' w := by
  rw [rule_first]
  simp only [cross_p01, cross_mixed]
  have h1 : (fun _ : Site L => (0 : R)) = 0 := rfl
  have h2 : (fun e' : Edge L => c (u, μ) * c' (e'.1, e'.2)) = c (u, μ) • c' := by funext e'; rfl
  rw [h1, h2, map_zero, map_smul]; simp

/-- The rule of a product at an edge of the second lattice: minus the rule of the first word times the second word there. -/
theorem rule_cross_second (c c' : Edge L → R) (u w : Site L) (ν : Fin 2) :
    rule (join u w, lift2 ν) (cross c c') = -(bdy₁ c u * c' (w, ν)) := by
  rw [rule_second]
  simp only [cross_p23, cross_mixed]
  have h1 : (fun _ : Site L => (0 : R)) = 0 := rfl
  have h2 : (fun e : Edge L => c (e.1, e.2) * c' (w, ν)) = c' (w, ν) • c := by funext e; simp [mul_comm]
  rw [h1, h2, map_zero, map_smul]; simp [mul_comm]

/-- **The product of two codewords of the toric code is a codeword of the 4D lattice code.** -/
theorem cross_mem {c c' : Edge L → R} (hc : c ∈ edgeCode R L) (hc' : c' ∈ edgeCode R L) :
    cross c c' ∈ faceCode R L :=
  mem_faceCode_of_rule (fun u w μ => by rw [rule_cross_first, show bdy₁ c' = 0 from hc']; simp)
    (fun u w ν => by rw [rule_cross_second, show bdy₁ c = 0 from hc]; simp)

theorem rule_crossFP_first (f g : Site L → R) (u w : Site L) (μ : Fin 2) :
    rule (join u w, lift1 μ) (crossFP f g) = bdy₂ f (u, μ) * g w := by
  rw [rule_first]
  simp only [crossFP_p01, crossFP_mixed]
  have h1 : (fun _ : Edge L => (0 : R)) = 0 := rfl
  have h2 : (fun u' : Site L => f u' * g w) = g w • f := by funext u'; simp [mul_comm]
  rw [h1, h2, map_zero, map_smul]; simp [mul_comm]

theorem rule_crossFP_second (f g : Site L → R) (u w : Site L) (ν : Fin 2) :
    rule (join u w, lift2 ν) (crossFP f g) = 0 := by
  rw [rule_second]
  simp only [crossFP_p23, crossFP_mixed]
  have h1 : (fun _ : Edge L => (0 : R)) = 0 := rfl
  have h2 : (fun _ : Site L => (0 : R)) = 0 := rfl
  rw [h1, h2, map_zero, map_zero]; simp

/-- A word on the faces of the first lattice with no boundary, times any word on the sites of the second, is a codeword. -/
theorem crossFP_mem {f : Site L → R} (hf : bdy₂ f = 0) (g : Site L → R) : crossFP f g ∈ faceCode R L :=
  mem_faceCode_of_rule (fun u w μ => by rw [rule_crossFP_first, hf]; simp) (fun u w ν => rule_crossFP_second f g u w ν)

theorem rule_crossPF_first (g f : Site L → R) (u w : Site L) (μ : Fin 2) :
    rule (join u w, lift1 μ) (crossPF g f) = 0 := by
  rw [rule_first]
  simp only [crossPF_p01, crossPF_mixed]
  have h1 : (fun _ : Edge L => (0 : R)) = 0 := rfl
  have h2 : (fun _ : Site L => (0 : R)) = 0 := rfl
  rw [h1, h2, map_zero, map_zero]; simp

theorem rule_crossPF_second (g f : Site L → R) (u w : Site L) (ν : Fin 2) :
    rule (join u w, lift2 ν) (crossPF g f) = g u * bdy₂ f (w, ν) := by
  rw [rule_second]
  simp only [crossPF_p23, crossPF_mixed]
  have h1 : (fun _ : Edge L => (0 : R)) = 0 := rfl
  have h2 : (fun w' : Site L => g u * f w') = g u • f := by funext w'; rfl
  rw [h1, h2, map_zero, map_smul]; simp

/-- Any word on the sites of the first lattice, times a word on the faces of the second with no boundary, is a codeword. -/
theorem crossPF_mem (g : Site L → R) {f : Site L → R} (hf : bdy₂ f = 0) : crossPF g f ∈ faceCode R L :=
  mem_faceCode_of_rule (fun u w μ => rule_crossPF_first g f u w μ) (fun u w ν => by rw [rule_crossPF_second, hf]; simp)

end RH.ToricCode
