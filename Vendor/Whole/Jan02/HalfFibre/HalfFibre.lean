import Vendor.Whole.Dec26.GrassmannCluster.SurfaceMap
import Vendor.Whole.Dec24.PlaneJoins.TriangleStar

/-!
# Half a fibre: the lattice of the surface and the lattice of the star

Tom, 2027-01-02: "KEEP THINKING", then "Write it".

The tree has two lattices of rank ten and signature `(1, 9)`. `SurfaceMap` has that of the plane blown up at nine points, `I_{1,9}`: it is
odd, its section `O` has square `−1`. The Hodge model `latB`, the `(2, 3, 7)` star and the M-theory walls have `U ⊕ E₈` up to sign: it is
even. They are not the same lattice (`not_same_lattice`). They differ by half a fibre:

  `evenF D E = D · E + (D · F)(E · F)`,

the surface's form on `D + ½(D · F) F` (`half_fibre`). `F = −K`, so this is a shift by half the canonical class, which the surface does not
have (`no_half_fibre`).

* **`star_class`**, **`evenF_latB`**, **`walls_class`**: with this form the classes of the surface are the Hodge model, the star and the walls.
  `cls` carries the coordinates of `U ⊕ E₈` to classes, one to one and onto (`cls_coord`, `cls_injective`).
* **`section_iff_null`**: a class that meets the fibre once has square `−1` exactly when it is a null vector of the even form.
* **`sections_equiv`**: the sections are the points of `E₈`. **`sections_meet`**: two of them meet `½|v − w|² − 1` times, so never a
  negative number of times (`sections_meet_nonneg`). **`sections_off_O`**: 240 of them do not meet `O`.
* `rr_centred`: `D² − D · K`, the number in Riemann–Roch, is the square of `D − ½K`: on classes centred there it has no linear term.

"Section" is here a class `P` with `P² = −1`, `P · F = 1`. That each is a curve needs Riemann–Roch and a surface whose fibres are all
irreducible; neither is here. Standard: Shioda's Mordell–Weil lattices, Conway and Sloane on `II_{n,1}`. New in the tree is the join.
-/

set_option autoImplicit false

namespace RH.HalfFibre

open Matrix RH.GrassmannCluster RH.E8Hodge

/-! ## The form -/

/-- The surface's form plus the product of the degrees on the fibre. -/
def evenF (D E : Fin 10 → ℤ) : ℤ := nsF D E + nsF D Fcl * nsF E Fcl

theorem nsF_eq (D E : Fin 10 → ℤ) : nsF D E = D 0 * E 0 - (D 1 * E 1 + D 2 * E 2 + D 3 * E 3 + D 4 * E 4 + D 5 * E 5 +
    D 6 * E 6 + D 7 * E 7 + D 8 * E 8 + D 9 * E 9) := by
  simp [nsF, I19, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_succ]; ring

theorem nsF_F (D : Fin 10 → ℤ) : nsF D Fcl = 3 * D 0 + (D 1 + D 2 + D 3 + D 4 + D 5 + D 6 + D 7 + D 8 + D 9) := by
  rw [nsF_eq]; simp [Fcl]; ring

theorem nsF_O (D : Fin 10 → ℤ) : nsF D Ocl = -D 9 := by
  rw [nsF_eq]; simp [Ocl]

/-- **Half a fibre**: the even form is the surface's form on `D + ½(D · F) F` (here doubled on both sides). -/
theorem half_fibre (D E : Fin 10 → ℤ) :
    nsF (fun i => 2 * D i + nsF D Fcl * Fcl i) (fun i => 2 * E i + nsF E Fcl * Fcl i) = 4 * evenF D E := by
  rw [evenF, nsF_eq, nsF_eq D E, nsF_F, nsF_F]; simp [Fcl]; ring

/-- **The surface has no half fibre**: `F = −K` is not twice a class. -/
theorem no_half_fibre : ¬∃ T : Fin 10 → ℤ, ∀ i, 2 * T i = Fcl i := by
  rintro ⟨T, h⟩; have := h 0; simp [Fcl] at this; omega

/-- **The form is even.** -/
theorem evenF_even (D : Fin 10 → ℤ) : Even (evenF D D) := by
  have h : ∀ x : ℤ, ∃ k, x ^ 2 = x + 2 * k := fun x => by
    obtain ⟨k, hk⟩ := Int.even_mul_succ_self x
    exact ⟨k - x, by linear_combination hk⟩
  rw [evenF, nsF_eq, nsF_F]
  obtain ⟨k0, h0⟩ := h (D 0); obtain ⟨k1, h1⟩ := h (D 1); obtain ⟨k2, h2⟩ := h (D 2); obtain ⟨k3, h3⟩ := h (D 3)
  obtain ⟨k4, h4⟩ := h (D 4); obtain ⟨k5, h5⟩ := h (D 5); obtain ⟨k6, h6⟩ := h (D 6); obtain ⟨k7, h7⟩ := h (D 7)
  obtain ⟨k8, h8⟩ := h (D 8); obtain ⟨k9, h9⟩ := h (D 9)
  obtain ⟨k, hk⟩ := h (3 * D 0 + (D 1 + D 2 + D 3 + D 4 + D 5 + D 6 + D 7 + D 8 + D 9))
  refine ⟨k0 + 2 * D 0 - (k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9) + k, ?_⟩
  linear_combination h0 - h1 - h2 - h3 - h4 - h5 - h6 - h7 - h8 - h9 + hk

/-- **The two lattices are not the same**: no map onto the classes carries the even form to the surface's, for `O² = −1` is odd. -/
theorem not_same_lattice : ¬∃ φ : (Fin 10 → ℤ) → (Fin 10 → ℤ), Function.Surjective φ ∧
    ∀ D, nsF (φ D) (φ D) = evenF D D := by
  rintro ⟨φ, hs, h⟩
  obtain ⟨D, hD⟩ := hs Ocl
  have h1 := evenF_even D
  rw [← h D, hD, fibre_section.2.1] at h1
  exact absurd h1 (by decide)

/-- **Riemann–Roch's number is a square**: `D² − D · K = (D − ½K)²` with `K = −F` (here four times). -/
theorem rr_centred (D : Fin 10 → ℤ) :
    nsF (fun i => 2 * D i + Fcl i) (fun i => 2 * D i + Fcl i) = 4 * (nsF D D + nsF D Fcl) := by
  rw [nsF_eq, nsF_eq D D, nsF_F]; simp [Fcl]; ring

/-! ## The classes are the Hodge model, the star and the walls -/

/-- The class with coordinates `u` in `U ⊕ E₈`: `u₀ O + u₁ F` and the frame. -/
def cls (u : Idx → ℤ) : Fin 10 → ℤ := fun r =>
  u (Sum.inl 0) * Ocl r + u (Sum.inl 1) * Fcl r + ∑ i, u (Sum.inr i) * frameB (σE i) r

/-- The coordinates of a class: two intersection numbers and the frame part. -/
def coord (D : Fin 10 → ℤ) : Idx → ℤ :=
  Sum.elim ![nsF D Fcl, nsF D Ocl + nsF D Fcl] fun i => (Mbinv *ᵥ D) (Fin.castLE (by norm_num) (σE i))

theorem cls_val (u : Idx → ℤ) : cls u = ![3 * u (Sum.inl 1) + u (Sum.inr 1),
    -u (Sum.inl 1) + u (Sum.inr 0) - u (Sum.inr 1), -u (Sum.inl 1) - u (Sum.inr 0) - u (Sum.inr 1) + u (Sum.inr 2),
    -u (Sum.inl 1) - u (Sum.inr 1) - u (Sum.inr 2) + u (Sum.inr 3), -u (Sum.inl 1) - u (Sum.inr 3) + u (Sum.inr 4),
    -u (Sum.inl 1) - u (Sum.inr 4) + u (Sum.inr 5), -u (Sum.inl 1) - u (Sum.inr 5) + u (Sum.inr 6),
    -u (Sum.inl 1) - u (Sum.inr 6) + u (Sum.inr 7), -u (Sum.inl 1) - u (Sum.inr 7), -u (Sum.inl 1) + u (Sum.inl 0)] := by
  funext r
  fin_cases r <;> simp [cls, Fin.sum_univ_succ, Ocl, Fcl, frameB, σE] <;> ring

theorem cls_coord (D : Fin 10 → ℤ) : cls (coord D) = D := by
  rw [cls_val]
  funext r
  fin_cases r <;> simp [coord, nsF_F, nsF_O, Mbinv, σE, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem cls_injective : Function.Injective cls := by
  intro u v h
  rw [cls_val, cls_val] at h
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
  have h4 := congrFun h 4; have h5 := congrFun h 5; have h6 := congrFun h 6; have h7 := congrFun h 7
  have h8 := congrFun h 8; have h9 := congrFun h 9
  simp at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  funext i
  rcases i with i | i <;> fin_cases i <;> simp <;> omega

theorem cls_F (u : Idx → ℤ) : nsF (cls u) Fcl = u (Sum.inl 0) := by
  rw [nsF_F, cls_val]; simp; ring

theorem cls_O (u : Idx → ℤ) : nsF (cls u) Ocl = u (Sum.inl 1) - u (Sum.inl 0) := by
  rw [nsF_O, cls_val]; simp; ring

theorem evenF_cls (u v : Idx → ℤ) : evenF (cls u) (cls v) =
    u (Sum.inl 0) * v (Sum.inl 1) + u (Sum.inl 1) * v (Sum.inl 0) -
      (fun i => u (Sum.inr i)) ⬝ᵥ (CartanMatrix.E₈ *ᵥ fun i => v (Sum.inr i)) := by
  rw [evenF, nsF_eq, nsF_F, nsF_F, cls_val, cls_val]
  simp [dotProduct, mulVec, Fin.sum_univ_succ, CartanMatrix.E₈]
  ring

/-- **The classes with the even form are the Hodge model** `latB = U ⊕ E₈(−1)`. -/
theorem evenF_latB (u v : Idx → ℤ) :
    ((evenF (cls u) (cls v) : ℤ) : ℝ) = latB (fun i => (u i : ℝ)) (fun i => (v i : ℝ)) := by
  rw [evenF_cls, latB_apply]
  simp [dotProduct, mulVec, C8]

/-- **The `(2, 3, 7)` star on the surface**: its form is minus `D² + (D · F)²`. -/
theorem star_class (u : Idx → ℤ) :
    YangMills.TriangleLattice.e10Form (YangMills.TriangleLattice.toStar fun i => (u i : ℝ)) =
      -((nsF (cls u) (cls u) + nsF (cls u) Fcl ^ 2 : ℤ) : ℝ) := by
  rw [YangMills.TriangleLattice.e10_hodge, ← evenF_latB, evenF, sq]

/-- Coordinates from a point of the plane and a point of `E₈`. -/
def pt (a b : ℤ) (w : Fin 8 → ℤ) : Idx → ℤ := Sum.elim ![a, b] w

/-- **The M-theory walls on the surface**: their pairing is minus the even form of the classes. -/
theorem walls_class (w w' : Fin 8 → ℤ) (a b a' b' : ℤ) :
    RH.WallLattice.pair (RH.PlaneJoins.wallMap (fun i => (w i : ℚ), (a : ℚ), (b : ℚ)))
        (RH.PlaneJoins.wallMap (fun i => (w' i : ℚ), (a' : ℚ), (b' : ℚ))) =
      -((evenF (cls (pt a (-b) w)) (cls (pt a' (-b') w')) : ℤ) : ℚ) := by
  have key : ∀ (x : Fin 8 → ℤ) (c d : ℤ), RH.PlaneJoins.toIdx (fun i => (x i : ℚ), (c : ℚ), (d : ℚ)) =
      fun i => ((pt c (-d) x i : ℤ) : ℝ) := by
    intro x c d
    funext i
    rcases i with i | i
    · fin_cases i <;> simp [RH.PlaneJoins.toIdx, pt]
    · simp [RH.PlaneJoins.toIdx, pt]
  have h := RH.PlaneJoins.wall_latB (fun i => (w i : ℚ), (a : ℚ), (b : ℚ)) (fun i => (w' i : ℚ), (a' : ℚ), (b' : ℚ))
  rw [key, key, ← evenF_latB] at h
  exact_mod_cast h

/-! ## Sections are null vectors, and they are the points of `E₈` -/

/-- The class of a section: square `−1`, and it meets the fibre once. -/
def IsSection (P : Fin 10 → ℤ) : Prop := nsF P P = -1 ∧ nsF P Fcl = 1

theorem O_isSection : IsSection Ocl := by unfold IsSection; decide

/-- **A section is a null vector of the even form**, among the classes that meet the fibre once. -/
theorem section_iff_null {P : Fin 10 → ℤ} (hF : nsF P Fcl = 1) : nsF P P = -1 ↔ evenF P P = 0 := by
  rw [evenF, hF]; constructor <;> intro h <;> linarith

/-- Two sections pair to one more than the number of times they meet. -/
theorem section_pair {P Q : Fin 10 → ℤ} (hP : IsSection P) (hQ : IsSection Q) : evenF P Q = nsF P Q + 1 := by
  rw [evenF, hP.2, hQ.2, one_mul]

/-- The form of `E₈` on integers. -/
def q8 (w : Fin 8 → ℤ) : ℤ := w ⬝ᵥ (CartanMatrix.E₈ *ᵥ w)

theorem q8_half (w : Fin 8 → ℤ) : 2 * (q8 w / 2) = q8 w :=
  Int.two_mul_ediv_two_of_even (e8_even_vendored.2 w)

theorem q8_pos {w : Fin 8 → ℤ} (hw : w ≠ 0) : 0 < q8 w := by
  have hw' : (fun i => (w i : ℝ)) ≠ 0 := fun h => hw (by ext i; simpa using congrFun h i)
  have h := e8_form_pos _ hw'
  have hc : ((q8 w : ℤ) : ℝ) = (fun i => (w i : ℝ)) ⬝ᵥ (C8 *ᵥ fun i => (w i : ℝ)) := by
    simp [q8, dotProduct, mulVec, C8]
  rw [← hc] at h
  exact_mod_cast h

/-- The section at a point of `E₈`. -/
def secOf (w : Fin 8 → ℤ) : Fin 10 → ℤ := cls (pt 1 (q8 w / 2) w)

theorem secOf_isSection (w : Fin 8 → ℤ) : IsSection (secOf w) := by
  have hF : nsF (secOf w) Fcl = 1 := by rw [secOf, cls_F]; rfl
  refine ⟨(section_iff_null hF).2 ?_, hF⟩
  have h := q8_half w
  rw [secOf, evenF_cls]
  change 1 * (q8 w / 2) + (q8 w / 2) * 1 - q8 w = 0
  linarith

theorem secOf_injective : Function.Injective secOf := fun v w h => by
  have := cls_injective h
  funext i
  exact congrFun this (Sum.inr i)

theorem secOf_surjective {P : Fin 10 → ℤ} (hP : IsSection P) : ∃ w, secOf w = P := by
  refine ⟨fun i => coord P (Sum.inr i), ?_⟩
  have h0 : coord P (Sum.inl 0) = 1 := hP.2
  have hn := (section_iff_null hP.2).1 hP.1
  rw [← cls_coord P, evenF_cls, h0] at hn
  change 1 * coord P (Sum.inl 1) + coord P (Sum.inl 1) * 1 - q8 (fun i => coord P (Sum.inr i)) = 0 at hn
  have h2 := q8_half fun i => coord P (Sum.inr i)
  conv_rhs => rw [← cls_coord P]
  rw [secOf]
  congr 1
  funext i
  rcases i with i | i
  · fin_cases i
    · exact h0.symm
    · change q8 (fun i => coord P (Sum.inr i)) / 2 = coord P (Sum.inl 1)
      linarith
  · rfl

/-- **The sections are the points of `E₈`.** -/
noncomputable def sections_equiv : (Fin 8 → ℤ) ≃ {P : Fin 10 → ℤ // IsSection P} :=
  Equiv.ofBijective (fun w => ⟨secOf w, secOf_isSection w⟩)
    ⟨fun _ _ h => secOf_injective (congrArg Subtype.val h), fun ⟨_, hP⟩ => by
      obtain ⟨w, hw⟩ := secOf_surjective hP
      exact ⟨w, Subtype.ext hw⟩⟩

/-- **How often two sections meet**: half the square of their distance in `E₈`, less one. -/
theorem sections_meet (v w : Fin 8 → ℤ) : 2 * (nsF (secOf v) (secOf w) + 1) = q8 (v - w) := by
  rw [← section_pair (secOf_isSection v) (secOf_isSection w), secOf, secOf, evenF_cls]
  have hv := q8_half v
  have hw := q8_half w
  change 2 * (1 * (q8 w / 2) + (q8 v / 2) * 1 - v ⬝ᵥ (CartanMatrix.E₈ *ᵥ w)) = q8 (v - w)
  have h : q8 (v - w) = q8 v + q8 w - 2 * (v ⬝ᵥ (CartanMatrix.E₈ *ᵥ w)) := by
    simp [q8, dotProduct, mulVec, Fin.sum_univ_succ, CartanMatrix.E₈]
    ring
  rw [h]
  linarith

/-- **Two different sections never meet a negative number of times.** -/
theorem sections_meet_nonneg {P Q : Fin 10 → ℤ} (hP : IsSection P) (hQ : IsSection Q) (h : P ≠ Q) : 0 ≤ nsF P Q := by
  obtain ⟨v, rfl⟩ := secOf_surjective hP
  obtain ⟨w, rfl⟩ := secOf_surjective hQ
  have h1 := sections_meet v w
  have h2 := q8_pos (sub_ne_zero.2 fun e => h (congrArg secOf e))
  omega

/-- **240 sections do not meet `O`**: the roots of `E₈`. -/
theorem sections_off_O : {P : Fin 10 → ℤ | IsSection P ∧ nsF P Ocl = 0}.ncard = 240 := by
  have hO : ∀ w, nsF (secOf w) Ocl = q8 w / 2 - 1 := fun w => by rw [secOf, cls_O]; rfl
  have h : {P : Fin 10 → ℤ | IsSection P ∧ nsF P Ocl = 0} =
      secOf '' {w : Fin 8 → ℤ | w ⬝ᵥ (CartanMatrix.E₈ *ᵥ w) = 2} := by
    ext P
    constructor
    · rintro ⟨hP, h0⟩
      obtain ⟨w, rfl⟩ := secOf_surjective hP
      refine ⟨w, ?_, rfl⟩
      have h1 := hO w
      have h2 := q8_half w
      change q8 w = 2
      omega
    · rintro ⟨w, hw, rfl⟩
      refine ⟨secOf_isSection w, ?_⟩
      have h1 := hO w
      have hw' : q8 w = 2 := hw
      omega
  rw [h, Set.ncard_image_of_injective _ secOf_injective]
  exact e8_roots_card_vendored.2

end RH.HalfFibre

#print axioms RH.HalfFibre.half_fibre
#print axioms RH.HalfFibre.not_same_lattice
#print axioms RH.HalfFibre.rr_centred
#print axioms RH.HalfFibre.evenF_latB
#print axioms RH.HalfFibre.star_class
#print axioms RH.HalfFibre.walls_class
#print axioms RH.HalfFibre.sections_equiv
#print axioms RH.HalfFibre.sections_meet
#print axioms RH.HalfFibre.sections_meet_nonneg
#print axioms RH.HalfFibre.sections_off_O
