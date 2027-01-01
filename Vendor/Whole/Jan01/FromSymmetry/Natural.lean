import Vendor.Whole.Jan01.FromSymmetry.Covariant

/-!
# In four dimensions nothing has to be assumed of how the law depends on the curvature

A law of gravity as a flux: for each direction `a` of the frame, a number for every three directions of space-time. It may read the frame and the curvature there in any way at all, with no linearity, no continuity and no formula. Two things are asked.

* `IsForm Φ`: it is a form. What it says of three directions depends only on the frame and the curvature along those three, and on them it is additive, and changes sign when two are exchanged.
* `TurnsForm Φ M`: it turns with the frame.

What follows.
* **`form_affine`**: it is linear in the curvature, apart from a part that does not read it.
* **`flux_einstein`**: with the turns of special relativity, or any that are enough, it is `α (Ric − ½ R g) + λ g`. The `−½`, which is what makes the load kept, comes from its being a form and is not asked for.

`FluxEmpty.lean` takes this to a space-time (`natural_empty`), and `Bend.lean` gives a law of this kind that reads the curvature (`bend`), so the theorems are about something.

The question, and the use of restriction to fewer directions in place of a formula, are those of `Physics/Cartan` (github.com/emad-ii/physics). There torsion is also allowed; here there is none. The proofs are our own.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FromSymmetry

open Finset Matrix RH.CascadeBoxes RH.GravityLaw RH.GravityLaw.Covariance RH.GravityLaw.Identities
attribute [-instance] Classical.decEq Classical.propDecidable

/-- A direction with four components. -/
abbrev V4 := Fin 4 → ℝ

/-- A law: for each direction of the frame, a number from the frame on three directions `v₀, v₁, v₂` and the curvature on `(v₁, v₂)`, `(v₂, v₀)`, `(v₀, v₁)`. -/
abbrev Flux := Fin 4 → (Fin 3 → V4) → (Fin 3 → Mat 4) → ℝ

/-- The curvature along two directions. -/
def along (Ω : Fin 4 → Fin 4 → Mat 4) (u w : V4) : Mat 4 := ∑ m, ∑ k, (u m * w k) • Ω m k

/-- The curvature along the three pairs of three directions. -/
def pairs (Ω : Fin 4 → Fin 4 → Mat 4) (v : Fin 3 → V4) : Fin 3 → Mat 4 := ![along Ω (v 1) (v 2), along Ω (v 2) (v 0), along Ω (v 0) (v 1)]

/-- **The law is a form.** -/
def IsForm (Φ : Flux) : Prop := ∀ a (e : Fin 4 → V4) (Ω : Fin 4 → Fin 4 → Mat 4), (∀ m k, Ω k m = -Ω m k) → (∀ m k, (Ω m k)ᵀ = -Ω m k) →
  ∃ A : V4 [⋀^Fin 3]→ₗ[ℝ] ℝ, ∀ v : Fin 3 → V4, Φ a (fun i => ∑ m, v i m • e m) (pairs Ω v) = A v

/-- **The law turns with the frame.** -/
def TurnsForm (Φ : Flux) (M : Mat 4) : Prop := ∀ a x (y : Fin 3 → Mat 4), (∀ i, (y i)ᵀ = -y i) → ∑ b, M b a * Φ b (fun i => M *ᵥ x i) (fun i => M * y i * Mᵀ) = Φ a x y

/-! ## A form is linear in the curvature -/

section Form

variable {Φ : Flux} (hF : IsForm Φ)
include hF

/-- The first direction, with what it carries. -/
theorem row0 (a : Fin 4) (p q x1 x2 : V4) {y0 y1 y2 z1 z2 : Mat 4} (h0 : y0ᵀ = -y0) (h1 : y1ᵀ = -y1) (h2 : y2ᵀ = -y2) (k1 : z1ᵀ = -z1) (k2 : z2ᵀ = -z2) (s t : ℝ) :
    Φ a ![s • p + t • q, x1, x2] ![y0, s • y1 + t • z1, s • y2 + t • z2] = s * Φ a ![p, x1, x2] ![y0, y1, y2] + t * Φ a ![q, x1, x2] ![y0, z1, z2] := by
  let e : Fin 4 → V4 := ![p, x1, x2, q]
  let Ω : Fin 4 → Fin 4 → Mat 4 := ![![0, y2, -y1, 0], ![-y2, 0, y0, -z2], ![y1, -y0, 0, z1], ![0, z2, -z1, 0]]
  obtain ⟨A, hA⟩ := hF a e Ω (fun m k => by fin_cases m <;> fin_cases k <;> simp [Ω]) (fun m k => by fin_cases m <;> fin_cases k <;> simp [Ω, h0, h1, h2, k1, k2])
  have val : ∀ u : V4, Φ a ![∑ m, u m • e m, x1, x2] ![y0, ∑ k, u k • Ω 2 k, ∑ m, u m • Ω m 1] = A ![u, ax 1, ax 2] := fun u => by
    rw [← hA]
    congr 1
    · funext i; fin_cases i <;> simp [ax, e]
    · funext i; fin_cases i <;> simp [pairs, along, ax, Ω]
  have v0 := val (ax 0)
  have v3 := val (ax 3)
  have vs := val (s • ax 0 + t • ax 3)
  have lin : A ![s • ax 0 + t • ax 3, ax 1, ax 2] = s * A ![ax 0, ax 1, ax 2] + t * A ![ax 3, ax 1, ax 2] := by
    have := A.map_update_add ![(0 : V4), ax 1, ax 2] 0 (s • ax 0) (t • ax 3)
    have u1 := A.map_update_smul ![(0 : V4), ax 1, ax 2] 0 s (ax 0)
    have u2 := A.map_update_smul ![(0 : V4), ax 1, ax 2] 0 t (ax 3)
    have up : ∀ w : V4, Function.update ![(0 : V4), ax 1, ax 2] 0 w = ![w, ax 1, ax 2] := fun w => by funext i; fin_cases i <;> simp
    rw [u1, u2] at this
    simp only [up, smul_eq_mul] at this
    exact this
  rw [← vs, ← v0, ← v3] at lin
  simpa [Fin.sum_univ_four, ax, e, Ω] using lin

/-- The three directions may be moved round. -/
theorem round (a : Fin 4) (x0 x1 x2 : V4) {y0 y1 y2 : Mat 4} (h0 : y0ᵀ = -y0) (h1 : y1ᵀ = -y1) (h2 : y2ᵀ = -y2) :
    Φ a ![x1, x2, x0] ![y1, y2, y0] = Φ a ![x0, x1, x2] ![y0, y1, y2] := by
  let e : Fin 4 → V4 := ![x0, x1, x2, 0]
  let Ω : Fin 4 → Fin 4 → Mat 4 := ![![0, y2, -y1, 0], ![-y2, 0, y0, 0], ![y1, -y0, 0, 0], ![0, 0, 0, 0]]
  obtain ⟨A, hA⟩ := hF a e Ω (fun m k => by fin_cases m <;> fin_cases k <;> simp [Ω]) (fun m k => by fin_cases m <;> fin_cases k <;> simp [Ω, h0, h1, h2])
  have e1 : Φ a ![x1, x2, x0] ![y1, y2, y0] = A ![ax 1, ax 2, ax 0] := by
    rw [← hA]
    congr 1
    · funext i; fin_cases i <;> simp [ax, e]
    · funext i; fin_cases i <;> simp [pairs, along, ax, Ω]
  have e2 : Φ a ![x0, x1, x2] ![y0, y1, y2] = A ![ax 0, ax 1, ax 2] := by
    rw [← hA]
    congr 1
    · funext i; fin_cases i <;> simp [ax, e]
    · funext i; fin_cases i <;> simp [pairs, along, ax, Ω]
  rw [e1, e2]
  have := A.map_perm ![ax 0, ax 1, ax 2] (finRotate 3)
  rw [show (Equiv.Perm.sign (finRotate 3)) = 1 by decide, one_smul] at this
  rw [← this]; congr 1; funext i; fin_cases i <;> rfl

/-- The part that reads the curvature across one direction. -/
def part (Φ : Flux) (a : Fin 4) (u : V4) (w : Mat 4) : ℝ := Φ a ![u, 0, 0] ![w, 0, 0]

/-- A direction that carries nothing. -/
theorem row0_zero (a : Fin 4) (x1 x2 : V4) {y0 : Mat 4} (h0 : y0ᵀ = -y0) : Φ a ![0, x1, x2] ![y0, 0, 0] = 0 := by
  have h := row0 hF a 0 0 x1 x2 h0 (y1 := 0) (y2 := 0) (z1 := 0) (z2 := 0) (by simp) (by simp) (by simp) (by simp) 0 0
  simpa using h

/-- **A form is a part that does not read the curvature, and a part for each direction.** -/
theorem form_split (a : Fin 4) (x0 x1 x2 : V4) {y0 y1 y2 : Mat 4} (h0 : y0ᵀ = -y0) (h1 : y1ᵀ = -y1) (h2 : y2ᵀ = -y2) :
    Φ a ![x0, x1, x2] ![y0, y1, y2] = Φ a ![x0, x1, x2] 0 + part Φ a x0 y0 + part Φ a x1 y1 + part Φ a x2 y2 := by
  have z : ((0 : Mat 4))ᵀ = -0 := by simp
  -- split the first direction in two
  have R : ∀ (p q x1 x2 : V4) {y0 y1 y2 z1 z2 : Mat 4}, y0ᵀ = -y0 → y1ᵀ = -y1 → y2ᵀ = -y2 → z1ᵀ = -z1 → z2ᵀ = -z2 →
      Φ a ![p + q, x1, x2] ![y0, y1 + z1, y2 + z2] = Φ a ![p, x1, x2] ![y0, y1, y2] + Φ a ![q, x1, x2] ![y0, z1, z2] := fun p q x1 x2 y0 y1 y2 z1 z2 h0 h1 h2 k1 k2 => by
    have := row0 hF a p q x1 x2 h0 h1 h2 k1 k2 1 1
    simpa using this
  have s1 : Φ a ![x0, x1, x2] ![y0, y1, y2] = Φ a ![x0, x1, x2] ![y0, 0, 0] + Φ a ![0, x1, x2] ![y0, y1, y2] := by
    have := R x0 0 x1 x2 h0 z z h1 h2; simpa using this
  have s2 : Φ a ![0, x1, x2] ![y0, y1, y2] = Φ a ![0, x1, x2] ![y0, y1, 0] + Φ a ![0, x1, x2] ![y0, 0, y2] := by
    have := R 0 0 x1 x2 h0 h1 z z h2; simpa using this
  have z3 : (0 : Fin 3 → Mat 4) = ![0, 0, 0] := by funext i; fin_cases i <;> rfl
  -- with nothing on the first direction and one table on a pair
  have c1 : ∀ (x1 x2 : V4) {y0 y1 : Mat 4}, y0ᵀ = -y0 → y1ᵀ = -y1 → Φ a ![0, x1, x2] ![y0, y1, 0] = part Φ a x1 y1 := fun x1 x2 y0 y1 h0 h1 => by
    rw [← round hF a 0 x1 x2 h0 h1 z]
    have t1 : Φ a ![x1, x2, 0] ![y1, 0, y0] = Φ a ![x1, x2, 0] ![y1, 0, 0] + Φ a ![0, x2, 0] ![y1, 0, y0] := by
      have := R x1 0 x2 0 h1 z z z h0; simpa using this
    have t2 : Φ a ![0, x2, 0] ![y1, 0, y0] = 0 := by
      rw [← round hF a 0 x2 0 h1 z h0]
      have r2 : Φ a ![x2, 0, 0] ![0, y0, y1] = Φ a ![x2, 0, 0] ![0, 0, 0] + Φ a ![0, 0, 0] ![0, y0, y1] := by
        have := R x2 0 0 0 z z z h0 h1; simpa using this
      have r3 : Φ a ![0, 0, 0] ![0, y0, y1] = Φ a ![0, 0, 0] ![0, y0, 0] + Φ a ![0, 0, 0] ![0, 0, y1] := by
        have := R 0 0 0 0 z h0 z z h1; simpa using this
      have r4 : Φ a ![0, 0, 0] ![0, y0, 0] = 0 := by rw [← round hF a 0 0 0 z h0 z]; exact row0_zero hF a 0 0 h0
      have r5 : Φ a ![0, 0, 0] ![0, 0, y1] = 0 := by rw [round hF a 0 0 0 h1 z z]; exact row0_zero hF a 0 0 h1
      have r6 : Φ a ![x2, 0, 0] ![0, 0, 0] = 0 := by rw [round hF a 0 x2 0 z z z]; exact row0_zero hF a x2 0 z
      rw [r2, r3, r4, r5, r6]; ring
    rw [t1, t2, add_zero]
    have t3 : Φ a ![x1, x2, 0] ![y1, 0, 0] = Φ a ![x1, 0, 0] ![y1, 0, 0] + Φ a ![x1, x2, 0] ![0, 0, 0] := by
      rw [← round hF a x1 x2 0 h1 z z, ← round hF a x1 0 0 h1 z z, ← round hF a x1 x2 0 z z z]
      have := R 0 x2 0 x1 z z h1 z z; simpa using this
    have t4 : Φ a ![x1, x2, 0] ![0, 0, 0] = 0 := by rw [round hF a 0 x1 x2 z z z]; exact row0_zero hF a x1 x2 z
    rw [t3, t4, add_zero]; rfl
  have c2 : Φ a ![0, x1, x2] ![y0, 0, y2] = part Φ a x2 y2 := by
    rw [← round hF a 0 x1 x2 h0 z h2, ← round hF a x1 x2 0 z h2 h0]
    -- now `![x2, 0, x1]` with `![y2, y0, 0]`
    have t1 : Φ a ![x2, 0, x1] ![y2, y0, 0] = Φ a ![x2, 0, x1] ![y2, 0, 0] + Φ a ![0, 0, x1] ![y2, y0, 0] := by
      have := R x2 0 0 x1 h2 z z h0 z; simpa using this
    have t2 : Φ a ![0, 0, x1] ![y2, y0, 0] = 0 := by
      rw [c1 0 x1 h2 h0]; exact row0_zero hF a 0 0 h0
    have t3 : Φ a ![x2, 0, x1] ![y2, 0, 0] = Φ a ![x2, 0, 0] ![y2, 0, 0] + Φ a ![x2, 0, x1] ![0, 0, 0] := by
      rw [round hF a x1 x2 0 z h2 z, round hF a 0 x2 0 z h2 z, round hF a x1 x2 0 z z z]
      have := R 0 x1 x2 0 z h2 z z z; simpa using this
    have t4 : Φ a ![x2, 0, x1] ![0, 0, 0] = 0 := by rw [← round hF a x2 0 x1 z z z]; exact row0_zero hF a x1 x2 z
    rw [t1, t2, t3, t4, add_zero, add_zero]; rfl
  have c0 : Φ a ![x0, x1, x2] ![y0, 0, 0] = Φ a ![x0, x1, x2] ![0, 0, 0] + part Φ a x0 y0 := by
    have t1 : Φ a ![x0, x1, x2] ![y0, 0, 0] = Φ a ![x0, x1, x2] ![0, 0, 0] + Φ a ![x0, 0, x2] ![y0, 0, 0] := by
      rw [← round hF a x0 x1 x2 h0 z z, ← round hF a x0 x1 x2 z z z, ← round hF a x0 0 x2 h0 z z]
      have := R x1 0 x2 x0 z z z z h0; simpa using this
    have t2 : Φ a ![x0, 0, x2] ![y0, 0, 0] = Φ a ![x0, 0, x2] ![0, 0, 0] + Φ a ![x0, 0, 0] ![y0, 0, 0] := by
      rw [round hF a x2 x0 0 z h0 z, round hF a x2 x0 0 z z z, round hF a 0 x0 0 z h0 z]
      have := R x2 0 x0 0 z z z h0 z; simpa using this
    have t3 : Φ a ![x0, 0, x2] ![0, 0, 0] = 0 := by rw [← round hF a x0 0 x2 z z z]; exact row0_zero hF a x2 x0 z
    rw [t1, t2, t3, zero_add]; rfl
  rw [s1, s2, c0, c1 x1 x2 h0 h1, c2, z3]; ring

/-- Each part is linear in the curvature it reads. -/
theorem part_linear (a : Fin 4) (u : V4) {w w' : Mat 4} (h : wᵀ = -w) (h' : w'ᵀ = -w') (s t : ℝ) : part Φ a u (s • w + t • w') = s * part Φ a u w + t * part Φ a u w' := by
  have z : ((0 : Mat 4))ᵀ = -0 := by simp
  have hc : (s • w + t • w')ᵀ = -(s • w + t • w') := by rw [transpose_add, transpose_smul, transpose_smul, h, h', smul_neg, smul_neg, neg_add]
  simp only [part]
  rw [← round hF a u 0 0 hc z z, ← round hF a u 0 0 h z z, ← round hF a u 0 0 h' z z]
  have := row0 hF a 0 0 0 u z z h z h' s t
  simpa using this

end Form

/-! ## The flux as a table -/

/-- Three directions after one: the volume of the four. -/
def after (w : V4) : V4 [⋀^Fin 3]→ₗ[ℝ] ℝ := (Matrix.detRowAlternating (n := Fin 4) (R := ℝ)).curryLeft w

theorem after_apply (w : V4) (v : Fin 3 → V4) : after w v = Matrix.det (Matrix.of (Matrix.vecCons w v)) := by
  rw [after, AlternatingMap.curryLeft_apply_apply]; rfl

theorem after_sum (c : V4) (f : Fin 4 → V4) (v : Fin 3 → V4) : after (∑ j, c j • f j) v = ∑ j, c j * after (f j) v := by
  let F : V4 →ₗ[ℝ] ℝ :=
    { toFun := fun w => after w v
      map_add' := fun u w => by simp only [after, map_add, AlternatingMap.add_apply]
      map_smul' := fun t u => by simp only [after, map_smul, AlternatingMap.smul_apply, RingHom.id_apply] }
  show F (∑ j, c j • f j) = ∑ j, c j * F (f j)
  simp only [map_sum, map_smul, smul_eq_mul]

theorem expand_vec (u : V4) : u = ∑ j, u j • ax j := by
  funext a; simp [ax]

/-- A form on three directions, written in the axes. -/
theorem expand (A : V4 [⋀^Fin 3]→ₗ[ℝ] ℝ) (c : Fin 3 → V4) : A c = ∑ r : Fin 3 → Fin 4, (∏ i, c i (r i)) * A (fun i => ax (r i)) := by
  conv_lhs => rw [show c = fun i => ∑ j, c i j • ax j from funext fun i => expand_vec (c i)]
  have h := A.toMultilinearMap.map_sum (fun i (j : Fin 4) => c i j • (ax j : V4))
  refine h.trans (sum_congr rfl fun r _ => ?_)
  exact A.toMultilinearMap.map_smul_univ (fun i => c i (r i)) fun i => ax (r i)

/-- The curvature along the axes `j, k`, with its first two indices up. -/
def up (ε : Fin 4 → ℝ) (R : Cu 4) (j k : Fin 4) : Mat 4 := Matrix.of fun b c => ε b * ε c * R b c j k

/-- The curvature along the three pairs of three axes. -/
def cu (ε : Fin 4 → ℝ) (R : Cu 4) (r : Fin 3 → Fin 4) : Fin 3 → Mat 4 := ![up ε R (r 1) (r 2), up ε R (r 2) (r 0), up ε R (r 0) (r 1)]

/-- **The flux of the law as a table**: the entry `a, d` adds the numbers of the three directions other than `d`. -/
def star (ε : Fin 4 → ℝ) (Φ : Flux) (R : Cu 4) : Mat 4 := Matrix.of fun a d => ε d * ∑ r : Fin 3 → Fin 4, after (ax d) (fun i => ax (r i)) * Φ a (fun i => ax (r i)) (cu ε R r)

section Star

variable {ε : Fin 4 → ℝ} {Φ : Flux}

theorem up_anti {R : Cu 4} (h : R ∈ Alg 4) (j k : Fin 4) : (up ε R j k)ᵀ = -up ε R j k := by
  ext b c; simp only [up, transpose_apply, Matrix.of_apply, Matrix.neg_apply]; rw [h.1 b c]; ring

theorem up_swap {R : Cu 4} (h : R ∈ Alg 4) (j k : Fin 4) : up ε R k j = -up ε R j k := by
  ext b c; simp only [up, Matrix.of_apply, Matrix.neg_apply]; rw [h.2.1 b c j k]; ring

theorem three (r : Fin 3 → Fin 4) : (fun i => (ax (r i) : V4)) = ![ax (r 0), ax (r 1), ax (r 2)] := by funext i; fin_cases i <;> rfl

/-- The law on three axes. -/
theorem on_axes (hF : IsForm Φ) (a : Fin 4) {R : Cu 4} (h : R ∈ Alg 4) (r : Fin 3 → Fin 4) : Φ a (fun i => ax (r i)) (cu ε R r) =
    Φ a (fun i => ax (r i)) 0 + part Φ a (ax (r 0)) (up ε R (r 1) (r 2)) + part Φ a (ax (r 1)) (up ε R (r 2) (r 0)) + part Φ a (ax (r 2)) (up ε R (r 0) (r 1)) := by
  rw [three, cu, form_split hF a _ _ _ (up_anti h _ _) (up_anti h _ _) (up_anti h _ _)]

/-- **The law is linear in the curvature**, apart from a part that does not read it. Nothing was assumed of how it depends on it. -/
theorem form_affine (hF : IsForm Φ) (a : Fin 4) (r : Fin 3 → Fin 4) {R S : Cu 4} (hR : R ∈ Alg 4) (hS : S ∈ Alg 4) (s t : ℝ) :
    Φ a (fun i => ax (r i)) (cu ε (s • R + t • S) r) - Φ a (fun i => ax (r i)) 0 = s * (Φ a (fun i => ax (r i)) (cu ε R r) - Φ a (fun i => ax (r i)) 0) + t * (Φ a (fun i => ax (r i)) (cu ε S r) - Φ a (fun i => ax (r i)) 0) := by
  have u : ∀ j k, up ε (s • R + t • S) j k = s • up ε R j k + t • up ε S j k := fun j k => by
    ext b c; simp only [up, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [on_axes hF a (Submodule.add_mem _ (Submodule.smul_mem _ s hR) (Submodule.smul_mem _ t hS)), on_axes hF a hR, on_axes hF a hS]
  simp only [u, part_linear hF a _ (up_anti hR _ _) (up_anti hS _ _)]; ring

/-- The part of the table that reads the curvature. -/
def reads (ε : Fin 4 → ℝ) (hF : IsForm Φ) : Alg 4 →ₗ[ℝ] Mat 4 :=
  IsLinearMap.mk' (fun R => star ε Φ R.1 - star ε Φ 0) (by
    have z : ∀ r, cu ε 0 r = 0 := fun r => by funext i; fin_cases i <;> (ext b c; simp [cu, up])
    have key : ∀ (R : Alg 4) a d, (star ε Φ R.1 - star ε Φ 0) a d = ε d * ∑ r : Fin 3 → Fin 4, after (ax d) (fun i => ax (r i)) * (Φ a (fun i => ax (r i)) (cu ε R.1 r) - Φ a (fun i => ax (r i)) 0) := fun R a d => by
      simp only [star, Matrix.sub_apply, Matrix.of_apply, z, mul_sub, sum_sub_distrib]
    constructor
    · intro R S; ext a d
      rw [Matrix.add_apply, key, key, key, ← mul_add, ← sum_add_distrib]
      congr 1; refine sum_congr rfl fun r _ => ?_
      have := form_affine (ε := ε) hF a r R.2 S.2 1 1
      rw [one_smul, one_smul, one_mul, one_mul] at this
      rw [show (R + S).1 = R.1 + S.1 from rfl, this]; ring
    · intro s R; ext a d
      rw [Matrix.smul_apply, key, key, smul_eq_mul, mul_left_comm s, Finset.mul_sum univ _ s]
      congr 1; refine sum_congr rfl fun r _ => ?_
      have := form_affine (ε := ε) hF a r R.2 R.2 s 0
      rw [zero_smul, add_zero, zero_mul, add_zero] at this
      rw [show (s • R).1 = s • R.1 from rfl, this]; ring)

theorem star_eq (hF : IsForm Φ) (R : Alg 4) : star ε Φ R.1 = reads ε hF R + star ε Φ 0 := (sub_add_cancel _ _).symm

/-! ## Turning the flux -/

/-- **The table turns with the frame** when the flux does. -/
theorem star_turn (hε : ∀ a, ε a * ε a = 1) (hF : IsForm Φ) {M : Mat 4} (hT : Turn ε M) (hd : M.det = 1) (hN : TurnsForm Φ (diagonal ε * Mᵀ * diagonal ε)) (R : Alg 4) :
    star ε Φ (pullT M R.1) = Mᵀ * star ε Φ R.1 * M := by
  obtain ⟨N, hNd⟩ : ∃ N, N = diagonal ε * Mᵀ * diagonal ε := ⟨_, rfl⟩
  rw [← hNd] at hN
  have Ne : ∀ b p, N b p = ε b * M p b * ε p := fun b p => by rw [hNd, mul_diagonal, diagonal_mul, transpose_apply]
  have NM : N * M = 1 := by
    rw [hNd, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, show Mᵀ * diagonal ε * M = diagonal ε from hT, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact hε i
  -- the law at the turned frame
  have inv : ∀ b x (y : Fin 3 → Mat 4), (∀ i, (y i)ᵀ = -y i) → Φ b (fun i => N *ᵥ x i) (fun i => N * y i * Nᵀ) = ∑ a, M a b * Φ a x y := fun b x y hy => by
    have h : ∀ a, Φ a x y = _ := fun a => (hN a x y hy).symm
    simp only [h, mul_sum]
    rw [sum_comm]
    have : ∀ b', ∑ a, M a b * (N b' a * Φ b' (fun i => N *ᵥ x i) (fun i => N * y i * Nᵀ)) = (N * M) b' b * Φ b' (fun i => N *ᵥ x i) (fun i => N * y i * Nᵀ) := fun b' => by
      rw [Matrix.mul_apply, sum_mul]; exact sum_congr rfl fun a _ => by ring
    simp only [this, NM, Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  -- the form for each `a`, with the axes for frame
  have sw := fun m k => up_swap (ε := ε) R.2 m k
  have an := fun m k => up_anti (ε := ε) R.2 m k
  choose A hA using fun a => hF a (fun m => ax m) (up ε R.1) sw an
  have ex : ∀ u : V4, ∑ m, u m • (ax m : V4) = u := fun u => (expand_vec u).symm
  have al : ∀ j k, along (up ε R.1) (ax j) (ax k) = up ε R.1 j k := fun j k => by
    simp only [along, ax, ite_mul, one_mul, zero_mul, ite_smul, zero_smul, one_smul]; simp
  have A1 : ∀ a r, Φ a (fun i => ax (r i)) (cu ε R.1 r) = A a (fun i => ax (r i)) := fun a r => by
    rw [← hA a]; congr 1
    · funext i; exact (ex _).symm
    · simp only [pairs, al]; rfl
  -- the law at the turned curvature
  have A2 : ∀ b r, Φ b (fun i => ax (r i)) (cu ε (pullT M R.1) r) = ∑ a, M a b * A a (fun i => Mᵀ (r i)) := fun b r => by
    have f1 : (fun i => (ax (r i) : V4)) = fun i => N *ᵥ (Mᵀ (r i)) := by
      funext i c
      have := congrFun (congrFun NM c) (r i)
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      show (if r i = c then (1 : ℝ) else 0) = ∑ q, N c q * M q (r i)
      rw [this]; simp only [eq_comm]
    have tu : ∀ j k, up ε (pullT M R.1) j k = N * along (up ε R.1) (Mᵀ j) (Mᵀ k) * Nᵀ := fun j k => by
      ext b c
      have l : ∀ p q, along (up ε R.1) (Mᵀ j) (Mᵀ k) p q = ε p * ε q * ∑ m, ∑ k', M m j * M k' k * R.1 p q m k' := fun p q => by
        simp only [along, Matrix.sum_apply, Matrix.smul_apply, up, Matrix.of_apply, smul_eq_mul, mul_sum, transpose_apply]
        exact sum_congr rfl fun m _ => sum_congr rfl fun k' _ => by ring
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, transpose_apply, Ne, l, sum_mul]
      rw [sum_comm]
      simp only [up, Matrix.of_apply, pullT, mul_sum, sum_mul]
      refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun m _ => sum_congr rfl fun k' _ => ?_
      linear_combination -(ε b * ε c * M p b * M q c * M m j * M k' k * R.1 p q m k') * (ε q ^ 2 * hε p + hε q)
    have f2 : cu ε (pullT M R.1) r = fun i => N * pairs (up ε R.1) (fun i => Mᵀ (r i)) i * Nᵀ := by
      funext i; fin_cases i <;> exact tu _ _
    have anti : ∀ u w, (along (up ε R.1) u w)ᵀ = -along (up ε R.1) u w := fun u w => by
      simp only [along, transpose_sum, transpose_smul, an, smul_neg, sum_neg_distrib]
    rw [f1, f2, inv b _ _ (fun i => by fin_cases i <;> exact anti _ _)]
    refine sum_congr rfl fun a _ => ?_
    rw [← hA a]; congr 2; funext i; exact (ex _).symm
  -- the sum over three axes turns as one axis
  have dual : ∀ (B : V4 [⋀^Fin 3]→ₗ[ℝ] ℝ) d, ∑ r : Fin 3 → Fin 4, after (ax d) (fun i => ax (r i)) * B (fun i => Mᵀ (r i)) = ∑ d', N d d' * ∑ r : Fin 3 → Fin 4, after (ax d') (fun i => ax (r i)) * B (fun i => ax (r i)) := fun B d => by
    have l1 : ∀ r : Fin 3 → Fin 4, B (fun i => Mᵀ (r i)) = ∑ s : Fin 3 → Fin 4, (∏ i, M (s i) (r i)) * B (fun i => ax (s i)) := fun r => expand B _
    have l2 : ∀ s : Fin 3 → Fin 4, ∑ r : Fin 3 → Fin 4, (∏ i, M (s i) (r i)) * after (ax d) (fun i => ax (r i)) = ∑ d', N d d' * after (ax d') (fun i => ax (s i)) := fun s => by
      rw [← expand (after (ax d)) fun i => M (s i), after_apply]
      have m1 : (Matrix.of (Matrix.vecCons (ax d) fun i => M (s i)) : Mat 4) = Matrix.of (Matrix.vecCons (N d) fun i => ax (s i)) * M := by
        ext i j
        refine Fin.cases ?_ (fun i => ?_) i
        · rw [Matrix.mul_apply]
          have := congrFun (congrFun NM d) j
          rw [Matrix.mul_apply, Matrix.one_apply] at this
          exact this.symm
        · rw [Matrix.mul_apply]
          show M (s i) j = ∑ q, ax (s i) q * M q j
          simp [ax]
      rw [m1, det_mul, hd, mul_one, ← after_apply]
      conv_lhs => rw [show N d = ∑ d', N d d' • (ax d' : V4) from expand_vec (N d)]
      exact after_sum _ _ _
    simp only [l1, mul_sum]
    rw [sum_comm]
    calc _ = ∑ s : Fin 3 → Fin 4, (∑ r : Fin 3 → Fin 4, (∏ i, M (s i) (r i)) * after (ax d) (fun i => ax (r i))) * B (fun i => ax (s i)) :=
          sum_congr rfl fun s _ => by rw [sum_mul]; exact sum_congr rfl fun r _ => by ring
      _ = _ := by
          simp only [l2, sum_mul]; rw [sum_comm]
          exact sum_congr rfl fun d' _ => sum_congr rfl fun s _ => by ring
  ext b d
  rw [conj_apply]
  have L : star ε Φ (pullT M R.1) b d = ε d * ∑ a, M a b * ∑ r : Fin 3 → Fin 4, after (ax d) (fun i => ax (r i)) * A a (fun i => Mᵀ (r i)) := by
    simp only [star, Matrix.of_apply, A2, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun r _ => by ring
  rw [L, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [dual]
  simp only [star, Matrix.of_apply, A1, mul_sum]
  refine sum_congr rfl fun d' _ => sum_congr rfl fun r _ => ?_
  rw [Ne]; linear_combination (M a b * M d' d * ε d' * after (ax d') (fun i => ax (r i)) * A a (fun i => ax (r i))) * hε d

/-! ## The one half -/

/-- The plane of `x` and `y` has no flux across itself. -/
theorem reads_own (hF : IsForm Φ) (x y : Fin 4) : reads ε hF (S (ax x) (ax y)) x x = 0 := by
  have z : ∀ r, cu ε 0 r = 0 := fun r => by funext i; fin_cases i <;> (ext b c; simp [cu, up])
  show star ε Φ (S (ax x) (ax y)).1 x x - star ε Φ 0 x x = 0
  rw [sub_eq_zero]
  simp only [star, Matrix.of_apply]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  by_cases h : ∃ i, r i = x
  · obtain ⟨i, hi⟩ := h
    have : after (ax x) (fun i => ax (r i)) = 0 := by
      rw [after_apply]
      refine Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm ?_
      show ax x = ax (r i)
      rw [hi]
    rw [this, zero_mul, zero_mul]
  · push Not at h
    have n0 : ∀ i k, up ε (S (ax x) (ax y)).1 (r i) (r k) = 0 := fun i k => by
      ext b c
      show ε b * ε c * (wd (ax x) (ax y) b c * wd (ax x) (ax y) (r i) (r k)) = 0
      have : wd (ax x) (ax y) (r i) (r k) = 0 := by simp [wd, ax, Ne.symm (h i), Ne.symm (h k)]
      rw [this]; ring
    have : cu ε (S (ax x) (ax y)).1 r = 0 := by funext i; fin_cases i <;> exact n0 _ _
    rw [this, z]

/-- **Einstein's tensor from a flux.** Let a law in four dimensions be a form and turn with the frame, and let nothing else be asked of how it depends on the frame and the curvature. Then it is `α (Ric − ½ R g) + λ g`. -/
theorem flux_einstein (hε : ∀ a, ε a * ε a = 1) {Q : Set (Mat 4)} (hS : Enough ε Q) (hF : IsForm Φ) (hQ : ∀ M ∈ Q, TurnsForm Φ (diagonal ε * Mᵀ * diagonal ε)) :
    ∃ α l : ℝ, ∀ R : Alg 4, star ε Φ R.1 = α • ric ε R.1 + (-(α / 2) * scal ε R.1 + l) • diagonal ε := by
  have k : ∀ M ∈ Q, ∀ R : Alg 4, star ε Φ (pull M R).1 = Mᵀ * star ε Φ R.1 * M := fun M hM R => star_turn hε hF (hS.turn M hM).1 (hS.turn M hM).2 (hQ M hM) R
  have k0 : ∀ M ∈ Q, Mᵀ * star ε Φ 0 * M = star ε Φ 0 := fun M hM => by
    have := k M hM 0; rw [map_zero] at this; exact this.symm
  obtain ⟨l, hl⟩ := one_number (by norm_num) hε hS k0
  obtain ⟨α, β, hE⟩ := two_numbers (by norm_num) hε hS (reads ε hF) fun M hM R => by
    have h := k M hM R
    rw [star_eq hF, star_eq hF R, Matrix.mul_add, Matrix.add_mul, k0 M hM] at h
    exact add_right_cancel h
  have hβ : β = -(α / 2) := by
    have h := reads_own (ε := ε) hF 0 1
    rw [hE] at h
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq] at h
    rw [ric_S (by decide), scal_S (by decide)] at h
    simp only [ax, if_true, if_neg (show ¬(1 : Fin 4) = 0 by decide)] at h
    have h1 := hε 0; have h2 := hε 1
    have : α + 2 * β = 0 := by linear_combination ε 1 * h - (α + 2 * β * ε 0 ^ 2) * h2 - 2 * β * h1
    linarith
  exact ⟨α, l, fun R => by rw [star_eq hF, hE, hl, hβ]; module⟩

end Star

end RH.FromSymmetry
