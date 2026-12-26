import Mathlib

/-!
# The amplitude is the residue of the cosmological wavefunction

Tom, 2026-12-25: "can we pull nima's work the amplituedron and cosmohedron and look at the math and see how it goes on lean",
"so prove it".

In flat space the contribution of a tree diagram to the wavefunction of the universe obeys a recursion
(Arkani-Hamed, Figueiredo, Vazão, "Cosmohedra", arXiv:2412.19881, §2; for one diagram, Arkani-Hamed, Benincasa, Postnikov,
arXiv:1709.02813): one over the total energy, times the sum over the edges of the product of the two pieces left when the edge is cut,
the energy `y` of the edge added to the two sites it joined. Unrolled, it is the sum over the complete nestings of the diagram, the
Matryoshkas that label the vertices of the cosmohedron, of one over the product of the energies of the nested pieces. The paper states
(its §2) that the residue at total energy zero is the flat-space scattering amplitude, and gives no proof there.

**What is here.**
* `Diagram K`: a rooted plane tree with an energy at every site and an energy on every edge, over a field `K`: a single `site x`, or
  `graft y S T`, the tree `T` hung on the root of `S` by an edge of energy `y`. Every tree is one of these; no bound on the valence.
  `energy` is the sum of the site energies, `shift z` adds `z` at the root, `cuts` is the multiset of the pairs of pieces, one pair for
  each edge.
* `psi`: the wavefunction, by the recursion (`psi_graft`).
* `amp`: the product over the edges of the propagators `1/(y² − E²)`, `E` the energy flowing through the edge.
* **`residue_eq_amp`**: at total energy zero the sum over the cuts, the coefficient of `1/E_total`, is `amp`.
  **`residue_tendsto`**: over a normed field, `s · Ψ(shift s G) → amp G` as `s → 0`, `s ≠ 0`: the residue at zero total energy is the
  amplitude. Hypothesis `CutRegular`: no proper nested piece has energy zero, that is, no other pole is hit.
* `two_site`: not vacuous, and the value there.

**How the proof goes.** Remove a leaf. If a leaf of energy `x` hangs on a site by an edge `y`, then
`(x² − y²) Ψ(G) = Ψ(G with the leaf replaced by y) − Ψ(G with the leaf replaced by x)` (`leaf_formula`): the leaf is integrated out and
its site keeps the energy. It follows from the recursion by induction on the number of sites (`key`). At total energy zero only the
second term has the pole, so the leaf comes off as the factor `1/(y² − x²)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PositiveGeometry

/-- A tree diagram: a site with an energy, or a tree hung on the root of another by an edge with an energy. -/
inductive Diagram (K : Type*) : Type _
  | site : K → Diagram K
  | graft : K → Diagram K → Diagram K → Diagram K

namespace Diagram

variable {K : Type*} [Field K]

/-- The number of sites. -/
def size : Diagram K → ℕ
  | site _ => 1
  | graft _ S T => S.size + T.size

/-- The total energy: the sum of the energies of the sites. -/
def energy : Diagram K → K
  | site x => x
  | graft _ S T => S.energy + T.energy

/-- Add an energy at the root. -/
def shift (z : K) : Diagram K → Diagram K
  | site x => site (x + z)
  | graft y S T => graft y (S.shift z) T

/-- The pairs of pieces left when one edge is cut, its energy added to the two sites it joined. The first piece keeps the root. -/
def cuts : Diagram K → Multiset (Diagram K × Diagram K)
  | site _ => 0
  | graft y S T => {(S.shift y, T.shift y)} + (S.cuts.map fun c => (graft y c.1 T, c.2)) +
      (T.cuts.map fun c => (graft y S c.1, c.2))

omit [Field K] in
theorem size_pos : ∀ G : Diagram K, 0 < G.size
  | site _ => Nat.one_pos
  | graft _ S _ => Nat.add_pos_left S.size_pos _

@[simp] theorem size_shift (z : K) : ∀ G : Diagram K, (G.shift z).size = G.size
  | site _ => rfl
  | graft _ S _ => by simp only [shift, size, size_shift z S]

@[simp] theorem energy_shift (z : K) : ∀ G : Diagram K, (G.shift z).energy = G.energy + z
  | site _ => rfl
  | graft _ S _ => by simp only [shift, energy, energy_shift z S]; ring

theorem shift_comm (z w : K) : ∀ G : Diagram K, (G.shift z).shift w = (G.shift w).shift z
  | site x => by simp only [shift, add_right_comm]
  | graft _ S _ => by simp only [shift, shift_comm z w S]

theorem shift_zero : ∀ G : Diagram K, G.shift 0 = G
  | site x => by simp only [shift, add_zero]
  | graft _ S _ => by simp only [shift, shift_zero S]

theorem size_of_mem_cuts {G : Diagram K} : ∀ {c : Diagram K × Diagram K}, c ∈ G.cuts → c.1.size + c.2.size = G.size := by
  induction G with
  | site x => intro c hc; simp [cuts] at hc
  | graft y S T hS hT =>
    intro c hc
    simp only [cuts, Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_map] at hc
    rcases hc with (rfl | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
    · simp [size]
    · have := hS ha
      simp only [size]
      omega
    · have := hT ha
      simp only [size]
      omega

theorem size_fst_lt {G : Diagram K} {c : Diagram K × Diagram K} (hc : c ∈ G.cuts) : c.1.size < G.size := by
  have h1 := size_of_mem_cuts hc
  have h2 := c.2.size_pos
  omega

theorem size_snd_lt {G : Diagram K} {c : Diagram K × Diagram K} (hc : c ∈ G.cuts) : c.2.size < G.size := by
  have h1 := size_of_mem_cuts hc
  have h2 := c.1.size_pos
  omega

/-- **The wavefunction of a tree diagram**: one over the total energy, times the sum over the cuts of the product of the pieces. -/
def psi : Diagram K → K
  | site x => x⁻¹
  | graft y S T => (graft y S T).energy⁻¹ * ((graft y S T).cuts.attach.map fun c => psi c.1.1 * psi c.1.2).sum
  termination_by G => G.size
  decreasing_by
    · exact size_fst_lt c.2
    · exact size_snd_lt c.2

/-- The sum over the cuts. -/
def cutSum (G : Diagram K) : K := (G.cuts.map fun c => psi c.1 * psi c.2).sum

theorem psi_site (x : K) : psi (site x) = x⁻¹ := by rw [psi]

/-- The recursion. -/
theorem psi_graft (y : K) (S T : Diagram K) : psi (graft y S T) = (graft y S T).energy⁻¹ * cutSum (graft y S T) := by
  rw [psi, cutSum]
  congr 2
  exact Multiset.attach_map_val' _ fun c : Diagram K × Diagram K => psi c.1 * psi c.2

/-- One for a single site, zero otherwise. -/
def unit : Diagram K → K
  | site _ => 1
  | graft _ _ _ => 0

/-- The coefficient of one over the total energy: one for a single site, the sum over the cuts otherwise. -/
def res (G : Diagram K) : K := cutSum G + unit G

theorem cutSum_site (x : K) : cutSum (site x) = 0 := by simp [cutSum, cuts]

theorem energy_mul_psi {G : Diagram K} (h : G.energy ≠ 0) : G.energy * psi G = res G := by
  cases G with
  | site x =>
    rw [psi_site, res, cutSum_site, unit, zero_add]
    exact mul_inv_cancel₀ h
  | graft y S T => rw [psi_graft, res, unit, add_zero, mul_inv_cancel_left₀ h]

/-- **The amplitude**: the product over the edges of `1/(y² − E²)`, with `E` the energy below the edge. -/
def amp : Diagram K → K
  | site _ => 1
  | graft y S T => S.amp * T.amp * (y ^ 2 - T.energy ^ 2)⁻¹

theorem amp_shift (z : K) : ∀ G : Diagram K, (G.shift z).amp = G.amp
  | site _ => rfl
  | graft _ S _ => by simp only [shift, amp, amp_shift z S]

theorem unit_shift (z : K) : ∀ G : Diagram K, (G.shift z).unit = G.unit
  | site _ => rfl
  | graft _ _ _ => rfl

theorem cuts_shift (z : K) (G : Diagram K) : (G.shift z).cuts = G.cuts.map fun c => (c.1.shift z, c.2) := by
  induction G with
  | site x => simp [shift, cuts]
  | graft y S T hS hT =>
    simp only [shift, cuts, hS, Multiset.map_add, Multiset.map_map, Multiset.map_singleton, Function.comp_def]
    rw [shift_comm z y S]

/-! ## A place to hang a leaf -/

end Diagram

/-- A diagram with one of its sites marked. -/
inductive Slot (K : Type*) : Type _
  | root : Diagram K → Slot K
  | left : K → Slot K → Diagram K → Slot K
  | right : K → Diagram K → Slot K → Slot K

namespace Slot

open Diagram

variable {K : Type*} [Field K]

/-- Hang a leaf of energy `x` on the marked site by an edge of energy `y`. -/
def plug (x y : K) : Slot K → Diagram K
  | root S => graft y S (site x)
  | left w C T => graft w (C.plug x y) T
  | right w S C => graft w S (C.plug x y)

/-- Add the energy `z` at the marked site. -/
def fill (z : K) : Slot K → Diagram K
  | root S => S.shift z
  | left w C T => graft w (C.fill z) T
  | right w S C => graft w S (C.fill z)

/-- Add an energy at the root. -/
def shift (z : K) : Slot K → Slot K
  | root S => root (S.shift z)
  | left w C T => left w (C.shift z) T
  | right w S C => right w (S.shift z) C

/-- The cuts whose first piece, the one with the root, has the marked site. -/
def up : Slot K → Multiset (Slot K × Diagram K)
  | root S => S.cuts.map fun c => (root c.1, c.2)
  | left w C T => {(C.shift w, T.shift w)} + (C.up.map fun c => (left w c.1 T, c.2)) +
      (T.cuts.map fun c => (left w C c.1, c.2))
  | right w S C => (S.cuts.map fun c => (right w c.1 C, c.2)) + (C.up.map fun c => (right w S c.1, c.2))

/-- The cuts whose second piece has the marked site. -/
def down : Slot K → Multiset (Diagram K × Slot K)
  | root _ => 0
  | left w C T => C.down.map fun c => (graft w c.1 T, c.2)
  | right w S C => {(S.shift w, C.shift w)} + (C.down.map fun c => (graft w S c.1, c.2))

theorem shift_plug (x y w : K) : ∀ C : Slot K, (C.plug x y).shift w = (C.shift w).plug x y
  | root _ => rfl
  | left _ C _ => by simp only [plug, shift, Diagram.shift, shift_plug x y w C]
  | right _ _ _ => rfl

theorem shift_fill (z w : K) : ∀ C : Slot K, (C.fill z).shift w = (C.shift w).fill z
  | root S => Diagram.shift_comm z w S
  | left _ C _ => by simp only [fill, shift, Diagram.shift, shift_fill z w C]
  | right _ _ _ => rfl

/-- **The cuts of a diagram with a leaf**: the leaf's own edge, and the cuts of the rest with the leaf kept. -/
theorem cuts_plug (x y : K) (C : Slot K) : (C.plug x y).cuts =
    {(C.fill y, site (x + y))} + (C.up.map fun c => (c.1.plug x y, c.2)) + (C.down.map fun c => (c.1, c.2.plug x y)) := by
  induction C with
  | root S => simp [plug, fill, up, down, cuts, Diagram.shift, Multiset.map_map, Function.comp_def]
  | left w C T ih =>
    simp only [plug, fill, up, down, cuts, ih, shift_plug, Multiset.map_add, Multiset.map_map, Multiset.map_singleton,
      Function.comp_def]
    abel
  | right w S C ih =>
    simp only [plug, fill, up, down, cuts, ih, shift_plug, Multiset.map_add, Multiset.map_map, Multiset.map_singleton,
      Function.comp_def]
    abel

/-- The cuts of the diagram with an energy in place of the leaf. -/
theorem cuts_fill (z : K) (C : Slot K) : (C.fill z).cuts =
    (C.up.map fun c => (c.1.fill z, c.2)) + (C.down.map fun c => (c.1, c.2.fill z)) := by
  induction C with
  | root S => simp [fill, up, down, cuts_shift, Multiset.map_map, Function.comp_def]
  | left w C T ih =>
    simp only [fill, up, down, cuts, ih, shift_fill, Multiset.map_add, Multiset.map_map, Multiset.map_singleton,
      Function.comp_def]
    abel
  | right w S C ih =>
    simp only [fill, up, down, cuts, ih, shift_fill, Multiset.map_add, Multiset.map_map, Multiset.map_singleton,
      Function.comp_def]
    abel

theorem energy_fill (z : K) : ∀ C : Slot K, (C.fill z).energy = (C.fill 0).energy + z
  | root S => by simp [fill]
  | left w C T => by simp only [fill, energy]; rw [energy_fill z C]; ring
  | right w S C => by simp only [fill, energy]; rw [energy_fill z C]; ring

theorem energy_plug (x y : K) : ∀ C : Slot K, (C.plug x y).energy = (C.fill x).energy
  | root S => by simp [plug, fill, energy]
  | left w C T => by simp only [plug, fill, energy, energy_plug x y C]
  | right w S C => by simp only [plug, fill, energy, energy_plug x y C]

theorem size_plug (x y z : K) : ∀ C : Slot K, (C.plug x y).size = (C.fill z).size + 1
  | root S => by simp [plug, fill, size]
  | left w C T => by simp only [plug, fill, size, size_plug x y z C]; omega
  | right w S C => by simp only [plug, fill, size, size_plug x y z C]; omega

theorem unit_fill (z z' : K) : ∀ C : Slot K, (C.fill z).unit = (C.fill z').unit
  | root S => by simp [fill, unit_shift]
  | left _ _ _ => rfl
  | right _ _ _ => rfl

theorem unit_plug (x y : K) : ∀ C : Slot K, (C.plug x y).unit = 0
  | root _ => rfl
  | left _ _ _ => rfl
  | right _ _ _ => rfl

/-- The leaf's edge is one factor of the amplitude; the rest is the amplitude with the leaf's energy at its site. -/
theorem amp_plug (x y : K) : ∀ C : Slot K, (C.plug x y).amp = (C.fill x).amp * (y ^ 2 - x ^ 2)⁻¹
  | root S => by simp [plug, fill, amp, energy, amp_shift]
  | left w C T => by simp only [plug, fill, amp, amp_plug x y C]; ring
  | right w S C => by simp only [plug, fill, amp, amp_plug x y C, energy_plug x y C]; ring

omit [Field K] in
/-- Every diagram with an edge has a leaf. -/
theorem exists_plug : ∀ G : Diagram K, 1 < G.size → ∃ (C : Slot K) (x y : K), G = C.plug x y
  | site _, h => absurd h (lt_irrefl _)
  | graft y S (site x), _ => ⟨root S, x, y, rfl⟩
  | graft y S (graft w A B), _ => by
    have hA := A.size_pos
    have hB := B.size_pos
    obtain ⟨C, x, z, h⟩ := exists_plug (graft w A B) (by simp only [size]; omega)
    exact ⟨right y S C, x, z, by simp only [plug, ← h]⟩

end Slot

namespace Diagram

variable {K : Type*} [Field K]

/-- No nested piece has energy zero, the diagram itself included. -/
inductive Regular : Diagram K → Prop
  | mk (G : Diagram K) (h : G.energy ≠ 0) (h1 : ∀ c ∈ G.cuts, Regular c.1) (h2 : ∀ c ∈ G.cuts, Regular c.2) : Regular G

/-- No proper nested piece has energy zero. -/
def CutRegular (G : Diagram K) : Prop := ∀ c ∈ G.cuts, Regular c.1 ∧ Regular c.2

theorem Regular.energy_ne {G : Diagram K} : Regular G → G.energy ≠ 0
  | .mk _ h _ _ => h

theorem Regular.cut {G : Diagram K} : Regular G → CutRegular G
  | .mk _ _ h1 h2 => fun c hc => ⟨h1 c hc, h2 c hc⟩

theorem regular_iff {G : Diagram K} : Regular G ↔ G.energy ≠ 0 ∧ CutRegular G :=
  ⟨fun h => ⟨h.energy_ne, h.cut⟩, fun h => .mk G h.1 (fun c hc => (h.2 c hc).1) fun c hc => (h.2 c hc).2⟩

open Slot in
/-- Regularity passes from the diagram with a leaf to the diagram with the leaf's energy at its site. -/
theorem regular_fill (x y : K) : ∀ (n : ℕ) (C : Slot K), (C.plug x y).size ≤ n →
    (CutRegular (C.plug x y) → CutRegular (C.fill x)) ∧ (Regular (C.plug x y) → Regular (C.fill x)) := by
  intro n
  induction n with
  | zero => intro C h; exact absurd (C.plug x y).size_pos (by omega)
  | succ n ih =>
    intro C hn
    have h1 : CutRegular (C.plug x y) → CutRegular (C.fill x) := by
      intro h c hc
      rw [cuts_fill, Multiset.mem_add, Multiset.mem_map, Multiset.mem_map] at hc
      rcases hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · have hm : (a.1.plug x y, a.2) ∈ (C.plug x y).cuts := by
          rw [cuts_plug, Multiset.mem_add, Multiset.mem_add]
          exact Or.inl (Or.inr (Multiset.mem_map_of_mem (fun c => (c.1.plug x y, c.2)) ha))
        have hs := size_fst_lt hm
        exact ⟨(ih a.1 (by simp only at hs; omega)).2 (h _ hm).1, (h _ hm).2⟩
      · have hm : (a.1, a.2.plug x y) ∈ (C.plug x y).cuts := by
          rw [cuts_plug, Multiset.mem_add]
          exact Or.inr (Multiset.mem_map_of_mem (fun c => (c.1, c.2.plug x y)) ha)
        have hs := size_snd_lt hm
        exact ⟨(h _ hm).1, (ih a.2 (by simp only at hs; omega)).2 (h _ hm).2⟩
    refine ⟨h1, fun h => ?_⟩
    rw [regular_iff] at h ⊢
    exact ⟨by rw [← energy_plug x y]; exact h.1, h1 h.2⟩

open Slot in
/-- The sum over the cuts of a diagram with a leaf, given the leaf formula on the pieces. -/
theorem key (x y : K) (C : Slot K) (h : CutRegular (C.plug x y))
    (ih : ∀ C' : Slot K, (C'.plug x y).size < (C.plug x y).size → Regular (C'.plug x y) →
      (x ^ 2 - y ^ 2) * psi (C'.plug x y) = psi (C'.fill y) - psi (C'.fill x)) :
    (x ^ 2 - y ^ 2) * cutSum (C.plug x y) = (x - y) * psi (C.fill y) + cutSum (C.fill y) - cutSum (C.fill x) := by
  have hleaf : (C.fill y, site (x + y)) ∈ (C.plug x y).cuts := by
    rw [cuts_plug, Multiset.mem_add, Multiset.mem_add]
    exact Or.inl (Or.inl (Multiset.mem_singleton_self _))
  have hxy : x + y ≠ 0 := (h _ hleaf).2.energy_ne
  have hup : (x ^ 2 - y ^ 2) * (C.up.map fun c => psi (c.1.plug x y) * psi c.2).sum
      = (C.up.map fun c => psi (c.1.fill y) * psi c.2).sum - (C.up.map fun c => psi (c.1.fill x) * psi c.2).sum := by
    rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_sub]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun a ha => ?_)
    have hm : (a.1.plug x y, a.2) ∈ (C.plug x y).cuts := by
      rw [cuts_plug, Multiset.mem_add, Multiset.mem_add]
      exact Or.inl (Or.inr (Multiset.mem_map_of_mem (fun c => (c.1.plug x y, c.2)) ha))
    linear_combination psi a.2 * ih a.1 (size_fst_lt hm) (h _ hm).1
  have hdown : (x ^ 2 - y ^ 2) * (C.down.map fun c => psi c.1 * psi (c.2.plug x y)).sum
      = (C.down.map fun c => psi c.1 * psi (c.2.fill y)).sum - (C.down.map fun c => psi c.1 * psi (c.2.fill x)).sum := by
    rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_sub]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun a ha => ?_)
    have hm : (a.1, a.2.plug x y) ∈ (C.plug x y).cuts := by
      rw [cuts_plug, Multiset.mem_add]
      exact Or.inr (Multiset.mem_map_of_mem (fun c => (c.1, c.2.plug x y)) ha)
    linear_combination psi a.1 * ih a.2 (size_snd_lt hm) (h _ hm).2
  have e1 : cutSum (C.plug x y) = psi (C.fill y) * (x + y)⁻¹ + (C.up.map fun c => psi (c.1.plug x y) * psi c.2).sum
      + (C.down.map fun c => psi c.1 * psi (c.2.plug x y)).sum := by
    simp only [cutSum, cuts_plug, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
      Multiset.map_map, Function.comp_def, psi_site]
  have e2 : ∀ z : K, cutSum (C.fill z) = (C.up.map fun c => psi (c.1.fill z) * psi c.2).sum
      + (C.down.map fun c => psi c.1 * psi (c.2.fill z)).sum := by
    intro z
    simp only [cutSum, cuts_fill, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def]
  have hinv : (x ^ 2 - y ^ 2) * (psi (C.fill y) * (x + y)⁻¹) = (x - y) * psi (C.fill y) := by
    field_simp
    ring
  rw [e1, e2, e2]
  linear_combination hinv + hup + hdown

open Slot in
/-- **Integrating out a leaf**: `(x² − y²) Ψ(G) = Ψ(G with y in place of the leaf) − Ψ(G with x in place of the leaf)`. -/
theorem leaf_formula (x y : K) : ∀ (n : ℕ) (C : Slot K), (C.plug x y).size ≤ n → Regular (C.plug x y) →
    (x ^ 2 - y ^ 2) * psi (C.plug x y) = psi (C.fill y) - psi (C.fill x) := by
  intro n
  induction n with
  | zero => intro C h _; exact absurd (C.plug x y).size_pos (by omega)
  | succ n ih =>
    intro C hn h
    have hk := key x y C h.cut fun C' hC' hR => ih C' (by omega) hR
    have hleaf : (C.fill y, site (x + y)) ∈ (C.plug x y).cuts := by
      rw [cuts_plug, Multiset.mem_add, Multiset.mem_add]
      exact Or.inl (Or.inl (Multiset.mem_singleton_self _))
    have hE := h.energy_ne
    have hEx : (C.fill x).energy ≠ 0 := by rw [← energy_plug x y]; exact hE
    have hEy : (C.fill y).energy ≠ 0 := (h.cut _ hleaf).1.energy_ne
    have p0 := energy_mul_psi hE
    have px := energy_mul_psi hEx
    have py := energy_mul_psi hEy
    rw [res, unit_plug, add_zero] at p0
    rw [res] at px py
    rw [unit_fill y x] at py
    rw [energy_plug] at p0
    have ex := energy_fill x C
    have ey := energy_fill y C
    apply mul_left_cancel₀ hEx
    rw [ex] at p0 px ⊢
    rw [ey] at py
    linear_combination (x ^ 2 - y ^ 2) * p0 + hk + px - py

open Slot in
/-- **The amplitude is the coefficient of one over the total energy.** If the total energy is zero and no proper nested piece has energy
zero, the sum over the cuts of the diagram is the product of its propagators. -/
theorem residue_eq_amp : ∀ (n : ℕ) (G : Diagram K), G.size ≤ n → G.energy = 0 → CutRegular G → res G = amp G := by
  intro n
  induction n with
  | zero => intro G h _ _; exact absurd G.size_pos (by omega)
  | succ n ih =>
    intro G hn hE hR
    rcases Nat.lt_or_ge 1 G.size with h1 | h1
    · obtain ⟨C, x, y, rfl⟩ := exists_plug G h1
      have hk := key x y C hR fun C' _ hR' => leaf_formula x y _ C' le_rfl hR'
      have hleaf : (C.fill y, site (x + y)) ∈ (C.plug x y).cuts := by
        rw [cuts_plug, Multiset.mem_add, Multiset.mem_add]
        exact Or.inl (Or.inl (Multiset.mem_singleton_self _))
      have hxy : x + y ≠ 0 := (hR _ hleaf).2.energy_ne
      have hEy : (C.fill y).energy ≠ 0 := (hR _ hleaf).1.energy_ne
      rw [energy_plug] at hE
      have hsz := size_plug x y x C
      have hx := ih (C.fill x) (by omega) hE ((regular_fill x y _ C le_rfl).1 hR)
      have py := energy_mul_psi hEy
      have ex := energy_fill x C
      have ey := energy_fill y C
      have hey : (C.fill y).energy = y - x := by rw [ey]; linear_combination ex.symm.trans hE
      rw [hey] at py hEy
      rw [res, unit_fill y x] at py
      rw [res] at hx
      have hd : y ^ 2 - x ^ 2 ≠ 0 := by
        have : y ^ 2 - x ^ 2 = (y - x) * (x + y) := by ring
        rw [this]
        exact mul_ne_zero hEy hxy
      rw [res, unit_plug, add_zero, amp_plug, ← hx, eq_mul_inv_iff_mul_eq₀ hd]
      linear_combination -hk + py
    · cases G with
      | site x => rw [res, cutSum_site, unit, zero_add, amp]
      | graft y S T =>
        have h2 := S.size_pos
        have h3 := T.size_pos
        simp only [size] at h1
        omega

/-! ## The residue as a limit -/

section Limit

variable {𝕜 : Type*} [NormedField 𝕜]

open Filter Topology

/-- Away from its poles the wavefunction is continuous in the energy at the root. -/
theorem continuousAt_psi_shift : ∀ (n : ℕ) (G : Diagram 𝕜), G.size ≤ n → Regular G →
    Tendsto (fun s => psi (G.shift s)) (𝓝 0) (𝓝 (psi G)) := by
  intro n
  induction n with
  | zero => intro G h _; exact absurd G.size_pos (by omega)
  | succ n ih =>
    intro G hn hG
    have hinv : Tendsto (fun s : 𝕜 => (G.energy + s)⁻¹) (𝓝 0) (𝓝 G.energy⁻¹) := by
      have h : Tendsto (fun s : 𝕜 => G.energy + s) (𝓝 0) (𝓝 G.energy) := by
        have h0 : Tendsto (fun s : 𝕜 => G.energy + s) (𝓝 0) (𝓝 (G.energy + 0)) := tendsto_const_nhds.add tendsto_id
        rwa [add_zero] at h0
      exact h.inv₀ hG.energy_ne
    cases G with
    | site x =>
      simp only [shift, psi_site]
      exact hinv
    | graft y S T =>
      have hsum : Tendsto (fun s => ((graft y S T).cuts.map fun c => psi (c.1.shift s) * psi c.2).sum) (𝓝 0)
          (𝓝 ((graft y S T).cuts.map fun c => psi c.1 * psi c.2).sum) := by
        refine tendsto_multiset_sum _ fun c hc => ?_
        have hs := size_fst_lt hc
        exact (ih c.1 (by omega) (hG.cut c hc).1).mul tendsto_const_nhds
      have e : ∀ s, psi ((graft y S T).shift s) = ((graft y S T).energy + s)⁻¹ *
          ((graft y S T).cuts.map fun c => psi (c.1.shift s) * psi c.2).sum := by
        intro s
        rw [← energy_shift, show (graft y S T).shift s = graft y (S.shift s) T from rfl, psi_graft, cutSum,
          show graft y (S.shift s) T = (graft y S T).shift s from rfl, cuts_shift, Multiset.map_map]
        rfl
      simp only [e]
      rw [psi_graft, cutSum]
      exact hinv.mul hsum

/-- **The residue of the wavefunction at zero total energy is the scattering amplitude.** For a diagram of total energy zero, none of whose
proper nested pieces has energy zero, `s · Ψ(shift s G) → amp G` as `s → 0`, where `s` is the total energy of `shift s G`. -/
theorem residue_tendsto (G : Diagram 𝕜) (hE : G.energy = 0) (hR : CutRegular G) :
    Tendsto (fun s => s * psi (G.shift s)) (𝓝[≠] 0) (𝓝 (amp G)) := by
  rw [← residue_eq_amp _ G le_rfl hE hR]
  have hsum : Tendsto (fun s => (G.cuts.map fun c => psi (c.1.shift s) * psi c.2).sum + unit G) (𝓝 0) (𝓝 (res G)) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    exact tendsto_multiset_sum _ fun c hc => (continuousAt_psi_shift _ c.1 le_rfl (hR c hc).1).mul tendsto_const_nhds
  refine (hsum.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have he : (G.shift s).energy = s := by rw [energy_shift, hE, zero_add]
  have h := energy_mul_psi (G := G.shift s) (by rw [he]; exact hs)
  rw [he, res, unit_shift, cutSum, cuts_shift, Multiset.map_map] at h
  exact h.symm

end Limit

/-! ## Not vacuous -/

/-- Two sites of energies `1` and `−1` joined by an edge of energy `2`: total energy zero, the pieces have energies `3` and `1`, and the
amplitude is `1/(2² − 1²) = 1/3`. -/
theorem two_site : (graft (2 : ℝ) (site 1) (site (-1))).energy = 0 ∧ CutRegular (graft (2 : ℝ) (site 1) (site (-1))) ∧
    res (graft (2 : ℝ) (site 1) (site (-1))) = 1 / 3 ∧ amp (graft (2 : ℝ) (site 1) (site (-1))) = 1 / 3 := by
  have hs : ∀ x : ℝ, x ≠ 0 → Regular (site x) := fun x hx => .mk _ hx (by simp [cuts]) (by simp [cuts])
  have hE : (graft (2 : ℝ) (site 1) (site (-1))).energy = 0 := by simp [energy]
  have hR : CutRegular (graft (2 : ℝ) (site 1) (site (-1))) := by
    intro c hc
    simp only [cuts, Multiset.map_zero, add_zero, Multiset.mem_singleton] at hc
    subst hc
    exact ⟨hs _ (by norm_num), hs _ (by norm_num)⟩
  have hA : amp (graft (2 : ℝ) (site 1) (site (-1))) = 1 / 3 := by simp only [amp, energy]; norm_num
  exact ⟨hE, hR, (residue_eq_amp _ _ le_rfl hE hR).trans hA, hA⟩

end Diagram

end RH.PositiveGeometry

#print axioms RH.PositiveGeometry.Diagram.leaf_formula
#print axioms RH.PositiveGeometry.Diagram.residue_eq_amp
#print axioms RH.PositiveGeometry.Diagram.residue_tendsto
#print axioms RH.PositiveGeometry.Diagram.two_site
