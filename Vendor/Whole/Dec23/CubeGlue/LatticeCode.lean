import Vendor.Whole.Dec23.CubeGlue.ColourSum

/-!
# The flux patterns of the 4D lattice are a code

A word gives an element of a ring `R` to each face of the periodic lattice `(ℤ/L)⁴`. The rule at a link: the word, summed over the faces that turn round the
link, is zero. `faceCode R L` is the code of the words that obey the rule at every link.

* **`colour_codeword`**, **`flux_codeword`**: the patterns that contribute to the partition function of the 4D Wilson action are codewords, over `ℤ/N` for the
  lines of colour of `SU(N)` and over `ℤ/2` for the fluxes of `SU(2)`.
* `cubeWord_mem`: the six faces of a cube, read outwards, are a codeword; `cubeWord_weight`: of weight six.
* `planeWord_mem`: so is a plane of faces that wraps round the lattice, one for each of the six pairs of directions.
* `wrap`: the total through the faces of one pair of directions at one place, 't Hooft's flux. It is zero on every cube and tells the six planes apart
  (`wrap_cube`, `wrap_plane`).
* **`codeword_decomp`**: every codeword is a combination of cubes plus its six wrapped fluxes times the six planes. **`faceCode_eq`**: the code is generated
  by the cubes and the six planes, and no combination of the planes other than zero is made of cubes (`planes_free`).

Why it is here: `RH.ColourGlue.colour_conserved` and `RH.CubeGlue.flux_even` say which patterns contribute; this says what all of them are.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CubeGlue

open StatementsV3 RH.ColourGlue

variable {R : Type} [CommRing R] {L : ℕ}

/-! ## Words and the rule -/

/-- One step back in the direction `ν`. -/
def back (x : LatticeSite L) (ν : Fin 4) : LatticeSite L := x - Pi.single ν 1

theorem shift_eq_iff (x y : LatticeSite L) (ν : Fin 4) : latticeShift y ν = x ↔ y = back x ν := by
  unfold latticeShift back; constructor <;> rintro rfl <;> simp

theorem back_self (x : LatticeSite L) (i : Fin 4) : back x i i = x i - 1 := by simp [back]

theorem back_ne (x : LatticeSite L) {i j : Fin 4} (h : i ≠ j) : back x j i = x i := by simp [back, h]

theorem back_shift (x : LatticeSite L) (ν : Fin 4) : back (latticeShift x ν) ν = x := by simp [back, latticeShift]

/-- A word with its sign changed when a face is read the other way round. -/
def alt (c : Face L → R) (x : LatticeSite L) (μ ν : Fin 4) : R :=
  if h : μ < ν then c (x, ⟨(μ, ν), h⟩) else if h : ν < μ then -c (x, ⟨(ν, μ), h⟩) else 0

theorem alt_of_lt (c : Face L → R) (x : LatticeSite L) {μ ν : Fin 4} (h : μ < ν) : alt c x μ ν = c (x, ⟨(μ, ν), h⟩) := dif_pos h

theorem alt_self (c : Face L → R) (x : LatticeSite L) (μ : Fin 4) : alt c x μ μ = 0 := by simp [alt]

theorem alt_swap (c : Face L → R) (x : LatticeSite L) (μ ν : Fin 4) : alt c x ν μ = -alt c x μ ν := by
  unfold alt
  rcases lt_trichotomy μ ν with h | h | h
  · simp [h, h.not_gt]
  · subst h; simp
  · simp [h, h.not_gt]

variable [NeZero L]

/-- The rule at the link `l`: the sum over the faces that turn round it. -/
def rule (l : Link L) : (Face L → R) →ₗ[R] R := ∑ p, (turn p l : R) • LinearMap.proj p

theorem rule_apply (l : Link L) (c : Face L → R) : rule l c = ∑ p, (turn p l : R) * c p := by simp [rule]

/-- **The code of the lattice**: the words that obey the rule at every link. -/
def faceCode (R : Type) [CommRing R] (L : ℕ) [NeZero L] : Submodule R (Face L → R) := ⨅ l : Link L, LinearMap.ker (rule l)

theorem mem_faceCode {c : Face L → R} : c ∈ faceCode R L ↔ ∀ l : Link L, ∑ p, (turn p l : R) * c p = 0 := by
  simp [faceCode, Submodule.mem_iInf, rule_apply]

/-- A sum over the faces, by sites and pairs of directions. -/
theorem sum_face (f : LatticeSite L → Fin 4 → Fin 4 → R) :
    ∑ p : Face L, f p.1 p.2.1.1 p.2.1.2 = ∑ x, (f x 0 1 + f x 0 2 + f x 0 3 + f x 1 2 + f x 1 3 + f x 2 3) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := Finset.sum_subtype (F := inferInstance) (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2) (p := fun p => p.1 < p.2) (by simp)
    fun p => f x p.1 p.2
  rw [← h, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four]
  simp; ring

/-- The rule as a divergence. -/
theorem rule_eq (c : Face L → R) (x : LatticeSite L) (μ : Fin 4) :
    ∑ p, (turn p (x, μ) : R) * c p = ∑ ν, (alt c x μ ν - alt c (back x ν) μ ν) := by
  have h1 : ∀ p : Face L, (turn p (x, μ) : R) * c p = (fun (y : LatticeSite L) (a b : Fin 4) =>
      ((if y = x ∧ a = μ then (1 : R) else 0) + (if y = back x a ∧ b = μ then 1 else 0) - (if y = back x b ∧ a = μ then 1 else 0)
        - if y = x ∧ b = μ then 1 else 0) * alt c y a b) p.1 p.2.1.1 p.2.1.2 := fun p => by
    simp only [turn, Prod.mk.injEq, shift_eq_iff]
    rw [alt_of_lt c p.1 p.2.2]
    push_cast
    rfl
  simp only [h1]
  rw [sum_face (fun (y : LatticeSite L) (a b : Fin 4) =>
      ((if y = x ∧ a = μ then (1 : R) else 0) + (if y = back x a ∧ b = μ then 1 else 0) - (if y = back x b ∧ a = μ then 1 else 0)
        - if y = x ∧ b = μ then 1 else 0) * alt c y a b)]
  simp only [Finset.sum_add_distrib, add_mul, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, ite_and, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Fin.sum_univ_four]
  fin_cases μ <;> simp [alt] <;> ring

theorem mem_faceCode_iff {c : Face L → R} : c ∈ faceCode R L ↔ ∀ x μ, ∑ ν, (alt c x μ ν - alt c (back x ν) μ ν) = 0 := by
  rw [mem_faceCode]
  exact ⟨fun h x μ => by rw [← rule_eq]; exact h (x, μ), fun h l => by rw [show l = (l.1, l.2) from rfl, rule_eq]; exact h l.1 l.2⟩

/-! ## Cubes -/

/-- The word with `1` on one face. -/
def one (p : Face L) : Face L → R := Pi.single p 1

/-- The six faces of the cube at `x` in the directions `μ < ν < ρ`, read outwards. -/
def cubeWord (R : Type) [CommRing R] (x : LatticeSite L) {μ ν ρ : Fin 4} (h : μ < ν) (h' : ν < ρ) : Face L → R :=
  one (latticeShift x ρ, ⟨(μ, ν), h⟩) - one (x, ⟨(μ, ν), h⟩) + one (x, ⟨(μ, ρ), h.trans h'⟩) - one (latticeShift x ν, ⟨(μ, ρ), h.trans h'⟩)
    + one (latticeShift x μ, ⟨(ν, ρ), h'⟩) - one (x, ⟨(ν, ρ), h'⟩)

/-- The words made of cubes. -/
def cubes (R : Type) [CommRing R] (L : ℕ) [NeZero L] : Submodule R (Face L → R) :=
  Submodule.span R {w | ∃ (x : LatticeSite L) (μ ν ρ : Fin 4) (h : μ < ν) (h' : ν < ρ), w = cubeWord R x h h'}

theorem sum_turn_one (l : Link L) (p : Face L) : ∑ q, (turn q l : R) * one p q = turn p l := by
  simp [one, Pi.single_apply]

/-- **The six faces of a cube are a codeword.** -/
theorem cubeWord_mem (x : LatticeSite L) {μ ν ρ : Fin 4} (h : μ < ν) (h' : ν < ρ) : cubeWord R x h h' ∈ faceCode R L := by
  rw [mem_faceCode]
  intro l
  simp only [cubeWord, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_turn_one]
  simp only [turn]
  rw [shift_comm x ρ μ, shift_comm x ρ ν, shift_comm x ν μ]
  push_cast; ring

theorem cubes_le : cubes R L ≤ faceCode R L := Submodule.span_le.2 (by rintro _ ⟨x, μ, ν, ρ, h, h', rfl⟩; exact cubeWord_mem x h h')

/-! ## Sliding along one direction -/

theorem val_sub_one {j : ZMod L} (h : j ≠ 0) : (j - 1).val + 1 = j.val := by
  have hL : L ≠ 1 := fun e => h (by subst e; exact Subsingleton.elim _ _)
  haveI : Fact (1 < L) := ⟨by have := NeZero.pos L; omega⟩
  have h1 : 1 ≤ j.val := Nat.one_le_iff_ne_zero.2 ((ZMod.val_ne_zero j).2 h)
  rw [ZMod.val_sub (by rwa [ZMod.val_one]), ZMod.val_one]; omega

theorem val_neg_one : (-1 : ZMod L).val + 1 = L := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  subst hn
  rw [ZMod.val_neg_one]

theorem val_add_one {k : ZMod L} (h : k ≠ -1) : (k + 1).val = k.val + 1 := by
  have := val_sub_one (j := k + 1) fun e => h (eq_neg_of_add_eq_zero_left e)
  rw [add_sub_cancel_right] at this; omega

omit [NeZero L] in
theorem update_back (x : LatticeSite L) (i : Fin 4) (k : ZMod L) : Function.update (back x i) i k = Function.update x i k := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h, back_ne x h]

omit [NeZero L] in
theorem back_update_self (x : LatticeSite L) (i : Fin 4) (k : ZMod L) : back (Function.update x i k) i = Function.update x i (k - 1) := by
  funext j
  by_cases h : j = i
  · subst h; simp [back_self]
  · simp [h, back_ne _ h]

omit [NeZero L] in
theorem back_update_ne (x : LatticeSite L) {i ρ : Fin 4} (h : ρ ≠ i) (k : ZMod L) :
    back (Function.update x i k) ρ = Function.update (back x ρ) i k := by
  funext j
  by_cases hi : j = i
  · subst hi; simp [back_ne _ h.symm]
  · by_cases hρ : j = ρ
    · subst hρ; simp [back_self, hi]
    · simp [hi, back_ne _ hρ]

/-- The sum of `f` over the places later than `x` in the direction `i`. -/
def later (i : Fin 4) : (LatticeSite L → R) →ₗ[R] (LatticeSite L → R) where
  toFun f x := ∑ k : ZMod L, if (x i).val < k.val then f (Function.update x i k) else 0
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  map_smul' a f := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

theorem later_apply (i : Fin 4) (f : LatticeSite L → R) (x : LatticeSite L) :
    later i f x = ∑ k : ZMod L, if (x i).val < k.val then f (Function.update x i k) else 0 := rfl

/-- One step back changes the later sum by one term, except at the origin, where it gathers the whole line. -/
theorem later_step (i : Fin 4) (f : LatticeSite L → R) (x : LatticeSite L) :
    later i f x - later i f (back x i) = (if x i = 0 then ∑ k, f (Function.update x i k) else 0) - f x := by
  have hx : f x = ∑ k : ZMod L, if k = x i then f (Function.update x i k) else 0 := by simp
  rw [later_apply, later_apply]
  simp only [update_back, back_self]
  by_cases h : x i = 0
  · have h1 : ∀ k : ZMod L, ¬ (x i - 1).val < k.val := fun k => by
      rw [h, zero_sub]; have := val_neg_one (L := L); have := ZMod.val_lt k; omega
    simp only [h1, if_false, Finset.sum_const_zero, sub_zero, if_pos h]
    rw [hx, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = x i
    · subst hk; simp
    · have : (x i).val < k.val := by
        rw [h, ZMod.val_zero]; exact Nat.pos_of_ne_zero ((ZMod.val_ne_zero k).2 (by rwa [h] at hk))
      simp [hk, this]
  · rw [if_neg h, zero_sub, hx, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := val_sub_one h
    by_cases hk : k = x i
    · subst hk
      rw [if_neg (lt_irrefl _), if_pos (by omega), if_pos rfl, zero_sub]
    · have h2 : k.val ≠ (x i).val := fun e => hk (ZMod.val_injective L e)
      by_cases h3 : (x i).val < k.val
      · rw [if_pos h3, if_pos (by omega), if_neg hk]; simp
      · rw [if_neg h3, if_neg (by omega), if_neg hk]; simp

/-- The later sum of a difference telescopes. -/
theorem later_diff (i : Fin 4) (f : LatticeSite L → R) (x : LatticeSite L) :
    later i (fun y => f y - f (back y i)) x = f (Function.update x i (-1)) - f x := by
  have hx : f x = ∑ k : ZMod L, if k = x i then f (Function.update x i k) else 0 := by simp
  have hm : f (Function.update x i (-1)) = ∑ k : ZMod L, if k = -1 then f (Function.update x i k) else 0 := by simp
  have h1 : later i (fun y => f y - f (back y i)) x
      = (∑ k : ZMod L, if (x i).val < k.val then f (Function.update x i k) else 0) - ∑ k : ZMod L, if (x i).val < (k + 1).val then f (Function.update x i k) else 0 := by
    rw [later_apply, ← Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) fun k => if (x i).val < (k + 1).val then f (Function.update x i k) else 0,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Equiv.subRight_apply, sub_add_cancel, back_update_self]
    split_ifs <;> simp
  rw [h1, hx, hm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hlt := ZMod.val_lt (x i)
  by_cases hk : k = -1
  · subst hk
    have h2 := val_neg_one (L := L)
    rw [neg_add_cancel, ZMod.val_zero, if_neg (Nat.not_lt_zero _), if_pos rfl, sub_zero]
    by_cases h3 : (-1 : ZMod L) = x i
    · rw [← h3, if_neg (lt_irrefl _), if_pos rfl, sub_self]
    · have h4 : (x i).val ≠ (-1 : ZMod L).val := fun e => h3 (ZMod.val_injective L e).symm
      rw [if_pos (by omega), if_neg h3, sub_zero]
  · have h2 := val_add_one hk
    rw [if_neg hk, zero_sub]
    by_cases h3 : k = x i
    · subst h3
      rw [if_neg (lt_irrefl _), if_pos (by omega), if_pos rfl, zero_sub]
    · have h4 : k.val ≠ (x i).val := fun e => h3 (ZMod.val_injective L e)
      by_cases h5 : (x i).val < k.val
      · rw [if_pos h5, if_pos (by omega), if_neg h3]; simp
      · rw [if_neg h5, if_neg (by omega), if_neg h3]; simp

theorem later_back (i : Fin 4) {ρ : Fin 4} (h : ρ ≠ i) (f : LatticeSite L → R) (x : LatticeSite L) :
    later i f (back x ρ) = later i (fun y => f (back y ρ)) x := by
  simp only [later_apply, back_ne x h.symm, back_update_ne x h]

/-- The word on cubes that slides `g` along the direction `i`. -/
def lift3 (i : Fin 4) (g : LatticeSite L → Fin 4 → Fin 4 → R) (x : LatticeSite L) (μ ν ρ : Fin 4) : R :=
  (if ρ = i then later i (fun y => g y μ ν) x else 0) + (if μ = i then later i (fun y => g y ν ρ) x else 0)
    + if ν = i then later i (fun y => g y ρ μ) x else 0

/-- `g` slid along the direction `i`: the faces along `i` become constant in it, and the faces across `i` are gathered at the origin. -/
def slide (i : Fin 4) (g : LatticeSite L → Fin 4 → Fin 4 → R) (x : LatticeSite L) (μ ν : Fin 4) : R :=
  if μ = i ∨ ν = i then g (Function.update x i (-1)) μ ν else if x i = 0 then ∑ k, g (Function.update x i k) μ ν else 0

section Slide

variable {g : LatticeSite L → Fin 4 → Fin 4 → R}

theorem later_neg_swap (hs : ∀ x μ ν, g x ν μ = -g x μ ν) (i μ ν : Fin 4) (x : LatticeSite L) :
    later i (fun y => g y ν μ) x = -later i (fun y => g y μ ν) x := by
  have : (fun y => g y ν μ) = -fun y => g y μ ν := by funext y; exact hs y μ ν
  rw [this, map_neg]; rfl

theorem lift3_swap (hs : ∀ x μ ν, g x ν μ = -g x μ ν) (i : Fin 4) (x : LatticeSite L) (μ ν ρ : Fin 4) :
    lift3 i g x ν μ ρ = -lift3 i g x μ ν ρ := by
  simp only [lift3, later_neg_swap hs i μ ν, later_neg_swap hs i ρ μ, later_neg_swap hs i ν ρ]
  split_ifs <;> ring

theorem lift3_swap' (hs : ∀ x μ ν, g x ν μ = -g x μ ν) (i : Fin 4) (x : LatticeSite L) (μ ν ρ : Fin 4) :
    lift3 i g x μ ρ ν = -lift3 i g x μ ν ρ := by
  simp only [lift3, later_neg_swap hs i μ ν, later_neg_swap hs i ρ μ, later_neg_swap hs i ν ρ]
  split_ifs <;> ring

theorem lift3_rep (hs : ∀ x μ ν, g x ν μ = -g x μ ν) (h0 : ∀ x μ, g x μ μ = 0) (i : Fin 4) (x : LatticeSite L) (μ ν : Fin 4) :
    lift3 i g x μ ν μ = 0 ∧ lift3 i g x μ ν ν = 0 := by
  have hz : ∀ μ, later i (fun y => g y μ μ) x = 0 := fun μ => by simp only [h0]; exact congrFun (map_zero (later i)) x
  simp only [lift3, hz, later_neg_swap hs i μ ν]
  constructor <;> split_ifs <;> ring

theorem slide_swap (hs : ∀ x μ ν, g x ν μ = -g x μ ν) (i : Fin 4) (x : LatticeSite L) (μ ν : Fin 4) : slide i g x ν μ = -slide i g x μ ν := by
  simp only [slide, hs _ μ ν, Finset.sum_neg_distrib, or_comm (a := ν = i)]
  split_ifs <;> simp

/-- The faces of the cubes `lift3` in a direction pair with `μ = i`. -/
theorem div_lift3_left (hs : ∀ x μ ν, g x ν μ = -g x μ ν) (hc : ∀ x μ, ∑ ν, (g x μ ν - g (back x ν) μ ν) = 0) (x : LatticeSite L) {μ ν : Fin 4}
    (h : ν ≠ μ) : ∑ ρ, (lift3 μ g x μ ν ρ - lift3 μ g (back x ρ) μ ν ρ) = g (Function.update x μ (-1)) μ ν - g x μ ν := by
  have h1 : ∀ ρ, lift3 μ g x μ ν ρ - lift3 μ g (back x ρ) μ ν ρ
      = if ρ = μ then 0 else later μ (fun y => g y ν ρ - g (back y ρ) ν ρ) x := fun ρ => by
    by_cases hρ : ρ = μ
    · subst hρ
      simp only [lift3, if_true, if_neg h, add_zero, later_neg_swap hs ρ ρ ν]; ring
    · simp only [lift3, if_neg hρ, if_true, if_neg h, add_zero, zero_add]
      rw [later_back μ hρ, show (fun y => g y ν ρ - g (back y ρ) ν ρ) = (fun y => g y ν ρ) - fun y => g (back y ρ) ν ρ from rfl, map_sub]; rfl
  have h2 : ∀ y, ∑ ρ, (if ρ = μ then 0 else g y ν ρ - g (back y ρ) ν ρ) = g y μ ν - g (back y μ) μ ν := fun y => by
    have h3 := hc y ν
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ)] at h3
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ), if_pos rfl, zero_add,
      Finset.sum_congr rfl fun ρ hρ => if_neg (Finset.ne_of_mem_erase hρ)]
    rw [hs y μ ν, hs (back y μ) μ ν] at h3
    linear_combination h3
  simp only [h1]
  rw [← later_diff μ (fun y => g y μ ν) x]
  have h4 : (fun y => g y μ ν - g (back y μ) μ ν) = ∑ ρ, fun y => if ρ = μ then 0 else g y ν ρ - g (back y ρ) ν ρ := by
    funext y; rw [Finset.sum_apply, h2]
  rw [h4, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  by_cases hρ : ρ = μ
  · simp only [if_pos hρ]; exact (congrFun (map_zero (later μ)) x).symm
  · simp only [if_neg hρ]

/-- **Sliding moves a word that obeys the rule by the faces of cubes.** -/
theorem div_lift3 (hs : ∀ x μ ν, g x ν μ = -g x μ ν) (hc : ∀ x μ, ∑ ν, (g x μ ν - g (back x ν) μ ν) = 0) (i : Fin 4) (x : LatticeSite L) {μ ν : Fin 4}
    (h : μ ≠ ν) : ∑ ρ, (lift3 i g x μ ν ρ - lift3 i g (back x ρ) μ ν ρ) = slide i g x μ ν - g x μ ν := by
  by_cases hμ : μ = i
  · subst hμ
    rw [div_lift3_left hs hc x h.symm, slide, if_pos (Or.inl rfl)]
  by_cases hν : ν = i
  · subst hν
    have h1 := div_lift3_left hs hc x h
    have h2 : ∀ ρ, lift3 ν g x μ ν ρ - lift3 ν g (back x ρ) μ ν ρ = -(lift3 ν g x ν μ ρ - lift3 ν g (back x ρ) ν μ ρ) := fun ρ => by
      rw [lift3_swap hs ν x ν μ ρ, lift3_swap hs ν (back x ρ) ν μ ρ]; ring
    simp only [h2, Finset.sum_neg_distrib, h1]
    rw [slide, if_pos (Or.inr rfl), hs _ ν μ, hs x ν μ]; ring
  · have h1 : ∀ ρ, lift3 i g x μ ν ρ - lift3 i g (back x ρ) μ ν ρ
        = if ρ = i then later i (fun y => g y μ ν) x - later i (fun y => g y μ ν) (back x i) else 0 := fun ρ => by
      by_cases hρ : ρ = i
      · subst hρ; simp [lift3, hμ, hν]
      · simp [lift3, hμ, hν, hρ]
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [later_step]
    simp only [slide, if_neg (not_or.2 ⟨hμ, hν⟩)]

end Slide

/-- The faces of a word on cubes. -/
def fill (b : LatticeSite L → Fin 4 → Fin 4 → Fin 4 → R) : Face L → R := fun p =>
  ∑ ρ, (b p.1 p.2.1.1 p.2.1.2 ρ - b (back p.1 ρ) p.2.1.1 p.2.1.2 ρ)

theorem fill_mem {b : LatticeSite L → Fin 4 → Fin 4 → Fin 4 → R} (h1 : ∀ x μ ν ρ, b x ν μ ρ = -b x μ ν ρ) (h2 : ∀ x μ ν ρ, b x μ ρ ν = -b x μ ν ρ)
    (h0 : ∀ x μ ν, b x μ ν μ = 0 ∧ b x μ ν ν = 0) : fill b ∈ cubes R L := by
  have hm : ∀ (x : LatticeSite L) (μ ν ρ : Fin 4) (h : μ < ν) (h' : ν < ρ), cubeWord R x h h' ∈ cubes R L := fun x μ ν ρ h h' =>
    Submodule.subset_span ⟨x, μ, ν, ρ, h, h', rfl⟩
  have e : fill b = -∑ x, (b x 0 1 2 • cubeWord R x (show (0 : Fin 4) < 1 by decide) (show (1 : Fin 4) < 2 by decide)
      + b x 0 1 3 • cubeWord R x (show (0 : Fin 4) < 1 by decide) (show (1 : Fin 4) < 3 by decide)
      + b x 0 2 3 • cubeWord R x (show (0 : Fin 4) < 2 by decide) (show (2 : Fin 4) < 3 by decide)
      + b x 1 2 3 • cubeWord R x (show (1 : Fin 4) < 2 by decide) (show (2 : Fin 4) < 3 by decide)) := by
    funext ⟨y, ⟨(α, γ), hαγ⟩⟩
    have hy : ∀ (x : LatticeSite L) (ν : Fin 4), (y = latticeShift x ν) = (x = back y ν) := fun x ν => propext ⟨fun h => (shift_eq_iff y x ν).1 h.symm,
      fun h => ((shift_eq_iff y x ν).2 h).symm⟩
    have r1 := fun x => h2 x 0 1 2
    have r2 := fun x => h2 x 0 1 3
    have r3 := fun x => h2 x 0 2 3
    have r4 := fun x => h2 x 1 2 3
    have q1 : ∀ x, b x 1 2 0 = b x 0 1 2 := fun x => by rw [h2 x 1 0 2, h1 x 0 1 2, neg_neg]
    have q2 : ∀ x, b x 1 3 0 = b x 0 1 3 := fun x => by rw [h2 x 1 0 3, h1 x 0 1 3, neg_neg]
    have q3 : ∀ x, b x 2 3 0 = b x 0 2 3 := fun x => by rw [h2 x 2 0 3, h1 x 0 2 3, neg_neg]
    have q4 : ∀ x, b x 2 3 1 = b x 1 2 3 := fun x => by rw [h2 x 2 1 3, h1 x 1 2 3, neg_neg]
    rw [fill, Pi.neg_apply, Finset.sum_apply]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, cubeWord, one, Pi.single_apply, Prod.mk.injEq, Subtype.mk.injEq, smul_eq_mul, hy,
      Fin.sum_univ_four]
    fin_cases α <;> fin_cases γ <;> first
      | exact absurd hαγ (by decide)
      | (simp [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, (h0 _ _ _).1, (h0 _ _ _).2, r1, r2, r3, r4, q1, q2, q3, q4]; try ring)
  rw [e]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun x _ => ?_)
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hm _ _ _ _ _ _)) (Submodule.smul_mem _ _ (hm _ _ _ _ _ _)))
    (Submodule.smul_mem _ _ (hm _ _ _ _ _ _))) (Submodule.smul_mem _ _ (hm _ _ _ _ _ _))

/-! ## A codeword slid in every direction -/

/-- The word `c` slid along the direction `i`. -/
def slideWord (i : Fin 4) (c : Face L → R) : Face L → R := fun p => slide i (alt c) p.1 p.2.1.1 p.2.1.2

theorem slideWord_sub_mem (i : Fin 4) {c : Face L → R} (hc : c ∈ faceCode R L) : slideWord i c - c ∈ cubes R L := by
  have hs := alt_swap c
  have h : slideWord i c - c = fill (lift3 i (alt c)) := by
    funext p
    rw [fill, div_lift3 hs (mem_faceCode_iff.1 hc) i p.1 p.2.2.ne, Pi.sub_apply, slideWord, alt_of_lt c p.1 p.2.2]
  rw [h]
  exact fill_mem (lift3_swap hs i) (lift3_swap' hs i) (lift3_rep hs (alt_self c) i)

theorem slideWord_mem (i : Fin 4) {c : Face L → R} (hc : c ∈ faceCode R L) : slideWord i c ∈ faceCode R L := by
  have := Submodule.add_mem _ (cubes_le (slideWord_sub_mem i hc)) hc
  rwa [sub_add_cancel] at this

/-- `w` is constant along `i` on the faces along `i`, and lives at the origin of `i` on the others. -/
def Flat (i : Fin 4) (w : Face L → R) : Prop := ∀ (x : LatticeSite L) (q : {p : Fin 4 × Fin 4 // p.1 < p.2}),
  (q.1.1 = i ∨ q.1.2 = i → ∀ k, w (Function.update x i k, q) = w (x, q)) ∧ (¬ (q.1.1 = i ∨ q.1.2 = i) → x i ≠ 0 → w (x, q) = 0)

theorem slideWord_apply (i : Fin 4) (c : Face L → R) (x : LatticeSite L) (q : {p : Fin 4 × Fin 4 // p.1 < p.2}) : slideWord i c (x, q)
    = if q.1.1 = i ∨ q.1.2 = i then c (Function.update x i (-1), q) else if x i = 0 then ∑ k, c (Function.update x i k, q) else 0 := by
  simp only [slideWord, slide, alt_of_lt c _ q.2]

theorem flat_slideWord (i : Fin 4) (c : Face L → R) : Flat i (slideWord i c) := by
  intro x q
  constructor
  · intro h k; rw [slideWord_apply, slideWord_apply, if_pos h, if_pos h, Function.update_idem]
  · intro h hx; rw [slideWord_apply, if_neg h, if_neg hx]

theorem Flat.slideWord {i j : Fin 4} (hij : i ≠ j) {w : Face L → R} (hw : Flat i w) : Flat i (slideWord j w) := by
  intro x q
  constructor
  · intro h k
    simp only [slideWord_apply, Function.update_of_ne hij.symm, Function.update_comm hij, (hw _ q).1 h]
  · intro h hx
    have h1 : ∀ k, w (Function.update x j k, q) = 0 := fun k => (hw _ q).2 h (by rwa [Function.update_of_ne hij])
    simp only [slideWord_apply, h1, Finset.sum_const_zero, ite_self]

/-! ## The six planes and 't Hooft's flux -/

/-- A pair of directions in order. -/
abbrev Pair : Type := {p : Fin 4 × Fin 4 // p.1 < p.2}

/-- The faces of the plane through `y` in the pair of directions `q`: it wraps round the lattice. -/
def planeWord (R : Type) [CommRing R] (q : Pair) (y : LatticeSite L) : Face L → R := fun p =>
  if p.2 = q ∧ ∀ i, i ≠ q.1.1 → i ≠ q.1.2 → p.1 i = y i then 1 else 0

/-- **A plane that wraps round the lattice is a codeword.** -/
theorem planeWord_mem (q : Pair) (y : LatticeSite L) : planeWord R q y ∈ faceCode R L := by
  rw [mem_faceCode_iff]
  intro x μ
  refine Finset.sum_eq_zero fun ν _ => ?_
  have h : ∀ (r : Pair), (r.1.1 = ν ∨ r.1.2 = ν) → planeWord R q y (x, r) = planeWord R q y (back x ν, r) := fun r hr => by
    unfold planeWord
    refine if_congr (and_congr_right fun e => forall_congr' fun i => forall_congr' fun h1 => forall_congr' fun h2 => ?_) rfl rfl
    have e' : r = q := e
    subst e'
    have : i ≠ ν := by rintro rfl; rcases hr with hr | hr; exacts [h1 hr.symm, h2 hr.symm]
    simp only [back_ne x this]
  unfold alt
  split_ifs with h1 h2
  · rw [h ⟨(μ, ν), h1⟩ (Or.inr rfl), sub_self]
  · rw [h ⟨(ν, μ), h2⟩ (Or.inl rfl), sub_self]
  · rw [sub_self]

/-- **'t Hooft's flux** of a word through the pair of directions `q`: the total over the faces along `q` at the origin of `q`. -/
def wrap (q : Pair) : (Face L → R) →ₗ[R] R := ∑ x : LatticeSite L, (if x q.1.1 = 0 ∧ x q.1.2 = 0 then (1 : R) else 0) • LinearMap.proj (x, q)

theorem wrap_apply (q : Pair) (c : Face L → R) : wrap q c = ∑ x : LatticeSite L, if x q.1.1 = 0 ∧ x q.1.2 = 0 then c (x, q) else 0 := by
  simp only [wrap, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, ite_mul, one_mul, zero_mul]

theorem wrap_one (q : Pair) (y : LatticeSite L) (r : Pair) : wrap q (one (y, r) : Face L → R) = if r = q ∧ y r.1.1 = 0 ∧ y r.1.2 = 0 then 1 else 0 := by
  rw [wrap_apply, Finset.sum_eq_single y]
  · by_cases h : r = q
    · subst h; simp [one]
    · have : (one (y, r) : Face L → R) (y, q) = 0 := by simp [one, Pi.single_apply, Ne.symm h]
      simp [h, this]
  · intro x _ hx
    have : (one (y, r) : Face L → R) (x, q) = 0 := by simp [one, Pi.single_apply, hx]
    simp [this]
  · simp

/-- **A cube carries no wrapped flux.** -/
theorem wrap_cube (q : Pair) (x : LatticeSite L) {μ ν ρ : Fin 4} (h : μ < ν) (h' : ν < ρ) : wrap q (cubeWord R x h h') = 0 := by
  have h3 := h.trans h'
  simp only [cubeWord, map_add, map_sub, wrap_one, shift_of_ne x h3.ne, shift_of_ne x h'.ne, shift_of_ne x h.ne, shift_of_ne x h'.ne', shift_of_ne x h.ne',
    shift_of_ne x h3.ne']
  ring

theorem wrap_cubes (q : Pair) {c : Face L → R} (hc : c ∈ cubes R L) : wrap q c = 0 := by
  have : cubes R L ≤ LinearMap.ker (wrap q) := Submodule.span_le.2 (by rintro _ ⟨x, μ, ν, ρ, h, h', rfl⟩; exact wrap_cube q x h h')
  exact this hc

/-- **The six planes carry one unit of wrapped flux each**, through their own pair of directions. -/
theorem wrap_plane (q r : Pair) (y : LatticeSite L) : wrap q (planeWord R r y) = if q = r then 1 else 0 := by
  rw [wrap_apply]
  by_cases h : q = r
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single (Function.update (Function.update y q.1.1 0) q.1.2 0)]
    · have hne := q.2.ne
      rw [if_pos ⟨by rw [Function.update_of_ne hne, Function.update_self], Function.update_self _ _ _⟩, planeWord,
        if_pos ⟨rfl, fun i h1 h2 => by simp only [Function.update_of_ne h2, Function.update_of_ne h1]⟩]
    · intro x _ hx
      by_cases h0 : x q.1.1 = 0 ∧ x q.1.2 = 0
      · rw [if_pos h0, planeWord, if_neg]
        rintro ⟨-, h1⟩
        refine hx (funext fun i => ?_)
        by_cases h2 : i = q.1.2
        · subst h2; rw [Function.update_self, h0.2]
        · rw [Function.update_of_ne h2]
          by_cases h3 : i = q.1.1
          · subst h3; rw [Function.update_self, h0.1]
          · rw [Function.update_of_ne h3]; exact h1 i h3 h2
      · rw [if_neg h0]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [planeWord, h]

/-! ## The code -/

/-- A word that is flat in every direction is a combination of the six planes. -/
theorem flat_eq {w : Face L → R} (hw : ∀ i, Flat i w) : w = ∑ q : Pair, w (0, q) • planeWord R q 0 := by
  funext ⟨x, r⟩
  have h1 : (∑ q : Pair, w (0, q) • planeWord R q 0) (x, r) = if ∀ i, i ≠ r.1.1 → i ≠ r.1.2 → x i = 0 then w (0, r) else 0 := by
    rw [Finset.sum_apply, Finset.sum_eq_single r]
    · simp [planeWord]
    · intro q _ hq; simp [planeWord, Ne.symm hq]
    · simp
  rw [h1]
  split_ifs with h
  · have e : x = Function.update (Function.update (0 : LatticeSite L) r.1.1 (x r.1.1)) r.1.2 (x r.1.2) := by
      funext i
      by_cases h2 : i = r.1.2
      · subst h2; rw [Function.update_self]
      · rw [Function.update_of_ne h2]
        by_cases h3 : i = r.1.1
        · subst h3; rw [Function.update_self]
        · rw [Function.update_of_ne h3]; exact h i h3 h2
    rw [e, (hw r.1.2 _ r).1 (Or.inr rfl), (hw r.1.1 _ r).1 (Or.inl rfl)]
  · push Not at h
    obtain ⟨i, h2, h3, h4⟩ := h
    exact (hw i x r).2 (by rintro (e | e); exacts [h2 e.symm, h3 e.symm]) h4

/-- **Every codeword is a combination of cubes plus its six wrapped fluxes times the six planes.** -/
theorem codeword_decomp {c : Face L → R} (hc : c ∈ faceCode R L) : c - ∑ q : Pair, wrap q c • planeWord R q 0 ∈ cubes R L := by
  let w₀ := slideWord 0 c
  let w₁ := slideWord 1 w₀
  let w₂ := slideWord 2 w₁
  let w := slideWord 3 w₂
  have m0 : w₀ ∈ faceCode R L := slideWord_mem 0 hc
  have m1 : w₁ ∈ faceCode R L := slideWord_mem 1 m0
  have m2 : w₂ ∈ faceCode R L := slideWord_mem 2 m1
  have hw : w - c ∈ cubes R L := by
    have h := Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (slideWord_sub_mem 3 m2) (slideWord_sub_mem 2 m1)) (slideWord_sub_mem 1 m0))
      (slideWord_sub_mem 0 hc)
    have e : w - c = slideWord 3 w₂ - w₂ + (slideWord 2 w₁ - w₁) + (slideWord 1 w₀ - w₀) + (slideWord 0 c - c) := by
      show slideWord 3 w₂ - c = _
      simp only [w₂, w₁, w₀]; abel
    rw [e]; exact h
  have f0 : Flat 0 w := (((flat_slideWord 0 c).slideWord (by decide)).slideWord (by decide)).slideWord (by decide)
  have f1 : Flat 1 w := ((flat_slideWord 1 w₀).slideWord (by decide)).slideWord (by decide)
  have f2 : Flat 2 w := (flat_slideWord 2 w₁).slideWord (by decide)
  have f3 : Flat 3 w := flat_slideWord 3 w₂
  have hflat := flat_eq (w := w) fun i => by fin_cases i; exacts [f0, f1, f2, f3]
  have hwrap : ∀ q : Pair, wrap q c = w (0, q) := fun q => by
    have h1 : wrap q w = wrap q c := sub_eq_zero.1 (by rw [← map_sub]; exact wrap_cubes q hw)
    rw [← h1, hflat, map_sum, Finset.sum_eq_single q]
    · rw [map_smul, wrap_plane, if_pos rfl, smul_eq_mul, mul_one, ← hflat]
    · intro r _ hr; rw [map_smul, wrap_plane, if_neg (Ne.symm hr), smul_zero]
    · simp
  simp only [hwrap]
  rw [← hflat, ← neg_sub]
  exact Submodule.neg_mem _ hw

/-- **No combination of the six planes is made of cubes**, except zero. -/
theorem planes_free {a : Pair → R} (h : ∑ q, a q • planeWord R q (0 : LatticeSite L) ∈ cubes R L) : a = 0 := by
  funext r
  have h1 := wrap_cubes r h
  rw [map_sum, Finset.sum_eq_single r] at h1
  · simpa [wrap_plane] using h1
  · intro q _ hq; rw [map_smul, wrap_plane, if_neg (Ne.symm hq), smul_zero]
  · simp

/-- **The code is generated by the cubes and the six planes.** -/
theorem faceCode_eq : faceCode R L = cubes R L ⊔ Submodule.span R (Set.range fun q : Pair => planeWord R q (0 : LatticeSite L)) := by
  refine le_antisymm (fun c hc => ?_) (sup_le cubes_le (Submodule.span_le.2 ?_))
  · rw [← sub_add_cancel c (∑ q : Pair, wrap q c • planeWord R q 0)]
    exact Submodule.add_mem_sup (codeword_decomp hc) (Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩))
  · rintro _ ⟨q, rfl⟩; exact planeWord_mem q 0

theorem card_pair : Fintype.card Pair = 6 := by decide

/-- A codeword is made of cubes exactly when its six wrapped fluxes vanish. -/
theorem mem_cubes_iff {c : Face L → R} (hc : c ∈ faceCode R L) : c ∈ cubes R L ↔ ∀ q, wrap q c = 0 :=
  ⟨fun h q => wrap_cubes q h, fun h => by simpa [h] using codeword_decomp hc⟩

/-- **A cube is a word of weight six.** -/
theorem cubeWord_weight [Nontrivial R] [DecidableEq R] (hL : 2 ≤ L) (x : LatticeSite L) {μ ν ρ : Fin 4} (h : μ < ν) (h' : ν < ρ) :
    (Finset.univ.filter fun p => cubeWord R x h h' p ≠ 0).card = 6 := by
  have s1 := shift_ne hL x ρ
  have s2 := shift_ne hL x μ
  have s3 := shift_ne hL x ν
  have n1 := h.ne
  have n2 := h'.ne
  have n3 := (h.trans h').ne
  have e : (Finset.univ.filter fun p => cubeWord R x h h' p ≠ 0) = {(latticeShift x ρ, ⟨(μ, ν), h⟩), (x, ⟨(μ, ν), h⟩), (x, ⟨(μ, ρ), h.trans h'⟩),
      (latticeShift x ν, ⟨(μ, ρ), h.trans h'⟩), (latticeShift x μ, ⟨(ν, ρ), h'⟩), (x, ⟨(ν, ρ), h'⟩)} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hp
      by_contra hn
      simp only [not_or] at hn
      exact hp (by simp [cubeWord, one, Pi.single_apply, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2])
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        simp [cubeWord, one, Pi.single_apply, s1, s2, s3, s1.symm, s2.symm, s3.symm, n1, n2, n3, n1.symm, n2.symm, n3.symm]
  rw [e]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  all_goals simp [s1, s2, s3, s1.symm, s2.symm, s3.symm, n1, n2, n3, n1.symm, n2.symm, n3.symm]

/-! ## The patterns that contribute -/

/-- **Lines of colour that contribute are a codeword over `ℤ/N`**: the net colour through each face, modulo `N`. -/
theorem colour_codeword {N : ℕ} [NeZero N] {k : Face L × Bool → ℕ} (h : colourAmp N k ≠ 0) : (fun p => (charge k p : ZMod N)) ∈ faceCode (ZMod N) L := by
  rw [mem_faceCode]
  intro l
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).2 (colour_conserved h l)
  push_cast at h1
  exact h1

/-- **Fluxes of `SU(2)` that contribute are a codeword over `ℤ/2`.** -/
theorem flux_codeword {k : Face L → ℕ} (h : fluxAmp k ≠ 0) : (fun p => (k p : ZMod 2)) ∈ faceCode (ZMod 2) L := by
  rw [mem_faceCode]
  intro l
  have h1 : ((∑ p, k p * meets p l : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ 2).2 (flux_even h l).two_dvd
  push_cast at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [turn, meets]
  push_cast
  simp only [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  ring

/-- **The patterns of colour that contribute are cubes plus wrapped flux.** -/
theorem colour_pattern {N : ℕ} [NeZero N] {k : Face L × Bool → ℕ} (h : colourAmp N k ≠ 0) :
    (fun p => (charge k p : ZMod N)) - ∑ q : Pair, wrap q (fun p => (charge k p : ZMod N)) • planeWord (ZMod N) q 0 ∈ cubes (ZMod N) L :=
  codeword_decomp (colour_codeword h)

end RH.CubeGlue
