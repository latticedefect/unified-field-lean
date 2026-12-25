import Mathlib
import Vendor.Whole.Dec24.D16Rung.TwoNeighbours

/-!
# The exact 2-neighbour table of `E8 ⊕ E8`, from the lattice

Tom, 2026-12-24: "chase what is left open" (the exact table at `p = 2`, measured `14670, 18225` for `E8 ⊕ E8`).

* **Reflections in roots move lines and keep their class** (`rootRefl`, `nbr2_rootRefl`, `isLift2_rootRefl`, `class2_Tr`):
  for a root `r = ρB` of `L` (`ρᵀGρ = 2`), the reflection `s_r` is an isometry of `L`, carries the 2-neighbour of a line to
  the 2-neighbour of its image, and acts on `L/2L` by the transvection `c ↦ c + b(c, ρ) ρ`.
* **A norm-4 vector in the class gives a reflected lattice** (`nbr2_eq_refl4`): if the line of `c` holds `a ∈ L` with
  `½ a · a = 4`, its 2-neighbour is `s_a(L)`, isometric to `L`.
* **`E8 ⊕ E8` mod 2 is two copies of `E8` mod 2** (`qbar_split`, `Tr_lo`, `Tr_hi`): `q(u, w) = q₈(u) + q₈(w)`, with 135
  singular and 120 nonsingular nonzero classes in `E8/2E8` (`card_S8`, `card_R8`); each singular class holds a norm-4
  vector and each nonsingular one a root (`rep_ok`, `root_ok`), and the 135 singular classes are one orbit of reflections
  (`word_ok`, words of length at most 2 in 64 roots).
* **The table** (`class2_certH_iff`, `count2_certH`): a singular line `(u, w)` has a 2-neighbour isometric to `E8 ⊕ E8`
  exactly when `u = 0`, `w = 0` or both are nonsingular (`2·135 + 120² = 14670` lines, reflected lattices), and `D16⁺`
  exactly when both are singular and nonzero (`135² = 18225` lines, one orbit with `RH.D16Rung.c2`). So the first row of
  the measured table, `(14670, 18225)`, is the lattice's own (`count2_certH_eq_measured`), and `CountCL`'s value at 2 comes
  out of the lattice: `18225 = 405 (1 + 2 + 4 + 8)(1 + 2¹¹ − τ(2))/691` (`countCL_two_lattice`).
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RH.D16Rung

open Finset Matrix RH.OpenAIERH.Tensor RH.CodeLadder RH.GluedGenus RH.Rank16Holonomy RH.ShtukaFamily

/-! ## 1. Reflections in roots -/

/-- The reflection in `r` (`r · r = 4`, a root of the lattice) on integer vectors: `x ↦ x − ((x · r)/2) r`. -/
def rootRefl (r x : Fin 16 → ℤ) : Fin 16 → ℤ := x - ((x ⬝ᵥ r) / 2) • r

section RootRefl

variable {r : Fin 16 → ℤ}

theorem rootRefl_dot_r (hrr : r ⬝ᵥ r = 4) {x : Fin 16 → ℤ} (hx : (2 : ℤ) ∣ x ⬝ᵥ r) :
    rootRefl r x ⬝ᵥ r = -(x ⬝ᵥ r) := by
  obtain ⟨a, ha⟩ := hx
  simp only [rootRefl, sub_dotProduct, smul_dotProduct, smul_eq_mul, hrr, ha]
  rw [Int.mul_ediv_cancel_left _ (by norm_num)]
  ring

theorem rootRefl_dot (hrr : r ⬝ᵥ r = 4) {x y : Fin 16 → ℤ} (hx : (2 : ℤ) ∣ x ⬝ᵥ r) (hy : (2 : ℤ) ∣ y ⬝ᵥ r) :
    rootRefl r x ⬝ᵥ rootRefl r y = x ⬝ᵥ y := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  simp only [rootRefl, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hrr, ha, hb,
    dotProduct_comm r y]
  rw [Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
  ring

theorem rootRefl_rootRefl (hrr : r ⬝ᵥ r = 4) {x : Fin 16 → ℤ} (hx : (2 : ℤ) ∣ x ⬝ᵥ r) :
    rootRefl r (rootRefl r x) = x := by
  have h1 := rootRefl_dot_r hrr hx
  obtain ⟨a, ha⟩ := hx
  rw [rootRefl, h1, ha, show -(2 * a) = 2 * (-a) by ring, Int.mul_ediv_cancel_left _ (by norm_num), rootRefl, ha,
    Int.mul_ediv_cancel_left _ (by norm_num), neg_smul, sub_neg_eq_add, sub_add_cancel]

theorem toQ_rootRefl {x : Fin 16 → ℤ} (hx : (2 : ℤ) ∣ x ⬝ᵥ r) :
    toQ 16 (rootRefl r x) = refl (toQ 16 r) 2 (toQ 16 x) := by
  obtain ⟨a, ha⟩ := hx
  rw [refl_apply, toQ_dot, rootRefl, map_sub, map_zsmul, ha, Int.mul_ediv_cancel_left _ (by norm_num),
    ← Int.cast_smul_eq_zsmul ℚ]
  congr 2
  push_cast
  ring

theorem toQ_dot_r_two (hrr : r ⬝ᵥ r = 4) : toQ 16 r ⬝ᵥ toQ 16 r = 2 * (2 : ℚ) := by
  rw [toQ_dot, hrr]; norm_num

end RootRefl

variable {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)}

theorem rootRefl_mem (_C : Cert gen) {r x : Fin 16 → ℤ} (hr : r ∈ constrA gen) (hx : x ∈ constrA gen) :
    rootRefl r x ∈ constrA gen :=
  sub_mem hx (AddSubgroup.zsmul_mem _ hr _)

/-- **The reflection carries the 2-neighbour of `v` to the 2-neighbour of `s_r v`.** -/
theorem nbr2_rootRefl (C : Cert gen) {r v : Fin 16 → ℤ} (hr : r ∈ constrA gen) (hrr : r ⬝ᵥ r = 4)
    (hv : v ∈ constrA gen) :
    nbr2 gen (rootRefl r v) = (nbr2 gen v).map (refl (toQ 16 r) 2).toAddMonoidHom := by
  have hev : ∀ {x}, x ∈ constrA gen → (2 : ℤ) ∣ x ⬝ᵥ r := fun hx => C.ev hx hr
  have hrq := toQ_dot_r_two hrr
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  rw [nbr2, nbr2, AddSubgroup.map_sup, AddMonoidHom.map_zmultiples]
  congr 1
  · ext x
    simp only [AddSubgroup.mem_map]
    constructor
    · rintro ⟨y, ⟨hy, hyv⟩, rfl⟩
      have hry : rootRefl r y ∈ Lv2 gen v := by
        refine ⟨rootRefl_mem C hr hy, ?_⟩
        have hyr := hev hy
        have := rootRefl_dot hrr hyr (rootRefl_dot_r hrr (hev hv) ▸ dvd_neg.2 (hev hv))
        rw [rootRefl_rootRefl hrr (hev hv)] at this
        rw [this]
        exact hyv
      refine ⟨toQ 16 (rootRefl r y), ⟨rootRefl r y, hry, rfl⟩, ?_⟩
      show refl (toQ 16 r) 2 (toQ 16 (rootRefl r y)) = toQ 16 y
      rw [toQ_rootRefl (hev hy), refl_refl h2 hrq]
    · rintro ⟨_, ⟨y, ⟨hy, hyv⟩, rfl⟩, rfl⟩
      refine ⟨rootRefl r y, ⟨rootRefl_mem C hr hy, ?_⟩, toQ_rootRefl (hev hy)⟩
      rw [rootRefl_dot hrr (hev hy) (hev hv)]
      exact hyv
  · congr 1
    show (2 : ℚ)⁻¹ • toQ 16 (rootRefl r v) = refl (toQ 16 r) 2 ((2 : ℚ)⁻¹ • toQ 16 v)
    rw [map_smul, toQ_rootRefl (hev hv)]

/-- The transvection of `L/2L` by the class of a root `ρB`: `c ↦ c + b(c, ρ) ρ`, `b` the polar form `G mod 2`. -/
def Tr (C : Cert gen) (ρ : Fin 16 → ℤ) (c : Fin 16 → ZMod 2) : Fin 16 → ZMod 2 :=
  c + (c ⬝ᵥ (C.G.map (Int.cast : ℤ → ZMod 2) *ᵥ fun i => (ρ i : ZMod 2))) • fun i => (ρ i : ZMod 2)

theorem cast_dot_G (C : Cert gen) (x ρ : Fin 16 → ℤ) :
    ((x ⬝ᵥ (C.G *ᵥ ρ) : ℤ) : ZMod 2) =
      (fun i => (x i : ZMod 2)) ⬝ᵥ (C.G.map (Int.cast : ℤ → ZMod 2) *ᵥ fun i => (ρ i : ZMod 2)) := by
  simp only [dotProduct, mulVec, Matrix.map_apply]
  push_cast
  rfl

/-- **The reflection in a root moves an admissible lift of `c` to one of `Tr ρ c`.** -/
theorem isLift2_rootRefl (C : Cert gen) {ρ v : Fin 16 → ℤ} {c : Fin 16 → ZMod 2} (hρ : ρ ⬝ᵥ (C.G *ᵥ ρ) = 2)
    (hv : IsLift2 C c v) : IsLift2 C (Tr C ρ c) (rootRefl (ρ ᵥ* C.B) v) := by
  set r := ρ ᵥ* C.B with hrdef
  have hr : r ∈ constrA gen := C.mem ρ
  have hrr : r ⬝ᵥ r = 4 := by rw [hrdef, C.dot, hρ]; norm_num
  have hvm := hv.mem
  obtain ⟨⟨z, hz, hvz⟩, hvv⟩ := hv
  obtain ⟨ζ, hζ⟩ := C.surj hz
  set k : ℤ := (liftZ c + (2 : ℤ) • ζ) ⬝ᵥ (C.G *ᵥ ρ) with hk
  have hvB : v = (liftZ c + (2 : ℤ) • ζ) ᵥ* C.B := by rw [hvz, ← hζ, add_vecMul, smul_vecMul]
  have hvr : v ⬝ᵥ r = 2 * k := by rw [hvB, hrdef, C.dot]
  have hrv : rootRefl r v = (liftZ c + (2 : ℤ) • ζ - k • ρ) ᵥ* C.B := by
    rw [rootRefl, hvr, Int.mul_ediv_cancel_left _ (by norm_num), hvB, hrdef, sub_vecMul, smul_vecMul]
  -- the coordinates of `s_r v` reduce to `Tr ρ c`
  have hred : ∀ i, (((liftZ c + (2 : ℤ) • ζ - k • ρ) - liftZ (Tr C ρ c)) i : ZMod 2) = 0 := by
    intro i
    have hkc : (k : ZMod 2) = c ⬝ᵥ (C.G.map (Int.cast : ℤ → ZMod 2) *ᵥ fun i => (ρ i : ZMod 2)) := by
      rw [hk, cast_dot_G]
      congr 1
      funext j
      simp [liftZ, show (2 : ZMod 2) = 0 from rfl]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_add, Int.cast_mul,
      liftZ, Tr, ZMod.natCast_val, ZMod.cast_id', id, ZMod.intCast_cast]
    rw [hkc, show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul, add_zero]
    have : ∀ a b : ZMod 2, a - b - (a + b) = 0 := by decide
    exact this _ _
  have hdiv : ∀ i, (2 : ℤ) ∣ ((liftZ c + (2 : ℤ) • ζ - k • ρ) - liftZ (Tr C ρ c)) i := fun i =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (hred i)
  choose η hη using hdiv
  refine ⟨⟨η ᵥ* C.B, C.mem η, ?_⟩, ?_⟩
  · rw [hrv]
    have : liftZ c + (2 : ℤ) • ζ - k • ρ = liftZ (Tr C ρ c) + (2 : ℤ) • η := by
      funext i
      have := hη i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linarith
    rw [this, add_vecMul, smul_vecMul]
  · rw [rootRefl_dot hrr (C.ev hvm hr) (C.ev hvm hr)]
    exact hvv

theorem Tr_Tr (C : Cert gen) {ρ : Fin 16 → ℤ} (hρ : ρ ⬝ᵥ (C.G *ᵥ ρ) = 2) (c : Fin 16 → ZMod 2) :
    Tr C ρ (Tr C ρ c) = c := by
  have h0 : (fun i => (ρ i : ZMod 2)) ⬝ᵥ (C.G.map (Int.cast : ℤ → ZMod 2) *ᵥ fun i => (ρ i : ZMod 2)) = 0 := by
    rw [← cast_dot_G, hρ]; rfl
  simp only [Tr, add_dotProduct, smul_dotProduct, smul_eq_mul, h0, mul_zero, add_zero, add_assoc, ← add_smul]
  rw [CharTwo.add_self_eq_zero, zero_smul, add_zero]

/-- **The class of a line is constant along reflections in roots.** -/
theorem class2_Tr (C : Cert gen) {ρ : Fin 16 → ℤ} (hρ : ρ ⬝ᵥ (C.G *ᵥ ρ) = 2) (c : Fin 16 → ZMod 2) :
    Class2 C (Tr C ρ c) ↔ Class2 C c := by
  have hr : ρ ᵥ* C.B ∈ constrA gen := C.mem ρ
  have hrr : (ρ ᵥ* C.B) ⬝ᵥ (ρ ᵥ* C.B) = 4 := by rw [C.dot, hρ]; norm_num
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hrq := toQ_dot_r_two hrr
  have key : ∀ c', Class2 C c' → Class2 C (Tr C ρ c') := by
    rintro c' ⟨v, hv, f, hf, hmap⟩
    refine ⟨_, isLift2_rootRefl C hρ hv, f ∘ₗ refl (toQ 16 (ρ ᵥ* C.B)) 2, fun x y => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hf, refl_dot h2 hrq], ?_⟩
    rw [nbr2_rootRefl C hr hrr hv.mem, AddSubgroup.map_map, ← hmap]
    congr 1
    ext x
    simp only [AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, Function.comp_apply, LinearMap.coe_comp]
    rw [refl_refl h2 hrq]
  exact ⟨fun h => Tr_Tr C hρ c ▸ key _ h, key c⟩

/-! ## 2. A norm-4 vector in the class: the 2-neighbour is a reflected copy -/

theorem refl_toQ_formula (a x : Fin 16 → ℤ) :
    refl (toQ 16 a) 4 (toQ 16 x) = toQ 16 x - (((x ⬝ᵥ a : ℤ) : ℚ) / 4) • toQ 16 a := by
  rw [refl_apply, toQ_dot]

/-- **If the line of `c` holds `a ∈ L` with `½ a · a = 4`, its 2-neighbour is the reflection `s_a(L)`.** -/
theorem nbr2_eq_refl4 (C : Cert gen) {c : Fin 16 → ZMod 2} {a v : Fin 16 → ℤ}
    (ha : ∃ za ∈ constrA gen, a = liftZ c ᵥ* C.B + (2 : ℤ) • za) (haa : a ⬝ᵥ a = 8) (hv : IsLift2 C c v) :
    nbr2 gen v = (latA gen).map (refl (toQ 16 a) 4).toAddMonoidHom := by
  obtain ⟨za, hza, haz⟩ := ha
  have hvm := hv.mem
  obtain ⟨⟨z, hz, hvz⟩, ⟨n, hn⟩⟩ := hv
  have ham : a ∈ constrA gen := by rw [haz]; exact add_mem (C.mem _) (AddSubgroup.zsmul_mem _ hza 2)
  set t := z - za with htdef
  have ht : t ∈ constrA gen := sub_mem hz hza
  have hvt : v = a + (2 : ℤ) • t := by rw [hvz, haz, htdef, smul_sub]; abel
  obtain ⟨d, hd⟩ := C.hdbl t ht
  have hexp : v ⬝ᵥ v = a ⬝ᵥ a + 4 * (a ⬝ᵥ t) + 4 * (t ⬝ᵥ t) := by
    rw [hvt]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm t a]
    ring
  have hat : a ⬝ᵥ t = 4 * (n - d) - 2 := by linarith
  set e := n - d with he
  have hav : a ⬝ᵥ v = 8 * e + 4 := by
    rw [hvt, dotProduct_add, dotProduct_smul, smul_eq_mul, haa, hat]; ring
  have htv : t ⬝ᵥ v = 4 * e - 2 + 8 * d := by
    rw [hvt, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm t a, hat, hd]; ring
  have h4 : (4 : ℚ) ≠ 0 := by norm_num
  have hcq : toQ 16 a ⬝ᵥ toQ 16 a = 2 * (4 : ℚ) := by rw [toQ_dot, haa]; norm_num
  have hhalf : (2 : ℚ)⁻¹ • toQ 16 v = (2 : ℚ)⁻¹ • toQ 16 a + toQ 16 t := by
    rw [hvt, map_add, map_zsmul, smul_add, ← Int.cast_smul_eq_zsmul ℚ (2 : ℤ), smul_smul]
    norm_num
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rintro _ ⟨y, ⟨hy, hyv⟩, rfl⟩
      obtain ⟨m, hm⟩ := C.ev hy ham
      obtain ⟨s, hs⟩ := C.ev hy ht
      have hyv' : y ⬝ᵥ v = 2 * m + 4 * s := by
        rw [hvt, dotProduct_add, dotProduct_smul, smul_eq_mul, hm, hs]; ring
      obtain ⟨k, hk⟩ : (2 : ℤ) ∣ m := by
        obtain ⟨q, hq⟩ := hyv
        exact ⟨q - s, by linarith⟩
      refine ⟨toQ 16 (y - k • a), AddSubgroup.mem_map_of_mem _ (sub_mem hy (AddSubgroup.zsmul_mem _ ham k)), ?_⟩
      show refl (toQ 16 a) 4 (toQ 16 (y - k • a)) = toQ 16 y
      rw [refl_toQ_formula, sub_dotProduct, smul_dotProduct, smul_eq_mul, hm, hk, haa, map_sub, map_zsmul,
        ← Int.cast_smul_eq_zsmul ℚ]
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · rw [AddSubgroup.zmultiples_le]
      refine ⟨toQ 16 (t - e • a), AddSubgroup.mem_map_of_mem _ (sub_mem ht (AddSubgroup.zsmul_mem _ ham e)), ?_⟩
      show refl (toQ 16 a) 4 (toQ 16 (t - e • a)) = (2 : ℚ)⁻¹ • toQ 16 v
      rw [hhalf, refl_toQ_formula, sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm t a, hat, haa,
        map_sub, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
      funext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
  · rw [AddSubgroup.map_le_iff_le_comap]
    rintro _ ⟨y, hy, rfl⟩
    show refl (toQ 16 a) 4 (toQ 16 y) ∈ nbr2 gen v
    obtain ⟨m, hm⟩ := C.ev hy ham
    obtain ⟨s, hs⟩ := C.ev hy ht
    have hyv' : y ⬝ᵥ v = 2 * m + 4 * s := by
      rw [hvt, dotProduct_add, dotProduct_smul, smul_eq_mul, hm, hs]; ring
    rcases Int.even_or_odd' m with ⟨k, hk | hk⟩
    · have hmem : y - k • a ∈ Lv2 gen v := by
        refine ⟨sub_mem hy (AddSubgroup.zsmul_mem _ ham k), ⟨s - 2 * k * e, ?_⟩⟩
        rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hyv', hav, hk]; ring
      have : refl (toQ 16 a) 4 (toQ 16 y) = toQ 16 (y - k • a) := by
        rw [refl_toQ_formula, hm, hk, map_sub, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
        funext i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      rw [this]
      exact AddSubgroup.mem_sup_left (AddSubgroup.mem_map_of_mem _ hmem)
    · have hmem : y - k • a + t ∈ Lv2 gen v := by
        refine ⟨add_mem (sub_mem hy (AddSubgroup.zsmul_mem _ ham k)) ht, ⟨s - 2 * k * e + e + 2 * d, ?_⟩⟩
        rw [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, hyv', hav, htv, hk]; ring
      have : refl (toQ 16 a) 4 (toQ 16 y) = toQ 16 (y - k • a + t) + (-1 : ℤ) • ((2 : ℚ)⁻¹ • toQ 16 v) := by
        rw [hhalf, refl_toQ_formula, hm, hk, map_add, map_sub, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ,
          ← Int.cast_smul_eq_zsmul ℚ]
        funext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      rw [this]
      exact add_mem (AddSubgroup.mem_sup_left (AddSubgroup.mem_map_of_mem _ hmem))
        (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)) _)

/-- **So the 2-neighbour of such a line is isometric to `L`.** -/
theorem isIsom_of_norm4 (C : Cert gen) {c : Fin 16 → ZMod 2} {a v : Fin 16 → ℤ}
    (ha : ∃ za ∈ constrA gen, a = liftZ c ᵥ* C.B + (2 : ℤ) • za) (haa : a ⬝ᵥ a = 8) (hv : IsLift2 C c v) :
    IsIsom (nbr2 gen v) (latA gen) := by
  have h4 : (4 : ℚ) ≠ 0 := by norm_num
  have hcq : toQ 16 a ⬝ᵥ toQ 16 a = 2 * (4 : ℚ) := by rw [toQ_dot, haa]; norm_num
  refine ⟨refl (toQ 16 a) 4, refl_dot h4 hcq, ?_⟩
  rw [nbr2_eq_refl4 C ha haa hv, AddSubgroup.map_map]
  conv_rhs => rw [← AddSubgroup.map_id (latA gen)]
  congr 1
  ext x
  simp [refl_refl h4 hcq]

/-! ## 3. `E8 ⊕ E8` mod 2 is two copies of `E8` mod 2 -/

/-- The Gram matrix of each `E8` block of `certH`. -/
def G8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 1, 1, 1, 1, 1, 1, 1;
     1, 2, 1, 1, 1, 1, 0, 1;
     1, 1, 2, 0, 1, 0, 1, 0;
     1, 1, 0, 2, 1, 1, 0, 1;
     1, 1, 1, 1, 2, 0, 0, 1;
     1, 1, 0, 1, 0, 2, 0, 1;
     1, 0, 1, 0, 0, 0, 2, 0;
     1, 1, 0, 1, 1, 1, 0, 2]

/-- The upper half of `G8`, mod 2. -/
def up8 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  Matrix.of fun i j => if i < j then (G8 i j : ZMod 2) else if i = j then ((G8 i i / 2 : ℤ) : ZMod 2) else 0

/-- `E8/2E8` with `q₈(u) = ½ uᵀ G8 u`. -/
def q8 (u : Fin 8 → ZMod 2) : ZMod 2 := u ⬝ᵥ (up8 *ᵥ u)

/-- The transvection of `E8/2E8` by the class of a root `ρ`. -/
def T8 (ρ : Fin 8 → ℤ) (u : Fin 8 → ZMod 2) : Fin 8 → ZMod 2 :=
  u + (u ⬝ᵥ (G8.map (Int.cast : ℤ → ZMod 2) *ᵥ fun i => (ρ i : ZMod 2))) • fun i => (ρ i : ZMod 2)

theorem gh_ll' : GH.submatrix (Fin.castAdd 8) (Fin.castAdd 8) = G8 := by decide +kernel
theorem gh_ll (i j : Fin 8) : GH (Fin.castAdd 8 i) (Fin.castAdd 8 j) = G8 i j := by rw [← gh_ll']; rfl
theorem gh_lh : ∀ i j : Fin 8, GH (Fin.castAdd 8 i) (Fin.natAdd 8 j) = 0 := by decide +kernel
theorem gh_hl : ∀ i j : Fin 8, GH (Fin.natAdd 8 i) (Fin.castAdd 8 j) = 0 := by decide +kernel
theorem gh_hh' : GH.submatrix (Fin.natAdd 8) (Fin.natAdd 8) = G8 := by decide +kernel
theorem gh_hh (i j : Fin 8) : GH (Fin.natAdd 8 i) (Fin.natAdd 8 j) = G8 i j := by rw [← gh_hh']; rfl
theorem up_ll' : (up2 GH).submatrix (Fin.castAdd 8) (Fin.castAdd 8) = up8 := by decide +kernel
theorem up_ll (i j : Fin 8) : up2 GH (Fin.castAdd 8 i) (Fin.castAdd 8 j) = up8 i j := by rw [← up_ll']; rfl
theorem up_lh : ∀ i j : Fin 8, up2 GH (Fin.castAdd 8 i) (Fin.natAdd 8 j) = 0 := by decide +kernel
theorem up_hl : ∀ i j : Fin 8, up2 GH (Fin.natAdd 8 i) (Fin.castAdd 8 j) = 0 := by decide +kernel
theorem up_hh' : (up2 GH).submatrix (Fin.natAdd 8) (Fin.natAdd 8) = up8 := by decide +kernel
theorem up_hh (i j : Fin 8) : up2 GH (Fin.natAdd 8 i) (Fin.natAdd 8 j) = up8 i j := by rw [← up_hh']; rfl

section Block

variable {R : Type} [CommRing R]

theorem dot_append (x y x' y' : Fin 8 → R) :
    (Fin.append x y : Fin 16 → R) ⬝ᵥ Fin.append x' y' = x ⬝ᵥ x' + y ⬝ᵥ y' := by
  show ∑ i : Fin (8 + 8), _ = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rfl

/-- A block-diagonal `16 × 16` matrix acts block by block. -/
theorem mulVec_block (M : Matrix (Fin 16) (Fin 16) R) (N : Matrix (Fin 8) (Fin 8) R)
    (hll : ∀ i j : Fin 8, M (Fin.castAdd 8 i) (Fin.castAdd 8 j) = N i j)
    (hlh : ∀ i j : Fin 8, M (Fin.castAdd 8 i) (Fin.natAdd 8 j) = 0)
    (hhl : ∀ i j : Fin 8, M (Fin.natAdd 8 i) (Fin.castAdd 8 j) = 0)
    (hhh : ∀ i j : Fin 8, M (Fin.natAdd 8 i) (Fin.natAdd 8 j) = N i j)
    (x y : Fin 8 → R) : M *ᵥ (Fin.append x y : Fin 16 → R) = Fin.append (N *ᵥ x) (N *ᵥ y) := by
  funext i
  refine Fin.addCases (m := 8) (n := 8) (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    show ∑ j : Fin (8 + 8), M (Fin.castAdd 8 i) j * Fin.append x y j = _
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, hll, hlh, zero_mul, Finset.sum_const_zero, add_zero]
    rfl
  · rw [Fin.append_right]
    show ∑ j : Fin (8 + 8), M (Fin.natAdd 8 i) j * Fin.append x y j = _
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, hhl, hhh, zero_mul, Finset.sum_const_zero, zero_add]
    rfl

theorem append_add_append (x y x' y' : Fin 8 → R) :
    (Fin.append x y : Fin 16 → R) + Fin.append x' y' = Fin.append (x + x') (y + y') := by
  funext i
  refine Fin.addCases (m := 8) (n := 8) (fun i => ?_) (fun i => ?_) i <;>
    simp only [Pi.add_apply, Fin.append_left, Fin.append_right]

theorem smul_append (s : R) (x y : Fin 8 → R) : s • (Fin.append x y : Fin 16 → R) = Fin.append (s • x) (s • y) := by
  funext i
  refine Fin.addCases (m := 8) (n := 8) (fun i => ?_) (fun i => ?_) i <;>
    simp only [Pi.smul_apply, Fin.append_left, Fin.append_right]

end Block

theorem append_lo_hi {R : Type} (c : Fin 16 → R) :
    Fin.append (fun i : Fin 8 => c (Fin.castAdd 8 i)) (fun i : Fin 8 => c (Fin.natAdd 8 i)) = c :=
  Fin.append_castAdd_natAdd

theorem cast_append (x y : Fin 8 → ℤ) :
    (fun i => ((Fin.append x y : Fin 16 → ℤ) i : ZMod 2)) =
      (Fin.append (fun i => (x i : ZMod 2)) (fun i => (y i : ZMod 2)) : Fin 16 → ZMod 2) := by
  funext i
  refine Fin.addCases (m := 8) (n := 8) (fun i => ?_) (fun i => ?_) i <;>
    simp only [Fin.append_left, Fin.append_right]

theorem GH_mulVec (x y : Fin 8 → ℤ) : GH *ᵥ (Fin.append x y : Fin 16 → ℤ) = Fin.append (G8 *ᵥ x) (G8 *ᵥ y) :=
  mulVec_block GH G8 gh_ll gh_lh gh_hl gh_hh x y

theorem GHm_mulVec (x y : Fin 8 → ZMod 2) :
    GH.map (Int.cast : ℤ → ZMod 2) *ᵥ (Fin.append x y : Fin 16 → ZMod 2) =
      Fin.append (G8.map (Int.cast : ℤ → ZMod 2) *ᵥ x) (G8.map (Int.cast : ℤ → ZMod 2) *ᵥ y) :=
  mulVec_block _ _ (fun i j => by simp only [Matrix.map_apply, gh_ll])
    (fun i j => by simp only [Matrix.map_apply, gh_lh, Int.cast_zero])
    (fun i j => by simp only [Matrix.map_apply, gh_hl, Int.cast_zero])
    (fun i j => by simp only [Matrix.map_apply, gh_hh]) x y

theorem upGH_mulVec (x y : Fin 8 → ZMod 2) :
    up2 GH *ᵥ (Fin.append x y : Fin 16 → ZMod 2) = Fin.append (up8 *ᵥ x) (up8 *ᵥ y) :=
  mulVec_block _ _ up_ll up_lh up_hl up_hh x y

/-- **`q(u, w) = q₈(u) + q₈(w)`.** -/
theorem qbar_split (u w : Fin 8 → ZMod 2) : qbar GH (Fin.append u w) = q8 u + q8 w := by
  rw [qbar, upGH_mulVec, dot_append]
  rfl

theorem GH_form (x y : Fin 8 → ℤ) :
    (Fin.append x y : Fin 16 → ℤ) ⬝ᵥ (GH *ᵥ Fin.append x y) = x ⬝ᵥ (G8 *ᵥ x) + y ⬝ᵥ (G8 *ᵥ y) := by
  rw [GH_mulVec, dot_append]

theorem certH_G : certH.G = GH := rfl

/-- A reflection in a root of the low block moves the low half of a line only. -/
theorem Tr_lo (ρ : Fin 8 → ℤ) (u w : Fin 8 → ZMod 2) :
    Tr certH (Fin.append ρ (0 : Fin 8 → ℤ)) (Fin.append u w) = Fin.append (T8 ρ u) w := by
  have hc : (fun i => ((Fin.append ρ (0 : Fin 8 → ℤ) : Fin 16 → ℤ) i : ZMod 2)) =
      (Fin.append (fun i => (ρ i : ZMod 2)) (0 : Fin 8 → ZMod 2) : Fin 16 → ZMod 2) := by
    rw [cast_append]; congr 1
  simp only [Tr, certH_G, hc, GHm_mulVec, dot_append, Matrix.mulVec_zero, dotProduct_zero, add_zero, smul_append,
    smul_zero, append_add_append, T8]

theorem Tr_hi (ρ : Fin 8 → ℤ) (u w : Fin 8 → ZMod 2) :
    Tr certH (Fin.append (0 : Fin 8 → ℤ) ρ) (Fin.append u w) = Fin.append u (T8 ρ w) := by
  have hc : (fun i => ((Fin.append (0 : Fin 8 → ℤ) ρ : Fin 16 → ℤ) i : ZMod 2)) =
      (Fin.append (0 : Fin 8 → ZMod 2) (fun i => (ρ i : ZMod 2)) : Fin 16 → ZMod 2) := by
    rw [cast_append]; congr 1
  simp only [Tr, certH_G, hc, GHm_mulVec, dot_append, Matrix.mulVec_zero, dotProduct_zero, zero_add, smul_append,
    smul_zero, append_add_append, add_zero, T8]

/-! ## 4. The tables for `E8/2E8` -/

set_option maxHeartbeats 4000000 in
def repTable : List (List ℤ) := [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, -1, 0, 0, 0, 0, -2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, -2, -1, 2, 0, 0, -2], [0, 0, 1, 1, -2, -2, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, -2, 0, 1, 0, 0, -2], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, -1, 0, 1, 0, 0, -2], [0, 1, -1, 0, 1, 0, 0, -2], [1, 1, -1, 0, 1, 0, 0, -2], [0, 0, 0, 0, 0, 0, 0, 0], [1, 2, -2, -1, 1, 0, 0, -2], [2, 1, -2, -1, 1, 0, 0, -2], [1, 1, -2, -1, 1, 0, 0, -2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, -1, -1, 1, 0, 0, -2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, -2, -2, 2, 1, 0, -2], [0, 0, 1, 0, -2, -1, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, -2, -1, 2, 1, 0, -2], [0, 1, -2, -1, 2, 1, 0, -2], [1, 1, -2, -1, 2, 1, 0, -2], [0, 0, 1, 1, -2, -1, 0, 2], [1, 0, -1, -1, 2, 1, 0, -2], [0, 1, -1, -1, 2, 1, 0, -2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, -2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, -1, -1, 0, 2], [1, 0, -1, 0, 1, 1, 0, -2], [0, 1, -1, 0, 1, 1, 0, -2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, -2, -1, 1, 1, 0, -2], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, -1, -1, 1, 1, 0, -2], [0, 1, -1, -1, 1, 1, 0, -2], [1, 1, -1, -1, 1, 1, 0, -2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -2, 0, 2, 0, 1, -2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 2, -3, -2, 2, 0, 1, -2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 2, -2, -1, 2, 0, 1, -2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -2, -1, 2, 0, 1, -2], [1, 1, -2, -1, 2, 0, 1, -2], [0, 2, -3, -1, 2, 0, 1, -2], [1, 2, -3, -1, 2, 0, 1, -2], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, -3, -1, 2, 0, 1, -2], [0, 2, -2, 0, 1, 0, 1, -2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -2, 0, 1, 0, 1, -2], [1, 1, -2, 0, 1, 0, 1, -2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -1, 0, 1, 0, 1, -2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 2, -2, -1, 1, 0, 1, -2], [1, 2, -2, -1, 1, 0, 1, -2], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, -2, -1, 1, 0, 1, -2], [0, 0, 0, 0, 0, 0, 0, 0], [1, 2, -3, -1, 1, 0, 1, -2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 2, -2, -2, 2, 1, 1, -2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -2, -2, 2, 1, 1, -2], [1, 1, -2, -2, 2, 1, 1, -2], [0, 2, -3, -2, 2, 1, 1, -2], [1, 2, -3, -2, 2, 1, 1, -2], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, -3, -2, 2, 1, 1, -2], [0, 0, 2, 1, -2, -1, -1, 2], [1, 0, -2, -1, 2, 1, 1, -2], [0, 0, 0, 0, 0, 0, 0, 0], [1, -1, 2, 1, -2, -1, -1, 2], [0, 2, -3, -1, 2, 1, 1, -2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -3, -1, 2, 1, 1, -2], [1, 1, -3, -1, 2, 1, 1, -2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -2, 0, 1, 1, 1, -2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, -1, -1, -1, 2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -1, 0, 1, 1, 1, -2], [1, -1, 1, 0, -1, -1, -1, 2], [0, 2, -2, -1, 1, 1, 1, -2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -2, -1, 1, 1, 1, -2], [1, 1, -2, -1, 1, 1, 1, -2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -1, -1, 1, 1, 1, -2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, -2, 0, 0, 0, 0, -1], [0, 0, 1, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 2, -2, -1, 0, 0, 0, -1], [2, 1, -2, -1, 0, 0, 0, -1], [1, 1, -2, -1, 0, 0, 0, -1], [2, 0, -1, -1, 0, 0, 0, -1], [1, 0, -1, -1, 0, 0, 0, -1], [0, 1, -1, -1, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, -1, 0, 0, -1], [0, 1, 0, 0, -1, 0, 0, -1], [1, 1, 0, 0, -1, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, -1, 0, -1, 0, 0, -1], [0, 0, 0, 1, -1, 0, 0, -1], [1, 0, 0, 1, -1, 0, 0, -1], [0, 1, 0, 1, -1, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, -1, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 2, -2, 0, 0, -1, 0, -1], [2, 1, -2, 0, 0, -1, 0, -1], [1, 1, -2, 0, 0, -1, 0, -1], [2, 0, -1, 0, 0, -1, 0, -1], [1, 0, -1, 0, 0, -1, 0, -1], [0, 1, -1, 0, 0, -1, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0], [2, 2, -2, -1, 0, -1, 0, -1], [1, 2, -2, -1, 0, -1, 0, -1], [2, 1, -2, -1, 0, -1, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 2, -1, -1, 0, -1, 0, -1], [2, 1, -1, -1, 0, -1, 0, -1], [1, 1, -1, -1, 0, -1, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, -1, -1, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0], [1, 2, -1, 0, -1, -1, 0, -1], [2, 1, -1, 0, -1, -1, 0, -1], [1, 1, -1, 0, -1, -1, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 1, -1, -1, 0, -1], [0, 1, 0, 1, -1, -1, 0, -1], [1, 1, 0, 1, -1, -1, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, -1, 1, -1, -1, 0, -1], [0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0], [2, -1, 0, 0, 0, 0, -1, -1], [1, -1, 0, 0, 0, 0, -1, -1], [2, 0, -1, 0, 0, 0, -1, -1], [1, 0, -1, 0, 0, 0, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, -1, 0, 0, 0, -1, -1], [2, 0, 0, -1, 0, 0, -1, -1], [1, 0, 0, -1, 0, 0, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, -1, 0, 0, -1, -1], [2, 0, -1, -1, 0, 0, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [2, 1, -1, -1, 0, 0, -1, -1], [1, 1, -1, -1, 0, 0, -1, -1], [2, 0, 0, 0, -1, 0, -1, -1], [1, 0, 0, 0, -1, 0, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, -1, 0, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, -1, 0, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 1, -1, 0, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, -1, 0, -1, -1], [1, 0, 1, 1, -1, 0, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [1, -1, 1, 1, -1, 0, -1, -1], [2, 0, 0, 0, 0, -1, -1, -1], [1, 0, 0, 0, 0, -1, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, -1, -1, -1], [2, 0, -1, 0, 0, -1, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [2, 1, -1, 0, 0, -1, -1, -1], [1, 1, -1, 0, 0, -1, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 1, 0, -1, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [2, 1, -1, -1, 0, -1, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, -1, -1, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [2, 1, 0, 0, -1, -1, -1, -1], [1, 1, 0, 0, -1, -1, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [2, 1, -1, 0, -1, -1, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 1, -1, -1, -1, -1], [1, 0, 0, 1, -1, -1, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 1, -1, -1, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 1, -1, -1, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]]

set_option maxHeartbeats 4000000 in
def rootTable : List (List ℤ) := [[0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [1, 0, -1, 0, 0, 0, 0, 0], [0, 1, -1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, -1, 0, 0, 0, 0], [0, 1, 0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, -1, -1, 0, 0, 0, 0], [0, 1, -1, -1, 0, 0, 0, 0], [1, 1, -1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [1, 0, 0, 0, -1, 0, 0, 0], [0, 1, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, -1, 0, 0, 0], [1, 0, -1, -1, 1, 0, 0, 0], [0, 1, -1, -1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, -1, 0, 0], [0, 1, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, -1, 0, 0, -1, 0, 0], [0, 1, -1, 0, 0, -1, 0, 0], [1, 1, -1, 0, 0, -1, 0, 0], [0, 0, 0, 1, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, -1, -1, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, -1, -1, 0, 0], [0, 1, 0, 0, -1, -1, 0, 0], [1, 1, 0, 0, -1, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, -1, 0, -1, -1, 0, 0], [0, 0, 0, 1, -1, -1, 0, 0], [1, 0, 0, 1, -1, -1, 0, 0], [0, 1, 0, 1, -1, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, -1, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0, -1, 0], [0, 0, 1, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -1, 0, 0, 0, 1, 0], [1, -1, 1, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, -1, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -1, -1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, -1, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, -1, 0, -1, 0], [1, 0, 1, 0, -1, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, -1, 1, 0, -1, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -2, -1, 1, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, -1, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -1, -1, 1, 0, 1, 0], [1, -1, 1, 1, -1, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, -1, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -1, 0, 0, -1, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -2, -1, 2, 1, 1, -2], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 1, -2, -1, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, -1, -1, -1, 0], [1, 0, 0, 0, -1, -1, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, -1, -1, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, -1, -1, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 1, -1, -1, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, -1, -1, -1, 0], [1, 0, 1, 1, -1, -1, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, -1, 1, 1, -1, -1, -1, 0], [0, 0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0, -1], [0, 1, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, -1, 0, 0, 0, 0, -1], [0, 1, -1, 0, 0, 0, 0, -1], [1, 1, -1, 0, 0, 0, 0, -1], [0, 0, 0, 1, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, -1, -1, 0, 0, 0, -1], [0, 0, 0, 0, 1, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, -1, 0, 0, 1], [1, 0, -1, 0, 1, 0, 0, -1], [0, 1, -1, 0, 1, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, -2, -1, 1, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, -1, -1, 1, 0, 0, -1], [0, 1, -1, -1, 1, 0, 0, -1], [1, 1, -1, -1, 1, 0, 0, -1], [0, 0, 0, 0, 0, 1, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, -1, 0, 0, -1, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, -1, 2, 1, -2, -1, -2, 1], [0, 0, 1, 1, -2, -1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, -1], [1, 0, 0, 0, -1, -1, 0, 1], [0, 1, 0, 0, -1, -1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, -1, -1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, -1, -1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, -1, -1, 0, 1], [1, 0, -1, -1, 1, 1, 0, -1], [0, 1, -1, -1, 1, 1, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -1, 0, 0, 0, 1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -2, -1, 2, 0, 1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 1, -2, -2, -1, 1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -2, 0, 1, 0, 1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, -1, 0, -1, 1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -1, 0, 1, 0, 1, -1], [1, -1, 1, 0, -1, 0, -1, 1], [0, 2, -2, -1, 1, 0, 1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -2, -1, 1, 0, 1, -1], [1, 1, -2, -1, 1, 0, 1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -1, -1, 1, 0, 1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -2, -2, 2, 1, 1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, -2, -1, -1, 1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 1, -2, -1, -1, 1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -2, -1, 2, 1, 1, -1], [1, -1, 2, 1, -2, -1, -1, 1], [0, 0, 1, 1, -2, -1, -1, 1], [1, 0, 1, 1, -2, -1, -1, 1], [0, 0, 0, 0, 0, 0, 0, 0], [1, -1, 1, 1, -2, -1, -1, 1], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, -1, -1, -1, 1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, -1, -1, -1, 1], [1, 0, 1, 0, -1, -1, -1, 1], [0, 0, 0, 0, 0, 0, 0, 0], [1, -1, 1, 0, -1, -1, -1, 1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -2, -1, 1, 1, 1, -1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, -1, -1, -1, 1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -1, -1, 1, 1, 1, -1], [1, -1, 1, 1, -1, -1, -1, 1]]

set_option maxHeartbeats 4000000 in
def wordRoots : List (List ℤ) := [[0, 1, -2, -2, 2, 1, 1, -1], [0, 1, -2, -1, 1, 0, 1, -1], [0, 1, -2, -1, 1, 0, 1, 0], [0, 1, -2, -1, 1, 1, 1, -1], [0, 1, -2, -1, 2, 0, 1, -1], [0, 1, -2, -1, 2, 1, 1, -2], [0, 1, -2, -1, 2, 1, 1, -1], [0, 1, -2, 0, 1, 0, 1, -1], [0, 1, -1, -1, 0, 0, 0, 0], [0, 1, -1, -1, 0, 0, 1, 0], [0, 1, -1, -1, 1, 0, 0, -1], [0, 1, -1, -1, 1, 0, 0, 0], [0, 1, -1, -1, 1, 0, 1, -1], [0, 1, -1, -1, 1, 0, 1, 0], [0, 1, -1, -1, 1, 1, 0, -1], [0, 1, -1, -1, 1, 1, 1, -1], [0, 1, -1, 0, 0, -1, 0, 0], [0, 1, -1, 0, 0, -1, 1, 0], [0, 1, -1, 0, 0, 0, 0, -1], [0, 1, -1, 0, 0, 0, 0, 0], [0, 1, -1, 0, 0, 0, 1, -1], [0, 1, -1, 0, 0, 0, 1, 0], [0, 1, -1, 0, 1, 0, 0, -1], [0, 1, -1, 0, 1, 0, 1, -1], [0, 1, 0, -1, 0, 0, 0, 0], [0, 1, 0, 0, -1, -1, 0, 0], [0, 1, 0, 0, -1, -1, 0, 1], [0, 1, 0, 0, -1, 0, 0, 0], [0, 1, 0, 0, 0, -1, 0, 0], [0, 1, 0, 0, 0, 0, 0, -1], [0, 1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 1, -1, -1, 0, 0], [1, 0, -1, -1, 0, 0, 0, 0], [1, 0, -1, -1, 1, 0, 0, -1], [1, 0, -1, -1, 1, 0, 0, 0], [1, 0, -1, -1, 1, 1, 0, -1], [1, 0, -1, 0, 0, -1, 0, 0], [1, 0, -1, 0, 0, 0, 0, -1], [1, 0, -1, 0, 0, 0, 0, 0], [1, 0, -1, 0, 1, 0, 0, -1], [1, 0, 0, -1, 0, 0, -1, 0], [1, 0, 0, -1, 0, 0, 0, 0], [1, 0, 0, 0, -1, -1, -1, 0], [1, 0, 0, 0, -1, -1, -1, 1], [1, 0, 0, 0, -1, -1, 0, 0], [1, 0, 0, 0, -1, -1, 0, 1], [1, 0, 0, 0, -1, 0, -1, 0], [1, 0, 0, 0, -1, 0, 0, 0], [1, 0, 0, 0, 0, -1, -1, 0], [1, 0, 0, 0, 0, -1, 0, 0], [1, 0, 0, 0, 0, 0, -1, -1], [1, 0, 0, 0, 0, 0, -1, 0], [1, 0, 0, 0, 0, 0, 0, -1], [1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 1, -1, -1, -1, 0], [1, 0, 0, 1, -1, -1, 0, 0], [1, 0, 1, 0, -2, -1, -1, 1], [1, 0, 1, 0, -1, -1, -1, 0], [1, 0, 1, 0, -1, -1, -1, 1], [1, 0, 1, 0, -1, 0, -1, 0], [1, 0, 1, 1, -2, -2, -1, 1], [1, 0, 1, 1, -2, -1, -1, 0], [1, 0, 1, 1, -2, -1, -1, 1], [1, 0, 1, 1, -1, -1, -1, 0]]

set_option maxHeartbeats 4000000 in
def wordTable : List (List ℕ) := [[], [], [], [], [], [], [], [33, 25], [], [], [], [37, 16], [37, 49], [], [], [], [], [], [], [52, 31], [], [35], [14], [37, 31], [], [45], [26], [52, 25], [], [], [], [37, 25], [], [], [], [37, 8], [37, 41], [], [], [], [], [52], [29], [37, 19], [37, 53], [37], [18], [], [37, 34], [], [], [], [52, 34], [33], [10], [], [], [], [], [52, 27], [], [39], [22], [37, 27], [], [], [6], [], [], [62], [], [], [50, 49], [], [0], [50, 28], [50, 36], [56], [], [50, 16], [50, 55], [], [3], [50, 31], [], [], [15], [], [50, 44], [43], [], [50, 25], [], [58], [], [], [50, 41], [], [4], [50, 24], [50, 32], [60], [], [50, 8], [50, 53], [50], [], [50, 30], [50, 38], [], [20], [50, 19], [], [], [1], [], [50, 34], [], [12], [50, 11], [50, 47], [], [7], [50, 27], [], [], [23], [], [], [], [], [5, 51], [5, 21], [], [], [], [], [49], [28], [5, 40], [5, 9], [36], [16], [], [], [55], [31], [5, 46], [], [], [], [5, 59], [5, 2], [44], [25], [], [5, 13], [], [], [], [], [41], [24], [5, 48], [5, 17], [32], [8], [], [], [53], [30], [], [], [38], [19], [5, 61], [], [], [], [5, 42], [], [34], [11], [5, 57], [], [47], [27], [5, 54], [], [], [], [5, 63], [5, 30], [], [5], [5, 53], [5, 19], [61], [], [5, 38], [5, 24], [48], [], [5, 41], [5, 8], [], [17], [5, 32], [5, 27], [54], [], [5, 47], [], [63], [], [], [], [42], [], [], [5, 11], [57], [], [5, 34], [5, 28], [40], [], [5, 49], [5, 16], [], [9], [5, 36], [], [51], [], [], [], [], [21], [], [5, 25], [], [2], [5, 44], [], [], [13], [], [5, 31], [46], [], [5, 55], [], [59], [], []]

/-- The index of `u ∈ 𝔽₂⁸` in the tables. -/
def code (u : Fin 8 → ZMod 2) : ℕ := ∑ i : Fin 8, (u i).val * 2 ^ (i : ℕ)

/-- A norm-4 vector in each singular class. -/
def toVec8 (l : List ℤ) : Fin 8 → ℤ := fun i => l.getD i 0

def rep (u : Fin 8 → ZMod 2) : Fin 8 → ℤ := toVec8 (repTable.getD (code u) [])

/-- A root in each nonsingular class. -/
def rootOf (u : Fin 8 → ZMod 2) : Fin 8 → ℤ := toVec8 (rootTable.getD (code u) [])

/-- The `k`-th root of the words. -/
def wordRoot (k : ℕ) : Fin 8 → ℤ := toVec8 (wordRoots.getD k [])

/-- A word of roots carrying `u0` to `u`. -/
def wordOf (u : Fin 8 → ZMod 2) : List (Fin 8 → ℤ) := (wordTable.getD (code u) []).map wordRoot

/-- The singular nonzero classes of `E8/2E8`. -/
def S8 : Finset (Fin 8 → ZMod 2) := univ.filter fun u => u ≠ 0 ∧ q8 u = 0

/-- The nonsingular classes. -/
def R8 : Finset (Fin 8 → ZMod 2) := univ.filter fun u => q8 u = 1

/-- The base point: the low half of `RH.D16Rung.c2`. -/
def u0 : Fin 8 → ZMod 2 := ![0, 0, 0, 1, 0, 1, 0, 1]

/-- A word of reflections applied to a class. -/
def applyWord (l : List (Fin 8 → ℤ)) (u : Fin 8 → ZMod 2) : Fin 8 → ZMod 2 := l.foldl (fun x ρ => T8 ρ x) u

theorem card_S8 : S8.card = 135 := by decide +kernel
theorem card_R8 : R8.card = 120 := by decide +kernel
theorem rep_ok : ∀ u : Fin 8 → ZMod 2, u ∈ S8 → rep u ⬝ᵥ (G8 *ᵥ rep u) = 4 ∧ (fun i => (rep u i : ZMod 2)) = u := by decide +kernel
theorem root_ok : ∀ u : Fin 8 → ZMod 2, u ∈ R8 → rootOf u ⬝ᵥ (G8 *ᵥ rootOf u) = 2 ∧ (fun i => (rootOf u i : ZMod 2)) = u := by
  decide +kernel
theorem wordRoots_ok : ∀ k : Fin 64, wordRoot k ⬝ᵥ (G8 *ᵥ wordRoot k) = 2 := by decide +kernel
theorem word_ok : ∀ u : Fin 8 → ZMod 2, u ∈ S8 → applyWord (wordOf u) u0 = u := by decide +kernel
theorem wordTable_lt : ∀ u : Fin 8 → ZMod 2, ∀ k ∈ wordTable.getD (code u) [], k < 64 := by decide +kernel
theorem c2_eq : c2 = Fin.append u0 u0 := by decide +kernel
theorem q8_zero : q8 0 = 0 := by decide

/-! ## 5. The classes of the lines of `(E8 ⊕ E8)/2` -/

/-- The low and high halves of a line. -/
def lo (c : Fin 16 → ZMod 2) : Fin 8 → ZMod 2 := fun i => c (Fin.castAdd 8 i)
def hi (c : Fin 16 → ZMod 2) : Fin 8 → ZMod 2 := fun i => c (Fin.natAdd 8 i)

theorem lo_append (u w : Fin 8 → ZMod 2) : lo (Fin.append u w) = u := funext fun i => Fin.append_left u w i
theorem hi_append (u w : Fin 8 → ZMod 2) : hi (Fin.append u w) = w := funext fun i => Fin.append_right u w i
theorem append_lo_hi' (c : Fin 16 → ZMod 2) : Fin.append (lo c) (hi c) = c := Fin.append_castAdd_natAdd

theorem zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

theorem append_zero : (Fin.append (0 : Fin 8 → ZMod 2) (0 : Fin 8 → ZMod 2) : Fin 16 → ZMod 2) = 0 := by
  funext i
  refine Fin.addCases (m := 8) (n := 8) (fun i => ?_) (fun i => ?_) i <;>
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply]

/-- A vector reducing to `c` mod 2 is `liftZ c` plus twice a lattice vector. -/
theorem lift_of_mod {α : Fin 16 → ℤ} {c : Fin 16 → ZMod 2} (hmod : (fun i => (α i : ZMod 2)) = c) :
    ∃ za ∈ constrA H2, α ᵥ* BH = liftZ c ᵥ* BH + (2 : ℤ) • za := by
  have hd : ∀ i, (2 : ℤ) ∣ α i - liftZ c i := fun i => by
    have h2 : ((α i - liftZ c i : ℤ) : ZMod 2) = 0 := by
      have := congrFun hmod i
      push_cast
      rw [this]
      simp [liftZ]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h2
  choose δ hδ using hd
  refine ⟨δ ᵥ* BH, certH.mem δ, ?_⟩
  have : α = liftZ c + (2 : ℤ) • δ := funext fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hδ i]
  rw [this, add_vecMul, smul_vecMul]

/-- **A line whose class holds a vector with `½ αᵀ G α = 2`, i.e. `½ a · a = 4`, has a 2-neighbour isometric to
`E8 ⊕ E8`.** -/
theorem class2_of_alpha {c : Fin 16 → ZMod 2} (hc : c ∈ lines2 GH) (α : Fin 16 → ℤ) (hα : α ⬝ᵥ (GH *ᵥ α) = 4)
    (hmod : (fun i => (α i : ZMod 2)) = c) : Class2 certH c := by
  obtain ⟨v, hv⟩ := certH.exists_lift2 hc
  have haa : (α ᵥ* BH) ⬝ᵥ (α ᵥ* BH) = 8 := by
    rw [show BH = certH.B from rfl, certH.dot, certH_G, hα]; norm_num
  exact ⟨v, hv, isIsom_of_norm4 certH (lift_of_mod hmod) haa hv⟩

theorem root_lo (ρ : Fin 8 → ℤ) (hρ : ρ ⬝ᵥ (G8 *ᵥ ρ) = 2) :
    (Fin.append ρ (0 : Fin 8 → ℤ) : Fin 16 → ℤ) ⬝ᵥ (certH.G *ᵥ Fin.append ρ (0 : Fin 8 → ℤ)) = 2 := by
  rw [certH_G, GH_form, hρ]; simp

theorem root_hi (ρ : Fin 8 → ℤ) (hρ : ρ ⬝ᵥ (G8 *ᵥ ρ) = 2) :
    (Fin.append (0 : Fin 8 → ℤ) ρ : Fin 16 → ℤ) ⬝ᵥ (certH.G *ᵥ Fin.append (0 : Fin 8 → ℤ) ρ) = 2 := by
  rw [certH_G, GH_form, hρ]; simp

/-- Reflections in roots of the low block keep the class. -/
theorem class2_word_lo (l : List (Fin 8 → ℤ)) (hl : ∀ ρ ∈ l, ρ ⬝ᵥ (G8 *ᵥ ρ) = 2) (u w : Fin 8 → ZMod 2) :
    Class2 certH (Fin.append (applyWord l u) w) ↔ Class2 certH (Fin.append u w) := by
  induction l generalizing u with
  | nil => rfl
  | cons ρ l ih =>
    have hρ := hl ρ (List.mem_cons_self ..)
    rw [show applyWord (ρ :: l) u = applyWord l (T8 ρ u) from rfl,
      ih (fun ρ' h => hl ρ' (List.mem_cons_of_mem _ h)), ← Tr_lo, class2_Tr certH (root_lo ρ hρ)]

theorem class2_word_hi (l : List (Fin 8 → ℤ)) (hl : ∀ ρ ∈ l, ρ ⬝ᵥ (G8 *ᵥ ρ) = 2) (u w : Fin 8 → ZMod 2) :
    Class2 certH (Fin.append u (applyWord l w)) ↔ Class2 certH (Fin.append u w) := by
  induction l generalizing w with
  | nil => rfl
  | cons ρ l ih =>
    have hρ := hl ρ (List.mem_cons_self ..)
    rw [show applyWord (ρ :: l) w = applyWord l (T8 ρ w) from rfl,
      ih (fun ρ' h => hl ρ' (List.mem_cons_of_mem _ h)), ← Tr_hi, class2_Tr certH (root_hi ρ hρ)]

theorem wordOf_roots (u : Fin 8 → ZMod 2) : ∀ ρ ∈ wordOf u, ρ ⬝ᵥ (G8 *ᵥ ρ) = 2 := by
  intro ρ hρ
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hρ
  exact wordRoots_ok ⟨k, wordTable_lt u k hk⟩

/-- **The 135² lines with both halves singular are one orbit, that of the `D16⁺` line `c2`.** -/
theorem not_class2_of_S8 {u w : Fin 8 → ZMod 2} (hu : u ∈ S8) (hw : w ∈ S8) :
    ¬ Class2 certH (Fin.append u w) := by
  rw [← word_ok u hu, class2_word_lo _ (wordOf_roots u), ← word_ok w hw, class2_word_hi _ (wordOf_roots w),
    ← c2_eq]
  exact d16_two_neighbour.2.2.2

/-- **The classes of the singular lines of `(E8 ⊕ E8)/2`**: the 2-neighbour is isometric to `E8 ⊕ E8` unless both
halves are singular and nonzero, and then it is `D16⁺`. -/
theorem class2_certH_iff {c : Fin 16 → ZMod 2} (hc : c ∈ lines2 GH) :
    Class2 certH c ↔ ¬ (lo c ∈ S8 ∧ hi c ∈ S8) := by
  constructor
  · rintro h ⟨hu, hw⟩
    exact not_class2_of_S8 hu hw (by rwa [append_lo_hi'])
  · intro hnot
    have hc' := hc
    simp only [lines2, Finset.mem_filter, Finset.mem_univ, true_and] at hc'
    obtain ⟨hne, hq⟩ := hc'
    rw [← append_lo_hi' c, qbar_split] at hq
    set u := lo c
    set w := hi c
    have hcu : c = Fin.append u w := (append_lo_hi' c).symm
    by_cases hu0 : u = 0
    · have hw0 : w ≠ 0 := fun h => hne (by rw [hcu, hu0, h, append_zero])
      have hwS : w ∈ S8 := by
        simp only [S8, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hw0, ?_⟩
        rw [hu0, q8_zero, zero_add] at hq
        exact hq
      obtain ⟨h4, hm⟩ := rep_ok w hwS
      refine class2_of_alpha hc (Fin.append (0 : Fin 8 → ℤ) (rep w)) ?_ ?_
      · rw [GH_form, h4]; simp
      · rw [cast_append, hm, hcu, hu0]; congr 1
    by_cases hw0 : w = 0
    · have huS : u ∈ S8 := by
        simp only [S8, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hu0, ?_⟩
        rw [hw0, q8_zero, add_zero] at hq
        exact hq
      obtain ⟨h4, hm⟩ := rep_ok u huS
      refine class2_of_alpha hc (Fin.append (rep u) (0 : Fin 8 → ℤ)) ?_ ?_
      · rw [GH_form, h4]; simp
      · rw [cast_append, hm, hcu, hw0]; congr 1
    · have hqq : q8 u = q8 w := by
        have : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
        exact this _ _ hq
      rcases zmod2_cases (q8 u) with h0 | h1
      · exfalso
        apply hnot
        refine ⟨?_, ?_⟩ <;> simp only [S8, Finset.mem_filter, Finset.mem_univ, true_and]
        · exact ⟨hu0, h0⟩
        · exact ⟨hw0, hqq ▸ h0⟩
      · have huR : u ∈ R8 := by simp only [R8, Finset.mem_filter, Finset.mem_univ, true_and]; exact h1
        have hwR : w ∈ R8 := by simp only [R8, Finset.mem_filter, Finset.mem_univ, true_and]; exact hqq ▸ h1
        obtain ⟨h2u, hmu⟩ := root_ok u huR
        obtain ⟨h2w, hmw⟩ := root_ok w hwR
        refine class2_of_alpha hc (Fin.append (rootOf u) (rootOf w)) ?_ ?_
        · rw [GH_form, h2u, h2w]; norm_num
        · rw [cast_append, hmu, hmw, hcu]

/-! ## 6. The table -/

theorem count2_certH_one : count2 certH 1 = 18225 := by
  classical
  have key : ∀ c ∈ lines2 certH.G, InClass2 certH c 1 ↔ (lo c ∈ S8 ∧ hi c ∈ S8) := by
    intro c hc
    simp only [InClass2, show (1 : Fin 2) ≠ 0 by decide, if_false]
    rw [class2_certH_iff hc, not_not]
  unfold count2
  rw [Finset.filter_congr key, show (18225 : ℕ) = (S8 ×ˢ S8).card by rw [Finset.card_product, card_S8]]
  refine Finset.card_bij' (fun c _ => (lo c, hi c)) (fun p _ => Fin.append p.1 p.2) ?_ ?_ ?_ ?_
  · intro c hc
    exact Finset.mem_product.2 (Finset.mem_filter.1 hc).2
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    have h1' := h1
    have h2' := h2
    simp only [S8, Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · intro h
      apply h1'.1
      rw [← lo_append p.1 p.2, h]
      rfl
    · rw [certH_G, qbar_split, h1'.2, h2'.2, add_zero]
    · rw [lo_append, hi_append]
      exact ⟨h1, h2⟩
  · intro c _
    exact append_lo_hi' c
  · intro p _
    exact Prod.ext (lo_append _ _) (hi_append _ _)

/-- **The first row of the 2-neighbour table, from the lattice**: `14670` lines of `(E8 ⊕ E8)/2` have a 2-neighbour
isometric to `E8 ⊕ E8` and `18225` have `D16⁺`. -/
theorem count2_certH : count2 certH 0 = 14670 ∧ count2 certH 1 = 18225 := by
  have h := count2_row certH
  rw [count2_certH_one, d16Neighbours_two] at h
  refine ⟨?_, count2_certH_one⟩
  rw [Nat.eq_sub_of_add_eq h]

/-- The lattice's own row is the measured one, `RH.GluedGenus.nbr16Two 0`. -/
theorem count2_certH_eq_measured : count2 certH 0 = nbr16Two 0 0 ∧ count2 certH 1 = nbr16Two 0 1 := by
  rw [count2_certH.1, count2_certH.2]
  exact ⟨rfl, rfl⟩

/-- **`CountCL`'s value at 2 from the lattice**: `count2 certH 1 = 405 (1 + 2 + 4 + 8)(1 + 2¹¹ − τ(2))/691`. -/
theorem countCL_two_lattice :
    (count2 certH 1 : ℚ) = 405 * ((1 + 2 + 2 ^ 2 + 2 ^ 3) * (1 + (2 : ℚ) ^ 11 - tau 2)) / 691 := by
  rw [count2_certH_eq_measured.2]
  exact count_two_vendored

/-- **`τ(2)` from the 2-neighbours of `E8 ⊕ E8`**: `τ(2) = 1 + 2¹¹ − 691 · count / (405 · 15) = −24`. -/
theorem tau_two_of_lattice :
    (tau 2 : ℚ) = 1 + (2 : ℚ) ^ 11 - 691 * (count2 certH 1 : ℚ) / (405 * (1 + 2 + 2 ^ 2 + 2 ^ 3)) ∧
      (tau 2 : ℚ) = -24 := by
  rw [count2_certH_one]
  rw [show (tau 2 : ℚ) = -24 by exact_mod_cast tau_two_vendored]
  norm_num

end RH.D16Rung

#print axioms RH.D16Rung.rootRefl_dot_r
#print axioms RH.D16Rung.rootRefl_dot
#print axioms RH.D16Rung.rootRefl_rootRefl
#print axioms RH.D16Rung.toQ_rootRefl
#print axioms RH.D16Rung.toQ_dot_r_two
#print axioms RH.D16Rung.rootRefl_mem
#print axioms RH.D16Rung.nbr2_rootRefl
#print axioms RH.D16Rung.cast_dot_G
#print axioms RH.D16Rung.isLift2_rootRefl
#print axioms RH.D16Rung.Tr_Tr
#print axioms RH.D16Rung.class2_Tr
#print axioms RH.D16Rung.refl_toQ_formula
#print axioms RH.D16Rung.nbr2_eq_refl4
#print axioms RH.D16Rung.isIsom_of_norm4
#print axioms RH.D16Rung.gh_ll'
#print axioms RH.D16Rung.gh_ll
#print axioms RH.D16Rung.gh_lh
#print axioms RH.D16Rung.gh_hl
#print axioms RH.D16Rung.gh_hh'
#print axioms RH.D16Rung.gh_hh
#print axioms RH.D16Rung.up_ll'
#print axioms RH.D16Rung.up_ll
#print axioms RH.D16Rung.up_lh
#print axioms RH.D16Rung.up_hl
#print axioms RH.D16Rung.up_hh'
#print axioms RH.D16Rung.up_hh
#print axioms RH.D16Rung.dot_append
#print axioms RH.D16Rung.mulVec_block
#print axioms RH.D16Rung.append_add_append
#print axioms RH.D16Rung.smul_append
#print axioms RH.D16Rung.append_lo_hi
#print axioms RH.D16Rung.cast_append
#print axioms RH.D16Rung.GH_mulVec
#print axioms RH.D16Rung.GHm_mulVec
#print axioms RH.D16Rung.upGH_mulVec
#print axioms RH.D16Rung.qbar_split
#print axioms RH.D16Rung.GH_form
#print axioms RH.D16Rung.certH_G
#print axioms RH.D16Rung.Tr_lo
#print axioms RH.D16Rung.Tr_hi
#print axioms RH.D16Rung.card_S8
#print axioms RH.D16Rung.card_R8
#print axioms RH.D16Rung.rep_ok
#print axioms RH.D16Rung.root_ok
#print axioms RH.D16Rung.wordRoots_ok
#print axioms RH.D16Rung.word_ok
#print axioms RH.D16Rung.wordTable_lt
#print axioms RH.D16Rung.c2_eq
#print axioms RH.D16Rung.q8_zero
#print axioms RH.D16Rung.lo_append
#print axioms RH.D16Rung.hi_append
#print axioms RH.D16Rung.append_lo_hi'
#print axioms RH.D16Rung.zmod2_cases
#print axioms RH.D16Rung.append_zero
#print axioms RH.D16Rung.lift_of_mod
#print axioms RH.D16Rung.class2_of_alpha
#print axioms RH.D16Rung.root_lo
#print axioms RH.D16Rung.root_hi
#print axioms RH.D16Rung.class2_word_lo
#print axioms RH.D16Rung.class2_word_hi
#print axioms RH.D16Rung.wordOf_roots
#print axioms RH.D16Rung.not_class2_of_S8
#print axioms RH.D16Rung.class2_certH_iff
#print axioms RH.D16Rung.count2_certH_one
#print axioms RH.D16Rung.count2_certH
#print axioms RH.D16Rung.count2_certH_eq_measured
#print axioms RH.D16Rung.countCL_two_lattice
#print axioms RH.D16Rung.tau_two_of_lattice
