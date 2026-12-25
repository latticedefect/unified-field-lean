import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.QuadricLines
import Vendor.Whole.Dec24.D16Rung.Reciprocity
import Vendor.Whole.Dec15.HurwitzShtuka.HurwitzShtuka
import Vendor.Whole.Dec16.OctavianLift.OctavianLift

/-!
# The `p`-neighbours of every even unimodular lattice are the lines of its quadric

Tom, 2026-12-24: "yeah I wouldn't just focus on 167 and brandt".

A lattice is given by its Gram matrix: `L = ℤⁿ ⊂ ℚⁿ` with `B(x, y) = xᵀ G y`, `G` integral, symmetric, with even diagonal
(`EvenGram`; so `q(x) = ½ xᵀ G x = xᵀ U x` is integral, `U` the upper half of `G`), unimodular when `det G = 1`. Every
even unimodular lattice of every rank is one (its Gram matrix in any basis), at every prime.

* **`L/pL` is the quadric of `q` mod `p`** (`EvenGram.U_add`, `Ubar_add`, `det_Gbar`, `qf_red`): `Ū + Ūᵀ = Ḡ`,
  `det Ḡ = 1`, and `q(x) mod p = q̄(x mod p)`.
* **Its isotropic lines** (`gram_lines_odd`, `gram_lines_lagrangian`): at every odd prime, in every rank `n ≡ 0 mod 4`,
  `(p − 1) · photonCount n p` nonzero isotropic vectors (`RH.PlaneJoins.split_photonCount`); at every prime, `2`
  included, the same whenever `L/pL` has a half-rank totally singular subspace (`RH.PlaneJoins.lagrangian_photonCount`).
* **Lines are neighbours** (`nbrG`, `IsAdm`, `exists_adm`, `nbrG_eq_of_line`, `inf_nbrG`, `line_of_nbrG_eq`,
  `NbSet`): every nonzero isotropic `ξ ∈ L/pL` has an admissible lift `v` (`v ≡ ξ`, `p² ∣ q(v)`), Kneser's neighbour
  `L' = {x : p ∣ B(x, v)} + ℤ v/p` (`RH.AbsoluteShtuka.kneserL'`) depends only on the line of `ξ`, `L ∩ L'` is
  `{x : p ∣ B(x, v)}`, and distinct lines give distinct neighbours. Every prime, every rank.
* **The count** (`card_lines_eq`, `card_nbSet_odd`, `card_nbSet_lagrangian`): the nonzero isotropic vectors are
  `(p − 1)` times the neighbours, so the number of `p`-neighbours of every even unimodular lattice of rank `4j` is
  `photonCount (4j) p` at every odd prime, and at every prime where `L/pL` has a half-rank totally singular subspace.
* **Each line is a Kneser step** (`exists_prim_adm`, `kneser_of_line`): the lift can be taken with `B(y, v) = 1` for
  some `y ∈ L`, so the line is a `RH.AbsoluteShtuka.KneserData` with that neighbour, and `kneser_shtuka` gives
  `[L : L ∩ L'] = [L' : L ∩ L'] = p` with `L'` integral and even.
* **The neighbours are even unimodular** (`lat_unimodular`, `nbrG_unimodular`): `ℤⁿ` is its own dual for `B` when
  `det G = 1`, and so is every neighbour `nbrG v`; with `kneser_of_line` each member of `NbSet` is an even unimodular
  lattice `L'` with `[L : L ∩ L'] = [L' : L ∩ L'] = p`.
* **Joins** (`det_cartanE8`, `e8_count`, `rank4_lines`, `photonCount_boosts`, `nbSet_boosts`): the `E8` Cartan matrix
  `RH.Connect.Octavians.cartanE8` (`det = 1` from `RH.OctavianLift.cartan_mul_inv` and `rootMat_mul_transpose`):
  `e8Neighbours p` neighbours at every odd prime (`RH.HurwitzShtuka.e8Neighbours_eq`); in every rank `2(k + 1)`,
  `photonCount = p^k Σ_{j ≤ k} 2 cosh (j log p)` (`RH.PlaneJoins.count_boosts` is `k = 7, 11, 15`), so the neighbours of
  every even unimodular lattice are a sum of boost traces; rank 4: every even form of rank 4
  with `det G` a nonzero square mod `p` (the trace form of an order whose discriminant is prime to `p`) has
  `(p − 1)(p + 1)²` nonzero isotropic vectors, `(p + 1)²` lines (`RH.HurwitzShtuka.d4_isotropic_count` is `D₄`).

Not here: `p = 2` without the totally singular subspace (it is the Arf invariant of `L/2L`, which needs rank `≡ 0 mod 8`
and Milgram's formula); the rank `≡ 0 mod 4` of an even unimodular lattice (assumed as `Even (k + 1)` in rank `2(k + 1)`);
that every lattice `L'` with `[L : L ∩ L'] = [L' : L ∩ L'] = p` is a Kneser neighbour; the reading of `IsGenusOfLattices`
over `ℝ` (it asks for a basis carrying `½ x · y` to `G`).
-/

set_option autoImplicit false

namespace RH.PlaneJoins

open Finset Matrix RH.ShtukaFamily RH.AbsoluteShtuka

/-! ## 1. `L/pL` is the quadric of `q` mod `p` -/

/-- An integral symmetric Gram matrix with even diagonal: `q(x) = ½ xᵀ G x` is integral. -/
structure EvenGram (n : ℕ) where
  G : Matrix (Fin n) (Fin n) ℤ
  symm : Gᵀ = G
  even : ∀ i, Even (G i i)

namespace EvenGram

variable {n : ℕ} (E : EvenGram n)

/-- The upper half of `G`: `q(x) = xᵀ U x`. -/
def U : Matrix (Fin n) (Fin n) ℤ := fun i j => if i < j then E.G i j else if i = j then E.G i i / 2 else 0

theorem U_add : E.U + E.Uᵀ = E.G := by
  ext i j
  simp only [Matrix.add_apply, Matrix.transpose_apply, U]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_pos h, if_neg (not_lt.2 h.le), if_neg (ne_of_lt h).symm, add_zero]
  · rw [if_neg (lt_irrefl _), if_pos rfl]
    obtain ⟨r, hr⟩ := E.even i
    rw [hr]
    omega
  · rw [if_neg (not_lt.2 h.le), if_neg (ne_of_lt h).symm, if_pos h, zero_add]
    have h' := congrFun (congrFun E.symm j) i
    rw [Matrix.transpose_apply] at h'
    exact h'.symm

end EvenGram

/-- `q` over `ℤ`. -/
def qz {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) : ℤ := x ⬝ᵥ (U *ᵥ x)

theorem dotz_transpose {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) :
    y ⬝ᵥ (U *ᵥ x) = x ⬝ᵥ (Uᵀ *ᵥ y) := by
  rw [dotProduct_mulVec, dotProduct_comm, mulVec_transpose]

theorem qz_add {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) :
    qz U (x + y) = qz U x + qz U y + x ⬝ᵥ ((U + Uᵀ) *ᵥ y) := by
  simp only [qz, mulVec_add, add_dotProduct, dotProduct_add, add_mulVec]
  rw [dotz_transpose U x y]
  ring

theorem qz_smul {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (c : ℤ) (x : Fin n → ℤ) : qz U (c • x) = c ^ 2 * qz U x := by
  simp only [qz, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem two_qz {n : ℕ} (E : EvenGram n) (x : Fin n → ℤ) : 2 * qz E.U x = x ⬝ᵥ (E.G *ᵥ x) := by
  rw [← E.U_add, add_mulVec, dotProduct_add, ← dotz_transpose, qz]
  ring

section ModP

variable {n : ℕ} (p : ℕ) [Fact p.Prime]

open RH.D16Rung (redModP redModP_apply redModP_dot)

theorem red_mulVec (M : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) :
    redModP n p (M *ᵥ x) = M.map (Int.cast : ℤ → ZMod p) *ᵥ redModP n p x := by
  funext i
  simp [redModP_apply, mulVec, dotProduct]

/-- **`q mod p` is `q̄` on `L/pL`.** -/
theorem qf_red (U : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) :
    qf (U.map (Int.cast : ℤ → ZMod p)) (redModP n p x) = ((qz U x : ℤ) : ZMod p) := by
  rw [qf, ← red_mulVec, ← redModP_dot, qz]

theorem Ubar_add (E : EvenGram n) :
    E.U.map (Int.cast : ℤ → ZMod p) + (E.U.map (Int.cast : ℤ → ZMod p))ᵀ = E.G.map (Int.cast : ℤ → ZMod p) := by
  rw [← Matrix.transpose_map, ← Matrix.map_add _ (fun a b => Int.cast_add a b), E.U_add]

theorem det_Gbar (E : EvenGram n) (hdet : E.G.det = 1) : (E.G.map (Int.cast : ℤ → ZMod p)).det = 1 := by
  have h := RingHom.map_det (Int.castRingHom (ZMod p)) E.G
  rw [hdet, map_one] at h
  exact h.symm

/-! ## 2. The isotropic lines of `L/pL` -/

/-- **Every even unimodular lattice of rank `2(k + 1)`, `k + 1` even, at every odd prime**: `(p − 1) · photonCount`
nonzero isotropic vectors of `L/pL`. -/
theorem gram_lines_odd (E : EvenGram n) (hdet : E.G.det = 1) (hp2 : p ≠ 2) (k : ℕ) (hk : Even (k + 1))
    (hn : n = 2 * (k + 1)) :
    ((((univ : Finset (Fin n → ZMod p)).filter fun x => qf (E.U.map (Int.cast : ℤ → ZMod p)) x = 0).card : ℕ) :
        ℤ) - 1 = ((p : ℤ) - 1) * (photonCount (2 * (k + 1)) p : ℤ) :=
  split_photonCount p hp2 k hk hn _ (by rw [Ubar_add, det_Gbar p E hdet])

/-- **At every prime, `2` included**: the same count whenever `L/pL` has a half-rank totally singular subspace. -/
theorem gram_lines_lagrangian (E : EvenGram n) (k : ℕ) (hn : n = (k + 1) + (k + 1))
    {E' : Matrix (Fin (k + 1)) (Fin n) (ZMod p)} {F₀ : Matrix (Fin n) (Fin (k + 1)) (ZMod p)}
    (hE : ∀ a, qf (E.U.map (Int.cast : ℤ → ZMod p)) (E'ᵀ *ᵥ a) = 0)
    (hEF : E' * E.G.map (Int.cast : ℤ → ZMod p) * F₀ = 1) :
    ((((univ : Finset (Fin n → ZMod p)).filter fun x => qf (E.U.map (Int.cast : ℤ → ZMod p)) x = 0).card : ℕ) :
        ℤ) - 1 = ((p : ℤ) - 1) * (photonCount (2 * (k + 1)) p : ℤ) :=
  lagrangian_photonCount p hE (by rw [Ubar_add]; exact hEF) hn

end ModP

/-! ## 3. Lines are neighbours -/

section Neighbours

variable {n : ℕ} (E : EvenGram n) (p : ℕ) [Fact p.Prime]

open RH.D16Rung (redModP redModP_apply redModP_dot prop_of_ker)

/-- The lattice `ℤⁿ ⊂ ℚⁿ`. -/
def lat (n : ℕ) : AddSubgroup (Fin n → ℚ) := (castVec n).range

/-- The form `B(x, y) = xᵀ G y` on `ℚⁿ`. -/
def bf : LinearMap.BilinForm ℚ (Fin n → ℚ) := Matrix.toBilin' (E.G.map (Int.cast : ℤ → ℚ))

theorem bf_cast (a b : Fin n → ℤ) : bf E (castVec n a) (castVec n b) = ((a ⬝ᵥ (E.G *ᵥ b) : ℤ) : ℚ) := by
  rw [bf, Matrix.toBilin'_apply']
  simp [castVec, dotProduct, mulVec]

theorem castVec_injective : Function.Injective (castVec n) := fun a b h =>
  funext fun i => Int.cast_injective (congrFun h i)

/-- An admissible vector: `v ≢ 0 mod p` and `p² ∣ q(v)`. -/
def IsAdm (v : Fin n → ℤ) : Prop := redModP n p v ≠ 0 ∧ (p : ℤ) ^ 2 ∣ qz E.U v

/-- Kneser's neighbour along `v`: `{x ∈ L : p ∣ B(x, v)} + ℤ v/p`. -/
def nbrG (v : Fin n → ℤ) : AddSubgroup (Fin n → ℚ) := kneserL' (bf E) (lat n) p (castVec n v)

/-- **The `p`-neighbours of `L`**: the neighbours along admissible vectors. -/
def NbSet : Set (AddSubgroup (Fin n → ℚ)) := {L' | ∃ v, IsAdm E p v ∧ L' = nbrG E p v}

theorem mem_M_iff {v x : Fin n → ℤ} :
    castVec n x ∈ kneserM (bf E) (lat n) p (castVec n v) ↔
      redModP n p x ⬝ᵥ (E.G.map (Int.cast : ℤ → ZMod p) *ᵥ redModP n p v) = 0 := by
  rw [← red_mulVec, ← redModP_dot, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨-, z, hz⟩
    rw [bf_cast] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨⟨x, rfl⟩, z, by rw [bf_cast, hz]; push_cast; ring⟩

theorem M_le_lat {v : Fin n → ℤ} : kneserM (bf E) (lat n) p (castVec n v) ≤ lat n := fun _ h => h.1

/-- The kernel condition depends only on the line. -/
theorem M_le_of_line {v v' : Fin n → ℤ} {a : ZMod p} (h : redModP n p v' = a • redModP n p v) :
    kneserM (bf E) (lat n) p (castVec n v) ≤ kneserM (bf E) (lat n) p (castVec n v') := by
  intro x hx
  obtain ⟨x', rfl⟩ := hx.1
  rw [mem_M_iff] at hx ⊢
  rw [h, mulVec_smul, dotProduct_smul, hx, smul_zero]

theorem v_mem_M {v : Fin n → ℤ} (hv : IsAdm E p v) : castVec n v ∈ kneserM (bf E) (lat n) p (castVec n v) := by
  obtain ⟨t, ht⟩ := hv.2
  refine ⟨⟨v, rfl⟩, 2 * p * t, ?_⟩
  rw [bf_cast, ← two_qz, ht]
  push_cast
  ring

/-- **The neighbour depends only on the line**: `nbrG v ≤ nbrG v'` for admissible `v, v'` on one line. -/
theorem nbrG_le_of_line {v v' : Fin n → ℤ} (hv : IsAdm E p v) (hv' : IsAdm E p v') {a : ZMod p} (ha : a ≠ 0)
    (h : redModP n p v = a • redModP n p v') : nbrG E p v ≤ nbrG E p v' := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  rw [nbrG, kneserL', sup_le_iff]
  refine ⟨(M_le_of_line E p (a := a⁻¹) ?_).trans le_sup_left, ?_⟩
  · rw [h, smul_smul, inv_mul_cancel₀ ha, one_smul]
  rw [AddSubgroup.zmultiples_le]
  -- `v = a₀ v' + p z`
  set a₀ : ℤ := (a.val : ℤ)
  have hred : redModP n p (v - a₀ • v') = 0 := by
    rw [map_sub, map_zsmul, h, ← Int.cast_smul_eq_zsmul (ZMod p)]
    simp [a₀]
  have hd : ∀ i, (p : ℤ) ∣ (v - a₀ • v') i := fun i =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun hred i)
  choose z hz using hd
  have hvz : v = a₀ • v' + (p : ℤ) • z := by
    funext i
    have := hz i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linarith
  -- `z ∈ M_{v'}`
  have hzM : castVec n z ∈ kneserM (bf E) (lat n) p (castVec n v') := by
    refine ⟨⟨z, rfl⟩, ?_⟩
    have hq := hv.2
    rw [hvz, qz_add, qz_smul, qz_smul, E.U_add] at hq
    obtain ⟨t, ht⟩ := hv'.2
    have h1 : (p : ℤ) ^ 2 ∣ (p : ℤ) * (a₀ * (v' ⬝ᵥ (E.G *ᵥ z))) := by
      have h2 : (p : ℤ) ^ 2 ∣ a₀ ^ 2 * qz E.U v' + (p : ℤ) ^ 2 * qz E.U z := by
        rw [ht]
        exact ⟨a₀ ^ 2 * t + qz E.U z, by ring⟩
      have h3 := (Int.dvd_add_right h2).1 hq
      rw [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h3
      convert h3 using 1
      ring
    rw [pow_two] at h1
    obtain ⟨s, hs⟩ := Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast (Fact.out : p.Prime).ne_zero) h1
    have ha₀ : ¬ (p : ℤ) ∣ a₀ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [a₀] using ha
    have hdz : (p : ℤ) ∣ v' ⬝ᵥ (E.G *ᵥ z) := (hpr.dvd_or_dvd ⟨s, hs⟩).resolve_left ha₀
    obtain ⟨r, hr⟩ := hdz
    refine ⟨r, ?_⟩
    rw [bf_cast, dotz_transpose, E.symm, hr]
    push_cast
    ring
  -- `v / p = a₀ (v' / p) + z`
  have hw : (p : ℚ)⁻¹ • castVec n v = a₀ • ((p : ℚ)⁻¹ • castVec n v') + castVec n z := by
    rw [hvz, map_add, map_zsmul, map_zsmul, smul_add, smul_comm, ← Int.cast_smul_eq_zsmul ℚ (p : ℤ),
      Int.cast_natCast, inv_smul_smul₀ hp0]
  rw [hw]
  exact add_mem (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)) _)
    (AddSubgroup.mem_sup_left hzM)

theorem nbrG_eq_of_line {v v' : Fin n → ℤ} (hv : IsAdm E p v) (hv' : IsAdm E p v') {a : ZMod p} (ha : a ≠ 0)
    (h : redModP n p v' = a • redModP n p v) : nbrG E p v = nbrG E p v' := by
  refine le_antisymm (nbrG_le_of_line E p hv hv' (inv_ne_zero ha) ?_) (nbrG_le_of_line E p hv' hv ha h)
  rw [h, smul_smul, inv_mul_cancel₀ ha, one_smul]

/-- **`L ∩ L' = {x ∈ L : p ∣ B(x, v)}`.** -/
theorem inf_nbrG {v : Fin n → ℤ} (hv : IsAdm E p v) :
    lat n ⊓ nbrG E p v = kneserM (bf E) (lat n) p (castVec n v) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine le_antisymm (fun x hx => ?_) (le_inf (M_le_lat E p) le_sup_left)
  obtain ⟨hxL, hxN⟩ := hx
  obtain ⟨m, hm, w, hw, rfl⟩ := AddSubgroup.mem_sup.1 hxN
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hw
  obtain ⟨x', hx'⟩ := hxL
  obtain ⟨m', hm'⟩ := hm.1
  -- `k v = p (x' − m')`
  have hkv : k • v = (p : ℤ) • (x' - m') := castVec_injective (by
    rw [map_zsmul, map_zsmul, map_sub, hx', hm', add_sub_cancel_left, smul_comm, ← Int.cast_smul_eq_zsmul ℚ (p : ℤ),
      Int.cast_natCast, smul_inv_smul₀ hp0])
  have hk : (p : ℤ) ∣ k := by
    have h1 := congrArg (redModP n p) hkv
    rw [map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod p), ← Int.cast_smul_eq_zsmul (ZMod p),
      Int.cast_natCast, ZMod.natCast_self, zero_smul] at h1
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (smul_eq_zero.1 h1).resolve_right hv.1
  obtain ⟨k', rfl⟩ := hk
  have : ((p : ℤ) * k') • ((p : ℚ)⁻¹ • castVec n v) = k' • castVec n v := by
    rw [mul_comm, mul_zsmul, natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ hp0]
  rw [this]
  exact add_mem hm (AddSubgroup.zsmul_mem _ (v_mem_M E p hv) _)

variable (hdet : E.G.det = 1)
include hdet

theorem Gbar_ne_zero {ξ : Fin n → ZMod p} (hξ : ξ ≠ 0) : E.G.map (Int.cast : ℤ → ZMod p) *ᵥ ξ ≠ 0 := by
  intro h0
  apply hξ
  have hu : IsUnit (E.G.map (Int.cast : ℤ → ZMod p)).det := by rw [det_Gbar p E hdet]; exact isUnit_one
  rw [← Matrix.one_mulVec ξ, ← Matrix.nonsing_inv_mul _ hu, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]

/-- **Distinct lines give distinct neighbours.** -/
theorem line_of_nbrG_eq {v v' : Fin n → ℤ} (hv : IsAdm E p v) (hv' : IsAdm E p v')
    (heq : nbrG E p v = nbrG E p v') : ∃ a : ZMod p, a ≠ 0 ∧ redModP n p v' = a • redModP n p v := by
  have hM : kneserM (bf E) (lat n) p (castVec n v) = kneserM (bf E) (lat n) p (castVec n v') := by
    rw [← inf_nbrG E p hv, ← inf_nbrG E p hv', heq]
  set Gb := E.G.map (Int.cast : ℤ → ZMod p)
  obtain ⟨a, ha, hGa⟩ := prop_of_ker (Gbar_ne_zero E p hdet hv.1) (Gbar_ne_zero E p hdet hv'.1) fun η => by
    obtain ⟨y, rfl⟩ : ∃ y : Fin n → ℤ, redModP n p y = η :=
      ⟨fun i => ((η i).val : ℤ), funext fun i => by simp [redModP_apply]⟩
    rw [← mem_M_iff, ← mem_M_iff, hM]
  refine ⟨a, ha, ?_⟩
  have hu : IsUnit Gb.det := by rw [det_Gbar p E hdet]; exact isUnit_one
  rw [← Matrix.one_mulVec (redModP n p v'), ← Matrix.nonsing_inv_mul _ hu, ← Matrix.mulVec_mulVec, hGa,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

omit hdet in
/-- An admissible vector reduces to a nonzero isotropic vector. -/
theorem red_isotropic {v : Fin n → ℤ} (hv : IsAdm E p v) : qf (E.U.map (Int.cast : ℤ → ZMod p)) (redModP n p v) = 0 := by
  rw [qf_red, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (dvd_pow_self _ two_ne_zero).trans hv.2

/-- **Every nonzero isotropic vector of `L/pL` has an admissible lift.** -/
theorem exists_adm {ξ : Fin n → ZMod p} (hξ : ξ ≠ 0) (hiso : qf (E.U.map (Int.cast : ℤ → ZMod p)) ξ = 0) :
    ∃ v, IsAdm E p v ∧ redModP n p v = ξ := by
  set v₀ : Fin n → ℤ := fun i => ((ξ i).val : ℤ)
  have hv₀ : redModP n p v₀ = ξ := funext fun i => by simp [redModP_apply, v₀]
  obtain ⟨r, hr⟩ : (p : ℤ) ∣ qz E.U v₀ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← qf_red, hv₀, hiso]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (Gbar_ne_zero E p hdet hξ)
  set g : ℤ := (E.G *ᵥ v₀) i
  have hg : (g : ZMod p) ≠ 0 := by
    have : (g : ZMod p) = (E.G.map (Int.cast : ℤ → ZMod p) *ᵥ ξ) i := by
      rw [← hv₀, ← red_mulVec, redModP_apply]
    rw [this]
    exact hi
  set c : ℤ := ((-(r : ZMod p) * (g : ZMod p)⁻¹).val : ℤ)
  have hcz : ((c : ℤ) : ZMod p) = -(r : ZMod p) * (g : ZMod p)⁻¹ := by
    rw [show ((c : ℤ) : ZMod p) = ((((-(r : ZMod p) * (g : ZMod p)⁻¹).val : ℕ) : ℤ) : ZMod p) from rfl,
      Int.cast_natCast, ZMod.natCast_zmod_val]
  have hc : ((r + c * g : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hcz, mul_assoc, inv_mul_cancel₀ hg, mul_one, add_neg_cancel]
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hc
  set z : Fin n → ℤ := c • Pi.single i 1
  refine ⟨v₀ + (p : ℤ) • z, ⟨?_, ?_⟩, ?_⟩
  · rw [map_add, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod p), Int.cast_natCast, ZMod.natCast_self, zero_smul,
      add_zero, hv₀]
    exact hξ
  · rw [qz_add, qz_smul, E.U_add, hr]
    have hgz : v₀ ⬝ᵥ (E.G *ᵥ ((p : ℤ) • z)) = p * (c * g) := by
      rw [mulVec_smul, dotProduct_smul, dotz_transpose E.G z v₀, E.symm]
      simp only [z, smul_dotProduct, single_one_dotProduct, smul_eq_mul]
      ring
    rw [hgz]
    exact ⟨s + qz E.U z, by linear_combination (p : ℤ) * hs⟩
  · rw [map_add, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod p), Int.cast_natCast, ZMod.natCast_self, zero_smul,
      add_zero, hv₀]

end Neighbours

/-! ## 4. The count -/

/-- If `φ` carries the finite set `F` onto `S` with every fibre of size `κ`, then `|F| = κ |S|`
(`RH.D16Rung.card_eq_mul_of_fibres`, for any target type). -/
theorem card_eq_mul_of_fibres' {Λ X : Type*} [DecidableEq Λ] [DecidableEq X] (F : Finset Λ) (φ : Λ → X) (S : Set X) (κ : ℕ)
    (himage : ∀ B, B ∈ S ↔ ∃ l ∈ F, φ l = B) (hfib : ∀ l ∈ F, (F.filter fun m => φ m = φ l).card = κ) :
    F.card = κ * Nat.card S := by
  classical
  have hS : S = ↑(F.image φ) := by
    ext B
    rw [himage, Finset.coe_image, Set.mem_image]
    simp
  rw [hS, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Finset.card_eq_sum_card_fiberwise (f := φ) (t := F.image φ) fun x hx => Finset.mem_image_of_mem φ hx]
  rw [Finset.sum_congr rfl fun B hB => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hB
  exact hfib l hl

section Count

variable {n : ℕ} (E : EvenGram n) (p : ℕ) [Fact p.Prime]

open RH.D16Rung (redModP redModP_apply)

/-- The nonzero isotropic vectors of `L/pL`. -/
noncomputable def lineVecsG : Finset (Fin n → ZMod p) :=
  (univ : Finset (Fin n → ZMod p)).filter fun ξ => ξ ≠ 0 ∧ qf (E.U.map (Int.cast : ℤ → ZMod p)) ξ = 0

theorem mem_lineVecsG {ξ : Fin n → ZMod p} :
    ξ ∈ lineVecsG E p ↔ ξ ≠ 0 ∧ qf (E.U.map (Int.cast : ℤ → ZMod p)) ξ = 0 := by
  simp [lineVecsG]

theorem qf_smul' {m : ℕ} {F : Type} [Field F] (U : Matrix (Fin m) (Fin m) F) (a : F) (x : Fin m → F) :
    qf U (a • x) = a ^ 2 * qf U x := by
  simp only [qf, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem card_lineVecsG : ((lineVecsG E p).card : ℤ) =
    ((((univ : Finset (Fin n → ZMod p)).filter fun x => qf (E.U.map (Int.cast : ℤ → ZMod p)) x = 0).card : ℕ) : ℤ) - 1 := by
  have h : lineVecsG E p =
      ((univ : Finset (Fin n → ZMod p)).filter fun x => qf (E.U.map (Int.cast : ℤ → ZMod p)) x = 0).erase 0 := by
    ext ξ
    simp [lineVecsG, and_comm]
  have h0 : (0 : Fin n → ZMod p) ∈
      (univ : Finset (Fin n → ZMod p)).filter fun x => qf (E.U.map (Int.cast : ℤ → ZMod p)) x = 0 :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, qf_zero _⟩
  rw [h, Finset.card_erase_of_mem h0, Nat.cast_sub (Finset.card_pos.2 ⟨0, h0⟩), Nat.cast_one]

variable (hdet : E.G.det = 1)
include hdet

/-- The neighbour of the line of `ξ`, along a chosen admissible lift. -/
noncomputable def lineNbrG (ξ : Fin n → ZMod p) : AddSubgroup (Fin n → ℚ) :=
  if h : ξ ≠ 0 ∧ qf (E.U.map (Int.cast : ℤ → ZMod p)) ξ = 0 then
    nbrG E p (Classical.choose (exists_adm E p hdet h.1 h.2)) else ⊥

theorem lineNbrG_eq {ξ : Fin n → ZMod p} (hξ : ξ ∈ lineVecsG E p) {v : Fin n → ℤ} (hv : IsAdm E p v)
    (hvξ : redModP n p v = ξ) : lineNbrG E p hdet ξ = nbrG E p v := by
  rw [mem_lineVecsG] at hξ
  rw [lineNbrG, dif_pos hξ]
  obtain ⟨hv', hv'ξ⟩ := Classical.choose_spec (exists_adm E p hdet hξ.1 hξ.2)
  exact nbrG_eq_of_line E p hv' hv one_ne_zero (by rw [hvξ, hv'ξ, one_smul])

/-- **The nonzero isotropic vectors of `L/pL` are `p − 1` times the `p`-neighbours**, every prime, every rank. -/
theorem card_lines_eq : (lineVecsG E p).card = (p - 1) * Nat.card (NbSet E p) := by
  classical
  refine card_eq_mul_of_fibres' (lineVecsG E p) (lineNbrG E p hdet) (NbSet E p) (p - 1) (fun B => ?_)
    (fun l hl => ?_)
  · constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨redModP n p v, (mem_lineVecsG E p).2 ⟨hv.1, red_isotropic E p hv⟩, lineNbrG_eq E p hdet
        ((mem_lineVecsG E p).2 ⟨hv.1, red_isotropic E p hv⟩) hv rfl⟩
    · rintro ⟨l, hl, rfl⟩
      have hl' := (mem_lineVecsG E p).1 hl
      obtain ⟨hv, hvξ⟩ := Classical.choose_spec (exists_adm E p hdet hl'.1 hl'.2)
      exact ⟨_, hv, lineNbrG_eq E p hdet hl hv hvξ⟩
  · have hl' := (mem_lineVecsG E p).1 hl
    obtain ⟨hv, hvξ⟩ := Classical.choose_spec (exists_adm E p hdet hl'.1 hl'.2)
    set v := Classical.choose (exists_adm E p hdet hl'.1 hl'.2)
    have hfib : (lineVecsG E p).filter (fun m => lineNbrG E p hdet m = lineNbrG E p hdet l) =
        ((univ : Finset (ZMod p)).filter (· ≠ 0)).image fun a => a • l := by
      ext m
      rw [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hm, hml⟩
        have hm' := (mem_lineVecsG E p).1 hm
        obtain ⟨hw, hwξ⟩ := Classical.choose_spec (exists_adm E p hdet hm'.1 hm'.2)
        rw [lineNbrG_eq E p hdet hm hw hwξ, lineNbrG_eq E p hdet hl hv hvξ] at hml
        obtain ⟨a, ha, hav⟩ := line_of_nbrG_eq E p hdet hv hw hml.symm
        refine ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, ?_⟩
        rw [← hwξ, hav, hvξ]
      · rintro ⟨a, ha, rfl⟩
        have ha' := (Finset.mem_filter.1 ha).2
        have hal : a • l ∈ lineVecsG E p := (mem_lineVecsG E p).2 ⟨smul_ne_zero ha' hl'.1, by
          rw [qf_smul', hl'.2, mul_zero]⟩
        have hal' := (mem_lineVecsG E p).1 hal
        obtain ⟨hw, hwξ⟩ := Classical.choose_spec (exists_adm E p hdet hal'.1 hal'.2)
        refine ⟨hal, ?_⟩
        rw [lineNbrG_eq E p hdet hal hw hwξ, lineNbrG_eq E p hdet hl hv hvξ]
        exact (nbrG_eq_of_line E p hv hw ha' (by rw [hwξ, hvξ])).symm
    rw [hfib, Finset.card_image_of_injective _ (smul_left_injective (ZMod p) hl'.1), Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

/-- **Kneser's count, every even unimodular lattice of rank `2(k + 1)` with `k + 1` even, every odd prime**: the number
of `p`-neighbours is `photonCount (2(k + 1)) p`. -/
theorem card_nbSet_odd (hp2 : p ≠ 2) (k : ℕ) (hk : Even (k + 1)) (hn : n = 2 * (k + 1)) :
    Nat.card (NbSet E p) = photonCount (2 * (k + 1)) p := by
  have h1 := gram_lines_odd p E hdet hp2 k hk hn
  rw [← card_lineVecsG, card_lines_eq E p hdet] at h1
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
    rw [Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
  rw [Nat.cast_mul, hp1] at h1
  have hne : (p : ℤ) - 1 ≠ 0 := by
    have := (Fact.out : p.Prime).two_le
    omega
  exact_mod_cast mul_left_cancel₀ hne h1

/-- **Kneser's count at every prime, `2` included**, when `L/pL` has a half-rank totally singular subspace. -/
theorem card_nbSet_lagrangian (k : ℕ) (hn : n = (k + 1) + (k + 1))
    {E' : Matrix (Fin (k + 1)) (Fin n) (ZMod p)} {F₀ : Matrix (Fin n) (Fin (k + 1)) (ZMod p)}
    (hE : ∀ a, qf (E.U.map (Int.cast : ℤ → ZMod p)) (E'ᵀ *ᵥ a) = 0)
    (hEF : E' * E.G.map (Int.cast : ℤ → ZMod p) * F₀ = 1) :
    Nat.card (NbSet E p) = photonCount (2 * (k + 1)) p := by
  have h1 := gram_lines_lagrangian p E k hn hE hEF
  rw [← card_lineVecsG, card_lines_eq E p hdet] at h1
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
    rw [Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
  rw [Nat.cast_mul, hp1] at h1
  have hne : (p : ℤ) - 1 ≠ 0 := by
    have := (Fact.out : p.Prime).two_le
    omega
  exact_mod_cast mul_left_cancel₀ hne h1

end Count

/-! ## 5. Each line is a Kneser step -/

section Steps

variable {n : ℕ} (E : EvenGram n) (p : ℕ) [Fact p.Prime]

open RH.D16Rung (redModP redModP_apply)

theorem bf_symm (x y : Fin n → ℚ) : bf E x y = bf E y x := by
  rw [bf, Matrix.toBilin'_apply', Matrix.toBilin'_apply', dotProduct_mulVec y, dotProduct_comm, ← mulVec_transpose,
    ← Matrix.transpose_map, E.symm]

theorem bf_integral : IsIntegral (bf E) (lat n) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact ⟨_, bf_cast E a b⟩

theorem bf_even : IsEven (bf E) (lat n) := by
  rintro _ ⟨a, rfl⟩
  exact ⟨qz E.U a, by rw [bf_cast, ← two_qz]; push_cast; ring⟩

variable (hdet : E.G.det = 1)
include hdet

theorem mulVec_adjugate (x : Fin n → ℤ) : E.G *ᵥ (E.G.adjugate *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hdet, one_smul, Matrix.one_mulVec]

/-- **A lift with `B(y, v) = 1` for some `y ∈ L`**: adding `p² w` keeps the line and the admissibility and makes `G v`
primitive. -/
theorem exists_prim_adm (hn2 : 2 ≤ n) {v : Fin n → ℤ} (hv : IsAdm E p v) :
    ∃ v', IsAdm E p v' ∧ redModP n p v' = redModP n p v ∧ ∃ y : Fin n → ℤ, y ⬝ᵥ (E.G *ᵥ v') = 1 := by
  set u := E.G *ᵥ v with hu
  have hu0 : redModP n p u ≠ 0 := by rw [hu, red_mulVec]; exact Gbar_ne_zero E p hdet hv.1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu0
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) i
  have hndvd : ¬ (p : ℤ) ∣ u i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hi
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  have hcop : IsCoprime ((p : ℤ) ^ 2) (u i) :=
    ((Irreducible.coprime_iff_not_dvd hpr.irreducible).2 hndvd).pow_left
  obtain ⟨α, β, hαβ⟩ := hcop
  set t : ℤ := α * (1 - u j)
  set w : Fin n → ℤ := E.G.adjugate *ᵥ (t • Pi.single j 1)
  have hGw : E.G *ᵥ w = t • Pi.single j 1 := mulVec_adjugate E hdet _
  refine ⟨v + ((p : ℤ) ^ 2) • w, ⟨?_, ?_⟩, ?_, (β * (1 - u j)) • Pi.single i 1 + Pi.single j 1, ?_⟩
  · rw [map_add, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod p)]
    push_cast
    rw [ZMod.natCast_self, zero_pow two_ne_zero, zero_smul, add_zero]
    exact hv.1
  · obtain ⟨s, hs⟩ := hv.2
    rw [qz_add, qz_smul, E.U_add, mulVec_smul, dotProduct_smul, hs, smul_eq_mul]
    exact ⟨s + (p : ℤ) ^ 2 * qz E.U w + v ⬝ᵥ (E.G *ᵥ w), by ring⟩
  · rw [map_add, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod p)]
    push_cast
    rw [ZMod.natCast_self, zero_pow two_ne_zero, zero_smul, add_zero]
  · rw [mulVec_add, mulVec_smul, hGw, ← hu]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, single_one_dotProduct,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, if_neg hj.symm, if_neg hj, if_pos rfl, if_true,
      ite_true, mul_one]
    linear_combination (1 - u j) * hαβ

/-- **Every nonzero isotropic line of `L/pL` is a Kneser step**, at every prime, in every rank `≥ 2`: its
`KneserData` has `L = ℤⁿ`, the neighbour of the line as `L'`, `[L : L ∩ L'] = [L' : L ∩ L'] = p`, and `L'` integral and
even. -/
theorem kneser_of_line (hn2 : 2 ≤ n) {ξ : Fin n → ZMod p} (hξ : ξ ∈ lineVecsG E p) :
    ∃ K : KneserData (bf E), K.L = lat n ∧ K.p = p ∧ K.L' = lineNbrG E p hdet ξ ∧
      (K.L ⊓ K.L').relIndex K.L = p ∧ (K.L ⊓ K.L').relIndex K.L' = p ∧ IsIntegral (bf E) K.L' ∧
        IsEven (bf E) K.L' := by
  have hξ' := (mem_lineVecsG E p).1 hξ
  obtain ⟨v, hv, hvξ⟩ := exists_adm E p hdet hξ'.1 hξ'.2
  obtain ⟨v', hv', hv'v, y, hy⟩ := exists_prim_adm E p hdet hn2 hv
  obtain ⟨t, ht⟩ := hv'.2
  let K : KneserData (bf E) :=
    { L := lat n
      p := p
      hp := Fact.out
      v := castVec n v'
      y := castVec n y
      hv := ⟨v', rfl⟩
      hy := ⟨y, rfl⟩
      hyv := by rw [bf_cast, hy]; simp
      hvv := ⟨t, by rw [bf_cast, ← two_qz, ht]; push_cast; ring⟩
      symm := bf_symm E
      integral := bf_integral E
      even := bf_even E }
  refine ⟨K, rfl, rfl, ?_, K.down_eq, K.up_eq, K.integral_L', K.even_L'⟩
  show nbrG E p v' = _
  rw [lineNbrG_eq E p hdet hξ hv' (by rw [hv'v, hvξ])]

end Steps

/-! ## 6. Joins -/

section Joins

open RH.D16Rung (redModP)

/-- **`E8`** as a Gram matrix: the Cartan matrix of the record (`RH.Connect.Octavians.cartanE8`). -/
def e8Gram : EvenGram 8 where
  G := RH.Connect.Octavians.cartanE8
  symm := by decide +kernel
  even := fun i => ⟨1, by revert i; decide +kernel⟩

/-- `det C(E8) = 1`: `C · C⁻¹ = 1` over `ℤ` (`RH.OctavianLift.cartan_mul_inv`) and `det C ≥ 0` since
`R Rᵀ = 2 C` (`RH.OctavianLift.rootMat_mul_transpose`). -/
theorem det_cartanE8 : RH.Connect.Octavians.cartanE8.det = 1 := by
  have h2 : RH.Connect.Octavians.cartanE8 * RH.Connect.Octavians.cartanE8Inv = 1 := by
    ext i j
    rw [RH.OctavianLift.cartan_mul_inv]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  have h1 : RH.OctavianLift.rootMat * RH.OctavianLift.rootMat.transpose = (2 : ℤ) • RH.Connect.Octavians.cartanE8 := by
    ext i j
    rw [RH.OctavianLift.rootMat_mul_transpose]
    simp
  have hu := Int.eq_one_or_neg_one_of_mul_eq_one
    (by rw [← Matrix.det_mul, h2, Matrix.det_one] :
      RH.Connect.Octavians.cartanE8.det * RH.Connect.Octavians.cartanE8Inv.det = 1)
  have hsq := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin] at hsq
  have hnn : (0 : ℤ) ≤ 2 ^ 8 * RH.Connect.Octavians.cartanE8.det := by
    rw [← hsq]
    exact mul_self_nonneg _
  rcases hu with h | h
  · exact h
  · rw [h] at hnn
    norm_num at hnn

theorem det_e8Gram : e8Gram.G.det = 1 := det_cartanE8

/-- **`E8` at every odd prime: `e8Neighbours p` neighbours**, from the Gram matrix, with no code and no hypothesis. -/
theorem e8_count (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Nat.card (NbSet e8Gram p) = RH.GluedGenus.e8Neighbours p := by
  rw [RH.HurwitzShtuka.e8Neighbours_eq]
  exact card_nbSet_odd e8Gram p det_e8Gram hp2 3 ⟨2, rfl⟩ rfl

/-- **Rank 4**: every even form of rank 4 with `det G` a nonzero square mod an odd `p` (the trace form of an order of a
definite quaternion algebra whose discriminant is prime to `p`, `det = disc²`) has `(p − 1)(p + 1)²` nonzero isotropic
vectors: `(p + 1)²` lines. -/
theorem rank4_lines (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (E : EvenGram 4)
    (hsq : quadraticChar (ZMod p) ((E.G.det : ℤ) : ZMod p) = 1) :
    ((lineVecsG E p).card : ℤ) = ((p : ℤ) - 1) * ((p : ℤ) + 1) ^ 2 := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hF
  set Gb := E.G.map (Int.cast : ℤ → ZMod p)
  have hdetb : Gb.det = ((E.G.det : ℤ) : ZMod p) := (RingHom.map_det (Int.castRingHom (ZMod p)) E.G).symm
  have hd : Gb.det ≠ 0 := by
    intro h0
    rw [← hdetb, h0, quadraticChar_zero] at hsq
    exact zero_ne_one hsq
  have hGs : Gbᵀ = Gb := by rw [show Gb = E.G.map (Int.cast : ℤ → ZMod p) from rfl, ← Matrix.transpose_map, E.symm]
  have h := split_count hF 1 (n := 4) rfl Gb hGs hd (by rw [hdetb]; simpa using hsq)
  have hset : ((univ : Finset (Fin 4 → ZMod p)).filter fun x => qf (E.U.map (Int.cast : ℤ → ZMod p)) x = 0) =
      (univ : Finset (Fin 4 → ZMod p)).filter fun x => x ⬝ᵥ (Gb *ᵥ x) = 0 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show Gb = E.U.map (Int.cast : ℤ → ZMod p) + (E.U.map (Int.cast : ℤ → ZMod p))ᵀ from (Ubar_add p E).symm,
      polar_self, mul_eq_zero, or_iff_right h2]
  rw [card_lineVecsG, hset, h, ZMod.card]
  ring

/-- **`photonCount (2(k + 1)) p = p^k Σ_{j ≤ k} 2 cosh (j log p)`, at every rank**: the sum of the traces of the boosts by
`j log p` (the tree's `count_boosts` at ranks 16, 24, 32 and `e8_count` at rank 8 are `k = 7, 11, 15, 3`). -/
theorem photonCount_boosts (p k : ℕ) (hp : 0 < p) :
    (photonCount (2 * (k + 1)) p : ℝ) = (p : ℝ) ^ k * ∑ j ∈ Finset.range (k + 1), 2 * Real.cosh (j * Real.log p) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have e : ∀ j ∈ Finset.range (k + 1), (p : ℝ) ^ k * (2 * Real.cosh (j * Real.log p)) =
      (p : ℝ) ^ (k + j) + (p : ℝ) ^ (k - j) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [← Real.log_pow, Real.cosh_log (by positivity), pow_add, pow_sub₀ _ hp'.ne' hjk]
    field_simp
  rw [Finset.mul_sum, Finset.sum_congr rfl e, Finset.sum_add_distrib]
  have hrefl : ∑ j ∈ Finset.range (k + 1), (p : ℝ) ^ (k - j) = ∑ j ∈ Finset.range (k + 1), (p : ℝ) ^ j := by
    rw [← Finset.sum_range_reflect (fun j => (p : ℝ) ^ j) (k + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
  have h1 : 2 * (k + 1) - 1 = k + (k + 1) := by omega
  have h2 : 2 * (k + 1) / 2 - 1 = k := by omega
  rw [hrefl, photonCount, h1, h2]
  push_cast
  rw [Finset.sum_range_add]
  simp only [Finset.sum_range_succ]
  ring

/-- **The neighbours of every even unimodular lattice are a sum of boost traces**: at every odd prime, in every rank
`2(k + 1)` with `k + 1` even, the number of `p`-neighbours is `p^k Σ_{j ≤ k} 2 cosh (j log p)`. -/
theorem nbSet_boosts {n : ℕ} (E : EvenGram n) (hdet : E.G.det = 1) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ)
    (hk : Even (k + 1)) (hn : n = 2 * (k + 1)) :
    (Nat.card (NbSet E p) : ℝ) = (p : ℝ) ^ k * ∑ j ∈ Finset.range (k + 1), 2 * Real.cosh (j * Real.log p) := by
  rw [card_nbSet_odd E p hdet hp2 k hk hn, photonCount_boosts p k (Fact.out : p.Prime).pos]

end Joins

/-! ## 7. The neighbours are unimodular -/

section Dual

variable {n : ℕ} (E : EvenGram n) (p : ℕ) [Fact p.Prime]

open RH.D16Rung (redModP redModP_apply)

omit [Fact p.Prime] in
/-- A functional vanishing on the kernel of `g ≠ 0` is a multiple of `g`. -/
theorem prop_of_ker_le {K : Type*} [Field K] {g f : Fin n → K} (hg : g ≠ 0)
    (h : ∀ η, η ⬝ᵥ g = 0 → η ⬝ᵥ f = 0) : ∃ c : K, f = c • g := by
  obtain ⟨i, hi⟩ : ∃ i, g i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hg (funext hc)
  refine ⟨f i / g i, funext fun j => ?_⟩
  have h1 := h (g i • Pi.single j 1 - g j • Pi.single i 1) (by
    rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct, smul_eq_mul,
      smul_eq_mul]
    ring)
  rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct, smul_eq_mul,
    smul_eq_mul] at h1
  rw [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination h1

variable (hdet : E.G.det = 1)
include hdet

omit [Fact p.Prime] in
/-- **`ℤⁿ` is unimodular for `B`** when `det G = 1`. -/
theorem lat_unimodular {x : Fin n → ℚ} (hx : ∀ y ∈ lat n, ∃ z : ℤ, bf E x y = z) : x ∈ lat n := by
  have hsym : ∀ a b, E.G a b = E.G b a := fun a b => by
    have h := congrFun (congrFun E.symm b) a
    rwa [Matrix.transpose_apply] at h
  have hcol : ∀ i, ∃ z : ℤ, ((E.G.map (Int.cast : ℤ → ℚ)) *ᵥ x) i = z := by
    intro i
    obtain ⟨z, hz⟩ := hx _ ⟨Pi.single i 1, rfl⟩
    refine ⟨z, ?_⟩
    have hs : castVec n (Pi.single i 1) = Pi.single i 1 := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp [castVec]
      · simp [castVec, hk]
    rw [bf, Matrix.toBilin'_apply', hs, Matrix.mulVec_single_one] at hz
    rw [← hz]
    simp only [mulVec, dotProduct, Matrix.col_apply, Matrix.map_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [hsym, mul_comm]
  choose m hm using hcol
  refine ⟨E.G.adjugate *ᵥ m, ?_⟩
  have hGx : E.G.map (Int.cast : ℤ → ℚ) *ᵥ x = castVec n m := funext fun i => by rw [hm]; rfl
  have hinv : E.G.adjugate.map (Int.cast : ℤ → ℚ) * E.G.map (Int.cast : ℤ → ℚ) = 1 := by
    show E.G.adjugate.map (Int.castRingHom ℚ) * E.G.map (Int.castRingHom ℚ) = 1
    rw [← Matrix.map_mul, Matrix.adjugate_mul, hdet, one_smul, Matrix.map_one _ (map_zero _) (map_one _)]
  have hcast : ∀ (M : Matrix (Fin n) (Fin n) ℤ) (y : Fin n → ℤ),
      castVec n (M *ᵥ y) = M.map (Int.cast : ℤ → ℚ) *ᵥ castVec n y := by
    intro M y
    funext i
    simp [castVec, mulVec, dotProduct]
  rw [hcast, ← hGx, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

/-- **Kneser's neighbour of an admissible vector is unimodular**: it is its own dual for `B`. With `kneser_of_line`
(integral, even, both indices `p`), every neighbour in `NbSet` is an even unimodular `p`-neighbour. -/
theorem nbrG_unimodular {v : Fin n → ℤ} (hv : IsAdm E p v) {x : Fin n → ℚ}
    (hx : ∀ y ∈ nbrG E p v, ∃ z : ℤ, bf E x y = z) : x ∈ nbrG E p v := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  -- `p x ∈ ℤⁿ`
  have hpx : (p : ℚ) • x ∈ lat n := by
    refine lat_unimodular E hdet fun y hy => ?_
    obtain ⟨y', rfl⟩ := hy
    have hpy : (p : ℚ) • castVec n y' ∈ nbrG E p v := by
      refine AddSubgroup.mem_sup_left ⟨⟨(p : ℤ) • y', by rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]⟩,
        y' ⬝ᵥ (E.G *ᵥ v), ?_⟩
      rw [map_smul, LinearMap.smul_apply, bf_cast, smul_eq_mul]
    obtain ⟨z, hz⟩ := hx _ hpy
    exact ⟨z, by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← hz, map_smul, smul_eq_mul]⟩
  obtain ⟨a, ha⟩ := hpx
  have hxa : x = (p : ℚ)⁻¹ • castVec n a := by rw [ha, inv_smul_smul₀ hp0]
  -- `a ⊥ M_v` mod `p`, so `ā = c v̄`
  have hperp : ∀ η : Fin n → ZMod p, η ⬝ᵥ (E.G.map (Int.cast : ℤ → ZMod p) *ᵥ redModP n p v) = 0 →
      η ⬝ᵥ (E.G.map (Int.cast : ℤ → ZMod p) *ᵥ redModP n p a) = 0 := by
    intro η hη
    obtain ⟨y, rfl⟩ : ∃ y : Fin n → ℤ, redModP n p y = η :=
      ⟨fun i => ((η i).val : ℤ), funext fun i => by simp [redModP_apply]⟩
    have hyM : castVec n y ∈ kneserM (bf E) (lat n) p (castVec n v) := (mem_M_iff E p).2 hη
    obtain ⟨z, hz⟩ := hx _ (AddSubgroup.mem_sup_left hyM)
    rw [hxa, map_smul, LinearMap.smul_apply, smul_eq_mul, bf_symm, bf_cast] at hz
    rw [← red_mulVec, ← RH.D16Rung.redModP_dot, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨z, ?_⟩
    have : ((y ⬝ᵥ (E.G *ᵥ a) : ℤ) : ℚ) = ((p * z : ℤ) : ℚ) := by
      push_cast
      field_simp at hz
      linarith
    exact_mod_cast this
  obtain ⟨c, hc⟩ := prop_of_ker_le (Gbar_ne_zero E p hdet hv.1) hperp
  have hu : IsUnit (E.G.map (Int.cast : ℤ → ZMod p)).det := by rw [det_Gbar p E hdet]; exact isUnit_one
  have hac : redModP n p a = c • redModP n p v := by
    rw [← Matrix.one_mulVec (redModP n p a), ← Matrix.nonsing_inv_mul _ hu, ← Matrix.mulVec_mulVec, hc,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  set j : ℤ := (c.val : ℤ)
  have hred : redModP n p (a - j • v) = 0 := by
    rw [map_sub, map_zsmul, hac, ← Int.cast_smul_eq_zsmul (ZMod p)]
    simp [j]
  have hd : ∀ i, (p : ℤ) ∣ (a - j • v) i := fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun hred i)
  choose b hb using hd
  have hab : a = j • v + (p : ℤ) • b := by
    funext i
    have := hb i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linarith
  -- `b ∈ M_v`: `p² ∣ aᵀ G v`, `p² ∣ vᵀ G v`
  have hbM : castVec n b ∈ kneserM (bf E) (lat n) p (castVec n v) := by
    refine ⟨⟨b, rfl⟩, ?_⟩
    obtain ⟨z, hz⟩ := hx _ (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples ((p : ℚ)⁻¹ • castVec n v)))
    simp only [hxa, map_smul, LinearMap.smul_apply, smul_eq_mul, bf_cast] at hz
    have hav : a ⬝ᵥ (E.G *ᵥ v) = (p : ℤ) ^ 2 * z := by
      have : ((a ⬝ᵥ (E.G *ᵥ v) : ℤ) : ℚ) = (((p : ℤ) ^ 2 * z : ℤ) : ℚ) := by
        push_cast
        field_simp at hz
        linarith
      exact_mod_cast this
    obtain ⟨t, ht⟩ := hv.2
    have hvv : v ⬝ᵥ (E.G *ᵥ v) = 2 * ((p : ℤ) ^ 2 * t) := by rw [← two_qz, ht]
    rw [hab, add_dotProduct, smul_dotProduct, smul_dotProduct, hvv, smul_eq_mul, smul_eq_mul] at hav
    have h1 : (p : ℤ) * ((p : ℤ) * (b ⬝ᵥ (E.G *ᵥ v))) = (p : ℤ) * ((p : ℤ) * (z - 2 * j * t)) := by
      linear_combination hav
    have h2 := mul_left_cancel₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : ℤ) ≠ 0) h1
    obtain ⟨r, hr⟩ : (p : ℤ) ∣ b ⬝ᵥ (E.G *ᵥ v) :=
      ⟨z - 2 * j * t, mul_left_cancel₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : ℤ) ≠ 0) h2⟩
    exact ⟨r, by rw [bf_cast, hr]; push_cast; ring⟩
  have hx' : x = castVec n b + j • ((p : ℚ)⁻¹ • castVec n v) := by
    rw [hxa, hab, map_add, map_zsmul, map_zsmul, smul_add, smul_comm, ← Int.cast_smul_eq_zsmul ℚ (p : ℤ),
      Int.cast_natCast, inv_smul_smul₀ hp0, add_comm]
  rw [hx']
  exact add_mem (AddSubgroup.mem_sup_left hbM)
    (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)) _)

end Dual

end RH.PlaneJoins

#print axioms RH.PlaneJoins.EvenGram.U_add
#print axioms RH.PlaneJoins.qz_add
#print axioms RH.PlaneJoins.qz_smul
#print axioms RH.PlaneJoins.two_qz
#print axioms RH.PlaneJoins.red_mulVec
#print axioms RH.PlaneJoins.qf_red
#print axioms RH.PlaneJoins.Ubar_add
#print axioms RH.PlaneJoins.det_Gbar
#print axioms RH.PlaneJoins.gram_lines_odd
#print axioms RH.PlaneJoins.gram_lines_lagrangian
#print axioms RH.PlaneJoins.bf_cast
#print axioms RH.PlaneJoins.castVec_injective
#print axioms RH.PlaneJoins.mem_M_iff
#print axioms RH.PlaneJoins.M_le_of_line
#print axioms RH.PlaneJoins.v_mem_M
#print axioms RH.PlaneJoins.nbrG_le_of_line
#print axioms RH.PlaneJoins.nbrG_eq_of_line
#print axioms RH.PlaneJoins.inf_nbrG
#print axioms RH.PlaneJoins.Gbar_ne_zero
#print axioms RH.PlaneJoins.line_of_nbrG_eq
#print axioms RH.PlaneJoins.red_isotropic
#print axioms RH.PlaneJoins.exists_adm
#print axioms RH.PlaneJoins.card_eq_mul_of_fibres'
#print axioms RH.PlaneJoins.card_lineVecsG
#print axioms RH.PlaneJoins.lineNbrG_eq
#print axioms RH.PlaneJoins.card_lines_eq
#print axioms RH.PlaneJoins.card_nbSet_odd
#print axioms RH.PlaneJoins.card_nbSet_lagrangian
#print axioms RH.PlaneJoins.bf_symm
#print axioms RH.PlaneJoins.bf_integral
#print axioms RH.PlaneJoins.bf_even
#print axioms RH.PlaneJoins.mulVec_adjugate
#print axioms RH.PlaneJoins.exists_prim_adm
#print axioms RH.PlaneJoins.kneser_of_line
#print axioms RH.PlaneJoins.e8Gram
#print axioms RH.PlaneJoins.det_cartanE8
#print axioms RH.PlaneJoins.det_e8Gram
#print axioms RH.PlaneJoins.e8_count
#print axioms RH.PlaneJoins.rank4_lines
#print axioms RH.PlaneJoins.photonCount_boosts
#print axioms RH.PlaneJoins.nbSet_boosts
#print axioms RH.PlaneJoins.prop_of_ker_le
#print axioms RH.PlaneJoins.lat_unimodular
#print axioms RH.PlaneJoins.nbrG_unimodular
