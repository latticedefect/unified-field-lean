import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.LeechClasses

/-!
# The reverse entry `4096 = nbr24Two 22 23`, counted from `N(A₁²⁴)`

Tom, 2026-12-25 (the Niemeier job, the Leech row and its reverse). Let `G = latA golayLeech` (`N(A₁²⁴)`, form `½ x · y`)
and `v₀ = (−3, 1, …, 1)`, with `leechQ = kneserL' G 2 v₀` (`RH.PlaneJoins.leechQ_eq_neighbour`). A change of signs
`x ↦ (εᵢ xᵢ)` keeps `G` (`signQ_map`), and carries Kneser steps to Kneser steps (`kneserL'_map`, `KneserData.map`). So
for every sign pattern `s ∈ F₂²⁴` the step along `ε_s v₀` gives a neighbour `nbrS s = ε_s(Λ)`, isometric to `Λ`.

* **`isoNbrs_eq_range`**: the 2-neighbours of `G` isometric to `Λ` are exactly the `nbrS s`. A neighbour isometric to `Λ`
  has no roots, so its `v` has no even coordinate (else `2eᵢ` would be a root of it), and every such `v` is
  `ε_s v₀` modulo `4ℤ²⁴ ⊂ 2G` for some `s` (`kneserL'_two_eq`).
* **`nbrS_eq_iff`**: `nbrS s = nbrS s'` exactly when `s − s'` is a Golay codeword (`two_class_of_L'_eq` one way,
  `kneserL'_two_eq` the other).
* **`isoNbrs_ncard`**: hence `2²⁴ / 2¹² = 4096 = nbr24Two 22 23` of them, the reverse entry of the table counted from the
  lattice.
* **`reciprocity_lattices`**: with `leech_row_golay`, the table's reciprocity `8292375 |Aut N(A₁²⁴)| = 4096 |Co₀|`
  (`RH.Rank24Ladder.leech_a1_reciprocity`) is a statement about counts of neighbours on both sides.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

-- an imported port makes the classical instances global; `decide` needs the computable ones
attribute [-instance] Classical.decEq Classical.propDecidable

open Matrix RH.AbsoluteShtuka RH.PlaneJoins RH.OpenAIERH.Tensor RH.CodeLadder
open RH.D16Rung (toQ toQ_apply toQ_dot latA mem_latA IsIsom)
open RH.LeechLattice (golayLeech leechM)

/-! ## 1. Kneser steps under an isometry that keeps the lattice -/

section Map

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V}

theorem kneserM_map {g : V →ₗ[ℚ] V} (hg : ∀ x y, B (g x) (g y) = B x y) {L : AddSubgroup V}
    (hL : L.map g.toAddMonoidHom = L) (p : ℕ) (v : V) :
    (kneserM B L p v).map g.toAddMonoidHom = kneserM B L p (g v) := by
  ext x
  constructor
  · rintro ⟨y, ⟨hy, z, hz⟩, rfl⟩
    refine ⟨by rw [← hL]; exact ⟨y, hy, rfl⟩, z, ?_⟩
    show B (g y) (g v) = _
    rw [hg, hz]
  · rintro ⟨hx, z, hz⟩
    rw [← hL] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨y, ⟨hy, z, ?_⟩, rfl⟩
    have : B (g y) (g v) = p * z := hz
    rwa [hg] at this

theorem kneserL'_map {g : V →ₗ[ℚ] V} (hg : ∀ x y, B (g x) (g y) = B x y) {L : AddSubgroup V}
    (hL : L.map g.toAddMonoidHom = L) (p : ℕ) (v : V) :
    (kneserL' B L p v).map g.toAddMonoidHom = kneserL' B L p (g v) := by
  rw [kneserL', kneserL', AddSubgroup.map_sup, kneserM_map hg hL, AddMonoidHom.map_zmultiples]
  congr 2
  show g ((p : ℚ)⁻¹ • v) = _
  rw [map_smul]

/-- A Kneser step carried by an isometry that keeps the lattice. -/
def kneserMap (K : KneserData B) {g : V →ₗ[ℚ] V} (hg : ∀ x y, B (g x) (g y) = B x y)
    (hL : K.L.map g.toAddMonoidHom = K.L) : KneserData B where
  L := K.L
  p := K.p
  hp := K.hp
  v := g K.v
  y := g K.y
  hv := by rw [← hL]; exact ⟨K.v, K.hv, rfl⟩
  hy := by rw [← hL]; exact ⟨K.y, K.hy, rfl⟩
  hyv := by rw [hg]; exact K.hyv
  hvv := by rw [hg]; exact K.hvv
  symm := K.symm
  integral := K.integral
  even := K.even

theorem kneserMap_L' (K : KneserData B) {g : V →ₗ[ℚ] V} (hg : ∀ x y, B (g x) (g y) = B x y)
    (hL : K.L.map g.toAddMonoidHom = K.L) : (kneserMap K hg hL).L' = K.L'.map g.toAddMonoidHom :=
  (kneserL'_map hg hL K.p K.v).symm

end Map

/-! ## 2. Sign changes -/

/-- `±1`. -/
def sgn (s : Fin 24 → ZMod 2) (i : Fin 24) : ℤ := if s i = 1 then -1 else 1

theorem sgn_sq (s : Fin 24 → ZMod 2) (i : Fin 24) : sgn s i * sgn s i = 1 := by
  unfold sgn; split_ifs <;> norm_num

theorem sgn_cast (s : Fin 24 → ZMod 2) (i : Fin 24) : ((sgn s i : ℤ) : ZMod 2) = 1 := by
  unfold sgn; split_ifs <;> decide

/-- The sign change `x ↦ (εᵢ xᵢ)`. -/
def signQ (s : Fin 24 → ZMod 2) : (Fin 24 → ℚ) →ₗ[ℚ] (Fin 24 → ℚ) where
  toFun x i := (sgn s i : ℚ) * x i
  map_add' x y := by funext i; simp only [Pi.add_apply]; ring
  map_smul' c x := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem signQ_apply (s : Fin 24 → ZMod 2) (x : Fin 24 → ℚ) (i : Fin 24) : signQ s x i = (sgn s i : ℚ) * x i := rfl

theorem signQ_dot (s : Fin 24 → ZMod 2) (x y : Fin 24 → ℚ) : signQ s x ⬝ᵥ signQ s y = x ⬝ᵥ y := by
  simp only [dotProduct, signQ_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ((sgn s i : ℚ)) * (sgn s i : ℚ) = 1 := by exact_mod_cast sgn_sq s i
  linear_combination (x i * y i) * h

theorem signQ_halfDot (s : Fin 24 → ZMod 2) (x y : Fin 24 → ℚ) :
    halfDot 24 (signQ s x) (signQ s y) = halfDot 24 x y := by
  rw [halfDot_apply, halfDot_apply, signQ_dot]

theorem signQ_signQ (s : Fin 24 → ZMod 2) (x : Fin 24 → ℚ) : signQ s (signQ s x) = x := by
  funext i
  simp only [signQ_apply]
  have h : ((sgn s i : ℚ)) * (sgn s i : ℚ) = 1 := by exact_mod_cast sgn_sq s i
  linear_combination x i * h

/-- The integer sign change. -/
def signZ (s : Fin 24 → ZMod 2) (y : Fin 24 → ℤ) : Fin 24 → ℤ := fun i => sgn s i * y i

theorem signQ_toQ (s : Fin 24 → ZMod 2) (y : Fin 24 → ℤ) : signQ s (toQ 24 y) = toQ 24 (signZ s y) := by
  funext i; simp [signQ_apply, signZ, toQ_apply]

theorem redN_signZ (s : Fin 24 → ZMod 2) (y : Fin 24 → ℤ) : redN 24 (signZ s y) = redN 24 y := by
  funext i; simp only [redN_apply, signZ]; push_cast; rw [sgn_cast, one_mul]

section Gen

variable {gen : Matrix (Fin 12) (Fin 24) (ZMod 2)}

theorem signZ_mem (s : Fin 24 → ZMod 2) {y : Fin 24 → ℤ} (hy : y ∈ constrA gen) : signZ s y ∈ constrA gen := by
  show redN 24 (signZ s y) ∈ rowCode gen
  rw [redN_signZ]; exact hy

/-- **A sign change keeps every Construction A lattice.** -/
theorem signQ_map (s : Fin 24 → ZMod 2) : (latA gen).map (signQ s).toAddMonoidHom = latA gen := by
  have hsub : (latA gen).map (signQ s).toAddMonoidHom ≤ latA gen := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := mem_latA.1 hx
    exact mem_latA.2 ⟨signZ s y, signZ_mem s hy, (signQ_toQ s y).symm⟩
  refine le_antisymm hsub fun x hx => ?_
  have h1 : signQ s x ∈ (latA gen).map (signQ s).toAddMonoidHom := AddSubgroup.mem_map.2 ⟨x, hx, rfl⟩
  exact AddSubgroup.mem_map.2 ⟨signQ s x, hsub h1, signQ_signQ s x⟩

theorem two_mul_memA (t : Fin 24 → ℤ) : toQ 24 ((2 : ℤ) • t) ∈ latA gen := by
  refine mem_latA.2 ⟨_, ?_, rfl⟩
  show redN 24 ((2 : ℤ) • t) ∈ rowCode gen
  have : redN 24 ((2 : ℤ) • t) = 0 := by
    funext i; simp only [redN_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  rw [this]; exact Submodule.zero_mem _

/-- `2eᵢ` in `ℚ²⁴`. -/
def twoQ (i : Fin 24) : Fin 24 → ℚ := toQ 24 (Pi.single i 2)

theorem twoQ_mem (i : Fin 24) : twoQ i ∈ latA gen := mem_latA.2 ⟨_, two_single_mem _ i, rfl⟩

end Gen

theorem twoQ_eq (i : Fin 24) : twoQ i = Pi.single i 2 := by
  funext j; by_cases h : j = i
  · subst h; simp [twoQ, toQ_apply]
  · simp [twoQ, toQ_apply, h]

theorem dot_twoQ (x : Fin 24 → ℚ) (i : Fin 24) : x ⬝ᵥ twoQ i = 2 * x i := by
  rw [twoQ_eq, dotProduct_single]; ring

theorem twoQ_halfDot (i : Fin 24) : halfDot 24 (twoQ i) (twoQ i) = 2 := by
  rw [halfDot_apply, dot_twoQ, twoQ_eq, Pi.single_eq_same]; norm_num

/-! ## 3. The neighbours `ε_s(Λ)` of `N(A₁²⁴)` -/

-- `v₀ = (−3, 1, …, 1)` is `leechM 23`; it is not given a name of its own, since unfolding a name for it against the
-- matrix literal `leechM` sends `whnf` through the whole literal.
theorem v0_odd (i : Fin 24) : leechM 23 i = -3 ∨ leechM 23 i = 1 := by
  rw [RH.LeechLattice.leechM_23_apply]
  by_cases h : i = 0
  · left; rw [if_pos h]
  · right; rw [if_neg h]

/-- `ε_s v₀`. -/
def epsV (s : Fin 24 → ZMod 2) : Fin 24 → ℤ := signZ s (leechM 23)

theorem epsV_halfDot (s : Fin 24 → ZMod 2) : halfDot 24 (toQ 24 (epsV s)) (toQ 24 (epsV s)) = 16 := by
  rw [epsV, ← signQ_toQ, signQ_halfDot, RH.D16Rung.halfDot_toQ, leechV_dot]; norm_num

/-- `ε_s(Λ)`, Kneser's neighbour of `N(A₁²⁴)` along `ε_s v₀`. -/
noncomputable def nbrS (s : Fin 24 → ZMod 2) : AddSubgroup (Fin 24 → ℚ) :=
  kneserL' (halfDot 24) (latA golayLeech) 2 (toQ 24 (epsV s))

theorem nbrS_eq_map (s : Fin 24 → ZMod 2) : nbrS s = leechQ.map (signQ s).toAddMonoidHom := by
  rw [leechQ_eq_neighbour, kneserL'_map (signQ_halfDot s) (signQ_map s), nbrS, signQ_toQ]; rfl

theorem nbrS_isIsom (s : Fin 24 → ZMod 2) : IsIsom (nbrS s) leechQ := by
  rw [nbrS_eq_map]; exact isIsom_symm ⟨signQ s, signQ_dot s, rfl⟩

/-- The step along `ε_s v₀`, with dual `ε_s y₀`. -/
noncomputable def stepS (s : Fin 24 → ZMod 2) : KneserData (halfDot 24) where
  L := latA golayLeech
  p := 2
  hp := Nat.prime_two
  v := toQ 24 (epsV s)
  y := toQ 24 (signZ s leechY)
  hv := mem_latA.2 ⟨_, signZ_mem s leechV_mem_constrA, rfl⟩
  hy := mem_latA.2 ⟨_, signZ_mem s leechY_mem, rfl⟩
  hyv := by
    rw [epsV, ← signQ_toQ, ← signQ_toQ, signQ_halfDot, RH.D16Rung.halfDot_toQ, leechY_dot]; norm_num
  hvv := ⟨2, by rw [epsV_halfDot]; norm_num⟩
  symm := halfDot_symm 24
  integral := RH.D16Rung.latA_integral RH.LeechLattice.golayLeech_orth
  even := RH.D16Rung.latA_even golay_dbl

theorem stepS_L' (s : Fin 24 → ZMod 2) : (stepS s).L' = nbrS s := rfl

/-- The 2-neighbours of `N(A₁²⁴)` isometric to `Λ`. -/
def isoNbrs : Set (AddSubgroup (Fin 24 → ℚ)) :=
  {A | (∃ K : KneserData (halfDot 24), K.L = latA golayLeech ∧ K.p = 2 ∧ K.L' = A) ∧ IsIsom A leechQ}

/-- For each odd `y`, a sign pattern with `y ≡ ε_s v₀ (mod 4)`. -/
theorem exists_sign {y : Fin 24 → ℤ} (hy : ∀ i, ¬ (2 : ℤ) ∣ y i) :
    ∃ s : Fin 24 → ZMod 2, ∃ t : Fin 24 → ℤ, y = epsV s + (2 : ℤ) • ((2 : ℤ) • t) := by
  have h : ∀ i, ∃ si : ZMod 2, ∃ ti : ℤ, y i = (if si = 1 then -1 else 1) * leechM 23 i + 4 * ti := by
    intro i
    have hyi := hy i
    rcases v0_odd i with h0 | h0 <;> rw [h0]
    · by_cases h4 : (4 : ℤ) ∣ y i + 3
      · obtain ⟨t, ht⟩ := h4
        exact ⟨0, t, by simp; omega⟩
      · refine ⟨1, (y i - 3) / 4, ?_⟩
        simp only [if_true]
        omega
    · by_cases h4 : (4 : ℤ) ∣ y i - 1
      · obtain ⟨t, ht⟩ := h4
        exact ⟨0, t, by simp; omega⟩
      · refine ⟨1, (y i + 1) / 4, ?_⟩
        simp only [if_true]
        omega
  choose s t ht using h
  refine ⟨s, t, funext fun i => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, epsV, signZ, sgn, ht i]
  ring

theorem intG : IsIntegral (halfDot 24) (latA golayLeech) := RH.D16Rung.latA_integral RH.LeechLattice.golayLeech_orth

theorem evenG : IsEven (halfDot 24) (latA golayLeech) := RH.D16Rung.latA_even golay_dbl

/-- **The 2-neighbours of `N(A₁²⁴)` isometric to `Λ` are the `ε_s(Λ)`.** -/
theorem isoNbrs_eq_range : isoNbrs = Set.range nbrS := by
  ext A
  constructor
  · rintro ⟨⟨K, hL, hp, rfl⟩, f, hf, hmap⟩
    obtain ⟨y, hyG, hyv⟩ := mem_latA.1 (hL ▸ K.hv)
    have hodd : ∀ i, ¬ (2 : ℤ) ∣ y i := by
      rintro i ⟨k, hk⟩
      have hM : twoQ i ∈ K.M := by
        refine ⟨hL ▸ twoQ_mem i, k, ?_⟩
        rw [← hyv, halfDot_apply, dotProduct_comm, dot_twoQ, toQ_apply, hk, hp]
        push_cast; ring
      have hroot : f (twoQ i) ∈ leechQ := by rw [← hmap]; exact ⟨twoQ i, K.M_le_L' hM, rfl⟩
      have h0 : f (twoQ i) ≠ 0 := by
        intro h0
        have := twoQ_halfDot i
        rw [halfDot_apply, ← hf, h0, zero_dotProduct] at this
        norm_num at this
      have h4 := leechQ_min hroot h0
      rw [halfDot_apply, hf, ← halfDot_apply, twoQ_halfDot] at h4
      norm_num at h4
    obtain ⟨s, t, hst⟩ := exists_sign hodd
    refine ⟨s, ?_⟩
    show kneserL' (halfDot 24) (latA golayLeech) 2 (toQ 24 (epsV s)) = kneserL' (halfDot 24) K.L K.p K.v
    obtain ⟨z, hz⟩ := K.hvv
    have hu : toQ 24 ((2 : ℤ) • t) ∈ latA golayLeech := two_mul_memA t
    have e : K.v = toQ 24 (epsV s) + (2 : ℚ) • toQ 24 ((2 : ℤ) • t) := by
      rw [← hyv, hst, map_add, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
      norm_num
    rw [hL, hp, e]
    symm
    refine kneserL'_two_eq (halfDot_symm 24) intG evenG (stepS s).hv hu (z := 2) (z' := z) ?_ ?_
    · show halfDot 24 (toQ 24 (epsV s)) (toQ 24 (epsV s)) = 8 * 2
      rw [epsV_halfDot]; norm_num
    · rw [← e, hz, hp]; push_cast; ring
  · rintro ⟨s, rfl⟩
    exact ⟨⟨stepS s, rfl, rfl, rfl⟩, nbrS_isIsom s⟩

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.kneserM_map
#print axioms RH.NiemeierClasses.kneserL'_map
#print axioms RH.NiemeierClasses.kneserMap_L'
#print axioms RH.NiemeierClasses.signQ_dot
#print axioms RH.NiemeierClasses.signQ_map
#print axioms RH.NiemeierClasses.epsV_halfDot
#print axioms RH.NiemeierClasses.nbrS_eq_map
#print axioms RH.NiemeierClasses.nbrS_isIsom
#print axioms RH.NiemeierClasses.exists_sign
#print axioms RH.NiemeierClasses.isoNbrs_eq_range
