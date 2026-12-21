import Vendor.Whole.Dec21.EichlerRelation.NeighbourVectors
import Vendor.Whole.Dec15.HurwitzShtuka.HurwitzShtuka
import Vendor.Whole.Dec15.GlobalShtuka.GlobalShtuka

/-!
# Eichler's neighbour identity on the rank-16 genus, line by line

- `tuple_mem_L'_iff_lift`: for a Kneser step `K` at `p` and `g` vectors `x` with integral Gram matrix and even norms,
  `x` lies in the neighbour `L'` iff `p x ∈ (pL + ℤv)^g` and, when `x` already lies in `L`, `x ⊥ v` mod `p`. This is
  Eichler's identity for one neighbour, in degree `g`: the configurations of `L'` with Gram `T` are the configurations of
  `L` orthogonal to the line mod `p` (old) and `1/p` times the configurations of `L` with Gram `p²T` on the line (new).
- `exists_kneser_on_line`: in a lattice of `ℚⁿ` with integer coordinates, containing every `2eᵢ` and for every `i` a
  vector with odd `i`-th coordinate (Construction A of a code containing the all-ones word), every vector that is
  isotropic and nonzero mod an odd prime `p` is, mod `pL`, the `v` of a Kneser step at `p`.
- On `E8 ⊕ E8` (`e8e8 = glue e8 e8`): `e8e8_kneser_on_line`, every nonzero isotropic vector mod an odd `p` carries a
  Kneser step, and `e8e8_neighbour_tuples`, the configurations of its neighbour are the old and the new ones.

Why it is here: `RH.GluedGenus.CountCL` counts the `p`-neighbours of `E8 ⊕ E8` that are `D16⁺`, one per isotropic line of
`(E8 ⊕ E8)/p`; the tree's Kneser steps of `E8 ⊕ E8` were only `E8`'s glued with an untouched `E8`
(`RH.GlobalShtuka.kneserGlue`), whose neighbours are all `E8 ⊕ E8`. These are the steps along every line, the ones that
reach `D16⁺`, with the degree-`g` identity that Eichler's commutation relation sums over the lines.
-/

set_option autoImplicit false

namespace RH.EichlerRelation

open RH.AbsoluteShtuka

/-! ## The identity for one neighbour, in degree `g` -/

section Tuple

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V} (K : KneserData B)

theorem not_dvd_of_not_mem {w m : V} (hm : m ∈ K.L) {k : ℤ} (hk : (K.p : ℤ) • w = (K.p : ℤ) • m + k • K.v)
    (hw : w ∉ K.L) : ¬ (K.p : ℤ) ∣ k := by
  rintro ⟨j, rfl⟩
  apply hw
  have : w = m + j • K.v := by
    refine zsmul_cancel K ?_
    rw [hk, smul_add, smul_smul]
  rw [this]
  exact K.L.add_mem hm (K.L.zsmul_mem K.hv j)

/-- **Eichler's identity for one neighbour, in degree `g`.** -/
theorem tuple_mem_L'_iff_lift {g : ℕ} (x : Fin g → V) (hint : ∀ i j, ∃ t : ℤ, B (x i) (x j) = t)
    (heven : ∀ i, ∃ c : ℤ, B (x i) (x i) = 2 * c) :
    (∀ i, x i ∈ K.L') ↔ (∀ i, ∃ m ∈ K.L, ∃ k : ℤ, (K.p : ℤ) • x i = (K.p : ℤ) • m + k • K.v) ∧
      ((∀ i, x i ∈ K.L) → ∀ i, ∃ z : ℤ, B (x i) K.v = K.p * z) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun hL i => ?_⟩
    · obtain ⟨m, hm, k, hk⟩ := K.mem_L'_iff.mp (h i)
      refine ⟨m, K.M_le_L hm, k, ?_⟩
      rw [← hk, smul_add, smul_smul, K.zsmul_w]
    · have hM : x i ∈ K.M := by rw [← K.inf_eq]; exact AddSubgroup.mem_inf.mpr ⟨hL i, h i⟩
      exact hM.2
  · rintro ⟨hlift, horth⟩ i
    by_cases hall : ∀ j, x j ∈ K.L
    · exact K.M_le_L' ⟨hall i, horth hall i⟩
    · simp only [not_forall] at hall
      obtain ⟨j, hj⟩ := hall
      by_cases hi : x i ∈ K.L
      · obtain ⟨m, hm, k, hk⟩ := hlift j
        have hpk := not_dvd_of_not_mem K hm hk hj
        obtain ⟨t, ht⟩ := hint i j
        obtain ⟨b1, hb1⟩ := K.integral (x i) hi m hm
        obtain ⟨b2, hb2⟩ := K.integral (x i) hi K.v K.hv
        have hB := congrArg (B (x i)) hk
        simp only [map_add, map_zsmul, zsmul_eq_mul, ht, hb1, hb2] at hB
        have hkey : k * b2 = K.p * (t - b1) := by
          have : ((k * b2 : ℤ) : ℚ) = ((K.p * (t - b1) : ℤ) : ℚ) := by push_cast; linear_combination -hB
          exact_mod_cast this
        have hdvd : (K.p : ℤ) ∣ k * b2 := ⟨_, hkey⟩
        rcases Int.Prime.dvd_mul' K.hp hdvd with hpk' | ⟨z, hz⟩
        · exact absurd hpk' hpk
        · exact K.M_le_L' ⟨hi, z, by rw [hb2, hz]; push_cast; ring⟩
      · obtain ⟨c, hc⟩ := heven i
        exact (mem_L'_even_iff K hc).mpr (Or.inr ⟨hi, hlift i⟩)

end Tuple

/-! ## Kneser steps along every isotropic line -/

section Lines

variable {n : ℕ}

open RH.HurwitzShtuka

/-- `2eₖ`. -/
noncomputable def twoE (k : Fin n) : Fin n → ℚ := fun j => if j = k then 2 else 0

theorem dot_twoE (k : Fin n) (x : Fin n → ℚ) : twoE k ⬝ᵥ x = 2 * x k := by
  simp [twoE, dotProduct, ite_mul, Finset.sum_ite_eq']

theorem halfDot_twoE (k : Fin n) (x : Fin n → ℚ) : halfDot n (twoE k) x = x k := by
  rw [halfDot_apply, dot_twoE]
  ring

theorem twoE_mem {L : AddSubgroup (Fin n → ℚ)} (hs : TwoSpans L) (k : Fin n) : twoE k ∈ L := by
  convert hs k using 1
  funext j
  simp [twoE, Pi.single_apply]

theorem isCoprime_two_mul {a : ℤ} {p : ℕ} (hp : p.Prime) (ha : a % 2 = 1) (hpa : ¬ (p : ℤ) ∣ a) :
    IsCoprime a (2 * p) := by
  have h2 : IsCoprime a 2 := ⟨1, -(a / 2), by omega⟩
  have hp' : IsCoprime a p := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hd : Int.gcd a p ∣ p := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a (p : ℤ))
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · exact h
    · exfalso
      apply hpa
      have := Int.gcd_dvd_left a (p : ℤ)
      rwa [h] at this
  exact h2.mul_right hp'

/-- **Every nonzero isotropic vector mod an odd prime carries a Kneser step.** In a lattice `L ⊂ ℚⁿ` with integer
coordinates, containing every `2eᵢ` and for each `i` a vector with odd `i`-th coordinate, integral and even for `½ x·y`:
for an odd prime `p` and `u₀ ∈ L` with `p ∤ u₀ᵢ` and `½ u₀·u₀ = 2pm`, there is a Kneser step at `p` with `v ≡ u₀` mod `pL`. -/
theorem exists_kneser_on_line (L : AddSubgroup (Fin n → ℚ)) (hi : IntCoords L) (hs : TwoSpans L)
    (hodd : ∀ i, ∃ u ∈ L, ∃ z : ℤ, u i = 2 * z + 1) (hint : IsIntegral (halfDot n) L) (hev : IsEven (halfDot n) L)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 2 ≤ n) {u0 : Fin n → ℚ} (hu0 : u0 ∈ L) {i : Fin n} {a : ℤ}
    (hai : u0 i = a) (hpa : ¬ (p : ℤ) ∣ a) {m : ℤ} (hiso : halfDot n u0 u0 = 2 * p * m) :
    ∃ K : KneserData (halfDot n), K.L = L ∧ K.p = p ∧ ∃ z ∈ L, K.v = u0 + (p : ℤ) • z := by
  have htwo : ∀ k, twoE k ∈ L := twoE_mem hs
  have hpodd : (p : ℤ) % 2 = 1 := by
    rcases hp.eq_two_or_odd' with h | h
    · exact absurd h hp2
    · obtain ⟨r, hr⟩ := h; omega
  -- Step 1: an odd `i`-th coordinate, prime to `p`.
  obtain ⟨w1, hw1, a1, ha1, ha1odd, hpa1⟩ : ∃ w1 ∈ L, ∃ a1 : ℤ, u0 i + p * w1 i = a1 ∧ a1 % 2 = 1 ∧
      ¬ (p : ℤ) ∣ a1 := by
    by_cases ha : a % 2 = 1
    · exact ⟨0, L.zero_mem, a, by simp [hai], ha, hpa⟩
    · obtain ⟨u, hu, z, hz⟩ := hodd i
      refine ⟨u, hu, a + p * (2 * z + 1), by rw [hai, hz]; push_cast; ring, ?_, ?_⟩
      · have : (p * (2 * z + 1)) % 2 = 1 := by
          rw [Int.mul_emod, hpodd]; omega
        omega
      · intro hd
        apply hpa
        have : (p : ℤ) ∣ a + p * (2 * z + 1) - p * (2 * z + 1) := dvd_sub hd (dvd_mul_right _ _)
        simpa using this
  -- Step 2: a second index `k`.
  obtain ⟨k, hki⟩ : ∃ k : Fin n, k ≠ i := by
    by_cases h0 : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by rw [Fin.ext_iff] at h; simp at h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by rw [Fin.ext_iff] at h; simp at h; omega⟩
  have hw1' : u0 + (p : ℤ) • w1 ∈ L := L.add_mem hu0 (L.zsmul_mem hw1 _)
  obtain ⟨b1, hb1⟩ := hi _ hw1' k
  have hb1' : u0 k + p * w1 k = b1 := by
    rw [← hb1]; simp [Pi.add_apply, zsmul_eq_mul]
  obtain ⟨c, d, hcd⟩ := isCoprime_two_mul hp ha1odd hpa1
  -- `W = w₁ + t·2eₖ`, `u₂ = u₀ + pW`.
  obtain ⟨W, hWdef⟩ : ∃ W : Fin n → ℚ, W = w1 + (d * (1 - b1)) • twoE k := ⟨_, rfl⟩
  have hW : W ∈ L := by rw [hWdef]; exact L.add_mem hw1 (L.zsmul_mem (htwo k) _)
  have hWi : W i = w1 i := by
    rw [hWdef]; simp [twoE, hki.symm]
  have hWk : W k = w1 k + 2 * (d * (1 - b1)) := by
    rw [hWdef]; simp [twoE, zsmul_eq_mul]; ring
  obtain ⟨u2, hu2def⟩ : ∃ u2 : Fin n → ℚ, u2 = u0 + (p : ℤ) • W := ⟨_, rfl⟩
  have hu2 : u2 ∈ L := by rw [hu2def]; exact L.add_mem hu0 (L.zsmul_mem hW _)
  have hu2i : u2 i = a1 := by
    rw [hu2def]; simp only [Pi.add_apply, Pi.smul_apply]; simp only [zsmul_eq_mul, hWi]; rw [← ha1]; push_cast; ring
  have hu2k : u2 k = b1 + 2 * p * (d * (1 - b1)) := by
    rw [hu2def]; simp only [Pi.add_apply, Pi.smul_apply]; simp only [zsmul_eq_mul, hWk]
    push_cast
    linear_combination hb1'
  -- Step 3: the dual vector `y`, with `½ y·u₂ = 1`.
  obtain ⟨y, hydef⟩ : ∃ y : Fin n → ℚ, y = (c * (1 - b1)) • twoE i + (1 : ℤ) • twoE k := ⟨_, rfl⟩
  have hy : y ∈ L := by rw [hydef]; exact L.add_mem (L.zsmul_mem (htwo i) _) (L.zsmul_mem (htwo k) _)
  have hyv : halfDot n y u2 = 1 := by
    rw [halfDot_apply, hydef, add_dotProduct, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
      smul_dotProduct, smul_dotProduct, dot_twoE, dot_twoE, hu2i, hu2k, smul_eq_mul, smul_eq_mul]
    have : ((c * a1 + d * (2 * p) : ℤ) : ℚ) = 1 := by exact_mod_cast hcd
    push_cast at this ⊢
    linear_combination (1 - (b1 : ℚ)) * this
  -- Step 4: `u₂` is isotropic mod `p`.
  obtain ⟨β, hβ⟩ := hint u0 hu0 W hW
  obtain ⟨e, he⟩ := hev W hW
  have h1 : u0 ⬝ᵥ u0 = 4 * p * m := by rw [halfDot_apply] at hiso; linarith
  have h2 : u0 ⬝ᵥ W = 2 * β := by rw [halfDot_apply] at hβ; linarith
  have h3 : W ⬝ᵥ W = 4 * e := by rw [halfDot_apply] at he; linarith
  have hvv : halfDot n u2 u2 = 2 * p * ((m + β + p * e : ℤ) : ℚ) := by
    rw [halfDot_apply, hu2def, ← Int.cast_smul_eq_zsmul ℚ]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm W u0, h1, h2, h3]
    push_cast
    ring
  refine ⟨kneserOfIsotropic L p hp u2 y hu2 hy hyv (m + β + p * e) hvv (halfDot_symm n) hint hev, rfl, rfl,
    W - (m + β + p * e) • y, L.sub_mem hW (L.zsmul_mem hy _), ?_⟩
  show u2 - ((p : ℤ) * (m + β + p * e)) • y = u0 + (p : ℤ) • (W - (m + β + p * e) • y)
  rw [hu2def, smul_sub, smul_smul]
  abel

end Lines

/-! ## `E8 ⊕ E8` -/

section E8E8

open RH.OpenAIERH.Tensor RH.GlobalShtuka RH.HurwitzShtuka

/-- `E8 ⊕ E8` in `ℚ¹⁶`, for `½ x·y`: the tree's `e8` glued with itself. -/
def e8e8 : AddSubgroup (Fin 16 → ℚ) := glue e8 e8

theorem e8_intCoords : RH.HurwitzShtuka.IntCoords e8 := by
  rintro _ ⟨w, _, rfl⟩ j
  exact ⟨w j, rfl⟩

/-- A vector of `ℚ⁸` with even integer coordinates lies in `e8`. -/
theorem mem_e8_of_even {x : Fin 8 → ℚ} (h : ∀ j, ∃ z : ℤ, x j = 2 * z) : x ∈ e8 := by
  choose z hz using h
  refine ⟨fun j => 2 * z j, ?_, ?_⟩
  · show red (fun j => 2 * z j) ∈ rmCode
    have : red (fun j => 2 * z j) = 0 := by
      funext j
      simp [red, Int.cast_mul]
      exact Or.inl rfl
    rw [this]
    exact rmCode.zero_mem
  · funext j
    rw [hz j]
    simp [castVec]

/-- The all-ones vector lies in `e8`. -/
theorem ones_mem_e8 : (fun _ => (1 : ℚ)) ∈ e8 := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · show red (fun _ => (1 : ℤ)) ∈ rmCode
    refine ⟨(0, 1), ?_⟩
    funext x
    simp [rmWord, red]
  · funext j
    simp [castVec]

theorem e8e8_intCoords : RH.HurwitzShtuka.IntCoords e8e8 := by
  intro x hx i
  obtain ⟨hl, hr⟩ := mem_glue.mp hx
  by_cases hlt : (i : ℕ) < 8
  · have hi : i = Fin.castAdd 8 (⟨i, hlt⟩ : Fin 8) := Fin.ext rfl
    rw [hi]
    exact e8_intCoords _ hl ⟨i, hlt⟩
  · have hi : i = Fin.natAdd 8 (⟨i - 8, by omega⟩ : Fin 8) := Fin.ext (by simp; omega)
    rw [hi]
    exact e8_intCoords _ hr _

theorem e8e8_twoSpans : RH.HurwitzShtuka.TwoSpans e8e8 := by
  intro i
  refine mem_glue.mpr ⟨mem_e8_of_even fun j => ?_, mem_e8_of_even fun j => ?_⟩
  · by_cases h : (Fin.castAdd 8 j : Fin 16) = i
    · exact ⟨1, by simp [restrL, h]⟩
    · exact ⟨0, by simp [restrL, h]⟩
  · by_cases h : (Fin.natAdd 8 j : Fin 16) = i
    · rw [Fin.natAdd_eq_addNat] at h
      exact ⟨1, by simp [restrR, h]⟩
    · rw [Fin.natAdd_eq_addNat] at h
      exact ⟨0, by simp [restrR, h]⟩

theorem e8e8_odd (i : Fin 16) : ∃ u ∈ e8e8, ∃ z : ℤ, u i = 2 * z + 1 :=
  ⟨fun _ => 1, mem_glue.mpr ⟨ones_mem_e8, ones_mem_e8⟩, 0, by simp⟩

theorem e8e8_integral : IsIntegral (halfDot 16) e8e8 := glue_isIntegral e8_integral e8_integral

theorem e8e8_even : IsEven (halfDot 16) e8e8 := glue_isEven e8_even e8_even

/-- **Eichler's identity on `E8 ⊕ E8`, line by line.** For an odd prime `p` and `u₀ ∈ E8 ⊕ E8` with `p ∤ u₀ᵢ` and
`½ u₀·u₀ = 2pm` (a nonzero isotropic vector mod `p`), there is a Kneser step of `E8 ⊕ E8` at `p` with `v ≡ u₀` mod `p`,
and the `g`-tuples (integral Gram, even norms) of its neighbour are exactly the old and the new ones. -/
theorem e8e8_eichler_line {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {u0 : Fin 16 → ℚ} (hu0 : u0 ∈ e8e8) {i : Fin 16}
    {a : ℤ} (hai : u0 i = a) (hpa : ¬ (p : ℤ) ∣ a) {m : ℤ} (hiso : halfDot 16 u0 u0 = 2 * p * m) :
    ∃ K : KneserData (halfDot 16), K.L = e8e8 ∧ K.p = p ∧ (∃ z ∈ e8e8, K.v = u0 + (p : ℤ) • z) ∧
      ∀ {g : ℕ} (x : Fin g → Fin 16 → ℚ), (∀ i j, ∃ t : ℤ, halfDot 16 (x i) (x j) = t) →
        (∀ i, ∃ c : ℤ, halfDot 16 (x i) (x i) = 2 * c) →
        ((∀ i, x i ∈ K.L') ↔ (∀ i, ∃ m ∈ e8e8, ∃ k : ℤ, (p : ℤ) • x i = (p : ℤ) • m + k • K.v) ∧
          ((∀ i, x i ∈ e8e8) → ∀ i, ∃ z : ℤ, halfDot 16 (x i) K.v = p * z)) := by
  obtain ⟨K, hL, hKp, hv⟩ := exists_kneser_on_line e8e8 e8e8_intCoords e8e8_twoSpans e8e8_odd e8e8_integral
    e8e8_even hp hp2 (by norm_num) hu0 hai hpa hiso
  refine ⟨K, hL, hKp, hv, fun x hint heven => ?_⟩
  have h := tuple_mem_L'_iff_lift K x hint heven
  rw [hL, hKp] at h
  exact h

end E8E8

end RH.EichlerRelation
