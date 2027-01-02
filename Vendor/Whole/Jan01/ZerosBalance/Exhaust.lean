import Vendor.Whole.Jan01.ZerosBalance.Eleven

/-!
# At `11`, the arrows at `2` are all the ideals: every right ideal between `2 I` and `I` is `2 I`, `I` or one of them

Tom, 2027-01-01: "Prove exhaustiveness".

`Eleven.lean` built six arrows `J_e = γ_e · I_y ⊆ I_x` at `2` and left open that they are all of them. Here, for each of the two
classes `x` (`L x`, the lattice `O` or `I`):

* **`classify`**: every right `O`-ideal `J` with `2 · L x ⊆ J ⊆ L x` is `2 · L x`, `L x`, or `J_e` for an arrow `e` out of `x`.
* **`arrows_are_ideals`**: each `J_e` is a right `O`-ideal (`Je_ideal`) with `2 · L x ⊆ J_e ⊆ L x`, and it is neither `L x`
  (`not_L_le_Je`, by its index `4`) nor `2 · L x` (`Je_ne_two`, index `4` against `16`).
* **`arrows_distinct`**: the three arrows out of a class give three different ideals.
* **`exhaustive`**: together with `brandt`, the Brandt matrix `[[1, 2], [3, 0]]` counts all the right ideals of index `4`
  between `2 I_x` and `I_x`, each once.

**The argument.** An element of `L x` is `S_ε = Σ ε_m v_m` with `ε ∈ {0, 1}⁴` modulo `2 · L x` (`reduce`), and
`S_ε + S_δ ≡ S_{ε ⊕ δ}` (`S_xor`). For each class the fifteen nonzero `ε` are of two kinds (`kind`, found with Sage, checked here):
six for which `S_ε O + 2 L x = L x` (`unit_mem`), and three on each arrow `e`, for which `S_ε O + 2 L x ⊇ J_e` and
`S_ε ∈ J_e` (`line_mem`, `in_mem`). A right ideal strictly above `2 L x` holds some `S_ε`; if it is of the first kind the
ideal is `L x`; if it is on the arrow `e` the ideal holds `J_e`, and anything more gives, with an element of `J_e`, one of
the first kind (`kind_close`, by `decide`). So it is `J_e`. All certificates are integer combinations checked in Lean; the
combinatorics of `{0, 1}⁴` are decided by the kernel.

**Triviality check.** This is `O/2O ≅ M₂(𝔽₂)`: its right ideals are `0`, the whole and the three lines of `𝔽₂²`, read on
each class. What is new is that the tree's six lattices are exactly those, checked in Lean, not the count of FLT.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

noncomputable section

namespace RH.ZerosBalance.Eleven

open RH.CdBalance RH.Thesis.Ricci.CMOrders QuaternionAlgebra Finset
open scoped Quaternion

/-! ## 1. The lattices between `2 L` and `L` -/

/-- The lattice of the class `x`. -/
def L (x : Fin 2) : Submodule ℤ B := Submodule.span ℤ (Set.range (bas x))

/-- Twice it. -/
def two (x : Fin 2) : Submodule ℤ B := Submodule.span ℤ (Set.range fun m => (2 : B) * bas x m)

/-- The ideal of the arrow `e`: `γ_e · I_{tgt e}`. -/
def Je (e : Fin 6) : Submodule ℤ B := Submodule.span ℤ (Set.range fun k => g e * bas (tgt e) k)

/-- A right ideal of `O`. -/
def IsRightIdeal (J : Submodule ℤ B) : Prop := ∀ y ∈ J, ∀ n, y * vO n ∈ J

theorem mem_of_certN {n : ℕ} {v : Fin n → B} {x : B} (c : Fin n → ℤ) (h : x = ∑ m, (c m : ℚ) • v m) :
    x ∈ Submodule.span ℤ (Set.range v) := by
  rw [h]
  refine Submodule.sum_mem _ fun m _ => ?_
  rw [Int.cast_smul_eq_zsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

theorem two_mul_eq (y : B) : (2 : B) * y = (2 : ℚ) • y := by rw [two_mul, two_smul]

/-- The digits of `ε ∈ {0, …, 15}`. -/
def bits : Fin 16 → Fin 4 → ℕ := ![![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 1], ![0, 1, 0, 1], ![1, 1, 0, 1], ![0, 0, 1, 1], ![1, 0, 1, 1], ![0, 1, 1, 1], ![1, 1, 1, 1]]

/-- `S_ε = Σ ε_m v_m`. -/
def S (x : Fin 2) (ε : Fin 16) : B := ∑ m, (bits ε m : ℚ) • bas x m

/-- `ε ⊕ δ`. -/
def xorF (a b : Fin 16) : Fin 16 := ⟨(a.val ^^^ b.val) % 16, Nat.mod_lt _ (by norm_num)⟩

theorem bits_xor : ∀ a b : Fin 16, ∀ m : Fin 4, bits a m + bits b m = bits (xorF a b) m + 2 * (bits a m * bits b m) := by
  decide +kernel

theorem bits_encode : ∀ b : Fin 4 → Fin 2, ∃ ε : Fin 16, ∀ m, bits ε m = b m := by decide +kernel

theorem bits_zero (m : Fin 4) : bits 0 m = 0 := by fin_cases m <;> rfl

theorem S_zero (x : Fin 2) : S x 0 = 0 := by simp [S, bits_zero]

theorem two_le_L (x : Fin 2) : two x ≤ L x := by
  rw [two, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  show (2 : B) * bas x m ∈ L x
  rw [two_mul]
  exact add_mem (Submodule.subset_span ⟨m, rfl⟩) (Submodule.subset_span ⟨m, rfl⟩)

/-- **Reduction mod `2`**: every element of `L x` is some `S_ε` modulo `2 L x`. -/
theorem reduce {x : Fin 2} {z : B} (hz : z ∈ L x) : ∃ ε : Fin 16, z - S x ε ∈ two x := by
  obtain ⟨c, rfl⟩ := coords_of_mem hz
  have hlt : ∀ m, (c m % 2).toNat < 2 := fun m => by
    have := Int.emod_nonneg (c m) two_ne_zero; have := Int.emod_lt_of_pos (c m) two_pos; omega
  obtain ⟨ε, hε⟩ := bits_encode fun m => ⟨(c m % 2).toNat, hlt m⟩
  refine ⟨ε, mem_of_certN (fun m => c m / 2) ?_⟩
  rw [S, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hb : (bits ε m : ℤ) = c m % 2 := by
    rw [hε m]; simp only [Fin.val_mk]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ two_ne_zero)
  have hq : (c m : ℚ) - (bits ε m : ℚ) = 2 * ((c m / 2 : ℤ) : ℚ) := by
    have h : c m % 2 + 2 * (c m / 2) = c m := by omega
    have : ((bits ε m : ℕ) : ℚ) = ((bits ε m : ℤ) : ℚ) := rfl
    rw [this, hb]
    have h' : ((c m % 2 : ℤ) : ℚ) + 2 * ((c m / 2 : ℤ) : ℚ) = (c m : ℚ) := by exact_mod_cast h
    linarith
  rw [← sub_smul, hq, two_mul_eq, smul_smul]
  congr 1; ring

/-- **`S_ε + S_δ ≡ S_{ε ⊕ δ}`** modulo `2 L x`. -/
theorem S_xor (x : Fin 2) (a b : Fin 16) : S x a + S x b - S x (xorF a b) ∈ two x := by
  refine mem_of_certN (fun m => ((bits a m * bits b m : ℕ) : ℤ)) ?_
  rw [S, S, S, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h := bits_xor a b m
  have hq : (bits a m : ℚ) + bits b m - bits (xorF a b) m = 2 * ((bits a m * bits b m : ℕ) : ℚ) := by
    have : ((bits a m + bits b m : ℕ) : ℚ) = ((bits (xorF a b) m + 2 * (bits a m * bits b m) : ℕ) : ℚ) := by rw [h]
    push_cast at this ⊢; linarith
  rw [← add_smul, ← sub_smul, hq, two_mul_eq, smul_smul]
  congr 1; push_cast; ring

/-- The generators of `S_ε O + 2 L x`. -/
def gens (x : Fin 2) (ε : Fin 16) : Fin 8 → B :=
  ![S x ε * vO 0, S x ε * vO 1, S x ε * vO 2, S x ε * vO 3, 2 * bas x 0, 2 * bas x 1, 2 * bas x 2, 2 * bas x 3]

theorem gens_le {x : Fin 2} {ε : Fin 16} {J : Submodule ℤ B} (hS : S x ε ∈ J) (hJ : IsRightIdeal J) (h2 : two x ≤ J) :
    Submodule.span ℤ (Set.range (gens x ε)) ≤ J := by
  rw [Submodule.span_le]
  rintro _ ⟨n, rfl⟩
  fin_cases n
  · exact hJ _ hS 0
  · exact hJ _ hS 1
  · exact hJ _ hS 2
  · exact hJ _ hS 3
  · exact h2 (Submodule.subset_span ⟨0, rfl⟩)
  · exact h2 (Submodule.subset_span ⟨1, rfl⟩)
  · exact h2 (Submodule.subset_span ⟨2, rfl⟩)
  · exact h2 (Submodule.subset_span ⟨3, rfl⟩)

/-! ## 2. The two kinds of residue, with their certificates -/

/-- The kind of `ε` in the class `x`: `e < 6` on the arrow `e`, `6` generating `L x`, `7` for `ε = 0`. Found with Sage. -/
def kind : Fin 2 → Fin 16 → Fin 8 := ![![7, 6, 6, 0, 6, 6, 1, 2, 6, 2, 6, 1, 0, 1, 2, 0], ![7, 6, 4, 6, 3, 4, 5, 4, 3, 6, 6, 5, 3, 5, 6, 6]]

def unitCert : Fin 2 → Fin 16 → Fin 4 → Fin 8 → ℤ := ![![![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0]],
      ![![0, (-1), 0, (-2), 0, 0, (-1), 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, (-1), 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![(-3), 0, 3, 0, 5, 0, 0, 0], ![0, 0, 0, 17, 0, (-25), 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, (-1), 0, 7, 0, (-10), 0, 0]],
      ![![6, 0, (-3), 0, (-7), 0, 0, 0], ![0, 11, 0, 11, 0, (-27), 0, 0], ![3, 0, (-1), 0, (-3), 0, 0, 0], ![0, 3, 0, 4, 0, (-9), 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, (-28), 0, 9, 0, 0, 14, 0], ![(-3), 0, 3, 0, 0, 5, 0, 0], ![0, (-9), 0, 3, 0, 0, 5, 0], ![1, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, (-53), 0, 35, 0, 0, 44, 0], ![6, 0, (-3), 0, 0, (-7), 0, 0], ![0, (-21), 0, 14, 0, 0, 18, 0], ![3, 0, (-1), 0, 0, (-3), 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]],
    ![![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![1, 0, 0, 0, 0, 0, 0, 0], ![473, 43, 0, 43, 0, (-150), 0, 0], ![(-35), (-77), (-7), 0, 0, 0, 25, 0], ![(-77), (-8), 0, (-7), 0, 25, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![(-3294), 183, 0, 183, 4301, 0, 0, 0], ![(-3437), 191, 0, 191, 4488, 0, 0, 0], ![2179604, (-111758), 323, (-121125), (-2838847), 0, (-7590), 0], ![(-47379), 2429, (-7), 2633, 61710, 0, 165, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![(-126), (-42), 0, 7, 179, 0, 0, 0], ![2255204, 751716, 7, (-125307), (-3195150), 179, 0, 0], ![(-2261521), (-753821), (-7), 125658, 3204100, (-179), 0, 0], ![127, 42, 0, (-7), (-179), 0, 0, 0]],
      ![![(-22), (-5), 0, 2, 37, 0, 0, 0], ![(-245), (-77), 7, 0, 0, 256, 0, 0], ![11, 3, 0, (-1), (-18), 0, 0, 0], ![246, 77, (-7), 0, 0, (-256), 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![52571806, 6344, 7, 8760964, 170842086, (-170841676), (-9453), 0], ![52574680, 6344, 7, 8761443, 170851426, (-170851016), (-9453), 0], ![258385, 31, 0, 43059, 839666, (-839666), (-46), 0], ![(-52438446), (-6329), (-7), (-8738740), (-170408710), 170408300, 9430, 0]],
      ![![(-24885), 4266, 711, 1422, 63635, 0, 0, 0], ![132080297, (-22642475), (-3773741), (-7547598), (-337752415), 2596, 0, 0], ![5812652888, (-996460870), (-166076599), (-332158303), (-14863969835), 114224, 0, 0], ![(-33026435), 5661709, 943617, 1887263, 84454370, (-649), 0, 0]]]]

def lineCert : Fin 2 → Fin 16 → Fin 4 → Fin 8 → ℤ := ![![![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![(-1), 0, 0, 0, 0, 0, 0, 0], ![0, (-1), 0, 0, 0, 0, 0, 0], ![0, 0, (-1), 0, 0, 0, 0, 0], ![0, 0, 0, (-1), 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![(-295), 278, 277, (-18), 553, 35, 0, 0], ![(-467), 440, 438, (-29), 875, 56, 0, 0], ![(-440), 410, 409, (-29), 819, 56, 0, 0], ![(-312), 297, 295, (-18), 588, 35, 0, 0]],
      ![![(-73), 38, 37, 0, 110, 0, 0, 0], ![(-117), 61, 59, 0, 176, 0, 0, 0], ![(-5744), 2917, 2886, 29, 8657, (-88), 0, 0], ![3430, (-1740), (-1723), (-18), (-5170), 55, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![262, 19, (-18), (-245), (-490), (-35), 0, 0], ![419, 30, (-29), (-392), (-784), (-56), 0, 0], ![(-293), (-18), 17, 274, 546, 35, 0, 0], ![753, 52, (-50), (-704), (-1407), (-98), 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![(-1688), 1852, (-55), 1797, 5390, (-165), 0, 0], ![(-2360), 2589, (-77), 2512, 7535, (-231), 0, 0], ![(-541), 592, (-18), 576, 1727, (-55), 0, 0], ![(-2825), 3100, (-92), 3007, 9020, (-275), 0, 0]],
      ![![3, 0, (-3), 0, (-5), (-5), 0, 0], ![3, 0, (-3), 0, (-4), (-5), 0, 0], ![(-1), 0, 0, 0, 0, 0, 0, 0], ![3, 1, (-3), 0, (-4), (-5), 0, 0]],
      ![![(-328), (-4), 166, 157, 645, 17, 0, 0], ![(-496), (-6), 251, 237, 975, 26, 0, 0], ![(-344), (-6), 174, 163, 675, 20, 0, 0], ![(-427), (-4), 216, 205, 840, 21, 0, 0]],
      ![![(-6), 5, 5, 3, 16, 5, 0, 0], ![(-10), 8, 8, 5, 26, 8, 0, 0], ![(-20), 14, 16, 11, 52, 11, 0, 0], ![(-1), 2, 1, 0, 3, 4, 0, 0]],
      ![![176, (-63), (-88), (-63), (-378), (-63), 0, 0], ![(-78), 28, 39, 28, 168, 27, 0, 0], ![75, (-27), (-38), (-27), (-162), (-27), 0, 0], ![(-26), 10, 13, 9, 56, 9, 0, 0]]],
    ![![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![1, 0, 0, 0, (-1), 0, 0, 0], ![(-2), 1, 0, 0, 0, 0, 0, 1], ![6, (-3), 0, 0, (-2), 0, 0, (-2)], ![(-1), (-1), 0, 0, 2, 0, 0, (-1)]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 11, 7, 119, (-77), 6, 0], ![0, 0, (-111), (-72), (-1221), 790, (-62), 0], ![0, 0, (-3), (-2), (-34), 22, (-2), 0], ![0, 0, (-54), (-35), (-594), 384, (-30), 0]],
      ![![11, (-9), 0, 1, (-1), (-9), 0, (-1)], ![(-21), 18, 0, (-2), (-1), 18, 0, 3], ![63, (-54), 0, 6, 1, (-54), 0, (-8)], ![(-12), 9, 0, (-1), 3, 9, 0, 0]],
      ![![(-461), 270, 0, (-16), (-2), 494, 0, 0], ![13864, (-8127), 0, 478, 0, (-14820), 0, 0], ![27036, (-15849), 0, 932, (-3), (-28899), 0, 0], ![(-7854), 4604, 0, (-271), (-4), 8398, 0, 0]],
      ![![(-97453740), 48726072, 4060240, 4059841, 207072239, 10175, 0, 0], ![(-304054282), 152024651, 12667891, 12666646, 646062439, 31746, 0, 0], ![514552575, (-257272074), (-21437935), (-21435828), (-1093334682), (-53724), 0, 0], ![397610462, (-198801975), (-16565746), (-16564118), (-844853042), (-41514), 0, 0]],
      ![![0, 0, (-7), 11, 119, (-77), 6, 0], ![0, 0, 72, (-111), (-1221), 790, (-62), 0], ![0, 0, 2, (-3), (-34), 22, (-2), 0], ![0, 0, 35, (-54), (-594), 384, (-30), 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![14461465, 2493291, 16, (-997409), (-30919185), 990, 0, 0], ![(-880828237), (-151862974), (-974), 60750839, 1883245815, (-60390), 0, 0], ![(-1739960688), (-299985393), (-1924), 120005317, 3720105180, (-119295), 0, 0], ![469340637, 80918688, 519, (-32370485), (-1003468950), 32175, 0, 0]],
      ![![2, 0, 273, 1274, 17015, (-11011), 864, 0], ![3, 0, 1137, 5306, 70873, (-45861), 3600, 0], ![1, 0, 273, 1274, 17016, (-11011), 864, 0], ![1, 0, 432, 2016, 26928, (-17425), 1368, 0]],
      ![![(-1), 1, 0, (-1), (-17), 13, (-2), 0], ![(-5), 2, 0, (-2), (-30), 26, (-3), 0], ![(-13), 6, 0, (-6), (-93), 78, (-10), 0], ![0, 1, 0, (-1), (-19), 13, (-2), 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]]]

def inCert : Fin 2 → Fin 16 → Fin 4 → ℤ := ![![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![(-1), 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![(-1), 2, (-1), (-1)], ![1, 1, (-1), (-1)], ![0, 0, 0, 0], ![(-1), (-2), 1, 2], ![0, 0, 0, 0], ![1, (-1), 0, 0], ![0, 0, (-1), 0], ![1, 3, (-2), (-3)], ![1, (-3), 1, 2], ![(-1), 0, (-1), 0]],
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![(-2), (-1), 0, (-1)], ![0, 0, 0, 0], ![1, 0, (-2), 0], ![(-1), (-3), (-1), (-1)], ![3, 4, (-2), 0], ![(-3), (-4), (-1), (-2)], ![0, 1, 0, (-2)], ![0, 0, 0, 0], ![0, 0, 0, 0], ![7, 3, (-2), (-2)], ![1, 1, (-2), (-2)], ![5, 4, (-2), (-1)], ![0, 0, 0, 0], ![0, 0, 0, 0]]]

def twoCert : Fin 6 → Fin 4 → Fin 4 → ℤ := ![![![(-1), 1, 0, 0], ![(-1), (-1), 0, 0], ![0, 0, (-1), 1], ![0, 0, (-1), (-1)]],
      ![![(-2), 1, 0, 0], ![(-1), (-2), 1, 2], ![(-1), 6, (-3), (-4)], ![5, (-1), (-1), (-2)]],
      ![![(-1), 2, (-1), (-1)], ![(-2), (-1), 1, 2], ![5, 1, (-2), (-3)], ![(-1), (-6), 3, 5]],
      ![![0, 1, (-1), (-2)], ![1, 1, (-2), (-3)], ![2, 0, (-4), 0], ![0, 2, 0, (-4)]],
      ![![(-3), (-1), 0, (-1)], ![(-4), (-2), 0, (-2)], ![1, (-5), (-2), (-1)], ![(-6), 1, 1, (-2)]],
      ![![3, 2, (-1), (-1)], ![5, 3, (-2), (-1)], ![1, 5, (-2), 1], ![6, 1, (-1), (-2)]]]

def ooCert : Fin 4 → Fin 4 → Fin 4 → ℤ := ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
      ![![0, 1, 0, 0], ![(-1), 0, 0, 0], ![0, 0, 0, 1], ![0, 0, (-1), 0]],
      ![![0, 0, 1, 0], ![0, 1, 0, (-1)], ![(-3), 0, 1, 0], ![0, 3, 0, 0]],
      ![![0, 0, 0, 1], ![(-1), 0, 1, 0], ![0, (-3), 0, 1], ![(-3), 0, 0, 0]]]

/-- **A residue of the first kind generates `L x` with `2 L x`.** -/
theorem unit_mem (x : Fin 2) (ε : Fin 16) (hk : kind x ε = 6) (m : Fin 4) :
    bas x m ∈ Submodule.span ℤ (Set.range (gens x ε)) := by
  refine mem_of_certN (unitCert x ε m) ?_
  revert hk
  fin_cases x <;> fin_cases ε <;> intro hk <;> (try exact absurd hk (by decide)) <;> fin_cases m <;> ext <;>
    simp [Fin.sum_univ_succ, gens, S, bits, bas, vO, vI, vLam1, f0, f1, f2, f3, unitCert] <;> norm_num

/-- **A residue on the arrow `e` generates `J_e` with `2 L x`.** -/
theorem line_mem (x : Fin 2) (ε : Fin 16) (e : Fin 6) (hk : (kind x ε : ℕ) = e) (k : Fin 4) :
    g e * bas (tgt e) k ∈ Submodule.span ℤ (Set.range (gens x ε)) := by
  refine mem_of_certN (lineCert x ε k) ?_
  revert hk
  fin_cases x <;> fin_cases ε <;> fin_cases e <;> intro hk <;> (try exact absurd hk (by decide)) <;> fin_cases k <;> ext <;>
    simp [Fin.sum_univ_succ, gens, S, bits, bas, vO, vI, vLam1, f0, f1, f2, f3, g, tgt, lineCert] <;> norm_num

/-- **…and lies in `J_e`.** -/
theorem in_mem (x : Fin 2) (ε : Fin 16) (e : Fin 6) (hk : (kind x ε : ℕ) = e) : S x ε ∈ Je e := by
  refine mem_of_certN (inCert x ε) ?_
  revert hk
  fin_cases x <;> fin_cases ε <;> fin_cases e <;> intro hk <;> (try exact absurd hk (by decide)) <;> ext <;>
    simp [Fin.sum_univ_succ, S, bits, bas, vO, vI, vLam1, f0, f1, f2, f3, g, tgt, inCert] <;> norm_num

theorem two_le_Je (e : Fin 6) : two (src e) ≤ Je e := by
  rw [two, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  refine mem_of_certN (twoCert e m) ?_
  fin_cases e <;> fin_cases m <;> ext <;>
    simp [Fin.sum_univ_succ, bas, vO, vI, vLam1, f0, f1, f2, f3, g, tgt, src, twoCert] <;> norm_num

theorem O_mul (m n : Fin 4) : vO m * vO n ∈ Submodule.span ℤ (Set.range vO) := by
  refine mem_of_certN (ooCert m n) ?_
  fin_cases m <;> fin_cases n <;> ext <;> simp [Fin.sum_univ_succ, vO, vLam1, f0, f1, f2, f3, ooCert] <;> norm_num

/-! ## 3. The combinatorics of `{0, 1}⁴` -/

theorem kind_zero : ∀ x : Fin 2, ∀ ε : Fin 16, kind x ε = 7 → ε = 0 := by decide +kernel

theorem kind_zero' : ∀ x : Fin 2, kind x 0 = 7 := by decide +kernel

theorem kind_src : ∀ x : Fin 2, ∀ ε : Fin 16, ∀ e : Fin 6, (kind x ε : ℕ) = e → src e = x := by decide +kernel

theorem kind_line : ∀ e : Fin 6, ∃ ε : Fin 16, (kind (src e) ε : ℕ) = e := by decide +kernel

/-- **The closure**: a residue off the arrow `e`, added to a residue on it or to `0`, gives one of the first kind. -/
theorem kind_close : ∀ x : Fin 2, ∀ δ : Fin 16, ∀ e : Fin 6, src e = x → (kind x δ : ℕ) ≠ e → δ ≠ 0 →
    ∃ w : Fin 16, ((kind x w : ℕ) = e ∨ w = 0) ∧ kind x (xorF δ w) = 6 := by decide +kernel

/-! ## 4. The arrows as ideals -/

theorem mul_mem_span (γ : B) {w : Fin 4 → B} {y : B} (hy : y ∈ Submodule.span ℤ (Set.range w)) :
    γ * y ∈ Submodule.span ℤ (Set.range fun k => γ * w k) := by
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨k, rfl⟩ := hy; exact Submodule.subset_span ⟨k, rfl⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy

theorem bas_ideal (x : Fin 2) (k n : Fin 4) : bas x k * vO n ∈ Submodule.span ℤ (Set.range (bas x)) := by
  fin_cases x
  · exact O_mul k n
  · exact I_ideal k n

/-- **Each `J_e` is a right ideal of `O`.** -/
theorem Je_ideal (e : Fin 6) : IsRightIdeal (Je e) := by
  intro y hy n
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    rw [mul_assoc]
    exact mul_mem_span (g e) (bas_ideal (tgt e) k n)
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
  | smul c y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hy

theorem Je_le_L (e : Fin 6) : Je e ≤ L (src e) := by
  rw [Je, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact g_mem e k

theorem real_le {v w : Fin 4 → B} (hv : (coordMatrix v).det ≠ 0) (hw : (coordMatrix w).det ≠ 0)
    (h : Submodule.span ℤ (Set.range v) ≤ Submodule.span ℤ (Set.range w)) :
    Submodule.span ℤ (Set.range (realBasis ha hb v hv)) ≤ Submodule.span ℤ (Set.range (realBasis ha hb w hw)) := by
  rw [range_realBasis, range_realBasis, real_span, real_span]
  exact Submodule.map_mono h

/-- **`J_e` is not `L x`**: its index is `4`. -/
theorem not_L_le_Je (e : Fin 6) : ¬ L (src e) ≤ Je e := by
  intro h
  have hd := det_coordMatrix_mulLeft_ne_zero (bas (tgt e)) (hbas _) (g e) (g_pos e).ne'
  have hi := step_relIndex ha hb (bas (src e)) (bas (tgt e)) (hbas _) (g e) hd (g_mem e) 2 (g_idx e)
  have hle := real_le (hbas (src e)) hd h
  rw [AddSubgroup.relIndex_eq_one.2 (Submodule.toAddSubgroup_mono hle)] at hi
  norm_num at hi

theorem det_two (x : Fin 2) : |(coordMatrix fun m => (2 : B) * bas x m).det| = ((4 : ℕ) : ℚ) ^ 2 * |(coordMatrix (bas x)).det| := by
  rw [det_coordMatrix_mulLeft, show nrd (2 : B) = 4 by rw [nrd_eq_def]; norm_num, abs_mul]
  norm_num; ring

theorem two_mem (x : Fin 2) (k : Fin 4) : (2 : B) * bas x k ∈ Submodule.span ℤ (Set.range (bas x)) :=
  two_le_L x (Submodule.subset_span ⟨k, rfl⟩)

/-- **`J_e` is not `2 L x`**: index `4` against `16`. -/
theorem Je_ne_two (e : Fin 6) : Je e ≠ two (src e) := by
  intro h
  have hd := det_coordMatrix_mulLeft_ne_zero (bas (tgt e)) (hbas _) (g e) (g_pos e).ne'
  have hd2 := det_coordMatrix_mulLeft_ne_zero (bas (src e)) (hbas _) (2 : B) (by rw [nrd_eq_def]; norm_num)
  have hi := step_relIndex ha hb (bas (src e)) (bas (tgt e)) (hbas _) (g e) hd (g_mem e) 2 (g_idx e)
  have hi2 := step_relIndex ha hb (bas (src e)) (bas (src e)) (hbas _) (2 : B) hd2 (two_mem (src e)) 4 (det_two (src e))
  have heq : Submodule.span ℤ (Set.range (realBasis ha hb (fun k => g e * bas (tgt e) k) hd)) =
      Submodule.span ℤ (Set.range (realBasis ha hb (fun m => (2 : B) * bas (src e) m) hd2)) :=
    le_antisymm (real_le hd hd2 (le_of_eq h)) (real_le hd2 hd (le_of_eq h.symm))
  rw [heq, hi2] at hi
  norm_num at hi

/-! ## 5. The classification -/

/-- **Every right ideal between `2 L x` and `L x` is `2 L x`, `L x` or an arrow out of `x`.** -/
theorem classify (x : Fin 2) (J : Submodule ℤ B) (hJ : IsRightIdeal J) (h2 : two x ≤ J) (hle : J ≤ L x) :
    J = two x ∨ J = L x ∨ ∃ e, src e = x ∧ J = Je e := by
  have unitL : ∀ δ, kind x δ = 6 → S x δ ∈ J → J = L x := fun δ hk hS => le_antisymm hle (by
    rw [L, Submodule.span_le]; rintro _ ⟨m, rfl⟩; exact gens_le hS hJ h2 (unit_mem x δ hk m))
  have inJ : ∀ {z : B} {δ : Fin 16}, z ∈ J → z - S x δ ∈ two x → S x δ ∈ J := fun hz hd => by
    have := sub_mem hz (h2 hd); rwa [sub_sub_cancel] at this
  by_cases hJ2 : J ≤ two x
  · exact Or.inl (le_antisymm hJ2 h2)
  obtain ⟨y, hyJ, hy2⟩ := SetLike.not_le_iff_exists.1 hJ2
  obtain ⟨ε, hε⟩ := reduce (hle hyJ)
  have hSJ := inJ hyJ hε
  have hε0 : ε ≠ 0 := by rintro rfl; rw [S_zero, sub_zero] at hε; exact hy2 hε
  by_cases h6 : kind x ε = 6
  · exact Or.inr (Or.inl (unitL ε h6 hSJ))
  have h7 : kind x ε ≠ 7 := fun h => hε0 (kind_zero x ε h)
  have hlt : (kind x ε : ℕ) < 6 := by
    have := (kind x ε).isLt
    have h6' : (kind x ε : ℕ) ≠ 6 := fun h => h6 (Fin.ext h)
    have h7' : (kind x ε : ℕ) ≠ 7 := fun h => h7 (Fin.ext h)
    omega
  set e : Fin 6 := ⟨kind x ε, hlt⟩ with he
  have hsrc : src e = x := kind_src x ε e rfl
  have hJe : Je e ≤ J := by
    rw [Je, Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact gens_le hSJ hJ h2 (line_mem x ε e rfl k)
  by_cases hall : J ≤ Je e
  · exact Or.inr (Or.inr ⟨e, hsrc, le_antisymm hall hJe⟩)
  obtain ⟨z, hzJ, hzE⟩ := SetLike.not_le_iff_exists.1 hall
  obtain ⟨δ, hδ⟩ := reduce (hle hzJ)
  have hSδ := inJ hzJ hδ
  have h2e : two x ≤ Je e := hsrc ▸ two_le_Je e
  have hzE' : (kind x δ : ℕ) ≠ e ∧ δ ≠ 0 := by
    refine ⟨fun hk => hzE ?_, fun h0 => hzE ?_⟩
    · have := add_mem (h2e hδ) (in_mem x δ e hk); rwa [sub_add_cancel] at this
    · rw [h0, S_zero, sub_zero] at hδ; exact h2e hδ
  obtain ⟨w, hw, hw6⟩ := kind_close x δ e hsrc hzE'.1 hzE'.2
  have hSw : S x w ∈ J := by
    rcases hw with hw | rfl
    · exact hJe (in_mem x w e hw)
    · rw [S_zero]; exact Submodule.zero_mem _
  have hx := sub_mem (add_mem hSδ hSw) (h2 (S_xor x δ w))
  rw [sub_sub_cancel] at hx
  exact Or.inr (Or.inl (unitL _ hw6 hx))

/-- **The three arrows out of a class are three different ideals.** -/
theorem arrows_distinct (e e' : Fin 6) (hs : src e = src e') (hne : e ≠ e') : Je e ≠ Je e' := by
  intro heq
  obtain ⟨δ, hδ⟩ := kind_line e'
  have hSδ : S (src e) δ ∈ Je e := by rw [heq, hs]; exact in_mem _ δ e' hδ
  have hk : (kind (src e) δ : ℕ) ≠ e := by rw [hs, hδ]; exact fun h => hne (Fin.ext h).symm
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    have := kind_zero' (src e')
    rw [this] at hδ
    have := e'.isLt
    simp at hδ
    omega
  obtain ⟨w, hw, hw6⟩ := kind_close (src e) δ e rfl hk hδ0
  have hSw : S (src e) w ∈ Je e := by
    rcases hw with hw | rfl
    · exact in_mem _ w e hw
    · rw [S_zero]; exact Submodule.zero_mem _
  have hx := sub_mem (add_mem hSδ hSw) (two_le_Je e (S_xor (src e) δ w))
  rw [sub_sub_cancel] at hx
  apply not_L_le_Je e
  rw [L, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  exact gens_le hx (Je_ideal e) (two_le_Je e) (unit_mem (src e) _ hw6 m)

/-- **The arrows are ideals strictly between `2 L x` and `L x`.** -/
theorem arrows_are_ideals (e : Fin 6) :
    IsRightIdeal (Je e) ∧ two (src e) ≤ Je e ∧ Je e ≤ L (src e) ∧ Je e ≠ L (src e) ∧ Je e ≠ two (src e) :=
  ⟨Je_ideal e, two_le_Je e, Je_le_L e, fun h => not_L_le_Je e (le_of_eq h.symm), Je_ne_two e⟩

/-- **Exhaustive.** The right ideals of `O` between `2 L x` and `L x` are `2 L x`, `L x`, and the ideals of the arrows out of
`x`, all different, three for each class: the Brandt matrix at `2` counts all the sub-ideals, each once. -/
theorem exhaustive :
    (∀ x J, IsRightIdeal J → two x ≤ J → J ≤ L x → J = two x ∨ J = L x ∨ ∃ e, src e = x ∧ J = Je e) ∧
      (∀ e, IsRightIdeal (Je e) ∧ two (src e) ≤ Je e ∧ Je e ≤ L (src e) ∧ Je e ≠ L (src e) ∧ Je e ≠ two (src e)) ∧
      (∀ e e', src e = src e' → e ≠ e' → Je e ≠ Je e') ∧
      (fun x y => (univ.filter fun e => src e = x ∧ tgt e = y).card) = ![![1, 2], ![3, 0]] :=
  ⟨classify, arrows_are_ideals, arrows_distinct, brandt⟩

end RH.ZerosBalance.Eleven
