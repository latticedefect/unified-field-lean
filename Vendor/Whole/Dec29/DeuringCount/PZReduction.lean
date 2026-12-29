import Vendor.Whole.Dec29.DeuringCount.Halves

/-!
# The class number relation at `p`, reduced to one coset at a time (Popa–Zagier)

Popa and Zagier, "A combinatorial refinement of the Kronecker–Hurwitz class number relation" (arXiv 1604.02822).
`Σ_{t² < 4n} H(4n − t²)` is the number of elliptic `M ∈ M_n = {det n}/±1` whose fixed point `z_M` lies in the
fundamental domain `F` (weighted by the angle `F` subtends at `z_M`), through `±(α β; γ δ) ↦ γx² + (δ − α)xy − βy²`.
Their Theorem 2 sorts these matrices by right coset `MΓ`: at `n = p` each coset `(p β; 0 1)Γ` holds weight `2`, and
`(1 0; 0 p)Γ` none.

Here the same count is written in the tree's own indexing, that of `RH.Gross23.hurwitz12`:

* `chiMinus12`: twelve times the angle weight of the half domain `F⁻ = {−½ ≤ Re z ≤ 0, |z| ≥ 1}` at the root of a form
  `(a, b, c)` with `0 ≤ b ≤ a ≤ c`: `12` inside, `6` on an edge, `3` at `i`, `2` at `ρ²`;
* **`hurwitz12_eq_two_mul_hurMinus12`**: `12H(D) = 2 · Σ_{(a,b,c) ∈ F⁻} chiMinus12`. `F = F⁻ ∪ F⁺`, with
  `(a, b, c) ↦ (a, −b, c)` exchanging the halves, and the one-sided boundary rules of `hurwitz12` are the halves of the
  symmetric weights;
* `N12 p r`: the part of `Σ_t Σ_{F⁻}` in the coset `r` (the matrix `((t − b)/2, −c; a, (t + b)/2)` has its first column
  `≡ a · (r, 1) mod p`, so it lies in the coset `(p r; 0 1)Γ`);
* **`sum_N12`**: `Σ_{r < p} N12 p r = Σ_t hurMinus12(4p − t²)`. Each term lies in exactly one coset;
* **`khPrime_of_pzCoset`**: if every coset holds weight `12` (`PZCoset p`), then `KHPrime p`;
* **`pzCoset_small`**: `PZCoset p` at every prime `5 ≤ p ≤ 31`, by the kernel.
-/

set_option autoImplicit false

noncomputable section

open Finset RH.LefschetzTau RH.WeilES

namespace RH.DeuringCount

/-! ## The half-domain weight -/

/-- Twelve times the angle weight of `F⁻` at the root of `(a, b, c)`, `0 ≤ b ≤ a ≤ c`: `3` at `i` (`b = 0`, `a = c`),
`2` at `ρ²` (`b = a = c`), `6` on an edge (`b = 0`, `b = a` or `a = c`), `12` inside. -/
def chiMinus12 (a b c : ℤ) : ℕ :=
  if b = 0 ∧ a = c then 3 else if b = a ∧ a = c then 2 else if b = 0 ∨ b = a ∨ a = c then 6 else 12

/-- The term of `hurwitz12 D` at `(a, b)`. -/
def hurTerm (D : ℕ) (a : ℕ) (b : ℤ) : ℕ :=
  if (4 * (a : ℤ)) ∣ b ^ 2 + D ∧ (a : ℤ) ≤ (b ^ 2 + D) / (4 * a) ∧ ((a : ℤ) = (b ^ 2 + D) / (4 * a) → 0 ≤ b) then
    (if b = 0 ∧ (a : ℤ) = (b ^ 2 + D) / (4 * a) then 6
      else if b = a ∧ (a : ℤ) = (b ^ 2 + D) / (4 * a) then 4 else 12)
  else 0

/-- The term of the half-domain count at `(a, b)`. -/
def minusTerm (D : ℕ) (a : ℕ) (b : ℤ) : ℕ :=
  if (4 * (a : ℤ)) ∣ b ^ 2 + D ∧ (a : ℤ) ≤ (b ^ 2 + D) / (4 * a) then chiMinus12 a b ((b ^ 2 + D) / (4 * a)) else 0

/-- `Σ_{(a,b,c) ∈ F⁻, b² − 4ac = −D} chiMinus12(a, b, c)`: the reduced forms with `0 ≤ b ≤ a ≤ c`. -/
def hurMinus12 (D : ℕ) : ℕ :=
  ∑ a ∈ Finset.Icc 1 (Nat.sqrt D), ∑ j ∈ Finset.range (a + 1), minusTerm D a (j : ℤ)

theorem hurwitz12_eq_sum (D : ℕ) :
    RH.Gross23.hurwitz12 D = ∑ a ∈ Finset.Icc 1 (Nat.sqrt D), ∑ j ∈ Finset.range (2 * a),
      hurTerm D a ((j : ℤ) - a + 1) := rfl

/-- A sum over `(−a, a]` is the terms at `0` and `a` and the paired terms `b, −b` for `0 < b < a`. -/
theorem sum_Ioc_neg (f : ℤ → ℕ) {a : ℤ} (ha : 1 ≤ a) :
    ∑ b ∈ Finset.Ioc (-a) a, f b = f 0 + f a + ∑ b ∈ Finset.Ioo 0 a, (f b + f (-b)) := by
  have h1 : Finset.Ioc (-a) a = insert a (Finset.Ioo (-a) a) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]; omega
  have h2 : Finset.Ioo (-a) a = insert 0 (Finset.Ioo (-a) 0 ∪ Finset.Ioo 0 a) := by
    ext x; simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_union]; omega
  rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp),
    Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hx'; simp only [Finset.mem_Ioo] at hx hx'; omega),
    Finset.sum_add_distrib]
  have h3 : ∑ b ∈ Finset.Ioo (-a) 0, f b = ∑ b ∈ Finset.Ioo 0 a, f (-b) := by
    refine Finset.sum_nbij' (fun b => -b) (fun b => -b) (fun b hb => ?_) (fun b hb => ?_) (fun b _ => by ring)
      (fun b _ => by ring) (fun b _ => by simp)
    · simp only [Finset.mem_Ioo] at hb ⊢; omega
    · simp only [Finset.mem_Ioo] at hb ⊢; omega
  rw [h3]
  ring

/-- A sum over `[0, a]` is the terms at `0` and `a` and the terms for `0 < b < a`. -/
theorem sum_Icc_zero (f : ℤ → ℕ) {a : ℤ} (ha : 1 ≤ a) :
    ∑ b ∈ Finset.Icc 0 a, f b = f 0 + f a + ∑ b ∈ Finset.Ioo 0 a, f b := by
  have h1 : Finset.Icc 0 a = insert 0 (insert a (Finset.Ioo 0 a)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
  ring

theorem range_two_mul_sum (f : ℤ → ℕ) (a : ℕ) :
    ∑ j ∈ Finset.range (2 * a), f ((j : ℤ) - a + 1) = ∑ b ∈ Finset.Ioc (-(a : ℤ)) a, f b := by
  refine Finset.sum_nbij' (fun j => (j : ℤ) - a + 1) (fun b => Int.toNat (b + (a : ℤ) - 1)) (fun j hj => ?_)
    (fun b hb => ?_) (fun j _ => ?_) (fun b hb => ?_) (fun j _ => rfl)
  · simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Ioc]; omega
  · simp only [Finset.mem_Ioc] at hb
    simp only [Finset.mem_range]; omega
  · show Int.toNat ((j : ℤ) - a + 1 + a - 1) = j
    omega
  · simp only [Finset.mem_Ioc] at hb
    show ((Int.toNat (b + (a : ℤ) - 1) : ℕ) : ℤ) - a + 1 = b
    omega

theorem range_succ_sum (f : ℤ → ℕ) (a : ℕ) :
    ∑ j ∈ Finset.range (a + 1), f (j : ℤ) = ∑ b ∈ Finset.Icc 0 (a : ℤ), f b := by
  refine Finset.sum_nbij' (fun j => (j : ℤ)) (fun b => b.toNat) (fun j hj => ?_) (fun b hb => ?_)
    (fun j _ => ?_) (fun b hb => ?_) (fun j _ => rfl)
  · simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Icc]; omega
  · simp only [Finset.mem_Icc] at hb
    simp only [Finset.mem_range]; omega
  · show Int.toNat (j : ℤ) = j
    omega
  · simp only [Finset.mem_Icc] at hb
    show ((b.toNat : ℕ) : ℤ) = b
    omega

/-- The paired boundary rules: `hurTerm(b) + hurTerm(−b) = 2 · minusTerm(b)` for `0 < b < a`. -/
theorem hurTerm_pair (D a : ℕ) {b : ℤ} (hb0 : 0 < b) (hba : b < a) :
    hurTerm D a b + hurTerm D a (-b) = 2 * minusTerm D a b := by
  have hsq : (-b) ^ 2 = b ^ 2 := by ring
  unfold hurTerm minusTerm chiMinus12
  rw [hsq]
  have f1 : b ≠ 0 := by omega
  have f2 : (0 : ℤ) ≤ b := by omega
  have f4 : b ≠ (a : ℤ) := by omega
  have f5 : -b ≠ (a : ℤ) := by omega
  have f6 : -b ≠ 0 := by omega
  generalize (b ^ 2 + (D : ℤ)) / (4 * a) = c
  by_cases hdiv : (4 * (a : ℤ)) ∣ b ^ 2 + D
  · by_cases he : (a : ℤ) = c
    · subst he
      simp [hdiv, f1, f2, f4, f5, f6, hb0]
    · by_cases hac : (a : ℤ) ≤ c <;> simp [hdiv, hac, he, f1, f2, f4, f5, f6]
  · simp [hdiv]

theorem hurTerm_zero (D a : ℕ) : hurTerm D a 0 = 2 * minusTerm D a 0 := by
  unfold hurTerm minusTerm chiMinus12
  generalize ((0 : ℤ) ^ 2 + (D : ℤ)) / (4 * a) = c
  by_cases hdiv : (4 * (a : ℤ)) ∣ 0 ^ 2 + D
  · by_cases he : (a : ℤ) = c
    · subst he; simp
    · by_cases hac : (a : ℤ) ≤ c <;> simp [hac, he]
  · simp

theorem hurTerm_top (D a : ℕ) (ha : 1 ≤ a) :
    hurTerm D a a + 0 = 2 * minusTerm D a a := by
  have f2 : (0 : ℤ) ≤ a := by positivity
  unfold hurTerm minusTerm chiMinus12
  generalize ((a : ℤ) ^ 2 + (D : ℤ)) / (4 * a) = c
  by_cases hdiv : (4 * (a : ℤ)) ∣ (a : ℤ) ^ 2 + D
  · by_cases he : (a : ℤ) = c
    · subst he; simp [hdiv, f2]
    · by_cases hac : (a : ℤ) ≤ c <;> simp [hdiv, hac, he, f2]
  · simp [hdiv]

/-- **`12H(D) = 2 · Σ_{F⁻} chiMinus12`**: the one-sided boundary rules of `hurwitz12` are the two halves of the
symmetric angle weights. -/
theorem hurwitz12_eq_two_mul_hurMinus12 (D : ℕ) : RH.Gross23.hurwitz12 D = 2 * hurMinus12 D := by
  rw [hurwitz12_eq_sum, hurMinus12, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.1 ha).1
  have ha1' : (1 : ℤ) ≤ a := by exact_mod_cast ha1
  rw [range_two_mul_sum (hurTerm D a), range_succ_sum (minusTerm D a), sum_Ioc_neg _ ha1', sum_Icc_zero _ ha1',
    mul_add, mul_add, Finset.mul_sum]
  have hmid : ∑ b ∈ Finset.Ioo 0 (a : ℤ), (hurTerm D a b + hurTerm D a (-b)) =
      ∑ b ∈ Finset.Ioo 0 (a : ℤ), 2 * minusTerm D a b :=
    Finset.sum_congr rfl fun b hb => by
      rw [Finset.mem_Ioo] at hb; exact hurTerm_pair D a hb.1 hb.2
  rw [hmid, hurTerm_zero, ← hurTerm_top D a ha1]
  ring

/-! ## Sorting by coset -/

/-- The term at `(t, a, b)` in the coset `r`: the form `(a, b, c)`, `c = (b² + 4p − t²)/(4a)`, in `F⁻`, with
`(t − b)/2 ≡ r a mod p`. -/
def cosetTerm (p : ℕ) (r : ℕ) (t : ℤ) (a : ℕ) (b : ℤ) : ℕ :=
  if ((t - b) / 2 - r * a) % p = 0 then minusTerm (4 * p - t ^ 2).toNat a b else 0

/-- **The weight of the coset `(p r; 0 1)Γ`**, times `12`: `Σ` over elliptic `M` in the coset with `z_M ∈ F⁻` of
`chiMinus12`. -/
def N12 (p r : ℕ) : ℕ :=
  ((hasseRange p).map fun t => ∑ a ∈ Finset.Icc 1 (Nat.sqrt (4 * p - t ^ 2).toNat),
    ∑ j ∈ Finset.range (a + 1), cosetTerm p r t a (j : ℤ)).sum

/-- **Popa–Zagier at `p`, coset by coset**: every coset `(p r; 0 1)Γ`, `0 ≤ r < p`, holds weight `12` (Theorem 3 of
Popa–Zagier at the integer point `(r, p)`: `Σ_{γ ∈ Γ} χ⁻(z_{(p r; 0 1)γ}) = 1`). -/
def PZCoset (p : ℕ) : Prop := ∀ r < p, N12 p r = 12

/-- The bound `a ≤ √(4p) < p` puts `a` among the units mod `p`. -/
theorem lt_of_mem_Icc_sqrt {p a : ℕ} (hp : 5 ≤ p) {D : ℕ} (hD : D ≤ 4 * p) (ha : a ∈ Finset.Icc 1 (Nat.sqrt D)) :
    a < p := by
  have h1 := (Finset.mem_Icc.1 ha).2
  have h2 : Nat.sqrt D ≤ Nat.sqrt (4 * p) := Nat.sqrt_le_sqrt hD
  have h3 : Nat.sqrt (4 * p) < p := by
    rw [Nat.sqrt_lt']
    nlinarith
  omega

/-- For `0 < a < p` and any `u`, exactly one `r < p` has `u ≡ r a mod p`. -/
theorem exists_unique_residue {p : ℕ} (hp : p.Prime) {a : ℕ} (ha0 : 0 < a) (hap : a < p) (u : ℤ) :
    ∃! r, r < p ∧ (u - r * a) % p = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hau : IsUnit (a : ZMod p) := by
    rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd ha0 h) (by omega)
  obtain ⟨v, hv⟩ := hau
  set r0 : ZMod p := (u : ZMod p) * (v⁻¹ : (ZMod p)ˣ) with hr0
  have key : ∀ r : ℕ, ((u - r * a) % p = 0 ↔ (r : ZMod p) = r0) := by
    intro r
    have hz : (u - r * a) % p = 0 ↔ (((u - r * a : ℤ)) : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
    rw [hz]
    push_cast
    rw [hr0, ← hv]
    constructor
    · intro h
      have : (u : ZMod p) = r * v := by linear_combination h
      rw [this, mul_assoc, Units.mul_inv, mul_one]
    · intro h
      rw [h, mul_assoc, Units.inv_mul, mul_one, sub_self]
  refine ⟨r0.val, ⟨ZMod.val_lt r0, (key _).2 (ZMod.natCast_zmod_val r0)⟩, fun r ⟨hr, hr'⟩ => ?_⟩
  have h := congrArg ZMod.val ((key r).1 hr')
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr] at h
  exact h

/-- Sum over `r < p` of the coset terms at `(t, a, b)` is the term itself. -/
theorem sum_cosetTerm {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (t : ℤ) (ht : t ^ 2 < 4 * p) (a : ℕ)
    (ha : a ∈ Finset.Icc 1 (Nat.sqrt (4 * p - t ^ 2).toNat)) (b : ℤ) :
    ∑ r ∈ Finset.range p, cosetTerm p r t a b = minusTerm (4 * p - t ^ 2).toNat a b := by
  have hD : (4 * p - t ^ 2).toNat ≤ 4 * p := by
    have : 0 ≤ t ^ 2 := sq_nonneg t
    omega
  have hap := lt_of_mem_Icc_sqrt h5 hD ha
  have ha0 : 0 < a := (Finset.mem_Icc.1 ha).1
  obtain ⟨r0, ⟨hr0p, hr0⟩, huniq⟩ := exists_unique_residue hp ha0 hap ((t - b) / 2)
  unfold cosetTerm
  rw [Finset.sum_eq_single_of_mem r0 (Finset.mem_range.2 hr0p) (fun r hr hne => ?_), if_pos hr0]
  rw [if_neg]
  exact fun h => hne (huniq r ⟨Finset.mem_range.1 hr, h⟩)

/-- **The cosets exhaust the count**: `Σ_{r < p} N12 p r = Σ_t hurMinus12(4p − t²)`. -/
theorem sum_N12 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ∑ r ∈ Finset.range p, N12 p r = ((hasseRange p).map fun t => hurMinus12 (4 * p - t ^ 2).toNat).sum := by
  unfold N12
  have hl : ∀ g : ℤ → ℕ, ((hasseRange p).map g).sum = ∑ t ∈ (hasseRange p).toFinset, g t :=
    fun g => (List.sum_toFinset g (nodup_hasseRange p)).symm
  simp only [hl]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t ^ 2 < 4 * p := (mem_hasseRange p t).1 (List.mem_toFinset.1 ht)
  rw [hurMinus12, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => sum_cosetTerm hp h5 t ht' a ha j

/-- **If every coset holds weight `12`, the class number relation holds at `p`.** -/
theorem khPrime_of_pzCoset {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h : PZCoset p) : KHPrime p := by
  rw [khPrime_iff_hurwitz12]
  have hs := sum_N12 hp h5
  rw [Finset.sum_congr rfl fun r hr => h r (Finset.mem_range.1 hr), Finset.sum_const, Finset.card_range,
    smul_eq_mul] at hs
  have e : ((hasseRange p).map fun t => RH.Gross23.hurwitz12 (4 * p - t ^ 2).toNat).sum =
      2 * ((hasseRange p).map fun t => hurMinus12 (4 * p - t ^ 2).toNat).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun t _ => hurwitz12_eq_two_mul_hurMinus12 _
  rw [e, ← hs]
  ring

/-- **Popa–Zagier coset by coset, at every prime `5 ≤ p ≤ 31`**, by the kernel. -/
theorem pzCoset_small : ∀ p ∈ [5, 7, 11, 13, 17, 19, 23, 29, 31], ∀ r < p, N12 p r = 12 := by
  decide +kernel

end RH.DeuringCount
