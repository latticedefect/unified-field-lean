import Vendor.Whole.Dec23.CubeGlue.TetracodeRoots
import Vendor.Whole.Dec22.YangMillsTheta.EisensteinCount
import Vendor.Whole.Dec22.HartnollAdelic.BianchiHecke
import Vendor.Whole.Dec21.FrontierDeSitter.FluxQuantumNumbers

/-!
# The colour states are the units of `ℤ[ω]`, and the Bianchi order is `𝓞(ℚ(ζ₃))`

`K` is a cyclotomic field `ℚ(ζ₃)`, with `ε = 1 + ζ₃` and `pt K m n = m + nε` (`RH.EisensteinCount`).

* `quad_eq_norm`: the norm form `RH.ColourGlue.quad` of the `A₂` states is the field norm of `m + nε`.
* **`quark_states_iff`**, **`antiquark_states_iff`**: the three states of `3` are `μ₃ = {ε⁰, ε², ε⁴}` and the three
  states of `3̄` are `−μ₃`; **`charged_states_iff_unit`**: the charged states are the units of `𝓞 K`;
  `colour_residue`: the colour of a state is the residue of `m + nε` modulo `1 − ζ₃`.
* `card_units`: `𝓞 K` has six units.
* **`eisEmbed`**: a ring map `𝓞 K → ℍ[ℝ]` with `ζ₃ ↦ ω = (−1 + i + j + k)/2`; `eisEmbed_injective`,
  **`eisEmbed_range`** (its image is the Bianchi order `RH.QuaternionRung.eisenstein`), **`normSq_eisEmbed`** (norm to
  norm), **`castQ_fluxOmega`** (the vacuum fluxes' `ω = ½(1 + i + j + k)` is the image of `ε`).
* **`ncard_eisenstein_norm`**: the Bianchi order has `6` elements of norm `n` for each ideal of `𝓞 K` of norm `n`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColourLattice

open NumberField Ideal RH.EisensteinCount Quaternion
open scoped Quaternion

-- an import makes `Classical.decEq` and `Classical.propDecidable` global instances; here the computable ones decide
attribute [-instance] Classical.decEq Classical.propDecidable

variable (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-! ## The six units of `ℤ[ω]` -/

theorem eps_pow_zero' : eps K ^ 0 = pt K 1 0 := by
  unfold pt
  push_cast
  ring

theorem eps_pow_one' : eps K ^ 1 = pt K 0 1 := by
  unfold pt
  push_cast
  ring

theorem eps_pow_two : eps K ^ 2 = pt K (-1) 1 := by
  have h2 := eps_sq (K := K)
  unfold pt
  push_cast
  linear_combination h2

theorem eps_pow_three : eps K ^ 3 = pt K (-1) 0 := by
  have h3 := eps_cube (K := K)
  unfold pt
  push_cast
  linear_combination h3

theorem eps_pow_four : eps K ^ 4 = pt K 0 (-1) := by
  have h3 := eps_cube (K := K)
  unfold pt
  push_cast
  linear_combination eps K * h3

theorem eps_pow_five : eps K ^ 5 = pt K 1 (-1) := by
  have h2 := eps_sq (K := K)
  have h3 := eps_cube (K := K)
  unfold pt
  push_cast
  linear_combination eps K ^ 2 * h3 - h2

theorem pt_eq_pt_iff {m n m' n' : ℤ} : pt K m n = pt K m' n' ↔ m = m' ∧ n = n' :=
  ⟨pt_inj, fun h => by rw [h.1, h.2]⟩

/-- The coordinates `(m, n)` of `εᵏ = m + nε`, `k < 6`. -/
def unitPt : Fin 6 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

theorem eps_pow_eq (k : Fin 6) : eps K ^ (k : ℕ) = pt K (unitPt k).1 (unitPt k).2 := by
  fin_cases k
  · exact eps_pow_zero' K
  · exact eps_pow_one' K
  · exact eps_pow_two K
  · exact eps_pow_three K
  · exact eps_pow_four K
  · exact eps_pow_five K

/-- **`𝓞(ℚ(ζ₃))` has six units**, the powers `εᵏ`, `k < 6`.

On the path: the factor `6` of the unit group in the count of the Bianchi order's elements by ideals
(`ncard_eisenstein_norm`). -/
theorem card_units : Nat.card (𝓞 K)ˣ = 6 := by
  let F : Fin 6 → (𝓞 K)ˣ := fun k => (eps_isUnit (K := K)).unit ^ (k : ℕ)
  have hF : ∀ k, ((F k : (𝓞 K)ˣ) : 𝓞 K) = eps K ^ (k : ℕ) := fun k => by
    simp only [F, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  have hinj : Function.Injective F := by
    intro j k h
    have h1 := congrArg (fun u : (𝓞 K)ˣ => (u : 𝓞 K)) h
    simp only [hF, eps_pow_eq] at h1
    obtain ⟨e1, e2⟩ := pt_inj h1
    have key : ∀ j k : Fin 6, unitPt j = unitPt k → j = k := by decide
    exact key j k (Prod.ext e1 e2)
  have hsurj : Function.Surjective F := by
    intro u
    obtain ⟨k, hk, hu⟩ := unit_eq_eps_pow u
    exact ⟨⟨k, hk⟩, Units.ext (by rw [hF, hu])⟩
  rw [← Nat.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ## The colour states -/

/-- **The norm form of the `A₂` states is the field norm**: `quad (m, n) = N(m + nε)`.

On the path: joins `RH.ColourGlue.quad` (the norm of the states in each `A₂` slot of `E8`) to `RH.EisensteinCount.norm_pt`
(the norm of `𝓞(ℚ(ζ₃))`, whose ideal counts give the SU(3) torus). -/
theorem quad_eq_norm (w : ℤ × ℤ) : RH.ColourGlue.quad w = Algebra.norm ℤ (pt K w.1 w.2) := by
  rw [norm_pt]
  rfl

theorem states_one : RH.ColourGlue.states 1 = {(1, 0), (-1, 1), (0, -1)} := rfl

theorem states_two : RH.ColourGlue.states 2 = {(-1, 0), (1, -1), (0, 1)} := rfl

/-- **The three states of the quark are the cube roots of unity** `ε⁰, ε², ε⁴` of `ℤ[ω]`.

On the path: the states of `3` in each `A₂` slot of `E8` (`RH.ColourGlue.states`) are `μ₃ ⊂ 𝓞(ℚ(ζ₃))`. -/
theorem quark_states_iff (w : ℤ × ℤ) :
    w ∈ RH.ColourGlue.states 1 ↔ ∃ k < 3, pt K w.1 w.2 = eps K ^ (2 * k) := by
  rw [states_one]
  constructor
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨0, by norm_num, (eps_pow_zero' K).symm⟩
    · exact ⟨1, by norm_num, (eps_pow_two K).symm⟩
    · exact ⟨2, by norm_num, (eps_pow_four K).symm⟩
  · rintro ⟨k, hk, h⟩
    interval_cases k
    · rw [show 2 * 0 = 0 from rfl, eps_pow_zero', pt_eq_pt_iff] at h
      simp [Prod.ext_iff, h.1, h.2]
    · rw [show 2 * 1 = 2 from rfl, eps_pow_two, pt_eq_pt_iff] at h
      simp [Prod.ext_iff, h.1, h.2]
    · rw [show 2 * 2 = 4 from rfl, eps_pow_four, pt_eq_pt_iff] at h
      simp [Prod.ext_iff, h.1, h.2]

/-- **The three states of the antiquark are `−μ₃`.**

On the path: the states of `3̄` in each `A₂` slot of `E8` (`RH.ColourGlue.states`) are the negatives of the cube roots of
unity of `𝓞(ℚ(ζ₃))`. -/
theorem antiquark_states_iff (w : ℤ × ℤ) :
    w ∈ RH.ColourGlue.states 2 ↔ ∃ k < 3, pt K w.1 w.2 = -eps K ^ (2 * k) := by
  rw [states_two]
  have h3 := eps_cube (K := K)
  have n0 : -eps K ^ (2 * 0) = pt K (-1) 0 := by rw [← eps_pow_three, h3]; ring
  have n1 : -eps K ^ (2 * 1) = pt K 1 (-1) := by
    rw [← eps_pow_five, show 5 = 3 + 2 from rfl, pow_add, h3]
    ring
  have n2 : -eps K ^ (2 * 2) = pt K 0 1 := by
    rw [← eps_pow_one', show 2 * 2 = 3 + 1 from rfl, pow_add, h3]
    ring
  constructor
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨0, by norm_num, n0.symm⟩
    · exact ⟨1, by norm_num, n1.symm⟩
    · exact ⟨2, by norm_num, n2.symm⟩
  · rintro ⟨k, hk, h⟩
    interval_cases k
    · rw [n0, pt_eq_pt_iff] at h
      simp [Prod.ext_iff, h.1, h.2]
    · rw [n1, pt_eq_pt_iff] at h
      simp [Prod.ext_iff, h.1, h.2]
    · rw [n2, pt_eq_pt_iff] at h
      simp [Prod.ext_iff, h.1, h.2]

/-- **The charged states are the units of `ℤ[ω]`**: `(m, n)` is a state of `3` or `3̄` exactly when `m + nε` is a unit.

On the path: the 27 roots of `E8` for each nonzero tetracode word (`RH.ColourGlue.roots_states`) are choices of a unit
of `𝓞(ℚ(ζ₃))`, the ring of the SU(3) torus (`RH.EisensteinCount`), in each of the word's three charged slots. -/
theorem charged_states_iff_unit (w : ℤ × ℤ) :
    (∃ a : ZMod 3, a ≠ 0 ∧ w ∈ RH.ColourGlue.states a) ↔ IsUnit (pt K w.1 w.2) := by
  constructor
  · rintro ⟨a, ha, hw⟩
    have key : ∀ a : ZMod 3, a ≠ 0 → a = 1 ∨ a = 2 := by decide
    have h12 := key a ha
    rcases h12 with rfl | rfl
    · obtain ⟨k, -, hk⟩ := (quark_states_iff K w).1 hw
      rw [hk]
      exact (eps_isUnit (K := K)).pow _
    · obtain ⟨k, -, hk⟩ := (antiquark_states_iff K w).1 hw
      rw [hk]
      exact ((eps_isUnit (K := K)).pow _).neg
  · rintro ⟨u, hu⟩
    obtain ⟨k, hk, hk'⟩ := unit_eq_eps_pow u
    rw [hu] at hk'
    interval_cases k
    · rw [eps_pow_zero', pt_eq_pt_iff] at hk'
      exact ⟨1, by decide, by rw [states_one]; simp [Prod.ext_iff, hk'.1, hk'.2]⟩
    · rw [eps_pow_one', pt_eq_pt_iff] at hk'
      exact ⟨2, by decide, by rw [states_two]; simp [Prod.ext_iff, hk'.1, hk'.2]⟩
    · rw [eps_pow_two, pt_eq_pt_iff] at hk'
      exact ⟨1, by decide, by rw [states_one]; simp [Prod.ext_iff, hk'.1, hk'.2]⟩
    · rw [eps_pow_three, pt_eq_pt_iff] at hk'
      exact ⟨2, by decide, by rw [states_two]; simp [Prod.ext_iff, hk'.1, hk'.2]⟩
    · rw [eps_pow_four, pt_eq_pt_iff] at hk'
      exact ⟨1, by decide, by rw [states_one]; simp [Prod.ext_iff, hk'.1, hk'.2]⟩
    · rw [eps_pow_five, pt_eq_pt_iff] at hk'
      exact ⟨2, by decide, by rw [states_two]; simp [Prod.ext_iff, hk'.1, hk'.2]⟩

/-- `m + nε ≡ m − n` modulo `1 − ζ₃`. -/
theorem pt_sub_mem_span (m n : ℤ) : pt K m n - ((m - n : ℤ) : 𝓞 K) ∈ Ideal.span {1 - z K} := by
  have h := z_sq (K := K)
  refine Ideal.mem_span_singleton'.2 ⟨(n : 𝓞 K) * eps K, ?_⟩
  unfold pt eps
  push_cast
  linear_combination (-(n : 𝓞 K)) * h

/-- **The colour of a state is its residue modulo `1 − ζ₃`**: a state `(m, n)` of the colour flux `a` has `m + nε ≡ c`
modulo `1 − ζ₃` for an integer `c` whose class mod `3` is `a`.

On the path: the triality label of the states of `RH.ColourGlue` is read in `𝓞(ℚ(ζ₃))`, the ring of the SU(3) torus, as a
residue modulo `1 − ζ₃`. -/
theorem colour_residue {a : ZMod 3} {w : ℤ × ℤ} (h : w ∈ RH.ColourGlue.states a) :
    ∃ c : ℤ, (c : ZMod 3) = a ∧ pt K w.1 w.2 - (c : 𝓞 K) ∈ Ideal.span {1 - z K} :=
  ⟨w.1 - w.2, (RH.ColourGlue.quad_of_mem h).2, pt_sub_mem_span K w.1 w.2⟩

/-! ## The Bianchi order is `𝓞(ℚ(ζ₃))` -/

/-- The image of `c₀ + c₁ζ₃` in `ℍ[ℝ]`: `c₀ + c₁ω` with `ω = (−1 + i + j + k)/2`. -/
def eisFun (x : 𝓞 K) : ℍ[ℝ] :=
  RH.QuaternionRung.qmk (((bas K).repr x 0 : ℝ) - ((bas K).repr x 1 : ℝ) / 2) (((bas K).repr x 1 : ℝ) / 2)
    (((bas K).repr x 1 : ℝ) / 2) (((bas K).repr x 1 : ℝ) / 2)

theorem eisFun_pt (m n : ℤ) :
    eisFun K (pt K m n) = RH.QuaternionRung.qmk ((m : ℝ) + n / 2) ((n : ℝ) / 2) ((n : ℝ) / 2) ((n : ℝ) / 2) := by
  unfold eisFun
  rw [pt_eq_elt, (repr_elt (K := K) (m + n) n).1, (repr_elt (K := K) (m + n) n).2]
  ext <;> simp
  ring

theorem pt_mul (m n m' n' : ℤ) :
    pt K m n * pt K m' n' = pt K (m * m' - n * n') (m * n' + n * m' + n * n') := by
  have h := eps_sq (K := K)
  unfold pt
  push_cast
  linear_combination ((n : 𝓞 K) * (n' : 𝓞 K)) * h

theorem pt_add (m n m' n' : ℤ) : pt K m n + pt K m' n' = pt K (m + m') (n + n') := by
  unfold pt
  push_cast
  ring

/-- **The ring map `𝓞(ℚ(ζ₃)) → ℍ[ℝ]`**, `m + nε ↦ (m + n/2) + (n/2)(i + j + k)`.

On the path: the map through which the Bianchi order of `RH.QuaternionRung` and the ring of `RH.EisensteinCount` are
compared. -/
def eisEmbed : 𝓞 K →+* ℍ[ℝ] where
  toFun := eisFun K
  map_one' := by
    rw [show (1 : 𝓞 K) = pt K 1 0 by simp [pt], eisFun_pt]
    ext <;> simp
  map_mul' x y := by
    obtain ⟨m, n, rfl⟩ := exists_pt x
    obtain ⟨m', n', rfl⟩ := exists_pt y
    rw [pt_mul, eisFun_pt, eisFun_pt, eisFun_pt]
    ext <;> simp <;> ring
  map_zero' := by
    rw [show (0 : 𝓞 K) = pt K 0 0 by simp [pt], eisFun_pt]
    ext <;> simp
  map_add' x y := by
    obtain ⟨m, n, rfl⟩ := exists_pt x
    obtain ⟨m', n', rfl⟩ := exists_pt y
    rw [pt_add, eisFun_pt, eisFun_pt, eisFun_pt]
    ext <;> simp <;> ring

theorem eisEmbed_pt (m n : ℤ) :
    eisEmbed K (pt K m n) = RH.QuaternionRung.qmk ((m : ℝ) + n / 2) ((n : ℝ) / 2) ((n : ℝ) / 2) ((n : ℝ) / 2) :=
  eisFun_pt K m n

/-- **`ζ₃` goes to the Bianchi order's `ω = (−1 + i + j + k)/2`**, the root of `ω² + ω + 1` of
`RH.QuaternionRung.omega_mem`.

On the path: the generator of `𝓞(ℚ(ζ₃))` (`RH.EisensteinCount.z`) and the generator of the Bianchi order of
`RH.QuaternionRung` are one element. -/
theorem eisEmbed_z : eisEmbed K (z K) = RH.QuaternionRung.qmk (-1 / 2) (1 / 2) (1 / 2) (1 / 2) := by
  rw [show z K = pt K (-1) 1 by unfold pt eps; push_cast; ring, eisEmbed_pt]
  ext <;> simp
  norm_num

/-- `eisEmbed` is injective. -/
theorem eisEmbed_injective : Function.Injective (eisEmbed K) := by
  intro x y h
  obtain ⟨m, n, rfl⟩ := exists_pt x
  obtain ⟨m', n', rfl⟩ := exists_pt y
  rw [eisEmbed_pt, eisEmbed_pt] at h
  have h1 := congrArg (fun q : ℍ[ℝ] => q.re) h
  have h2 := congrArg (fun q : ℍ[ℝ] => q.imI) h
  simp only [RH.QuaternionRung.qmk_re, RH.QuaternionRung.qmk_imI] at h1 h2
  have hn : (n : ℝ) = n' := by linarith
  have hm : (m : ℝ) = m' := by linarith
  rw [show n = n' by exact_mod_cast hn, show m = m' by exact_mod_cast hm]

/-- **The image of `𝓞(ℚ(ζ₃))` is the Bianchi order** `RH.QuaternionRung.eisenstein`.

On the path: joins the Eisenstein order of the Bianchi Hecke operators (`RH.QuaternionRung.eisenstein_hecke`) to the ring of
integers whose ideal counts give the SU(3) torus (`RH.EisensteinCount.card_ideals_eq`). -/
theorem eisEmbed_range : (eisEmbed K).range = RH.QuaternionRung.eisenstein := by
  ext q
  constructor
  · intro hq
    obtain ⟨x, rfl⟩ := RingHom.mem_range.1 hq
    obtain ⟨m, n, rfl⟩ := exists_pt x
    refine ⟨m + n, n, ?_⟩
    rw [eisEmbed_pt]
    ext <;> simp
    ring
  · rintro ⟨a, b, rfl⟩
    refine RingHom.mem_range.2 ⟨pt K (a - b) b, ?_⟩
    rw [eisEmbed_pt]
    ext <;> simp
    ring

/-- **Norm to norm**: the quaternion norm of the image is the field norm.

On the path: the norms of the Bianchi order (`Quaternion.normSq`) are the norms `m² + mn + n²` of
`RH.EisensteinCount.norm_pt`. -/
theorem normSq_eisEmbed (x : 𝓞 K) : Quaternion.normSq (eisEmbed K x) = (Algebra.norm ℤ x : ℝ) := by
  obtain ⟨m, n, rfl⟩ := exists_pt x
  rw [eisEmbed_pt, norm_pt, RH.QuaternionRung.normSq_eq]
  simp only [RH.QuaternionRung.qmk_re, RH.QuaternionRung.qmk_imI, RH.QuaternionRung.qmk_imJ,
    RH.QuaternionRung.qmk_imK]
  push_cast
  ring

/-- **The vacuum fluxes' `ω = ½(1 + i + j + k)` is the image of the unit `ε = 1 + ζ₃`.**

On the path: the `ω` of the vacuum fluxes' `ℤ₃` charge `u ≡ ω^Q` (`RH.FluxQuantumNumbers.quantum_numbers`) is in the
image of `𝓞(ℚ(ζ₃))`, the ring of the SU(3) torus and of the Bianchi order. -/
theorem castQ_fluxOmega : RH.QuaternionRung.castQ RH.FluxQuantumNumbers.omega = eisEmbed K (eps K) := by
  rw [show eps K = pt K 0 1 by unfold pt; push_cast; ring, eisEmbed_pt]
  ext <;> simp [RH.FluxQuantumNumbers.omega, RH.FluxQuaternion.rep]

/-! ## Six elements of the Bianchi order per ideal -/

theorem norm_nonneg' (x : 𝓞 K) : 0 ≤ Algebra.norm ℤ x := by
  obtain ⟨m, n, rfl⟩ := exists_pt x
  rw [norm_pt]
  nlinarith [sq_nonneg (m + n), sq_nonneg m, sq_nonneg n]

/-- The elements of `𝓞 K` of norm `n ≥ 1` are six for each ideal of norm `n`. -/
theorem card_norm_eq (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {x : 𝓞 K // Algebra.norm ℤ x = n} = 6 * Nat.card {I : Ideal (𝓞 K) // absNorm I = n} := by
  have := IsCyclotomicExtension.Rat.three_pid K
  have hgen : ∀ I : {I : Ideal (𝓞 K) // absNorm I = n}, Submodule.IsPrincipal.generator I.1 ≠ 0 := by
    intro I h
    have h1 := Ideal.span_singleton_generator I.1
    rw [h, Ideal.span_singleton_eq_bot.2 rfl] at h1
    have h2 := I.2
    rw [← h1, absNorm_bot] at h2
    omega
  have hnorm : ∀ y : 𝓞 K, absNorm (span {y}) = n → Algebra.norm ℤ y = n := by
    intro y hy
    rw [absNorm_span_singleton] at hy
    have h0 := norm_nonneg' K y
    omega
  let F : {I : Ideal (𝓞 K) // absNorm I = n} × (𝓞 K)ˣ → {x : 𝓞 K // Algebra.norm ℤ x = n} := fun p =>
    ⟨Submodule.IsPrincipal.generator p.1.1 * p.2, hnorm _ (by
      rw [Ideal.span_singleton_mul_right_unit p.2.isUnit, Ideal.span_singleton_generator, p.1.2])⟩
  have hinj : Function.Injective F := by
    rintro ⟨I, u⟩ ⟨J, v⟩ h
    have h1 : Submodule.IsPrincipal.generator I.1 * u = Submodule.IsPrincipal.generator J.1 * v :=
      congrArg Subtype.val h
    have hIJ : I = J := by
      apply Subtype.ext
      have h2 := congrArg (fun y => span {y}) h1
      simp only [Ideal.span_singleton_mul_right_unit u.isUnit, Ideal.span_singleton_mul_right_unit v.isUnit,
        Ideal.span_singleton_generator] at h2
      exact h2
    subst hIJ
    have huv : u = v := Units.ext (mul_left_cancel₀ (hgen I) h1)
    rw [huv]
  have hsurj : Function.Surjective F := by
    rintro ⟨y, hy⟩
    have hI : absNorm (span {y}) = n := by
      rw [absNorm_span_singleton, hy]
      simp
    have hass : Associated (Submodule.IsPrincipal.generator (span {y})) y :=
      Ideal.span_singleton_eq_span_singleton.1 (Ideal.span_singleton_generator _)
    obtain ⟨u, hu⟩ := hass
    exact ⟨(⟨span {y}, hI⟩, u), Subtype.ext hu⟩
  rw [← Nat.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩), Nat.card_prod, card_units, mul_comm]

/-- **Six elements of norm `n` in the Bianchi order for each ideal of norm `n` of `𝓞(ℚ(ζ₃))`**, `n ≥ 1`.

On the path: the elements of each norm of the Eisenstein order of the Bianchi Hecke operators (`RH.QuaternionRung`) are
counted by the ideals of `𝓞(ℚ(ζ₃))`, the count `RH.EisensteinCount.card_ideals_eq` behind the SU(3) torus. -/
theorem ncard_eisenstein_norm (n : ℕ) (hn : 1 ≤ n) :
    Set.ncard {x : ℍ[ℝ] | x ∈ RH.QuaternionRung.eisenstein ∧ Quaternion.normSq x = n} =
      6 * Nat.card {I : Ideal (𝓞 K) // absNorm I = n} := by
  have e : {x : ℍ[ℝ] | x ∈ RH.QuaternionRung.eisenstein ∧ Quaternion.normSq x = n} =
      eisEmbed K '' {y : 𝓞 K | Algebra.norm ℤ y = n} := by
    ext q
    constructor
    · rintro ⟨hq, hqn⟩
      rw [← eisEmbed_range K] at hq
      obtain ⟨y, rfl⟩ := RingHom.mem_range.1 hq
      refine ⟨y, ?_, rfl⟩
      rw [normSq_eisEmbed] at hqn
      show Algebra.norm ℤ y = n
      exact_mod_cast hqn
    · rintro ⟨y, hy, rfl⟩
      refine ⟨eisEmbed_range K ▸ RingHom.mem_range_self _ _, ?_⟩
      rw [normSq_eisEmbed, show Algebra.norm ℤ y = n from hy]
      push_cast
      rfl
  rw [e, Set.ncard_image_of_injective _ (eisEmbed_injective K), ← Nat.card_coe_set_eq]
  exact card_norm_eq K n hn

end RH.ColourLattice
