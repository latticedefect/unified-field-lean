import Vendor.Whole.Dec24.InversionPath.Gluings

/-!
# The same gluing with any number of copies of `E8`

`gluedN n K` is `n` copies of `E8` glued as the tree glues three: the blocks are `aᵢ + x` with every `aᵢ` in
`A = had(E8)`, `x` in the copy of `A` moved by the twist `K`, and the `aᵢ` adding up to a vector of `2E8`. For `n = 3`
it is the tree's `(a + x, b + x, a + b + x)`.

* `gluedN_even`: for a similarity of norm 2 the glued lattice is even: `8 ∣ Σ uᵢ · uᵢ`.
* **`gluedN_min`**: for a Turyn twist and `n ≥ 3` it has no roots: `Σ uᵢ · uᵢ ≥ 16` for `u ≠ 0`, norm at least 4 in the form
  `¼ u · u'`.
* **`four_copies_fivefold`**: at `n = 4` with the fivefold turn as the twist: rank `4 · 8 = 32`, even, no roots.
* `turyn_map_det`: the plain map `(a₁, …, x) ↦ (a₁ + x, …, a₁ + ⋯ + x)` has determinant `−1` on three blocks and `−2` on
  four, so the fourth copy needs the vectors of `2E8` added, which `gluedN` has.

On the proof path: the gluing that makes the rank-24 lattice from three copies of `E8` continues, with the same twist,
to rank 32 and to every rank `8n`.
-/

set_option autoImplicit false

namespace RH.InversionPath

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.PrimeLadder RH.Turyn CartanMatrix

/-- **`n` copies of `E8` glued by a twist `K`**: the families `(aᵢ + x)ᵢ` with `aᵢ ∈ A`, `x ∈ K(A)` and `Σ aᵢ ∈ 2E8`. -/
def gluedN (n : ℕ) (K : Matrix (Fin 8) (Fin 8) ℤ) : AddSubgroup (Fin n → Fin 8 → ℤ) where
  carrier := {u | ∃ a : Fin n → Fin 8 → ℤ, (∀ i, a i ∈ latA) ∧ ∃ x ∈ twistLat K,
    (∃ e ∈ cA, ∑ i, a i = (2 : ℤ) • e) ∧ ∀ i, u i = a i + x}
  zero_mem' := ⟨0, fun _ => zero_mem _, 0, zero_mem _, ⟨0, zero_mem _, by simp⟩, fun i => by simp⟩
  add_mem' := by
    rintro u v ⟨a, ha, x, hx, ⟨e, he, hs⟩, hu⟩ ⟨a', ha', x', hx', ⟨e', he', hs'⟩, hv⟩
    refine ⟨a + a', fun i => add_mem (ha i) (ha' i), x + x', add_mem hx hx', ⟨e + e', add_mem he he', ?_⟩,
      fun i => ?_⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib, hs, hs', smul_add]
    · simp only [Pi.add_apply, hu i, hv i]
      abel
  neg_mem' := by
    rintro u ⟨a, ha, x, hx, ⟨e, he, hs⟩, hu⟩
    refine ⟨-a, fun i => neg_mem (ha i), -x, neg_mem hx, ⟨-e, neg_mem he, ?_⟩, fun i => ?_⟩
    · simp only [Pi.neg_apply, Finset.sum_neg_distrib, hs, smul_neg]
    · simp only [Pi.neg_apply, hu i]
      abel

/-- The glued lattice of `n` copies is even: `8 ∣ Σ uᵢ · uᵢ`, for a similarity of norm 2. -/
theorem gluedN_even {n : ℕ} {K : Matrix (Fin 8) (Fin 8) ℤ} (hK : K * E₈ * Kᵀ = (2 : ℤ) • E₈)
    {u : Fin n → Fin 8 → ℤ} (hu : u ∈ gluedN n K) : 8 ∣ ∑ i, u i ⬝ᵥ u i := by
  obtain ⟨a, ha, x, hx, ⟨e, he, hs⟩, hui⟩ := hu
  have hexp : ∑ i, u i ⬝ᵥ u i = ∑ i, a i ⬝ᵥ a i + 2 * ((∑ i, a i) ⬝ᵥ x) + n * (x ⬝ᵥ x) := by
    rw [sum_dotProduct, Finset.mul_sum]
    have h1 : ∀ i, u i ⬝ᵥ u i = a i ⬝ᵥ a i + 2 * (a i ⬝ᵥ x) + x ⬝ᵥ x := fun i => by rw [hui i, dot_add_self]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hexp, hs]
  obtain ⟨k1, hk1⟩ : 8 ∣ ∑ i, a i ⬝ᵥ a i := Finset.dvd_sum fun i _ => (latA_props (ha i)).1
  obtain ⟨k2, hk2⟩ : (2 : ℤ) ∣ e ⬝ᵥ x := even_dot he (twistLat_le hx)
  obtain ⟨k3, hk3⟩ := (twistLat_props hK hx).1
  have e2 : ((2 : ℤ) • e) ⬝ᵥ x = 2 * (e ⬝ᵥ x) := by rw [smul_dotProduct, smul_eq_mul]
  rw [e2, hk1, hk2, hk3]
  exact ⟨k1 + k2 + n * k3, by ring⟩

/-- **`n ≥ 3` copies of `E8` glued by a Turyn twist have no roots**: every nonzero vector has `Σ uᵢ · uᵢ ≥ 16`, norm at
least 4 in the form `¼ u · u'`. If `x ∈ 2E8` the blocks lie in `A` and one block alone is a vector of `2E8`; otherwise
every block is a nonzero vector of `E8` and evenness lifts `12` to `16`. -/
theorem gluedN_min {n : ℕ} (hn : 3 ≤ n) {K : Matrix (Fin 8) (Fin 8) ℤ} (hT : IsTurynTwist K)
    {u : Fin n → Fin 8 → ℤ} (hu : u ∈ gluedN n K) (h0 : u ≠ 0) : 16 ≤ ∑ i, u i ⬝ᵥ u i := by
  have hev := gluedN_even hT.1 hu
  obtain ⟨a, ha, x, hx, ⟨e, he, hs⟩, hui⟩ := hu
  have hnn : ∀ i, 0 ≤ u i ⬝ᵥ u i := fun i => dot_self_nonneg (u i)
  by_cases hx2 : ∃ f ∈ cA, x = (2 : ℤ) • f
  · obtain ⟨f, hf, rfl⟩ := hx2
    have hP : ∀ i, u i ∈ latA := fun i => by
      rw [hui i]
      exact add_mem (ha i) (two_mem_latA hf)
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h0 (funext hcon)
    by_cases hj : ∃ j, j ≠ i ∧ u j ≠ 0
    · obtain ⟨j, hji, hj0⟩ := hj
      have h1 := (latA_props (hP i)).2 hi
      have h2 := (latA_props (hP j)).2 hj0
      have hsub : u i ⬝ᵥ u i + u j ⬝ᵥ u j ≤ ∑ k, u k ⬝ᵥ u k := by
        have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, j} : Finset (Fin n)))
          (fun k _ _ => hnn k)
        rwa [Finset.sum_pair hji.symm] at this
      linarith
    · push Not at hj
      have hsum : ∑ k, u k = u i :=
        Finset.sum_eq_single i (fun j _ hji => hj j hji) (fun h => absurd (Finset.mem_univ i) h)
      have htot : u i = (2 : ℤ) • (e + n • f) := by
        rw [← hsum]
        simp only [hui, Finset.sum_add_distrib, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [smul_add, smul_comm (2 : ℤ) n f]
      have hg : e + n • f ∈ cA := add_mem he (nsmul_mem hf n)
      have hg0 : e + n • f ≠ 0 := by
        intro h
        apply hi
        rw [htot, h, smul_zero]
      have h4 := e8_min hg hg0
      have h5 : u i ⬝ᵥ u i = 4 * ((e + n • f) ⬝ᵥ (e + n • f)) := by rw [htot, two_smul_dot]
      have hle : u i ⬝ᵥ u i ≤ ∑ k, u k ⬝ᵥ u k := Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ i)
      linarith
  · have block : ∀ i, u i ∈ cA ∧ u i ≠ 0 := by
      intro i
      rw [hui i]
      refine ⟨add_mem (latA_le (ha i)) (twistLat_le hx), fun hcx => hx2 ?_⟩
      have hxA : x ∈ latA := by
        have : x = -(a i) := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hcx
        rw [this]
        exact neg_mem (ha i)
      exact hT.2 x hxA hx
    have h4 : ∀ i, 4 ≤ u i ⬝ᵥ u i := fun i => e8_min (block i).1 (block i).2
    have h5 : (4 : ℤ) * n ≤ ∑ i : Fin n, u i ⬝ᵥ u i := by
      have h6 := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => h4 i)
      have h7 : ∑ _i : Fin n, (4 : ℤ) = 4 * n := by simp [mul_comm]
      rwa [h7] at h6
    have hn' : (3 : ℤ) ≤ n := by exact_mod_cast hn
    obtain ⟨k, hk⟩ := hev
    omega

/-- **Four copies of `E8` glued by the fivefold turn**: `4 · 8 = 32`; the glued lattice is even; and it has no roots. -/
theorem four_copies_fivefold :
    4 * 8 = 32 ∧ (∀ u ∈ gluedN 4 KF, 8 ∣ ∑ i, u i ⬝ᵥ u i) ∧ ∀ u ∈ gluedN 4 KF, u ≠ 0 → 16 ≤ ∑ i, u i ⬝ᵥ u i :=
  ⟨by norm_num, fun _ hu => gluedN_even KF_sim hu,
    fun _ hu h0 => gluedN_min (by norm_num) fiveTurn_isTurynTwist hu h0⟩

/-- The plain Turyn map on three blocks has determinant `−1`; on four blocks, `−2`. -/
theorem turyn_map_det :
    (!![1, 0, 1; 0, 1, 1; 1, 1, 1] : Matrix (Fin 3) (Fin 3) ℤ).det = -1 ∧
      (!![1, 0, 0, 1; 0, 1, 0, 1; 0, 0, 1, 1; 1, 1, 1, 1] : Matrix (Fin 4) (Fin 4) ℤ).det = -2 := by
  decide +kernel

end RH.InversionPath
