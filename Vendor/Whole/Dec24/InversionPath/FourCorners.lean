import Vendor.Whole.Dec24.InversionPath.Copies
import Vendor.Whole.Dec12.OpenaiErh.Isometry32
import Vendor.Whole.Dec23.CubeGlue.CubeFlux

/-!
# Four copies on the corners of a plaquette: the same rule at every level

`four L M`, for lattices `M ≤ L`, is the families `(u₀, u₁, u₂, u₃)` of vectors of `L`, one on each corner of a
plaquette, with every difference `uᵢ − uⱼ` in `M` and the corner sum `u₀ + u₁ + u₂ + u₃` in `2L`.

* **The step** (`four_iff_doubled`, `four_min`, `Rung.next`, `Rung.iter_min`): `four L M` is two doublings
  `(e, e + v, e + a, e + v + a + b)`; if `L` has minimum `m` and `M` minimum `2m` then `four L M` has minimum `4m`, and
  the pair `(four L M, four M 2L)` satisfies the same hypotheses with `4m`. So the step repeats without end.
* **`E8` is the step over the plane** (`cA_plane`, `latA_plane`, `e8_cube_faces`): with the plane `ℤ²` on the bit-0
  pairs and `M` its vectors of even coordinate sum, the tree's `E8` is `four ℤ² M` and the tree's `A = had(E8)` is
  `four M 2ℤ²`. `E8` is also the integer fields on the cube `2³` whose six faces have even corner sums.
* **Four copies of `E8` are the step over `E8`** (`gluedN_four`, `twist_drops_out`): for a twist whose copy of `A`
  spans `E8` together with `A`, the lattice `gluedN 4 K` is `four E8 A`. The twist does not appear in the answer: the
  fivefold turn and the tree's twist give the same lattice.
* **The plaquette rule on the cell `2⁵`** (`four_plaquettes`): each block is in `E8`, the four blocks have an even sum
  at every point, and two blocks at two points have an even sum.
* **Rank 32, even, determinant `±1`, no roots** (`four_e8_lattice`): the form `¼ Σ uᵢ · uᵢ'` on `four E8 A` has the
  Gram blocks `G4` with the integral inverse `G4inv`.
* **It is not Construction A of a code** (`four_not_constrA`), so it is neither of the tree's two rank-32 lattices.
* **The fluxes of four cubes at a face** (`four_flux_even`, `flux_word_iff`, `four_cubes_glue`): four `SU(2)` fluxes
  meeting at a face integrate to zero unless their sum is even, and for a vector `e` of `A` outside `2E8` the family
  `(aᵢ e)` is in the four-copy lattice exactly when `Σ aᵢ` is even.

On the proof path: the gluing of four copies of `E8` into rank 32 is the gluing of four planes into `E8`, one level
up, and its corner-sum condition is the parity rule of the four cubes that meet at a face of the 4D lattice.
-/

set_option autoImplicit false

namespace RH.InversionPath

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.PrimeLadder RH.Turyn CartanMatrix

/-! ## 1. The four-corner step -/

section Step

variable {V : Type*} [AddCommGroup V]

/-- `2L`: the doubles of the vectors of `L`. -/
def twice (L : AddSubgroup V) : AddSubgroup V where
  carrier := {y | ∃ e ∈ L, y = (2 : ℤ) • e}
  zero_mem' := ⟨0, L.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
    exact ⟨e + f, L.add_mem he hf, by rw [smul_add]⟩
  neg_mem' := by
    rintro _ ⟨e, he, rfl⟩
    exact ⟨-e, L.neg_mem he, by rw [smul_neg]⟩

theorem mem_twice {L : AddSubgroup V} {y : V} : y ∈ twice L ↔ ∃ e ∈ L, y = (2 : ℤ) • e := Iff.rfl

theorem twice_mono {L M : AddSubgroup V} (h : M ≤ L) : twice M ≤ twice L := by
  rintro _ ⟨e, he, rfl⟩
  exact ⟨e, h he, rfl⟩

/-- **Four copies of `L` on the corners of a plaquette**: every difference in `M`, the corner sum in `2L`. -/
def four (L M : AddSubgroup V) : AddSubgroup (Fin 4 → V) where
  carrier := {u | (∀ i, u i ∈ L) ∧ (∀ i j, u i - u j ∈ M) ∧ ∑ i, u i ∈ twice L}
  zero_mem' := ⟨fun _ => L.zero_mem, fun _ _ => by simp [M.zero_mem], by simp [(twice L).zero_mem]⟩
  add_mem' := by
    rintro u v ⟨hu1, hu2, hu3⟩ ⟨hv1, hv2, hv3⟩
    refine ⟨fun i => L.add_mem (hu1 i) (hv1 i), fun i j => ?_, ?_⟩
    · rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
      exact M.add_mem (hu2 i j) (hv2 i j)
    · simp only [Pi.add_apply, Finset.sum_add_distrib]
      exact (twice L).add_mem hu3 hv3
  neg_mem' := by
    rintro u ⟨hu1, hu2, hu3⟩
    refine ⟨fun i => L.neg_mem (hu1 i), fun i j => ?_, ?_⟩
    · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg]
      exact hu2 j i
    · simp only [Pi.neg_apply, Finset.sum_neg_distrib]
      exact (twice L).neg_mem hu3

theorem mem_four {L M : AddSubgroup V} {u : Fin 4 → V} :
    u ∈ four L M ↔ (∀ i, u i ∈ L) ∧ (∀ i j, u i - u j ∈ M) ∧ ∑ i, u i ∈ twice L := Iff.rfl

/-- **The step is two doublings**: `four L M` is the families `(e, e + v, e + a, e + v + a + b)` with `e ∈ L`,
`v, a ∈ M`, `b ∈ 2L`. -/
theorem four_iff_doubled {L M : AddSubgroup V} (hML : M ≤ L) (h2 : twice L ≤ M) (u : Fin 4 → V) :
    u ∈ four L M ↔ ∃ e ∈ L, ∃ v ∈ M, ∃ a ∈ M, ∃ b ∈ twice L, u = ![e, e + v, e + a, e + v + a + b] := by
  constructor
  · rintro ⟨h1, hM, hs⟩
    rw [Fin.sum_univ_four] at hs
    refine ⟨u 0, h1 0, u 1 - u 0, hM 1 0, u 2 - u 0, hM 2 0, u 3 - u 1 - u 2 + u 0, ?_, ?_⟩
    · have h12 : (2 : ℤ) • (u 1 + u 2) ∈ twice L := ⟨u 1 + u 2, L.add_mem (h1 1) (h1 2), rfl⟩
      have e : u 3 - u 1 - u 2 + u 0 = (u 0 + u 1 + u 2 + u 3) - (2 : ℤ) • (u 1 + u 2) := by
        rw [two_smul]
        abel
      rw [e]
      exact (twice L).sub_mem hs h12
    · funext i
      fin_cases i
      · rfl
      · show u 1 = u 0 + (u 1 - u 0)
        abel
      · show u 2 = u 0 + (u 2 - u 0)
        abel
      · show u 3 = u 0 + (u 1 - u 0) + (u 2 - u 0) + (u 3 - u 1 - u 2 + u 0)
        abel
  · rintro ⟨e, he, v, hv, a, ha, b, hb, rfl⟩
    have hbM : b ∈ M := h2 hb
    have hd : ∀ i : Fin 4, ![e, e + v, e + a, e + v + a + b] i - e ∈ M := by
      intro i
      fin_cases i
      · show e - e ∈ M
        rw [sub_self]
        exact M.zero_mem
      · show e + v - e ∈ M
        rw [add_sub_cancel_left]
        exact hv
      · show e + a - e ∈ M
        rw [add_sub_cancel_left]
        exact ha
      · show e + v + a + b - e ∈ M
        have e1 : e + v + a + b - e = v + a + b := by abel
        rw [e1]
        exact M.add_mem (M.add_mem hv ha) hbM
    refine ⟨fun i => ?_, fun i j => ?_, ?_⟩
    · have := L.add_mem (hML (hd i)) he
      rwa [sub_add_cancel] at this
    · have := M.sub_mem (hd i) (hd j)
      rwa [sub_sub_sub_cancel_right] at this
    · rw [Fin.sum_univ_four]
      show e + (e + v) + (e + a) + (e + v + a + b) ∈ twice L
      have e1 : e + (e + v) + (e + a) + (e + v + a + b) = (2 : ℤ) • (e + e + v + a) + b := by
        rw [two_smul]
        abel
      rw [e1]
      exact (twice L).add_mem ⟨_, L.add_mem (L.add_mem (L.add_mem he he) (hML hv)) (hML ha), rfl⟩ hb

/-- **The minimum quadruples**: if the nonzero vectors of `L` have `q ≥ m` and those of `M` have `q ≥ 2m`, the nonzero
families of `four L M` have `Σ q ≥ 4m`. Either all four corners are nonzero; or one is zero, all lie in `M`, and then
two are nonzero or the single nonzero corner is the corner sum, a vector of `2L`. -/
theorem four_min {L M : AddSubgroup V} (q : V → ℤ) (hq0 : ∀ x, 0 ≤ q x) (hq2 : ∀ x, q ((2 : ℤ) • x) = 4 * q x)
    {m : ℤ} (hL : ∀ x ∈ L, x ≠ 0 → m ≤ q x) (hM : ∀ x ∈ M, x ≠ 0 → 2 * m ≤ q x)
    {u : Fin 4 → V} (hu : u ∈ four L M) (h0 : u ≠ 0) : 4 * m ≤ ∑ i, q (u i) := by
  obtain ⟨h1, hMd, e, he, hs⟩ := hu
  by_cases hall : ∀ i, u i ≠ 0
  · have h6 := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => hL (u i) (h1 i) (hall i))
    have h7 : ∑ _i : Fin 4, m = 4 * m := by simp
    rwa [h7] at h6
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    have hP : ∀ i, u i ∈ M := fun i => by
      have := hMd i j
      rwa [hj, sub_zero] at this
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h0 (funext hcon)
    by_cases hk : ∃ k, k ≠ i ∧ u k ≠ 0
    · obtain ⟨k, hki, hk0⟩ := hk
      have a1 := hM (u i) (hP i) hi
      have a2 := hM (u k) (hP k) hk0
      have hsub : q (u i) + q (u k) ≤ ∑ l, q (u l) := by
        have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, k} : Finset (Fin 4)))
          (fun l _ _ => hq0 (u l))
        rwa [Finset.sum_pair hki.symm] at this
      linarith
    · push Not at hk
      have hsum : ∑ l, u l = u i :=
        Finset.sum_eq_single i (fun l _ hli => hk l hli) (fun h => absurd (Finset.mem_univ i) h)
      have hui : u i = (2 : ℤ) • e := by rw [← hsum, hs]
      have he0 : e ≠ 0 := by
        intro h
        apply hi
        rw [hui, h, smul_zero]
      have a1 := hL e he he0
      have a2 : q (u i) = 4 * q e := by rw [hui, hq2]
      have hle : q (u i) ≤ ∑ l, q (u l) := Finset.single_le_sum (fun l _ => hq0 (u l)) (Finset.mem_univ i)
      linarith

end Step

/-- **One level**: a lattice `L` with a sublattice `M ⊇ 2L`, a quadratic `q ≥ 0`, minimum `m` on `L` and `2m` on `M`. -/
structure Rung where
  /-- The space of the level. -/
  V : Type
  [grp : AddCommGroup V]
  /-- The quadratic form. -/
  q : V → ℤ
  /-- The minimum of `q` on `L`. -/
  m : ℤ
  /-- The lattice of the level. -/
  L : AddSubgroup V
  /-- Its doubling: the copy of `√2 L` in `L`. -/
  M : AddSubgroup V
  nonneg : ∀ x, 0 ≤ q x
  quad : ∀ x, q ((2 : ℤ) • x) = 4 * q x
  le : M ≤ L
  two : twice L ≤ M
  minL : ∀ x ∈ L, x ≠ 0 → m ≤ q x
  minM : ∀ x ∈ M, x ≠ 0 → 2 * m ≤ q x

attribute [instance] Rung.grp

/-- **The next level**: four copies on the corners of a plaquette. The lattice is `four L M`, its doubling is
`four M 2L`, the quadratic form is the sum over the corners, and the minimum is four times the last. -/
def Rung.next (r : Rung) : Rung where
  V := Fin 4 → r.V
  q := fun u => ∑ i, r.q (u i)
  m := 4 * r.m
  L := four r.L r.M
  M := four r.M (twice r.L)
  nonneg := fun u => Finset.sum_nonneg fun i _ => r.nonneg (u i)
  quad := fun u => by simp only [Pi.smul_apply, r.quad, Finset.mul_sum]
  le := by
    rintro u ⟨h1, h2, h3⟩
    exact ⟨fun i => r.le (h1 i), fun i j => r.two (h2 i j), twice_mono r.le h3⟩
  two := by
    rintro _ ⟨u, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨fun i => r.two ⟨u i, h1 i, rfl⟩, fun i j => ⟨u i - u j, r.le (h2 i j), ?_⟩, ⟨∑ i, u i, r.two h3, ?_⟩⟩
    · rw [Pi.smul_apply, Pi.smul_apply, smul_sub]
    · simp only [Pi.smul_apply, Finset.smul_sum]
  minL := fun u hu h0 => four_min r.q r.nonneg r.quad r.minL r.minM hu h0
  minM := fun u hu h0 => by
    have h := four_min r.q r.nonneg r.quad (m := 2 * r.m) r.minM (fun x hx hx0 => by
      obtain ⟨e, he, rfl⟩ := hx
      have he0 : e ≠ 0 := fun h => hx0 (by rw [h, smul_zero])
      have := r.minL e he he0
      rw [r.quad]
      linarith) hu h0
    linarith

/-- The level reached after `n` steps. -/
def Rung.iter (r : Rung) : ℕ → Rung
  | 0 => r
  | n + 1 => (r.iter n).next

theorem Rung.iter_m (r : Rung) (n : ℕ) : (r.iter n).m = 4 ^ n * r.m := by
  induction n with
  | zero => simp [Rung.iter]
  | succ n ih =>
    show 4 * (r.iter n).m = 4 ^ (n + 1) * r.m
    rw [ih]
    ring

/-- **Every level**: after `n` steps the nonzero vectors have `q ≥ 4ⁿ m`. The rank is multiplied by `4` at each step, so
in the unimodular scale the minimum doubles at each step. -/
theorem Rung.iter_min (r : Rung) (n : ℕ) (x : (r.iter n).V) (hx : x ∈ (r.iter n).L) (h0 : x ≠ 0) :
    4 ^ n * r.m ≤ (r.iter n).q x := by
  rw [← r.iter_m n]
  exact (r.iter n).minL x hx h0

/-! ## 2. `E8` in coordinates: the cube `2³` and the four planes -/

/-- The words of the rung-3 code by four parity checks. -/
theorem mem_rmCode_iff (w : Fin 8 → ZMod 2) : w ∈ rmCode ↔
    w 0 + w 1 + w 2 + w 3 = 0 ∧ w 0 + w 1 + w 4 + w 5 = 0 ∧ w 0 + w 1 + w 6 + w 7 = 0 ∧ w 0 + w 2 + w 4 + w 6 = 0 := by
  simp only [rmCode, LinearMap.mem_range]
  revert w
  decide +kernel

/-- The tree's `E8` by four parity checks on the cube `2³`. -/
theorem mem_cA_iff (x : Fin 8 → ℤ) : x ∈ cA ↔
    (2 : ℤ) ∣ x 0 + x 1 + x 2 + x 3 ∧ (2 : ℤ) ∣ x 0 + x 1 + x 4 + x 5 ∧ (2 : ℤ) ∣ x 0 + x 1 + x 6 + x 7 ∧
      (2 : ℤ) ∣ x 0 + x 2 + x 4 + x 6 := by
  have h : x ∈ cA ↔ red x ∈ rmCode := Iff.rfl
  have key : ∀ a : ℤ, ((a : ZMod 2) = 0) ↔ (2 : ℤ) ∣ a := fun a => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
  have e : ∀ p, red x p = ((x p : ℤ) : ZMod 2) := fun p => rfl
  rw [h, mem_rmCode_iff]
  simp only [e, ← Int.cast_add, key]

/-- **`E8` is the integer fields on the cube `2³` whose six faces have even corner sums.** -/
theorem e8_cube_faces (x : Fin 8 → ℤ) : x ∈ cA ↔
    (2 : ℤ) ∣ x 0 + x 1 + x 2 + x 3 ∧ (2 : ℤ) ∣ x 4 + x 5 + x 6 + x 7 ∧ (2 : ℤ) ∣ x 0 + x 1 + x 4 + x 5 ∧
      (2 : ℤ) ∣ x 2 + x 3 + x 6 + x 7 ∧ (2 : ℤ) ∣ x 0 + x 2 + x 4 + x 6 ∧ (2 : ℤ) ∣ x 1 + x 3 + x 5 + x 7 := by
  rw [mem_cA_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The Hadamard doubling in coordinates. -/
theorem had_mulVec (z : Fin 8 → ℤ) :
    had *ᵥ z = ![z 0 + z 1, z 0 - z 1, z 2 + z 3, z 2 - z 3, z 4 + z 5, z 4 - z 5, z 6 + z 7, z 6 - z 7] := by
  funext p
  fin_cases p <;> simp [had, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;> ring

/-- **The tree's `A = had(E8)` in coordinates**: all eight coordinates of one parity and the sum divisible by `4`. -/
theorem mem_latA_iff (y : Fin 8 → ℤ) : y ∈ latA ↔ (∀ p, (2 : ℤ) ∣ y p - y 0) ∧ (4 : ℤ) ∣ ∑ p, y p := by
  rw [latA_eq_had]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [had_mulVec]
    obtain ⟨h1, h2, h3, h4⟩ := (mem_cA_iff z).1 hz
    refine ⟨fun p => ?_, ?_⟩
    · fin_cases p <;> simp <;> omega
    · simp only [Fin.sum_univ_eight]
      simp
      omega
  · rintro ⟨hp, h4⟩
    have h1 := hp 1
    have h2 := hp 2
    have h3 := hp 3
    have h5 := hp 4
    have h6 := hp 5
    have h7 := hp 6
    have h8 := hp 7
    rw [Fin.sum_univ_eight] at h4
    refine ⟨![(y 0 + y 1) / 2, (y 0 - y 1) / 2, (y 2 + y 3) / 2, (y 2 - y 3) / 2, (y 4 + y 5) / 2, (y 4 - y 5) / 2,
      (y 6 + y 7) / 2, (y 6 - y 7) / 2], ?_, ?_⟩
    · rw [mem_cA_iff]
      simp
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    · rw [had_mulVec]
      funext p
      fin_cases p <;> simp <;> omega

/-- The vectors of the plane `ℤ²` with even coordinate sum: the image of the plane under the `2 × 2` Hadamard matrix. -/
def evenPlane : AddSubgroup (Fin 2 → ℤ) where
  carrier := {v | (2 : ℤ) ∣ v 0 + v 1}
  zero_mem' := by simp
  add_mem' := by
    rintro v w ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by simp only [Pi.add_apply]; linarith⟩
  neg_mem' := by
    rintro v ⟨a, ha⟩
    exact ⟨-a, by simp only [Pi.neg_apply]; linarith⟩

theorem mem_evenPlane {v : Fin 2 → ℤ} : v ∈ evenPlane ↔ (2 : ℤ) ∣ v 0 + v 1 := Iff.rfl

theorem mem_twice_top (y : Fin 2 → ℤ) : y ∈ twice (⊤ : AddSubgroup (Fin 2 → ℤ)) ↔ (2 : ℤ) ∣ y 0 ∧ (2 : ℤ) ∣ y 1 := by
  constructor
  · rintro ⟨e, -, rfl⟩
    exact ⟨⟨e 0, by simp⟩, ⟨e 1, by simp⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨![a, b], AddSubgroup.mem_top _, ?_⟩
    funext i
    fin_cases i <;> simp [ha, hb]

theorem mem_twice_evenPlane (y : Fin 2 → ℤ) :
    y ∈ twice evenPlane ↔ (2 : ℤ) ∣ y 0 ∧ (2 : ℤ) ∣ y 1 ∧ (4 : ℤ) ∣ y 0 + y 1 := by
  constructor
  · rintro ⟨e, ⟨k, hk⟩, rfl⟩
    refine ⟨⟨e 0, by simp⟩, ⟨e 1, by simp⟩, ⟨k, ?_⟩⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    refine ⟨![a, b], ⟨c, ?_⟩, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    · funext i
      fin_cases i <;> simp [ha, hb]

/-- The eight coordinates as four planes, on the bit-0 pairs `{2k, 2k + 1}`. -/
def pairs (x : Fin 8 → ℤ) : Fin 4 → Fin 2 → ℤ := ![![x 0, x 1], ![x 2, x 3], ![x 4, x 5], ![x 6, x 7]]

theorem pairs_sum (x : Fin 8 → ℤ) :
    (∑ i, pairs x i) 0 = x 0 + x 2 + x 4 + x 6 ∧ (∑ i, pairs x i) 1 = x 1 + x 3 + x 5 + x 7 := by
  constructor <;> simp [Fin.sum_univ_four, pairs]

theorem pairs_coord (x : Fin 8 → ℤ) :
    pairs x 0 0 = x 0 ∧ pairs x 0 1 = x 1 ∧ pairs x 1 0 = x 2 ∧ pairs x 1 1 = x 3 ∧ pairs x 2 0 = x 4 ∧
      pairs x 2 1 = x 5 ∧ pairs x 3 0 = x 6 ∧ pairs x 3 1 = x 7 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`E8` is four planes on the corners of a plaquette**: `E8 = four ℤ² M`, `M` the vectors of even coordinate sum. -/
theorem cA_plane (x : Fin 8 → ℤ) : x ∈ cA ↔ pairs x ∈ four ⊤ evenPlane := by
  obtain ⟨c00, c01, c10, c11, c20, c21, c30, c31⟩ := pairs_coord x
  rw [mem_cA_iff, mem_four, mem_twice_top, (pairs_sum x).1, (pairs_sum x).2]
  simp only [AddSubgroup.mem_top, forall_const, true_and, mem_evenPlane, Pi.sub_apply]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, c00, c01, c10, c11, c20, c21, c30, c31] <;> omega
    · omega
    · omega
  · rintro ⟨h, h0, h1⟩
    have a := h 0 1
    have b := h 0 2
    have c := h 0 3
    rw [c00, c01, c10, c11] at a
    rw [c00, c01, c20, c21] at b
    rw [c00, c01, c30, c31] at c
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- **`A = had(E8)` is the doubling of that level**: `A = four M 2ℤ²`. -/
theorem latA_plane (y : Fin 8 → ℤ) : y ∈ latA ↔ pairs y ∈ four evenPlane (twice ⊤) := by
  obtain ⟨c00, c01, c10, c11, c20, c21, c30, c31⟩ := pairs_coord y
  rw [mem_latA_iff, mem_four, mem_twice_evenPlane, (pairs_sum y).1, (pairs_sum y).2, Fin.sum_univ_eight]
  simp only [mem_evenPlane, mem_twice_top, Pi.sub_apply]
  constructor
  · rintro ⟨hp, h4⟩
    have h1 := hp 1
    have h2 := hp 2
    have h3 := hp 3
    have h5 := hp 4
    have h6 := hp 5
    have h7 := hp 6
    have h8 := hp 7
    refine ⟨fun i => ?_, fun i j => ?_, ?_, ?_, ?_⟩
    · fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, c00, c01, c10, c11, c20, c21, c30, c31] <;> omega
    · fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, c00, c01, c10, c11, c20, c21, c30, c31] <;>
        constructor <;> omega
    · omega
    · omega
    · omega
  · rintro ⟨hE, hD, s0, s1, s4⟩
    have a0 := hE 0
    have a1 := hD 1 0
    have a2 := hD 2 0
    have a3 := hD 3 0
    rw [c00, c01] at a0
    rw [c10, c11, c00, c01] at a1
    rw [c20, c21, c00, c01] at a2
    rw [c30, c31, c00, c01] at a3
    refine ⟨fun p => ?_, ?_⟩
    · fin_cases p <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
    · omega

/-! ## 3. Four copies of `E8`: the twist drops out -/

/-- A certificate that `A` and the twisted copy span `E8`: every vector of `E8` is a vector of `A` plus a vector of the
copy moved by `K`. -/
theorem dec_of_cert {K P Q : Matrix (Fin 8) (Fin 8) ℤ} (h : P * KA + Q * K = 1) {e : Fin 8 → ℤ} (he : e ∈ cA) :
    ∃ a ∈ latA, ∃ x ∈ twistLat K, e = a + x := by
  obtain ⟨c, rfl⟩ := phi_surjective he
  refine ⟨phi ((c ᵥ* P) ᵥ* KA), mem_latA.2 ⟨_, rfl⟩, phi ((c ᵥ* Q) ᵥ* K), mem_twistLat.2 ⟨_, rfl⟩, ?_⟩
  simp only [phi, Matrix.vecMul_vecMul]
  rw [← Matrix.vecMul_add, ← Matrix.add_mul, h, Matrix.one_mul]

/-- **Four copies of `E8` glued by a twist are the four-corner step over `E8`.** For a twist `K` whose copy of `A` spans
`E8` together with `A`: `gluedN 4 K = four E8 A`. The right side does not contain the twist. -/
theorem gluedN_four {K : Matrix (Fin 8) (Fin 8) ℤ} (hdec : ∀ e ∈ cA, ∃ a ∈ latA, ∃ x ∈ twistLat K, e = a + x) :
    gluedN 4 K = four cA latA := by
  ext u
  constructor
  · rintro ⟨a, ha, x, hx, ⟨e, he, hs⟩, hu⟩
    refine ⟨fun i => ?_, fun i j => ?_, ⟨e + (2 : ℤ) • x, add_mem he (zsmul_mem (twistLat_le hx) 2), ?_⟩⟩
    · rw [hu i]
      exact add_mem (latA_le (ha i)) (twistLat_le hx)
    · rw [hu i, hu j, add_sub_add_right_eq_sub]
      exact sub_mem (ha i) (ha j)
    · simp only [hu, Finset.sum_add_distrib, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [smul_add, smul_smul]
      norm_num
  · rintro ⟨hL, hM, e, he, hs⟩
    obtain ⟨a0, ha0, x, hx, h0⟩ := hdec (u 0) (hL 0)
    refine ⟨fun i => u i - x, fun i => ?_, x, hx, ⟨e - (2 : ℤ) • x, sub_mem he (zsmul_mem (twistLat_le hx) 2), ?_⟩,
      fun i => (sub_add_cancel _ _).symm⟩
    · have e1 : u i - x = (u i - u 0) + a0 := by
        rw [h0]
        abel
      show u i - x ∈ latA
      rw [e1]
      exact add_mem (hM i 0) ha0
    · simp only [Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [smul_sub, smul_smul]
      norm_num

/-- With `decFQ`: `P · KA + Q · KF = 1` for the fivefold turn. -/
def decFP : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-2, -32, 0, -47, -53, -10, 0, 0;
     3, 49, 0, 73, 81, 16, 0, 0;
     3, 50, 0, 73, 81, 16, 0, 0;
     -7, -115, 0, -170, -188, -37, 0, 0;
     5, 81, 0, 120, 133, 26, 0, 0;
     -4, -64, 0, -95, -106, -21, 0, 0;
     1, 16, 0, 24, 27, 5, 0, 0;
     0, 0, 0, -1, -1, 1, 0, 0]

/-- See `decFP`. -/
def decFQ : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, -21, 0, 0, 0, 15, 0, -31;
     -3, 32, 0, 0, 0, -22, 0, 48;
     -3, 32, 0, 0, 0, -22, 0, 48;
     7, -74, 0, 0, 0, 51, 0, -111;
     -5, 52, 0, 0, 0, -36, 0, 78;
     4, -41, 0, 0, 0, 29, 0, -62;
     -1, 10, 0, 0, 0, -8, 0, 16;
     1, 0, 0, 0, 0, 1, 0, -1]

/-- With `decBQ`: `P · KA + Q · KB = 1` for the tree's twist. -/
def decBP : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-4, 0, -13, 0, -2, -14, 0, 0;
     3, 0, 11, 1, 2, 11, 0, 0;
     -3, 0, -10, -1, -2, -11, 0, 0;
     2, 0, 6, 0, 1, 7, 0, 0;
     -1, 0, -3, 0, 0, -3, 0, 0;
     2, 0, 5, 1, 1, 4, 0, 0;
     -3, 0, -7, -2, -3, -6, 0, 0;
     1, 0, 0, 1, 1, 1, 0, 0]

/-- See `decBP`. -/
def decBQ : Matrix (Fin 8) (Fin 8) ℤ :=
  !![4, 7, 0, -4, 0, 14, 0, 0;
     -3, -5, 0, 3, 0, -11, 0, 0;
     3, 5, 0, -3, 0, 11, 0, 0;
     -2, -3, 0, 2, 0, -7, 0, 0;
     1, 1, 0, -1, 0, 3, 0, 0;
     -2, -2, 0, 1, 0, -4, 0, 0;
     3, 3, 0, -1, 0, 5, 0, 0;
     0, -1, 0, 0, 0, 1, 0, 0]

theorem decF : decFP * KA + decFQ * KF = 1 := by decide +kernel
theorem decB : decBP * KA + decBQ * KB = 1 := by decide +kernel

/-- Four copies of `E8` glued by the fivefold turn are `four E8 A`. -/
theorem gluedN_four_KF : gluedN 4 KF = four cA latA := gluedN_four fun _ he => dec_of_cert decF he

/-- Four copies of `E8` glued by the tree's twist are `four E8 A`. -/
theorem gluedN_four_KB : gluedN 4 KB = four cA latA := gluedN_four fun _ he => dec_of_cert decB he

/-- **The twist drops out at four copies**: the fivefold turn and the tree's twist glue four copies of `E8` into the
same lattice. -/
theorem twist_drops_out : gluedN 4 KF = gluedN 4 KB := gluedN_four_KF.trans gluedN_four_KB.symm

/-! ## 4. The plaquette rule on the cell `2⁵` -/

/-- **The four-copy lattice is plaquette-even on the cell `2² × 2³`.** Each block is a vector of `E8` (the plaquettes
inside a copy, `e8_cube_faces`); two blocks at two points have an even sum (a plaquette with one edge among the copies
and one inside); and the four blocks at one point have an even sum (the plaquette of the four copies). -/
theorem four_plaquettes {u : Fin 4 → Fin 8 → ℤ} (hu : u ∈ four cA latA) :
    (∀ i, u i ∈ cA) ∧ (∀ i j p p', (2 : ℤ) ∣ u i p + u i p' + u j p + u j p') ∧
      ∀ p, (2 : ℤ) ∣ u 0 p + u 1 p + u 2 p + u 3 p := by
  obtain ⟨hL, hM, e, -, hs⟩ := hu
  refine ⟨hL, fun i j p p' => ?_, fun p => ?_⟩
  · have h := ((mem_latA_iff _).1 (hM i j)).1
    have h1 := h p
    have h2 := h p'
    simp only [Pi.sub_apply] at h1 h2
    omega
  · have h := congrFun hs p
    simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    exact ⟨e p, h⟩

/-! ## 5. Rank 32: even, determinant `±1`, no roots -/

/-- The nonzero vectors of `four E8 A` have `Σ uᵢ · uᵢ ≥ 16`: norm at least 4 in the form `¼ Σ uᵢ · uᵢ'`. -/
theorem four_e8_min {u : Fin 4 → Fin 8 → ℤ} (hu : u ∈ four cA latA) (h0 : u ≠ 0) : 16 ≤ ∑ i, u i ⬝ᵥ u i := by
  have h := four_min (L := cA) (M := latA) (fun x => x ⬝ᵥ x) dot_self_nonneg two_smul_dot (m := 4)
    (fun x hx hx0 => e8_min hx hx0) (fun x hx hx0 => by have := (latA_props hx).2 hx0; linarith) hu h0
  linarith

/-- The blocks of the basis `(R, R, R, R)`, `(0, A, 0, A)`, `(0, 0, A, A)`, `(0, 0, 0, 2R)` of `four E8 A`: `R` the
basis of `E8`, `A = KA · R` the basis of `had(E8)`. -/
def TB : Fin 4 → Fin 4 → Matrix (Fin 8) (Fin 8) ℤ :=
  ![![rootB, rootB, rootB, rootB], ![0, KA * rootB, 0, KA * rootB], ![0, 0, KA * rootB, KA * rootB],
    ![0, 0, 0, (2 : ℤ) • rootB]]

/-- The Gram blocks of that basis, a quarter of its dot products. With `K = KA`, `K² = 2`, they are `M ⊗ M` times `E₈`,
`M = [[K, 1], [1, K]]`. -/
def G4 : Fin 4 → Fin 4 → Matrix (Fin 8) (Fin 8) ℤ :=
  ![![(2 : ℤ) • E₈, KA * E₈, KA * E₈, E₈], ![KA * E₈, (2 : ℤ) • E₈, E₈, KA * E₈],
    ![KA * E₈, E₈, (2 : ℤ) • E₈, KA * E₈], ![E₈, KA * E₈, KA * E₈, (2 : ℤ) • E₈]]

/-- The inverse blocks: `M⁻¹ ⊗ M⁻¹` after `E₈⁻¹`, `M⁻¹ = [[K, −1], [−1, K]]`. -/
def G4inv : Fin 4 → Fin 4 → Matrix (Fin 8) (Fin 8) ℤ :=
  ![![(2 : ℤ) • e8Inv, -(e8Inv * KA), -(e8Inv * KA), e8Inv], ![-(e8Inv * KA), (2 : ℤ) • e8Inv, e8Inv, -(e8Inv * KA)],
    ![-(e8Inv * KA), e8Inv, (2 : ℤ) • e8Inv, -(e8Inv * KA)], ![e8Inv, -(e8Inv * KA), -(e8Inv * KA), (2 : ℤ) • e8Inv]]

theorem TB_gram : ∀ j k, ∑ i, TB j i * (TB k i)ᵀ = (4 : ℤ) • G4 j k := by decide +kernel

theorem G4_inv : ∀ i k, ∑ j, G4inv i j * G4 j k = if i = k then 1 else 0 := by decide +kernel

/-- The coordinates of `four E8 A`: `c ↦ Σⱼ cⱼ · TB j`. -/
def T4 (c : Fin 4 → Fin 8 → ℤ) : Fin 4 → Fin 8 → ℤ := fun i => ∑ j, c j ᵥ* TB j i

theorem T4_eq (c : Fin 4 → Fin 8 → ℤ) :
    T4 c = ![phi (c 0), phi (c 0) + phi (c 1 ᵥ* KA), phi (c 0) + phi (c 2 ᵥ* KA),
      phi (c 0) + phi (c 1 ᵥ* KA) + phi (c 2 ᵥ* KA) + (2 : ℤ) • phi (c 3)] := by
  have hK : ∀ p : Fin 8 → ℤ, p ᵥ* (KA * rootB) = phi (p ᵥ* KA) := fun p => by rw [phi, Matrix.vecMul_vecMul]
  have h2 : ∀ p : Fin 8 → ℤ, p ᵥ* ((2 : ℤ) • rootB) = (2 : ℤ) • phi p := fun p => by rw [phi, Matrix.vecMul_smul]
  have hz : ∀ p : Fin 8 → ℤ, p ᵥ* (0 : Matrix (Fin 8) (Fin 8) ℤ) = 0 := fun p => Matrix.vecMul_zero p
  funext i
  fin_cases i
  · show ∑ j, c j ᵥ* TB j 0 = phi (c 0)
    rw [Fin.sum_univ_four]
    show c 0 ᵥ* rootB + c 1 ᵥ* (0 : Matrix (Fin 8) (Fin 8) ℤ) + c 2 ᵥ* (0 : Matrix (Fin 8) (Fin 8) ℤ)
      + c 3 ᵥ* (0 : Matrix (Fin 8) (Fin 8) ℤ) = phi (c 0)
    rw [hz, hz, hz, add_zero, add_zero, add_zero]
    rfl
  · show ∑ j, c j ᵥ* TB j 1 = phi (c 0) + phi (c 1 ᵥ* KA)
    rw [Fin.sum_univ_four]
    show c 0 ᵥ* rootB + c 1 ᵥ* (KA * rootB) + c 2 ᵥ* (0 : Matrix (Fin 8) (Fin 8) ℤ)
      + c 3 ᵥ* (0 : Matrix (Fin 8) (Fin 8) ℤ) = phi (c 0) + phi (c 1 ᵥ* KA)
    rw [hK, hz, hz, add_zero, add_zero]
    rfl
  · show ∑ j, c j ᵥ* TB j 2 = phi (c 0) + phi (c 2 ᵥ* KA)
    rw [Fin.sum_univ_four]
    show c 0 ᵥ* rootB + c 1 ᵥ* (0 : Matrix (Fin 8) (Fin 8) ℤ) + c 2 ᵥ* (KA * rootB)
      + c 3 ᵥ* (0 : Matrix (Fin 8) (Fin 8) ℤ) = phi (c 0) + phi (c 2 ᵥ* KA)
    rw [hK, hz, hz, add_zero, add_zero]
    rfl
  · show ∑ j, c j ᵥ* TB j 3 = phi (c 0) + phi (c 1 ᵥ* KA) + phi (c 2 ᵥ* KA) + (2 : ℤ) • phi (c 3)
    rw [Fin.sum_univ_four]
    show c 0 ᵥ* rootB + c 1 ᵥ* (KA * rootB) + c 2 ᵥ* (KA * rootB) + c 3 ᵥ* ((2 : ℤ) • rootB)
      = phi (c 0) + phi (c 1 ᵥ* KA) + phi (c 2 ᵥ* KA) + (2 : ℤ) • phi (c 3)
    rw [hK, hK, h2]
    rfl

theorem latA_le_cA : latA ≤ cA := fun _ h => latA_le h

theorem twice_cA_le : twice cA ≤ latA := by
  rintro _ ⟨e, he, rfl⟩
  exact two_mem_latA he

theorem T4_mem (c : Fin 4 → Fin 8 → ℤ) : T4 c ∈ four cA latA := by
  rw [T4_eq, four_iff_doubled latA_le_cA twice_cA_le]
  exact ⟨phi (c 0), phi_mem _, phi (c 1 ᵥ* KA), mem_latA.2 ⟨_, rfl⟩, phi (c 2 ᵥ* KA), mem_latA.2 ⟨_, rfl⟩,
    (2 : ℤ) • phi (c 3), ⟨phi (c 3), phi_mem _, rfl⟩, rfl⟩

theorem T4_surj {u : Fin 4 → Fin 8 → ℤ} (hu : u ∈ four cA latA) : ∃ c, T4 c = u := by
  obtain ⟨e, he, v, hv, a, ha, b, ⟨f, hf, rfl⟩, rfl⟩ := (four_iff_doubled latA_le_cA twice_cA_le u).1 hu
  obtain ⟨c0, rfl⟩ := phi_surjective he
  obtain ⟨c1, rfl⟩ := mem_latA.1 hv
  obtain ⟨c2, rfl⟩ := mem_latA.1 ha
  obtain ⟨c3, rfl⟩ := phi_surjective hf
  exact ⟨![c0, c1, c2, c3], by rw [T4_eq]; rfl⟩

theorem vecMul_KA_inj {p q : Fin 8 → ℤ} (h : p ᵥ* KA = q ᵥ* KA) : p = q := by
  have h2 := congrArg (· ᵥ* KA) h
  simp only [Matrix.vecMul_vecMul, KA_sq, Matrix.vecMul_smul, Matrix.vecMul_one] at h2
  exact smul_right_injective (Fin 8 → ℤ) (two_ne_zero : (2 : ℤ) ≠ 0) h2

theorem T4_inj : Function.Injective T4 := by
  intro c c' h
  rw [T4_eq, T4_eq] at h
  have h0 : phi (c 0) = phi (c' 0) := congrFun h 0
  have h1 : phi (c 0) + phi (c 1 ᵥ* KA) = phi (c' 0) + phi (c' 1 ᵥ* KA) := congrFun h 1
  have h2 : phi (c 0) + phi (c 2 ᵥ* KA) = phi (c' 0) + phi (c' 2 ᵥ* KA) := congrFun h 2
  have h3 : phi (c 0) + phi (c 1 ᵥ* KA) + phi (c 2 ᵥ* KA) + (2 : ℤ) • phi (c 3) =
      phi (c' 0) + phi (c' 1 ᵥ* KA) + phi (c' 2 ᵥ* KA) + (2 : ℤ) • phi (c' 3) := congrFun h 3
  rw [h0] at h1 h2 h3
  have k1 : phi (c 1 ᵥ* KA) = phi (c' 1 ᵥ* KA) := add_left_cancel h1
  have k2 : phi (c 2 ᵥ* KA) = phi (c' 2 ᵥ* KA) := add_left_cancel h2
  rw [k1, k2] at h3
  have k3 : phi (c 3) = phi (c' 3) :=
    smul_right_injective (Fin 8 → ℤ) (two_ne_zero : (2 : ℤ) ≠ 0) (add_left_cancel h3)
  funext i
  fin_cases i
  · exact phi_injective h0
  · exact vecMul_KA_inj (phi_injective k1)
  · exact vecMul_KA_inj (phi_injective k2)
  · exact phi_injective k3

theorem vecMul_dot (p q : Fin 8 → ℤ) (X Y : Matrix (Fin 8) (Fin 8) ℤ) :
    (p ᵥ* X) ⬝ᵥ (q ᵥ* Y) = p ⬝ᵥ ((X * Yᵀ) *ᵥ q) := by
  rw [← Matrix.mulVec_transpose Y q, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-- The form of `four E8 A` in its coordinates: `Σ (T4 c)ᵢ · (T4 c')ᵢ = 4 Σⱼₖ cⱼ · G4 j k · c'ₖ`. -/
theorem T4_gram (c c' : Fin 4 → Fin 8 → ℤ) :
    ∑ i, T4 c i ⬝ᵥ T4 c' i = 4 * ∑ j, ∑ k, c j ⬝ᵥ (G4 j k *ᵥ c' k) := by
  have h1 : ∀ j k, c j ⬝ᵥ (G4 j k *ᵥ c' k) * 4 = ∑ i, c j ⬝ᵥ ((TB j i * (TB k i)ᵀ) *ᵥ c' k) := fun j k => by
    have hG := TB_gram j k
    rw [Fin.sum_univ_four] at hG
    rw [Fin.sum_univ_four, ← dotProduct_add, ← dotProduct_add, ← dotProduct_add, ← Matrix.add_mulVec,
      ← Matrix.add_mulVec, ← Matrix.add_mulVec, hG, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]
  calc ∑ i, T4 c i ⬝ᵥ T4 c' i = ∑ i, ∑ k, ∑ j, c j ⬝ᵥ ((TB j i * (TB k i)ᵀ) *ᵥ c' k) := by
        simp only [T4, sum_dotProduct, dotProduct_sum, vecMul_dot]
    _ = ∑ k, ∑ i, ∑ j, c j ⬝ᵥ ((TB j i * (TB k i)ᵀ) *ᵥ c' k) := Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ i, c j ⬝ᵥ ((TB j i * (TB k i)ᵀ) *ᵥ c' k) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, c j ⬝ᵥ ((TB j i * (TB k i)ᵀ) *ᵥ c' k) := Finset.sum_comm
    _ = 4 * ∑ j, ∑ k, c j ⬝ᵥ (G4 j k *ᵥ c' k) := by
        simp only [← h1, ← Finset.sum_mul]
        ring

/-- The Gram matrix of rank 32 assembled from the blocks. -/
def G32 : Matrix (Fin 4 × Fin 8) (Fin 4 × Fin 8) ℤ := Matrix.of fun p q => G4 p.1 q.1 p.2 q.2

/-- Its inverse assembled from the blocks. -/
def G32inv : Matrix (Fin 4 × Fin 8) (Fin 4 × Fin 8) ℤ := Matrix.of fun p q => G4inv p.1 q.1 p.2 q.2

theorem G32_inv : G32inv * G32 = 1 := by
  ext ⟨i, a⟩ ⟨k, b⟩
  have h := congrFun (congrFun (G4_inv i k) a) b
  rw [Matrix.sum_apply] at h
  simp only [Matrix.mul_apply] at h
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [G32, G32inv, Matrix.of_apply]
  rw [h]
  by_cases hik : i = k
  · subst hik
    simp [Matrix.one_apply]
  · simp [hik]

/-- **Four copies of `E8` on the corners of a plaquette form an even lattice of rank 32 and determinant `±1` with no
roots.** `four E8 A` with the form `¼ Σ uᵢ · uᵢ'` is isometric to `ℤ³²` with the Gram blocks `G4`; the assembled Gram
matrix has an integral inverse; the form is even; and no nonzero vector has norm below 4. -/
theorem four_e8_lattice :
    (∃ e : (Fin 4 → Fin 8 → ℤ) ≃+ four cA latA, ∀ c c',
      ∑ i, (e c : Fin 4 → Fin 8 → ℤ) i ⬝ᵥ (e c' : Fin 4 → Fin 8 → ℤ) i = 4 * ∑ j, ∑ k, c j ⬝ᵥ (G4 j k *ᵥ c' k)) ∧
    IsUnit G32.det ∧ (∀ c : Fin 4 → Fin 8 → ℤ, (2 : ℤ) ∣ ∑ j, ∑ k, c j ⬝ᵥ (G4 j k *ᵥ c k)) ∧
    (∀ u ∈ four cA latA, u ≠ 0 → 16 ≤ ∑ i, u i ⬝ᵥ u i) := by
  refine ⟨?_, Matrix.isUnit_det_of_left_inverse G32_inv, fun c => ?_, fun u hu h0 => four_e8_min hu h0⟩
  · have hadd : ∀ c c', T4 (c + c') = T4 c + T4 c' := fun c c' => by
      funext i
      simp only [T4, Pi.add_apply, Matrix.add_vecMul, Finset.sum_add_distrib]
    let f : (Fin 4 → Fin 8 → ℤ) →+ four cA latA :=
      { toFun := fun c => ⟨T4 c, T4_mem c⟩
        map_zero' := by
          apply Subtype.ext
          funext i
          simp [T4]
        map_add' := fun c c' => Subtype.ext (hadd c c') }
    have hbij : Function.Bijective f :=
      ⟨fun a b h => T4_inj (congrArg Subtype.val h), fun y => by
        obtain ⟨c, hc⟩ := T4_surj y.2
        exact ⟨c, Subtype.ext hc⟩⟩
    exact ⟨AddEquiv.ofBijective f hbij, fun c c' => T4_gram c c'⟩
  · have h8 : (8 : ℤ) ∣ ∑ i, T4 c i ⬝ᵥ T4 c i := by
      have hmem : T4 c ∈ gluedN 4 KF := by
        rw [gluedN_four_KF]
        exact T4_mem c
      exact gluedN_even KF_sim hmem
    rw [T4_gram] at h8
    omega

/-- **The four-copy lattice is not Construction A of a binary code of length 32**, so it is neither of the tree's two
rank-32 lattices: under `½ y · y'` a Construction A lattice has the vector `2e₀` of norm 2, and `four E8 A` under
`¼ Σ uᵢ · uᵢ'` has none below 4. -/
theorem four_not_constrA {k : ℕ} (gen : Matrix (Fin k) (Fin 32) (ZMod 2)) :
    ¬ ∃ e : constrA gen ≃+ four cA latA, ∀ y : constrA gen,
      ∑ i, (e y : Fin 4 → Fin 8 → ℤ) i ⬝ᵥ (e y : Fin 4 → Fin 8 → ℤ) i =
        2 * ((y : Fin 32 → ℤ) ⬝ᵥ (y : Fin 32 → ℤ)) := by
  rintro ⟨e, he⟩
  let y : constrA gen := ⟨frameV 0, frameV_mem gen 0⟩
  have hy : (y : Fin 32 → ℤ) ⬝ᵥ (y : Fin 32 → ℤ) = 4 := by
    show frameV 0 ⬝ᵥ frameV 0 = 4
    simp [frameV, dotProduct]
  have hy0 : y ≠ 0 := by
    intro h
    have h1 : frameV 0 (0 : Fin 32) = 0 := by
      have := congrArg (fun z : constrA gen => (z : Fin 32 → ℤ) 0) h
      simpa using this
    simp [frameV] at h1
  have hne : (e y : Fin 4 → Fin 8 → ℤ) ≠ 0 := by
    intro h
    exact hy0 (e.map_eq_zero_iff.1 (Subtype.ext h))
  have hmin := four_e8_min (e y).2 hne
  have h := he y
  rw [hy] at h
  linarith

/-! ## 6. The levels -/

/-- The plane `ℤ²` with its vectors of even coordinate sum: the level under `E8`. -/
def planeRung : Rung where
  V := Fin 2 → ℤ
  q := fun x => x ⬝ᵥ x
  m := 1
  L := ⊤
  M := evenPlane
  nonneg := fun x => Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  quad := fun x => by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  le := le_top
  two := by
    rintro _ ⟨e, -, rfl⟩
    exact ⟨e 0 + e 1, by simp only [Pi.smul_apply, smul_eq_mul]; ring⟩
  minL := fun x _ h0 => by
    have hx : x ⬝ᵥ x = x 0 * x 0 + x 1 * x 1 := by simp [dotProduct, Fin.sum_univ_two]
    show (1 : ℤ) ≤ x ⬝ᵥ x
    rw [hx]
    by_contra hlt
    have h00 : x 0 = 0 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
    have h11 : x 1 = 0 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
    exact h0 (by funext i; fin_cases i <;> simpa)
  minM := fun x hx h0 => by
    have hxx : x ⬝ᵥ x = x 0 * x 0 + x 1 * x 1 := by simp [dotProduct, Fin.sum_univ_two]
    show 2 * (1 : ℤ) ≤ x ⬝ᵥ x
    rw [hxx]
    obtain ⟨k, hk⟩ := hx
    by_contra hlt
    have b0 : x 0 ≤ 1 := by nlinarith [mul_self_nonneg (x 1), mul_self_nonneg (x 0 - 2)]
    have b0' : -1 ≤ x 0 := by nlinarith [mul_self_nonneg (x 1), mul_self_nonneg (x 0 + 2)]
    have b1 : x 1 ≤ 1 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1 - 2)]
    have b1' : -1 ≤ x 1 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1 + 2)]
    have c0 : x 0 = -1 ∨ x 0 = 0 ∨ x 0 = 1 := by omega
    have c1 : x 1 = -1 ∨ x 1 = 0 ∨ x 1 = 1 := by omega
    have hz : x 0 = 0 → x 1 = 0 → False := fun a b => h0 (by funext i; fin_cases i <;> simpa)
    rcases c0 with h | h | h <;> rcases c1 with h' | h' | h' <;>
      first
        | omega
        | exact hz h h'
        | (rw [h, h'] at hlt; norm_num at hlt)

/-- The tree's `E8` with `A = had(E8)`. -/
def e8Rung : Rung where
  V := Fin 8 → ℤ
  q := fun x => x ⬝ᵥ x
  m := 4
  L := cA
  M := latA
  nonneg := dot_self_nonneg
  quad := two_smul_dot
  le := latA_le_cA
  two := twice_cA_le
  minL := fun x hx h0 => e8_min hx h0
  minM := fun x hx h0 => by
    have := (latA_props hx).2 h0
    linarith

/-- **`E8` is the level over the plane, and four copies of `E8` are the level over `E8`.** In the coordinates `pairs`,
the lattice and the doubling of `e8Rung` are those of `planeRung.next`; and the lattice of `e8Rung.next` is the
four-copy lattice, for the fivefold turn and for the tree's twist. -/
theorem levels :
    (∀ x : Fin 8 → ℤ, x ∈ e8Rung.L ↔ pairs x ∈ planeRung.next.L) ∧
    (∀ x : Fin 8 → ℤ, x ∈ e8Rung.M ↔ pairs x ∈ planeRung.next.M) ∧
    gluedN 4 KF = e8Rung.next.L ∧ gluedN 4 KB = e8Rung.next.L :=
  ⟨cA_plane, latA_plane, gluedN_four_KF, gluedN_four_KB⟩

/-- **The tower over `E8`**: after `n` steps (rank `8 · 4ⁿ`) every nonzero vector has `q ≥ 4ⁿ⁺¹`, where `q` is the sum of
the dot squares of its `E8` blocks; in the unimodular scale `q / 2ⁿ⁺¹` the minimum is at least `2ⁿ⁺¹`. -/
theorem e8_tower_min (n : ℕ) (x : (e8Rung.iter n).V) (hx : x ∈ (e8Rung.iter n).L) (h0 : x ≠ 0) :
    4 ^ (n + 1) ≤ (e8Rung.iter n).q x := by
  have h := e8Rung.iter_min n x hx h0
  have e : (4 : ℤ) ^ n * e8Rung.m = 4 ^ (n + 1) := by
    show (4 : ℤ) ^ n * 4 = 4 ^ (n + 1)
    ring
  rwa [e] at h

/-! ## 7. The fluxes of four cubes at a face -/

section Flux

open MeasureTheory StatementsV3 YMCentre.Toy2D

/-- **Four `SU(2)` fluxes meeting at a face have an even sum**, or their integral over the group vanishes. This is the
group integral of `RH.CubeGlue.four_cubes` with nothing on the shared face. -/
theorem four_flux_even (a : Fin 4 → ℕ)
    (h : ∫ g, chiK (a 0) g * chiK (a 1) g * chiK (a 2) g * chiK (a 3) g ∂sunHaar 2 ≠ 0) :
    Even (a 0 + a 1 + a 2 + a 3) := by
  by_contra hodd
  apply h
  have h1 := integral_mul_left_eq_self (μ := sunHaar 2)
    (fun g => chiK (a 0) g * chiK (a 1) g * chiK (a 2) g * chiK (a 3) g) YMIRBasin.ConcreteHaar.negOne
  simp only [chiK_negOne_mul] at h1
  have h2 : ∀ g : SUN 2, (-1) ^ a 0 * chiK (a 0) g * ((-1) ^ a 1 * chiK (a 1) g) * ((-1) ^ a 2 * chiK (a 2) g)
      * ((-1) ^ a 3 * chiK (a 3) g) = -(chiK (a 0) g * chiK (a 1) g * chiK (a 2) g * chiK (a 3) g) := fun g => by
    have hs : ((-1 : ℝ)) ^ a 0 * (-1) ^ a 1 * (-1) ^ a 2 * (-1) ^ a 3 = -1 := by
      rw [← pow_add, ← pow_add, ← pow_add]
      exact (Nat.not_even_iff_odd.1 hodd).neg_one_pow
    linear_combination (chiK (a 0) g * chiK (a 1) g * chiK (a 2) g * chiK (a 3) g) * hs
  simp only [h2, integral_neg] at h1
  linarith

/-- **The flux patterns with even sum are the multiples of a vector of `A` in the four-copy lattice.** For `e` in `A`
and not in `2E8`, the family `(a₀ e, a₁ e, a₂ e, a₃ e)` is in `four E8 A` exactly when `a₀ + a₁ + a₂ + a₃` is even. -/
theorem flux_word_iff {e : Fin 8 → ℤ} (he : e ∈ latA) (he2 : e ∉ twice cA) (a : Fin 4 → ℕ) :
    (fun i => (a i : ℤ) • e) ∈ four cA latA ↔ Even (a 0 + a 1 + a 2 + a 3) := by
  constructor
  · rintro ⟨-, -, f, hf, hs⟩
    by_contra hodd
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.1 hodd
    apply he2
    refine ⟨f - (k : ℤ) • e, sub_mem hf (zsmul_mem (latA_le he) _), ?_⟩
    have hz : (a 0 : ℤ) + a 1 + a 2 + a 3 = 2 * k + 1 := by exact_mod_cast hk
    rw [Fin.sum_univ_four, ← add_smul, ← add_smul, ← add_smul, hz, add_smul, one_smul, mul_smul] at hs
    rw [smul_sub, ← hs]
    abel
  · rintro ⟨k, hk⟩
    refine ⟨fun i => latA_le (zsmul_mem he _), fun i j => ?_, ⟨(k : ℤ) • e, zsmul_mem (latA_le he) _, ?_⟩⟩
    · show (a i : ℤ) • e - (a j : ℤ) • e ∈ latA
      rw [← sub_smul]
      exact zsmul_mem he _
    · have hz : (a 0 : ℤ) + a 1 + a 2 + a 3 = k + k := by exact_mod_cast hk
      rw [Fin.sum_univ_four, ← add_smul, ← add_smul, ← add_smul, hz, smul_smul]
      congr 1
      ring

/-- **The four cubes at a face obey the corner-sum rule of the four-copy lattice.** If the fluxes `a₀, …, a₃` of four
cubes meeting at a face do not integrate to zero, then for every vector `e` of `A` the family `(aᵢ e)` is a vector of
the lattice of four copies of `E8` glued by the fivefold turn. -/
theorem four_cubes_glue (a : Fin 4 → ℕ)
    (h : ∫ g, chiK (a 0) g * chiK (a 1) g * chiK (a 2) g * chiK (a 3) g ∂sunHaar 2 ≠ 0)
    {e : Fin 8 → ℤ} (he : e ∈ latA) : (fun i => (a i : ℤ) • e) ∈ gluedN 4 KF := by
  rw [gluedN_four_KF]
  obtain ⟨k, hk⟩ := four_flux_even a h
  refine ⟨fun i => latA_le (zsmul_mem he _), fun i j => ?_, ⟨(k : ℤ) • e, zsmul_mem (latA_le he) _, ?_⟩⟩
  · show (a i : ℤ) • e - (a j : ℤ) • e ∈ latA
    rw [← sub_smul]
    exact zsmul_mem he _
  · have hz : (a 0 : ℤ) + a 1 + a 2 + a 3 = k + k := by exact_mod_cast hk
    rw [Fin.sum_univ_four, ← add_smul, ← add_smul, ← add_smul, hz, smul_smul]
    congr 1
    ring

end Flux

/-! ## 8. Together -/

/-- **Four copies of `E8` are a plaquette of plaquettes.** The tree's `E8` is four planes on the corners of a plaquette
and `A = had(E8)` is its doubling; four copies of `E8` glued by the fivefold turn, or by the tree's twist, are four
copies of `E8` on the corners of a plaquette by the same rule; that lattice is plaquette-even on the cell `2² × 2³`,
even, of determinant `±1`, without roots, and not Construction A of a code; the step repeats at every level with the
minimum doubling; and the fluxes of four cubes at a face of the 4D lattice obey its corner-sum rule. -/
theorem plaquette_of_plaquettes :
    type_of% (levels) ∧ gluedN 4 KF = gluedN 4 KB ∧ type_of% (@four_plaquettes) ∧ type_of% (four_e8_lattice) ∧
    type_of% (@four_not_constrA) ∧ type_of% (e8_tower_min) ∧ type_of% (@four_cubes_glue) :=
  ⟨levels, twist_drops_out, @four_plaquettes, four_e8_lattice, @four_not_constrA, e8_tower_min, @four_cubes_glue⟩

end RH.InversionPath
