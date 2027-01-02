import Vendor.Whole.Jan01.PlaneSeven.Frobenius167c14
import Vendor.Whole.Jan01.PlaneSeven.Cell197
import Vendor.Whole.Dec31.RootTriangle.NodeSymmetry

/-!
# The endomorphism ring of `cm8` in characteristic 167 is cell 14 of the network

Tom, 2027-01-02: "Build it at 167".

`Cell263.lean` at 167, with both steps. At 167 all three small CM curves are supersingular: `j = 1728` (`167 ≡ 3 mod 4`), `j = −3375` (`167 ≡ 6 mod 7`) and `j = 8000`
(`167 ≡ 7 mod 8`). The loop `√−2` leaves `j ∈ {1728, 8000, −3375}`; `j = 1728` is ruled out by its quarter turn, as at 263, and `j = −3375` by its `ω`, as at 349.

**Proved here**, no hypothesis.
* `no_sqrt_neg_onec14`, `no_omegac14`: no element of `Oc14` squares to `−1`, and none solves `q² − q + 2 = 0` (`norm_tracec14`:
  `16n = 4t² + 2B² + 668x₂² + 334x₃²`). `no_quarter_turnc14`, `no_cm7_c14`: so neither `j = 1728` nor `j = −3375` has `Oc14` for its ring.
* **`cell_fourteen_j`**: every supersingular curve in characteristic 167 with endomorphism ring `Oc14` has `j = 8000`.
* **`cm8_is_cell_fourteen`**: the endomorphism ring of `y² = x³ + 4x² + 2x` in characteristic 167 is carried by an isomorphism of rings onto `Oc14`.
* `unique_frobc14`, **`frobenius_cell_fourteen_is_pi`**: its Frobenius is `±π`.
* **`is_cell_fourteen`**: in the tree's coordinates (`toCell14`, a bijection) the norm of `Oc14` is `Gz 14`'s form, halved, and the trace is `trv 14`: `Oc14` is the
  network's cell 14, whose `j` is `jss 14 = 151 = 8000`.
* **`cm8_cell_fourteen_and_frobenius`**: with the cell's half-turn `π/√167 = crossM`, which makes the electron's pass.

**So** the curve `j = 8000` is supersingular at all four levels 167, 197, 263, 349, its ring is a cell of each network (cell 14 at 167), and its Frobenius, normalised, is
`crossM` at each.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneSeven

open QuaternionAlgebra WeierstrassCurve
open scoped Quaternion

/-! ## The norm of the cell -/

/-- The norm form of `Oc14`. -/
def nZc14 (x : Fin 4 → ℤ) : ℤ :=
  x 0 ^ 2 + x 0 * x 2 + 2 * x 1 ^ 2 + x 1 * x 3 + 42 * x 2 ^ 2 + 21 * x 3 ^ 2

theorem nrd_embc14 (x : Fin 4 → ℤ) : nrd (embc14 x) = (nZc14 x : ℚ) := by
  simp only [nrd, embc14, nZc14]
  push_cast
  ring

theorem re_embc14 (x : Fin 4 → ℤ) : (embc14 x).re = ((2 * x 0 + x 2 : ℤ) : ℚ) / 2 := by
  simp [embc14]
  ring

theorem nrd_sqrtc14 : nrd (embc14 sqrtc14) = 2 := by
  rw [nrd_embc14]
  simp [nZc14, sqrtc14]

/-- **Every element solves `q² − tq + n = 0`.** -/
theorem embc14_square (x : Fin 4 → ℤ) :
    embc14 x * embc14 x - (((2 * x 0 + x 2 : ℤ) : ℚ) : ℍ[ℚ, -2, -167]) * embc14 x + ((nZc14 x : ℤ) : ℚ) = 0 := by
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = ((2 * x 0 + x 2 : ℤ) : ℚ) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℚ, n = ((nZc14 x : ℤ) : ℚ) := ⟨_, rfl⟩
  rw [← ht, ← hn]
  simp only [nZc14] at hn
  push_cast at ht hn
  ext <;> simp [embc14] <;> rw [ht] <;> (try rw [hn]) <;> ring

/-- `8n = B² + 334x₂² + 167x₃²` at trace 0, with `B = 4x₁ + x₃`. -/
theorem norm_trace_zeroc14 (x : Fin 4 → ℤ) (ht : 2 * x 0 + x 2 = 0) :
    8 * nZc14 x = (4 * x 1 + x 3) ^ 2 + 334 * x 2 ^ 2 + 167 * x 3 ^ 2 := by
  have h0 : x 2 = -(2 * x 0) := by omega
  simp only [nZc14]
  rw [h0]
  ring

/-- **The Frobenius of the cell is unique up to sign**: norm 167 and trace 0 is `±π`. -/
theorem unique_frobc14 (x : Fin 4 → ℤ) (hn : nZc14 x = 167) (ht : 2 * x 0 + x 2 = 0) : x = frobc14 ∨ x = -frobc14 := by
  have hE := norm_trace_zeroc14 x ht
  rw [hn] at hE
  have hB : (167 : ℤ) ∣ (4 * x 1 + x 3) ^ 2 := ⟨8 - 2 * x 2 ^ 2 - x 3 ^ 2, by linarith⟩
  have hB1 : (167 : ℤ) ∣ 4 * x 1 + x 3 := by
    rw [sq] at hB
    rcases (Int.prime_iff_natAbs_prime.2 (by norm_num : Nat.Prime (167 : ℤ).natAbs)).dvd_or_dvd hB with h | h <;> exact h
  have hb1 : 4 * x 1 + x 3 ≤ 45 := by nlinarith
  have hb2 : -45 ≤ 4 * x 1 + x 3 := by nlinarith
  have hB0 : 4 * x 1 + x 3 = 0 := by omega
  rw [hB0] at hE
  have h2 : x 2 ≤ 2 := by nlinarith
  have h2' : -2 ≤ x 2 := by nlinarith
  have h3 : x 3 ≤ 2 := by nlinarith
  have h3' : -2 ≤ x 3 := by nlinarith
  interval_cases hx2 : x 2 <;> interval_cases hx3 : x 3 <;> (try omega)
  · right
    funext i
    fin_cases i <;> simp [frobc14] <;> omega
  · left
    funext i
    fin_cases i <;> simp [frobc14] <;> omega

/-- **No element of `Oc14` squares to `−1`.** -/
theorem no_sqrt_neg_onec14 (x : Fin 4 → ℤ) (h : embc14 x * embc14 x = -1) : False := by
  have hs := embc14_square x
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = ((2 * x 0 + x 2 : ℤ) : ℚ) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℚ, n = ((nZc14 x : ℤ) : ℚ) := ⟨_, rfl⟩
  rw [← ht, ← hn] at hs
  have key : ((t : ℚ) : ℍ[ℚ, -2, -167]) * embc14 x = ((n - 1 : ℚ) : ℍ[ℚ, -2, -167]) := by
    have e : ((t : ℚ) : ℍ[ℚ, -2, -167]) * embc14 x - ((n - 1 : ℚ) : ℍ[ℚ, -2, -167]) =
        -(embc14 x * embc14 x - (t : ℍ[ℚ, -2, -167]) * embc14 x + (n : ℍ[ℚ, -2, -167])) + (embc14 x * embc14 x + 1) := by
      push_cast; noncomm_ring
    rw [hs, h] at e
    simp only [neg_zero, zero_add, neg_add_cancel] at e
    exact sub_eq_zero.1 e
  by_cases ht0 : t = 0
  · rw [ht0, QuaternionAlgebra.coe_zero, zero_mul] at key
    have h1 := congrArg QuaternionAlgebra.re key
    simp at h1
    have hn1 : nZc14 x = 1 := by
      have : ((nZc14 x : ℤ) : ℚ) = 1 := by rw [← hn]; linarith
      exact_mod_cast this
    have ht' : 2 * x 0 + x 2 = 0 := by
      have : ((2 * x 0 + x 2 : ℤ) : ℚ) = 0 := by rw [← ht, ht0]
      exact_mod_cast this
    have hE := norm_trace_zeroc14 x ht'
    rw [hn1] at hE
    have h2 : x 2 = 0 := by nlinarith
    have h3 : x 3 = 0 := by nlinarith
    rw [h2, h3] at hE
    have h16 : 16 * x 1 ^ 2 = 8 := by linear_combination -hE
    generalize x 1 ^ 2 = s1 at h16
    omega
  · have hqr : embc14 x = ((t⁻¹ * (n - 1) : ℚ) : ℍ[ℚ, -2, -167]) := by
      rw [QuaternionAlgebra.coe_mul, ← key, ← mul_assoc, ← QuaternionAlgebra.coe_mul, inv_mul_cancel₀ ht0,
        QuaternionAlgebra.coe_one, one_mul]
    generalize (t⁻¹ * (n - 1) : ℚ) = r at hqr
    rw [hqr] at h
    have hre := congrArg QuaternionAlgebra.re h
    simp at hre
    nlinarith [sq_nonneg r]

/-- `16n = 4t² + 2B² + 668x₂² + 334x₃²`, with `B = 4x₁ + x₃`. -/
theorem norm_tracec14 (x : Fin 4 → ℤ) :
    16 * nZc14 x = 4 * (2 * x 0 + x 2) ^ 2 + 2 * (4 * x 1 + x 3) ^ 2 + 668 * x 2 ^ 2 + 334 * x 3 ^ 2 := by
  simp only [nZc14]
  ring

/-- **No element solves `q² − q + 2 = 0`.** -/
theorem no_omegac14 (x : Fin 4 → ℤ) (h : embc14 x * embc14 x + 2 = embc14 x) : False := by
  have hs := embc14_square x
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = ((2 * x 0 + x 2 : ℤ) : ℚ) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℚ, n = ((nZc14 x : ℤ) : ℚ) := ⟨_, rfl⟩
  rw [← ht, ← hn] at hs
  have key : ((1 - t : ℚ) : ℍ[ℚ, -2, -167]) * embc14 x = ((2 - n : ℚ) : ℍ[ℚ, -2, -167]) := by
    have e : ((1 - t : ℚ) : ℍ[ℚ, -2, -167]) * embc14 x - ((2 - n : ℚ) : ℍ[ℚ, -2, -167]) =
        (embc14 x * embc14 x - (t : ℍ[ℚ, -2, -167]) * embc14 x + (n : ℍ[ℚ, -2, -167])) - (embc14 x * embc14 x + 2 - embc14 x) := by
      push_cast; noncomm_ring
    rw [hs, h] at e
    simp only [sub_self] at e
    exact sub_eq_zero.1 e
  by_cases ht1 : t = 1
  · rw [ht1, sub_self, QuaternionAlgebra.coe_zero, zero_mul] at key
    have h1 := congrArg QuaternionAlgebra.re key
    simp at h1
    have hn2 : nZc14 x = 2 := by
      have : ((nZc14 x : ℤ) : ℚ) = 2 := by rw [← hn]; linarith
      exact_mod_cast this
    have ht' : 2 * x 0 + x 2 = 1 := by
      have : ((2 * x 0 + x 2 : ℤ) : ℚ) = 1 := by rw [← ht, ht1]
      exact_mod_cast this
    have hE := norm_tracec14 x
    rw [hn2, ht'] at hE
    have key : x 2 ^ 2 = 0 ∧ x 3 ^ 2 = 0 := by
      have hE' := hE
      have ha := sq_nonneg (x 2)
      have hc := sq_nonneg (x 3)
      have hb := sq_nonneg (4 * x 1 + x 3)
      generalize (4 * x 1 + x 3) ^ 2 = b at hE' hb
      generalize x 2 ^ 2 = a at hE' ha ⊢
      generalize x 3 ^ 2 = c at hE' hc ⊢
      omega
    have h2 : x 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 key.1
    have h3 : x 3 = 0 := pow_eq_zero_iff two_ne_zero |>.1 key.2
    rw [h2, h3] at hE
    have h16 : 32 * x 1 ^ 2 = 28 := by linear_combination -hE
    generalize x 1 ^ 2 = s1 at h16
    omega
  · have hne : (1 - t : ℚ) ≠ 0 := sub_ne_zero.2 (Ne.symm ht1)
    have hqr : embc14 x = (((1 - t)⁻¹ * (2 - n) : ℚ) : ℍ[ℚ, -2, -167]) := by
      rw [QuaternionAlgebra.coe_mul, ← key, ← mul_assoc, ← QuaternionAlgebra.coe_mul, inv_mul_cancel₀ hne,
        QuaternionAlgebra.coe_one, one_mul]
    generalize ((1 - t)⁻¹ * (2 - n) : ℚ) = r at hqr
    rw [hqr] at h
    have hre := congrArg QuaternionAlgebra.re h
    simp at hre
    nlinarith [sq_nonneg (r - 1 / 2)]

/-! ## The curve -/

section curve

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ 167]

theorem natCast_nec14 (n : ℕ) (h : ¬ 167 ∣ n) : (n : κ) ≠ 0 := fun e => h ((CharP.cast_eq_zero_iff κ 167 n).1 e)

/-- No endomorphism of norm 2 of `Oc14` is twice another. -/
theorem not_doublec14 {X : WeierstrassCurve κ} {θ : ↥(rationalEndSubring κ X) →+* ℍ[ℚ, -2, -167]} (hr : Set.range θ = (Oc14 : Set ℍ[ℚ, -2, -167]))
    {u h : ↥(rationalEndSubring κ X)} (hu : nrd (θ u) = 2) : u ≠ 2 * h := by
  rintro rfl
  have hm : θ h ∈ Oc14 := by rw [← SetLike.mem_coe, ← hr]; exact ⟨h, rfl⟩
  obtain ⟨z, hz⟩ := mem_Oc14.1 hm
  have n2 : nrd (2 : ℍ[ℚ, -2, -167]) = 4 := by
    simp [nrd, QuaternionAlgebra.re_ofNat]
    norm_num
  rw [map_mul, map_ofNat, RH.CdBalance.nrd_mul, n2, ← hz, nrd_embc14] at hu
  have : (4 * nZc14 z : ℤ) = 2 := by
    have : ((4 * nZc14 z : ℤ) : ℚ) = ((2 : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  omega

/-- An endomorphism that kills the points of order 2 is twice an endomorphism. -/
theorem double_of_killsc14 {X : WeierstrassCurve κ} [X.IsElliptic] (g : ↥(rationalEndSubring κ X))
    (hk : ∀ P : (X.baseChange κ).toAffine.Point, 2 • P = 0 → (g : AddMonoid.End (X.baseChange κ).toAffine.Point) P = 0) : ∃ h, g = 2 * h := by
  let ψ : X.toAffine.Point →+ X.toAffine.Point := 2 • AddMonoidHom.id _
  have hψ : ψ ∈ rationalHomSet κ X X := by
    have h : ((2 : ℕ) : AddMonoid.End (X.baseChange κ).toAffine.Point) ∈ rationalEndSubring κ X := natCast_mem _ 2
    have h' := (mem_rationalEndSubring_iff_mem_rationalHomSet κ X _).1 h
    have e : (((2 : ℕ) : AddMonoid.End (X.baseChange κ).toAffine.Point) : (X.baseChange κ).toAffine.Point →+ (X.baseChange κ).toAffine.Point) = ψ :=
      AddMonoidHom.ext fun P => AddMonoid.End.natCast_apply 2 P
    exact e ▸ h'
  have h4 : ψ.comp ψ = 4 • AddMonoidHom.id _ := AddMonoidHom.ext fun P => smul_smul 2 2 P
  have hg : ((g : AddMonoid.End (X.baseChange κ).toAffine.Point) : X.toAffine.Point →+ X.toAffine.Point) ∈ rationalHomSet κ X X :=
    (mem_rationalEndSubring_iff_mem_rationalHomSet κ X _).1 g.2
  obtain ⟨ρ, hρ, hρe⟩ := HeckeMatch.exists_comp_eq_of_dualPair_vendored 167 ψ hψ ψ hψ 4 (by norm_num) h4 h4 _ hg (fun P hP => hk P hP)
  refine ⟨⟨ρ, (mem_rationalEndSubring_iff_mem_rationalHomSet κ X ρ).2 hρ⟩, RH.OggShtuka.end_ext X fun P => ?_⟩
  have e := DFunLike.congr_fun hρe P
  refine e.trans ?_
  refine (map_nsmul ρ 2 P).trans ?_
  exact (RH.OggShtuka.end_natCast_apply X 2 (ρ P)).symm

/-- **The loop `√−2` kills exactly two points.** -/
theorem sqrt_card_kerc14 {X : WeierstrassCurve κ} [X.IsElliptic] {θ : ↥(rationalEndSubring κ X) →+* ℍ[ℚ, -2, -167]}
    (hr : Set.range θ = (Oc14 : Set ℍ[ℚ, -2, -167])) {f : ↥(rationalEndSubring κ X)} (hf : nrd (θ f) = 2) (hsq : f * f = -2) :
    Nat.card (f : AddMonoid.End (X.baseChange κ).toAffine.Point).ker = 2 := by
  let F : AddMonoid.End (X.baseChange κ).toAffine.Point := f
  have hFF : ∀ P, F (F P) = -(2 • P) := fun P => by
    have e := congrArg (fun w : ↥(rationalEndSubring κ X) => (w : AddMonoid.End (X.baseChange κ).toAffine.Point) P) hsq
    have e2 : ((-2 : ↥(rationalEndSubring κ X)) : AddMonoid.End (X.baseChange κ).toAffine.Point) P = -(2 • P) := by
      rw [show ((-2 : ↥(rationalEndSubring κ X)) : AddMonoid.End (X.baseChange κ).toAffine.Point) =
        -((2 : ↥(rationalEndSubring κ X)) : AddMonoid.End (X.baseChange κ).toAffine.Point) by push_cast; rfl]
      show -(((2 : ↥(rationalEndSubring κ X)) : AddMonoid.End (X.baseChange κ).toAffine.Point) P) = _
      exact congrArg Neg.neg (RH.OggShtuka.end_natCast_apply X 2 P)
    exact e.trans e2
  let T : AddSubgroup (X.baseChange κ).toAffine.Point := (nsmulAddMonoidHom (α := (X.baseChange κ).toAffine.Point) 2).ker
  have memT : ∀ P, P ∈ T ↔ 2 • P = 0 := fun P => by simp [T]
  have hT4 : Nat.card T = 4 := by
    have h := WeierstrassCurve.card_torsionBy_eq_sq_of_isAlgClosed X (n := 2) (natCast_nec14 2 (by norm_num))
      (by exact_mod_cast natCast_nec14 (κ := κ) 2 (by norm_num))
    have h' : Nat.card {P : X.toAffine.Point // 2 • P = 0} = 4 := by
      refine (Nat.card_congr (Equiv.subtypeEquivRight fun P => ?_)).trans h
      show 2 • P = 0 ↔ ((2 : ℕ) : ℤ) • P = 0
      rw [natCast_zsmul]
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun P => memT P)).trans h'
  have hKT : F.ker ≤ T := fun P hP => by
    have hP' : F P = 0 := hP
    rw [memT]
    have := hFF P
    rw [hP', map_zero] at this
    exact neg_eq_zero.1 this.symm
  have hdvd : Nat.card F.ker ∣ 4 := hT4 ▸ AddSubgroup.card_dvd_of_le hKT
  have hfin : Finite T := Nat.finite_of_card_ne_zero (by rw [hT4]; norm_num)
  have n1 : Nat.card F.ker ≠ 1 := fun h1 => by
    have hsub : ∀ Q : F.ker, Q = 0 := fun Q => (Nat.card_eq_one_iff_unique.1 h1).1.elim Q 0
    have hTK : T ≤ F.ker := fun P hP => by
      have hFP : F P ∈ F.ker := by
        show F (F P) = 0
        rw [hFF, (memT P).1 hP, neg_zero]
      have h0 : F P = 0 := congrArg Subtype.val (hsub ⟨F P, hFP⟩)
      exact h0
    have := AddSubgroup.card_dvd_of_le hTK
    rw [hT4, h1] at this
    norm_num at this
  have n4 : Nat.card F.ker ≠ 4 := fun h4 => by
    have hEq : F.ker = T := AddSubgroup.eq_of_le_of_card_ge hKT (by rw [h4, hT4])
    obtain ⟨w, hw⟩ := double_of_killsc14 f (fun P hP => by
      have : P ∈ F.ker := by rw [hEq]; exact (memT P).2 hP
      exact this)
    exact not_doublec14 hr hf hw
  have h4le := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases h : Nat.card F.ker <;> first | rfl | omega | (exfalso; norm_num at hdvd)

/-- **The quarter turn of `y² = x³ − x` is a rational endomorphism, and twice it is `−1`.** -/
theorem sch_iota_endc14 :
    ∃ ι : AddMonoid.End ((RH.OggShtuka.schCurve κ).baseChange κ).toAffine.Point,
      ι ∈ rationalEndSubring κ (RH.OggShtuka.schCurve κ) ∧ ∀ P, ι (ι P) = -P := by
  haveI : (RH.OggShtuka.schCurve κ).IsElliptic := RH.OggShtuka.schCurve_isElliptic (p := 167) (by norm_num)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : κ) two_pos
  obtain ⟨ι, hι⟩ := RH.OggShtuka.exists_sch_iota i hi
  have hform : ∀ (x y : κ) (hxy : (RH.OggShtuka.schCurve κ).toAffine.Nonsingular x y),
      ∃ h' : (RH.OggShtuka.schCurve κ).toAffine.Nonsingular ((-1) * x + 0) (i * y + 0 * x + 0), ι (.some x y hxy) = .some _ _ h' := by
    intro x y hxy
    obtain ⟨h', e⟩ := hι x y hxy
    have ex : -x = (-1) * x + 0 := by ring
    have ey : i * y = i * y + 0 * x + 0 := by ring
    refine ⟨ex ▸ ey ▸ h', e.trans (Affine.Point.some_congr ex ey _ _)⟩
  have hr := RH.OggShtuka.rational_of_formula (RH.OggShtuka.schCurve κ) (RH.OggShtuka.schCurve κ) ι.toAddMonoidHom (-1) 0 i 0 0 hform
  let ιE : AddMonoid.End ((RH.OggShtuka.schCurve κ).baseChange κ).toAffine.Point := ι.toAddMonoidHom
  refine ⟨ιE, (mem_rationalEndSubring_iff_mem_rationalHomSet κ _ ιE).2 hr, fun P => ?_⟩
  rcases P with _ | ⟨x, y, h⟩
  · show ι (ι 0) = -0
    rw [map_zero, map_zero, neg_zero]
  · obtain ⟨h1, e1⟩ := hι x y h
    obtain ⟨h2, e2⟩ := hι (-x) (i * y) h1
    show ι (ι (Affine.Point.some x y h : (RH.OggShtuka.schCurve κ).toAffine.Point)) =
      -(Affine.Point.some x y h : (RH.OggShtuka.schCurve κ).toAffine.Point)
    rw [e1, e2]
    exact (Affine.Point.some_congr (by ring) (show i * (i * y) = (RH.OggShtuka.schCurve κ).toAffine.negY x y by
      simp only [Affine.negY, RH.OggShtuka.schCurve]; linear_combination y * hi) _ _).trans (Affine.Point.neg_some h).symm

/-- **`j = 1728` is not the cell**: its quarter turn would be a square root of `−1` in `Oc14`. -/
theorem no_quarter_turnc14 {X : WeierstrassCurve κ} [X.IsElliptic] {θ : ↥(rationalEndSubring κ X) →+* ℍ[ℚ, -2, -167]}
    (hθ : Function.Injective θ) (hr : Set.range θ = (Oc14 : Set ℍ[ℚ, -2, -167])) (hj : X.j = 1728) : False := by
  have hsch : (RH.OggShtuka.schCurve κ).IsElliptic := RH.OggShtuka.schCurve_isElliptic (p := 167) (by norm_num)
  obtain ⟨μ, hμ, hμs⟩ := RH.OggShtuka.exists_rational_iso_of_j_eq X (RH.OggShtuka.schCurve κ) (hj.trans RH.RootTriangle.sch_j.symm)
  let μb : (X.baseChange κ).toAffine.Point ≃+ ((RH.OggShtuka.schCurve κ).baseChange κ).toAffine.Point := μ
  obtain ⟨ι, hιm, hιι⟩ := sch_iota_endc14 (κ := κ)
  let u : ↥(rationalEndSubring κ X) := ⟨RH.OggShtuka.conjEnd X _ μb ι, RH.OggShtuka.conj_mem_rationalEndSubring X _ μb hμ hμs hιm⟩
  have hu : u * u = -1 := RH.OggShtuka.end_ext X fun P => by
    show μb.symm (ι (μb (μb.symm (ι (μb P))))) = -P
    rw [AddEquiv.apply_symm_apply, hιι, map_neg, AddEquiv.symm_apply_apply]
  have hm : θ u ∈ Oc14 := by rw [← SetLike.mem_coe, ← hr]; exact ⟨u, rfl⟩
  obtain ⟨x, hx⟩ := mem_Oc14.1 hm
  apply no_sqrt_neg_onec14 x
  rw [hx, ← map_mul, hu, map_neg, map_one]

/-- **`j = −3375` is not the cell**: the tree's `ω` on the `−7` curve would be an element of `Oc14` with `q² − q + 2 = 0`. -/
theorem no_cm7_c14 {X : WeierstrassCurve κ} [X.IsElliptic] {θ : ↥(rationalEndSubring κ X) →+* ℍ[ℚ, -2, -167]}
    (hr : Set.range θ = (Oc14 : Set ℍ[ℚ, -2, -167])) (hj : X.j = -3375) : False := by
  have n2 : (2 : κ) ≠ 0 := by exact_mod_cast natCast_nec14 (κ := κ) 2 (by norm_num)
  have n7 : (7 : κ) ≠ 0 := by exact_mod_cast natCast_nec14 (κ := κ) 7 (by norm_num)
  have hc7 : (RH.OggShtuka.cm7 κ).IsElliptic := RH.OggShtuka.cm7_isElliptic (p := 167) (by norm_num) (by norm_num)
  obtain ⟨μ, hμ, hμs⟩ := RH.OggShtuka.exists_rational_iso_of_j_eq X (RH.OggShtuka.cm7 κ) (hj.trans (RH.OggShtuka.cm7_j n2 n7).symm)
  let μb : (X.baseChange κ).toAffine.Point ≃+ ((RH.OggShtuka.cm7 κ).baseChange κ).toAffine.Point := μ
  obtain ⟨ω, hωr, hω⟩ := RH.OggShtuka.exists_cm7_omega (κ := κ) n2
  let ωE : AddMonoid.End ((RH.OggShtuka.cm7 κ).baseChange κ).toAffine.Point := ω
  have hωE : ωE ∈ rationalEndSubring κ (RH.OggShtuka.cm7 κ) :=
    (mem_rationalEndSubring_iff_mem_rationalHomSet κ (RH.OggShtuka.cm7 κ) ωE).2 hωr
  let u : ↥(rationalEndSubring κ X) := ⟨RH.OggShtuka.conjEnd X _ μb ωE, RH.OggShtuka.conj_mem_rationalEndSubring X _ μb hμ hμs hωE⟩
  have hu : u * u + 2 = u := RH.OggShtuka.end_ext X fun P => by
    have e2 : ((2 : ↥(rationalEndSubring κ X)) : AddMonoid.End (X.baseChange κ).toAffine.Point) P = 2 • P := RH.OggShtuka.end_natCast_apply X 2 P
    show μb.symm (ωE (μb (μb.symm (ωE (μb P))))) + ((2 : ↥(rationalEndSubring κ X)) : AddMonoid.End (X.baseChange κ).toAffine.Point) P =
      μb.symm (ωE (μb P))
    rw [e2, AddEquiv.apply_symm_apply]
    apply μb.injective
    rw [map_add, AddEquiv.apply_symm_apply, map_nsmul, AddEquiv.apply_symm_apply]
    exact_mod_cast hω (μb P)
  have hm : θ u ∈ Oc14 := by rw [← SetLike.mem_coe, ← hr]; exact ⟨u, rfl⟩
  obtain ⟨x, hx⟩ := mem_Oc14.1 hm
  apply no_omegac14 x
  have h := congrArg θ hu
  rw [map_add, map_mul, map_ofNat, ← hx] at h
  exact h

/-- **Every supersingular curve in characteristic 167 with endomorphism ring `Oc14` has `j = 8000`.** -/
theorem cell_fourteen_j [Algebra (ZMod 167) κ] {X : WeierstrassCurve κ} [X.IsElliptic] (hss : ∀ P : X.toAffine.Point, 167 • P = 0 → P = 0)
    {θ : ↥(rationalEndSubring κ X) →+* ℍ[ℚ, -2, -167]} (hθ : Function.Injective θ)
    (hr : Set.range θ = (Oc14 : Set ℍ[ℚ, -2, -167])) : X.j = 8000 := by
  have n2 : (2 : κ) ≠ 0 := by exact_mod_cast natCast_nec14 (κ := κ) 2 (by norm_num)
  have n7 : (7 : κ) ≠ 0 := by exact_mod_cast natCast_nec14 (κ := κ) 7 (by norm_num)
  -- the loop `√−2`
  obtain ⟨f, hf⟩ : ∃ f, θ f = embc14 sqrtc14 := by
    have hm : embc14 sqrtc14 ∈ Set.range θ := by rw [hr]; exact mem_Oc14.2 ⟨_, rfl⟩
    exact hm
  have hf2 : nrd (θ f) = 2 := by rw [hf, nrd_sqrtc14]
  have hq : f * f = -2 := hθ (by
    rw [map_mul, hf, relationsc14.2.2.1, map_neg, map_ofNat])
  let g : ↥(rationalEndSubring κ X) := -f
  have hfg : f * g = 2 := by show f * -f = 2; rw [mul_neg, hq, neg_neg]
  have hgf : g * f = 2 := by show -f * f = 2; rw [neg_mul, hq, neg_neg]
  have c1 := sqrt_card_kerc14 hr hf2 hq
  have c2 : Nat.card (g : AddMonoid.End (X.baseChange κ).toAffine.Point).ker = 2 := by
    have e : (g : AddMonoid.End (X.baseChange κ).toAffine.Point).ker = (f : AddMonoid.End (X.baseChange κ).toAffine.Point).ker := by
      ext P
      show -((f : AddMonoid.End (X.baseChange κ).toAffine.Point) P) = 0 ↔ (f : AddMonoid.End (X.baseChange κ).toAffine.Point) P = 0
      exact neg_eq_zero
    rw [e, c1]
  have ap : ∀ {u v : ↥(rationalEndSubring κ X)}, u * v = 2 → ∀ P, (u : AddMonoid.End (X.baseChange κ).toAffine.Point) ((v : AddMonoid.End (X.baseChange κ).toAffine.Point) P) = 2 • P :=
    fun {u v} h P => (congrArg (fun w : ↥(rationalEndSubring κ X) => (w : AddMonoid.End (X.baseChange κ).toAffine.Point) P) h).trans (RH.OggShtuka.end_natCast_apply X 2 P)
  -- a model `y² = x³ + Ax² + Bx + C`
  let V : VariableChange κ := ⟨1, 0, -X.a₁ / 2, -X.a₃ / 2⟩
  have hV : V • X = nf (V • X).a₂ (V • X).a₄ (V • X).a₆ := by
    ext
    · rw [variableChange_a₁]; simp only [V, nf]; field_simp; ring
    · rfl
    · rw [variableChange_a₃]; simp only [V, nf]; field_simp; ring
    · rfl
    · rfl
  obtain ⟨A, B, C, hE⟩ : ∃ A B C, V • X = nf A B C := ⟨_, _, _, hV⟩
  have hEll : (nf A B C).IsElliptic := hE ▸ (inferInstance : (V • X).IsElliptic)
  have hj : X.j = (nf A B C).j := by
    rw [← variableChange_j X V]
    exact RH.HeckeMatchLevelOne.j_congr hE
  obtain ⟨e, he, he'⟩ := RH.OggShtuka.exists_rational_iso_of_j_eq X (nf A B C) hj
  let F : X.toAffine.Point →+ X.toAffine.Point := (f : AddMonoid.End (X.baseChange κ).toAffine.Point)
  let G : X.toAffine.Point →+ X.toAffine.Point := (g : AddMonoid.End (X.baseChange κ).toAffine.Point)
  have hF : F ∈ rationalHomSet κ X X := (mem_rationalEndSubring_iff_mem_rationalHomSet κ X _).1 f.2
  have hG : G ∈ rationalHomSet κ X X := (mem_rationalEndSubring_iff_mem_rationalHomSet κ X _).1 g.2
  let move : (X.toAffine.Point →+ X.toAffine.Point) → ((nf A B C).toAffine.Point →+ (nf A B C).toAffine.Point) :=
    fun u => e.toAddMonoidHom.comp (u.comp e.symm.toAddMonoidHom)
  have mr : ∀ u, u ∈ rationalHomSet κ X X → move u ∈ rationalHomSet κ (nf A B C) (nf A B C) := fun u hu =>
    comp_mem_rationalHomSet κ (nf A B C) X (nf A B C) (comp_mem_rationalHomSet κ (nf A B C) X X he' hu) he
  have mk : ∀ u : X.toAffine.Point →+ X.toAffine.Point, Nat.card (move u).ker = Nat.card u.ker := fun u =>
    Nat.card_congr (e.symm.toEquiv.subtypeEquiv fun P => by
      show e (u (e.symm P)) = 0 ↔ u (e.symm P) = 0
      exact ⟨fun h => e.injective (h.trans (map_zero e).symm), fun h => by rw [h, map_zero]⟩)
  have h1 : (move G).comp (move F) = 2 • AddMonoidHom.id _ := by
    ext P
    show e (G (e.symm (e (F (e.symm P))))) = 2 • P
    rw [AddEquiv.symm_apply_apply]
    exact (congrArg e (ap hgf (e.symm P))).trans ((map_nsmul e 2 (e.symm P)).trans (congrArg (fun Q => 2 • Q) (e.apply_symm_apply P)))
  have h2 : (move F).comp (move G) = 2 • AddMonoidHom.id _ := by
    ext P
    show e (F (e.symm (e (G (e.symm P))))) = 2 • P
    rw [AddEquiv.symm_apply_apply]
    exact (congrArg e (ap hfg (e.symm P))).trans ((map_nsmul e 2 (e.symm P)).trans (congrArg (fun Q => 2 • Q) (e.apply_symm_apply P)))
  obtain ⟨x, -, -, r, e1⟩ := loop_edge 167 (by norm_num) n2 A B C (move F) (move G) (mr F hF) (mr G hG) h1 h2 ((mk F).trans c1)
  rw [hj]
  rcases mul_eq_zero.1 e1 with h | h3
  · rcases mul_eq_zero.1 h with h1728 | h8000
    · exfalso
      exact no_quarter_turnc14 hθ hr (hj.trans (j_of_factor_1728 r h1728))
    · exact j_of_factor_8000 r h8000
  · exact (no_cm7_c14 hr (hj.trans (j_of_factor n2 r h3))).elim

/-- **The endomorphism ring of `cm8` in characteristic 167 is the `√−2` cell.** -/
theorem cm8_is_cell_fourteen [Algebra (ZMod 167) κ] [Algebra.IsAlgebraic (ZMod 167) κ] :
    ∃ (_ : (RH.OggShtuka.cm8 κ).IsElliptic) (θ : ↥(rationalEndSubring κ (RH.OggShtuka.cm8 κ)) →+* ℍ[ℚ, -2, -167]),
      (RH.OggShtuka.cm8 κ).j = 8000 ∧ Function.Injective θ ∧ Set.range θ = (Oc14 : Set ℍ[ℚ, -2, -167]) := by
  obtain ⟨X, hX, hss, θ, hθ, hr⟩ := RH.RootTriangle.deuring (κ := κ) 167 (-2) (-167) ramifiedc14 Oc14 maximalc14
  have hE : (RH.OggShtuka.cm8 κ).IsElliptic := RH.OggShtuka.cm8_isElliptic (p := 167) (by norm_num)
  have h2 : (2 : κ) ≠ 0 := RH.OggShtuka.two_ne_zero_of_charP (p := 167) (by norm_num)
  have hj8 : (RH.OggShtuka.cm8 κ).j = 8000 := RH.OggShtuka.cm8_j h2
  obtain ⟨μ, hμ, hμs⟩ := RH.OggShtuka.exists_rational_iso_of_j_eq X (RH.OggShtuka.cm8 κ) ((cell_fourteen_j hss hθ hr).trans hj8.symm)
  let μb : (X.baseChange κ).toAffine.Point ≃+ ((RH.OggShtuka.cm8 κ).baseChange κ).toAffine.Point := μ
  let Φ : ↥(rationalEndSubring κ (RH.OggShtuka.cm8 κ)) →+* ↥(rationalEndSubring κ X) :=
    { toFun := fun f => ⟨RH.OggShtuka.conjEnd X _ μb f, RH.OggShtuka.conj_mem_rationalEndSubring X _ μb hμ hμs f.2⟩
      map_one' := RH.OggShtuka.end_ext X fun P => μb.symm_apply_apply P
      map_zero' := RH.OggShtuka.end_ext X fun P => map_zero μb.symm
      map_add' := fun f g => RH.OggShtuka.end_ext X fun P => map_add μb.symm _ _
      map_mul' := fun f g => RH.OggShtuka.end_ext X fun P => by
        show μb.symm ((f : AddMonoid.End _) ((g : AddMonoid.End _) (μb P))) = μb.symm ((f : AddMonoid.End _) (μb (μb.symm ((g : AddMonoid.End _) (μb P)))))
        rw [AddEquiv.apply_symm_apply] }
  have hΦi : Function.Injective Φ := fun f g h => RH.OggShtuka.end_ext _ fun Q => by
    have := congrArg (fun w : ↥(rationalEndSubring κ X) => μb ((w : AddMonoid.End (X.baseChange κ).toAffine.Point) (μb.symm Q))) h
    have a : ∀ u : ↥(rationalEndSubring κ (RH.OggShtuka.cm8 κ)), μb ((Φ u : AddMonoid.End (X.baseChange κ).toAffine.Point) (μb.symm Q)) = (u : AddMonoid.End _) Q := fun u => by
      show μb (μb.symm ((u : AddMonoid.End _) (μb (μb.symm Q)))) = _
      rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact (a f).symm.trans (this.trans (a g))
  have hΦs : Function.Surjective Φ := fun w => by
    refine ⟨⟨RH.OggShtuka.conjEnd _ X μb.symm w, RH.OggShtuka.conj_mem_rationalEndSubring _ X μb.symm hμs hμ w.2⟩, RH.OggShtuka.end_ext X fun P => ?_⟩
    show μb.symm (μb ((w : AddMonoid.End _) (μb.symm (μb P)))) = _
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  refine ⟨hE, θ.comp Φ, hj8, hθ.comp hΦi, ?_⟩
  rw [← hr]
  show Set.range (θ ∘ Φ) = Set.range θ
  rw [Set.range_comp, hΦs.range_eq, Set.image_univ]

/-- The Frobenius `(x, y) ↦ (x¹⁹⁷, y¹⁹⁷)` of `cm8`, as a map of points. -/
def frob8c14 : (RH.OggShtuka.cm8 κ).toAffine.Point →+ (RH.OggShtuka.cm8 κ).toAffine.Point :=
  (pointAddEquivOfEq (cm8_map_frobenius (κ := κ) (p := 167))).toAddMonoidHom.comp
    (WeierstrassCurve.ratPointHom (frobenius κ 167) (W₀ := RH.OggShtuka.cm8 κ))

theorem frob8_memc14 [(RH.OggShtuka.cm8 κ).IsElliptic] :
    (frob8c14 : (RH.OggShtuka.cm8 κ).toAffine.Point →+ _) ∈ rationalEndSubring κ (RH.OggShtuka.cm8 κ) :=
  Subring.subset_closure (WeierstrassCurve.comp_mem_rationalHomSet κ _ _ _ (RH.OggShtuka.frob_mem_rationalHomSet 167 (RH.OggShtuka.cm8 κ))
    (RH.OggShtuka.pointAddEquivOfEq_rational (cm8_map_frobenius (κ := κ) (p := 167))).1)

/-- **The curve's Frobenius at 167 is `±π`** under every isomorphism of its endomorphism ring onto `Oc14`. -/
theorem frobenius_cell_fourteen_is_pi [(RH.OggShtuka.cm8 κ).IsElliptic] (θ : ↥(rationalEndSubring κ (RH.OggShtuka.cm8 κ)) →+* ℍ[ℚ, -2, -167])
    (hθ : Function.Injective θ) (hr : Set.range θ = (Oc14 : Set ℍ[ℚ, -2, -167])) :
    θ ⟨frob8c14, frob8_memc14⟩ = embc14 frobc14 ∨ θ ⟨frob8c14, frob8_memc14⟩ = -embc14 frobc14 := by
  obtain ⟨hμ, hμs⟩ := RH.OggShtuka.pointAddEquivOfEq_rational (cm8_map_frobenius (κ := κ) (p := 167))
  obtain ⟨s, -, hs3, -, hre, hn⟩ := RH.OggShtuka.frob_iso_char (p := 167) (by norm_num) ramifiedc14 (RH.OggShtuka.cm8 κ)
    (RH.OggShtuka.cm8_supersingular (p := 167) (by norm_num)) Oc14 maximalc14 θ hθ hr _ hμ hμs ⟨frob8c14, frob8_memc14⟩ rfl
  have hs : s = 0 := by
    by_contra h
    have := hs3 h
    norm_num at this
  subst hs
  have hm : θ ⟨frob8c14, frob8_memc14⟩ ∈ Oc14 := by rw [← SetLike.mem_coe, ← hr]; exact ⟨_, rfl⟩
  obtain ⟨x, hx⟩ := mem_Oc14.1 hm
  rw [← hx] at hre hn ⊢
  have ht : 2 * x 0 + x 2 = 0 := by
    rw [re_embc14] at hre
    have : ((2 * x 0 + x 2 : ℤ) : ℚ) = 0 := by simpa using hre
    exact_mod_cast this
  have hq : nZc14 x = 167 := by
    rw [nrd_embc14] at hn
    have : ((nZc14 x : ℤ) : ℚ) = 167 := by push_cast at hn ⊢; linarith
    exact_mod_cast this
  rcases unique_frobc14 x hq ht with rfl | rfl
  · exact Or.inl rfl
  · right
    ext <;> simp [embc14, frobc14]

/-- **`End(cm8) = Oc14`, its Frobenius is `±π`, and `π/√167` makes the electron's pass.** -/
theorem cm8_cell_fourteen_and_frobenius [Algebra (ZMod 167) κ] [Algebra.IsAlgebraic (ZMod 167) κ] :
    ∃ (_ : (RH.OggShtuka.cm8 κ).IsElliptic) (θ : ↥(rationalEndSubring κ (RH.OggShtuka.cm8 κ)) →+* ℍ[ℚ, -2, -167]),
      (RH.OggShtuka.cm8 κ).j = 8000 ∧ Function.Injective θ ∧ Set.range θ = (Oc14 : Set ℍ[ℚ, -2, -167]) ∧
      (θ ⟨frob8c14, frob8_memc14⟩ = embc14 frobc14 ∨ θ ⟨frob8c14, frob8_memc14⟩ = -embc14 frobc14) ∧
      frobMatc14 = RH.HalfTurns.crossM ∧ RH.LightVortex.MakesPass frobMatc14 (RH.LightVortex.roundTurn 428) := by
  obtain ⟨hE, θ, hj, hθ, hr⟩ := cm8_is_cell_fourteen (κ := κ)
  exact ⟨hE, θ, hj, hθ, hr, frobenius_cell_fourteen_is_pi θ hθ hr, frobeniusc14_is_crossM,
    the_pass_at_c14.2.2.2.2.2.2.2.2.2.2.2.2⟩

end curve

/-! ## It is cell 14 of the network -/

/-- The tree's coordinates of cell 14 (`RH.LevelTheta.Gz 14`) in the lattice. -/
def toCell14 (x : Fin 4 → ℤ) : Fin 4 → ℤ := ![-x 0, -x 1, x 3, -x 2]

/-- Back. -/
def fromCell14 (y : Fin 4 → ℤ) : Fin 4 → ℤ := ![-y 0, -y 1, -y 3, y 2]

theorem toCell14_fromCell14 (y : Fin 4 → ℤ) : toCell14 (fromCell14 y) = y := by
  funext i; fin_cases i <;> simp [toCell14, fromCell14]

theorem fromCell14_toCell14 (x : Fin 4 → ℤ) : fromCell14 (toCell14 x) = x := by
  funext i; fin_cases i <;> simp [toCell14, fromCell14]

/-- **This is cell 14 of the network at 167**: in the tree's coordinates the norm is `Gz 14`'s form, halved, and the trace is `trv 14`; and `jss 14 = 151 = 8000`. -/
theorem is_cell_fourteen (x : Fin 4 → ℤ) :
    nrd (embc14 (toCell14 x)) = ((RH.LevelTheta.qfZ 14 x : ℤ) : ℚ) / 2 ∧
    2 * (embc14 (toCell14 x)).re = ((RH.LevelTheta.trv 14 ⬝ᵥ x : ℤ) : ℚ) ∧
    (8000 : ZMod 167) = 151 := by
  have hG : RH.LevelTheta.Gz 14 = !![2, 0, 0, -1; 0, 4, 1, 0; 0, 1, 42, 0; -1, 0, 0, 84] := by decide
  have ht : RH.LevelTheta.trv 14 = ![-2, 0, 0, 1] := by decide
  refine ⟨?_, ?_, by decide⟩
  · rw [nrd_embc14, RH.LevelTheta.qfZ, hG]
    simp [toCell14, nZc14, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    ring
  · rw [re_embc14, ht]
    simp [toCell14, dotProduct, Fin.sum_univ_four]
    ring

end RH.PlaneSeven
