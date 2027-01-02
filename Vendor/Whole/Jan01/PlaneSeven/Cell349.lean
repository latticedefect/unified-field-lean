import Vendor.Whole.Jan01.PlaneSeven.Frobenius349
import Vendor.Whole.Jan01.PlaneSeven.Cell197
import Vendor.Whole.Dec31.RootTriangle.NodeSymmetry

/-!
# The endomorphism ring of `cm8` in characteristic 349 is the `√−2` cell `O349`

Tom, 2027-01-01: "prove it at 349 for the tau".

`Cell197.lean` at 349, with one step changed. At 349 the curve `j = 1728` is ordinary, as at 197 (`349 ≡ 1 mod 4`), but the curve `j = −3375` is supersingular
(`349 ≡ 6 mod 7`, `−7` not a square), so it is ruled out by its multiplication by `(1 + √−7)/2` instead of by a point of order 349.

**Used by name.** As in `Cell197`, with `RH.OggShtuka.exists_cm7_omega` (the tree's `ω` on `y² = x³ − 35x − 98`, `ω² − ω + 2 = 0`) and `RH.RootTriangle.sch_j`.

**Proved here**, no hypothesis.
* `norm_trace349`: `16n = 4t² + 2B² + 1396x₂² + 698x₃²` on `O349`, with `t` the trace and `B = 4x₁ + 2x₂ + 3x₃`. `emb349_square`: every element solves `q² − tq + n = 0`.
* **`no_omega349`**: no element of `O349` solves `q² − q + 2 = 0`: it would be rational, or of trace 1 and norm 2, and `14 = B² + 698x₂² + 349x₃²` has no solution.
* `no_cm7_349`: so a curve with `j = −3375` does not have `O349` for its ring: the tree's `ω` would go into it.
* **`cell349_j`**: every supersingular curve in characteristic 349 with endomorphism ring `O349` has `j = 8000`.
* **`cm8_is_cell349`**: the endomorphism ring of `y² = x³ + 4x² + 2x` in characteristic 349 is carried by an isomorphism of rings onto `O349`.
* `unique_frob349`: `±π` are the only elements of norm 349 and trace 0. **`frobenius349_is_pi`**: under every such isomorphism the curve's Frobenius is `±π`.
* **`cm8_cell_and_frobenius349`**: with the cell's half-turn `π/√349 = crossM`, which makes the electron's pass.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneSeven

open QuaternionAlgebra WeierstrassCurve
open scoped Quaternion

/-! ## The norm of the cell -/

/-- The norm form of `O349`. -/
def nZ349 (x : Fin 4 → ℤ) : ℤ :=
  x 0 ^ 2 + x 0 * x 2 + x 0 * x 3 + 2 * x 1 ^ 2 + 2 * x 1 * x 2 + 3 * x 1 * x 3 + 88 * x 2 ^ 2 + 2 * x 2 * x 3 + 45 * x 3 ^ 2

theorem nrd_emb349 (x : Fin 4 → ℤ) : nrd (emb349 x) = (nZ349 x : ℚ) := by
  simp only [nrd, emb349, nZ349]
  push_cast
  ring

theorem re_emb349 (x : Fin 4 → ℤ) : (emb349 x).re = ((2 * x 0 + x 2 + x 3 : ℤ) : ℚ) / 2 := by
  simp [emb349]
  ring

theorem nrd_sqrt349 : nrd (emb349 sqrt349) = 2 := by
  rw [nrd_emb349]
  simp [nZ349, sqrt349]

/-- **The Frobenius of the cell is unique up to sign**: norm 349 and trace 0 is `±π`. -/
theorem unique_frob349 (x : Fin 4 → ℤ) (hn : nZ349 x = 349) (ht : 2 * x 0 + x 2 + x 3 = 0) : x = frob349 ∨ x = -frob349 := by
  have hE : (4 * x 1 + 2 * x 2 + 3 * x 3) ^ 2 + 698 * x 2 ^ 2 + 349 * x 3 ^ 2 = 2792 := by
    simp only [nZ349] at hn
    linear_combination 8 * hn - 2 * (2 * x 0 + x 2 + x 3) * ht
  have hB : (349 : ℤ) ∣ (4 * x 1 + 2 * x 2 + 3 * x 3) ^ 2 :=
    ⟨8 - 2 * x 2 ^ 2 - x 3 ^ 2, by linarith⟩
  have hB1 : (349 : ℤ) ∣ 4 * x 1 + 2 * x 2 + 3 * x 3 := by
    rw [sq] at hB
    rcases (Int.prime_iff_natAbs_prime.2 (by norm_num : Nat.Prime (349 : ℤ).natAbs)).dvd_or_dvd hB with h | h <;> exact h
  have hb1 : 4 * x 1 + 2 * x 2 + 3 * x 3 ≤ 52 := by nlinarith
  have hb2 : -52 ≤ 4 * x 1 + 2 * x 2 + 3 * x 3 := by nlinarith
  have hB0 : 4 * x 1 + 2 * x 2 + 3 * x 3 = 0 := by omega
  rw [hB0] at hE
  have h2 : x 2 ≤ 2 := by nlinarith
  have h2' : -2 ≤ x 2 := by nlinarith
  have h3 : x 3 ≤ 2 := by nlinarith
  have h3' : -2 ≤ x 3 := by nlinarith
  have e2 := x 2
  interval_cases hx2 : x 2 <;> interval_cases hx3 : x 3 <;> (try omega)
  · right
    funext i
    fin_cases i <;> simp [frob349] <;> omega
  · left
    funext i
    fin_cases i <;> simp [frob349] <;> omega

/-- `16n = 4t² + 2B² + 1396x₂² + 698x₃²`. -/
theorem norm_trace349 (x : Fin 4 → ℤ) :
    16 * nZ349 x = 4 * (2 * x 0 + x 2 + x 3) ^ 2 + 2 * (4 * x 1 + 2 * x 2 + 3 * x 3) ^ 2 + 1396 * x 2 ^ 2 + 698 * x 3 ^ 2 := by
  simp only [nZ349]
  ring

/-- **Every element solves `q² − tq + n = 0`.** -/
theorem emb349_square (x : Fin 4 → ℤ) :
    emb349 x * emb349 x - (((2 * x 0 + x 2 + x 3 : ℤ) : ℚ) : ℍ[ℚ, -2, -349]) * emb349 x + ((nZ349 x : ℤ) : ℚ) = 0 := by
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = ((2 * x 0 + x 2 + x 3 : ℤ) : ℚ) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℚ, n = ((nZ349 x : ℤ) : ℚ) := ⟨_, rfl⟩
  rw [← ht, ← hn]
  simp only [nZ349] at hn
  push_cast at ht hn
  ext <;> simp [emb349] <;> rw [ht] <;> (try rw [hn]) <;> ring

/-- **No element of `O349` solves `q² − q + 2 = 0`.** -/
theorem no_omega349 (x : Fin 4 → ℤ) (h : emb349 x * emb349 x + 2 = emb349 x) : False := by
  have hs := emb349_square x
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = ((2 * x 0 + x 2 + x 3 : ℤ) : ℚ) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℚ, n = ((nZ349 x : ℤ) : ℚ) := ⟨_, rfl⟩
  rw [← ht, ← hn] at hs
  have key : ((1 - t : ℚ) : ℍ[ℚ, -2, -349]) * emb349 x = ((2 - n : ℚ) : ℍ[ℚ, -2, -349]) := by
    have e : ((1 - t : ℚ) : ℍ[ℚ, -2, -349]) * emb349 x - ((2 - n : ℚ) : ℍ[ℚ, -2, -349]) =
        (emb349 x * emb349 x - (t : ℍ[ℚ, -2, -349]) * emb349 x + (n : ℍ[ℚ, -2, -349])) - (emb349 x * emb349 x + 2 - emb349 x) := by
      push_cast; noncomm_ring
    rw [hs, h] at e
    simp only [sub_self] at e
    exact sub_eq_zero.1 e
  by_cases ht1 : t = 1
  · rw [ht1, sub_self, QuaternionAlgebra.coe_zero, zero_mul] at key
    have h1 := congrArg QuaternionAlgebra.re key
    simp at h1
    have hn2 : nZ349 x = 2 := by
      have : ((nZ349 x : ℤ) : ℚ) = 2 := by rw [← hn]; linarith
      exact_mod_cast this
    have ht' : 2 * x 0 + x 2 + x 3 = 1 := by
      have : ((2 * x 0 + x 2 + x 3 : ℤ) : ℚ) = 1 := by rw [← ht, ht1]
      exact_mod_cast this
    have hE := norm_trace349 x
    rw [hn2, ht'] at hE
    have key : x 2 ^ 2 = 0 ∧ x 3 ^ 2 = 0 := by
      have hE' := hE
      have ha := sq_nonneg (x 2)
      have hc := sq_nonneg (x 3)
      have hb := sq_nonneg (4 * x 1 + 2 * x 2 + 3 * x 3)
      generalize (4 * x 1 + 2 * x 2 + 3 * x 3) ^ 2 = b at hE' hb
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
    have hqr : emb349 x = (((1 - t)⁻¹ * (2 - n) : ℚ) : ℍ[ℚ, -2, -349]) := by
      rw [QuaternionAlgebra.coe_mul, ← key, ← mul_assoc, ← QuaternionAlgebra.coe_mul, inv_mul_cancel₀ hne,
        QuaternionAlgebra.coe_one, one_mul]
    generalize ((1 - t)⁻¹ * (2 - n) : ℚ) = r at hqr
    rw [hqr] at h
    have hre := congrArg QuaternionAlgebra.re h
    simp at hre
    nlinarith [sq_nonneg (r - 1 / 2)]

/-! ## The curve -/

section curve

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ 349]

theorem natCast_ne349 (n : ℕ) (h : ¬ 349 ∣ n) : (n : κ) ≠ 0 := fun e => h ((CharP.cast_eq_zero_iff κ 349 n).1 e)

/-- No endomorphism of norm 2 of `O349` is twice another. -/
theorem not_double349 {X : WeierstrassCurve κ} {θ : ↥(rationalEndSubring κ X) →+* ℍ[ℚ, -2, -349]} (hr : Set.range θ = (O349 : Set ℍ[ℚ, -2, -349]))
    {u h : ↥(rationalEndSubring κ X)} (hu : nrd (θ u) = 2) : u ≠ 2 * h := by
  rintro rfl
  have hm : θ h ∈ O349 := by rw [← SetLike.mem_coe, ← hr]; exact ⟨h, rfl⟩
  obtain ⟨z, hz⟩ := mem_O349.1 hm
  have n2 : nrd (2 : ℍ[ℚ, -2, -349]) = 4 := by
    simp [nrd, QuaternionAlgebra.re_ofNat]
    norm_num
  rw [map_mul, map_ofNat, RH.CdBalance.nrd_mul, n2, ← hz, nrd_emb349] at hu
  have : (4 * nZ349 z : ℤ) = 2 := by
    have : ((4 * nZ349 z : ℤ) : ℚ) = ((2 : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  omega

/-- An endomorphism that kills the points of order 2 is twice an endomorphism. -/
theorem double_of_kills349 {X : WeierstrassCurve κ} [X.IsElliptic] (g : ↥(rationalEndSubring κ X))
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
  obtain ⟨ρ, hρ, hρe⟩ := HeckeMatch.exists_comp_eq_of_dualPair_vendored 349 ψ hψ ψ hψ 4 (by norm_num) h4 h4 _ hg (fun P hP => hk P hP)
  refine ⟨⟨ρ, (mem_rationalEndSubring_iff_mem_rationalHomSet κ X ρ).2 hρ⟩, RH.OggShtuka.end_ext X fun P => ?_⟩
  have e := DFunLike.congr_fun hρe P
  refine e.trans ?_
  refine (map_nsmul ρ 2 P).trans ?_
  exact (RH.OggShtuka.end_natCast_apply X 2 (ρ P)).symm

/-- **The loop `√−2` kills exactly two points.** -/
theorem sqrt_card_ker349 {X : WeierstrassCurve κ} [X.IsElliptic] {θ : ↥(rationalEndSubring κ X) →+* ℍ[ℚ, -2, -349]}
    (hr : Set.range θ = (O349 : Set ℍ[ℚ, -2, -349])) {f : ↥(rationalEndSubring κ X)} (hf : nrd (θ f) = 2) (hsq : f * f = -2) :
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
    have h := WeierstrassCurve.card_torsionBy_eq_sq_of_isAlgClosed X (n := 2) (natCast_ne349 2 (by norm_num))
      (by exact_mod_cast natCast_ne349 (κ := κ) 2 (by norm_num))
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
    obtain ⟨w, hw⟩ := double_of_kills349 f (fun P hP => by
      have : P ∈ F.ker := by rw [hEq]; exact (memT P).2 hP
      exact this)
    exact not_double349 hr hf hw
  have h4le := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases h : Nat.card F.ker <;> first | rfl | omega | (exfalso; norm_num at hdvd)

/-- **`j = −3375` is not the cell**: the tree's `ω` on the `−7` curve would be an element of `O349` with `q² − q + 2 = 0`. -/
theorem no_cm7_349 {X : WeierstrassCurve κ} [X.IsElliptic] {θ : ↥(rationalEndSubring κ X) →+* ℍ[ℚ, -2, -349]}
    (hr : Set.range θ = (O349 : Set ℍ[ℚ, -2, -349])) (hj : X.j = -3375) : False := by
  have n2 : (2 : κ) ≠ 0 := by exact_mod_cast natCast_ne349 (κ := κ) 2 (by norm_num)
  have n7 : (7 : κ) ≠ 0 := by exact_mod_cast natCast_ne349 (κ := κ) 7 (by norm_num)
  have hc7 : (RH.OggShtuka.cm7 κ).IsElliptic := RH.OggShtuka.cm7_isElliptic (p := 349) (by norm_num) (by norm_num)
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
  have hm : θ u ∈ O349 := by rw [← SetLike.mem_coe, ← hr]; exact ⟨u, rfl⟩
  obtain ⟨x, hx⟩ := mem_O349.1 hm
  apply no_omega349 x
  have h := congrArg θ hu
  rw [map_add, map_mul, map_ofNat, ← hx] at h
  exact h

/-- **Every supersingular curve in characteristic 349 with endomorphism ring `O349` has `j = 8000`.** -/
theorem cell349_j [Algebra (ZMod 349) κ] {X : WeierstrassCurve κ} [X.IsElliptic] (hss : ∀ P : X.toAffine.Point, 349 • P = 0 → P = 0)
    {θ : ↥(rationalEndSubring κ X) →+* ℍ[ℚ, -2, -349]} (hθ : Function.Injective θ)
    (hr : Set.range θ = (O349 : Set ℍ[ℚ, -2, -349])) : X.j = 8000 := by
  have n2 : (2 : κ) ≠ 0 := by exact_mod_cast natCast_ne349 (κ := κ) 2 (by norm_num)
  have n7 : (7 : κ) ≠ 0 := by exact_mod_cast natCast_ne349 (κ := κ) 7 (by norm_num)
  -- the loop `√−2`
  obtain ⟨f, hf⟩ : ∃ f, θ f = emb349 sqrt349 := by
    have hm : emb349 sqrt349 ∈ Set.range θ := by rw [hr]; exact mem_O349.2 ⟨_, rfl⟩
    exact hm
  have hf2 : nrd (θ f) = 2 := by rw [hf, nrd_sqrt349]
  have hq : f * f = -2 := hθ (by
    rw [map_mul, hf, relations349.2.2.1, map_neg, map_ofNat])
  let g : ↥(rationalEndSubring κ X) := -f
  have hfg : f * g = 2 := by show f * -f = 2; rw [mul_neg, hq, neg_neg]
  have hgf : g * f = 2 := by show -f * f = 2; rw [neg_mul, hq, neg_neg]
  have c1 := sqrt_card_ker349 hr hf2 hq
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
  obtain ⟨x, -, -, r, e1⟩ := loop_edge 349 (by norm_num) n2 A B C (move F) (move G) (mr F hF) (mr G hG) h1 h2 ((mk F).trans c1)
  rw [hj]
  rcases mul_eq_zero.1 e1 with h | h3
  · rcases mul_eq_zero.1 h with h1728 | h8000
    · exfalso
      have hsch : (RH.OggShtuka.schCurve κ).IsElliptic := RH.OggShtuka.schCurve_isElliptic (p := 349) (by norm_num)
      obtain ⟨T, hT, hT349⟩ := RH.OggShtuka.ordinary_of_j_eq X (RH.OggShtuka.schCurve κ)
        (hj.trans ((j_of_factor_1728 r h1728).trans RH.RootTriangle.sch_j.symm))
        (RH.OggShtuka.schCurve_ordinary (p := 349) (by norm_num) κ)
      exact hT (hss T hT349)
    · exact j_of_factor_8000 r h8000
  · exact (no_cm7_349 hr (hj.trans (j_of_factor n2 r h3))).elim

/-- **The endomorphism ring of `cm8` in characteristic 349 is the `√−2` cell.** -/
theorem cm8_is_cell349 [Algebra (ZMod 349) κ] [Algebra.IsAlgebraic (ZMod 349) κ] :
    ∃ (_ : (RH.OggShtuka.cm8 κ).IsElliptic) (θ : ↥(rationalEndSubring κ (RH.OggShtuka.cm8 κ)) →+* ℍ[ℚ, -2, -349]),
      (RH.OggShtuka.cm8 κ).j = 8000 ∧ Function.Injective θ ∧ Set.range θ = (O349 : Set ℍ[ℚ, -2, -349]) := by
  obtain ⟨X, hX, hss, θ, hθ, hr⟩ := RH.RootTriangle.deuring (κ := κ) 349 (-2) (-349) ramified349 O349 maximal349
  have hE : (RH.OggShtuka.cm8 κ).IsElliptic := RH.OggShtuka.cm8_isElliptic (p := 349) (by norm_num)
  have h2 : (2 : κ) ≠ 0 := RH.OggShtuka.two_ne_zero_of_charP (p := 349) (by norm_num)
  have hj8 : (RH.OggShtuka.cm8 κ).j = 8000 := RH.OggShtuka.cm8_j h2
  obtain ⟨μ, hμ, hμs⟩ := RH.OggShtuka.exists_rational_iso_of_j_eq X (RH.OggShtuka.cm8 κ) ((cell349_j hss hθ hr).trans hj8.symm)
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
def frob8349 : (RH.OggShtuka.cm8 κ).toAffine.Point →+ (RH.OggShtuka.cm8 κ).toAffine.Point :=
  (pointAddEquivOfEq (cm8_map_frobenius (κ := κ) (p := 349))).toAddMonoidHom.comp
    (WeierstrassCurve.ratPointHom (frobenius κ 349) (W₀ := RH.OggShtuka.cm8 κ))

theorem frob8_mem349 [(RH.OggShtuka.cm8 κ).IsElliptic] :
    (frob8349 : (RH.OggShtuka.cm8 κ).toAffine.Point →+ _) ∈ rationalEndSubring κ (RH.OggShtuka.cm8 κ) :=
  Subring.subset_closure (WeierstrassCurve.comp_mem_rationalHomSet κ _ _ _ (RH.OggShtuka.frob_mem_rationalHomSet 349 (RH.OggShtuka.cm8 κ))
    (RH.OggShtuka.pointAddEquivOfEq_rational (cm8_map_frobenius (κ := κ) (p := 349))).1)

/-- **The curve's Frobenius at 349 is `±π`** under every isomorphism of its endomorphism ring onto `O349`. -/
theorem frobenius349_is_pi [(RH.OggShtuka.cm8 κ).IsElliptic] (θ : ↥(rationalEndSubring κ (RH.OggShtuka.cm8 κ)) →+* ℍ[ℚ, -2, -349])
    (hθ : Function.Injective θ) (hr : Set.range θ = (O349 : Set ℍ[ℚ, -2, -349])) :
    θ ⟨frob8349, frob8_mem349⟩ = emb349 frob349 ∨ θ ⟨frob8349, frob8_mem349⟩ = -emb349 frob349 := by
  obtain ⟨hμ, hμs⟩ := RH.OggShtuka.pointAddEquivOfEq_rational (cm8_map_frobenius (κ := κ) (p := 349))
  obtain ⟨s, -, hs3, -, hre, hn⟩ := RH.OggShtuka.frob_iso_char (p := 349) (by norm_num) ramified349 (RH.OggShtuka.cm8 κ)
    (RH.OggShtuka.cm8_supersingular (p := 349) (by norm_num)) O349 maximal349 θ hθ hr _ hμ hμs ⟨frob8349, frob8_mem349⟩ rfl
  have hs : s = 0 := by
    by_contra h
    have := hs3 h
    norm_num at this
  subst hs
  have hm : θ ⟨frob8349, frob8_mem349⟩ ∈ O349 := by rw [← SetLike.mem_coe, ← hr]; exact ⟨_, rfl⟩
  obtain ⟨x, hx⟩ := mem_O349.1 hm
  rw [← hx] at hre hn ⊢
  have ht : 2 * x 0 + x 2 + x 3 = 0 := by
    rw [re_emb349] at hre
    have : ((2 * x 0 + x 2 + x 3 : ℤ) : ℚ) = 0 := by simpa using hre
    exact_mod_cast this
  have hq : nZ349 x = 349 := by
    rw [nrd_emb349] at hn
    have : ((nZ349 x : ℤ) : ℚ) = 349 := by push_cast at hn ⊢; linarith
    exact_mod_cast this
  rcases unique_frob349 x hq ht with rfl | rfl
  · exact Or.inl rfl
  · right
    ext <;> simp [emb349, frob349]

/-- **`End(cm8) = O349`, its Frobenius is `±π`, and `π/√349` makes the electron's pass.** -/
theorem cm8_cell_and_frobenius349 [Algebra (ZMod 349) κ] [Algebra.IsAlgebraic (ZMod 349) κ] :
    ∃ (_ : (RH.OggShtuka.cm8 κ).IsElliptic) (θ : ↥(rationalEndSubring κ (RH.OggShtuka.cm8 κ)) →+* ℍ[ℚ, -2, -349]),
      (RH.OggShtuka.cm8 κ).j = 8000 ∧ Function.Injective θ ∧ Set.range θ = (O349 : Set ℍ[ℚ, -2, -349]) ∧
      (θ ⟨frob8349, frob8_mem349⟩ = emb349 frob349 ∨ θ ⟨frob8349, frob8_mem349⟩ = -emb349 frob349) ∧
      frobMat349 = RH.HalfTurns.crossM ∧ RH.LightVortex.MakesPass frobMat349 (RH.LightVortex.roundTurn 428) := by
  obtain ⟨hE, θ, hj, hθ, hr⟩ := cm8_is_cell349 (κ := κ)
  exact ⟨hE, θ, hj, hθ, hr, frobenius349_is_pi θ hθ hr, frobenius349_is_crossM,
    the_pass_at_349.2.2.2.2.2.2.2.2.2.2.2.2⟩

end curve

end RH.PlaneSeven
