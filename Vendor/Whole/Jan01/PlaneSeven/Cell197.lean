import Vendor.Whole.Jan01.PlaneSeven.Frobenius197
import Vendor.Whole.Jan01.PlaneSeven.CellCurve
import Vendor.Whole.Dec28.SqrtNegSeven.Cm7Split

/-!
# The endomorphism ring of `cm8` in characteristic 197 is the `√−2` cell `O197`

Tom, 2027-01-01: "prove End(cm8) is the O197 cell".

**Used by name.** `RH.RootTriangle.deuring` (every maximal order of an algebra ramified exactly at `p` and infinity is the endomorphism ring of a supersingular curve),
`RH.PlaneSeven.loop_edge` and `j_of_factor` (`TwoLoops`: a loop of degree 2 gives a root `x` of the cubic with three factors, one of which is zero), the transport of
`cell_twelve_is_cm7`, `HeckeMatch.exists_comp_eq_of_dualPair_vendored`, `RH.OggShtuka.ordinary_of_j_eq`, `schCurve_ordinary` (`j = 1728` is ordinary at `p ≡ 1 mod 4`),
`RH.OggShtuka.cm7_ordinary` (`j = −3375` is ordinary where `−7` is a square), `exists_rational_iso_of_j_eq`, `frob_iso_char`, and `Electron197`.

**Proved here**, no hypothesis.
* `j_of_factor_1728`, `j_of_factor_8000`: the first two factors of `TwoLoops` are `j = 1728` and `j = 8000`.
* `sqrt_card_ker197`: an endomorphism `f` of norm 2 with `f² = −2` kills exactly two points: its kernel lies among the four points of order 2; if it were one point, `f`
  would be injective on them; if all four, `f` would be twice an endomorphism, of norm `1/2`.
* **`cell197_j`**: every supersingular curve in characteristic 197 whose endomorphism ring is `O197` has `j = 8000`. Its loop `√−2` gives the three factors; `j = 1728` and
  `j = −3375` are ordinary at 197 (`197 ≡ 1 mod 4`, `−7 ≡ 92²`), and the curve is not.
* **`cm8_is_cell197`**: there is an isomorphism of rings from the endomorphism ring of `y² = x³ + 4x² + 2x` in characteristic 197 onto `O197`.
* `unique_frob197`: the elements of `O197` of norm 197 and trace 0 are `±π`. **`frobenius197_is_pi`**: under every such isomorphism the curve's Frobenius goes to `±π`.
* **`cm8_cell_and_frobenius`**: the statements together with the cell's half-turn: `End(cm8) = O197`, its Frobenius is `±π`, and `π/√197 = crossM` makes the electron's pass.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneSeven

open QuaternionAlgebra WeierstrassCurve
open scoped Quaternion

/-! ## The first two factors -/

section algebra

variable {κ : Type} [Field κ]

/-- The first factor is `j = 1728`. -/
theorem j_of_factor_1728 {A B C x : κ} (hx : x ^ 3 + A * x ^ 2 + B * x + C = 0) [(nf A B C).IsElliptic]
    (h : (3 * x + A) ^ 2 = 0) : (nf A B C).j = 1728 := by
  have e1 := j_mul (nf A B C)
  have hΔ : (nf A B C).Δ ≠ 0 := isUnit_iff_ne_zero.1 ((WeierstrassCurve.isElliptic_iff _).1 inferInstance)
  have hc' : (nf A B C).c₄ = 16 * ((3 * x + A) ^ 2 - 3 * (3 * x ^ 2 + 2 * A * x + B)) := by rw [nf_c4]; ring
  have key : ((nf A B C).j - 1728) * (nf A B C).Δ = 0 := by
    rw [sub_mul, e1, nf_disc hx, hc']
    linear_combination (4096 * ((3 * x + A) ^ 2) ^ 2 - 36864 * (3 * x + A) ^ 2 * (3 * x ^ 2 + 2 * A * x + B) +
      82944 * (3 * x ^ 2 + 2 * A * x + B) ^ 2) * h
  linear_combination (mul_eq_zero.1 key).resolve_right hΔ

/-- The second factor is `j = 8000`. -/
theorem j_of_factor_8000 {A B C x : κ} (hx : x ^ 3 + A * x ^ 2 + B * x + C = 0) [(nf A B C).IsElliptic]
    (h : (3 * x + A) ^ 2 - 8 * (3 * x ^ 2 + 2 * A * x + B) = 0) : (nf A B C).j = 8000 := by
  have e1 := j_mul (nf A B C)
  have hΔ : (nf A B C).Δ ≠ 0 := isUnit_iff_ne_zero.1 ((WeierstrassCurve.isElliptic_iff _).1 inferInstance)
  have hc' : (nf A B C).c₄ = 16 * ((3 * x + A) ^ 2 - 3 * (3 * x ^ 2 + 2 * A * x + B)) := by rw [nf_c4]; ring
  have key : ((nf A B C).j - 8000) * (nf A B C).Δ = 0 := by
    rw [sub_mul, e1, nf_disc hx, hc']
    linear_combination (4096 * ((3 * x + A) ^ 2) ^ 2 - 4096 * (3 * x + A) ^ 2 * (3 * x ^ 2 + 2 * A * x + B) -
      50176 * (3 * x ^ 2 + 2 * A * x + B) ^ 2) * h
  linear_combination (mul_eq_zero.1 key).resolve_right hΔ

end algebra

/-! ## The norm of the cell -/

/-- The norm form of `O197`. -/
def nZ9 (x : Fin 4 → ℤ) : ℤ :=
  x 0 ^ 2 + x 0 * x 2 + x 0 * x 3 + 2 * x 1 ^ 2 + 2 * x 1 * x 2 + 3 * x 1 * x 3 + 50 * x 2 ^ 2 + 2 * x 2 * x 3 + 26 * x 3 ^ 2

theorem nrd_emb9 (x : Fin 4 → ℤ) : nrd (emb9 x) = (nZ9 x : ℚ) := by
  simp only [nrd, emb9, nZ9]
  push_cast
  ring

theorem re_emb9 (x : Fin 4 → ℤ) : (emb9 x).re = ((2 * x 0 + x 2 + x 3 : ℤ) : ℚ) / 2 := by
  simp [emb9]
  ring

theorem nrd_sqrt9 : nrd (emb9 sqrt9) = 2 := by
  rw [nrd_emb9]
  simp [nZ9, sqrt9]

/-- **The Frobenius of the cell is unique up to sign**: norm 197 and trace 0 is `±π`. -/
theorem unique_frob197 (x : Fin 4 → ℤ) (hn : nZ9 x = 197) (ht : 2 * x 0 + x 2 + x 3 = 0) : x = frob9 ∨ x = -frob9 := by
  have hE : (4 * x 1 + 2 * x 2 + 3 * x 3) ^ 2 + 394 * x 2 ^ 2 + 197 * x 3 ^ 2 = 1576 := by
    have h0 : x 0 = -(x 2 + x 3) / 2 := by omega
    have h0' : 2 * x 0 = -(x 2 + x 3) := by omega
    simp only [nZ9] at hn
    nlinarith [h0']
  have hB : (197 : ℤ) ∣ (4 * x 1 + 2 * x 2 + 3 * x 3) ^ 2 :=
    ⟨8 - 2 * x 2 ^ 2 - x 3 ^ 2, by linarith⟩
  have hB1 : (197 : ℤ) ∣ 4 * x 1 + 2 * x 2 + 3 * x 3 := by
    rw [sq] at hB
    rcases (Int.prime_iff_natAbs_prime.2 (by norm_num : Nat.Prime (197 : ℤ).natAbs)).dvd_or_dvd hB with h | h <;> exact h
  have hb1 : 4 * x 1 + 2 * x 2 + 3 * x 3 ≤ 39 := by nlinarith
  have hb2 : -39 ≤ 4 * x 1 + 2 * x 2 + 3 * x 3 := by nlinarith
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
    fin_cases i <;> simp [frob9] <;> omega
  · left
    funext i
    fin_cases i <;> simp [frob9] <;> omega

/-! ## The curve -/

section curve

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ 197]

theorem natCast_ne197 (n : ℕ) (h : ¬ 197 ∣ n) : (n : κ) ≠ 0 := fun e => h ((CharP.cast_eq_zero_iff κ 197 n).1 e)

/-- No endomorphism of norm 2 of `O197` is twice another. -/
theorem not_double197 {X : WeierstrassCurve κ} {θ : ↥(rationalEndSubring κ X) →+* ℍ[ℚ, -2, -197]} (hr : Set.range θ = (O197 : Set ℍ[ℚ, -2, -197]))
    {u h : ↥(rationalEndSubring κ X)} (hu : nrd (θ u) = 2) : u ≠ 2 * h := by
  rintro rfl
  have hm : θ h ∈ O197 := by rw [← SetLike.mem_coe, ← hr]; exact ⟨h, rfl⟩
  obtain ⟨z, hz⟩ := mem_O197.1 hm
  have n2 : nrd (2 : ℍ[ℚ, -2, -197]) = 4 := by
    simp [nrd, QuaternionAlgebra.re_ofNat]
    norm_num
  rw [map_mul, map_ofNat, RH.CdBalance.nrd_mul, n2, ← hz, nrd_emb9] at hu
  have : (4 * nZ9 z : ℤ) = 2 := by
    have : ((4 * nZ9 z : ℤ) : ℚ) = ((2 : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  omega

/-- An endomorphism that kills the points of order 2 is twice an endomorphism. -/
theorem double_of_kills197 {X : WeierstrassCurve κ} [X.IsElliptic] (g : ↥(rationalEndSubring κ X))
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
  obtain ⟨ρ, hρ, hρe⟩ := HeckeMatch.exists_comp_eq_of_dualPair_vendored 197 ψ hψ ψ hψ 4 (by norm_num) h4 h4 _ hg (fun P hP => hk P hP)
  refine ⟨⟨ρ, (mem_rationalEndSubring_iff_mem_rationalHomSet κ X ρ).2 hρ⟩, RH.OggShtuka.end_ext X fun P => ?_⟩
  have e := DFunLike.congr_fun hρe P
  refine e.trans ?_
  refine (map_nsmul ρ 2 P).trans ?_
  exact (RH.OggShtuka.end_natCast_apply X 2 (ρ P)).symm

/-- **The loop `√−2` kills exactly two points.** -/
theorem sqrt_card_ker197 {X : WeierstrassCurve κ} [X.IsElliptic] {θ : ↥(rationalEndSubring κ X) →+* ℍ[ℚ, -2, -197]}
    (hr : Set.range θ = (O197 : Set ℍ[ℚ, -2, -197])) {f : ↥(rationalEndSubring κ X)} (hf : nrd (θ f) = 2) (hsq : f * f = -2) :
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
    have h := WeierstrassCurve.card_torsionBy_eq_sq_of_isAlgClosed X (n := 2) (natCast_ne197 2 (by norm_num))
      (by exact_mod_cast natCast_ne197 (κ := κ) 2 (by norm_num))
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
    obtain ⟨w, hw⟩ := double_of_kills197 f (fun P hP => by
      have : P ∈ F.ker := by rw [hEq]; exact (memT P).2 hP
      exact this)
    exact not_double197 hr hf hw
  have h4le := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases h : Nat.card F.ker <;> first | rfl | omega | (exfalso; norm_num at hdvd)

/-- `y² = x³ − x`, `j = 1728`. -/
theorem schCurve_j (h2 : (2 : κ) ≠ 0) [(RH.OggShtuka.schCurve κ).IsElliptic] : (RH.OggShtuka.schCurve κ).j = 1728 := by
  have hc : (RH.OggShtuka.schCurve κ).c₄ = 48 := by
    simp [RH.OggShtuka.schCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    norm_num
  have hd : (RH.OggShtuka.schCurve κ).Δ = 64 := by
    simp [RH.OggShtuka.schCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    norm_num
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', hd, hc]
  have h64 : (64 : κ) ≠ 0 := by rw [show (64 : κ) = 2 ^ 6 by norm_num]; exact pow_ne_zero _ h2
  field_simp
  norm_num

/-- **Every supersingular curve in characteristic 197 with endomorphism ring `O197` has `j = 8000`.** -/
theorem cell197_j [Algebra (ZMod 197) κ] {X : WeierstrassCurve κ} [X.IsElliptic] (hss : ∀ P : X.toAffine.Point, 197 • P = 0 → P = 0)
    {θ : ↥(rationalEndSubring κ X) →+* ℍ[ℚ, -2, -197]} (hθ : Function.Injective θ)
    (hr : Set.range θ = (O197 : Set ℍ[ℚ, -2, -197])) : X.j = 8000 := by
  have n2 : (2 : κ) ≠ 0 := by exact_mod_cast natCast_ne197 (κ := κ) 2 (by norm_num)
  have n7 : (7 : κ) ≠ 0 := by exact_mod_cast natCast_ne197 (κ := κ) 7 (by norm_num)
  -- the loop `√−2`
  obtain ⟨f, hf⟩ : ∃ f, θ f = emb9 sqrt9 := by
    have hm : emb9 sqrt9 ∈ Set.range θ := by rw [hr]; exact mem_O197.2 ⟨_, rfl⟩
    exact hm
  have hf2 : nrd (θ f) = 2 := by rw [hf, nrd_sqrt9]
  have hq : f * f = -2 := hθ (by
    rw [map_mul, hf, relations197.2.2.1, map_neg, map_ofNat])
  let g : ↥(rationalEndSubring κ X) := -f
  have hfg : f * g = 2 := by show f * -f = 2; rw [mul_neg, hq, neg_neg]
  have hgf : g * f = 2 := by show -f * f = 2; rw [neg_mul, hq, neg_neg]
  have c1 := sqrt_card_ker197 hr hf2 hq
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
  obtain ⟨x, -, -, r, e1⟩ := loop_edge 197 (by norm_num) n2 A B C (move F) (move G) (mr F hF) (mr G hG) h1 h2 ((mk F).trans c1)
  rw [hj]
  rcases mul_eq_zero.1 e1 with h | h3
  · rcases mul_eq_zero.1 h with h1728 | h8000
    · exfalso
      have hsch : (RH.OggShtuka.schCurve κ).IsElliptic := RH.OggShtuka.schCurve_isElliptic (p := 197) (by norm_num)
      obtain ⟨T, hT, hT197⟩ := RH.OggShtuka.ordinary_of_j_eq X (RH.OggShtuka.schCurve κ)
        (hj.trans ((j_of_factor_1728 r h1728).trans (schCurve_j n2).symm))
        (RH.OggShtuka.schCurve_ordinary (p := 197) (by norm_num) κ)
      exact hT (hss T hT197)
    · exact j_of_factor_8000 r h8000
  · exfalso
    have hc7 : (RH.OggShtuka.cm7 κ).IsElliptic := RH.OggShtuka.cm7_isElliptic (p := 197) (by norm_num) (by norm_num)
    obtain ⟨T, hT, hT197⟩ := RH.OggShtuka.ordinary_of_j_eq X (RH.OggShtuka.cm7 κ)
      (hj.trans ((j_of_factor n2 r h3).trans (RH.OggShtuka.cm7_j n2 n7).symm))
      (RH.OggShtuka.cm7_ordinary (p := 197) (by norm_num) (by norm_num) ⟨92, by decide⟩)
    exact hT (hss T hT197)

/-- **The endomorphism ring of `cm8` in characteristic 197 is the `√−2` cell.** -/
theorem cm8_is_cell197 [Algebra (ZMod 197) κ] [Algebra.IsAlgebraic (ZMod 197) κ] :
    ∃ (_ : (RH.OggShtuka.cm8 κ).IsElliptic) (θ : ↥(rationalEndSubring κ (RH.OggShtuka.cm8 κ)) →+* ℍ[ℚ, -2, -197]),
      (RH.OggShtuka.cm8 κ).j = 8000 ∧ Function.Injective θ ∧ Set.range θ = (O197 : Set ℍ[ℚ, -2, -197]) := by
  obtain ⟨X, hX, hss, θ, hθ, hr⟩ := RH.RootTriangle.deuring (κ := κ) 197 (-2) (-197) ramified197 O197 maximal197
  have hE : (RH.OggShtuka.cm8 κ).IsElliptic := RH.OggShtuka.cm8_isElliptic (p := 197) (by norm_num)
  have h2 : (2 : κ) ≠ 0 := RH.OggShtuka.two_ne_zero_of_charP (p := 197) (by norm_num)
  have hj8 : (RH.OggShtuka.cm8 κ).j = 8000 := RH.OggShtuka.cm8_j h2
  obtain ⟨μ, hμ, hμs⟩ := RH.OggShtuka.exists_rational_iso_of_j_eq X (RH.OggShtuka.cm8 κ) ((cell197_j hss hθ hr).trans hj8.symm)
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
def frob8 : (RH.OggShtuka.cm8 κ).toAffine.Point →+ (RH.OggShtuka.cm8 κ).toAffine.Point :=
  (pointAddEquivOfEq (cm8_map_frobenius (κ := κ) (p := 197))).toAddMonoidHom.comp
    (WeierstrassCurve.ratPointHom (frobenius κ 197) (W₀ := RH.OggShtuka.cm8 κ))

theorem frob8_mem [(RH.OggShtuka.cm8 κ).IsElliptic] :
    (frob8 : (RH.OggShtuka.cm8 κ).toAffine.Point →+ _) ∈ rationalEndSubring κ (RH.OggShtuka.cm8 κ) :=
  Subring.subset_closure (WeierstrassCurve.comp_mem_rationalHomSet κ _ _ _ (RH.OggShtuka.frob_mem_rationalHomSet 197 (RH.OggShtuka.cm8 κ))
    (RH.OggShtuka.pointAddEquivOfEq_rational (cm8_map_frobenius (κ := κ) (p := 197))).1)

/-- **The curve's Frobenius at 197 is `±π`** under every isomorphism of its endomorphism ring onto `O197`. -/
theorem frobenius197_is_pi [(RH.OggShtuka.cm8 κ).IsElliptic] (θ : ↥(rationalEndSubring κ (RH.OggShtuka.cm8 κ)) →+* ℍ[ℚ, -2, -197])
    (hθ : Function.Injective θ) (hr : Set.range θ = (O197 : Set ℍ[ℚ, -2, -197])) :
    θ ⟨frob8, frob8_mem⟩ = emb9 frob9 ∨ θ ⟨frob8, frob8_mem⟩ = -emb9 frob9 := by
  obtain ⟨hμ, hμs⟩ := RH.OggShtuka.pointAddEquivOfEq_rational (cm8_map_frobenius (κ := κ) (p := 197))
  obtain ⟨s, -, hs3, -, hre, hn⟩ := RH.OggShtuka.frob_iso_char (p := 197) (by norm_num) ramified197 (RH.OggShtuka.cm8 κ)
    (RH.OggShtuka.cm8_supersingular (p := 197) (by norm_num)) O197 maximal197 θ hθ hr _ hμ hμs ⟨frob8, frob8_mem⟩ rfl
  have hs : s = 0 := by
    by_contra h
    have := hs3 h
    norm_num at this
  subst hs
  have hm : θ ⟨frob8, frob8_mem⟩ ∈ O197 := by rw [← SetLike.mem_coe, ← hr]; exact ⟨_, rfl⟩
  obtain ⟨x, hx⟩ := mem_O197.1 hm
  rw [← hx] at hre hn ⊢
  have ht : 2 * x 0 + x 2 + x 3 = 0 := by
    rw [re_emb9] at hre
    have : ((2 * x 0 + x 2 + x 3 : ℤ) : ℚ) = 0 := by simpa using hre
    exact_mod_cast this
  have hq : nZ9 x = 197 := by
    rw [nrd_emb9] at hn
    have : ((nZ9 x : ℤ) : ℚ) = 197 := by push_cast at hn ⊢; linarith
    exact_mod_cast this
  rcases unique_frob197 x hq ht with rfl | rfl
  · exact Or.inl rfl
  · right
    ext <;> simp [emb9, frob9]

/-- **`End(cm8) = O197`, its Frobenius is `±π`, and `π/√197` makes the electron's pass.** -/
theorem cm8_cell_and_frobenius [Algebra (ZMod 197) κ] [Algebra.IsAlgebraic (ZMod 197) κ] :
    ∃ (_ : (RH.OggShtuka.cm8 κ).IsElliptic) (θ : ↥(rationalEndSubring κ (RH.OggShtuka.cm8 κ)) →+* ℍ[ℚ, -2, -197]),
      (RH.OggShtuka.cm8 κ).j = 8000 ∧ Function.Injective θ ∧ Set.range θ = (O197 : Set ℍ[ℚ, -2, -197]) ∧
      (θ ⟨frob8, frob8_mem⟩ = emb9 frob9 ∨ θ ⟨frob8, frob8_mem⟩ = -emb9 frob9) ∧
      frobMat9 = RH.HalfTurns.crossM ∧ RH.LightVortex.MakesPass frobMat9 (RH.LightVortex.roundTurn 428) := by
  obtain ⟨hE, θ, hj, hθ, hr⟩ := cm8_is_cell197 (κ := κ)
  exact ⟨hE, θ, hj, hθ, hr, frobenius197_is_pi θ hθ hr, frobenius197_is_crossM,
    the_pass_at_197.2.2.2.2.2.2.2.2.2.2.2.2⟩

end curve

end RH.PlaneSeven
