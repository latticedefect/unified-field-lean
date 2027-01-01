import Vendor.Whole.Dec24.HeckeMatchLevelOne.GeomFibreCount
import Vendor.Whole.Dec23.DeuringBridge.CMReductionSeven
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_coe_eq_veluPointMap2_and_mem_rationalHomSet_and_comp_eq_two_smul

/-!
# A curve with two different loops of degree 2 has `j = −3375`

Tom, 2027-01-01: "keep chasing, prove cell 12 is the −7 curve".

A loop of degree 2 on a curve `E` kills one point `T` of order 2, and `E/T` is `E` again. On `y² = x³ + ax² + bx` with `T = (0, 0)` the quotient has
`c₄ = 16(a² + 12b)` and `Δ = 256 b (a² − 4b)²`, and `j(E/T) = j(E)` says `a²(a² − 8b)(16a⁴ − 81a²b + 324b²) = 0` (`edge_factor`): the three factors are
`j = 1728`, `8000` and `−3375`. If there is a second loop that kills another point, the first two are impossible unless the characteristic is
`2, 3, 5, 7` or `13` (`loops_elim`: what is left over is `2·3⁶·7²` and `2²·5⁶·7⁴·13²`).

**`j_of_two_loops`**: let `f`, `g` be rational endomorphisms of an elliptic curve over an algebraically closed field of characteristic `p`, `p ∤ 2·3·5·7·13`, with `f g = g f = 2`
and `f + g = −1`, each with two points in its kernel. Then `j = −3375`.

**Used by name.** The Fermat tree's quotient by a point of order 2 (`exists_coe_eq_veluPointMap2_…`) and `RH.HeckeMatchLevelOne.j_eq_of_dualPair_ker_eq` (two maps of
degree 2 with one kernel have targets with one `j`).

**Triviality.** That the curve with multiplication by `ℤ[(1 + √−7)/2]` has `j = −3375` is classical; the proof here is by its two kernels, and needs no lifting to
characteristic zero.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneSeven

open WeierstrassCurve

/-! ## The algebra of two kernels -/

section algebra

variable {κ : Type} [Field κ]

/-- **The second loop rules out the first two factors.** -/
theorem loops_elim {p q : κ} (hp : p ≠ 0) (n2 : (2 : κ) ≠ 0) (n3 : (3 : κ) ≠ 0) (n5 : (5 : κ) ≠ 0) (n7 : (7 : κ) ≠ 0) (n13 : (13 : κ) ≠ 0)
    (h1 : (p + q) ^ 2 * ((p + q) ^ 2 - 8 * (p * q)) * (16 * ((p + q) ^ 2) ^ 2 - 81 * (p + q) ^ 2 * (p * q) + 324 * (p * q) ^ 2) = 0)
    (h2 : (2 * p - q) ^ 2 * ((2 * p - q) ^ 2 - 8 * (p ^ 2 - p * q)) *
      (16 * ((2 * p - q) ^ 2) ^ 2 - 81 * (2 * p - q) ^ 2 * (p ^ 2 - p * q) + 324 * (p ^ 2 - p * q) ^ 2) = 0) :
    16 * ((p + q) ^ 2) ^ 2 - 81 * (p + q) ^ 2 * (p * q) + 324 * (p * q) ^ 2 = 0 := by
  rcases mul_eq_zero.1 h1 with h | h
  · exfalso
    rcases mul_eq_zero.1 h with h | h
    · have hq : q = -p := by linear_combination pow_eq_zero_iff (two_ne_zero) |>.1 h
      rw [hq] at h2
      have h3 : (2 * 3 ^ 6 * 7 ^ 2 : κ) * p ^ 8 = 0 := by linear_combination -h2
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero n2 (pow_ne_zero _ n3)) (pow_ne_zero _ n7)) (pow_ne_zero _ hp) h3
    · have e : q ^ 2 - 6 * p * q + p ^ 2 = 0 := by linear_combination h
      have hL : p ^ 7 * (2309125 * q - 398125 * p) = 0 := by
        linear_combination h2 - (394029 * p ^ 6 + 71433 * q * p ^ 5 + 9241 * q ^ 2 * p ^ 4 + 2653 * q ^ 3 * p ^ 3 + 325 * q ^ 4 * p ^ 2 + 49 * q ^ 5 * p + 16 * q ^ 6) * e
      have hL' := (mul_eq_zero.1 hL).resolve_left (pow_ne_zero _ hp)
      have h3 : (2 ^ 2 * 5 ^ 6 * 7 ^ 4 * 13 ^ 2 : κ) * p ^ 2 = 0 := by
        linear_combination (-(2309125 ^ 2 : κ)) * e + (2309125 * q + 398125 * p) * hL' - 6 * 2309125 * p * hL'
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n2) (pow_ne_zero _ n5)) (pow_ne_zero _ n7)) (pow_ne_zero _ n13)) (pow_ne_zero _ hp) h3
  · exact h

/-- The curve `y² = x³ + Ax² + Bx + C`. -/
def nf (A B C : κ) : WeierstrassCurve κ := ⟨0, A, 0, B, C⟩

theorem j_mul (W : WeierstrassCurve κ) [W.IsElliptic] : W.j * W.Δ = W.c₄ ^ 3 := by
  have h : W.Δ ≠ 0 := isUnit_iff_ne_zero.1 ((WeierstrassCurve.isElliptic_iff _).1 inferInstance)
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
  field_simp

theorem nf_c4 (A B C : κ) : (nf A B C).c₄ = 16 * (A ^ 2 - 3 * B) := by
  simp only [nf, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring

/-- At a root `x` of the cubic: `Δ = 16 b²(a² − 4b)`, with `a = 3x + A`, `b = 3x² + 2Ax + B`. -/
theorem nf_disc {A B C x : κ} (hx : x ^ 3 + A * x ^ 2 + B * x + C = 0) :
    (nf A B C).Δ = 16 * (3 * x ^ 2 + 2 * A * x + B) ^ 2 * ((3 * x + A) ^ 2 - 4 * (3 * x ^ 2 + 2 * A * x + B)) := by
  have hC : C = -(x ^ 3 + A * x ^ 2 + B * x) := by linear_combination hx
  rw [hC]
  simp only [nf, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring

theorem quot_eq (A B C x : κ) : (nf A B C).veluQuotient2 x 0 =
    nf A (B - 5 * (3 * x ^ 2 + 2 * A * x + B)) (C - 4 * A * (3 * x ^ 2 + 2 * A * x + B) - 7 * (x * (3 * x ^ 2 + 2 * A * x + B))) := by
  ext <;> simp [nf, WeierstrassCurve.veluQuotient2, WeierstrassCurve.veluGx, WeierstrassCurve.b₂]

/-- The quotient's discriminant is `256 b (a² − 4b)²`. -/
theorem quot_disc {A B C x : κ} (hx : x ^ 3 + A * x ^ 2 + B * x + C = 0) : ((nf A B C).veluQuotient2 x 0).Δ =
    256 * (3 * x ^ 2 + 2 * A * x + B) * ((3 * x + A) ^ 2 - 4 * (3 * x ^ 2 + 2 * A * x + B)) ^ 2 := by
  have hC : C = -(x ^ 3 + A * x ^ 2 + B * x) := by linear_combination hx
  rw [quot_eq, hC]
  simp only [nf, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring

/-- **One loop**: if the quotient by `(x, 0)` has the same `j`, one of three factors is zero. -/
theorem edge_factor {A B C x : κ} (n2 : (2 : κ) ≠ 0) (hx : x ^ 3 + A * x ^ 2 + B * x + C = 0) [(nf A B C).IsElliptic]
    [((nf A B C).veluQuotient2 x 0).IsElliptic] (hj : ((nf A B C).veluQuotient2 x 0).j = (nf A B C).j) :
    (3 * x + A) ^ 2 * ((3 * x + A) ^ 2 - 8 * (3 * x ^ 2 + 2 * A * x + B)) *
      (16 * ((3 * x + A) ^ 2) ^ 2 - 81 * (3 * x + A) ^ 2 * (3 * x ^ 2 + 2 * A * x + B) + 324 * (3 * x ^ 2 + 2 * A * x + B) ^ 2) = 0 := by
  have e1 := j_mul (nf A B C)
  have e2 := j_mul ((nf A B C).veluQuotient2 x 0)
  have hΔ : (nf A B C).Δ ≠ 0 := isUnit_iff_ne_zero.1 ((WeierstrassCurve.isElliptic_iff _).1 inferInstance)
  have hc : ((nf A B C).veluQuotient2 x 0).c₄ = 16 * ((3 * x + A) ^ 2 + 12 * (3 * x ^ 2 + 2 * A * x + B)) := by rw [quot_eq, nf_c4]; ring
  have hc' : (nf A B C).c₄ = 16 * ((3 * x + A) ^ 2 - 3 * (3 * x ^ 2 + 2 * A * x + B)) := by rw [nf_c4]; ring
  rw [nf_disc hx] at hΔ e1
  rw [hj, quot_disc hx, hc] at e2
  rw [hc'] at e1
  generalize (nf A B C).j = j at e1 e2
  generalize 3 * x + A = a at *
  generalize 3 * x ^ 2 + 2 * A * x + B = b at *
  have hb : b ≠ 0 := fun h => hΔ (by rw [h]; ring)
  have hd : a ^ 2 - 4 * b ≠ 0 := fun h => hΔ (by rw [h]; ring)
  have n16 : (65536 : κ) ≠ 0 := by rw [show (65536 : κ) = 2 ^ 16 by norm_num]; exact pow_ne_zero _ n2
  have key : 65536 * (b * (a ^ 2 - 4 * b)) * (a ^ 2 * (a ^ 2 - 8 * b) * (16 * (a ^ 2) ^ 2 - 81 * a ^ 2 * b + 324 * b ^ 2)) = 0 := by
    linear_combination (-(256 * b * (a ^ 2 - 4 * b) ^ 2)) * e1 + (16 * b ^ 2 * (a ^ 2 - 4 * b)) * e2
  exact (mul_eq_zero.1 key).resolve_left (mul_ne_zero n16 (mul_ne_zero hb hd))

/-- The third factor is `j = −3375`. -/
theorem j_of_factor {A B C x : κ} (n2 : (2 : κ) ≠ 0) (hx : x ^ 3 + A * x ^ 2 + B * x + C = 0) [(nf A B C).IsElliptic]
    (h : 16 * ((3 * x + A) ^ 2) ^ 2 - 81 * (3 * x + A) ^ 2 * (3 * x ^ 2 + 2 * A * x + B) + 324 * (3 * x ^ 2 + 2 * A * x + B) ^ 2 = 0) :
    (nf A B C).j = -3375 := by
  have e1 := j_mul (nf A B C)
  have hΔ : (nf A B C).Δ ≠ 0 := isUnit_iff_ne_zero.1 ((WeierstrassCurve.isElliptic_iff _).1 inferInstance)
  have hc' : (nf A B C).c₄ = 16 * ((3 * x + A) ^ 2 - 3 * (3 * x ^ 2 + 2 * A * x + B)) := by rw [nf_c4]; ring
  have key : ((nf A B C).j + 3375) * (nf A B C).Δ = 0 := by
    rw [add_mul, e1, nf_disc hx, hc']
    linear_combination (16 * (16 * (3 * x + A) ^ 2 - 63 * (3 * x ^ 2 + 2 * A * x + B))) * h
  linear_combination (mul_eq_zero.1 key).resolve_right hΔ

end algebra

/-! ## One kernel -/

section kernel

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]

/-- **A loop of degree 2 gives a point `(x, 0)` of order 2 with the three factors.** -/
theorem loop_edge (q' : ℕ) [Fact q'.Prime] [CharP κ q'] (hq' : (2 : ℕ) ≠ q') (n2 : (2 : κ) ≠ 0) (A B C : κ) [(nf A B C).IsElliptic]
    (f g : (nf A B C).toAffine.Point →+ (nf A B C).toAffine.Point) (hf : f ∈ rationalHomSet κ (nf A B C) (nf A B C)) (hg : g ∈ rationalHomSet κ (nf A B C) (nf A B C))
    (h1 : g.comp f = 2 • AddMonoidHom.id _) (h2 : f.comp g = 2 • AddMonoidHom.id _) (hcard : Nat.card f.ker = 2) :
    ∃ (x : κ) (h : (nf A B C).toAffine.Nonsingular x 0), f (.some x 0 h) = 0 ∧ x ^ 3 + A * x ^ 2 + B * x + C = 0 ∧
      (3 * x + A) ^ 2 * ((3 * x + A) ^ 2 - 8 * (3 * x ^ 2 + 2 * A * x + B)) *
        (16 * ((3 * x + A) ^ 2) ^ 2 - 81 * (3 * x + A) ^ 2 * (3 * x ^ 2 + 2 * A * x + B) + 324 * (3 * x ^ 2 + 2 * A * x + B) ^ 2) = 0 := by
  -- a point of the kernel
  obtain ⟨T, hT, hT0⟩ : ∃ T, f T = 0 ∧ T ≠ 0 := by
    by_contra! hc
    have : Subsingleton f.ker := ⟨fun a b => Subtype.ext ((hc _ a.2).trans (hc _ b.2).symm)⟩
    have := Finite.card_le_one_iff_subsingleton.2 this
    omega
  have h2T : T + T = 0 := by
    have := DFunLike.congr_fun h1 T
    simp only [AddMonoidHom.comp_apply, hT, map_zero, AddMonoidHom.smul_apply, AddMonoidHom.id_apply] at this
    rw [← two_nsmul, ← this]
  rcases T with _ | ⟨x, y, h⟩
  · exact absurd rfl hT0
  have hy : y = 0 := by
    by_contra hy
    have hne : y ≠ (nf A B C).toAffine.negY x y := by
      simp only [WeierstrassCurve.Affine.negY, nf]
      intro e
      exact hy ((mul_eq_zero.1 (show 2 * y = 0 by linear_combination e)).resolve_left n2)
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne] at h2T
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ h2T
  subst hy
  have hx : x ^ 3 + A * x ^ 2 + B * x + C = 0 := by
    have := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
    simp only [nf] at this
    linear_combination -this
  refine ⟨x, h, hT, hx, ?_⟩
  -- the quotient by it
  have hΔ : (nf A B C).Δ ≠ 0 := isUnit_iff_ne_zero.1 ((WeierstrassCurve.isElliptic_iff _).1 inferInstance)
  have hΔ' : ((nf A B C).veluQuotient2 x 0).Δ ≠ 0 := by
    rw [nf_disc hx] at hΔ
    rw [quot_disc hx]
    have n256 : (256 : κ) ≠ 0 := by rw [show (256 : κ) = 2 ^ 8 by norm_num]; exact pow_ne_zero _ n2
    exact mul_ne_zero (mul_ne_zero n256 fun h => hΔ (by rw [h]; ring)) (pow_ne_zero _ fun h => hΔ (by rw [h]; ring))
  have : ((nf A B C).veluQuotient2 x 0).IsElliptic := (WeierstrassCurve.isElliptic_iff _).2 (isUnit_iff_ne_zero.2 hΔ')
  have hgy : (nf A B C).veluGy x 0 = 0 := by simp [WeierstrassCurve.veluGy, nf]
  obtain ⟨π, hπ, hπr, ⟨π', hπ'r, hp1, hp2⟩, -⟩ :=
    WeierstrassCurve.exists_coe_eq_veluPointMap2_and_mem_rationalHomSet_and_comp_eq_two_smul n2 (nf A B C) h.1 hgy hΔ'
  -- the two kernels are the same two points
  have kπ : ∀ P, π P = 0 ↔ P = 0 ∨ P = .some x 0 h := by
    intro P
    rw [hπ]
    rcases P with _ | ⟨x', y', h'⟩
    · exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
    · constructor
      · intro e
        right
        by_cases hxx : x' = x
        · subst hxx
          have hy' : y' ^ 2 = 0 := by
            have := (WeierstrassCurve.Affine.equation_iff _ _).1 h'.1
            simp only [nf] at this
            linear_combination this + hx
          have := pow_eq_zero_iff (two_ne_zero) |>.1 hy'
          subst this
          rfl
        · rw [WeierstrassCurve.veluPointMap2_some_of_ne _ _ _ _ _ hxx] at e
          exact absurd e (WeierstrassCurve.Affine.Point.some_ne_zero _)
      · rintro (e | e)
        · exact absurd e (WeierstrassCurve.Affine.Point.some_ne_zero _)
        · rw [e]; exact WeierstrassCurve.veluPointMap2_some_of_eq _ _ _ _ _ rfl
  have kf : ∀ P, f P = 0 ↔ P = 0 ∨ P = .some x 0 h := by
    intro P
    constructor
    · intro hP
      by_contra! hc
      have hfin : Finite f.ker := Nat.finite_of_card_ne_zero (by omega)
      have h3 : 2 < Nat.card f.ker := by
        have := Fintype.ofFinite f.ker
        rw [Nat.card_eq_fintype_card, Fintype.two_lt_card_iff]
        refine ⟨⟨0, map_zero f⟩, ⟨.some x 0 h, hT⟩, ⟨P, hP⟩, ?_, ?_, ?_⟩ <;> intro e <;> have e' := congrArg Subtype.val e
        · exact hT0 e'.symm
        · exact hc.1 e'.symm
        · exact hc.2 e'.symm
      omega
    · rintro (rfl | rfl)
      · exact map_zero f
      · exact hT
  have hker : f.ker = π.ker := by
    ext P
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, kf, kπ]
  have hj := RH.HeckeMatchLevelOne.j_eq_of_dualPair_ker_eq q' 2 Nat.prime_two hq' f hf g hg h1 h2 π hπr π' hπ'r hp1 hp2 hker hcard
  exact edge_factor n2 hx hj

/-- **Two loops**: `f g = g f = 2`, `f + g = −1`, each with two points in its kernel. Then `j = −3375`. -/
theorem j_of_two_loops (q' : ℕ) [Fact q'.Prime] [CharP κ q'] (n2 : (2 : κ) ≠ 0) (n3 : (3 : κ) ≠ 0) (n5 : (5 : κ) ≠ 0) (n7 : (7 : κ) ≠ 0) (n13 : (13 : κ) ≠ 0)
    (A B C : κ) [(nf A B C).IsElliptic] (f g : (nf A B C).toAffine.Point →+ (nf A B C).toAffine.Point)
    (hf : f ∈ rationalHomSet κ (nf A B C) (nf A B C)) (hg : g ∈ rationalHomSet κ (nf A B C) (nf A B C))
    (h1 : g.comp f = 2 • AddMonoidHom.id _) (h2 : f.comp g = 2 • AddMonoidHom.id _) (hs : ∀ P, f P + g P = -P)
    (hcf : Nat.card f.ker = 2) (hcg : Nat.card g.ker = 2) : (nf A B C).j = -3375 := by
  have hq' : (2 : ℕ) ≠ q' := by
    rintro rfl
    exact n2 (by exact_mod_cast CharP.cast_eq_zero κ 2)
  obtain ⟨x₁, t1, k1, r1, e1⟩ := loop_edge q' hq' n2 A B C f g hf hg h1 h2 hcf
  obtain ⟨x₂, t2, k2, r2, e2⟩ := loop_edge q' hq' n2 A B C g f hg hf h2 h1 hcg
  have hne : x₂ - x₁ ≠ 0 := by
    intro h
    have hx : x₂ = x₁ := sub_eq_zero.1 h
    subst hx
    have := hs (.some x₂ 0 t1)
    rw [k1, k2, add_zero] at this
    exact WeierstrassCurve.Affine.Point.some_ne_zero t1 (neg_eq_zero.1 this.symm)
  have hB : B = -(x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) - A * (x₁ + x₂) := by
    have : (x₂ - x₁) * (B + (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) + A * (x₁ + x₂)) = 0 := by linear_combination r2 - r1
    linear_combination (mul_eq_zero.1 this).resolve_left hne
  refine j_of_factor n2 r1 ?_
  have a1 : (3 * x₁ + A) ^ 2 = ((x₂ - x₁) + (-A - 2 * x₁ - x₂)) ^ 2 := by ring
  have b1 : 3 * x₁ ^ 2 + 2 * A * x₁ + B = (x₂ - x₁) * (-A - 2 * x₁ - x₂) := by rw [hB]; ring
  have a2 : (3 * x₂ + A) ^ 2 = (2 * (x₂ - x₁) - (-A - 2 * x₁ - x₂)) ^ 2 := by ring
  have b2 : 3 * x₂ ^ 2 + 2 * A * x₂ + B = (x₂ - x₁) ^ 2 - (x₂ - x₁) * (-A - 2 * x₁ - x₂) := by rw [hB]; ring
  rw [a1, b1] at e1 ⊢
  rw [a2, b2] at e2
  exact loops_elim hne n2 n3 n5 n7 n13 e1 e2

end kernel

end RH.PlaneSeven
