import Vendor.Nov02.DLadderFour
import Vendor.Whole.Dec24.GravityLaw.CoverSum

/-!
# The Hurwitz quaternions of norm `ℓ` up to units are the `ℓ + 1` covers of degree `ℓ` of the symmetry torus

A join between the Hurwitz order of the gauge side and the covers of Root II's torus (`dag/plans/2026-12-25_big_picture.md` §5, C3).

**Used by name.**
* The Hurwitz order `RH.DLadder.Four.ℌ` and its norm `nrm`, the finite sets `S k` of the elements of norm `k`, `mem_S`,
  `card_S_one` (`24` units), `nrm_mul`, `assoc_or_coprime` (two elements of norm `ℓ` are unit multiples or generate `1`), the
  reduction `Phi h2 σ τ hst : ℌ →+* M₂(𝔽_ℓ)` for `σ² + τ² = −1`, `Phi_det` (`det Φ(x) = N x`), `Phi_ne_zero`, `card_A` (for `v ≠ 0`
  the elements of norm `ℓ` killing `v` are one unit orbit, `24` of them), `two_ne_zero_zmod`, `card_S_prime'`
  (`Vendor/Nov02/DLadderFour.lean`); Mathlib's `ZMod.sq_add_sq`, `Matrix.exists_mulVec_eq_zero_iff`.
* The covers: `RH.GravityLaw.HoleLattice.coverOp ℓ F z = F(ℓ z) + Σ_{j < ℓ} F((z + j)/ℓ)`, the sum over the `ℓ + 1` covers of degree
  `ℓ`, and `wave_coverOp` (`coverOp ℓ ψ = λ_ℓ ψ` for a Hecke wave) (`Vendor/Whole/Dec24/GravityLaw/CoverSum.lean`).

**New here.** For an odd prime `ℓ` and a solution of `σ² + τ² = −1` in `𝔽_ℓ`:
* `proj v ∈ ℙ¹(𝔽_ℓ) = Option 𝔽_ℓ`, the line of a nonzero vector (`none` the point at infinity), and `qline x = proj (a nonzero
  vector of ker Φ(x))`: the line that `x` kills modulo `ℓ`.
* **`qline_eq_iff`**: for `N x = N x' = ℓ`, `qline x = qline x'` exactly when `x' = c x` with `c` a unit; **`qline_surj`**: every
  point of `ℙ¹(𝔽_ℓ)` is the line of a quaternion of norm `ℓ`; **`qline_card_fibre`**: every fibre has `24` elements. So the Hurwitz
  quaternions of norm `ℓ` up to left units are in bijection with `ℙ¹(𝔽_ℓ)`, by the kernel modulo `ℓ`.
* `coverPt ℓ o z`: the cover attached to a point of `ℙ¹(𝔽_ℓ)`, `∞ ↦ ℓ z`, `j ↦ (z + j)/ℓ`; `sum_coverPt`: the `ℓ + 1` of them are
  the covers of `coverOp`.
* **`quaternion_cover_sum`**: `Σ_{N x = ℓ} F(coverPt ℓ (qline x) z) = 24 · coverOp ℓ F z` for every `F`: the sum over the covers of
  degree `ℓ` of the symmetry torus is the sum over the Hurwitz quaternions of norm `ℓ`, divided by the `24` units.
* **`quaternion_wave`**: so for an odd Hecke wave `Σ_{N x = ℓ} ψ(coverPt ℓ (qline x) z) = 24 λ_ℓ ψ(z)`.
* **`hurwitz_covers`**: the statement with `σ, τ` and the map chosen, for every odd prime.

**Triviality check.** The counts `#S(ℓ) = 24(ℓ + 1)` and `#ℙ¹(𝔽_ℓ) = ℓ + 1` were both in the tree; what is new is the bijection, by
the kernel modulo `ℓ`, whose fibres are the left unit orbits. The identity of the two sums `quaternion_cover_sum` does not need
it: any 24-to-1 labelling of the quaternions of norm `ℓ` by `ℙ¹(𝔽_ℓ)` gives the same identity for every `F` (an independent check
compiled that on 2026-12-25), so the sum is `wave_coverOp` over a relabelled index set and not a new formula for the Hecke
operator. The map depends on the choice of `σ, τ` (another choice changes it by an automorphism of
`ℙ¹(𝔽_ℓ)`); it is canonical once the splitting `ℌ/ℓ ≅ M₂(𝔽_ℓ)` is fixed.
-/

set_option autoImplicit false

noncomputable section

-- as in `EichlerHurwitz/HurwitzRep.lean`: an import makes `Classical.decEq` an instance; it is erased so that the matrices and
-- filters here carry the instances of `DLadderFour`'s statements.
attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

namespace RH.TorusJoins

open RH.DLadder.Four Finset

variable {p : ℕ} [hpf : Fact p.Prime]

/-! ## 1. Lines of `𝔽_ℓ²` -/

/-- The point of `ℙ¹(𝔽_ℓ)` of a vector: `none` (the point at infinity) if the first coordinate is `0`, else the slope. -/
def proj (v : Fin 2 → ZMod p) : Option (ZMod p) := if v 0 = 0 then none else some (v 1 * (v 0)⁻¹)

theorem det_of_ker {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : M ≠ 0) {v w : Fin 2 → ZMod p} (hv : M.mulVec v = 0)
    (hw : M.mulVec w = 0) : v 0 * w 1 = v 1 * w 0 := by
  have hv0 := congrFun hv 0
  have hv1 := congrFun hv 1
  have hw0 := congrFun hw 0
  have hw1 := congrFun hw 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at hv0 hv1 hw0 hw1
  by_contra hne
  have hd : v 0 * w 1 - v 1 * w 0 ≠ 0 := sub_ne_zero.2 hne
  apply hM
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.zero_apply] <;> apply (mul_left_inj' hd).1 <;>
    simp only [zero_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    first
    | linear_combination w 1 * hv0 - v 1 * hw0
    | linear_combination -(w 0) * hv0 + v 0 * hw0
    | linear_combination w 1 * hv1 - v 1 * hw1
    | linear_combination -(w 0) * hv1 + v 0 * hw1

theorem proj_eq_of_det {v w : Fin 2 → ZMod p} (hv : v ≠ 0) (hw : w ≠ 0) (hd : v 0 * w 1 = v 1 * w 0) : proj v = proj w := by
  unfold proj
  by_cases h0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun h1 => hv (by ext i; fin_cases i <;> simp [h0, h1])
    have hw0 : w 0 = 0 := by
      rw [h0, zero_mul] at hd
      exact (mul_eq_zero.1 hd.symm).resolve_left hv1
    rw [if_pos h0, if_pos hw0]
  · have hw0 : w 0 ≠ 0 := by
      intro hw0
      rw [hw0, mul_zero] at hd
      have hw1 : w 1 = 0 := (mul_eq_zero.1 hd).resolve_left h0
      exact hw (by ext i; fin_cases i <;> simp [hw0, hw1])
    rw [if_neg h0, if_neg hw0]
    congr 1
    rw [mul_inv_eq_iff_eq_mul₀ h0]
    field_simp
    first
    | linear_combination hd
    | linear_combination -hd

theorem smul_of_proj {v w : Fin 2 → ZMod p} (hv : v ≠ 0) (hw : w ≠ 0) (h : proj v = proj w) :
    ∃ c : ZMod p, c ≠ 0 ∧ w = c • v := by
  unfold proj at h
  by_cases h0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun h1 => hv (by ext i; fin_cases i <;> simp [h0, h1])
    rw [if_pos h0] at h
    have hw0 : w 0 = 0 := by
      by_contra hw0; rw [if_neg hw0] at h; exact absurd h (by simp)
    have hw1 : w 1 ≠ 0 := fun h1 => hw (by ext i; fin_cases i <;> simp [hw0, h1])
    refine ⟨w 1 * (v 1)⁻¹, mul_ne_zero hw1 (inv_ne_zero hv1), ?_⟩
    ext i; fin_cases i
    · simp [h0, hw0]
    · simp [hv1]
  · have hw0 : w 0 ≠ 0 := by
      intro hw0; rw [if_neg h0, if_pos hw0] at h; exact absurd h (by simp)
    rw [if_neg h0, if_neg hw0, Option.some_inj] at h
    refine ⟨w 0 * (v 0)⁻¹, mul_ne_zero hw0 (inv_ne_zero h0), ?_⟩
    ext i; fin_cases i
    · simp [h0]
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
      rw [mul_inv_eq_iff_eq_mul₀ h0] at h
      rw [h]
      field_simp

/-! ## 2. The line a quaternion kills -/

variable (h2 : (2 : ZMod p) ≠ 0) (σ τ : ZMod p) (hst : σ ^ 2 + τ ^ 2 = -1)

/-- **The line of `x`**: the point of `ℙ¹(𝔽_ℓ)` of a nonzero vector that `Φ(x)` kills. -/
def qline (x : ℌ) : Option (ZMod p) :=
  proj (Classical.epsilon fun v : Fin 2 → ZMod p => v ≠ 0 ∧ (Phi h2 σ τ hst x).mulVec v = 0)

theorem ker_exists {x : ℌ} (hx : nrm x = p) : ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ (Phi h2 σ τ hst x).mulVec v = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mpr (by rw [Phi_det, hx]; simp)

theorem qline_spec {x : ℌ} (hx : nrm x = p) :
    (Classical.epsilon fun v : Fin 2 → ZMod p => v ≠ 0 ∧ (Phi h2 σ τ hst x).mulVec v = 0) ≠ 0 ∧
    (Phi h2 σ τ hst x).mulVec (Classical.epsilon fun v : Fin 2 → ZMod p => v ≠ 0 ∧ (Phi h2 σ τ hst x).mulVec v = 0) = 0 :=
  Classical.epsilon_spec (ker_exists h2 σ τ hst hx)

/-- The line of `x` is that of every nonzero vector it kills. -/
theorem qline_eq_proj {x : ℌ} (hx : nrm x = p) {w : Fin 2 → ZMod p} (hw : w ≠ 0)
    (hk : (Phi h2 σ τ hst x).mulVec w = 0) : qline h2 σ τ hst x = proj w := by
  obtain ⟨hv, hvk⟩ := qline_spec h2 σ τ hst hx
  exact proj_eq_of_det hv hw (det_of_ker (Phi_ne_zero h2 σ τ hst hx) hvk hk)

/-- **Two quaternions of norm `ℓ` kill the same line exactly when they differ by a unit on the left.** -/
theorem qline_eq_iff {x x' : ℌ} (hx : nrm x = p) (hx' : nrm x' = p) :
    qline h2 σ τ hst x = qline h2 σ τ hst x' ↔ ∃ c : ℌ, nrm c = 1 ∧ x' = c * x := by
  obtain ⟨hv, hvk⟩ := qline_spec h2 σ τ hst hx
  set v := Classical.epsilon fun v : Fin 2 → ZMod p => v ≠ 0 ∧ (Phi h2 σ τ hst x).mulVec v = 0
  constructor
  · intro h
    obtain ⟨hw, hwk⟩ := qline_spec h2 σ τ hst hx'
    have h1 : proj v = qline h2 σ τ hst x' := h
    rw [qline_eq_proj h2 σ τ hst hx' hw hwk] at h1
    obtain ⟨c, hc, hcw⟩ := smul_of_proj hv hw h1
    have hvk' : (Phi h2 σ τ hst x').mulVec v = 0 := by
      have := hwk
      rw [hcw, Matrix.mulVec_smul] at this
      exact (smul_eq_zero.1 this).resolve_left hc
    rcases assoc_or_coprime hpf.out hx hx' with h3 | ⟨a, b, h3⟩
    · exact h3
    · exfalso
      apply hv
      have := congrArg (fun z : ℌ => (Phi h2 σ τ hst z).mulVec v) h3
      simp only [map_one, Matrix.one_mulVec, map_add, map_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hvk, hvk',
        Matrix.mulVec_zero, add_zero] at this
      exact this
  · rintro ⟨c, hc, rfl⟩
    have hk : (Phi h2 σ τ hst (c * x)).mulVec v = 0 := by
      rw [map_mul, ← Matrix.mulVec_mulVec, hvk, Matrix.mulVec_zero]
    exact (qline_eq_proj h2 σ τ hst (by rw [nrm_mul, hc, hx, one_mul]) hv hk).symm

/-- A vector on a given line. -/
def lineVec : Option (ZMod p) → Fin 2 → ZMod p
  | none => ![0, 1]
  | some j => ![1, j]

theorem lineVec_ne (o : Option (ZMod p)) : lineVec o ≠ 0 := by
  cases o with
  | none => intro h; have := congrFun h 1; simp [lineVec] at this
  | some j => intro h; have := congrFun h 0; simp [lineVec] at this

theorem proj_lineVec (o : Option (ZMod p)) : proj (lineVec o) = o := by
  cases o with
  | none => simp [proj, lineVec]
  | some j => simp [proj, lineVec]

/-- **Every point of `ℙ¹(𝔽_ℓ)` is the line of a Hurwitz quaternion of norm `ℓ`.** -/
theorem qline_surj (o : Option (ZMod p)) : ∃ x ∈ S p, qline h2 σ τ hst x = o := by
  have hc := card_A h2 σ τ hst (lineVec o) (lineVec_ne o)
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (lt_of_lt_of_eq (by norm_num : 0 < 24) hc.symm)
  rw [Finset.mem_filter] at hx
  exact ⟨x, hx.1, by rw [qline_eq_proj h2 σ τ hst (mem_S.1 hx.1) (lineVec_ne o) hx.2, proj_lineVec]⟩

theorem ne_zero_of_nrm {x : ℌ} (hx : nrm x = p) : x ≠ 0 := by
  rintro rfl
  rw [nrm_eq_zero.mpr rfl] at hx
  exact hpf.out.ne_zero hx.symm

/-- **Each fibre of the line map is one unit orbit, of `24` quaternions.** -/
theorem qline_card_fibre (o : Option (ZMod p)) :
    ((S p).filter fun x => qline h2 σ τ hst x = o).card = 24 := by
  classical
  obtain ⟨x₀, hx₀, h₀⟩ := qline_surj h2 σ τ hst o
  have hx₀n := mem_S.1 hx₀
  have e : (S p).filter (fun x => qline h2 σ τ hst x = o) = (S 1).image (fun c => c * x₀) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hx, hxo⟩
      obtain ⟨c, hc, hcx⟩ := (qline_eq_iff h2 σ τ hst hx₀n (mem_S.1 hx)).1 (by rw [h₀, hxo])
      exact ⟨c, mem_S.2 hc, hcx.symm⟩
    · rintro ⟨c, hc, rfl⟩
      have hcx : nrm (c * x₀) = p := by rw [nrm_mul, mem_S.1 hc, hx₀n, one_mul]
      refine ⟨mem_S.2 hcx, ?_⟩
      rw [← h₀]
      exact ((qline_eq_iff h2 σ τ hst hx₀n hcx).2 ⟨c, mem_S.1 hc, rfl⟩).symm
  rw [e, Finset.card_image_of_injective, card_S_one]
  intro c c' h
  exact mul_right_cancel₀ (ne_zero_of_nrm hx₀n) h

/-! ## 3. The covers -/

/-- The cover of degree `ℓ` attached to a point of `ℙ¹(𝔽_ℓ)`: `∞ ↦ ℓ z`, `j ↦ (z + j)/ℓ`. -/
def coverPt (p : ℕ) : Option (ZMod p) → ℂ → ℂ
  | none, z => (p : ℂ) * z
  | some j, z => (z + (j.val : ℂ)) / p

/-- **The `ℓ + 1` points of `ℙ¹(𝔽_ℓ)` are the `ℓ + 1` covers of `coverOp`.** -/
theorem sum_coverPt (F : ℂ → ℂ) (z : ℂ) :
    ∑ o : Option (ZMod p), F (coverPt p o z) = RH.GravityLaw.HoleLattice.coverOp p F z := by
  have : NeZero p := ⟨hpf.out.ne_zero⟩
  rw [Fintype.sum_option, RH.GravityLaw.HoleLattice.coverOp]
  congr 1
  refine Finset.sum_nbij' (fun j : ZMod p => j.val) (fun n : ℕ => (n : ZMod p)) (fun j _ => ?_) (fun _ _ => Finset.mem_univ _)
    (fun j _ => ZMod.natCast_zmod_val j) (fun n hn => ?_) (fun j _ => rfl)
  · exact Finset.mem_range.2 (ZMod.val_lt j)
  · exact ZMod.val_cast_of_lt (Finset.mem_range.1 hn)

/-- **The sum over the covers of degree `ℓ` is the sum over the Hurwitz quaternions of norm `ℓ`**, divided by the `24` units. -/
theorem quaternion_cover_sum (F : ℂ → ℂ) (z : ℂ) :
    ∑ x ∈ S p, F (coverPt p (qline h2 σ τ hst x) z) = 24 * RH.GravityLaw.HoleLattice.coverOp p F z := by
  rw [Finset.sum_comp (fun o => F (coverPt p o z)) (qline h2 σ τ hst)]
  have himg : (S p).image (qline h2 σ τ hst) = Finset.univ := by
    refine Finset.eq_univ_of_forall fun o => ?_
    obtain ⟨x, hx, hxo⟩ := qline_surj h2 σ τ hst o
    exact Finset.mem_image.2 ⟨x, hx, hxo⟩
  rw [himg, ← sum_coverPt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [qline_card_fibre, nsmul_eq_mul]
  norm_num

open RH.BilliardBound in
/-- **The Hecke equation of a wave as a sum over the Hurwitz quaternions of norm `ℓ`.** -/
theorem quaternion_wave {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) {z : ℂ} (hz : 0 < z.im) :
    ∑ x ∈ S p, ψ (coverPt p (qline h2 σ τ hst x) z) = 24 * lam p * ψ z := by
  rw [quaternion_cover_sum, RH.GravityLaw.HoleLattice.wave_coverOp h hpf.out hz]
  ring

/-- **The Hurwitz quaternions of norm `ℓ` up to left units are the `ℓ + 1` covers of degree `ℓ`.** For every odd prime `ℓ` there are
a splitting `Φ : ℌ → M₂(𝔽_ℓ)` with `det Φ(x) = N x` and a map `qline : ℌ → ℙ¹(𝔽_ℓ)` sending each `x` of norm `ℓ` to the line that
`Φ(x)` kills, such that two quaternions of norm `ℓ` have the same line exactly when they differ by a unit, every line is reached by
exactly `24` of them, and for every `F` and `z`, `Σ_{N x = ℓ} F(coverPt ℓ (qline x) z) = 24 · coverOp ℓ F z`. -/
theorem hurwitz_covers (hp2 : p ≠ 2) :
    ∃ (Φ : ℌ →+* Matrix (Fin 2) (Fin 2) (ZMod p)) (cls : ℌ → Option (ZMod p)),
      (∀ x : ℌ, (Φ x).det = ((nrm x : ℕ) : ZMod p)) ∧
      (∀ x ∈ S p, ∀ v : Fin 2 → ZMod p, v ≠ 0 → (Φ x).mulVec v = 0 → cls x = proj v) ∧
      (∀ x ∈ S p, ∀ x' ∈ S p, cls x = cls x' ↔ ∃ c : ℌ, nrm c = 1 ∧ x' = c * x) ∧
      (∀ o : Option (ZMod p), ((S p).filter fun x => cls x = o).card = 24) ∧
      ∀ (F : ℂ → ℂ) (z : ℂ), ∑ x ∈ S p, F (coverPt p (cls x) z) = 24 * RH.GravityLaw.HoleLattice.coverOp p F z := by
  obtain ⟨σ, τ, hst⟩ := ZMod.sq_add_sq p (-1)
  have h2 := two_ne_zero_zmod (p := p) hp2
  exact ⟨Phi h2 σ τ hst, qline h2 σ τ hst, Phi_det h2 σ τ hst,
    fun x hx v hv hk => qline_eq_proj h2 σ τ hst (mem_S.1 hx) hv hk,
    fun x hx x' hx' => qline_eq_iff h2 σ τ hst (mem_S.1 hx) (mem_S.1 hx'),
    qline_card_fibre h2 σ τ hst, quaternion_cover_sum h2 σ τ hst⟩

end RH.TorusJoins

#print axioms RH.TorusJoins.qline_eq_iff
#print axioms RH.TorusJoins.qline_surj
#print axioms RH.TorusJoins.qline_card_fibre
#print axioms RH.TorusJoins.sum_coverPt
#print axioms RH.TorusJoins.quaternion_cover_sum
#print axioms RH.TorusJoins.quaternion_wave
#print axioms RH.TorusJoins.hurwitz_covers
