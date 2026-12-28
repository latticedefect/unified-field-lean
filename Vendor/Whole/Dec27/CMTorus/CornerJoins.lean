import Vendor.Whole.Dec27.CMTorus.AlgebraicEnd

/-!
# The corners are the Hodge locus: holes, Eichler's terms, Turok's universes and the SU(3) torus

Tom, 2026-12-27, after the Hodge locus: "yeah should write up and wire those connections". The corners `ρ` and `i`, used
since the 14th (Eichler's terms, Turok's two universes, the SU(3) torus at `ρ`), are points of the Hodge locus; the
complex multiplication that makes an over-extremal hole and the extra algebraic class on `E × E` are one thing.

**The hole and the class are one thing.**
* **`endo_quadratic`**: every endomorphism `α` of every torus `ℂ/(ℤτ + ℤ)` satisfies `α² − tα + d = 0` with integers
  (the characteristic polynomial of its matrix on `(τ, 1)`). **`endo_hole`**, **`endo_overExtremal`**: if `α` is not real,
  `t = 2 Re α`, `d = |α|²`, `t² < 4d`, and the hole `M = t/4`, `a = √d/2` has no real horizon.
* **`attractor_mem_endSet`**, `attractor_mul`, **`charpoly_holeMat`**: conversely the Frobenius root of an integral
  over-extremal hole, `RH.FabricEntropy.attractor t d`, is an endomorphism of its own torus, its matrix on the periods is
  `[[t, 1], [−d, 0]]`, and its characteristic polynomial is `4` times the hole's horizon function.
* **`overExtremal_iff_hodge_locus`**: for integers `t`, `d ≥ 0`, the hole is over-extremal exactly when some `τ ∈ ℍ` is a
  root of `τ² − tτ + d`, is an endomorphism of `E_τ`, and has `NS(E_τ × E_τ)` of rank 4.

**Eichler's terms.** **`eichler_terms_on_locus`**: every term `(s, n)`, `s² < 4n`, of the trace formula
(`RH.CMCorners.eichler_term_attractor`) is a point of the Hodge locus whose root is an endomorphism of its torus;
**`eichler_one_corners_on_locus`**: the `n = 1` terms are `i`, `e^{2πi/3}`, `e^{iπ/3}` (`attractor_I`, `attractor_ρ`,
`attractor_one_one`).

**Turok's two universes.** `RH.CMCorners` cited `j(i) = 1728`, `j(ρ) = 0` ("Mathlib has no `j`-function on `ℍ`"). The FLT
body's `PeriodPair.jLattice` is the `j` of a lattice (`= E₄³/Δ` on `ofTau τ`, `PeriodPair.jLattice_ofTau`).
**`G_eq_zero_of_unit`**: a unit `u` of the lattice with `uⁿ ≠ 1` kills `G_n`; so **`jLattice_I`** `= 1728` (`i⁶ = −1`
kills `g₃`) and **`jLattice_rho`** `= 0` (`ρ⁴ = −ρ` kills `g₂`). **`turok_corners`**: Turok's `x = 0` and `x = 3`
universes (`jTurok_values`, `turokX_neg_one`, `turokX_eq_three` at `m = ρ`) have the `j` of `E_i` and `E_ρ`, both on the
Hodge locus.

**The SU(3) torus.** **`su3_end_zeta`**: at `ρ` every period is an endomorphism and its degree is `m² + mn + n²`, so the
lattice sum of the SU(3) torus is `Σ_{α ∈ End(E_ρ) ∖ 0} deg(α)^{−s} = 6 ζ_{ℚ(ζ₃)}(s)`; **`su3_torus_end_zeta`**: the area
transform of the SU(3) Yang–Mills torus is `(2π√3)^s/3 · 3(√3/2π)^s Γ(s) ζ_{ℚ(ζ₃)}(s) − Γ(s) 3^s ζ(2s)`, the Dedekind
zeta of the endomorphism field of the Hodge-locus curve less its edge.

**Every torus.** **`hodgeHyp_tau`**, **`weil_tau`**: the degree form of any `τ` is `|mτ + n|²`, so the tree's `HodgeHyp`
holds on `End ⊕ U` at every `τ`, and the Weil bound is `(2 Re α)² ≤ 4|α|²`; at the CM `τ` this is all of `NS`
(`hodge_locus`).

**Used by name.** `RH.FabricEntropy.{attractor, attractor_root, attractor_im_pos}`; `RH.CMCorners.{attractor_I,
attractor_ρ, eichler_term_attractor, jTurok, jTurok_values, turokX, turokX_neg_one, turokX_eq_three}`;
`RH.HeckeHoles.{kerrDelta, kerrDelta_hole, hole_no_horizon_iff}`; `RH.EisensteinTorus.{rho, hasSum_lattice, eisStar_rho,
su3Torus_eq_eisStar}`; `RH.EisensteinCount.dedekindZeta_eq_leta0`; `PeriodPair.{ofTau, G, g₂, g₃, jLattice,
discriminant_ne_zero}`; `RH.CMTorus.{rho_sq, weil_ns, hodgeHyp_ns}` and this folder's `HodgeLocus`, `AlgebraicEnd`.

**Triviality check.** `endo_quadratic` is the characteristic polynomial (one identity); the hole statements are the
discriminant; `weil_tau` is `Re² ≤ |·|²` read through the Hodge route. What is not by construction: the identification of
three objects defined in different files (the hole's Frobenius root, the torus's endomorphism, the extra class of `NS`),
`jLattice_I` and `jLattice_rho`, which turn two cited values of `RH.CMCorners` into theorems from the lattice symmetry,
and `su3_end_zeta`, which reads the SU(3) torus's spectrum as the zeta function of an endomorphism ring.

**Not here.** That `j` is a complete invariant (the FLT body has the converse direction,
`PeriodPair.lattice_eq_of_g2_eq_of_g3_eq`, not used); the unit groups `±1, ±i` and the sixth roots as the stabilizers of
`RH.CMCorners.corner_weights`; anything in codimension `≥ 2`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CMTorus.HodgeLocus

open Complex

-- an import makes `Classical.decEq` and `Classical.propDecidable` global instances; the matrix lemmas and
-- `hasSum_lattice` use the computable ones
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. A CM endomorphism is an integral over-extremal hole -/

/-- **Every endomorphism satisfies an integral monic quadratic**: with `α = rτ + s`, `ατ = pτ + q`,
`α² − (p + s)α + (ps − qr) = 0`. -/
theorem endo_quadratic {τ α : ℂ} (h : α ∈ endSet τ) : ∃ t d : ℤ, α ^ 2 - t * α + d = 0 := by
  obtain ⟨⟨r, s, hr⟩, ⟨p, q, hp⟩⟩ := h
  refine ⟨p + s, p * s - q * r, ?_⟩
  push_cast
  linear_combination (α - p) * hr + (r : ℂ) * hp

/-- **A non-real endomorphism is the Frobenius root of an integral over-extremal hole**: `t = 2 Re α`, `d = |α|²`,
`t² < 4d`. -/
theorem endo_hole {τ α : ℂ} (h : α ∈ endSet τ) (hα : α.im ≠ 0) :
    ∃ t d : ℤ, t ^ 2 < 4 * d ∧ α ^ 2 - t * α + d = 0 ∧ (t : ℝ) = 2 * α.re ∧ (d : ℝ) = Complex.normSq α := by
  obtain ⟨t, d, hq⟩ := endo_quadratic h
  have hre : α.re ^ 2 - α.im ^ 2 - t * α.re + d = 0 := by
    have := congrArg Complex.re hq
    simp [pow_two] at this
    linear_combination this
  have him : (2 * α.re - t) * α.im = 0 := by
    have := congrArg Complex.im hq
    simp [pow_two] at this
    linear_combination this
  have ht : (t : ℝ) = 2 * α.re := by
    have := (mul_eq_zero.1 him).resolve_right hα
    linarith
  have hd : (d : ℝ) = Complex.normSq α := by
    rw [Complex.normSq_apply]
    rw [ht] at hre
    linear_combination hre
  refine ⟨t, d, ?_, hq, ht, hd⟩
  have hpos : 0 < α.im ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hα))
  have : ((t : ℝ)) ^ 2 < 4 * d := by
    rw [ht, hd, Complex.normSq_apply]
    nlinarith
  exact_mod_cast this

/-- **The hole of a non-real endomorphism is over-extremal**: `M = 2Re α/4`, `a = |α|/2` has no real horizon. -/
theorem endo_overExtremal {τ α : ℂ} (h : α ∈ endSet τ) (hα : α.im ≠ 0) :
    ∀ r : ℝ, RH.HeckeHoles.kerrDelta (2 * α.re / 4) (√(Complex.normSq α) / 2) r ≠ 0 := by
  obtain ⟨t, d, htd, -, ht, hd⟩ := endo_hole h hα
  rw [RH.HeckeHoles.hole_no_horizon_iff (Complex.normSq_nonneg α), ← ht, ← hd]
  exact_mod_cast htd

/-- **The Frobenius root of an integral over-extremal hole is an endomorphism of its own torus**: `τ·τ = tτ − d`. -/
theorem attractor_mem_endSet {t d : ℤ} (h : t ^ 2 < 4 * d) :
    RH.FabricEntropy.attractor t d ∈ endSet (RH.FabricEntropy.attractor t d) := by
  have hr := RH.FabricEntropy.attractor_root (A := (t : ℝ)) (q := (d : ℝ)) (by exact_mod_cast h.le)
  refine ⟨⟨1, 0, by push_cast; ring⟩, ⟨t, -d, ?_⟩⟩
  push_cast at hr ⊢
  linear_combination hr

/-- **Multiplication by the root on the periods**: `τ(aτ + b) = (ta + b)τ − da`, the matrix `[[t, 1], [−d, 0]]`. -/
theorem attractor_mul {t d : ℤ} (h : t ^ 2 < 4 * d) (a b : ℤ) :
    RH.FabricEntropy.attractor t d * ((a : ℂ) * RH.FabricEntropy.attractor t d + b) =
      ((t * a + b : ℤ) : ℂ) * RH.FabricEntropy.attractor t d + ((-d * a : ℤ) : ℂ) := by
  have hr := RH.FabricEntropy.attractor_root (A := (t : ℝ)) (q := (d : ℝ)) (by exact_mod_cast h.le)
  push_cast at hr ⊢
  linear_combination (a : ℂ) * hr

/-- The matrix of multiplication by the root of `X² − tX + d` on the periods `(τ, 1)`. -/
def holeMat (t d : ℤ) : Matrix (Fin 2) (Fin 2) ℝ := !![(t : ℝ), 1; -d, 0]

/-- **Its characteristic polynomial is the hole**: `det(μ − holeMat) = 4 Δ(μ/2)` for `M = t/4`, `a = √d/2`. -/
theorem charpoly_holeMat (t d : ℤ) (hd : 0 ≤ d) (μ : ℝ) :
    (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - holeMat t d).det =
      4 * RH.HeckeHoles.kerrDelta ((t : ℝ) / 4) (√(d : ℝ) / 2) (μ / 2) := by
  rw [RH.HeckeHoles.kerrDelta_hole (by exact_mod_cast hd), Matrix.det_fin_two]
  simp only [holeMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
  norm_num
  ring

/-- **Over-extremal is the Hodge locus**: for integers `t`, `d ≥ 0` the hole `M = t/4`, `a = √d/2` has no real horizon
exactly when a root `τ` of `X² − tX + d` lies in `ℍ`, is an endomorphism of its torus `E_τ`, and `NS(E_τ × E_τ)` has
rank 4. -/
theorem overExtremal_iff_hodge_locus (t d : ℤ) (hd : 0 ≤ d) :
    (∀ r : ℝ, RH.HeckeHoles.kerrDelta ((t : ℝ) / 4) (√(d : ℝ) / 2) r ≠ 0) ↔
      ∃ τ : ℂ, 0 < τ.im ∧ τ ^ 2 - t * τ + d = 0 ∧ τ ∈ endSet τ ∧ nsRank τ = 4 := by
  rw [RH.HeckeHoles.hole_no_horizon_iff (by exact_mod_cast hd)]
  constructor
  · intro h
    have h' : t ^ 2 < 4 * d := by exact_mod_cast h
    have hr := RH.FabricEntropy.attractor_root (A := (t : ℝ)) (q := (d : ℝ)) (by exact_mod_cast h'.le)
    have him := RH.FabricEntropy.attractor_im_pos (A := (t : ℝ)) (q := (d : ℝ)) (by exact_mod_cast h')
    refine ⟨_, him, by push_cast at hr ⊢; linear_combination hr, attractor_mem_endSet h', nsRank_attractor h'⟩
  · rintro ⟨τ, hτ, hroot, -, -⟩
    have hneg := disc_neg hτ.ne' (a := 1) (b := -t) (c := d) one_ne_zero
      (by push_cast; linear_combination hroot)
    have : t ^ 2 < 4 * d := by nlinarith [hneg]
    exact_mod_cast this

/-! ## 2. Eichler's terms -/

/-- **Every term of Eichler's trace formula is on the Hodge locus**: for `s² < 4n` the CM point of the term
(`RH.CMCorners.eichler_term_attractor`) is an endomorphism of its torus, and `NS` of that torus has rank 4. -/
theorem eichler_terms_on_locus {s : ℤ} {n : ℕ} (h : s ^ 2 < 4 * n) :
    RH.FabricEntropy.attractor s n ∈ endSet (RH.FabricEntropy.attractor s n) ∧
      nsRank (RH.FabricEntropy.attractor s n) = 4 := by
  have h' : s ^ 2 < 4 * (n : ℤ) := by exact_mod_cast h
  have e : ((n : ℤ) : ℝ) = (n : ℝ) := Int.cast_natCast n
  have h1 := attractor_mem_endSet h'
  have h2 := nsRank_attractor h'
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

theorem attractor_one_one : RH.FabricEntropy.attractor 1 1 = (RH.EisensteinTorus.rho : ℂ) := by
  show (⟨1 / 2, √(4 * 1 - 1 ^ 2) / 2⟩ : ℂ) = 1 / 2 + (Real.sqrt 3 / 2) * Complex.I
  apply Complex.ext <;> norm_num

/-- **The `n = 1` terms are the corners, all on the locus**: `i`, `e^{2πi/3}` (Mathlib's `ρ`) and `e^{iπ/3}`. -/
theorem eichler_one_corners_on_locus :
    nsRank ((UpperHalfPlane.I : UpperHalfPlane) : ℂ) = 4 ∧ nsRank ((UpperHalfPlane.ρ : UpperHalfPlane) : ℂ) = 4 ∧
      nsRank (RH.EisensteinTorus.rho : ℂ) = 4 := by
  refine ⟨?_, ?_, nsRank_rho⟩
  · rw [← RH.CMCorners.attractor_I]
    simpa using (eichler_terms_on_locus (s := 0) (n := 1) (by norm_num)).2
  · rw [← RH.CMCorners.attractor_ρ]
    simpa using (eichler_terms_on_locus (s := -1) (n := 1) (by norm_num)).2

/-! ## 3. Turok's two universes: `j` from the lattice -/

/-- **A unit of the lattice kills `G_n`**: if `u` and `v = u⁻¹` carry the lattice into itself and `uⁿ ≠ 1`, then
`G_n = Σ l⁻ⁿ = u⁻ⁿ G_n` forces `G_n = 0`. -/
theorem G_eq_zero_of_unit (L : PeriodPair) {u v : ℂ} (huv : u * v = 1)
    (hu : ∀ w ∈ L.lattice, u * w ∈ L.lattice) (hv : ∀ w ∈ L.lattice, v * w ∈ L.lattice) (n : ℕ) (hn : u ^ n ≠ 1) :
    L.G n = 0 := by
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun l => ⟨u * l, hu l l.2⟩
      invFun := fun l => ⟨v * l, hv l l.2⟩
      left_inv := fun l => by
        ext
        show v * (u * (l : ℂ)) = l
        rw [← mul_assoc, mul_comm v u, huv, one_mul]
      right_inv := fun l => by
        ext
        show u * (v * (l : ℂ)) = l
        rw [← mul_assoc, huv, one_mul] }
  have h1 : L.G n = ∑' l : L.lattice, ((u * (l : ℂ)) ^ n)⁻¹ := by
    unfold PeriodPair.G
    exact (e.tsum_eq (fun l : L.lattice => ((l : ℂ) ^ n)⁻¹)).symm
  have h2 : ∑' l : L.lattice, ((u * (l : ℂ)) ^ n)⁻¹ = (u ^ n)⁻¹ * L.G n := by
    unfold PeriodPair.G
    rw [← tsum_mul_left]
    congr 1
    ext l
    rw [mul_pow, mul_inv]
  rw [h2] at h1
  have h3 : (1 - (u ^ n)⁻¹) * L.G n = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd (inv_eq_one.1 (sub_eq_zero.1 h).symm) hn
  · exact h

theorem periods_I_mul {u : ℂ} (hu : u ∈ endSet Complex.I) (w : ℂ)
    (hw : w ∈ (PeriodPair.ofTau UpperHalfPlane.I).lattice) : u * w ∈ (PeriodPair.ofTau UpperHalfPlane.I).lattice := by
  rw [mem_lattice_ofTau_iff, UpperHalfPlane.coe_I] at hw ⊢
  exact (mem_endSet_iff _ u).1 hu w hw

theorem periods_rho_mul {u : ℂ} (hu : u ∈ endSet (RH.EisensteinTorus.rho : ℂ)) (w : ℂ)
    (hw : w ∈ (PeriodPair.ofTau RH.EisensteinTorus.rho).lattice) :
    u * w ∈ (PeriodPair.ofTau RH.EisensteinTorus.rho).lattice := by
  rw [mem_lattice_ofTau_iff] at hw ⊢
  exact (mem_endSet_iff _ u).1 hu w hw

/-- **`g₃(ℤi + ℤ) = 0`**: the unit `i` has `i⁶ = −1`. -/
theorem g₃_I : (PeriodPair.ofTau UpperHalfPlane.I).g₃ = 0 := by
  have hI : Complex.I ∈ endSet Complex.I := by rw [endSet_I]; exact isPeriod_self _
  have hnI : -Complex.I ∈ endSet Complex.I := by rw [endSet_I]; exact ⟨-1, 0, by push_cast; ring⟩
  have h6 : Complex.I ^ 6 ≠ 1 := by
    rw [show Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 by ring, Complex.I_sq]; norm_num
  have hG := G_eq_zero_of_unit (PeriodPair.ofTau UpperHalfPlane.I) (u := Complex.I) (v := -Complex.I)
    (by rw [mul_neg, Complex.I_mul_I, neg_neg]) (periods_I_mul hI) (periods_I_mul hnI) 6 h6
  rw [PeriodPair.g₃, hG, mul_zero]

/-- **`j(i) = 1728`** for the lattice `j` of the FLT body (`= E₄³/Δ` at `i`). -/
theorem jLattice_I : (PeriodPair.ofTau UpperHalfPlane.I).jLattice = 1728 := by
  have hd := PeriodPair.discriminant_ne_zero (PeriodPair.ofTau UpperHalfPlane.I)
  unfold PeriodPair.DiscriminantNeZero at hd
  rw [g₃_I] at hd
  have hg : (PeriodPair.ofTau UpperHalfPlane.I).g₂ ^ 3 ≠ 0 := by simpa using hd
  unfold PeriodPair.jLattice
  rw [g₃_I]
  field_simp
  ring

/-- `ρ⁴ = −ρ` (`ρ³ = −1`). -/
theorem rho_pow_four : (RH.EisensteinTorus.rho : ℂ) ^ 4 = -(RH.EisensteinTorus.rho : ℂ) := by
  linear_combination ((RH.EisensteinTorus.rho : ℂ) * ((RH.EisensteinTorus.rho : ℂ) + 1)) * RH.CMTorus.rho_sq

/-- **`g₂(ℤρ + ℤ) = 0`**: the unit `ρ` has `ρ⁴ = −ρ ≠ 1`. -/
theorem g₂_rho : (PeriodPair.ofTau RH.EisensteinTorus.rho).g₂ = 0 := by
  have hr : (RH.EisensteinTorus.rho : ℂ) ∈ endSet (RH.EisensteinTorus.rho : ℂ) := by
    rw [endSet_rho]; exact isPeriod_self _
  have hr' : 1 - (RH.EisensteinTorus.rho : ℂ) ∈ endSet (RH.EisensteinTorus.rho : ℂ) := by
    rw [endSet_rho]; exact ⟨-1, 1, by push_cast; ring⟩
  have h4 : (RH.EisensteinTorus.rho : ℂ) ^ 4 ≠ 1 := by
    rw [rho_pow_four]
    intro h
    have := congrArg Complex.im h
    simp at this
    exact (UpperHalfPlane.im_pos RH.EisensteinTorus.rho).ne' this
  have hG := G_eq_zero_of_unit (PeriodPair.ofTau RH.EisensteinTorus.rho) (u := (RH.EisensteinTorus.rho : ℂ))
    (v := 1 - (RH.EisensteinTorus.rho : ℂ)) (by linear_combination -RH.CMTorus.rho_sq) (periods_rho_mul hr)
    (periods_rho_mul hr') 4 h4
  rw [PeriodPair.g₂, hG, mul_zero]

/-- **`j(ρ) = 0`** for the lattice `j` of the FLT body. -/
theorem jLattice_rho : (PeriodPair.ofTau RH.EisensteinTorus.rho).jLattice = 0 := by
  unfold PeriodPair.jLattice
  rw [g₂_rho]
  simp

/-- **Turok's two universes are the two corners of the Hodge locus**: his `x = 0` universe (`m = −1`) has `j = 1728`,
the `j` of `E_i`; his `x = 3` universe (`m = ρ`) has `j = 0`, the `j` of `E_ρ`; both tori have `NS` of rank 4. -/
theorem turok_corners :
    RH.CMCorners.turokX (-1 : ℂ) = 0 ∧ RH.CMCorners.jTurok (0 : ℂ) = (PeriodPair.ofTau UpperHalfPlane.I).jLattice ∧
      RH.CMCorners.turokX (RH.EisensteinTorus.rho : ℂ) = 3 ∧
      RH.CMCorners.jTurok (3 : ℂ) = (PeriodPair.ofTau RH.EisensteinTorus.rho).jLattice ∧
      nsRank ((UpperHalfPlane.I : UpperHalfPlane) : ℂ) = 4 ∧ nsRank (RH.EisensteinTorus.rho : ℂ) = 4 := by
  have hρ0 : (RH.EisensteinTorus.rho : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    exact (UpperHalfPlane.im_pos RH.EisensteinTorus.rho).ne' this
  refine ⟨RH.CMCorners.turokX_neg_one, ?_, RH.CMCorners.turokX_eq_three hρ0
    (by linear_combination RH.CMTorus.rho_sq), ?_, eichler_one_corners_on_locus.1, nsRank_rho⟩
  · rw [jLattice_I]; norm_num [RH.CMCorners.jTurok]
  · rw [jLattice_rho]; norm_num [RH.CMCorners.jTurok]

/-! ## 4. The SU(3) torus is the zeta function of `End(E_ρ)` -/

/-- The degree of the period `mρ + n` is `m² + mn + n²`. -/
theorem normSq_period_rho (m n : ℤ) :
    Complex.normSq ((m : ℂ) * RH.EisensteinTorus.rho + n) = ((m ^ 2 + m * n + n ^ 2 : ℤ) : ℝ) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc : ((RH.EisensteinTorus.rho : UpperHalfPlane) : ℂ) = ⟨1 / 2, Real.sqrt 3 / 2⟩ := by
    apply Complex.ext
    · exact RH.EisensteinTorus.rho_re
    · exact RH.EisensteinTorus.rho_im
  rw [hc, Complex.normSq_apply]
  simp
  linear_combination ((m : ℝ) ^ 2 / 4) * h3

variable (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- **The lattice sum of the SU(3) torus is the zeta function of `End(E_ρ)`**: every period `mρ + n` is an endomorphism of
`E_ρ`, and `Σ_{α ≠ 0} deg(α)^{−s} = 6 ζ_{ℚ(ζ₃)}(s)` for `Re s > 1`. -/
theorem su3_end_zeta {s : ℂ} (hs : 1 < s.re) :
    (∀ p : ℤ × ℤ, (p.1 : ℂ) * RH.EisensteinTorus.rho + p.2 ∈ endSet (RH.EisensteinTorus.rho : ℂ)) ∧
      HasSum (fun p : ℤ × ℤ => if p = 0 then 0 else
        ((Complex.normSq ((p.1 : ℂ) * RH.EisensteinTorus.rho + p.2) : ℝ) : ℂ) ^ (-s))
        (6 * NumberField.dedekindZeta K s) := by
  refine ⟨fun p => by rw [endSet_rho]; exact ⟨p.1, p.2, rfl⟩, ?_⟩
  rw [RH.EisensteinCount.dedekindZeta_eq_leta0 (K := K) hs]
  refine (RH.EisensteinTorus.hasSum_lattice hs).congr_fun fun p => ?_
  rw [normSq_period_rho]
  push_cast
  rfl

/-- **The SU(3) Yang–Mills torus is the Dedekind zeta of the endomorphism field of `E_ρ`, less its edge**: for
`Re s > 1` its area transform is `(2π√3)^s/3 · 3(√3/2π)^s Γ(s) ζ_{ℚ(ζ₃)}(s) − Γ(s) 3^s ζ(2s)`. -/
theorem su3_torus_end_zeta {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t => ((Real.exp (-t) * RH.SU3Torus.su3Torus t : ℝ) : ℂ)) s =
      ((2 * Real.pi * Real.sqrt 3 : ℝ) : ℂ) ^ s / 3 *
          (3 * ((Real.sqrt 3 / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s * NumberField.dedekindZeta K s) -
        Complex.Gamma s * 3 ^ s * riemannZeta (2 * s) := by
  rw [RH.EisensteinTorus.su3Torus_eq_eisStar hs, RH.EisensteinTorus.eisStar_rho hs,
    RH.EisensteinCount.dedekindZeta_eq_leta0 (K := K) hs]

/-! ## 5. Every torus -/

/-- The degree form of `τ` is `|mτ + n|²`. -/
theorem deg_tau (τ : ℂ) (x : ℝ × ℝ) :
    RH.CMTorus.deg (Complex.normSq τ) (2 * τ.re) 1 x = Complex.normSq ((x.1 : ℂ) * τ + x.2) := by
  unfold RH.CMTorus.deg
  simp [Complex.normSq_apply]
  ring

/-- **The tree's Hodge hypothesis on `End ⊕ U` at every `τ`.** At the CM `τ` this lattice is all of `NS(E_τ × E_τ)`. -/
theorem hodgeHyp_tau (τ : ℂ) :
    RH.WeilCS.HodgeHyp (RH.CMTorus.ns (Complex.normSq τ) (2 * τ.re) 1) (RH.CMTorus.fib₁ + RH.CMTorus.fib₂) :=
  RH.CMTorus.hodgeHyp_ns fun x => by rw [deg_tau]; exact Complex.normSq_nonneg _

/-- **The Weil bound at every `τ`**: for the period `α = mτ + n`, `(2 Re α)² ≤ 4|α|²`, through the tree's Hodge route. -/
theorem weil_tau (τ : ℂ) (m n : ℝ) :
    (2 * ((m : ℂ) * τ + n).re) ^ 2 ≤ 4 * Complex.normSq ((m : ℂ) * τ + n) := by
  have h := RH.CMTorus.weil_ns (A := Complex.normSq τ) (B := 2 * τ.re) (C := 1)
    (fun x => by rw [deg_tau]; exact Complex.normSq_nonneg _) rfl (m, n)
  rw [deg_tau] at h
  have e : RH.CMTorus.tr (Complex.normSq τ) (2 * τ.re) 1 (m, n) = 2 * ((m : ℂ) * τ + n).re := by
    simp [RH.CMTorus.tr, RH.CMTorus.endForm_apply, RH.CMTorus.idE]
    ring
  rw [e] at h
  exact h

end RH.CMTorus.HodgeLocus
