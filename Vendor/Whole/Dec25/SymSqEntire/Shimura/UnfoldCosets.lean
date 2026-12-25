import Vendor.Whole.Dec25.SymSqEntire.Shimura.UnfoldBounds

/-!
# The cosets `Γ_∞ \ Γ₀(4)` and the series `θ̄ E y^{1/2}`

At a point `z` off the lines `Re(gz) ∈ ℤ` (`generic4`, almost every point), the `g ∈ Γ₁(4)` with `0 < Re(gz) < 1` correspond
one-to-one to the rows `(0, 1)` and `(c, d)`, `c > 0`, `4 ∣ c`, `(c, d) = 1` (`exists_cosets`), and with
`h(w) = ψ(4w) θ̄(w) (Im w)^{u + 1/2}` the theta multiplier gives on the row `(c, d)`

  `h(gz) = ψ(4z) θ̄(z) y^{1/2} · κ(c, d) (cz + d)^{−1/2} (y/|cz + d|²)^u` (`stripFun_row`).

So `∑_{g ∈ Γ₁(4), 0 < Re gz < 1} h(gz) = ψ(4z) θ̄(z) y^{1/2} E(z, u)` (`tsum_cosets`).

**Used by name.** `ThetaMultiplier` as a hypothesis (`Interface.lean`), `jacobiTheta_two_add`,
`ModularGroup.bottom_row_surj`; `RH.BilliardBound.volume_line`. The pattern is `RH.BilliardBound.bijective_bot`
(`Vendor/Whole/Dec22/HartnollAdelic/ShimuraMellin.lean`), there for `GL₂(ℤ)` and the half strip. **New**: the statement for
`Γ₀(4)` and the theta factor.
-/

set_option autoImplicit false

namespace RH.GravityLaw.SymSqEntireProof.Shimura.Unfold

open MeasureTheory Set UpperHalfPlane RH.BilliardBound

open scoped MatrixGroups

/-! ## The factor on one row -/

theorem conj_epsD_inv (d : ℤ) : (starRingEnd ℂ) (epsD d)⁻¹ = epsD d := by
  unfold epsD
  split_ifs <;> simp

/-- `conj(v^{1/2}) / |v| = v^{−1/2}`. -/
theorem conj_sqrt {v : ℂ} (hv : v ≠ 0) :
    (starRingEnd ℂ) (v ^ (1 / 2 : ℂ)) = (‖v‖ : ℂ) * v ^ (-(1 / 2 : ℂ)) := by
  set r := v ^ (1 / 2 : ℂ) with hr
  have h2 : r ^ 2 = v := by
    have := Complex.cpow_nat_inv_pow v (n := 2) two_ne_zero
    rw [hr, one_div]
    exact_mod_cast this
  have hr0 : r ≠ 0 := by rintro h; rw [h] at h2; exact hv (by rw [← h2]; simp)
  have hn : ((‖v‖ : ℝ) : ℂ) = r * (starRingEnd ℂ) r := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← norm_pow, h2]
  rw [Complex.cpow_neg, ← hr, hn]
  field_simp

/-- **The theta factor on one row**: `θ̄(w) (Im w)^{u+1/2} = θ̄(z) y^{1/2} κ(c,d)(cz+d)^{−1/2}(y/|cz+d|²)^u`. -/
theorem theta_row (hT : ThetaMultiplier) {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 0 < c) (h4 : 4 ∣ c) {z : ℂ}
    (hz : 0 < z.im) (u : ℂ) :
    (starRingEnd ℂ) (theta (((a : ℂ) * z + b) / ((c : ℂ) * z + d))) *
        ((z.im / Complex.normSq ((c : ℂ) * z + d) : ℝ) : ℂ) ^ (u + 1 / 2) =
      (starRingEnd ℂ) (theta z) * ((√z.im : ℝ) : ℂ) * eisTerm z u (c, d) := by
  set v : ℂ := (c : ℂ) * z + d with hv
  have hvim : 0 < v.im := by
    have : v.im = c * z.im := by simp [hv]
    rw [this]; exact mul_pos (by exact_mod_cast hc) hz
  have hv0 : v ≠ 0 := by rintro h; rw [h] at hvim; simp at hvim
  have hN : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hns : Complex.normSq v = ‖v‖ ^ 2 := Complex.normSq_eq_norm_sq v
  have ht : 0 < z.im / Complex.normSq v := div_pos hz (Complex.normSq_pos.2 hv0)
  have hhalf : ((z.im / Complex.normSq v : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√z.im : ℝ) : ℂ) * (‖v‖ : ℂ)⁻¹ := by
    have e : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [e, ← Complex.ofReal_cpow ht.le, ← Real.sqrt_eq_rpow, hns, Real.sqrt_div hz.le, Real.sqrt_sq hN.le]
    push_cast
    rw [div_eq_mul_inv]
  rw [hT a b c d hdet hc h4 z hz, ← hv, Complex.cpow_add _ _ (by exact_mod_cast ht.ne'), hhalf]
  simp only [map_mul, conj_epsD_inv, map_intCast]
  rw [conj_sqrt hv0]
  have hNc : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [eisTerm, kappa, ← hv]
  field_simp

theorem theta_add_int (z : ℂ) (n : ℤ) : theta (z + n) = theta z := by
  have hp : Function.Periodic jacobiTheta (2 : ℂ) := fun τ => by rw [add_comm]; exact jacobiTheta_two_add τ
  have := hp.int_mul n (2 * z)
  rw [theta, theta, ← this]
  congr 1
  ring

/-- `ψ(4z)` is invariant under `Γ₀(4)`. -/
theorem psi_four_inv {ψ : ℂ → ℂ} (hinv : ∀ (γ : SL(2, ℤ)) (z : ℍ), ψ (γ • z : ℍ) = ψ z) {g : SL(2, ℤ)}
    (hg : 4 ∣ g 1 0) (z : ℍ) : ψ (4 * ((g • z : ℍ) : ℂ)) = ψ (4 * z) := by
  obtain ⟨k, hk⟩ := hg
  have hd := det_eq g
  rw [hk] at hd
  let g' : SL(2, ℤ) := ⟨!![g 0 0, 4 * g 0 1; k, g 1 1], by rw [Matrix.det_fin_two_of]; linear_combination hd⟩
  have hw : 0 < (4 * (z : ℂ)).im := by simpa using z.im_pos
  have h := hinv g' ⟨4 * z, hw⟩
  rw [coe_sl] at h
  rw [coe_sl, hk]
  have e : (4 : ℂ) * (((g 0 0 : ℤ) * (z : ℂ) + (g 0 1 : ℤ)) / (((4 * k : ℤ) : ℂ) * z + (g 1 1 : ℤ))) =
      ((g' 0 0 : ℤ) * (4 * (z : ℂ)) + (g' 0 1 : ℤ)) / ((g' 1 0 : ℤ) * (4 * (z : ℂ)) + (g' 1 1 : ℤ)) := by
    simp only [g', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val', Matrix.cons_val_fin_one]
    rw [← mul_div_assoc]
    push_cast
    congr 1 <;> ring
  rw [e]
  exact h

/-- The integrand of the strip at a point of `ℍ`. -/
noncomputable def hH (ψ : ℂ → ℂ) (u : ℂ) (w : ℍ) : ℂ :=
  ψ (4 * w) * (starRingEnd ℂ) (theta w) * ((w.im : ℝ) : ℂ) ^ (u + 1 / 2)

/-- The common factor `ψ(4z) θ̄(z) y^{1/2}`. -/
noncomputable def pre (ψ : ℂ → ℂ) (z : ℍ) : ℂ := ψ (4 * z) * (starRingEnd ℂ) (theta z) * ((√z.im : ℝ) : ℂ)

theorem hH_row (hT : ThetaMultiplier) {ψ : ℂ → ℂ} (hinv : ∀ (γ : SL(2, ℤ)) (z : ℍ), ψ (γ • z : ℍ) = ψ z)
    {g : SL(2, ℤ)} {c d : ℤ} (hc : 0 < c) (h4 : 4 ∣ c) (hr : (g 1 0 = c ∧ g 1 1 = d) ∨ (g 1 0 = -c ∧ g 1 1 = -d))
    (z : ℍ) (u : ℂ) : hH ψ u (g • z) = pre ψ z * eisTerm z u (c, d) := by
  have key : ∀ a b : ℤ, a * d - b * c = 1 →
      ((g • z : ℍ) : ℂ) = ((a : ℂ) * z + b) / ((c : ℂ) * z + d) →
      (g • z).im = z.im / Complex.normSq ((c : ℂ) * z + d) → 4 ∣ g 1 0 →
      hH ψ u (g • z) = pre ψ z * eisTerm z u (c, d) := by
    intro a b hdet e1 e2 h4g
    have h := theta_row hT hdet hc h4 (z := z) z.im_pos u
    rw [hH, psi_four_inv hinv h4g, e2, e1, mul_assoc]
    rw [show (z : ℂ).im = z.im from rfl] at h
    rw [h, pre]
    ring
  have hd := det_eq g
  rcases hr with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine key (g 0 0) (g 0 1) (by rw [← h0, ← h1]; exact hd) ?_ ?_ (by rwa [h0])
    · rw [coe_sl, h0, h1]
    · rw [im_sl, h0, h1]
  · refine key (-g 0 0) (-g 0 1) (by rw [h0, h1] at hd; linear_combination hd) ?_ ?_ (by rw [h0]; exact h4.neg_right)
    · rw [coe_sl, h0, h1, ← neg_div_neg_eq]
      push_cast
      congr 1 <;> ring
    · rw [im_sl, h0, h1, ← Complex.normSq_neg]
      push_cast
      congr 2
      ring

theorem hH_transl {ψ : ℂ → ℂ} (hinv : ∀ (γ : SL(2, ℤ)) (z : ℍ), ψ (γ • z : ℍ) = ψ z)
    {g : SL(2, ℤ)} (hg : g ∈ G4) (h0 : g 1 0 = 0) (z : ℍ) (u : ℂ) :
    hH ψ u (g • z) = pre ψ z * ((z.im : ℝ) : ℂ) ^ u := by
  obtain ⟨e0, e1⟩ := of_c_zero hg h0
  have e : ((g • z : ℍ) : ℂ) = (z : ℂ) + (g 0 1 : ℤ) := by rw [coe_sl, e0, e1, h0]; simp
  have hy : ((z.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  have hs : ((z.im : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√z.im : ℝ) : ℂ) := by
    have e : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [e, ← Complex.ofReal_cpow z.im_pos.le, ← Real.sqrt_eq_rpow]
  rw [hH, psi_four_inv hinv (by rw [h0]; exact dvd_zero 4), (re_of_c_zero hg h0 z).2, e, theta_add_int,
    Complex.cpow_add _ _ hy, hs, pre]
  ring

/-! ## The cosets -/

instance : Countable SL(2, ℤ) := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ)) Subtype.val_injective

theorem mul_bottom (g h : SL(2, ℤ)) (j : Fin 2) : (g * h) 1 j = g 1 0 * h 0 j + g 1 1 * h 1 j := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem inv_col (g : SL(2, ℤ)) : (g⁻¹) 0 0 = g 1 1 ∧ (g⁻¹) 1 0 = -g 1 0 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  constructor <;> simp

/-- The strip `0 < x < 1` in `ℍ`. -/
def stripH : Set ℍ := {w | 0 < w.re ∧ w.re < 1}

/-- The points none of whose images under `SL₂(ℤ)` lies on a line `Re = k`. -/
def generic4 : Set ℍ := {z | ∀ (g : SL(2, ℤ)) (k : ℤ), (g • z).re ≠ k}

theorem ae_generic4 : ∀ᵐ z : ℍ, z ∈ generic4 := by
  have hline : ∀ c : ℝ, volume {w : ℍ | w.re = c} = 0 := fun c => by
    apply volume_zero_of_image
    refine measure_mono_null ?_ (volume_line c)
    rintro _ ⟨w, hw, rfl⟩
    exact hw
  have hg : ∀ (g : SL(2, ℤ)) (k : ℤ), volume {z : ℍ | (g • z).re = k} = 0 := fun g k => by
    have e : {z : ℍ | (g • z).re = k} = (fun z => g • z) ⁻¹' {w : ℍ | w.re = k} := rfl
    rw [e, (measurePreserving_smul g (volume : Measure ℍ)).measure_preimage
      (measurableSet_eq_fun continuous_re.measurable measurable_const).nullMeasurableSet, hline]
  refine ae_iff.2 ?_
  have e : {z : ℍ | ¬z ∈ generic4} = ⋃ g : SL(2, ℤ), ⋃ k : ℤ, {z : ℍ | (g • z).re = k} := by
    ext z
    simp [generic4]
  rw [e]
  exact measure_iUnion_null fun g => measure_iUnion_null fun k => hg g k

/-- Two elements of `Γ₁(4)` with the same bottom row moving `z` into the strip agree. -/
theorem eq_of_row {g g' : SL(2, ℤ)} (hg : g ∈ G4) (hg' : g' ∈ G4) (h0 : g' 1 0 = g 1 0) (h1 : g' 1 1 = g 1 1) {z : ℍ}
    (hz : g • z ∈ stripH) (hz' : g' • z ∈ stripH) : g' = g := by
  have hm : g' * g⁻¹ ∈ G4 := mul_mem hg' (inv_mem hg)
  have hc : (g' * g⁻¹) 1 0 = 0 := by
    rw [mul_bottom, (inv_col g).1, (inv_col g).2, h0, h1]
    ring
  have hre := (re_of_c_zero hm hc (g • z)).1
  rw [mul_smul, inv_smul_smul] at hre
  obtain ⟨a1, a2⟩ := hz
  obtain ⟨b1, b2⟩ := hz'
  rw [hre] at b1 b2
  have hn : (g' * g⁻¹) 0 1 = 0 := by
    have a : ((-1 : ℤ) : ℝ) < ((g' * g⁻¹) 0 1 : ℤ) := by push_cast; linarith
    have b : (((g' * g⁻¹) 0 1 : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 a
    have := Int.cast_lt.1 b
    omega
  obtain ⟨e0, e1⟩ := of_c_zero hm hc
  have : g' * g⁻¹ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using e0
    · simpa using hn
    · simpa using hc
    · simpa using e1
  exact mul_inv_eq_one.1 this

theorem exists_row {z : ℍ} (hz : z ∈ generic4) {c d : ℤ} (h4 : 4 ∣ c) (hd : d % 4 = 1) (hcd : IsCoprime c d) :
    ∃ g ∈ G4, g 1 0 = c ∧ g 1 1 = d ∧ g • z ∈ stripH := by
  obtain ⟨g₀, -, hg₀⟩ := ModularGroup.bottom_row_surj (R := ℤ) (a := ![c, d]) (by simpa using hcd)
  have e0 : g₀ 1 0 = c := congrFun hg₀ 0
  have e1 : g₀ 1 1 = d := congrFun hg₀ 1
  have hm : g₀ ∈ G4 := (mem_G4 _).2 ⟨by rwa [e0], by rwa [e1]⟩
  set n : ℤ := -⌊(g₀ • z).re⌋ with hn
  refine ⟨tr n * g₀, mul_mem (tr_mem n) hm, ?_, ?_, ?_⟩
  · rw [mul_bottom, e0]; simp [tr]
  · rw [mul_bottom, e1]; simp [tr]
  · have hre : ((tr n * g₀) • z).re = (g₀ • z).re - ⌊(g₀ • z).re⌋ := by
      rw [mul_smul, (re_tr n _).1, hn]; push_cast; ring
    refine ⟨?_, ?_⟩ <;> rw [hre]
    · exact lt_of_le_of_ne (sub_nonneg.2 (Int.floor_le _)) fun h => hz g₀ _ (sub_eq_zero.1 h.symm)
    · linarith [Int.lt_floor_add_one (g₀ • z).re]

/-- The sign making `d ≡ 1 (mod 4)`. -/
def sgn4 (d : ℤ) : ℤ := if d % 4 = 1 then 1 else -1

theorem bottom_odd (p : bottomRows) : p.1.2 % 2 = 1 := by
  obtain ⟨⟨c, d⟩, -, ⟨k, hk⟩, a, b, hab⟩ := p
  dsimp only at *
  by_contra h
  have h2 : d = 2 * (d / 2) := by omega
  have : 2 * (a * (2 * k) + b * (d / 2)) = 1 := by rw [hk] at hab; linear_combination hab - b * h2
  omega

/-- **The cosets `Γ_∞ \ Γ₀(4)`**: at a generic point the elements of `Γ₁(4)` moving `z` into the strip are the images of an
injection from the rows: `none` for `(0, 1)`, and `±(c, d)` for `(c, d) ∈ bottomRows`. -/
theorem exists_cosets {z : ℍ} (hz : z ∈ generic4) : ∃ e : Option bottomRows → G4, Function.Injective e ∧
    (∀ o, (e o : SL(2, ℤ)) • z ∈ stripH) ∧ (∀ g : G4, (g : SL(2, ℤ)) • z ∈ stripH → g ∈ range e) ∧
    (e none : SL(2, ℤ)) 1 0 = 0 ∧
    ∀ p : bottomRows, ((e (some p) : SL(2, ℤ)) 1 0 = p.1.1 ∧ (e (some p) : SL(2, ℤ)) 1 1 = p.1.2) ∨
      ((e (some p) : SL(2, ℤ)) 1 0 = -p.1.1 ∧ (e (some p) : SL(2, ℤ)) 1 1 = -p.1.2) := by
  obtain ⟨g₀, hg₀, a0, a1, a2⟩ := exists_row hz (c := 0) (d := 1) (dvd_zero 4) (by norm_num) isCoprime_one_right
  have hs : ∀ p : bottomRows, ∃ g ∈ G4, g 1 0 = sgn4 p.1.2 * p.1.1 ∧ g 1 1 = sgn4 p.1.2 * p.1.2 ∧ g • z ∈ stripH := by
    intro p
    have hodd := bottom_odd p
    obtain ⟨-, h4, hcop⟩ := p.2
    refine exists_row hz (h4.mul_left _) ?_ ?_
    · unfold sgn4; split_ifs with h <;> omega
    · unfold sgn4
      split_ifs
      · simpa using hcop
      · simpa using hcop.neg_neg
  choose f hf f0 f1 f2 using hs
  have hrow : ∀ p : bottomRows, (f p 1 0 = p.1.1 ∧ f p 1 1 = p.1.2) ∨ (f p 1 0 = -p.1.1 ∧ f p 1 1 = -p.1.2) := by
    intro p
    rw [f0, f1]
    unfold sgn4
    split_ifs
    · left; simp
    · right; simp
  let e : Option bottomRows → G4 := fun o => o.elim ⟨g₀, hg₀⟩ fun p => ⟨f p, hf p⟩
  refine ⟨e, ?_, ?_, ?_, a0, hrow⟩
  · have hne : ∀ p : bottomRows, g₀ ≠ f p := fun p h => by
      have hp := p.2.1
      rcases hrow p with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [← h, a0] at h' <;> omega
    rintro (_ | p) (_ | q) h
    · rfl
    · exact absurd (congrArg Subtype.val h) (hne q)
    · exact absurd (congrArg Subtype.val h).symm (hne p)
    · have h' : f p = f q := congrArg Subtype.val h
      have hp := p.2.1
      have hq := q.2.1
      congr 1
      apply Subtype.ext
      rcases hrow p with ⟨r0, r1⟩ | ⟨r0, r1⟩ <;> rcases hrow q with ⟨s0, s1⟩ | ⟨s0, s1⟩ <;>
        rw [h'] at r0 r1 <;> apply Prod.ext <;> omega
  · rintro (_ | p)
    · exact a2
    · exact f2 p
  · intro g hgz
    obtain ⟨h4, hd⟩ := (mem_G4 _).1 g.2
    have hdet := det_eq (g : SL(2, ℤ))
    have hcop : IsCoprime ((g : SL(2, ℤ)) 1 0) ((g : SL(2, ℤ)) 1 1) :=
      ⟨-(g : SL(2, ℤ)) 0 1, (g : SL(2, ℤ)) 0 0, by linear_combination hdet⟩
    rcases lt_trichotomy ((g : SL(2, ℤ)) 1 0) 0 with hc | hc | hc
    · let p : bottomRows := ⟨(-(g : SL(2, ℤ)) 1 0, -(g : SL(2, ℤ)) 1 1), by
        refine ⟨?_, h4.neg_right, hcop.neg_neg⟩
        show 0 < -(g : SL(2, ℤ)) 1 0
        omega⟩
      have hsg : sgn4 p.1.2 = -1 := by
        show sgn4 (-(g : SL(2, ℤ)) 1 1) = -1
        unfold sgn4; rw [if_neg (by omega)]
      refine ⟨some p, Subtype.ext ?_⟩
      refine eq_of_row g.2 (hf p) ?_ ?_ hgz (f2 p)
      · refine (f0 p).trans ?_; rw [hsg]; simp [p]
      · refine (f1 p).trans ?_; rw [hsg]; simp [p]
    · refine ⟨none, Subtype.ext ?_⟩
      exact eq_of_row g.2 hg₀ (a0.trans hc.symm) (a1.trans (of_c_zero g.2 hc).2.symm) hgz a2
    · let p : bottomRows := ⟨((g : SL(2, ℤ)) 1 0, (g : SL(2, ℤ)) 1 1), ⟨hc, h4, hcop⟩⟩
      have hsg : sgn4 p.1.2 = 1 := by
        show sgn4 ((g : SL(2, ℤ)) 1 1) = 1
        unfold sgn4; rw [if_pos hd]
      refine ⟨some p, Subtype.ext ?_⟩
      refine eq_of_row g.2 (hf p) ?_ ?_ hgz (f2 p)
      · refine (f0 p).trans ?_; rw [hsg]; simp [p]
      · refine (f1 p).trans ?_; rw [hsg]; simp [p]

/-- **The series**: `∑_{g ∈ Γ₁(4), 0 < Re gz < 1} h(gz) = ψ(4z) θ̄(z) y^{1/2} E(z, u)`, wherever it converges. -/
theorem tsum_cosets (hT : ThetaMultiplier) {ψ : ℂ → ℂ} (hinv : ∀ (γ : SL(2, ℤ)) (z : ℍ), ψ (γ • z : ℍ) = ψ z)
    {z : ℍ} (hz : z ∈ generic4) (u : ℂ) (hs : Summable fun g : G4 => stripH.indicator (hH ψ u) (g • z)) :
    ∑' g : G4, stripH.indicator (hH ψ u) (g • z) = pre ψ z * eisHalf z u := by
  obtain ⟨e, he, hin, hall, h0, hrow⟩ := exists_cosets hz
  set F : G4 → ℂ := fun g => stripH.indicator (hH ψ u) (g • z) with hF
  have hsup : Function.support F ⊆ range e := by
    intro g hg
    refine hall g ?_
    by_contra hn
    exact hg (indicator_of_notMem hn _)
  have hFe : ∀ o, F (e o) = hH ψ u ((e o : SL(2, ℤ)) • z) := fun o => indicator_of_mem (hin o) _
  have hnone : F (e none) = pre ψ z * ((z.im : ℝ) : ℂ) ^ u := by
    rw [hFe]; exact hH_transl hinv (e none).2 h0 z u
  have hsome : ∀ p : bottomRows, F (e (some p)) = pre ψ z * eisTerm z u p := fun p => by
    rw [hFe]; exact hH_row hT hinv p.2.1 p.2.2.1 (hrow p) z u
  have hs' : Summable fun o => F (e o) := hs.comp_injective he
  rw [← he.tsum_eq hsup]
  have hsplit : ∑' o, F (e o) = F (e none) + ∑' p : bottomRows, F (e (some p)) := by
    have h1 := (hs'.comp_injective (Option.some_injective _)).hasSum
    have h2 : HasSum (fun o => F (e o)) (F (e none) + ∑' p : bottomRows, F (e (some p))) := by
      have := (Equiv.optionEquivSumPUnit.{0} bottomRows).symm.hasSum_iff (f := fun o => F (e o))
        (a := F (e none) + ∑' p : bottomRows, F (e (some p)))
      rw [← this, add_comm]
      refine HasSum.sum h1 ?_
      exact hasSum_unique _
    exact h2.tsum_eq
  rw [hsplit, hnone, tsum_congr hsome, tsum_mul_left, eisHalf, mul_add]
  rfl

end RH.GravityLaw.SymSqEntireProof.Shimura.Unfold

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.Unfold.exists_cosets
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.Unfold.tsum_cosets
