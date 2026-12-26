import Vendor.Whole.Dec25.PenroseTwistor.KerrTwistor
import Vendor.Whole.Dec25.WaveDoors.Band
import Vendor.Whole.Dec24.GravityLaw.Horizon.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Penrose's focusing, rotation, and the trapped light of a Hecke eigenvalue

Tom, 2026-12-25: "yeah lets see if we can prove some of his speculative stuff", "okay keep going".

**Penrose, 1965.** Light rays that begin to converge must focus within a bounded length (R. Penrose, *Gravitational collapse and
space-time singularities*; J. Senovilla and D. Garfinkle, arXiv:1410.5226). A trapped surface is one from which both families of light
rays converge; its rays must focus, and with the global hypotheses of the theorem space-time ends.

**What the tree had.** The Kerr metric `RH.QueensKerr.kerr`, the horizon polynomial `Del`, the complex distance `r − i a cos θ`
(`RH.PenroseTwistor`), the optical identity `2r B Bᵀ = B + Bᵀ` of the rotating hole in every dimension
(`RH.GravityLaw.MyersPerryVacuum.Pt.B_BT`), where `P` is the inverse of `r − J` with `J` antisymmetric, and the band `λ² ≤ 4q`
(`RH.WaveDoors.Band`). Nothing stated focusing or a trapped surface.

* **`penrose_focusing`**: if the expansion obeys `θ' = −θ²/2 − 2σ² − R` with `R ≥ 0` and `θ(0) < 0`, the ray cannot be followed for the
  length `2/|θ(0)|`. `focusing` is the same for `ρ = −θ/2`.
* `sachs_solution`, **`twist_never_focuses`**: with rotation `ρ` is complex, `ρ' = ρ²` is solved by `ρ₀/(1 − ρ₀ s)`, and the rays focus at a
  real length exactly when `ρ₀` is real.
* **`focus_iff_axis`**: in any number `n` of space dimensions the rays of a rotation `J` focus (`det (r − J) = 0` at a real `r`) exactly when
  `J` leaves a direction unrotated, and then at `r = 0` (`focus_at_zero`). **`odd_always_focuses`**: for odd `n` there is always such a
  direction. `even_can_avoid`: in two dimensions a rotation leaves none.
* `kerr_sachs`: for Kerr `ρ = −1/(r − i a cos θ)` solves Sachs's equation. `focusing_bound_kerr`: Penrose's bound at radius `r` is
  `r + a² cos²θ/r`, so it is attained in the equatorial plane, where the rays do reach the ring.
* `kerr_squares`, `out_null`, `in_null`, `out_in`: the two principal null directions of the tree's metric and their product.
  **`trapped_iff`**: both families converge, or both spread, exactly where `Del < 0`. `exists_trapped_iff`: there is such a radius exactly
  when `a² < M²`.
* **`band_iff_no_trapped`**, **`rp_iff_no_trapped`**: `λ² ≤ 4q` exactly when the hole `M = λ/4`, `a = √q/2` traps no light, and Ramanujan–
  Petersson for the waves is that statement at every wave and prime.

**Triviality check.** `penrose_focusing` is a comparison theorem with content. `odd_always_focuses` is `det J = 0` for odd antisymmetric `J`;
what is new is reading it as the ring. `band_iff_no_trapped` adds the trapping to `band_iff_no_two_horizons`: the discriminant is the same, so
it is a new shape of the bound and no progress on it.

What is not here: Raychaudhuri's equation is a hypothesis of `penrose_focusing`, not derived from a metric; the global half of Penrose's
theorem (a non-compact Cauchy surface, the boundary of the future) is not here, so no incompleteness is proved; `Trapped` does not choose
the direction of time, so it does not tell a black hole from a white one; the expansion of the principal directions is
`(∂_r Σ)/Σ`, with `√−g = Σ sin θ` taken from the literature.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PenroseFocusing

open Real Set

/-! ## 1. Rays that converge must focus -/

/-- **Focusing**: a function with `ρ' ≥ ρ²` and `ρ(0) > 0` cannot be followed for the length `1/ρ(0)`. -/
theorem focusing {f f' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hd : ∀ s ∈ Icc 0 L, HasDerivAt f (f' s) s)
    (hR : ∀ s ∈ Icc 0 L, f s ^ 2 ≤ f' s) (h0 : 0 < f 0) : L < 1 / f 0 := by
  have hc : ContinuousOn f (Icc 0 L) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Icc 0 L) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 L) hc
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(hd s (interior_subset hs)).deriv]
    exact (sq_nonneg _).trans (hR s (interior_subset hs))
  have hpos : ∀ s ∈ Icc 0 L, 0 < f s := fun s hs => h0.trans_le (hmono (left_mem_Icc.2 hL) hs hs.1)
  have hg : ∀ s ∈ Icc 0 L, HasDerivAt (fun s => s + (f s)⁻¹) (1 + -f' s / f s ^ 2) s := fun s hs =>
    (hasDerivAt_id s).add ((hd s hs).fun_inv (hpos s hs).ne')
  have hanti : AntitoneOn (fun s => s + (f s)⁻¹) (Icc 0 L) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 L) (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hg s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    have hs' := interior_subset hs
    rw [(hg s hs').deriv, neg_div]
    have : 1 ≤ f' s / f s ^ 2 := (one_le_div (pow_pos (hpos s hs') 2)).2 (hR s hs')
    linarith
  have h1 := hanti (left_mem_Icc.2 hL) (right_mem_Icc.2 hL) hL
  have h2 := inv_pos.2 (hpos L (right_mem_Icc.2 hL))
  simp only [zero_add] at h1
  rw [one_div]
  linarith

/-- **Penrose's focusing**: if the expansion of a bundle of light rays obeys Raychaudhuri's equation `θ' = −θ²/2 − 2σ² − R` with `R ≥ 0`,
and the rays begin to converge, `θ(0) < 0`, they cannot be followed for the length `2/|θ(0)|`. -/
theorem penrose_focusing {θ σ R : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hd : ∀ s ∈ Icc 0 L, HasDerivAt θ (-(θ s ^ 2) / 2 - 2 * σ s ^ 2 - R s) s) (hR : ∀ s ∈ Icc 0 L, 0 ≤ R s) (h0 : θ 0 < 0) :
    L < 2 / |θ 0| := by
  have h := focusing (f := fun s => -θ s / 2) (f' := fun s => -(-(θ s ^ 2) / 2 - 2 * σ s ^ 2 - R s) / 2) hL
    (fun s hs => ((hd s hs).fun_neg).div_const 2)
    (fun s hs => by have := hR s hs; have := sq_nonneg (σ s); nlinarith) (by linarith)
  rw [abs_of_neg h0]
  have e : 1 / (-θ 0 / 2) = 2 / -θ 0 := by
    have : -θ 0 ≠ 0 := by linarith
    field_simp
  rwa [e] at h

/-! ## 2. Rotation -/

/-- `ρ₀/(1 − ρ₀ s)` solves Sachs's equation `ρ' = ρ²`. -/
theorem sachs_solution {c : ℂ} {s : ℝ} (h : 1 - c * s ≠ 0) :
    HasDerivAt (fun s : ℝ => c / (1 - c * s)) ((c / (1 - c * s)) ^ 2) s := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - c * (s : ℂ)) (-(c * 1)) s :=
    ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul c).const_sub 1
  have h2 := (hasDerivAt_const s c).fun_div h1 h
  refine h2.congr_deriv ?_
  field_simp
  ring

/-- **Rotation prevents the focus**: `ρ₀/(1 − ρ₀ s)` is infinite at a real `s` exactly when `ρ₀` is real. For `ρ₀ ≠ 0`. -/
theorem twist_never_focuses {c : ℂ} (hc : c ≠ 0) : (∃ s : ℝ, 1 - c * s = 0) ↔ c.im = 0 := by
  constructor
  · rintro ⟨s, hs⟩
    have h1 : c * s = 1 := (sub_eq_zero.1 hs).symm
    have him := congrArg Complex.im h1
    have hre := congrArg Complex.re h1
    simp at him hre
    rcases him with h | h
    · exact h
    · rw [h] at hre; simp at hre
  · intro h
    have hre : c = (c.re : ℂ) := Complex.ext (by simp) (by simp [h])
    have hne : c.re ≠ 0 := fun h0 => hc (by rw [hre, h0]; simp)
    refine ⟨c.re⁻¹, ?_⟩
    rw [hre, Complex.ofReal_re, ← Complex.ofReal_mul, mul_inv_cancel₀ hne]
    simp

section Matrix

open Matrix

variable {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}

theorem skew_quadratic (hJ : Jᵀ = -J) (x : Fin n → ℝ) : x ⬝ᵥ J *ᵥ x = 0 := by
  have h : x ⬝ᵥ J *ᵥ x = -(x ⬝ᵥ J *ᵥ x) := by
    conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, hJ, neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

/-- **The rays of a rotation can focus only at `r = 0`**. -/
theorem focus_at_zero (hJ : Jᵀ = -J) {r : ℝ} (h : (r • (1 : Matrix (Fin n) (Fin n) ℝ) - J).det = 0) : r = 0 := by
  obtain ⟨x, hx, h1⟩ := exists_mulVec_eq_zero_iff.2 h
  have h2 : x ⬝ᵥ (r • (1 : Matrix (Fin n) (Fin n) ℝ) - J) *ᵥ x = r * (x ⬝ᵥ x) := by
    rw [sub_mulVec, dotProduct_sub, skew_quadratic hJ, sub_zero, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [h1, dotProduct_zero] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_right fun h3 => hx (dotProduct_self_eq_zero.1 h3)

/-- **The rays focus exactly when the rotation leaves a direction unrotated.** -/
theorem focus_iff_axis (hJ : Jᵀ = -J) :
    (∃ r : ℝ, (r • (1 : Matrix (Fin n) (Fin n) ℝ) - J).det = 0) ↔ ∃ x ≠ 0, J *ᵥ x = 0 := by
  constructor
  · rintro ⟨r, h⟩
    obtain rfl := focus_at_zero hJ h
    obtain ⟨x, hx, h1⟩ := exists_mulVec_eq_zero_iff.2 h
    refine ⟨x, hx, ?_⟩
    rw [zero_smul, zero_sub, neg_mulVec, neg_eq_zero] at h1
    exact h1
  · rintro ⟨x, hx, h1⟩
    refine ⟨0, exists_mulVec_eq_zero_iff.1 ⟨x, hx, ?_⟩⟩
    rw [zero_smul, zero_sub, neg_mulVec, h1, neg_zero]

/-- **In an odd number of space dimensions every rotation leaves an axis, so the rays always focus**. -/
theorem odd_always_focuses (hn : Odd n) (hJ : Jᵀ = -J) : ∃ r : ℝ, (r • (1 : Matrix (Fin n) (Fin n) ℝ) - J).det = 0 := by
  refine (focus_iff_axis hJ).2 (exists_mulVec_eq_zero_iff.2 ?_)
  have h : J.det = -J.det := by
    conv_lhs => rw [← det_transpose, hJ, det_neg, Fintype.card_fin, hn.neg_one_pow]
    ring
  linarith

/-- The rotation of the plane at the rate `a`. -/
def planeRot (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, -a; a, 0]

theorem planeRot_skew (a : ℝ) : (planeRot a)ᵀ = -planeRot a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planeRot]

/-- **In two dimensions a rotation at any rate `a ≠ 0` leaves no axis, and the rays never focus**. -/
theorem even_can_avoid {a : ℝ} (ha : a ≠ 0) :
    ¬ ∃ r : ℝ, (r • (1 : Matrix (Fin 2) (Fin 2) ℝ) - planeRot a).det = 0 := by
  rw [focus_iff_axis (planeRot_skew a)]
  rintro ⟨x, hx, h⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [planeRot, mulVec, dotProduct, Fin.sum_univ_two, ha] at h0 h1
  exact hx (by ext i; fin_cases i <;> simp [h0, h1])

end Matrix

/-! ## 3. The Kerr hole -/

open RH.QueensKerr RH.GravityLaw.Horizon

variable {M a r θ : ℝ}

/-- `Σ = r² + a² cos²θ`. -/
def Sig (a r θ : ℝ) : ℝ := r ^ 2 + a ^ 2 * cos θ ^ 2

theorem Sig_pos (hr : r ≠ 0) : 0 < Sig a r θ := by
  have := sq_pos_of_ne_zero hr
  unfold Sig; positivity

/-- **Kerr's rays solve Sachs's equation**: `ρ = −1/(r − i a cos θ)`, the inverse of the complex distance, has `∂_r ρ = ρ²`. -/
theorem kerr_sachs (h : (r : ℂ) - Complex.I * (a * cos θ : ℝ) ≠ 0) :
    HasDerivAt (fun r : ℝ => -1 / ((r : ℂ) - Complex.I * (a * cos θ : ℝ))) ((-1 / ((r : ℂ) - Complex.I * (a * cos θ : ℝ))) ^ 2) r := by
  have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) - Complex.I * (a * cos θ : ℝ)) 1 r :=
    (Complex.ofRealCLM.hasDerivAt (x := r)).sub_const _
  refine ((hasDerivAt_const r (-1 : ℂ)).fun_div h1 h).congr_deriv ?_
  field_simp
  ring

/-- The expansion of the principal direction with `ṙ = 1`: `(∂_r Σ)/Σ`. -/
def expansion (a r θ : ℝ) : ℝ := deriv (fun r => Sig a r θ) r / Sig a r θ

theorem expansion_eq (a r θ : ℝ) : expansion a r θ = 2 * r / Sig a r θ := by
  have h : HasDerivAt (fun r => Sig a r θ) (2 * r) r := by
    have := (hasDerivAt_pow 2 r).add_const (a ^ 2 * cos θ ^ 2)
    simpa [Sig] using this
  rw [expansion, h.deriv]

/-- **Penrose's bound for Kerr's rays at radius `r`** is `r + a² cos²θ/r`: the distance to the ring, attained in the equatorial plane. -/
theorem focusing_bound_kerr (hr : 0 < r) : 2 / expansion a r θ = r + a ^ 2 * cos θ ^ 2 / r := by
  have h := Sig_pos (a := a) (θ := θ) hr.ne'
  rw [expansion_eq]
  field_simp
  unfold Sig
  ring

/-- The tree's Kerr metric at `dθ = 0` as a sum of squares:
`−(Δ/Σ)(dt − a sin²θ dφ)² + (Σ/Δ) dr² + (sin²θ/Σ)((r² + a²) dφ − a dt)²`. -/
theorem kerr_squares (hr : r ≠ 0) (dt dr dφ : ℝ) : kerr M a r θ dt dr 0 dφ =
    -(Del M a r / Sig a r θ) * (dt - a * sin θ ^ 2 * dφ) ^ 2 + Sig a r θ / Del M a r * dr ^ 2 +
      sin θ ^ 2 / Sig a r θ * ((r ^ 2 + a ^ 2) * dφ - a * dt) ^ 2 := by
  have hS : r ^ 2 + a ^ 2 * cos θ ^ 2 ≠ 0 := (Sig_pos (a := a) (θ := θ) hr).ne'
  have hs : sin θ ^ 2 = 1 - cos θ ^ 2 := by rw [sin_sq]
  unfold kerr Sig Del
  rw [hs]
  generalize (r ^ 2 + a ^ 2 * cos θ ^ 2) / (r ^ 2 - 2 * M * r + a ^ 2) = w
  field_simp
  ring

/-- The metric on `x` times the time part and `y` times the radial part of the principal directions: `(y² − x²) Σ/Δ`. -/
theorem kerr_pair (hr : r ≠ 0) (hD : Del M a r ≠ 0) (x y : ℝ) :
    kerr M a r θ (x * ((r ^ 2 + a ^ 2) / Del M a r)) y 0 (x * (a / Del M a r)) = (y ^ 2 - x ^ 2) * Sig a r θ / Del M a r := by
  have hS := (Sig_pos (a := a) (θ := θ) hr).ne'
  have h1 : x * ((r ^ 2 + a ^ 2) / Del M a r) - a * sin θ ^ 2 * (x * (a / Del M a r)) = x * Sig a r θ / Del M a r := by
    rw [sin_sq, Sig]; ring
  have h2 : (r ^ 2 + a ^ 2) * (x * (a / Del M a r)) - a * (x * ((r ^ 2 + a ^ 2) / Del M a r)) = 0 := by ring
  rw [kerr_squares hr, h1, h2]
  field_simp
  ring

/-- **The outgoing principal direction** `((r² + a²)/Δ, 1, 0, a/Δ)` is null. -/
theorem out_null (hr : r ≠ 0) (hD : Del M a r ≠ 0) :
    kerr M a r θ ((r ^ 2 + a ^ 2) / Del M a r) 1 0 (a / Del M a r) = 0 := by
  have h := kerr_pair (M := M) (a := a) (θ := θ) hr hD 1 1
  simpa using h

/-- **The ingoing principal direction** `((r² + a²)/Δ, −1, 0, a/Δ)` is null. -/
theorem in_null (hr : r ≠ 0) (hD : Del M a r ≠ 0) :
    kerr M a r θ ((r ^ 2 + a ^ 2) / Del M a r) (-1) 0 (a / Del M a r) = 0 := by
  have h := kerr_pair (M := M) (a := a) (θ := θ) hr hD 1 (-1)
  simpa using h

/-- The metric product of the outgoing direction with `e` times the ingoing one, by polarisation of the tree's metric. -/
def outIn (M a r θ e : ℝ) : ℝ :=
  (kerr M a r θ ((1 + e) * ((r ^ 2 + a ^ 2) / Del M a r)) (1 - e) 0 ((1 + e) * (a / Del M a r)) -
    kerr M a r θ (1 * ((r ^ 2 + a ^ 2) / Del M a r)) 1 0 (1 * (a / Del M a r)) -
    kerr M a r θ (e * ((r ^ 2 + a ^ 2) / Del M a r)) (-e) 0 (e * (a / Del M a r))) / 2

/-- The product is `−2 e Σ/Δ`. -/
theorem out_in (e : ℝ) (hr : r ≠ 0) (hD : Del M a r ≠ 0) : outIn M a r θ e = -2 * e * Sig a r θ / Del M a r := by
  unfold outIn
  rw [kerr_pair hr hD, kerr_pair hr hD, kerr_pair hr hD]
  ring

/-- **Light is trapped** at `(r, θ)`: the two principal null directions, taken with the same direction of time (negative product), have
expansions of the same sign, so both families converge or both spread. -/
def Trapped (M a r θ : ℝ) : Prop :=
  ∃ e : ℝ, outIn M a r θ e < 0 ∧ 0 < expansion a r θ * (e * -expansion a r θ)

/-- **Light is trapped exactly where `Δ < 0`**, between the horizons. -/
theorem trapped_iff (hr : r ≠ 0) (hD : Del M a r ≠ 0) : Trapped M a r θ ↔ Del M a r < 0 := by
  have hS := Sig_pos (a := a) (θ := θ) hr
  have hE : 0 < expansion a r θ ^ 2 := by
    rw [expansion_eq]; exact sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero hr) hS.ne')
  have key : ∀ e : ℝ, 0 < expansion a r θ * (e * -expansion a r θ) ↔ e < 0 := fun e => by
    rw [show expansion a r θ * (e * -expansion a r θ) = -e * expansion a r θ ^ 2 by ring, mul_pos_iff_of_pos_right hE]
    exact neg_pos
  constructor
  · rintro ⟨e, h1, h2⟩
    have he := (key e).1 h2
    rw [out_in e hr hD] at h1
    by_contra hneg
    have hp : 0 < Del M a r := lt_of_le_of_ne (not_lt.1 hneg) hD.symm
    have : 0 < -2 * e * Sig a r θ / Del M a r := div_pos (mul_pos (by linarith) hS) hp
    linarith
  · intro h
    refine ⟨-1, ?_, (key _).2 (by norm_num)⟩
    rw [out_in _ hr hD]
    exact div_neg_of_pos_of_neg (by linarith) h

/-- **A hole traps light at some radius exactly when `a² < M²`.** -/
theorem exists_trapped_iff (M a θ : ℝ) :
    (∃ r : ℝ, r ≠ 0 ∧ Del M a r ≠ 0 ∧ Trapped M a r θ) ↔ a ^ 2 < M ^ 2 := by
  constructor
  · rintro ⟨r, hr, hD, h⟩
    have h1 := (trapped_iff hr hD).1 h
    unfold Del at h1
    nlinarith [sq_nonneg (r - M)]
  · intro h
    have hM : M ≠ 0 := by
      rintro rfl
      nlinarith [sq_nonneg a]
    have hD : Del M a M < 0 := by unfold Del; nlinarith
    exact ⟨M, hM, hD.ne, (trapped_iff hM hD.ne).2 hD⟩

/-! ## 4. Hecke eigenvalues -/

open RH.WaveDoors RH.GravityLaw.WaveRamanujan RH.BilliardBound

/-- **Ramanujan's bound says the eigenvalue's hole traps no light.** -/
theorem band_iff_no_trapped {l q : ℝ} (hq : 0 ≤ q) (θ : ℝ) :
    Band l q ↔ ¬ ∃ r : ℝ, r ≠ 0 ∧ Del (l / 4) (√q / 2) r ≠ 0 ∧ Trapped (l / 4) (√q / 2) r θ := by
  rw [exists_trapped_iff, not_lt, div_pow, div_pow, Real.sq_sqrt hq, Band]
  constructor <;> intro h <;> linarith

/-- **Ramanujan–Petersson for the waves**: at every wave and prime, the hole of the eigenvalue traps no light. -/
theorem rp_iff_no_trapped (θ : ℝ) : RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime →
      ¬ ∃ r : ℝ, r ≠ 0 ∧ Del ((lam p).re / 4) (√(p : ℝ) / 2) r ≠ 0 ∧ Trapped ((lam p).re / 4) (√(p : ℝ) / 2) r θ :=
  rp_iff_shape (fun l q => ¬ ∃ r : ℝ, r ≠ 0 ∧ Del (l / 4) (√q / 2) r ≠ 0 ∧ Trapped (l / 4) (√q / 2) r θ)
    fun _ p _ => band_iff_no_trapped (Nat.cast_nonneg p) θ

end RH.PenroseFocusing

#print axioms RH.PenroseFocusing.focusing
#print axioms RH.PenroseFocusing.penrose_focusing
#print axioms RH.PenroseFocusing.sachs_solution
#print axioms RH.PenroseFocusing.twist_never_focuses
#print axioms RH.PenroseFocusing.focus_iff_axis
#print axioms RH.PenroseFocusing.odd_always_focuses
#print axioms RH.PenroseFocusing.even_can_avoid
#print axioms RH.PenroseFocusing.kerr_sachs
#print axioms RH.PenroseFocusing.focusing_bound_kerr
#print axioms RH.PenroseFocusing.out_in
#print axioms RH.PenroseFocusing.trapped_iff
#print axioms RH.PenroseFocusing.exists_trapped_iff
#print axioms RH.PenroseFocusing.band_iff_no_trapped
#print axioms RH.PenroseFocusing.rp_iff_no_trapped
