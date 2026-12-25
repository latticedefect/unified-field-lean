import Vendor.Whole.Dec23.QueensKerr.ErgoMetric

/-!
# Penrose's twistors and the Kerr hole

Tom, 2026-12-25: "yeah lets see if we can prove some of his speculative stuff".

**Penrose.** A point `(u, ζ, ζ', v)` of complexified flat space and a direction `Y` of light through it make the twistor
`(Y, ζ − Y v, u + Y ζ')`. The Kerr theorem: a holomorphic function `Φ` of the twistor, set to zero, gives a field of light directions
`Y` that is geodesic and free of shear. For Kerr's hole `Φ` is a quadric (R. Penrose, *Twistor algebra*, 1967; the quadric in these
coordinates from A. Burinskii, arXiv:gr-qc/0212048).

* **`kerr_theorem`**: for every `Φ` differentiable at the twistor and every differentiable `Y` with `Φ = 0` near a point, where `Φ` moves
  with `Y`, the two derivatives `∂_v Y + Y ∂_ζ Y` and `∂_ζ' Y − Y ∂_u Y` vanish: `Y` is constant along its own plane of twistor space.
* `kerrFun a`, **`kerr_shear_free`**: Kerr's quadric, and the two equations for its roots at every point off the ring.
* `complex_distance`: the discriminant is `x² + y² + (z − ia)² = (r − i a cos θ)²`, a square: Kerr's hole is a point mass seen from a
  complex distance. `quadric_roots`: so the two principal light directions are rational in the coordinates.
  `distance_eq_zero_iff`: they meet exactly on the ring `r = 0`, `a cos θ = 0`.
* **`kerr_dt_eq_re`**: the tree's Kerr metric (`RH.QueensKerr.kerr`) has `g_tt = Re (2M/(r − i a cos θ)) − 1`, Schwarzschild's `2M/r − 1`
  at that complex distance.
* `hecke_on_equator`, `ramanujan_iff_outside_ring`: on the hole of a Hecke eigenvalue (`M = λ/4`, `a = √q/2`) the light directions at the
  equatorial point at distance `q/λ = a²/M` are the Frobenius roots over `√q`, times `i`; the bound `|λ| ≤ 2√q` says the point is not
  inside the ring.

**Triviality check.** `kerr_theorem` has content (it is the easy half of the Kerr theorem; the converse, that every such field comes from
some `Φ`, is not here). `hecke_on_equator` is one quadratic written in the other's coordinates: a dictionary, no new bound.

What is not here: that the vanishing of these two derivatives is the vanishing of the shear and of the geodesic curvature is the
Newman–Penrose reading of them, taken from the sources; the curved metric is joined only through `g_tt`; no cohomology of twistor space.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PenroseTwistor

open Complex Filter Topology

/-- Points of complexified flat space, `(u, ζ, ζ', v)`. -/
abbrev Pt := ℂ × ℂ × ℂ × ℂ

/-- The twistor of a point and a light direction: `(Y, ζ − Y v, u + Y ζ')`. -/
def twistor (p : Pt) (Y : ℂ) : ℂ × ℂ × ℂ := (Y, p.2.1 - Y * p.2.2.2, p.1 + Y * p.2.2.1)

/-- **The Kerr theorem** (the half that makes congruences). If `Φ` vanishes on the twistors of `Y` near `p`, and `Φ` moves with `Y` at `p`,
then `∂_v Y + Y ∂_ζ Y = 0` and `∂_ζ' Y − Y ∂_u Y = 0` at `p`. -/
theorem kerr_theorem {Φ : ℂ × ℂ × ℂ → ℂ} {Y : Pt → ℂ} {p : Pt} {Φ' : ℂ × ℂ × ℂ →L[ℂ] ℂ} {Y' : Pt →L[ℂ] ℂ}
    (hΦ : HasFDerivAt Φ Φ' (twistor p (Y p))) (hY : HasFDerivAt Y Y' p)
    (h0 : ∀ᶠ q in 𝓝 p, Φ (twistor q (Y q)) = 0) (hD : Φ' (1, -p.2.2.2, p.2.2.1) ≠ 0) :
    Y' (0, Y p, 0, 1) = 0 ∧ Y' (-Y p, 0, 1, 0) = 0 := by
  have hu : HasFDerivAt (fun q : Pt => q.1) (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × ℂ)) p := hasFDerivAt_fst
  have hr : HasFDerivAt (fun q : Pt => q.2) (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ)) p := hasFDerivAt_snd
  have hz : HasFDerivAt (fun q : Pt => q.2.1) _ p := (hasFDerivAt_fst (p := p.2)).comp p hr
  have hr2 : HasFDerivAt (fun q : Pt => q.2.2) _ p := (hasFDerivAt_snd (p := p.2)).comp p hr
  have hz' : HasFDerivAt (fun q : Pt => q.2.2.1) _ p := (hasFDerivAt_fst (p := p.2.2)).comp p hr2
  have hv : HasFDerivAt (fun q : Pt => q.2.2.2) _ p := (hasFDerivAt_snd (p := p.2.2)).comp p hr2
  have hT := hY.prodMk ((hz.sub (hY.mul hv)).prodMk (hu.add (hY.mul hz')))
  have hc := HasFDerivAt.comp p (g := Φ) (f := fun q : Pt => twistor q (Y q)) hΦ hT
  have hzero : HasFDerivAt (Φ ∘ fun q : Pt => twistor q (Y q)) (0 : Pt →L[ℂ] ℂ) p :=
    (hasFDerivAt_const (0 : ℂ) p).congr_of_eventuallyEq h0
  have e := hc.unique hzero
  have key : ∀ w : Pt, w.2.1 - Y p * w.2.2.2 = 0 → w.1 + Y p * w.2.2.1 = 0 → Y' w = 0 := by
    intro w h1 h2
    have e1 := DFunLike.congr_fun e w
    have e2 : Φ' (Y' w, w.2.1 - (Y p * w.2.2.2 + p.2.2.2 * Y' w), w.1 + (Y p * w.2.2.1 + p.2.2.1 * Y' w)) = 0 := by
      simpa using e1
    have e3 : ((Y' w, w.2.1 - (Y p * w.2.2.2 + p.2.2.2 * Y' w), w.1 + (Y p * w.2.2.1 + p.2.2.1 * Y' w)) : ℂ × ℂ × ℂ) =
        Y' w • ((1, -p.2.2.2, p.2.2.1) : ℂ × ℂ × ℂ) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp
      · simp only [Prod.smul_mk, smul_eq_mul]; linear_combination h1
      · simp only [Prod.smul_mk, smul_eq_mul]; linear_combination h2
    rw [e3, map_smul, smul_eq_mul] at e2
    exact (mul_eq_zero.1 e2).resolve_right hD
  exact ⟨key _ (by simp) (by simp), key _ (by simp) (by simp)⟩

/-! ## Kerr's quadric -/

/-- Kerr's twistor function: `λ₁ − Y λ₂ + √2 i a Y`. -/
def kerrFun (a : ℝ) (T : ℂ × ℂ × ℂ) : ℂ := T.2.1 - T.1 * T.2.2 + (√2 : ℝ) * I * a * T.1

/-- The quadric in Cartesian coordinates: `(x − iy) Y² + 2 (z − ia) Y − (x + iy)`. -/
def quadric (a x y z : ℝ) (Y : ℂ) : ℂ := (x - I * y) * Y ^ 2 + 2 * (z - I * a) * Y - (x + I * y)

/-- The null coordinates of the point `(t, x, y, z)`. -/
def nullPt (t x y z : ℝ) : Pt := ((z + t) / (√2 : ℝ), (x + I * y) / (√2 : ℝ), (x - I * y) / (√2 : ℝ), (z - t) / (√2 : ℝ))

theorem sqrt_two_sq : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem sqrt_two_ne : ((√2 : ℝ) : ℂ) ≠ 0 := by
  intro h; have := sqrt_two_sq; rw [h] at this; norm_num at this

theorem kerrFun_eq_quadric (a t x y z : ℝ) (Y : ℂ) :
    kerrFun a (twistor (nullPt t x y z) Y) = -(quadric a x y z Y) / (√2 : ℝ) := by
  have h := sqrt_two_sq
  have h0 := sqrt_two_ne
  unfold kerrFun twistor nullPt quadric
  field_simp
  linear_combination (I * a * Y) * h

theorem hasFDerivAt_kerrFun (a : ℝ) (T : ℂ × ℂ × ℂ) : ∃ Φ' : ℂ × ℂ × ℂ →L[ℂ] ℂ, HasFDerivAt (kerrFun a) Φ' T ∧
    ∀ w, Φ' w = w.2.1 - (T.1 * w.2.2 + T.2.2 * w.1) + (√2 : ℝ) * I * a * w.1 := by
  have h1 : HasFDerivAt (fun q : ℂ × ℂ × ℂ => q.1) (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)) T := hasFDerivAt_fst
  have hr : HasFDerivAt (fun q : ℂ × ℂ × ℂ => q.2) (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)) T := hasFDerivAt_snd
  have h2 : HasFDerivAt (fun q : ℂ × ℂ × ℂ => q.2.1) _ T := (hasFDerivAt_fst (p := T.2)).comp T hr
  have h3 : HasFDerivAt (fun q : ℂ × ℂ × ℂ => q.2.2) _ T := (hasFDerivAt_snd (p := T.2)).comp T hr
  exact ⟨_, (h2.sub (h1.mul h3)).add (h1.const_mul ((√2 : ℝ) * I * a)), fun w => by simp⟩

/-- **The light directions of Kerr's quadric satisfy the two equations of the Kerr theorem off the ring**: at every point where the
discriminant `(u + v − √2 i a)² + 4 ζ ζ'` is not zero. -/
theorem kerr_shear_free {a : ℝ} {Y : Pt → ℂ} {p : Pt} {Y' : Pt →L[ℂ] ℂ} (hY : HasFDerivAt Y Y' p)
    (h0 : ∀ᶠ q in 𝓝 p, kerrFun a (twistor q (Y q)) = 0)
    (hD : (p.1 + p.2.2.2 - (√2 : ℝ) * I * a) ^ 2 + 4 * p.2.1 * p.2.2.1 ≠ 0) :
    Y' (0, Y p, 0, 1) = 0 ∧ Y' (-Y p, 0, 1, 0) = 0 := by
  obtain ⟨Φ', hΦ, he⟩ := hasFDerivAt_kerrFun a (twistor p (Y p))
  refine kerr_theorem hΦ hY h0 ?_
  rw [he]
  intro h
  apply hD
  have h1 := h0.self_of_nhds
  simp only [kerrFun, twistor] at h1 h
  linear_combination (-(p.1 + p.2.2.2 - (√2 : ℝ) * I * a) - 2 * Y p * p.2.2.1) * h + 4 * p.2.2.1 * h1

/-! ## The complex distance -/

/-- The discriminant of the quadric is `4 (x² + y² + (z − ia)²)`. -/
theorem quadric_disc (a x y z : ℝ) :
    (2 * ((z : ℂ) - I * a)) ^ 2 + 4 * (x - I * y) * (x + I * y) = 4 * ((x : ℂ) ^ 2 + y ^ 2 + (z - I * a) ^ 2) := by
  linear_combination (-4 * (y : ℂ) ^ 2) * I_sq

/-- **The complex distance**: in Kerr's coordinates `x² + y² = (r² + a²) sin²θ`, `z = r cos θ`, the discriminant is the square of
`r − i a cos θ`. -/
theorem complex_distance {a x y z r θ : ℝ} (hxy : x ^ 2 + y ^ 2 = (r ^ 2 + a ^ 2) * Real.sin θ ^ 2) (hz : z = r * Real.cos θ) :
    (x : ℂ) ^ 2 + y ^ 2 + (z - I * a) ^ 2 = (r - I * (a * Real.cos θ : ℝ)) ^ 2 := by
  have hxy' : (x : ℂ) ^ 2 + y ^ 2 = (r ^ 2 + a ^ 2) * (Real.sin θ : ℂ) ^ 2 := by exact_mod_cast hxy
  have hs : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq θ
  subst hz
  push_cast at *
  linear_combination hxy' + ((r : ℂ) ^ 2 + a ^ 2) * hs + ((a : ℂ) ^ 2 * (1 - Complex.cos θ ^ 2)) * I_sq

/-- **The two principal light directions**: `(x − iy) Y + (z − ia) = ± (r − i a cos θ)`. -/
theorem quadric_roots {a x y z r θ : ℝ} (hxy : x ^ 2 + y ^ 2 = (r ^ 2 + a ^ 2) * Real.sin θ ^ 2) (hz : z = r * Real.cos θ)
    (h0 : (x : ℂ) - I * y ≠ 0) (Y : ℂ) :
    quadric a x y z Y = 0 ↔ (x - I * y) * Y + (z - I * a) = r - I * (a * Real.cos θ : ℝ) ∨
      (x - I * y) * Y + (z - I * a) = -(r - I * (a * Real.cos θ : ℝ)) := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, ← complex_distance hxy hz]
  have e : ((x - I * y) * Y + (z - I * a)) ^ 2 - ((x : ℂ) ^ 2 + y ^ 2 + (z - I * a) ^ 2) =
      (x - I * y) * quadric a x y z Y := by
    unfold quadric
    linear_combination (-(y : ℂ) ^ 2) * I_sq
  rw [← sub_eq_zero (a := ((x - I * y) * Y + (z - I * a)) ^ 2), e, mul_eq_zero, or_iff_right h0]

/-- **The two directions meet exactly on the ring**. -/
theorem distance_eq_zero_iff (a r θ : ℝ) : (r : ℂ) - I * (a * Real.cos θ : ℝ) = 0 ↔ r = 0 ∧ a * Real.cos θ = 0 := by
  generalize Real.cos θ = c
  rw [Complex.ext_iff]
  simp

/-- **Kerr is Schwarzschild at a complex distance**: `g_tt = Re (2M/(r − i a cos θ)) − 1`, for the tree's Kerr metric. -/
theorem kerr_dt_eq_re (M a r θ : ℝ) :
    RH.QueensKerr.kerr M a r θ 1 0 0 0 = ((2 * M : ℝ) / ((r : ℂ) - I * (a * Real.cos θ : ℝ))).re - 1 := by
  have e : ((2 * M : ℝ) / ((r : ℂ) - I * (a * Real.cos θ : ℝ))).re = 2 * M * r / (r ^ 2 + a ^ 2 * Real.cos θ ^ 2) := by
    generalize Real.cos θ = c
    rw [Complex.div_re, Complex.normSq_apply]
    simp
    ring_nf
  rw [e]
  unfold RH.QueensKerr.kerr
  ring

/-! ## The hole of a Hecke eigenvalue -/

/-- **The Frobenius roots are light directions at the equator of the eigenvalue's hole**: for a root `α` of `X² − λX + q`, `iα/√q` solves
Kerr's quadric with `a = √q/2` at the equatorial point at distance `q/λ`. -/
theorem hecke_on_equator {q l : ℝ} (hq : 0 < q) (hl : l ≠ 0) {α : ℂ} (h : α ^ 2 - l * α + q = 0) :
    quadric (√q / 2) (q / l) 0 0 (I * α / (√q : ℝ)) = 0 := by
  have hs : ((√q : ℝ) : ℂ) ^ 2 = q := by rw [← ofReal_pow, Real.sq_sqrt hq.le]
  have hs0 : ((√q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hq).ne'
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  unfold quadric
  push_cast
  have e : ((q : ℂ) / l - I * 0) * (I * α / (√q : ℝ)) ^ 2 + 2 * (0 - I * ((√q : ℝ) / 2)) * (I * α / (√q : ℝ)) - (q / l + I * 0) =
      (I ^ 2 * α ^ 2 * (q / (√q : ℝ) ^ 2) - I ^ 2 * α * l - q) / l := by
    field_simp
    ring
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [e, hs, div_self hq0, I_sq, div_eq_zero_iff]
  left
  linear_combination -h

/-- **Ramanujan's bound says the point is not inside the ring**: `|λ| ≤ 2√q` exactly when `a ≤ |q/λ|`, `a = √q/2`. -/
theorem ramanujan_iff_outside_ring {q l : ℝ} (hq : 0 < q) (hl : l ≠ 0) : |l| ≤ 2 * √q ↔ √q / 2 ≤ |q / l| := by
  have hs := Real.sqrt_pos.2 hq
  have hl' := abs_pos.2 hl
  rw [abs_div, abs_of_pos hq, le_div_iff₀ hl']
  constructor <;> intro h <;> nlinarith [Real.sq_sqrt hq.le]

end RH.PenroseTwistor

#print axioms RH.PenroseTwistor.kerr_theorem
#print axioms RH.PenroseTwistor.kerr_shear_free
#print axioms RH.PenroseTwistor.kerrFun_eq_quadric
#print axioms RH.PenroseTwistor.quadric_roots
#print axioms RH.PenroseTwistor.distance_eq_zero_iff
#print axioms RH.PenroseTwistor.kerr_dt_eq_re
#print axioms RH.PenroseTwistor.hecke_on_equator
#print axioms RH.PenroseTwistor.ramanujan_iff_outside_ring
