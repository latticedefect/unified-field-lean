import Vendor.Whole.Jan01.ShrinkingPair.ThroatWave
import Vendor.Whole.Jan01.ShrinkingPair.HowOften

/-!
# Pairs from the field of a charged hole, exactly: the space at the edge of a hole with as much charge as mass

Tom, 2027-01-02: "Yes, go", to the rate at which pairs form in a charged hole's own field. `HowOften.lean` has it for a field that is the same everywhere. The field of a hole is not. Near the edge of a hole with as much charge as mass the space is one of its own, `V = M/r` in `Balanced.lean`, and there it can be had exactly. `ħ = c = G = 1`.

* **`throat_exact`**: that space, with its field, is an exact solution of Einstein's and Maxwell's equations by itself. `near_the_edge`: it is the hole's, up to the part `r/M`.
* `ChargedWave`: the wave equation of a particle of charge `q` and mass `m` in any metric with any potential. **`at_rest_iff`**: for bodies at rest, and one frequency, it is an equation on space.
* **`throat_wave`**: in the space at the edge it is the wave of `ThroatWave.lean`, with `L = qM` and `1/4 + u² = (qM)² − (mM)² − n(n + 1)`, for every whole number `n` of turning (`round_every`).
* **`hole_makes`**: so of a wave with energy below zero at the edge more comes back than was sent, by the factor `1 + number (qM) u`. That number is how many pairs each wave brings when nothing is sent. `waves_exist`: there are such waves.
* **`border`**: for this the charge must be more than the mass, and by more than `(n + 1/2)²/M²` in the squares; `large_hole`: then every large hole does it.
* **`flat_limit`**: for a large hole with the force `ε` at its edge it goes to `e^(−π(m² + p²)/ε)`, the chance of `HowOften.lean`.
* **`rate_there`**: the number of pairs for each time that come from within `r₀` is `q r₀/(2πM) · Σ (2n + 1) · number`.

**What it teaches.** The uniform field is the far-off face of this law. The border is the one of `PairMaking.free_somewhere_iff` at charge equal to mass, now with the wave's own size in it: a small hole makes no pairs of a particle whose wave does not fit.

**Put in.** The particle has no spin. That what comes back beyond what was sent is the number of pairs made when nothing is sent was put in here; `CountsPairs.lean` builds the quantised field and proves it. That the waves of a long time `T` are `2π/T` apart. The space at the edge in place of the whole hole.

**Not here.** Electrons, which have spin: they are in `ElectronHole.lean`. Holes with less charge than mass, which are warm: there Hawking's number comes in too.

**Triviality check.** Bertotti and Robinson for the space, 1959. Chen, Kim, Lin, Sun and Wu, 2012, for the number. New in the tree: the derivation from the metric, and the limit.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.Throat

open Complex Filter Topology RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised RH.ShrinkingPair.Weyl RH.ShrinkingPair.StaticLight RH.ShrinkingPair.Balanced RH.ShrinkingPair.SmallMoves RH.ShrinkingPair.ThroatWave

local notation "pd" => coordPartial

local macro "fsr" : tactic => `(tactic| first | (field_simp; done) | (field_simp; ring))

/-! ## 1. A charged wave in any field -/

/-- The slope of a wave of charge `q`, with the potential `A` along the time. -/
def feel (q : ℝ) (A : Coord 4 → ℝ) (μ : Fin 4) (Φ : Coord 4 → ℂ) (p : Coord 4) : ℂ := pd μ Φ p - if μ = 0 then I * q * A p * Φ p else 0

/-- The size of a small piece of space and time. -/
def piece (g : MetricField 4) (p : Coord 4) : ℝ := √|(g p).det|

/-- **The wave equation of a particle of charge `q` and mass `m`** in the metric `g` with the potential `A`: `D_μ (√|g| g^{μν} D_ν Φ) = √|g| m² Φ`. -/
def ChargedWave (g : MetricField 4) (A : Coord 4 → ℝ) (q m : ℝ) (Φ : Coord 4 → ℂ) (p : Coord 4) : Prop :=
  ∑ μ, feel q A μ (fun p => (piece g p : ℂ) * ∑ ν, (((g p)⁻¹ μ ν : ℝ) : ℂ) * feel q A ν Φ p) p = (piece g p : ℂ) * ((m : ℂ) ^ 2 * Φ p)

/-! ## 2. Slopes of complex functions -/

section slopes
variable {n : ℕ}

theorem pd_mul {a b : Coord n → ℂ} {p : Coord n} (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) (i : Fin n) : pd i (fun q => a q * b q) p = a p * pd i b p + b p * pd i a p := by
  simp only [coordPartial, fderiv_fun_mul ha hb]; rfl

theorem pd_space {ψ : Coord 3 → ℂ} {p : Coord 4} (hψ : DifferentiableAt ℝ ψ (space p)) : pd 0 (fun p => ψ (space p)) p = 0 ∧ ∀ i : Fin 3, pd i.succ (fun p => ψ (space p)) p = pd i ψ (space p) := by
  have h : fderiv ℝ (fun p => ψ (space p)) p = (fderiv ℝ ψ (space p)).comp space := (hψ.hasFDerivAt.comp p space.hasFDerivAt).fderiv
  constructor
  · rw [coordPartial, h, ContinuousLinearMap.comp_apply, show space (Pi.single 0 1 : Coord 4) = 0 from funext fun j => by simp, map_zero]
  · intro i
    rw [coordPartial, h, ContinuousLinearMap.comp_apply, coordPartial]
    congr 1
    funext j
    rw [space_apply]
    by_cases hij : j = i
    · subst hij; rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (fun h => hij (Fin.succ_injective _ h))]

/-- A wave of one frequency. -/
def tone (ω : ℝ) (ψ : Coord 3 → ℂ) (p : Coord 4) : ℂ := cexp (-(I * ω * (p 0 : ℝ))) * ψ (space p)

theorem pd_tone {ω : ℝ} {ψ : Coord 3 → ℂ} {p : Coord 4} (hψ : DifferentiableAt ℝ ψ (space p)) :
    pd 0 (tone ω ψ) p = -(I * ω) * tone ω ψ p ∧ ∀ i : Fin 3, pd i.succ (tone ω ψ) p = tone ω (pd i ψ) p := by
  have ht : ∀ t : ℝ, HasDerivAt (fun t : ℝ => cexp (-(I * ω * (t : ℝ)))) (cexp (-(I * ω * (t : ℝ))) * -(I * ω)) t := fun t => by
    have h2 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    exact ((h2.const_mul (I * ω)).neg.congr_deriv (by rw [mul_one])).cexp
  have d1 : DifferentiableAt ℝ (fun p : Coord 4 => cexp (-(I * ω * (p 0 : ℝ)))) p := by fun_prop
  have d2 : DifferentiableAt ℝ (fun p : Coord 4 => ψ (space p)) p := hψ.comp p space.differentiableAt
  obtain ⟨s0, s1⟩ := pd_space hψ
  have e0 : ∀ i, pd i (fun p : Coord 4 => cexp (-(I * ω * (p 0 : ℝ)))) p = if i = 0 then cexp (-(I * ω * (p 0 : ℝ))) * -(I * ω) else 0 := fun i => by
    rw [coordPartial_coord_fun (fun t : ℝ => cexp (-(I * ω * (t : ℝ)))) i 0 p, (ht (p 0)).deriv]
  constructor
  · show pd 0 (fun p => cexp (-(I * ω * (p 0 : ℝ))) * ψ (space p)) p = _
    rw [pd_mul d1 d2, s0, e0, if_pos rfl, tone]; ring
  · intro i
    show pd i.succ (fun p => cexp (-(I * ω * (p 0 : ℝ))) * ψ (space p)) p = _
    rw [pd_mul d1 d2, s1, e0, if_neg (Fin.succ_ne_zero i), tone]; ring

end slopes

/-! ## 3. Bodies at rest -/

section still
variable {V : Coord 3 → ℝ} {p : Coord 4}

/-- The metric of `Balanced.lean`, its inverse and its size. -/
theorem rest_parts (h0 : 0 < V (space p)) : (rest V p)⁻¹ = Matrix.diagonal (Fin.cons (-(V (space p)) ^ 2) fun _ => (V (space p) ^ 2)⁻¹) ∧ piece (rest V) p = V (space p) ^ 2 := by
  obtain ⟨e0, e1⟩ := exp_bal (V := V) (q := p) h0
  have hn := h0.ne'
  have d : rest V p = Matrix.diagonal (Fin.cons (-(V (space p) ^ 2)⁻¹) fun _ => V (space p) ^ 2) := by
    rw [rest, diagExp]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [e0, show sgn 0 = -1 from rfl, Fin.cons_zero]; ring
    · rw [e1, sgn_succ, Fin.cons_succ, one_mul]
  constructor
  · refine Matrix.inv_eq_right_inv ?_
    rw [d, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero, Fin.cons_zero]; field_simp
    · rw [Fin.cons_succ, Fin.cons_succ]; field_simp
  · rw [piece, d, Matrix.det_diagonal, Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show -(V (space p) ^ 2)⁻¹ * (V (space p) ^ 2) ^ 3 = -((V (space p) ^ 2) ^ 2) by field_simp, abs_neg, abs_of_nonneg (by positivity), Real.sqrt_sq (by positivity)]

/-- What flows along each direction. -/
theorem flow_parts (h0 : 0 < V (space p)) (q : ℝ) (A : Coord 4 → ℝ) (Φ : Coord 4 → ℂ) :
    ((piece (rest V) p : ℂ) * ∑ ν, (((rest V p)⁻¹ 0 ν : ℝ) : ℂ) * feel q A ν Φ p = -((V (space p) : ℂ) ^ 4) * feel q A 0 Φ p) ∧
      ∀ i : Fin 3, (piece (rest V) p : ℂ) * ∑ ν, (((rest V p)⁻¹ i.succ ν : ℝ) : ℂ) * feel q A ν Φ p = feel q A i.succ Φ p := by
  obtain ⟨e1, e2⟩ := rest_parts h0
  have hn : (V (space p) : ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
  rw [e1, e2]
  constructor
  · rw [Finset.sum_eq_single 0 (fun ν _ hν => by rw [Matrix.diagonal_apply_ne' _ hν, ofReal_zero, zero_mul]) (fun h => absurd (Finset.mem_univ _) h), Matrix.diagonal_apply_eq, Fin.cons_zero]
    push_cast; ring
  · intro i
    rw [Finset.sum_eq_single i.succ (fun ν _ hν => by rw [Matrix.diagonal_apply_ne' _ hν, ofReal_zero, zero_mul]) (fun h => absurd (Finset.mem_univ _) h), Matrix.diagonal_apply_eq, Fin.cons_succ]
    push_cast; field_simp

/-- **Among bodies at rest, for one frequency, the wave equation is an equation on space.** -/
theorem at_rest_iff {W : Set (Coord 3)} (hW : IsOpen W) (hV : ∀ y ∈ W, ContDiffAt ℝ 2 V y) (h0 : ∀ y ∈ W, 0 < V y) {q m ω : ℝ} {ψ : Coord 3 → ℂ} (hψ : ∀ y ∈ W, ContDiffAt ℝ 2 ψ y) (hp : space p ∈ W) :
    ChargedWave (rest V) (volt V) q m (tone ω ψ) p ↔ ∑ i, pd i (pd i ψ) (space p) + (((V (space p) ^ 4 * (ω + q * (V (space p))⁻¹) ^ 2 - m ^ 2 * V (space p) ^ 2 : ℝ)) : ℂ) * ψ (space p) = 0 := by
  have near : ∀ᶠ x in 𝓝 p, space x ∈ W := (hW.preimage space.continuous).mem_nhds hp
  have v0 := h0 _ hp
  have hn : (V (space p) : ℂ) ≠ 0 := ofReal_ne_zero.2 v0.ne'
  have dψ : ∀ y ∈ W, DifferentiableAt ℝ ψ y := fun y hy => (hψ y hy).differentiableAt (by norm_num)
  have dV : ∀ y ∈ W, DifferentiableAt ℝ V y := fun y hy => (hV y hy).differentiableAt (by norm_num)
  -- along the time
  set ψ0 : Coord 3 → ℂ := fun y => I * ((V y : ℂ) ^ 4 * (ω + q * ((V y)⁻¹ : ℝ))) * ψ y with hψ0
  have t1 : (fun x => (piece (rest V) x : ℂ) * ∑ ν, (((rest V x)⁻¹ 0 ν : ℝ) : ℂ) * feel q (volt V) ν (tone ω ψ) x) =ᶠ[𝓝 p] tone ω ψ0 := by
    filter_upwards [near] with x hx
    rw [(flow_parts (h0 _ hx) q (volt V) (tone ω ψ)).1, feel, if_pos rfl, (pd_tone (dψ _ hx)).1, volt, static, tone, tone, hψ0]
    ring
  have d0 : DifferentiableAt ℝ ψ0 (space p) := by
    have h1 : DifferentiableAt ℝ (fun y => ((V y : ℝ) : ℂ)) (space p) := ofRealCLM.differentiableAt.comp _ (dV _ hp)
    have h2 : DifferentiableAt ℝ (fun y => (((V y)⁻¹ : ℝ) : ℂ)) (space p) := ofRealCLM.differentiableAt.comp _ ((dV _ hp).fun_inv v0.ne')
    exact (((h1.fun_pow 4).fun_mul ((h2.const_mul (q : ℂ)).const_add (ω : ℂ))).const_mul I).fun_mul (dψ _ hp)
  have c0 : feel q (volt V) 0 (fun x => (piece (rest V) x : ℂ) * ∑ ν, (((rest V x)⁻¹ 0 ν : ℝ) : ℂ) * feel q (volt V) ν (tone ω ψ) x) p = (((V (space p) ^ 4 * (ω + q * (V (space p))⁻¹) ^ 2 : ℝ)) : ℂ) * tone ω ψ p := by
    rw [feel, if_pos rfl, coordPartial_congr t1, t1.eq_of_nhds, (pd_tone d0).1, volt, static, tone, tone, hψ0]
    push_cast
    linear_combination (-(cexp (-(I * ω * (p 0 : ℝ))) * ((V (space p) : ℂ) ^ 4 * (ω + q * (V (space p) : ℂ)⁻¹) ^ 2) * ψ (space p))) * I_sq
  -- along space
  have ci : ∀ i : Fin 3, feel q (volt V) i.succ (fun x => (piece (rest V) x : ℂ) * ∑ ν, (((rest V x)⁻¹ i.succ ν : ℝ) : ℂ) * feel q (volt V) ν (tone ω ψ) x) p = tone ω (pd i (pd i ψ)) p := fun i => by
    have t2 : (fun x => (piece (rest V) x : ℂ) * ∑ ν, (((rest V x)⁻¹ i.succ ν : ℝ) : ℂ) * feel q (volt V) ν (tone ω ψ) x) =ᶠ[𝓝 p] tone ω (pd i ψ) := by
      filter_upwards [near] with x hx
      rw [(flow_parts (h0 _ hx) q (volt V) (tone ω ψ)).2 i, feel, if_neg (Fin.succ_ne_zero i), sub_zero, (pd_tone (dψ _ hx)).2 i]
    have d1 : DifferentiableAt ℝ (pd i ψ) (space p) := by
      have h1 := ((hψ _ hp).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      exact h1.clm_apply (differentiableAt_const _)
    rw [feel, if_neg (Fin.succ_ne_zero i), sub_zero, coordPartial_congr t2, (pd_tone d1).2 i]
  have hp2 := (rest_parts v0).2
  rw [ChargedWave, Fin.sum_univ_succ, c0, hp2]
  simp only [ci]
  have ex : cexp (-(I * ω * (p 0 : ℝ))) ≠ 0 := Complex.exp_ne_zero _
  have e : (((V (space p) ^ 4 * (ω + q * (V (space p))⁻¹) ^ 2 : ℝ)) : ℂ) * tone ω ψ p + ∑ i, tone ω (pd i (pd i ψ)) p - ((V (space p) ^ 2 : ℝ) : ℂ) * ((m : ℂ) ^ 2 * tone ω ψ p)
      = cexp (-(I * ω * (p 0 : ℝ))) * (∑ i, pd i (pd i ψ) (space p) + (((V (space p) ^ 4 * (ω + q * (V (space p))⁻¹) ^ 2 - m ^ 2 * V (space p) ^ 2 : ℝ)) : ℂ) * ψ (space p)) := by
    simp only [tone]
    rw [← Finset.mul_sum]; push_cast; ring
  rw [← sub_eq_zero, e, mul_eq_zero, or_iff_right ex]

end still

/-! ## 4. The space at the edge -/

/-- The function of the space at the edge: `M/r`. -/
def throat (M : ℝ) : Coord 3 → ℝ := pointMass (-M)

theorem throat_eq (M : ℝ) (y : Coord 3) : throat M y = M / radius y := by rw [throat, pointMass, neg_neg]

theorem radius_pos {y : Coord 3} (hy : y ≠ 0) : 0 < radius y := Real.sqrt_pos.2 (radius_sq_pos hy)

theorem throat_pos {M : ℝ} (hM : 0 < M) {y : Coord 3} (hy : y ≠ 0) : 0 < throat M y := by rw [throat_eq]; exact div_pos hM (radius_pos hy)

/-- **The space at the edge is an exact solution by itself.** -/
theorem throat_exact {M : ℝ} (hM : 0 < M) : IsElectric (rest (throat M)) (volt (throat M)) (space ⁻¹' {y | y ≠ 0}) :=
  (balanced_iff isOpen_ne (fun _ hy => contDiffAt_pointMass hy (-M)) fun _ hy => throat_pos hM hy).2 fun _ hy => laplacian_pointMass hy (-M)

/-- **Near the edge it is the hole's**, up to the part `r/M`. -/
theorem near_the_edge {M r : ℝ} (hM : 0 < M) (hr : 0 < r) : (1 + M / r) / (M / r) = 1 + r / M := by fsr

/-! ## 5. Turning waves -/

/-- A function of the direction alone, that turns `n` times. -/
structure Round (n : ℕ) (A : Coord 3 → ℂ) : Prop where
  smooth : ∀ y, y ≠ 0 → ContDiffAt ℝ 2 A y
  along : ∀ y, y ≠ 0 → ∑ i, (y i : ℂ) * pd i A y = 0
  turns : ∀ y, y ≠ 0 → ∑ i, pd i (pd i A) y = -((n * (n + 1) / radius y ^ 2 : ℝ) : ℂ) * A y

theorem diff_pd {ψ : Coord 3 → ℂ} {y : Coord 3} (h : ContDiffAt ℝ 2 ψ y) (i : Fin 3) : DifferentiableAt ℝ (pd i ψ) y := by
  have h1 := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact h1.clm_apply (differentiableAt_const _)

/-- The second slopes of a product with a function of the distance. -/
theorem lap_radial {Y : Coord 3 → ℂ} {f f₁ : ℝ → ℂ} {f₂ : ℂ} {y : Coord 3} (hy : y ≠ 0) (hY : ∀ y, y ≠ 0 → ContDiffAt ℝ 2 Y y) (hf : ∀ r, 0 < r → HasDerivAt f (f₁ r) r) (hf₁ : HasDerivAt f₁ f₂ (radius y)) :
    ∑ i, pd i (pd i fun y => Y y * f (radius y)) y = f (radius y) * ∑ i, pd i (pd i Y) y + 2 * (f₁ (radius y) / radius y) * ∑ i, (y i : ℂ) * pd i Y y + Y y * (f₂ + 2 * (f₁ (radius y) / radius y)) := by
  have r0 := radius_pos hy
  have dr : ∀ {z : Coord 3}, z ≠ 0 → DifferentiableAt ℝ radius z := fun hz => (contDiffAt_radius hz).differentiableAt (by norm_num)
  have dY : ∀ {z : Coord 3}, z ≠ 0 → DifferentiableAt ℝ Y z := fun hz => (hY _ hz).differentiableAt (by norm_num)
  have df : ∀ {z : Coord 3}, z ≠ 0 → DifferentiableAt ℝ (fun z => f (radius z)) z := fun {z} hz => (hf _ (radius_pos hz)).differentiableAt.comp z (dr hz)
  have pf : ∀ {z : Coord 3}, z ≠ 0 → ∀ i, pd i (fun z => f (radius z)) z = ((z i / radius z : ℝ) : ℂ) * f₁ (radius z) := fun {z} hz i => by
    rw [coordPartial_comp (hf _ (radius_pos hz)).differentiableAt (dr hz), coordPartial_radius hz, (hf _ (radius_pos hz)).deriv, real_smul]
  have near : ∀ᶠ z in 𝓝 y, z ≠ 0 := isOpen_ne.mem_nhds hy
  have rc : (radius y : ℂ) ≠ 0 := ofReal_ne_zero.2 r0.ne'
  have one : ∀ i, pd i (pd i fun y => Y y * f (radius y)) y = f (radius y) * pd i (pd i Y) y + 2 * (((y i / radius y : ℝ) : ℂ) * f₁ (radius y) * pd i Y y) + Y y * (((1 / radius y - y i ^ 2 / radius y ^ 3 : ℝ) : ℂ) * f₁ (radius y) + ((y i ^ 2 / radius y ^ 2 : ℝ) : ℂ) * f₂) := fun i => by
    have e : (pd i fun y => Y y * f (radius y)) =ᶠ[𝓝 y] fun z => Y z * (((z i / radius z : ℝ) : ℂ) * f₁ (radius z)) + f (radius z) * pd i Y z := by
      filter_upwards [near] with z hz
      rw [pd_mul (dY hz) (df hz), pf hz]
    have dc : DifferentiableAt ℝ (fun z : Coord 3 => z i) y := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).differentiableAt
    have dq : DifferentiableAt ℝ (fun z : Coord 3 => z i / radius z) y := by
      simp only [div_eq_mul_inv]
      exact dc.fun_mul ((dr hy).fun_inv r0.ne')
    have da : DifferentiableAt ℝ (fun z : Coord 3 => ((z i / radius z : ℝ) : ℂ)) y := ofRealCLM.differentiableAt.comp y dq
    have db : DifferentiableAt ℝ (fun z => f₁ (radius z)) y := hf₁.differentiableAt.comp y (dr hy)
    have pa : pd i (fun z : Coord 3 => ((z i / radius z : ℝ) : ℂ)) y = ((1 / radius y - y i ^ 2 / radius y ^ 3 : ℝ) : ℂ) := by
      have h1 : pd i (fun z : Coord 3 => z i / radius z) y = 1 / radius y - y i ^ 2 / radius y ^ 3 := by
        rw [coordPartial_div dc (dr hy) r0.ne', coordPartial_coord, if_pos rfl, coordPartial_radius hy]; fsr
      have h2 : pd i (fun z : Coord 3 => ((z i / radius z : ℝ) : ℂ)) y = ((pd i (fun z : Coord 3 => z i / radius z) y : ℝ) : ℂ) := by
        have h3 := (ofRealCLM.hasFDerivAt.comp y dq.hasFDerivAt).fderiv
        rw [coordPartial]
        show fderiv ℝ (ofRealCLM ∘ fun z : Coord 3 => z i / radius z) y (Pi.single i 1) = _
        rw [h3]; rfl
      rw [h2, h1]
    have pb : pd i (fun z => f₁ (radius z)) y = ((y i / radius y : ℝ) : ℂ) * f₂ := by
      rw [coordPartial_comp hf₁.differentiableAt (dr hy), coordPartial_radius hy, hf₁.deriv, real_smul]
    have d1 : DifferentiableAt ℝ (fun z => Y z * (((z i / radius z : ℝ) : ℂ) * f₁ (radius z))) y := (dY hy).fun_mul (da.fun_mul db)
    have d2 : DifferentiableAt ℝ (fun z => f (radius z) * pd i Y z) y := (df hy).fun_mul (diff_pd (hY y hy) i)
    rw [coordPartial_congr e, coordPartial_add d1 d2, pd_mul (dY hy) (da.fun_mul db), pd_mul da db, pd_mul (df hy) (diff_pd (hY y hy) i), pa, pb, pf hy]
    push_cast; ring
  have hs : (y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2 + (y 2 : ℂ) ^ 2 = (radius y : ℂ) ^ 2 := by
    have : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = radius y ^ 2 := (Real.sq_sqrt (by positivity)).symm
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) this
  simp only [one, Fin.sum_univ_three]
  push_cast
  have k1 : ∀ i, (y i : ℂ) ^ 2 / (radius y : ℂ) ^ 3 = (y i : ℂ) ^ 2 * ((radius y : ℂ) ^ 2)⁻¹ * (radius y : ℂ)⁻¹ := fun i => by fsr
  have k2 : ((y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2 + (y 2 : ℂ) ^ 2) * ((radius y : ℂ) ^ 2)⁻¹ = 1 := by rw [hs]; field_simp
  simp only [k1]
  simp only [div_eq_mul_inv, one_mul]
  linear_combination (Y y * (f₂ - f₁ (radius y) * (radius y : ℂ)⁻¹)) * k2

/-- **There is one for every number of turns**: `((x + iy)/r)^n`. -/
theorem round_every (n : ℕ) : Round n fun y => ((y 0 : ℂ) + I * (y 1 : ℂ)) ^ n * (((radius y) ^ n : ℝ) : ℂ)⁻¹ := by
  set Y : Coord 3 → ℂ := fun y => ((y 0 : ℂ) + I * (y 1 : ℂ)) ^ n with hYdef
  have sY : ContDiff ℝ 2 Y := by
    have h0 : ContDiff ℝ 2 fun y : Coord 3 => ((y 0 : ℝ) : ℂ) := ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 0)
    have h1 : ContDiff ℝ 2 fun y : Coord 3 => ((y 1 : ℝ) : ℂ) := ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 1)
    exact (h0.add (contDiff_const.mul h1)).pow n
  have hz : ∀ (y : Coord 3) (i : Fin 3), HasFDerivAt (fun y : Coord 3 => (y 0 : ℂ) + I * (y 1 : ℂ)) (ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) + I • ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)) y := fun y i =>
    (ofRealCLM.hasFDerivAt.comp y (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt).add ((ofRealCLM.hasFDerivAt.comp y (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt).const_mul I)
  -- slopes of a power
  set w : Fin 3 → ℂ := ![1, I, 0] with hw
  have pp1 : ∀ (k : ℕ) (y : Coord 3) (i : Fin 3), pd i (fun y : Coord 3 => ((y 0 : ℂ) + I * (y 1 : ℂ)) ^ k) y = k * ((y 0 : ℂ) + I * (y 1 : ℂ)) ^ (k - 1) * w i := fun k y i => by
    have h1 := ((hasDerivAt_pow k ((y 0 : ℂ) + I * (y 1 : ℂ))).hasFDerivAt.restrictScalars ℝ).comp y (hz y i)
    have h2 := h1.fderiv
    rw [coordPartial]
    show fderiv ℝ ((fun z : ℂ => z ^ k) ∘ fun y : Coord 3 => (y 0 : ℂ) + I * (y 1 : ℂ)) y (Pi.single i 1) = _
    rw [h2]
    fin_cases i <;> simp [hw, Pi.single_apply] <;> ring
  have pp2 : ∀ (y : Coord 3) (i : Fin 3), pd i (pd i Y) y = n * ((n - 1 : ℕ) * ((y 0 : ℂ) + I * (y 1 : ℂ)) ^ (n - 1 - 1)) * w i ^ 2 := fun y i => by
    have e : pd i Y = fun y => (n * w i) * ((y 0 : ℂ) + I * (y 1 : ℂ)) ^ (n - 1) := funext fun y => by rw [hYdef, pp1]; ring
    have d1 : DifferentiableAt ℝ (fun y : Coord 3 => ((y 0 : ℂ) + I * (y 1 : ℂ)) ^ (n - 1)) y := ((hz y i).differentiableAt).fun_pow _
    rw [e, pd_mul (differentiableAt_const _) d1, coordPartial_const, mul_zero, add_zero, pp1]; ring
  have w2 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 0 := by simp [hw]
  have lapY : ∀ y, ∑ i, pd i (pd i Y) y = 0 := fun y => by
    simp only [pp2, Fin.sum_univ_three]
    linear_combination (n * ((n - 1 : ℕ) * ((y 0 : ℂ) + I * (y 1 : ℂ)) ^ (n - 1 - 1))) * w2
  have eul : ∀ y : Coord 3, ∑ i, (y i : ℂ) * pd i Y y = n * Y y := fun y => by
    simp only [hYdef, pp1, Fin.sum_univ_three]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have : ((y 0 : ℂ) + I * (y 1 : ℂ)) ^ n = ((y 0 : ℂ) + I * (y 1 : ℂ)) ^ (n - 1) * ((y 0 : ℂ) + I * (y 1 : ℂ)) := by rw [← pow_succ, Nat.sub_add_cancel h]
      rw [this]; simp [hw]; ring
  -- the function of the distance
  set f : ℝ → ℂ := fun r => (((r ^ n : ℝ)) : ℂ)⁻¹ with hf
  set f₁ : ℝ → ℂ := fun r => -(n : ℂ) * ((((r ^ n : ℝ)) : ℂ)⁻¹ * (r : ℂ)⁻¹) with hf₁
  have hr1 : ∀ r : ℝ, HasDerivAt (fun y : ℝ => (y : ℂ)) 1 r := fun r => (hasDerivAt_id r).ofReal_comp
  have df : ∀ r, 0 < r → HasDerivAt f (f₁ r) r := fun r hr => by
    have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    have h1 : HasDerivAt (fun r : ℝ => (((r ^ n : ℝ)) : ℂ)) (n * (r : ℂ) ^ (n - 1)) r := by
      have := ((hasDerivAt_pow n r)).ofReal_comp
      push_cast at this; simpa using this
    refine (h1.inv (by exact_mod_cast pow_ne_zero n hr.ne')).congr_deriv ?_
    rw [hf₁]
    show -((n : ℂ) * (r : ℂ) ^ (n - 1)) / (((r ^ n : ℝ)) : ℂ) ^ 2 = -(n : ℂ) * ((((r ^ n : ℝ)) : ℂ)⁻¹ * (r : ℂ)⁻¹)
    push_cast
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have e : (r : ℂ) ^ n = (r : ℂ) ^ (n - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel h]
      have hq : (r : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hrc
      rw [e]; fsr
  have df₁ : ∀ r, 0 < r → HasDerivAt f₁ ((n : ℂ) * (n + 1) * (f r * ((r : ℂ) ^ 2)⁻¹)) r := fun r hr => by
    have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    have h1 := (((df r hr).mul ((hr1 r).inv hrc)).const_mul (-(n : ℂ)))
    refine h1.congr_deriv ?_
    rw [hf₁, hf]
    show -(n : ℂ) * (-(n : ℂ) * ((((r ^ n : ℝ)) : ℂ)⁻¹ * (r : ℂ)⁻¹) * (r : ℂ)⁻¹ + (((r ^ n : ℝ)) : ℂ)⁻¹ * (-1 / (r : ℂ) ^ 2)) = (n : ℂ) * (n + 1) * ((((r ^ n : ℝ)) : ℂ)⁻¹ * ((r : ℂ) ^ 2)⁻¹)
    generalize (((r ^ n : ℝ)) : ℂ)⁻¹ = F
    fsr
  have nz : ∀ {y : Coord 3}, y ≠ 0 → (((radius y) ^ n : ℝ) : ℂ) ≠ 0 := fun hy => by exact_mod_cast pow_ne_zero n (radius_ne hy)
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have h1 : ContDiffAt ℝ 2 (fun y => (((radius y) ^ n : ℝ) : ℂ)) y := ofRealCLM.contDiff.contDiffAt.comp y ((contDiffAt_radius hy).pow n)
    exact sY.contDiffAt.mul (h1.inv (nz hy))
  · have r0 := radius_pos hy
    have dr := (contDiffAt_radius hy).differentiableAt (by norm_num)
    have rc : (radius y : ℂ) ≠ 0 := ofReal_ne_zero.2 r0.ne'
    have pf : ∀ i, pd i (fun z => f (radius z)) y = ((y i / radius y : ℝ) : ℂ) * f₁ (radius y) := fun i => by
      rw [coordPartial_comp (df _ r0).differentiableAt dr, coordPartial_radius hy, (df _ r0).deriv, real_smul]
    have e : ∀ i, pd i (fun y => Y y * f (radius y)) y = Y y * (((y i / radius y : ℝ) : ℂ) * f₁ (radius y)) + f (radius y) * pd i Y y := fun i => by
      have dfr : DifferentiableAt ℝ (fun y => f (radius y)) y := (df _ r0).differentiableAt.comp y dr
      rw [pd_mul (sY.contDiffAt.differentiableAt (by norm_num)) dfr, pf]
    show ∑ i, (y i : ℂ) * pd i (fun y => Y y * f (radius y)) y = 0
    have hs : (y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2 + (y 2 : ℂ) ^ 2 = (radius y : ℂ) ^ 2 := by
      have : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = radius y ^ 2 := (Real.sq_sqrt (by positivity)).symm
      exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) this
    have eu := eul y
    simp only [e, Fin.sum_univ_three] at eu ⊢
    have k2 : ((y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2 + (y 2 : ℂ) ^ 2) * (radius y : ℂ)⁻¹ = (radius y : ℂ) := by rw [hs]; fsr
    have k3 : f₁ (radius y) * (radius y : ℂ) = -(n : ℂ) * f (radius y) := by rw [hf₁, hf]; show -(n : ℂ) * ((((radius y) ^ n : ℝ) : ℂ)⁻¹ * (radius y : ℂ)⁻¹) * (radius y : ℂ) = _; rw [mul_assoc, mul_assoc, inv_mul_cancel₀ rc, mul_one]
    push_cast
    simp only [div_eq_mul_inv]
    linear_combination (Y y * f₁ (radius y)) * k2 + (Y y) * k3 + f (radius y) * eu
  · have r0 := radius_pos hy
    have rc : (radius y : ℂ) ≠ 0 := ofReal_ne_zero.2 r0.ne'
    show ∑ i, pd i (pd i fun y => Y y * f (radius y)) y = -((n * (n + 1) / radius y ^ 2 : ℝ) : ℂ) * (Y y * f (radius y))
    rw [lap_radial hy (fun _ _ => sY.contDiffAt) df (df₁ _ r0), lapY, eul, hf₁]
    show f (radius y) * 0 + 2 * (-(n : ℂ) * (f (radius y) * (radius y : ℂ)⁻¹) / radius y) * (n * Y y) + Y y * ((n : ℂ) * (n + 1) * (f (radius y) * ((radius y : ℂ) ^ 2)⁻¹) + 2 * (-(n : ℂ) * (f (radius y) * (radius y : ℂ)⁻¹) / radius y)) = _
    push_cast
    generalize f (radius y) = F
    fsr

/-! ## 6. The charged wave at the edge -/

section edge
variable {M q m w u : ℝ} {n : ℕ} {A : Coord 3 → ℂ} {φ φ₁ : ℝ → ℂ}

/-- The wave on space: a function of the direction, and the wave of `ThroatWave.lean` at `x = M² w/r`. -/
def atEdge (M w : ℝ) (A : Coord 3 → ℂ) (φ : ℝ → ℂ) (y : Coord 3) : ℂ := A y * φ (M ^ 2 * w / radius y)

/-- **The wave equation of a charged particle in the space at the edge is the wave of `ThroatWave.lean`**, for a frequency `−w` below zero. -/
theorem throat_wave (hM : 0 < M) (hw : 0 < w) (hA : Round n A) (hu : 1 / 4 + u ^ 2 = (q * M) ^ 2 - (m * M) ^ 2 - n * (n + 1)) (h : Near (-(q * M)) u φ φ₁) {p : Coord 4} (hp : space p ≠ 0) :
    ChargedWave (rest (throat M)) (volt (throat M)) q m (tone (-w) (atEdge M w A φ)) p := by
  have c0 : 0 < M ^ 2 * w := by positivity
  have hr1 : ∀ r : ℝ, 0 < r → HasDerivAt (fun r : ℝ => M ^ 2 * w / r) (-(M ^ 2 * w) / r ^ 2) r := fun r hr => by
    have := ((hasDerivAt_id r).inv hr.ne').const_mul (M ^ 2 * w)
    refine (this.congr_deriv ?_)
    simp only [id]; ring
  set f : ℝ → ℂ := fun r => φ (M ^ 2 * w / r) with hf
  set f₁ : ℝ → ℂ := fun r => ((-(M ^ 2 * w) / r ^ 2 : ℝ) : ℂ) * φ₁ (M ^ 2 * w / r) with hf₁
  have df : ∀ r, 0 < r → HasDerivAt f (f₁ r) r := fun r hr => by
    have := (h.one _ (div_pos c0 hr)).scomp r (hr1 r hr)
    exact this.congr_deriv (by rw [real_smul])
  have df₁ : ∀ r, 0 < r → HasDerivAt f₁ (((2 * (M ^ 2 * w) / r ^ 3 : ℝ) : ℂ) * φ₁ (M ^ 2 * w / r) + ((-(M ^ 2 * w) / r ^ 2 : ℝ) : ℂ) * (((-(M ^ 2 * w) / r ^ 2 : ℝ) : ℂ) * (-((1 + 2 * -(q * M) / (M ^ 2 * w / r) + (1 / 4 + u ^ 2) / (M ^ 2 * w / r) ^ 2 : ℝ) : ℂ) * φ (M ^ 2 * w / r)))) r := fun r hr => by
    have a1 : HasDerivAt (fun r : ℝ => -(M ^ 2 * w) / r ^ 2) (2 * (M ^ 2 * w) / r ^ 3) r := by
      have h1 := ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne')).const_mul (-(M ^ 2 * w))
      have h2 : HasDerivAt (fun r : ℝ => -(M ^ 2 * w) / r ^ 2) (-(M ^ 2 * w) * (-(((2 : ℕ) : ℝ) * r ^ (2 - 1)) / (r ^ 2) ^ 2)) r := h1
      refine h2.congr_deriv ?_
      have := hr.ne'
      norm_num
      fsr
    have a2 := (h.two _ (div_pos c0 hr)).scomp r (hr1 r hr)
    exact (a1.ofReal_comp.mul a2).congr_deriv (by rw [real_smul]; rfl)
  have sφ : ∀ x, 0 < x → ContDiffAt ℝ 2 φ x := fun x hx => by
    have near : ∀ᶠ z in 𝓝 x, 0 < z := lt_mem_nhds hx
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun z => ContinuousLinearMap.toSpanSingleton ℝ (φ₁ z), ⟨Set.Ioi 0, lt_mem_nhds hx, fun z hz => (h.one z hz).hasFDerivAt⟩, ?_⟩
    have c1 : ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) φ₁ x := by
      rw [show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiffAt_succ_iff_hasFDerivAt]
      refine ⟨fun z => ContinuousLinearMap.toSpanSingleton ℝ (-((1 + 2 * -(q * M) / z + (1 / 4 + u ^ 2) / z ^ 2 : ℝ) : ℂ) * φ z), ⟨Set.Ioi 0, lt_mem_nhds hx, fun z hz => (h.two z hz).hasFDerivAt⟩, ?_⟩
      have c2 : ContinuousOn (fun z : ℝ => -((1 + 2 * -(q * M) / z + (1 / 4 + u ^ 2) / z ^ 2 : ℝ) : ℂ) * φ z) (Set.Ioi 0) := by
        refine ContinuousOn.mul (ContinuousOn.neg (continuous_ofReal.comp_continuousOn ?_)) fun z hz => (h.one z hz).continuousAt.continuousWithinAt
        refine ContinuousOn.add (ContinuousOn.add continuousOn_const (continuousOn_const.div continuousOn_id fun z hz => ne_of_gt hz)) (continuousOn_const.div (continuousOn_id.pow 2) fun z hz => pow_ne_zero 2 (ne_of_gt hz))
      have c3 := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℂ)).continuous.comp_continuousOn c2
      rw [Nat.cast_zero]
      exact contDiffAt_zero.2 ⟨Set.Ioi 0, lt_mem_nhds hx, c3⟩
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℂ)).contDiff.contDiffAt.comp x c1
  have sψ : ∀ y ∈ {y : Coord 3 | y ≠ 0}, ContDiffAt ℝ 2 (atEdge M w A φ) y := fun y hy => by
    have h1 : ContDiffAt ℝ 2 (fun y => M ^ 2 * w / radius y) y := contDiffAt_const.div (contDiffAt_radius hy) (radius_ne hy)
    exact (hA.smooth y hy).mul ((sφ _ (div_pos c0 (radius_pos hy))).comp y h1)
  rw [at_rest_iff (V := throat M) isOpen_ne (fun _ hy => contDiffAt_pointMass hy (-M)) (fun _ hy => throat_pos hM hy) sψ hp]
  set y := space p with hy
  have r0 := radius_pos hp
  have rc : (radius y : ℂ) ≠ 0 := ofReal_ne_zero.2 r0.ne'
  have hl : ∑ i, pd i (pd i (atEdge M w A φ)) y = _ := lap_radial (f := f) (f₁ := f₁) hp hA.smooth df (df₁ _ r0)
  rw [hl, hA.along y hp, hA.turns y hp, throat_eq, atEdge, hf, hf₁]
  have hu' : (1 / 4 + (u : ℂ) ^ 2) = ((q : ℂ) * M) ^ 2 - ((m : ℂ) * M) ^ 2 - n * (n + 1) := by
    have h1 := congrArg Complex.ofReal hu
    push_cast at h1
    exact h1
  have hMc : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM.ne'
  have hwc : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
  show φ (M ^ 2 * w / radius y) * (-((n * (n + 1) / radius y ^ 2 : ℝ) : ℂ) * A y) + 2 * (((-(M ^ 2 * w) / radius y ^ 2 : ℝ) : ℂ) * φ₁ (M ^ 2 * w / radius y) / radius y) * 0 + A y * (((2 * (M ^ 2 * w) / radius y ^ 3 : ℝ) : ℂ) * φ₁ (M ^ 2 * w / radius y) + ((-(M ^ 2 * w) / radius y ^ 2 : ℝ) : ℂ) * (((-(M ^ 2 * w) / radius y ^ 2 : ℝ) : ℂ) * (-((1 + 2 * -(q * M) / (M ^ 2 * w / radius y) + (1 / 4 + u ^ 2) / (M ^ 2 * w / radius y) ^ 2 : ℝ) : ℂ) * φ (M ^ 2 * w / radius y))) + 2 * (((-(M ^ 2 * w) / radius y ^ 2 : ℝ) : ℂ) * φ₁ (M ^ 2 * w / radius y) / radius y)) + _ = 0
  generalize φ (M ^ 2 * w / radius y) = g
  generalize φ₁ (M ^ 2 * w / radius y) = g1
  push_cast
  rw [hu']
  field_simp
  ring

/-- The size of the wave's number `u`, for a charge, a mass, a hole and a number of turns. -/
def size (q m M : ℝ) (n : ℕ) : ℝ := √((q * M) ^ 2 - (m * M) ^ 2 - (n + 1 / 2) ^ 2)

/-- **A charged hole makes pairs**: when the charge is large enough, every wave of the particle below zero energy that falls in at the edge comes back from the far end larger than it was sent, by the factor `1 + number (qM) (size q m M n)`. -/
theorem hole_makes (hM : 0 < M) (hw : 0 < w) (hA : Round n A) (big : (m * M) ^ 2 + (n + 1 / 2) ^ 2 < (q * M) ^ 2) (h : Near (-(q * M)) (size q m M n) φ φ₁) (falls : Tendsto (fun x => φ₁ x + I * φ x) atTop (𝓝 0)) (some : ∃ x, 0 < x ∧ φ x ≠ 0) :
    (∀ p : Coord 4, space p ≠ 0 → ChargedWave (rest (throat M)) (volt (throat M)) q m (tone (-w) (atEdge M w A φ)) p) ∧
      ∃ sent : ℝ, 0 < sent ∧ Tendsto (goesIn (size q m M n) φ φ₁) (𝓝[>] 0) (𝓝 sent) ∧ Tendsto (goesOut (size q m M n) φ φ₁) (𝓝[>] 0) (𝓝 ((1 + number (q * M) (size q m M n)) * sent)) := by
  have pos : 0 < (q * M) ^ 2 - (m * M) ^ 2 - (n + 1 / 2) ^ 2 := by linarith
  have hs : size q m M n ^ 2 = (q * M) ^ 2 - (m * M) ^ 2 - (n + 1 / 2) ^ 2 := Real.sq_sqrt pos.le
  exact ⟨fun p hp => throat_wave hM hw hA (by rw [hs]; ring) h hp, comes_back (Real.sqrt_pos.2 pos) h falls some⟩

/-- **There are such waves**, for every charge. -/
theorem waves_exist (L : ℝ) {u : ℝ} : ∃ φ φ₁ : ℝ → ℂ, Near (-L) u φ φ₁ ∧ Tendsto (fun x => φ₁ x + I * φ x) atTop (𝓝 0) ∧ ∃ x, 0 < x ∧ φ x ≠ 0 := by
  have s1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have H : Near (-L) u (on (-L) u 1) (on1 (-L) u 1) := by have := on_near (-L) u s1; rwa [one_mul] at this
  refine ⟨_, _, H.conj, ?_, 1, one_pos, fun h0 => ?_⟩
  · have := (on_pure (-L) u s1).star
    rw [star_zero] at this
    refine this.congr fun x => ?_
    rw [star_sub, star_mul', star_mul', star_def, conj_I, ofReal_one, map_one]; ring
  · have h1 := on_flux (-L) u s1 one_pos
    have h2 : on (-L) u 1 1 = 0 := star_eq_zero.1 h0
    rw [flux, h2, star_zero, zero_mul, zero_im, one_mul] at h1
    exact (mul_pos (Real.exp_pos _) (pow_pos (norm_pos_iff.2 (Gamma_ne_zero_of_re_pos HalfTurn.a_re0)) 2)).ne h1

end edge

/-! ## 7. The border, and large holes -/

/-- **Only a particle with more charge than mass is made.** -/
theorem border {e m M : ℝ} (he : 0 ≤ e) (n : ℕ) (big : (m * M) ^ 2 + (n + 1 / 2) ^ 2 < (e * m * M) ^ 2) : 1 < e := by
  by_contra hc
  push Not at hc
  have h1 : (e * m * M) ^ 2 ≤ (m * M) ^ 2 := by
    rw [show (e * m * M) ^ 2 = e ^ 2 * (m * M) ^ 2 by ring]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ he hc)
  have h2 : (0 : ℝ) < (n + 1 / 2) ^ 2 := by positivity
  linarith

/-- **And by every hole that is large enough.** -/
theorem large_hole {e m : ℝ} (he : 1 < e) (hm : 0 < m) (n : ℕ) : ∀ᶠ M : ℝ in atTop, (m * M) ^ 2 + (n + 1 / 2) ^ 2 < (e * m * M) ^ 2 := by
  have k : 0 < (e ^ 2 - 1) * m ^ 2 := mul_pos (by nlinarith) (by positivity)
  have h1 : Tendsto (fun M : ℝ => (e ^ 2 - 1) * m ^ 2 * M ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).const_mul_atTop k
  filter_upwards [h1.eventually (eventually_gt_atTop ((n + 1 / 2 : ℝ) ^ 2))] with M hM
  nlinarith

/-- **For a large hole it is the chance of the uniform field**: with the force `ε = q/M` at the edge, the mass `m` and the momentum `p` across. -/
theorem flat_limit {ε : ℝ} (hε : 0 < ε) (m p : ℝ) : Tendsto (fun M : ℝ => number (ε * M ^ 2) √((ε * M ^ 2) ^ 2 - (m ^ 2 + p ^ 2) * M ^ 2)) atTop (𝓝 (HowOften.share m ε p 0)) := by
  set k := m ^ 2 + p ^ 2 with hk
  have k0 : 0 ≤ k := by positivity
  set s : ℝ → ℝ := fun M => √(ε ^ 2 - k / M ^ 2) with hs
  have M2 : Tendsto (fun M : ℝ => M ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have s1 : Tendsto s atTop (𝓝 ε) := by
    have h1 : Tendsto (fun M : ℝ => ε ^ 2 - k / M ^ 2) atTop (𝓝 (ε ^ 2 - 0)) := tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop M2)
    have h2 := h1.sqrt
    rwa [sub_zero, Real.sqrt_sq hε.le] at h2
  have root : ∀ᶠ M : ℝ in atTop, √((ε * M ^ 2) ^ 2 - k * M ^ 2) = M ^ 2 * s M ∧ s M ^ 2 = ε ^ 2 - k / M ^ 2 ∧ 0 < M := by
    have h3 : ∀ᶠ M : ℝ in atTop, k / M ^ 2 < ε ^ 2 := (tendsto_const_nhds.div_atTop M2).eventually (gt_mem_nhds (pow_pos hε 2))
    filter_upwards [eventually_gt_atTop 0, h3] with M hM h4
    refine ⟨?_, Real.sq_sqrt (by linarith), hM⟩
    rw [hs, show (ε * M ^ 2) ^ 2 - k * M ^ 2 = (M ^ 2) ^ 2 * (ε ^ 2 - k / M ^ 2) by fsr, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have a1 : Tendsto (fun M : ℝ => Real.exp (-(2 * (Real.pi * (ε * M ^ 2 - √((ε * M ^ 2) ^ 2 - k * M ^ 2)))))) atTop (𝓝 (Real.exp (-(Real.pi * (k / ε))))) := by
    have h1 : Tendsto (fun M => -(2 * (Real.pi * (k / (ε + s M))))) atTop (𝓝 (-(2 * (Real.pi * (k / (ε + ε)))))) := ((((tendsto_const_nhds (x := k)).div (s1.const_add ε) (by positivity)).const_mul Real.pi).const_mul 2).neg
    have e : -(2 * (Real.pi * (k / (ε + ε)))) = -(Real.pi * (k / ε)) := by fsr
    rw [e] at h1
    refine ((Real.continuous_exp.tendsto _).comp h1).congr' ?_
    filter_upwards [root] with M ⟨r1, r2, r3⟩
    have hp : 0 < ε + s M := add_pos_of_pos_of_nonneg hε (Real.sqrt_nonneg _)
    show Real.exp (-(2 * (Real.pi * (k / (ε + s M))))) = _
    rw [r1]
    congr 4
    rw [div_eq_iff hp.ne']
    have : M ^ 2 * (k / M ^ 2) = k := by field_simp
    linear_combination (M ^ 2) * r2 - this
  have a2 : Tendsto (fun M : ℝ => Real.exp (-(2 * (Real.pi * (ε * M ^ 2 + √((ε * M ^ 2) ^ 2 - k * M ^ 2)))))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ => 2 * (Real.pi * (ε * M ^ 2))) atTop atTop := ((M2.const_mul_atTop hε).const_mul_atTop Real.pi_pos).const_mul_atTop two_pos
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    refine squeeze_zero (fun M => (Real.exp_pos _).le) (fun M => Real.exp_le_exp.2 ?_) h2
    have := Real.sqrt_nonneg ((ε * M ^ 2) ^ 2 - k * M ^ 2)
    have := Real.pi_pos
    nlinarith
  have h := (a1.sub a2).div (a2.const_add 1) (by norm_num)
  rw [sub_zero, add_zero, div_one] at h
  have e : HowOften.share m ε p 0 = Real.exp (-(Real.pi * (k / ε))) := by rw [HowOften.share, hk]; congr 4; ring
  rw [e]
  exact h

/-! ## 8. How often -/

/-- Where the energy of the particle without its mass is zero: there the wave of frequency `−w` makes its pair. -/
theorem made_at {q M w r : ℝ} (hq : 0 < q) (hM : 0 < M) : -w + q * (M / r)⁻¹ = 0 ↔ r = w * M / q := by
  rw [inv_div, eq_div_iff hq.ne', neg_add_eq_zero]
  constructor
  · intro h; rw [h]; fsr
  · intro h; rw [show w = r * q / M by rw [h]; fsr]; ring

/-- All the ways to turn: `2n + 1` for each `n`, as far as the charge allows. -/
def allTurns (q m M : ℝ) : ℝ := ∑ n ∈ (Finset.range ⌈q * M⌉₊).filter fun n : ℕ => (m * M) ^ 2 + ((n : ℝ) + 1 / 2) ^ 2 < (q * M) ^ 2, (2 * (n : ℝ) + 1) * number (q * M) (size q m M n)

/-- None is left out. -/
theorem none_left {q m M : ℝ} (hq : 0 ≤ q * M) {n : ℕ} (big : (m * M) ^ 2 + ((n : ℝ) + 1 / 2) ^ 2 < (q * M) ^ 2) : n ∈ (Finset.range ⌈q * M⌉₊).filter fun n : ℕ => (m * M) ^ 2 + ((n : ℝ) + 1 / 2) ^ 2 < (q * M) ^ 2 := by
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_ceil.2 ?_), big⟩
  have h1 : ((n : ℝ) + 1 / 2) ^ 2 < (q * M) ^ 2 := by have := sq_nonneg (m * M); linarith
  have h2 := lt_of_pow_lt_pow_left₀ 2 hq h1
  linarith

/-- The pairs made within `r₀` in the time `T`: the waves are `2π/T` apart, and those with `w < q r₀/M` make theirs there. -/
def madeThere (q m M r₀ T : ℝ) : ℝ := ⌈q * r₀ / M / (2 * Real.pi) * T⌉₊ * allTurns q m M

/-- **How often, at a charged hole**: for each time, `q r₀/(2πM) · Σ (2n + 1) · number` from within `r₀`. -/
theorem rate_there {q M r₀ : ℝ} (m : ℝ) (hq : 0 < q) (hM : 0 < M) (hr : 0 < r₀) : Tendsto (fun T => madeThere q m M r₀ T / T) atTop (𝓝 (q * r₀ / (2 * Real.pi * M) * allTurns q m M)) := by
  have := Real.pi_pos
  have h1 : Tendsto (fun T : ℝ => (⌈q * r₀ / M / (2 * Real.pi) * T⌉₊ : ℝ) / T) atTop (𝓝 (q * r₀ / M / (2 * Real.pi))) := tendsto_nat_ceil_mul_div_atTop (by positivity)
  have h2 := h1.mul_const (allTurns q m M)
  rw [show q * r₀ / M / (2 * Real.pi) = q * r₀ / (2 * Real.pi * M) by fsr] at h2
  refine h2.congr fun T => ?_
  rw [madeThere, show q * r₀ / M / (2 * Real.pi) = q * r₀ / (2 * Real.pi * M) by fsr]; ring

end RH.ShrinkingPair.Throat

end

#print axioms RH.ShrinkingPair.Throat.throat_exact
#print axioms RH.ShrinkingPair.Throat.at_rest_iff
#print axioms RH.ShrinkingPair.Throat.round_every
#print axioms RH.ShrinkingPair.Throat.throat_wave
#print axioms RH.ShrinkingPair.Throat.hole_makes
#print axioms RH.ShrinkingPair.Throat.waves_exist
#print axioms RH.ShrinkingPair.Throat.border
#print axioms RH.ShrinkingPair.Throat.large_hole
#print axioms RH.ShrinkingPair.Throat.flat_limit
#print axioms RH.ShrinkingPair.Throat.rate_there
