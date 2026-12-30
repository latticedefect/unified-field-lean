import Vendor.Whole.Dec30.ThesisDirac.ElectronFlow

/-!
# The electron in a curvature that changes from place to place: it has to be carried, and then it sees only a mass

Tom, 2026-12-30: "Flow at 197". Seventeenth file of the folder.

**Where it was.** Tom's `review_checks_2026-10-02/e197_ricci_charge_transport_audit.md`, with its extension of 3 October, "Local fibers with a moving metric": if the electron's charge is on its line, the line and its product must be carried from site to site, or the gauge symmetry breaks. It has the generator of the transport, the link `U_x(1 − P + zP)U_y⁻¹` that keeps the product for a phase `z`, its gauge law, and what follows for the diagrams, on a chart that has the right first
order and is "not the actual nonlinear Ricci solution". New here: the real step of the flow, of a finite size of its own at every site; the operator in four dimensions; and light on the same links, which the note's transport for the walk does not keep.

* `curvedWilson`: the one operator of `OneWilson.lean` with a network of its own at every site and a link on the network for every way. `curved_flat`: with one network and nothing on the links it is `oneWilson`. `lineWilson`: Wilson's operator for one particle, with a mass of the place and a phase on every way.
* **`carried`**: if the links take the wave of one site to a phase times the wave of the next, the field stays on these waves, and what is left is `lineWilson` with the mass `3 − l x`.
* **`light_straight`**: light needs nothing on the links. Whatever networks stand at the sites it stays light and has no mass.
* **`leak_iff`**: with nothing on the links, what arrives is on the line of the site only if the two lines are one. **`electron_leaks`**: for the electron that is so exactly if the two sites have the same step.
* **`exists_carry`**: there is always a link that keeps every product of waves and takes light to light and the electron to the electron. `phased`: with a factor `z` on the electron alone; **`phased_keeps`**: if `z` is a phase, this link keeps every hermitian product too.
* **`electron_carried`**: for every choice of steps `0 ≤ s x < 1` at the sites there are such links, and with every field of phases on them the electron obeys `lineWilson` with those phases and the mass `3 − eVal (s x)`, while light, on the same links, sees no phase and no mass.

**What it teaches.** At 167 the mass that the curvature makes is the distance between the hands of the motion and the hands of the step; `HandsStay.lean` had to put in that they are matched once, before the flow, and not again after it, because to match them again takes the mass away. In the one operator that question does not come up, at any level: the spinor stands beside the network, and what the network does commutes with it (`own_mul`). At 197 there is no other
way, because the golden pair is not there (`no_golden_at_197`). The electron is a line and its mass is a value on the line. The line has to be matched again wherever the step changes, or the electron leaks, and the mass stays. It is another mass, though: it is 5 before any flow, and one step adds less than `2h/45`.

**Triviality check.** `carried` is one line of linear algebra for each way, `exists_carry` is two reflections, `phased_keeps` is `|z| = 1`. `leak_iff` is that `Γ·v − 3` can be inverted. What is of the network is that light is a wave of every walk, that the electron is at right angles to it, and that its line moves with every change of the step (`lines_differ`).
**Put in:** what `OneWilson.lean` and `ElectronFlow.lean` list. **That the links carry the electron's line**: such links exist, and nothing here makes them; to keep products does not force it (computed: the diagonal link of the square roots of the weights keeps every product and leaks `0.011` at the step `0.3`). The steps `s x` and the phases are given: nothing says what makes the curvature of a site. "Light" is the wave that is the same everywhere; that it is one thing with the phases on the links is not claimed. On the fifteen other waves the links are not fixed. **A reading:** that this mass of the place is gravity.
**Tested outside Lean**, twice, the second time by an independent reader with an operator, matrices and links of their own: on 81 sites with random steps and phases both statements of `electron_carried` hold to `10⁻¹¹`. What leaks from a flat site to a curved one if nothing is carried is `0.011` of the whole for a step `0.3` and `0.033` for `0.6`; for small steps it is `(2812/16875) h²`. The audit's `207/1250` is the leak that is left when the change of the weights is taken out.

What is not here: an equation for `s` or for the phases; the gauge law of these links and the reversed way; quantum mechanics of either.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix RH.FillM8 RH.RicciMirror RH.ChemicalPotential
open RH.QuarkPair (eg)
open YangMills (Walk HalfStepFamily)
attribute [-instance] Classical.decEq Classical.propDecidable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The one operator with a network of its own at every site -/

/-- **The one operator in a curvature that changes from place to place.** At every site `x` stands a network `w x` of its own, and what comes from the neighbour `x + v` is carried by a link `L x v` on the places of the network. -/
def curvedWilson (w : (Fin 4 → ℤ) → Walk ι) (L : (Fin 4 → ℤ) → (Fin 4 → ℤ) → Matrix ι ι ℂ) (φ : (Fin 4 → ℤ) → Matrix (Fin 4) ι ℂ) (x : Fin 4 → ℤ) : Matrix (Fin 4) ι ℂ :=
  (1 / 12 : ℂ) • ∑ v ∈ ways, ((3 : ℂ) • (φ x - φ (x + v) * (L x v)ᵀ) + slash v * (φ (x + v) * (L x v)ᵀ)) - own (w x) (φ x)

/-- With one network everywhere and nothing on the links it is the one operator. -/
theorem curved_flat (w : Walk ι) (φ : (Fin 4 → ℤ) → Matrix (Fin 4) ι ℂ) (x : Fin 4 → ℤ) : curvedWilson (fun _ => w) (fun _ _ => 1) φ x = oneWilson w φ x := by
  simp only [curvedWilson, oneWilson, Matrix.transpose_one, Matrix.mul_one]

/-- **Wilson's operator for one particle without a network**: a spinor at every site, a mass `m x` of the place, a phase `z x v` on the way from `x + v`. -/
def lineWilson (m : (Fin 4 → ℤ) → ℂ) (z : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℂ) (χ : (Fin 4 → ℤ) → Fin 4 → ℂ) (x : Fin 4 → ℤ) : Fin 4 → ℂ :=
  (1 / 12 : ℂ) • ∑ v ∈ ways, ((3 : ℂ) • (χ x - z x v • χ (x + v)) + slash v *ᵥ (z x v • χ (x + v))) - m x • χ x

omit [DecidableEq ι] in
theorem outer_sum {s : Finset (Fin 4 → ℤ)} (f : (Fin 4 → ℤ) → Fin 4 → ℂ) (a : ι → ℂ) : Matrix.vecMulVec (∑ v ∈ s, f v) a = ∑ v ∈ s, Matrix.vecMulVec (f v) a := by
  ext i j; simp [Matrix.vecMulVec_apply, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]

/-- **A wave that is carried along sees the curvature only as a mass of the place.** If `a x` is a wave of the network at `x` with the value `l x`, and the links take `a (x + v)` to `z x v` times `a x`, then the field `χ ⊗ a` stays of this form, and `χ` obeys Wilson's operator with the mass `3 − l x` and the phases `z`. -/
theorem carried {w : (Fin 4 → ℤ) → Walk ι} {L : (Fin 4 → ℤ) → (Fin 4 → ℤ) → Matrix ι ι ℂ} {a : (Fin 4 → ℤ) → ι → ℂ} {l : (Fin 4 → ℤ) → ℂ} {z : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℂ}
    (ha : ∀ x i, 3 * ∑ j, ((w x).P i j : ℂ) * a x j = l x * a x i) (hL : ∀ x, ∀ v ∈ ways, L x v *ᵥ a (x + v) = z x v • a x) (χ : (Fin 4 → ℤ) → Fin 4 → ℂ) (x : Fin 4 → ℤ) :
    curvedWilson w L (fun y => Matrix.vecMulVec (χ y) (a y)) x = Matrix.vecMulVec (lineWilson (fun y => 3 - l y) z χ x) (a x) := by
  have o : own (w x) (Matrix.vecMulVec (χ x) (a x)) = (3 - l x) • Matrix.vecMulVec (χ x) (a x) := by
    ext s i
    rw [own_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    have e : ∑ j, ((w x).P i j : ℂ) * Matrix.vecMulVec (χ x) (a x) s j = χ x s * ∑ j, ((w x).P i j : ℂ) * a x j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [Matrix.vecMulVec_apply]; ring
    rw [e]; linear_combination -(χ x s) * ha x i
  have c : ∀ v ∈ ways, Matrix.vecMulVec (χ (x + v)) (a (x + v)) * (L x v)ᵀ = Matrix.vecMulVec (z x v • χ (x + v)) (a x) := fun v hv => by
    rw [Matrix.vecMulVec_mul, Matrix.vecMul_transpose, hL x v hv, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec]
  have t : ∀ v ∈ ways, (3 : ℂ) • (Matrix.vecMulVec (χ x) (a x) - Matrix.vecMulVec (χ (x + v)) (a (x + v)) * (L x v)ᵀ) + slash v * (Matrix.vecMulVec (χ (x + v)) (a (x + v)) * (L x v)ᵀ) =
      Matrix.vecMulVec ((3 : ℂ) • (χ x - z x v • χ (x + v)) + slash v *ᵥ (z x v • χ (x + v))) (a x) := fun v hv => by
    rw [c v hv, Matrix.mul_vecMulVec, Matrix.add_vecMulVec]; congr 1
    ext s i; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [curvedWilson, o, Finset.sum_congr rfl t, ← outer_sum, lineWilson, Matrix.sub_vecMulVec, Matrix.smul_vecMulVec, Matrix.smul_vecMulVec]

omit [DecidableEq ι] in
theorem light_wave (w : Walk ι) (i : ι) : 3 * ∑ j, (w.P i j : ℂ) * (1 : ℂ) = 3 * 1 := by
  simp only [mul_one]; rw [show ∑ j, (w.P i j : ℂ) = 1 by exact_mod_cast w.ward i, mul_one]

/-- **Light goes straight through.** Whatever networks stand at the sites, and with nothing on the links, the wave that is the same at every place stays so and has no mass anywhere. -/
theorem light_straight (w : (Fin 4 → ℤ) → Walk ι) (χ : (Fin 4 → ℤ) → Fin 4 → ℂ) (x : Fin 4 → ℤ) :
    curvedWilson w (fun _ _ => 1) (fun y => Matrix.vecMulVec (χ y) fun _ => 1) x = Matrix.vecMulVec (lineWilson (fun _ => 0) (fun _ _ => 1) χ x) fun _ => 1 := by
  have h := carried (w := w) (L := fun _ _ => 1) (a := fun _ _ => 1) (l := fun _ => 3) (z := fun _ _ => 1) (fun x i => light_wave (w x) i) (fun x v _ => by rw [Matrix.one_mulVec, one_smul]) χ x
  rwa [show (fun _ : Fin 4 → ℤ => (3 : ℂ) - 3) = fun _ => 0 from funext fun _ => sub_self _] at h

/-! ## What is not carried leaks -/

theorem slash_sq (v : Fin 4 → ℤ) : slash v * slash v = ((∑ μ, (v μ : ℝ) ^ 2 : ℝ) : ℂ) • 1 := by
  have := drive_sq fun μ => (v μ : ℝ)
  simpa only [slash, Complex.ofReal_intCast] using this

/-- A hop does not lose a spinor: `Γ·v − 3` can be inverted for each of the 24 ways. -/
theorem hop_spin {v : Fin 4 → ℤ} (hv : v ∈ ways) {s : Fin 4 → ℂ} (hs : (slash v - (3 : ℂ) • 1) *ᵥ s = 0) : s = 0 := by
  have n : ∑ μ, v μ ^ 2 = 2 := (Finset.mem_filter.1 hv).2
  have n' : (∑ μ, (v μ : ℝ) ^ 2 : ℝ) = 2 := by exact_mod_cast n
  have e : (slash v + (3 : ℂ) • 1) * (slash v - (3 : ℂ) • 1) = (-7 : ℂ) • 1 := by
    rw [Matrix.add_mul, Matrix.mul_sub, slash_sq, n', Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]; push_cast; module
  have := congrArg ((slash v + (3 : ℂ) • 1) *ᵥ ·) hs
  simp only [Matrix.mulVec_mulVec, e, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  exact (smul_eq_zero.1 this).resolve_left (by norm_num)

/-- **What is not carried leaks.** Put a wave `b` at one site only, with nothing on the links. What arrives at a neighbour lies on the neighbour's line `a` exactly if `b` is a multiple of `a`. -/
theorem leak_iff (w : (Fin 4 → ℤ) → Walk ι) {x v : Fin 4 → ℤ} (hv : v ∈ ways) {s : Fin 4 → ℂ} (hs : s ≠ 0) (a b : ι → ℂ) :
    (∃ r, curvedWilson w (fun _ _ => 1) (fun y => if y = x + v then Matrix.vecMulVec s b else 0) x = Matrix.vecMulVec r a) ↔ ∃ c : ℂ, b = c • a := by
  have v0 : v ≠ 0 := fun h => by rw [h] at hv; revert hv; decide +kernel
  have x0 : x ≠ x + v := fun h => v0 (left_eq_add.1 h)
  have o0 : own (w x) (0 : Matrix (Fin 4) ι ℂ) = 0 := by ext s i; rw [own_apply]; simp
  have val : curvedWilson w (fun _ _ => 1) (fun y => if y = x + v then Matrix.vecMulVec s b else 0) x = Matrix.vecMulVec ((1 / 12 : ℂ) • ((slash v - (3 : ℂ) • 1) *ᵥ s)) b := by
    rw [curvedWilson, if_neg x0, o0, sub_zero, Finset.sum_eq_single v]
    · rw [if_pos rfl, Matrix.transpose_one, Matrix.mul_one, zero_sub, Matrix.mul_vecMulVec, Matrix.smul_vecMulVec, Matrix.sub_mulVec, Matrix.sub_vecMulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_vecMulVec]; module
    · intro u _ hu
      rw [if_neg fun h => hu (add_left_cancel h)]; simp
    · exact fun h => absurd hv h
  have r0 : (1 / 12 : ℂ) • ((slash v - (3 : ℂ) • 1) *ᵥ s) ≠ 0 := fun h => hs (hop_spin hv ((smul_eq_zero.1 h).resolve_left (by norm_num)))
  rw [val]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨k, hk⟩ := Function.ne_iff.1 r0
    refine ⟨(((1 / 12 : ℂ) • ((slash v - (3 : ℂ) • 1) *ᵥ s)) k)⁻¹ * r k, funext fun i => ?_⟩
    have := congrFun (congrFun hr k) i
    rw [Matrix.vecMulVec_apply, Matrix.vecMulVec_apply] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← this, inv_mul_cancel_left₀ hk]
  · rintro ⟨c, rfl⟩
    exact ⟨c • ((1 / 12 : ℂ) • ((slash v - (3 : ℂ) • 1) *ᵥ s)), by rw [Matrix.vecMulVec_smul, Matrix.smul_vecMulVec c]⟩

/-- **The electron leaks wherever the curvature changes, if nothing carries it.** Put the electron's wave of a step `k` at one site only. With nothing on the links, what arrives at a neighbour is on the electron's line of a step `h` exactly if `h = k`. -/
theorem electron_leaks {h k : ℝ} (h0 : 0 ≤ h) (h1 : h < 1) (k0 : 0 ≤ k) (k1 : k < 1) (w : (Fin 4 → ℤ) → Walk (Fin 17)) {x v : Fin 4 → ℤ} (hv : v ∈ ways) {s : Fin 4 → ℂ} (hs : s ≠ 0) :
    (∃ r, curvedWilson w (fun _ _ => 1) (fun y => if y = x + v then Matrix.vecMulVec s fun i => (eLine k i : ℂ) else 0) x = Matrix.vecMulVec r fun i => (eLine h i : ℂ)) ↔ h = k := by
  rw [leak_iff w hv hs]
  constructor
  · rintro ⟨c, hc⟩
    have hc' : ∀ i, (eLine k i : ℂ) = c * (eLine h i : ℂ) := fun i => congrFun hc i
    have re : ∀ i, eLine k i = c.re * eLine h i := fun i => by simpa using congrArg Complex.re (hc' i)
    exact (lines_differ k0 k1 h0 h1 re).symm
  · rintro rfl
    exact ⟨1, by rw [one_smul]⟩

/-! ## There is always a way to carry it -/

omit [DecidableEq ι] in
/-- The product of two waves on a network, with the weights of its places. -/
def net2 (w : Walk ι) (f g : ι → ℝ) : ℝ := ∑ i, w.π i * (f i * g i)

/-- **Two networks can always be joined so that nothing is lost.** For two waves of length 1 at right angles on the one network and two such on the other there is a link that keeps every product of waves and takes the two to the two. -/
theorem exists_carry (w w' : Walk ι) {a b a' b' : ι → ℝ} (haa : net2 w a a = 1) (hbb : net2 w b b = 1) (hab : net2 w a b = 0) (haa' : net2 w' a' a' = 1) (hbb' : net2 w' b' b' = 1) (hab' : net2 w' a' b' = 0) :
    ∃ L : Matrix ι ι ℝ, (∀ f g, net2 w (L *ᵥ f) (L *ᵥ g) = net2 w' f g) ∧ L *ᵥ a' = a ∧ L *ᵥ b' = b := by
  let S : Walk ι → (ι → ℝ) → EuclideanSpace ℝ ι := fun w f => WithLp.toLp 2 fun i => Real.sqrt (w.π i) * f i
  have hin : ∀ (w : Walk ι) f g, inner ℝ (S w f) (S w g) = net2 w f g := fun w f g => by
    rw [PiLp.inner_apply, net2]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := Real.mul_self_sqrt (w.π_pos i).le
    show (Real.sqrt (w.π i) * g i) * (Real.sqrt (w.π i) * f i) = _
    linear_combination (g i * f i) * this
  have hno : ∀ (w : Walk ι) f, net2 w f f = 1 → ‖S w f‖ = 1 := fun w f hf => by
    have := real_inner_self_eq_norm_sq (S w f)
    rw [hin, hf] at this
    nlinarith [norm_nonneg (S w f)]
  let R₁ := (ℝ ∙ (S w' a' - S w a))ᗮ.reflection
  have r1 : R₁ (S w' a') = S w a := Submodule.reflection_sub (by rw [hno w' a' haa', hno w a haa])
  let R₂ := (ℝ ∙ (R₁ (S w' b') - S w b))ᗮ.reflection
  have r2 : R₂ (R₁ (S w' b')) = S w b := Submodule.reflection_sub (by rw [LinearIsometryEquiv.norm_map, hno w' b' hbb', hno w b hbb])
  have r3 : R₂ (S w a) = S w a := by
    refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, hin, hab, sub_zero, ← r1, LinearIsometryEquiv.inner_map_map, hin, hab']
  let L : Matrix ι ι ℝ := Matrix.of fun i j => (Real.sqrt (w.π i))⁻¹ * (R₂ (R₁ (S w' (Pi.single j 1)))) i
  have sum : ∀ f, S w' f = ∑ j, f j • S w' (Pi.single j 1) := fun f => by
    ext i
    simp only [S, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne (Ne.symm hj)]; ring) (by simp), Pi.single_eq_same]; ring
  have act : ∀ f i, (L *ᵥ f) i = (Real.sqrt (w.π i))⁻¹ * (R₂ (R₁ (S w' f))) i := fun f i => by
    rw [sum f, map_sum, map_sum, Matrix.mulVec, dotProduct]
    simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show (Real.sqrt (w.π i))⁻¹ * (R₂ (R₁ (S w' (Pi.single j 1)))) i * f j = _
    ring
  have p : ∀ i, Real.sqrt (w.π i) ≠ 0 := fun i => (Real.sqrt_pos.2 (w.π_pos i)).ne'
  have back : ∀ f, S w (L *ᵥ f) = R₂ (R₁ (S w' f)) := fun f => by
    ext i
    show Real.sqrt (w.π i) * (L *ᵥ f) i = _
    rw [act, mul_inv_cancel_left₀ (p i)]
  refine ⟨L, fun f g => ?_, funext fun i => ?_, funext fun i => ?_⟩
  · rw [← hin, back, back, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map, hin]
  · rw [act, r1, r3]; exact inv_mul_cancel_left₀ (p i) _
  · rw [act, r2]; exact inv_mul_cancel_left₀ (p i) _

/-- The network at 197 after a step `h`; for `h = 0` it is the network itself. -/
def bentNet (h : ℝ) : Walk (Fin 17) := if H : 0 < h ∧ h < 1 then flow fam197 h H.1 H.2 1 else fam197.walk

/-- The electron on it, for every `0 ≤ h < 1`. -/
theorem bent_electron {h : ℝ} (h0 : 0 ≤ h) (h1 : h < 1) : eLine h ≠ 0 ∧ eVal h ≠ 3 ∧ ∀ i, 3 * ∑ j, (bentNet h).P i j * eLine h j = eVal h * eLine h i := by
  rcases h0.eq_or_lt with rfl | hp
  · refine ⟨fun hz => ?_, by rw [eVal_zero]; norm_num, fun i => ?_⟩
    · have := congrFun hz 5
      rw [eLine_zero, show eWave 5 = -1 from rfl] at this
      norm_num at this
    · have e : ∀ i j, fam197.walk.P i j = (c197.B i j : ℝ) / 3 := fun i j => by
        show ((c197.B i j).toNat : ℝ) / (((2 : ℕ) : ℝ) + 1) = _
        have : ((c197.B i j).toNat : ℤ) = c197.B i j := Int.toNat_of_nonneg (good197_vendored.2.2.2.1 i j)
        rw [show ((c197.B i j).toNat : ℝ) = (c197.B i j : ℝ) by exact_mod_cast this]; norm_num
      have l : ∑ j, (c197.B i j : ℝ) * (eWave j : ℝ) = -2 * eWave i := by exact_mod_cast electron_line i
      rw [bentNet, dif_neg (by simp), eVal_zero, eLine_zero, ← l, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [eLine_zero, e]; ring
  · refine ⟨eLine_ne hp h1, fun hz => ?_, fun i => ?_⟩
    · have := (bare_mass_grows hp h1).1; rw [hz] at this; norm_num at this
    · rw [bentNet, dif_pos ⟨hp, h1⟩]; exact electron_bends hp h1 i

/-- A link with the factor `z` on the wave `a` of length 1 and nothing on what is at right angles to it. -/
def phased (w : Walk ι) (a : ι → ℝ) (L : Matrix ι ι ℝ) (z : ℂ) : Matrix ι ι ℂ :=
  L.map Complex.ofRealHom * (1 + (z - 1) • Matrix.vecMulVec (fun i => (a i : ℂ)) fun i => ((w.π i * a i : ℝ) : ℂ))

theorem phased_mul (w : Walk ι) (a : ι → ℝ) (L : Matrix ι ι ℝ) (z : ℂ) (f : ι → ℝ) :
    phased w a L z *ᵥ (fun i => (f i : ℂ)) = (fun i => ((L *ᵥ f) i : ℂ)) + ((z - 1) * (net2 w a f : ℂ)) • fun i => ((L *ᵥ a) i : ℂ) := by
  have m : ∀ g : ι → ℝ, L.map Complex.ofRealHom *ᵥ (fun i => (g i : ℂ)) = fun i => ((L *ᵥ g) i : ℂ) := fun g => funext fun i => by
    simp [Matrix.mulVec, dotProduct]
  have d : (fun i => ((w.π i * a i : ℝ) : ℂ)) ⬝ᵥ (fun i => (f i : ℂ)) = (net2 w a f : ℂ) := by
    rw [dotProduct, net2]; push_cast; exact Finset.sum_congr rfl fun i _ => by ring
  have o : ∀ u v g : ι → ℂ, Matrix.vecMulVec u v *ᵥ g = (v ⬝ᵥ g) • u := fun u v g => funext fun i => by
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.vecMulVec_apply]; ring
  rw [phased, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, o, d, Matrix.mulVec_add, m, Matrix.mulVec_smul, Matrix.mulVec_smul, m, smul_smul]

omit [DecidableEq ι] in
/-- The hermitian product of two waves on a network, with the weights of its places. -/
def herm (w : Walk ι) (f g : ι → ℂ) : ℂ := ∑ i, (w.π i : ℂ) * (star (f i) * g i)

/-- **With a phase of size 1 the link keeps every hermitian product**: nothing of any wave is lost on the way, whatever the phase is. -/
theorem phased_keeps (w w' : Walk ι) {a : ι → ℝ} (haa : net2 w' a a = 1) {L : Matrix ι ι ℝ} (iso : ∀ f g, net2 w (L *ᵥ f) (L *ᵥ g) = net2 w' f g) {z : ℂ} (hz : star z * z = 1) (f g : ι → ℂ) :
    herm w (phased w' a L z *ᵥ f) (phased w' a L z *ᵥ g) = herm w' f g := by
  set D : Matrix ι ι ℂ := Matrix.diagonal fun i => (w.π i : ℂ) with hD
  set D' : Matrix ι ι ℂ := Matrix.diagonal fun i => (w'.π i : ℂ) with hD'
  set M : Matrix ι ι ℂ := L.map Complex.ofRealHom with hM
  set Q : Matrix ι ι ℂ := Matrix.vecMulVec (fun i => (a i : ℂ)) (fun i => ((w'.π i * a i : ℝ) : ℂ)) with hQ
  have form : ∀ (w : Walk ι) (f g : ι → ℂ), herm w f g = star f ⬝ᵥ (Matrix.diagonal (fun i => (w.π i : ℂ)) *ᵥ g) := fun w f g => by
    rw [herm, dotProduct]; exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mulVec_diagonal, Pi.star_apply]; ring
  -- the real link
  have real : Mᴴ * D * M = D' := by
    ext i j
    have e := iso (Pi.single i 1) (Pi.single j 1)
    have l : ∀ k, L *ᵥ Pi.single k 1 = fun i => L i k := fun k => funext fun i => by rw [Matrix.mulVec_single_one]; rfl
    rw [l, l] at e
    have lhs : (Mᴴ * D * M) i j = ((net2 w (fun k => L k i) fun k => L k j : ℝ) : ℂ) := by
      rw [Matrix.mul_apply, net2]; push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, hM, Matrix.map_apply, Matrix.map_apply]
      simp only [Complex.ofRealHom_eq_coe, Complex.star_def, Complex.conj_ofReal]; ring
    rw [lhs, e, net2, hD', Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij; rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk]; ring) (by simp), Pi.single_eq_same]; push_cast; ring
    · rw [Finset.sum_eq_zero fun k _ => ?_, Complex.ofReal_zero]
      by_cases hk : k = i
      · subst hk; rw [Pi.single_eq_of_ne hij]; ring
      · rw [Pi.single_eq_of_ne hk]; ring
  -- the projector on the wave `a`
  have qd : Qᴴ * D' = D' * Q := by
    ext i j
    rw [hD', Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply, hQ, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply]
    push_cast; simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
  have qq : Q * Q = Q := by
    have d : (fun i => ((w'.π i * a i : ℝ) : ℂ)) ⬝ᵥ (fun i => (a i : ℂ)) = 1 := by
      rw [show (1 : ℂ) = (net2 w' a a : ℂ) by rw [haa, Complex.ofReal_one], dotProduct, net2]; push_cast; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hQ, Matrix.vecMulVec_mul_vecMulVec, d, one_smul]
  have whole : (phased w' a L z)ᴴ * D * phased w' a L z = D' := by
    have e : (1 + (z - 1) • Q)ᴴ * D' * (1 + (z - 1) • Q) = D' := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, qd, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_add, Matrix.mul_one,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc D' Q Q, qq]
      have c : (z - 1) + (star (z - 1) + star (z - 1) * (z - 1)) = 0 := by rw [star_sub, star_one]; linear_combination hz
      have : D' + (z - 1) • (D' * Q) + (star (z - 1) • (D' * Q) + star (z - 1) • (z - 1) • (D' * Q)) = D' + ((z - 1) + (star (z - 1) + star (z - 1) * (z - 1))) • (D' * Q) := by module
      rw [this, c, zero_smul, add_zero]
    calc (phased w' a L z)ᴴ * D * phased w' a L z = (1 + (z - 1) • Q)ᴴ * (Mᴴ * D * M) * (1 + (z - 1) • Q) := by
          rw [phased, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]; rfl
      _ = D' := by rw [real, e]
  rw [form, form, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, whole]

/-- **The electron in a curvature that changes from place to place, and in a field of phases.** Let the network at 197 make at every site a step of its own, `0 ≤ s x < 1`. There are waves `e x` of the electron and `g x` of light at every site, of length 1 and at right angles, and links `L` between the networks that keep every product of waves, such that for every field of phases `z`, put on the electron's line alone (`phased`):
the electron stays on its line at every site and obeys Wilson's operator for one particle with the phases `z` and the mass `3 − eVal (s x)` of the place; and light, on the same links, stays light, sees no phase and has no mass. -/
theorem electron_carried {s : (Fin 4 → ℤ) → ℝ} (hs0 : ∀ x, 0 ≤ s x) (hs1 : ∀ x, s x < 1) :
    ∃ (e g : (Fin 4 → ℤ) → Fin 17 → ℝ) (L : (Fin 4 → ℤ) → (Fin 4 → ℤ) → Matrix (Fin 17) (Fin 17) ℝ), (∀ x, ∃ c : ℝ, 0 < c ∧ e x = c • eLine (s x)) ∧ (∀ x, ∃ c : ℝ, 0 < c ∧ g x = fun _ => c) ∧
      (∀ x, net2 (bentNet (s x)) (e x) (e x) = 1 ∧ net2 (bentNet (s x)) (g x) (g x) = 1 ∧ net2 (bentNet (s x)) (e x) (g x) = 0) ∧
      (∀ x v f f', net2 (bentNet (s x)) (L x v *ᵥ f) (L x v *ᵥ f') = net2 (bentNet (s (x + v))) f f') ∧ ∀ z : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℂ,
      (∀ x v f f', star (z x v) * z x v = 1 → herm (bentNet (s x)) (phased (bentNet (s (x + v))) (e (x + v)) (L x v) (z x v) *ᵥ f) (phased (bentNet (s (x + v))) (e (x + v)) (L x v) (z x v) *ᵥ f') = herm (bentNet (s (x + v))) f f') ∧
      (∀ (χ : (Fin 4 → ℤ) → Fin 4 → ℂ) x, curvedWilson (fun x => bentNet (s x)) (fun x v => phased (bentNet (s (x + v))) (e (x + v)) (L x v) (z x v)) (fun y => Matrix.vecMulVec (χ y) fun i => (e y i : ℂ)) x =
        Matrix.vecMulVec (lineWilson (fun y => 3 - (eVal (s y) : ℂ)) z χ x) fun i => (e x i : ℂ)) ∧
      ∀ (χ : (Fin 4 → ℤ) → Fin 4 → ℂ) x, curvedWilson (fun x => bentNet (s x)) (fun x v => phased (bentNet (s (x + v))) (e (x + v)) (L x v) (z x v)) (fun y => Matrix.vecMulVec (χ y) fun i => (g y i : ℂ)) x =
        Matrix.vecMulVec (lineWilson (fun _ => 0) (fun _ _ => 1) χ x) fun i => (g x i : ℂ) := by
  -- waves of length 1
  have pos : ∀ (w : Walk (Fin 17)) (f : Fin 17 → ℝ), f ≠ 0 → 0 < net2 w f f := fun w f hf => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
    exact Finset.sum_pos' (fun i _ => mul_nonneg (w.π_pos i).le (mul_self_nonneg _)) ⟨i, Finset.mem_univ i, mul_pos (w.π_pos i) (mul_self_pos.2 hi)⟩
  have unit : ∀ (w : Walk (Fin 17)) (f : Fin 17 → ℝ), f ≠ 0 → net2 w ((Real.sqrt (net2 w f f))⁻¹ • f) ((Real.sqrt (net2 w f f))⁻¹ • f) = 1 := fun w f hf => by
    have p := pos w f hf
    have q := Real.mul_self_sqrt p.le
    have e : net2 w ((Real.sqrt (net2 w f f))⁻¹ • f) ((Real.sqrt (net2 w f f))⁻¹ • f) = (Real.sqrt (net2 w f f))⁻¹ * (Real.sqrt (net2 w f f))⁻¹ * net2 w f f := by
      rw [net2, net2, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e, ← mul_inv, q, inv_mul_cancel₀ p.ne']
  have one0 : (fun _ => 1 : Fin 17 → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  let e : (Fin 4 → ℤ) → Fin 17 → ℝ := fun x => (Real.sqrt (net2 (bentNet (s x)) (eLine (s x)) (eLine (s x))))⁻¹ • eLine (s x)
  let g : (Fin 4 → ℤ) → Fin 17 → ℝ := fun x => (Real.sqrt (net2 (bentNet (s x)) (fun _ => 1) (fun _ => 1)))⁻¹ • fun _ => 1
  have hb := fun x => bent_electron (hs0 x) (hs1 x)
  have he : ∀ x, net2 (bentNet (s x)) (e x) (e x) = 1 := fun x => unit _ _ (hb x).1
  have hg : ∀ x, net2 (bentNet (s x)) (g x) (g x) = 1 := fun x => unit _ _ one0
  have heg : ∀ x, net2 (bentNet (s x)) (e x) (g x) = 0 := fun x => by
    have := off_light (bentNet (s x)) (hb x).2.1 (hb x).2.2
    rw [net2, ← mul_zero ((Real.sqrt (net2 (bentNet (s x)) (eLine (s x)) (eLine (s x))))⁻¹ * (Real.sqrt (net2 (bentNet (s x)) (fun _ => 1) (fun _ => 1)))⁻¹), ← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [e, g, Pi.smul_apply, smul_eq_mul]; ring
  choose L iso Le Lg using fun x v : Fin 4 → ℤ => exists_carry (bentNet (s x)) (bentNet (s (x + v))) (he x) (hg x) (heg x) (he (x + v)) (hg (x + v)) (heg (x + v))
  have scale : ∀ (c : ℝ) (w : Walk (Fin 17)) (f : Fin 17 → ℝ) (l : ℝ), (∀ i, 3 * ∑ j, w.P i j * f j = l * f i) → ∀ i, 3 * ∑ j, (w.P i j : ℂ) * ((c • f) j : ℂ) = (l : ℂ) * ((c • f) i : ℂ) := fun c w f l hl i => by
    have : 3 * ∑ j, w.P i j * (c • f) j = l * (c • f) i := by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show l * (c * f i) = c * (l * f i) by ring, ← hl i, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    exact_mod_cast this
  refine ⟨e, g, L, fun x => ⟨_, inv_pos.2 (Real.sqrt_pos.2 (pos _ _ (hb x).1)), rfl⟩, fun x => ⟨(Real.sqrt (net2 (bentNet (s x)) (fun _ => 1) (fun _ => 1)))⁻¹, inv_pos.2 (Real.sqrt_pos.2 (pos _ _ one0)), funext fun i => by simp only [g, Pi.smul_apply, smul_eq_mul, mul_one]⟩, fun x => ⟨he x, hg x, heg x⟩, iso, fun z => ⟨fun x v f f' hz => phased_keeps _ _ (he (x + v)) (iso x v) hz f f', fun χ x => ?_, fun χ x => ?_⟩⟩
  · refine carried (l := fun y => (eVal (s y) : ℂ)) (z := z) (fun x => scale _ _ _ _ (hb x).2.2) (fun x v _ => ?_) χ x
    rw [phased_mul, he, Le]; push_cast; module
  · have h := carried (w := fun x => bentNet (s x)) (L := fun x v => phased (bentNet (s (x + v))) (e (x + v)) (L x v) (z x v)) (a := fun y i => (g y i : ℂ)) (l := fun _ => ((3 : ℝ) : ℂ)) (z := fun _ _ => 1)
      (fun x => scale _ _ _ 3 fun i => by simp only [mul_one]; rw [(bentNet (s x)).ward]; norm_num) (fun x v _ => by rw [phased_mul, heg, Lg]; push_cast; module) χ x
    rwa [show (fun _ : Fin 4 → ℤ => (3 : ℂ) - ((3 : ℝ) : ℂ)) = fun _ => 0 from funext fun _ => by push_cast; ring] at h

end RH.ThesisDirac
