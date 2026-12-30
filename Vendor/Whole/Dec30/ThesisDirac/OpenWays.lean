import Vendor.Whole.Dec30.ThesisDirac.TwoFields

/-!
# The 24 ways with weights: what loads them, and the metric that they carry

Tom, 2026-12-30: "Open the links / I give the 24 ways weights and phases from the same action, so light and the vortex act". Twenty-fourth file of the folder. So far the ways between the sites all weigh 1, and only the network inside a site had weights.

**Where it was.** Tom's `D4_LIGHT_FIELD_AND_RICCI_VACUUM_SOURCE.md` (4 October) has the 24 ways as a tight frame, `EᵀE = 6`, and the four light combinations of the links in Dirac's vertex. `H4_VARIATIONAL_METRIC_AND_SPINOR_CARRIER.md` (4 October) has the law of the coframe, `F = 1 − h/2`, `δγ = −½hγ`. Chapter 12 §12.2.1a asks for a map from a source to the weights of edges, there for the `q = 7` channel and its graph.
In Lean the tree has Einstein's equation for weak fields (`RH.GravityLaw.Linearised`) and the even moments of such sets of vectors (`RH.DimensionVelocity.Round4`, `RH.FourD.hurwitz_moment_four`). New here: a map from the fields to the weights of these ways, and back.

* **`openWilson`**: the motion with a weight `ω` and a phase `z` on every way; `open_flat`: with all of them 1 it is the old one. **`open_is_linear`**: its energy is linear in the weights, so it is a matter term of the site's action, as the network's was. `wayLoad` is what stands at each weight; `loads_are_mass`: on a solution all of it adds up to the mass.
* **`link_load`**: for any fields, the hop there and back together: Wilson's square of the difference, and the current of the motion from both ends.
* **`rest_load`**: the electron at rest loads the ways that go in time and no other: a way `v` and its reverse carry `v₀² m/6`, exactly, for every mass. **`load_is_stress`**: for a long plane wave it is `v·T·v/6`, with `T` momentum times current, the stress tensor.
* **`light_stress`**, **`light_load`**, **`light_loads`**: a wave without mass, called light here, has `T = k k` times a number and loads the ways, not all alike. The network it did not load at all (`light_no_load`).
* **`coframe`**, **`cone_is_coframe`**, `kslash_sq`: weights on the ways are a coframe `E = Σ ω v v/12`, every wave of small momentum moves by `γ·Ek`, and one without mass on the cone `(Ek)² = 0`. **`rest_weighed`**: at rest, exactly, the weights change the mass to `m/E₀₀`.
* **`ways_curved`**: with weights that change from place to place, one for every link, the motion is `γ(E∂ + ½∂E)`, which to the first order in the weights is Dirac's in a curved space, with the connection of the spinor.
* **`quad_inj`**, **`coframe_slope`**: weights `e^{−v·H·v}` carry all ten numbers of a symmetric tensor `H`, and change the coframe by `−(tr H + 2H)/3`. `quad_norm`.

**What it teaches.** A road inside the network is loaded by how a wave differs from place to place there, and light does not. A way between the sites is loaded by the motion, and everything moves or has mass. What a long wave says to the 24 ways is one tensor, the stress tensor, and what the weights say back to it is one tensor too, a metric. So on the ways the same action gives a field that all waves make and all feel, light among them.

**Triviality check.** `load_is_stress` is the first order of a difference. The content is in `ways_four`: the 24 ways are so even that a tensor of the second order goes in and comes out as a tensor, with no direction set apart. It is known, the roots of D₄ are a spherical 5-design, and lattice gases have used these same 24 ways for it. Twelve pairs of ways carry ten numbers; the two left over are no metric.
**Put in:** that a weight stands before the whole hop, Wilson's term with it. **In the time of this lattice** the momentum density of anything that moves is imaginary, so its load is not real; real weights take the load of bodies at rest.

What is not here: that the phases of the links, the photon, feel the weights.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix RH.ChemicalPotential Filter Topology
open RH.QuarkPair (eg eg_clifford)
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## The operator with open ways -/

section Open

/-- **The motion over the ways with weights `ω` and phases `z` on them**, less a mass. With all of them 1 it is `lineWilson`. -/
def openWilson (ω : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ) (m : (Fin 4 → ℤ) → ℂ) (z : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℂ) (χ : (Fin 4 → ℤ) → Fin 4 → ℂ) (x : Fin 4 → ℤ) : Fin 4 → ℂ :=
  (1 / 12 : ℂ) • ∑ v ∈ ways, (ω x v : ℂ) • ((3 : ℂ) • (χ x - z x v • χ (x + v)) + slash v *ᵥ (z x v • χ (x + v))) - m x • χ x

theorem open_flat (m : (Fin 4 → ℤ) → ℂ) (z : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℂ) (χ : (Fin 4 → ℤ) → Fin 4 → ℂ) (x : Fin 4 → ℤ) : openWilson (fun _ _ => 1) m z χ x = lineWilson m z χ x := by
  simp only [openWilson, lineWilson, Complex.ofReal_one, one_smul]

/-- What the fields `η`, `χ` load on the way `v` at the site `x`: the part of the energy that its weight multiplies. -/
def wayLoad (η : (Fin 4 → ℤ) → Fin 4 → ℂ) (z : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℂ) (χ : (Fin 4 → ℤ) → Fin 4 → ℂ) (x v : Fin 4 → ℤ) : ℂ :=
  1 / 12 * (3 * (η x ⬝ᵥ χ x - z x v * (η x ⬝ᵥ χ (x + v))) + z x v * (η x ⬝ᵥ (slash v *ᵥ χ (x + v))))

/-- **The energy of the motion is linear in the weights of the ways**, so it is a matter term of the site's action, as the network's was. -/
theorem open_is_linear (ω : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ) (m : (Fin 4 → ℤ) → ℂ) (z : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℂ) (η χ : (Fin 4 → ℤ) → Fin 4 → ℂ) (x : Fin 4 → ℤ) :
    η x ⬝ᵥ openWilson ω m z χ x = ∑ v ∈ ways, (ω x v : ℂ) * wayLoad η z χ x v - m x * (η x ⬝ᵥ χ x) := by
  rw [openWilson, dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_sum, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [wayLoad, dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_sub, dotProduct_smul, Matrix.mulVec_smul, dotProduct_smul]
  simp only [smul_eq_mul]; ring

/-- **On a solution the loads of all ways add up to the mass.** -/
theorem loads_are_mass {ω : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ} {m : (Fin 4 → ℤ) → ℂ} {z : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℂ} {χ : (Fin 4 → ℤ) → Fin 4 → ℂ} {x : Fin 4 → ℤ} (h : openWilson ω m z χ x = 0) (η : (Fin 4 → ℤ) → Fin 4 → ℂ) :
    ∑ v ∈ ways, (ω x v : ℂ) * wayLoad η z χ x v = m x * (η x ⬝ᵥ χ x) := by
  have := open_is_linear ω m z η χ x
  rw [h, dotProduct_zero] at this; exact (sub_eq_zero.1 this.symm)

theorem dot_phase (α β : ℂ) (a b : Fin 4 → ℂ) : (α • a) ⬝ᵥ (β • b) = α * β * (a ⬝ᵥ b) := by rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem slash_neg (v : Fin 4 → ℤ) : slash (-v) = -slash v := by
  simp only [slash, Pi.neg_apply, Int.cast_neg, neg_smul, Finset.sum_neg_distrib]

/-- **The load of a link, for any fields**: the hop there and the hop back together. The first part is Wilson's, the square of the difference; the second is the current of the motion from both ends. -/
theorem link_load (η χ : (Fin 4 → ℤ) → Fin 4 → ℂ) (x v : Fin 4 → ℤ) :
    wayLoad η (fun _ _ => 1) χ x v + wayLoad η (fun _ _ => 1) χ (x + v) (-v) = 1 / 12 * (3 * ((η (x + v) - η x) ⬝ᵥ (χ (x + v) - χ x)) + η x ⬝ᵥ (slash v *ᵥ χ (x + v)) - η (x + v) ⬝ᵥ (slash v *ᵥ χ x)) := by
  simp only [wayLoad, add_neg_cancel_right, slash_neg, Matrix.neg_mulVec, dotProduct_neg, sub_dotProduct, dotProduct_sub]; ring

theorem still_slash (v : Fin 4 → ℤ) : still ⬝ᵥ (slash v *ᵥ still) = -(2 * (v 0 : ℂ)) := by
  simp [slash, Fin.sum_univ_four, RH.QuarkPair.eg, RH.DiracTwistor.gam, still, Matrix.mulVec, dotProduct, Matrix.add_apply]; ring

theorem still_still : still ⬝ᵥ still = 2 := by simp [still, dotProduct, Fin.sum_univ_four]; norm_num

/-- **The electron at rest loads the ways that go in time, by its mass, and no other**: a way `v` and its reverse together carry `v₀² m/6` of the whole, exactly. In the words of physics its stress tensor is `diag(m, 0, 0, 0)`. -/
theorem rest_load {t m : ℂ} (ht : t ≠ 0) (h : 2 * t ^ 2 - (3 - m) * t + 1 = 0) (x : Fin 4 → ℤ) {v : Fin 4 → ℤ} (hv : v ∈ ways) :
    wayLoad (fun y => t⁻¹ ^ y 0 • still) (fun _ _ => 1) (fun y => t ^ y 0 • still) x v + wayLoad (fun y => t⁻¹ ^ y 0 • still) (fun _ _ => 1) (fun y => t ^ y 0 • still) x (-v) = (v 0 : ℂ) ^ 2 * m / 6 * ((t⁻¹ ^ x 0 • still) ⬝ᵥ (t ^ x 0 • still)) := by
  have p : ∀ k : ℤ, t⁻¹ ^ x 0 * t ^ (x 0 + k) = t ^ k := fun k => by rw [zpow_add₀ ht, ← mul_assoc, _root_.inv_zpow, inv_mul_cancel₀ (zpow_ne_zero _ ht), one_mul]
  have p0 : t⁻¹ ^ x 0 * t ^ x 0 = 1 := by have := p 0; rwa [add_zero, zpow_zero] at this
  have L : ∀ w : Fin 4 → ℤ, wayLoad (fun y => t⁻¹ ^ y 0 • still) (fun _ _ => 1) (fun y => t ^ y 0 • still) x w = 1 / 12 * (3 * (2 - t ^ w 0 * 2) + t ^ w 0 * -(2 * (w 0 : ℂ))) := fun w => by
    simp only [wayLoad, Matrix.mulVec_smul, dot_phase, still_slash, still_still, one_mul, p0, Pi.add_apply, p]
  rw [L, L, dot_phase, still_still, p0, Pi.neg_apply]
  have b : ∀ v ∈ ways, v 0 = -1 ∨ v 0 = 0 ∨ v 0 = 1 := by decide +kernel
  have hm : m = 3 - 2 * t - t⁻¹ := by field_simp; linear_combination h
  rcases b v hv with e | e | e <;> rw [e] <;> simp [hm] <;> field_simp <;> ring

end Open

/-! ## The load is the stress tensor -/

section Stress

/-- `k · y`. -/
def kdot (k : Fin 4 → ℂ) (y : Fin 4 → ℤ) : ℂ := ∑ μ, k μ * (y μ : ℂ)

theorem kdot_add (k : Fin 4 → ℂ) (x v : Fin 4 → ℤ) : kdot k (x + v) = kdot k x + kdot k v := by
  simp only [kdot, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

theorem kdot_neg (k : Fin 4 → ℂ) (v : Fin 4 → ℤ) : kdot k (-v) = -kdot k v := by
  simp only [kdot, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]

/-- The stress tensor of a wave with the momentum `k` and the amplitudes `e`, `u`: momentum times current. -/
def stress (k : Fin 4 → ℂ) (e u : Fin 4 → ℂ) (μ ν : Fin 4) : ℂ := Complex.I * k μ * (e ⬝ᵥ (eg ν *ᵥ u))

theorem slash_dot (e u : Fin 4 → ℂ) (v : Fin 4 → ℤ) : e ⬝ᵥ (slash v *ᵥ u) = ∑ ν, (v ν : ℂ) * (e ⬝ᵥ (eg ν *ᵥ u)) := by
  rw [slash, Matrix.sum_mulVec, dotProduct_sum]; exact Finset.sum_congr rfl fun ν _ => by rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- **For a long plane wave the load of a way `v` and its reverse is `v·T·v/6`, with the stress tensor `T` of the wave**, of which the ways see the symmetric part. -/
theorem load_is_stress (k e u : Fin 4 → ℂ) (x v : Fin 4 → ℤ) :
    HasDerivAt (fun ε : ℂ => wayLoad (fun y => Complex.exp (-(Complex.I * ε * kdot k y)) • e) (fun _ _ => 1) (fun y => Complex.exp (Complex.I * ε * kdot k y) • u) x v +
      wayLoad (fun y => Complex.exp (-(Complex.I * ε * kdot k y)) • e) (fun _ _ => 1) (fun y => Complex.exp (Complex.I * ε * kdot k y) • u) x (-v))
      (1 / 6 * ∑ μ, ∑ ν, (v μ : ℂ) * (v ν : ℂ) * stress k e u μ ν) 0 := by
  have L : ∀ (ε : ℂ) (w : Fin 4 → ℤ), wayLoad (fun y => Complex.exp (-(Complex.I * ε * kdot k y)) • e) (fun _ _ => 1) (fun y => Complex.exp (Complex.I * ε * kdot k y) • u) x w =
      1 / 12 * (3 * (e ⬝ᵥ u - Complex.exp (ε * (Complex.I * kdot k w)) * (e ⬝ᵥ u)) + Complex.exp (ε * (Complex.I * kdot k w)) * (e ⬝ᵥ (slash w *ᵥ u))) := fun ε w => by
    have p0 : Complex.exp (-(Complex.I * ε * kdot k x)) * Complex.exp (Complex.I * ε * kdot k x) = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have p1 : Complex.exp (-(Complex.I * ε * kdot k x)) * Complex.exp (Complex.I * ε * kdot k (x + w)) = Complex.exp (ε * (Complex.I * kdot k w)) := by rw [← Complex.exp_add, kdot_add]; congr 1; ring
    simp only [wayLoad, Matrix.mulVec_smul, dot_phase, one_mul, p0, p1]
  simp only [L, slash_neg, Matrix.neg_mulVec, dotProduct_neg, kdot_neg]
  have E : ∀ a : ℂ, HasDerivAt (fun ε : ℂ => Complex.exp (ε * a)) a 0 := fun a => by
    refine ((hasDerivAt_id (0 : ℂ)).mul_const a).cexp.congr_deriv ?_; simp
  have a := E (Complex.I * kdot k v); have b := E (Complex.I * -kdot k v)
  refine ((((((a.mul_const (e ⬝ᵥ u)).const_sub (e ⬝ᵥ u)).const_mul 3).add (a.mul_const (e ⬝ᵥ (slash v *ᵥ u)))).const_mul (1 / 12)).add
    ((((b.mul_const (e ⬝ᵥ u)).const_sub (e ⬝ᵥ u)).const_mul 3).add (b.mul_const (-(e ⬝ᵥ (slash v *ᵥ u))))|>.const_mul (1 / 12))).congr_deriv ?_
  have s : ∑ μ, ∑ ν, (v μ : ℂ) * (v ν : ℂ) * stress k e u μ ν = Complex.I * kdot k v * (e ⬝ᵥ (slash v *ᵥ u)) := by
    rw [slash_dot, kdot, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by rw [stress]; ring
  rw [s]; ring

/-- `γ·k`. -/
def kslash (k : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ := ∑ μ, k μ • eg μ

theorem eg_kslash (k : Fin 4 → ℂ) (ν : Fin 4) : eg ν * kslash k = (2 * k ν) • 1 - kslash k * eg ν := by
  have c : ∀ μ, eg ν * eg μ = (if ν = μ then (2 : ℂ) else 0) • 1 - eg μ * eg ν := fun μ => by
    have := eg_clifford ν μ
    rw [← this]; abel_nf
  rw [kslash, Finset.mul_sum, Finset.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, c, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
  congr 2; simp [mul_comm]

/-- **The current of light is along its momentum**: if `e` and `u = γ·k w` are waves without mass, the stress tensor is `2i(e·w) k k`. -/
theorem light_stress {k e : Fin 4 → ℂ} (he : e ᵥ* kslash k = 0) (w : Fin 4 → ℂ) (μ ν : Fin 4) : stress k e (kslash k *ᵥ w) μ ν = 2 * Complex.I * (e ⬝ᵥ w) * (k μ * k ν) := by
  have : e ⬝ᵥ (eg ν *ᵥ (kslash k *ᵥ w)) = 2 * k ν * (e ⬝ᵥ w) := by
    rw [Matrix.mulVec_mulVec, eg_kslash, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec e (kslash k), he, zero_dotProduct, sub_zero]
  rw [stress, this]; ring

/-- **What light loads**: `(i/3)(e·w)(k·v)²` on a way and its reverse. -/
theorem light_load {k e : Fin 4 → ℂ} (he : e ᵥ* kslash k = 0) (w : Fin 4 → ℂ) (v : Fin 4 → ℤ) : 1 / 6 * ∑ μ, ∑ ν, (v μ : ℂ) * (v ν : ℂ) * stress k e (kslash k *ᵥ w) μ ν = Complex.I / 3 * (e ⬝ᵥ w) * kdot k v ^ 2 := by
  simp only [light_stress he]
  rw [sq, kdot, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by ring

/-- `(γ·k)² = k·k`, for a momentum of any kind. -/
theorem kslash_sq (k : Fin 4 → ℂ) : kslash k * kslash k = (∑ μ, k μ ^ 2) • 1 := by
  have e : kslash k * kslash k = ∑ ν, k ν • (eg ν * kslash k) := by
    nth_rw 1 [kslash]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ν _ => by rw [Matrix.smul_mul]
  have f : ∑ ν, k ν • (kslash k * eg ν) = kslash k * kslash k := by
    nth_rw 3 [kslash]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by rw [Matrix.mul_smul]
  have g : kslash k * kslash k = (2 * ∑ μ, k μ ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - kslash k * kslash k := by
    nth_rw 1 [e]; simp only [eg_kslash, smul_sub, Finset.sum_sub_distrib, f, smul_smul, ← Finset.sum_smul]
    congr 2; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by ring
  have h2 : (2 : ℂ) • (kslash k * kslash k) = (2 : ℂ) • ((∑ μ, k μ ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    rw [two_smul, smul_smul]; nth_rw 1 [g]; rw [sub_add_cancel]
  exact smul_right_injective _ (two_ne_zero) h2

theorem ways_two (k : Fin 4 → ℂ) : ∑ v ∈ ways, kdot k v ^ 2 = 12 * ∑ μ, k μ ^ 2 := by
  rw [ways_sum]; simp [kdot, Fin.sum_univ_four]; ring

/-- **Light loads the ways.** For a momentum of light, `k·k = 0`, `k ≠ 0`, the number `(k·v)²` in its load (`light_load`) is not the same on all ways. In the network it loads nothing (`light_no_load`). -/
theorem light_loads {k : Fin 4 → ℂ} (h0 : ∑ μ, k μ ^ 2 = 0) (hk : k ≠ 0) : ¬ ∃ c, ∀ v ∈ ways, kdot k v ^ 2 = c := by
  rintro ⟨c, h⟩
  have s := ways_two k
  rw [Finset.sum_congr rfl h, Finset.sum_const, ways_card, h0, mul_zero, nsmul_eq_mul] at s
  have c0 : c = 0 := by simpa using s
  have z : ∀ v ∈ ways, kdot k v = 0 := fun v hv => by have := h v hv; rw [c0] at this; exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  apply hk; funext μ
  have e := fun (a b c d : ℤ) (hv : ![a, b, c, d] ∈ ways) => z ![a, b, c, d] hv
  have r1 := e 1 1 0 0 (by decide); have r2 := e 1 (-1) 0 0 (by decide); have r3 := e 0 0 1 1 (by decide); have r4 := e 0 0 1 (-1) (by decide)
  simp [kdot, Fin.sum_univ_four] at r1 r2 r3 r4
  fin_cases μ
  · show k 0 = 0; linear_combination (r1 + r2) / 2
  · show k 1 = 0; linear_combination (r1 - r2) / 2
  · show k 2 = 0; linear_combination (r3 + r4) / 2
  · show k 3 = 0; linear_combination (r3 - r4) / 2

end Stress

/-! ## The weights of the ways are a metric -/

section Metric

/-- `v·H·v`. -/
def quad (H : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℤ) : ℝ := ∑ α, ∑ β, H α β * ((v α : ℝ) * v β)

/-- The coframe that weights on the ways make. With all of them 1 it is 1. -/
def coframe (ω : (Fin 4 → ℤ) → ℝ) (μ ν : Fin 4) : ℝ := 1 / 12 * ∑ v ∈ ways, ω v * ((v μ : ℝ) * v ν)

theorem ways_four (μ ν α β : Fin 4) : ∑ v ∈ ways, v μ * v ν * (v α * v β) = 4 * ((if μ = ν then 1 else 0) * (if α = β then 1 else 0) + (if μ = α then 1 else 0) * (if ν = β then 1 else 0) + (if μ = β then 1 else 0) * (if ν = α then 1 else 0)) := by
  revert μ ν α β; decide +kernel

theorem ways_pair (μ ν : Fin 4) : ∑ v ∈ ways, v μ * v ν = if μ = ν then 12 else 0 := by revert μ ν; decide +kernel

theorem coframe_one (μ ν : Fin 4) : coframe (fun _ => 1) μ ν = if μ = ν then 1 else 0 := by
  have := ways_pair μ ν
  have r : ∑ v ∈ ways, ((v μ : ℝ) * v ν) = if μ = ν then 12 else 0 := by exact_mod_cast this
  simp only [coframe, one_mul, r]; split_ifs <;> norm_num

theorem quad_moment (H : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) : ∑ v ∈ ways, quad H v * ((v μ : ℝ) * v ν) = 4 * ((if μ = ν then ∑ α, H α α else 0) + H μ ν + H ν μ) := by
  have f : ∀ α β, ∑ v ∈ ways, ((v μ : ℝ) * v ν * (v α * v β)) = 4 * ((if μ = ν then 1 else 0) * (if α = β then 1 else 0) + (if μ = α then 1 else 0) * (if ν = β then 1 else 0) + (if μ = β then 1 else 0) * (if ν = α then 1 else 0)) := fun α β => by exact_mod_cast ways_four μ ν α β
  have e : ∑ v ∈ ways, quad H v * ((v μ : ℝ) * v ν) = ∑ α, ∑ β, H α β * ∑ v ∈ ways, ((v μ : ℝ) * v ν * (v α * v β)) := by
    simp only [quad, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun v _ => by ring
  rw [e]; simp only [f]
  fin_cases μ <;> fin_cases ν <;> simp [Fin.sum_univ_four] <;> ring

/-- **What weights `e^{−t v·H·v}` do to the coframe**, to first order: `−(tr H + H + Hᵀ)/3`. -/
theorem coframe_slope (H : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) : HasDerivAt (fun t : ℝ => coframe (fun v => Real.exp (-(t * quad H v))) μ ν) (-(((if μ = ν then ∑ α, H α α else 0) + H μ ν + H ν μ) / 3)) 0 := by
  have d : ∀ v ∈ ways, HasDerivAt (fun t : ℝ => Real.exp (-(t * quad H v)) * ((v μ : ℝ) * v ν)) (-(quad H v * ((v μ : ℝ) * v ν))) 0 := fun v _ => by
    refine ((((hasDerivAt_id (0 : ℝ)).mul_const (quad H v)).neg.exp).mul_const _).congr_deriv ?_; simp
  refine ((HasDerivAt.fun_sum d).const_mul (1 / 12)).congr_deriv ?_
  rw [Finset.sum_neg_distrib, quad_moment]; ring

/-- **No part of a symmetric tensor is lost on the ways**: if `v·H·v` is zero on all of them, `H` is zero. So the logarithms of the weights carry all ten numbers of a metric. -/
theorem quad_inj {H : Matrix (Fin 4) (Fin 4) ℝ} (hs : ∀ μ ν, H μ ν = H ν μ) (h : ∀ v ∈ ways, quad H v = 0) : H = 0 := by
  have q := fun (a b c d : ℤ) (hv : ![a, b, c, d] ∈ ways) => h ![a, b, c, d] hv
  have r01 := q 1 1 0 0 (by decide); have s01 := q 1 (-1) 0 0 (by decide); have r02 := q 1 0 1 0 (by decide); have s02 := q 1 0 (-1) 0 (by decide)
  have r03 := q 1 0 0 1 (by decide); have s03 := q 1 0 0 (-1) (by decide); have r12 := q 0 1 1 0 (by decide); have s12 := q 0 1 (-1) 0 (by decide)
  have r13 := q 0 1 0 1 (by decide); have s13 := q 0 1 0 (-1) (by decide); have r23 := q 0 0 1 1 (by decide); have s23 := q 0 0 1 (-1) (by decide)
  simp [quad, Fin.sum_univ_four] at r01 s01 r02 s02 r03 s03 r12 s12 r13 s13 r23 s23
  have a := hs 0 1; have b := hs 0 2; have c := hs 0 3; have d := hs 1 2; have e := hs 1 3; have f := hs 2 3
  ext μ ν; fin_cases μ <;> fin_cases ν <;> simp <;> linarith

/-- **The square of a tensor on the ways**: `Σ (v·H·v)² = 4 (2 H·H + (tr H)²)`. (For every such set of vectors it is `RH.DimensionVelocity.Round4.sum_quad_sq`.) -/
theorem quad_norm {H : Matrix (Fin 4) (Fin 4) ℝ} (hs : ∀ μ ν, H μ ν = H ν μ) : ∑ v ∈ ways, quad H v ^ 2 = 4 * (2 * ∑ μ, ∑ ν, H μ ν ^ 2 + (∑ μ, H μ μ) ^ 2) := by
  have e : ∑ v ∈ ways, quad H v ^ 2 = ∑ μ, ∑ ν, H μ ν * ∑ v ∈ ways, quad H v * ((v μ : ℝ) * v ν) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun μ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sq]; nth_rw 1 [quad]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ν _ => by ring
  rw [e]; simp only [quad_moment]
  simp only [Fin.sum_univ_four, hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2]; simp; ring

/-- **Long waves move in the metric of the weights.** With weights that are the same for a way and its reverse, the motion of a wave of small momentum `εk` is `iε γ·Ek`, with the coframe `E`. Its square is `(Ek)²` (`kslash_sq`), so a wave without mass moves on the cone `(Ek)² = 0`. -/
theorem cone_is_coframe (ω : (Fin 4 → ℤ) → ℝ) (hω : ∀ v, ω (-v) = ω v) (k : Fin 4 → ℂ) (u : Fin 4 → ℂ) :
    HasDerivAt (fun ε : ℂ => (1 / 12 : ℂ) • ∑ v ∈ ways, (ω v : ℂ) • ((3 * (1 - Complex.exp (ε * (Complex.I * kdot k v)))) • u + Complex.exp (ε * (Complex.I * kdot k v)) • (slash v *ᵥ u)))
      (Complex.I • (kslash (fun μ => ∑ ν, (coframe ω μ ν : ℂ) * k ν) *ᵥ u)) 0 := by
  set c : (Fin 4 → ℤ) → ℂ := fun v => Complex.I * kdot k v with hc
  have E : ∀ a : ℂ, HasDerivAt (fun ε : ℂ => Complex.exp (ε * a)) a 0 := fun a => by
    refine ((hasDerivAt_id (0 : ℂ)).mul_const a).cexp.congr_deriv ?_; simp
  have d : ∀ v ∈ ways, HasDerivAt (fun ε : ℂ => (ω v : ℂ) • ((3 * (1 - Complex.exp (ε * c v))) • u + Complex.exp (ε * c v) • (slash v *ᵥ u))) ((ω v : ℂ) • ((3 * -(c v)) • u + c v • (slash v *ᵥ u))) 0 := fun v _ =>
    ((((((E (c v)).const_sub 1).const_mul 3).smul_const u).fun_add ((E (c v)).smul_const (slash v *ᵥ u)))).fun_const_smul (ω v : ℂ)
  refine ((HasDerivAt.fun_sum d).fun_const_smul (1 / 12 : ℂ)).congr_deriv ?_
  have odd : ∑ v ∈ ways, (ω v : ℂ) * c v = 0 := by
    have r : ∑ v ∈ ways, (ω v : ℂ) * c v = ∑ v ∈ ways, (ω (-v) : ℂ) * c (-v) := by
      refine Finset.sum_nbij' (fun v => -v) (fun v => -v) (fun v hv => ways_neg v hv) (fun v hv => ways_neg v hv) (fun v _ => neg_neg v) (fun v _ => neg_neg v) fun v _ => by simp only [neg_neg]
    have n : ∀ v, (ω (-v) : ℂ) * c (-v) = -((ω v : ℂ) * c v) := fun v => by rw [hω]; simp only [hc, kdot_neg]; ring
    rw [Finset.sum_congr rfl fun v _ => n v, Finset.sum_neg_distrib] at r
    exact self_eq_neg.1 r
  have split : ∑ v ∈ ways, (ω v : ℂ) • ((3 * -(c v)) • u + c v • (slash v *ᵥ u)) = (-3 * ∑ v ∈ ways, (ω v : ℂ) * c v) • u + ∑ v ∈ ways, ((ω v : ℂ) * c v) • (slash v *ᵥ u) := by
    rw [Finset.mul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [smul_add, smul_smul, smul_smul]; congr 2; ring
  rw [split, odd, mul_zero, zero_smul, zero_add]
  have s : ∀ v, ((ω v : ℂ) * c v) • (slash v *ᵥ u) = ∑ μ, ((ω v : ℂ) * c v * (v μ : ℂ)) • (eg μ *ᵥ u) := fun v => by
    rw [slash, Matrix.sum_mulVec, Finset.smul_sum]; exact Finset.sum_congr rfl fun μ _ => by rw [Matrix.smul_mulVec, smul_smul]
  rw [Finset.sum_congr rfl fun v _ => s v, Finset.sum_comm, kslash, Matrix.sum_mulVec, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_smul, smul_smul, Matrix.smul_mulVec, smul_smul]; congr 1
  simp only [hc, kdot, coframe]; push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun v _ => by ring

/-- **The rest of a wave in the weights, exactly.** Let the weights be the same at all sites, and the same for a way and its reverse, and mix no time with space, `E₀ₖ = 0`. Then the electron at rest obeys the old equation with the mass `m/E₀₀`. -/
theorem rest_weighed {ω : (Fin 4 → ℤ) → ℝ} (hω : ∀ v, ω (-v) = ω v) (hE : ∀ k, k ≠ 0 → coframe ω 0 k = 0) {t : ℂ} (ht : t ≠ 0) (m : ℂ) (x : Fin 4 → ℤ) :
    openWilson (fun _ => ω) (fun _ => m) (fun _ _ => 1) (fun y => t ^ y 0 • still) x = ((coframe ω 0 0 : ℂ) * (3 - 2 * t - t⁻¹) - m) • (t ^ x 0 • still) := by
  set S : (Fin 4 → ℤ) → Fin 4 → ℂ := fun v => (ω v : ℂ) • ((3 * (1 - t ^ v 0)) • still + t ^ v 0 • (slash v *ᵥ still)) with hS
  have one : ∀ v, (ω v : ℂ) • ((3 : ℂ) • (t ^ x 0 • still - (1 : ℂ) • t ^ (x + v) 0 • still) + slash v *ᵥ ((1 : ℂ) • t ^ (x + v) 0 • still)) = t ^ x 0 • S v := fun v => by
    rw [Pi.add_apply, zpow_add₀ ht, one_smul, Matrix.mulVec_smul]; simp only [hS]; module
  have b : ∀ v ∈ ways, v 0 = -1 ∨ v 0 = 0 ∨ v 0 = 1 := by decide +kernel
  have pair : ∀ v ∈ ways, S v + S (-v) = ((ω v : ℂ) * ((v 0 : ℂ) * v 0) * (3 * (2 - t - t⁻¹))) • still + ((ω v : ℂ) * (v 0 : ℂ) * (t - t⁻¹)) • (slash v *ᵥ still) := fun v hv => by
    simp only [hS, hω, slash_neg, Matrix.neg_mulVec, Pi.neg_apply]
    rcases b v hv with e | e | e <;> rw [e] <;> simp <;> module
  have flip : ∑ v ∈ ways, S v = ∑ v ∈ ways, S (-v) :=
    Finset.sum_nbij' (fun v => -v) (fun v => -v) (fun v hv => ways_neg v hv) (fun v hv => ways_neg v hv) (fun v _ => neg_neg v) (fun v _ => neg_neg v) fun v _ => by simp only [neg_neg]
  have m0 : ∑ v ∈ ways, (ω v : ℂ) * ((v 0 : ℂ) * v 0) = 12 * (coframe ω 0 0 : ℂ) := by simp only [coframe]; push_cast; ring
  have mk : ∑ v ∈ ways, ((ω v : ℂ) * (v 0 : ℂ) * (t - t⁻¹)) • (slash v *ᵥ still) = (-(12 * (coframe ω 0 0 : ℂ) * (t - t⁻¹))) • still := by
    have e : ∀ v, ((ω v : ℂ) * (v 0 : ℂ) * (t - t⁻¹)) • (slash v *ᵥ still) = ∑ μ, ((t - t⁻¹) * ((ω v : ℂ) * ((v 0 : ℂ) * v μ))) • (eg μ *ᵥ still) := fun v => by
      rw [slash, Matrix.sum_mulVec, Finset.smul_sum]; exact Finset.sum_congr rfl fun μ _ => by rw [Matrix.smul_mulVec, smul_smul]; congr 1; ring
    rw [Finset.sum_congr rfl fun v _ => e v, Finset.sum_comm]
    have c : ∀ μ, ∑ v ∈ ways, ((t - t⁻¹) * ((ω v : ℂ) * ((v 0 : ℂ) * v μ))) • (eg μ *ᵥ still) = ((t - t⁻¹) * (12 * (coframe ω 0 μ : ℂ))) • (eg μ *ᵥ still) := fun μ => by
      rw [← Finset.sum_smul, ← Finset.mul_sum]; congr 2; simp only [coframe]; push_cast; ring
    rw [Finset.sum_congr rfl fun μ _ => c μ, Finset.sum_eq_single 0 (fun k _ hk => by rw [hE k hk]; simp) (fun h => absurd (Finset.mem_univ _) h), still_time, smul_neg, ← neg_smul]; congr 1; ring
  have dbl : (2 : ℂ) • ∑ v ∈ ways, S v = (24 * ((coframe ω 0 0 : ℂ) * (3 - 2 * t - t⁻¹))) • still := by
    rw [two_smul]; nth_rw 2 [flip]
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl pair, Finset.sum_add_distrib, mk, ← Finset.sum_smul, ← Finset.sum_mul, m0]; module
  have all : ∑ v ∈ ways, S v = (12 * ((coframe ω 0 0 : ℂ) * (3 - 2 * t - t⁻¹))) • still := by
    apply smul_right_injective _ (two_ne_zero (α := ℂ)); show (2 : ℂ) • _ = (2 : ℂ) • _; rw [dbl, smul_smul]; congr 1; ring
  rw [openWilson, Finset.sum_congr rfl fun v _ => one v, ← Finset.smul_sum, all]; module

end Metric

/-! ## Weights that change from place to place -/

section Curved

/-- **With weights that change from place to place the motion is Dirac's in the coframe, with half its divergence.** Every link has one weight, taken at its middle and the same both ways. For small spacing `a` the motion over the 24 ways is `a γ^μ (E_μν ∂_ν + ½ ∂_ν E_μν) ψ`. The second part is what a spinor needs in a curved space, to the first order in the weights. -/
theorem ways_curved {w : (Fin 4 → ℤ) → (Fin 4 → ℝ) → ℝ} {w' : (Fin 4 → ℤ) → (Fin 4 → ℝ) →L[ℝ] ℝ} {ψ : (Fin 4 → ℝ) → Fin 4 → ℂ} {ψ' : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℂ)} {x : Fin 4 → ℝ}
    (even : ∀ v y, w (-v) y = w v y) (hw : ∀ v, HasFDerivAt (w v) (w' v) x) (hψ : HasFDerivAt ψ ψ' x) :
    HasDerivAt (fun a : ℝ => (1 / 12 : ℝ) • ∑ v ∈ ways, w v (x + (a / 2) • fun i => (v i : ℝ)) • ((3 : ℝ) • (ψ x - ψ (x + a • fun i => (v i : ℝ))) + slash v *ᵥ ψ (x + a • fun i => (v i : ℝ))))
      ((1 / 12 : ℝ) • ∑ v ∈ ways, (w v x • (slash v *ᵥ ψ' fun i => (v i : ℝ)) + (w' v (fun i => (v i : ℝ)) / 2) • (slash v *ᵥ ψ x))) 0 := by
  have d : ∀ v ∈ ways, HasDerivAt (fun a : ℝ => w v (x + (a / 2) • fun i => (v i : ℝ)) • ((3 : ℝ) • (ψ x - ψ (x + a • fun i => (v i : ℝ))) + slash v *ᵥ ψ (x + a • fun i => (v i : ℝ))))
      (w v x • ((3 : ℝ) • -(ψ' fun i => (v i : ℝ)) + slash v *ᵥ ψ' fun i => (v i : ℝ)) + (w' v (fun i => (v i : ℝ)) / 2) • ((3 : ℝ) • (ψ x - ψ x) + slash v *ᵥ ψ x)) 0 := fun v _ => by
    set r : Fin 4 → ℝ := fun i => (v i : ℝ) with hr
    have l1 : HasDerivAt (fun a : ℝ => x + a • r) r 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const r).const_add x
    have l2 : HasDerivAt (fun a : ℝ => x + (a / 2) • r) ((1 / 2 : ℝ) • r) 0 := by simpa using (((hasDerivAt_id (0 : ℝ)).div_const 2).smul_const r).const_add x
    have p : HasDerivAt (fun a : ℝ => ψ (x + a • r)) (ψ' r) 0 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hψ) l1
    have q : HasDerivAt (fun a : ℝ => w v (x + (a / 2) • r)) (w' v r / 2) 0 := by
      have := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := w v) (l' := w' v) (f := fun a : ℝ => x + (a / 2) • r) (by simpa using hw v) l2
      refine this.congr_deriv ?_; rw [map_smul, smul_eq_mul]; ring
    have g : HasDerivAt (fun a : ℝ => slash v *ᵥ ψ (x + a • r)) (slash v *ᵥ ψ' r) 0 := by
      refine hasDerivAt_pi.2 fun i => ?_
      have e : ∀ f : Fin 4 → ℂ, (slash v *ᵥ f) i = ∑ j, slash v i j * f j := fun f => rfl
      simp only [e]; exact HasDerivAt.fun_sum fun j _ => ((hasDerivAt_pi.1 p) j).const_mul _
    refine (q.fun_smul (((p.const_sub (ψ x)).fun_const_smul (3 : ℝ)).fun_add g)).congr_deriv ?_
    simp
  refine ((HasDerivAt.fun_sum d).fun_const_smul (1 / 12 : ℝ)).congr_deriv ?_
  congr 1
  have odd : ∑ v ∈ ways, w v x • ((3 : ℝ) • -(ψ' fun i => (v i : ℝ))) = 0 := by
    have r : ∑ v ∈ ways, w v x • ((3 : ℝ) • -(ψ' fun i => (v i : ℝ))) = ∑ v ∈ ways, -(w v x • ((3 : ℝ) • -(ψ' fun i => (v i : ℝ)))) := by
      refine Finset.sum_nbij' (fun v => -v) (fun v => -v) (fun v hv => ways_neg v hv) (fun v hv => ways_neg v hv) (fun v _ => neg_neg v) (fun v _ => neg_neg v) fun v _ => ?_
      have n : (fun i => (((-v) i : ℤ) : ℝ)) = -fun i => (v i : ℝ) := by funext i; simp
      rw [even, n, map_neg]; simp
    rw [Finset.sum_neg_distrib] at r
    have h2 : (2 : ℝ) • ∑ v ∈ ways, w v x • ((3 : ℝ) • -(ψ' fun i => (v i : ℝ))) = 0 := by rw [two_smul]; nth_rw 1 [r]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have e : ∀ v, w v x • ((3 : ℝ) • -(ψ' fun i => (v i : ℝ)) + slash v *ᵥ ψ' fun i => (v i : ℝ)) + (w' v (fun i => (v i : ℝ)) / 2) • ((3 : ℝ) • (ψ x - ψ x) + slash v *ᵥ ψ x) =
      w v x • ((3 : ℝ) • -(ψ' fun i => (v i : ℝ))) + (w v x • (slash v *ᵥ ψ' fun i => (v i : ℝ)) + (w' v (fun i => (v i : ℝ)) / 2) • (slash v *ᵥ ψ x)) := fun v => by rw [sub_self, smul_zero, zero_add, smul_add]; abel
  rw [Finset.sum_congr rfl fun v _ => e v, Finset.sum_add_distrib, odd, zero_add]

end Curved

end RH.ThesisDirac
