import Vendor.Whole.Jan01.TorsionForms.Turns
import Vendor.Whole.Jan01.SchrodingerJoin.Slow

/-!
# The spin of the dust is the electron's: from Dirac's matrices to the turn of the universe

**In plain words.** `Turns.lean` gives the dust a spin by hand. Here the dust is made of electrons. An electron at rest in the sense of Dirac's equation (`γ⁰ u = u`, the electrons of `RH.SchrodingerJoin.dirac_to_schrodinger`) has, in every state, a spin of size exactly `½` in some direction (`rest_spin`).
So a dust of them turns the universe round, with a curvature that is never more than `48 m²`, `m` the electron's mass (`electron_turns`).

* `spinM`: the spin matrices `(i/2) γʲγᵏ` of the tree's `RH.DiracTwistor.gam`. `spinIn u`: the mean spin. **`rest_spin`**: `|⟨S⟩|² = ¼` of the square of the amount, for every `u` at rest.
* **`slow_spin`**: the slow electron of Schrödinger's equation (`RH.SchrodingerJoin.dirac_to_schrodinger`) stays at rest in this sense, so it has the spin `½` at every place and every time.
* **`electron_turns`**: `spin_turns` with the spin of `n` electrons, one way, in the volume `1`.
* **`every_direction`**: for electrons at rest in any states, in any shares, the mean of the square of the spin density is `n²/4`. So the half in Popławski's coefficient (`n²/8`, chapter 12) is not from averaging over the directions.

**What it teaches.** The one number the universe's smallest size asks of matter is its spin for each mass, and for the electron that is `½` for `m`.

**What it is not.** The electrons are many bodies, each with its spin, and not one wave: for Dirac's field itself as the source see `Field.lean`, where it goes the other way. Electrons at rest do not fill a volume at the density of the turn without moving (Pauli). With exclusion the universe still turns, but at Planck's momenta and not at `48 m²`: `RH.Pauli.packed_turns` (`Jan01/Pauli`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.TorsionForms

open Finset Matrix Real RH.GravityLaw RH.TorsionBounce RH.DiracTwistor

/-- **The spin matrices** of Dirac's electron, `(i/2) γ²γ³` and so on round. -/
def spinM (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ := (Complex.I / 2) • ![gam 2 * gam 3, gam 3 * gam 1, gam 1 * gam 2] i

/-- The mean spin in the state `u`. -/
def spinIn (u : Fin 4 → ℂ) (i : Fin 3) : ℝ := (star u ⬝ᵥ (spinM i *ᵥ u)).re

/-- How much there is of `u`. -/
def amount (u : Fin 4 → ℂ) : ℝ := (star u ⬝ᵥ u).re

theorem rest_two {u : Fin 4 → ℂ} (h : gam 0 *ᵥ u = u) : u 2 = u 0 ∧ u 3 = u 1 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [gam, mulVec, dotProduct, Fin.sum_univ_four] at h0 h1
  exact ⟨h0, h1⟩

/-- **An electron at rest has the spin `½`, in every state.** -/
theorem rest_spin {u : Fin 4 → ℂ} (h : gam 0 *ᵥ u = u) : sq3 (spinIn u) = amount u ^ 2 / 4 := by
  obtain ⟨h2, h3⟩ := rest_two h
  simp only [sq3, spinIn, amount, spinM, dotProduct, mulVec, Fin.sum_univ_four, Pi.star_apply, h2, h3]
  simp [gam]
  ring

open MeasureTheory RH.SchrodingerJoin RH.ThesisCh10.Continuum in
/-- **The slow electron carries its spin with it.** The Schrödinger packet that Dirac's electron follows as `c → ∞` has, at every place and time, the spin `½` of what is there. -/
theorem slow_spin {Φ : K → Sp} (h : Tame Φ) (rest : ∀ k, gam 0 *ᵥ Φ k = Φ k) (m t : ℝ) (x : K) :
    sq3 (spinIn (packet (fun k => nsq k / (2 * m)) Φ t x)) = amount (packet (fun k => nsq k / (2 * m)) Φ t x) ^ 2 / 4 := by
  refine rest_spin ?_
  have i : Integrable fun k => wave (fun k => nsq k / (2 * m)) t x k • Φ k := by simpa using h.integrable (mild_one.wave (nsq_cont.div_const _) t x)
  have e := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (gam 0))).integral_comp_comm i
  rw [packet]
  refine Eq.trans e.symm (integral_congr_ae (.of_forall fun k => ?_))
  show gam 0 *ᵥ (wave _ t x k • Φ k) = _
  rw [mulVec_smul, rest]

theorem sq3_smul (n : ℝ) (w : Fin 3 → ℝ) : sq3 (n • w) = n ^ 2 * sq3 w := by simp only [sq3, Pi.smul_apply, smul_eq_mul]; ring

/-- **Electrons turn the universe round.** Dust of electrons at rest, `n` in the volume `1`, in one state `u`, each of the mass `m`. There is one connection whose torsion is their spin and whose Einstein tensor is that of the dust; the volume is never zero, the curvature is never more than `48 m²`, and is that at the turn. -/
theorem electron_turns {G m n : ℝ} (hG : 0 < G) (hm : 0 < m) (hn : 0 < n) {u : Fin 4 → ℂ} (h : gam 0 *ᵥ u = u) (h1 : amount u = 1) :
    let w := n • spinIn u; let S := 2 * π * G * sq3 w
    (∃! A : Conn 4, (∀ p, Keeps (sheared G (m * n) S fun _ _ => 0) A p ∧ cartanL (tors A p) = (8 * π * G) • spinDensity w (scale G (m * n) S) p) ∧
      ∀ p, einA (sheared G (m * n) S fun _ _ => 0) A p = (8 * π * G * (m * n / vol G (m * n) S (p 0))) • uu) ∧
    (∀ t, 0 < vol G (m * n) S t) ∧
    (∀ p : Coord 4, |scalarCurvature (sheared G (m * n) S fun _ _ => 0) p| ≤ 48 * m ^ 2) ∧
    (∀ p : Coord 4, p 0 = 0 → scalarCurvature (sheared G (m * n) S fun _ _ => 0) p = 48 * m ^ 2) := by
  have q : sq3 (n • spinIn u) = n ^ 2 / 4 := by rw [sq3_smul, rest_spin h, h1]; ring
  have hw : n • spinIn u ≠ 0 := fun z => by
    have := pow_pos hn 2
    have z0 : sq3 (0 : Fin 3 → ℝ) = 0 := by simp [sq3]
    rw [z, z0] at q
    linarith
  obtain ⟨a, b, c, d, -⟩ := spin_turns hG (mul_pos hm hn) hw
  have e : 12 * (m * n) ^ 2 / sq3 (n • spinIn u) = 48 * m ^ 2 := by rw [q]; field_simp; norm_num
  rw [e] at c d
  exact ⟨a, fun t => (b t).1.trans_le (b t).2, c, d⟩

/-- **Every direction gives the same.** Electrons at rest in any states, in the shares `c`: the mean of the square of the spin density is `n²/4`. -/
theorem every_direction {ι : Type*} [Fintype ι] (c : ι → ℝ) (hc : ∑ i, c i = 1) (u : ι → Fin 4 → ℂ) (h : ∀ i, gam 0 *ᵥ u i = u i) (h1 : ∀ i, amount (u i) = 1) (n : ℝ) :
    ∑ i, c i * sq3 (n • spinIn (u i)) = n ^ 2 / 4 := by
  have e : ∀ i, c i * sq3 (n • spinIn (u i)) = c i * (n ^ 2 / 4) := fun i => by rw [sq3_smul, rest_spin (h i), h1]; ring
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_mul, hc, one_mul]

end RH.TorsionForms

#print axioms RH.TorsionForms.rest_spin
#print axioms RH.TorsionForms.electron_turns
#print axioms RH.TorsionForms.every_direction
#print axioms RH.TorsionForms.slow_spin
