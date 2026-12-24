import Vendor.Whole.Dec23.CubeGlue.Colour
import Vendor.Whole.Dec21.FrontierDeSitter.FluxQuantumNumbers

/-!
# The `ℤ₃` charge of the vacuum's fluxes as a colour charge

Each of the eight fluxes of `RH.FluxQuantumNumbers` has a charge `Q ∈ {1, 2}`: `u ≡ ω^Q` modulo `1 + i`. Give it the colour of that
charge, `3` for `Q = 1` and `3̄` for `Q = 2` (`fluxColour`).

* `flux_triality`: the triality of the colour is the charge.
* `swap_conj`: the corner swap, which is Frobenius on the residue `u ↦ u²`, is colour conjugation: the character at `U` becomes the
  character at `U⁻¹`.
* `flux_neutral`: fluxes have a non-zero colour average only if their charges add to a multiple of three.
* `vacuum_three`, `vacuum_four`: three fluxes of the vacuum's sector are a baryon, with colour average `1`; all four of its fluxes have
  colour average `0`.

Why it is here: it joins the charge of the vacuum's fluxes to the colour charge of `RH.ColourGlue`, the one that
`RH.ChemicalPotential.neutral_charge` ties to Hartnoll's gas. The assignment of the colour to the charge is a definition.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ChemicalPotential

open MeasureTheory StatementsV3 RH.ColourGlue RH.FluxQuantumNumbers RH.FluxQuaternion

/-- The colour of a flux: `3` in the vacuum's sector, `3̄` in the other. -/
def fluxColour (e : Fin 3 → Bool) : Flux 3 := cond (isRef e) (quark 3) (quark 3).bar

/-- **The triality of the colour is the `ℤ₃` charge of the flux.** -/
theorem flux_triality (e : Fin 3 → Bool) : Nality (fluxColour e) (charge e) := by
  unfold fluxColour charge
  cases isRef e
  · exact nality_bar nality_quark (by norm_num)
  · exact nality_quark

/-- **The corner swap is colour conjugation.** -/
theorem swap_conj (e : Fin 3 → Bool) (U : SUN 3) : (fluxColour fun a => !e a).char U = (fluxColour e).char U⁻¹ := by
  unfold fluxColour
  rw [swap_sector]
  cases isRef e
  · show (quark 3).char U = (quark 3).bar.char U⁻¹
    rw [Flux.char_bar, inv_inv]
  · exact Flux.char_bar _ _

/-- **Fluxes are neutral only if their charges add to a multiple of three.** -/
theorem flux_neutral {J : Type*} [Fintype J] (e : J → Fin 3 → Bool)
    (h : ∫ U, ∏ j, (fluxColour (e j)).char U ∂sunHaar 3 ≠ 0) : 3 ∣ ∑ j, charge (e j) :=
  neutral (fun j => fluxColour (e j)) (fun j => charge (e j)) (fun j => flux_triality (e j)) h

/-- **Three fluxes of the vacuum's sector are a baryon.** -/
theorem vacuum_three (e : Fin 3 → Fin 3 → Bool) (h : ∀ j, isRef (e j) = true) :
    ∫ U, ∏ j, (fluxColour (e j)).char U ∂sunHaar 3 = 1 := by
  simp only [Fin.prod_univ_three, fluxColour, h, cond_true]
  exact baryon

/-- **The four fluxes of the vacuum's sector together are not neutral.** -/
theorem vacuum_four (e : Fin 4 → Fin 3 → Bool) (h : ∀ j, isRef (e j) = true) :
    ∫ U, ∏ j, (fluxColour (e j)).char U ∂sunHaar 3 = 0 := by
  by_contra h0
  have h1 := flux_neutral e h0
  simp only [charge, h, cond_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  norm_num at h1

end RH.ChemicalPotential
