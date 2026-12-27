import Vendor.Whole.Dec27.SeedShell.SpinTwelve
import Vendor.Whole.Dec27.SeedShell.TenTriangles
import Vendor.Whole.Dec27.SeedShell.WickFold
import Vendor.Whole.Dec26.GrassmannCluster.Milnor

/-!
# The seed, from the glued Grassmannians to 144 and 137

Tom, 2026-12-27: "if this is the central seed.. does it give 144 modes and 7 are blocked", "prove it in lean and wire it".

The pieces of `SeedShell`, put in one line with what the tree had.

* `glued_seed`: the `Gr(3, 8)` seed, two `Gr(3, 6)` and a seam (`RH.GrassmannCluster.left_half`, `right_half`, `seam`), has the icosian lattice for its form
  (`milnor_icosian`); the fold carries `E₈` onto the icosian ring one to one (`foldHom_range`, `foldHom_injective`).
* **`vertex_contact`**: each of the twelve fifth-turns has its axis at exactly one contact of the close packing, stretched to the golden stage. So the pairs that count
  shell 55 are the pairs of contacts of `RH.TwelveRound`: **`shell_contacts`**, `120 · (number of contacts)²`.
* **`central_seed`**: the chain. Ten triangles glued in zigzag move the strip by `55 + 88φ = 11φ⁶`; that is the squared length of shell 55 of `E₈` in the golden window; the shell has
  one 600-cell for each ordered pair of contacts, 144; twelve is the number of states of a spin `11/2`, whose pairs are the harmonics up to the eleventh; no pattern on
  the seed carries a sign, and opened to the cuboctahedron seven do, which leaves 137.

**What is not here.** That the twelve contacts *are* the twelve states of the spin: the two have the same number of pairs and the same split into five and seven, but not kind by kind
(`RH.TwelveRound.ringing_seven` has 3, 2, 2 and `RH.OneUnit.seven_signed` 2, 4, 1). The seed is `Gr(3, 8)`; the eight-particle amplitudes in four dimensions live on `Gr(4, 8)`, whose form is the elliptic `E₇` (`gr48_elliptic_E7`). Why the seven
hold no share of the coupling is still put in (`RH.OneUnit`), and `137` is not the measured number (`RH.DressedLight.not_measured`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.SeedShell

open RH.TwelveRound RH.Connect.H4Fold RH.GrassmannCluster CartanMatrix
open scoped goldenRatio Matrix

/- The grh-compact port makes the classical instances global; keep the computable ones. -/
attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-- **The glued seed is the icosian lattice, and `E₈` folds onto the icosians.** -/
theorem glued_seed : IsoZ (allPlus (grid 2 4)) RH.Cert.IcosianE8.G ∧ foldHom.range = icosianRing ∧ Function.Injective foldHom :=
  ⟨milnor_icosian.2, foldHom_range, foldHom_injective⟩

theorem stretch_injective {t : ℝ} (ht : t ≠ 0) : Function.Injective (stretch t) := by
  intro c d h
  have hz : ∀ i, c i = 0 ↔ d i = 0 := fun i => by
    have hi := congrFun h i
    simp only [stretch] at hi
    have e : ∀ (x : ℤ) (p : Prop) [Decidable p], (if p then (x : ℝ) else x * t) = 0 ↔ x = 0 := fun x p _ => by split_ifs <;> simp [ht]
    rw [← e (c i) (c (i + 2) = 0), hi, e]
  funext i
  have hi := congrFun h i
  simp only [stretch, hz (i + 2)] at hi
  split_ifs at hi
  · exact_mod_cast hi
  · exact_mod_cast mul_right_cancel₀ ht hi

/-- **A vertex of the seed is a contact of the close packing**, stretched to the golden stage, and only one. -/
theorem vertex_contact : ∀ z ∈ fifths, ∃! c, c ∈ contacts 2 ∧ stretch φ c = axisOf z := by
  intro z hz
  obtain ⟨c, hc, he⟩ := (stretch_stage φ _).1 ((axes_golden _).1 ⟨z, hz, rfl⟩)
  exact ⟨c, ⟨hc, he⟩, fun d hd => stretch_injective Real.goldenRatio_ne_zero (hd.2.trans he.symm)⟩

/-- **Shell 55 counts pairs of contacts**: `120` times the square of their number. -/
theorem shell_contacts : {v : Fin 8 → ℤ | v ⬝ᵥ (E₈ *ᵥ v) = 2 * 55 ∧ across v < φ⁻¹}.ncard = 120 * (contacts 2).card ^ 2 := by
  rw [shell_fifty_five, ringing_seven.1]; norm_num

theorem window_fold (v : Fin 8 → ℤ) : (RH.DLadder.Qi v = 2 * 55 ∧ across v < φ⁻¹) ↔ Quaternion.normSq (foldHom v) = 55 + 88 * φ := by
  have e : foldHom v = GoldenIcosian.R φ (ico v) := foldHom_apply v
  rw [e, gold_six]
  exact window_fifty_five v

/-- **The central seed.** -/
theorem central_seed :
    (F ^ 10 - 1 = (11 : ℤ) • F ^ 5 ∧ (55 : ℝ) + 88 * φ = 11 * φ ^ 6) ∧
      (∀ v : Fin 8 → ℤ, (RH.DLadder.Qi v = 2 * 55 ∧ across v < φ⁻¹) ↔ Quaternion.normSq (foldHom v) = 55 + 88 * φ) ∧
      {v : Fin 8 → ℤ | v ⬝ᵥ (E₈ *ᵥ v) = 2 * 55 ∧ across v < φ⁻¹}.ncard = 120 * (contacts 2).card ^ 2 ∧
      ((contacts 2).card = 12 ∧ RH.FoldOrbits.spinAxis (contacts 2).card = 11 / 2 ∧ ∑ l ∈ Finset.range 12, (2 * l + 1) = (contacts 2).card ^ 2) ∧
      (∀ χ : GoldenIcosian.Q8 → ℤˣ, (∀ u ∈ GoldenIcosian.units, ∀ v ∈ GoldenIcosian.units, χ (u.mulRaw v).half = χ u * χ v) → ∀ u ∈ GoldenIcosian.units, χ u = 1) ∧
      ((contacts 2).card : ℤ) ^ 2 - (ring48 2 0 1 + ring48 2 1 0 + ring48 2 1 1) / 48 = 137 := by
  refine ⟨⟨ten_triangles.2.1, length_fifty_five⟩, window_fold, shell_contacts, ⟨ringing_seven.1, ?_, ?_⟩, seed_no_sign, ringing_137⟩
  · rw [ringing_seven.1]; unfold RH.FoldOrbits.spinAxis; norm_num
  · rw [ringing_seven.1]; exact pairs_of_states 12

end RH.SeedShell

end
