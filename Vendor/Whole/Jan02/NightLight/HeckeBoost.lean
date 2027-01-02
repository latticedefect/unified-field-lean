import Vendor.Whole.Jan02.NightLight.BouncePaths
import Vendor.Whole.Jan02.NightLight.CrystalMotion

/-!
# Hecke's step at a prime is a Lorentz boost of the crystal of light, by `log p`, with a shear and a scale

Tom, 2027-01-02: "relativistic equations =, frobenius summing and multiplying". A prime's step is a boost: here it is one on the crystal of light itself, by the tree's own maps.

**What the tree had**, used by name. The plane `U` with its boost and shears, `RH.D16Rung.boostU`, `shearF`, `boostU_lorentz`, `boost_rapidity`; on `A₁ ⊕ U` they are the dilation and translations of Hecke's cosets on the half plane (`RH.PlaneJoins.boost_ptU`, `shear_ptU`).
The crystal of coloured light as the whole lattice `A₁ ⊕ U` (`BouncePaths.toU`, `crystal_is_lattice`), and what a whole matrix does to it (`CrystalMotion.lor`).

* **`hecke_is_boost`**: each of Hecke's `p + 1` matrices at `p`, `(1 j; 0 p)` and `(p 0; 0 1)`, acts on the crystal as `p` times `boostU p` and a shear, the last with the boost backward.
* **`hecke_rapidity`**: the boost is the Lorentz boost of rapidity `log p`, in the two directions of light of the plane: on `s = b + c` and `τ = b − c` it is the matrix of `cosh (log p)` and `sinh (log p)`.
* **`hecke_mass`**: the scale and nothing else changes the intervals: each of them multiplies every interval by `p²`, every mass by `p`.
* `hecke_keeps_crystal`: and the crystal goes into itself.

**What it teaches.** Kneser's rule does not let a prime step on this crystal (`BouncePaths.no_neighbour`), Hecke's does, and the step is the same boost. What a prime does to light is three things: a shear, a boost by `log p` and a scale `p`.

**A reading, not a theorem** (the picture, line 2: each prime is a rotating hole, Frobenius is the step out, light shears the lattice and gravity compresses it): the shear is light's part, the boost is the step out, and the scale `p` is the compression.

**Triviality check.** That `(1 j; 0 p)` acts on binary forms as a dilation and a translation is classical. New is that it is so on the whole crystal of light with the tree's `boostU` and `shearF` by name.

**What it is not.** A sum over the `p + 1` steps, which is Hecke's operator: here is each step by itself. Nothing on eigenvalues.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.HeckeBoost

open RH.ColourStack RH.PlaneJoins RH.D16Rung RH.NightLight.BouncePaths RH.NightLight.CrystalMotion Matrix

/-- **Hecke's step at `p` is a Lorentz boost of the crystal of light**, with a shear and the scale `p`: each of the `p + 1` matrices `(1 j; 0 p)` and `(p 0; 0 1)`. -/
theorem hecke_is_boost {p : ℤ} (hp : p ≠ 0) (x : Disp) :
    (∀ j : ℤ, toU (lor !![1, j; 0, p] x) = (p : ℚ) • shearF a1 ((p : ℚ) - 1 - j) (boostU (p : ℚ) (toU x))) ∧
      toU (lor !![p, 0; 0, 1] x) = (p : ℚ) • boostU (p : ℚ)⁻¹ (shearF a1 (1 - (p : ℚ)) (toU x)) := by
  have h : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  constructor
  · intro j
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [toU, lor, worth, shearF_apply, boostU_apply, a1_apply] <;> field_simp <;> ring
  · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [toU, lor, worth, shearF_apply, boostU_apply, a1_apply] <;> field_simp <;> ring

/-- **The boost of the step has the rapidity `log p`.** -/
theorem hecke_rapidity {p : ℕ} (hp : p.Prime) (x : Disp) :
    (((boostU (p : ℚ) (toU x)).2.1 + (boostU (p : ℚ) (toU x)).2.2 : ℚ) : ℝ) =
        Real.cosh (Real.log p) * (((toU x).2.1 + (toU x).2.2 : ℚ) : ℝ) - Real.sinh (Real.log p) * (((toU x).2.1 - (toU x).2.2 : ℚ) : ℝ) ∧
      (((boostU (p : ℚ) (toU x)).2.1 - (boostU (p : ℚ) (toU x)).2.2 : ℚ) : ℝ) =
        Real.cosh (Real.log p) * (((toU x).2.1 - (toU x).2.2 : ℚ) : ℝ) - Real.sinh (Real.log p) * (((toU x).2.1 + (toU x).2.2 : ℚ) : ℝ) := by
  have h := boostU_lorentz (V := ℚ) (c := (p : ℚ)) (by exact_mod_cast hp.ne_zero) (toU x)
  have r := boost_rapidity (c := (p : ℝ)) (by exact_mod_cast hp.pos)
  rw [r.1, r.2, h.1, h.2]
  constructor <;> push_cast <;> ring

/-- **Each step multiplies every interval by `p²`**, every mass by `p`. -/
theorem hecke_mass (p j : ℤ) (x : Disp) : interval (lor !![1, j; 0, p] x) = p ^ 2 * interval x ∧ interval (lor !![p, 0; 0, 1] x) = p ^ 2 * interval x := by
  constructor <;> rw [interval_lor, det_fin_two_of] <;> ring

/-- Each step takes the lattice `A₁ ⊕ U` into itself. -/
theorem hecke_keeps_crystal (M : Matrix (Fin 2) (Fin 2) ℤ) {x : Disp} (h : toU x ∈ plusU intQ) : toU (lor M x) ∈ plusU intQ :=
  (crystal_is_lattice.1 _).1 (lor_fcc M ((crystal_is_lattice.1 x).2 h))

end RH.NightLight.HeckeBoost

#print axioms RH.NightLight.HeckeBoost.hecke_is_boost
#print axioms RH.NightLight.HeckeBoost.hecke_rapidity
#print axioms RH.NightLight.HeckeBoost.hecke_mass
#print axioms RH.NightLight.HeckeBoost.hecke_keeps_crystal
