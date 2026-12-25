import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.WallPlane
import Vendor.Whole.Dec24.RungCount.RungCount
import Vendor.Whole.Dec13.ShtukaRungs.ShtukaFamily
import Lib.DiscreteSeries.Bruhat.EichlerMaps
import Vendor.Nov07.SwitchAlgebra

/-!
# The shear is grh-compact's Eichler map; the lines after the plane is added

Tom, 2026-12-24: "then connect this to ther rest of lean please secach deeply in all parts of the tree e.g. vendor".
Found by a search of the whole tree for hyperbolic planes and indefinite forms (one Opus agent, briefed with the tree's
hits; its statements were compiled outside the tree and are checked here in the build).

* `shear_span`: on the plane of a root `α` and `e − α` the shear `shearE (−α)` is the matrix `[[3, −2], [2, −1]]`, the
  `RH.WallLattice.twoReflections (−2)` of `balance_parabolic`.
* `Jp`, `tov`, `frm`, `Jp_form`, **`shear_eichler`**: for a form given by a matrix `J`, `RH.D16Rung.shearE w` is the
  `eichlerMap` of the grh-compact port (`Ports/GrhCompact/Lib/DiscreteSeries/Bruhat/EichlerMaps.lean`) with `x = e`,
  `u = −w`, `ς = B(w, w)/2`, on `J` plus the plane.
* **`photon_plane`**: the number of isotropic lines mod `p` after the plane is added,
  `photonCount (n + 2) p = 1 + pⁿ + p · photonCount n p`.
* `plane_axes`: the null vectors of the plane are its two axes (`RH.ZQSwitch.hyp_isotropic_axis_vendored`).
* **`lines_all_plane`**: for Construction A of a self-orthogonal doubly-even code of length `n`, `4 ∣ n`, at an odd
  prime: there are `photonCount n p` isotropic lines (`RH.RungCount.lines_eq_photonCount`) and every lift of every one
  of them gives an isometry carrying its neighbour plus the plane onto the lattice plus the plane.

Not here: grh-compact's Witt theorem and isotropic splittings (`Space.Splitting`, `removePlanes`) are for Hermitian
spaces over a CM field with adelic integrality; `ℚ` is not such a field, and no statement carries `plusU` to them.
-/

namespace RH.PlaneJoins

open Matrix RH.D16Rung

section pl
variable {V : Type*} [AddCommGroup V] [Module ℚ V] (B : LinearMap.BilinForm ℚ V)
/-- J5: the two reflections are WallLattice.twoReflections at t = -2 on span(α, e-α) -/
theorem shear_span {α : V} (hα : B α α = 2) :
    shearE B (-α) (α, 0, 0) = (3:ℚ) • ((α, 0, 0) : V × ℚ × ℚ) + (2:ℚ) • (-α, 1, 0) ∧
    shearE B (-α) (-α, 1, 0) = (-2:ℚ) • ((α, 0, 0) : V × ℚ × ℚ) + (-1:ℚ) • (-α, 1, 0) := by
  simp only [shearE_apply]
  constructor <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hα] <;> first | module | ring_nf
end pl
/-- plane added to matrix form J -/
def Jp {n : Type*} (J : Matrix n n ℚ) : Matrix (n ⊕ Fin 2) (n ⊕ Fin 2) ℚ := fromBlocks J 0 0 !![0, 1; 1, 0]
def tov {n : Type*} (X : (n → ℚ) × ℚ × ℚ) : n ⊕ Fin 2 → ℚ := Sum.elim X.1 ![X.2.1, X.2.2]
def frm {n : Type*} [Fintype n] (J : Matrix n n ℚ) : LinearMap.BilinForm ℚ (n → ℚ) := LinearMap.mk₂ ℚ (fun x y => x ⬝ᵥ (J *ᵥ y))
  (fun _ _ _ => by rw [add_dotProduct]) (fun _ _ _ => by rw [smul_dotProduct]) (fun _ _ _ => by rw [mulVec_add, dotProduct_add]) (fun _ _ _ => by rw [mulVec_smul, dotProduct_smul])
theorem Jp_form {n : Type*} [Fintype n] (J : Matrix n n ℚ) (X Y) : tov X ⬝ᵥ (Jp J *ᵥ tov Y) = formU (frm J) X Y := by
  simp [tov, Jp, formU, frm, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, fromBlocks]
theorem shear_eichler {n : Type*} [Fintype n] [DecidableEq n] (J : Matrix n n ℚ) (hJ : ∀ x y, frm J x y = frm J y x) (w : n → ℚ) (X) :
    tov (shearE (frm J) w X) = eichlerMap (Jp J) (tov (0, 1, 0)) (tov (-w, 0, 0)) (frm J w w / 2) *ᵥ tov X := by
  rw [eichlerMap_mulVec]
  have s1 : star (tov (-w, 0, 0)) = tov (-w, (0:ℚ), (0:ℚ)) := by funext i; exact star_trivial _
  have s2 : star (tov ((0 : n → ℚ), (1:ℚ), (0:ℚ))) = tov (0, 1, 0) := by funext i; exact star_trivial _
  rw [s1, s2, Jp_form, Jp_form]
  have h : frm J (-w) X.1 = -frm J X.1 w := by rw [map_neg, LinearMap.neg_apply, hJ]
  funext i
  rcases i with i | i
  · simp [tov, shearE, formU]
  · fin_cases i <;> simp [tov, shearE, formU, hJ w X.1] <;> ring_nf
/-- number of isotropic lines after adding a plane -/
theorem photon_plane {n p : ℕ} (hn : 2 ≤ n) (h2 : 2 ∣ n) :
    RH.ShtukaFamily.photonCount (n + 2) p = 1 + p ^ n + p * RH.ShtukaFamily.photonCount n p := by
  obtain ⟨m, rfl⟩ := h2
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have e1 : 2 * (m + 1) + 2 - 1 = (2 * m + 1 + 1) + 1 := by omega
  have e2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have e3 : (2 * (m + 1) + 2) / 2 - 1 = m + 1 := by omega
  have e4 : 2 * (m + 1) / 2 - 1 = m := by omega
  have e5 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
  unfold RH.ShtukaFamily.photonCount
  rw [e1, e2, e3, e4, Finset.sum_range_succ', Finset.sum_range_succ, e5, mul_add, Finset.mul_sum]
  simp only [pow_succ]; ring_nf
/-- isotropic vectors of the plane -/
theorem plane_axes (a b : ℚ) (h : RH.ZQSwitch.hypB (a,b) (a,b) = 0) : a = 0 ∨ b = 0 := RH.ZQSwitch.hyp_isotropic_axis_vendored (a,b) h
/-- every isotropic line gives a rank n+2 isometry and there are photonCount of them -/
theorem lines_all_plane {n k : ℕ} (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (horth : gen * genᵀ = 0)
   (hdbl : ∀ y ∈ RH.OpenAIERH.Tensor.constrA gen, (4 : ℤ) ∣ y ⬝ᵥ y) (h4 : 4 ∣ n) (hn : 0 < n) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
   (RH.RungCount.lineVecsN n p).card / (p - 1) = RH.ShtukaFamily.photonCount n p ∧
   ∀ vb ∈ RH.RungCount.lineVecsN n p, ∀ v, IsLift gen p vb v → IsIsomU (RH.AbsoluteShtuka.halfDot n) (nbrOf gen p v) (latA gen) := by
  refine ⟨RH.RungCount.lines_eq_photonCount (h4 := h4) (hn := hn) (hp2 := hp2), fun vb hvb v hv => ?_⟩
  simp only [RH.RungCount.lineVecsN, Finset.mem_filter, Finset.mem_univ, true_and] at hvb
  obtain ⟨y, h1, -⟩ := nbrOf_plane_of_lift horth hdbl hp2 hvb.1 hv
  exact ⟨_, formU_nbrIso _ (RH.AbsoluteShtuka.halfDot_symm n) (by exact_mod_cast (Fact.out : p.Prime).ne_zero) _ _, h1⟩

end RH.PlaneJoins

#print axioms RH.PlaneJoins.shear_span
#print axioms RH.PlaneJoins.shear_eichler
#print axioms RH.PlaneJoins.photon_plane
#print axioms RH.PlaneJoins.plane_axes
#print axioms RH.PlaneJoins.lines_all_plane
