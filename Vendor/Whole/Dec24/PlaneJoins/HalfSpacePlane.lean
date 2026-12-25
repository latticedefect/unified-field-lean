import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.BoostWick
import Vendor.Nov02.CastelnuovoSeveri
import Vendor.Whole.Dec22.QuaternionRung.HalfSpace
import Vendor.Whole.Dec24.GravityLaw.DeWittWave.Geometry
import Vendor.Whole.Dec24.RungCount.RungCount
import Vendor.Whole.Nov17.YmGapNewer.SurfaceGravity

/-!
# The half space of `V ⊕ U`: the shear translates, the boost dilates

Tom, 2026-12-24: "then connect this to ther rest of lean please secach deeply in all parts of the tree e.g. vendor".
Found by a search of the whole tree for hyperbolic planes and indefinite forms (one Opus agent, briefed with the tree's
hits; its statements were compiled outside the tree and are checked here in the build). The maps of
`RH.D16Rung.Rank18` are over `ℚ`; the statements here are over `ℝ`, on copies `formR`, `shE`, `shF`, `bo` of the same
formulas.

* `hs`, `hs_norm`: the point `(x, y)` of the half space over `V`, on the hyperboloid `⟨X, X⟩ = −2` of `V ⊕ U`.
* **`shE_hs`**, **`bo_hs`**: the shear by `w` is the translation `x ↦ x + w`, the boost by `c` the dilation by `1/c`.
* `hs_dist`, **`boost_dist`**: the pairing of two points is `−2 (1 + (½B(x − x′, x − x′) + (y − y′)²)/(2yy′))`, the
  `cosh` of the hyperbolic distance; the boost by `c` moves the base point a distance `log c`.
* `negR`, **`hodge_hs`**, **`cs`**: for a positive semidefinite `B`, minus the form of `V ⊕ U` satisfies the tree's
  Hodge hypothesis at every point of the half space, so Castelnuovo–Severi (`RH.WeilCS.castelnuovo_severi_vendored`)
  holds on every `V ⊕ U`.
* **`frob_boost`**: the plane part `(1, q)` of the Frobenius graph class of `RH.WeilCS.weil_bound_vendored` is `√q` times
  the boost by `√q` of the ample class `(1, 1)`: rapidity `½ log q`.
* `two`, `coneC`, **`coneC_norm`**, **`coneC_beta`**, **`ae3_shear`**: one rank down, the DeWitt form of three scale factors
  (`RH.GravityLaw.DeWittWave.dewitt`) is `⟨2⟩ ⊕ U`, the tree's polar coordinates `betaVec` are points of its half space,
  and the product of the two `AE₃` wall reflections is a shear (as `RH.PlaneJoins.balance_shear` at rank 10).
* **`herm_hs`**: for `V = ℍ` with `B(x, x) = 2 N(x)`, the point `hs P.z P.t` is the Hermitian matrix
  `RH.QuaternionRung.herm P` of the quaternion half space.
* **`boost_ym`**: `RH.D16Rung.boostU c` on a rest vector is the Yang–Mills Lorentz boost of rapidity `log c` in
  light-cone coordinates (`YangMills.SurfaceGravity.boost_lightcone`).

Not here: the same statements over `ℚ` (the maps of `Rank18` are stated over `ℚ` only); the complex Hermitian plane of
`RH.ZQSwitch.plusHyp`.
-/

namespace RH.PlaneJoins.RealPlane

open Matrix

section real
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)
/-- plane over ℝ -/
def formR (X Y : V × ℝ × ℝ) : ℝ := B X.1 Y.1 + (X.2.1 * Y.2.2 + X.2.2 * Y.2.1)
noncomputable def shE (w : V) (X : V × ℝ × ℝ) : V × ℝ × ℝ := (X.1 + X.2.2 • w, X.2.1 - B X.1 w - X.2.2 * (B w w / 2), X.2.2)
noncomputable def shF (u : V) (X : V × ℝ × ℝ) : V × ℝ × ℝ := (X.1 + X.2.1 • u, X.2.1, X.2.2 - B X.1 u - X.2.1 * (B u u / 2))
noncomputable def bo (c : ℝ) (X : V × ℝ × ℝ) : V × ℝ × ℝ := (X.1, X.2.1 / c, c * X.2.2)
/-- point (x,y) of the half space over V on the hyperboloid form = -2 -/
noncomputable def hs (x : V) (y : ℝ) : V × ℝ × ℝ := (y⁻¹ • x, -(y⁻¹ * (B x x / 2 + y ^ 2)), y⁻¹)
theorem hs_norm (x : V) {y : ℝ} (hy : y ≠ 0) : formR B (hs B x y) (hs B x y) = -2 := by
  simp only [formR, hs, map_smul, LinearMap.smul_apply, smul_eq_mul]; field_simp; ring
theorem shE_hs (hB : ∀ x y, B x y = B y x) (w x : V) (y : ℝ) : shE B w (hs B x y) = hs B (x + w) y := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show y⁻¹ • x + y⁻¹ • w = y⁻¹ • (x + w); rw [smul_add]
  · show -(y⁻¹ * (B x x / 2 + y ^ 2)) - B (y⁻¹ • x) w - y⁻¹ * (B w w / 2) = -(y⁻¹ * (B (x + w) (x + w) / 2 + y ^ 2))
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; rw [hB w x]; ring
theorem bo_hs {c : ℝ} (hc : c ≠ 0) (x : V) {y : ℝ} (hy : y ≠ 0) : bo c (hs B x y) = hs B (c⁻¹ • x) (c⁻¹ * y) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show y⁻¹ • x = (c⁻¹ * y)⁻¹ • c⁻¹ • x
    rw [smul_smul]; congr 1; field_simp
  · show -(y⁻¹ * (B x x / 2 + y ^ 2)) / c = -((c⁻¹ * y)⁻¹ * (B (c⁻¹ • x) (c⁻¹ • x) / 2 + (c⁻¹ * y) ^ 2))
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; field_simp
  · show c * y⁻¹ = (c⁻¹ * y)⁻¹
    field_simp
theorem hs_dist (hB : ∀ x y, B x y = B y x) (x x' : V) {y y' : ℝ} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    formR B (hs B x y) (hs B x' y') = -2 * (1 + (B (x - x') (x - x') / 2 + (y - y') ^ 2) / (2 * y * y')) := by
  simp only [formR, hs, map_smul, map_sub, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hB x' x]; field_simp; ring
theorem boost_dist {c : ℝ} (hc : 0 < c) : formR B (hs B 0 1) (bo c (hs B 0 1)) = -2 * Real.cosh (Real.log c) := by
  rw [Real.cosh_log hc]; simp only [formR, hs, bo, smul_zero, map_zero]; field_simp; ring
/-- Weil bound: Frobenius class is c times boost of e+f -/
theorem frob_boost {q : ℝ} (hq : 0 < q) : (√q) • bo (√q) ((0 : V), (1:ℝ), (1:ℝ)) = (0, 1, q) := by
  have h := Real.sqrt_pos.2 hq
  refine Prod.ext (smul_zero _) (Prod.ext ?_ ?_)
  · show √q * (1 / √q) = 1; field_simp
  · show √q * (√q * 1) = q; rw [mul_one, Real.mul_self_sqrt hq.le]
/-- Hodge for any plane + positive semidefinite form at e - f (sign flipped) -/
def negR : LinearMap.BilinForm ℝ (V × ℝ × ℝ) := LinearMap.mk₂ ℝ (fun X Y => -formR B X Y)
  (fun X X' Y => by simp only [formR, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
  (fun r X Y => by simp only [formR, Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
  (fun X Y Y' => by simp only [formR, Prod.fst_add, Prod.snd_add, map_add]; ring)
  (fun r X Y => by simp only [formR, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)
theorem hodge_hs (hB : ∀ x y, B x y = B y x) (hp : ∀ x, 0 ≤ B x x) (x : V) {y : ℝ} (hy : y ≠ 0) :
    RH.WeilCS.HodgeHyp (negR B) (hs B x y) := by
  have base : ∀ D : V × ℝ × ℝ, formR B D (hs B 0 1) = 0 → 0 ≤ formR B D D := by
    rintro ⟨d, a, b⟩ h
    simp only [formR, hs, smul_zero, map_zero, inv_one] at h
    have : a = b := by linarith
    subst this; simp only [formR]; nlinarith [hp d, mul_self_nonneg a]
  have iE : ∀ w X Y, formR B (shE B w X) (shE B w Y) = formR B X Y := by
    rintro w ⟨x, a, b⟩ ⟨x', a', b'⟩
    simp only [shE, formR, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; rw [hB w x']; ring
  have iB : ∀ X Y, formR B (bo y X) (bo y Y) = formR B X Y := by
    rintro ⟨x, a, b⟩ ⟨x', a', b'⟩; simp only [bo, formR]; field_simp
  intro D hD
  have hD' : formR B D (hs B x y) = 0 := by simpa [negR] using hD
  show -formR B D D ≤ 0
  have e1 : bo y (shE B (-x) (hs B x y)) = hs B 0 1 := by
    rw [shE_hs B hB, bo_hs B hy _ hy, add_neg_cancel, smul_zero, inv_mul_cancel₀ hy]
  have h2 := base (bo y (shE B (-x) D)) (by rw [← e1, iB, iE]; exact hD')
  rw [iB, iE] at h2; linarith
end real

-- rank 1: the DeWitt cone / AE3
noncomputable def two : LinearMap.BilinForm ℝ ℝ := (2:ℝ) • LinearMap.mul ℝ ℝ
theorem two_apply (x y : ℝ) : two x y = 2 * (x * y) := by simp [two]
/-- light-cone coordinates of the scale factors -/
noncomputable def coneC (v : Fin 3 → ℝ) : ℝ × ℝ × ℝ := (v 0, -(v 0 + v 2), v 0 + v 1)
theorem coneC_norm (v : Fin 3 → ℝ) : formR two (coneC v) (coneC v) = RH.GravityLaw.DeWittWave.dewitt v := by
  rw [RH.GravityLaw.DeWittWave.dewitt_eq]; simp only [formR, coneC, two_apply]; ring
theorem coneC_beta (s x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    coneC (RH.WallLattice.betaVec s x y) = s • hs two x y := by
  simp only [coneC, RH.GravityLaw.DeWittWave.betaVec_zero, RH.GravityLaw.DeWittWave.betaVec_one, RH.GravityLaw.DeWittWave.betaVec_two]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [hs, two_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> ring
-- the AE3 reflections compose to the shear
theorem ae3_shear (v : Fin 3 → ℝ) :
    coneC (RH.WallLattice.reflect3 (RH.WallLattice.wall3 1) (RH.WallLattice.reflect3 (RH.WallLattice.wall3 0) v)) = shE two 1 (coneC v) := by
  have p0 : (RH.WallLattice.pairD 3 ![2,0,0] ![2,0,0]) = 2 := RH.WallLattice.wall3_norm 0
  have p1 : (RH.WallLattice.pairD 3 ![-1,1,0] ![-1,1,0]) = 2 := RH.WallLattice.wall3_norm 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
   simp [coneC, shE, two_apply, RH.WallLattice.reflect3, RH.WallLattice.on3, p0, p1, RH.WallLattice.wall3, Fin.sum_univ_three] <;> ring_nf
/-- Castelnuovo–Severi on the plane is `0 ≤ B(x,x)` -/
theorem cs {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V) (hB : ∀ x y, B x y = B y x) (hp : ∀ x, 0 ≤ B x x) (D : V × ℝ × ℝ) :
    negR B D D ≤ 2 * negR B D (0,-1,0) * negR B D (0,0,1) := by
  have hs0 : (0,-1,0) + (0,0,1) = hs B 0 1 := by simp [hs]
  exact RH.WeilCS.castelnuovo_severi_vendored (fun x y => by simp [negR, formR, hB x.1 y.1]; ring) (by simp [negR, formR]) (by simp [negR, formR]) (by simp [negR, formR])
    (by rw [hs0]; exact hodge_hs B hB hp 0 one_ne_zero) D
/-- the quaternion half space -/
theorem herm_hs (P : RH.QuaternionRung.Pt) (B : LinearMap.BilinForm ℝ (Quaternion ℝ)) (h : ∀ x, B x x = 2 * Quaternion.normSq x) :
    RH.QuaternionRung.herm P = RH.QuaternionRung.mkH (-(hs B P.z P.t).2.1) (hs B P.z P.t).2.2 (hs B P.z P.t).1 := by
  simp only [RH.QuaternionRung.herm, hs, h]; congr 1; ring

section YM

open RH.D16Rung

/-- boostU against ym's boost of a rest vector -/
theorem boost_ym (e : YM.Mink.Ray) {c : ℚ} (hc : 0 < c) (a : ℚ) :
   (((boostU c ((0 : ℚ), a, a)).2.2 : ℚ) : ℝ) = YM.time (e.shift (Real.log c) ((a : ℝ) • YM.basis YM.timeAxis)) + e.along (e.shift (Real.log c) ((a : ℝ) • YM.basis YM.timeAxis)) := by
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  rw [(YangMills.SurfaceGravity.boost_lightcone e a (Real.log c)).1, Real.exp_log hc']
  simp only [boostU_apply]; push_cast; ring

end YM

end RH.PlaneJoins.RealPlane

#print axioms RH.PlaneJoins.RealPlane.hs_norm
#print axioms RH.PlaneJoins.RealPlane.shE_hs
#print axioms RH.PlaneJoins.RealPlane.bo_hs
#print axioms RH.PlaneJoins.RealPlane.hs_dist
#print axioms RH.PlaneJoins.RealPlane.boost_dist
#print axioms RH.PlaneJoins.RealPlane.frob_boost
#print axioms RH.PlaneJoins.RealPlane.hodge_hs
#print axioms RH.PlaneJoins.RealPlane.cs
#print axioms RH.PlaneJoins.RealPlane.coneC_norm
#print axioms RH.PlaneJoins.RealPlane.coneC_beta
#print axioms RH.PlaneJoins.RealPlane.ae3_shear
#print axioms RH.PlaneJoins.RealPlane.herm_hs
#print axioms RH.PlaneJoins.RealPlane.boost_ym
