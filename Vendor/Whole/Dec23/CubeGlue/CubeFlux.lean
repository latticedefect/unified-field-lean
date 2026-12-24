import Vendor.Whole.Dec22.YangMillsTheta.GenusGlue

/-!
# The flux through a cube of the 4D lattice

On the periodic lattice `(ℤ/L)⁴` with `SU(2)` links and product Haar measure `StatementsV3.latticeHaar 2 L`, `χ_k` of a plaquette holonomy
(`StatementsV3.plaquetteHolonomy`) is `k` units of flux through that face.

* `merge`: two faces that share a link carry the same flux when that link is integrated, and become one face, divided by `k + 1`.
* **`cap_up`, `cap_down`**: on a cube, integrating the four links of one face glues that face and the four sides onto the opposite face: all five
  fluxes are equal, and what is left is `χ_a` of the opposite face over `(a + 1)⁴`. The word that closes is the Bianchi identity of the cube.
* **`cube_flux`**: the six faces of a cube carry one flux, with weight `1/(a + 1)⁴`; any other choice of the six fluxes integrates to zero.
* **`four_cubes`**: in four dimensions four cubes meet at a face. With fluxes `a₁, …, a₄` on them and `c` on the face, the integral is
  `∏ 1/(a_i + 1)⁴` times `∫ χ_c χ_{a₁} χ_{a₂} χ_{a₃} χ_{a₄}`, the number of ways the five fluxes combine to zero.
* **`two_cubes`**: two cubes at right angles that share a face.
* `chi_mul`, `triple`: that number for three fluxes is Clebsch and Gordan's: one if `a + b + c` is even and each is at most the sum of the other
  two, zero otherwise.

Why it is here: in two dimensions two faces meet at a link and the flux is one number (`RH.YangMillsTheta.genusZ_hasSum`). Here is how it is tied in
four: equal around a cube, and combined by Clebsch and Gordan's rule where cubes meet.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CubeGlue

open MeasureTheory StatementsV3 YMCentre.Toy2D RH.YangMillsTheta

variable {N L : ℕ}

/-! ## One link at a time -/

/-- A link: its site and its direction. -/
abbrev Link (L : ℕ) : Type := LatticeSite L × Fin 4

/-- The configuration with the link `l` set to `g`. -/
def setLink (U : LatticeConfig N L) (l : Link L) (g : SUN N) : LatticeConfig N L := fun y ν => if (y, ν) = l then g else U y ν

theorem setLink_self (U : LatticeConfig N L) (l : Link L) (g : SUN N) : setLink U l g l.1 l.2 = g := if_pos rfl

theorem setLink_ne (U : LatticeConfig N L) {l : Link L} (g : SUN N) {y : LatticeSite L} {ν : Fin 4} (h : (y, ν) ≠ l) :
    setLink U l g y ν = U y ν := if_neg h

/-- `F` does not depend on the link `l`. -/
def Free {α : Type*} (l : Link L) (F : LatticeConfig N L → α) : Prop := ∀ U g, F (setLink U l g) = F U

theorem Free.link {l : Link L} {y : LatticeSite L} {ν : Fin 4} (h : (y, ν) ≠ l) : Free l fun U : LatticeConfig N L => U y ν := fun U g => setLink_ne U g h

theorem Free.mul {α : Type*} [Mul α] {l : Link L} {F G : LatticeConfig N L → α} (hF : Free l F) (hG : Free l G) : Free l fun U => F U * G U :=
  fun U g => by simp only [hF U g, hG U g]

theorem Free.inv {l : Link L} {F : LatticeConfig N L → SUN N} (hF : Free l F) : Free l fun U => (F U)⁻¹ := fun U g => by simp only [hF U g]

theorem Free.comp {α γ : Type*} {l : Link L} {F : LatticeConfig N L → α} (hF : Free l F) (f : α → γ) : Free l fun U => f (F U) :=
  fun U g => by simp only [hF U g]

theorem continuous_link (y : LatticeSite L) (ν : Fin 4) : Continuous fun U : LatticeConfig N L => U y ν :=
  (continuous_apply ν).comp (continuous_apply y)

theorem continuous_setLink (l : Link L) : Continuous fun p : LatticeConfig N L × SUN N => setLink p.1 l p.2 := by
  refine continuous_pi fun y => continuous_pi fun ν => ?_
  by_cases h : (y, ν) = l
  · simp only [setLink, if_pos h]; exact continuous_snd
  · simp only [setLink, if_neg h]; exact (continuous_link y ν).comp continuous_fst

variable [NeZero L]

/-- Haar measure does not see one link multiplied by a fixed group element. -/
theorem integral_mulLink {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (l : Link L) {F : LatticeConfig N L → E} (hF : Continuous F) (g : SUN N) :
    ∫ U, F (setLink U l (g * U l.1 l.2)) ∂latticeHaar N L = ∫ U, F U ∂latticeHaar N L := by
  have hmp : MeasurePreserving (fun (U : LatticeConfig N L) y ν => (if (y, ν) = l then g else 1) * U y ν) (latticeHaar N L) (latticeHaar N L) :=
    measurePreserving_pi _ _ fun y => measurePreserving_pi _ _ fun ν => measurePreserving_mul_left (sunHaar N) _
  have e : ∀ U : LatticeConfig N L, setLink U l (g * U l.1 l.2) = fun y ν => (if (y, ν) = l then g else 1) * U y ν := fun U => by
    funext y ν
    by_cases h : (y, ν) = l
    · subst h; simp [setLink]
    · simp [setLink, h]
  simp only [e]
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hF.aestronglyMeasurable, hmp.map_eq]

/-- **One link may be integrated first**: the average over the link `l` does not change the integral. -/
theorem link_average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (l : Link L) {F : LatticeConfig N L → E} (hF : Continuous F) :
    ∫ U, F U ∂latticeHaar N L = ∫ U, ∫ g, F (setLink U l g) ∂sunHaar N ∂latticeHaar N L := by
  have h1 := integral_mulLink l hF
  have hc : Continuous fun p : SUN N × LatticeConfig N L => F (setLink p.2 l (p.1 * p.2 l.1 l.2)) :=
    hF.comp ((continuous_setLink l).comp (continuous_snd.prodMk (continuous_fst.mul ((continuous_link l.1 l.2).comp continuous_snd))))
  calc ∫ U, F U ∂latticeHaar N L = ∫ g, ∫ U, F (setLink U l (g * U l.1 l.2)) ∂latticeHaar N L ∂sunHaar N := by
        simp only [h1, integral_const, probReal_univ, one_smul]
    _ = ∫ U, ∫ g, F (setLink U l (g * U l.1 l.2)) ∂sunHaar N ∂latticeHaar N L :=
        integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    _ = _ := integral_congr_ae (ae_of_all _ fun U => integral_mul_right_eq_self (μ := sunHaar N) (fun g => F (setLink U l g)) (U l.1 l.2))

/-- Two characters that share a link. -/
theorem glue_link (j k : ℕ) (A B : SUN 2) :
    ∫ g, chiK j (g * A) * chiK k (g⁻¹ * B) ∂sunHaar 2 = if j = k then chiK k (B * A) / ((k : ℝ) + 1) else 0 := by
  rw [← chiK_glue j k (B * A), ← integral_mul_right_eq_self (μ := sunHaar 2) (fun U => chiK j U * chiK k (U⁻¹ * (B * A))) A]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only
  rw [show (g * A)⁻¹ * (B * A) = A⁻¹ * (g⁻¹ * B) * A⁻¹⁻¹ by group, chiK_conj]

/-- **Two faces that share the link `l` become one**, with one flux. -/
theorem merge (l : Link L) {A B : LatticeConfig 2 L → SUN 2} {R : LatticeConfig 2 L → ℝ} (hA : Continuous A) (hB : Continuous B) (hR : Continuous R)
    (fA : Free l A) (fB : Free l B) (fR : Free l R) (j k : ℕ) :
    ∫ U, chiK j (U l.1 l.2 * A U) * chiK k ((U l.1 l.2)⁻¹ * B U) * R U ∂latticeHaar 2 L
      = if j = k then (∫ U, chiK k (B U * A U) * R U ∂latticeHaar 2 L) / ((k : ℝ) + 1) else 0 := by
  have hl := continuous_link (N := 2) (L := L) l.1 l.2
  rw [link_average l (F := fun U => chiK j (U l.1 l.2 * A U) * chiK k ((U l.1 l.2)⁻¹ * B U) * R U)
    ((((continuous_chiK j).comp (hl.mul hA)).mul ((continuous_chiK k).comp (hl.inv.mul hB))).mul hR)]
  simp only [setLink_self, fA _ _, fB _ _, fR _ _, integral_mul_const, glue_link]
  split_ifs with h
  · rw [← integral_div]; exact integral_congr_ae (ae_of_all _ fun U => by simp only; ring)
  · simp

/-- **Five faces of a cube glue onto the sixth.** The links `t₁, …, t₄` go round one face; `X_i` is the rest of the side at `t_i`. -/
theorem cap {t₁ t₂ t₃ t₄ : Link L} (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h14 : t₁ ≠ t₄) (h23 : t₂ ≠ t₃) (h24 : t₂ ≠ t₄) (h34 : t₃ ≠ t₄)
    {X₁ X₂ X₃ X₄ : LatticeConfig 2 L → SUN 2} {G : LatticeConfig 2 L → ℝ} (c₁ : Continuous X₁) (c₂ : Continuous X₂) (c₃ : Continuous X₃)
    (c₄ : Continuous X₄) (cG : Continuous G) (f : ∀ t ∈ [t₁, t₂, t₃, t₄], Free t X₁ ∧ Free t X₂ ∧ Free t X₃ ∧ Free t X₄ ∧ Free t G)
    (a a₁ a₂ a₃ a₄ : ℕ) :
    ∫ U, chiK a (U t₁.1 t₁.2 * U t₂.1 t₂.2 * (U t₃.1 t₃.2)⁻¹ * (U t₄.1 t₄.2)⁻¹) * (chiK a₁ ((U t₁.1 t₁.2)⁻¹ * X₁ U) * (chiK a₂ ((U t₂.1 t₂.2)⁻¹ * X₂ U)
        * (chiK a₃ ((U t₃.1 t₃.2)⁻¹ * X₃ U) * (chiK a₄ ((U t₄.1 t₄.2)⁻¹ * X₄ U) * G U)))) ∂latticeHaar 2 L
      = if a = a₁ ∧ a = a₂ ∧ a = a₃ ∧ a = a₄ then (∫ U, chiK a (X₁ U * X₂ U * (X₃ U)⁻¹ * (X₄ U)⁻¹) * G U ∂latticeHaar 2 L) / ((a : ℝ) + 1) ^ 4 else 0 := by
  obtain ⟨f11, f12, f13, f14, f1G⟩ := f t₁ (by simp)
  obtain ⟨f21, f22, f23, f24, f2G⟩ := f t₂ (by simp)
  obtain ⟨f31, f32, f33, f34, f3G⟩ := f t₃ (by simp)
  obtain ⟨f41, f42, f43, f44, f4G⟩ := f t₄ (by simp)
  have l1 := continuous_link (N := 2) (L := L) t₁.1 t₁.2
  have l2 := continuous_link (N := 2) (L := L) t₂.1 t₂.2
  have l3 := continuous_link (N := 2) (L := L) t₃.1 t₃.2
  have l4 := continuous_link (N := 2) (L := L) t₄.1 t₄.2
  have fr : ∀ {s t : Link L}, s ≠ t → Free t fun U : LatticeConfig 2 L => U s.1 s.2 := fun h => Free.link h
  have s4 : Continuous fun U : LatticeConfig 2 L => chiK a₄ ((U t₄.1 t₄.2)⁻¹ * X₄ U) * G U := ((continuous_chiK a₄).comp (l4.inv.mul c₄)).mul cG
  have s3 : Continuous fun U : LatticeConfig 2 L => chiK a₃ ((U t₃.1 t₃.2)⁻¹ * X₃ U) * (chiK a₄ ((U t₄.1 t₄.2)⁻¹ * X₄ U) * G U) :=
    ((continuous_chiK a₃).comp (l3.inv.mul c₃)).mul s4
  have s2 : Continuous fun U : LatticeConfig 2 L => chiK a₂ ((U t₂.1 t₂.2)⁻¹ * X₂ U) * (chiK a₃ ((U t₃.1 t₃.2)⁻¹ * X₃ U) *
      (chiK a₄ ((U t₄.1 t₄.2)⁻¹ * X₄ U) * G U)) := ((continuous_chiK a₂).comp (l2.inv.mul c₂)).mul s3
  -- the four links, one after another
  have m1 := merge t₁ (A := fun U => U t₂.1 t₂.2 * (U t₃.1 t₃.2)⁻¹ * (U t₄.1 t₄.2)⁻¹) (B := X₁) ((l2.mul l3.inv).mul l4.inv) c₁ s2
    (((fr h12.symm).mul (fr h13.symm).inv).mul (fr h14.symm).inv) f11
    ((((fr h12.symm).inv.mul f12).comp (chiK a₂)).mul ((((fr h13.symm).inv.mul f13).comp (chiK a₃)).mul ((((fr h14.symm).inv.mul f14).comp (chiK a₄)).mul f1G))) a a₁
  have m2 := merge t₂ (A := fun U => (U t₃.1 t₃.2)⁻¹ * (U t₄.1 t₄.2)⁻¹ * X₁ U) (B := X₂) ((l3.inv.mul l4.inv).mul c₁) c₂ s3
    (((fr h23.symm).inv.mul (fr h24.symm).inv).mul f21) f22
    ((((fr h23.symm).inv.mul f23).comp (chiK a₃)).mul ((((fr h24.symm).inv.mul f24).comp (chiK a₄)).mul f2G)) a a₂
  have m3 := merge t₃ (A := fun U => (X₃ U)⁻¹) (B := fun U => (U t₄.1 t₄.2)⁻¹ * X₁ U * X₂ U) c₃.inv ((l4.inv.mul c₁).mul c₂) s4
    f33.inv (((fr h34.symm).inv.mul f31).mul f32) ((((fr h34.symm).inv.mul f34).comp (chiK a₄)).mul f3G) a₃ a
  have m4 := merge t₄ (A := fun U => (X₄ U)⁻¹) (B := fun U => X₁ U * X₂ U * (X₃ U)⁻¹) c₄.inv ((c₁.mul c₂).mul c₃.inv) cG
    f44.inv ((f41.mul f42).mul f43.inv) f4G a₄ a
  have i1 : ∀ U : LatticeConfig 2 L, chiK a (U t₁.1 t₁.2 * U t₂.1 t₂.2 * (U t₃.1 t₃.2)⁻¹ * (U t₄.1 t₄.2)⁻¹)
      = chiK a (U t₁.1 t₁.2 * (U t₂.1 t₂.2 * (U t₃.1 t₃.2)⁻¹ * (U t₄.1 t₄.2)⁻¹)) := fun U => by congr 1; group
  have i2 : ∀ U : LatticeConfig 2 L, chiK a (X₁ U * (U t₂.1 t₂.2 * (U t₃.1 t₃.2)⁻¹ * (U t₄.1 t₄.2)⁻¹))
      = chiK a (U t₂.1 t₂.2 * ((U t₃.1 t₃.2)⁻¹ * (U t₄.1 t₄.2)⁻¹ * X₁ U)) := fun U => by rw [chiK_mul_comm]; congr 1; group
  have i3 : ∀ U : LatticeConfig 2 L, chiK a (X₂ U * ((U t₃.1 t₃.2)⁻¹ * (U t₄.1 t₄.2)⁻¹ * X₁ U))
      = chiK a ((U t₃.1 t₃.2)⁻¹ * ((U t₄.1 t₄.2)⁻¹ * X₁ U * X₂ U)) := fun U => by rw [chiK_mul_comm]; congr 1; group
  have i4 : ∀ U : LatticeConfig 2 L, chiK a ((U t₄.1 t₄.2)⁻¹ * X₁ U * X₂ U * (X₃ U)⁻¹)
      = chiK a ((U t₄.1 t₄.2)⁻¹ * (X₁ U * X₂ U * (X₃ U)⁻¹)) := fun U => by congr 1; group
  have flip : ∀ (k : ℕ) (g X : SUN 2), chiK k (g⁻¹ * X) = chiK k (g * X⁻¹) := fun k g X => by
    rw [← chiK_inv, show (g⁻¹ * X)⁻¹ = X⁻¹ * g by group, chiK_mul_comm]
  by_cases h1 : a = a₁
  swap
  · rw [if_neg fun h => h1 h.1]
    rw [if_neg h1] at m1
    rw [← m1]; exact integral_congr_ae (ae_of_all _ fun U => by simp only [i1]; ring)
  by_cases h2 : a = a₂
  swap
  · rw [if_neg fun h => h2 h.2.1]
    rw [if_pos h1, ← h1] at m1
    rw [if_neg h2] at m2
    calc _ = _ := integral_congr_ae (ae_of_all _ fun U => by simp only [i1, ← h1]; rw [← mul_assoc])
      _ = _ := m1
      _ = (∫ U, chiK a (U t₂.1 t₂.2 * ((U t₃.1 t₃.2)⁻¹ * (U t₄.1 t₄.2)⁻¹ * X₁ U)) * chiK a₂ ((U t₂.1 t₂.2)⁻¹ * X₂ U) *
          (chiK a₃ ((U t₃.1 t₃.2)⁻¹ * X₃ U) * (chiK a₄ ((U t₄.1 t₄.2)⁻¹ * X₄ U) * G U)) ∂latticeHaar 2 L) / ((a : ℝ) + 1) := by
          congr 1; exact integral_congr_ae (ae_of_all _ fun U => by simp only [i2]; ring)
      _ = 0 := by rw [m2, zero_div]
  have M2 : ∫ U, chiK a (U t₁.1 t₁.2 * U t₂.1 t₂.2 * (U t₃.1 t₃.2)⁻¹ * (U t₄.1 t₄.2)⁻¹) * (chiK a₁ ((U t₁.1 t₁.2)⁻¹ * X₁ U) *
        (chiK a₂ ((U t₂.1 t₂.2)⁻¹ * X₂ U) * (chiK a₃ ((U t₃.1 t₃.2)⁻¹ * X₃ U) * (chiK a₄ ((U t₄.1 t₄.2)⁻¹ * X₄ U) * G U)))) ∂latticeHaar 2 L
      = (∫ U, chiK a₃ (U t₃.1 t₃.2 * (X₃ U)⁻¹) * chiK a ((U t₃.1 t₃.2)⁻¹ * ((U t₄.1 t₄.2)⁻¹ * X₁ U * X₂ U)) *
          (chiK a₄ ((U t₄.1 t₄.2)⁻¹ * X₄ U) * G U) ∂latticeHaar 2 L) / ((a : ℝ) + 1) / ((a : ℝ) + 1) := by
    rw [if_pos h1, ← h1] at m1
    rw [if_pos h2, ← h2] at m2
    calc _ = _ := integral_congr_ae (ae_of_all _ fun U => by simp only [i1, ← h1]; rw [← mul_assoc])
      _ = _ := m1
      _ = (∫ U, chiK a (U t₂.1 t₂.2 * ((U t₃.1 t₃.2)⁻¹ * (U t₄.1 t₄.2)⁻¹ * X₁ U)) * chiK a ((U t₂.1 t₂.2)⁻¹ * X₂ U) *
          (chiK a₃ ((U t₃.1 t₃.2)⁻¹ * X₃ U) * (chiK a₄ ((U t₄.1 t₄.2)⁻¹ * X₄ U) * G U)) ∂latticeHaar 2 L) / ((a : ℝ) + 1) := by
          congr 1; exact integral_congr_ae (ae_of_all _ fun U => by simp only [i2, ← h2]; ring)
      _ = _ := by
          rw [m2]; congr 2
          exact integral_congr_ae (ae_of_all _ fun U => by simp only [i3, flip a₃]; ring)
  rw [M2, m3]
  by_cases h3 : a = a₃
  swap
  · rw [if_neg (Ne.symm h3), if_neg fun h => h3 h.2.2.1]; simp
  rw [if_pos h3.symm]
  have M4 : ∫ U, chiK a ((U t₄.1 t₄.2)⁻¹ * X₁ U * X₂ U * (X₃ U)⁻¹) * (chiK a₄ ((U t₄.1 t₄.2)⁻¹ * X₄ U) * G U) ∂latticeHaar 2 L
      = ∫ U, chiK a₄ (U t₄.1 t₄.2 * (X₄ U)⁻¹) * chiK a ((U t₄.1 t₄.2)⁻¹ * (X₁ U * X₂ U * (X₃ U)⁻¹)) * G U ∂latticeHaar 2 L :=
    integral_congr_ae (ae_of_all _ fun U => by simp only [i4, flip a₄]; ring)
  rw [M4, m4]
  by_cases h4 : a = a₄
  · rw [if_pos h4.symm, if_pos ⟨h1, h2, h3, h4⟩, div_div, div_div, div_div]; congr 1; ring
  · rw [if_neg (Ne.symm h4), if_neg fun h => h4 h.2.2.2]; simp

/-! ## The faces of the lattice -/

section Faces

omit [NeZero L]

theorem shift_apply (x : LatticeSite L) (μ ν : Fin 4) : latticeShift x μ ν = x ν + if ν = μ then 1 else 0 := by
  simp [latticeShift, Pi.single_apply]

theorem shift_of_ne (x : LatticeSite L) {μ ν : Fin 4} (h : ν ≠ μ) : latticeShift x μ ν = x ν := by rw [shift_apply, if_neg h, add_zero]

theorem shift_self (x : LatticeSite L) (μ : Fin 4) : latticeShift x μ μ = x μ + 1 := by rw [shift_apply, if_pos rfl]

theorem shift_comm (x : LatticeSite L) (μ ν : Fin 4) : latticeShift (latticeShift x μ) ν = latticeShift (latticeShift x ν) μ := add_right_comm _ _ _

theorem one_ne (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 := by
  haveI : Fact (1 < L) := ⟨hL⟩
  exact one_ne_zero

theorem shift_ne (hL : 2 ≤ L) (x : LatticeSite L) (μ : Fin 4) : latticeShift x μ ≠ x := fun h => by
  have := congrFun h μ
  rw [shift_self] at this
  exact one_ne hL (by simpa using this)

/-- `F` does not depend on the links at height `h` in the direction `ρ` that are perpendicular to `ρ`. -/
def LevelFree {α : Type*} (ρ : Fin 4) (h : ZMod L) (F : LatticeConfig N L → α) : Prop := ∀ l : Link L, l.1 ρ = h → l.2 ≠ ρ → Free l F

variable {ρ : Fin 4} {h : ZMod L}

theorem LevelFree.mul {α : Type*} [Mul α] {F G : LatticeConfig N L → α} (hF : LevelFree ρ h F) (hG : LevelFree ρ h G) :
    LevelFree ρ h fun U => F U * G U := fun l h1 h2 => (hF l h1 h2).mul (hG l h1 h2)

theorem LevelFree.inv {F : LatticeConfig N L → SUN N} (hF : LevelFree ρ h F) : LevelFree ρ h fun U => (F U)⁻¹ := fun l h1 h2 => (hF l h1 h2).inv

theorem LevelFree.comp {α γ : Type*} {F : LatticeConfig N L → α} (hF : LevelFree ρ h F) (f : α → γ) : LevelFree ρ h fun U => f (F U) :=
  fun l h1 h2 => (hF l h1 h2).comp f

theorem levelFree_vert (y : LatticeSite L) : LevelFree ρ h fun U : LatticeConfig N L => U y ρ := fun l _ h2 => Free.link fun e => h2 (by rw [← e])

theorem levelFree_low {y : LatticeSite L} (ν : Fin 4) (hy : y ρ ≠ h) : LevelFree ρ h fun U : LatticeConfig N L => U y ν :=
  fun l h1 _ => Free.link fun e => hy (by rw [← h1, ← e])

/-- A face perpendicular to `ρ` at another height. -/
theorem levelFree_perp {y : LatticeSite L} {α γ : Fin 4} (hα : α ≠ ρ) (hγ : γ ≠ ρ) (hy : y ρ ≠ h) : LevelFree ρ h fun U : LatticeConfig N L => plaquetteHolonomy U y α γ :=
  (((levelFree_low α hy).mul (levelFree_low γ (by rwa [shift_of_ne _ hα.symm]))).mul (levelFree_low α (by rwa [shift_of_ne _ hγ.symm])).inv).mul
    (levelFree_low γ hy).inv

/-- A face along `ρ` between two other heights. -/
theorem levelFree_side {y : LatticeSite L} {α : Fin 4} (hα : α ≠ ρ) (hy : y ρ ≠ h) (hy' : y ρ + 1 ≠ h) :
    LevelFree ρ h fun U : LatticeConfig N L => plaquetteHolonomy U y α ρ :=
  (((levelFree_low α hy).mul (levelFree_vert _)).mul (levelFree_low α (by rwa [shift_self])).inv).mul (levelFree_vert y).inv

theorem continuous_hol (y : LatticeSite L) (α γ : Fin 4) : Continuous fun U : LatticeConfig N L => plaquetteHolonomy U y α γ :=
  plaquetteHolonomy_continuous y α γ

end Faces

/-! ## The cube -/

section Cube

variable {μ ν ρ : Fin 4}

/-- **The top of a cube glues onto its bottom.** Integrating the four links of the face `(x + e_ρ; μ, ν)`: the top and the four sides carry one
flux `a`, and become `χ_a` of the bottom `(x; μ, ν)` over `(a + 1)⁴`. -/
theorem cap_up (hL : 2 ≤ L) (hμν : μ ≠ ν) (hμ : μ ≠ ρ) (hν : ν ≠ ρ) (x : LatticeSite L) {G : LatticeConfig 2 L → ℝ} (cG : Continuous G)
    (hG : LevelFree ρ (x ρ + 1) G) (a a₁ a₂ a₃ a₄ : ℕ) :
    ∫ U, chiK a (plaquetteHolonomy U (latticeShift x ρ) μ ν) * (chiK a₁ (plaquetteHolonomy U x μ ρ) * (chiK a₂ (plaquetteHolonomy U (latticeShift x μ) ν ρ)
        * (chiK a₃ (plaquetteHolonomy U (latticeShift x ν) μ ρ) * (chiK a₄ (plaquetteHolonomy U x ν ρ) * G U)))) ∂latticeHaar 2 L
      = if a = a₁ ∧ a = a₂ ∧ a = a₃ ∧ a = a₄ then (∫ U, chiK a (plaquetteHolonomy U x μ ν) * G U ∂latticeHaar 2 L) / ((a : ℝ) + 1) ^ 4 else 0 := by
  have h1 : x ρ ≠ x ρ + 1 := fun h => one_ne hL (by simpa using h)
  have hxμ : latticeShift x μ ρ = x ρ := shift_of_ne x hμ.symm
  have hxν : latticeShift x ν ρ = x ρ := shift_of_ne x hν.symm
  have hu := shift_self x ρ
  have L1 : LevelFree (N := 2) (L := L) ρ (x ρ + 1) fun U => (U x ρ)⁻¹ * U x μ * U (latticeShift x μ) ρ :=
    ((levelFree_vert x).inv.mul (levelFree_low μ h1)).mul (levelFree_vert _)
  have L2 : LevelFree (N := 2) (L := L) ρ (x ρ + 1) fun U => (U (latticeShift x μ) ρ)⁻¹ * U (latticeShift x μ) ν * U (latticeShift (latticeShift x μ) ν) ρ :=
    ((levelFree_vert _).inv.mul (levelFree_low ν (by rwa [hxμ]))).mul (levelFree_vert _)
  have L3 : LevelFree (N := 2) (L := L) ρ (x ρ + 1) fun U => (U (latticeShift x ν) ρ)⁻¹ * U (latticeShift x ν) μ * U (latticeShift (latticeShift x ν) μ) ρ :=
    ((levelFree_vert _).inv.mul (levelFree_low μ (by rwa [hxν]))).mul (levelFree_vert _)
  have L4 : LevelFree (N := 2) (L := L) ρ (x ρ + 1) fun U => (U x ρ)⁻¹ * U x ν * U (latticeShift x ν) ρ :=
    ((levelFree_vert x).inv.mul (levelFree_low ν h1)).mul (levelFree_vert _)
  have cl := continuous_link (N := 2) (L := L)
  have key := cap (t₁ := (latticeShift x ρ, μ)) (t₂ := (latticeShift (latticeShift x ρ) μ, ν)) (t₃ := (latticeShift (latticeShift x ρ) ν, μ))
    (t₄ := (latticeShift x ρ, ν)) (X₁ := fun U => (U x ρ)⁻¹ * U x μ * U (latticeShift x μ) ρ)
    (X₂ := fun U => (U (latticeShift x μ) ρ)⁻¹ * U (latticeShift x μ) ν * U (latticeShift (latticeShift x μ) ν) ρ)
    (X₃ := fun U => (U (latticeShift x ν) ρ)⁻¹ * U (latticeShift x ν) μ * U (latticeShift (latticeShift x ν) μ) ρ)
    (X₄ := fun U => (U x ρ)⁻¹ * U x ν * U (latticeShift x ν) ρ) (fun e => hμν (congrArg Prod.snd e)) (fun e => shift_ne hL _ ν (congrArg Prod.fst e).symm)
    (fun e => hμν (congrArg Prod.snd e)) (fun e => hμν (congrArg Prod.snd e).symm) (fun e => shift_ne hL _ μ (congrArg Prod.fst e))
    (fun e => hμν (congrArg Prod.snd e)) (((cl x ρ).inv.mul (cl x μ)).mul (cl _ ρ)) (((cl _ ρ).inv.mul (cl _ ν)).mul (cl _ ρ))
    (((cl _ ρ).inv.mul (cl _ μ)).mul (cl _ ρ)) (((cl x ρ).inv.mul (cl x ν)).mul (cl _ ρ)) cG (fun t ht => by
      have ht' : t.1 ρ = x ρ + 1 ∧ t.2 ≠ ρ := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact ⟨hu, hμ⟩
        · exact ⟨(shift_of_ne _ hμ.symm).trans hu, hν⟩
        · exact ⟨(shift_of_ne _ hν.symm).trans hu, hμ⟩
        · exact ⟨hu, hν⟩
      exact ⟨L1 t ht'.1 ht'.2, L2 t ht'.1 ht'.2, L3 t ht'.1 ht'.2, L4 t ht'.1 ht'.2, hG t ht'.1 ht'.2⟩) a a₁ a₂ a₃ a₄
  have side : ∀ (k : ℕ) (A B C D : SUN 2), chiK k (A * B * C⁻¹ * D⁻¹) = chiK k (C⁻¹ * (D⁻¹ * A * B)) := fun k A B C D => by
    rw [mul_assoc (A * B), chiK_mul_comm]; congr 1; group
  have base : ∀ U : LatticeConfig 2 L, chiK a ((U x ρ)⁻¹ * U x μ * U (latticeShift x μ) ρ * ((U (latticeShift x μ) ρ)⁻¹ * U (latticeShift x μ) ν
      * U (latticeShift (latticeShift x μ) ν) ρ) * ((U (latticeShift x ν) ρ)⁻¹ * U (latticeShift x ν) μ * U (latticeShift (latticeShift x ν) μ) ρ)⁻¹
      * ((U x ρ)⁻¹ * U x ν * U (latticeShift x ν) ρ)⁻¹) = chiK a (plaquetteHolonomy U x μ ν) := fun U => by
    rw [shift_comm x ν μ, ← chiK_conj a (U x ρ)⁻¹ (plaquetteHolonomy U x μ ν), plaquetteHolonomy]; congr 1; group
  simp only [base] at key
  rw [← key]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [plaquetteHolonomy, side a₁, side a₂, side a₃, side a₄, shift_comm x μ ρ, shift_comm x ν ρ]

/-- **The bottom of a cube glues onto its top.** Integrating the four links of the face `(x; μ, ν)`. -/
theorem cap_down (hL : 2 ≤ L) (hμν : μ ≠ ν) (hμ : μ ≠ ρ) (hν : ν ≠ ρ) (x : LatticeSite L) {G : LatticeConfig 2 L → ℝ} (cG : Continuous G)
    (hG : LevelFree ρ (x ρ) G) (a a₁ a₂ a₃ a₄ : ℕ) :
    ∫ U, chiK a (plaquetteHolonomy U x μ ν) * (chiK a₁ (plaquetteHolonomy U x μ ρ) * (chiK a₂ (plaquetteHolonomy U (latticeShift x μ) ν ρ)
        * (chiK a₃ (plaquetteHolonomy U (latticeShift x ν) μ ρ) * (chiK a₄ (plaquetteHolonomy U x ν ρ) * G U)))) ∂latticeHaar 2 L
      = if a = a₁ ∧ a = a₂ ∧ a = a₃ ∧ a = a₄ then
          (∫ U, chiK a (plaquetteHolonomy U (latticeShift x ρ) μ ν) * G U ∂latticeHaar 2 L) / ((a : ℝ) + 1) ^ 4 else 0 := by
  have h1 : x ρ + 1 ≠ x ρ := fun h => one_ne hL (by simpa using h)
  have hxμ : latticeShift x μ ρ = x ρ := shift_of_ne x hμ.symm
  have hxν : latticeShift x ν ρ = x ρ := shift_of_ne x hν.symm
  have hu := shift_self x ρ
  have L1 : LevelFree (N := 2) (L := L) ρ (x ρ) fun U => U x ρ * U (latticeShift x ρ) μ * (U (latticeShift x μ) ρ)⁻¹ :=
    ((levelFree_vert x).mul (levelFree_low μ (by rwa [hu]))).mul (levelFree_vert _).inv
  have L2 : LevelFree (N := 2) (L := L) ρ (x ρ) fun U => U (latticeShift x μ) ρ * U (latticeShift (latticeShift x μ) ρ) ν * (U (latticeShift (latticeShift x μ) ν) ρ)⁻¹ :=
    ((levelFree_vert _).mul (levelFree_low ν (by rwa [shift_self, hxμ]))).mul (levelFree_vert _).inv
  have L3 : LevelFree (N := 2) (L := L) ρ (x ρ) fun U => U (latticeShift x ν) ρ * U (latticeShift (latticeShift x ν) ρ) μ * (U (latticeShift (latticeShift x ν) μ) ρ)⁻¹ :=
    ((levelFree_vert _).mul (levelFree_low μ (by rwa [shift_self, hxν]))).mul (levelFree_vert _).inv
  have L4 : LevelFree (N := 2) (L := L) ρ (x ρ) fun U => U x ρ * U (latticeShift x ρ) ν * (U (latticeShift x ν) ρ)⁻¹ :=
    ((levelFree_vert x).mul (levelFree_low ν (by rwa [hu]))).mul (levelFree_vert _).inv
  have cl := continuous_link (N := 2) (L := L)
  have key := cap (t₁ := (x, μ)) (t₂ := (latticeShift x μ, ν)) (t₃ := (latticeShift x ν, μ)) (t₄ := (x, ν))
    (X₁ := fun U => U x ρ * U (latticeShift x ρ) μ * (U (latticeShift x μ) ρ)⁻¹)
    (X₂ := fun U => U (latticeShift x μ) ρ * U (latticeShift (latticeShift x μ) ρ) ν * (U (latticeShift (latticeShift x μ) ν) ρ)⁻¹)
    (X₃ := fun U => U (latticeShift x ν) ρ * U (latticeShift (latticeShift x ν) ρ) μ * (U (latticeShift (latticeShift x ν) μ) ρ)⁻¹)
    (X₄ := fun U => U x ρ * U (latticeShift x ρ) ν * (U (latticeShift x ν) ρ)⁻¹)
    (fun e => hμν (congrArg Prod.snd e)) (fun e => shift_ne hL _ ν (congrArg Prod.fst e).symm)
    (fun e => hμν (congrArg Prod.snd e)) (fun e => hμν (congrArg Prod.snd e).symm) (fun e => shift_ne hL _ μ (congrArg Prod.fst e))
    (fun e => hμν (congrArg Prod.snd e)) (((cl x ρ).mul (cl _ μ)).mul (cl _ ρ).inv) (((cl _ ρ).mul (cl _ ν)).mul (cl _ ρ).inv)
    (((cl _ ρ).mul (cl _ μ)).mul (cl _ ρ).inv) (((cl x ρ).mul (cl _ ν)).mul (cl _ ρ).inv) cG (fun t ht => by
      have ht' : t.1 ρ = x ρ ∧ t.2 ≠ ρ := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact ⟨rfl, hμ⟩
        · exact ⟨hxμ, hν⟩
        · exact ⟨hxν, hμ⟩
        · exact ⟨rfl, hν⟩
      exact ⟨L1 t ht'.1 ht'.2, L2 t ht'.1 ht'.2, L3 t ht'.1 ht'.2, L4 t ht'.1 ht'.2, hG t ht'.1 ht'.2⟩) a a₁ a₂ a₃ a₄
  have side : ∀ (k : ℕ) (A B C D : SUN 2), chiK k (A * B * C⁻¹ * D⁻¹) = chiK k (A⁻¹ * (D * C * B⁻¹)) := fun k A B C D => by
    rw [← chiK_inv k (A * B * C⁻¹ * D⁻¹), show (A * B * C⁻¹ * D⁻¹)⁻¹ = D * C * B⁻¹ * A⁻¹ by group, chiK_mul_comm]
  have base : ∀ U : LatticeConfig 2 L, chiK a (U x ρ * U (latticeShift x ρ) μ * (U (latticeShift x μ) ρ)⁻¹ * (U (latticeShift x μ) ρ
      * U (latticeShift (latticeShift x μ) ρ) ν * (U (latticeShift (latticeShift x μ) ν) ρ)⁻¹) * (U (latticeShift x ν) ρ
      * U (latticeShift (latticeShift x ν) ρ) μ * (U (latticeShift (latticeShift x ν) μ) ρ)⁻¹)⁻¹ * (U x ρ * U (latticeShift x ρ) ν
      * (U (latticeShift x ν) ρ)⁻¹)⁻¹) = chiK a (plaquetteHolonomy U (latticeShift x ρ) μ ν) := fun U => by
    rw [shift_comm x ν μ, ← chiK_conj a (U x ρ) (plaquetteHolonomy U (latticeShift x ρ) μ ν), plaquetteHolonomy, shift_comm x ρ μ, shift_comm x ρ ν]
    congr 1; group
  simp only [base] at key
  rw [← key]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [plaquetteHolonomy, side a₁, side a₂, side a₃, side a₄]

/-- **The holonomy of one face is Haar distributed.** -/
theorem face_haar (hL : 2 ≤ L) (hμν : μ ≠ ν) (x : LatticeSite L) {f : SUN 2 → ℝ} (hf : Continuous f) :
    ∫ U, f (plaquetteHolonomy U x μ ν) ∂latticeHaar 2 L = ∫ g, f g ∂sunHaar 2 := by
  rw [link_average (x, μ) (F := fun U => f (plaquetteHolonomy U x μ ν)) (hf.comp (continuous_hol x μ ν))]
  have h : ∀ (U : LatticeConfig 2 L) (g : SUN 2), plaquetteHolonomy (setLink U (x, μ) g) x μ ν
      = g * (U (latticeShift x μ) ν * (U (latticeShift x ν) μ)⁻¹ * (U x ν)⁻¹) := fun U g => by
    rw [plaquetteHolonomy, setLink_self U (x, μ) g, setLink_ne U g fun e => hμν (congrArg Prod.snd e).symm,
      setLink_ne U g fun e => shift_ne hL x ν (congrArg Prod.fst e), setLink_ne U g fun e => hμν (congrArg Prod.snd e).symm]
    group
  simp only [h, integral_mul_right_eq_self (μ := sunHaar 2) f, integral_const, probReal_univ, one_smul]

/-- **The six faces of a cube carry one flux.** The integral over all links of the characters of the six faces is `1/(a + 1)⁴` when the six
fluxes are equal to `a`, and zero otherwise. -/
theorem cube_flux (hL : 2 ≤ L) (hμν : μ ≠ ν) (hμ : μ ≠ ρ) (hν : ν ≠ ρ) (x : LatticeSite L) (a a₁ a₂ a₃ a₄ c : ℕ) :
    ∫ U, chiK a (plaquetteHolonomy U (latticeShift x ρ) μ ν) * (chiK a₁ (plaquetteHolonomy U x μ ρ) * (chiK a₂ (plaquetteHolonomy U (latticeShift x μ) ν ρ)
        * (chiK a₃ (plaquetteHolonomy U (latticeShift x ν) μ ρ) * (chiK a₄ (plaquetteHolonomy U x ν ρ) * chiK c (plaquetteHolonomy U x μ ν)))))
          ∂latticeHaar 2 L
      = if (a = a₁ ∧ a = a₂ ∧ a = a₃ ∧ a = a₄) ∧ a = c then 1 / ((a : ℝ) + 1) ^ 4 else 0 := by
  have h1 : x ρ ≠ x ρ + 1 := fun h => one_ne hL (by simpa using h)
  rw [cap_up hL hμν hμ hν x (G := fun U => chiK c (plaquetteHolonomy U x μ ν)) ((continuous_chiK c).comp (continuous_hol x μ ν)) ((levelFree_perp hμ hν h1).comp (chiK c)) a a₁ a₂ a₃ a₄,
    face_haar hL hμν x (f := fun g => chiK a g * chiK c g) ((continuous_chiK a).mul (continuous_chiK c)), char_orthonormal openSU2CharacterStatements]
  by_cases h : a = a₁ ∧ a = a₂ ∧ a = a₃ ∧ a = a₄
  · rw [if_pos h]
    by_cases h' : a = c
    · rw [if_pos h', if_pos ⟨h, h'⟩]
    · rw [if_neg h', if_neg fun e => h' e.2, zero_div]
  · rw [if_neg h, if_neg fun e => h e.1]

/-! ## Cubes that share a face -/

/-- Flux `a` on the five faces of the cube above `(x; μ, ν)` in the direction `ρ`, other than `(x; μ, ν)`. -/
def tentUp (a : ℕ) (x : LatticeSite L) (μ ν ρ : Fin 4) (U : LatticeConfig 2 L) : ℝ :=
  chiK a (plaquetteHolonomy U (latticeShift x ρ) μ ν) * (chiK a (plaquetteHolonomy U x μ ρ) * (chiK a (plaquetteHolonomy U (latticeShift x μ) ν ρ)
    * (chiK a (plaquetteHolonomy U (latticeShift x ν) μ ρ) * chiK a (plaquetteHolonomy U x ν ρ))))

/-- Flux `a` on the five faces of the cube below `(y + e_ρ; μ, ν)`, other than `(y + e_ρ; μ, ν)`. -/
def tentDown (a : ℕ) (y : LatticeSite L) (μ ν ρ : Fin 4) (U : LatticeConfig 2 L) : ℝ :=
  chiK a (plaquetteHolonomy U y μ ν) * (chiK a (plaquetteHolonomy U y μ ρ) * (chiK a (plaquetteHolonomy U (latticeShift y μ) ν ρ)
    * (chiK a (plaquetteHolonomy U (latticeShift y ν) μ ρ) * chiK a (plaquetteHolonomy U y ν ρ))))

omit [NeZero L] in
theorem continuous_tentUp (a : ℕ) (x : LatticeSite L) (μ ν ρ : Fin 4) : Continuous (tentUp a x μ ν ρ) := by
  have c := fun y α γ => (continuous_chiK a).comp (continuous_hol (N := 2) (L := L) y α γ)
  exact (c _ _ _).mul ((c _ _ _).mul ((c _ _ _).mul ((c _ _ _).mul (c _ _ _))))

omit [NeZero L] in
theorem continuous_tentDown (a : ℕ) (x : LatticeSite L) (μ ν ρ : Fin 4) : Continuous (tentDown a x μ ν ρ) := by
  have c := fun y α γ => (continuous_chiK a).comp (continuous_hol (N := 2) (L := L) y α γ)
  exact (c _ _ _).mul ((c _ _ _).mul ((c _ _ _).mul ((c _ _ _).mul (c _ _ _))))

theorem tentUp_glue (hL : 2 ≤ L) (hμν : μ ≠ ν) (hμ : μ ≠ ρ) (hν : ν ≠ ρ) (x : LatticeSite L) {G : LatticeConfig 2 L → ℝ} (cG : Continuous G)
    (hG : LevelFree ρ (x ρ + 1) G) (a : ℕ) :
    ∫ U, tentUp a x μ ν ρ U * G U ∂latticeHaar 2 L = (∫ U, chiK a (plaquetteHolonomy U x μ ν) * G U ∂latticeHaar 2 L) / ((a : ℝ) + 1) ^ 4 := by
  have h := cap_up hL hμν hμ hν x cG hG a a a a a
  rw [if_pos ⟨rfl, rfl, rfl, rfl⟩] at h
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun U => by simp only [tentUp]; ring)

theorem tentDown_glue (hL : 2 ≤ L) (hμν : μ ≠ ν) (hμ : μ ≠ ρ) (hν : ν ≠ ρ) (y : LatticeSite L) {G : LatticeConfig 2 L → ℝ} (cG : Continuous G)
    (hG : LevelFree ρ (y ρ) G) (a : ℕ) :
    ∫ U, tentDown a y μ ν ρ U * G U ∂latticeHaar 2 L
      = (∫ U, chiK a (plaquetteHolonomy U (latticeShift y ρ) μ ν) * G U ∂latticeHaar 2 L) / ((a : ℝ) + 1) ^ 4 := by
  have h := cap_down hL hμν hμ hν y cG hG a a a a a
  rw [if_pos ⟨rfl, rfl, rfl, rfl⟩] at h
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun U => by simp only [tentDown]; ring)

omit [NeZero L] in
/-- A cube in the directions `μ, ν, σ` lies at one height in the direction `ρ`. -/
theorem levelFree_tentUp {σ : Fin 4} {h : ZMod L} (hμ : μ ≠ ρ) (hν : ν ≠ ρ) (hσ : σ ≠ ρ) (a : ℕ) {x : LatticeSite L} (hx : x ρ ≠ h) :
    LevelFree ρ h (tentUp a x μ ν σ) :=
  ((levelFree_perp hμ hν (by rwa [shift_of_ne _ hσ.symm])).comp _).mul (((levelFree_perp hμ hσ hx).comp _).mul
    (((levelFree_perp hν hσ (by rwa [shift_of_ne _ hμ.symm])).comp _).mul (((levelFree_perp hμ hσ (by rwa [shift_of_ne _ hν.symm])).comp _).mul
      ((levelFree_perp hν hσ hx).comp _))))

omit [NeZero L] in
theorem levelFree_tentDown {σ : Fin 4} {h : ZMod L} (hμ : μ ≠ ρ) (hν : ν ≠ ρ) (hσ : σ ≠ ρ) (a : ℕ) {x : LatticeSite L} (hx : x ρ ≠ h) :
    LevelFree ρ h (tentDown a x μ ν σ) :=
  ((levelFree_perp hμ hν hx).comp _).mul (((levelFree_perp hμ hσ hx).comp _).mul
    (((levelFree_perp hν hσ (by rwa [shift_of_ne _ hμ.symm])).comp _).mul (((levelFree_perp hμ hσ (by rwa [shift_of_ne _ hν.symm])).comp _).mul
      ((levelFree_perp hν hσ hx).comp _))))

omit [NeZero L] in
/-- A cube between two heights does not see a third. -/
theorem levelFree_tentDown_self {h : ZMod L} (hμ : μ ≠ ρ) (hν : ν ≠ ρ) (a : ℕ) {y : LatticeSite L} (hy : y ρ ≠ h) (hy' : y ρ + 1 ≠ h) :
    LevelFree ρ h (tentDown a y μ ν ρ) :=
  ((levelFree_perp hμ hν hy).comp _).mul (((levelFree_side hμ hy hy').comp _).mul
    (((levelFree_side hν (by rwa [shift_of_ne _ hμ.symm]) (by rwa [shift_of_ne _ hμ.symm])).comp _).mul
      (((levelFree_side hμ (by rwa [shift_of_ne _ hν.symm]) (by rwa [shift_of_ne _ hν.symm])).comp _).mul ((levelFree_side hν hy hy').comp _))))

/-- **Four cubes meet at a face in four dimensions.** With flux `a₁` on the cube above the face `(x; μ, ν)` in the direction `ρ`, `a₂` above in the
direction `σ`, `a₃` below in `ρ`, `a₄` below in `σ`, and any function `f` of the holonomy of the shared face, the integral over all links is one integral
over the group: the four fluxes meet at the face. -/
theorem four_cubes (hL : 3 ≤ L) {σ : Fin 4} (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hνρ : ν ≠ ρ) (hμσ : μ ≠ σ) (hνσ : ν ≠ σ) (hρσ : ρ ≠ σ) {x y w : LatticeSite L}
    (hy : latticeShift y ρ = x) (hw : latticeShift w σ = x) {f : SUN 2 → ℝ} (hf : Continuous f) (a₁ a₂ a₃ a₄ : ℕ) :
    ∫ U, tentUp a₁ x μ ν ρ U * (tentUp a₂ x μ ν σ U * (tentDown a₃ y μ ν ρ U * (tentDown a₄ w μ ν σ U * f (plaquetteHolonomy U x μ ν)))) ∂latticeHaar 2 L
      = (∫ g, chiK a₁ g * chiK a₂ g * chiK a₃ g * chiK a₄ g * f g ∂sunHaar 2)
          / (((a₁ : ℝ) + 1) ^ 4 * ((a₂ : ℝ) + 1) ^ 4 * ((a₃ : ℝ) + 1) ^ 4 * ((a₄ : ℝ) + 1) ^ 4) := by
  have hL2 : 2 ≤ L := by omega
  have h1 := one_ne hL2
  have h2 : (2 : ZMod L) ≠ 0 := fun h => by
    have := (ZMod.natCast_eq_zero_iff 2 L).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have hyρ : x ρ = y ρ + 1 := by rw [← hy, shift_self]
  have hyσ : y σ = x σ := by rw [← hy, shift_of_ne _ hρσ.symm]
  have hwσ : x σ = w σ + 1 := by rw [← hw, shift_self]
  have hwρ : w ρ = x ρ := by rw [← hw, shift_of_ne _ hρσ]
  have up : ∀ z : ZMod L, z ≠ z + 1 := fun z h => h1 (by simpa using h)
  have up2 : ∀ z : ZMod L, z ≠ z + 1 + 1 := fun z h => h2 (by linear_combination -h)
  have cc : ∀ a, Continuous fun U : LatticeConfig 2 L => chiK a (plaquetteHolonomy U x μ ν) := fun a => (continuous_chiK a).comp (continuous_hol x μ ν)
  have cf : Continuous fun U : LatticeConfig 2 L => f (plaquetteHolonomy U x μ ν) := hf.comp (continuous_hol x μ ν)
  have cu : ∀ a σ', Continuous (tentUp (L := L) a x μ ν σ') := fun a σ' => continuous_tentUp a x μ ν σ'
  have cd : ∀ (a : ℕ) (y' : LatticeSite L) σ', Continuous (tentDown a y' μ ν σ') := fun a y' σ' => continuous_tentDown a y' μ ν σ'
  rw [tentUp_glue hL2 hμν hμρ hνρ x (G := fun U => tentUp a₂ x μ ν σ U * (tentDown a₃ y μ ν ρ U * (tentDown a₄ w μ ν σ U * f (plaquetteHolonomy U x μ ν))))
    ((cu _ _).mul ((cd _ _ _).mul ((cd _ _ _).mul cf)))
    ((levelFree_tentUp hμρ hνρ hρσ.symm a₂ (up _)).mul ((levelFree_tentDown_self hμρ hνρ a₃ (by rw [hyρ]; exact up2 _) (by rw [hyρ]; exact up _)).mul
      ((levelFree_tentDown hμρ hνρ hρσ.symm a₄ (by rw [hwρ]; exact up _)).mul ((levelFree_perp hμρ hνρ (up _)).comp f)))) a₁]
  have e1 : ∀ U : LatticeConfig 2 L, chiK a₁ (plaquetteHolonomy U x μ ν) * (tentUp a₂ x μ ν σ U * (tentDown a₃ y μ ν ρ U * (tentDown a₄ w μ ν σ U
      * f (plaquetteHolonomy U x μ ν)))) = tentUp a₂ x μ ν σ U * (tentDown a₃ y μ ν ρ U * (tentDown a₄ w μ ν σ U
      * (chiK a₁ (plaquetteHolonomy U x μ ν) * f (plaquetteHolonomy U x μ ν)))) := fun U => by ring
  simp only [e1]
  rw [tentUp_glue hL2 hμν hμσ hνσ x (G := fun U => tentDown a₃ y μ ν ρ U * (tentDown a₄ w μ ν σ U * (chiK a₁ (plaquetteHolonomy U x μ ν)
      * f (plaquetteHolonomy U x μ ν)))) ((cd _ _ _).mul ((cd _ _ _).mul ((cc _).mul cf)))
    ((levelFree_tentDown hμσ hνσ hρσ a₃ (by rw [hyσ]; exact up _)).mul ((levelFree_tentDown_self hμσ hνσ a₄ (by rw [hwσ]; exact up2 _)
      (by rw [hwσ]; exact up _)).mul (((levelFree_perp hμσ hνσ (up _)).comp (chiK a₁)).mul ((levelFree_perp hμσ hνσ (up _)).comp f)))) a₂]
  have e2 : ∀ U : LatticeConfig 2 L, chiK a₂ (plaquetteHolonomy U x μ ν) * (tentDown a₃ y μ ν ρ U * (tentDown a₄ w μ ν σ U
      * (chiK a₁ (plaquetteHolonomy U x μ ν) * f (plaquetteHolonomy U x μ ν)))) = tentDown a₃ y μ ν ρ U * (tentDown a₄ w μ ν σ U
      * (chiK a₁ (plaquetteHolonomy U x μ ν) * chiK a₂ (plaquetteHolonomy U x μ ν) * f (plaquetteHolonomy U x μ ν))) := fun U => by ring
  simp only [e2]
  have pρ : LevelFree (N := 2) (L := L) ρ (y ρ) fun U => plaquetteHolonomy U x μ ν := levelFree_perp hμρ hνρ (by rw [hyρ]; exact (up _).symm)
  have pσ : LevelFree (N := 2) (L := L) σ (w σ) fun U => plaquetteHolonomy U x μ ν := levelFree_perp hμσ hνσ (by rw [hwσ]; exact (up _).symm)
  rw [tentDown_glue hL2 hμν hμρ hνρ y (G := fun U => tentDown a₄ w μ ν σ U * (chiK a₁ (plaquetteHolonomy U x μ ν) * chiK a₂ (plaquetteHolonomy U x μ ν)
      * f (plaquetteHolonomy U x μ ν))) ((cd _ _ _).mul (((cc _).mul (cc _)).mul cf))
    ((levelFree_tentDown hμρ hνρ hρσ.symm a₄ (by rw [hwρ, hyρ]; exact (up _).symm)).mul (((pρ.comp (chiK a₁)).mul (pρ.comp (chiK a₂))).mul (pρ.comp f))) a₃, hy]
  have e3 : ∀ U : LatticeConfig 2 L, chiK a₃ (plaquetteHolonomy U x μ ν) * (tentDown a₄ w μ ν σ U * (chiK a₁ (plaquetteHolonomy U x μ ν)
      * chiK a₂ (plaquetteHolonomy U x μ ν) * f (plaquetteHolonomy U x μ ν))) = tentDown a₄ w μ ν σ U * (chiK a₁ (plaquetteHolonomy U x μ ν)
      * chiK a₂ (plaquetteHolonomy U x μ ν) * chiK a₃ (plaquetteHolonomy U x μ ν) * f (plaquetteHolonomy U x μ ν)) := fun U => by ring
  simp only [e3]
  rw [tentDown_glue hL2 hμν hμσ hνσ w (G := fun U => chiK a₁ (plaquetteHolonomy U x μ ν) * chiK a₂ (plaquetteHolonomy U x μ ν)
      * chiK a₃ (plaquetteHolonomy U x μ ν) * f (plaquetteHolonomy U x μ ν)) ((((cc _).mul (cc _)).mul (cc _)).mul cf)
    ((((pσ.comp (chiK a₁)).mul (pσ.comp (chiK a₂))).mul (pσ.comp (chiK a₃))).mul (pσ.comp f)) a₄, hw]
  have e4 : ∀ U : LatticeConfig 2 L, chiK a₄ (plaquetteHolonomy U x μ ν) * (chiK a₁ (plaquetteHolonomy U x μ ν) * chiK a₂ (plaquetteHolonomy U x μ ν)
      * chiK a₃ (plaquetteHolonomy U x μ ν) * f (plaquetteHolonomy U x μ ν)) = (fun g => chiK a₁ g * chiK a₂ g * chiK a₃ g * chiK a₄ g * f g)
        (plaquetteHolonomy U x μ ν) := fun U => by ring
  simp only [e4]
  rw [face_haar hL2 hμν x (f := fun g => chiK a₁ g * chiK a₂ g * chiK a₃ g * chiK a₄ g * f g) ((((continuous_chiK a₁).mul (continuous_chiK a₂)).mul (continuous_chiK a₃)).mul (continuous_chiK a₄) |>.mul hf),
    div_div, div_div, div_div]
  congr 1; ring

end Cube

/-! ## How fluxes combine -/

/-- **Clebsch and Gordan's rule**: `χ_a χ_b = ∑_{i ≤ b} χ_{a − b + 2i}` for `b ≤ a`. -/
theorem chi_mul : ∀ (b a : ℕ), b ≤ a → ∀ U : SUN 2, chiK a U * chiK b U = ∑ i ∈ Finset.range (b + 1), chiK (a - b + 2 * i) U
  | 0, a, _, U => by simp [chiK_zero]
  | 1, a, h, U => by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h
    have h1 := two_halfReTr_mul_chiK c U
    have h2 := two_halfReTr_mul_chiK_zero U
    rw [chiK_zero, mul_one] at h2
    rw [Finset.sum_range_succ, Finset.sum_range_one, ← h2]
    simp only [Nat.add_sub_cancel, mul_zero, add_zero, mul_one]
    linarith
  | b + 2, a, h, U => by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h
    have h0 := chi_mul b (c + (b + 2)) (by omega) U
    have h1 := chi_mul (b + 1) (c + (b + 2)) (by omega) U
    have h2 := two_halfReTr_mul_chiK b U
    rw [show c + (b + 2) - b = c + 2 by omega] at h0
    rw [show c + (b + 2) - (b + 1) = c + 1 by omega] at h1
    rw [show c + (b + 2) - (b + 2) = c by omega]
    have h3 : 2 * YMCentre.Compactified.halfReTr U * ∑ i ∈ Finset.range (b + 1 + 1), chiK (c + 1 + 2 * i) U
        = ∑ i ∈ Finset.range (b + 1 + 1), chiK (c + 2 + 2 * i) U + ∑ i ∈ Finset.range (b + 1 + 1), chiK (c + 2 * i) U := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show c + 1 + 2 * i = c + 2 * i + 1 by ring, two_halfReTr_mul_chiK, show c + 2 * i + 2 = c + 2 + 2 * i by ring]
    rw [Finset.sum_range_succ (fun i => chiK (c + 2 + 2 * i) U) (b + 1)] at h3
    rw [Finset.sum_range_succ (fun i => chiK (c + 2 * i) U) (b + 2), show c + 2 * (b + 2) = c + 2 + 2 * (b + 1) by ring]
    have h4 : chiK (b + 2) U = 2 * YMCentre.Compactified.halfReTr U * chiK (b + 1) U - chiK b U := by linarith
    rw [h4, mul_sub, h0, show chiK (c + (b + 2)) U * (2 * YMCentre.Compactified.halfReTr U * chiK (b + 1) U)
      = 2 * YMCentre.Compactified.halfReTr U * (chiK (c + (b + 2)) U * chiK (b + 1) U) by ring, h1, h3]
    ring

theorem triple_of_le {a b : ℕ} (hba : b ≤ a) (c : ℕ) :
    ∫ g, chiK a g * chiK b g * chiK c g ∂sunHaar 2 = if Even (a + b + c) ∧ a ≤ b + c ∧ c ≤ a + b then 1 else 0 := by
  simp only [chi_mul b a hba, Finset.sum_mul]
  rw [integral_finsetSum (f := fun i g => chiK (a - b + 2 * i) g * chiK c g) _ fun i _ => integrable_sunHaar ((continuous_chiK _).mul (continuous_chiK c))]
  simp only [char_orthonormal openSU2CharacterStatements]
  split_ifs with h
  · obtain ⟨⟨m, hm⟩, h1, h2⟩ := h
    rw [Finset.sum_eq_single (m - a)]
    · rw [if_pos (by omega)]
    · intro i _ hi; exact if_neg (by omega)
    · intro hi; exact absurd (Finset.mem_range.2 (by omega)) hi
  · refine Finset.sum_eq_zero fun i hi => if_neg fun e => h ?_
    have := Finset.mem_range.1 hi
    exact ⟨⟨a + i, by omega⟩, by omega, by omega⟩

/-- **Three fluxes meet at a face** in one way if their sum is even and each is at most the sum of the other two, and in none otherwise. -/
theorem triple (a b c : ℕ) :
    ∫ g, chiK a g * chiK b g * chiK c g ∂sunHaar 2 = if Even (a + b + c) ∧ a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b then 1 else 0 := by
  rcases le_total b a with h | h
  · rw [triple_of_le h]
    exact if_congr ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega, h3⟩, fun ⟨h1, h2, _, h3⟩ => ⟨h1, h2, h3⟩⟩ rfl rfl
  · simp only [mul_comm (chiK a _) (chiK b _)]
    rw [triple_of_le h, add_comm b a]
    exact if_congr ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, by omega, h2, h3⟩, fun ⟨h1, _, h2, h3⟩ => ⟨h1, h2, h3⟩⟩ rfl rfl

/-- **Two cubes at right angles that share a face**: fluxes `a` and `b` on the cubes and `c` on the face contribute `1/((a + 1)⁴ (b + 1)⁴)` when they
combine, and nothing otherwise. -/
theorem two_cubes (hL : 2 ≤ L) {μ ν ρ σ : Fin 4} (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hνρ : ν ≠ ρ) (hμσ : μ ≠ σ) (hνσ : ν ≠ σ) (hρσ : ρ ≠ σ) (x : LatticeSite L)
    (a b c : ℕ) :
    ∫ U, tentUp a x μ ν ρ U * (tentUp b x μ ν σ U * chiK c (plaquetteHolonomy U x μ ν)) ∂latticeHaar 2 L
      = if Even (a + b + c) ∧ a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b then 1 / (((a : ℝ) + 1) ^ 4 * ((b : ℝ) + 1) ^ 4) else 0 := by
  have up : ∀ z : ZMod L, z ≠ z + 1 := fun z h => one_ne hL (by simpa using h)
  have cc : ∀ k, Continuous fun U : LatticeConfig 2 L => chiK k (plaquetteHolonomy U x μ ν) := fun k => (continuous_chiK k).comp (continuous_hol x μ ν)
  rw [tentUp_glue hL hμν hμρ hνρ x (G := fun U => tentUp b x μ ν σ U * chiK c (plaquetteHolonomy U x μ ν)) ((continuous_tentUp b x μ ν σ).mul (cc c))
    ((levelFree_tentUp hμρ hνρ hρσ.symm b (up _)).mul ((levelFree_perp hμρ hνρ (up _)).comp (chiK c))) a]
  have e1 : ∀ U : LatticeConfig 2 L, chiK a (plaquetteHolonomy U x μ ν) * (tentUp b x μ ν σ U * chiK c (plaquetteHolonomy U x μ ν))
      = tentUp b x μ ν σ U * (chiK a (plaquetteHolonomy U x μ ν) * chiK c (plaquetteHolonomy U x μ ν)) := fun U => by ring
  simp only [e1]
  rw [tentUp_glue hL hμν hμσ hνσ x (G := fun U => chiK a (plaquetteHolonomy U x μ ν) * chiK c (plaquetteHolonomy U x μ ν)) ((cc a).mul (cc c))
    (((levelFree_perp hμσ hνσ (up _)).comp (chiK a)).mul ((levelFree_perp hμσ hνσ (up _)).comp (chiK c))) b]
  have e2 : ∀ U : LatticeConfig 2 L, chiK b (plaquetteHolonomy U x μ ν) * (chiK a (plaquetteHolonomy U x μ ν) * chiK c (plaquetteHolonomy U x μ ν))
      = (fun g => chiK a g * chiK b g * chiK c g) (plaquetteHolonomy U x μ ν) := fun U => by ring
  simp only [e2]
  rw [face_haar hL hμν x (f := fun g => chiK a g * chiK b g * chiK c g) (((continuous_chiK a).mul (continuous_chiK b)).mul (continuous_chiK c)), triple]
  split_ifs
  · rw [div_div, mul_comm (((b : ℝ) + 1) ^ 4)]
  · simp

end RH.CubeGlue
