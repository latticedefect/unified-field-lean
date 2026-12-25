import Vendor.Whole.Dec24.PackingJoins.NiemeierKissing
import Vendor.Whole.Dec24.PlaneJoins.LeechTheta

/-!
# The theta series of the 24 Niemeier lattices and the kissing number

What the Lean states.

* The theta forms. `thetaForm i`: the theta series of Niemeier's `latR (classLat i)` as a modular form of weight 12 for
  `SL₂(ℤ)` (`RH.PlaneJoins.latMF`); `thetaForm_apply`: it is Math Inc's `thetaSeriesUHP`; `thetaForm_coeff`: its `qᵐ`
  coefficient is `rL (classLat i) m`, the number of vectors of norm `2m`.
* Theta and contact number. **`thetaForm_eq`**: `Θ_i = Θ_Λ + r_i(1) Δ`, `Θ_Λ` the Leech theta series of the tree
  (`RH.LeechLock.ThetaLeech`, `lattice_theta`). **`thetaForm_eq_contact`**: for a class with roots, `Θ_i = Θ_Λ + c_i Δ`
  with `c_i` the contact number of its packing (`NiemeierKissing.lean`); **`thetaForm_twentyThree`**: `Θ₂₃ = Θ_Λ`.
  **`thetaForm_coeff_contact`**: the first coefficient after the constant term that can be nonzero, `q¹` with roots and
  `q²` for the Leech class, is the contact number.
* Theta and kissing number. **`thetaForm_coeff_kissing`**: in every class, the `q²` coefficient plus 24 times the `q¹`
  coefficient is OpenAI's kissing number `SpherePacking.kissingNumber 24`; `thetaForm_coeff_two`: with roots, the `q²`
  coefficient is the kissing number less 24 times the contact number.
* The join. **`thetaForm_eq_leech_iff`**: the theta series of class `i` is the Leech theta series exactly when its contact
  number is the kissing number; **`thetaForm_eq_leech_iff_optimal`**: exactly when its packing has the optimal density
  `SpherePackingConstant 24`.
* The table. `theta24_contactNumber`, `theta24_kissing`: the same two facts for the tree's table of the 24 theta series,
  `RH.ShtukaThree.theta24 i` (`θ_L(n) = r_Λ(n) + r_L τ(n)`, `all_classes_rootSystem`).

What it joins. The theta series of the 24 Niemeier lattices (the table `RH.ShtukaThree.theta24`, the forms `latMF` of
`RH.PlaneJoins.LeechTheta`, Math Inc's `thetaSeriesUHP` and its modularity in weight 12), the contact numbers and densities
of their packings (`NiemeierKissing.lean`, `NiemeierOptimal.lean`) and OpenAI's kissing number in dimension 24
(`kissingNumber_twentyFour`). The space of modular forms of weight 12 is spanned by `Θ_Λ` and `Δ`; each Niemeier theta series
is `Θ_Λ` plus its contact number times `Δ`, and since `Δ = q − 24 q² + …` the `q²` coefficient loses 24 for every contact. So
the kissing number 196560 is read off every Niemeier theta series as `r(2) + 24 r(1)`, and the theta series is the Leech one
exactly for the class whose packing is densest and whose balls touch the kissing number of neighbours.

Names. Math Inc's names are written with `SPPort.`, the tree's with `RH.`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PackingJoins

open RH.NiemeierClasses (latR classLat evenNormSq_latR unimodular_latR)

/-! ## The theta forms of the 24 classes -/

/-- **The theta series of Niemeier's class `i`**, as a modular form of weight 12 (`RH.PlaneJoins.latMF`). -/
def thetaForm (i : Fin 24) :=
  RH.PlaneJoins.latMF (evenNormSq_latR (RH.NiemeierClasses.classLat_goodLatN i))
    (unimodular_latR (RH.NiemeierClasses.classLat_goodLatN i))

/-- `thetaForm i` is Math Inc's theta series of `latR (classLat i)`. -/
theorem thetaForm_apply (i : Fin 24) (τ : UpperHalfPlane) :
    thetaForm i τ = SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify.thetaSeriesUHP (latR (classLat i)) τ :=
  RH.PlaneJoins.latMF_apply _ _ τ

/-- The `qᵐ` coefficient of `thetaForm i` is `rL (classLat i) m`. -/
theorem thetaForm_coeff (i : Fin 24) (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (thetaForm i)).coeff m = (RH.PlaneJoins.rL (classLat i) m : ℂ) := by
  unfold thetaForm
  rw [RH.PlaneJoins.latMF_coeff, RH.NiemeierClasses.rR_latR]

/-! ## Theta and contact number -/

/-- **`Θ_i = Θ_Λ + r_i(1) Δ`** for each of the 24 classes. -/
theorem thetaForm_eq (i : Fin 24) (τ : UpperHalfPlane) :
    thetaForm i τ = RH.LeechLock.ThetaLeech τ +
      (RH.PlaneJoins.rL (classLat i) 1 : ℂ) * ModularForm.discriminant τ := by
  rw [thetaForm_apply, RH.PlaneJoins.lattice_theta (evenNormSq_latR (RH.NiemeierClasses.classLat_goodLatN i))
    (unimodular_latR (RH.NiemeierClasses.classLat_goodLatN i)), RH.NiemeierClasses.rR_latR]

/-- **For a class with roots, `Θ_i = Θ_Λ + c_i Δ`**, `c_i` the contact number of its packing. -/
theorem thetaForm_eq_contact (i : Fin 24) (hi : i ≠ 23) (τ : UpperHalfPlane) :
    thetaForm i τ = RH.LeechLock.ThetaLeech τ +
      (contactNumber (niemeierPacking i) : ℂ) * ModularForm.discriminant τ := by
  rw [thetaForm_eq, niemeierPacking_contactNumber_rL, if_neg hi]

/-- **The Leech class has the Leech theta series**: `Θ₂₃ = Θ_Λ`. -/
theorem thetaForm_twentyThree (τ : UpperHalfPlane) : thetaForm 23 τ = RH.LeechLock.ThetaLeech τ := by
  rw [thetaForm_eq, rL_classLat23]
  simp

/-- **The contact number is a theta coefficient**: the `q¹` coefficient of `Θ_i` for a class with roots, the `q²`
coefficient for the Leech class. -/
theorem thetaForm_coeff_contact (i : Fin 24) :
    (UpperHalfPlane.qExpansion 1 (thetaForm i)).coeff (if i = 23 then 2 else 1) =
      (contactNumber (niemeierPacking i) : ℂ) := by
  rw [thetaForm_coeff, niemeierPacking_contactNumber_rL]

/-! ## Theta and kissing number -/

/-- OpenAI's kissing number in dimension 24, as a natural number, is 196560. -/
theorem kissingNumber_toNat : (SpherePacking.kissingNumber 24).toNat = 196560 := by
  rw [kissingNumber_twentyFour]
  rfl

/-- **The kissing number in every Niemeier theta series**: `q²` coefficient `+ 24 ×` `q¹` coefficient `= kissingNumber 24`. -/
theorem thetaForm_coeff_kissing (i : Fin 24) :
    (UpperHalfPlane.qExpansion 1 (thetaForm i)).coeff 2 + 24 * (UpperHalfPlane.qExpansion 1 (thetaForm i)).coeff 1 =
      ((SpherePacking.kissingNumber 24).toNat : ℂ) := by
  rw [thetaForm_coeff, thetaForm_coeff, kissingNumber_toNat]
  have h := RH.NiemeierClasses.rL_shell_two24 (RH.NiemeierClasses.classLat_goodLatN i)
  have h' : ((RH.PlaneJoins.rL (classLat i) 2 + 24 * RH.PlaneJoins.rL (classLat i) 1 : ℕ) : ℂ) = ((196560 : ℕ) : ℂ) := by
    rw [h]
  push_cast at h'
  exact h'

/-- **With roots, the `q²` coefficient is the kissing number less 24 times the contact number.** -/
theorem thetaForm_coeff_two (i : Fin 24) (hi : i ≠ 23) :
    (UpperHalfPlane.qExpansion 1 (thetaForm i)).coeff 2 =
      ((SpherePacking.kissingNumber 24).toNat : ℂ) - 24 * (contactNumber (niemeierPacking i) : ℂ) := by
  have h := thetaForm_coeff_kissing i
  have hc := thetaForm_coeff_contact i
  rw [if_neg hi] at hc
  rw [← hc]
  linear_combination h

/-! ## The join -/

/-- **The theta series of class `i` is the Leech theta series exactly when its contact number is the kissing number.** -/
theorem thetaForm_eq_leech_iff (i : Fin 24) :
    (∀ τ, thetaForm i τ = RH.LeechLock.ThetaLeech τ) ↔
      (contactNumber (niemeierPacking i) : ℕ∞) = SpherePacking.kissingNumber 24 := by
  rw [niemeier_contactNumber_eq_kissingNumber_iff]
  constructor
  · intro h
    by_contra hi
    have hf : (⇑(thetaForm i) : UpperHalfPlane → ℂ) = ⇑RH.LeechLock.ThetaLeech := funext h
    have hc := congrArg (fun f : UpperHalfPlane → ℂ => (UpperHalfPlane.qExpansion 1 f).coeff 1) hf
    rw [thetaForm_coeff, RH.LeechLock.leech_coeff_one] at hc
    have hr := (RH.NiemeierClasses.all_classes_rootSystem i).2.2.1
    have hpos := RH.NiemeierClasses.coxeter_pos i hi
    have h0 : RH.PlaneJoins.rL (classLat i) 1 = 0 := by exact_mod_cast hc
    omega
  · rintro rfl τ
    exact thetaForm_twentyThree τ

/-- **The theta series of class `i` is the Leech theta series exactly when its packing is optimal.** -/
theorem thetaForm_eq_leech_iff_optimal (i : Fin 24) :
    (∀ τ, thetaForm i τ = RH.LeechLock.ThetaLeech τ) ↔
      (niemeierPacking i).density = SPPort.SpherePackingConstant 24 :=
  (thetaForm_eq_leech_iff i).trans (niemeier_density_optimal_iff_kissing i).symm

/-! ## The table -/

/-- **In the tree's table** of the 24 theta series, the contact number of class `i` is `θ_i(2)` for Leech and `θ_i(1)`
otherwise. -/
theorem theta24_contactNumber (i : Fin 24) :
    RH.ShtukaThree.theta24 i (if i = 23 then 2 else 1) = contactNumber (niemeierPacking i) := by
  rw [niemeierPacking_contactNumber_rL]
  exact (RH.NiemeierClasses.all_classes_rootSystem i).2.2.2.1 _ (by split_ifs <;> norm_num)

/-- **In the tree's table**, `θ_i(2) + 24 θ_i(1)` is the kissing number for each of the 24 classes. -/
theorem theta24_kissing (i : Fin 24) :
    RH.ShtukaThree.theta24 i 2 + 24 * RH.ShtukaThree.theta24 i 1 = (SpherePacking.kissingNumber 24).toNat := by
  rw [(RH.NiemeierClasses.all_classes_rootSystem i).2.2.2.1 2 (by norm_num),
    (RH.NiemeierClasses.all_classes_rootSystem i).2.2.2.1 1 (by norm_num),
    RH.NiemeierClasses.rL_shell_two24 (RH.NiemeierClasses.classLat_goodLatN i), kissingNumber_toNat]

end RH.PackingJoins
