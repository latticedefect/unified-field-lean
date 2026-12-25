import Vendor.Whole.Dec24.LeechIsometry.Neighbour
import Vendor.Whole.Dec24.GolayTheta.GolayTheta
import Vendor.Whole.Dec24.PackingJoins.LeechKissing

/-!
# The shells of three `E8`s glued are the coefficients of the Leech theta series

Through the isometries of `RH.LeechIsometry` (three `E8`s glued by the Turyn twist, or by the fivefold turn, are the tree's
Leech lattice), what the tree proves of `leechQ`, `√8 Λ` and `Λ` holds of the glued lattices.

* **`gluedQ_shell`**, `gluedQ_five_shell`: in every shell the number of vectors of the glued lattice is the coefficient of
  `RH.LeechLock.ThetaLeech` (`RH.GolayTheta.leechQ_coeff` through `RH.PlaneJoins.rL_eq_of_isIsom`).
* **`leechT_shell`**, `glued_shell`: the same for the integer lattices of `RH.Turyn` and `RH.InversionPath`: the number of `u` with
  `¼ u · u = 2m` is the `m`-th coefficient. **`leechT_shell_golay`**: it is the shell count `golayShell m` of the Golay sheet pair
  of `RH.TwoSheets` (`RH.GolayTheta.golayShell_eq_rL`), so `leechT_shell_sigma`: it is `(65520/691)(σ₁₁(m) − τ(m))`, and
  `leechT_shell_three_four`: `16773120` and `398034000` vectors with `¼ u · u = 6` and `8`.
* **`leechT_min_eq_theta_coeff`**: the 196560 shortest vectors of `leechT` are the `q²` coefficient
  (`RH.PackingJoins.leechMin_ncard_eq_theta_coeff`).
* **`theta_leechT`**, `theta_glued`: the theta function `Σ_{u} e^{πiτ (¼ u · u)}` of the glued lattice is `ThetaLeech` at every point
  of the upper half plane (`RH.GolayTheta.thetaSeries_leech`).
-/

set_option autoImplicit false

namespace RH.LeechIsometry

open Matrix RH.D16Rung RH.AbsoluteShtuka RH.OpenAIERH.Tensor RH.CodeLadder RH.Turyn RH.InversionPath RH.LeechLattice RH.PlaneJoins
open UpperHalfPlane
open RH.TwoSheets (golayShell)
open SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify (thetaSeriesUHP thetaSeries thetaTerm)

/-! ## 1. The shells in `ℚ²⁴` -/

/-- **Every shell of three `E8`s glued has as many vectors as the coefficient of the Leech theta series.** -/
theorem gluedQ_shell (m : ℕ) : (rL (gluedQ KB) m : ℂ) = (qExpansion 1 RH.LeechLock.ThetaLeech).coeff m := by
  rw [rL_eq_of_isIsom gluedQ_isIsom, RH.GolayTheta.leechQ_coeff]

/-- The same for the fivefold turn. -/
theorem gluedQ_five_shell (m : ℕ) : (rL (gluedQ KF) m : ℂ) = (qExpansion 1 RH.LeechLock.ThetaLeech).coeff m := by
  rw [rL_eq_of_isIsom gluedQ_five_isIsom, RH.GolayTheta.leechQ_coeff]

/-! ## 2. The shells of the integer lattices -/

theorem glueQ_injective : Function.Injective glueQ := by
  intro u u' h
  have h1 := halfDot_glueQ (u - u') (u - u')
  rw [map_sub, h, sub_self, map_zero] at h1
  have h2 : (((u - u') ⬝ᵥ (u - u') : ℤ) : ℚ) = 0 := by linarith
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 (by exact_mod_cast h2))

/-- The shells of a glued lattice in integer coordinates: `u · u = 8m`. -/
theorem rL_gluedQ (K : Matrix (Fin 8) (Fin 8) ℤ) (m : ℕ) :
    rL (gluedQ K) m = {u : Fin 24 → ℤ | u ∈ glued K ∧ u ⬝ᵥ u = 8 * (m : ℤ)}.ncard := by
  rw [rL, ← Set.ncard_image_of_injective _ glueQ_injective]
  congr 1
  ext q
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, h⟩
    refine ⟨u, ⟨hu, ?_⟩, rfl⟩
    rw [halfDot_glueQ] at h
    have h' : ((u ⬝ᵥ u : ℤ) : ℚ) = ((8 * (m : ℤ) : ℤ) : ℚ) := by push_cast at h ⊢; linarith
    exact_mod_cast h'
  · rintro ⟨u, ⟨hu, h⟩, rfl⟩
    refine ⟨⟨u, hu, rfl⟩, ?_⟩
    rw [halfDot_glueQ, h]
    push_cast
    ring

/-- **The shells of `leechT`**: the number of `u` in the lattice of three `E8`s glued with `¼ u · u = 2m` is the `m`-th
coefficient of `ThetaLeech`. -/
theorem leechT_shell (m : ℕ) :
    ({u : Fin 24 → ℤ | u ∈ leechT ∧ u ⬝ᵥ u = 8 * (m : ℤ)}.ncard : ℂ) =
      (qExpansion 1 RH.LeechLock.ThetaLeech).coeff m := by
  rw [← gluedQ_shell, rL_gluedQ]
  rfl

/-- The same for the lattice glued by the fivefold turn. -/
theorem glued_shell (m : ℕ) :
    ({u : Fin 24 → ℤ | u ∈ glued KF ∧ u ⬝ᵥ u = 8 * (m : ℤ)}.ncard : ℂ) =
      (qExpansion 1 RH.LeechLock.ThetaLeech).coeff m := by
  rw [← gluedQ_five_shell, rL_gluedQ]

/-- **The shells of three `E8`s glued are the shells of the Golay sheet pair.** -/
theorem leechT_shell_golay (m : ℕ) :
    {u : Fin 24 → ℤ | u ∈ leechT ∧ u ⬝ᵥ u = 8 * (m : ℤ)}.ncard = golayShell m := by
  rw [RH.GolayTheta.golayShell_eq_rL, ← rL_eq_of_isIsom gluedQ_isIsom, rL_gluedQ]
  rfl

/-- `r(m) = (65520/691)(σ₁₁(m) − τ(m))` for the shells of three `E8`s glued. -/
theorem leechT_shell_sigma {m : ℕ} (hm : m ≠ 0) :
    ({u : Fin 24 → ℤ | u ∈ leechT ∧ u ⬝ᵥ u = 8 * (m : ℤ)}.ncard : ℂ) =
      65520 / 691 * ((ArithmeticFunction.sigma 11 m : ℂ) - RH.LeechLock.tau m) := by
  rw [leechT_shell_golay, RH.GolayTheta.golayShell_sigma hm]

/-- The shells `¼ u · u = 6` and `¼ u · u = 8`. -/
theorem leechT_shell_three_four :
    {u : Fin 24 → ℤ | u ∈ leechT ∧ u ⬝ᵥ u = 24}.ncard = 16773120 ∧
      {u : Fin 24 → ℤ | u ∈ leechT ∧ u ⬝ᵥ u = 32}.ncard = 398034000 :=
  ⟨(leechT_shell_golay 3).trans RH.GolayTheta.golayShell_three_four.1,
    (leechT_shell_golay 4).trans RH.GolayTheta.golayShell_three_four.2⟩

/-- **The shortest vectors**: the 196560 vectors of `leechT` with `¼ u · u = 4` are the `q²` coefficient of `ThetaLeech`. -/
theorem leechT_min_eq_theta_coeff :
    ({u : Fin 24 → ℤ | u ∈ leechT ∧ u ⬝ᵥ u = 16}.ncard : ℂ) = (qExpansion 1 RH.LeechLock.ThetaLeech).coeff 2 ∧
      {u : Fin 24 → ℤ | u ∈ leechT ∧ u ⬝ᵥ u = 16}.ncard = 196560 := by
  refine ⟨?_, leechT_min_ncard⟩
  rw [leechT_min_ncard, ← leechMin_ncard, RH.PackingJoins.leechMin_ncard_eq_theta_coeff]

/-! ## 3. The theta function -/

/-- If `carry ε f` maps `L` onto `√8 Λ`, the theta function of `L` for the form `¼ u · u'` is `ThetaLeech`. -/
theorem theta_carry {L : AddSubgroup (Fin 24 → ℤ)} {ε : Fin 24 → ℤ} {f : Equiv.Perm (Fin 24)}
    (hε : ∀ i, ε i * ε i = 1)
    (h : (∀ u, carry ε f u ∈ leechInt ↔ u ∈ L) ∧ ∀ x ∈ leechInt, ∃ u ∈ L, carry ε f u = x) (τ : UpperHalfPlane) :
    ∑' u : L, Complex.exp (Real.pi * Complex.I * τ * ((((u : Fin 24 → ℤ) ⬝ᵥ (u : Fin 24 → ℤ) : ℤ) : ℂ) / 4)) =
      RH.LeechLock.ThetaLeech τ := by
  let e : L ≃ Λ := Equiv.ofBijective
    (fun u => ⟨leechVec (carry ε f u), (mem_Λ_iff _).2 ⟨_, (h.1 u).2 u.2, rfl⟩⟩)
    ⟨fun _ _ hu => Subtype.ext (carry_injective hε f (leechVec_injective (congrArg Subtype.val hu))), fun v => by
      obtain ⟨x, hx, hv⟩ := (mem_Λ_iff v).1 v.2
      obtain ⟨u, hu, rfl⟩ := h.2 x hx
      exact ⟨⟨u, hu⟩, Subtype.ext hv.symm⟩⟩
  have h1 : thetaSeriesUHP Λ τ = ∑' v : Λ, thetaTerm Λ τ v := rfl
  rw [← RH.GolayTheta.thetaSeries_leech, h1, ← e.tsum_eq]
  refine tsum_congr fun u => ?_
  have h2 : ‖((e u : Λ) : EuclideanSpace ℝ (Fin 24))‖ ^ 2 = (((u : Fin 24 → ℤ) ⬝ᵥ (u : Fin 24 → ℤ) : ℤ) : ℝ) / 4 := by
    show ‖leechVec (carry ε f u)‖ ^ 2 = _
    rw [norm_sq_leechVec, carry_dot hε]
    push_cast
    ring
  rw [thetaTerm, h2]
  congr 1
  push_cast
  ring

/-- **The theta function of three `E8`s glued is the Leech theta series**: `Σ_{u ∈ leechT} e^{πiτ (¼ u · u)} = ThetaLeech(τ)`. -/
theorem theta_leechT (τ : UpperHalfPlane) :
    ∑' u : leechT, Complex.exp (Real.pi * Complex.I * τ * ((((u : Fin 24 → ℤ) ⬝ᵥ (u : Fin 24 → ℤ) : ℤ) : ℂ) / 4)) =
      RH.LeechLock.ThetaLeech τ := theta_carry signT_sq turyn_onto τ

/-- The same for the lattice glued by the fivefold turn. -/
theorem theta_glued (τ : UpperHalfPlane) :
    ∑' u : glued KF, Complex.exp (Real.pi * Complex.I * τ * ((((u : Fin 24 → ℤ) ⬝ᵥ (u : Fin 24 → ℤ) : ℤ) : ℂ) / 4)) =
      RH.LeechLock.ThetaLeech τ := theta_carry signF_sq five_onto τ

end RH.LeechIsometry

#print axioms RH.LeechIsometry.gluedQ_shell
#print axioms RH.LeechIsometry.gluedQ_five_shell
#print axioms RH.LeechIsometry.leechT_shell
#print axioms RH.LeechIsometry.glued_shell
#print axioms RH.LeechIsometry.leechT_shell_golay
#print axioms RH.LeechIsometry.leechT_shell_sigma
#print axioms RH.LeechIsometry.leechT_shell_three_four
#print axioms RH.LeechIsometry.leechT_min_eq_theta_coeff
#print axioms RH.LeechIsometry.theta_carry
#print axioms RH.LeechIsometry.theta_leechT
#print axioms RH.LeechIsometry.theta_glued
