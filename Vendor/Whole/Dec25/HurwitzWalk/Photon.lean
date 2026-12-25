import Vendor.Whole.Dec25.HurwitzWalk.Shapes
import Vendor.Nov22.HeckeTouch

/-!
# The Hurwitz walk, W4: the photon at spin 0, cusp forms at every spin `n ≥ 1`

**Used by name.** `RH.HeckeTouch.photon_eigen_vendored`, `RH.HeckeTouch.photon_at_touch`,
`RH.HeckeTouch.photon_imaginary_angle` (`Vendor/Nov22/HeckeTouch.lean`: on a half-step family the photon has Hecke value
`q + 1 = 2√q cosh(touch (q + 1))`); `YangMills.oneClass`, `YangMills.HalfStepFamily`, `HalfStepFamily.Ramanujan`
(`Definitions/Def_U64_LatticeClasses.lean`); `RH.HeckeHoles.photon_hole`; `RH.PhotonRenorm.heckePoly`;
`RH.EichlerTheta.eichler_theta_weight_two_jacobi` (`Vendor/Whole/Dec25/EichlerTheta/ThetaForm.lean`: the Hurwitz theta
series of weight 2 on `Γ₀(2)`, coefficients `24 Fo m`); `RH.DLadder.Four.card_S_eq_vendored`, `card_S_prime'`. From this
folder: `eigenval_of_invDim_eq_one`, `RamanujanAtTwo`, `rpow_eq_sqrt_pow`, `eichler_link_bounded`.

**Here (new).**
* `heckeTr_zero`: at spin 0 the character sum counts, `heckeTr 0 m = #S(m)`; `heckeTr_zero_prime`: `24(p + 1)`.
* **`eigenval_zero`**: on the one-dimensional spin-0 space the walk's eigenvalue is `#S(m)/24 = Fo m`; at an odd prime
  `p + 1`, the photon of `HeckeTouch` (`photon_eq_eigenval_zero`: the value of `oneClass p`'s photon).
* **`spin_zero_theta`**: the spin-0 eigenvalues are the coefficients (over 24) of the Hurwitz theta series of weight 2
  (`eichler_theta_weight_two_jacobi`): the Eisenstein row.
* **`not_ramanujanAtTwo_zero`**: the photon breaks the bound: `p + 1 > 2√p`; its local factor has the zero `s = 0`, off
  the line (`photon_local_zero`); its hole has the two real horizons `p/2`, `1/2` (`photon_two_horizons`).
* **`oneClass_ramanujan`**: ym_gap's `HalfStepFamily.Ramanujan` for the Hurwitz order's one class is vacuous (the only
  mass-zero observable is `0`): the classes carry no information and the content is in the spins.
* **`hurwitz_walk_photon_and_cusp`**: the one theorem: at every odd prime the Hurwitz walk is the photon at spin 0 (value
  `p + 1 = 2√p cosh(touch)`, off Ramanujan), and at every spin `n ≥ 1` its invariant eigenvalues are the coefficients of
  `invDim n` normalized cusp eigenforms of weight `n + 2` on `Γ₀(2)` within Hecke's trivial bound.

**On a family in ym_gap's sense.** A `HalfStepFamily` is indexed by classes with natural counts and a ward
`∑_j count i j = q + 1`. The Hurwitz order has one class (`oneClass p`, count `p + 1`); the walk does not move between
spins (each `ρ n` is its own representation), so there is no family over spins with natural counts. The spin-`n/2` walk is
the Brandt matrix of the one class with coefficients in `Sym^n` (a `(n+1) × (n+1)` matrix, not a count); its Ramanujan
statement is `RamanujanAtTwo n p`, not `HalfStepFamily.Ramanujan`.

The instances: Part A's import brings grh-compact's `Classical.decEq` instance; it is erased here and the computable
equality of `Fin n` put back, as Part A does.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.HurwitzWalk

open RH.EichlerHurwitz RH.EichlerLink RH.DLadder.Four Finset CongruenceSubgroup UpperHalfPlane ModularFormClass

/-! ## Spin 0 -/

/-- **At spin 0 the character sum counts**: `heckeTr 0 m = #S(m)`. -/
theorem heckeTr_zero (m : ℕ) : heckeTr 0 m = (S m).card := by
  simp [heckeTr, RH.LefschetzTau.symTrace]

theorem heckeTr_zero_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : heckeTr 0 p = 24 * ((p : ℤ) + 1) := by
  rw [heckeTr_zero, card_S_prime' hp hp2]; push_cast; ring

theorem invDim_zero : invDim 0 = 1 := by decide

/-- Every vector of the one-dimensional spin-0 space is invariant. -/
theorem eigenval_zero_one (a : Idx 0) : eigenval 0 a 1 = 1 := by
  have hc := card_invariant 0
  rw [invDim_zero] at hc
  have hu : Fintype.card (Idx 0) = 1 := by
    rw [Fintype.card_fin]; exact finrank_euclideanSpace_fin
  have he : (univ.filter fun a : Idx 0 => eigenval 0 a 1 = 1) = univ :=
    Finset.eq_univ_of_card _ (hc.trans hu.symm)
  have : a ∈ (univ.filter fun a : Idx 0 => eigenval 0 a 1 = 1) := by rw [he]; exact Finset.mem_univ a
  exact (Finset.mem_filter.mp this).2

/-- **The spin-0 eigenvalue is `#S(m)/24`.** -/
theorem eigenval_zero (a : Idx 0) (m : ℕ) : eigenval 0 a m = ((S m).card : ℂ) / 24 := by
  rw [eigenval_of_invDim_eq_one invDim_zero a (eigenval_zero_one a), heckeTr_zero]; push_cast; rfl

/-- **At an odd prime the spin-0 eigenvalue is `p + 1`.** -/
theorem eigenval_zero_prime (a : Idx 0) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : eigenval 0 a p = (p : ℂ) + 1 := by
  rw [eigenval_zero, card_S_prime' hp hp2]; push_cast; ring

/-- **It is the photon of the one-class family**: the photon value of `oneClass p` (`photon_eigen_vendored`) is the
spin-0 eigenvalue. -/
theorem photon_eq_eigenval_zero (a : Idx 0) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (((∑ j, ((YangMills.oneClass p).count () j : ℝ) * 1 : ℝ)) : ℂ) = eigenval 0 a p := by
  rw [RH.HeckeTouch.photon_eigen_vendored (YangMills.oneClass p) (), eigenval_zero_prime a hp hp2]
  push_cast; rfl

/-- **The spin-0 eigenvalues are the Eisenstein row**: the Hurwitz theta series of weight 2 on `Γ₀(2)`
(`eichler_theta_weight_two_jacobi`) has `q^m` coefficient `24 λ(m)` for `m ≥ 1`, `λ(m) = Fo m` the spin-0 eigenvalue. -/
theorem spin_zero_theta (a : Idx 0) :
    ∃ f : ModularForm (Gamma0 2) 2, (qExpansion 1 f).coeff 0 = 1 ∧
      ∀ m : ℕ, 0 < m → (qExpansion 1 f).coeff m = 24 * eigenval 0 a m ∧ eigenval 0 a m = (Fo m : ℂ) := by
  obtain ⟨f, h0, hf⟩ := RH.EichlerTheta.eichler_theta_weight_two_jacobi
  refine ⟨f, h0, fun m hm => ?_⟩
  have e : eigenval 0 a m = (Fo m : ℂ) := by
    rw [eigenval_zero, card_S_eq_vendored m hm]; push_cast; ring
  exact ⟨by rw [hf m hm, e], e⟩

/-- **The photon breaks the bound**: at a prime, `RamanujanAtTwo 0 p` fails, since `p + 1 > 2√p`. -/
theorem not_ramanujanAtTwo_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ RamanujanAtTwo 0 p := by
  intro h
  obtain ⟨a⟩ : Nonempty (Idx 0) := ⟨⟨0, by rw [finrank_euclideanSpace_fin]; norm_num⟩⟩
  have := h a (eigenval_zero_one a)
  rw [eigenval_zero_prime a hp hp2, rpow_eq_sqrt_pow, show ((p : ℂ) + 1) = (((p : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg _)
  have h1 : (1 : ℝ) < Real.sqrt p := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hp.one_lt)
  norm_num at this
  nlinarith

/-- **The photon at the touch**: `p + 1 = 2√p cosh(touch (p + 1))` (`RH.HeckeTouch.photon_at_touch` on `oneClass p`). -/
theorem eigenval_zero_at_touch (a : Idx 0) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    eigenval 0 a p = ((2 * Real.sqrt p * Real.cosh (RH.TouchStep.touch ((p : ℝ) + 1)) : ℝ) : ℂ) := by
  have h := RH.HeckeTouch.photon_at_touch (YangMills.oneClass p) hp.one_lt
  rw [eigenval_zero_prime a hp hp2]
  have h' : ((p : ℝ) + 1) = 2 * Real.sqrt p * Real.cosh (RH.TouchStep.touch ((p : ℝ) + 1)) := h
  rw [← h']; push_cast; rfl

/-- **The photon's local factor has the zero `s = 0`**, off the line: `1 − (p + 1) + p = 0`. -/
theorem photon_local_zero (p : ℕ) : RH.PhotonRenorm.heckePoly ((p : ℝ) + 1) p 0 = 0 ∧ (0 : ℂ).re ≠ 1 / 2 := by
  refine ⟨?_, by norm_num⟩
  simp only [RH.PhotonRenorm.heckePoly, neg_zero, Complex.cpow_zero]
  push_cast; ring

/-- **The photon's hole has two real horizons** `p/2` and `1/2` (`RH.HeckeHoles.photon_hole`), distinct for `p ≠ 1`. -/
theorem photon_two_horizons {p : ℕ} (hp : p.Prime) :
    RH.HeckeHoles.kerrDelta (((p : ℝ) + 1) / 4) (Real.sqrt p / 2) ((p : ℝ) / 2) = 0 ∧
      RH.HeckeHoles.kerrDelta (((p : ℝ) + 1) / 4) (Real.sqrt p / 2) (1 / 2) = 0 ∧ (p : ℝ) / 2 ≠ 1 / 2 := by
  obtain ⟨h1, h2, -⟩ := RH.HeckeHoles.photon_hole (q := (p : ℝ)) (Nat.cast_nonneg _)
  refine ⟨h1, h2, ?_⟩
  have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  intro h; linarith

/-! ## The one class -/

/-- **ym_gap's Ramanujan for the Hurwitz order's one class is vacuous**: the only mass-zero observable on one class is
`0`. -/
theorem oneClass_ramanujan (q : ℕ) : (YangMills.oneClass q).Ramanujan := by
  intro u hu
  have h0 : u () = 0 := by simpa [YangMills.oneClass] using hu
  simp [YangMills.oneClass, h0]

/-! ## The one theorem -/

/-- **The Hurwitz walk on `SU(2)` is the photon at spin 0 and cusp forms at every spin `n ≥ 1`.** At every odd prime
`p`: at spin 0 the walk's eigenvalue is `p + 1 = 2√p cosh(touch (p + 1))` (the photon of `HeckeTouch`, the Eisenstein row
of the weight-2 theta series), which breaks Ramanujan; and for every `n ≥ 1` there are `invDim n` normalized Hecke
eigenforms of weight `n + 2` on `Γ₀(2)` whose coefficients are the walk's eigenvalues on invariant eigenvectors, with
`heckeTr n m = 24 ∑ a(m)` and `‖a(p)‖ ≤ (p + 1) p^{n/2}`. -/
theorem hurwitz_walk_photon_and_cusp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (∀ a : Idx 0, eigenval 0 a p = (p : ℂ) + 1 ∧
      eigenval 0 a p = ((2 * Real.sqrt p * Real.cosh (RH.TouchStep.touch ((p : ℝ) + 1)) : ℝ) : ℂ)) ∧
    ¬ RamanujanAtTwo 0 p ∧
    ∀ n : ℕ, 1 ≤ n → ∃ g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2),
      (∀ i, IsNormalizedEigenformWt (n + 2) 2 (g i)) ∧
      (∀ i, ∃ a : Idx n, eigenval n a 1 = 1 ∧ ∀ m : ℕ, (qExpansion 1 (g i)).coeff m = eigenval n a m) ∧
      (∀ m : ℕ, (heckeTr n m : ℂ) = 24 * ∑ i, (qExpansion 1 (g i)).coeff m) ∧
      ∀ i, ‖(qExpansion 1 (g i)).coeff p‖ ≤ ((p : ℝ) + 1) * Real.sqrt p ^ n := by
  refine ⟨fun a => ⟨eigenval_zero_prime a hp hp2, eigenval_zero_at_touch a hp hp2⟩,
    not_ramanujanAtTwo_zero hp hp2, fun n hn => ?_⟩
  obtain ⟨g, h1, h2, h3, -, h5⟩ := eichler_link_bounded n hn
  exact ⟨g, h1, h2, h3, fun i => h5 i p hp hp2⟩

end RH.HurwitzWalk

#print axioms RH.HurwitzWalk.heckeTr_zero
#print axioms RH.HurwitzWalk.eigenval_zero
#print axioms RH.HurwitzWalk.eigenval_zero_prime
#print axioms RH.HurwitzWalk.photon_eq_eigenval_zero
#print axioms RH.HurwitzWalk.spin_zero_theta
#print axioms RH.HurwitzWalk.not_ramanujanAtTwo_zero
#print axioms RH.HurwitzWalk.eigenval_zero_at_touch
#print axioms RH.HurwitzWalk.photon_local_zero
#print axioms RH.HurwitzWalk.photon_two_horizons
#print axioms RH.HurwitzWalk.oneClass_ramanujan
#print axioms RH.HurwitzWalk.hurwitz_walk_photon_and_cusp
