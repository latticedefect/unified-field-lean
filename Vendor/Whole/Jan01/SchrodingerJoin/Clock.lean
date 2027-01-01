import Vendor.Whole.Jan01.SchrodingerJoin.Box
import Vendor.Whole.Jan01.FrontPage.World

/-!
# The clock of a world is Schrödinger's equation, and a hopping particle is a world

**In plain words.** The front page defines a world as levels, energies and a clock. A state in it moves by Schrödinger's equation: `i` times the rate of each amplitude is its energy times the amplitude (`world_schrodinger`). And the particle that hops on our lattice in any fixed potential is such a world
(`hopWorld`, `hop_world`): its clock is the hopping. So all the laws of a world hold for it, and hold for every `n`.

* **`world_schrodinger`**: in every world. An observable moves with the clock `U(t)`, as in `World.later`; a state moves with `U(−t)`.
* **`hopWorld`**, **`hop_world`**: the world of the hopping particle, and that its states obey `i ∂_t u = H u` with the energy `en` of `Box.lean`.
* `hop_returns`: so nothing in the box settles: each mean comes back, by `RH.FrontPage.every_world`.

**What it is not.** The world is for one `n`. In all of space the free particle has a continuum of energies and is not a world in this sense: there it spreads and does not come back.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SchrodingerJoin

open RH.FrontPage RH.ThermalFlow RH.CascadeScout

open scoped InnerProductSpace

/-- **A state moves by Schrödinger's equation, in every world.** -/
theorem world_schrodinger (W : World) (x : W.Space) (i : W.Level) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ⟪W.level i, W.clock (-t) x⟫_ℂ) (-Complex.I * (W.energy i * ⟪W.level i, W.clock (-t) x⟫_ℂ)) t := by
  have h : ∀ t : ℝ, ⟪W.level i, W.clock (-t) x⟫_ℂ = Complex.exp (-Complex.I * W.energy i * t) * ⟪W.level i, x⟫_ℂ := fun t => by
    have h1 : W.clock t (W.clock (-t) x) = x := by
      rw [← W.turns.add, add_neg_cancel]
      have := W.turns.add 0 0 x; rw [add_zero] at this; exact ((W.clock 0).injective this).symm
    rw [← LinearIsometryEquiv.inner_map_map (W.clock t), h1, W.turns, inner_smul_left, ← Complex.exp_conj]
    congr 2; simp; ring
  simp only [h]
  have l : HasDerivAt (fun t : ℝ => -Complex.I * W.energy i * (t : ℂ)) (-Complex.I * W.energy i) t := by simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (-Complex.I * (W.energy i : ℂ))
  exact (l.cexp.mul_const _).congr_deriv (by ring)

/-! ## The hopping particle -/

variable {n : ℕ} [NeZero n] (m a : ℝ) (V : Site n → ℝ)

/-- The states of the box. -/
abbrev Box (n : ℕ) := EuclideanSpace ℂ (Site n)

/-- The energy, on the states of the box. -/
def hopEn : Box n →ₗ[ℂ] Box n where
  toFun u := WithLp.toLp 2 fun x => en m a V (fun y => u y) x
  map_add' u w := by ext x; simp only [en, PiLp.add_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
  map_smul' c u := by ext x; simp only [en, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

theorem hopEn_apply (u : Box n) (x : Site n) : hopEn m a V u x = en m a V (fun y => u y) x := rfl

theorem hopEn_symm : (hopEn m a V).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_inner_map_self_real]
  intro u
  have h := en_real m a V fun y => u y
  have e : ⟪hopEn m a V u, u⟫_ℂ = starRingEnd ℂ (∑ x, star (u x) * en m a V (fun y => u y) x) := by
    rw [PiLp.inner_apply, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hopEn_apply, RCLike.inner_apply, map_mul, Complex.star_def, Complex.conj_conj]
  rw [e, Complex.conj_conj]
  exact (Complex.conj_eq_iff_im.2 h).symm

/-- **The hopping particle as a world**: its levels are those of its energy. -/
def hopWorld : World.{0, 0} where
  Level := Fin (Module.finrank ℂ (Box n))
  Space := Box n
  some := ⟨⟨0, Module.finrank_pos⟩⟩
  level := ((hopEn_symm m a V).eigenvectorBasis rfl).toHilbertBasis
  energy := (hopEn_symm m a V).eigenvalues rfl
  clock := (exists_clock _ _).choose
  turns := (exists_clock _ _).choose_spec

/-- A state of the box after the time `t`, by the clock of the world. -/
def run (t : ℝ) (u : Box n) : Box n := (hopWorld m a V).clock (-t) u

/-- **Its clock is the hopping.** -/
theorem hop_world (u : Box n) (x : Site n) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (run m a V t u) x) (-Complex.I * en m a V (fun y => (run m a V t u) y) x) t := by
  have hE : ∀ i, hopEn m a V ((hopEn_symm m a V).eigenvectorBasis rfl i) = (((hopEn_symm m a V).eigenvalues rfl i : ℝ) : ℂ) • (hopEn_symm m a V).eigenvectorBasis rfl i := (hopEn_symm m a V).apply_eigenvectorBasis rfl
  have lev : ∀ i, ((hopWorld m a V).level i : Box n) = (hopEn_symm m a V).eigenvectorBasis rfl i := fun i => by
    show (((hopEn_symm m a V).eigenvectorBasis rfl).toHilbertBasis i : Box n) = _
    rw [OrthonormalBasis.coe_toHilbertBasis]
  have ex : ∀ w : Box n, w = ∑ i, ⟪((hopEn_symm m a V).eigenvectorBasis rfl) i, w⟫_ℂ • (hopEn_symm m a V).eigenvectorBasis rfl i := fun w => (((hopEn_symm m a V).eigenvectorBasis rfl).sum_repr' w).symm
  have d := fun i => world_schrodinger (hopWorld m a V) u i t
  simp only [lev] at d
  have d2 := HasDerivAt.fun_sum fun (i : Fin (Module.finrank ℂ (Box n))) (_ : i ∈ Finset.univ) => (d i).smul_const ((hopEn_symm m a V).eigenvectorBasis rfl i x)
  have e1 : (fun t : ℝ => (run m a V t u) x) = fun t : ℝ => ∑ i, ⟪((hopEn_symm m a V).eigenvectorBasis rfl) i, (run m a V t u)⟫_ℂ • (hopEn_symm m a V).eigenvectorBasis rfl i x := by
    funext t
    conv_lhs => rw [ex (run m a V t u)]
    simp
  rw [e1]
  have key : hopEn m a V (run m a V t u) x = ∑ i, ((((hopEn_symm m a V).eigenvalues rfl i : ℝ) : ℂ) * ⟪((hopEn_symm m a V).eigenvectorBasis rfl) i, run m a V t u⟫_ℂ) * (hopEn_symm m a V).eigenvectorBasis rfl i x := by
    have h : hopEn m a V (run m a V t u) x = hopEn m a V (∑ i, ⟪((hopEn_symm m a V).eigenvectorBasis rfl) i, run m a V t u⟫_ℂ • (hopEn_symm m a V).eigenvectorBasis rfl i) x := congrArg (fun w : Box n => hopEn m a V w x) (ex (run m a V t u))
    rw [h, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hE, smul_smul, PiLp.smul_apply, smul_eq_mul]; ring
  refine d2.congr_deriv ?_
  show _ = -Complex.I * hopEn m a V (run m a V t u) x
  rw [key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show -Complex.I * ((((hopEn_symm m a V).eigenvalues rfl i : ℝ) : ℂ) * ⟪((hopEn_symm m a V).eigenvectorBasis rfl) i, run m a V t u⟫_ℂ) * (hopEn_symm m a V).eigenvectorBasis rfl i x = _
  ring

/-- **Nothing in the box settles**: every mean of every state comes back, as near as you like and as late as you like. -/
theorem hop_returns (φ : (hopWorld m a V).State) (b c : (hopWorld m a V).Observable) : Returns fun t => φ.mean (b * (hopWorld m a V).later t c) := (every_world _).returns φ b c

end RH.SchrodingerJoin

#print axioms RH.SchrodingerJoin.world_schrodinger
#print axioms RH.SchrodingerJoin.hop_world
#print axioms RH.SchrodingerJoin.hop_returns
