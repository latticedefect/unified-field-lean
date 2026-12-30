import Vendor.Whole.Dec30.ThesisDirac.GoldenDirac
import Vendor.Whole.Dec30.ThesisDirac.FccDirac

/-!
# The hop with links: light and colour act on the columns

Tom, 2026-12-30: "Put U(3) links on the hop operator, so the electron meets light and colour". Fifth of six files.

**The thesis.** §10.4.4: an electron on a lattice with a phase on each link; the determinant of a colour link `U` in `U(3)` turns the golden axes from place to place, and the colour clock by `det U⁻¹`. And its audit of 2026-10-02
(`04_substrate/review_checks_2026-10-02/elser_fcc_star_slice_audit.md`, "Conditional first gauge vertex") puts a chosen phase on each hop of this same lattice, with the same `Σ vᵢvⱼ = 8δᵢⱼ`, and finds that at zero momentum the part linear in the field is `e αⱼ`.

**What the tree had**, used by name: the hop on the face-centred lattice (`FccDirac.lean`). On the hypercubic lattice in four dimensions it has a quark on links of determinant 1, with its gauge symmetry (`RH.QuarkPair.dirac`, `dirac_gauge`).

* `linkHop`: the hop where what comes from a neighbour is also multiplied by a link. The four Dirac components are rows, the components a link acts on are columns; any number of columns, any commutative group of sites. `linkHop_flat`: with all links `1` it
  is `hopOp` in each column.
* **`linkHop_gauge`**: turn the field at every site by its own unitary matrix, and the links with it, and the hop turns the same way.
* **`linkHop_symm`**: on finitely many sites, if the link back is the adjoint of the link there, `⟨φ, Hψ⟩ = ⟨Hφ, ψ⟩`: the energies are real.
* `carry_comm_iff`: two hops can be exchanged on every field exactly when the links round their parallelogram agree. `round_triangle`: three hops that close bring the field back turned by the product of their links.
* **`linkHop_hand`**: putting `γ⁵` before and after the hop changes the sign of the mass and of Wilson's term and nothing else, whatever the links. **`links_keep_hands`**: so with neither of them the hop keeps the hands apart.
* **`light_and_colour`**: a link of `U(3)` is a phase, a third of the angle of `det U`, times a link of determinant 1.
* `eLink`: the link `det U⁻¹`, one number, here given to the electron. `electron_blind`: links of determinant 1 leave it free. `electron_thrice`: a phase `θ` on all three colours turns it by `−3θ`. `neutral`: the determinant of three quarks times an electron
  does not see the link.
* **`clock_not_light`**: with the same Dirac matrices at every site, the clock's turn of the hands commutes with what the hop does to the spin only when it is `1` or `−1`. **`axes_return_iff`**: if the axes are turned along with the links, as the thesis does, they come back
  round a closed loop only when the loop's `det U` is `1` or `−1`.
* `energy_reverses_phase`, **`energy_exchanges_charge`**: if the plane is read as the plane of a phase, with `XZ` for `i`, then `Z` takes the phase `det U` to `det U⁻¹`: it exchanges the two signs of charge.

**What it teaches.** On the columns, light and colour pass a hand by, except through Wilson's term, which has the links in it; that part goes away as the lattice gets fine (`minimal_coupling`). For the plane the thesis turns by `det U` there are two readings. As the electron's two hands, its axes can be
carried from place to place, but round a loop with light in it they do not return, unless `det U = ±1`. As the plane of the electron's phase they do no harm, and then `Z` is no hand; it exchanges particle and antiparticle.

**Triviality check.** Gauge symmetry holds because the links act on the right and the spin on the left; it, `linkHop_symm` and `linkHop_hand` use of the 12 neighbours only that they come in opposite pairs. `light_and_colour` is a cube root. `neutral` is `det U · det U⁻¹ = 1`. All of it is classical lattice
field theory, in Lean for this lattice. `clock_not_light` is about Dirac's matrices and a turn, and `energy_reverses_phase` holds for every symmetric matrix without trace in place of `Z`: the golden plane enters both only by the thesis's reading.
**Put in:** that the electron's link is `det U⁻¹`. In the thesis that is the clock's law; its electron has a phase of its own. The charges that come out are `−1` for the electron and `+1/3` for every colour of quark. That is the anti-down's charge, or baryon less lepton number. It is neither of the
two charges of the quarks, `2/3` and `−1/3`.

What is not here: an energy of the links, so no light that moves; quantum mechanics of the links, where the number of hands is not kept (the anomaly); time as a lattice.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix RH.DiracTwistor RH.SpinSlip Thermo47 RH.MeasurementFrobenius

variable {X : Type*} [AddCommGroup X] {c : Type*} [Fintype c] [DecidableEq c]

/-! ## The hop with links -/

/-- **The hop with links.** A field has four Dirac components (rows) and the components `c` a link acts on (columns). `d v` is the way to the neighbour `v`. What comes from
there is turned by `step` in the rows and by the link in the columns. -/
def linkHop (d : ℤ × ℤ × ℤ → X) (a r m : ℝ) (U : X → ℤ × ℤ × ℤ → Matrix c c ℂ) (ψ : X → Matrix (Fin 4) c ℂ) (x : X) : Matrix (Fin 4) c ℂ :=
  ∑ v ∈ cuboct, step a r v * ψ (x + d v) * (U x v)ᵀ + ((m + 12 * (r / (8 * a)) : ℝ) : ℂ) • (gam 0 * ψ x)

/-- With every link `1` it is the free hop in each column. -/
theorem linkHop_flat (a r m : ℝ) (ψ : ℤ × ℤ × ℤ → Matrix (Fin 4) c ℂ) (x : ℤ × ℤ × ℤ) (s : Fin 4) (j : c) :
    linkHop (fun v => v) a r m (fun _ _ => 1) ψ x s j = hopOp a r m (fun y t => ψ y t j) x s := by
  simp only [linkHop, hopOp, Matrix.transpose_one, Matrix.mul_one, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  rfl

/-- The links after a change of frame `g` at every site. -/
def frame (d : ℤ × ℤ × ℤ → X) (g : X → Matrix c c ℂ) (U : X → ℤ × ℤ × ℤ → Matrix c c ℂ) : X → ℤ × ℤ × ℤ → Matrix c c ℂ :=
  fun x v => g x * U x v * (g (x + d v))ᴴ

/-- **Gauge symmetry**: turn the field at every site by its own `g x` and the links with it, and the hop turns by `g x`. -/
theorem linkHop_gauge (d : ℤ × ℤ × ℤ → X) (a r m : ℝ) (U : X → ℤ × ℤ × ℤ → Matrix c c ℂ) {g : X → Matrix c c ℂ} (hg : ∀ x, (g x)ᴴ * g x = 1)
    (ψ : X → Matrix (Fin 4) c ℂ) (x : X) : linkHop d a r m (frame d g U) (fun y => ψ y * (g y)ᵀ) x = linkHop d a r m U ψ x * (g x)ᵀ := by
  have h : ∀ v, step a r v * (ψ (x + d v) * (g (x + d v))ᵀ) * (frame d g U x v)ᵀ = step a r v * ψ (x + d v) * (U x v)ᵀ * (g x)ᵀ := fun v => by
    have e : (g (x + d v))ᵀ * ((g (x + d v))ᴴ)ᵀ = 1 := by rw [← Matrix.transpose_mul, hg, Matrix.transpose_one]
    simp only [frame, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (g (x + d v))ᵀ, e, Matrix.one_mul]
  simp only [linkHop, h, Matrix.add_mul, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_assoc]

/-! ## The energy is real -/

theorem gam_time_herm : (gam 0)ᴴ = gam 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gam, Matrix.conjTranspose_apply]

/-- `γ⁰γᵏ` is the hand times the spin, with a minus sign. -/
theorem alpha_eq (k : Fin 3) : gam 0 * gam k.succ = -tens (toC sz) (sig k) := by
  have h : sx * (sz * sx) = -sz := by ext i j; fin_cases i <;> fin_cases j <;> simp [sx, sz]
  rw [gam_zero, gam_succ, tens_mul, one_mul, ← toC_mul, h]; ext i j; simp [tens]

theorem sig_herm (k : Fin 3) : (sig k)ᴴ = sig k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [sig, Matrix.conjTranspose_apply]

theorem tens_adjoint (P Q : Matrix (Fin 2) (Fin 2) ℂ) : (tens P Q)ᴴ = tens Pᴴ Qᴴ := by
  rw [tens, tens, Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker]

theorem alpha_herm (k : Fin 3) : (gam 0 * gam k.succ)ᴴ = gam 0 * gam k.succ := by
  have h : (toC sz)ᴴ = toC sz := by ext i j; fin_cases i <;> fin_cases j <;> simp [sz, Matrix.conjTranspose_apply]
  rw [alpha_eq, Matrix.conjTranspose_neg, tens_adjoint, h, sig_herm]

theorem step_adjoint (a r : ℝ) (v : ℤ × ℤ × ℤ) : (step a r v)ᴴ = step a r (-v) := by
  have h0 := alpha_herm 0; have h1 := alpha_herm 1; have h2 := alpha_herm 2
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl] at h0 h1 h2
  simp only [step, mul_add, mul_smul_comm, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, h0, h1, h2, gam_time_herm]
  simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, star_div₀, star_neg, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal, map_ofNat, map_intCast]
  module

/-- `⟨φ, ψ⟩` over all sites and components. -/
def ip [Fintype X] (φ ψ : X → Matrix (Fin 4) c ℂ) : ℂ := ∑ x, ((φ x)ᴴ * ψ x).trace

/-- **The energy is real**: on finitely many sites, if the link back is the adjoint of the link there (for unitary links, the inverse), the hop is symmetric. -/
theorem linkHop_symm [Fintype X] {d : ℤ × ℤ × ℤ → X} (hd : ∀ v, d (-v) = -d v) (a r m : ℝ) {U : X → ℤ × ℤ × ℤ → Matrix c c ℂ}
    (hU : ∀ x, ∀ v ∈ cuboct, U (x + d v) (-v) = (U x v)ᴴ) (φ ψ : X → Matrix (Fin 4) c ℂ) :
    ip φ (linkHop d a r m U ψ) = ip (linkHop d a r m U φ) ψ := by
  have hneg : ∀ v ∈ cuboct, -v ∈ cuboct := by decide +kernel
  have key : ∑ x, ∑ v ∈ cuboct, ((φ x)ᴴ * (step a r v * ψ (x + d v) * (U x v)ᵀ)).trace = ∑ x, ∑ v ∈ cuboct, ((step a r v * φ (x + d v) * (U x v)ᵀ)ᴴ * ψ x).trace := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := cuboct)]
    refine Finset.sum_nbij' (fun v => -v) (fun v => -v) hneg hneg (by simp) (by simp) fun v hv => ?_
    refine Fintype.sum_equiv (Equiv.addRight (d v)) _ _ fun x => ?_
    have h1 : U (x + d v) (-v) = (U x v)ᴴ := hU x v hv
    simp only [Equiv.coe_addRight, h1, hd, add_neg_cancel_right, Matrix.conjTranspose_mul, step_adjoint, neg_neg]
    rw [show (((U x v)ᴴ)ᵀ)ᴴ = (U x v)ᵀ by ext i j; simp [Matrix.conjTranspose_apply], Matrix.mul_assoc (U x v)ᵀ, Matrix.trace_mul_comm (U x v)ᵀ]
    simp only [Matrix.mul_assoc]
  have hm : ∀ x, ((φ x)ᴴ * (((m + 12 * (r / (8 * a)) : ℝ) : ℂ) • (gam 0 * ψ x))).trace = ((((m + 12 * (r / (8 * a)) : ℝ) : ℂ) • (gam 0 * φ x))ᴴ * ψ x).trace := fun x => by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, gam_time_herm, Complex.star_def, Complex.conj_ofReal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  simp only [ip, linkHop, Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_add, Matrix.trace_add, Finset.sum_add_distrib, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.conjTranspose_sum, Matrix.trace_sum, key, hm]

/-! ## What a loop does -/

/-- One hop carried by its link, without the spin. -/
def carry (d : ℤ × ℤ × ℤ → X) (U : X → ℤ × ℤ × ℤ → Matrix c c ℂ) (v : ℤ × ℤ × ℤ) (ψ : X → Matrix (Fin 4) c ℂ) (x : X) : Matrix (Fin 4) c ℂ := ψ (x + d v) * (U x v)ᵀ

/-- **Two hops can be exchanged on every field exactly when the links round the parallelogram agree.** -/
theorem carry_comm_iff (d : ℤ × ℤ × ℤ → X) (U : X → ℤ × ℤ × ℤ → Matrix c c ℂ) (v w : ℤ × ℤ × ℤ) (x : X) :
    (∀ ψ, carry d U v (carry d U w ψ) x = carry d U w (carry d U v ψ) x) ↔ U x v * U (x + d v) w = U x w * U (x + d w) v := by
  have e : ∀ v w ψ, carry d U v (carry d U w ψ) x = ψ (x + (d v + d w)) * (U x v * U (x + d v) w)ᵀ := fun v w ψ => by
    simp only [carry, Matrix.transpose_mul, Matrix.mul_assoc, add_assoc]
  constructor
  · intro h
    have h1 : ∀ i j, (U x v * U (x + d v) w) j i = (U x w * U (x + d w) v) j i := fun i j => by
      have h2 := h fun _ => Matrix.of fun _ l => if l = i then 1 else 0
      rw [e, e] at h2
      simpa [Matrix.mul_apply, mul_comm] using congrFun (congrFun h2 0) j
    ext j i; exact h1 i j
  · intro h ψ
    rw [e, e, h, add_comm (d w)]

/-- **Round a triangle**: three hops that close bring the field back turned by the product of their links. The shortest loops of this lattice are triangles. -/
theorem round_triangle (d : ℤ × ℤ × ℤ → X) (U : X → ℤ × ℤ × ℤ → Matrix c c ℂ) {u v w : ℤ × ℤ × ℤ} (h : d u + d v + d w = 0) (ψ : X → Matrix (Fin 4) c ℂ) (x : X) :
    carry d U u (carry d U v (carry d U w ψ)) x = ψ x * (U x u * U (x + d u) v * U (x + d u + d v) w)ᵀ := by
  have e : x + d u + d v + d w = x := by rw [add_assoc, add_assoc, ← add_assoc (d u), h, add_zero]
  simp only [carry, e, Matrix.transpose_mul, Matrix.mul_assoc]

/-! ## Links on the columns and the hands -/

theorem g5_sq : g5 * g5 = 1 := by simp [g5, RH.QuarkPair.hand_sq]

theorem g5_time : g5 * gam 0 = -(gam 0 * g5) := by
  have h : toC sz * toC sx = (-1 : ℂ) • (toC sx * toC sz) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sx, sz, Matrix.mul_apply, Fin.sum_univ_two]
  rw [g5_eq, gam_zero, tens_mul, tens_mul, h, tens_smul, neg_one_smul]

theorem g5_space (k : Fin 3) : g5 * (gam 0 * gam k.succ) = gam 0 * gam k.succ * g5 := by
  rw [alpha_eq, g5_eq, mul_neg, neg_mul, tens_mul, tens_mul, one_mul, mul_one]

theorem g5_step (a r : ℝ) (v : ℤ × ℤ × ℤ) : g5 * step a r v * g5 = step a (-r) v := by
  have h0 := g5_space 0; have h1 := g5_space 1; have h2 := g5_space 2
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl] at h0 h1 h2
  simp only [step, mul_add, mul_smul_comm, mul_sub, sub_mul, add_mul, smul_mul_assoc, h0, h1, h2, g5_time, neg_mul, Matrix.mul_assoc _ g5 g5, g5_sq, mul_one]
  push_cast
  module

/-- **Exchanging the sign of one hand changes the sign of the mass and of Wilson's term, and of nothing else**, whatever the links. -/
theorem linkHop_hand (d : ℤ × ℤ × ℤ → X) (a r m : ℝ) (U : X → ℤ × ℤ × ℤ → Matrix c c ℂ) (ψ : X → Matrix (Fin 4) c ℂ) (x : X) :
    g5 * linkHop d a r m U (fun y => g5 * ψ y) x = linkHop d a (-r) (-m) U ψ x := by
  have h1 : ∀ v, g5 * (step a r v * (g5 * ψ (x + d v)) * (U x v)ᵀ) = step a (-r) v * ψ (x + d v) * (U x v)ᵀ := fun v => by
    rw [← g5_step]; simp only [Matrix.mul_assoc]
  have h2 : g5 * (gam 0 * (g5 * ψ x)) = -(gam 0 * ψ x) := by
    rw [← Matrix.mul_assoc, g5_time, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g5 g5, g5_sq, Matrix.one_mul]
  rw [linkHop, linkHop, Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul, h2]
  simp only [h1]
  congr 1
  rw [smul_neg, ← neg_smul]; congr 1; push_cast; ring

/-- **Without mass and Wilson's term light and colour keep the hands apart**, whatever the links. -/
theorem links_keep_hands (d : ℤ × ℤ × ℤ → X) (a : ℝ) (U : X → ℤ × ℤ × ℤ → Matrix c c ℂ) (ψ : X → Matrix (Fin 4) c ℂ) (x : X) :
    linkHop d a 0 0 U (fun y => g5 * ψ y) x = g5 * linkHop d a 0 0 U ψ x := by
  have h := linkHop_hand d a 0 0 U ψ x
  rw [neg_zero] at h
  rw [← h, ← Matrix.mul_assoc, g5_sq, Matrix.one_mul]

/-! ## Light and colour in one link -/

/-- **A link of `U(3)` is light times colour**: a phase and a link of determinant 1. The phase is a third of the angle of `det U`. -/
theorem light_and_colour (U : Matrix.unitaryGroup (Fin 3) ℂ) : ∃ S : Matrix.unitaryGroup (Fin 3) ℂ, (S : Matrix (Fin 3) (Fin 3) ℂ).det = 1 ∧
    (U : Matrix (Fin 3) (Fin 3) ℂ) = Complex.exp ((Complex.arg (U : Matrix (Fin 3) (Fin 3) ℂ).det / 3 : ℝ) * Complex.I) • (S : Matrix (Fin 3) (Fin 3) ℂ) := by
  set D := (U : Matrix (Fin 3) (Fin 3) ℂ).det with hD
  set θ : ℝ := Complex.arg D / 3 with hθ
  have hn : ‖D‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary U.2)
  have hexp : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hst : star (Complex.exp (-(θ * Complex.I))) = Complex.exp (θ * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp
  have hD3 : Complex.exp (-(θ * Complex.I)) ^ 3 * D = 1 := by
    have h2 := Complex.norm_mul_exp_arg_mul_I D
    rw [hn, Complex.ofReal_one, one_mul] at h2
    nth_rewrite 1 [← h2]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, hθ, ← Complex.exp_zero]
    congr 1; push_cast; ring
  refine ⟨⟨Complex.exp (-(θ * Complex.I)) • (U : Matrix (Fin 3) (Fin 3) ℂ), ?_⟩, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, hst, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hexp, one_smul,
      ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 U.2
  · show (Complex.exp (-(θ * Complex.I)) • (U : Matrix (Fin 3) (Fin 3) ℂ)).det = 1
    rw [Matrix.det_smul, Fintype.card_fin]; exact hD3
  · show _ = Complex.exp (θ * Complex.I) • (Complex.exp (-(θ * Complex.I)) • (U : Matrix (Fin 3) (Fin 3) ℂ))
    rw [smul_smul, hexp, one_smul]

/-- **The electron's link**: `star (det U)`, one number; for a unitary `U` it is the inverse of `det U`. This is the thesis's assignment for its clock (§10.4.4). -/
def eLink (U : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => star U.det

/-- **The electron does not see colour**: links of determinant 1 leave it free. -/
theorem electron_blind (d : ℤ × ℤ × ℤ → X) (a r m : ℝ) {U : X → ℤ × ℤ × ℤ → Matrix (Fin 3) (Fin 3) ℂ} (hU : ∀ x v, (U x v).det = 1) (ψ : X → Matrix (Fin 4) (Fin 1) ℂ) :
    linkHop d a r m (fun x v => eLink (U x v)) ψ = linkHop d a r m (fun _ _ => 1) ψ := by
  have : ∀ x v, eLink (U x v) = 1 := fun x v => by ext i j; rw [Subsingleton.elim i j]; simp [eLink, hU]
  funext x; simp only [linkHop, this]

/-- **Three times a quark's charge, and of the other sign**: a link of light alone, the phase `θ` on every colour, turns the electron by `−3θ`. -/
theorem electron_thrice (θ : ℝ) : eLink (Complex.exp (θ * Complex.I) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = Complex.exp ((-(3 * θ) : ℝ) * Complex.I) • 1 := by
  ext i j; rw [Subsingleton.elim i j]
  simp only [eLink, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, star_pow]
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_nat_mul]; congr 1; simp; ring

/-- In this model three quarks of three colours and one electron are neutral: the link drops out of their product. -/
theorem neutral {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) (q : Matrix (Fin 3) (Fin 3) ℂ) (e : ℂ) :
    (U * q).det * (eLink U 0 0 * e) = q.det * e := by
  have h : U.det * star U.det = 1 := by
    have := (Matrix.mem_unitaryGroup_iff.1 hU); have h2 := congrArg Matrix.det this
    rwa [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, Matrix.det_one] at h2
  rw [Matrix.det_mul, eLink, Matrix.of_apply]
  linear_combination (q.det * e) * h

/-! ## The clock on the golden plane is not light on the hands -/

/-- A phase commutes with everything the hop does to the spin. The clock's turn of the hands, the same at every site, does so only when it is `1` or `−1`. -/
theorem clock_not_light (θ : ℝ) : (∀ k : Fin 3, clock4 θ * (gam 0 * gam k.succ) = gam 0 * gam k.succ * clock4 θ) ↔ Real.sin θ = 0 := by
  have e := alpha_eq
  constructor
  · intro h
    have h0 := h 2
    rw [e, clock4, mul_neg, neg_mul, neg_inj, tens_mul, tens_mul, one_mul, mul_one] at h0
    have h1 := congrFun (congrFun h0 0) 2
    simp [tens, sig, clock, sz, finProdFinEquiv, Fin.divNat, Fin.modNat, Matrix.mul_apply, Fin.sum_univ_two] at h1
    have h2 : (Complex.sin θ) = 0 := by linear_combination (1 / 2 : ℂ) * h1
    exact_mod_cast h2
  · intro h k
    have hc : clock θ = Real.cos θ • 1 := by rw [clock_eq, h, zero_smul, add_zero]
    rw [clock4, e, hc, mul_neg, neg_mul, tens_mul, tens_mul, one_mul, mul_one]
    congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp [sz, Matrix.mul_apply, Fin.sum_univ_two]

/-- **If the plane is read as the plane of a phase, with `XZ` for `i`, the energy reverses the phase.** A hand would let the phase pass. True of any symmetric matrix without trace in place of `Z`. -/
theorem energy_reverses_phase (z : ℂ) : gZ * ofC z = ofC (star z) * gZ := by
  rw [gZ_eq, smul_mul_assoc, mul_smul_comm]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [ofC, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- So the energy takes the turn of a link to the turn by the inverse of `det U`, which is the electron's phase: it exchanges the two signs of charge. -/
theorem energy_exchanges_charge (U : Matrix.unitaryGroup (Fin 3) ℂ) : gZ * link U * gZ = ofC (star (U : Matrix (Fin 3) (Fin 3) ℂ).det) := by
  rw [link, energy_reverses_phase, Matrix.mul_assoc, Z_sq, Matrix.mul_one]

/-- **Carried round a loop the axes come back only if `det U` is `1` or `−1`.** The thesis turns the golden axes along with the link from place to place (§10.4.4); with that every single hop fits. Round a closed loop with the link `U` it fits exactly then. -/
theorem axes_return_iff (U : Matrix.unitaryGroup (Fin 3) ℂ) : link U * gZ * (link U)ᵀ = gZ ↔
    (U : Matrix (Fin 3) (Fin 3) ℂ).det = 1 ∨ (U : Matrix (Fin 3) (Fin 3) ℂ).det = -1 := by
  set D := (U : Matrix (Fin 3) (Fin 3) ℂ).det with hD
  have hn : ‖D‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary U.2)
  constructor
  · intro h
    rw [link_eq_clock, clock_transpose] at h
    have h1 : clock (Complex.arg D) * gZ = gZ * clock (Complex.arg D) := by
      calc clock (Complex.arg D) * gZ = clock (Complex.arg D) * gZ * (clock (-Complex.arg D) * clock (Complex.arg D)) := by rw [clock_neg_mul, Matrix.mul_one]
        _ = gZ * clock (Complex.arg D) := by rw [← Matrix.mul_assoc, h]
    have hs := (clock_comm_iff _).1 h1
    have h2 := Complex.norm_mul_exp_arg_mul_I D
    rw [hn, Complex.ofReal_one, one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hs, Complex.ofReal_zero, zero_mul, add_zero] at h2
    rcases Real.sin_eq_zero_iff_cos_eq.1 hs with hc | hc
    · left; rw [← h2, hc]; simp
    · right; rw [← h2, hc]; simp
  · rintro (h | h)
    · rw [link, ← hD, h, ofC_one, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    · have e : ofC (-1) = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [ofC]
      rw [link, ← hD, h, e, Matrix.transpose_neg, Matrix.transpose_one, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one, neg_neg]

end RH.ThesisDirac
