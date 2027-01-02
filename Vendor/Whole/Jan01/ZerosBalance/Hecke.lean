import Vendor.Whole.Jan01.ZerosBalance.Gauss
import Vendor.Whole.Dec14.CdBalance.CdSSGenus

/-!
# The degree is the potential of the Hecke network, and infinity carries the flux of its loops

Tom, 2027-01-01: "Do the Hecke network join".

`Gauss.lean` put each balance on the star of one modification's legs. Here the network is the Hecke network: the places are
classes of lattices, and each arrow is a step of the shtuka between two of them, a modification `E` with `∞` as a leg
(`HeckeNetwork`). Each class carries its lattice, and the arrows start and end at lattices of the same degree as those of
their classes.

* **`voltage`**: the change of degree of an arrow with `∞` as a leg is the degree of its end less that of its start. So
  the degree of the lattices is a potential on the Hecke network, and the shtuka's change is its difference along each
  arrow.
* **`kirchhoff`**: round every circulation (a closed walk, or any `n` with no outflow) the changes with `∞` add to zero:
  Kirchhoff's law of voltages.
* **`gauss`**: with conductances `c` on the arrows, the current `c · change` has the source `fieldOp c (−deg)`: Gauss's law
  of `RH.ClosedSums`, with the degree as the potential.
* **`equipotential`**: if every arrow is balanced with `∞` as a leg, the degree is the same on every joined piece.
* **`finite_flux`**: without `∞`, the finite changes round a circulation add to `(n/2) Σ n_e log c_e`: the flux that
  `∞` carries. **`no_finite_potential`**: when that flux is not zero, no function on the classes has the finite changes as
  its differences.

**The two kinds of Hecke arrow in the tree.**

* **Kneser's steps** (the Hecke operators of the definite genera, `e8InfMod`): `down = up = p`, scale `1`. No finite
  change, no flux (`kneser_no_flux`).
* **The Čerednik–Drinfeld shifts** (`O ↦ γO` with `nrd γ = q`, `IsCdInf`; on the supersingular genus they are Frobenius,
  `RH.CdBalance.cd_ss_shtuka`): `down = q²`, `up = 1`, scale `1/q`. Each, as a loop at its class (`loops`), carries the finite
  change `−2 log q` round it (`cd_loop_flux`), so the finite changes have no potential (`cd_no_finite_potential`), while with
  `∞` the loop closes (`cd_loop_closes`). `supersingular_loops`: at `q = 2, 3, 5, 7, 13`, the five definite algebras of
  class number one.

**What it teaches.** On the network of the supersingular curves the finite legs alone are not a field with a potential:
every loop has the flux `−2 log q` per step. Infinity, as the scale `1/q`, is exactly what makes the degree a potential. On
the definite genera of Kneser there is nothing for infinity to carry.

**Triviality check.** `voltage` is `degChangeInf_eq_covolume`; `kirchhoff` and `no_finite_potential` are summation by parts
(`RH.ClosedSums.sum_mul_div`); `gauss` unfolds `fieldOp`. The instances use the tree's `cdInfMod` and `e8InfMod` as they are.

**Not here.** The supersingular network with several classes, whose arrows are the ideals `J ⊂ I` of reduced norm `q` of
every class: the tree has the one-class algebras as lattices and the Brandt matrices only as tables.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ZerosBalance.Hecke

open RH.ClosedSums RH.CdBalance RH.MeetIntegers.ArakelovTime Finset QuaternionAlgebra RH.Thesis.Ricci.CMOrders
open scoped Classical Quaternion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The form at `∞` of a modification, scaled: the lattice `√c · L'`. -/
abbrev endLattice (E : InfModification ι) : Submodule ℤ (ι → ℝ) :=
  scaleLattice E.L'z (Real.sqrt E.scale) (Real.sqrt_pos.mpr E.scale_pos).ne'

/-- **The change of degree with `∞` as a leg is a difference of Arakelov degrees.** -/
theorem degChangeInf_eq_arDeg (E : InfModification ι) :
    degChangeInf E.toLegModification (Fintype.card ι) E.scale = arDeg (endLattice E) - arDeg E.Lz := by
  rw [E.degChangeInf_eq_covolume, arDeg, arDeg]; ring

/-! ## 1. The Hecke network -/

/-- **A Hecke network**: classes with a lattice each, and arrows that are steps of the shtuka with `∞` as a leg, starting at a lattice
of the degree of their first class and ending at one of the degree of their second. -/
structure HeckeNetwork (ι : Type*) [Fintype ι] [DecidableEq ι] (V E : Type*) where
  src : E → V
  tgt : E → V
  lat : V → Submodule ℤ (ι → ℝ)
  arrow : E → InfModification ι
  start : ∀ e, arDeg (arrow e).Lz = arDeg (lat (src e))
  finish : ∀ e, arDeg (endLattice (arrow e)) = arDeg (lat (tgt e))

variable {V E : Type*} [Fintype V] [Fintype E] (N : HeckeNetwork ι V E)

/-- The degree of a class. -/
def HeckeNetwork.deg (x : V) : ℝ := arDeg (N.lat x)

/-- The change of an arrow with `∞` as a leg. -/
def HeckeNetwork.change (e : E) : ℝ := degChangeInf (N.arrow e).toLegModification (Fintype.card ι) (N.arrow e).scale

/-- **The degree is a potential**: the change of each arrow is the degree of its end less that of its start. -/
theorem voltage (e : E) : N.change e = N.deg (N.tgt e) - N.deg (N.src e) := by
  rw [HeckeNetwork.change, degChangeInf_eq_arDeg, N.finish, N.start]; rfl

/-- **Kirchhoff's law of voltages**: round a circulation the changes add to zero. -/
theorem kirchhoff (n : E → ℝ) (hn : div N.src N.tgt n = 0) : ∑ e, n e * N.change e = 0 := by
  have h := sum_mul_div (src := N.src) (tgt := N.tgt) N.deg n
  rw [hn] at h
  simp only [Pi.zero_apply, mul_zero, sum_const_zero] at h
  have : ∑ e, n e * N.change e = -∑ e, (N.deg (N.src e) - N.deg (N.tgt e)) * n e := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun e _ => by rw [voltage]; ring
  rw [this, ← h, neg_zero]

/-- **Gauss's law with the degree as potential**: the current `c · change` has the source `fieldOp c (−deg)`. -/
theorem gauss (c : E → ℝ) : div N.src N.tgt (fun e => c e * N.change e) = fieldOp N.src N.tgt c (fun x => -N.deg x) := by
  unfold fieldOp
  congr 1
  funext e
  rw [voltage]; ring

/-- **An equipotential**: if every arrow is balanced with `∞` as a leg, the degree is the same on each joined piece. -/
theorem equipotential (hb : ∀ e, (N.arrow e).BalancedInf) {x y : V} (h : Joined N.src N.tgt Set.univ x y) : N.deg x = N.deg y := by
  induction h with
  | rel x y h =>
    obtain ⟨e, -, rfl, rfl⟩ := h
    have := voltage N e
    rw [HeckeNetwork.change, (N.arrow e).balancedInf_iff.1 (hb e)] at this
    linarith
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ a b => exact a.trans b

/-- **The flux of `∞`**: round a circulation the finite changes add to `(n/2) Σ n_e log c_e`. -/
theorem finite_flux (n : E → ℝ) (hn : div N.src N.tgt n = 0) :
    ∑ e, n e * (N.arrow e).degChange = (Fintype.card ι / 2 : ℝ) * ∑ e, n e * Real.log (N.arrow e).scale := by
  have h := kirchhoff N n hn
  simp only [HeckeNetwork.change, degChangeInf] at h
  rw [mul_sum]
  have : ∑ e, n e * (N.arrow e).degChange =
      ∑ e, n e * ((N.arrow e).degChange - (Fintype.card ι / 2 : ℝ) * Real.log (N.arrow e).scale) +
        ∑ e, (Fintype.card ι / 2 : ℝ) * (n e * Real.log (N.arrow e).scale) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun e _ => by ring
  rw [this, h, zero_add]

/-- **No potential for the finite changes** when `∞` carries a flux round some circulation. -/
theorem no_finite_potential [Nonempty ι] (n : E → ℝ) (hn : div N.src N.tgt n = 0)
    (hflux : ∑ e, n e * Real.log (N.arrow e).scale ≠ 0) :
    ¬ ∃ φ : V → ℝ, ∀ e, (N.arrow e).degChange = φ (N.tgt e) - φ (N.src e) := by
  rintro ⟨φ, hφ⟩
  have h := sum_mul_div (src := N.src) (tgt := N.tgt) φ n
  rw [hn] at h
  simp only [Pi.zero_apply, mul_zero, sum_const_zero] at h
  have h0 : ∑ e, n e * (N.arrow e).degChange = 0 := by
    have : ∑ e, n e * (N.arrow e).degChange = -∑ e, (φ (N.src e) - φ (N.tgt e)) * n e := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun e _ => by rw [hφ]; ring
    rw [this, ← h, neg_zero]
  rw [finite_flux N n hn] at h0
  have hc : (Fintype.card ι / 2 : ℝ) ≠ 0 := div_ne_zero (by exact_mod_cast Fintype.card_ne_zero) two_ne_zero
  exact hflux ((mul_eq_zero.1 h0).resolve_left hc)

/-! ## 2. Loops at one class -/

/-- **Loops at one class**: steps of the shtuka balanced with `∞` as a leg, all starting at the lattice `L`, as self-loops of the
class of `L`. -/
def loops (L : Submodule ℤ (ι → ℝ)) {E : Type*} (arrow : E → InfModification ι) (hL : ∀ e, (arrow e).Lz = L)
    (hb : ∀ e, (arrow e).BalancedInf) : HeckeNetwork ι Unit E where
  src _ := ()
  tgt _ := ()
  lat _ := L
  arrow := arrow
  start e := by rw [hL]
  finish e := by
    have h := (arrow e).balancedInf_iff.1 (hb e)
    rw [degChangeInf_eq_arDeg, sub_eq_zero] at h
    rw [h, hL]

/-- A self-loop has no outflow. -/
theorem div_loops (L : Submodule ℤ (ι → ℝ)) {E : Type*} [Fintype E] (arrow : E → InfModification ι) (hL : ∀ e, (arrow e).Lz = L)
    (hb : ∀ e, (arrow e).BalancedInf) (n : E → ℝ) : div (loops L arrow hL hb).src (loops L arrow hL hb).tgt n = 0 := by
  funext x
  simp [div, loops]

/-! ## 3. The two kinds of Hecke arrow -/

/-- **Kneser's steps carry no flux**: no finite change, scale `1`. -/
theorem kneser_no_flux (p : ℕ) (hp : p.Prime) : (e8InfMod p hp).degChange = 0 ∧ Real.log (e8InfMod p hp).scale = 0 := by
  obtain ⟨hd, hu⟩ := e8InfMod_down_up p hp
  refine ⟨?_, by rw [show (e8InfMod p hp).scale = 1 from rfl, Real.log_one]⟩
  rw [RH.AbsoluteShtuka.LegModification.degChange, hd, hu, sub_self]

variable {a b : ℚ}

/-- The Čerednik–Drinfeld step as a loop at its order. -/
def cdLoop {v : Fin 4 → ℍ[ℚ, a, b]} {γ : ℍ[ℚ, a, b]} {q : ℕ} {E : InfModification (Fin 4)} (hE : IsCdInf v γ q E) :
    HeckeNetwork (Fin 4) Unit Unit :=
  loops E.Lz (fun _ => E) (fun _ => rfl) (fun _ => hE.2.2.2.2.2.2.1)

/-- **The Čerednik–Drinfeld loop carries `−2 log q` at its finite leg.** -/
theorem cd_loop_flux {v : Fin 4 → ℍ[ℚ, a, b]} {γ : ℍ[ℚ, a, b]} {q : ℕ} {E : InfModification (Fin 4)} (hE : IsCdInf v γ q E) :
    E.degChange = -2 * Real.log q ∧ (Fintype.card (Fin 4) / 2 : ℝ) * Real.log E.scale = -2 * Real.log q := by
  obtain ⟨-, -, -, hd, hu, hs, -, -⟩ := hE
  refine ⟨?_, ?_⟩
  · rw [RH.AbsoluteShtuka.LegModification.degChange, hd, hu]; push_cast; rw [Real.log_one, Real.log_pow]; ring
  · rw [hs, Real.log_inv, Fintype.card_fin]; ring

/-- **With `∞` the loop closes**: the change with `∞` as a leg round it is zero. -/
theorem cd_loop_closes {v : Fin 4 → ℍ[ℚ, a, b]} {γ : ℍ[ℚ, a, b]} {q : ℕ} {E : InfModification (Fin 4)} (hE : IsCdInf v γ q E) :
    ∑ e, (1 : ℝ) * (cdLoop hE).change e = 0 :=
  kirchhoff (cdLoop hE) (fun _ => 1) (div_loops _ _ _ _ _)

/-- **The finite changes of the Čerednik–Drinfeld loop have no potential.** -/
theorem cd_no_finite_potential {v : Fin 4 → ℍ[ℚ, a, b]} {γ : ℍ[ℚ, a, b]} {q : ℕ} (hq : q.Prime) {E : InfModification (Fin 4)}
    (hE : IsCdInf v γ q E) :
    ¬ ∃ φ : Unit → ℝ, ∀ e, ((cdLoop hE).arrow e).degChange = φ ((cdLoop hE).tgt e) - φ ((cdLoop hE).src e) := by
  refine no_finite_potential (cdLoop hE) (fun _ => 1) (div_loops _ _ _ _ _) ?_
  have hs : E.scale = (q : ℝ)⁻¹ := hE.2.2.2.2.2.1
  change ∑ _e : Unit, (1 : ℝ) * Real.log E.scale ≠ 0
  rw [Fintype.sum_unique, one_mul, hs, Real.log_inv, neg_ne_zero]
  exact (Real.log_pos (by exact_mod_cast hq.one_lt)).ne'

/-- **The five supersingular loops of class number one**: at `q = 2, 3, 5, 7, 13` the Čerednik–Drinfeld step exists, carries
`−2 log q` at its finite leg, has no finite potential, and closes with `∞`. -/
theorem supersingular_loops :
    (∃ γ : (ℍ[ℚ, -1, -1])ˣ, ∃ E : InfModification (Fin 4), ∃ hE : IsCdInf vHurwitz (γ : ℍ[ℚ, -1, -1]) 2 E,
      E.degChange = -2 * Real.log 2 ∧ ¬ ∃ φ : Unit → ℝ, ∀ e, ((cdLoop hE).arrow e).degChange = φ ((cdLoop hE).tgt e) - φ ((cdLoop hE).src e)) ∧
    (∃ γ : (BB 0)ˣ, ∃ E : InfModification (Fin 4), ∃ hE : IsCdInf (vLam1 0) (γ : BB 0) 3 E,
      E.degChange = -2 * Real.log 3 ∧ ¬ ∃ φ : Unit → ℝ, ∀ e, ((cdLoop hE).arrow e).degChange = φ ((cdLoop hE).tgt e) - φ ((cdLoop hE).src e)) ∧
    (∃ γ : (BA 1)ˣ, ∃ E : InfModification (Fin 4), ∃ hE : IsCdInf (vLam0 1) (γ : BA 1) 5 E,
      E.degChange = -2 * Real.log 5 ∧ ¬ ∃ φ : Unit → ℝ, ∀ e, ((cdLoop hE).arrow e).degChange = φ ((cdLoop hE).tgt e) - φ ((cdLoop hE).src e)) ∧
    (∃ γ : (BB 1)ˣ, ∃ E : InfModification (Fin 4), ∃ hE : IsCdInf (vLam1 1) (γ : BB 1) 7 E,
      E.degChange = -2 * Real.log 7 ∧ ¬ ∃ φ : Unit → ℝ, ∀ e, ((cdLoop hE).arrow e).degChange = φ ((cdLoop hE).tgt e) - φ ((cdLoop hE).src e)) ∧
    (∃ γ : B13ˣ, ∃ E : InfModification (Fin 4), ∃ hE : IsCdInf v13 (γ : B13) 13 E,
      E.degChange = -2 * Real.log 13 ∧ ¬ ∃ φ : Unit → ℝ, ∀ e, ((cdLoop hE).arrow e).degChange = φ ((cdLoop hE).tgt e) - φ ((cdLoop hE).src e)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨γ, -, E, hE⟩ := cd_inf_two
    exact ⟨γ, E, hE, by exact_mod_cast (cd_loop_flux hE).1, cd_no_finite_potential (by norm_num) hE⟩
  · obtain ⟨γ, -, E, hE⟩ := cd_inf_three
    exact ⟨γ, E, hE, by exact_mod_cast (cd_loop_flux hE).1, cd_no_finite_potential (by norm_num) hE⟩
  · obtain ⟨γ, -, E, hE⟩ := cd_inf_five
    exact ⟨γ, E, hE, by exact_mod_cast (cd_loop_flux hE).1, cd_no_finite_potential (by norm_num) hE⟩
  · obtain ⟨γ, -, E, hE⟩ := cd_inf_seven
    exact ⟨γ, E, hE, by exact_mod_cast (cd_loop_flux hE).1, cd_no_finite_potential (by norm_num) hE⟩
  · obtain ⟨γ, -, E, hE⟩ := cd_inf_thirteen
    exact ⟨γ, E, hE, by exact_mod_cast (cd_loop_flux hE).1, cd_no_finite_potential (by norm_num) hE⟩

end RH.ZerosBalance.Hecke
