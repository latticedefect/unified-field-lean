import Vendor.Whole.Dec31.MeetIntegers.Degrees

/-!
# The sublattices of finite index are a Harder–Narasimhan lattice of constantterm/gln

Tom, 2026-12-31: "keep chasing arakelov". The lead is from the gln reading session.

constantterm/gln's `GaussianFoundations.HarderNarasimhanLattice P r d` (`Challenge.lean` line 12298) is a lattice with a predicate
`P`, a rank `r` and a degree `d`, with these axioms: `sup` and `inf` closure, `mono`, `modular`, `supermodular` (`d x + d y ≤ d (x ⊔ y) + d (x ⊓ y)`), `torsion`
(`x < y`, `r x = r y` give `d x < d y`) and `bounded`. On it they define `h0`, `h1 = h0 − (d b − d a + w (r b − r a))`, which makes Riemann–Roch
hold by definition, and the Harder–Narasimhan `step`. Their `hn D` is the instance for hermitian bundles. Their file proves nothing
more about it. The structure is copied here word for word.

* **`fullSubHN L`**: for a lattice `L ⊂ ℝⁿ`, the sublattices of finite index in `L`, with `r = n` and `d = arDeg = −log covol`, form a
  `HarderNarasimhanLattice`. Supermodularity holds with equality, `arDeg X + arDeg Y = arDeg (X + Y) + arDeg (X ∩ Y)`
  (`arDeg_sup_add_inf`), by the second isomorphism theorem `[X + Y : X] = [Y : X ∩ Y]`. Torsion is `arDeg_sub`, strict because a proper
  sublattice has index `≥ 2`.

This is the torsion part of the theory, where every rank is `n`. Sublattices of lower rank need the covolume of a rank-`k` lattice (a
Gram determinant), which Mathlib's `ZLattice.covolume` does not cover. There, supermodularity is the inequality
`covol (X + Y) covol (X ∩ Y) ≤ covol X covol Y`, and it is not here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers.HNLattice

open RH.MeetIntegers.ArakelovTime RH.MeetIntegers.ArakelovDegrees RH.CdBalance

/-- constantterm/gln's `GaussianFoundations.HarderNarasimhanLattice`, word for word. -/
structure HarderNarasimhanLattice {α : Type*} [Lattice α] (P : α → Prop) (r d : α → ℝ) : Type where
  sup {x y} : P x → P y → P (x ⊔ y)
  inf {x y} : P x → P y → P (x ⊓ y)
  mono {x y} : P x → P y → x ≤ y → r x ≤ r y
  modular {x y} : P x → P y → r (x ⊔ y) + r (x ⊓ y) = r x + r y
  supermodular {x y} : P x → P y → d x + d y ≤ d (x ⊔ y) + d (x ⊓ y)
  torsion {x y} : P x → P y → x < y → r x = r y → d x < d y
  bounded {b} : P b → ∃ C, ∀ x, P x → x ≤ b → d x ≤ C

variable {ι : Type*} [Fintype ι] (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]

/-- A sublattice of finite index in `L`. -/
def FullSub (X : Submodule ℤ (ι → ℝ)) : Prop := X ≤ L ∧ X.toAddSubgroup.relIndex L.toAddSubgroup ≠ 0

variable {L}

theorem FullSub.disc {X : Submodule ℤ (ι → ℝ)} (h : FullSub L X) : DiscreteTopology X :=
  DiscreteTopology.of_subset (inferInstance : DiscreteTopology L) fun _ hx => h.1 hx

theorem FullSub.zlat {X : Submodule ℤ (ι → ℝ)} (h : FullSub L X) : @IsZLattice ℝ _ _ _ _ X h.disc := by
  have hX : L.toAddSubgroup ⊓ X.toAddSubgroup = X.toAddSubgroup := inf_eq_right.2 ((Submodule.toAddSubgroup_le _ _).2 h.1)
  have hs := span_inf_eq_top L X IsZLattice.span_top (by rw [hX]; exact h.2)
  rw [inf_eq_right.2 h.1] at hs
  exact @IsZLattice.mk ℝ _ _ _ _ _ h.disc hs

theorem FullSub.sup {X Y : Submodule ℤ (ι → ℝ)} (hX : FullSub L X) (hY : FullSub L Y) : FullSub L (X ⊔ Y) := by
  refine ⟨sup_le hX.1 hY.1, fun h0 => hX.2 ?_⟩
  have hle : X.toAddSubgroup ≤ (X ⊔ Y).toAddSubgroup := (Submodule.toAddSubgroup_le _ _).2 le_sup_left
  exact Nat.eq_zero_of_zero_dvd (h0 ▸ AddSubgroup.relIndex_dvd_of_le_left _ hle)

omit [Fintype ι] in
theorem inf_toAddSubgroup' (X Y : Submodule ℤ (ι → ℝ)) : (X ⊓ Y).toAddSubgroup = X.toAddSubgroup ⊓ Y.toAddSubgroup :=
  AddSubgroup.ext fun _ => Iff.rfl

theorem FullSub.inf {X Y : Submodule ℤ (ι → ℝ)} (hX : FullSub L X) (hY : FullSub L Y) : FullSub L (X ⊓ Y) := by
  refine ⟨inf_le_left.trans hX.1, ?_⟩
  rw [inf_toAddSubgroup']
  exact AddSubgroup.relIndex_inf_ne_zero hX.2 hY.2

/-- **Supermodularity with equality**: `arDeg X + arDeg Y = arDeg (X + Y) + arDeg (X ∩ Y)`, by `[X + Y : X] = [Y : X ∩ Y]`. -/
theorem arDeg_sup_add_inf {X Y : Submodule ℤ (ι → ℝ)} (hX : FullSub L X) (hY : FullSub L Y) :
    arDeg X + arDeg Y = arDeg (X ⊔ Y) + arDeg (X ⊓ Y) := by
  let _ := hX.disc; let _ := hX.zlat; let _ := hY.disc; let _ := hY.zlat
  let _ := (hX.sup hY).disc; let _ := (hX.sup hY).zlat; let _ := (hX.inf hY).disc; let _ := (hX.inf hY).zlat
  have a := arDeg_sub X (X ⊔ Y) le_sup_left
  have b := arDeg_sub (X ⊓ Y) Y inf_le_right
  have e : X.toAddSubgroup.relIndex (X ⊔ Y).toAddSubgroup = (X ⊓ Y).toAddSubgroup.relIndex Y.toAddSubgroup := by
    rw [Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_left]
    exact (AddSubgroup.inf_relIndex_right _ _).symm
  rw [e] at a
  linarith

/-- **Torsion**: a proper sublattice of finite index has strictly smaller degree. -/
theorem arDeg_lt {X Y : Submodule ℤ (ι → ℝ)} (hX : FullSub L X) (hY : FullSub L Y) (h : X < Y) : arDeg X < arDeg Y := by
  let _ := hX.disc; let _ := hX.zlat; let _ := hY.disc; let _ := hY.zlat
  rw [arDeg_sub X Y h.le, sub_lt_self_iff]
  have h0 : X.toAddSubgroup.relIndex Y.toAddSubgroup ≠ 0 := by
    have := relIndex_pos X Y h.le; intro e; rw [e] at this; simp at this
  have h1 : X.toAddSubgroup.relIndex Y.toAddSubgroup ≠ 1 := by
    rw [Ne, AddSubgroup.relIndex_eq_one]
    exact fun hle => h.not_ge ((Submodule.toAddSubgroup_le _ _).1 hle)
  exact Real.log_pos (by exact_mod_cast (by omega : 1 < X.toAddSubgroup.relIndex Y.toAddSubgroup))

/-- **The sublattices of finite index of `L`, with rank `n` and degree `arDeg`, are a Harder–Narasimhan lattice of constantterm/gln.** -/
def fullSubHN (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] :
    HarderNarasimhanLattice (FullSub L) (fun _ => (Fintype.card ι : ℝ)) arDeg where
  sup hX hY := hX.sup hY
  inf hX hY := hX.inf hY
  mono _ _ _ := le_rfl
  modular _ _ := rfl
  supermodular hX hY := (arDeg_sup_add_inf hX hY).le
  torsion hX hY h _ := arDeg_lt hX hY h
  bounded {b} hb := ⟨arDeg b, fun x hx hxb => by
    let _ := hx.disc; let _ := hx.zlat; let _ := hb.disc; let _ := hb.zlat
    exact arDeg_sub_le x b hxb⟩

end RH.MeetIntegers.HNLattice
