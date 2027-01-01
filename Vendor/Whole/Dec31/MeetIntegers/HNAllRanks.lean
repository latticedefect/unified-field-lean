import Vendor.Whole.Dec31.MeetIntegers.HNLattice
import Formalism.HarderNarasimhan.HarderNarasimhanProofs.DegSupermod
import Formalism.HarderNarasimhan.HarderNarasimhanProofs.SatBasic
import Formalism.HarderNarasimhan.HarderNarasimhanProofs.MuChar

/-!
# The sublattices of every rank are a Harder–Narasimhan lattice of constantterm/gln

Tom, 2027-01-01: "akelov".

constantterm/gln's `GaussianFoundations.HarderNarasimhanLattice P r d` (`Challenge.lean` line 12298) is a lattice with a predicate
`P`, a rank `r` and a degree `d`, closed under `⊔`, `⊓`, with `r` monotone and modular, `d` supermodular, `torsion` (`x < y`,
`r x = r y` give `d x < d y`) and `bounded`. On it gln defines `h0` and `h1 = h0 − (d b − d a + w (r b − r a))`, so Riemann–Roch holds by
definition, and the Harder–Narasimhan `step`. The structure is `RH.MeetIntegers.HNLattice.HarderNarasimhanLattice`, copied there word
for word and used here as it is.

`HNLattice.lean` had the full-rank sublattices only (`fullSubHN`). The obstacle it named, the covolume of a rank-`k` lattice (a Gram
determinant) and supermodularity in lower rank, is Alpöge's: his `Formalism.F.covol` is the Gram determinant (`CovolEqGram`), and
`Formalism.HN.degree_supermodular` is supermodularity in every rank, both proved in his row0b port (`Ports/AlpogeRow0b`). So the join
is by name:

* **`allSubHN ρ L hL`**: for a lattice `L` (`Formalism.HN.IsLat ρ L`, `ρ : V →+ E` injective on `L` with discrete image in a euclidean
  space), the sublattices `N ≤ L` of every rank, with Alpöge's rank `rk ρ` and Arakelov degree `deg ρ = −log covol`, form gln's
  `HarderNarasimhanLattice`. Modularity of the rank and supermodularity of the degree are `degree_supermodular`; `mono` is
  `saturation_basic_properties`; `torsion` is `covol_eq_relIndex_mul_covol` with index `≥ 2`; `bounded` is `slope_characterization`
  at `muMax`.
* **`zl_euc`**: on `ℝⁿ`, the image of `N` in `EuclideanSpace ℝ ι` is Mathlib's `ZLattice.comap` of `N`.
* **`allSubHN_full`**: on a full lattice `N ⊂ ℝⁿ`, Alpöge's degree is the tree's `arDeg N = −log ZLattice.covolume N`, by his
  `covolEqCovolume` and the volume-preserving `ℝⁿ ≅ EuclideanSpace ℝ ι`. So on full rank `allSubHN` carries the degree of `fullSubHN`.

Credit: Levent Alpöge's lattice-slopes and Harder–Narasimhan Lean, in the tree as the row0b port (`Ports/AlpogeRow0b/Formalism`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers.HNAllRanks

open RH.MeetIntegers.HNLattice RH.MeetIntegers.ArakelovTime Formalism.HN

section General

variable {R V E : Type*} [Ring R] [AddCommGroup V] [Module R V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **Torsion, strictly.** A proper sublattice of equal rank has strictly smaller degree: its index is at least `2`. -/
theorem deg_lt_of_lt (ρ : V →+ E) {L x y : Submodule R V} (hL : IsLat ρ L) (hy : y ≤ L) (hxy : x < y)
    (hr : rk ρ x = rk ρ y) : deg ρ x < deg ρ y := by
  have hyl : IsLat ρ y := (saturation_basic_properties R V E ρ L hL).1 y hy
  have hxl : IsLat ρ x := (saturation_basic_properties R V E ρ L hL).1 x (hxy.le.trans hy)
  have := hyl.2
  have := hxl.2
  have hle : zl ρ x ≤ zl ρ y := degSupermod_zl_mono ρ hxy.le
  have hc := Formalism.RankSupermodularCovolume.covol_eq_relIndex_mul_covol (zl ρ x) (zl ρ y) hle hr
  have px := Formalism.F.covol_pos (zl ρ x)
  have py := Formalism.F.covol_pos (zl ρ y)
  set n := (zl ρ x).toAddSubgroup.relIndex (zl ρ y).toAddSubgroup
  have h0 : n ≠ 0 := by
    intro h; rw [h] at hc; simp at hc; linarith
  have h1 : n ≠ 1 := by
    intro h
    rw [AddSubgroup.relIndex_eq_one] at h
    refine hxy.not_ge fun v hv => ?_
    obtain ⟨w, hw, hwv⟩ := (degSupermod_mem_zl ρ x (ρ v)).1
      (h ((degSupermod_mem_zl ρ y (ρ v)).2 ⟨v, hv, rfl⟩))
    rwa [← hL.1 (hxy.le.trans hy hw) (hy hv) hwv]
  have hn : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  simp only [deg, Formalism.F.deg]
  rw [hc, Real.log_mul (by positivity) py.ne']
  linarith [Real.log_pos hn]

/-- **Boundedness.** The degrees of the sublattices of `b` are bounded, by `|muMax b| · rk b`. -/
theorem deg_bounded (ρ : V →+ E) {L b : Submodule R V} (hL : IsLat ρ L) (hb : b ≤ L) :
    ∃ C : ℝ, ∀ x : Submodule R V, x ≤ L → x ≤ b → deg ρ x ≤ C := by
  have sb := saturation_basic_properties R V E ρ L hL
  by_cases h0 : b = ⊥
  · refine ⟨0, fun x _ hxb => ?_⟩
    rw [h0, le_bot_iff] at hxb
    rw [hxb, sb.2.2.2.2.1]
  · have hbl : IsLat ρ b := sb.1 b hb
    have hm := ((slope_characterization R V E ρ b hbl h0).1 (muMax ρ b)).1 le_rfl
    refine ⟨|muMax ρ b| * rk ρ b, fun x _ hxb => ?_⟩
    have hrk : (rk ρ x : ℝ) ≤ rk ρ b := by exact_mod_cast (sb.2.1 x b hxb hb).1
    calc deg ρ x ≤ muMax ρ b * rk ρ x := hm x hxb
      _ ≤ |muMax ρ b| * rk ρ x := mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
      _ ≤ |muMax ρ b| * rk ρ b := mul_le_mul_of_nonneg_left hrk (abs_nonneg _)

/-- **The sublattices of a lattice, of every rank, with Alpöge's rank and Arakelov degree, are a Harder–Narasimhan lattice of
constantterm/gln.** -/
def allSubHN (ρ : V →+ E) (L : Submodule R V) (hL : IsLat ρ L) :
    HarderNarasimhanLattice (fun N : Submodule R V => N ≤ L) (fun N => (rk ρ N : ℝ)) (deg ρ) where
  sup hx hy := sup_le hx hy
  inf hx _ := inf_le_left.trans hx
  mono _ hy hxy := by exact_mod_cast ((saturation_basic_properties R V E ρ L hL).2.1 _ _ hxy hy).1
  modular hx hy := by exact_mod_cast (degree_supermodular R V E ρ L _ _ hL hx hy).1
  supermodular hx hy := (degree_supermodular R V E ρ L _ _ hL hx hy).2
  torsion _ hy hxy hr := deg_lt_of_lt ρ hL hy hxy (by exact_mod_cast hr)
  bounded hb := by
    obtain ⟨C, hC⟩ := deg_bounded ρ hL hb
    exact ⟨C, fun x hx hxb => hC x hx hxb⟩

end General

section Full

variable {ι : Type*} [Fintype ι]

/-- `ℝⁿ → EuclideanSpace ℝ ι`, the identity of coordinates, as an additive map. -/
def euc (ι : Type*) [Fintype ι] : (ι → ℝ) →+ EuclideanSpace ℝ ι :=
  ((EuclideanSpace.equiv ι ℝ).symm : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι).toAddMonoidHom

/-- The image of `N ⊂ ℝⁿ` in `EuclideanSpace ℝ ι` is Mathlib's pullback `ZLattice.comap` of `N`. -/
theorem zl_euc (N : Submodule ℤ (ι → ℝ)) :
    zl (euc ι) N = ZLattice.comap ℝ N (EuclideanSpace.equiv ι ℝ).toLinearMap := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro h
    exact ⟨(EuclideanSpace.equiv ι ℝ) y, h, by simp [euc]⟩

/-- **On full rank, Alpöge's degree is the tree's `arDeg`.** For a full lattice `N ⊂ ℝⁿ`, `deg (euc ι) N = −log ZLattice.covolume N`. -/
theorem allSubHN_full (N : Submodule ℤ (ι → ℝ)) [DiscreteTopology N] [IsZLattice ℝ N] :
    deg (euc ι) N = arDeg N := by
  rw [deg, zl_euc, Formalism.F.deg,
    Formalism.F.covolEqCovolume (EuclideanSpace ℝ ι) (ZLattice.comap ℝ N (EuclideanSpace.equiv ι ℝ).toLinearMap),
    ZLattice.covolume_comap N MeasureTheory.volume MeasureTheory.volume (PiLp.volume_preserving_ofLp ι), arDeg]

/-- `N ⊂ ℝⁿ` discrete is a lattice for `euc ι`. -/
theorem isLat_euc (N : Submodule ℤ (ι → ℝ)) [DiscreteTopology N] : IsLat (euc ι) N := by
  refine ⟨fun a _ b _ h => (EuclideanSpace.equiv ι ℝ).symm.injective h, ?_⟩
  rw [zl_euc]
  infer_instance

end Full

end RH.MeetIntegers.HNAllRanks
