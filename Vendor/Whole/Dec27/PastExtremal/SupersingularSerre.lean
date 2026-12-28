import Vendor.Whole.Dec27.PastExtremal.CyclicTrace
import Vendor.Whole.Dec27.PastExtremal.SquareDiag
import Vendor.FLT.Theorems.Thm_ModularCurve_card_eq_ssCountFormula_of_ssPlaces

/-!
# Serre's moments for the supersingular networks, from the Hecke relation's diagonal

Tom, 2026-12-27: "Build them".

The networks are the Ramanujan families of `RH.FltInputs.ramanujan_every_level`, at the levels `p_j` = the least prime
`≥ j + ℓ + 5`, over a valuation ring of `ℚ̄` lying over `p_j`. Here:

* **`card_ssPlaces_ge`**: the network at `p ≥ 5` has at least `(p − 1)/12` classes, from the FLT body's class count
  (`card_eq_ssCountFormula_of_ssPlaces`) with `ν₂(p), ν₃(p) ≤ 2` (`nuTwo_le_two`, `nuThree_le_two`). So `h → ∞`.
* **`CycDiag p ℓ`**: at level `p`, a loop of the cyclic matrix `c_m` of the network's step at `ℓ` sits at a class `x` with
  `Φ_{ℓ^m}(j(x), j(x)) = 0`. It is what the Hecke relation `c_m = T_{cyc}(ℓ^m)` gives on the diagonal: a cyclic
  self-isogeny of `E_x` of degree `ℓ^m`. **Stated, not proved here.**
* **`loops_le`**: with `CycDiag`, the classes with a loop of `c_m` are at most `deg Φ_{ℓ^m}(X, X)` in number, at every
  level `p` above the diagonal's leading coefficient (`SquareDiag.diagPoly_map_of_lt`, the square levels included; a
  supersingular class is determined by its `j`-value, `TraceBound.ss_evalAt_injOn`).
* **`serreMoments_of_cycDiag`**: if `CycDiag p ℓ` holds at every large prime `p`, then `SerreMoments ℓ`.

**What it reduces.** Serre's equidistribution for the supersingular networks is reduced to the Hecke relation's diagonal,
an identity about the FLT body's places and modular polynomials with no limit in it.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

noncomputable section

open AlgebraicCurve ModularCurve Filter Topology

namespace RH.PastExtremal.SupersingularSerre

open RH.PastExtremal RH.PastExtremal.TraceBound

/-! ## The class count grows -/

theorem card_sq_roots_le_two {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p)) (hf : f.natDegree = 2) (hf0 : f ≠ 0) :
    Nat.card {x : ZMod p // f.eval x = 0} ≤ 2 := by
  classical
  rw [Nat.card_eq_fintype_card, ← hf]
  calc Fintype.card {x : ZMod p // f.eval x = 0} = (Finset.univ.filter fun x : ZMod p => f.eval x = 0).card :=
        Fintype.card_subtype _
    _ ≤ f.roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0]
        exact (Finset.mem_filter.1 hx).2
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := Polynomial.card_roots' f

theorem nuTwo_le_two (p : ℕ) [Fact p.Prime] : nuTwo p ≤ 2 := by
  have hd : (Polynomial.X ^ 2 + 1 : Polynomial (ZMod p)).natDegree = 2 := by
    compute_degree!
  have h0 : (Polynomial.X ^ 2 + 1 : Polynomial (ZMod p)) ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hd; omega
  have := card_sq_roots_le_two _ hd h0
  unfold nuTwo
  simpa using this

theorem nuThree_le_two (p : ℕ) [Fact p.Prime] : nuThree p ≤ 2 := by
  have hd : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod p)).natDegree = 2 := by
    compute_degree!
  have h0 : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod p)) ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hd; omega
  have := card_sq_roots_le_two _ hd h0
  unfold nuThree
  simpa using this

/-- **The network at level `p ≥ 5` has at least `(p − 1)/12` classes.** -/
theorem card_ssPlaces_ge {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (K : Type*) [Field K] [CharP K p] [IsAlgClosed K]
    [DecidableEq K] [Fintype ↥(ssPlaces p 1 K)] :
    ((p : ℝ) - 1) / 12 ≤ Fintype.card ↥(ssPlaces p 1 K) := by
  classical
  have hp1 : ¬ p ∣ 1 := Nat.Prime.not_dvd_one Fact.out
  have h := card_eq_ssCountFormula_of_ssPlaces p 1 hp1 K (ssPlaces_finite p 1 K).toFinset
    (fun w => Set.Finite.mem_toFinset _)
  have hc : (ssPlaces_finite p 1 K).toFinset.card = Fintype.card ↥(ssPlaces p 1 K) := by
    rw [Set.Finite.card_toFinset]
  rw [hc] at h
  unfold ssCountFormula eichlerMass at h
  rw [ModularCurve.dedekindPsi_one, RH.PastExtremal.TraceBound.nuTwo_one, RH.PastExtremal.TraceBound.nuThree_one] at h
  have h2 : (nuTwo p : ℚ) ≤ 2 := by exact_mod_cast nuTwo_le_two p
  have h3 : (nuThree p : ℚ) ≤ 2 := by exact_mod_cast nuThree_le_two p
  have hq : ((p : ℚ) - 1) / 12 ≤ (Fintype.card ↥(ssPlaces p 1 K) : ℚ) := by
    rw [h]; push_cast; linarith
  have := (Rat.cast_le (K := ℝ)).2 hq
  push_cast at this
  exact this

/-! ## The Hecke relation's diagonal -/

/-- The network's step at `ℓ`, as a real matrix (`count i j` is the `(j, i)` entry of the FLT body's matrix). -/
def ssCnt (p : ℕ) (K : Type*) [Field K] [DecidableEq K] (ℓ : ℕ) [NeZero ℓ] (hα : (heckeAlphaC K 1 ℓ).toRingHom.IsIntegral)
    (hβ : (heckeBetaC K 1 ℓ).toRingHom.IsIntegral) : Matrix ↥(ssPlaces p 1 K) ↥(ssPlaces p 1 K) ℝ :=
  fun i j => (ssHeckeMatrixC p K 1 ℓ hα hβ j i : ℝ)

/-- **The Hecke relation's diagonal at level `p`**: a loop of the cyclic matrix `c_m` of the step at `ℓ` sits at a class
`x` with `Φ_{ℓ^m}(j(x), j(x)) = 0`. Stated, not proved here. -/
def CycDiag (p ℓ : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] [IsAlgClosed K] [CharP K p] [Fintype ↥(ssPlaces p 1 K)]
    [DecidableEq ↥(ssPlaces p 1 K)] [NeZero ℓ] (hα : (heckeAlphaC K 1 ℓ).toRingHom.IsIntegral)
    (hβ : (heckeBetaC K 1 ℓ).toRingHom.IsIntegral) (m : ℕ) [NeZero (ℓ ^ m)] (data : ModularPolynomialData (ℓ ^ m))
    (x : ↥(ssPlaces p 1 K)), 1 ≤ m → cycMat (ℓ : ℝ) (ssCnt p K ℓ hα hβ) m x x ≠ 0 →
      ((diagPoly data).map (Int.castRingHom K)).eval (x.1.evalAt (jGeomGen K 1)) = 0

/-- **With the diagonal of the Hecke relation the loops are bounded**, by the degree of `Φ_{ℓ^m}(X, X)`, at every level
`p ≥ 5` above the diagonal's leading coefficient. -/
theorem loops_le {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (K : Type) [Field K] [DecidableEq K] [IsAlgClosed K] [CharP K p]
    [Fintype ↥(ssPlaces p 1 K)] [DecidableEq ↥(ssPlaces p 1 K)] {ℓ : ℕ} [NeZero ℓ] (hℓ : 2 ≤ ℓ)
    (hα : (heckeAlphaC K 1 ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC K 1 ℓ).toRingHom.IsIntegral) (hD : CycDiag p ℓ)
    {m : ℕ} (hm : 1 ≤ m) [NeZero (ℓ ^ m)] (data : ModularPolynomialData (ℓ ^ m))
    (hlc : (diagPoly data).leadingCoeff.natAbs < p) :
    (Finset.univ.filter fun x => cycMat (ℓ : ℝ) (ssCnt p K ℓ hα hβ) m x x ≠ 0).card ≤ (diagPoly data).natDegree := by
  have h2 : 2 ≤ ℓ ^ m := le_trans hℓ (Nat.le_self_pow (by omega) ℓ)
  obtain ⟨hD0, hDdeg⟩ := SquareDiag.diagPoly_map_of_lt h2 data K p hlc
  set D := (diagPoly data).map (Int.castRingHom K)
  set S := Finset.univ.filter fun x => cycMat (ℓ : ℝ) (ssCnt p K ℓ hα hβ) m x x ≠ 0
  have hmaps : ∀ x ∈ S, x.1.evalAt (jGeomGen K 1) ∈ D.roots.toFinset := fun x hx =>
    Multiset.mem_toFinset.2 ((Polynomial.mem_roots hD0).2 (hD K hα hβ m data x hm (Finset.mem_filter.1 hx).2))
  have hinj : Set.InjOn (fun x : ↥(ssPlaces p 1 K) => x.1.evalAt (jGeomGen K 1)) S := by
    intro x _ y _ h
    exact Subtype.ext (ss_evalAt_injOn hp5 x.2 y.2 h)
  calc S.card ≤ D.roots.toFinset.card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ ≤ D.roots.card := Multiset.toFinset_card_le _
    _ ≤ D.natDegree := Polynomial.card_roots' D
    _ = (diagPoly data).natDegree := hDdeg

/-! ## The sequence of networks -/

/-- The `j`-th level: the least prime at least `j + ℓ + 5`. -/
def level (ℓ j : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (j + ℓ + 5))

theorem level_prime (ℓ j : ℕ) : (level ℓ j).Prime := (Nat.find_spec (Nat.exists_infinite_primes (j + ℓ + 5))).2

theorem le_level (ℓ j : ℕ) : j + ℓ + 5 ≤ level ℓ j := (Nat.find_spec (Nat.exists_infinite_primes (j + ℓ + 5))).1

/-- A valuation ring of `ℚ̄` over the `j`-th level. -/
def vring (ℓ j : ℕ) : ValuationSubring (AlgebraicClosure ℚ) :=
  Classical.choose (ValuationSubring.exists_liesOverPrime (L := AlgebraicClosure ℚ) (level_prime ℓ j))

theorem vring_spec (ℓ j : ℕ) : (vring ℓ j).LiesOverPrime (level ℓ j) :=
  Classical.choose_spec (ValuationSubring.exists_liesOverPrime (L := AlgebraicClosure ℚ) (level_prime ℓ j))

/-- The residue field at the `j`-th level. -/
abbrev fld (ℓ j : ℕ) : Type := IsLocalRing.ResidueField (vring ℓ j)

/-- The classes at the `j`-th level. -/
abbrev vert (ℓ j : ℕ) : Type := ↥(ssPlaces (level ℓ j) 1 (fld ℓ j))

instance (ℓ j : ℕ) : Fact (level ℓ j).Prime := ⟨level_prime ℓ j⟩

instance (ℓ j : ℕ) : DecidableEq (fld ℓ j) := Classical.decEq _

instance (ℓ j : ℕ) : IsAlgClosed (fld ℓ j) := RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed _

instance (ℓ j : ℕ) : CharP (fld ℓ j) (level ℓ j) :=
  ValuationSubring.charP_residueField_of_liesOverPrime_def (level_prime ℓ j) (vring_spec ℓ j)

instance (ℓ j : ℕ) : Fintype (vert ℓ j) := (ssPlaces_finite (level ℓ j) 1 (fld ℓ j)).fintype

instance (ℓ j : ℕ) : DecidableEq (vert ℓ j) := Classical.decEq _

theorem integralα (ℓ : ℕ) [NeZero ℓ] (j : ℕ) : (heckeAlphaC (fld ℓ j) 1 ℓ).toRingHom.IsIntegral :=
  RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional (fld ℓ j) 1 ℓ

theorem integralβ (ℓ : ℕ) [NeZero ℓ] (j : ℕ) : (heckeBetaC (fld ℓ j) 1 ℓ).toRingHom.IsIntegral :=
  RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional (fld ℓ j) 1 ℓ

theorem exists_net (ℓ : Nat.Primes) (j : ℕ) :
    ∃ F : YangMills.HalfStepFamily (vert ℓ j), F.q = ℓ ∧
      (∀ x y, (F.count x y : ℤ) = ssHeckeMatrixC (level ℓ j) (fld ℓ j) 1 ℓ (integralα ℓ j) (integralβ ℓ j) y x) ∧
      F.Ramanujan := by
  have hℓp : (ℓ : ℕ) ≠ level ℓ j := by have := le_level ℓ j; omega
  obtain ⟨F, h1, h2, -, h4⟩ := RH.FltInputs.ramanujan_every_level (level ℓ j) (level_prime ℓ j) (vring ℓ j)
    (vring_spec ℓ j) ℓ hℓp (integralα ℓ j) (integralβ ℓ j)
  exact ⟨F, h1, h2, h4⟩

/-- The Ramanujan network at the `j`-th level. -/
def net (ℓ : Nat.Primes) (j : ℕ) : YangMills.HalfStepFamily (vert ℓ j) := Classical.choose (exists_net ℓ j)

theorem cntMat_net (ℓ : Nat.Primes) (j : ℕ) :
    cntMat (net ℓ j) = ssCnt (level ℓ j) (fld ℓ j) ℓ (integralα ℓ j) (integralβ ℓ j) := by
  ext x y
  have h := (Classical.choose_spec (exists_net ℓ j)).2.1 x y
  unfold cntMat ssCnt
  exact_mod_cast h

/-- **Serre's moments for the supersingular networks from the Hecke relation's diagonal.** If `CycDiag p ℓ` holds at every
large prime `p`, the Ramanujan networks of degree `ℓ` at the levels `p_j` have Serre's law in the limit. -/
theorem serreMoments_of_cycDiag (ℓ : Nat.Primes) (hD : ∀ᶠ p in atTop, p.Prime → CycDiag p ℓ) :
    SerreMoments ℓ := by
  have hℓ2 : 2 ≤ (ℓ : ℕ) := ℓ.2.two_le
  haveI : NeZero (ℓ : ℕ) := ⟨ℓ.2.ne_zero⟩
  have hlev : Tendsto (level ℓ) atTop atTop :=
    tendsto_atTop_mono (fun j => le_trans (show id j ≤ j + ℓ + 5 by simp; omega) (le_level ℓ j)) tendsto_id
  refine serreMoments_of_loops hℓ2 (vert ℓ) (net ℓ) (fun j => (Classical.choose_spec (exists_net ℓ j)).1)
    (fun j => (Classical.choose_spec (exists_net ℓ j)).2.2) ?_ ?_
  · -- the class count tends to infinity
    refine tendsto_atTop_mono (fun j => card_ssPlaces_ge (le_trans (by omega) (le_level ℓ j)) (fld ℓ j)) ?_
    have : Tendsto (fun j => ((level ℓ j : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hlev
    have h0 := (tendsto_atTop_add_const_right atTop (-1 : ℝ) this).atTop_div_const (by norm_num : (0 : ℝ) < 12)
    refine h0.congr fun j => ?_
    ring
  · intro m hm
    haveI : NeZero ((ℓ : ℕ) ^ m) := ⟨pow_ne_zero _ ℓ.2.ne_zero⟩
    obtain ⟨data⟩ := nonempty_modularPolynomialData ((ℓ : ℕ) ^ m)
    refine ⟨(diagPoly data).natDegree, ?_⟩
    have hbig : ∀ᶠ j in atTop, (diagPoly data).leadingCoeff.natAbs < level ℓ j :=
      hlev.eventually_gt_atTop _
    have hD' : ∀ᶠ j in atTop, CycDiag (level ℓ j) ℓ :=
      (hlev.eventually hD).mono fun j h => h (level_prime ℓ j)
    filter_upwards [hbig, hD'] with j hj hDj
    rw [cntMat_net]
    exact loops_le (le_trans (by omega) (le_level ℓ j)) (fld ℓ j) hℓ2 (integralα ℓ j) (integralβ ℓ j) hDj hm data hj

end RH.PastExtremal.SupersingularSerre

#print axioms RH.PastExtremal.SupersingularSerre.card_ssPlaces_ge
#print axioms RH.PastExtremal.SupersingularSerre.loops_le
#print axioms RH.PastExtremal.SupersingularSerre.serreMoments_of_cycDiag
