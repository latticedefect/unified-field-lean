import Vendor.Whole.Dec29.Sym10Weil.OnU
import Vendor.Whole.Dec29.Sym10Weil.Geometry
import Vendor.Whole.Dec29.RamanujanTau.Comparison
import Weil.FieldTheory.IsAlgClosed.Classification

/-!
# Deligne's bound for `τ`: `|τ(p)| ≤ 2p^{11/2}` at every prime

Tom, 2026-12-29: "Go after Sym¹⁰".

At a prime `p ≥ 5`, on the surface `U = {4A³ + 27B² ≠ 0}` over `𝔽_p`, take `ℓ = 2`, the monodromy
`σ : π₁(U, x̄) → GL₂(ℚ₂)` of the universal curve (`RH.WeilFamily.exists_monodromy_rep_frobenius`) and its weight-0 twist
`ρ = Sym¹⁰ σ ⊗ det σ⁻⁵` (`RH.SymPower.sym10Weight0`). Then:

1. **point side** (`towerSum_eq_pow_mul_pointSum`): `towerSum p N = p^{5N} · Σ_{deg y ∣ N} deg y · Tr ρ(F_y)^{N/deg y}`.
   The trace of `ρ(F_y)^m` is `h₁₀(s_m(a_y, q_y), q_y^m)/q_y^{5m}` (`RH.SymPower.trace_sym10Weight0`, Cayley–Hamilton
   `RH.WeilFamily.trace_pow_fin_two`), `q_y^{N/deg y} = p^N`, and the tower sum is the same orbit sum without the twist
   (`RH.WeilFamily.towerPointOrbits`);
2. **trace formula** on `U` (`RH.Sym10Weil.pointSum_eq_alternating_U`) with `Hⁱ_c = 0` for `i < 0` and `i > 4`
   (`isZero_h_c_U_of_neg`, `isZero_h_c_U_of_four_lt`), read in `ℂ` along `ι : ℚ₂ → ℂ` (`map_alternating_eq`);
3. **Weil II** (`LAdicSheaf.weightBound`, its hypothesis `RH.Sym10Weil.exists_sym10_hasDeligneConclusions`): the eigenvalues
   `z` on `Hⁱ_c` have `‖z‖ = p^{w/2}`, `w ≤ i`; the untwisted ones `p⁵z` have `‖p⁵z‖ ≤ p^{5 + i/2}` (`norm_le_of_weight`);
4. **the tower** (`RH.TowerShape.towerLefschetz`): `towerSum p N = (pᴺ − 1)(−1 − γ₁ᴺ − γ₂ᴺ)`, `γ₁ + γ₂ = τ(p)`,
   `γ₁γ₂ = p¹¹`;
5. **the comparison** (`RH.RamanujanTau.tau_bound_of_traces`): `‖γ₁ + γ₂‖ ≤ 2p^{11/2}`.

* **`ramanujan_tau_of_towerLefschetz`**: `|τ(p)| ≤ 2p^{11/2}` for `p ≥ 5`, given `TowerLefschetz p`;
* **`deligneBound_of_towerLefschetz`**: `RH.Rank16Holonomy.DeligneBound`, with `p = 2, 3` from
  `RH.TowerCancellation.deligne_two_three`, given `TowerLefschetz p` at every `p ≥ 5`.

`TowerLefschetz p` is `RH.TowerShape.towerLefschetz p h5`, proved with no hypothesis. It is a hypothesis here only because
the two cones cannot be loaded into one environment: `TowerShape.Proved` imports grh-compact's `Lib.Cohomology.Etale.Defs`
(through `TowerShape.Final`, `DeuringQ`), whose root-level `reprMap` collides with the AxiomWeil port's root-level
`reprMap` (`StacksFrontier.RingTheory.CompleteLocalRing.Noetherian.LeadingTerm`).
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Stacks.Frobenius Polynomial Finset
open RH.WeilFamily RH.Sym10Weil

namespace RH.RamanujanTau

attribute [local instance] isRightAdjoint_levels hasWeakSheafify_over_levels hasWeakSheafify_levels
  HasDerivedCategory.standard

/-! ## The cohomology side, read in `ℂ` -/

/-- A finsum over `ℤ` supported in `[0, 4]` is the sum over `range 5`. -/
theorem finsum_int_eq_sum_range_five {R : Type*} [AddCommMonoid R] (G : ℤ → R)
    (hG : ∀ i : ℤ, (i < 0 ∨ 4 < i) → G i = 0) : ∑ᶠ i : ℤ, G i = ∑ n ∈ range 5, G n := by
  rw [finsum_eq_sum_of_support_subset G (s := (range 5).map Nat.castEmbedding) ?_, Finset.sum_map]
  · rfl
  · intro i hi
    rw [Function.mem_support] at hi
    by_cases hneg : i < 0
    · exact absurd (hG i (Or.inl hneg)) hi
    by_cases h4 : 4 < i
    · exact absurd (hG i (Or.inr h4)) hi
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ i)
    simp only [Finset.coe_map, Nat.castEmbedding, Set.mem_image, Finset.mem_coe, Finset.mem_range,
      Function.Embedding.coeFn_mk]
    exact ⟨n, by omega, rfl⟩

/-- **The alternating trace in `ℂ`**: if `Vᵢ = 0` outside `0 ≤ i ≤ 4`, then
`ι(Σᵢ (−1)ⁱ Tr(Fᵢᴺ)) = Σ_{i < 5} (−1)ⁱ Σ_{z ∈ roots ι(charpoly Fᵢ)} zᴺ`. -/
theorem map_alternating_eq {K : Type*} [Field K] (V : ℤ → ModuleCat K) (F : ∀ i, V i ⟶ V i)
    [∀ i, FiniteDimensional K (V i)] (hz : ∀ i : ℤ, (i < 0 ∨ 4 < i) → Subsingleton (V i)) (ι : K →+* ℂ)
    (N : ℕ) :
    ι (∑ᶠ i : ℤ, (if Even i then (1 : K) else -1) * LinearMap.trace K _ ((F i).hom ^ N)) =
      ∑ n ∈ range 5, (-1 : ℂ) ^ n * ((((F n).hom.charpoly).map ι).roots.map (· ^ N)).sum := by
  rw [finsum_int_eq_sum_range_five _ (fun i hi => ?_), map_sum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, map_trace_pow_eq_sum_roots_map_pow ι (F n).hom N]
    congr 1
    rcases Nat.even_or_odd n with h | h
    · rw [if_pos (Int.even_coe_nat n |>.2 h), h.neg_one_pow, map_one]
    · rw [if_neg (fun h' => (Nat.not_even_iff_odd.2 h) ((Int.even_coe_nat n).1 h')), h.neg_one_pow, map_neg,
        map_one]
  · have := hz i hi
    rw [show (F i).hom ^ N = 0 from LinearMap.ext fun _ => Subsingleton.elim _ _, map_zero, mul_zero]

/-- **Weil II's weights, untwisted**: if `g` is mixed of weight `≤ n` along `ι` for `q = p`, every `p⁵z`, `z` a root of
`ι(charpoly g)`, has `‖p⁵z‖ ≤ p^{5 + n/2}`. -/
theorem norm_le_of_weight {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (p : ℕ)
    (hp : 1 ≤ p) (ι : K →+* ℂ) (n : ℕ) (g : Module.End K V)
    (h : IsCharpolyMixedOfWeightLE (p ^ 1) ι (n : ℤ) g) :
    ∀ z ∈ ((g.charpoly.map ι).roots.map fun w => (p : ℂ) ^ 5 * w), ‖z‖ ≤ (p : ℝ) ^ ((5 : ℝ) + n / 2) := by
  intro z hz
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
  obtain ⟨e, he, hne⟩ := RH.TauWeilII.norm_of_mem_roots h w hw
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  rw [norm_mul, norm_pow, Complex.norm_natCast, hne, Nat.cast_pow, pow_one, ← Real.rpow_natCast,
    ← Real.rpow_add hp0]
  apply Real.rpow_le_rpow_of_exponent_le hp1
  have : (e : ℝ) ≤ n := by exact_mod_cast he
  push_cast
  linarith

/-! ## The point side -/

/-- **The tower sum is `p^{5N}` times the point side of the twisted `Sym¹⁰`**: for `σ` with the Frobenius traces and
determinants of the monodromy and `ρ = sym10Weight0 ∘ σ`, `towerSum p N = p^{5N} · pointSum ρ N`. -/
theorem towerSum_eq_pow_mul_pointSum (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (ℓ : ℕ) [Fact ℓ.Prime]
    (x : GeometricPoint (UBase (ZMod p)))
    (σ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin 2) ℚ_[ℓ]) (htr : MonodromyFrobeniusTrace p ℓ x σ)
    (hdet : ∀ y : closedPoints (UBase (ZMod p)),
      (σ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).det =
        ((Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ) : ℚ_[ℓ]))
    (N : ℕ) (hN : 1 ≤ N) :
    ((RH.TowerCancellation.towerSum p N : ℤ) : ℚ_[ℓ]) =
      (p : ℚ_[ℓ]) ^ (5 * N) *
        RH.TauWeilII.pointSum ℓ (UToSpec (ZMod p)) x ((RH.SymPower.sym10Weight0 ℚ_[ℓ]).comp σ) N := by
  have hT := towerPointOrbits p ℓ hp N hN
  unfold TowerPointOrbits at hT
  rw [hT]
  unfold RH.TauWeilII.pointSum
  rw [finsum_cond_eq_sum_of_cond_iff _ (fun {y} _ => mem_orbitFinset_iff p N hN y),
    finsum_cond_eq_sum_of_cond_iff _ (fun {y} _ => mem_orbitFinset_iff p N hN y), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hd : degU p y ∣ N := (mem_orbitFinset_iff p N hN y).2 hy
  have := finite_residueField_U p y
  set m := N / degU p y
  set g := geometricFrobeniusFamily (UToSpec (ZMod p)) x y
  set q : ℤ := (Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ)
  have hq : (q : ℚ_[ℓ]) ^ m = (p : ℚ_[ℓ]) ^ N := by
    have hc := natCard_residueField_eq_natCard_pow_residueDegree (UToSpec (ZMod p)) y.1
    rw [Nat.card_zmod] at hc
    simp only [q, hc]
    push_cast
    rw [← pow_mul, Nat.mul_div_cancel' hd]
  have hpow : ((RH.SymPower.sym10Weight0 ℚ_[ℓ]).comp σ g).val ^ m =
      (RH.SymPower.sym10Weight0 ℚ_[ℓ] (σ g ^ m) : Matrix (Fin (10 + 1)) (Fin (10 + 1)) ℚ_[ℓ]) := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, MonoidHom.comp_apply, map_pow]
  have ht : ((σ g ^ m : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).trace =
      ((RH.TowerCancellation.powSum (curveAtPoint (ZMod p) y.1).traceOfFrobenius q m : ℤ) : ℚ_[ℓ]) := by
    rw [Units.val_pow_eq_pow_val]
    exact trace_pow_fin_two _ _ _ (htr y) (hdet y) m
  have hdm : ((σ g ^ m : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).det = ((q ^ m : ℤ) : ℚ_[ℓ]) := by
    rw [Units.val_pow_eq_pow_val, Matrix.det_pow, hdet y, Int.cast_pow]
  have hp0 : (p : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [hpow, RH.SymPower.trace_sym10Weight0 _ _ _ ht hdm]
  push_cast
  rw [hq]
  field_simp
  ring

/-! ## Deligne's bound -/

/-- The roots `γ₁, γ₂` of `X² − tX + d` in `ℂ`. -/
theorem exists_roots_complex (t d : ℂ) : ∃ γ₁ γ₂ : ℂ, γ₁ + γ₂ = t ∧ γ₁ * γ₂ = d := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - 4 * d) (by norm_num : 0 < 2)
  exact ⟨(t + s) / 2, (t - s) / 2, by ring, by linear_combination (-1 / 4 : ℂ) * hs⟩

/-- An embedding `ℚ₂ → ℂ` (`#ℚ₂ ≤ 𝔠`, the Weil port's `RingHom.exists_comp_algebraMap_eq_of_countable`). -/
theorem nonempty_padic_two_complex : Nonempty (ℚ_[2] →+* ℂ) :=
  ⟨(RingHom.exists_comp_algebraMap_eq_of_countable (K := ℚ) (L := ℚ_[2]) (Padic.cardinalMk_le_continuum 2)
    (Rat.castHom ℂ)).choose⟩

/-- **Ramanujan's conjecture for `τ` at `p ≥ 5`** (Deligne) from the tower identity at `p`: `|τ(p)| ≤ 2p^{11/2}`.
The tower identity is `RH.TowerShape.towerLefschetz p h5` (proved, `Vendor/Whole/Dec29/TowerShape/Proved.lean`). -/
theorem ramanujan_tau_of_towerLefschetz (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p)
    (hT : RH.TowerCancellation.TowerLefschetz p) :
    |(RH.Rank16Holonomy.tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) := by
  have hℓp : (2 : ℕ) ≠ p := by omega
  obtain ⟨ι⟩ := nonempty_padic_two_complex
  have : Nonempty (PrimeSpectrum (Coord (ZMod p))) := inferInstance
  let x : GeometricPoint (UBase (ZMod p)) := geometricPointAt (UBase (ZMod p)) this.some
  obtain ⟨σ, -, htr, hdet, hρc, -, hD⟩ := exists_sym10_hasDeligneConclusions p h5 2 hℓp x
  let ρ := (RH.SymPower.sym10Weight0 ℚ_[2]).comp σ
  let kbar := AlgebraicClosure (ZMod p)
  let V : ℤ → ModuleCat ℚ_[2] := fun i =>
    LAdicSheaf.rationalGeometricCompactlySupportedCohomology (siteU (ZMod p)) (UObj (ZMod p)) 2 (UToSpec (ZMod p))
      (compactU (ZMod p)) kbar (LAdicSheaf.representationSheaf (siteU (ZMod p)) (UObj (ZMod p)) x ρ hρc) i
  let F : ∀ i, V i ⟶ V i := fun i =>
    LAdicSheaf.rationalGeometricCompactlySupportedFrobenius (siteU (ZMod p)) (UObj (ZMod p)) 2 (UToSpec (ZMod p))
      (compactU (ZMod p)) kbar p 1 (card_zmod_pow_one p)
      (LAdicSheaf.representationSheaf (siteU (ZMod p)) (UObj (ZMod p)) x ρ hρc) i
  have hfd : ∀ i, FiniteDimensional ℚ_[2] (V i) := fun i =>
    LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology (siteU (ZMod p)) 2 kbar p 1
      (card_zmod_pow_one p) hℓp (UObj (ZMod p)) (UToSpec (ZMod p)) (compactU (ZMod p)) _ i
  have hz : ∀ i : ℤ, (i < 0 ∨ 4 < i) → Subsingleton (V i) := by
    rintro i (hi | hi)
    · exact ModuleCat.subsingleton_of_isZero (isZero_h_c_U_of_neg p 2 kbar _ i hi)
    · exact ModuleCat.subsingleton_of_isZero (isZero_h_c_U_of_four_lt p 2 kbar _ i hi)
  have hW := (LAdicSheaf.weightBound (siteU (ZMod p)) 2 kbar p 1 (card_zmod_pow_one p) hℓp (UObj (ZMod p))
    (UToSpec (ZMod p)) (compactU (ZMod p)) x ρ hρc hD).1
  let M : ℕ → Multiset ℂ := fun n => (((F n).hom.charpoly).map ι).roots.map fun w => (p : ℂ) ^ 5 * w
  have hw : ∀ i ∈ range 5, ∀ z ∈ M i, ‖z‖ ≤ (p : ℝ) ^ ((5 : ℝ) + i / 2) := fun n _ =>
    norm_le_of_weight p (by omega) ι n (F n).hom (hW n ι)
  obtain ⟨γ₁, γ₂, hs, hm⟩ := exists_roots_complex ((RH.Rank16Holonomy.tau p : ℤ) : ℂ) (((p : ℤ) ^ 11 : ℤ) : ℂ)
  have htr' : ∀ N : ℕ, 1 ≤ N → ∑ i ∈ range 5, (-1) ^ i * ((M i).map fun z => z ^ N).sum =
      -(((p : ℂ) ^ N - 1) * (1 + γ₁ ^ N + γ₂ ^ N)) := by
    intro N hN
    have key : ι (RH.TauWeilII.pointSum 2 (UToSpec (ZMod p)) x ρ N) =
        ∑ n ∈ range 5, (-1 : ℂ) ^ n * ((((F n).hom.charpoly).map ι).roots.map (· ^ N)).sum := by
      rw [pointSum_eq_alternating_U p 2 hℓp kbar x ρ hρc N (by omega)]
      exact map_alternating_eq V F hz ι N
    have hM : ∀ n, ((M n).map fun z => z ^ N).sum =
        (p : ℂ) ^ (5 * N) * ((((F n).hom.charpoly).map ι).roots.map (· ^ N)).sum := by
      intro n
      simp only [M, Multiset.map_map, Function.comp_def, mul_pow, ← pow_mul]
      rw [Multiset.sum_map_mul_left]
    have htow := towerSum_eq_pow_mul_pointSum p h5 2 x σ htr hdet N hN
    have hL := hT N hN
    have hpow := RH.TowerCancellation.powSum_eq (RH.Rank16Holonomy.tau p) ((p : ℤ) ^ 11) γ₁ γ₂ hs hm N
    simp_rw [hM]
    calc ∑ i ∈ range 5, (-1 : ℂ) ^ i * ((p : ℂ) ^ (5 * N) *
          ((((F i).hom.charpoly).map ι).roots.map (· ^ N)).sum)
        = (p : ℂ) ^ (5 * N) * ι (RH.TauWeilII.pointSum 2 (UToSpec (ZMod p)) x ρ N) := by
          rw [key, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = ι ((RH.TowerCancellation.towerSum p N : ℤ) : ℚ_[2]) := by
          rw [htow, map_mul, map_pow, map_natCast]
      _ = -(((p : ℂ) ^ N - 1) * (1 + γ₁ ^ N + γ₂ ^ N)) := by
          rw [map_intCast, hL]
          push_cast
          rw [hpow]
          ring
  have hb := tau_bound_of_traces p (by omega) γ₁ γ₂ M hw htr'
  rw [hs, Complex.norm_intCast] at hb
  exact hb

/-- **`DeligneBound` from the tower identity**: `|τ(p)| ≤ 2p^{11/2}` at every prime `p`
(`ramanujan_tau_of_towerLefschetz` for `p ≥ 5`, `RH.TowerCancellation.deligne_two_three` for `p = 2, 3`), given
`TowerLefschetz p` at every `p ≥ 5` (`RH.TowerShape.towerLefschetz`). -/
theorem deligneBound_of_towerLefschetz
    (hT : ∀ p : ℕ, ∀ hp : p.Prime, 5 ≤ p → @RH.TowerCancellation.TowerLefschetz p ⟨hp⟩) :
    RH.Rank16Holonomy.DeligneBound := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  by_cases h5 : 5 ≤ p
  · exact ramanujan_tau_of_towerLefschetz p h5 (hT p hp h5)
  · have : p = 2 ∨ p = 3 := by
      interval_cases p <;> simp_all <;> norm_num at hp
    rw [RH.TowerCancellation.deligne_at_iff]
    rcases this with rfl | rfl
    · exact RH.TowerCancellation.deligne_two_three.1
    · exact RH.TowerCancellation.deligne_two_three.2

end RH.RamanujanTau
