import Vendor.Whole.Dec27.SyntheticRR.ArtinAlpoge
import Vendor.Whole.Dec27.SyntheticRR.DirichletOdd
import Vendor.Whole.Dec25.GrassmannLevels.Levels
import Vendor.Whole.Dec24.FieldWeilLevels.Levels

/-!
# The legs of the shtuka on the Artin operator: Grassmann levels, and the trace formula on a χ-block (2026-12-27)

Tom, 2026-12-27: "and how does this wire to the shtukas amplitudhreudon".

The tree's shtuka over `Spec ℤ` has the primes as legs and `∞` as a leg (`RH.BsdRank.quotShtuka`,
`FrobeniusModuli.frobShtuka`), and OpenAI's `H¹` sits on it with Frobenius at `q` as the flow by `log q`
(`RH.SyntheticRR.h1_echo_graph`, `laplace_seamOf_heckeW`). What a representation puts at a leg is its Euler factor: by
`euler_alpoge`, at the prime `p` it is `det(1 − z F)` with `F` Frobenius on the inertia invariants. Two joins.

**Each leg is an alternating sum over the Grassmann levels.** `det(1 − z M) = Σ_k (−1)^k z^k tr ∧^k M` for every square
`M` (`det_one_sub_smul_levels`, from the tree's `RH.GrassmannLevels.trace_compound_eq_esym`), so every Alpöge Euler factor of
every `ρ` is `Σ_k (−1)^k z^k tr ∧^k F`: Frobenius on the Plücker coordinates of `Gr(k, V^{I})` (`eulerFactor_levels`). The
tree's `eulerDet_eq_sum_trace_compound` is the trivial representation over a set of primes, the torus element `p ↦ p^{−s}`.

**The trace formula on a χ-block.** For a real primitive Dirichlet character `χ` with root number `1`, the tree's explicit
formula (`RH.FieldWeilLevels.explicit_formula_chi`) has on one side the legs, the comb `Σ_n Λ(n) χ(n) n^{−½} A_g(log n)` of
Frobenius traces `χ(p^j) log p` at the primes and the arch term at `∞`, and on the other the zeros of `Ξ_χ` with their
divisor. Every zero of `Ξ_χ` is a zero of `L(χ, s)` in the strip and its multiplicity is the order of `L(χ, ·)`, which is
OpenAI's multiplicity at `χ` (`order_galRep`, `mult_chiChar`). So **χ's Weil form is the sum over the χ-block of OpenAI's
Artin operator of `ℚ(ζ_N)`, each index weighted by OpenAI's multiplicity times `Re Z_g` at its ordinate**
(`weilFormL_eq_chiBlock`): the Lefschetz formula of the shtuka on the χ-part of OpenAI's cohomology. For `ℚ(i)`, `ℚ(√−3)`,
`ℚ(√5)`: `weilFormChi_eq_chiBlock`, `weilFormChi3_eq_chiBlock`, `weilFormChi5_eq_chiBlock`.
-/

open Filter Topology NumberField IsDedekindDomain
open Matrix OAI.NumberTheory.Transcendence
open Alpoge.ArtinHolomorphy.ArtinLSeries

namespace RH.SyntheticRR.ArtinLegs

/-! ## Each leg is an alternating sum over the Grassmann levels -/

theorem det_one_sub_smul_eq_eval {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    (1 - z • M).det = M.charpolyRev.eval z := by
  rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> ring

/-- **`det(1 − z M) = Σ_k (−1)^k z^k tr ∧^k M`**: the determinant is the alternating sum over the Grassmann levels of
the trace on the Plücker coordinates. -/
theorem det_one_sub_smul_levels {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    (1 - z • M).det = ∑ k ∈ Finset.range (n + 1), (-1) ^ k * z ^ k * (M.compound k).trace := by
  rw [det_one_sub_smul_eq_eval, Polynomial.eval_eq_sum_range' (n := n + 1)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [RH.GrassmannLevels.trace_compound_eq_esym, RH.WalkCounts.esym]
    have h1 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
    calc M.charpolyRev.coeff k * z ^ k = ((-1 : ℂ) ^ k * (-1) ^ k) * (M.charpolyRev.coeff k * z ^ k) := by
          rw [h1, one_mul]
      _ = (-1) ^ k * z ^ k * ((-1) ^ k * M.charpolyRev.coeff k) := by ring
  · have h := Polynomial.reverse_natDegree_le M.charpoly
    rw [Matrix.reverse_charpoly] at h
    have hc : M.charpoly.natDegree = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    omega

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **Every Alpöge Euler factor is an alternating sum over the Grassmann levels of Frobenius**: at a prime `Q` above `v`
with Frobenius `σ`, in a basis of the inertia invariants, `P(z) = Σ_k (−1)^k z^k tr ∧^k [ρ(σ)]`. -/
theorem eulerFactor_levels (ρ : Representation ℂ Gal(K/ℚ) V) (v : HeightOneSpectrum (𝓞 ℚ)) (P : ℂ → ℂ)
    (hP : IsEulerFactor ρ v P) :
    ∃ (Q : Ideal (𝓞 K)) (σ : K ≃ₐ[ℚ] K), IsFrobeniusAt v σ Q ∧
      ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ (inertiaInvariants ρ Q)) (A : Module.End ℂ (inertiaInvariants ρ Q)),
        (∀ x, (A x : V) = ρ σ x) ∧
        ∀ z : ℂ, P z = ∑ k ∈ Finset.range (n + 1), (-1) ^ k * z ^ k * ((LinearMap.toMatrix b b A).compound k).trace := by
  obtain ⟨Q, -, -, σ, hσ, A, hA, hPA⟩ := hP
  let b := Module.finBasis ℂ (inertiaInvariants ρ Q)
  refine ⟨Q, σ, hσ, _, b, A, hA, fun z => ?_⟩
  rw [hPA z, ← LinearMap.det_toMatrix b, map_sub, map_smul, LinearMap.toMatrix_one]
  exact det_one_sub_smul_levels _ z

/-! ## The trace formula on a χ-block -/

section TraceFormula

open RH.Thesis RH.FieldWeilLevels RH.FieldWeilLevels.Xi RH.FieldWeilLevels.Formula RH.FieldWeilLevels.LChi
open RH.FieldWeilLevels.ExplicitFormulaWindows
open RH.OpenAIERH.Join (Kc)
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

theorem Ξχ_eq_zero_iff (hR : RealPrim χ) {s : ℂ} (hs : 0 < s.re) :
    Ξχ χ s = 0 ↔ DirichletCharacter.LFunction χ s = 0 := by
  unfold Ξχ
  rw [div_eq_zero_iff, or_iff_left (mul_ne_zero two_ne_zero (Fχ_zero_ne hR)), Fχ_eq_zero_iff,
    DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (.inr (level_ne_one χ hR.ne_one)),
    div_eq_zero_iff, or_iff_left (RH.SyntheticRR.DirichletF.gammaFactor_ne_zero χ hs)]

theorem differentiableAt_gammaFactor {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ) s := by
  rcases χ.even_or_odd with heven | hodd
  · have : DirichletCharacter.gammaFactor χ = Complex.Gammaℝ := funext heven.gammaFactor_def
    rw [this]; exact ArtinBridge.differentiableAt_Gammaℝ hs
  · have : DirichletCharacter.gammaFactor χ = fun t => Complex.Gammaℝ (t + 1) := funext hodd.gammaFactor_def
    rw [this]
    exact (ArtinBridge.differentiableAt_Gammaℝ (by simp; linarith)).comp s (differentiableAt_id.add_const 1)

/-- **The order of `Ξ_χ` is the order of `L(χ, ·)`** on `Re s > 0`. -/
theorem analyticOrderAt_Ξχ (hR : RealPrim χ) {s : ℂ} (hs : 0 < s.re) :
    analyticOrderAt (Ξχ χ) s = analyticOrderAt (DirichletCharacter.LFunction χ) s := by
  set c : ℂ := (2 * Fχ χ 0)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero (Fχ_zero_ne hR))
  set u : ℂ → ℂ := fun t => c * Complex.exp (halfLog N * t) * DirichletCharacter.gammaFactor χ t with hu
  have hloc : Ξχ χ =ᶠ[𝓝 s] u * DirichletCharacter.LFunction χ := by
    have hU : IsOpen {t : ℂ | 0 < t.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hU.mem_nhds hs] with t ht
    have hγ := RH.SyntheticRR.DirichletF.gammaFactor_ne_zero χ (s := t) ht
    have h1 : Ξχ χ t = c * Fχ χ t := by unfold Ξχ; rw [div_eq_mul_inv, mul_comm]
    have h3 : DirichletCharacter.completedLFunction χ t =
        DirichletCharacter.gammaFactor χ t * DirichletCharacter.LFunction χ t := by
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ t (.inr (level_ne_one χ hR.ne_one))]
      field_simp
    rw [Pi.mul_apply, h1, Fχ, h3]
    simp only [hu]
    ring
  have huan : AnalyticAt ℂ u s := by
    have hU : IsOpen {t : ℂ | 0 < t.re} := isOpen_lt continuous_const Complex.continuous_re
    refine DifferentiableOn.analyticAt (fun t ht => ?_) (hU.mem_nhds hs)
    exact (((differentiableAt_const c).mul ((differentiableAt_id.const_mul _).cexp)).mul
      (differentiableAt_gammaFactor ht)).differentiableWithinAt
  have hune : u s ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc (Complex.exp_ne_zero _)) (RH.SyntheticRR.DirichletF.gammaFactor_ne_zero χ hs)
  have hLan : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s :=
    (DirichletCharacter.differentiable_LFunction hR.ne_one).analyticAt s
  rw [analyticOrderAt_congr hloc, analyticOrderAt_mul huan hLan, huan.analyticOrderAt_eq_zero.mpr hune, zero_add]

/-- **The divisor of `Ξ_χ` is OpenAI's multiplicity at `χ`**, in the strip. -/
theorem xiDivisor_eq_mult (hR : RealPrim χ) {w : Weights} (hF : Spectral.Formula w (Kc N)) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    letI := zeroData hR
    xiDivisor (Ξχ χ) s = (Spectral.mult (ArtinBridge.chiChar N χ) s : ℤ) := by
  letI := zeroData hR
  have han : AnalyticAt ℂ (Ξχ χ) s := (xi_differentiable (Ξχ χ)).analyticAt s
  have hmero : MeromorphicOn (Ξχ χ) (Set.univ : Set ℂ) :=
    fun t _ => ((xi_differentiable (Ξχ χ)).analyticAt t).meromorphicAt
  have hord : analyticOrderAt (Ξχ χ) s = ((Spectral.mult (ArtinBridge.chiChar N χ) s : ℕ) : ℕ∞) := by
    rw [analyticOrderAt_Ξχ hR hs0, ← ArtinBridge.order_galRep N χ hR.ne_one hs0 hs1, ArtinBridge.mult_chiChar N χ hF]
  rw [xiDivisor, MeromorphicOn.divisor_apply hmero (Set.mem_univ s), han.meromorphicOrderAt_eq, hord]
  rfl

/-- The zeros of `Ξ_χ` are the zeros of `L(χ, s)` in the strip. -/
noncomputable def xiZerosEquiv (hR : RealPrim χ) :
    letI := zeroData hR
    XiZeros (Ξχ χ) ≃ RH.SyntheticRR.DirichletF.zerosChi χ := by
  letI := zeroData hR
  refine Equiv.subtypeEquivRight fun s => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h0, h1⟩ := xi_strip (Ξχ χ) s h
    exact ⟨(Ξχ_eq_zero_iff hR h0).mp h, h0, h1⟩
  · exact (Ξχ_eq_zero_iff hR h.2.1).mpr h.1

/-- **The trace formula on the χ-block.** For a real primitive `χ` mod `N` with root number `1`, of parity `a`: on every
window `g` at every level `x > 1`, χ's Weil form (the comb of Frobenius traces `Λ(n) χ(n)` at the primes and the arch term
at `∞`) is the sum over the χ-block of OpenAI's Artin operator of `ℚ(ζ_N)` of OpenAI's multiplicity times `Re Z_g` at the
index's ordinate. -/
theorem weilFormL_eq_chiBlock (hR : RealPrim χ) (a : ℝ) (ha : a = 0 ∨ a = 1)
    (hγ : ∀ s : ℂ, χ.gammaFactor s = Complex.Gammaℝ (s + a)) (hreal : ∀ n : ℕ, (((χ n).re : ℝ) : ℂ) = χ n)
    (M : ∀ ψ : Spectral.Character (Kc N), Spectral.Model ψ) (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    weilFormL a (Real.log N / 2) (cχ χ) x g =
      ∑' y : ArtinBridge.chiBlock N χ M,
        (Spectral.mult (ArtinBridge.chiChar N χ) (Spectral.critical (artinOrd M y.1)) : ℝ) *
          (zeroTransform g (Spectral.critical (artinOrd M y.1))).re := by
  letI := zeroData hR
  obtain ⟨wt, A, hA⟩ := OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.result
  have hF := hA.energy (Kc N)
  obtain ⟨e, he⟩ := ArtinBridge.chiBlock_equiv N χ hF hR.ne_one M
  rw [(explicit_formula_chi hR a ha hγ hreal x hx g hg).2]
  let E : XiZeros (Ξχ χ) ≃ ArtinBridge.chiBlock N χ M := (xiZerosEquiv hR).trans e.symm
  rw [← E.symm.tsum_eq]
  refine tsum_congr fun y => ?_
  have hval : ((E.symm y).val : ℂ) = Spectral.critical (artinOrd M y.1) := by
    show (e y).1 = _
    rw [RH.SyntheticRR.DirichletF.zerosChi_line χ (e y), he y]
    simp only [Spectral.critical]
    ring
  rw [hval]
  have hc : (Spectral.critical (artinOrd M y.1)).re = 1 / 2 := by simp [Spectral.critical]
  rw [xiDivisor_eq_mult hR hF (by rw [hc]; norm_num) (by rw [hc]; norm_num)]
  push_cast
  rfl

/-- **For `ℚ(i)`**: the `χ₋₄` half of the tree's Weil form of `ℚ(i)` is the sum over the `χ₋₄`-block of OpenAI's Artin
operator of `ℚ(ζ₄) = ℚ(i)`. -/
theorem weilFormChi_eq_chiBlock (M : ∀ ψ : Spectral.Character (Kc 4), Spectral.Model ψ) (x : ℝ) (hx : 1 < x)
    (g : ℝ → ℝ) (hg : IsWindow x g) :
    RH.Plans.DedekindGaussian.weilFormChi x g =
      ∑' y : ArtinBridge.chiBlock 4 RH.Plans.DedekindGaussian.chiC M,
        (Spectral.mult (ArtinBridge.chiChar 4 RH.Plans.DedekindGaussian.chiC) (Spectral.critical (artinOrd M y.1)) : ℝ) *
          (zeroTransform g (Spectral.critical (artinOrd M y.1))).re := by
  rw [weilFormChi_eq_weilFormL]
  exact weilFormL_eq_chiBlock realPrim_chiC 1 (Or.inr rfl) chiC_gammaFactor chiC_real M x hx g hg

/-- **For `ℚ(√−3)`**: the `χ₋₃` half of the tree's Weil form of `ℚ(√−3)` is the sum over the `χ₋₃`-block of OpenAI's
Artin operator of `ℚ(ζ₃) = ℚ(√−3)`. -/
theorem weilFormChi3_eq_chiBlock (M : ∀ ψ : Spectral.Character (Kc 3), Spectral.Model ψ) (x : ℝ) (hx : 1 < x)
    (g : ℝ → ℝ) (hg : IsWindow x g) :
    RH.EisChain.weilFormChi3 x g =
      ∑' y : ArtinBridge.chiBlock 3 RH.PhotonSector.chiNeg3 M,
        (Spectral.mult (ArtinBridge.chiChar 3 RH.PhotonSector.chiNeg3) (Spectral.critical (artinOrd M y.1)) : ℝ) *
          (zeroTransform g (Spectral.critical (artinOrd M y.1))).re := by
  rw [weilFormChi3_eq_weilFormL]
  exact weilFormL_eq_chiBlock realPrim_chiNeg3 1 (Or.inr rfl) chiNeg3_gammaFactor chiNeg3_real M x hx g hg

/-- **For `ℚ(√5)`**: the `χ₅` half of the tree's golden Weil form is the sum over the `χ₅`-block of OpenAI's Artin
operator of `ℚ(ζ₅)`, the field containing `ℚ(√5)`. -/
theorem weilFormChi5_eq_chiBlock (M : ∀ ψ : Spectral.Character (Kc 5), Spectral.Model ψ) (x : ℝ) (hx : 1 < x)
    (g : ℝ → ℝ) (hg : IsWindow x g) :
    RH.Bootstrap.GoldenChain.weilFormChi5 x g =
      ∑' y : ArtinBridge.chiBlock 5 RH.Golden.chi5 M,
        (Spectral.mult (ArtinBridge.chiChar 5 RH.Golden.chi5) (Spectral.critical (artinOrd M y.1)) : ℝ) *
          (zeroTransform g (Spectral.critical (artinOrd M y.1))).re := by
  rw [weilFormChi5_eq_weilFormL]
  exact weilFormL_eq_chiBlock realPrim_chi5 0 (Or.inl rfl) chi5_gammaFactor chi5_real M x hx g hg

end TraceFormula

end RH.SyntheticRR.ArtinLegs
