import Vendor.Whole.Dec27.SyntheticRR.LaugesenJoin

/-!
# The two splits of `ℓ²` over the zeros, and how they meet (2026-12-27)

Tom, 2026-12-27: "do both", then "that's the other part the split", "you just did the density not th esplit I told you do
both".

**The conjugation split.** `J f(ρ) = conj f(ρ̄)` (`Density.lean`) makes `ℓ²(Z)` the direct sum of the paired half
`H_ℝ = {J f = f}` (the completion of `H¹` of the real pulses, `realSpan_closure`) and `i H_ℝ`:
* `split_eq`: `f = R f + i Q f` with `R f = (f + J f)/2`, `Q f = −(i/2)(f − J f)`, both in `H_ℝ` (`Rop_mem_paired`,
  `Qop_mem_paired`); `split_unique`: `H_ℝ ∩ i H_ℝ = 0`;
* `inner_Jop`: `⟪J f, J g⟫ = ⟪g, f⟫`, so `⟪f, g⟫` is real on `H_ℝ` (`inner_paired_im`) and **`split_orthogonal`**:
  `Re ⟪f, i g⟫ = 0` for `f, g ∈ H_ℝ`: the split is orthogonal for the real inner product;
* the operator against it: `J A = −A J` (**`generator_Jop`**, since `γ_{ρ̄} = −γ_ρ`), so `A` sends `H_ℝ` to `i H_ℝ` and
  `i A` preserves `H_ℝ` (`iA_mem_paired`); the Frobenius flow `e^{iuA}` preserves both halves (`flowOp_mem_paired`).

**Laugesen's split.** His Krein form `[Y, Z]_J` splits his eigenfunctions by the sign of `−Ξ′(γ)` (`KreinGram`: positive
at the first zero, then alternating; Bender's `C` the parity of the zero count). Through the map `L` of `LaugesenJoin.lean`
the Krein form is the `ℓ²` inner product twisted by the sign: **`lap_krein`**, `[L c, L d]_J = Σ_ρ s_ρ c_ρ conj d_ρ`,
`s_ρ = ±1`. So `C` is the diagonal sign operator on `ℓ²(Z)`, `B = [C ·, ·]_J` is the plain inner product (`lap_hp`), and
`ℓ²(Z)` splits into the positive-type and negative-type zeros.

**How they meet.** `Ξ` is even (`xiLine_neg`, the functional equation), so `Ξ′(−γ) = −Ξ′(γ)` and **conjugate zeros carry
opposite Krein signs** (`krein_neg`, `kreinSign_neg`, `kreinSign_zconj`): my `J` exchanges Laugesen's positive and
negative types, `J C = −C J` on the simple zeros. Each conjugate pair `{ρ, ρ̄}` is one positive and one negative direction,
a hyperbolic plane for his form, and the paired half is **neutral** for it: **`paired_krein_neutral`**,
`[L c, L c]_J = 0` for every paired `c` on a conjugation-closed set of simple zeros. The real form of `H¹` is a maximal
neutral subspace of Laugesen's Krein space; his positive cone and my real form cross at the angle of each pair.
-/

open MeasureTheory Filter Topology CategoryTheory CategoryTheory.Limits
open scoped ContDiff lp ComplexConjugate
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

namespace RH.SyntheticRR

attribute [-instance] OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Ind.instPreadditiveIndOfHasFiniteColimits_oAI
  CategoryTheory.instPreadditiveInd

/-! ## The conjugation split -/

/-- `Q f = −(i/2)(f − J f)`. -/
noncomputable def Qop (f : HZ) : HZ := (-Complex.I / 2) • (f - Jop f)

theorem Rop_mem_paired (f : HZ) : Rop f ∈ pairedSet := by
  show Jop (Rop f) = Rop f
  unfold Rop
  rw [Jop_smul, Jop_add, Jop_Jop, add_comm (Jop f)]
  congr 1
  simp [map_ofNat]

theorem Qop_mem_paired (f : HZ) : Qop f ∈ pairedSet := by
  show Jop (Qop f) = Qop f
  unfold Qop
  rw [Jop_smul, Jop_sub, Jop_Jop]
  have : (starRingEnd ℂ) (-Complex.I / 2) = -(-Complex.I / 2) := by simp [map_div₀, map_ofNat]; ring
  rw [this, neg_smul, ← smul_neg, neg_sub]

/-- **`f = R f + i Q f`**, with `R f, Q f` in the paired half. -/
theorem split_eq (f : HZ) : f = Rop f + Complex.I • Qop f := by
  apply lp.ext; funext z
  simp only [Rop, Qop, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]
  linear_combination (((f : HZ) z - (Jop f : HZ) z) / 2) * Complex.I_mul_I

/-- **`H_ℝ ∩ i H_ℝ = 0`**: the decomposition is unique. -/
theorem split_unique {g h : HZ} (hg : g ∈ pairedSet) (hh : h ∈ pairedSet) (h0 : g + Complex.I • h = 0) :
    g = 0 ∧ h = 0 := by
  have hJ : Jop (g + Complex.I • h) = g - Complex.I • h := by
    rw [Jop_add, Jop_smul, show Jop g = g from hg, show Jop h = h from hh, Complex.conj_I, neg_smul, sub_eq_add_neg]
  rw [h0] at hJ
  have hJ0 : Jop (0 : HZ) = 0 := by apply lp.ext; funext z; simp [Jop_apply]
  rw [hJ0] at hJ
  have hg0 : (2 : ℂ) • g = 0 := by
    rw [two_smul]
    calc g + g = (g + Complex.I • h) + (g - Complex.I • h) := by abel
      _ = 0 := by rw [h0, ← hJ, add_zero]
  have hg' : g = 0 := (smul_eq_zero.mp hg0).resolve_left (by norm_num)
  refine ⟨hg', ?_⟩
  rw [hg', zero_add] at h0
  exact (smul_eq_zero.mp h0).resolve_left Complex.I_ne_zero

/-- **The pairing is antiunitary**: `⟪J f, J g⟫ = ⟪g, f⟫`. -/
theorem inner_Jop (f g : HZ) : inner ℂ (Jop f) (Jop g) = inner ℂ g f := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← zconjEquiv.tsum_eq]
  refine tsum_congr fun z => ?_
  show inner ℂ (conj ((f : HZ) (zconj (zconj z)))) (conj ((g : HZ) (zconj (zconj z)))) =
    inner ℂ ((g : HZ) z) ((f : HZ) z)
  rw [zconj_zconj, RCLike.inner_apply, RCLike.inner_apply, Complex.conj_conj, mul_comm]

/-- On the paired half the inner product is real. -/
theorem inner_paired_im {f g : HZ} (hf : f ∈ pairedSet) (hg : g ∈ pairedSet) : (inner ℂ f g).im = 0 := by
  have h := inner_Jop f g
  rw [show Jop f = f from hf, show Jop g = g from hg, ← inner_conj_symm g f] at h
  have := congrArg Complex.im h
  rw [Complex.conj_im] at this
  linarith

/-- **The split is orthogonal**: `Re ⟪f, i g⟫ = 0` for `f, g` in the paired half. -/
theorem split_orthogonal {f g : HZ} (hf : f ∈ pairedSet) (hg : g ∈ pairedSet) :
    (inner ℂ f (Complex.I • g)).re = 0 := by
  rw [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im, inner_paired_im hf hg]
  ring

/-- **`J A = −A J`**: the pairing reverses the generator, since `γ_{ρ̄} = −γ_ρ`. -/
theorem generator_Jop (f : generator.domain) :
    ∃ hJ : Jop (f : HZ) ∈ generator.domain, (generator ⟨Jop f, hJ⟩ : HZ) = -Jop (generator f : HZ) := by
  have hcoord : ∀ z, (ordinate z : ℂ) * (Jop (f : HZ) : HZ) z = -(Jop (generator f : HZ) : HZ) z := by
    intro z
    rw [Jop_apply, Jop_apply, generator_apply, map_mul, Complex.conj_ofReal, ordinate_zconj]
    push_cast
    ring
  have hJ : Jop (f : HZ) ∈ generator.domain := by
    show Memℓp (fun z => (ordinate z : ℂ) * (Jop (f : HZ) : HZ) z) 2
    have : (fun z => (ordinate z : ℂ) * (Jop (f : HZ) : HZ) z) = ⇑(-Jop (generator f : HZ) : HZ) := by
      funext z; rw [hcoord, lp.coeFn_neg, Pi.neg_apply]
    rw [this]
    exact lp.memℓp _
  refine ⟨hJ, ?_⟩
  apply lp.ext; funext z
  rw [generator_apply, hcoord, lp.coeFn_neg, Pi.neg_apply]

/-- **`i A` preserves the paired half**, and so `A` sends it to `i` times it. -/
theorem iA_mem_paired {f : generator.domain} (hf : (f : HZ) ∈ pairedSet) :
    Complex.I • (generator f : HZ) ∈ pairedSet := by
  show Jop (Complex.I • (generator f : HZ)) = Complex.I • (generator f : HZ)
  obtain ⟨hJ, h⟩ := generator_Jop f
  have hfJ : (⟨Jop (f : HZ), hJ⟩ : generator.domain) = f := Subtype.ext hf
  rw [hfJ] at h
  have h' : -(generator f : HZ) = Jop (generator f : HZ) := neg_eq_iff_eq_neg.mpr h
  rw [Jop_smul, Complex.conj_I, ← h', smul_neg, neg_smul, neg_neg]

/-- **The Frobenius flow preserves the paired half.** -/
theorem flowOp_mem_paired (u : ℝ) {f : HZ} (hf : f ∈ pairedSet) : flowOp u f ∈ pairedSet := by
  show Jop (flowOp u f) = flowOp u f
  rw [← flowOp_Jop, show Jop f = f from hf]

/-! ## Laugesen's split, through `L` -/

/-- **`Ξ` is even**: the functional equation `ξ(1 − s) = ξ(s)` on the critical line. -/
theorem xiLine_neg (z : ℂ) : RH.Thesis.Polya.xiLine (-z) = RH.Thesis.Polya.xiLine z := by
  unfold RH.Thesis.Polya.xiLine RH.Thesis.Xi.xi
  rw [show (1 / 2 + -z * Complex.I : ℂ) = 1 - (1 / 2 + z * Complex.I) by ring, completedRiemannZeta₀_one_sub]
  ring

theorem deriv_xiLine_neg (z : ℂ) :
    deriv RH.Thesis.Polya.xiLine (-z) = -deriv RH.Thesis.Polya.xiLine z := by
  have he : (fun x => RH.Thesis.Polya.xiLine (-x)) = RH.Thesis.Polya.xiLine := funext xiLine_neg
  have h := deriv_comp_neg (f := RH.Thesis.Polya.xiLine) (x := z)
  rw [he] at h
  rw [h, neg_neg]

/-- **Conjugate zeros carry opposite Krein norms**: `[Y_{−γ}, Y_{−γ}]_J = −[Y_γ, Y_γ]_J`. -/
theorem krein_neg {γ : ℝ} (hγ : RH.Thesis.Polya.xiLine (γ : ℂ) = 0) :
    RH.ZetaDirac.krein (-γ) = -RH.ZetaDirac.krein γ := by
  have hγ' : RH.Thesis.Polya.xiLine ((-γ : ℝ) : ℂ) = 0 := by rw [Complex.ofReal_neg, xiLine_neg]; exact hγ
  rw [RH.ZetaDirac.krein_eq hγ', RH.ZetaDirac.krein_eq hγ, Complex.ofReal_neg, deriv_xiLine_neg]

/-- **Opposite Krein signs** at a simple pair `±γ`. -/
theorem kreinSign_neg {γ : ℝ} (hγ : RH.Thesis.Polya.xiLine (γ : ℂ) = 0)
    (hs : deriv RH.Thesis.Polya.xiLine (γ : ℂ) ≠ 0) :
    RH.ZetaDirac.kreinSign (-γ) = -RH.ZetaDirac.kreinSign γ := by
  have hre : (RH.ZetaDirac.krein (-γ)).re = -(RH.ZetaDirac.krein γ).re := by rw [krein_neg hγ, Complex.neg_re]
  have hne : (RH.ZetaDirac.krein γ).re ≠ 0 := by
    rw [RH.ZetaDirac.krein_re hγ]
    intro h
    apply hs
    rw [RH.ZetaDirac.deriv_xiLine_ofReal, neg_eq_zero.mp h]
    simp
  unfold RH.ZetaDirac.kreinSign
  rw [hre]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos (by linarith), if_neg (by linarith)]; norm_num
  · rw [if_neg (by linarith), if_pos h]

/-- The Krein sign of a zero. -/
noncomputable def signOf (z : Spectral.zeros) : ℂ := RH.ZetaDirac.kreinSign (ordinate z)

/-- **My pairing exchanges Laugesen's types**: `s_{ρ̄} = −s_ρ` at a simple zero (`J C = −C J`). -/
theorem kreinSign_zconj (hRH : _root_.RiemannHypothesis) {z : Spectral.zeros} (hs : Spectral.multiplicity z = 1) :
    signOf (zconj z) = -signOf z := by
  unfold signOf
  rw [ordinate_zconj]
  exact kreinSign_neg (xiLine_ordinate hRH z) ((simple_iff hRH z).mp hs)

theorem krein_eq_sign_mul {γ : ℝ} (hγ : RH.Thesis.Polya.xiLine (γ : ℂ) = 0) :
    RH.ZetaDirac.krein γ = RH.ZetaDirac.kreinSign γ * (wt γ : ℂ) := by
  have h := RH.ZetaDirac.kreinSign_mul hγ
  have hsq : RH.ZetaDirac.kreinSign γ * RH.ZetaDirac.kreinSign γ = 1 := by
    unfold RH.ZetaDirac.kreinSign; split_ifs <;> norm_num
  unfold wt
  rw [← h, ← mul_assoc, hsq, one_mul]

/-- **Laugesen's Krein form through `L` is the sign-twisted inner product**:
`[L c, L d]_J = Σ_{ρ ∈ F} s_ρ c_ρ conj d_ρ`. -/
theorem lap_krein (hRH : _root_.RiemannHypothesis) (F : Finset Spectral.zeros)
    (hsimple : ∀ z ∈ F, Spectral.multiplicity z = 1) (c d : Spectral.zeros → ℂ) :
    RH.ZetaDirac.kreinForm (lapU F c) (lapV F c) (lapU F d) (lapV F d) = ∑ z ∈ F, signOf z * c z * conj (d z) := by
  have hS : ∀ γ ∈ F.image ordinate, RH.Thesis.Polya.xiLine (γ : ℂ) = 0 := by
    intro γ hγ
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hγ
    exact xiLine_ordinate hRH z
  unfold lapU lapV
  rw [RH.ZetaDirac.kreinForm_span _ hS, Finset.sum_image fun z _ z' _ h => ordinate_injective hRH h]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hw := wt_pos hRH (hsimple z hz)
  rw [lcoef_ordinate hRH hz, lcoef_ordinate hRH hz, krein_eq_sign_mul (xiLine_ordinate hRH z)]
  have hsq2 : (Real.sqrt (wt (ordinate z)) : ℂ) * (Real.sqrt (wt (ordinate z)) : ℂ) = (wt (ordinate z) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw.le]
  have hsq : (Real.sqrt (wt (ordinate z)) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hw).ne'
  have hwc : (wt (ordinate z) : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  rw [map_div₀, Complex.conj_ofReal]
  unfold signOf
  field_simp
  have hsq2' : (Real.sqrt (wt (ordinate z)) : ℂ) ^ 2 = (wt (ordinate z) : ℂ) := by rw [sq, hsq2]
  rw [hsq2']
  ring

/-! ## How the two splits meet -/

/-- **The paired half is neutral for Laugesen's Krein form**: on a conjugation-closed set of simple zeros, every vector
with `c_{ρ̄} = conj c_ρ` has `[L c, L c]_J = 0`; each pair `ρ, ρ̄` is one positive and one negative direction. -/
theorem paired_krein_neutral (hRH : _root_.RiemannHypothesis) (F : Finset Spectral.zeros)
    (hF : ∀ z ∈ F, zconj z ∈ F) (hsimple : ∀ z ∈ F, Spectral.multiplicity z = 1) (c : Spectral.zeros → ℂ)
    (hc : ∀ z, c (zconj z) = conj (c z)) :
    RH.ZetaDirac.kreinForm (lapU F c) (lapV F c) (lapU F c) (lapV F c) = 0 := by
  rw [lap_krein hRH F hsimple]
  set S := ∑ z ∈ F, signOf z * c z * conj (c z) with hS
  have hflip : S = ∑ z ∈ F, signOf (zconj z) * c (zconj z) * conj (c (zconj z)) := by
    refine Finset.sum_nbij' zconj zconj (fun z hz => hF z hz) (fun z hz => hF z hz)
      (fun z _ => zconj_zconj z) (fun z _ => zconj_zconj z) (fun z _ => ?_)
    rw [zconj_zconj]
  have hneg : ∑ z ∈ F, signOf (zconj z) * c (zconj z) * conj (c (zconj z)) = -S := by
    rw [hS, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [kreinSign_zconj hRH (hsimple z hz), hc, Complex.conj_conj]
    ring
  have : S = -S := hflip.trans hneg
  have h2 : (2 : ℂ) * S = 0 := by linear_combination this
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ## Outright -/

theorem lap_krein_sac (F : Finset Spectral.zeros) (hsimple : ∀ z ∈ F, Spectral.multiplicity z = 1)
    (c d : Spectral.zeros → ℂ) :
    RH.ZetaDirac.kreinForm (lapU F c) (lapV F c) (lapU F d) (lapV F d) = ∑ z ∈ F, signOf z * c z * conj (d z) :=
  lap_krein riemannHypothesis_sac F hsimple c d

theorem paired_krein_neutral_sac (F : Finset Spectral.zeros) (hF : ∀ z ∈ F, zconj z ∈ F)
    (hsimple : ∀ z ∈ F, Spectral.multiplicity z = 1) (c : Spectral.zeros → ℂ)
    (hc : ∀ z, c (zconj z) = conj (c z)) :
    RH.ZetaDirac.kreinForm (lapU F c) (lapV F c) (lapU F c) (lapV F c) = 0 :=
  paired_krein_neutral riemannHypothesis_sac F hF hsimple c hc

end RH.SyntheticRR
