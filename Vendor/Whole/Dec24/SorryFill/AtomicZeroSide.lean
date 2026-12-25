import Vendor.Whole.Nov12.ThesisUnit11Layout.RiemannHypothesis.TowerLimitClosed
import Vendor.Whole.Nov12.ThesisUnit11Layout.RiemannHypothesis.Assembly
import Vendor.Whole.Nov12.ThesisUnit11Layout.RiemannHypothesis.KnifeConstruction
import Theorems.Thm_RH_riemann_hypothesis
import Theorems.Thm_RH_Hardy_hardy_zeta
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_xi_real_pos
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff

/-!
# The atomic zero side: the Weil form is twice the sum of `ĝ(γ)²` over the zeros on the line

`RiemannHypothesis.TowerLimitClosed.atomic_zero_side`
(`Vendor/Whole/Nov12/ThesisUnit11Layout/RiemannHypothesis/TowerLimitClosed.lean`, left as `sorry`) is the statement
`AtomicZeroSide`: for every level `x > 1` and window `g` there is a sequence `γ` of ordinates of zeros of `ζ` on the
critical line with `2 Σ_{i < k} ĝ(γ_i)² → W_x(g)`. Its docstring prices it: "implied by [explicit formula + RH]". Both are
in the tree, and this module joins them:

* the layout's explicit formula on windows, `RiemannHypothesis.Assembly.explicit_formula_windows_weighted`:
  `W_x(g) = Σ'_ρ m_ρ Re ĝ(ρ)` over the zeros of `ξ` with multiplicity;
* `RH.riemann_hypothesis`: every zero is `½ + iγ`, where `Re ĝ(ρ) = ĝ(γ)²`
  (`zeroTransform_sq`, `mellinWindow_critical`);
* no zero is real: `ξ(½) ≠ 0` from `RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.xi_real_pos`; so the zeros pair off
  under `ρ ↦ 1 − ρ` (`xi_one_sub`, and the layout's private `xiDivisor_one_sub` for the multiplicities), and
  `W_x(g) = 2 Σ'_{Im ρ > 0} m_ρ ĝ(Im ρ)²`;
* the zeros above the axis are infinitely many by Hardy's theorem `RH.Hardy.hardy_zeta`, and countable
  (`RiemannHypothesis.Xi` instance), so listing each `m_ρ` times is a sequence `γ : ℕ → ℝ` whose partial sums of the
  nonnegative terms `ĝ(γ_i)²` converge to the sum.

`atomic_zero_side` follows from RH and the explicit formula; it is not new information about the zeros.
-/

set_option autoImplicit false

noncomputable section

open RiemannHypothesis RiemannHypothesis.Xi RiemannHypothesis.ExplicitFormulaWindows Filter Topology

namespace RH.SorryFill.TowerLimitClosed

open private xiDivisor_one_sub from Vendor.Whole.Nov12.ThesisUnit11Layout.RiemannHypothesis.Assembly

/-- A zero of the layout's `ξ` lies on the critical line, by `RH.riemann_hypothesis`. -/
theorem re_eq_half {ρ : ℂ} (hξ : xi ρ = 0) : ρ.re = 1 / 2 := by
  obtain ⟨hζ, h0, h1⟩ := (xi_zero_iff ρ).mp hξ
  refine RH.riemann_hypothesis ρ hζ ?_ ?_
  · rintro ⟨n, rfl⟩
    have : ((-2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    rw [this] at h0
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  · rintro rfl
    norm_num at h1

/-- `ζ(½) ≠ 0`, so `ξ(½) ≠ 0`: the thesis's `ξ` is positive on the real line
(`RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.xi_real_pos`). -/
theorem xi_half_ne_zero : xi (1 / 2 : ℂ) ≠ 0 := by
  intro h
  obtain ⟨hζ, -, -⟩ := (xi_zero_iff _).mp h
  have hpos := (RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.xi_real_pos (1 / 2)).1
  have hz : RH.Thesis.Xi.xi (((1 / 2 : ℝ)) : ℂ) = 0 :=
    (RH.Thesis.Xi.xi_zero_iff _).mpr ⟨by push_cast; exact hζ, by norm_num, by norm_num⟩
  rw [hz, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

/-- No zero of `ξ` is real (under RH a real zero would be `½`). -/
theorem im_ne_zero (ρ : XiZeros) : ρ.val.im ≠ 0 := by
  intro h
  have hre := re_eq_half ρ.property
  have : ρ.val = 1 / 2 := Complex.ext (by simpa using hre) (by simpa using h)
  exact xi_half_ne_zero (this ▸ ρ.property)

/-- A zero of `ξ` is `½ + i Im ρ`. -/
theorem eq_half_add (ρ : XiZeros) : ρ.val = 1 / 2 + (ρ.val.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [re_eq_half ρ.property]

/-- The cosine transform is even in the frequency. -/
theorem cosTransform_neg (g : ℝ → ℝ) (τ : ℝ) : cosTransform g (-τ) = cosTransform g τ := by
  unfold cosTransform
  congr 1
  ext w
  rw [neg_mul, Real.cos_neg]

/-- On the line a zero's term in the explicit formula is `m_ρ ĝ(Im ρ)²`. -/
theorem term_eq {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (ρ : XiZeros) :
    (xiDivisor ρ.val : ℝ) * (zeroTransform g ρ.val).re =
      (xiDivisor ρ.val : ℝ) * cosTransform g ρ.val.im ^ 2 := by
  congr 1
  have key : ∀ τ : ℝ, (zeroTransform g (1 / 2 + (τ : ℂ) * Complex.I)).re = cosTransform g τ ^ 2 := by
    intro τ
    rw [zeroTransform_sq x g hg, mellinWindow_critical x g hg, ← Complex.ofReal_pow, Complex.ofReal_re]
  calc (zeroTransform g ρ.val).re = (zeroTransform g (1 / 2 + (ρ.val.im : ℂ) * Complex.I)).re := by
        rw [← eq_half_add ρ]
    _ = cosTransform g ρ.val.im ^ 2 := key _

/-- The reflection `ρ ↦ 1 − ρ` of the zeros of `ξ`. -/
def reflect (u : XiZeros) : XiZeros := ⟨1 - u.val, by rw [xi_one_sub]; exact u.property⟩

theorem reflect_reflect (u : XiZeros) : reflect (reflect u) = u := Subtype.ext (by simp [reflect])

theorem reflect_im (u : XiZeros) : (reflect u).val.im = -u.val.im := by simp [reflect]

/-- **The atomic zero side (`RiemannHypothesis.TowerLimitClosed.atomic_zero_side`).** For every level `x > 1` and window
`g` of level `x` there is a sequence `γ` of ordinates of zeros of `ζ` on the critical line with
`2 Σ_{i < k} ĝ(γ_i)² → W_x(g)`. From the explicit formula `RiemannHypothesis.Assembly.explicit_formula_windows_weighted`
and `RH.riemann_hypothesis`, the zeros paired under `ρ ↦ 1 − ρ` and listed with multiplicity, infinitely many by Hardy's
theorem. It follows from RH and the explicit formula; it is not new information about the zeros. -/
theorem atomic_zero_side : RiemannHypothesis.TowerLimitClosed.AtomicZeroSide := by
  classical
  intro x hx g hg
  obtain ⟨hsum, heq⟩ := RiemannHypothesis.Assembly.explicit_formula_windows_weighted x hx g hg
  set F : XiZeros → ℝ := fun ρ => (xiDivisor ρ.val : ℝ) * cosTransform g ρ.val.im ^ 2 with hFdef
  have hFeq : (fun ρ : XiZeros => (xiDivisor ρ.val : ℝ) * (zeroTransform g ρ.val).re) = F :=
    funext fun ρ => term_eq hg ρ
  rw [hFeq] at hsum heq
  have hFnn : ∀ ρ, 0 ≤ F ρ := fun ρ => mul_nonneg (xiDivisor_nonneg _) (sq_nonneg _)
  have hFref : ∀ ρ, F (reflect ρ) = F ρ := by
    intro ρ
    simp only [hFdef, reflect_im, cosTransform_neg]
    rw [show (reflect ρ).val = 1 - ρ.val from rfl, xiDivisor_one_sub]
  -- the zeros above the axis, and the pairing of those below with them
  set s : Set XiZeros := {ρ | 0 < ρ.val.im} with hsdef
  have hneg : ∀ ρ : XiZeros, ρ ∉ s → 0 < (reflect ρ).val.im := by
    intro ρ hρ
    rw [reflect_im]
    have h1 : ¬ 0 < ρ.val.im := hρ
    have h2 := im_ne_zero ρ
    have : ρ.val.im < 0 := lt_of_le_of_ne (not_lt.mp h1) h2
    linarith
  have hpos : ∀ ρ : XiZeros, ρ ∈ s → reflect ρ ∉ s := by
    intro ρ hρ h
    have h1 : 0 < ρ.val.im := hρ
    have h2 : 0 < (reflect ρ).val.im := h
    rw [reflect_im] at h2
    linarith
  let e1 : (sᶜ : Set XiZeros) ≃ s :=
    { toFun := fun u => ⟨reflect u.1, hneg u.1 u.2⟩
      invFun := fun v => ⟨reflect v.1, hpos v.1 v.2⟩
      left_inv := fun u => Subtype.ext (reflect_reflect u.1)
      right_inv := fun v => Subtype.ext (reflect_reflect v.1) }
  have hcompl : ∑' u : (sᶜ : Set XiZeros), F u = ∑' v : s, F v := by
    rw [← Equiv.tsum_eq e1 (fun v : s => F v)]
    exact tsum_congr fun u => (hFref u.1).symm
  set T : ℝ := ∑' v : s, F v with hTdef
  have hW : weilForm x g = 2 * T := by
    rw [heq, ← hsum.tsum_subtype_add_tsum_subtype_compl s, hcompl]
    ring
  -- the multiplicities
  set m : s → ℕ := fun b => (xiDivisor b.1.val).toNat with hmdef
  have hm : ∀ b : s, ((m b : ℕ) : ℝ) = (xiDivisor b.1.val : ℝ) := by
    intro b
    have h0 : 0 ≤ xiDivisor b.1.val := le_of_lt (xiDivisor_pos_of_zero b.1.property)
    simp only [hmdef]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  have hmpos : ∀ b : s, 0 < m b := by
    intro b
    simp only [hmdef]
    exact Int.lt_toNat.mpr (xiDivisor_pos_of_zero b.1.property)
  -- the zeros above the axis with multiplicity
  let J := Σ b : s, Fin (m b)
  let h : J → ℝ := fun j => cosTransform g j.1.1.val.im ^ 2
  have hfib : ∀ b : s, HasSum (fun c : Fin (m b) => h ⟨b, c⟩) (F b) := by
    intro b
    have := hasSum_fintype (fun c : Fin (m b) => h ⟨b, c⟩)
    convert this using 1
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hFdef, hm b]
  have hsumS : Summable fun b : s => F b := hsum.subtype s
  have hhsum : Summable h := by
    refine (summable_sigma_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨fun b => (hfib b).summable, ?_⟩
    refine hsumS.congr fun b => ?_
    exact ((hfib b).tsum_eq).symm
  have hJ : HasSum h T := HasSum.sigma_of_hasSum hsumS.hasSum hfib hhsum
  -- infinitely many zeros above the axis (Hardy)
  have hsinf : Infinite s := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have := Fintype.ofFinite s
    obtain ⟨t, ht, hζ⟩ := RH.Hardy.hardy_zeta (∑ b : s, |b.1.val.im|)
    have hxi : xi (1 / 2 + (t : ℂ) * Complex.I) = 0 :=
      (xi_zero_iff _).mpr ⟨hζ, by norm_num, by norm_num⟩
    have hS0 : 0 ≤ ∑ b : s, |b.1.val.im| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    let b : s := ⟨⟨_, hxi⟩, show 0 < (1 / 2 + (t : ℂ) * Complex.I).im by simp; linarith⟩
    have hb : |b.1.val.im| ≤ ∑ b : s, |b.1.val.im| :=
      Finset.single_le_sum (f := fun b : s => |b.1.val.im|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
    have hbim : b.1.val.im = t := by simp [b]
    rw [hbim] at hb
    linarith [le_abs_self t]
  have hJinf : Infinite J :=
    Infinite.of_injective (fun b : s => (⟨b, ⟨0, hmpos b⟩⟩ : J)) fun b b' hbb' => by
      simpa using congrArg Sigma.fst hbb'
  have : Countable J := inferInstance
  have : Encodable J := Encodable.ofCountable J
  have : Denumerable J := Denumerable.ofEncodableOfInfinite J
  let e : ℕ ≃ J := (Denumerable.eqv J).symm
  refine ⟨fun i => (e i).1.1.val.im, fun i => ?_, ?_⟩
  · have hz := (xi_zero_iff _).mp (e i).1.1.property
    rwa [eq_half_add (e i).1.1] at hz
  · have hN : HasSum (h ∘ e) T := (Equiv.hasSum_iff e).mpr hJ
    have hlim := (hN.tendsto_sum_nat).const_mul 2
    rw [hW]
    exact hlim

end RH.SorryFill.TowerLimitClosed

#print axioms RH.SorryFill.TowerLimitClosed.atomic_zero_side
