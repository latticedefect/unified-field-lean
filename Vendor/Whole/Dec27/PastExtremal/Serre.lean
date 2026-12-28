import Vendor.Whole.Dec27.PastExtremal.CarryOver
import Vendor.Whole.Dec14.HeckeAngleLaw.HeckeAngleLaw

/-!
# The network fills the band: `NetworkDense` from Serre's moments

Tom, 2026-12-27: "write it both", "we should have it all please check well".

`CarryOver.lean` reduced Ramanujan–Petersson to the waves being limits of network values, given `NetworkDense`: the values of
the Ramanujan networks of degree `q` fill the band. Serre (1997) proves the eigenvalues of `T_q` on the supersingular networks
equidistribute in his `q`-adic Plancherel law as the level grows. The tree has the law: `RH.HeckeAngleLaw.plancherel`, a
continuous probability density on `[0, π]` (`continuous_law`, `plancherel_mass`) with its moments (`plancherel_moment`), and
Kesten–McKay's density in the eigenvalue variable (`plancherel_eq_kestenMcKay`). It cites Serre's theorem and does not prove
it, nor does the tree elsewhere: the trace formula behind it is at level 167 (`RH.CMCorners.brandt_traces`,
`eichler_one_corners`), at `m = 2, 4` on the certified levels (`Vendor/Whole/Nov20/LevelJoin/HeckeTwoTrace.lean`), and in the
thesis as the hypothesis `RHClose.BrandtEichlerTrace.EichlerTraceTower`, whose own header records that its simplified local
factor fails on the supersingular carrier (`intake/raw/thesis_rh/lean_rh_final/RHClose/BrandtEichlerTrace.lean`).

Here is everything between the moments and the density.

* **The analytic half** (`dense_of_moments`): if finite families of points of `[−1, 1]` have normalized power sums tending to
  `∫₀^π P(cos θ) μ_q(θ) dθ` for every polynomial `P`, every point of `[−1, 1]` is a limit of them. By Weierstrass
  (`exists_polynomial_near_of_continuousOn`) a polynomial is uniformly near a tent at the point, the law puts positive weight
  under the tent (`planch_tent_pos`: the density is positive on `(0, π)`), and an empty window would hold the limit at most `ε`.
* **The network's spectrum** (`symStep`, `symStep_isHermitian`, `netEig`, `netEig_mem`): the step `√mᵢ countᵢⱼ / √mⱼ` is
  symmetric by Eichler's balance; its eigenvalues other than the vacuum's `q + 1` are network values: the eigenvector
  `vᵢ/√mᵢ` is an eigenvector of the counts, of weighted sum zero because it is orthogonal to the vacuum `√mᵢ`.
* **`SerreMoments q`**: a sequence of Ramanujan networks of degree `q` whose spectra, vacuum left out and divided by `2√q`, have
  normalized moments tending to the law's. **`networkDense_of_serre`**: `SerreMoments q → NetworkDense q`.
* **`rp_iff_of_serre`**: with `SerreMoments p` at every prime, `RamanujanPetersson` holds exactly when every wave's `λ_p` is a
  limit of network values at `p`.

**Triviality check.** `SerreMoments` is about the full spectra of actual networks, with multiplicity, normalized by their size:
not a choice of points. It is Serre's theorem for the supersingular networks as the level grows, which the tree cites. The
proof of `dense_of_moments` uses the moments only through one polynomial near a tent. **Not here:** `SerreMoments` itself, the
trace asymptotic `Tr T_{q^n} / h → Plancherel moment` that Eichler's trace formula gives at every level.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PastExtremal

open Real Filter Topology MeasureTheory YangMills Matrix RH.WaveDoors

/-! ## The law -/

/-- **The Plancherel functional**: `Λ f = ∫₀^π f(cos θ) μ_q(θ) dθ`. -/
def planch (q : ℝ) (f : ℝ → ℝ) : ℝ := ∫ θ in (0 : ℝ)..π, f (cos θ) * RH.HeckeAngleLaw.plancherel q θ

theorem plancherel_continuous {q : ℝ} (hq : 1 < q) : Continuous (RH.HeckeAngleLaw.plancherel q) :=
  RH.HeckeAngleLaw.continuous_law (RH.HeckeAngleLaw.abs_inv_lt_one hq)

theorem inv_abs_lt {q : ℝ} (hq : 1 < q) : |q⁻¹| < 1 := RH.HeckeAngleLaw.abs_inv_lt_one hq

theorem plancherel_nonneg {q : ℝ} (hq : 1 < q) (θ : ℝ) : 0 ≤ RH.HeckeAngleLaw.plancherel q θ := by
  have hl := RH.HeckeAngleLaw.letter_pos (inv_abs_lt hq) θ
  have hr : 0 < 1 + q⁻¹ := by have := inv_pos.2 (show (0 : ℝ) < q by linarith); linarith
  unfold RH.HeckeAngleLaw.plancherel RH.HeckeAngleLaw.law RH.HeckeAngleLaw.haar
  have : 0 ≤ 2 / π * sin θ ^ 2 := by positivity
  positivity

theorem plancherel_pos {q : ℝ} (hq : 1 < q) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) : 0 < RH.HeckeAngleLaw.plancherel q θ := by
  have hl := RH.HeckeAngleLaw.letter_pos (inv_abs_lt hq) θ
  have hr : 0 < 1 + q⁻¹ := by have := inv_pos.2 (show (0 : ℝ) < q by linarith); linarith
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  unfold RH.HeckeAngleLaw.plancherel RH.HeckeAngleLaw.law RH.HeckeAngleLaw.haar
  positivity

/-- The integrand of `planch` is continuous for continuous `f`. -/
theorem planch_integrand_continuous {q : ℝ} (hq : 1 < q) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun θ => f (cos θ) * RH.HeckeAngleLaw.plancherel q θ :=
  (hf.comp continuous_cos).mul (plancherel_continuous hq)

/-- **A tent at a point of `[−1, 1]` has positive weight**: `Λ(max 0 (η − |t − x₀|)) > 0`. -/
theorem planch_tent_pos {q : ℝ} (hq : 1 < q) {x0 : ℝ} (hx0 : x0 ∈ Set.Icc (-1 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
    0 < planch q (fun t => max 0 (η - |t - x0|)) := by
  set f : ℝ → ℝ := fun t => max 0 (η - |t - x0|) with hfdef
  have hfc : Continuous f := continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).abs))
  set g : ℝ → ℝ := fun θ => f (cos θ) * RH.HeckeAngleLaw.plancherel q θ with hgdef
  have hgc : Continuous g := planch_integrand_continuous hq hfc
  have hg0 : ∀ θ, 0 ≤ g θ := fun θ => mul_nonneg (le_max_left _ _) (plancherel_nonneg hq θ)
  -- a point `t₁` of `(−1, 1)` within `η` of `x₀`
  set c : ℝ := 1 - min η 1 / 2 with hc
  have hm0 : 0 < min η 1 := lt_min hη one_pos
  have hm1 : min η 1 ≤ 1 := min_le_right _ _
  have hmη : min η 1 ≤ η := min_le_left _ _
  have hx := abs_le.2 ⟨hx0.1, hx0.2⟩
  set t1 : ℝ := x0 * c with ht1
  have ht1a : |t1| < 1 := by
    rw [ht1, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < c)]
    nlinarith
  have ht1b : |t1 - x0| < η := by
    have : t1 - x0 = -(x0 * (min η 1 / 2)) := by rw [ht1, hc]; ring
    rw [this, abs_neg, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < min η 1 / 2)]
    nlinarith [abs_nonneg x0]
  have ht1c := abs_lt.1 ht1a
  set θ1 : ℝ := Real.arccos t1
  have hθ0 : 0 < θ1 := Real.arccos_pos.2 ht1c.2
  have hθπ : θ1 < π := Real.arccos_lt_pi.2 ht1c.1
  have hcos : cos θ1 = t1 := Real.cos_arccos ht1c.1.le ht1c.2.le
  have hgpos : 0 < g θ1 := by
    simp only [hgdef, hfdef, hcos]
    exact mul_pos (lt_max_of_lt_right (by linarith)) (plancherel_pos hq hθ0 hθπ)
  show 0 < ∫ θ in (0 : ℝ)..π, g θ
  have hgi : IntervalIntegrable g volume 0 π := hgc.intervalIntegrable 0 π
  have hg0' : 0 ≤ᵐ[volume.restrict (Set.uIoc 0 π)] g := ae_of_all _ fun θ => hg0 θ
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hg0' hgi]
  refine ⟨pi_pos, ?_⟩
  have hopen : IsOpen (Function.support g ∩ Set.Ioo 0 π) := hgc.isOpen_support.inter isOpen_Ioo
  have hne : (Function.support g ∩ Set.Ioo 0 π).Nonempty := ⟨θ1, hgpos.ne', hθ0, hθπ⟩
  exact lt_of_lt_of_le (hopen.measure_pos volume hne)
    (measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self))

/-- **The analytic half of Serre's route**: if finite families of points of `[−1, 1]` have normalized power sums tending to the
law's for every polynomial, every point of `[−1, 1]` is within any `η > 0` of one of them. -/
theorem dense_of_moments {q : ℝ} (hq : 1 < q) {ι : ℕ → Type} [∀ j, Fintype (ι j)] (s : ∀ j, Finset (ι j))
    (x : ∀ j, ι j → ℝ) (hx : ∀ j, ∀ i ∈ s j, x j i ∈ Set.Icc (-1 : ℝ) 1)
    (hlim : ∀ P : Polynomial ℝ, Tendsto (fun j => (Fintype.card (ι j) : ℝ)⁻¹ * ∑ i ∈ s j, P.eval (x j i)) atTop
      (𝓝 (planch q fun t => P.eval t)))
    {x0 : ℝ} (hx0 : x0 ∈ Set.Icc (-1 : ℝ) 1) {η : ℝ} (hη : 0 < η) : ∃ j, ∃ i ∈ s j, |x j i - x0| < η := by
  by_contra H
  push Not at H
  set f : ℝ → ℝ := fun t => max 0 (η - |t - x0|) with hfdef
  have hfc : Continuous f := continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).abs))
  have hΛ := planch_tent_pos hq hx0 hη
  set Λf := planch q f with hΛf
  set ε : ℝ := Λf / 4 with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hfc.continuousOn ε hε
  -- every normalized sum is at most `ε`
  have hup : ∀ j, (Fintype.card (ι j) : ℝ)⁻¹ * ∑ i ∈ s j, P.eval (x j i) ≤ ε := by
    intro j
    have h1 : ∀ i ∈ s j, P.eval (x j i) ≤ ε := fun i hi => by
      have hf0 : f (x j i) = 0 := by
        simp only [hfdef]
        exact max_eq_left (by linarith [H j i hi])
      have := hP (x j i) (hx j i hi)
      rw [hf0, sub_zero] at this
      exact (abs_lt.1 this).2.le
    have h2 : ∑ i ∈ s j, P.eval (x j i) ≤ ((s j).card : ℝ) * ε := by
      calc ∑ i ∈ s j, P.eval (x j i) ≤ ∑ _i ∈ s j, ε := Finset.sum_le_sum h1
        _ = ((s j).card : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((s j).card : ℝ) ≤ Fintype.card (ι j) := by exact_mod_cast Finset.card_le_univ _
    rcases (Nat.cast_nonneg (Fintype.card (ι j)) : (0 : ℝ) ≤ _).eq_or_lt with hc | hc
    · rw [← hc, _root_.inv_zero, zero_mul]; exact hε.le
    · calc (Fintype.card (ι j) : ℝ)⁻¹ * ∑ i ∈ s j, P.eval (x j i)
          ≤ (Fintype.card (ι j) : ℝ)⁻¹ * (((s j).card : ℝ) * ε) :=
            mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hc.le)
        _ ≤ (Fintype.card (ι j) : ℝ)⁻¹ * ((Fintype.card (ι j) : ℝ) * ε) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hε.le) (inv_nonneg.2 hc.le)
        _ = ε := by field_simp
  have hPle : planch q (fun t => P.eval t) ≤ ε := le_of_tendsto' (hlim P) hup
  -- and the law of `P` is at least `Λ f − ε`
  have hPc : Continuous fun t => P.eval t := P.continuous
  have hlow : Λf - ε ≤ planch q (fun t => P.eval t) := by
    have hint1 : IntervalIntegrable (fun θ => (f (cos θ) - ε) * RH.HeckeAngleLaw.plancherel q θ) volume 0 π :=
      (planch_integrand_continuous hq (f := fun t => f t - ε) (hfc.sub continuous_const)).intervalIntegrable 0 π
    have hint2 : IntervalIntegrable (fun θ => P.eval (cos θ) * RH.HeckeAngleLaw.plancherel q θ) volume 0 π :=
      (planch_integrand_continuous hq hPc).intervalIntegrable 0 π
    have hmono : ∫ θ in (0 : ℝ)..π, (f (cos θ) - ε) * RH.HeckeAngleLaw.plancherel q θ ≤
        ∫ θ in (0 : ℝ)..π, P.eval (cos θ) * RH.HeckeAngleLaw.plancherel q θ := by
      refine intervalIntegral.integral_mono_on pi_pos.le hint1 hint2 fun θ _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (plancherel_nonneg hq θ)
      have := hP (cos θ) ⟨neg_one_le_cos θ, cos_le_one θ⟩
      linarith [(abs_lt.1 this).1]
    have hsplit : ∫ θ in (0 : ℝ)..π, (f (cos θ) - ε) * RH.HeckeAngleLaw.plancherel q θ = Λf - ε := by
      have hintf : IntervalIntegrable (fun θ => f (cos θ) * RH.HeckeAngleLaw.plancherel q θ) volume 0 π :=
        (planch_integrand_continuous hq hfc).intervalIntegrable 0 π
      have hintc : IntervalIntegrable (fun θ => ε * RH.HeckeAngleLaw.plancherel q θ) volume 0 π :=
        (continuous_const.mul (plancherel_continuous hq)).intervalIntegrable 0 π
      simp_rw [sub_mul]
      rw [intervalIntegral.integral_sub hintf hintc, intervalIntegral.integral_const_mul,
        RH.HeckeAngleLaw.plancherel_mass hq, mul_one, hΛf]
      rfl
    unfold planch
    linarith
  have : Λf ≤ 2 * ε := by linarith
  rw [hεdef] at this
  linarith

/-! ## The network's spectrum -/

/-- **The symmetrized step** of a network: `√mᵢ · countᵢⱼ / √mⱼ`. -/
def symStep {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) : Matrix ι ι ℝ :=
  fun i j => √(F.mass i) * (F.count i j : ℝ) / √(F.mass j)

theorem sqrt_mass_pos {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) (i : ι) : 0 < √(F.mass i) :=
  Real.sqrt_pos.2 (F.mass_pos i)

/-- **Eichler's balance makes it symmetric.** -/
theorem symStep_symm {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) (i j : ι) : symStep F j i = symStep F i j := by
  have hi := sqrt_mass_pos F i
  have hj := sqrt_mass_pos F j
  have hb := F.balance i j
  have si := Real.sq_sqrt (F.mass_pos i).le
  have sj := Real.sq_sqrt (F.mass_pos j).le
  unfold symStep
  rw [div_eq_div_iff hi.ne' hj.ne']
  have e1 : √(F.mass j) * (F.count j i : ℝ) * √(F.mass j) = F.mass j * F.count j i := by
    rw [show √(F.mass j) * (F.count j i : ℝ) * √(F.mass j) = √(F.mass j) ^ 2 * F.count j i by ring, sj]
  have e2 : √(F.mass i) * (F.count i j : ℝ) * √(F.mass i) = F.mass i * F.count i j := by
    rw [show √(F.mass i) * (F.count i j : ℝ) * √(F.mass i) = √(F.mass i) ^ 2 * F.count i j by ring, si]
  rw [e1, e2, hb]

theorem symStep_isHermitian {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) : (symStep F).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by rw [star_trivial]; exact symStep_symm F i j

/-- **The network's eigenvalues**, with multiplicity. -/
def netEig {ι : Type*} [Fintype ι] [DecidableEq ι] (F : HalfStepFamily ι) : ι → ℝ := (symStep_isHermitian F).eigenvalues

/-- The vacuum of the symmetrized step: `(√mᵢ)ᵢ`, of value `q + 1`. -/
theorem symStep_vacuum {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) (i : ι) :
    ∑ j, symStep F i j * √(F.mass j) = ((F.q : ℝ) + 1) * √(F.mass i) := by
  have hw : ∑ j, (F.count i j : ℝ) = (F.q : ℝ) + 1 := by exact_mod_cast F.ward i
  have : ∀ j, symStep F i j * √(F.mass j) = √(F.mass i) * (F.count i j : ℝ) := fun j => by
    unfold symStep; field_simp [(sqrt_mass_pos F j).ne']
  simp_rw [this]
  rw [← Finset.mul_sum, hw]; ring

/-- **Every eigenvalue but the vacuum's is a network value**: `vᵢ/√mᵢ` is an eigenvector of the counts, and its weighted sum
`Σ √mᵢ vᵢ` is zero because `v` is orthogonal to the vacuum. -/
theorem netEig_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (F : HalfStepFamily ι) {k : ι}
    (hk : netEig F k ≠ (F.q : ℝ) + 1) : netEig F k ∈ (brandtStep F).vals := by
  set hS := symStep_isHermitian F
  set v : ι → ℝ := ⇑(hS.eigenvectorBasis k) with hv
  have hmv : symStep F *ᵥ v = netEig F k • v := hS.mulVec_eigenvectorBasis k
  have hrow : ∀ i, ∑ j, symStep F i j * v j = netEig F k * v i := fun i => by
    have := congrFun hmv i
    simpa [Matrix.mulVec, dotProduct] using this
  -- orthogonal to the vacuum
  have horth : ∑ i, √(F.mass i) * v i = 0 := by
    have h1 : ∑ i, √(F.mass i) * (∑ j, symStep F i j * v j) = netEig F k * ∑ i, √(F.mass i) * v i := by
      simp_rw [hrow]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i, √(F.mass i) * (∑ j, symStep F i j * v j) = ((F.q : ℝ) + 1) * ∑ i, √(F.mass i) * v i := by
      calc ∑ i, √(F.mass i) * (∑ j, symStep F i j * v j)
          = ∑ j, v j * ∑ i, symStep F j i * √(F.mass i) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [symStep_symm]; ring
        _ = ∑ j, v j * (((F.q : ℝ) + 1) * √(F.mass j)) := by simp_rw [symStep_vacuum]
        _ = ((F.q : ℝ) + 1) * ∑ i, √(F.mass i) * v i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h3 : (netEig F k - ((F.q : ℝ) + 1)) * ∑ i, √(F.mass i) * v i = 0 := by rw [sub_mul]; linarith
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hk)
  -- the eigenvector of the counts
  have hv0 : v ≠ 0 := by
    intro h
    have h1 : ‖hS.eigenvectorBasis k‖ = 1 := hS.eigenvectorBasis.orthonormal.1 k
    have h2 : hS.eigenvectorBasis k = 0 := by
      ext i; have := congrFun h i; simpa [hv] using this
    rw [h2, norm_zero] at h1; exact zero_ne_one h1
  refine ⟨fun i => v i / √(F.mass i), ?_, ?_, ?_⟩
  · intro h
    apply hv0
    funext i
    have := congrFun h i
    simp only [Pi.zero_apply, div_eq_zero_iff] at this
    rcases this with h' | h'
    · exact h'
    · exact absurd h' (sqrt_mass_pos F i).ne'
  · rw [← horth]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs := sqrt_mass_pos F i
    have := Real.sq_sqrt (F.mass_pos i).le
    field_simp
    rw [this]
    ring
  · intro i
    have hi := sqrt_mass_pos F i
    have hsum : ∑ j, (F.count i j : ℝ) * (v j / √(F.mass j)) = (∑ j, symStep F i j * v j) / √(F.mass i) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold symStep
      field_simp [(sqrt_mass_pos F j).ne']
    rw [hsum, hrow]
    field_simp

/-! ## Serre's moments give the density -/

/-- **Serre's equidistribution for a sequence of Ramanujan networks of degree `q`**, read on the spectra with the vacuum left
out and divided by `2√q`: for every polynomial `P`, `(1/|ι_j|) Σ_{λ ≠ q+1} P(λ/2√q) → ∫₀^π P(cos θ) μ_q(θ) dθ`. -/
def SerreMoments (q : ℕ) : Prop :=
  ∃ (ι : ℕ → Type) (_ : ∀ j, Fintype (ι j)) (_ : ∀ j, DecidableEq (ι j)) (F : ∀ j, HalfStepFamily (ι j)),
    (∀ j, (F j).q = q) ∧ (∀ j, (F j).Ramanujan) ∧ ∀ P : Polynomial ℝ,
      Tendsto (fun j => (Fintype.card (ι j) : ℝ)⁻¹ *
          ∑ i ∈ Finset.univ.filter (fun i => netEig (F j) i ≠ (q : ℝ) + 1), P.eval (netEig (F j) i / (2 * √(q : ℝ))))
        atTop (𝓝 (planch q fun t => P.eval t))

/-- **The network fills the band**: Serre's moments at `q` give `NetworkDense q`. -/
theorem networkDense_of_serre {q : ℕ} (hq : 2 ≤ q) (h : SerreMoments q) : NetworkDense q := by
  obtain ⟨ι, _, _, F, hFq, hFR, hlim⟩ := h
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hs : 0 < √(q : ℝ) := Real.sqrt_pos.2 (by linarith)
  intro l hl
  rw [Metric.mem_closure_iff]
  intro ε hε
  set s : ∀ j, Finset (ι j) := fun j => Finset.univ.filter (fun i => netEig (F j) i ≠ (q : ℝ) + 1)
  set x : ∀ j, ι j → ℝ := fun j i => netEig (F j) i / (2 * √(q : ℝ))
  have hmem : ∀ j, ∀ i ∈ s j, netEig (F j) i ∈ networkVals q := fun j i hi => by
    have hne : netEig (F j) i ≠ ((F j).q : ℝ) + 1 := by rw [hFq j]; exact (Finset.mem_filter.1 hi).2
    exact ⟨ι j, inferInstance, F j, hFq j, hFR j, netEig_mem (F j) hne⟩
  have hx : ∀ j, ∀ i ∈ s j, x j i ∈ Set.Icc (-1 : ℝ) 1 := fun j i hi => by
    have hb := (band_iff_abs (show (0 : ℝ) ≤ q by positivity)).1 (networkVals_band (hmem j i hi))
    have h2 : |x j i| ≤ 1 := by
      simp only [x]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * √(q : ℝ)), div_le_one (by positivity)]
      exact hb
    exact ⟨(abs_le.1 h2).1, (abs_le.1 h2).2⟩
  have hl' := (band_iff_abs (show (0 : ℝ) ≤ q by positivity)).1 hl
  have hx0 : l / (2 * √(q : ℝ)) ∈ Set.Icc (-1 : ℝ) 1 := by
    have h2 : |l / (2 * √(q : ℝ))| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * √(q : ℝ)), div_le_one (by positivity)]
      exact hl'
    exact ⟨(abs_le.1 h2).1, (abs_le.1 h2).2⟩
  obtain ⟨j, i, hi, hclose⟩ := dense_of_moments hq1 s x hx hlim hx0 (show 0 < ε / (2 * √(q : ℝ)) by positivity)
  refine ⟨netEig (F j) i, hmem j i hi, ?_⟩
  rw [Real.dist_eq]
  simp only [x] at hclose
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * √(q : ℝ)),
    div_lt_div_iff_of_pos_right (by positivity)] at hclose
  rw [abs_sub_comm]
  exact hclose

/-- **Ramanujan–Petersson from Serre's moments**: with `SerreMoments p` at every prime, `RamanujanPetersson` holds exactly when
every wave's `λ_p` is a limit of network values at `p`. -/
theorem rp_iff_of_serre (hS : ∀ p : ℕ, p.Prime → SerreMoments p) :
    RH.GravityLaw.WaveRamanujan.RamanujanPetersson ↔
      ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), RH.BilliardBound.HeckeWave ψ s lam → ∀ p : ℕ, p.Prime →
        (lam p).re ∈ closure (networkVals p) :=
  rp_iff_network_limits fun p hp => networkDense_of_serre hp.two_le (hS p hp)

end RH.PastExtremal

#print axioms RH.PastExtremal.planch_tent_pos
#print axioms RH.PastExtremal.dense_of_moments
#print axioms RH.PastExtremal.symStep_isHermitian
#print axioms RH.PastExtremal.netEig_mem
#print axioms RH.PastExtremal.networkDense_of_serre
#print axioms RH.PastExtremal.rp_iff_of_serre
