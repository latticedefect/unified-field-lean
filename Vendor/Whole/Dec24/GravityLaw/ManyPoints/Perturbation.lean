import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Eigenvalues

/-!
# A closed form plus a relatively bounded coupling

`j : Q → H` is the embedding of a form domain whose norm is `‖u‖² = ‖j u‖² + q₀(u)`, so the form `q₀` is `M = 1`. `B ≥ 0`
is the operator of a second form `v(u) = ⟨u, B u⟩` with `v ≤ C q₀`, and `pert B ε = 1 + ε B` is the form `q₀ + ε v`.

* `spectral_of_family`: a Hilbert basis of weak eigenvectors of `q₀` whose eigenvalues have finite sublevel sets, listed
  in increasing order.
* `Spectral.isCompact_emb`: then `j` is compact, so every form `q₀ + ε v` has compact resolvent and a list of eigenvalues.
* `lam_bounds`: `λ_n(ε) ≤ λ_n(ε') ≤ (1 + C (ε' − ε)) λ_n(ε)` for `0 ≤ ε ≤ ε'`.
* `continuousOn_lamAt`, `tendsto_lamAt_zero`, `tendsto_lamAt_exp`: the eigenvalues are continuous in the coupling and tend
  to the uncoupled ones, also along `ε = e^{−2τ}`, `τ → ∞`.

On the proof path: `q₀` is the energy of `N` points of space on the table and `v` the lattice coupling.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open Filter Topology Complex Set

open scoped InnerProductSpace

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

/-! ## 1. The uncoupled form -/

/-- A Hilbert basis of weak eigenvectors of the form `‖u‖² − ‖j u‖²`, with finite sublevel sets of eigenvalues, listed in
increasing order. -/
theorem spectral_of_family {κ : Type*} [Infinite κ] [Countable κ] {j : FormEmb Q H} (e : HilbertBasis κ ℂ H)
    (φ : κ → Q) (L : κ → ℝ) (hφ : ∀ i, j.emb (φ i) = e i)
    (heig : ∀ i v, ⟪v, φ i⟫_ℂ = (1 + L i : ℂ) * ⟪j.emb v, e i⟫_ℂ) (hfin : ∀ R, {i | L i ≤ R}.Finite) :
    ∃ (g : ℕ ≃ κ) (S : Spectral j (1 : Q →L[ℂ] Q)), (∀ n, S.e n = e (g n)) ∧ S.lam = L ∘ g := by
  obtain ⟨g, hg1, hg2⟩ := exists_monotone_enum L hfin
  have hsp : ⊤ ≤ (Submodule.span ℂ (Set.range fun n => e (g n))).topologicalClosure := by
    have : Set.range (fun n => e (g n)) = Set.range e := g.surjective.range_comp e
    rw [this, e.dense_span]
  refine ⟨g, { e := HilbertBasis.mk (e.orthonormal.comp _ g.injective) hsp
               φ := fun n => φ (g n)
               lam := L ∘ g
               emb_φ := fun n => by rw [hφ, HilbertBasis.coe_mk]; rfl
               eig := fun n v => by rw [HilbertBasis.coe_mk]; exact heig (g n) v
               mono := hg1
               tend := hg2 }, fun n => ?_, rfl⟩
  exact congrFun (HilbertBasis.coe_mk (e.orthonormal.comp _ g.injective) hsp) n

theorem Spectral.nonneg {j : FormEmb Q H} {M : Q →L[ℂ] Q} (S : Spectral j M) (hM : 1 ≤ M) (n : ℕ) : 0 ≤ S.lam n := by
  have h1 := norm_sq_le_inner hM (S.φ n)
  rw [S.inner_φ, if_pos rfl] at h1
  have h2 := j.contr (S.φ n)
  rw [S.emb_φ, S.e.orthonormal.1 n] at h2
  simp only [add_re, one_re, ofReal_re] at h1
  nlinarith

/-- **Eigenvalues tending to infinity make the embedding of the form domain compact.** -/
theorem Spectral.isCompact_emb {j : FormEmb Q H} (S : Spectral j (1 : Q →L[ℂ] Q)) : IsCompactOperator j.emb := by
  let P : ℕ → Q →L[ℂ] H := fun n => ∑ k ∈ Finset.range n, ((innerSL ℂ (S.e k)) ∘L j.emb).smulRight (S.e k)
  have hPc : ∀ n, IsCompactOperator (P n) := fun n => by
    have h1 : ∀ k, IsCompactOperator (((innerSL ℂ (S.e k)) ∘L j.emb).smulRight (S.e k) : Q →L[ℂ] H) := fun k => by
      have h2 : IsCompactOperator (ContinuousLinearMap.toSpanSingleton ℂ (S.e k)) :=
        isCompactOperator_of_locallyCompactSpace_rng _
      exact h2.comp_clm ((innerSL ℂ (S.e k)) ∘L j.emb)
    exact Submodule.sum_mem (compactOperator (RingHom.id ℂ) Q H) fun k _ => h1 k
  have hP : ∀ n u, ‖(j.emb - P n) u‖ ≤ (√(1 + S.lam n))⁻¹ * ‖u‖ := by
    intro n u
    have hl : 0 < 1 + S.lam n := by have := S.nonneg le_rfl n; linarith
    set w : Q := ∑ k ∈ Finset.range n, ⟪S.e k, j.emb u⟫_ℂ • S.φ k with hw
    have hPw : P n u = j.emb w := by
      simp only [P, hw, map_sum, map_smul, S.emb_φ]
      rw [sum_apply]
      rfl
    have horth : ∀ k < n, ⟪S.e k, j.emb (u - w)⟫_ℂ = 0 := fun k hk => by
      rw [map_sub, inner_sub_right, hw, map_sum, inner_sum, Finset.sum_eq_single k]
      · rw [map_smul, inner_smul_right, S.emb_φ, orthonormal_iff_ite.1 S.e.orthonormal, if_pos rfl, mul_one, sub_self]
      · intro m _ hm
        rw [map_smul, inner_smul_right, S.emb_φ, orthonormal_iff_ite.1 S.e.orthonormal, if_neg (Ne.symm hm), mul_zero]
      · exact fun h => absurd (Finset.mem_range.2 hk) h
    have h1 := S.rayleigh_ge le_rfl n (u - w) horth
    have h2 : (⟪u - w, (1 : Q →L[ℂ] Q) (u - w)⟫_ℂ).re = ‖u - w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [h2] at h1
    have h3 : ⟪u - w, w⟫_ℂ = 0 := by
      rw [hw, inner_sum]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [inner_smul_right]
      have h4 := S.eig k (u - w)
      rw [one_apply_eq_self] at h4
      rw [h4, ← inner_conj_symm (j.emb (u - w)), horth k (Finset.mem_range.1 hk), map_zero, mul_zero, mul_zero]
    have h5 : ‖u‖ ^ 2 = ‖u - w‖ ^ 2 + ‖w‖ ^ 2 := by
      have := @norm_add_sq ℂ Q _ _ _ (u - w) w
      rw [sub_add_cancel, h3] at this
      simpa using this
    have h6 : (1 + S.lam n) * ‖j.emb (u - w)‖ ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖w‖]
    have h7 : (j.emb - P n) u = j.emb (u - w) := by rw [sub_apply, hPw, map_sub]
    rw [h7]
    have hs : 0 < √(1 + S.lam n) := Real.sqrt_pos.2 hl
    rw [inv_mul_eq_div, le_div_iff₀ hs]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, Real.sq_sqrt hl.le]
    linarith
  have hlim : Tendsto P atTop (𝓝 j.emb) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n => (√(1 + S.lam n))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _ S.tend))
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
    rw [norm_sub_rev]
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (hP n)
  exact isCompactOperator_of_tendsto hlim (Eventually.of_forall hPc)

/-! ## 2. The coupled form -/

/-- The operator `1 + ε B` of the form `q₀ + ε v`. -/
def pert (B : Q →L[ℂ] Q) (ε : ℝ) : Q →L[ℂ] Q := 1 + (ε : ℂ) • B

theorem inner_pert (B : Q →L[ℂ] Q) (ε : ℝ) (u v : Q) : ⟪u, pert B ε v⟫_ℂ = ⟪u, v⟫_ℂ + ε * ⟪u, B v⟫_ℂ := by
  rw [pert, add_apply, one_apply_eq_self, smul_apply, inner_add_right, inner_smul_right]

theorem re_inner_pert (B : Q →L[ℂ] Q) (ε : ℝ) (u : Q) :
    (⟪u, pert B ε u⟫_ℂ).re = ‖u‖ ^ 2 + ε * (⟪u, B u⟫_ℂ).re := by
  rw [inner_pert, add_re, re_ofReal_mul]
  congr 1
  exact inner_self_eq_norm_sq (𝕜 := ℂ) u

theorem pert_zero (B : Q →L[ℂ] Q) : pert B 0 = 1 := by simp [pert]

theorem continuous_pert (B : Q →L[ℂ] Q) : Continuous (pert B) := by unfold pert; fun_prop

theorem one_le_pert {B : Q →L[ℂ] Q} (hB : B.IsPositive) {ε : ℝ} (hε : 0 ≤ ε) : 1 ≤ pert B ε := by
  rw [ContinuousLinearMap.le_def, pert, add_sub_cancel_left]
  exact hB.smul_of_nonneg (by exact_mod_cast hε)

section coupled

variable {j : FormEmb Q H} {B : Q →L[ℂ] Q} (hB : B.IsPositive) {C : ℝ} (hC : 0 ≤ C)
  (hBC : ∀ u, (⟪u, B u⟫_ℂ).re ≤ C * (‖u‖ ^ 2 - ‖j.emb u‖ ^ 2))
include hB hC hBC

/-- **The eigenvalues grow with the coupling, by a factor at most `1 + C (ε' − ε)`.** -/
theorem lam_bounds {ε ε' : ℝ} (hε : 0 ≤ ε) (h : ε ≤ ε') (S : Spectral j (pert B ε)) (S' : Spectral j (pert B ε'))
    (n : ℕ) : S.lam n ≤ S'.lam n ∧ S'.lam n ≤ (1 + C * (ε' - ε)) * S.lam n := by
  have hp : ∀ u, 0 ≤ (⟪u, B u⟫_ℂ).re := fun u => hB.re_inner_nonneg_right u
  constructor
  · have := S'.le_of_form_le S (one_le_pert hB hε) zero_le_one (b := 0) (fun u => by
      rw [re_inner_pert, re_inner_pert]
      nlinarith [mul_le_mul_of_nonneg_right h (hp u)]) n
    linarith
  · have hd : 0 ≤ ε' - ε := sub_nonneg.2 h
    have := S.le_of_form_le S' (one_le_pert hB (hε.trans h)) (a := 1 + C * (ε' - ε)) (b := -(C * (ε' - ε)))
      (by positivity) (fun u => by
        rw [re_inner_pert, re_inner_pert]
        have h1 := mul_le_mul_of_nonneg_left (hBC u) hd
        have h2 : 0 ≤ C * (ε' - ε) * (ε * (⟪u, B u⟫_ℂ).re) := by
          have := hp u
          positivity
        nlinarith) n
    linarith

end coupled

variable [TopologicalSpace.SeparableSpace H] (hH : ¬ FiniteDimensional ℂ H) {j : FormEmb Q H}
  (S₀ : Spectral j (1 : Q →L[ℂ] Q)) {B : Q →L[ℂ] Q} (hB : B.IsPositive)

/-- The eigenvector data of the form `q₀ + ε v`, `ε ≥ 0`. -/
def specAt (ε : ℝ) (hε : 0 ≤ ε) : Spectral j (pert B ε) :=
  (exists_spectral hH j S₀.isCompact_emb (one_le_pert hB hε)).some

/-- The `n`-th eigenvalue of the form `q₀ + ε v`; the coupling is `max ε 0`. -/
def lamAt (n : ℕ) (ε : ℝ) : ℝ := (specAt hH S₀ hB (max ε 0) (le_max_right _ _)).lam n

/-- It is the `n`-th eigenvalue in every increasing list of the eigenvalues of `q₀ + ε v`. -/
theorem lamAt_eq {ε : ℝ} (hε : 0 ≤ ε) (S : Spectral j (pert B ε)) (n : ℕ) : lamAt hH S₀ hB n ε = S.lam n := by
  have key : ∀ (ε' : ℝ) (h : ε' = ε) (hε' : 0 ≤ ε'), (specAt hH S₀ hB ε' hε').lam n = S.lam n := by
    rintro _ rfl hε'
    exact congrFun (Spectral.unique _ S (one_le_pert hB hε')) n
  exact key _ (max_eq_left hε) _

theorem lamAt_zero (n : ℕ) : lamAt hH S₀ hB n 0 = S₀.lam n := by
  have S : Spectral j (pert B 0) := specAt hH S₀ hB 0 le_rfl
  rw [lamAt_eq hH S₀ hB le_rfl S]
  have key : ∀ (M : Q →L[ℂ] Q) (_ : M = 1) (S : Spectral j M), S.lam n = S₀.lam n := by
    rintro _ rfl S
    exact congrFun (Spectral.unique S S₀ le_rfl) n
  exact key _ (pert_zero B) S

variable {C : ℝ} (hC : 0 ≤ C) (hBC : ∀ u, (⟪u, B u⟫_ℂ).re ≤ C * (‖u‖ ^ 2 - ‖j.emb u‖ ^ 2))
include hC hBC

theorem lamAt_bounds {ε ε' : ℝ} (hε : 0 ≤ ε) (h : ε ≤ ε') (n : ℕ) :
    lamAt hH S₀ hB n ε ≤ lamAt hH S₀ hB n ε' ∧
      lamAt hH S₀ hB n ε' ≤ (1 + C * (ε' - ε)) * lamAt hH S₀ hB n ε := by
  rw [lamAt_eq hH S₀ hB hε (specAt hH S₀ hB ε hε), lamAt_eq hH S₀ hB (hε.trans h) (specAt hH S₀ hB ε' (hε.trans h))]
  exact lam_bounds hB hC hBC hε h _ _ n

/-- **The eigenvalues are continuous in the coupling**, on `ε ≥ 0`. -/
theorem continuousOn_lamAt (n : ℕ) : ContinuousOn (lamAt hH S₀ hB n) (Ici 0) := by
  have h0 : ∀ ε : ℝ, 0 ≤ ε → 0 ≤ lamAt hH S₀ hB n ε := fun ε hε => by
    rw [lamAt_eq hH S₀ hB hε (specAt hH S₀ hB ε hε)]
    exact Spectral.nonneg _ (one_le_pert hB hε) n
  intro ε₀ hε₀
  have hε₀ : 0 ≤ ε₀ := hε₀
  -- on `[0, ε₀ + 1]` the function is Lipschitz with constant `C λ_n(ε₀ + 1)`
  set K := C * lamAt hH S₀ hB n (ε₀ + 1) with hK
  have hlip : ∀ ε ∈ Ici (0 : ℝ) ∩ Iio (ε₀ + 1), |lamAt hH S₀ hB n ε - lamAt hH S₀ hB n ε₀| ≤ K * |ε - ε₀| := by
    rintro ε ⟨h1, h2⟩
    have h1 : 0 ≤ ε := h1
    have h2 : ε < ε₀ + 1 := h2
    have main : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ ε₀ + 1 →
        |lamAt hH S₀ hB n b - lamAt hH S₀ hB n a| ≤ K * (b - a) := by
      intro a b ha hab hb
      have k1 := lamAt_bounds hH S₀ hB hC hBC ha hab n
      have k2 := (lamAt_bounds hH S₀ hB hC hBC ha (hab.trans hb) n).1
      rw [abs_of_nonneg (by linarith [k1.1])]
      have k3 : C * (b - a) * lamAt hH S₀ hB n a ≤ C * (b - a) * lamAt hH S₀ hB n (ε₀ + 1) :=
        mul_le_mul_of_nonneg_left k2 (mul_nonneg hC (sub_nonneg.2 hab))
      rw [hK]
      nlinarith [k1.2]
    rcases le_total ε ε₀ with h | h
    · rw [abs_sub_comm, abs_sub_comm ε, abs_of_nonneg (sub_nonneg.2 h)]
      exact main ε ε₀ h1 h (by linarith)
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact main ε₀ ε hε₀ h h2.le
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hg : Tendsto (fun ε : ℝ => K * |ε - ε₀|) (𝓝[Ici 0] ε₀) (𝓝 0) := by
    have : Continuous fun ε : ℝ => K * |ε - ε₀| := by fun_prop
    have h := (this.tendsto ε₀).mono_left (nhdsWithin_le_nhds (s := Ici 0))
    simpa using h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
  have hm : Ici (0 : ℝ) ∩ Iio (ε₀ + 1) ∈ 𝓝[Ici 0] ε₀ :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds (by linarith))
  filter_upwards [hm] with ε hε
  exact hlip ε hε

/-- **As the coupling tends to `0` the eigenvalues tend to the uncoupled ones.** -/
theorem tendsto_lamAt_zero (n : ℕ) : Tendsto (lamAt hH S₀ hB n) (𝓝[≥] 0) (𝓝 (S₀.lam n)) := by
  have h := continuousOn_lamAt hH S₀ hB hC hBC n 0 (mem_Ici.2 le_rfl)
  rw [ContinuousWithinAt, lamAt_zero] at h
  exact h

/-- **Decoupling at the singularity**: with the coupling `e^{−2τ}`, `0 ≤ λ_n(e^{−2τ}) − λ_n ≤ C e^{−2τ} λ_n`, and the
eigenvalues tend to the uncoupled ones as `τ → ∞`. -/
theorem tendsto_lamAt_exp (n : ℕ) :
    (∀ τ : ℝ, S₀.lam n ≤ lamAt hH S₀ hB n (Real.exp (-2 * τ)) ∧
      lamAt hH S₀ hB n (Real.exp (-2 * τ)) ≤ (1 + C * Real.exp (-2 * τ)) * S₀.lam n) ∧
    Tendsto (fun τ : ℝ => lamAt hH S₀ hB n (Real.exp (-2 * τ))) atTop (𝓝 (S₀.lam n)) := by
  constructor
  · intro τ
    have h := lamAt_bounds hH S₀ hB hC hBC le_rfl (Real.exp_pos (-2 * τ)).le n
    rwa [lamAt_zero, sub_zero] at h
  · have h1 : Tendsto (fun τ : ℝ => Real.exp (-2 * τ)) atTop (𝓝[≥] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun τ => (Real.exp_pos _).le⟩
      exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    exact (tendsto_lamAt_zero hH S₀ hB hC hBC n).comp h1

end RH.GravityLaw.ManyPoints
