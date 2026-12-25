import Vendor.Whole.Dec25.RootIILimit.ConeEnergy
import Vendor.Whole.Dec25.RootIILimit.TimesEnergy
import Vendor.Whole.Dec25.RootIILimit.CausalClause

/-!
# From velocities to commutators, for the uncut Gowdy lattices

* `overlap_seq`, `overlap_pair_le`: for four solutions of the weak equation the difference of two overlaps through a unitary operator moves at most at the rate of the difference of the two matrix elements of its
  commutator with the Hamiltonian.
* `act_form`: a product of insertions with a bounded gradient on a vector of the form domain stays there, at every time.
* `VelocityCone T L g c B V ω C` (**a named proposition, not proved**): for supports farther apart than `C τ σ` the matrix elements of the commutator of the *velocity* of `e^{iΦ_v(h)}` at the times `r` between `σ` and `τ`
  with an insertion at the time `σ` tend to `0`, uniformly in `r`. It is the quantum form of `velocity_le` (`CausalWave.lean`).
* **`latticeCausalCone_of_velocity`**: for the Gowdy lattices with the coupling **not cut**, and insertions with bounded gradients, `VelocityCone` with the cone `C` gives `LatticeCausalCone` with the cone `C`;
  `latticeCausal_of_velocity`: at `GowdyField.cone` it gives `LatticeCausal`. `exists_isLimit_gowdy_velocity`: with `UniformTimes` it gives the limit field with ten clauses.

**What this is worth.** `VelocityCone` is the derivative in the time of what is wanted, uniformly in the time: it asks for more than `LatticeCausalCone`, and it is not an independent input. The start is what is proved: at
the time `σ` the two insertions commute, whatever the coupling. The energy bound `gowdy_energy_cone` does **not** give `VelocityCone`: it bounds the energy of one state, the zero-point energy of every point
included (`gowdy_energy_floor`), and a commutator compares two evolutions; the equation of the difference has the second derivatives of `d²` in it, which grow with `d`.

Used by name: `velP`, `inner_velP`, `continuous_velC`, `J_emb_tendsto'`, `hop`, `inner_hop`, `hop_symm`, `continuous_hop` (`TimesForm.lean`; the proof of `overlap_seq` is that of `overlap_le` there, kept as a limit),
`phase_form` (`TimesPhase.lean`), `latU`, `act`, `latU_neg`, `norm_act` (`Words.lean`), `latSys`, `weakAt_of_flow`, `Sys.eq_V`, `Sys.exists_form`, `gRen_data` (`FlowUnique.lean`), `enN_vac` (`TimesEnergy.lean`),
`LatticeCausalCone`, `latticeCausal_iff`, `exists_isLimit_gowdy_causal` (`CausalClause.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.Root.Sys

open scoped Topology InnerProductSpace ComplexConjugate

universe w

/-! ## 1. Two overlaps -/

section overlap

variable {Q : Type*} {H : Type w} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (Y : Sys Q H) (C : Q →L[ℂ] H) (hC : ∀ v q, ⟪v, Y.B q⟫_ℂ = ⟪Y.j.emb v, C q⟫_ℂ)

include hC in
/-- **The velocity of an overlap through a unitary operator**, as a limit of integrals of continuous functions. -/
theorem overlap_seq {W : H ≃ₗᵢ[ℂ] H} {m m' : Q →L[ℂ] Q} (hm : ∀ q, Y.j.emb (m q) = W (Y.j.emb q)) (hm' : ∀ q, Y.j.emb (m' q) = W.symm (Y.j.emb q))
    {u v : ℝ → H} (cu : Continuous u) (cv : Continuous v) (hu : Y.WeakAt C u) (hv : Y.WeakAt C v) {s t D : ℝ}
    (hDu : ∀ r ∈ uIcc s t, ∃ q, Y.j.emb q = u r ∧ ‖q‖ ≤ D) (hDv : ∀ r ∈ uIcc s t, ∃ q, Y.j.emb q = v r ∧ ‖q‖ ≤ D) :
    ∃ (F F' : ℕ → ℝ → ℂ) (B : ℝ), (∀ N, Continuous (F' N)) ∧ (∀ N, ∫ r in s..t, F' N r = F N t - F N s) ∧ (∀ N, ∀ r ∈ uIcc s t, ‖F' N r‖ ≤ B) ∧
      (∀ r ∈ uIcc s t, ∀ p q, Y.j.emb p = u r → Y.j.emb q = v r →
        Tendsto (fun N => F' N r) atTop (𝓝 (-Complex.I * (Y.r r : ℂ) * (⟪m' p, hop Y r q⟫_ℂ - ⟪p, hop Y r (m q)⟫_ℂ)))) ∧
      ∀ r, Tendsto (fun N => F N r) atTop (𝓝 ⟪u r, W (v r)⟫_ℂ) := by
  let Wc : H →L[ℂ] H := W.toContinuousLinearEquiv.toContinuousLinearMap
  have hWc : ∀ x, Wc x = W x := fun _ => rfl
  have hadj : ∀ x y, ⟪x, W y⟫_ℂ = ⟪W.symm x, y⟫_ℂ := fun x y => by
    rw [← W.inner_map_map (W.symm x), LinearIsometryEquiv.apply_symm_apply]
  have dP : ∀ {u : ℝ → H}, Y.WeakAt C u → ∀ N r, HasDerivAt (fun r => Y.P N (u r)) (velP Y C u N r) r := fun {u} hu N r => by
    have e : (fun r => Y.P N (u r)) = fun r => ∑ k ∈ Finset.range N, ⟪Y.S.e k, u r⟫_ℂ • Y.S.e k := funext fun r => Y.P_apply N _
    rw [e]
    exact HasDerivAt.fun_sum fun k _ => (hu k r).smul_const (Y.S.e k)
  have cP : ∀ {u : ℝ → H}, Continuous u → ∀ N, Continuous (velP Y C u N) := fun {u} cu N =>
    continuous_finsetSum _ fun k _ => (continuous_velC Y C cu k).smul continuous_const
  set F : ℕ → ℝ → ℂ := fun N r => ⟪Y.P N (u r), Wc (Y.P N (v r))⟫_ℂ with hF
  set F' : ℕ → ℝ → ℂ := fun N r => ⟪Y.P N (u r), Wc (velP Y C v N r)⟫_ℂ + ⟪velP Y C u N r, Wc (Y.P N (v r))⟫_ℂ with hF'
  have hder : ∀ N r, HasDerivAt (F N) (F' N r) r := fun N r => by
    have h1 : HasDerivAt (fun r => Wc (Y.P N (v r))) (Wc (velP Y C v N r)) r :=
      (Wc.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r (dP hv N r)
    exact (dP hu N r).inner ℂ h1
  have cF' : ∀ N, Continuous (F' N) := fun N =>
    (((Y.P N).continuous.comp cu).inner (Wc.continuous.comp (cP cv N))).add ((cP cu N).inner (Wc.continuous.comp ((Y.P N).continuous.comp cv)))
  have hint : ∀ N, ∫ r in s..t, F' N r = F N t - F N s := fun N =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hder N r) ((cF' N).intervalIntegrable _ _)
  -- the velocity through the form
  have hval : ∀ N r p q, Y.j.emb p = u r → Y.j.emb q = v r → F' N r = -Complex.I * (Y.r r : ℂ) *
      (⟪Y.J N (Y.j.emb (m' (Y.J N (Y.j.emb p)))), hop Y r q⟫_ℂ - ⟪p, hop Y r (Y.J N (Y.j.emb (m (Y.J N (Y.j.emb q)))))⟫_ℂ) := fun N r p q hp hq => by
    have a1 : ⟪Y.P N (u r), Wc (velP Y C v N r)⟫_ℂ = -Complex.I * (Y.r r : ℂ) * ⟪Y.J N (Y.j.emb (m' (Y.J N (Y.j.emb p)))), hop Y r q⟫_ℂ := by
      rw [hWc, hadj, inner_velP Y C hC hq, hm', hp]; rfl
    have a2 : ⟪velP Y C u N r, Wc (Y.P N (v r))⟫_ℂ = Complex.I * (Y.r r : ℂ) * ⟪p, hop Y r (Y.J N (Y.j.emb (m (Y.J N (Y.j.emb q)))))⟫_ℂ := by
      rw [← inner_conj_symm, inner_velP Y C hC hp, map_mul, inner_conj_symm, hop_symm, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, hm, hq,
        neg_neg]
      rfl
    show ⟪Y.P N (u r), Wc (velP Y C v N r)⟫_ℂ + ⟪velP Y C u N r, Wc (Y.P N (v r))⟫_ℂ = _
    rw [a1, a2]; ring
  choose! p hp hpD using hDu
  choose! q hq hqD using hDv
  obtain ⟨b, hb⟩ := (isCompact_uIcc (a := s) (b := t)).exists_bound_of_continuousOn (f := fun r => (Y.r r : ℂ) • hop Y r)
    ((Complex.continuous_ofReal.comp Y.cr).smul (continuous_hop Y)).continuousOn
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hpD s left_mem_uIcc)
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb s left_mem_uIcc)
  refine ⟨F, F', b * (‖m'‖ * D * D + D * (‖m‖ * D)), cF', hint, fun N r hr => ?_, fun r hr p₁ q₁ hp₁ hq₁ => ?_, fun r =>
    (Y.P_tendsto (u r)).inner ((Wc.continuous.tendsto _).comp (Y.P_tendsto (v r)))⟩
  · have e : F' N r = -Complex.I * (⟪Y.J N (Y.j.emb (m' (Y.J N (Y.j.emb (p r))))), ((Y.r r : ℂ) • hop Y r) (q r)⟫_ℂ -
        ⟪p r, ((Y.r r : ℂ) • hop Y r) (Y.J N (Y.j.emb (m (Y.J N (Y.j.emb (q r))))))⟫_ℂ) := by
      rw [hval N r _ _ (hp r hr) (hq r hr), smul_apply, smul_apply, inner_smul_right, inner_smul_right]
      ring
    have n1 : ∀ (M : Q →L[ℂ] Q) (x : Q), ‖x‖ ≤ D → ‖Y.J N (Y.j.emb (M (Y.J N (Y.j.emb x))))‖ ≤ ‖M‖ * D := fun M x hx =>
      (Y.norm_J_emb N _).trans ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((Y.norm_J_emb N x).trans hx) (norm_nonneg _)))
    have n2 : ∀ x y : Q, ‖⟪x, ((Y.r r : ℂ) • hop Y r) y⟫_ℂ‖ ≤ b * (‖x‖ * ‖y‖) := fun x y => by
      refine (norm_inner_le_norm _ _).trans ?_
      have := ((((Y.r r : ℂ) • hop Y r).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hb r hr) (norm_nonneg _)))
      calc ‖x‖ * ‖((Y.r r : ℂ) • hop Y r) y‖ ≤ ‖x‖ * (b * ‖y‖) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
        _ = _ := by ring
    rw [e, norm_mul, norm_neg, Complex.norm_I, one_mul, mul_add]
    refine (norm_sub_le _ _).trans (add_le_add ((n2 _ _).trans ?_) ((n2 _ _).trans ?_))
    · exact mul_le_mul_of_nonneg_left (mul_le_mul (n1 m' _ (hpD r hr)) (hqD r hr) (norm_nonneg _) (by positivity)) hb0
    · exact mul_le_mul_of_nonneg_left (mul_le_mul (hpD r hr) (n1 m _ (hqD r hr)) (norm_nonneg _) hD0) hb0
  · have k1 := J_emb_tendsto' Y ((m'.continuous.tendsto _).comp (Y.J_emb_tendsto p₁))
    have k2 := J_emb_tendsto' Y ((m.continuous.tendsto _).comp (Y.J_emb_tendsto q₁))
    have k3 := ((k1.inner (𝕜 := ℂ) (tendsto_const_nhds (x := hop Y r q₁))).sub
      ((tendsto_const_nhds (x := p₁)).inner (𝕜 := ℂ) (((hop Y r).continuous.tendsto _).comp k2))).const_mul (-Complex.I * (Y.r r : ℂ))
    exact k3.congr fun N => (hval N r _ _ hp₁ hq₁).symm

include hC in
/-- **The difference of two overlaps through a unitary operator** moves at most at the rate of the difference of the two matrix elements of its commutator with the Hamiltonian. -/
theorem overlap_pair_le {W : H ≃ₗᵢ[ℂ] H} {m m' : Q →L[ℂ] Q} (hm : ∀ q, Y.j.emb (m q) = W (Y.j.emb q)) (hm' : ∀ q, Y.j.emb (m' q) = W.symm (Y.j.emb q))
    {u v u₂ v₂ : ℝ → H} (cu : Continuous u) (cv : Continuous v) (hu : Y.WeakAt C u) (hv : Y.WeakAt C v) (cu₂ : Continuous u₂) (cv₂ : Continuous v₂) (hu₂ : Y.WeakAt C u₂) (hv₂ : Y.WeakAt C v₂)
    {s t D K : ℝ} (hDu : ∀ r ∈ uIcc s t, ∃ q, Y.j.emb q = u r ∧ ‖q‖ ≤ D) (hDv : ∀ r ∈ uIcc s t, ∃ q, Y.j.emb q = v r ∧ ‖q‖ ≤ D)
    (hDu₂ : ∀ r ∈ uIcc s t, ∃ q, Y.j.emb q = u₂ r ∧ ‖q‖ ≤ D) (hDv₂ : ∀ r ∈ uIcc s t, ∃ q, Y.j.emb q = v₂ r ∧ ‖q‖ ≤ D)
    (hK : ∀ r ∈ uIcc s t, ∀ p q p₂ q₂, Y.j.emb p = u r → Y.j.emb q = v r → Y.j.emb p₂ = u₂ r → Y.j.emb q₂ = v₂ r →
      |Y.r r| * ‖(⟪m' p, hop Y r q⟫_ℂ - ⟪p, hop Y r (m q)⟫_ℂ) - (⟪m' p₂, hop Y r q₂⟫_ℂ - ⟪p₂, hop Y r (m q₂)⟫_ℂ)‖ ≤ K) :
    ‖(⟪u t, W (v t)⟫_ℂ - ⟪u₂ t, W (v₂ t)⟫_ℂ) - (⟪u s, W (v s)⟫_ℂ - ⟪u₂ s, W (v₂ s)⟫_ℂ)‖ ≤ K * |t - s| := by
  obtain ⟨F, F', B, a1, a2, a3, a4, a5⟩ := overlap_seq Y C hC hm hm' cu cv hu hv hDu hDv
  obtain ⟨F₂, F₂', B₂, b1, b2, b3, b4, b5⟩ := overlap_seq Y C hC hm hm' cu₂ cv₂ hu₂ hv₂ hDu₂ hDv₂
  choose! p hp _ using hDu
  choose! q hq _ using hDv
  choose! p₂ hp₂ _ using hDu₂
  choose! q₂ hq₂ _ using hDv₂
  set G : ℝ → ℂ := fun r => -Complex.I * (Y.r r : ℂ) * (⟪m' (p r), hop Y r (q r)⟫_ℂ - ⟪p r, hop Y r (m (q r))⟫_ℂ) -
    -Complex.I * (Y.r r : ℂ) * (⟪m' (p₂ r), hop Y r (q₂ r)⟫_ℂ - ⟪p₂ r, hop Y r (m (q₂ r))⟫_ℂ) with hG
  have hlim : Tendsto (fun N => ∫ r in s..t, (F' N r - F₂' N r)) atTop (𝓝 (∫ r in s..t, G r)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B + B₂) (Eventually.of_forall fun N => ((a1 N).sub (b1 N)).aestronglyMeasurable)
      (Eventually.of_forall fun N => ae_of_all _ fun r hr => ?_) intervalIntegrable_const (ae_of_all _ fun r hr => ?_)
    · have hr := uIoc_subset_uIcc hr
      exact (norm_sub_le _ _).trans (add_le_add (a3 N r hr) (b3 N r hr))
    · have hr := uIoc_subset_uIcc hr
      exact (a4 r hr _ _ (hp r hr) (hq r hr)).sub (b4 r hr _ _ (hp₂ r hr) (hq₂ r hr))
  have hint : ∀ N, ∫ r in s..t, (F' N r - F₂' N r) = (F N t - F₂ N t) - (F N s - F₂ N s) := fun N => by
    rw [intervalIntegral.integral_sub ((a1 N).intervalIntegrable _ _) ((b1 N).intervalIntegrable _ _), a2, b2]; ring
  have h1 := tendsto_nhds_unique ((((a5 t).sub (b5 t)).sub ((a5 s).sub (b5 s))).congr fun N => (hint N).symm) hlim
  rw [h1]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
  have hr := uIoc_subset_uIcc hr
  rw [hG]
  beta_reduce
  rw [← mul_sub, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact hK r hr _ _ _ _ (hp r hr) (hq r hr) (hp₂ r hr) (hq₂ r hr)

end overlap

/-! ## 2. The lattice -/

section lattice

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ} {g c : ℕ → ℝ → ℝ} {B : ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {ω : ∀ n, HN (n + 1)}

/-- **The evolution of the lattice keeps the form domain**, with a bound on every bounded interval of times. -/
theorem flow_form {n : ℕ} {ε' : ℝ → ℝ} (hd : ∀ τ, HasDerivAt (eps g n) (ε' τ) τ) (hc : Continuous ε') (hr : Continuous (rate L g c n)) (hV : IsLatticeFlow T L g c n (V n)) (s R : ℝ) (hs : |s| ≤ R)
    (q : QN (n + 1)) : ∃ D : ℝ, ∀ r, |r| ≤ R → ∃ q', embN (n + 1) q' = V n r s (embN (n + 1) q) ∧ ‖q'‖ ≤ D := by
  obtain ⟨Cc, hCc⟩ := exists_coupC (n + 1)
  obtain ⟨D, -, hD⟩ := (latSys T L g c n hd hc hr).exists_form R
  refine ⟨D * ‖q‖, fun r hrR => ?_⟩
  obtain ⟨q', k1, k2⟩ := hD s (abs_le.1 hs) r (abs_le.1 hrR) q
  refine ⟨q', ?_, k2⟩
  rw [(latSys T L g c n hd hc hr).eq_V Cc hCc hV.refl hV.continuous (fun σ x => weakAt_of_flow T hd hc hr hV Cc hCc σ x) r s]
  exact k1

/-- **Insertions with bounded gradients keep the form domain.** -/
theorem act_form {n : ℕ} {ε' : ℝ → ℝ} (hd : ∀ τ, HasDerivAt (eps g n) (ε' τ) τ) (hc : Continuous ε') (hr : Continuous (rate L g c n)) (hV : IsLatticeFlow T L g c n (V n)) (hB : ∀ v, ∃ C, Slope C (B n v))
    (hω : ∃ q, embN (n + 1) q = ω n) (w : List (Insertion L)) : ∃ q, embN (n + 1) q = act n (fun _ => B) (V n) (ω n) w := by
  induction w with
  | nil => exact hω
  | cons a w ih =>
    obtain ⟨τ, v, h⟩ := a
    obtain ⟨q, hq⟩ := ih
    obtain ⟨C, hC⟩ := hB v
    obtain ⟨m, m', hm, -, -⟩ := phase_form T hC (wgt L n h) (smear L B n v h) fun z => smear_apply L B n v h z
    obtain ⟨D₁, h1⟩ := flow_form T hd hc hr hV 0 |τ| (by simp) q
    obtain ⟨q₁, h2, -⟩ := h1 τ le_rfl
    obtain ⟨D₂, h3⟩ := flow_form T hd hc hr hV τ |τ| le_rfl (m q₁)
    obtain ⟨q₂, h4, -⟩ := h3 0 (by simp)
    exact ⟨q₂, by rw [h4, hm, h2, hq]; rfl⟩

variable (L g c B V ω) in
/-- **The cone for the velocities** (a proposition). For supports of `h` and `k` farther apart than `C τ σ`: the matrix elements of the commutator of `rate · [H(r), e^{iΦ_v(h)}]`, the velocity of the insertion at the
time `r`, with the insertion `e^{iΦ_u(k)}` made at the time `σ`, tend to `0` as the number of points grows, uniformly for `r` between `σ` and `τ`. `p, q, p₂, q₂` are the states `w`, `(σ, u, k) :: w'`,
`(σ, u, −k) :: w`, `w'` at the time `r`; the primed ones are these multiplied by `e^{∓iΦ_v(h)}`; the lowest energy drops out. -/
def VelocityCone (C : ℝ → ℝ → ℝ) : Prop := ∀ (v u : ℕ) (h k : Test L) (τ σ : ℝ), Apart h k (C τ σ) → ∀ (w w' : List (Insertion L)) (η : ℝ), 0 < η → ∀ᶠ n in atTop, ∀ r ∈ uIcc σ τ,
  ∀ p q p₂ q₂ p' q' p₂' q₂' : QN (n + 1), embN (n + 1) p = V n r 0 (act n (fun _ => B) (V n) (ω n) w) → embN (n + 1) q = V n r 0 (act n (fun _ => B) (V n) (ω n) ((σ, u, k) :: w')) →
    embN (n + 1) p₂ = V n r 0 (act n (fun _ => B) (V n) (ω n) ((σ, u, -k) :: w)) → embN (n + 1) q₂ = V n r 0 (act n (fun _ => B) (V n) (ω n) w') →
    embN (n + 1) p' = (phaseU (smear L B n v h)).symm (embN (n + 1) p) → embN (n + 1) q' = phaseU (smear L B n v h) (embN (n + 1) q) →
    embN (n + 1) p₂' = (phaseU (smear L B n v h)).symm (embN (n + 1) p₂) → embN (n + 1) q₂' = phaseU (smear L B n v h) (embN (n + 1) q₂) →
    |rate L g c n r| * ‖(⟪p', formM (n + 1) (eps g n r) q⟫_ℂ - ⟪p, formM (n + 1) (eps g n r) q'⟫_ℂ) -
      (⟪p₂', formM (n + 1) (eps g n r) q₂⟫_ℂ - ⟪p₂, formM (n + 1) (eps g n r) q₂'⟫_ℂ)‖ ≤ η

/-- **From velocities to commutators**, for the uncut coupling: `VelocityCone` gives `LatticeCausalCone` with the same cone, for insertions with bounded gradients. -/
theorem latticeCausalCone_of_velocity (hd : ∀ n, ∃ ε' : ℝ → ℝ, (∀ τ, HasDerivAt (eps g n) (ε' τ) τ) ∧ Continuous ε') (hr : ∀ n, Continuous (rate L g c n)) (hV : ∀ n, IsLatticeFlow T L g c n (V n))
    (hB : ∀ n v, ∃ C, Slope C (B n v)) (hω : ∀ n, ∃ q, embN (n + 1) q = ω n) {C : ℝ → ℝ → ℝ} (HV : VelocityCone L g c B V ω C) : LatticeCausalCone L (fun _ => B) V ω C := by
  intro v u h k τ σ hA w w'
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set η := ε / (2 * (|τ - σ| + 1)) with hη
  have hη0 : 0 < η := by positivity
  filter_upwards [HV v u h k τ σ hA w w' η hη0] with n hn
  obtain ⟨ε', hd, hc⟩ := hd n
  set Y := latSys T L g c n hd hc (hr n) with hY
  obtain ⟨Cc, hCc⟩ := exists_coupC (n + 1)
  set W := phaseU (smear L B n v h) with hW
  obtain ⟨Cs, hCs⟩ := hB n v
  obtain ⟨m, m', hm, hm', -⟩ := phase_form T hCs (wgt L n h) (smear L B n v h) fun z => smear_apply L B n v h z
  have comp : ∀ a b d y, V n a b (V n b d y) = V n a d y := fun a b d y => congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S y) ((hV n).comp d b a)
  have one : ∀ a y, V n a a y = y := fun a y => by rw [(hV n).refl]; rfl
  set a := act n (fun _ => B) (V n) (ω n) w with ha
  set b := act n (fun _ => B) (V n) (ω n) w' with hb
  set X := latU n (fun _ => B) (V n) (σ, u, k) with hX
  set a₂ := act n (fun _ => B) (V n) (ω n) ((σ, u, -k) :: w) with ha₂
  have hXa : X a₂ = a := latU_neg (fun _ => B) (hV n).refl (hV n).comp σ u k a
  have hXi : ∀ z, ⟪a₂, z⟫_ℂ = ⟪a, X z⟫_ℂ := fun z => by rw [← X.inner_map_map, hXa]
  -- the four solutions are bounded in the form domain
  set R := max |σ| |τ| with hR
  have hmem : ∀ r ∈ uIcc σ τ, |r| ≤ R := fun r hr => abs_le.2 (uIcc_subset_Icc (abs_le.1 (le_max_left _ _)) (abs_le.1 (le_max_right _ _)) hr)
  have hbd : ∀ l : List (Insertion L), ∃ D, ∀ r ∈ uIcc σ τ, ∃ q, Y.j.emb q = V n r 0 (act n (fun _ => B) (V n) (ω n) l) ∧ ‖q‖ ≤ D := fun l => by
    obtain ⟨q, hq⟩ := act_form T hd hc (hr n) (hV n) (hB n) (hω n) l
    obtain ⟨D, hD⟩ := flow_form T hd hc (hr n) (hV n) 0 R (by rw [abs_zero]; positivity) q
    exact ⟨D, fun r hr => by obtain ⟨q', k1, k2⟩ := hD r (hmem r hr); exact ⟨q', by rw [← hq]; exact k1, k2⟩⟩
  obtain ⟨D₁, h1⟩ := hbd w
  obtain ⟨D₂, h2⟩ := hbd ((σ, u, k) :: w')
  obtain ⟨D₃, h3⟩ := hbd ((σ, u, -k) :: w)
  obtain ⟨D₄, h4⟩ := hbd w'
  have up : ∀ {f : ℝ → HN (n + 1)} {D : ℝ}, D ≤ max (max D₁ D₂) (max D₃ D₄) → (∀ r ∈ uIcc σ τ, ∃ q, Y.j.emb q = f r ∧ ‖q‖ ≤ D) →
      ∀ r ∈ uIcc σ τ, ∃ q, Y.j.emb q = f r ∧ ‖q‖ ≤ max (max D₁ D₂) (max D₃ D₄) := fun hD H r hr => by
    obtain ⟨q, k1, k2⟩ := H r hr; exact ⟨q, k1, k2.trans hD⟩
  have wk : ∀ x, Y.WeakAt Cc fun r => V n r 0 x := fun x => weakAt_of_flow T hd hc (hr n) (hV n) Cc hCc 0 x
  have key := overlap_pair_le Y Cc hCc (W := W) (m := m) (m' := m') hm hm' ((hV n).continuous 0 a) ((hV n).continuous 0 (X b)) (wk a) (wk (X b)) ((hV n).continuous 0 a₂) ((hV n).continuous 0 b) (wk a₂) (wk b)
    (s := σ) (t := τ) (K := η) (up ((le_max_left _ _).trans (le_max_left _ _)) h1) (up ((le_max_right _ _).trans (le_max_left _ _)) h2) (up ((le_max_left _ _).trans (le_max_right _ _)) h3)
    (up ((le_max_right _ _).trans (le_max_right _ _)) h4) (fun r hr p q p₂ q₂ e1 e2 e3 e4 => by
      have k0 := hn r hr p q p₂ q₂ (m' p) (m q) (m' p₂) (m q₂) e1 e2 e3 e4 (hm' p) (hm q) (hm' p₂) (hm q₂)
      have adj : ∀ x y : QN (n + 1), ⟪Y.j.emb (m' x), Y.j.emb y⟫_ℂ = ⟪Y.j.emb x, Y.j.emb (m y)⟫_ℂ := fun x y => by
        have j1 : Y.j.emb (m' x) = W.symm (Y.j.emb x) := hm' x
        have j2 : Y.j.emb (m y) = W (Y.j.emb y) := hm y
        rw [j1, j2, ← W.inner_map_map (W.symm _), LinearIsometryEquiv.apply_symm_apply]
      rw [inner_hop, inner_hop, inner_hop, inner_hop, adj, adj, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
      exact k0)
  -- the ends
  have mv : ∀ t x z, ⟪V n t 0 x, z⟫_ℂ = ⟪x, V n 0 t z⟫_ℂ := fun t x z => by rw [← (V n 0 t).inner_map_map, comp, one]
  have end1 : ∀ t, ⟪V n t 0 a, W (V n t 0 (X b))⟫_ℂ - ⟪V n t 0 a₂, W (V n t 0 b)⟫_ℂ = ⟪a, V n 0 t (W (V n t 0 (X b))) - X (V n 0 t (W (V n t 0 b)))⟫_ℂ := fun t => by
    rw [mv, mv, hXi, inner_sub_right]
  have end2 : V n 0 σ (W (V n σ 0 (X b))) = X (V n 0 σ (W (V n σ 0 b))) := by
    show V n 0 σ (phaseOp (smear L B n v h) (V n σ 0 (V n 0 σ (phaseOp (smear L B n u k) (V n σ 0 b))))) =
      V n 0 σ (phaseOp (smear L B n u k) (V n σ 0 (V n 0 σ (phaseOp (smear L B n v h) (V n σ 0 b)))))
    rw [comp, comp, one, one, phaseOp_add, phaseOp_add, add_comm (smear L B n v h)]
  rw [end1, end1, end2, sub_self, inner_zero_right, sub_zero] at key
  rw [dist_zero_right]
  refine lt_of_le_of_lt (le_trans (le_of_eq ?_) key) ?_
  · rfl
  · calc η * |τ - σ| ≤ η * (|τ - σ| + 1) := by gcongr; linarith
      _ = ε / 2 := by rw [hη]; field_simp
      _ < ε := by linarith

end lattice

/-! ## 3. The Gowdy lattices -/

section gowdy

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ} {Z : ℝ → ℕ → ℝ} {ħ : ℝ} {B : ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}

/-- **The light cones of the uncut Gowdy lattices from those of the velocities**, for any cone. -/
theorem gowdy_cone_of_velocity (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L) (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n)) (hB : ∀ n v, ∃ C, Slope C (B n v)) {C : ℝ → ℝ → ℝ}
    (HV : VelocityCone L (gRen Z ħ) (cCl ħ) B V (fun n => vac0 T (gRen Z ħ) n ()) C) : LatticeCausalCone L (fun _ => B) V (fun n => vac0 T (gRen Z ħ) n ()) C :=
  latticeCausalCone_of_velocity T (fun n => ⟨_, (gRen_data n (mul_pos hħ (hZ n)) hL).1, (gRen_data n (mul_pos hħ (hZ n)) hL).2.1⟩) (fun n => (gRen_data n (mul_pos hħ (hZ n)) hL).2.2) hV hB
    (fun n => (enN_vac T n (eps_nonneg (gRen Z ħ) n 0)).imp fun _ h => h.1) HV

/-- **`LatticeCausal` for the uncut Gowdy lattices from the cone of the metric for the velocities.** -/
theorem latticeCausal_of_velocity (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L) (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n)) (hB : ∀ n v, ∃ C, Slope C (B n v))
    (HV : VelocityCone L (gRen Z ħ) (cCl ħ) B V (fun n => vac0 T (gRen Z ħ) n ()) GowdyField.cone) : LatticeCausal L (fun _ => B) V fun n => vac0 T (gRen Z ħ) n () :=
  (latticeCausal_iff _ _ _).2 (gowdy_cone_of_velocity T hħ hZ hL hV hB HV)

/-- **The limit field with ten clauses from `UniformTimes` and `VelocityCone`.** -/
theorem exists_isLimit_gowdy_velocity (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L) (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n)) (hB : ∀ n v, ∃ C, Slope C (B n v))
    (hA : ∀ v, ∃ C, ∀ n, ‖(B n v).1‖ ≤ C) (HT : UniformTimes L (fun _ => B) V (vac0 T (gRen Z ħ)))
    (HV : VelocityCone L (gRen Z ħ) (cCl ħ) B V (fun n => vac0 T (gRen Z ħ) n ()) GowdyField.cone) {p : ℕ → ℕ} (hp : StrictMono p) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ Q : GowdyField L, Q.IsLimit T (gRen Z ħ) (fun _ => B) V (p ∘ q) ∧ LimitClauses Q ∧
      ∀ (v u : ℕ) (h k : Test L) (τ σ : ℝ), Apart h k (GowdyField.cone τ σ) → Commute (Q.W τ v h) (Q.W σ u k) :=
  exists_isLimit_gowdy_causal T hħ hZ hL hV hA HT (latticeCausal_of_velocity T hħ hZ hL hV hB HV) hp

end gowdy

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.overlap_pair_le
#print axioms RH.GravityLaw.RootIILimit.latticeCausalCone_of_velocity
#print axioms RH.GravityLaw.RootIILimit.latticeCausal_of_velocity
#print axioms RH.GravityLaw.RootIILimit.exists_isLimit_gowdy_velocity
