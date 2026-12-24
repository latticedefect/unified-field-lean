import Vendor.Whole.Dec24.GravityLaw.WaveBasis.Family
import Vendor.Whole.Dec24.GravityLaw.WaveBasis.Compact

/-!
# Common eigenvectors of the point-pair and Hecke operators are Hecke waves

* `IsJoint v`: `v ≠ 0` in `L²(tile)` is an eigenvector of every `Kop k` and of every `T_p`.
* `exists_joint`: every nonzero closed subspace that all these operators preserve contains one. One operator of the family
  `kap t` is not zero on the subspace, its square is compact and symmetric there, and a nonzero eigenspace is
  finite-dimensional and preserved by the commuting operators.
* `wave_of_joint`: an `IsJoint` vector is the class on the tile of a Hecke wave.
* `joint_lower`: if `y²Δψ = νψ` and `|ν| t ≤ ½`, then `‖Kop (kap t) v‖ ≥ ½ M0 ‖v‖`.
* `finite_joint_le`: an orthonormal family of `IsJoint` vectors with bounded Laplace eigenvalues is finite.

On the proof path: a maximal orthonormal set of these vectors is the basis of `RH.GravityLaw.WaveBasis.exists_waveBasis`.
-/

set_option autoImplicit false

namespace RH.GravityLaw.WaveBasis

open MeasureTheory Set UpperHalfPlane Topology Filter RH.BilliardBound

open scoped ENNReal ComplexConjugate MatrixGroups

/-- A nonzero common eigenvector of every point-pair operator and every Hecke operator. -/
structure IsJoint (v : H) : Prop where
  ne : v ≠ 0
  ker : ∀ k : Prof, ∃ c : ℂ, Kop k v = c • v
  hecke : ∀ (p : ℕ) [Fact p.Prime], ∃ c : ℂ, Hop p v = c • v

/-! ## 1. Existence in an invariant subspace -/

theorem exists_Kop_ne {f : H} (hf : f ≠ 0) : ∃ (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1), Kop (kap t ht) f ≠ 0 := by
  by_contra hc
  push Not at hc
  exact hf (eq_zero_of_Kop hc)

theorem Kop_eq_zero_of_Pop (k : Prof) {f : H} (h : Pop k f = 0) : Kop k f = 0 := by
  have h1 : inner ℂ (Kop k f) (Kop k f) = 0 := by
    rw [Kop_symm]
    show inner ℂ f (Pop k f) = 0
    rw [h]
    simp
  exact inner_self_eq_zero.1 h1

/-- A compact symmetric operator that is not zero on a closed invariant subspace has an eigenvector there, for a nonzero
eigenvalue. -/
theorem exists_eigen_in {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {P : V →L[ℂ] V}
    (hP : IsCompactOperator P) (hs : P.IsSymmetric) {N : Submodule ℂ V} (hN : IsClosed (N : Set V))
    (hPN : ∀ v ∈ N, P v ∈ N) {f : V} (hf : f ∈ N) (hne : P f ≠ 0) :
    ∃ (μ : ℂ) (x : V), μ ≠ 0 ∧ x ∈ N ∧ x ≠ 0 ∧ P x = μ • x := by
  have : CompleteSpace N := hN.completeSpace_coe
  let R : N →L[ℂ] N := (P.comp N.subtypeL).codRestrict N fun v => hPN v v.2
  have hR : ∀ x : N, ((R x : N) : V) = P x := fun x => rfl
  have hRc : IsCompactOperator R := (hP.comp_clm N.subtypeL).codRestrict _ hN
  have hRs : R.IsSymmetric := fun x y => hs (x : V) (y : V)
  have hR0 : R ≠ 0 := by
    intro h
    refine hne ?_
    rw [← hR ⟨f, hf⟩, h]
    rfl
  obtain ⟨μ, hμ, hμ0⟩ : ∃ μ : ℂ, Module.End.HasEigenvalue (R : Module.End ℂ N) μ ∧ μ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hR0 ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hRc hRs).1 hc)
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have h1 : R x = μ • x := hx.apply_eq_smul
  refine ⟨μ, x, hμ0, x.2, fun h => hx.2 (Subtype.ext h), ?_⟩
  rw [← hR, h1]
  rfl

/-- **Every nonzero closed subspace preserved by the point-pair and Hecke operators contains a common eigenvector.** -/
theorem exists_joint {N : Submodule ℂ H} (hN : IsClosed (N : Set H)) (hne : N ≠ ⊥)
    (hK : ∀ (k : Prof), ∀ v ∈ N, Kop k v ∈ N) (hH : ∀ (p : ℕ) [Fact p.Prime], ∀ v ∈ N, Hop p v ∈ N) :
    ∃ v ∈ N, IsJoint v := by
  obtain ⟨f, hfN, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨k, hKf⟩ : ∃ k : Prof, Kop k f ≠ 0 := by
    obtain ⟨t, ht, h⟩ := exists_Kop_ne hf0
    exact ⟨_, h⟩
  have hPN : ∀ v ∈ N, Pop k v ∈ N := fun v hv => hK k _ (hK k _ hv)
  obtain ⟨μ, x, hμ0, hxN, hx0, hxe⟩ := exists_eigen_in (Pop_compact k) (Pop_symm k) hN hPN hfN
    fun h => hKf (Kop_eq_zero_of_Pop k h)
  let V0 : Submodule ℂ H := Module.End.eigenspace (Pop k : Module.End ℂ H) μ
  let V : Submodule ℂ H := N ⊓ V0
  have hfd0 : FiniteDimensional ℂ V0 := ContinuousLinearMap.finite_dimensional_eigenspace (Pop_compact k) μ hμ0
  have hfd : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le (inf_le_right : V ≤ V0)
  have hV : ∀ v : H, v ∈ V ↔ v ∈ N ∧ Kop k (Kop k v) = μ • v := fun v =>
    Submodule.mem_inf.trans (and_congr_right fun _ => Module.End.mem_eigenspace_iff)
  have hnt : Nontrivial V := by
    refine Submodule.nontrivial_iff_ne_bot.2 fun hb => hx0 ?_
    have : x ∈ V := (hV _).2 ⟨hxN, hxe⟩
    rw [hb, Submodule.mem_bot] at this
    exact this
  have hKV : ∀ k' : Prof, ∀ v ∈ V, (Kop k' : H →ₗ[ℂ] H) v ∈ V := by
    intro k' v hv
    rw [hV] at hv ⊢
    refine ⟨hK k' v hv.1, ?_⟩
    show Kop k (Kop k (Kop k' v)) = μ • Kop k' v
    rw [Kop_comm k k', Kop_comm k k', hv.2, map_smul]
  have hHV : ∀ (p : {p : ℕ // p.Prime}), ∀ v ∈ V, (HopP p : H →ₗ[ℂ] H) v ∈ V := by
    intro p v hv
    have : Fact p.1.Prime := ⟨p.2⟩
    rw [hV] at hv ⊢
    refine ⟨hH p.1 v hv.1, ?_⟩
    show Kop k (Kop k (Hop p.1 v)) = μ • Hop p.1 v
    rw [Kop_Hop, Kop_Hop, hv.2, map_smul]
  have cHH : ∀ (p q : {p : ℕ // p.Prime}) (v : H),
      (HopP p : H →ₗ[ℂ] H) ((HopP q : H →ₗ[ℂ] H) v) = (HopP q : H →ₗ[ℂ] H) ((HopP p : H →ₗ[ℂ] H) v) := by
    intro p q v
    have : Fact p.1.Prime := ⟨p.2⟩
    have : Fact q.1.Prime := ⟨q.2⟩
    exact Hop_comm p.1 q.1 v
  have cKH : ∀ (k' : Prof) (p : {p : ℕ // p.Prime}) (v : H),
      (Kop k' : H →ₗ[ℂ] H) ((HopP p : H →ₗ[ℂ] H) v) = (HopP p : H →ₗ[ℂ] H) ((Kop k' : H →ₗ[ℂ] H) v) := by
    intro k' p v
    have : Fact p.1.Prime := ⟨p.2⟩
    exact Kop_Hop k' p.1 v
  let B : Prof ⊕ {p : ℕ // p.Prime} → Module.End ℂ V
    | .inl k' => (Kop k' : H →ₗ[ℂ] H).restrict (hKV k')
    | .inr p => (HopP p : H →ₗ[ℂ] H).restrict (hHV p)
  have hc : ∀ i j, B i ∘ₗ B j = B j ∘ₗ B i := by
    rintro (k1 | p) (k2 | q)
    · exact restrict_comm _ _ fun v => Kop_comm k1 k2 v
    · exact restrict_comm _ _ fun v => cKH k1 q v
    · exact restrict_comm _ _ fun v => (cKH k2 p v).symm
    · exact restrict_comm _ _ fun v => cHH p q v
  obtain ⟨v, hv0, hcv⟩ := exists_common_eigenvector B hc
  refine ⟨v, ((hV _).1 v.2).1, fun h => hv0 (Subtype.ext h), fun k' => ?_, fun p hp => ?_⟩
  · obtain ⟨c, h⟩ := hcv (.inl k')
    exact ⟨c, congrArg Subtype.val h⟩
  · obtain ⟨c, h⟩ := hcv (.inr ⟨p, hp.out⟩)
    exact ⟨c, congrArg Subtype.val h⟩

/-! ## 2. A common eigenvector is a Hecke wave -/

theorem energy_psi (k : Prof) (f : H) : IntegrableOn (energy (psi k f)) table := by
  obtain ⟨C, hC, h⟩ := grad_sq k
  have hs : ContDiffOn ℝ 1 (psi k f) upper := by exact_mod_cast psi_smooth k f 1
  have key : ∀ d : ℝ × ℝ → ℂ, ContinuousOn d {p | 0 < p.2} →
      ∫⁻ p in table, ENNReal.ofReal (‖d p‖ ^ 2) ≤ C ^ 2 * ‖f‖ₑ ^ 2 → IntegrableOn (fun p => ‖d p‖ ^ 2) table := by
    intro d hd hle
    refine (lintegral_ofReal_ne_top_iff_integrable ?_ (ae_of_all _ fun p => by positivity)).1
      (ne_top_of_le_ne_top (by finiteness) hle)
    exact ((hd.norm.pow 2).mono table_subset_upper).aestronglyMeasurable measurableSet_table
  exact (key _ (continuousOn_px hs) (h f).1).add (key _ (continuousOn_py hs) (h f).2)

theorem hypLap_eq_Lh (ψ : ℂ → ℂ) (z : ℍ) : RH.Paths.Scattering.hypLap ψ z = -Lh ψ z := by
  have h1 := hypLap_eq ψ (z.re, z.im)
  rw [BilliardBound.coe_eq] at h1
  rw [h1, Lh, lapE]
  ring

/-- A smooth odd function of finite energy, not zero on the tile, that the Laplacian and the Hecke operators scale, is a
Hecke wave. -/
theorem heckeWave_of {F : ℂ → ℂ} {ν : ℂ} {lam : ℕ → ℂ} (hs : ∀ n : ℕ, ContDiffOn ℝ n F upper)
    (ho : BilliardBound.Odd fun z : ℍ => F z) (hE : IntegrableOn (energy F) table) (hne : ∃ z ∈ tile, F z ≠ 0)
    (hL : ∀ z : ℍ, Lh F z = ν * F z)
    (hH : ∀ (p : ℕ) [Fact p.Prime] (z : ℍ), heckeOp p (fun w : ℍ => F w) z = lam p * F z) :
    ∃ s : ℂ, HeckeWave F s lam := by
  obtain ⟨z, hz, hne⟩ := hne
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 4 + ν : ℂ) two_pos
  have hlap : RH.SelbergHalf.lap 2 (1 / 2 + r) = -ν := by
    unfold RH.SelbergHalf.lap
    push_cast
    linear_combination -hr
  refine ⟨1 / 2 + r, hs, hE, ⟨(z.re, z.im), ⟨hz.1, hz.2.1, z.im_pos, ?_⟩, ?_⟩, fun γ w => ?_, fun w => ?_, fun w => ?_,
    fun p hp w => ?_⟩
  · have h3 := hz.2.2
    rw [Complex.normSq_apply] at h3
    have h4 : 1 < z.re * z.re + z.im * z.im := h3
    show 1 < z.re ^ 2 + z.im ^ 2
    nlinarith
  · have := BilliardBound.coe_eq z
    simp only at this ⊢
    rw [this]
    exact hne
  · obtain ⟨a, ha1, ha2⟩ := exists_W_SL γ
    have := ho a w
    simp only [ha2, ha1] at this
    rw [this]; simp
  · obtain ⟨a, ha1, ha2⟩ := exists_W_J
    have := ho a w
    simp only [ha2, ha1, coe_J_smul] at this
    rw [this]; simp
  · rw [hypLap_eq_Lh, hL, hlap]; ring
  · have : Fact p.Prime := ⟨hp⟩
    have h1 := hH p w
    simp only [heckeOp, RH.HeckeTau.coe_up, RH.HeckeTau.coe_down, Int.cast_natCast] at h1
    exact h1

theorem odd_const_mul {F : ℍ → ℂ} (hF : BilliardBound.Odd F) (c : ℂ) : BilliardBound.Odd fun z => c * F z :=
  fun a z => by simp only [hF a z]; ring

/-- **A common eigenvector is the class of a Hecke wave**, with the Hecke eigenvalues of the vector. -/
theorem wave_of_joint {v : H} (hv : IsJoint v) : ∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ),
    HeckeWave ψ s lam ∧ (v : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => ψ z := by
  classical
  obtain ⟨t, ht, hK0⟩ := exists_Kop_ne hv.ne
  set k := kap t ht
  obtain ⟨c, hc⟩ := hv.ker k
  have hc0 : c ≠ 0 := by rintro rfl; exact hK0 (by rw [hc, zero_smul])
  set g : H := c⁻¹ • v with hg
  have hKg : Kop k g = v := by rw [hg, map_smul, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hrep : (v : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => psi k g z := by
    have := Kop_ae k g
    rwa [hKg] at this
  have hEv : E v =ᵐ[volume] fun z : ℍ => psi k g z := E_ae (psi_odd k g) hrep
  obtain ⟨c', hc'⟩ := hv.ker (D k)
  have hL : ∀ z : ℍ, Lh (psi k g) z = (c⁻¹ * c') * psi k g z := by
    have h1 : (fun z : ℍ => psi (D k) g z) = fun z : ℍ => (c⁻¹ * c') * psi k g z := by
      refine eq_of_ae (psi_continuous _ _) (continuous_const.mul (psi_continuous _ _)) ?_
      refine (psi_odd (D k) g).ae_eq (odd_const_mul (psi_odd k g) _) ?_
      have h2 : Kop (D k) g = (c⁻¹ * c') • v := by rw [hg, map_smul, hc', smul_smul]
      have h3 := Kop_ae (D k) g
      rw [h2] at h3
      filter_upwards [h3, Lp.coeFn_smul (c⁻¹ * c') v, hrep] with z a b d
      rw [← a, b, Pi.smul_apply, d, smul_eq_mul]
    intro z
    rw [psi, Lh_op k (locInt_E g)]
    exact congrFun h1 z
  let lam : ℕ → ℂ := fun p => if hp : p.Prime then Classical.choose (@IsJoint.hecke v hv p ⟨hp⟩) else 0
  have hlam : ∀ (p : ℕ) [Fact p.Prime], Hop p v = lam p • v := by
    intro p hp
    simp only [lam, dif_pos hp.out]
    exact Classical.choose_spec (@IsJoint.hecke v hv p ⟨hp.out⟩)
  have hH : ∀ (p : ℕ) [Fact p.Prime] (z : ℍ), heckeOp p (fun w : ℍ => psi k g w) z = lam p * psi k g z := by
    intro p _ z
    have h1 : heckeOp p (fun w : ℍ => psi k g w) =ᵐ[volume.restrict tile] fun z : ℍ => lam p * psi k g z := by
      filter_upwards [ae_restrict_of_ae (heckeOp_ae p hEv), Hop_ae p v, Lp.coeFn_smul (lam p) v, hrep] with z a b d e
      rw [← a, ← b, hlam p, d, Pi.smul_apply, e, smul_eq_mul]
    have h2 := (heckeOp_odd (psi_odd k g)).ae_eq (odd_const_mul (psi_odd k g) _) h1
    exact congrFun (eq_of_ae (continuous_heckeOp p (psi_continuous k g))
      (continuous_const.mul (psi_continuous k g)) h2) z
  have hne : ∃ z ∈ tile, psi k g z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hv.ne (Lp.ext ?_)
    filter_upwards [hrep, ae_restrict_mem measurableSet_tile, Lp.coeFn_zero ℂ 2 (volume.restrict tile)] with z h1 h2 h3
    rw [h1, hcon z h2, h3]
    rfl
  obtain ⟨s, hw⟩ := heckeWave_of (psi_smooth k g) (psi_odd k g) (energy_psi k g) hne hL hH
  exact ⟨psi k g, s, lam, hw, hrep⟩

/-! ## 3. The operators are bounded below on waves of bounded eigenvalue -/

/-- On a common eigenvector with representative `ψ`, `op (Phi k) ψ` is the eigenvalue of `Kop k` times `ψ`, at every
point. -/
theorem op_of_eigen {v : H} {ψ : ℂ → ℂ} (hc : Continuous fun z : ℍ => ψ z) (ho : BilliardBound.Odd fun z : ℍ => ψ z)
    (hrep : (v : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => ψ z) (k : Prof) {c : ℂ} (h : Kop k v = c • v) (z : ℍ) :
    op (Phi k) (fun w : ℍ => ψ w) z = c * ψ z := by
  have hEv : E v =ᵐ[volume] fun z : ℍ => ψ z := E_ae ho hrep
  rw [← op_congr hEv]
  have h1 : (fun z : ℍ => psi k v z) = fun z : ℍ => c * ψ z := by
    refine eq_of_ae (psi_continuous _ _) (continuous_const.mul hc) ?_
    refine (psi_odd k v).ae_eq (odd_const_mul ho _) ?_
    have h3 := Kop_ae k v
    rw [h] at h3
    filter_upwards [h3, Lp.coeFn_smul c v, hrep] with z a b d
    rw [← a, b, Pi.smul_apply, d, smul_eq_mul]
  exact congrFun h1 z

/-- **The lower bound**: if `y²Δψ = νψ` and `|ν| t ≤ ½`, the eigenvalue of `Kop (kap t)` on `ψ` is at least `½ M0`. -/
theorem joint_lower {v : H} (hv : IsJoint v) {ψ : ℂ → ℂ} (hs : ContDiffOn ℝ 2 ψ upper)
    (ho : BilliardBound.Odd fun z : ℍ => ψ z) (hrep : (v : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => ψ z) {ν : ℂ}
    (hν : ∀ z : ℍ, Lh ψ z = ν * ψ z) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hsm : ‖ν‖ * t ≤ 1 / 2) {c : ℂ}
    (hc : Kop (kap t ht) v = c • v) : M0 / 2 ≤ ‖c‖ := by
  have hcψ := continuous_of_smooth hs
  obtain ⟨z, hz⟩ : ∃ z : ℍ, ψ z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hv.ne (Lp.ext ?_)
    filter_upwards [hrep, Lp.coeFn_zero ℂ 2 (volume.restrict tile)] with z h1 h3
    rw [h1, hcon z, h3]
    rfl
  have hzn : 0 < ‖ψ z‖ := norm_pos_iff.2 hz
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv.ne
  have hM := M0_pos
  have hd : ∀ r ∈ Ioo (0 : ℝ) 1, ‖ν * op (Phi (if h : r ∈ Ioo (0 : ℝ) 1 then kt r h else kt t ht))
      (fun w : ℍ => ψ w) z‖ ≤ ‖ν‖ * (M0 * ‖ψ z‖) := by
    intro r hr
    rw [dif_pos hr]
    obtain ⟨b, hb⟩ := hv.ker (kt r hr)
    rw [op_of_eigen hcψ ho hrep _ hb, norm_mul, norm_mul]
    have h1 := norm_Kop_kt r hr v
    rw [hb, norm_smul] at h1
    have h2 : ‖b‖ ≤ M0 := le_of_mul_le_mul_right h1 hvn
    gcongr
  have hmv : ∀ r ∈ Ioo (0 : ℝ) 1, ‖A (fun w : ℍ => ψ w) z t - A (fun w : ℍ => ψ w) z r‖ ≤
      ‖ν‖ * (M0 * ‖ψ z‖) * ‖t - r‖ := fun r hr =>
    (convex_Ioo (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := A (fun w : ℍ => ψ w) z)
      (fun q hq => by
        have := op_kap_deriv hs hν z hq
        rw [show kt q hq = (if h : q ∈ Ioo (0 : ℝ) 1 then kt q h else kt t ht) by rw [dif_pos hq]] at this
        exact this.hasDerivWithinAt) hd hr ht
  have hlim : ‖A (fun w : ℍ => ψ w) z t - M0 * ψ z‖ ≤ ‖ν‖ * (M0 * ‖ψ z‖) * t := by
    have h1 : Tendsto (fun r => ‖A (fun w : ℍ => ψ w) z t - A (fun w : ℍ => ψ w) z r‖) (𝓝[>] 0)
        (𝓝 ‖A (fun w : ℍ => ψ w) z t - M0 * ψ z‖) := (tendsto_const_nhds.sub (op_kap_tendsto hcψ z)).norm
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with r hr
    refine (hmv r ⟨hr.1, hr.2.trans ht.2⟩).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.norm_of_nonneg (by linarith [hr.2])]
    linarith [hr.1]
  rw [A_eq _ z ht, op_of_eigen hcψ ho hrep _ hc, ← sub_mul, norm_mul] at hlim
  have h2 : ‖c - M0‖ ≤ M0 / 2 := by
    refine le_of_mul_le_mul_right (hlim.trans ?_) hzn
    calc ‖ν‖ * (M0 * ‖ψ z‖) * t = (‖ν‖ * t) * (M0 * ‖ψ z‖) := by ring
      _ ≤ 1 / 2 * (M0 * ‖ψ z‖) := mul_le_mul_of_nonneg_right hsm (by positivity)
      _ = M0 / 2 * ‖ψ z‖ := by ring
  have h3 : ‖(M0 : ℂ)‖ = M0 := by rw [Complex.norm_real, Real.norm_of_nonneg hM.le]
  have h4 := norm_sub_norm_le (M0 : ℂ) c
  rw [norm_sub_rev, h3] at h4
  linarith

/-- A compact operator has no infinite orthonormal sequence of eigenvectors with eigenvalues bounded away from `0`. -/
theorem no_seq {P : H →L[ℂ] H} (hP : IsCompactOperator P) {e : ℕ → H} (he : Orthonormal ℂ e) {μ : ℕ → ℂ}
    (hμ : ∀ n, P (e n) = μ n • e n) {δ : ℝ} (hδ : 0 < δ) (hlow : ∀ n, δ ≤ ‖μ n‖) : False := by
  have hcpt : IsCompact (closure (P '' Metric.closedBall 0 1)) := hP.isCompact_closure_image_closedBall 1
  obtain ⟨a, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := fun n => P (e n)) fun n =>
    subset_closure ⟨e n, by simp [he.1 n], rfl⟩
  have hC := hlim.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hC δ hδ
  have h1 := hN (N + 1) (Nat.le_succ N)
  have hne : φ (N + 1) ≠ φ N := (hφ (Nat.lt_succ_self N)).ne'
  simp only [Function.comp_apply] at h1
  rw [dist_eq_norm, hμ, hμ] at h1
  have h2 : inner ℂ (e (φ (N + 1))) (μ (φ (N + 1)) • e (φ (N + 1)) - μ (φ N) • e (φ N)) = μ (φ (N + 1)) := by
    rw [inner_sub_right, inner_smul_right, inner_smul_right, he.2 hne, inner_self_eq_norm_sq_to_K, he.1]
    simp
  have h3 := norm_inner_le_norm (𝕜 := ℂ) (e (φ (N + 1))) (μ (φ (N + 1)) • e (φ (N + 1)) - μ (φ N) • e (φ N))
  rw [h2, he.1, one_mul] at h3
  linarith [hlow (φ (N + 1))]

/-- **Finitely many below each bound**: in an orthonormal family of common eigenvectors, those represented by a `C²` odd
function `ψ` with `y²Δψ = νψ`, `|ν| ≤ Λ`, are finite in number. -/
theorem finite_joint_le {ι : Type} {b : ι → H} (hb : Orthonormal ℂ b) (hj : ∀ i, IsJoint (b i)) (Λ : ℝ) :
    {i | ∃ (ψ : ℂ → ℂ) (ν : ℂ), ContDiffOn ℝ 2 ψ upper ∧ (BilliardBound.Odd fun z : ℍ => ψ z) ∧
      ((b i : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => ψ z) ∧ (∀ z : ℍ, Lh ψ z = ν * ψ z) ∧ ‖ν‖ ≤ Λ}.Finite := by
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  set t : ℝ := 1 / (2 * (|Λ| + 1)) with ht'
  have hpos : 0 < 2 * (|Λ| + 1) := by positivity
  have ht : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [ht', div_lt_one hpos]
    linarith [abs_nonneg Λ]
  choose c hc using fun n => (hj (e n)).ker (kap t ht)
  have hlow : ∀ n, M0 / 2 ≤ ‖c n‖ := by
    intro n
    obtain ⟨ψ, ν, hs, ho, hrep, hν, hle⟩ := (e n).2
    refine joint_lower (hj (e n)) hs ho hrep hν ht ?_ (hc n)
    rw [ht', mul_one_div, div_le_iff₀ hpos]
    linarith [le_abs_self Λ]
  have hM := M0_pos
  refine no_seq (Pop_compact (kap t ht)) (e := fun n => b (e n)) (μ := fun n => c n * c n)
    (hb.comp _ (Subtype.val_injective.comp e.injective)) (fun n => ?_) (δ := (M0 / 2) * (M0 / 2)) (by positivity)
    fun n => ?_
  · show Kop _ (Kop _ (b (e n))) = _
    rw [hc, map_smul, hc, smul_smul]
  · rw [norm_mul]
    exact mul_le_mul (hlow n) (hlow n) (by positivity) (norm_nonneg _)

end RH.GravityLaw.WaveBasis
