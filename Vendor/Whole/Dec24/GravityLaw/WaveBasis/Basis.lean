import Vendor.Whole.Dec24.GravityLaw.WaveBasis.Joint

/-!
# A Hilbert basis of `L²(tile)` made of Hecke waves

* `IsWaveBasis b ψ s lam`: `b` is a Hilbert basis of `L²(tile)` and `b j` is the class of the Hecke wave `ψ j`, of
  parameter `s j` and Hecke eigenvalues `lam j`.
* `exists_waveBasis_joint`: there is one indexed by `ℕ`. A maximal orthonormal set of common eigenvectors of the point-pair
  and Hecke operators has a zero orthogonal complement (`exists_joint`); it is infinite and countable.
* `waves_span`: the classes of the Hecke waves span a dense subspace.
* `Hop_basis`, `Hop_coeff`, `Hop_hasSum`: every `T_p` is diagonal in the basis.

On the proof path: it is the spectral resolution of the waves of Hartnoll–Yang's table, the space the Wheeler–DeWitt
operator acts on near a singularity.
-/

set_option autoImplicit false

namespace RH.GravityLaw.WaveBasis

open MeasureTheory Set UpperHalfPlane Topology Filter RH.BilliardBound

open scoped ENNReal ComplexConjugate MatrixGroups

/-- `v` is the class on the tile of the Hecke wave `ψ` of parameter `s` and Hecke eigenvalues `lam`. -/
structure IsWaveClass (v : H) (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ) : Prop where
  wave : HeckeWave ψ s lam
  rep : (v : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => ψ z

/-- The classes of the Hecke waves in `L²(tile)`. -/
def waveSet : Set H := {v | ∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), IsWaveClass v ψ s lam}

/-- A Hilbert basis of `L²(tile)` consisting of classes of Hecke waves. -/
def IsWaveBasis {ι : Type} (b : HilbertBasis ι ℂ H) (ψ : ι → ℂ → ℂ) (s : ι → ℂ) (lam : ι → ℕ → ℂ) : Prop :=
  ∀ j, IsWaveClass (b j) (ψ j) (s j) (lam j)

/-! ## 1. The Laplace eigenvalue -/

/-- `s(1 − s) = ¼ + (Im s)²` for a Hecke wave, because `Re s = ½`. -/
theorem lap_eq {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    RH.SelbergHalf.lap 2 s = ((1 / 4 + s.im ^ 2 : ℝ) : ℂ) := by
  have h1 := h.half
  apply Complex.ext
  · simp only [RH.SelbergHalf.lap, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      h1]
    ring
  · simp only [RH.SelbergHalf.lap, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      h1]
    ring

theorem Lh_wave {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) (z : ℍ) :
    Lh ψ z = -((1 / 4 + s.im ^ 2 : ℝ) : ℂ) * ψ z := by
  have h1 := h.lap z
  rw [hypLap_eq_Lh, lap_eq h] at h1
  linear_combination -h1

/-! ## 2. A maximal orthonormal set -/

theorem IsJoint.smul {v : H} (h : IsJoint v) {a : ℂ} (ha : a ≠ 0) : IsJoint (a • v) where
  ne := smul_ne_zero ha h.ne
  ker k := by
    obtain ⟨c, hc⟩ := h.ker k
    exact ⟨c, by rw [map_smul, hc, smul_comm]⟩
  hecke p _ := by
    obtain ⟨c, hc⟩ := h.hecke p
    exact ⟨c, by rw [map_smul, hc, smul_comm]⟩

/-- There is an orthonormal set of common eigenvectors with zero orthogonal complement. -/
theorem exists_maximal_joint : ∃ S : Set H, (∀ v ∈ S, IsJoint v) ∧ Orthonormal ℂ (Subtype.val : S → H) ∧
    (Submodule.span ℂ S)ᗮ = ⊥ := by
  classical
  obtain ⟨S, hS⟩ := zorn_subset {S : Set H | (∀ v ∈ S, IsJoint v) ∧ Orthonormal ℂ (Subtype.val : S → H)} (by
    intro c hc cc
    refine ⟨⋃₀ c, ⟨?_, orthonormal_sUnion_of_directed cc.directedOn fun x xc => (hc xc).2⟩,
      fun _ => Set.subset_sUnion_of_mem⟩
    rintro v ⟨x, hx, hv⟩
    exact (hc hx).1 v hv)
  obtain ⟨hSj, hSo⟩ := hS.prop
  refine ⟨S, hSj, hSo, ?_⟩
  by_contra hne
  have hinv : ∀ A : H →L[ℂ] H, (∀ f g : H, inner ℂ (A f) g = inner ℂ f (A g)) → (∀ v ∈ S, ∃ c : ℂ, A v = c • v) →
      ∀ v ∈ (Submodule.span ℂ S)ᗮ, A v ∈ (Submodule.span ℂ S)ᗮ := by
    intro A hA hev v hv
    rw [Submodule.mem_orthogonal] at hv ⊢
    intro u hu
    refine Submodule.span_induction (p := fun u _ => inner ℂ u (A v) = 0) (fun x hx => ?_) (by simp)
      (fun x y _ _ a b => by rw [inner_add_left, a, b, add_zero])
      (fun c x _ a => by rw [inner_smul_left, a, mul_zero]) hu
    obtain ⟨c, hc⟩ := hev x hx
    rw [← hA, hc, inner_smul_left, hv x (Submodule.subset_span hx), mul_zero]
  obtain ⟨v, hvN, hvj⟩ := exists_joint (Submodule.isClosed_orthogonal _) hne
    (fun k => hinv (Kop k) (Kop_symm k) fun v hv => (hSj v hv).ker k)
    (fun p _ => hinv (Hop p) (Hop_symm p) fun v hv => (hSj v hv).hecke p)
  have hvn : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hvj.ne
  set e : H := (‖v‖ : ℂ)⁻¹ • v with he
  have hej : IsJoint e := hvj.smul (inv_ne_zero hvn)
  have heN : e ∈ (Submodule.span ℂ S)ᗮ := Submodule.smul_mem _ _ hvN
  have he1 : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hvj.ne
  have hort : ∀ x ∈ S, inner ℂ x e = 0 := fun x hx => (Submodule.mem_orthogonal _ _).1 heN x (Submodule.subset_span hx)
  have hort' : ∀ x ∈ S, inner ℂ e x = 0 := fun x hx => inner_eq_zero_symm.1 (hort x hx)
  have hmem : insert e S ∈ {S : Set H | (∀ v ∈ S, IsJoint v) ∧ Orthonormal ℂ (Subtype.val : S → H)} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro x (rfl | hx)
      · exact hej
      · exact hSj x hx
    · rintro ⟨x, rfl | hx⟩
      · exact he1
      · exact hSo.1 ⟨x, hx⟩
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have hxy' : x ≠ y := fun h => hxy (Subtype.ext h)
      show inner ℂ x y = 0
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy'
      · exact hort' y hy
      · exact hort x hx
      · exact hSo.2 (i := ⟨x, hx⟩) (j := ⟨y, hy⟩) fun h => hxy' (congrArg Subtype.val h)
  have heS : e ∈ S := hS.le_of_ge hmem (Set.subset_insert _ _) (Set.mem_insert _ _)
  have h0 := hort e heS
  exact hej.ne (inner_self_eq_zero.1 h0)

/-! ## 3. The basis -/

/-- **There is a Hilbert basis of `L²(tile)` indexed by `ℕ` whose vectors are classes of Hecke waves**, each a common
eigenvector of all the point-pair operators, with finitely many `|Im s_j| ≤ T` for every `T`. -/
theorem exists_waveBasis_joint : ∃ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ),
    IsWaveBasis b ψ s lam ∧ (∀ j, IsJoint (b j)) ∧ ∀ T : ℝ, {j | |(s j).im| ≤ T}.Finite := by
  obtain ⟨S, hSj, hSo, hSb⟩ := exists_maximal_joint
  choose ψ s lam hw hrep using fun x : S => wave_of_joint (hSj x x.2)
  have hfin : ∀ T : ℝ, {x : S | |(s x).im| ≤ T}.Finite := by
    intro T
    refine (finite_joint_le hSo (fun x : S => hSj x x.2) (1 / 4 + T ^ 2)).subset fun x hx => ?_
    refine ⟨ψ x, -((1 / 4 + (s x).im ^ 2 : ℝ) : ℂ), by exact_mod_cast (hw x).smooth 2, (hw x).oddW, hrep x,
      Lh_wave (hw x), ?_⟩
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : |(s x).im| ≤ T := hx
    have h2 : (s x).im ^ 2 ≤ T ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith
  have hcount : Countable S := by
    have h : (univ : Set S) = ⋃ n : ℕ, {x : S | |(s x).im| ≤ n} := by
      ext x
      simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
      exact exists_nat_ge _
    rw [← Set.countable_univ_iff, h]
    exact Set.countable_iUnion fun n => (hfin n).countable
  have hinf : Infinite S := by
    by_contra hf
    rw [not_infinite_iff_finite] at hf
    have hSf : S.Finite := Set.toFinite S
    have hfd : FiniteDimensional ℂ (Submodule.span ℂ S) := FiniteDimensional.span_of_finite ℂ hSf
    have htop : Submodule.span ℂ S = ⊤ := Submodule.orthogonal_eq_bot_iff.1 hSb
    have hfd' : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := htop ▸ hfd
    have : FiniteDimensional ℂ H := Module.finite_def.2 ((Submodule.fg_top _).1 (Module.finite_def.1 hfd'))
    exact Module.Finite.not_linearIndependent_of_infinite _ Pop_bump_linearIndependent
  obtain ⟨den⟩ := nonempty_denumerable S
  let e : ℕ ≃ S := (Denumerable.eqv S).symm
  have ho : Orthonormal ℂ fun n : ℕ => ((e n : S) : H) := hSo.comp _ e.injective
  have hr : Set.range (fun n : ℕ => ((e n : S) : H)) = S := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩; exact (e n).2
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
  let b : HilbertBasis ℕ ℂ H := HilbertBasis.mkOfOrthogonalEqBot ho (by rw [hr]; exact hSb)
  have hb : ∀ n, b n = ((e n : S) : H) := fun n => congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot ho _) n
  refine ⟨b, fun n => ψ (e n), fun n => s (e n), fun n => lam (e n), fun n => ⟨hw _, ?_⟩, fun n => ?_, fun T => ?_⟩
  · rw [hb]; exact hrep _
  · rw [hb]; exact hSj _ (e n).2
  · exact (hfin T).preimage e.injective.injOn

/-- **The Hecke waves span**: the closure in `L²(tile)` of the span of their classes is everything. -/
theorem waves_span : (Submodule.span ℂ waveSet).topologicalClosure = ⊤ := by
  obtain ⟨b, ψ, s, lam, hb, -, -⟩ := exists_waveBasis_joint
  refine top_le_iff.1 (b.dense_span.ge.trans (Submodule.topologicalClosure_mono (Submodule.span_mono ?_)))
  rintro _ ⟨j, rfl⟩
  exact ⟨_, _, _, hb j⟩

/-! ## 4. The Hecke operators in the basis -/

/-- `T_p` scales the class of a Hecke wave by `lam p`. -/
theorem Hop_wave {v : H} {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : IsWaveClass v ψ s lam) (p : ℕ) [Fact p.Prime] :
    Hop p v = lam p • v := by
  refine Lp.ext ?_
  have hEv : E v =ᵐ[volume] fun z : ℍ => ψ z := E_ae h.wave.oddW h.rep
  filter_upwards [Hop_ae p v, ae_restrict_of_ae (heckeOp_ae p hEv), Lp.coeFn_smul (lam p) v, h.rep] with z a b c d
  rw [a, b, c, Pi.smul_apply, d, h.wave.heckeOp_eq p, smul_eq_mul]

section

variable {ι : Type} {b : HilbertBasis ι ℂ H} {ψ : ι → ℂ → ℂ} {s : ι → ℂ} {lam : ι → ℕ → ℂ}

/-- **Every `T_p` is diagonal in the basis**, with eigenvalue the wave's `lam p`. -/
theorem Hop_basis (hb : IsWaveBasis b ψ s lam) (p : ℕ) [Fact p.Prime] (j : ι) : Hop p (b j) = lam j p • b j :=
  Hop_wave (hb j) p

/-- The coefficients of `T_p f` are `lam_j(p)` times those of `f`. -/
theorem Hop_coeff (hb : IsWaveBasis b ψ s lam) (p : ℕ) [Fact p.Prime] (f : H) (j : ι) :
    b.repr (Hop p f) j = lam j p * b.repr f j := by
  rw [b.repr_apply_apply, b.repr_apply_apply, ← Hop_symm, Hop_basis hb, inner_smul_left,
    Complex.conj_eq_iff_im.2 ((hb j).wave.lam_real Fact.out)]

/-- `T_p f = ∑_j lam_j(p) ⟨b_j, f⟩ b_j`. -/
theorem Hop_hasSum (hb : IsWaveBasis b ψ s lam) (p : ℕ) [Fact p.Prime] (f : H) :
    HasSum (fun j => (lam j p * b.repr f j) • b j) (Hop p f) := by
  have h := b.hasSum_repr (Hop p f)
  simpa only [Hop_coeff hb] using h

end

end RH.GravityLaw.WaveBasis
