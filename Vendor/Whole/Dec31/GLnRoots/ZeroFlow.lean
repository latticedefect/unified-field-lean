import Vendor.Whole.Dec30.WaveSystem.ModularSpectrum
import Vendor.Whole.Dec25.SymSqEntire.Order
import Vendor.Whole.Dec27.SyntheticRR.HilbertPolya

/-!
# The tones of the modular surface are the eigenvalues of the Hilbert–Pólya operator

Tom, 2026-12-31: "GLN is right mine it", "isn't this done already can you make usre", "the whole tree".

* **`surface_isEigen_iff_operator`**, no hypothesis: `μ` is a tone of the modular surface (`RH.WaveSystem.surface`, 2026-12-30) exactly when `μ = −¼ + i t/2` for an eigenvalue `t` of the tree's self-adjoint operator (`RH.SyntheticRR.generator`, 2026-12-27, the generator of Frobenius on OpenAI's `H¹`). The surface rings down at one rate,
  `e^{−t/4}`, and what is left of a tone is half an eigenvalue. The two were not joined before.
* `PointsFlow H`: a Hilbert space with a unitary flow whose eigenspace at `s` has the dimension of the zero of the completed `ζ` at `s`. constantterm/gln builds one on the points `(x, y)`, `y² = x³ − x`, over a ring of operators, with the canonical height as the norm (`GaussianFoundations.Points`, `Challenge.lean`, lines 18838–19045; theorem
  `points_are_zeros_definition`, accepted 2026-12-30). `eig` and `dim` are their `H1.eigen` and `ZerosArePoints₂.zeta`; the points, the height and the pairing are not copied. A `PointsFlow` is a hypothesis wherever it is used. `re_eq_half`: its eigenvalues have real part one half, because it is unitary.
* **`flow_iff_operator`**: its eigenvalues are `½ + i t`, `t` an eigenvalue of the tree's operator. `surface_isEigen_iff_flow`: and `2μ + 1`, `μ` a tone of the surface.

**Triviality check.** All three are the zeros of `ζ`, by three theorems with nothing in common: the surface's by scattering, the operator's by OpenAI's cohomology, the flow's by theirs. No map between the three spaces is built here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GLnRoots

open Complex

/-- **A unitary flow whose eigenspaces are the zeros of `ζ`** (constantterm/gln's flow on the points of `y² = x³ − x`). -/
structure PointsFlow (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  Z : Type
  [group : Group Z]
  pos : Z → ℝ
  pos_mul : ∀ z z', pos (z * z') = pos z + pos z'
  pos_ne : ∃ z, pos z ≠ 0
  U : Z → H ≃ₗᵢ[ℂ] H
  U_mul (z z' v) : U (z * z') v = U z' (U z v)
  dim (s : ℂ) : Module.rank ℂ (Submodule.span ℂ {v : H | ∀ z, √(Real.exp (pos z)) • U z v = Complex.exp (s * pos z) • v}) = analyticOrderNatAt completedRiemannZeta s

namespace PointsFlow

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (F : PointsFlow H)

/-- `v` is an eigenvector of the flow for `s`. -/
def Eig (s : ℂ) (v : H) : Prop := ∀ z, √(Real.exp (F.pos z)) • F.U z v = Complex.exp (s * F.pos z) • v

/-- **An eigenvalue of the flow has real part one half**: the flow is unitary. -/
theorem re_eq_half {s : ℂ} {v : H} (hv : v ≠ 0) (h : F.Eig s v) : s.re = 1 / 2 := by
  obtain ⟨z, hz⟩ := F.pos_ne
  have h1 := congrArg norm (h z)
  rw [norm_smul, norm_smul, (F.U z).norm_map, Complex.norm_exp, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
  have h2 := mul_right_cancel₀ (norm_ne_zero_iff.2 hv) h1
  rw [← Real.exp_half, Real.exp_eq_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h2
  have h3 : (s.re - 1 / 2) * F.pos z = 0 := by linarith
  linarith [(mul_eq_zero.1 h3).resolve_right hz]

theorem exists_eig_iff (s : ℂ) : (∃ v, v ≠ 0 ∧ F.Eig s v) ↔ analyticOrderNatAt completedRiemannZeta s ≠ 0 := by
  have h := F.dim s
  constructor
  · rintro ⟨v, hv, h1⟩ h2
    rw [h2, Nat.cast_zero, rank_zero_iff] at h
    exact hv (congrArg Subtype.val (h.elim ⟨v, Submodule.subset_span h1⟩ 0))
  · intro h1
    by_contra hcon
    push Not at hcon
    have h2 : Submodule.span ℂ {v : H | F.Eig s v} = ⊥ := Submodule.span_eq_bot.2 fun v hv => by
      by_contra h3; exact hcon v h3 hv
    change Module.rank ℂ (Submodule.span ℂ {v : H | F.Eig s v}) = _ at h
    rw [h2, rank_bot] at h
    exact h1 (by exact_mod_cast h.symm)

end PointsFlow

/-- Inside the strip the order of the completed `ζ` is not zero exactly at the zeros of `ζ`. -/
theorem order_ne_zero_iff {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : analyticOrderNatAt completedRiemannZeta s ≠ 0 ↔ riemannZeta s = 0 := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at h0; simp at h0
  have hs1 : s ≠ 1 := fun h => by rw [h] at h1; simp at h1
  have ha : AnalyticAt ℂ completedRiemannZeta s := RH.GravityLaw.SymSqEntireProof.analyticAt_xi hs0 hs1
  have ht : analyticOrderAt completedRiemannZeta s ≠ ⊤ := fun h => RH.GravityLaw.SymSqEntireProof.xi_order_ne_top s (by rw [ha.meromorphicOrderAt_eq, h]; rfl)
  have hz : riemannZeta s = 0 ↔ completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff, or_iff_left (Gammaℝ_ne_zero_of_re_pos h0)]
  rw [hz, analyticOrderNatAt, Ne, ENat.toNat_eq_zero, not_or, and_iff_left ht]
  exact ⟨fun h => (analyticOrderAt_ne_zero.1 h).2, fun h => analyticOrderAt_ne_zero.2 ⟨ha, h⟩⟩

/-- **The tones of the modular surface are the eigenvalues of the flow**: `μ` is one exactly when `2μ + 1` is one of the flow's. -/
theorem surface_isEigen_iff_flow {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (F : PointsFlow H) (μ : ℂ) :
    RH.WaveSystem.TrackG2.surface.IsEigen μ ↔ ∃ v, v ≠ 0 ∧ F.Eig (2 * μ + 1) v := by
  rw [RH.WaveSystem.surface_isEigen_iff_zeta]
  constructor
  · rintro ⟨ρ, hz, h0, h1, rfl⟩
    rw [show 2 * (ρ / 2 - 1 / 2) + 1 = ρ by ring, F.exists_eig_iff]
    exact (order_ne_zero_iff h0 h1).2 hz
  · rintro ⟨v, hv, h⟩
    have hr := F.re_eq_half hv h
    exact ⟨2 * μ + 1, (order_ne_zero_iff (by rw [hr]; norm_num) (by rw [hr]; norm_num)).1 ((F.exists_eig_iff _).1 ⟨v, hv, h⟩), by rw [hr]; norm_num, by rw [hr]; norm_num, by ring⟩

/-! ## The tree's own operator -/

/-- OpenAI's zeros, in the strip. -/
theorem mem_zeros_of_strip {s : ℂ} (hz : riemannZeta s = 0) (h0 : 0 < s.re) (h1 : s.re < 1) : s ∈ OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Spectral.zeros := by
  refine ⟨hz, ?_, fun h => by rw [h] at h1; simp at h1⟩
  rintro ⟨n, hn⟩
  rw [hn] at h0
  have h2 : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
  rw [h2] at h0
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- **The tones of the modular surface are the eigenvalues of the tree's Hilbert–Pólya operator**: `μ = −¼ + i t/2`. No hypothesis. -/
theorem surface_isEigen_iff_operator (μ : ℂ) : RH.WaveSystem.TrackG2.surface.IsEigen μ ↔ ∃ t : ℝ, RH.SyntheticRR.IsEigenvalue t ∧ μ = -1 / 4 + t / 2 * Complex.I := by
  rw [RH.WaveSystem.surface_isEigen_iff_zeta]
  constructor
  · rintro ⟨ρ, hz, h0, h1, rfl⟩
    obtain ⟨t, ht, e⟩ := (RH.SyntheticRR.zeros_iff_eigenvalue_sac ρ).1 (mem_zeros_of_strip hz h0 h1)
    exact ⟨t, ht, by rw [e]; ring⟩
  · rintro ⟨t, ht, rfl⟩
    have hz := (RH.SyntheticRR.zeros_iff_eigenvalue_sac (1 / 2 + t * Complex.I)).2 ⟨t, ht, rfl⟩
    have hr : (1 / 2 + (t : ℂ) * Complex.I).re = 1 / 2 := by simp
    exact ⟨_, hz.1, by rw [hr]; norm_num, by rw [hr]; norm_num, by ring⟩

/-- **The eigenvalues of the flow are those of the tree's operator.** -/
theorem flow_iff_operator {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (F : PointsFlow H) (t : ℝ) : (∃ v, v ≠ 0 ∧ F.Eig (1 / 2 + t * Complex.I) v) ↔ RH.SyntheticRR.IsEigenvalue t := by
  have hr : (1 / 2 + (t : ℂ) * Complex.I).re = 1 / 2 := by simp
  rw [F.exists_eig_iff, order_ne_zero_iff (by rw [hr]; norm_num) (by rw [hr]; norm_num)]
  constructor
  · intro hz
    obtain ⟨t', ht', e⟩ := (RH.SyntheticRR.zeros_iff_eigenvalue_sac (1 / 2 + t * Complex.I)).1 (mem_zeros_of_strip hz (by rw [hr]; norm_num) (by rw [hr]; norm_num))
    have h1 := congrArg Complex.im e
    simp at h1
    rwa [h1]
  · intro ht
    exact ((RH.SyntheticRR.zeros_iff_eigenvalue_sac (1 / 2 + t * Complex.I)).2 ⟨t, ht, rfl⟩).1

end RH.GLnRoots

end

#print axioms RH.GLnRoots.PointsFlow.re_eq_half
#print axioms RH.GLnRoots.surface_isEigen_iff_flow
#print axioms RH.GLnRoots.surface_isEigen_iff_operator
#print axioms RH.GLnRoots.flow_iff_operator
