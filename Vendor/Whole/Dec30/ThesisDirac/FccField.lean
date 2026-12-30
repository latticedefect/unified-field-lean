import Vendor.Whole.Dec30.ThesisDirac.FccLinks
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# The hop with links becomes Dirac's equation in a field

Tom, 2026-12-30: "Put U(3) links on the hop operator, so the electron meets light and colour". Sixth file of the folder.

* `cov`: the covariant derivative `∂ₖψ + iψAₖ`. `diracIn`: Dirac's energy with it, `γ⁰(m − i Σ γᵏ(∂ₖ + iAₖ))ψ`.
* **`minimal_coupling`**: take a field `ψ` on space with a derivative at `x`, and links that are `1` at spacing `0` and leave it as `1 + i a v·A`. As the spacing goes to zero the sum over the 12 neighbours tends to Dirac's energy in the potential `A`. No derivative and no `A` stand in
  the hop; Wilson's term goes away.
* `potLink`: the link of a potential, `exp(i a v·A)` with `A` at the middle of the way. **`potLink_unitary`**, **`potLink_back`**: for a hermitian potential it is unitary, and the link back is its adjoint at every spacing, also when `A` changes from place to place. That is the condition on the links in `linkHop_symm`; its finite set
  of sites is not supplied here.
* **`quark_in_field`**: with these links and three columns the limit is Dirac's equation in `A`, a potential with values in the 3 by 3 matrices. `potential_split`: such a matrix is a third of its trace on every colour, and a part without trace.
* **`electron_in_field`**: with `det⁻¹` of the same links and one column the limit is Dirac's equation in `−tr A`. The part without trace is not in it.

**What it teaches.** One set of links gives both. A quark meets the whole potential: light, a third of the trace, and colour, the rest. The electron meets the trace alone, three times as much and with the other sign. In the thesis's words, §10.3.1, the derivative is the hop; here the potential is the link.

**Triviality check.** Pointwise it is the derivative of a product, and it is in every book on lattice gauge theory (Wilson 1974) for the hypercubic lattice. For this lattice the thesis has the part linear in the field, at zero momentum (audit of 2026-10-02); here the whole limit is a theorem, with matrices on
the links and a potential that changes from place to place. The content is that the 12 neighbours do it: `Σ_v v = 0` removes Wilson's term, and `Σ_v vᵢvⱼ = 8δᵢⱼ` gives Dirac's matrices back (`step_dir`).
The limit is at one point, for a given `ψ` and `A`; it is not a limit of the operators or of their spectra.

What is not here: the field strength and the magnet of the electron (for one hop squared, `RH.RunningElectron.dirac_square`); a potential in time; Maxwell's or Yang and Mills's equations for `A`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix Filter Topology RH.DiracTwistor Thermo47

variable {c : Type*} [Fintype c] [DecidableEq c]

/-! ## Dirac's equation in a field -/

/-- The way to the neighbour `v` in space, on the lattice of spacing `a`. -/
def way (a : ℝ) (v : ℤ × ℤ × ℤ) : Fin 3 → ℝ := fun i => a * co v i

/-- **The covariant derivative** `∂ₖψ + i ψAₖ`: the potential `A k` turns the columns. -/
def cov (dψ : Fin 4 → c → (Fin 3 → ℝ) →L[ℝ] ℂ) (ψx : Matrix (Fin 4) c ℂ) (A : Fin 3 → Matrix c c ℂ) (k : Fin 3) : Matrix (Fin 4) c ℂ :=
  (Matrix.of fun s j => dψ s j (Pi.single k 1)) + Complex.I • (ψx * (A k)ᵀ)

/-- **Dirac's energy in a field**: `γ⁰(m − i Σ γᵏ(∂ₖ + iAₖ))ψ`. -/
def diracIn (m : ℝ) (ψx : Matrix (Fin 4) c ℂ) (D : Fin 3 → Matrix (Fin 4) c ℂ) : Matrix (Fin 4) c ℂ :=
  (m : ℂ) • (gam 0 * ψx) + ∑ k : Fin 3, -Complex.I • (gam 0 * gam k.succ * D k)

theorem step_one (r : ℝ) (v : ℤ × ℤ × ℤ) :
    step 1 r v = ∑ j : Fin 3, (-Complex.I / 8 * (co v j : ℂ)) • (gam 0 * gam j.succ) - (r / 8 : ℂ) • gam 0 := by
  simp only [step, Fin.sum_univ_three, co, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl, mul_add, mul_smul_comm, Complex.ofReal_one, mul_one]
  module

theorem step_scale (a r : ℝ) (v : ℤ × ℤ × ℤ) : step a r v = (a : ℂ)⁻¹ • step 1 r v := by
  simp only [step, smul_sub, smul_smul, Complex.ofReal_one, mul_one]
  congr 2 <;> rw [mul_comm (8 : ℂ), div_mul_eq_div_div] <;> ring

theorem co_sum (k : Fin 3) : ∑ v ∈ cuboct, (co v k : ℂ) = 0 := by
  have h : ∀ k : Fin 3, ∑ v ∈ cuboct, co v k = 0 := by decide +kernel
  exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (h k)

theorem co_tight (j k : Fin 3) : ∑ v ∈ cuboct, (co v j : ℂ) * (co v k : ℂ) = if j = k then 8 else 0 := by
  exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (tight j k)

/-- What the 12 hops leave when each carries its own direction: Dirac's matrices. -/
theorem step_dir (r : ℝ) (D : Fin 3 → Matrix (Fin 4) c ℂ) :
    ∑ v ∈ cuboct, step 1 r v * ∑ k : Fin 3, (co v k : ℂ) • D k = ∑ k : Fin 3, -Complex.I • (gam 0 * gam k.succ * D k) := by
  have e : ∀ v, step 1 r v * ∑ k : Fin 3, (co v k : ℂ) • D k =
      ∑ k : Fin 3, ∑ j : Fin 3, (-Complex.I / 8 * ((co v j : ℂ) * (co v k : ℂ))) • (gam 0 * gam j.succ * D k) - ∑ k : Fin 3, (r / 8 * (co v k : ℂ)) • (gam 0 * D k) := fun v => by
    rw [step_one, Matrix.sub_mul, Matrix.mul_sum, Matrix.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_assoc]
    · exact Finset.sum_congr rfl fun k _ => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [e, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := cuboct) (t := Finset.univ)]
  have h2 : ∑ k : Fin 3, ∑ v ∈ cuboct, (r / 8 * (co v k : ℂ)) • (gam 0 * D k) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [← Finset.sum_smul, ← Finset.mul_sum, co_sum, mul_zero, zero_smul]
  rw [h2, sub_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Finset.mul_sum, co_tight]
  rw [Finset.sum_eq_single k (fun j _ hj => by rw [if_neg hj, mul_zero, zero_smul]) (by simp), if_pos rfl]
  congr 1; ring

theorem step_total (a r : ℝ) : ∑ v ∈ cuboct, step a r v = -((12 * (r / (8 * a)) : ℝ) : ℂ) • gam 0 := by
  have h12 : (cuboct.card : ℂ) = 12 := by
    have : cuboct.card = 12 := by decide +kernel
    exact_mod_cast this
  simp only [step_scale a, step_one, ← Finset.smul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Finset.mul_sum, co_sum, mul_zero, zero_smul, Finset.sum_const_zero, Finset.sum_const, zero_sub]
  rw [← Nat.cast_smul_eq_nsmul ℂ, h12, smul_neg, smul_smul, smul_smul, ← neg_smul]
  congr 1; push_cast
  rw [mul_comm (8 : ℂ), div_mul_eq_div_div]; ring

theorem coupling_at (r m : ℝ) {ψ : (Fin 3 → ℝ) → Matrix (Fin 4) c ℂ} {x : Fin 3 → ℝ} {dψ : Fin 4 → c → (Fin 3 → ℝ) →L[ℝ] ℂ}
    (hψ : ∀ s j, HasFDerivAt (fun y => ψ y s j) (dψ s j) x) {U : ℝ → ℤ × ℤ × ℤ → Matrix c c ℂ} {A : Fin 3 → Matrix c c ℂ} (h1 : ∀ v ∈ cuboct, U 0 v = 1)
    (h2 : ∀ v ∈ cuboct, ∀ i j, HasDerivAt (fun a => U a v i j) (Complex.I * ∑ k, (co v k : ℂ) * A k i j) 0) :
    Tendsto (fun a => linkHop (way a) a r m (fun _ v => U a v) ψ x) (𝓝[≠] 0) (𝓝 (diracIn m (ψ x) (cov dψ (ψ x) A))) := by
  set D := cov dψ (ψ x) A with hD
  -- what comes from the neighbour `v`, less what is here, over the spacing
  let G : ℤ × ℤ × ℤ → ℝ → Matrix (Fin 4) c ℂ := fun v a => (a : ℂ)⁻¹ • (ψ (x + way a v) * (U a v)ᵀ - ψ x)
  have hG : ∀ v ∈ cuboct, Tendsto (G v) (𝓝[≠] 0) (𝓝 (∑ k : Fin 3, (co v k : ℂ) • D k)) := by
    intro v hv
    have hw : HasDerivAt (fun a : ℝ => x + way a v) (fun i => (co v i : ℝ)) 0 := by
      refine (hasDerivAt_pi.2 fun i => ?_).const_add x
      simpa [way] using (hasDerivAt_id' (0 : ℝ)).mul_const (co v i : ℝ)
    have h0 : x + way 0 v = x := by funext i; simp [way]
    have hdir : ∀ s j, dψ s j (fun i => (co v i : ℝ)) = ∑ k, (co v k : ℂ) * dψ s j (Pi.single k 1) := fun s j => by
      have := (dψ s j).toLinearMap.pi_apply_eq_sum_univ fun i => (co v i : ℝ)
      rw [ContinuousLinearMap.coe_coe] at this
      rw [this]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [show (fun j : Fin 3 => if k = j then (1 : ℝ) else 0) = Pi.single k 1 by funext j; simp [Pi.single_apply, eq_comm]]
      simp
    have hent : ∀ s j, HasDerivAt (fun a => (ψ (x + way a v) * (U a v)ᵀ) s j) ((∑ k : Fin 3, (co v k : ℂ) • D k) s j) 0 := fun s j => by
      have hl : ∀ l, HasDerivAt (fun a => ψ (x + way a v) s l * U a v j l)
          (dψ s l (fun i => (co v i : ℝ)) * U 0 v j l + ψ (x + way 0 v) s l * (Complex.I * ∑ k, (co v k : ℂ) * A k j l)) 0 := fun l =>
        ((hψ s l).comp_hasDerivAt_of_eq 0 hw h0.symm).mul (h2 v hv j l)
      have hs := HasDerivAt.fun_sum (u := Finset.univ) fun l (_ : l ∈ Finset.univ) => hl l
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine hs.congr_deriv ?_
      simp only [h0, h1 v hv, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, hdir, hD, cov,
        Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, mul_add]
      congr 1
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    refine tendsto_pi_nhds.2 fun s => tendsto_pi_nhds.2 fun j => ?_
    refine ((hasDerivAt_iff_tendsto_slope.1 (hent s j))).congr fun a => ?_
    simp only [slope_def_module, G, Matrix.smul_apply, Matrix.sub_apply, h0, h1 v hv, Matrix.transpose_one, Matrix.mul_one, sub_zero, smul_eq_mul]
    rw [Complex.real_smul]; push_cast; rfl
  have hrew : ∀ a ∈ ({0}ᶜ : Set ℝ), (m : ℂ) • (gam 0 * ψ x) + ∑ v ∈ cuboct, step 1 r v * G v a = linkHop (way a) a r m (fun _ v => U a v) ψ x := fun a ha => by
    have e : ∀ v, step 1 r v * G v a = step a r v * ψ (x + way a v) * (U a v)ᵀ - step a r v * ψ x := fun v => by
      rw [step_scale a]; simp only [G, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, smul_sub, Matrix.mul_assoc]
    simp only [e, Finset.sum_sub_distrib, ← Matrix.sum_mul, step_total, linkHop, Matrix.smul_mul]
    push_cast; module
  have hlim : Tendsto (fun a => (m : ℂ) • (gam 0 * ψ x) + ∑ v ∈ cuboct, step 1 r v * G v a) (𝓝[≠] 0) (𝓝 (diracIn m (ψ x) D)) := by
    rw [diracIn, ← step_dir r]
    refine tendsto_const_nhds.add (tendsto_finsetSum _ fun v hv => ?_)
    exact ((continuous_const.matrix_mul continuous_id).tendsto _).comp (hG v hv)
  exact hlim.congr' (eventually_nhdsWithin_of_forall hrew)

/-- **The hop with links becomes Dirac's equation in a field.** At a point `x` where the field `ψ` has a derivative, and where the links start at `1` and leave it as `1 + i a v·A`, the
hop tends, as the lattice gets fine, to `γ⁰(m − i Σ γᵏ(∂ₖ + iAₖ))ψ`. Wilson's term is gone. -/
theorem minimal_coupling (r m : ℝ) {ψ : (Fin 3 → ℝ) → Matrix (Fin 4) c ℂ} {x : Fin 3 → ℝ} {dψ : Fin 4 → c → (Fin 3 → ℝ) →L[ℝ] ℂ}
    (hψ : ∀ s j, HasFDerivAt (fun y => ψ y s j) (dψ s j) x) {U : ℝ → (Fin 3 → ℝ) → ℤ × ℤ × ℤ → Matrix c c ℂ} {A : Fin 3 → Matrix c c ℂ} (h1 : ∀ v ∈ cuboct, U 0 x v = 1)
    (h2 : ∀ v ∈ cuboct, ∀ i j, HasDerivAt (fun a => U a x v i j) (Complex.I * ∑ k, (co v k : ℂ) * A k i j) 0) :
    Tendsto (fun a => linkHop (way a) a r m (U a) ψ x) (𝓝[≠] 0) (𝓝 (diracIn m (ψ x) (cov dψ (ψ x) A))) :=
  coupling_at r m hψ (U := fun a v => U a x v) h1 h2

/-! ## The links of a potential -/

/-- `i v·A`. -/
def pot (A : Fin 3 → Matrix c c ℂ) (v : ℤ × ℤ × ℤ) : Matrix c c ℂ := Complex.I • ∑ k, (co v k : ℂ) • A k

/-- **The link of a potential** from `y` along `v`: `exp(i a v·A)`, with `A` taken at the middle of the way. -/
def potLink (A : (Fin 3 → ℝ) → Fin 3 → Matrix c c ℂ) (a : ℝ) (y : Fin 3 → ℝ) (v : ℤ × ℤ × ℤ) : Matrix c c ℂ := NormedSpace.exp (a • pot (A (y + way (a / 2) v)) v)

theorem potLink_zero (A : (Fin 3 → ℝ) → Fin 3 → Matrix c c ℂ) (y : Fin 3 → ℝ) (v : ℤ × ℤ × ℤ) : potLink A 0 y v = 1 := by rw [potLink, zero_smul, NormedSpace.exp_zero]

section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem exp_deriv {M : ℝ → Matrix c c ℂ} (hM : ContinuousAt M 0) (i j : c) : HasDerivAt (fun a => NormedSpace.exp (a • M a) i j) (M 0 i j) 0 := by
  have h0 : HasDerivAt (fun a : ℝ => a • M a) (M 0) 0 := by
    refine hasDerivAt_iff_tendsto_slope.2 ((hM.tendsto.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun a ha => ?_))
    rw [slope_def_module, zero_smul, sub_zero, sub_zero, smul_smul, inv_mul_cancel₀ (Set.mem_compl_singleton_iff.1 ha), one_smul]
  have h1 : HasFDerivAt (NormedSpace.exp : Matrix c c ℂ → Matrix c c ℂ) (1 : Matrix c c ℂ →L[ℝ] Matrix c c ℂ) ((0 : ℝ) • M 0) := by
    rw [zero_smul]; exact hasFDerivAt_exp_zero
  have h2 := (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h1.comp_hasDerivAt (0 : ℝ) h0)
  exact h2
end

theorem potLink_deriv {A : (Fin 3 → ℝ) → Fin 3 → Matrix c c ℂ} {x : Fin 3 → ℝ} (hA : ∀ k, ContinuousAt (fun y => A y k) x) (v : ℤ × ℤ × ℤ) (i j : c) :
    HasDerivAt (fun a => potLink A a x v i j) (Complex.I * ∑ k, (co v k : ℂ) * A x k i j) 0 := by
  have h0 : x + way (0 / 2) v = x := by funext i; simp [way]
  have hw : ContinuousAt (fun a : ℝ => x + way (a / 2) v) 0 := by
    have : Continuous (fun a : ℝ => x + way (a / 2) v) := by
      refine continuous_pi fun i => ?_
      simp only [Pi.add_apply, way]; fun_prop
    exact this.continuousAt
  have hM : ContinuousAt (fun a : ℝ => pot (A (x + way (a / 2) v)) v) 0 := by
    have h1 : ∀ k : Fin 3, ContinuousAt (fun a : ℝ => A (x + way (a / 2) v) k) 0 := fun k =>
      ContinuousAt.comp_of_eq (f := fun a : ℝ => x + way (a / 2) v) (g := fun y => A y k) (hA k) hw h0
    have h2 : ContinuousAt (fun a : ℝ => ∑ k : Fin 3, (co v k : ℂ) • A (x + way (a / 2) v) k) 0 := by
      simp only [Fin.sum_univ_three]
      exact (((h1 0).const_smul (co v 0 : ℂ)).add ((h1 1).const_smul (co v 1 : ℂ))).add ((h1 2).const_smul (co v 2 : ℂ))
    exact h2.const_smul Complex.I
  refine (exp_deriv hM i j).congr_deriv ?_
  simp only [h0, pot, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

theorem pot_adjoint {A : Fin 3 → Matrix c c ℂ} (hA : ∀ k, (A k)ᴴ = A k) (a : ℝ) (v : ℤ × ℤ × ℤ) : (a • pot A v)ᴴ = -(a • pot A v) := by
  simp only [pot, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, hA, Complex.star_def, Complex.conj_I, map_intCast, neg_smul, smul_neg]
  simp

/-- For a hermitian potential the links are unitary. -/
theorem potLink_unitary {A : (Fin 3 → ℝ) → Fin 3 → Matrix c c ℂ} (hA : ∀ y k, (A y k)ᴴ = A y k) (a : ℝ) (y : Fin 3 → ℝ) (v : ℤ × ℤ × ℤ) :
    (potLink A a y v)ᴴ * potLink A a y v = 1 := by
  rw [potLink, ← Matrix.exp_conjTranspose, pot_adjoint (hA _)]
  set M := a • pot (A (y + way (a / 2) v)) v
  have hc : Commute (-M) M := (Commute.refl M).neg_left
  rw [← Matrix.exp_add_of_commute _ _ hc, neg_add_cancel, NormedSpace.exp_zero]

/-- **The link back is the adjoint of the link there**, at every spacing and for a potential that changes from place to place: the condition on the links in `linkHop_symm`. -/
theorem potLink_back {A : (Fin 3 → ℝ) → Fin 3 → Matrix c c ℂ} (hA : ∀ y k, (A y k)ᴴ = A y k) (a : ℝ) (y : Fin 3 → ℝ) (v : ℤ × ℤ × ℤ) :
    potLink A a (y + way a v) (-v) = (potLink A a y v)ᴴ := by
  have hc : ∀ i, co (-v) i = -co v i := fun i => by fin_cases i <;> simp [co]
  have hmid : y + way a v + way (a / 2) (-v) = y + way (a / 2) v := by funext i; simp only [Pi.add_apply, way, hc]; push_cast; ring
  rw [potLink, potLink, hmid, ← Matrix.exp_conjTranspose, pot_adjoint (hA _)]
  congr 1
  simp only [pot, hc, Int.cast_neg, neg_smul, Finset.sum_neg_distrib, smul_neg]

/-- **A quark in a field of light and colour**: with the links of any continuous potential `A` with values in the 3 by 3 matrices, the hop becomes Dirac's equation in `A`. -/
theorem quark_in_field (r m : ℝ) {ψ : (Fin 3 → ℝ) → Matrix (Fin 4) (Fin 3) ℂ} {x : Fin 3 → ℝ} {dψ : Fin 4 → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℂ}
    (hψ : ∀ s j, HasFDerivAt (fun y => ψ y s j) (dψ s j) x) {A : (Fin 3 → ℝ) → Fin 3 → Matrix (Fin 3) (Fin 3) ℂ} (hc : ∀ k, ContinuousAt (fun y => A y k) x) :
    Tendsto (fun a => linkHop (way a) a r m (potLink A a) ψ x) (𝓝[≠] 0) (𝓝 (diracIn m (ψ x) (cov dψ (ψ x) (A x)))) :=
  minimal_coupling r m hψ (fun v _ => potLink_zero A x v) fun v _ i j => potLink_deriv hc v i j

/-- Light and colour in the potential: a third of the trace on every colour, and a part without trace. -/
theorem potential_split (A : Matrix (Fin 3) (Fin 3) ℂ) : ∃ G : Matrix (Fin 3) (Fin 3) ℂ, G.trace = 0 ∧ A = (A.trace / 3) • 1 + G :=
  ⟨A - (A.trace / 3) • 1, by rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]; push_cast; ring, by abel⟩

/-- **The electron in the same field**: with the inverse of `det` for its link it becomes Dirac's equation in the potential `−tr A`. The part without trace, colour, is not in it. -/
theorem electron_in_field (r m : ℝ) {ψ : (Fin 3 → ℝ) → Matrix (Fin 4) (Fin 1) ℂ} {x : Fin 3 → ℝ} {dψ : Fin 4 → Fin 1 → (Fin 3 → ℝ) →L[ℝ] ℂ}
    (hψ : ∀ s j, HasFDerivAt (fun y => ψ y s j) (dψ s j) x) {A : (Fin 3 → ℝ) → Fin 3 → Matrix (Fin 3) (Fin 3) ℂ} (hc : ∀ k, ContinuousAt (fun y => A y k) x)
    (hA : ∀ y k, (A y k)ᴴ = A y k) :
    Tendsto (fun a => linkHop (way a) a r m (fun y v => eLink (potLink A a y v)) ψ x) (𝓝[≠] 0)
      (𝓝 (diracIn m (ψ x) (cov dψ (ψ x) fun k => -(A x k).trace • 1))) := by
  refine minimal_coupling r m hψ (fun v _ => ?_) fun v _ i j => ?_
  · ext i j; rw [Subsingleton.elim i j]; simp [eLink, potLink_zero]
  · have ht : ∀ k, star (A x k).trace = (A x k).trace := fun k => by rw [← Matrix.trace_conjTranspose, hA]
    have hd : HasDerivAt (fun a => (potLink A a x v).det) (Complex.I * ∑ k, (co v k : ℂ) * (A x k).trace) 0 := by
      have e := fun i j => potLink_deriv hc v i j
      have h := ((((((e 0 0).mul (e 1 1)).mul (e 2 2)).sub (((e 0 0).mul (e 1 2)).mul (e 2 1))).sub (((e 0 1).mul (e 1 0)).mul (e 2 2))).add
        (((e 0 1).mul (e 1 2)).mul (e 2 0))).add (((e 0 2).mul (e 1 0)).mul (e 2 1)) |>.sub (((e 0 2).mul (e 1 1)).mul (e 2 0))
      have hf : (fun a => (potLink A a x v).det) = fun a => potLink A a x v 0 0 * potLink A a x v 1 1 * potLink A a x v 2 2 - potLink A a x v 0 0 * potLink A a x v 1 2 * potLink A a x v 2 1 -
          potLink A a x v 0 1 * potLink A a x v 1 0 * potLink A a x v 2 2 + potLink A a x v 0 1 * potLink A a x v 1 2 * potLink A a x v 2 0 +
          potLink A a x v 0 2 * potLink A a x v 1 0 * potLink A a x v 2 1 - potLink A a x v 0 2 * potLink A a x v 1 1 * potLink A a x v 2 0 := by
        funext a; rw [Matrix.det_fin_three]
      rw [hf]
      refine h.congr_deriv ?_
      simp only [potLink_zero, Matrix.trace_fin_three, mul_add, Finset.sum_add_distrib, Pi.mul_apply]
      simp
      try ring
    have h := hd.star
    rw [Subsingleton.elim i j]
    refine h.congr_deriv ?_
    simp only [star_mul', star_sum, ht, Complex.star_def, Complex.conj_I, map_intCast, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, mul_neg,
      Finset.sum_neg_distrib, neg_mul]

end RH.ThesisDirac
