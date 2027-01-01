import Vendor.Whole.Jan01.SchrodingerJoin.Current
import Vendor.Whole.Jan01.SchrodingerJoin.Free
import Vendor.Whole.Jan01.OneConstant.Record
import Vendor.Whole.Dec30.MassRule.TurnCost
import Vendor.Whole.Dec31.UniverseMix.UniverseMix

/-!
# Interference, in one place: all the paths of the hop add up, a record takes the fringes away, and universes do not interfere

**In plain words.** A particle that hops on our lattice takes every path at once: its amplitude at a place is the sum over all paths of the product of what each step carries (`all_paths`). Two ways to one place add as amplitudes, so the chance of being there has a third term, the fringes (`two_ways`, `fringes`). If something
else has been told which way was taken, the third term is multiplied by how alike the two records are (`seen`), and with a perfect record it is gone (`no_fringes`). And superposed universes have no third term as `ħ → 0`: they are told apart by their own fields (`universes_do_not`).

It joins by name what the tree had apart:
* the sum over paths of Tom's turn cost, `RH.TurnCost.path_sum` and `pow_tendsto_exp`, there for light on three colours; here for the hopping particle of `lattice_follows`, in any potential;
* the record of `RH.OneConstant.told_alone`, whose overlap is the visibility;
* `RH.UniverseMix.superposition`, the same law for the universes of Root II.

* **`all_paths`**, `two_ways`, `hop_adds`, **`fringes`**, **`seen`**, `no_fringes`, `visibility`, **`pattern_follows`** (the fringes on the lattice are those of Schrödinger's equation, with the error), `universes_do_not`.

**What it teaches.** The fringes are not a property of waves. They are what is left of "every path at once" when nothing keeps a record of the path. On the lattice, for a slit and for a universe it is one sum and one overlap.

**What it is not.** `two_ways` and `seen` are one line each, and decoherence is known. No screen with two slits is built: two packets are two ways. That one outcome is seen is not explained.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SchrodingerJoin

open Finset Filter Topology Matrix MeasureTheory RH.ThesisCh10.Continuum RH.OneConstant RH.CascadeBoxes

/-! ## 1. Every path at once -/

section paths
variable {n : ℕ} [NeZero n] (m a : ℝ) (V : Site n → ℝ)

/-- What the energy carries from the place `y` to the place `x`. -/
def enM : Matrix (Site n) (Site n) ℂ := Matrix.of fun x y => en m a V (Pi.single y 1) x

theorem en_mulVec (u : Site n → ℂ) : enM m a V *ᵥ u = en m a V u := by
  funext x
  have h : en m a V u x = ∑ y, en m a V (Pi.single y 1) x * u y := by
    have e : ∀ z, u z = ∑ y, (Pi.single y 1 : Site n → ℂ) z * u y := fun z => by simp [Pi.single_apply]
    simp only [en]
    rw [e x]
    simp only [e (x + hz n _)]
    simp only [← Finset.sum_sub_distrib, add_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib, sub_mul]
    rw [Finset.sum_comm]
  rw [h]; rfl

/-- **One step of the hop** in the time `s`: stay, or go to a neighbour, each with its amplitude. -/
def stepA (s : ℝ) : Matrix (Site n) (Site n) ℂ := 1 + ((s : ℂ) * -Complex.I) • enM m a V

/-- **The hopping particle takes every path at once.** Cut the time `t` into `N` steps. The sum, over all the paths of `N` steps that start at `x`, of the product of what each step carries and the start at the path's end, tends to the hopping state at `x` at the time `t`. -/
theorem all_paths {u : ℝ → Site n → ℂ} (hu : ∀ t x, HasDerivAt (fun s => u s x) (-Complex.I * en m a V (u t) x) t) {t : ℝ} (ht : 0 ≤ t) (x : Site n) :
    Tendsto (fun N : ℕ => ∑ s : Fin N → Site n, (∏ i : Fin N, stepA m a V (t / N) ((Fin.cons x s : Fin (N + 1) → Site n) i.castSucc) (s i)) * u 0 ((Fin.cons x s : Fin (N + 1) → Site n) (Fin.last N))) atTop (𝓝 (u t x)) := by
  letI : NormedRing (Matrix (Site n) (Site n) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix (Site n) (Site n) ℂ) := Matrix.linftyOpNormedAlgebra
  letI : NormedAlgebra ℝ (Matrix (Site n) (Site n) ℂ) := Matrix.linftyOpNormedAlgebra
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Site n) (Site n) ℂ, A = (-Complex.I) • enM m a V := ⟨_, rfl⟩
  -- the exponential solves the same equation
  have hw : ∀ (s : ℝ) y, HasDerivAt (fun s : ℝ => (NormedSpace.exp ((s : ℂ) • A) *ᵥ u 0) y) (-Complex.I * en m a V (NormedSpace.exp ((s : ℂ) • A) *ᵥ u 0) y) s := fun s y => by
    have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • A)) (A * NormedSpace.exp ((s : ℂ) • A)) s := by
      have c : ∀ r : ℝ, (r : ℂ) • A = r • A := fun r => by ext i j; simp
      simp only [c]
      exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s
    have h2 : ∀ i j, HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • A) i j) ((A * NormedSpace.exp ((s : ℂ) • A)) i j) s := fun i j => by
      let L : Matrix (Site n) (Site n) ℂ →ₗ[ℝ] ℂ := { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt s h1
    have h3 : HasDerivAt (fun s : ℝ => ∑ j, NormedSpace.exp ((s : ℂ) • A) y j * u 0 j) (∑ j, (A * NormedSpace.exp ((s : ℂ) • A)) y j * u 0 j) s := HasDerivAt.fun_sum fun j _ => (h2 y j).mul_const _
    refine h3.congr_deriv ?_
    show ((A * NormedSpace.exp ((s : ℂ) • A)) *ᵥ u 0) y = _
    rw [← mulVec_mulVec, hA, smul_mulVec, Pi.smul_apply, smul_eq_mul, en_mulVec]
  have same : u t x = (NormedSpace.exp ((t : ℂ) • A) *ᵥ u 0) x := by
    have k := close (X := Site n) (H := fun _ => en m a V) (fun _ u w x => en_sub m a V u w x) (fun _ e => en_real m a V e) (u := u) (w := fun s => NormedSpace.exp ((s : ℂ) • A) *ᵥ u 0) (r := fun _ _ => 0) (T := t) (R := 0) le_rfl
      (fun x => by simp) (fun s _ x => hu s x) (fun s _ x => by simpa using hw s x) (fun _ _ _ => by simp) t ⟨ht, le_rfl⟩
    rw [zero_mul] at k
    have z := le_antisymm (Real.sqrt_eq_zero'.1 (le_antisymm k (Real.sqrt_nonneg _))) (by positivity)
    have N0 : (Fintype.card (Site n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have z2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 ((div_eq_zero_iff.1 z).resolve_right N0) x (Finset.mem_univ x)
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 z2))
  rw [same]
  have lim : Tendsto (fun N : ℕ => stepA m a V (t / N) ^ N) atTop (𝓝 (NormedSpace.exp ((t : ℂ) • A))) := by
    apply RH.TurnCost.pow_tendsto_exp
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [stepA, add_sub_cancel_left, hA]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast; field_simp
  have hc : Continuous fun M : Matrix (Site n) (Site n) ℂ => (M *ᵥ u 0) x := by
    simp only [mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ => (continuous_id.matrix_elem x j).mul continuous_const
  exact ((hc.tendsto _).comp lim).congr fun N => RH.TurnCost.path_sum _ _ N x

/-- **Two hopping states add**: what came by one way and what came by the other. -/
theorem hop_adds {u w : ℝ → Site n → ℂ} {t : ℝ} {x : Site n} (hu : HasDerivAt (fun s => u s x) (-Complex.I * en m a V (u t) x) t) (hw : HasDerivAt (fun s => w s x) (-Complex.I * en m a V (w t) x) t) :
    HasDerivAt (fun s => u s x + w s x) (-Complex.I * en m a V (fun y => u t y + w t y) x) t :=
  (hu.add hw).congr_deriv (by simp only [en, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring)

end paths

/-! ## 2. The third term -/

/-- **Two ways to one place**: the chances do not add, the amplitudes do. -/
theorem two_ways (a b : ℂ) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * star b).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.star_def]

/-- **The fringes of two waves**: bright and dark along the difference of their momenta, moving with the difference of their energies. -/
theorem fringes (ω : K → ℝ) (t : ℝ) (x k l : K) : ‖wave ω t x k + wave ω t x l‖ ^ 2 = 2 + 2 * Real.cos ((k - l) ⬝ᵥ x - t * (ω k - ω l)) := by
  have e : wave ω t x k * star (wave ω t x l) = Complex.exp (((k - l) ⬝ᵥ x - t * (ω k - ω l) : ℝ) * Complex.I) := by
    rw [wave, wave, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, sub_dotProduct]
    congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
  rw [two_ways, norm_wave, norm_wave, e, Complex.exp_ofReal_mul_I_re]; norm_num

/-! ## 3. A record takes them away -/

section record
variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq ι] [DecidableEq n]

/-- **What is seen when something else knows the way.** The amplitude `a i` came by the way `i`, and a second body is then in the state `r i`. The chance of being there is the sum, over all pairs of ways, of the tree's state after the telling (`told_alone`): each pair times the overlap of its records. -/
theorem seen (r : ι → n → ℂ) (a : ι → ℂ) : ((∑ k, ‖∑ i, a i * r i k‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, trB (told r (Matrix.vecMulVec a (star a))) i j := by
  simp only [told_alone, Matrix.vecMulVec_apply, overlap, Pi.star_apply]
  push_cast
  have e : ∀ k, ((‖∑ i, a i * r i k‖ : ℂ)) ^ 2 = ∑ i, ∑ j, r i k * star (r j k) * (a i * star (a j)) := fun k => by
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]; simp only [Complex.star_def]; ring
  simp only [e, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- Two ways and a record: the third term times the overlap. -/
theorem seen_two (r : Fin 2 → n → ℂ) (hr : ∀ i, overlap r i i = 1) (a : Fin 2 → ℂ) : ∑ k, ‖∑ i, a i * r i k‖ ^ 2 = ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 + 2 * (overlap r 0 1 * (a 0 * star (a 1))).re := by
  have h := seen r a
  simp only [told_alone, Fin.sum_univ_two, hr, one_mul, Matrix.vecMulVec_apply, Pi.star_apply] at h
  have c : overlap r 1 0 * (a 1 * star (a 0)) = star (overlap r 0 1 * (a 0 * star (a 1))) := by
    simp only [overlap, star_mul', star_sum, star_star]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    · ring
  have d : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl
  rw [c, d, d] at h
  have := congrArg Complex.re h
  simp only [Fin.sum_univ_two, Complex.ofReal_re, Complex.add_re, Complex.star_def, Complex.conj_re] at this ⊢
  linarith

/-- **With a perfect record there are no fringes**: the chances add. -/
theorem no_fringes (r : Fin 2 → n → ℂ) (hr : ∀ i, overlap r i i = 1) (h : overlap r 0 1 = 0) (a : Fin 2 → ℂ) : ∑ k, ‖∑ i, a i * r i k‖ ^ 2 = ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 := by
  rw [seen_two r hr, h]; simp

/-- **The fringes are at most as strong as the two records are alike.** -/
theorem visibility (r : Fin 2 → n → ℂ) (hr : ∀ i, overlap r i i = 1) (a : Fin 2 → ℂ) : |∑ k, ‖∑ i, a i * r i k‖ ^ 2 - (‖a 0‖ ^ 2 + ‖a 1‖ ^ 2)| ≤ 2 * ‖overlap r 0 1‖ * (‖a 0‖ * ‖a 1‖) := by
  rw [seen_two r hr, add_sub_cancel_left, abs_mul, abs_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (le_of_eq ?_)) two_pos.le
  rw [norm_mul, norm_mul, norm_star]

end record

/-! ## 4. The lattice has Schrödinger's fringes -/

/-- **The pattern on the lattice is the pattern of Schrödinger's equation.** For two packets together, `φ + χ`, the chance at every place by hopping and by Schrödinger's equation differ by at most `|t| a²/(8 m) · ∫ |k|⁴ |φ + χ| · ∫ |φ + χ|`. -/
theorem pattern_follows {φ χ : K → ℂ} (h : Tame φ) (h' : Tame χ) {m : ℝ} (hm : 0 < m) {a : ℝ} (ha : a ≠ 0) (t : ℝ) (x : K) :
    |‖packet (fun k => sym a k / (2 * m)) φ t x + packet (fun k => sym a k / (2 * m)) χ t x‖ ^ 2 - ‖packet (fun k => nsq k / (2 * m)) φ t x + packet (fun k => nsq k / (2 * m)) χ t x‖ ^ 2| ≤
      |t| * a ^ 2 / (8 * m) * (∫ k, nsq k ^ 2 * ‖φ k + χ k‖) * ∫ k, ‖φ k + χ k‖ := by
  have hs : Tame fun k => φ k + χ k := ⟨h.meas.add h'.meas, by
    have cn : Continuous fun k => 1 + nsq k ^ 2 := by have := nsq_cont; fun_prop
    refine (h.int.add h'.int).mono' (cn.aestronglyMeasurable.mul (h.meas.add h'.meas).norm) (.of_forall fun k => ?_)
    have b : 0 ≤ 1 + nsq k ^ 2 := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg b (norm_nonneg _))]
    show _ ≤ (1 + nsq k ^ 2) * ‖φ k‖ + (1 + nsq k ^ 2) * ‖χ k‖
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) b⟩
  have i0 : ∀ {φ : K → ℂ}, Tame φ → ∀ {ω : K → ℝ}, Continuous ω → Integrable fun k => wave ω t x k • φ k := fun {φ} hφ {ω} hω => by simpa using hφ.integrable (mild_one.wave hω t x)
  have ad : ∀ {ω : K → ℝ}, Continuous ω → packet ω φ t x + packet ω χ t x = packet ω (fun k => φ k + χ k) t x := fun {ω} hω => by
    rw [packet, packet, packet, ← integral_add (i0 h hω) (i0 h' hω)]; simp only [smul_add]
  have bd : ∀ {ω : K → ℝ}, ‖packet ω (fun k => φ k + χ k) t x‖ ≤ ∫ k, ‖φ k + χ k‖ := fun {ω} => (norm_integral_le_integral_norm _).trans (le_of_eq (by simp only [norm_smul, norm_wave, one_mul]))
  rw [ad ((sym_cont a).div_const _), ad (nsq_cont.div_const _)]
  have n1 := (hop_to_schrodinger hs hm ha).2 t x
  have n2 := bd (ω := fun k => sym a k / (2 * m))
  have n3 := bd (ω := fun k => nsq k / (2 * m))
  revert n1 n2 n3
  generalize packet (fun k => sym a k / (2 * m)) (fun k => φ k + χ k) t x = A
  generalize packet (fun k => nsq k / (2 * m)) (fun k => φ k + χ k) t x = B
  generalize (∫ k, ‖φ k + χ k‖) = C
  generalize (∫ k, nsq k ^ 2 * ‖φ k + χ k‖) = D
  intro n1 n2 n3
  have e : ‖A‖ ^ 2 - ‖B‖ ^ 2 = (‖A‖ - ‖B‖) * (‖A‖ + ‖B‖) := by ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖A‖ + ‖B‖)]
  calc _ ≤ (|t| * a ^ 2 / (16 * m) * D) * (C + C) := mul_le_mul ((abs_norm_sub_norm_le _ _).trans n1) (add_le_add n2 n3) (by positivity) ((norm_nonneg _).trans n1)
    _ = _ := by field_simp; ring

/-! ## 5. Universes -/

/-- **Superposed universes do not interfere** as `ħ → 0`: the tree's `RH.UniverseMix.superposition`, here beside the slit. The fields of each universe are the record. -/
theorem universes_do_not : type_of% @RH.UniverseMix.superposition := @RH.UniverseMix.superposition

end RH.SchrodingerJoin

#print axioms RH.SchrodingerJoin.all_paths
#print axioms RH.SchrodingerJoin.fringes
#print axioms RH.SchrodingerJoin.seen
#print axioms RH.SchrodingerJoin.no_fringes
#print axioms RH.SchrodingerJoin.visibility
#print axioms RH.SchrodingerJoin.pattern_follows
#print axioms RH.SchrodingerJoin.universes_do_not
