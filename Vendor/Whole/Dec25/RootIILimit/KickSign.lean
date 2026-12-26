import Vendor.Whole.Dec25.RootIILimit.SeedGap
import Vendor.Whole.Dec25.RootIILimit.SpeedForm
import Vendor.Whole.Dec25.RootIILimit.SpeedGowdy
import Vendor.Whole.Dec25.RootIILimit.SplitStatement

/-!
# The two signs of a kick cost the lowest state the same; the three sizes of a kick; an insertion of the split statement adds no classical energy to states whose classical energy is bounded

A kick is the multiplication of a state by the phase `e^{iΦ}`, `Φ` a smeared field (`phaseU (smear …)`). `enN` is the energy above the lowest one, the heat is `|rate| · enN`. For the Gowdy
couplings `gRen Z ħ`, `cCl ħ` the rate is `ħZ (n + 1)/(2L)` at every time (`gRen_rate`), and `ħZ` plays the part of Planck's constant, so `ħZ · heat` is read as a classical energy.
Below `K = C² L b²`, `C` the slope of the observable (`Slope C`), `b` a bound of the test function.

**1. The two signs** (`conjV_phase`, `energy_sign`, `vac_real`, `enN_sign`, `enN_kick_sign`, `enN_kick_le`, `enN_kick_bound`). Complex conjugation turns `e^{iΦ} w` into `e^{−iΦ} w` for a real `w` and does
not raise the energy (`conj_energy`); used twice it gives equality. The lowest state is real up to a constant (`ground_unique`). So on it both signs have the same energy, at every coupling, and the bound
of `insertion_energy`, which is about the mean of the two signs, holds for each sign: `(n + 1) · enN ≤ 2 C² L² b²`. Before, one sign had twice that.
The symmetry is not special to the table: the argument is good for any real vector of the form domain and any operator "kinetic term plus multiplication by a real function"; it is stated here for `formM`.
It can fail for a state that is not a constant times a real one. `sign_only_real` is the form of this that is proved: on `e^{−iΦ} vac` the signs can cost the same only if `e^{−2iΦ} vac` is a multiple of `vac` (that this does not happen for a
`Φ` that is not constant is clear on paper and is not a theorem here). So nothing of section 1 applies to evolved states.
* `insertion_near_line_two`: `insertion_near_line` (`SeedGap.lean`) with the constant `2` in place of `4`.

**2. The three sizes** (`kick_heat_at`, `kick_heat_le`, `kick_heat_one`, `kick_heat_root`, `kick_heat_classical`). The lowest state kicked by `t • h`, at the time of the kick, has heat at most `ħZ · t² · K`:
`ħZ · K` for `t = 1`, `K` for `t = 1/√(ħZ)`, `K/(ħZ)` for `t = 1/(ħZ)`. Stated for the made state `act … [(0, v, t • h)]` at the time `0`, as in `UniformEnergyUpTo`; `kick_heat_at` is the same for the lowest state of
any time. The three sizes are arithmetic from the first.
**These are upper bounds. No lower bound on the energy of a kick is proved**, so "of the size" is not claimed. **The kick `t = 1/(ħZ)` is outside what `RenSplit` permits** (slopes at most `C/√(ħZ)`; a remark on paper for an observable of nonzero slope where `ħZ → 0`, not a theorem here), so it is not a
made state of the split statement.

**3. Any state** (`classical_energy_change`, `classical_energy_step`, `added_term`). For any state of norm at most `1`, any time and any `k ≥ 1`, an insertion of size `t` takes `x = ħZ · heat` to at most
`(1 + 1/k) x + (k + 1)(ħZ t)² K`, and changes it by at most `x/k + (k + 1)(ħZ t)² K` in either direction. The added term tends to `0` with `ħZ` for `t = 1` and for `t = 1/√(ħZ)`; for `t = 1/(ħZ)` it is `(k + 1) K`. This does
not use section 1. It is `en_change` (`SpeedForm.lean`) in the units of the Gowdy couplings.

**4. Along the lattices** (`classical_energy_same`, **`split_insertion_free`**). For data with `RenSplit`, at each `ħ > 0`, for each field number, even or odd, and any states of norm at most `1` with `ħZ · heat` bounded, at any times: the
difference of `ħZ · heat` after and before the insertion tends to `0` as `n → ∞`. The boundedness is a hypothesis; the tree does not know it for the evolved states (`split_heat_square` bounds the heat only by `(n + 1)²`). Without it `classical_energy_step` still
bounds `ħZ · heat` after the insertion by `(1 + 1/k)` times its value before plus the added term `(k + 1)(ħZ t)² K`.

**What this does not say.** It holds at the moment of the insertion and says nothing about what the evolution with a moving coupling does afterwards, to the state or to the difference. The floor (`core_heat_floor`, `split_heat_along`, `split_heat_floor`) is about
any admissible bound of the heat of all made states and is conditional on limit fields nobody has; with section 4 it leaves the evolution between the insertions as the only place where such a classical energy could come
from, which is a reading and not a theorem. No input of Root II is discharged, and nothing here proves or refutes `RootIISplit`.

Used by name: `conjV_ae`, `conj_energy` (`ManyPoints/Modulus.lean`), `ground_unique` (`GroundState.lean`), `isGround_vac` (`Vacuum.lean`), `norm_vac` (`ManyPoints/Lattice.lean`), `phaseOp_ae`, `smear_apply` (`Lattice.lean`), `embN_injective` (`Geometry.lean`),
`phaseU` (`Root/Circle.lean`), `gRen_rate` (`Root/LatticeFlow.lean`), `IsLatticeFlow` (`Root/Wave.lean`), `gRen_data`, `latSys` (`FlowUnique.lean`), `insertion_energy`, `enN_eq`, `enN_nonneg`, `enN_vac`, `en_latSys` (`TimesEnergy.lean`), `test_bound`
(`TimesPhase.lean`), `gap_le_enN`, `gapN_pos` (`SeedGap.lean`), `en_change` (`SpeedForm.lean`), `phase_form_eq` (`WindowVelocity.lean`), `act` (`Words.lean`), `vac0` (`Existence.lean`), `RenSplit` (`SplitStatement.lean`).
New: the statements above. `smear_smul` was inside a proof of `SplitTied.lean`; `smear_scale` (`BilliardClassical.lean`) is the same fact for a scaled observable.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal ComplexConjugate

/-! ## 1. The two signs on a real vector -/

section sign

variable {N : ℕ}

/-- **Conjugation turns `e^{is} w` into `e^{−is} w`** when `w` is real. -/
theorem conjV_phase (s : C(Fin N → ℍ, ℝ)) {w : HN N} (hw : conjV w = w) : conjV (phaseOp s w) = phaseOp (-s) w := by
  refine Lp.ext ?_
  have h0 := conjV_ae w
  rw [hw] at h0
  filter_upwards [conjV_ae (phaseOp s w), phaseOp_ae s w, phaseOp_ae (-s) w, h0] with z a b c d
  rw [a, b, c, map_mul, ← d, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ContinuousMap.neg_apply]
  push_cast
  rw [neg_mul, mul_neg]

/-- **A real vector of the form domain has the same energy form under `e^{is}` and `e^{−is}`**, at every coupling. -/
theorem energy_sign {κ : Type*} (T : WaveSystem κ) (ε : ℝ) (s : C(Fin N → ℍ, ℝ)) {u v v' : QN N} (hu : conjV (embN N u) = embN N u)
    (hv : embN N v = phaseOp s (embN N u)) (hv' : embN N v' = phaseOp (-s) (embN N u)) :
    (⟪v, formM N ε v⟫_ℂ).re = (⟪v', formM N ε v'⟫_ℂ).re := by
  have one : ∀ (r : C(Fin N → ℍ, ℝ)) (a b : QN N), embN N a = phaseOp r (embN N u) → embN N b = phaseOp (-r) (embN N u) →
      (⟪b, formM N ε b⟫_ℂ).re ≤ (⟪a, formM N ε a⟫_ℂ).re := fun r a b ha hb => by
    obtain ⟨c, h1, h2⟩ := conj_energy T ε a
    obtain rfl : c = b := embN_injective (by rw [h1, ha, conjV_phase r hu, hb])
    exact h2
  exact le_antisymm (one (-s) v' v hv' (by rw [neg_neg]; exact hv)) (one s v v' hv hv')

/-- **The lowest state is real up to a constant of modulus `1`.** -/
theorem vac_real {κ : Type*} (T : WaveSystem κ) (N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (c : ℂ) (w : HN N), ‖c‖ = 1 ∧ conjV w = w ∧ vac T N hε = c • w := by
  obtain ⟨w, -, h1, h2, -, h3⟩ := ground_unique (N := N) T hε
  obtain ⟨c, hc⟩ := h3 _ (isGround_vac T N hε)
  have nc : ‖c‖ = 1 := by have := norm_vac T N hε; rw [hc, norm_smul, h1, mul_one] at this; exact this
  refine ⟨c, w, nc, Lp.ext ?_, hc⟩
  filter_upwards [conjV_ae w, h2] with z a b
  rw [a, b, Complex.conj_ofReal]

end sign

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ} (n : ℕ)

/-- **The two signs of a phase cost the same, on any vector of the form domain that is real up to a constant of modulus `1`.** -/
theorem enN_sign (ε : ℝ) (s : C(Fin (n + 1) → ℍ, ℝ)) {c : ℂ} {w : HN (n + 1)} {q p p' : QN (n + 1)} (hc : ‖c‖ = 1) (hw : conjV w = w)
    (hq : embN (n + 1) q = c • w) (hp : embN (n + 1) p = phaseU s (embN (n + 1) q)) (hp' : embN (n + 1) p' = (phaseU s).symm (embN (n + 1) q)) :
    enN T n ε p = enN T n ε p' := by
  have hc0 : c ≠ 0 := fun h => by rw [h, norm_zero] at hc; exact zero_ne_one hc
  have hi : ‖c⁻¹‖ = 1 := by rw [norm_inv, hc, inv_one]
  have hu : embN (n + 1) (c⁻¹ • q) = w := by rw [map_smul, hq, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have k := energy_sign T ε s (u := c⁻¹ • q) (v := c⁻¹ • p) (v' := c⁻¹ • p') (by rw [hu, hw])
    (by rw [map_smul, map_smul, map_smul, hp]; rfl) (by rw [map_smul, map_smul, map_smul, hp']; rfl)
  rw [phase_form_eq (formM (n + 1) ε) hi p, phase_form_eq (formM (n + 1) ε) hi p'] at k
  have e1 : ‖embN (n + 1) p‖ = ‖embN (n + 1) q‖ := by rw [hp, LinearIsometryEquiv.norm_map]
  have e2 : ‖embN (n + 1) p'‖ = ‖embN (n + 1) q‖ := by rw [hp', LinearIsometryEquiv.norm_map]
  rw [enN_eq, enN_eq, k, e1, e2]

/-- **The two signs of a kick cost the lowest state the same.** -/
theorem enN_kick_sign {ε : ℝ} (hε : 0 ≤ ε) (s : C(Fin (n + 1) → ℍ, ℝ)) {q p p' : QN (n + 1)} (hq : embN (n + 1) q = vac T (n + 1) hε)
    (hp : embN (n + 1) p = phaseU s (embN (n + 1) q)) (hp' : embN (n + 1) p' = (phaseU s).symm (embN (n + 1) q)) :
    enN T n ε p = enN T n ε p' := by
  obtain ⟨c, w, hc, hw, e⟩ := vac_real T (n + 1) hε
  exact enN_sign T n ε s hc hw (hq.trans e) hp hp'

/-- **Each sign costs the lowest state at most `γ`**, where `γ` bounds the mean of the two signs. -/
theorem enN_kick_le {ε γ : ℝ} (hε : 0 ≤ ε) (s : C(Fin (n + 1) → ℍ, ℝ)) {m m' : QN (n + 1) →L[ℂ] QN (n + 1)}
    (hm : ∀ u, embN (n + 1) (m u) = phaseU s (embN (n + 1) u)) (hm' : ∀ u, embN (n + 1) (m' u) = (phaseU s).symm (embN (n + 1) u))
    (hW : ∀ u, enN T n ε (m u) + enN T n ε (m' u) ≤ 2 * enN T n ε u + 2 * γ * ‖embN (n + 1) u‖ ^ 2) {q : QN (n + 1)}
    (hq : embN (n + 1) q = vac T (n + 1) hε) : enN T n ε (m q) ≤ γ := by
  obtain ⟨q₀, h1, h2⟩ := enN_vac T n hε
  obtain rfl : q₀ = q := embN_injective (h1.trans hq.symm)
  have k1 := hW q₀
  rw [h2, h1, norm_vac] at k1
  have k2 := enN_kick_sign T n hε s hq (hm q₀) (hm' q₀)
  linarith

/-- The same for an insertion of slope `C`, with the bound written out: `(n + 1) · enN ≤ 2 C² L² b²`, for each sign, at every coupling. -/
theorem enN_kick_bound {B : ℕ → ℕ → Obs} {C b : ℝ} {v : ℕ} (hB : Slope C (B n v)) (h : Test L) (hb : ∀ x, |h.1 x| ≤ b) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ p p' : QN (n + 1), embN (n + 1) p = phaseU (smear L B n v h) (vac T (n + 1) hε) ∧
      embN (n + 1) p' = (phaseU (smear L B n v h)).symm (vac T (n + 1) hε) ∧ enN T n ε p = enN T n ε p' ∧
      ((n : ℝ) + 1) * enN T n ε p ≤ 2 * C ^ 2 * (L ^ 2 * b ^ 2) := by
  obtain ⟨m, m', γ, -, h1, hm, hm', hW⟩ := insertion_energy T hB h hb
  obtain ⟨q, hq, -⟩ := enN_vac T n hε
  exact ⟨m q, m' q, by rw [hm, hq], by rw [hm', hq], enN_kick_sign T n hε _ hq (hm q) (hm' q),
    (mul_le_mul_of_nonneg_left (enN_kick_le T n hε _ hm hm' (hW ε) hq) (by positivity)).trans h1⟩

/-- **On a state that is not real the two signs need not cost the same.** Take `q` over `e^{−is} vac`: the sign `+` gives back the lowest state. If the sign `−` costs the same, then
`e^{−2is} vac` is a multiple of `vac`. -/
theorem sign_only_real {ε : ℝ} (hε : 0 ≤ ε) (s : C(Fin (n + 1) → ℍ, ℝ)) {q p p' : QN (n + 1)} (hq : embN (n + 1) q = (phaseU s).symm (vac T (n + 1) hε))
    (hp : embN (n + 1) p = phaseU s (embN (n + 1) q)) (hp' : embN (n + 1) p' = (phaseU s).symm (embN (n + 1) q)) (he : enN T n ε p = enN T n ε p') :
    ∃ c : ℂ, (phaseU s).symm ((phaseU s).symm (vac T (n + 1) hε)) = c • vac T (n + 1) hε := by
  obtain ⟨q₀, h1, h2⟩ := enN_vac T n hε
  obtain rfl : q₀ = p := embN_injective (by rw [h1, hp, hq, LinearIsometryEquiv.apply_symm_apply])
  have k := gap_le_enN T n hε p'
  rw [← he, h2] at k
  have k1 := gapN_pos T n hε
  have k2 : ‖embN (n + 1) p' - ⟪vac T (n + 1) hε, embN (n + 1) p'⟫_ℂ • vac T (n + 1) hε‖ ^ 2 ≤ 0 := by
    by_contra hc
    push Not at hc
    exact absurd k (not_le.2 (mul_pos k1 hc))
  have k3 := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm k2 (sq_nonneg _))))
  exact ⟨_, by rw [← hq, ← hp']; exact k3⟩

/-- **`insertion_near_line` with the constant `2` in place of `4`.** -/
theorem insertion_near_line_two {B : ℕ → ℕ → Obs} {C b : ℝ} {v : ℕ} (hB : Slope C (B n v)) (h : Test L) (hb : ∀ x, |h.1 x| ≤ b) {ε : ℝ} (hε : 0 ≤ ε) :
    ((n : ℝ) + 1) * gapN T n ε * ‖phaseU (smear L B n v h) (vac T (n + 1) hε) -
      ⟪vac T (n + 1) hε, phaseU (smear L B n v h) (vac T (n + 1) hε)⟫_ℂ • vac T (n + 1) hε‖ ^ 2 ≤ 2 * C ^ 2 * (L ^ 2 * b ^ 2) := by
  obtain ⟨p, -, h1, -, -, h2⟩ := enN_kick_bound T n hB h hb hε
  have k := gap_le_enN T n hε p
  rw [h1] at k
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left k (by positivity)).trans h2

/-! ## 2. The size of a kick -/

theorem smear_smul (A : ℕ → ℕ → Obs) (v : ℕ) (t : ℝ) (h : Test L) : smear L A n v (t • h) = t • smear L A n v h := by
  ext z
  rw [ContinuousMap.smul_apply, smear_apply, smear_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (t • h).1 (i * (L / (n + 1))) = t * h.1 (i * (L / (n + 1))) from rfl]
  ring

theorem test_smul_bound {h : Test L} {b : ℝ} (hb : ∀ x, |h.1 x| ≤ b) (t x : ℝ) : |(t • h).1 x| ≤ |t| * b := by
  rw [show (t • h).1 x = t * h.1 x from rfl, abs_mul]
  exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg t)

/-- One insertion at the time `0`, seen at the time `0`, is the phase itself. -/
theorem act_single_zero {A : ℝ → ℕ → ℕ → Obs} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : V 0 0 = 1) (x : HN (n + 1)) (v : ℕ) (h : Test L) :
    V 0 0 (act n A V x [((0 : ℝ), v, h)]) = phaseU (smear L (A 0) n v h) x := by
  show V 0 0 (V 0 0 (phaseU (smear L (A 0) n v h) (V 0 0 x))) = _
  rw [hV]
  rfl

section gowdy

variable {Z : ℝ → ℕ → ℝ} {ħ : ℝ} {A : ℕ → ℕ → Obs} {C b : ℝ} {v : ℕ}

/-- The heat of the lowest state of the time `τ`, kicked by `t • h` at that time. -/
theorem kick_heat_at (hn : 0 < ħ * Z ħ n) (hL : 0 < L) (hB : Slope C (A n v)) (h : Test L) (hb : ∀ x, |h.1 x| ≤ b) (t τ : ℝ) :
    ∃ q : QN (n + 1), embN (n + 1) q = phaseU (smear L A n v (t • h)) (vac T (n + 1) (eps_nonneg (gRen Z ħ) n τ)) ∧
      |rate L (gRen Z ħ) (cCl ħ) n τ| * enN T n (eps (gRen Z ħ) n τ) q ≤ ħ * Z ħ n * t ^ 2 * (C ^ 2 * L * b ^ 2) := by
  obtain ⟨p, -, h1, -, -, h2⟩ := enN_kick_bound T n hB (t • h) (test_smul_bound hb t) (eps_nonneg (gRen Z ħ) n τ)
  refine ⟨p, h1, ?_⟩
  rw [mul_pow, sq_abs] at h2
  rw [gRen_rate n hn hL, abs_of_nonneg (by positivity)]
  have e : ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) * enN T n (eps (gRen Z ħ) n τ) p =
      ħ * Z ħ n / (2 * L) * (((n : ℝ) + 1) * enN T n (eps (gRen Z ħ) n τ) p) := by ring
  rw [e]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  field_simp

variable {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}

/-- **The heat of the made state `[(0, v, t • h)]` at the time `0` is at most `ħZ · t² · C² L b²`.** -/
theorem kick_heat_le (hn : 0 < ħ * Z ħ n) (hL : 0 < L) (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V) (hB : Slope C (A n v)) (h : Test L)
    (hb : ∀ x, |h.1 x| ≤ b) (t : ℝ) :
    ∃ q : QN (n + 1), embN (n + 1) q = V 0 0 (act n (fun _ => A) V (vac0 T (gRen Z ħ) n ()) [((0 : ℝ), v, t • h)]) ∧
      |rate L (gRen Z ħ) (cCl ħ) n 0| * enN T n (eps (gRen Z ħ) n 0) q ≤ ħ * Z ħ n * t ^ 2 * (C ^ 2 * L * b ^ 2) := by
  obtain ⟨q, h1, h2⟩ := kick_heat_at T n hn hL hB h hb t 0
  exact ⟨q, by rw [act_single_zero n (hV.refl 0)]; exact h1, h2⟩

/-- **The size `t = 1`: heat at most `ħZ · K`**, `K = C² L b²`. -/
theorem kick_heat_one (hn : 0 < ħ * Z ħ n) (hL : 0 < L) (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V) (hB : Slope C (A n v)) (h : Test L)
    (hb : ∀ x, |h.1 x| ≤ b) :
    ∃ q : QN (n + 1), embN (n + 1) q = V 0 0 (act n (fun _ => A) V (vac0 T (gRen Z ħ) n ()) [((0 : ℝ), v, h)]) ∧
      |rate L (gRen Z ħ) (cCl ħ) n 0| * enN T n (eps (gRen Z ħ) n 0) q ≤ ħ * Z ħ n * (C ^ 2 * L * b ^ 2) := by
  have k := kick_heat_le T n hn hL hV hB h hb 1
  rwa [one_smul, one_pow, mul_one] at k

/-- **The size `t = 1/√(ħZ)`: heat at most `K`.** -/
theorem kick_heat_root (hn : 0 < ħ * Z ħ n) (hL : 0 < L) (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V) (hB : Slope C (A n v)) (h : Test L)
    (hb : ∀ x, |h.1 x| ≤ b) :
    ∃ q : QN (n + 1), embN (n + 1) q = V 0 0 (act n (fun _ => A) V (vac0 T (gRen Z ħ) n ()) [((0 : ℝ), v, (1 / √(ħ * Z ħ n)) • h)]) ∧
      |rate L (gRen Z ħ) (cCl ħ) n 0| * enN T n (eps (gRen Z ħ) n 0) q ≤ C ^ 2 * L * b ^ 2 := by
  have k := kick_heat_le T n hn hL hV hB h hb (1 / √(ħ * Z ħ n))
  rwa [div_pow, one_pow, Real.sq_sqrt hn.le, mul_one_div_cancel hn.ne', one_mul] at k

/-- **The size `t = 1/(ħZ)`: heat at most `K/(ħZ)`.** This kick is outside what `RenSplit` permits. -/
theorem kick_heat_classical (hn : 0 < ħ * Z ħ n) (hL : 0 < L) (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V) (hB : Slope C (A n v)) (h : Test L)
    (hb : ∀ x, |h.1 x| ≤ b) :
    ∃ q : QN (n + 1), embN (n + 1) q = V 0 0 (act n (fun _ => A) V (vac0 T (gRen Z ħ) n ()) [((0 : ℝ), v, (1 / (ħ * Z ħ n)) • h)]) ∧
      |rate L (gRen Z ħ) (cCl ħ) n 0| * enN T n (eps (gRen Z ħ) n 0) q ≤ C ^ 2 * L * b ^ 2 / (ħ * Z ħ n) := by
  obtain ⟨q, h1, h2⟩ := kick_heat_le T n hn hL hV hB h hb (1 / (ħ * Z ħ n))
  refine ⟨q, h1, h2.trans (le_of_eq ?_)⟩
  have := hn.ne'
  generalize ħ * Z ħ n = z at *
  field_simp

/-! ## 3. Any state -/

/-- **An insertion changes the classical energy `ħZ · heat` of any state of norm at most `1` little, in both directions**, at every time and for every `k ≥ 1`. -/
theorem classical_energy_change (hn : 0 < ħ * Z ħ n) (hL : 0 < L) (hB : Slope C (A n v)) (h : Test L) (hb : ∀ x, |h.1 x| ≤ b) (t τ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {q : QN (n + 1)} (hq : ‖embN (n + 1) q‖ ≤ 1) :
    ∃ p : QN (n + 1), embN (n + 1) p = phaseU (smear L A n v (t • h)) (embN (n + 1) q) ∧
      |ħ * Z ħ n * (|rate L (gRen Z ħ) (cCl ħ) n τ| * enN T n (eps (gRen Z ħ) n τ) p) -
          ħ * Z ħ n * (|rate L (gRen Z ħ) (cCl ħ) n τ| * enN T n (eps (gRen Z ħ) n τ) q)| ≤
        ħ * Z ħ n * (|rate L (gRen Z ħ) (cCl ħ) n τ| * enN T n (eps (gRen Z ħ) n τ) q) / k +
          ((k : ℝ) + 1) * (ħ * Z ħ n * t) ^ 2 * (C ^ 2 * L * b ^ 2) := by
  obtain ⟨m, m', γ, hγ0, hγ, hm, hm', hW⟩ := insertion_energy T hB (t • h) (test_smul_bound hb t)
  obtain ⟨d1, d2, d3⟩ := gRen_data n hn hL
  set Y := latSys T L (gRen Z ħ) (cCl ħ) n d1 d2 d3 with hY
  have k1 := en_change Y (t := τ) hm hm' hγ0 (fun q => by rw [en_latSys]; exact enN_nonneg T n (eps_nonneg _ n τ) q)
    (fun q => by rw [en_latSys, en_latSys, en_latSys]; exact hW _ q) hk q
  rw [en_latSys, en_latSys] at k1
  refine ⟨m q, hm q, ?_⟩
  have nq : ‖Y.j.emb q‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hq
  rw [mul_pow, sq_abs] at hγ
  rw [gRen_rate n hn hL, abs_of_nonneg (show 0 ≤ ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) by positivity)]
  set z := ħ * Z ħ n with hz
  set E := enN T n (eps (gRen Z ħ) n τ) q
  set E' := enN T n (eps (gRen Z ħ) n τ) (m q)
  have k0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  have k2 : γ * (k + 1) * ‖Y.j.emb q‖ ^ 2 ≤ γ * (k + 1) := mul_le_of_le_one_right (by positivity) nq
  have hr : 0 ≤ z * (z * ((n : ℝ) + 1) / (2 * L)) := by positivity
  have e1 : z * (z * ((n : ℝ) + 1) / (2 * L) * E') - z * (z * ((n : ℝ) + 1) / (2 * L) * E) = z * (z * ((n : ℝ) + 1) / (2 * L)) * (E' - E) := by ring
  rw [e1, abs_mul, abs_of_nonneg hr, abs_sub_comm]
  have k3 : z ^ 2 / (2 * L) * ((k : ℝ) + 1) * (((n : ℝ) + 1) * γ) ≤ z ^ 2 / (2 * L) * ((k : ℝ) + 1) * (2 * C ^ 2 * (L ^ 2 * (t ^ 2 * b ^ 2))) :=
    mul_le_mul_of_nonneg_left hγ (by positivity)
  have e2 : z ^ 2 / (2 * L) * ((k : ℝ) + 1) * (2 * C ^ 2 * (L ^ 2 * (t ^ 2 * b ^ 2))) = ((k : ℝ) + 1) * (z * t) ^ 2 * (C ^ 2 * L * b ^ 2) := by
    field_simp
  calc z * (z * ((n : ℝ) + 1) / (2 * L)) * |E - E'| ≤ z * (z * ((n : ℝ) + 1) / (2 * L)) * (E / k + γ * (k + 1)) :=
        mul_le_mul_of_nonneg_left (k1.trans (by linarith)) hr
    _ = z * (z * ((n : ℝ) + 1) / (2 * L) * E) / k + z ^ 2 / (2 * L) * ((k : ℝ) + 1) * (((n : ℝ) + 1) * γ) := by ring
    _ ≤ _ := by rw [← e2]; linarith

/-- **One insertion of size `t`, on any state of norm at most `1`, at any time**: `ħZ·heat` goes from `x` to at most `(1 + 1/k) x + (k + 1)(ħZ t)² K`, `K = C² L b²`, for every `k ≥ 1`. At `k = 1` this is `insertion_energy` with one sign dropped; what `en_change` adds is the factor `1 + 1/k` for `k > 1` and the bound from below
(`classical_energy_change`). -/
theorem classical_energy_step (hn : 0 < ħ * Z ħ n) (hL : 0 < L) (hB : Slope C (A n v)) (h : Test L) (hb : ∀ x, |h.1 x| ≤ b) (t τ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {q : QN (n + 1)} (hq : ‖embN (n + 1) q‖ ≤ 1) :
    ∃ p : QN (n + 1), embN (n + 1) p = phaseU (smear L A n v (t • h)) (embN (n + 1) q) ∧
      ħ * Z ħ n * (|rate L (gRen Z ħ) (cCl ħ) n τ| * enN T n (eps (gRen Z ħ) n τ) p) ≤
        (1 + 1 / (k : ℝ)) * (ħ * Z ħ n * (|rate L (gRen Z ħ) (cCl ħ) n τ| * enN T n (eps (gRen Z ħ) n τ) q)) +
          ((k : ℝ) + 1) * (ħ * Z ħ n * t) ^ 2 * (C ^ 2 * L * b ^ 2) := by
  obtain ⟨p, h1, h2⟩ := classical_energy_change T n hn hL hB h hb t τ hk hq
  refine ⟨p, h1, ?_⟩
  have h3 := (abs_le.1 h2).2
  rw [add_mul, one_mul, one_div_mul_eq_div]
  linarith

end gowdy

/-- **The added term at the three sizes**, `z` for `ħZ`: it tends to `0` with `z` for `t = 1` and for `t = 1/√z`; for `t = 1/z` it is the constant `(k + 1) K`. -/
theorem added_term (k K : ℝ) : Tendsto (fun z : ℝ => (k + 1) * (z * 1) ^ 2 * K) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun z : ℝ => (k + 1) * (z * (1 / √z)) ^ 2 * K) (𝓝[>] 0) (𝓝 0) ∧ ∀ z : ℝ, 0 < z → (k + 1) * (z * (1 / z)) ^ 2 * K = (k + 1) * K := by
  refine ⟨?_, ?_, fun z hz => by rw [mul_one_div_cancel hz.ne']; ring⟩
  · have h : Continuous fun z : ℝ => (k + 1) * (z * 1) ^ 2 * K := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  · have h : Continuous fun z : ℝ => (k + 1) * z * K := by fun_prop
    have h1 : Tendsto (fun z : ℝ => (k + 1) * z * K) (𝓝[>] 0) (𝓝 0) := by simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : (0 : ℝ) < z := hz
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hz0.le]
    field_simp

/-! ## 4. Along the lattices -/

/-- **An insertion whose slope `S` and size `t` satisfy `ħZ (S t)² ≤ D` leaves the classical energy of any state unchanged in the limit `ħZ → 0`**, if that energy is bounded along the
sequence. The states `q j`, the times `τ j` and the numbers of points `r j` are arbitrary. -/
theorem classical_energy_same {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hn : ∀ n, 0 < ħ * Z ħ n) (hL : 0 < L) {A : ℕ → ℕ → Obs} {v : ℕ} {r : ℕ → ℕ} {S t : ℕ → ℝ} {D M : ℝ}
    (hB : ∀ j, Slope (S j) (A (r j) v)) (hD : ∀ j, ħ * Z ħ (r j) * (S j * t j) ^ 2 ≤ D) (h : Test L) (h0 : Tendsto (fun j => ħ * Z ħ (r j)) atTop (𝓝 0))
    {τ : ℕ → ℝ} {q p : ∀ j, QN (r j + 1)} (hq : ∀ j, ‖embN (r j + 1) (q j)‖ ≤ 1) (hp : ∀ j, embN (r j + 1) (p j) = phaseU (smear L A (r j) v (t j • h)) (embN (r j + 1) (q j)))
    (hM : ∀ j, ħ * Z ħ (r j) * (|rate L (gRen Z ħ) (cCl ħ) (r j) (τ j)| * enN T (r j) (eps (gRen Z ħ) (r j) (τ j)) (q j)) ≤ M) :
    Tendsto (fun j => ħ * Z ħ (r j) * (|rate L (gRen Z ħ) (cCl ħ) (r j) (τ j)| * enN T (r j) (eps (gRen Z ħ) (r j) (τ j)) (p j)) -
      ħ * Z ħ (r j) * (|rate L (gRen Z ħ) (cCl ħ) (r j) (τ j)| * enN T (r j) (eps (gRen Z ħ) (r j) (τ j)) (q j))) atTop (𝓝 0) := by
  obtain ⟨b, hb0, hb⟩ := test_bound hL h
  rw [Metric.tendsto_atTop']
  intro η hη
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (2 * |M| / η))
  have hk1 : (1 : ℝ) < k := (le_max_left _ _).trans_lt hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hkM : |M| / k < η / 2 := by
    have := (le_max_right _ _).trans_lt hk
    rw [div_lt_iff₀ hη] at this
    rw [div_lt_iff₀ hk0]
    linarith
  have h1 : Tendsto (fun j => ((k : ℝ) + 1) * (ħ * Z ħ (r j)) * (|D| * L * b ^ 2)) atTop (𝓝 0) := by
    simpa using (h0.const_mul ((k : ℝ) + 1)).mul_const (|D| * L * b ^ 2)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (h1.eventually_lt_const (half_pos hη))
  refine ⟨J, fun j hj => ?_⟩
  obtain ⟨p', e1, e2⟩ := classical_energy_change T (r j) (hn _) hL (hB j) h hb (t j) (τ j) (k := k) (by exact_mod_cast hk1.le) (hq j)
  obtain rfl : p' = p j := embN_injective (e1.trans (hp j).symm)
  rw [Real.dist_eq, sub_zero]
  refine e2.trans_lt ?_
  have h2 := div_le_div_of_nonneg_right ((hM j).trans (le_abs_self M)) hk0.le
  have h3 : ((k : ℝ) + 1) * (ħ * Z ħ (r j) * t j) ^ 2 * (S j ^ 2 * L * b ^ 2) ≤ ((k : ℝ) + 1) * (ħ * Z ħ (r j)) * (|D| * L * b ^ 2) := by
    have h4 := mul_le_mul_of_nonneg_left ((hD j).trans (le_abs_self D)) (show 0 ≤ ((k : ℝ) + 1) * (ħ * Z ħ (r j)) * (L * b ^ 2) by have := hn (r j); positivity)
    linarith
  linarith [hJ j hj.le]

/-- **An insertion that `RenSplit` permits, even or odd, adds no classical energy, in the limit of many points, to states whose classical energy is bounded**, at every `ħ > 0`: for any times `τ n` and any states `q n` of norm at
most `1` with `ħZ·heat` bounded, the difference of `ħZ·heat` before and after tends to `0`. It is about the moment of the insertion. -/
theorem split_insertion_free {Z : ℝ → ℕ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {f : ℕ → Obs} (hR : RenSplit Z A f) {ħ : ℝ} (hħ : 0 < ħ) (hL : 0 < L) (v : ℕ) (h : Test L)
    {τ : ℕ → ℝ} {q p : ∀ n, QN (n + 1)} {M : ℝ} (hq : ∀ n, ‖embN (n + 1) (q n)‖ ≤ 1) (hp : ∀ n, embN (n + 1) (p n) = phaseU (smear L (A ħ) n v h) (embN (n + 1) (q n)))
    (hM : ∀ n, ħ * Z ħ n * (|rate L (gRen Z ħ) (cCl ħ) n (τ n)| * enN T n (eps (gRen Z ħ) n (τ n)) (q n)) ≤ M) :
    Tendsto (fun n => ħ * Z ħ n * (|rate L (gRen Z ħ) (cCl ħ) n (τ n)| * enN T n (eps (gRen Z ħ) n (τ n)) (p n)) -
      ħ * Z ħ n * (|rate L (gRen Z ħ) (cCl ħ) n (τ n)| * enN T n (eps (gRen Z ħ) n (τ n)) (q n))) atTop (𝓝 0) := by
  have hn : ∀ n, 0 < ħ * Z ħ n := fun n => mul_pos hħ (hR.ren.Z_pos ħ hħ n)
  have h0 : Tendsto (fun n => ħ * Z ħ n) atTop (𝓝 0) := by simpa using ((hR.window ħ hħ).1).const_mul ħ
  have hp' : ∀ n, embN (n + 1) (p n) = phaseU (smear L (A ħ) n v ((1 : ℝ) • h)) (embN (n + 1) (q n)) := fun n => by rw [one_smul]; exact hp n
  rcases Nat.even_or_odd' v with ⟨k, rfl | rfl⟩
  · obtain ⟨C, hC⟩ := hR.classical ħ hħ k
    obtain ⟨B, hB⟩ := h0.bddAbove_range
    refine classical_energy_same T (r := id) (S := fun _ => C) (t := fun _ => 1) (D := B * C ^ 2) hn hL hC (fun j => ?_) h h0 hq hp' hM
    rw [mul_one]
    exact mul_le_mul_of_nonneg_right (hB ⟨j, rfl⟩) (sq_nonneg _)
  · obtain ⟨C, hC⟩ := hR.unit ħ hħ k
    refine classical_energy_same T (r := id) (S := fun n => C / √(ħ * Z ħ n)) (t := fun _ => 1) (D := C ^ 2) hn hL hC (fun j => ?_) h h0 hq hp' hM
    show ħ * Z ħ j * (C / √(ħ * Z ħ j) * 1) ^ 2 ≤ C ^ 2
    rw [mul_one, div_pow, Real.sq_sqrt (hn j).le, mul_div_cancel₀ _ (hn j).ne']

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.conjV_phase
#print axioms RH.GravityLaw.RootIILimit.energy_sign
#print axioms RH.GravityLaw.RootIILimit.vac_real
#print axioms RH.GravityLaw.RootIILimit.enN_sign
#print axioms RH.GravityLaw.RootIILimit.enN_kick_sign
#print axioms RH.GravityLaw.RootIILimit.enN_kick_le
#print axioms RH.GravityLaw.RootIILimit.enN_kick_bound
#print axioms RH.GravityLaw.RootIILimit.sign_only_real
#print axioms RH.GravityLaw.RootIILimit.insertion_near_line_two
#print axioms RH.GravityLaw.RootIILimit.smear_smul
#print axioms RH.GravityLaw.RootIILimit.act_single_zero
#print axioms RH.GravityLaw.RootIILimit.kick_heat_at
#print axioms RH.GravityLaw.RootIILimit.kick_heat_le
#print axioms RH.GravityLaw.RootIILimit.kick_heat_one
#print axioms RH.GravityLaw.RootIILimit.kick_heat_root
#print axioms RH.GravityLaw.RootIILimit.kick_heat_classical
#print axioms RH.GravityLaw.RootIILimit.classical_energy_change
#print axioms RH.GravityLaw.RootIILimit.classical_energy_step
#print axioms RH.GravityLaw.RootIILimit.added_term
#print axioms RH.GravityLaw.RootIILimit.classical_energy_same
#print axioms RH.GravityLaw.RootIILimit.split_insertion_free
