import Vendor.Whole.Dec31.UnfoldedLimit.NoReturn
import Vendor.Whole.Dec30.EinsteinLimit.RateLimit
import Vendor.Whole.Dec31.UnfoldedOnly.StartEnergy
import Vendor.Whole.Dec24.GravityLaw.UnfoldedFlow

/-!
# Every Gowdy universe that no relabelling fixes is followed by the lattice relabelled together, whatever walls it crosses

Tom, 2026-12-31: "Go after it". Fifth file of Root II on the unfolded lattice; the first half of Root II there.

**In plain words.** Root II (`rootIIJoint`) says that the quantum lattice of tables follows every Gowdy solution of Einstein's vacuum equations whose points stay in one copy of the table. Gravity has one set of labels for all of space (`RH.LatticeWork.axes_fixed`), and the lattice with that symmetry has its points in the
half-plane. On it the condition is not needed: the universe may cross any walls. What is asked is that no relabelling but `1` leaves the whole universe as it is at any one time.

* `dataU_of`: the bounds of the data along a lattice wave map in a compact part of the half-plane.
* `FolU`: at every time some state within `η` of the exact one lives within `η` of the universe's samples, up to relabelling. **`fol_U`**: as soon as `ħ (n + 1)⁴⁸` is small, for every evolution of the lattice.
* `expect_U`: the fields in such a state, which no relabelling changes.
* `FollowsU`, `exists_follow`: where the energy falls along the evolutions (`Falls`, true of the evolution the tree constructs, `exists_falling_flow`), the states have bounded energy.
* `EverySolutionU`, **`everySolutionU`**: with `⌈ħ^(−1/49)⌉` points, for every family of evolutions: every periodic Gowdy metric that solves Einstein's vacuum equations after `T0` and that no relabelling fixes at any time of `[τ₀, τ₁]` is followed by unit states, in every smeared field at every time. **`unfolded_follows`**: such evolutions exist.

**What it teaches.** The walls of the table are marks of the labels, not of the universe. A lattice that forgets the labels of the whole of space, and not those of each point, passes through them.

**What it is not.** Metrics that at some time lie on one wall as a whole, the polarised ones (`P' = 0`) among them: there the packet cancels against its mirror image, by the sign rule of the states. Any statement at a fixed `ħ`. The second half of Root II, that what is followed solves the equations, is `UnfoldedOnly/Only.lean`, and both halves are `rootIIUnfolded` (`UnfoldedOnly/Joint.lean`).

Used by name: `follow_U`, `no_return` (this folder); `exists_lattice_stable`, `exists_riccati_bound`, `exists_rayPath_of_width`, `width_coeffs`, `rem3_le`, `exists_cutoff_poly`, `relE_small`, `small_conditions`, `modulus`, `tendsto_riemann`, `diagonal_nat`, `ptsN`, `tendsto_ptsN_small`, `isWave_of_vacuum` (`Dec30/EinsteinLimit`);
`exists_unfoldedGowdyFlow`, `latFieldU` (`UnfoldedFlow.lean`, `UnfoldedLattice.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.UnfoldedLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice
open RH.GravityLaw.EinsteinLimit hiding packet_ge err_rel ratio_le
open RH.GravityLaw.Gowdy (late)
open RH.GravityLaw.UnfoldedOnly (Falls kap en epl start_energy energy_later)

open scoped Topology InnerProductSpace ENNReal

/-! ## 1. The data of the packet -/

/-- **The bounds of the data of the packet along a lattice wave map**, at one time, in a compact part `K₁` of the half-plane. -/
theorem dataU_of {n : ℕ} {L C A₀ A₁ C₃ r r₁ m w₀ R h₀ : ℝ} (hL : 0 < L) (hh : 0 < h₀) (hC : 1 ≤ C) (hA₀ : 0 ≤ A₀) (hm : m = (n : ℝ) + 1) (hm1 : 1 ≤ m) (hA₁ : A₁ = 1 + A₀ + C * L / h₀ + 2 * (A₀ * C) + 4 * C)
    {K₁ : Set ℂ} (hK₁ : ∀ w ∈ K₁, h₀ ≤ w.im) (hA₀b : ∀ w ∈ K₁, ‖w‖ ≤ A₀) (hrem : ∀ (N : ℕ) (q : Fin N → ℂ), (∀ i, q i ∈ K₁) → ∀ ξ : Fin N → ℂ, ‖ξ‖ ≤ r₁ → |rem3 q ξ| ≤ C₃ * N * ‖ξ‖ ^ 3)
    (hr₁ : r ≤ r₁) {z : Fin (n + 1) → ℍ} {p q : Fin (n + 1) → ℝ} (hz : ∀ j, ∀ w : ℂ, ‖w - z j‖ ≤ r → w ∈ K₁) (hr0 : 0 ≤ r) (hvel : ∀ j, |p j| ≤ C ∧ |q j| ≤ C)
    {M : Matrix (Fin (n + 1) × Bool) (Fin (n + 1) × Bool) ℂ} (bM : ∀ i j, ‖M i j‖ ≤ 4 * C * m ^ 3)
    (posM : ∀ v : Fin (n + 1) × Bool → ℝ, ∑ j, v j ^ 2 ≤ (4 * C * m ^ 3) * ∑ i, ∑ j, v i * (M i j).im * v j) {u u' : EinsteinLimit.Data (n + 1)}
    (hr' : Ray (((n : ℝ) + 1) / (2 * L)) w₀ u.2.2.2.2 u'.2.2.2.2 u.2.2.1 u'.2.2.1 u.2.2.2.1 u'.2.2.2.1 u'.1 u'.2.1)
    (d1 : u.1.im = 0) (d2 : u.2.2.1 = momW (((n : ℝ) + 1) / (2 * L)) z p q) (d3 : u.2.2.2.1 = M) (d4 : u.2.2.2.2 = cz z) (hst : NoReturn (ballH (cz z) R)) :
    DataU (A₁ * m ^ 3) (4 * C * m ^ 3)⁻¹ r R h₀ (C₃ * m) u u' := by
  have hC0 : 0 < C := by linarith
  have m3 : 1 ≤ m ^ 3 := one_le_pow₀ hm1
  have hp1 : 0 ≤ C * L / h₀ := by positivity
  have hp2 : 0 ≤ 2 * (A₀ * C) := by positivity
  have hAA : A₁ ≤ A₁ * m ^ 3 := le_mul_of_one_le_right (by linarith) m3
  have hzK : ∀ j, (z j : ℂ) ∈ K₁ := fun j => hz j _ (by rw [sub_self, norm_zero]; exact hr0)
  have hy : ∀ j, h₀ ≤ (z j).im := fun j => hK₁ _ (hzK j)
  have hyA : ∀ j, (z j).im ≤ A₀ := fun j => (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hA₀b _ (hzK j)))
  have hvj : ∀ j : Fin (n + 1) × Bool, |if j.2 then p j.1 else q j.1| ≤ C := fun j => by
    split_ifs
    · exact (hvel j.1).1
    · exact (hvel j.1).2
  have hpj : ∀ j, |u.2.2.1 j| ≤ C * L / h₀ := fun j => by
    have hyj := (z j.1).im_pos
    have h1 : 0 < 2 * (((n : ℝ) + 1) / (2 * L)) * (z j.1).im := by positivity
    rw [d2, momW, abs_div, abs_of_pos h1, div_le_iff₀ h1]
    have h2 : C * L / h₀ * (2 * (((n : ℝ) + 1) / (2 * L)) * (z j.1).im) = C * (m * ((z j.1).im / h₀)) := by rw [← hm]; field_simp
    rw [h2]
    have h3 : 1 ≤ m * ((z j.1).im / h₀) := one_le_mul_of_one_le_of_one_le hm1 ((one_le_div hh).2 (hy j.1))
    exact (hvj j).trans (le_mul_of_one_le_right hC0.le h3)
  have hq' : ‖u'.2.2.2.2‖ ≤ 2 * (A₀ * C) := norm_le_crd (by positivity) fun j => by
    have hyj := (z j.1).im_pos
    rw [hr'.centre j, d4, d2, momW]
    have h2 : 2 * (((n : ℝ) + 1) / (2 * L)) * (cz z j.1).im ^ 2 * ((if j.2 then p j.1 else q j.1) / (2 * (((n : ℝ) + 1) / (2 * L)) * (z j.1).im)) = (z j.1).im * (if j.2 then p j.1 else q j.1) := by
      show 2 * (((n : ℝ) + 1) / (2 * L)) * (z j.1).im ^ 2 * _ = _
      field_simp
    rw [h2, abs_mul, abs_of_pos hyj]
    exact mul_le_mul (hyA j.1) (hvj j) (abs_nonneg _) hA₀
  refine ⟨?_, by linarith, fun j => (hpj j).trans (by linarith), fun j k => ?_, fun v => ?_, d1, ?_, ?_, fun ξ hξ => ?_⟩
  · rw [d4]
    have : ‖cz z‖ ≤ A₀ := (pi_norm_le_iff_of_nonneg hA₀).2 fun j => hA₀b _ (hzK j)
    linarith
  · rw [d3]
    exact (bM j k).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · rw [d3, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    have := posM v
    linarith
  · rw [d4]; exact hy
  · rw [d4]; exact hst
  · rw [d4]
    have h1 := hrem (n + 1) (cz z) hzK ξ (hξ.trans hr₁)
    have e0 : ((n + 1 : ℕ) : ℝ) = m := by rw [hm]; push_cast; ring
    rwa [e0] at h1


/-! ## 2. One universe -/

/-- The state lives within `η` of the configuration `q`, up to a common relabelling. -/
def LivesNear {n : ℕ} (η : ℝ) (q : Fin (n + 1) → ℂ) (ψ : HU n) : Prop := ∀ᵐ z ∂muU n, ψ z ≠ 0 → ∃ g : W, ∀ j, ‖((g • z j : ℍ) : ℂ) - q j‖ < η

/-- **Some state of the lattice follows the universe `w` on the times `[a, b]`, to the accuracy `η`**, for every evolution; and where the energy falls along the evolution, the energy of the state is at most `E` all the time. -/
def FolU (L : ℝ) (n : ℕ) (ħ a b : ℝ) (w : ℝ × ℝ → ℍ) (E η : ℝ) : Prop :=
  ∀ V : ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V →
    ∃ x : HU n, ‖x‖ = 1 ∧ (∀ t ∈ Icc a b, ∃ ψ : HU n, ‖V t 0 x - ψ‖ ≤ η ∧ LivesNear η (smp L n (fun r => (w r : ℂ)) t) ψ) ∧
      (Falls ħ n V → ∀ t ∈ Icc a b, ∃ q : QU n 1, embU n 1 q = V t 0 x ∧ kap L ħ n * en (epl ħ t) q ≤ E)

set_option maxHeartbeats 1000000 in
/-- **A universe that no relabelling fixes is followed as soon as `ħ (n + 1)⁴⁸` is small**, by states whose energy is bounded by a number that depends neither on the accuracy nor on the number of points. -/
theorem fol_U {L T0 a b : ℝ} (hL : 0 < L) {w : ℝ × ℝ → ℍ} (hZ : IsWave L T0 fun r => (w r : ℂ)) (ha : T0 < a) (hab : a ≤ b) (hm : Moves w a b) :
    ∃ E : ℝ, ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ħ : ℝ, 0 < ħ → ħ * ((n : ℝ) + 1) ^ 48 ≤ c → FolU L n ħ a b w E η := by
  set Z : ℝ × ℝ → ℂ := fun r => (w r : ℂ) with hZdef
  obtain ⟨ρN, hρN, nN, hnr⟩ := no_return hL hZ ha hm
  obtain ⟨δ, hδ, hδ0⟩ : ∃ δ : ℝ, 0 < δ ∧ T0 < a - δ := ⟨(a - T0) / 2, by linarith, by linarith⟩
  -- a compact part of the half-plane round the universe
  obtain ⟨K, hK⟩ : ∃ K : Set (ℝ × ℝ), K = Icc (a - δ) (b + δ) ×ˢ Icc 0 L := ⟨_, rfl⟩
  have hKc : IsCompact (Z '' K) := by
    rw [hK]; exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ((continuousOn_wave hZ).mono fun r hr => hδ0.trans_le hr.1.1)
  have hKne : (Z '' K).Nonempty := by rw [hK]; exact ⟨_, (a, 0), ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, hL.le⟩⟩, rfl⟩
  obtain ⟨w₀, hw₀, hmin⟩ := hKc.exists_isMinOn hKne Complex.continuous_im.continuousOn
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = w₀.im := ⟨_, rfl⟩
  have hH0 : 0 < H := by
    obtain ⟨r, -, rfl⟩ := hw₀
    rw [hH]; exact (w r).im_pos
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℝ, h₀ = H / 2 := ⟨_, rfl⟩
  have hh0 : 0 < h₀ := by rw [hh₀]; positivity
  obtain ⟨ρ, hρe⟩ : ∃ ρ : ℝ, ρ = H / 2 := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρe]; positivity
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : Set ℂ, K₁ = Metric.cthickening ρ (Z '' K) := ⟨_, rfl⟩
  have hK₁c : IsCompact K₁ := hK₁ ▸ hKc.cthickening
  have hK₁h : ∀ y ∈ K₁, h₀ ≤ y.im := fun y hy => by
    rw [hK₁, hKc.cthickening_eq_biUnion_closedBall hρ.le, mem_iUnion₂] at hy
    obtain ⟨y', hy', hd⟩ := hy
    have h1 : H ≤ y'.im := by rw [hH]; exact hmin hy'
    rw [Metric.mem_closedBall, dist_eq_norm] at hd
    have h2 := (abs_le.1 ((Complex.abs_im_le_norm (y - y')).trans hd)).1
    rw [Complex.sub_im] at h2
    rw [hh₀]; linarith
  obtain ⟨r₁, hr₁, C₃, hC₃, hrem⟩ := rem3_le hK₁c fun y hy => hh0.trans_le (hK₁h y hy)
  obtain ⟨A₀, hA₀0, hA₀b⟩ : ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ y ∈ K₁, ‖y‖ ≤ A₀ := by
    obtain ⟨A, hA⟩ := hK₁c.exists_bound_of_continuousOn (f := fun y : ℂ => y) continuousOn_id
    exact ⟨max A 0, le_max_right _ _, fun y hy => (hA y hy).trans (le_max_left _ _)⟩
  obtain ⟨b₀, hb₀, hcut⟩ := exists_cutoff_poly
  obtain ⟨C, hC1, hst⟩ := exists_lattice_stable hL hδ0 (show a - δ < b + δ by linarith) hZ
  refine ⟨4 * Real.exp 1 * C ^ 2 * L + 2 * Real.exp (-2 * a) * (C + 2) ^ 2 / (L * h₀ ^ 2) + 1, fun η hη => ?_⟩
  obtain ⟨R, hR0, hRN, hRh⟩ : ∃ R : ℝ, 0 < R ∧ R ≤ ρN ∧ R < h₀ := ⟨min ρN (h₀ / 2), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
  obtain ⟨ρ₁, hρ₁0, hρ₁1, hρ₁r, hρ₁ρ, hρ₁η, hρ₁R, hρ₁h⟩ : ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ 1 / 8 ∧ ρ₁ ≤ r₁ ∧ ρ₁ ≤ ρ / 2 ∧ ρ₁ ≤ η / 2 ∧ ρ₁ < R ∧ 8 * ρ₁ ≤ h₀ := by
    refine ⟨min (1 / 8) (min r₁ (min (ρ / 2) (min (η / 2) (min (R / 2) (h₀ / 8))))), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_, ?_, ?_, ?_⟩
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))).trans_lt (by linarith)
    · have := (min_le_right (1 / 8) _).trans ((min_le_right r₁ _).trans ((min_le_right (ρ / 2) _).trans ((min_le_right (η / 2) _).trans (min_le_right (R / 2) (h₀ / 8)))))
      linarith
  obtain ⟨n₁, hst⟩ := hst (min (min (ρ / 2) (η / 2)) ρN) (by positivity)
  have hC0 : 0 < C := by linarith
  -- the constants
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = 1 + A₀ + C * L / h₀ + 2 * (A₀ * C) + 4 * C := ⟨_, rfl⟩
  have hA₁1 : 1 ≤ A₁ := by
    have : 0 ≤ C * L / h₀ := by positivity
    have : 0 ≤ 2 * (A₀ * C) := by positivity
    linarith
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : ℝ, W₀ = Real.exp (-2 * a) := ⟨_, rfl⟩
  have hW₀0 : 0 ≤ W₀ := hW₀ ▸ (Real.exp_pos _).le
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ℝ, b₁ = b₀ / ρ₁ ^ 5 := ⟨_, rfl⟩
  have hb₁0 : 0 ≤ b₁ := by rw [hb₁]; positivity
  obtain ⟨CK, hCK⟩ : ∃ CK : ℝ, CK = b₁ * A₁ + 2 * (1 / (2 * L)) * (A₁ + 1) ^ 2 * b₁ + 12 * (1 / (2 * L)) * (A₁ + 1) ^ 2 * b₁ * A₁ + 2 * (1 / (2 * L)) * (8 * A₁ ^ 3 + 8 * A₁ ^ 2) +
      (1 / (2 * L)) * W₀ * C₃ + 2 * (1 / (2 * L)) * (2 * A₁ + 1) * A₁ := ⟨_, rfl⟩
  obtain ⟨CE, hCE⟩ : ∃ CE : ℝ, CE = 4 * Real.exp 1 ^ 2 * CK ^ 2 * (3072 * C ^ 3 + 8 * C) := ⟨_, rfl⟩
  have hCE0 : 0 ≤ CE := by rw [hCE]; positivity
  have hba : 0 ≤ b - a := by linarith
  obtain ⟨δe, hδe⟩ : ∃ δe : ℝ, δe = η ^ 2 / (6 * (b - a + 1)) := ⟨_, rfl⟩
  have hδe0 : 0 < δe := by rw [hδe]; positivity
  obtain ⟨CV, hCV⟩ : ∃ CV : ℝ, CV = 32 * Real.exp 1 ^ 2 * C / L * (A₁ + 4 * A₁ ^ 2 + 2 * A₁ * b₁) ^ 2 := ⟨_, rfl⟩
  have hCV0 : 0 ≤ CV := by rw [hCV]; positivity
  refine ⟨min (min 1 (min (δe ^ 2 / (CE + 1)) (ρ₁ ^ 2 / (64 * Real.exp 1 * C)))) (1 / (CV + 1)), by positivity, max n₁ nN, fun n hn ħ hħ hsmall' => ?_⟩
  have hsmall := hsmall'.trans (min_le_left _ _)
  have hsV : CV * (ħ * ((n : ℝ) + 1) ^ 48) ≤ 1 := by
    have h1 := hsmall'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h1
    have h2 : 0 ≤ ħ * ((n : ℝ) + 1) ^ 48 := by positivity
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (n : ℝ) + 1 := ⟨_, rfl⟩
  rw [← hm] at hsmall
  have hm1 : 1 ≤ m := by rw [hm]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm0 : 0 < m := by linarith
  have e0 : ((n + 1 : ℕ) : ℝ) = m := by rw [hm]; push_cast; ring
  obtain ⟨hħ1, hsE, -, hħr⟩ := small_conditions hC0 hρ₁0 hρ₁1 hCE0 hm1 hħ hsmall
  -- the classical lattice, its variations, the width
  obtain ⟨z, p, q, hw, hnear, hvel, hslope, hvar⟩ := hst n ((le_max_left _ _).trans hn)
  obtain ⟨c1, c2, c3, c4, c5⟩ := width_coeffs hL hw
  have hR1 : 1 ≤ C * ((n : ℝ) + 1) ^ 2 := by
    rw [← hm]; exact one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ hm1)
  obtain ⟨M, dM, sM, bM, posM⟩ := exists_riccati_bound (show a - δ ≤ b + δ by linarith) hR1 c1 c2 c3 c4 c5 hvar
  have hΛ : 2 * ((Fintype.card (Fin (n + 1) × Bool) : ℕ) : ℝ) * (C * ((n : ℝ) + 1) ^ 2) = 4 * C * m ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hm]; push_cast; ring
  rw [hΛ] at bM posM
  obtain ⟨u, hray, hdat⟩ := exists_rayPath_of_width hL hw (t₀ := a) (t₁ := b) (by linarith) hab (by linarith) dM sM
  have hI : ∀ t ∈ Icc a b, t ∈ Icc (a - δ) (b + δ) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the points of the lattice lie near the universe
  have hball : ∀ t ∈ Icc a b, ∀ j, ∀ y : ℂ, ‖y - z t j‖ ≤ ρ / 2 → y ∈ K₁ := fun t ht j y hy => by
    obtain ⟨θ', hθ', e⟩ := per_all hL hZ (hδ0.trans_le (hI t ht).1) (j * (L / (n + 1)))
    have hd : ‖(z t j : ℂ) - Z (t, θ')‖ ≤ ρ / 2 := by rw [← e]; exact (hnear t (hI t ht) j).le.trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [hK₁]
    refine Metric.mem_cthickening_of_dist_le y (Z (t, θ')) ρ _ ⟨(t, θ'), by rw [hK]; exact ⟨hI t ht, hθ'⟩, rfl⟩ ?_
    rw [dist_eq_norm]
    calc ‖y - Z (t, θ')‖ = ‖(y - z t j) + ((z t j : ℂ) - Z (t, θ'))‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hstay : ∀ t ∈ Icc a b, NoReturn (ballH (cz (z t)) R) := fun t ht =>
    (hnr n ((le_max_right _ _).trans hn) t ht (cz (z t)) fun j => (hnear t (hI t ht) j).le.trans (min_le_right _ _)).mono (ballH_mono hRN)
  -- the cut-off
  have hr0 : 0 < ρ₁ / m := by positivity
  have hrρ : ρ₁ / m ≤ ρ₁ := div_le_self hρ₁0.le hm1
  have hr1 : ρ₁ / m ≤ 1 := by linarith
  have hrN : 8 * m * (ρ₁ / m) ≤ h₀ := by
    have : 8 * m * (ρ₁ / m) = 8 * ρ₁ := by field_simp
    rw [this]; exact hρ₁h
  obtain ⟨χ, hχ'⟩ := hcut (n + 1) (ρ₁ / m) (Nat.le_add_left 1 n) hr0 hr1
  have eB : b₀ * ((n + 1 : ℕ) : ℝ) / (ρ₁ / m) ^ 5 = b₁ * m ^ 6 := by rw [e0, hb₁]; field_simp
  rw [eB] at hχ'
  have hdb : ∀ t ∈ Icc a b, ∃ u' : EinsteinLimit.Data (n + 1), HasDerivAt u u' t ∧
      Ray (((n : ℝ) + 1) / (2 * L)) (Real.exp (-2 * t)) (u t).2.2.2.2 u'.2.2.2.2 (u t).2.2.1 u'.2.2.1 (u t).2.2.2.1 u'.2.2.2.1 u'.1 u'.2.1 ∧
      DataU (A₁ * m ^ 3) (4 * C * m ^ 3)⁻¹ (ρ₁ / m) R h₀ (C₃ * m) (u t) u' ∧ Real.exp (-2 * t) ≤ W₀ := fun t ht => by
    obtain ⟨u', hu', hr'⟩ := hray t ht
    obtain ⟨d1, d2, d3, d4⟩ := hdat t
    exact ⟨u', hu', hr', dataU_of hL hh0 hC1 hA₀0 hm hm1 hA₁ hK₁h hA₀b hrem (hrρ.trans hρ₁r) (fun j y hy => hball t ht j y (hy.trans (hrρ.trans hρ₁ρ))) hr0.le (fun j => hvel t (hI t ht) j)
      (bM t (hI t ht)) (posM t (hI t ht)) hr' d1 d2 d3 d4 (hstay t ht), by rw [hW₀]; exact Real.exp_le_exp.2 (by linarith [ht.1])⟩
  have hδE := relE_small (n := n) (L := L) (C := C) (A₁ := A₁) (W₀ := W₀) (C₃ := C₃) (b₁ := b₁) (m := m) (ħ := ħ) (δe := δe) hL hC1 (by linarith) hW₀0 hC₃ hb₁0 hm hm1 hħ hCK (by rw [← hCE]; exact hsE)
  have hAm : 1 ≤ A₁ * m ^ 3 := one_le_mul_of_one_le_of_one_le hA₁1 (one_le_pow₀ hm1)
  have hCm : 0 ≤ C₃ * m := by positivity
  have hcm : 0 < (4 * C * m ^ 3)⁻¹ := by positivity
  intro V hV
  obtain ⟨x, hx1, ⟨hx3, hx4⟩, hx2⟩ := follow_U hL hab hħ hħ1 hχ' hr0 hr1 (hrρ.trans_lt hρ₁R) hRh hV hAm hW₀0 hCm hcm hdb (by rw [e0]; exact hħr) (by rw [e0]; exact hrN) hδe0.le hδE
  refine ⟨x, hx1, fun t ht => ?_, fun hF t ht => ?_⟩
  swap
  · -- the energy
    have haI : a ∈ Icc a b := left_mem_Icc.2 hab
    obtain ⟨u', -, hr', hb, -⟩ := hdb a haI
    obtain ⟨-, d2, -, d4⟩ := hdat a
    refine energy_later hL hħ hV hF hx3 hx4 ?_ ht.1
    refine start_energy hL hC1 hA₁1 hb₁0 hm hm1 hħ hħ1 hχ' hr0 hr1 (div_le_div_of_nonneg_right (by linarith) hm0.le) (hrρ.trans hρ₁R.le) hRh (by rw [e0]; exact hħr) (by rw [e0]; exact hrN) hb hr'.sym (fun j => ?_) (fun i => ?_) (by rw [← hCV, hm]; exact hsV)
    · rw [d2, d4]; exact momW_height hL hm (hvel a (hI a haI)) j
    · rw [d4, hm]; exact hslope a (hI a haI) i
  obtain ⟨α, hα⟩ := hx2 t ht
  refine ⟨_, le_of_sq_le_sq (hα.trans ?_) hη.le, ?_⟩
  · have h3 : 6 * δe * (b - a + 1) = η ^ 2 := by rw [hδe]; field_simp
    have h4 : 0 ≤ 6 * δe := by positivity
    linarith
  · obtain ⟨u', -, -, hb, -⟩ := hdb t ht
    have h4 := (hdat t).2.2.2
    have hae := gS_ae (hb.stay.mono (ballH_mono (hrρ.trans_lt hρ₁R).le)) (isCompact_ballH fun i => by linarith [hb.high i]) (continuous_pC (ħ := ħ) hχ' (u t)) (pC_off hχ' (u t))
    filter_upwards [Lp.coeFn_smul α (pS ħ χ (ρ₁ / m) (u t)), hae] with y a1 a2 hy
    rw [a1, Pi.smul_apply, show pS ħ χ (ρ₁ / m) (u t) y = _ from a2] at hy
    by_contra hcon
    refine hy ?_
    rw [glue_of_not, smul_zero]
    rintro ⟨g, hg⟩
    refine hcon ⟨g, fun j => ?_⟩
    have g1 : dist (cz (g • y)) (u t).2.2.2.2 ≤ ρ₁ / m := hg
    rw [h4] at g1
    have g2 : ‖((g • y j : ℍ) : ℂ) - z t j‖ ≤ η / 2 := by
      rw [← dist_eq_norm]; exact ((dist_le_pi_dist (cz (g • y)) (cz (z t)) j).trans g1).trans (hrρ.trans hρ₁η)
    have g3 : ‖(z t j : ℂ) - Z (t, j * (L / (n + 1)))‖ < η / 2 := (hnear t (hI t ht) j).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    calc _ = ‖(((g • y j : ℍ) : ℂ) - z t j) + ((z t j : ℂ) - Z (t, j * (L / (n + 1))))‖ := by congr 1; simp only [smp]; ring
      _ < _ := (norm_add_le _ _).trans_lt (by linarith)

/-! ## 3. The fields -/

theorem phaseU_ae {n : ℕ} (s : C(Fin (n + 1) → ℍ, ℝ)) (y : HU n) : (UnfoldedLattice.phaseU s y : (Fin (n + 1) → ℍ) → ℂ) =ᵐ[muU n] fun z => Complex.exp ((s z : ℂ) * Complex.I) * y z :=
  mulU_ae _ _ y

/-- **The expectation of a field that no common relabelling changes**, in a state near one that lives near a configuration. -/
theorem expect_U {n : ℕ} {y ψ : HU n} (hy : ‖y‖ = 1) {η ε Φ : ℝ} (hε : 0 ≤ ε) {q : Fin (n + 1) → ℂ} (h1 : ‖y - ψ‖ ≤ η) (h2 : LivesNear η q ψ) {s : C(Fin (n + 1) → ℍ, ℝ)}
    (hinv : ∀ (g : W) (z : Fin (n + 1) → ℍ), s (g • z) = s z) (hs : ∀ z : Fin (n + 1) → ℍ, (∀ j, ‖(z j : ℂ) - q j‖ < η) → |s z - Φ| ≤ ε) :
    ‖⟪y, UnfoldedLattice.phaseU s y⟫_ℂ - Complex.exp ((Φ : ℂ) * Complex.I)‖ ≤ ε * (1 + η) + 2 * η := by
  set e : ℂ := Complex.exp ((Φ : ℂ) * Complex.I) with he
  have ne : ‖e‖ = 1 := norm_phase _
  set d : HU n := UnfoldedLattice.phaseU s y - e • y with hd
  have n1 : ‖UnfoldedLattice.phaseU s (y - ψ) - e • (y - ψ)‖ ≤ 2 * η := by
    have a : ‖UnfoldedLattice.phaseU s (y - ψ)‖ ≤ ‖y - ψ‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [phaseU_ae s (y - ψ)] with z hz
      rw [hz, norm_mul, norm_phase, one_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, ne, one_mul]; linarith
  have n2 : ‖UnfoldedLattice.phaseU s ψ - e • ψ‖ ≤ ε * ‖ψ‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (UnfoldedLattice.phaseU s ψ) (e • ψ), Lp.coeFn_smul e ψ, phaseU_ae s ψ, h2] with z a b c hz
    rw [a, Pi.sub_apply, b, Pi.smul_apply, c, smul_eq_mul, ← sub_mul, norm_mul]
    by_cases h0 : ψ z = 0
    · rw [h0]; simp
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      obtain ⟨g, hg⟩ := hz h0
      have h3 := hs (g • z) hg
      rw [hinv] at h3
      have e1 : Complex.exp ((s z : ℂ) * Complex.I) - e = e * (Complex.exp (Complex.I * ((s z - Φ : ℝ) : ℂ)) - 1) := by
        rw [he, mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
      rw [e1, norm_mul, ne, one_mul]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans h3
  have n3 : ‖ψ‖ ≤ 1 + η := by
    calc ‖ψ‖ = ‖y - (y - ψ)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (by rw [hy]; linarith)
  have n4 : ‖d‖ ≤ ε * (1 + η) + 2 * η := by
    have e2 : d = (UnfoldedLattice.phaseU s ψ - e • ψ) + (UnfoldedLattice.phaseU s (y - ψ) - e • (y - ψ)) := by
      rw [hd, map_sub, smul_sub]; abel
    rw [e2]
    exact (norm_add_le _ _).trans (add_le_add (n2.trans (mul_le_mul_of_nonneg_left n3 hε)) n1)
  have e4 : ⟪y, UnfoldedLattice.phaseU s y⟫_ℂ - e = ⟪y, d⟫_ℂ := by
    rw [hd, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hy]; simp
  rw [e4]
  exact (norm_inner_le_norm _ _).trans (by rw [hy, one_mul]; exact n4)

/-! ## 4. Every universe -/

/-- **Every Gowdy universe that no relabelling fixes is followed**: unit states in which, as `ħ → 0`, every smeared field at every time of `[τ₀, τ₁]` has the value it has on the universe. -/
def EverySolutionU (L : ℝ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n) (N : ℝ → ℕ) : Prop := ∀ (P P' lam : Coord 2 → ℝ) (T0 τ₀ τ₁ : ℝ),
  (∀ r ∈ late T0, ContDiffAt ℝ 3 P r) → (∀ r ∈ late T0, ContDiffAt ℝ 3 P' r) → (∀ r ∈ late T0, ContDiffAt ℝ 2 lam r) →
  (∀ t x, T0 < t → P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) → (∀ t x, T0 < t → P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x)) →
  IsVacuum (Gowdy.gowdy P P' lam) (Gowdy.base ⁻¹' late T0) → T0 < τ₀ → τ₀ ≤ τ₁ → Moves (fun r => gowdyPt P P' (Gowdy.pt r.1 r.2)) τ₀ τ₁ →
  ∃ x : ∀ ħ, HU (N ħ), (∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖x ħ‖ = 1) ∧ ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L),
    Tendsto (fun ħ => ⟪x ħ, latFieldU (N ħ) (fun _ _ => f) (V ħ (N ħ)) (τ, v, h) (x ħ)⟫_ℂ) (𝓝[>] 0)
      (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (gowdyPt P P' (Gowdy.pt τ θ)) : ℝ) : ℂ) * Complex.I)))

/-- **States of the lattice relabelled together follow a metric**: unit states of bounded energy in which, as `ħ → 0`, every smeared field at every time of `[τ₀, τ₁]` has the value it has on the points `(P', e^{−P})`. -/
structure FollowsU (L : ℝ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n) (N : ℝ → ℕ) (x : ∀ ħ, HU (N ħ)) (P P' : Coord 2 → ℝ) (τ₀ τ₁ : ℝ) : Prop where
  unit : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖x ħ‖ = 1
  energy : ∃ E : ℝ, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ τ ∈ Icc τ₀ τ₁, ∃ q : QU (N ħ) 1, embU (N ħ) 1 q = V ħ (N ħ) τ 0 (x ħ) ∧ kap L ħ (N ħ) * en (epl ħ τ) q ≤ E
  fields : ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L), Tendsto (fun ħ => ⟪x ħ, latFieldU (N ħ) (fun _ _ => f) (V ħ (N ħ)) (τ, v, h) (x ħ)⟫_ℂ) (𝓝[>] 0)
    (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (gowdyPt P P' (Gowdy.pt τ θ)) : ℝ) : ℂ) * Complex.I)))

/-- **The states that follow a universe**, with their energy where the energy falls along the evolutions. -/
theorem exists_follow {L : ℝ} (hL : 0 < L) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n)
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {P P' lam : Coord 2 → ℝ} {T0 τ₀ τ₁ : ℝ}
    (hP : ∀ r ∈ late T0, ContDiffAt ℝ 3 P r) (hP' : ∀ r ∈ late T0, ContDiffAt ℝ 3 P' r) (hl : ∀ r ∈ late T0, ContDiffAt ℝ 2 lam r)
    (pP : ∀ t x, T0 < t → P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) (pP' : ∀ t x, T0 < t → P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x))
    (hvac : IsVacuum (Gowdy.gowdy P P' lam) (Gowdy.base ⁻¹' late T0)) (h0 : T0 < τ₀) (h01 : τ₀ ≤ τ₁) (hmov : Moves (fun r => gowdyPt P P' (Gowdy.pt r.1 r.2)) τ₀ τ₁) :
    ∃ x : ∀ ħ, HU (ptsN ħ), (∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖x ħ‖ = 1) ∧
      ((∀ ħ, 0 < ħ → ∀ n, Falls ħ n (V ħ n)) → ∃ E : ℝ, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ τ ∈ Icc τ₀ τ₁, ∃ q : QU (ptsN ħ) 1, embU (ptsN ħ) 1 q = V ħ (ptsN ħ) τ 0 (x ħ) ∧ kap L ħ (ptsN ħ) * en (epl ħ τ) q ≤ E) ∧
      ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L),
        Tendsto (fun ħ => ⟪x ħ, latFieldU (ptsN ħ) (fun _ _ => f) (V ħ (ptsN ħ)) (τ, v, h) (x ħ)⟫_ℂ) (𝓝[>] 0)
          (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (gowdyPt P P' (Gowdy.pt τ θ)) : ℝ) : ℂ) * Complex.I))) := by
  classical
  set w : ℝ × ℝ → ℍ := fun r => gowdyPt P P' (Gowdy.pt r.1 r.2) with hwdef
  have hW : IsWave L T0 fun r => (w r : ℂ) := isWave_of_vacuum hP hP' hl pP pP' hvac
  obtain ⟨E, hE⟩ := fol_U hL hW h0 h01 hmov
  have hall : ∀ η : ℝ, 0 < η → ∀ᶠ ħ in 𝓝[>] (0 : ℝ), FolU L (ptsN ħ) ħ τ₀ τ₁ w E η := fun η hη => by
    obtain ⟨c, hc, n₀, h⟩ := hE η hη
    filter_upwards [self_mem_nhdsWithin, tendsto_ptsN.eventually_ge_atTop n₀, tendsto_ptsN_small.eventually (gt_mem_nhds hc)] with ħ hħ h1 h2 using h _ h1 ħ hħ (le_of_lt h2)
  obtain ⟨m, hm, hmF⟩ := diagonal_nat (P := fun _ k ħ => 0 < ħ ∧ FolU L (ptsN ħ) ħ τ₀ τ₁ w E (1 / ((k : ℝ) + 1))) fun _ => ⟨0, fun k _ => by
    filter_upwards [self_mem_nhdsWithin, hall (1 / ((k : ℝ) + 1)) (by positivity)] with ħ hħ hF using ⟨hħ, hF⟩⟩
  have hmF := hmF 0
  have pick : ∀ ħ : ℝ, ∃ x : HU (ptsN ħ), (0 < ħ ∧ FolU L (ptsN ħ) ħ τ₀ τ₁ w E (1 / ((m ħ : ℝ) + 1))) → ‖x‖ = 1 ∧
      (∀ t ∈ Icc τ₀ τ₁, ∃ ψ : HU (ptsN ħ), ‖V ħ (ptsN ħ) t 0 x - ψ‖ ≤ 1 / ((m ħ : ℝ) + 1) ∧ LivesNear (1 / ((m ħ : ℝ) + 1)) (smp L (ptsN ħ) (fun r => (w r : ℂ)) t) ψ) ∧
      (Falls ħ (ptsN ħ) (V ħ (ptsN ħ)) → ∀ t ∈ Icc τ₀ τ₁, ∃ q : QU (ptsN ħ) 1, embU (ptsN ħ) 1 q = V ħ (ptsN ħ) t 0 x ∧ kap L ħ (ptsN ħ) * en (epl ħ t) q ≤ E) := fun ħ => by
    by_cases hh : 0 < ħ ∧ FolU L (ptsN ħ) ħ τ₀ τ₁ w E (1 / ((m ħ : ℝ) + 1))
    · obtain ⟨x, hx⟩ := hh.2 (V ħ (ptsN ħ)) (hV ħ hh.1 _)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hh⟩
  choose x hx using pick
  refine ⟨x, hmF.mono fun ħ hh => (hx ħ hh).1, fun hF => ⟨E, hmF.mono fun ħ hh => (hx ħ hh).2.2 (hF ħ hh.1 _)⟩, fun τ hτ v h => ?_⟩
  have hτ0 : T0 < τ := h0.trans_le hτ.1
  have hwc : Continuous fun θ => w (τ, θ) := continuous_iff_continuousAt.2 fun θ => (continuousAt_shape hW (r := (τ, θ)) hτ0).comp (f := fun θ : ℝ => (τ, θ)) (by fun_prop)
  have hhc : Continuous h.1 := h.2.1.continuous
  set Φ : ℕ → ℝ := fun n => ∑ j : Fin (n + 1), L / ((n : ℝ) + 1) * (h.1 (j * (L / (n + 1))) * (f v).1 (w (τ, j * (L / (n + 1))))) with hΦ
  have hΦlim : Tendsto (fun ħ => Φ (ptsN ħ)) (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (w (τ, θ)))) :=
    (tendsto_riemann hL (hhc.mul ((f v).1.continuous.comp hwc))).comp tendsto_ptsN
  have hexp : Tendsto (fun ħ => Complex.exp ((Φ (ptsN ħ) : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (w (τ, θ)) : ℝ) : ℂ) * Complex.I))) :=
    ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).tendsto _).comp hΦlim
  obtain ⟨H, hH⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn hhc.continuousOn
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0 ⟨le_rfl, hL.le⟩)
  have hdiff : Tendsto (fun ħ => ⟪x ħ, latFieldU (ptsN ħ) (fun _ _ => f) (V ħ (ptsN ħ)) (τ, v, h) (x ħ)⟫_ℂ - Complex.exp ((Φ (ptsN ħ) : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨η₀, hη₀, hmod⟩ := modulus (f v).1.continuous ((isCompact_Icc (a := (0 : ℝ)) (b := L)).image hwc) (show 0 < ε / (8 * (L * H + 1)) by positivity)
    have hmη : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), 1 / ((m ħ : ℝ) + 1) < min η₀ (min 1 (ε / 8)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm).eventually (gt_mem_nhds (show 0 < min η₀ (min 1 (ε / 8)) by positivity))
    filter_upwards [hmF, hmη] with ħ hF hsmall
    obtain ⟨nx, hfol, -⟩ := hx ħ hF
    obtain ⟨ψ, hψ1, hψ2⟩ := hfol τ hτ
    have hflow := hV ħ hF.1 (ptsN ħ)
    have e1 : ⟪x ħ, latFieldU (ptsN ħ) (fun _ _ => f) (V ħ (ptsN ħ)) (τ, v, h) (x ħ)⟫_ℂ =
        ⟪V ħ (ptsN ħ) τ 0 (x ħ), UnfoldedLattice.phaseU (smear L (fun _ => f) (ptsN ħ) v h) (V ħ (ptsN ħ) τ 0 (x ħ))⟫_ℂ := by
      have e2 : V ħ (ptsN ħ) 0 τ (V ħ (ptsN ħ) τ 0 (x ħ)) = x ħ := by
        have := congrArg (fun S : HU (ptsN ħ) ≃ₗᵢ[ℂ] HU (ptsN ħ) => S (x ħ)) (hflow.comp 0 τ 0)
        rw [hflow.refl] at this
        exact this
      have e3 := (V ħ (ptsN ħ) 0 τ).inner_map_map (V ħ (ptsN ħ) τ 0 (x ħ)) (UnfoldedLattice.phaseU (smear L (fun _ => f) (ptsN ħ) v h) (V ħ (ptsN ħ) τ 0 (x ħ)))
      rw [e2] at e3
      exact e3
    have hk : (0 : ℝ) < 1 / ((m ħ : ℝ) + 1) := by positivity
    have h3 := expect_U (y := V ħ (ptsN ħ) τ 0 (x ħ)) (by rw [LinearIsometryEquiv.norm_map, nx]) (ε := L * H * (ε / (8 * (L * H + 1)))) (Φ := Φ (ptsN ħ)) (by positivity) hψ1 hψ2
      (s := smear L (fun _ => f) (ptsN ħ) v h) (fun g z => by
        rw [smear_apply, smear_apply]
        exact Finset.sum_congr rfl fun j _ => by rw [show (g • z) j = g • z j from rfl, (f v).2 g]) (fun z hz => by
        rw [smear_apply, hΦ, ← Finset.sum_sub_distrib]
        have hj : ∀ j : Fin (ptsN ħ + 1), |L / ((ptsN ħ : ℝ) + 1) * h.1 (j * (L / (ptsN ħ + 1))) * (f v).1 (z j) - L / ((ptsN ħ : ℝ) + 1) * (h.1 (j * (L / (ptsN ħ + 1))) * (f v).1 (w (τ, j * (L / (ptsN ħ + 1)))))| ≤
            L / ((ptsN ħ : ℝ) + 1) * (H * (ε / (8 * (L * H + 1)))) := fun j => by
          have h1 : ‖(z j : ℂ) - w (τ, j * (L / (ptsN ħ + 1)))‖ < η₀ := (hz j).trans (hsmall.trans_le (min_le_left _ _))
          rw [show L / ((ptsN ħ : ℝ) + 1) * h.1 (j * (L / (ptsN ħ + 1))) * (f v).1 (z j) - L / ((ptsN ħ : ℝ) + 1) * (h.1 (j * (L / (ptsN ħ + 1))) * (f v).1 (w (τ, j * (L / (ptsN ħ + 1))))) =
            L / ((ptsN ħ : ℝ) + 1) * (h.1 (j * (L / (ptsN ħ + 1))) * ((f v).1 (z j) - (f v).1 (w (τ, j * (L / (ptsN ħ + 1)))))) by ring, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hH _ (site_mem hL j)) (hmod _ ⟨_, site_mem hL j, rfl⟩ _ h1).le (abs_nonneg _) hH0) (by positivity)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hj j).trans (le_of_eq ?_))
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp)
    rw [dist_zero_right, e1]
    refine h3.trans_lt ?_
    have h4 : L * H * (ε / (8 * (L * H + 1))) ≤ ε / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hL.le hH0]
    have h5 := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h6 := hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h7 : L * H * (ε / (8 * (L * H + 1))) * (1 + 1 / ((m ħ : ℝ) + 1)) ≤ ε / 8 * 2 := mul_le_mul h4 (by linarith) (by positivity) (by positivity)
    linarith
  have h6 := hdiff.add hexp
  rw [zero_add] at h6
  exact h6.congr fun ħ => sub_add_cancel _ _

/-- **The first half of Root II on the lattice relabelled together**, on `⌈ħ^(−1/49)⌉` points, for all observables and all evolutions. -/
theorem everySolutionU {L : ℝ} (hL : 0 < L) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n)
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) : EverySolutionU L f V ptsN := by
  intro P P' lam T0 τ₀ τ₁ hP hP' hl pP pP' hvac h0 h01 hmov
  obtain ⟨x, h1, -, h3⟩ := exists_follow hL f V hV hP hP' hl pP pP' hvac h0 h01 hmov
  exact ⟨x, h1, h3⟩

/-- **Such lattices exist**: observables that separate the points of the table, evolutions of all the lattices, and at least `ħ^(−1/49)` points. -/
theorem unfolded_follows {L : ℝ} (hL : 0 < L) : ∃ (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n), Separating f ∧
    (∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) ∧ (∀ ħ : ℝ, ħ ^ (-(1 / 49) : ℝ) ≤ ptsN ħ) ∧ EverySolutionU L f V ptsN := by
  classical
  obtain ⟨f, hf⟩ := exists_separating
  have key : ∀ ħ n, ∃ V, 0 < ħ → IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V := fun ħ n => by
    by_cases hħ : 0 < ħ
    · obtain ⟨V, hV⟩ := UnfoldedFlow.exists_unfoldedGowdyFlow (Z := fun _ _ => 1) (ħ := ħ) n (by simpa using hħ) hL
      exact ⟨V, fun _ => hV⟩
    · exact ⟨fun _ _ => 1, fun h => absurd h hħ⟩
  choose V hV using key
  exact ⟨f, V, hf, fun ħ hħ n => hV ħ n hħ, ptsN_ge, everySolutionU hL f V fun ħ hħ n => hV ħ n hħ⟩

end RH.GravityLaw.UnfoldedLimit

#print axioms RH.GravityLaw.UnfoldedLimit.fol_U
#print axioms RH.GravityLaw.UnfoldedLimit.expect_U
#print axioms RH.GravityLaw.UnfoldedLimit.everySolutionU
#print axioms RH.GravityLaw.UnfoldedLimit.unfolded_follows
