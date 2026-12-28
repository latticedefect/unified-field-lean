import Vendor.Whole.Dec27.ColourClimb.ColourClimb
import Vendor.Whole.Dec27.ColourOrbits.ColourMass

/-!
# The twist of `SU(3)` grows with its area, one quark link for each plaquette

Tom, 2026-12-27: "it climbs it twists and grows and make the SU3 know and keep going".

Every plaquette in, `SU(N)` with `N ≥ 3`, strong coupling.

* `cubeTwist`: the turn by the centre on the slice `(ℤ/L)³`. `chargedZ_cube`: the charged weight of the box read there.
* **`charged_low`**: a charged state of the full step pays a quark link in every layer: its eigenvalue is at most `Λ u^L`. By `RH.ColourOrbits.twist_colour`; the weight of the spatial plaquettes does not see the centre.
* `charged_base`: so on the cube the charged weight over `t` steps is at most `(Λ u^L)^(t-2)`.
* **`twist_area`**: for every `ε > 0` there are one `β₀` and one side `L₀`, the same for every `N ≥ 3`, so that for `0 < β ≤ β₀` and every `k` the share of the charged states on `T × A × 2L₀ × 2L₀`, `T = 2^k L₀`, `A = 2T`, is at most `e^{-(1-ε) E T A}`, `E = quarkCost N β` the cost of one quark link.
* **`twist_grows`**: on the slice `A × 2L₀ × 2L₀` a charged state is lighter than the vacuum by at most `(16/15) e^{-(1-ε) E A}`: its mass grows with the side `A`, at least one quark link for each unit of length. This is confinement of the centre's flux, on a slice of fixed thickness.
* `charged_pos`: there are charged states, in every such box. **`twist_angle`**: the twist as a hole has an angle of at least `½ ((1-ε) E T A - log 2)`, for every `k`.

**Triviality check.** `charged_low` is `twist_colour` with one kernel in front. The area comes from `charged_slab`, which only squares sums of powers, and the rate from the first box, where the vacuum's share is paid once.

**What is not here.** A slice whose thickness grows too: `L₀` is fixed once `ε` is, and nothing here keeps the tension from falling with the thickness. With a constant that is not sharp, the tree has the area law on the full lattice for every `SU(N)` at strong coupling (`RH.ToricCode.centre_deficit_area`, `wilson_area_strong_su`). The bound of the tension from above is in `StringAbove.lean` (`string_above`, `string_tension`). Weak coupling.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

-- An import makes these instances everywhere; `PrimeOrbits` is stated with the decidable ones.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.ColourClimb

open Real MeasureTheory StatementsV3 Filter RH.TransferOperator RH.OneBox RH.CentreFlux RH.ColourOrbits RH.DefectClimb
open RH.PrimeOrbits (One Lk GaugeInv steps nrm loop linePath linePath_nodup linePath_length hol hol_line_flip loop_apply gaugeInv_line nrm_loop_pos)
open RH.ColourGlue (centre centre_comm centre_pow)

variable {N : ℕ} [NeZero N] {β u : ℝ}

/-! ### The cube -/

theorem central_cube {L : ℕ} {z : SUN N} (hz : ∀ g, z * g = g * z) : CentralTwist (fun i (x : SliceSite L) => sliceShift x i) (cubeFlip z) where
  central q k g := by unfold cubeFlip; split_ifs <;> simp [hz]
  shift p i j hji := by
    unfold cubeFlip
    by_cases hi : i = 0
    · subst hi; rw [sliceShift_zero p hji]
    · simp [hi]

/-- **The turn by the centre of `SU(N)`** on the slice `(ℤ/L)³`. -/
def cubeTwist (N L : ℕ) [NeZero N] [NeZero L] (β : ℝ) : TwistN (sliceHaar N L) (transferKernel N L β) N where
  κ := twistEquivN (cubeFlip (centre N))
  cont := continuous_twistLinks
  order U := by
    show (twistLinks (cubeFlip (centre N)))^[N] U = U
    rw [twistLinks_iterate]
    funext q k
    have : cubeFlip (centre N) q k ^ N = 1 := by unfold cubeFlip; split_ifs <;> simp [centre_pow]
    rw [this, one_mul]
  mp := measurePreserving_twistLinks
  inv := siteKernel_twist' (sh := fun i (x : SliceSite L) => sliceShift x i) (central_cube centre_comm).central (central_cube centre_comm).shift β

variable {L : ℕ} [NeZero L]

theorem cube_iterate (j : ℕ) (U : SliceConfig N L) : (⇑(cubeTwist N L β).κ)^[j] U = twistLinks (cubeFlip (centre N ^ j)) U := by
  show (twistLinks (cubeFlip (centre N)))^[j] U = _
  rw [twistLinks_iterate]
  funext q k
  show cubeFlip (centre N) q k ^ j * U q k = cubeFlip (centre N ^ j) q k * U q k
  unfold cubeFlip
  split_ifs <;> simp

theorem neutralZ_cube (l : ℕ) (β : ℝ) (t : ℕ) : neutralZ N β t (l + 1) (l + 1) (l + 1) = (cubeTwist N (l + 1) β).neutral t := by
  have hΦ : MeasurePreserving (relabelLinks (N := N) (cubeSites l)) (linkHaar N (Fin (l + 1) × Fin (l + 1) × Fin (l + 1))) (sliceHaar N (l + 1)) :=
    measurePreserving_relabelLinks (cubeSites l)
  have hK : ∀ a b, transferKernel N (l + 1) β (relabelLinks (cubeSites l) a, relabelLinks (cubeSites l) b) = siteKernel N (sliceSh (l + 1) (l + 1) (l + 1)) β (a, b) := fun a b =>
    siteKernel_relabel (sh := fun i x => sliceShift x i) (cubeSites l) (fun i x => cubeSites_shift l i x) β a b
  unfold neutralZ TwistN.neutral
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  refine integral_iter_conj (relabelLinks (cubeSites l)) hΦ hK (fun a => ?_) (t - 1)
  rw [cube_iterate]
  show relabelLinks (cubeSites l) ((twistLinks (centreFlip N (l + 1) (l + 1) (l + 1)))^[(j : ℕ)] a) = _
  rw [twistLinks_iterate]
  funext x i
  show centreFlip N (l + 1) (l + 1) (l + 1) (cubeSites l x) i ^ (j : ℕ) * a (cubeSites l x) i = cubeFlip (centre N ^ (j : ℕ)) x i * a (cubeSites l x) i
  congr 1
  have h : ((cubeSites l x).1 : ℕ) = 0 ↔ x 0 = 0 := (Fin.ext_iff (a := (cubeSites l x).1) (b := 0)).symm
  unfold centreFlip cubeFlip
  simp only [h]
  split_ifs <;> simp

theorem chargedZ_cube (L : ℕ) [NeZero L] (β : ℝ) (t : ℕ) [NeZero t] : chargedZ N β t L L L = trZ (sliceHaar N L) (transferKernel N L β) t - (cubeTwist N L β).neutral t := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  unfold chargedZ
  rw [trZ_eq_cyclic, boxZ_cube, neutralZ_cube]

/-! ### A charged state pays for every layer -/

theorem dC_turn (z : SUN N) (hz : ∀ g, z * g = g * z) (U : SliceConfig N L) : dC N L β (twistLinks (cubeFlip z) U) = dC N L β U := by
  show Real.exp (-(β / 2 * sliceAction _)) = Real.exp (-(β / 2 * sliceAction _))
  have h : sliceAction (twistLinks (cubeFlip z) U) = sliceAction U := sAct_central (sh := fun i (x : SliceSite L) => sliceShift x i) (central_cube hz) U
  rw [h]

theorem dC_iter (k : ℕ) (U : SliceConfig N L) : dC N L β ((⇑(cubeTwist N L β).κ)^[k] U) = dC N L β U := by rw [cube_iterate, dC_turn _ (centre_pow_comm k)]

/-- The flip of `RH.PrimeOrbits` on the flat links is the turn of the slice. -/
theorem flat_flip (F : C(SliceConfig N L, ℝ)) (k : ℕ) (z : Lk L → SUN N) : flat F (RH.PrimeOrbits.flip (centre N ^ k) z) = F ((⇑(cubeTwist N L β).κ)^[k] fun x i => z (x, i)) := by
  rw [cube_iterate]
  show F (fun x i => RH.PrimeOrbits.flip (centre N ^ k) z (x, i)) = _
  congr 1
  funext x i
  show (if i = 0 ∧ x 0 = 0 then centre N ^ k else 1) * z (x, i) * 1 = (if i = 0 ∧ x 0 = 0 then centre N ^ k else 1) * z (x, i)
  rw [mul_one]

/-- **A charged state of the full step pays a quark link in every layer.** -/
theorem charged_low (hβ : 0 ≤ β) (h1u : One (sunHaar N) (RH.ColourOrbits.wt N β) u) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {f : L2 (sliceHaar N L)} (hf0 : f ≠ 0) {l : ℝ} (hl : 0 < l)
    (hp : (cubeTwist N L β).proj f = 0) (hf : kerOp (sliceHaar N L) (transferKernel N L β) f = l • f) : l ≤ top N L β * u ^ L := by
  obtain ⟨g, hg, hg'⟩ := exists_continuous_eigen (sliceHaar N L) (transferKernel N L β) hl.ne' hf
  have gg := RH.ColourOrbits.eigen_gauge hl.ne' hg'
  have ht := turns_zero (cubeTwist N L β) (NeZero.pos N) hl.ne' hg' (by rw [hg]; exact hp)
  set F : C(SliceConfig N L, ℝ) := dC N L β * g with hF
  have gF : ∀ h U, F (sliceRotate h U) = F U := fun h U => by rw [hF, ContinuousMap.mul_apply, ContinuousMap.mul_apply, dC_rotate, gg]
  have tF : Twisted (centre N) N (flat F) := fun z => by
    have e : ∀ k, flat F (RH.PrimeOrbits.flip (centre N ^ k) z) = dC N L β (fun x i => z (x, i)) * g ((⇑(cubeTwist N L β).κ)^[k] fun x i => z (x, i)) := fun k => by
      refine (flat_flip (β := β) F k z).trans ?_
      have h1 : F ((⇑(cubeTwist N L β).κ)^[k] fun x i => z (x, i)) = dC N L β ((⇑(cubeTwist N L β).κ)^[k] fun x i => z (x, i)) * g ((⇑(cubeTwist N L β).κ)^[k] fun x i => z (x, i)) := rfl
      rw [h1, dC_iter]
    simp only [e]
    rw [← Finset.mul_sum, ht, mul_zero]
  have hd : ∀ (U : SliceConfig N L) (t : ℝ), (dC N L β U * t) ^ 2 ≤ t ^ 2 := fun U t => by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg t) (pow_le_one₀ (dC_pos β U).le (dC_le_one hβ U))
  have hM : 0 ≤ top N L β * u ^ L := mul_nonneg (top_pos β).le (pow_nonneg hu0 L)
  have key : l ^ 2 * ∫ U, g U ^ 2 ∂sliceHaar N L ≤ (top N L β * u ^ L) ^ 2 * ∫ U, g U ^ 2 ∂sliceHaar N L := by
    calc l ^ 2 * ∫ U, g U ^ 2 ∂sliceHaar N L = ∫ U, act (sliceHaar N L) (transferKernel N L β) g U ^ 2 ∂sliceHaar N L := by
          rw [← integral_const_mul, hg']
          refine integral_congr_ae (Eventually.of_forall fun U => ?_)
          show l ^ 2 * g U ^ 2 = (l * g U) ^ 2
          ring
      _ ≤ ∫ U, act (sliceHaar N L) (kin β) F U ^ 2 ∂sliceHaar N L := by
          refine integral_mono (icont ((ContinuousMap.continuous _).pow 2)) (icont ((ContinuousMap.continuous _).pow 2)) fun U => ?_
          simp only [act_transfer]; exact hd U _
      _ = top N L β ^ 2 * nrm (sunHaar N) (steps (sunHaar N) (RH.ColourOrbits.wt N β) Finset.univ.toList (flat F)) := act_kin_sq hβ gF
      _ ≤ top N L β ^ 2 * ((u ^ L) ^ 2 * nrm (sunHaar N) (flat F)) :=
          mul_le_mul_of_nonneg_left (twist_colour integral_wt hu0 hu1 h1u centre_comm (NeZero.ne N) (gaugeInv_flat gF) tF) (sq_nonneg _)
      _ = (top N L β * u ^ L) ^ 2 * ∫ U, F U ^ 2 ∂sliceHaar N L := by rw [nrm_flat]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (integral_mono (icont ((ContinuousMap.continuous _).pow 2)) (icont (g.continuous.pow 2)) fun U => hd U _) (sq_nonneg _)
  have hpos : 0 < ∫ U, g U ^ 2 ∂sliceHaar N L := by
    have h1 : ∫ U, g U ^ 2 ∂sliceHaar N L = ‖f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← hg, inner_cls]; simp only [pow_two]
    rw [h1]; exact pow_pos (norm_pos_iff.2 hf0) 2
  exact (pow_le_pow_iff_left₀ hl.le hM two_ne_zero).1 (le_of_mul_le_mul_right key hpos)

/-- **On the cube the charged weight falls with every step by a line of quark links.** -/
theorem charged_base (hβ : 0 ≤ β) (h1u : One (sunHaar N) (RH.ColourOrbits.wt N β) u) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {t : ℕ} (ht : 2 ≤ t) : chargedZ N β t L L L ≤ (u ^ L) ^ (t - 2) := by
  set τ := cubeTwist N L β
  have hn : 0 < N := NeZero.pos N
  obtain ⟨ι, -, e, lam, he, hs⟩ := hasSum_eigenvalues (sliceHaar N L) (K := cker τ) (cker_symm τ (transferKernel_symm β))
  have hnn : ∀ i, 0 ≤ lam i := fun i => by
    have h := cker_nonneg τ hn (fun f => transfer_nonneg N L hβ f) (e i)
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
    simpa using h
  set κ := top N L β * u ^ L with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg (top_pos β).le (pow_nonneg hu0 L)
  have hκ1 : κ ≤ u ^ L := mul_le_of_le_one_left (pow_nonneg hu0 L) (top_le_one hβ)
  have hle : ∀ i, lam i ≤ κ := fun i => by
    rcases (hnn i).lt_or_eq with h0 | h0
    · obtain ⟨h1, h2⟩ := cker_eigen τ hn h0.ne' (he i)
      exact charged_low hβ h1u hu0 hu1 (fun h3 => by have := e.orthonormal.1 i; rw [h3, norm_zero] at this; exact zero_ne_one this) h0 h1 h2
    · rw [← h0]; exact hκ0
  have hS : ∀ m, 2 ≤ m → HasSum (fun i => lam i ^ m) (chargedZ N β m L L L) := fun m hm => by
    have : NeZero m := ⟨by omega⟩
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hm
    have h := hs j
    rw [← trZ_eq_cyclic, trZ_cker τ hn, ← hj] at h
    rw [chargedZ_cube]; exact h
  have h2 : chargedZ N β 2 L L L ≤ 1 := by
    have h1 := (spectral_neutralZ N hβ L L L).nonneg (n := 2) le_rfl
    have h3 : boxZ N β 2 L L L ≤ 1 := (siteZ_bounds _ hβ).2
    unfold chargedZ; linarith
  have h20 := chargedZ_nonneg (N := N) hβ (t := 2) le_rfl L L L
  calc chargedZ N β t L L L ≤ κ ^ (t - 2) * chargedZ N β 2 L L L := by
        refine hasSum_le (fun i => ?_) (hS t ht) ((hS 2 le_rfl).mul_left (κ ^ (t - 2)))
        calc lam i ^ t = lam i ^ (t - 2) * lam i ^ 2 := by rw [← pow_add]; congr 1; omega
          _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hnn i) (hle i) _) (sq_nonneg _)
    _ ≤ κ ^ (t - 2) * 1 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hκ0 _)
    _ ≤ _ := by rw [mul_one]; exact pow_le_pow_left₀ hκ0 hκ1 _

/-! ### The area -/

/-- What one quark link costs. -/
def quarkCost (N : ℕ) [NeZero N] (β : ℝ) : ℝ := -log (quarkLink N β)

theorem exp_quarkCost (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 2) : exp (-quarkCost N β) = quarkLink N β := by rw [quarkCost, neg_neg, exp_log (quarkLink_pos hN hβ hb)]

theorem orbitMass_eq_cost (N : ℕ) [NeZero N] (β : ℝ) : RH.ColourOrbits.orbitMass N β = 4 * quarkCost N β := by unfold RH.ColourOrbits.orbitMass quarkCost; ring

/-- The first box: it is pure, and its charged share is below the area. -/
theorem first_box {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ 1 / 2 ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ β, 0 < β → β ≤ β₀ →
    0 < quarkCost N β ∧ 1 ≤ (1 - ε) * quarkCost N β * (2 * L₀ ^ 2) ∧ boxDefect N β L₀ ≤ 1 / 16 ∧ share N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) / (1 - boxDefect N β L₀) ≤ exp (-((1 - ε) * quarkCost N β * (2 * L₀ ^ 2))) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (3 / ε + 1 / (1 - ε))
  have h1ε : 0 < 1 - ε := by linarith
  set L₀ := max n 3 with hL₀
  have h3 : 3 ≤ L₀ := le_max_right _ _
  have hL0 : (3 : ℝ) ≤ L₀ := by exact_mod_cast h3
  have hnL : 3 / ε + 1 / (1 - ε) ≤ L₀ := hn.trans (by exact_mod_cast le_max_left n 3)
  have p1 : 0 < 3 / ε := by positivity
  have p2 : 0 < 1 / (1 - ε) := by positivity
  have hεL : 3 ≤ ε * L₀ := by
    have : 3 / ε ≤ L₀ := by linarith
    rwa [div_le_iff₀ hε, mul_comm] at this
  have hεL' : 1 ≤ (1 - ε) * L₀ := by
    have : 1 / (1 - ε) ≤ L₀ := by linarith
    rwa [div_le_iff₀ h1ε, mul_comm] at this
  have h4 : (1 : ℝ) ≤ (L₀ : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  refine ⟨1 / (96 * L₀ ^ 4), by positivity, ?_, L₀, h3, fun N _ hN β hβ hb => ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hb' : 96 * L₀ ^ 4 * β ≤ 1 := by rw [le_div_iff₀ (by positivity)] at hb; linarith
  have hb1 : β ≤ 1 / 96 := by nlinarith
  have hb2 : β ≤ 1 / 2 := by linarith
  have hu := quarkLink_pos hN hβ hb2
  have hu1 := (quarkLink_lt_one hN hβ.le hb2).le
  have hs := quarkLink_small hN hβ.le hb2
  have hsm : quarkLink N β ≤ 1 / 288 := by linarith
  have hE := exp_quarkCost hN hβ hb2
  have hexp : 288 ≤ exp (quarkCost N β) := by
    have : exp (quarkCost N β) = (quarkLink N β)⁻¹ := by rw [← hE, exp_neg, inv_inv]
    rw [this, le_inv_comm₀ (by norm_num) hu]; linarith
  have hE1 : 1 ≤ quarkCost N β := by
    by_contra hno
    have h5 := exp_le_exp.2 (not_le.1 hno).le
    have := exp_one_lt_d9
    linarith
  set E := quarkCost N β with hEd
  have h1u := one_quark hN hβ.le hb2
  have : NeZero (2 * L₀) := ⟨by omega⟩
  have hZlo : exp (-1) ≤ boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := by
    have h := (siteZ_bounds (N := N) (boxSh L₀ (2 * L₀) (2 * L₀) (2 * L₀)) hβ.le).1
    have hc : (Fintype.card (Fin L₀ × Fin (2 * L₀) × Fin (2 * L₀) × Fin (2 * L₀)) : ℝ) = 8 * L₀ ^ 4 := by
      simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    rw [hc, show β * (12 * (8 * (L₀ : ℝ) ^ 4)) = 96 * L₀ ^ 4 * β by ring] at h
    exact (exp_le_exp.2 (by linarith)).trans h
  have he3 : 1 / 3 ≤ exp (-1) := by rw [exp_neg, one_div]; exact inv_anti₀ (exp_pos _) (by have := exp_one_lt_d9; linarith)
  have hZ := boxZ_pos' (N := N) (β := β) L₀ (2 * L₀) (2 * L₀) (2 * L₀)
  have hdef : boxDefect N β L₀ ≤ 1 / 16 := by
    refine (RH.ColourOrbits.boxDefect_le hβ.le h1u hu.le hu1 (by omega : 2 ≤ L₀)).trans ?_
    rw [div_le_iff₀ hZ]
    have hx0 : 0 ≤ top N (2 * L₀) β * quarkLink N β ^ 4 := mul_nonneg (top_pos β).le (pow_nonneg hu.le 4)
    have hx1 : top N (2 * L₀) β * quarkLink N β ^ 4 ≤ 1 / 288 := by
      calc _ ≤ 1 * quarkLink N β ^ 4 := mul_le_mul_of_nonneg_right (top_le_one hβ.le) (pow_nonneg hu.le 4)
        _ ≤ quarkLink N β := by rw [one_mul]; exact pow_le_of_le_one hu.le hu1 (by norm_num)
        _ ≤ _ := hsm
    have h2 : boxZ N β 2 (2 * L₀) (2 * L₀) (2 * L₀) ≤ 1 := (siteZ_bounds _ hβ.le).2
    have h20 := boxZ_pos' (N := N) (β := β) 2 (2 * L₀) (2 * L₀) (2 * L₀)
    have h5 : (top N (2 * L₀) β * quarkLink N β ^ 4) ^ (L₀ - 2) ≤ 1 / 288 := (pow_le_of_le_one hx0 (hx1.trans (by norm_num)) (by omega)).trans hx1
    have h6 : (top N (2 * L₀) β * quarkLink N β ^ 4) ^ (L₀ - 2) * boxZ N β 2 (2 * L₀) (2 * L₀) (2 * L₀) ≤ 1 / 288 * 1 := mul_le_mul h5 h2 h20.le (by norm_num)
    linarith
  refine ⟨by linarith, ?_, hdef, ?_⟩
  · have : 1 ≤ (1 - ε) * E * L₀ := by nlinarith
    nlinarith
  · have hv1 : 15 / 16 ≤ 1 - boxDefect N β L₀ := by linarith
    have hch := charged_base (L := 2 * L₀) hβ.le h1u hu.le hu1 (by omega : 2 ≤ L₀)
    have hsh : share N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ≤ 3 * (quarkLink N β ^ (2 * L₀)) ^ (L₀ - 2) := by
      unfold share
      rw [div_le_iff₀ hZ]
      have h5 : 1 ≤ 3 * boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := by linarith
      have h6 : 0 ≤ (quarkLink N β ^ (2 * L₀)) ^ (L₀ - 2) := pow_nonneg (pow_nonneg hu.le _) _
      nlinarith
    have e1 : (quarkLink N β ^ (2 * L₀)) ^ (L₀ - 2) = exp (-(E * (2 * L₀ * (L₀ - 2)))) := by
      rw [← hE, ← exp_nat_mul, ← exp_nat_mul]; congr 1
      rw [Nat.cast_sub (by omega : 2 ≤ L₀)]; push_cast; ring
    rw [div_le_iff₀ (by linarith)]
    refine hsh.trans ?_
    rw [e1]
    have e2 : exp (-((1 - ε) * E * (2 * L₀ ^ 2))) = exp (-(E * (2 * L₀ * (L₀ - 2)))) * exp (E * (2 * L₀ * (ε * L₀ - 2))) := by rw [← exp_add]; congr 1; ring
    have h7 : exp E ≤ exp (E * (2 * L₀ * (ε * L₀ - 2))) := exp_le_exp.2 (le_mul_of_one_le_right (by linarith) (by nlinarith))
    rw [e2]
    have h8 := exp_pos (-(E * (2 * L₀ * (L₀ - 2))))
    have h9 : 288 * (15 / 16) ≤ exp (E * (2 * L₀ * (ε * L₀ - 2))) * (1 - boxDefect N β L₀) := mul_le_mul (hexp.trans h7) hv1 (by norm_num) (exp_pos _).le
    have h10 := mul_le_mul_of_nonneg_left ((by norm_num : (3 : ℝ) ≤ 288 * (15 / 16)).trans h9) h8.le
    calc 3 * exp (-(E * (2 * L₀ * (L₀ - 2)))) = exp (-(E * (2 * L₀ * (L₀ - 2)))) * 3 := mul_comm _ _
      _ ≤ _ := h10
      _ = _ := by ring

/-- **The twist costs its area**, a quark link for each plaquette up to `ε`, with every plaquette in. -/
theorem twist_area {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ β, 0 < β → β ≤ β₀ → ∀ k : ℕ,
    share N β (2 ^ k * L₀) (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀) ≤ exp (-((1 - ε) * quarkCost N β * (((2 ^ k * L₀ : ℕ) : ℝ) * ((2 * (2 ^ k * L₀) : ℕ) : ℝ)))) := by
  obtain ⟨β₀, h0, -, L₀, h3, h⟩ := first_box hε hε1
  refine ⟨β₀, h0, L₀, h3, fun N _ hN β hβ hb k => ?_⟩
  obtain ⟨-, -, hd, hx⟩ := h N hN β hβ hb
  have hL₀ : 2 ≤ L₀ := by omega
  have hv0 := RH.ToricCode.boxDefect_nonneg' N hβ.le hL₀
  have hs := (charged_slab hβ.le hL₀ hv0 hd (purity_of_defect (N := N) (β := β)) k).1
  have hx0 : 0 ≤ share N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) / (1 - boxDefect N β L₀) := div_nonneg (share_nonneg hβ.le hL₀ _ _ _) (by linarith)
  calc _ ≤ _ := hs
    _ ≤ 1 * (share N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) / (1 - boxDefect N β L₀)) ^ 4 ^ k := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hx0 _)
    _ ≤ exp (-((1 - ε) * quarkCost N β * (2 * L₀ ^ 2))) ^ 4 ^ k := by rw [one_mul]; exact pow_le_pow_left₀ hx0 hx _
    _ = _ := by
        rw [← exp_nat_mul]; congr 1; push_cast
        rw [show (4 : ℝ) ^ k = (2 ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]; ring

/-! ### The mass of the twist -/

/-- Over twice the period the box gains at most the norm of the step for each step. -/
theorem boxZ_double_le_norm (hβ : 0 ≤ β) {t : ℕ} (ht : 2 ≤ t) (a b c : ℕ) :
    boxZ N β (2 * t) a b c ≤ ‖kerOp (linkHaar N (Fin a × Fin b × Fin c)) (siteKernel N (sliceSh a b c) β)‖ ^ t * boxZ N β t a b c := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  set T := kerOp (linkHaar N (Fin a × Fin b × Fin c)) (siteKernel N (sliceSh a b c) β)
  obtain ⟨ι, -, e, lam, he, hs⟩ := hasSum_eigenvalues (linkHaar N (Fin a × Fin b × Fin c)) (K := siteKernel N (sliceSh a b c) β) (siteKernel_symm _ β)
  have hnn : ∀ i, 0 ≤ lam i := fun i => by
    have h := siteKernel_nonneg (sliceSh a b c) hβ (e i)
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
    simpa using h
  have hle : ∀ i, lam i ≤ ‖T‖ := fun i => by
    have h : ‖T (e i)‖ ≤ ‖T‖ * ‖e i‖ := T.le_opNorm (e i)
    rw [show T (e i) = lam i • e i from he i, norm_smul, e.orthonormal.1 i, mul_one, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hZ : ∀ m, 2 ≤ m → HasSum (fun i => lam i ^ m) (boxZ N β m a b c) := fun m hm => by
    have : NeZero m := ⟨by omega⟩
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hm
    have h := hs j
    rw [← trZ_eq_cyclic, ← hj, ← boxZ_eq_trZ] at h
    exact h
  refine hasSum_le (fun i => ?_) (hZ (2 * t) (by omega)) ((hZ t ht).mul_left (‖T‖ ^ t))
  rw [two_mul, pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hnn i) (hle i) t) (pow_nonneg (hnn i) t)

/-- **The twist grows**: on the slice `A × 2L₀ × 2L₀`, `A = 2^(k+1) L₀`, a charged state has at most `(16/15) e^{-(1-ε) E A}` of the vacuum's eigenvalue. Its mass is at least one quark link for each unit of the side, up to `ε`, for every `k`. -/
theorem twist_grows {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ β, 0 < β → β ≤ β₀ → ∀ k : ℕ,
    ∀ f : L2 (linkHaar N (Fin (2 * (2 ^ k * L₀)) × Fin (2 * L₀) × Fin (2 * L₀))), f ≠ 0 → (boxTwistN N β (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀)).proj f = 0 → ∀ l : ℝ, 0 ≤ l →
      kerOp _ (siteKernel N (sliceSh (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀)) β) f = l • f →
        l ≤ 16 / 15 * exp (-((1 - ε) * quarkCost N β * ((2 * (2 ^ k * L₀) : ℕ) : ℝ))) * ‖kerOp (linkHaar N (Fin (2 * (2 ^ k * L₀)) × Fin (2 * L₀) × Fin (2 * L₀))) (siteKernel N (sliceSh (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀)) β)‖ := by
  obtain ⟨β₀, h0, -, L₀, h3, h⟩ := first_box hε hε1
  refine ⟨β₀, h0, L₀, h3, fun N _ hN β hβ hb k f hf0 hp l hl hf => ?_⟩
  obtain ⟨-, -, hd, hx⟩ := h N hN β hβ hb
  have hL₀ : 2 ≤ L₀ := by omega
  have hv0 := RH.ToricCode.boxDefect_nonneg' N hβ.le hL₀
  obtain ⟨hs, hpur⟩ := charged_slab hβ.le hL₀ hv0 hd (purity_of_defect (N := N) (β := β)) k
  have hx0 : 0 ≤ share N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) / (1 - boxDefect N β L₀) := div_nonneg (share_nonneg hβ.le hL₀ _ _ _) (by linarith)
  set t := 2 ^ k * L₀ with ht
  have ht2 : 2 ≤ t := hL₀.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
  have : NeZero t := ⟨by omega⟩
  set T := kerOp (linkHaar N (Fin (2 * t) × Fin (2 * L₀) × Fin (2 * L₀))) (siteKernel N (sliceSh (2 * t) (2 * L₀) (2 * L₀)) β) with hT
  set y := exp (-((1 - ε) * quarkCost N β * ((2 * t : ℕ) : ℝ))) with hy
  have hZ := boxZ_pos' (N := N) (β := β) t (2 * t) (2 * L₀) (2 * L₀)
  -- the share, as a power of `y`
  have hsh : share N β t (2 * t) (2 * L₀) (2 * L₀) ≤ y ^ t := by
    calc _ ≤ _ := hs
      _ ≤ 1 * (share N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) / (1 - boxDefect N β L₀)) ^ 4 ^ k := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hx0 _)
      _ ≤ exp (-((1 - ε) * quarkCost N β * (2 * L₀ ^ 2))) ^ 4 ^ k := by rw [one_mul]; exact pow_le_pow_left₀ hx0 hx _
      _ = _ := by
          rw [hy, ← exp_nat_mul, ← exp_nat_mul]; congr 1; rw [ht]; push_cast
          rw [show (4 : ℝ) ^ k = (2 ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]; ring
  have h1 : l ^ t ≤ chargedZ N β t (2 * t) (2 * L₀) (2 * L₀) := by
    have h2 := pow_le_charged (boxTwistN N β (2 * t) (2 * L₀) (2 * L₀)) (NeZero.pos N) (siteKernel_symm _ β) (siteKernel_nonneg _ hβ.le) hf0 hp hf ht2
    rw [← boxZ_eq_trZ] at h2; exact h2
  have h2 : chargedZ N β t (2 * t) (2 * L₀) (2 * L₀) ≤ y ^ t * boxZ N β t (2 * t) (2 * L₀) (2 * L₀) := by
    unfold share at hsh; rwa [div_le_iff₀ hZ] at hsh
  have h4 : boxZ N β t (2 * t) (2 * L₀) (2 * L₀) ≤ 16 / 15 * ‖T‖ ^ t := by
    have h5 := boxZ_double_le_norm (N := N) hβ.le ht2 (2 * t) (2 * L₀) (2 * L₀)
    rw [le_div_iff₀ (by positivity)] at hpur
    have h6 : (15 / 16) * boxZ N β t (2 * t) (2 * L₀) (2 * L₀) * boxZ N β t (2 * t) (2 * L₀) (2 * L₀) ≤ ‖T‖ ^ t * boxZ N β t (2 * t) (2 * L₀) (2 * L₀) := by nlinarith [sq_nonneg (boxZ N β t (2 * t) (2 * L₀) (2 * L₀))]
    have := le_of_mul_le_mul_right h6 hZ
    linarith
  have hy0 : 0 < y := exp_pos _
  refine le_of_pow_le_pow_left₀ (n := t) (by omega) (by positivity) ?_
  calc l ^ t ≤ y ^ t * boxZ N β t (2 * t) (2 * L₀) (2 * L₀) := h1.trans h2
    _ ≤ y ^ t * (16 / 15 * ‖T‖ ^ t) := mul_le_mul_of_nonneg_left h4 (pow_nonneg hy0.le t)
    _ = 16 / 15 * (y ^ t * ‖T‖ ^ t) := by ring
    _ ≤ (16 / 15) ^ t * (y ^ t * ‖T‖ ^ t) := mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
    _ = _ := by rw [mul_pow, mul_pow]; ring

/-! ### There are charged states -/

/-- The straight quark line round the slice, over the weight of the spatial plaquettes. -/
def lineOver (N L : ℕ) [NeZero N] [NeZero L] (β : ℝ) : C(SliceConfig N L, ℝ) :=
  ⟨fun U => loop (qt N) (linePath L L) (fun l => U l.1 l.2) / dC N L β U,
    ((loop (qt N) (linePath L L)).continuous.comp (continuous_pi fun l => (continuous_apply l.2).comp (continuous_apply l.1))).div (dC N L β).continuous fun U => (dC_pos β U).ne'⟩

/-- **The charged sector is not empty**, on the cube of every side, for `N ≥ 3`, `0 < β ≤ 1/2`. -/
theorem charged_pos (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 2) {t : ℕ} (ht : 2 ≤ t) : 0 < chargedZ N β t L L L := by
  set τ := cubeTwist N L β
  have hn : 0 < N := NeZero.pos N
  have hu := quarkLink_pos hN hβ hb
  set g := lineOver N L β with hg
  have hD : ∀ U, dC N L β U ≠ 0 := fun U => (dC_pos β U).ne'
  have hDg : ∀ U, (dC N L β * g) U = loop (qt N) (linePath L L) (fun l => U l.1 l.2) := fun U => by
    show dC N L β U * (loop (qt N) (linePath L L) (fun l => U l.1 l.2) / dC N L β U) = _
    rw [mul_div_cancel₀ _ (hD U)]
  have hflat : flat (dC N L β * g) = loop (qt N) (linePath L L) := by ext z; exact hDg fun x i => z (x, i)
  have gauge : ∀ h U, (dC N L β * g) (sliceRotate h U) = (dC N L β * g) U := fun h U => by
    rw [hDg, hDg]; exact gaugeInv_line qt_conj h fun l => U l.1 l.2
  have hact : ∀ U, act (sliceHaar N L) (transferKernel N L β) g U = dC N L β U * (top N L β * (quarkLink N β ^ L * loop (qt N) (linePath L L) fun l => U l.1 l.2)) := fun U => by
    rw [act_transfer, kinetic_eq hβ.le gauge, hflat, quark_orbit β (linePath_nodup (L := L) le_rfl), linePath_length]; rfl
  -- its turns add to zero
  have turns : ∀ U, ∑ j ∈ Finset.range N, g ((⇑τ.κ)^[j] U) = 0 := fun U => by
    have h1 := (first_twist (L := L) hN hβ hb).2
    have h2 : ∀ j, g ((⇑τ.κ)^[j] U) = loop (qt N) (linePath L L) (RH.PrimeOrbits.flip (centre N ^ j) fun l => U l.1 l.2) / dC N L β U := fun j => by
      have h3 := flat_flip (β := β) (dC N L β * g) j fun l => U l.1 l.2
      rw [hflat] at h3
      rw [h3]
      show g ((⇑τ.κ)^[j] U) = (dC N L β ((⇑τ.κ)^[j] U) * g ((⇑τ.κ)^[j] U)) / dC N L β U
      rw [cube_iterate, dC_turn _ (centre_pow_comm j), mul_div_cancel_left₀ _ (hD U)]
    simp only [h2]
    rw [← Finset.sum_div]
    obtain ⟨n, hn'⟩ : ∃ n, L = n + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
    have e : ∀ k, loop (qt N) (linePath L L) (RH.PrimeOrbits.flip (centre N ^ k) fun l => U l.1 l.2) = qt N (centre N ^ k * hol (fun l => U l.1 l.2) (linePath L L)) := fun k => by
      have := hol_line_flip (centre N ^ k) (fun l : Lk L => U l.1 l.2) n (by omega)
      rw [← hn'] at this
      rw [loop_apply, this]
    simp only [e]
    rw [quark_turns (by omega), zero_div]
  have hproj : τ.proj (cls (sliceHaar N L) g) = 0 := by
    have hJ : ∀ᵐ y ∂sliceHaar N L, ∀ j : ℕ, ((τ.J ^ j) (cls (sliceHaar N L) g)) y = g ((⇑τ.κ)^[j] y) := ae_all_iff.2 fun j => by
      have hq : Measure.QuasiMeasurePreserving (⇑τ.κ)^[j] (sliceHaar N L) (sliceHaar N L) := (τ.mp.iterate j).quasiMeasurePreserving
      filter_upwards [τ.J_pow_ae j (cls (sliceHaar N L) g), hq.ae_eq_comp (cls_ae (sliceHaar N L) g)] with y h2 h3
      rw [h2]; exact h3
    rw [τ.proj_apply]
    have h0 : ∑ j ∈ Finset.range N, (τ.J ^ j) (cls (sliceHaar N L) g) = 0 := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N) fun j => (τ.J ^ j) (cls (sliceHaar N L) g), hJ, Lp.coeFn_zero ℝ 2 (sliceHaar N L)] with y h1 h2 h3
      rw [h1, h3]; simp only [h2]; exact turns y
    rw [h0, smul_zero]
  -- the step does not kill it
  have hform : 0 < inner ℝ (cls (sliceHaar N L) g) (kerOp (sliceHaar N L) (cker τ) (cls (sliceHaar N L) g)) := by
    rw [kerOp_cker, hproj, map_zero, sub_zero, ← cls_act, inner_cls]
    have e : ∀ U, g U * act (sliceHaar N L) (transferKernel N L β) g U = top N L β * quarkLink N β ^ L * (loop (qt N) (linePath L L) fun l => U l.1 l.2) ^ 2 := fun U => by
      rw [hact]
      show loop (qt N) (linePath L L) (fun l => U l.1 l.2) / dC N L β U * _ = _
      have := hD U
      field_simp
    simp only [e]
    rw [integral_const_mul]
    refine mul_pos (mul_pos (top_pos β) (pow_pos hu L)) ?_
    have h2 := nrm_flat (dC N L β * g)
    rw [hflat] at h2
    simp only [hDg] at h2
    rw [← h2]; exact nrm_loop_pos qt_one_ne _
  obtain ⟨ι, -, e, lam, he, hs⟩ := hasSum_eigenvalues (sliceHaar N L) (K := cker τ) (cker_symm τ (transferKernel_symm β))
  have hnn : ∀ i, 0 ≤ lam i := fun i => by
    have h := cker_nonneg τ hn (fun f => transfer_nonneg N L hβ.le f) (e i)
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
    simpa using h
  obtain ⟨i, hi⟩ : ∃ i, lam i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := e.hasSum_inner_mul_inner (cls (sliceHaar N L) g) (kerOp (sliceHaar N L) (cker τ) (cls (sliceHaar N L) g))
    have h2 : ∀ i, inner ℝ (e i) (kerOp (sliceHaar N L) (cker τ) (cls (sliceHaar N L) g)) = 0 := fun i => by
      have h3 : inner ℝ (kerOp (sliceHaar N L) (cker τ) (e i)) (cls (sliceHaar N L) g) = inner ℝ (e i) (kerOp (sliceHaar N L) (cker τ) (cls (sliceHaar N L) g)) :=
        kerOp_symm (sliceHaar N L) (cker_symm τ (transferKernel_symm β)) (e i) _
      rw [← h3, he, hcon i, zero_smul, inner_zero_left]
    simp only [h2, mul_zero] at h1
    exact hform.ne' (h1.unique hasSum_zero)
  have : NeZero t := ⟨by omega⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' ht
  have h := hs j
  rw [← trZ_eq_cyclic, trZ_cker τ hn, ← hj] at h
  rw [chargedZ_cube]
  exact (pow_pos ((hnn i).lt_of_ne' hi) t).trans_le (le_hasSum h i fun j _ => pow_nonneg (hnn j) t)

/-- And on every box `t × a × b × b` with a cube `b³` in it. -/
theorem charged_pos_box (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 2) {t a b : ℕ} (ht : 2 ≤ t) (ha : 2 ≤ a) (hb2 : 2 ≤ b) : 0 < chargedZ N β t a b b := by
  have : NeZero b := ⟨by omega⟩
  have h1 : 0 < chargedZ N β a b b b := charged_pos (L := b) hN hβ hb ha
  rw [chargedZ_swap (by omega) (by omega)] at h1
  exact spectral_pos (spectral_chargedZ hβ.le a b b) hb2 ht h1

/-- **The angle of the twist climbs with its area**: the hole with the horizons `boxZ - chargedZ` and `chargedZ` has an angle of at least half a quark link for each plaquette, up to `ε`, for every `k`. -/
theorem twist_angle {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ β, 0 < β → β ≤ β₀ → ∀ k : ℕ,
    ((1 - ε) * quarkCost N β * (((2 ^ k * L₀ : ℕ) : ℝ) * ((2 * (2 ^ k * L₀) : ℕ) : ℝ)) - log 2) / 2 ≤
      fluxOff (boxZ N β (2 ^ k * L₀) (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀)) (chargedZ N β (2 ^ k * L₀) (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀)) := by
  obtain ⟨β₁, h1, hb1, L₀, h3, h⟩ := first_box hε hε1
  refine ⟨β₁, h1, L₀, h3, fun N _ hN β hβ hb k => ?_⟩
  obtain ⟨hE, hbig, hd, hx⟩ := h N hN β hβ hb
  have hL₀ : 2 ≤ L₀ := by omega
  have hv0 := RH.ToricCode.boxDefect_nonneg' N hβ.le hL₀
  have hs := (charged_slab hβ.le hL₀ hv0 hd (purity_of_defect (N := N) (β := β)) k).1
  have hx0 : 0 ≤ share N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) / (1 - boxDefect N β L₀) := div_nonneg (share_nonneg hβ.le hL₀ _ _ _) (by linarith)
  have hk : 2 ≤ 2 ^ k * L₀ := hL₀.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
  have e4 : ((1 - ε) * quarkCost N β * (((2 ^ k * L₀ : ℕ) : ℝ) * ((2 * (2 ^ k * L₀) : ℕ) : ℝ))) = 4 ^ k * ((1 - ε) * quarkCost N β * (2 * L₀ ^ 2)) := by
    push_cast
    rw [show (4 : ℝ) ^ k = (2 ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]; ring
  have h4k : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  refine charged_angle (charged_pos_box hN hβ (hb.trans hb1) hk (by omega) (by omega)) ?_ ?_
  · rw [e4]; have := log_two_lt_d9; nlinarith
  · calc _ ≤ _ := hs
      _ ≤ 1 * (share N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) / (1 - boxDefect N β L₀)) ^ 4 ^ k := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hx0 _)
      _ ≤ exp (-((1 - ε) * quarkCost N β * (2 * L₀ ^ 2))) ^ 4 ^ k := by rw [one_mul]; exact pow_le_pow_left₀ hx0 hx _
      _ = _ := by rw [e4, ← exp_nat_mul]; congr 1; push_cast; ring

end RH.ColourClimb

end
