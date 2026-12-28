import Vendor.Whole.Dec27.PastExtremal.EntryMult
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.YangMillsAtLevel167
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.Theorem_YM2
import Vendor.Whole.Dec18.SethWilsonNotes.BrandtLoops

/-!
# Serre's law for the supersingular networks, wired

Tom, 2026-12-28: "okay that should be big and iwre and discharge a bunch fo stuff".

`EntryMult.serreMoments_supersingular` proves Serre's equidistribution for the supersingular networks of every level, at
every prime `ℓ`. What it discharges in the tree:

* **The traces** (`traceLimit_supersingular`): `Tr p_k(T_ℓ)/h → [k even]` on the networks of `ramanujan_every_level`, the
  form in which Eichler's trace formula speaks (the thesis's `EichlerTraceTower` asked a simplified, false form of it).
* **The closed walks** (`walks_two`, `walks_four`; at `ℓ = 2`, `walks_six_two`, `walks_eight_two`): the number of closed walks
  of length `2k` on the network, divided by the number of classes, tends to the count on the `(ℓ + 1)`-regular tree:
  `ℓ + 1`, `(ℓ + 1)(2ℓ + 1)`, and at `ℓ = 2` the thesis's `3, 15, 87, 543` (`Theorem_YM2.tree_walks_q2_len*`, there
  measured, receipt 067).
* **The waves' chain** (`networkDense_supersingular`, `closure_networkVals`, `rp_iff_supersingular`): `NetworkDense ℓ` at
  every prime, the closure of the network values is exactly the band, and `rp_iff_network_limits` holds with no
  hypothesis (a restatement of Ramanujan–Petersson, as `Serre.lean` says).
* **The thesis's continuum limit** (`continuumLimit_genuine`): the thesis (ch. 15, `YMClosure.YangMillsAtLevel167`) states
  Serre 1997 for the vertical tower only as `ContinuumLimitExists q := ∃ S, S = RamanujanBand q`, true by `rfl`, and
  `YM_2_1_spectral_convergence` as `√q > 0`. The genuine statement holds: at every prime `q`, `SerreMoments q`, and the
  closure of the network values is `RamanujanBand q`; at `q = 3` (`yangMillsIsogenyDegree`) in particular.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

noncomputable section

open AlgebraicCurve ModularCurve Filter Topology

namespace RH.SerreLaw

open RH.PastExtremal RH.PastExtremal.SupersingularSerre RH.PastExtremal.TraceBound RH.PastExtremal.EntryMult
  RH.GapSurvival RH.WaveDoors

/-! ## The traces -/

theorem card_tendsto (ℓ : Nat.Primes) :
    Tendsto (fun j => (Fintype.card (vert ℓ j) : ℝ)) atTop atTop := by
  have hℓ2 : 2 ≤ (ℓ : ℕ) := ℓ.2.two_le
  have hlev : Tendsto (level ℓ) atTop atTop :=
    tendsto_atTop_mono (fun j => le_trans (show id j ≤ j + ℓ + 5 by simp; omega) (le_level ℓ j)) tendsto_id
  refine tendsto_atTop_mono (fun j => card_ssPlaces_ge (le_trans (by omega) (le_level ℓ j)) (fld ℓ j)) ?_
  have : Tendsto (fun j => ((level ℓ j : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hlev
  have h0 := (tendsto_atTop_add_const_right atTop (-1 : ℝ) this).atTop_div_const (by norm_num : (0 : ℝ) < 12)
  refine h0.congr fun j => ?_
  ring

theorem loops_supersingular (ℓ : Nat.Primes) (m : ℕ) (hm : 1 ≤ m) :
    ∃ D : ℕ, ∀ᶠ j in atTop,
      (Finset.univ.filter fun x => cycMat ((ℓ : ℕ) : ℝ) (cntMat (net ℓ j)) m x x ≠ 0).card ≤ D := by
  have hℓ2 : 2 ≤ (ℓ : ℕ) := ℓ.2.two_le
  haveI : NeZero (ℓ : ℕ) := ⟨ℓ.2.ne_zero⟩
  have hlev : Tendsto (level ℓ) atTop atTop :=
    tendsto_atTop_mono (fun j => le_trans (show id j ≤ j + ℓ + 5 by simp; omega) (le_level ℓ j)) tendsto_id
  haveI : NeZero ((ℓ : ℕ) ^ m) := ⟨pow_ne_zero _ ℓ.2.ne_zero⟩
  obtain ⟨data⟩ := nonempty_modularPolynomialData ((ℓ : ℕ) ^ m)
  refine ⟨(diagPoly data).natDegree, ?_⟩
  filter_upwards [hlev.eventually_gt_atTop ((diagPoly data).leadingCoeff.natAbs)] with j hj
  rw [cntMat_net]
  have hp5 : 5 ≤ level ℓ j := le_trans (by omega) (le_level ℓ j)
  have h2 : 2 ≤ (ℓ : ℕ) ^ m := le_trans hℓ2 (Nat.le_self_pow (by omega) ℓ)
  obtain ⟨hD0, hDdeg⟩ := SquareDiag.diagPoly_map_of_lt h2 data (fld ℓ j) (level ℓ j) hj
  set D := (diagPoly data).map (Int.castRingHom (fld ℓ j))
  set S := Finset.univ.filter fun x =>
    cycMat ((ℓ : ℕ) : ℝ) (ssCnt (level ℓ j) (fld ℓ j) ℓ (integralα ℓ j) (integralβ ℓ j)) m x x ≠ 0
  have hℓp : (ℓ : ℕ) ≠ level ℓ j := by have := le_level ℓ j; omega
  have hmaps : ∀ x ∈ S, x.1.evalAt (jGeomGen (fld ℓ j) 1) ∈ D.roots.toFinset := fun x hx =>
    Multiset.mem_toFinset.2 ((Polynomial.mem_roots hD0).2
      (cycDiag_at (level_prime ℓ j) hp5 (vring ℓ j) (vring_spec ℓ j) ℓ.2 hℓp (integralα ℓ j) (integralβ ℓ j) m data x
        hm (Finset.mem_filter.1 hx).2))
  have hinj : Set.InjOn (fun x : vert ℓ j => x.1.evalAt (jGeomGen (fld ℓ j) 1)) S :=
    fun x _ y _ h => Subtype.ext (ss_evalAt_injOn hp5 x.2 y.2 h)
  calc S.card ≤ D.roots.toFinset.card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ ≤ D.roots.card := Multiset.toFinset_card_le _
    _ ≤ D.natDegree := Polynomial.card_roots' D
    _ = (diagPoly data).natDegree := hDdeg

/-- **Eichler's trace limit on the supersingular networks**: `Tr p_k(T_ℓ)/h → 1` for even `k`, `0` for odd `k`. -/
theorem traceLimit_supersingular (ℓ : Nat.Primes) (k : ℕ) :
    Tendsto (fun j => (Fintype.card (vert ℓ j) : ℝ)⁻¹ * (heckeMat ((ℓ : ℕ) : ℝ) (cntMat (net ℓ j)) k).trace) atTop
      (𝓝 (if Even k then 1 else 0)) :=
  trace_limit_of_loops (net ℓ) (fun j => (Classical.choose_spec (exists_net ℓ j)).1) (card_tendsto ℓ)
    (loops_supersingular ℓ) k

/-! ## The closed walks -/

/-- The normalized number of closed walks of length `k` on the network at the `j`-th level. -/
def walks (ℓ : Nat.Primes) (k j : ℕ) : ℝ := (Fintype.card (vert ℓ j) : ℝ)⁻¹ * ((cntMat (net ℓ j)) ^ k).trace

theorem const_card (ℓ : Nat.Primes) (c : ℝ) :
    Tendsto (fun j => (Fintype.card (vert ℓ j) : ℝ)⁻¹ * (c * (Fintype.card (vert ℓ j) : ℝ))) atTop (𝓝 c) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(card_tendsto ℓ).eventually_gt_atTop 0] with j hj
  field_simp

theorem tr_nsmul_one (ℓ : Nat.Primes) (j n : ℕ) :
    ((n • (1 : Matrix (vert ℓ j) (vert ℓ j) ℝ)).trace) = (n : ℝ) * (Fintype.card (vert ℓ j) : ℝ) := by
  rw [Matrix.trace_smul, Matrix.trace_one, nsmul_eq_mul]

theorem tr_nsmul (ℓ : Nat.Primes) (j n : ℕ) (M : Matrix (vert ℓ j) (vert ℓ j) ℝ) :
    (n • M).trace = (n : ℝ) * M.trace := by
  rw [Matrix.trace_smul, nsmul_eq_mul]

/-- **Closed walks of length 2**: `Tr T_ℓ²/h → ℓ + 1`. -/
theorem walks_two (ℓ : Nat.Primes) : Tendsto (walks ℓ 2) atTop (𝓝 (((ℓ : ℕ) : ℝ) + 1)) := by
  have h2 := traceLimit_supersingular ℓ 2
  rw [if_pos (by decide)] at h2
  have hlim := h2.add (const_card ℓ ((ℓ : ℕ) : ℝ))
  rw [add_comm (1 : ℝ)] at hlim
  refine hlim.congr fun j => ?_
  unfold walks
  have e : cntMat (net ℓ j) ^ 2 = heckeMat (((ℓ : ℕ) : ℝ)) (cntMat (net ℓ j)) 2 + (ℓ : ℕ) • 1 := by
    simp only [heckeMat, Nat.cast_smul_eq_nsmul]
    noncomm_ring
  rw [e, Matrix.trace_add, tr_nsmul_one, mul_add]

/-- **Closed walks of length 4**: `Tr T_ℓ⁴/h → (ℓ + 1)(2ℓ + 1)`. -/
theorem walks_four (ℓ : Nat.Primes) :
    Tendsto (walks ℓ 4) atTop (𝓝 ((((ℓ : ℕ) : ℝ) + 1) * (2 * ((ℓ : ℕ) : ℝ) + 1))) := by
  set q : ℝ := ((ℓ : ℕ) : ℝ)
  have h4 := traceLimit_supersingular ℓ 4
  rw [if_pos (by decide)] at h4
  have hlim := (h4.add ((walks_two ℓ).const_mul (3 * q))).sub (const_card ℓ (q ^ 2))
  rw [show (1 : ℝ) + 3 * q * (q + 1) - q ^ 2 = (q + 1) * (2 * q + 1) by ring] at hlim
  refine hlim.congr fun j => ?_
  unfold walks
  have e : cntMat (net ℓ j) ^ 4 = heckeMat q (cntMat (net ℓ j)) 4 + (3 * q) • (cntMat (net ℓ j) ^ 2) -
      (q * q) • (1 : Matrix (vert ℓ j) (vert ℓ j) ℝ) := by
    simp only [heckeMat, pow_succ', pow_zero, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_smul, smul_sub,
      smul_smul]
    module
  rw [e, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    smul_eq_mul]
  ring

/-- The prime `2`. -/
def two : Nat.Primes := ⟨2, Nat.prime_two⟩

theorem two_coe : ((two : ℕ) : ℝ) = 2 := by simp [two]

/-- **Closed walks of length 6 at `ℓ = 2`**: `Tr T₂⁶/h → 87`, the thesis's `tree_walks_q2_len6`. -/
theorem walks_six_two :
    Tendsto (walks two 6) atTop (𝓝 (Framework.YMClosure.Theorem_YM2.tree_walks_q2_len6 : ℝ)) := by
  have h6 := traceLimit_supersingular two 6
  rw [if_pos (by decide)] at h6
  have hlim := ((h6.add ((walks_four two).const_mul 10)).sub ((walks_two two).const_mul 24)).add (const_card two 8)
  rw [show (1 : ℝ) + 10 * ((((two : ℕ) : ℝ) + 1) * (2 * ((two : ℕ) : ℝ) + 1)) - 24 * (((two : ℕ) : ℝ) + 1) + 8 =
      (Framework.YMClosure.Theorem_YM2.tree_walks_q2_len6 : ℝ) by
    rw [two_coe]; simp [Framework.YMClosure.Theorem_YM2.tree_walks_q2_len6]; norm_num] at hlim
  refine hlim.congr fun j => ?_
  unfold walks
  have e : cntMat (net two j) ^ 6 = heckeMat (((two : ℕ) : ℝ)) (cntMat (net two j)) 6 +
      10 • cntMat (net two j) ^ 4 - 24 • cntMat (net two j) ^ 2 + 8 • 1 := by
    rw [two_coe]
    simp only [heckeMat, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Nat.cast_smul_eq_nsmul]
    noncomm_ring
  rw [e, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_add, tr_nsmul_one, tr_nsmul, tr_nsmul]
  push_cast
  ring

/-- **Closed walks of length 8 at `ℓ = 2`**: `Tr T₂⁸/h → 543`, the thesis's `tree_walks_q2_len8`. -/
theorem walks_eight_two :
    Tendsto (walks two 8) atTop (𝓝 (Framework.YMClosure.Theorem_YM2.tree_walks_q2_len8 : ℝ)) := by
  have h8 := traceLimit_supersingular two 8
  rw [if_pos (by decide)] at h8
  have h6 := walks_six_two
  have hlim := (((h8.add (h6.const_mul 14)).sub ((walks_four two).const_mul 60)).add
    ((walks_two two).const_mul 80)).sub (const_card two 16)
  rw [show (1 : ℝ) + 14 * (Framework.YMClosure.Theorem_YM2.tree_walks_q2_len6 : ℝ) -
      60 * ((((two : ℕ) : ℝ) + 1) * (2 * ((two : ℕ) : ℝ) + 1)) + 80 * (((two : ℕ) : ℝ) + 1) - 16 =
      (Framework.YMClosure.Theorem_YM2.tree_walks_q2_len8 : ℝ) by
    rw [two_coe]; simp [Framework.YMClosure.Theorem_YM2.tree_walks_q2_len6,
      Framework.YMClosure.Theorem_YM2.tree_walks_q2_len8]; norm_num] at hlim
  refine hlim.congr fun j => ?_
  unfold walks
  have e : cntMat (net two j) ^ 8 = heckeMat (((two : ℕ) : ℝ)) (cntMat (net two j)) 8 +
      14 • cntMat (net two j) ^ 6 - 60 • cntMat (net two j) ^ 4 + 80 • cntMat (net two j) ^ 2 - 16 • 1 := by
    rw [two_coe]
    simp only [heckeMat, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Nat.cast_smul_eq_nsmul]
    noncomm_ring
  rw [e, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_add, tr_nsmul_one, tr_nsmul, tr_nsmul,
    tr_nsmul]
  push_cast
  ring

/-! ## The Ihara zeta of the networks -/

/-- **The closed cycles of the network's Ihara zeta.** For a `(q + 1)`-regular graph with `h` vertices and adjacency
eigenvalues `λᵢ`, Ihara–Bass (`RH.IharaKM.extended_ihara_vendored`, trivial twist) gives
`log Z(u) = Σ_m N_m u^m/m` with `N_m = Σᵢ (αᵢ^m + βᵢ^m) + [m even](q − 1)h`, `αᵢ + βᵢ = λᵢ`, `αᵢβᵢ = q`
(`RH.BrandtLoops.ihPow`, `ihPow_roots`). Here with the network's eigenvalues. -/
def iharaCycles (ℓ : Nat.Primes) (m j : ℕ) : ℝ :=
  ∑ i, RH.BrandtLoops.ihPow ((ℓ : ℕ) : ℝ) (netEig (net ℓ j) i) m +
    (if Even m then (((ℓ : ℕ) : ℝ) - 1) * (Fintype.card (vert ℓ j) : ℝ) else 0)

theorem sum_ihPow (ℓ : Nat.Primes) (m j : ℕ) :
    ∑ i, RH.BrandtLoops.ihPow ((ℓ : ℕ) : ℝ) (netEig (net ℓ j) i) (m + 2) =
      (heckeMat ((ℓ : ℕ) : ℝ) (cntMat (net ℓ j)) (m + 2)).trace -
        ((ℓ : ℕ) : ℝ) * (heckeMat ((ℓ : ℕ) : ℝ) (cntMat (net ℓ j)) m).trace := by
  simp_rw [RH.BrandtLoops.ihPow_eq_hecke, ← heckePow_eq_heckeSeq]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_heckePow_netEig, sum_heckePow_netEig]

/-- **The networks have few cycles**: `N_m/h → 0` for every `m ≥ 2`. The normalized Ihara zeta of the supersingular
networks tends to the tree's, which has none. -/
theorem iharaCycles_small (ℓ : Nat.Primes) (m : ℕ) :
    Tendsto (fun j => (Fintype.card (vert ℓ j) : ℝ)⁻¹ * iharaCycles ℓ (m + 2) j) atTop (𝓝 0) := by
  set q : ℝ := ((ℓ : ℕ) : ℝ)
  have hA := traceLimit_supersingular ℓ (m + 2)
  have hB := traceLimit_supersingular ℓ m
  have hev : Even (m + 2) ↔ Even m := by simp [Nat.even_add]
  by_cases he : Even m
  · rw [if_pos (hev.2 he)] at hA
    rw [if_pos he] at hB
    have hlim := (hA.sub (hB.const_mul q)).add (const_card ℓ (q - 1))
    rw [show (1 : ℝ) - q * 1 + (q - 1) = 0 by ring] at hlim
    refine hlim.congr fun j => ?_
    unfold iharaCycles
    rw [if_pos (hev.2 he), sum_ihPow]
    ring
  · rw [if_neg (fun h => he (hev.1 h))] at hA
    rw [if_neg he] at hB
    have hlim := hA.sub (hB.const_mul q)
    rw [show (0 : ℝ) - q * 0 = 0 by ring] at hlim
    refine hlim.congr fun j => ?_
    unfold iharaCycles
    rw [if_neg (fun h => he (hev.1 h)), sum_ihPow]
    ring

/-- **And `N_1/h → 0`**: the loops, `Σ λᵢ = Tr T_ℓ`. -/
theorem iharaCycles_one (ℓ : Nat.Primes) :
    Tendsto (fun j => (Fintype.card (vert ℓ j) : ℝ)⁻¹ * iharaCycles ℓ 1 j) atTop (𝓝 0) := by
  have h1 := traceLimit_supersingular ℓ 1
  rw [if_neg (by decide)] at h1
  refine h1.congr fun j => ?_
  unfold iharaCycles
  rw [if_neg (by decide), add_zero, ← sum_heckePow_netEig]
  rfl

/-! ## The waves' chain -/

/-- **The network values fill the band at every prime.** -/
theorem networkDense_supersingular (ℓ : Nat.Primes) : NetworkDense ℓ :=
  networkDense_of_serre ℓ.2.two_le (serreMoments_supersingular ℓ)

/-- **The closure of the network values is exactly the band.** -/
theorem closure_networkVals (ℓ : Nat.Primes) : closure (networkVals ℓ) = {l : ℝ | Band l ℓ} :=
  Set.Subset.antisymm (fun _ hx => band_of_mem_closure hx) (fun l hl => networkDense_supersingular ℓ l hl)

/-- **Ramanujan–Petersson is the carry-over from the networks**, with no hypothesis. -/
theorem rp_iff_supersingular :
    RH.GravityLaw.WaveRamanujan.RamanujanPetersson ↔
      ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), RH.BilliardBound.HeckeWave ψ s lam → ∀ p : ℕ, p.Prime →
        (lam p).re ∈ closure (networkVals p) :=
  rp_iff_of_serre fun p hp => serreMoments_supersingular ⟨p, hp⟩

/-! ## The thesis's continuum limit, genuine -/

/-- The band is the thesis's `RamanujanBand`. -/
theorem band_eq_ramanujanBand (q : ℕ) :
    {l : ℝ | Band l q} = YMClosure.YangMillsAtLevel167.RamanujanBand q := by
  ext l
  simp only [Set.mem_ofPred_eq, YMClosure.YangMillsAtLevel167.RamanujanBand, Set.mem_Icc]
  rw [band_iff_abs (Nat.cast_nonneg q), abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **The thesis's continuum limit, as a theorem**: at every prime `q`, the supersingular networks of `B_q(p)` have
Serre's law in the limit (`SerreMoments q`) and the closure of their values is the thesis's `RamanujanBand q`. -/
theorem continuumLimit_genuine (q : Nat.Primes) :
    SerreMoments q ∧ closure (networkVals q) = YMClosure.YangMillsAtLevel167.RamanujanBand q :=
  ⟨serreMoments_supersingular q, (closure_networkVals q).trans (band_eq_ramanujanBand q)⟩

/-- **At the thesis's `q = 3`** (`yangMillsIsogenyDegree`). -/
theorem continuumLimit_three :
    SerreMoments YMClosure.YangMillsAtLevel167.yangMillsIsogenyDegree ∧
      closure (networkVals YMClosure.YangMillsAtLevel167.yangMillsIsogenyDegree) =
        YMClosure.YangMillsAtLevel167.RamanujanBand YMClosure.YangMillsAtLevel167.yangMillsIsogenyDegree :=
  continuumLimit_genuine ⟨3, Nat.prime_three⟩

end RH.SerreLaw

#print axioms RH.SerreLaw.traceLimit_supersingular
#print axioms RH.SerreLaw.walks_two
#print axioms RH.SerreLaw.walks_four
#print axioms RH.SerreLaw.walks_six_two
#print axioms RH.SerreLaw.walks_eight_two
#print axioms RH.SerreLaw.iharaCycles_small
#print axioms RH.SerreLaw.iharaCycles_one
#print axioms RH.SerreLaw.networkDense_supersingular
#print axioms RH.SerreLaw.closure_networkVals
#print axioms RH.SerreLaw.rp_iff_supersingular
#print axioms RH.SerreLaw.continuumLimit_genuine
#print axioms RH.SerreLaw.continuumLimit_three
