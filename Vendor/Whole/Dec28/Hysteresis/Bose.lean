import Vendor.Whole.Dec28.Hysteresis.Ladder
import Vendor.Whole.Dec14.FabricEntropy.FabricEntropy
import Vendor.Whole.Dec23.ChemicalPotential.ChargedGas
import Vendor.Whole.Dec27.Condensation.Condensation

/-!
# Bose condensation at the edges of the band

Tom, 2026-12-28: "and the bose condesnation", after the hysteresis of `DoubleWell.lean`; and 2026-12-27: "we have a bose einstein
condensate so we should get a collapse when temperature drops".

The tree has three condensations, proved on different days: the charged primon gas of a Hecke eigenvalue (`RH.FabricEntropy.gas`,
Hartnoll–Yang's gas at one prime), which converges exactly below its small pole (`RH.FabricEntropy.gas_hole`) and for the photon
exactly for `s > 1` (`RH.ChemicalPotential.photon_condenses`); the one box of the 4D lattice condensing onto one state
(`RH.Condensation.Condensed`, the open input of the Yang–Mills gap); and the gauge theory on `S³`, whose winding modes are Bose
factors `1/(1 − z)` (`YangMills.HolonomyTrace.Letters.confined` for the lattice's letters). This file puts each on the band
`2√q < λ < q + 1` of `DoubleWell.lean`.

**The gas condenses at the barrier.**
* `small_eq`, `large_eq`: the two holes of the double well are the reciprocals of the Frobenius roots, `ρ₋ = 1/α`, `ρ₊ = 1/β`.
* **`gas_condenses_at_barrier`**: the gas of `λ ≥ 2√q` converges exactly while its fugacity is below the small hole: it condenses
  when the fugacity reaches the barrier between the two wells.
* **`force_mul_gas`**: on the thermal side of the barrier the gas is the reciprocal of the hole's force, `F′(ρ) · Σ gas = ρ^(d−3)`.
  The gas diverges where the free energy stops rising.
* `small_strip`, **`gas_strip`**: the gas of the wave at `σ ≥ ½` (`λ = q^σ + q^(1−σ)`) with fugacity `q^(−s)` converges exactly for
  `s > σ`: it condenses at its own spectral parameter. The photon (`σ = 1`) condenses at the pole, `photon_condenses`; a tempered
  wave at the critical line.
* **`onset_in_band_iff`**: the onset `σ` lies inside `(½, 1)` exactly when the hole at that temperature is metastable. A wave whose
  gas condensed inside the strip would be a wave whose hole has a well above thermal AdS; Ramanujan's bound and the Riemann
  hypothesis each say there is none.

**The network condenses onto the vacuum as it cools.**
* **`vacuum_condenses`**: a spectrum with the vacuum `q + 1` and every other eigenvalue within Ramanujan's bound is condensed at the
  period `n`, in the sense of `RH.Condensation.Condensed`, with uncondensed fraction at most `(h − 1)(2√q/(q + 1))^(2n)`, for
  `h` states. `vacuum_purity`: its purity defect is at most twice that (`RH.Condensation.defect_le_of_condensed`).
* `rate_eq_band_ratio`: the rate `2√q/(q + 1)` is `T_min/T_HP`, the ratio of the band's two ends
  (`RH.HorizonHecke.temp_ratio`). The colder the network (the larger `n`), the purer; the narrower the band, the slower.

**The gauge theory's winding mode condenses at the photon rung.**
* **`hagedorn_bose`**: on the rungs `2 < D < 4` the Bose factor `1/(1 − z)` of the theory on `S³` is `2/(√(D − 1)(4 − D))`
  (`RH.HawkingPage.polyakovMass_rung`) and grows without bound as `D → 4`, the pole `σ = D/4 = 1`, where the photon's gas
  condenses and the two wells are level (`photon_rung`).

**What it teaches.** In each of the three, condensation sits on an edge of the band. The gas of a wave condenses at its own `σ`; at
the critical line for matter, at the pole for the vacuum, and inside the strip only for a wave that would hold a metastable hole.
The network, all of whose waves are at the edge, condenses onto the vacuum as it cools at the rate `T_min/T_HP`. The winding mode of
the gauge theory condenses at the top edge. Bose condensation is where a well is born or where two are level, never in between.

**Triviality check.** `gas_condenses_at_barrier` is `gas_hole` with `1/α` named as the small hole, and `gas_strip` is the
convergence of an Euler factor right of its pole; `vacuum_condenses` is the triangle inequality on the spectrum. What is not put
in: that the fugacity where the gas condenses is the radius of the barrier of the hole's free energy, and the gas the reciprocal of
its force; that the onset lies in the strip exactly for a metastable hole; and that the network's rate is the ratio of the band's
ends.

What is not here: the network as the one box of the 4D lattice (`RH.Condensation.uniformGap_of_condensed` asks for a fraction below
`1/320` of a box of `SU(N)` links, not of a Brandt network); the multi-trace product of the theory on `S³` over all windings.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Hysteresis

open Real Set Filter Topology RH.HorizonHecke RH.HorizonFreeEnergy RH.FabricEntropy

variable {d : ℝ}

/-! ## 1. The gas condenses at the barrier -/

theorem sqrt_disc_lt (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) ≤ lam) : √(lam ^ 2 - 4 * degree d) < lam := by
  have hq := degree_pos hd
  have hlam : 0 < lam := (edge_pos hd).trans_le hl
  have hr0 := sqrt_nonneg (lam ^ 2 - 4 * degree d)
  have hr := sq_sqrt (disc_nonneg hd hl)
  nlinarith

/-- The small hole is the reciprocal of the larger Frobenius root. -/
theorem small_eq (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) ≤ lam) : small d lam = 1 / frobA (degree d) lam := by
  have hq := degree_pos hd
  have hr := sq_sqrt (disc_nonneg hd hl)
  have hA : 0 < lam + √(lam ^ 2 - 4 * degree d) := by
    have := (edge_pos hd).trans_le hl; have := sqrt_nonneg (lam ^ 2 - 4 * degree d); linarith
  unfold small frobA
  rw [one_div_div, div_eq_div_iff (mul_pos two_pos hq).ne' hA.ne']
  linear_combination (-1 : ℝ) * hr

/-- The large hole is the reciprocal of the smaller Frobenius root. -/
theorem large_eq (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) ≤ lam) : large d lam = 1 / frobB (degree d) lam := by
  have hq := degree_pos hd
  have hr := sq_sqrt (disc_nonneg hd hl)
  have hB : 0 < lam - √(lam ^ 2 - 4 * degree d) := by linarith [sqrt_disc_lt hd hl]
  unfold large frobB
  rw [one_div_div, div_eq_div_iff (mul_pos two_pos hq).ne' hB.ne']
  linear_combination (-1 : ℝ) * hr

/-- **The gas of `λ` condenses at the barrier**: for `λ ≥ 2√q` and `ρ ≥ 0` the charged primon gas with the Frobenius pair of `λ`
converges exactly when the fugacity is below the small hole. -/
theorem gas_condenses_at_barrier (hd : 2 < d) {lam ρ : ℝ} (hl : 2 * √(degree d) ≤ lam) (hρ : 0 ≤ ρ) :
    Summable (gas (frobA (degree d) lam) (frobB (degree d) lam) ρ) ↔ ρ < small d lam := by
  rw [small_eq hd hl]
  exact (gas_hole (degree_pos hd) ((edge_pos hd).trans_le hl) (by linarith [disc_nonneg hd hl]) hρ).1

/-- **On the thermal side of the barrier the gas is the reciprocal of the hole's force**: there the gas sums to
`1/(1 − λρ + qρ²)`, and `F′(ρ)` times that is `ρ^(d−3)`. -/
theorem force_mul_gas (hd : 2 < d) {lam ρ : ℝ} (hl : 2 * √(degree d) ≤ lam) (hρ : 0 < ρ) (hs : ρ < small d lam) :
    HasSum (gas (frobA (degree d) lam) (frobB (degree d) lam) ρ) (1 / (1 - lam * ρ + degree d * ρ ^ 2)) ∧
      deriv (offShell d lam) ρ * (1 / (1 - lam * ρ + degree d * ρ ^ 2)) = ρ ^ (d - 3) := by
  have hlam := (edge_pos hd).trans_le hl
  have h4 : 4 * degree d ≤ lam ^ 2 := by linarith [disc_nonneg hd hl]
  refine ⟨(gas_hole (degree_pos hd) hlam h4 hρ.le).2 (by rwa [← small_eq hd hl]), ?_⟩
  have hf : 0 < 1 - lam * ρ + degree d * ρ ^ 2 := by
    rw [factor_split hd hl]
    have hsl := small_le_large hd lam
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (degree_pos hd) (by linarith)) (by linarith)
  rw [(hasDerivAt_offShell hd lam hρ).deriv, mul_assoc, mul_one_div_cancel hf.ne', mul_one]

theorem one_lt_degree_mul_rpow_sq (hd : 2 < d) {σ : ℝ} (hσ : 1 / 2 < σ) : 1 < degree d * (degree d ^ (σ - 1)) ^ 2 := by
  have hq := one_lt_degree hd
  have hq0 := degree_pos hd
  have e : degree d * (degree d ^ (σ - 1)) ^ 2 = degree d ^ (2 * σ - 1) := by
    rw [← rpow_natCast, ← rpow_mul hq0.le, show 2 * σ - 1 = 1 + (σ - 1) * ((2 : ℕ) : ℝ) by push_cast; ring, rpow_add hq0,
      rpow_one]
  rw [e]
  exact one_lt_rpow hq (by linarith)

/-- The small hole of the wave at `σ ≥ ½` is `q^(−σ)`. -/
theorem small_strip (hd : 2 < d) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    small d (degree d ^ σ + degree d ^ (1 - σ)) = degree d ^ (-σ) := by
  have hq := one_lt_degree hd
  have hq0 := degree_pos hd
  have hρ : 0 < degree d ^ (-σ) := rpow_pos_of_pos hq0 _
  have e : hecke d (degree d ^ (-σ)) = degree d ^ σ + degree d ^ (1 - σ) := by
    have h := hecke_spectral hd (1 - σ)
    rw [show 1 - σ - 1 = -σ by ring, show 1 - (1 - σ) = σ by ring] at h
    rw [h, add_comm]
  have hle : degree d * (degree d ^ (-σ)) ^ 2 ≤ 1 := by
    have e2 : degree d * (degree d ^ (-σ)) ^ 2 = degree d ^ (1 - 2 * σ) := by
      rw [← rpow_natCast, ← rpow_mul hq0.le, show 1 - 2 * σ = 1 + (-σ) * ((2 : ℕ) : ℝ) by push_cast; ring, rpow_add hq0,
        rpow_one]
    rw [e2]
    exact rpow_le_one_of_one_le_of_nonpos hq.le (by linarith)
  rw [← e]
  exact small_hecke hd hρ hle

/-- **The gas of the wave at `σ ≥ ½` condenses at its own spectral parameter**: with the fugacity `q^(−s)` it converges exactly when
`s > σ`. -/
theorem gas_strip (hd : 2 < d) {σ : ℝ} (hσ : 1 / 2 ≤ σ) (s : ℝ) :
    Summable (gas (frobA (degree d) (degree d ^ σ + degree d ^ (1 - σ)))
      (frobB (degree d) (degree d ^ σ + degree d ^ (1 - σ))) (degree d ^ (-s))) ↔ σ < s := by
  have hq := one_lt_degree hd
  have hq0 := degree_pos hd
  have hl : 2 * √(degree d) ≤ degree d ^ σ + degree d ^ (1 - σ) := by
    rw [← hecke_spectral hd σ]
    exact ramanujan_le_hecke hd (rpow_pos_of_pos hq0 _)
  rw [gas_condenses_at_barrier hd hl (rpow_pos_of_pos hq0 _).le, small_strip hd hσ, rpow_lt_rpow_left_iff hq]
  constructor <;> intro h <;> linarith

/-- **The onset of condensation lies inside the strip exactly when the hole is metastable**: for `σ ≥ ½`, `½ < σ < 1` exactly when
the temperature `q^σ + q^(1−σ)` is in the hysteresis band of `band_eq`. -/
theorem onset_in_band_iff (hd : 2 < d) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    (1 / 2 < σ ∧ σ < 1) ↔ degree d ^ σ + degree d ^ (1 - σ) ∈
      {lam | (∃ ρ, 0 < ρ ∧ IsLocalMin (offShell d lam) ρ) ∧ 0 < offShell d lam (large d lam)} := by
  have hq0 := degree_pos hd
  rw [band_eq hd, mem_Ioo]
  constructor
  · rintro ⟨h1, h2⟩
    have W := window_is_strip hd h1
    have hl : 2 * √(degree d) < degree d ^ σ + degree d ^ (1 - σ) := by
      rw [← hecke_spectral hd σ]
      exact edge_lt_hecke hd (rpow_pos_of_pos hq0 _) (one_lt_degree_mul_rpow_sq hd h1).ne'
    refine ⟨hl, (metastable_iff hd hl.le).1 ?_⟩
    rw [W.1]
    exact W.2.2.2 h2
  · rintro ⟨h1, h2⟩
    have hσ' : 1 / 2 < σ := by
      rcases eq_or_lt_of_le hσ with h | h
      · subst h
        have e : degree d ^ (1 / 2 : ℝ) + degree d ^ (1 - 1 / 2 : ℝ) = 2 * √(degree d) := by
          rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← sqrt_eq_rpow]
          ring
        linarith
      · exact h
    refine ⟨hσ', ?_⟩
    have W := window_is_strip hd hσ'
    have h := (metastable_iff hd h1.le).2 h2
    rw [W.1] at h
    exact W.2.2.1 h

/-! ## 2. The network condenses onto the vacuum as it cools -/

/-- **The rate is the ratio of the band's ends**: `2√q/(q + 1) = T_min/T_HP`. -/
theorem rate_eq_band_ratio (hd : 2 < d) :
    2 * √(degree d) / (degree d + 1) = hecke d (1 / √(degree d)) / hecke d 1 := by
  rw [hecke_min hd, hecke_one hd]

/-- **Below the band the network condenses onto the vacuum**: if one state has the vacuum's value `q + 1` and every other is within
Ramanujan's bound, then at the period `n` the thermal weight `Σ (λᵢ²)ⁿ` is condensed onto the vacuum with uncondensed fraction at
most `(h − 1)(2√q/(q + 1))^(2n)`. -/
theorem vacuum_condenses {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℝ} (hq : 0 < q) (lam : ι → ℝ) (i₀ : ι)
    (hP : lam i₀ = q + 1) (hR : ∀ i, i ≠ i₀ → |lam i| ≤ 2 * √q) (n : ℕ) :
    RH.Condensation.Condensed (fun m => ∑ i, (lam i ^ 2) ^ m) n
      ((Fintype.card ι - 1) * (2 * √q / (q + 1)) ^ (2 * n)) := by
  refine ⟨ι, fun i => lam i ^ 2, fun i => sq_nonneg _, fun m _ => hasSum_fintype _, i₀, ?_⟩
  have hss := sq_sqrt hq.le
  have hsplit : ∑ i, (lam i ^ 2) ^ n = (lam i₀ ^ 2) ^ n + ∑ i ∈ Finset.univ.erase i₀, (lam i ^ 2) ^ n :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
  have hR0 : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, (lam i ^ 2) ^ n := Finset.sum_nonneg fun i _ => by positivity
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  have hRle : ∑ i ∈ Finset.univ.erase i₀, (lam i ^ 2) ^ n ≤ (Fintype.card ι - 1) * (4 * q) ^ n := by
    have h := Finset.sum_le_card_nsmul (Finset.univ.erase i₀) (fun i => (lam i ^ 2) ^ n) ((4 * q) ^ n) fun i hi => by
      have hb := abs_le.1 (hR i (Finset.ne_of_mem_erase hi))
      have h2 : lam i ^ 2 ≤ 4 * q := by nlinarith
      exact pow_le_pow_left₀ (sq_nonneg _) h2 n
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i₀⟩), Nat.cast_one] at h
    exact h
  have hεP : (Fintype.card ι - 1) * (2 * √q / (q + 1)) ^ (2 * n) * (lam i₀ ^ 2) ^ n = (Fintype.card ι - 1) * (4 * q) ^ n := by
    rw [hP, mul_assoc, pow_mul, ← mul_pow]
    congr 2
    field_simp
    rw [hss]
    ring
  have hε0 : 0 ≤ (Fintype.card ι - 1) * (2 * √q / (q + 1)) ^ (2 * n) :=
    mul_nonneg (by linarith) (by positivity)
  show (1 - (Fintype.card ι - 1) * (2 * √q / (q + 1)) ^ (2 * n)) * ∑ i, (lam i ^ 2) ^ n ≤ (lam i₀ ^ 2) ^ n
  rw [hsplit]
  nlinarith [mul_nonneg hε0 hR0]

/-- **The purity defect of the cooling network**: at every period `n ≥ 2` with uncondensed fraction `ε ≤ 1`,
`1 − z(2n)/z(n)² ≤ 2ε`. -/
theorem vacuum_purity {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℝ} (hq : 0 < q) (lam : ι → ℝ) (i₀ : ι)
    (hP : lam i₀ = q + 1) (hR : ∀ i, i ≠ i₀ → |lam i| ≤ 2 * √q) {n : ℕ} (hn : 2 ≤ n)
    (hε : (Fintype.card ι - 1) * (2 * √q / (q + 1)) ^ (2 * n) ≤ 1) :
    1 - (∑ i, (lam i ^ 2) ^ (2 * n)) / (∑ i, (lam i ^ 2) ^ n) ^ 2 ≤
      2 * ((Fintype.card ι - 1) * (2 * √q / (q + 1)) ^ (2 * n)) := by
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  have hz : 0 < ∑ i, (lam i ^ 2) ^ n := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hP]
    exact add_pos_of_pos_of_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity)
  exact RH.Condensation.defect_le_of_condensed hn (mul_nonneg (by linarith) (by positivity)) hε hz
    (vacuum_condenses hq lam i₀ hP hR n)

/-! ## 3. The gauge theory's winding mode condenses at the photon rung -/

/-- **The Bose factor of the winding mode blows up at the photon rung**: on the rungs `2 < D < 4` it is `2/(√(D − 1)(4 − D))`,
and it grows without bound as `D → 4`. -/
theorem hagedorn_bose :
    (∀ D : ℝ, 2 < D → D < 4 →
      1 / (1 - RH.HawkingPage.z (RH.HawkingPage.yRung D)) = 2 / (√(D - 1) * (4 - D))) ∧
      Tendsto (fun D => 1 / (1 - RH.HawkingPage.z (RH.HawkingPage.yRung D))) (𝓝[<] 4) atTop := by
  constructor
  · intro D hD h4
    rw [RH.HawkingPage.polyakovMass_rung hD, one_div_div]
  · have hm : Tendsto (fun D : ℝ => √(D - 1) * (4 - D) / 2) (𝓝[<] 4) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun D : ℝ => √(D - 1) * (4 - D) / 2) 4 := by fun_prop
        have h0 : √((4 : ℝ) - 1) * (4 - 4) / 2 = 0 := by norm_num
        have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (4 : ℝ)))
        rwa [h0] at this
      · filter_upwards [Ioo_mem_nhdsLT (show (3 : ℝ) < 4 by norm_num)] with D hD
        exact div_pos (mul_pos (sqrt_pos.2 (by linarith [hD.1])) (by linarith [hD.2])) two_pos
    refine (tendsto_inv_nhdsGT_zero.comp hm).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (3 : ℝ) < 4 by norm_num)] with D hD
    simp only [Function.comp, one_div]
    rw [RH.HawkingPage.polyakovMass_rung (by linarith [hD.1])]

end RH.Hysteresis
