import Vendor.Whole.Dec30.ThesisCh9.GapFloor

/-!
# Thesis chapter 9 in the tree's root frame: what a prime can certify on the lattice, and why the continuum needs `q → 1`

Tom, 2026-12-30: "so prove it all in lean", "dig into it and what we are doing and figure it out".

**What we are doing.** The open link of the Yang–Mills chain (LIVE_PROOF §2, link 5) is a volume-uniform gap of the 4D
transfer operator at weak coupling. `RH.PastExtremal.uniformGap_iff_root` reads it as a *strict root*: one `q > 1` at which,
in every large volume, every state above the vacuum is strictly inside the band read at `q`. The supersingular networks are
the proved instance of a root (`every_level_root`); the chapter's thesis is that the Yang–Mills gap is Deligne's.
`GapFloor.lean` showed that the tower's gap floor is exact. Here that is put into the root frame.

* `strictRoot_iff_ratio`: a step is a strict root at `q` exactly when every state above the vacuum has ratio
  `|l|/vac < netRatio q = 2√q/(q + 1)` (`= sech η_q = T_min/T_HP`).
* `tower_ratio_isLUB`: the supersingular tower at the prime `ℓ` has uniform ratio exactly `netRatio ℓ`: every network value has
  `|l|/(ℓ + 1) ≤ netRatio ℓ` and the supremum over the levels is `netRatio ℓ`. The arithmetic side has precisely the form of
  `UniformGap` (one ratio for every size), with the size the level, and no smaller ratio is uniform.
* `netRatio_lt_of_lt`, `netRatio_prime_le`: `netRatio` is strictly decreasing for `q ≥ 1`, so over the primes it is largest at
  `2`: `netRatio ℓ ≤ 2√2/3`.
* `prime_root_mass`: a strict root at any `q ≥ 2`, in particular at any prime, has every state above its vacuum at ratio
  below `2√2/3`: a lattice mass `log(vac/|l|) > log(3/(2√2)) ≈ 0.0589` per spacing.
* `root_q_tendsto_one`, `adsDim_tendsto`: along steps that are strict roots at `q n` and have states whose ratios tend to `1`
  (as a continuum limit at fixed physical mass must, `a·m → 0`), `q n → 1`, and the AdS dimension `d = 2q/(q − 1)` whose horizon
  has Hecke degree `q n` tends to infinity.

**What it teaches.** In the tree's own frame the chapter's identification "Yang–Mills gap = Deligne" is the comparison of two
uniform ratios: the tower's, proved and sharp (`netRatio q`), and the lattice's, open. A prime `q` can at best certify the
lattice mass `log cosh η_q` (`log(3/(2√2))` at `q = 2`, `log(2/√3)` at `q = 3`); it cannot certify a gap that shrinks in lattice
units, which is what the continuum needs. The roots a continuum family needs sit at `q → 1⁺`, where there is no supersingular
network (degrees are primes `≥ 2`). **That holds for one Hecke step per lattice step only.** With a Hecke step spanning `b`
lattice steps (`Blocked.lean`; ym_gap's `WickAngle.heckeSpan`), `q = 2`, the AdS₅ degree, boundary dimension `4`, serves at every
coupling with a gap once `b δ > log(3/(2√2))`: what the continuum needs is that block to be a root in every large volume, the
growing box of the open link, not `q → 1`. The large-`d` reading (`q → 1` with the horizon of `RH.HorizonHecke` at `d → ∞`)
was tested against the running and fails (LIVE_PROOF §5, 2026-12-30).

**Triviality check.** `strictRoot_iff_ratio` is the definition of the hole unwound; `tower_ratio_isLUB` carries Serre's law
(`gap_floor_sharp`); `root_q_tendsto_one` is the monotonicity of `netRatio` with its value `1` only at `q = 1`. None of these is a
conditional gap theorem: they restrict what a root at a given `q` can certify.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh9

open Real Filter Topology RH.PastExtremal RH.PastExtremal.SupersingularSerre

/-! ## The root as a ratio -/

theorem netRatio_pos' {q : ℝ} (hq : 0 < q) : 0 < netRatio q := by unfold netRatio; positivity

/-- **The strict root is a ratio**: with a positive vacuum and `q > 0`, a step is a strict root at `q` exactly when every state
above the vacuum has `|l|/vac < 2√q/(q + 1)`. -/
theorem strictRoot_iff_ratio (S : Step) (hv : 0 < S.vac) (hq : 0 < S.q) :
    S.StrictRoot ↔ ∀ l ∈ S.vals, |l| / S.vac < netRatio S.q := by
  have hs : 0 < √S.q := Real.sqrt_pos.2 hq
  have hss : √S.q ^ 2 = S.q := Real.sq_sqrt hq.le
  have hq1 : 0 < S.q + 1 := by linarith
  refine forall₂_congr fun l _ => ?_
  have hh : S.hole l ^ 2 < 4 * S.q ↔ |S.hole l| < 2 * √S.q := by
    have e : 4 * S.q = (2 * √S.q) ^ 2 := by rw [mul_pow, hss]; norm_num
    rw [e, ← sq_abs (S.hole l)]
    exact sq_lt_sq₀ (abs_nonneg _) (by positivity)
  have habs : |S.hole l| = (S.q + 1) * |l| / S.vac := by
    unfold Step.hole; rw [abs_div, abs_mul, abs_of_pos hq1, abs_of_pos hv]
  show S.hole l ^ 2 < 4 * S.q ↔ _
  rw [hh, habs, netRatio, div_lt_div_iff₀ hv hq1, div_lt_iff₀ hv]
  constructor <;> intro h <;> linarith

/-! ## The tower's uniform ratio is exactly `netRatio ℓ` -/

/-- **The supersingular tower at `ℓ` has uniform ratio exactly `netRatio ℓ`**: every value above the vacuum, at every level,
has `|l|/(ℓ + 1) ≤ netRatio ℓ`, and `netRatio ℓ` is the least such bound. -/
theorem tower_ratio_isLUB (ℓ : Nat.Primes) :
    IsLUB {ρ : ℝ | ∃ j, ∃ l ∈ (brandtStep (net ℓ j)).vals, ρ = |l| / (((ℓ : ℕ) : ℝ) + 1)} (netRatio ((ℓ : ℕ) : ℝ)) := by
  have hq0 : (0 : ℝ) < ((ℓ : ℕ) : ℝ) := by exact_mod_cast ℓ.2.pos
  have hq1 : (0 : ℝ) < ((ℓ : ℕ) : ℝ) + 1 := by linarith
  refine ⟨?_, fun b hb => ?_⟩
  · rintro ρ ⟨j, l, hl, rfl⟩
    have hb := (RH.WaveDoors.band_iff_abs hq0.le).1 (networkVals_band (vals_sub ℓ j hl))
    unfold netRatio
    exact div_le_div_of_nonneg_right hb hq1.le
  · by_contra h
    push Not at h
    set ε := (netRatio ((ℓ : ℕ) : ℝ) - b) * (((ℓ : ℕ) : ℝ) + 1) with hε
    have hεpos : 0 < ε := mul_pos (sub_pos.2 h) hq1
    obtain ⟨j, l, hl, hlt⟩ := gap_floor_sharp ℓ hεpos
    have hmem := hb ⟨j, l, hl, rfl⟩
    rw [floor_eq hq0.le] at hlt
    have hl2 : 2 * √((ℓ : ℕ) : ℝ) - ε < l := by linarith
    have habs : l ≤ |l| := le_abs_self l
    have : |l| / (((ℓ : ℕ) : ℝ) + 1) ≤ b := hmem
    rw [div_le_iff₀ hq1] at this
    have hnr : netRatio ((ℓ : ℕ) : ℝ) * (((ℓ : ℕ) : ℝ) + 1) = 2 * √((ℓ : ℕ) : ℝ) := by
      unfold netRatio; field_simp
    nlinarith

/-! ## Over the primes the ratio is largest at `2` -/

/-- **`netRatio` is strictly decreasing for `q ≥ 1`.** -/
theorem netRatio_lt_of_lt {q q' : ℝ} (hq : 1 ≤ q) (hqq : q < q') : netRatio q' < netRatio q := by
  have hq' : 1 < q' := lt_of_le_of_lt hq hqq
  set a := √q with ha
  set b := √q' with hb
  have ha1 : 1 ≤ a := by rw [ha, show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hq
  have hab : a < b := Real.sqrt_lt_sqrt (by linarith) hqq
  have haa : a ^ 2 = q := Real.sq_sqrt (by linarith)
  have hbb : b ^ 2 = q' := Real.sq_sqrt (by linarith)
  unfold netRatio
  rw [← ha, ← hb, div_lt_div_iff₀ (by linarith) (by linarith)]
  have key : a * (q' + 1) - b * (q + 1) = (b - a) * (a * b - 1) := by rw [← haa, ← hbb]; ring
  have h1 : 0 < (b - a) * (a * b - 1) := mul_pos (by linarith) (by nlinarith)
  nlinarith

theorem netRatio_two : netRatio 2 = 2 * √2 / 3 := by norm_num [netRatio]

/-- **Over the primes the network ratio is at most `2√2/3`**, its value at `2`. -/
theorem netRatio_prime_le {q : ℝ} (hq : 2 ≤ q) : netRatio q ≤ 2 * √2 / 3 := by
  rcases hq.eq_or_lt with rfl | h
  · exact netRatio_two.le
  · exact (netRatio_lt_of_lt (by norm_num) h).le.trans netRatio_two.le

/-! ## What a strict root at a prime certifies on the lattice -/

section operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **A strict root at `q ≥ 2` certifies a mass of at least `log(3/(2√2))` per spacing**: the operator has a vacuum of value
`lam > 0`, and every eigenvector orthogonal to it has eigenvalue `|l| < (2√2/3) lam`. -/
theorem prime_root_mass {q : ℝ} (hq : 2 ≤ q) {T : H →L[ℝ] H} (h : StrictRootAt q T) :
    ∃ (lam : ℝ) (Ω : H), 0 < lam ∧ ‖Ω‖ = 1 ∧ T Ω = lam • Ω ∧
      ∀ (f : H) (l : ℝ), inner ℝ Ω f = 0 → f ≠ 0 → T f = l • f → |l| < 2 * √2 / 3 * lam := by
  obtain ⟨lam, Ω, hlam, hΩ, hT, hS⟩ := h
  refine ⟨lam, Ω, hlam, hΩ, hT, fun f l ho hne hl => ?_⟩
  have hr := (strictRoot_iff_ratio (opStep q T lam Ω) hlam (by show (0 : ℝ) < q; linarith)).1 hS l ⟨f, ho, hne, hl⟩
  change |l| / lam < netRatio q at hr
  rw [div_lt_iff₀ hlam] at hr
  have := netRatio_prime_le hq
  nlinarith

end operators

/-! ## A continuum family needs `q → 1`, and the AdS dimension `→ ∞` -/

/-- **Roots of a continuum family sit at `q → 1`**: if steps `S n` are strict roots at `q n ≥ 1` and have states whose ratios
`ρ n = |l n|/vac n` tend to `1`, then `q n → 1`. -/
theorem root_q_tendsto_one (S : ℕ → Step) (hv : ∀ n, 0 < (S n).vac) (hq1 : ∀ n, 1 ≤ (S n).q)
    (hroot : ∀ n, (S n).StrictRoot) (l : ℕ → ℝ) (hl : ∀ n, l n ∈ (S n).vals)
    (hρ : Tendsto (fun n => |l n| / (S n).vac) atTop (𝓝 1)) :
    Tendsto (fun n => (S n).q) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hnr : netRatio (1 + δ / 2) < 1 := by
    have h1 : netRatio 1 = 1 := by norm_num [netRatio]
    have := netRatio_lt_of_lt (q := 1) (q' := 1 + δ / 2) le_rfl (by linarith)
    rwa [h1] at this
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hρ (1 - netRatio (1 + δ / 2)) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have hr := (strictRoot_iff_ratio (S n) (hv n) (by linarith [hq1 n])).1 (hroot n) (l n) (hl n)
  have hc := hN n hn
  rw [Real.dist_eq, abs_lt] at hc
  rw [Real.dist_eq, abs_lt]
  refine ⟨by linarith [hq1 n], ?_⟩
  by_contra hge
  push Not at hge
  have hle : netRatio (S n).q ≤ netRatio (1 + δ / 2) := by
    rcases (show 1 + δ / 2 ≤ (S n).q by linarith).eq_or_lt with he | hlt
    · rw [he]
    · exact (netRatio_lt_of_lt (by linarith) hlt).le
  linarith

/-- **The AdS dimension of the horizon of Hecke degree `q` tends to infinity as `q → 1⁺`.** -/
theorem adsDim_tendsto (q : ℕ → ℝ) (hq : ∀ n, 1 < q n) (hlim : Tendsto q atTop (𝓝 1)) :
    Tendsto (fun n => adsDim (q n)) atTop atTop := by
  have hsub : Tendsto (fun n => q n - 1) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => sub_pos.2 (hq n)⟩
    simpa using hlim.sub_const 1
  have hinv : Tendsto (fun n => (q n - 1)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp hsub
  refine tendsto_atTop_mono (fun n => ?_) (hinv.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have h1 : 0 < q n - 1 := sub_pos.2 (hq n)
  unfold adsDim
  rw [div_eq_mul_inv]
  have : (q n - 1)⁻¹ > 0 := inv_pos.2 h1
  nlinarith [hq n]

end RH.ThesisCh9
