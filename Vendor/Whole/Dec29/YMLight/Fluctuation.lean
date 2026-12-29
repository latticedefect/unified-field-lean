import Vendor.Whole.Dec29.YMLight.Gap

/-!
# The open input as the last stage's fluctuation comparison (light layer)

Tom, 2026-12-29: "Fluctuation input. Restate hsmall as the last-stage fluctuation comparison, keeping vacuumGain's n⁻⁵ decay".

Alpöge and Sussman's cube bound (join 253) has the constant `2B + (log 2 + 2E) + H(1 + log x)` per coarse block. `2B/n⁵` is their comparison of
the two tori at the trivial connection (`vacuumGain_le`, `compare_trivial`), which decays. The other terms bound the last stage's fluctuation integral
by its value at the trivial connection, from above on one torus (`mass_upper`) and from below on the other (`stage_upper`); they do not cancel and come
out extensive. Here `log Z` at the passage is split as their proof splits it, vacuum plus fluctuation. The vacuum part keeps its decay, and the open
input is the same comparison for the fluctuation part.

* **`Split N β ℓ vac fluct q n₀ n₁`**: `log Z(nℓ) = vac n + fluct n` on the coarse sides `n` (multiples of `q`, at least `q n₀` and `n₁`). In their proof
  `vac n = log` of the last stage's density at the trivial connection, `fluct n = log ∫ − log` of it (`cube_level`).
* **`VacuumDecay B vac`** (theirs, `compare_trivial` with the decay kept): `vac n/n⁴ − vac m/m⁴ ≤ 2B/n⁵` for coarse sides `n ≤ m`.
* **`FluctuationDecay ε fluct`** (the open input): `fluct n/n⁴ − fluct m/m⁴ ≤ ε n` for coarse sides `n ≤ m`, with `n⁴ ε n → 0`. Any rate `o(n⁻⁴)` will
  do; `n⁻⁵`, like the vacuum part, or `e^{−cn}`, the finite-size correction of a theory with a gap.
* **`PassageSplit N B ε λ q n₀ n₁ T`**: along the family `T`, eventually, a block `ℓ` with `a · ℓ ≤ λ` (the passage block a bounded physical length)
  and a split with both decays.

* **`cubeDefect_le_of_split`**: `cubeDefect(ℓn) ≤ 32B/n + 16 n⁴ ε n`.
* **`exists_coarse_side`**: one coarse side `n` with `32B/n + 16 n⁴ ε n ≤ 1/160`; it depends on `B` and `ε` only, not on `β`.
* **`physicalBox_of_split`**: so a box of side `ℓn`, physical size at most `λ n`, defect at most `1/160`, on the family.
* **`chainOpen₃_of_fluctuation`**, **`ym_mass_gap_su3_of_fluctuation`**: `ChainOpen₃`, and with Tom's door existence with a mass gap at SU(3).
* **`physical_gap_of_fluctuation`**: for every `SU(N)`, a gap in physical units along the family.

**What it teaches.** With the vacuum part's decay kept, nothing about the size of a constant is asked: one fixed coarse side `n` past
`2560 B` and the fluctuation scale makes the box. The open input is a decay, `fluct n/n⁴` settling faster than `n⁻⁴` between the two tori. At the passage the running
coupling is still weak, so this is the finite-size correction of the blocked theory at that coupling: its own gap, the tree's theory at `bar`.

**What is not trivial and what is.** `cubeDefect_le_of_split` is algebra on the split; `exists_coarse_side` is the limit `32B/n + 16 n⁴ ε n → 0` along the
multiples of `q`; the rest is the chain. `Split` and `VacuumDecay` are their construction and their `compare_trivial` read on our `boxZ` (named, not built);
`FluctuationDecay` is open.
-/

set_option autoImplicit false

noncomputable section

namespace RH.YMLight

open Filter Topology StatementsV3 RH.TransferOperator RH.OneBox RH.OneTorusChain RH.CubeExcess RH.OwnTorus RH.YmChainJoins RH.DefectClimb
open YangMills YangMills.SU3Group

/-- The coarse sides of their bound: multiples of `q`, at least `q n₀` and `n₁`. -/
def CoarseSide (q n₀ n₁ n : ℕ) : Prop := q ∣ n ∧ q * n₀ ≤ n ∧ n₁ ≤ n

/-- **`log Z` at the block `ℓ` split as vacuum plus fluctuation** on the coarse sides. -/
def Split (N : ℕ) (β : ℝ) (ℓ : ℕ) (vac fluct : ℕ → ℝ) (q n₀ n₁ : ℕ) : Prop :=
  ∀ n, CoarseSide q n₀ n₁ n → logZ N β (n * ℓ) = vac n + fluct n

/-- **The vacuum part decays like `n⁻⁵` per block between two tori** (theirs: `compare_trivial`, with the decay kept). -/
def VacuumDecay (B : ℝ) (vac : ℕ → ℝ) (q n₀ n₁ : ℕ) : Prop :=
  ∀ n m, CoarseSide q n₀ n₁ n → CoarseSide q n₀ n₁ m → n ≤ m → vac n / (n : ℝ) ^ 4 - vac m / (m : ℝ) ^ 4 ≤ 2 * B / (n : ℝ) ^ 5

/-- **The fluctuation part settles at the rate `ε` per block between two tori** (the open input). -/
def FluctuationDecay (ε : ℕ → ℝ) (fluct : ℕ → ℝ) (q n₀ n₁ : ℕ) : Prop :=
  ∀ n m, CoarseSide q n₀ n₁ n → CoarseSide q n₀ n₁ m → n ≤ m → fluct n / (n : ℝ) ^ 4 - fluct m / (m : ℝ) ^ 4 ≤ ε n

/-- **The split at the passage along a family**: eventually a block `ℓ` of physical length at most `λ`, with the vacuum part's decay (theirs) and the
fluctuation part's (the input). -/
def PassageSplit (N : ℕ) (B : ℝ) (ε : ℕ → ℝ) (lam : ℝ) (q n₀ n₁ : ℕ) (T : Tori) : Prop :=
  ∀ᶠ x in T.l, ∃ ℓ : ℕ, 0 < ℓ ∧ T.a x * ℓ ≤ lam ∧ ∃ vac fluct : ℕ → ℝ,
    Split N (T.β x) ℓ vac fluct q n₀ n₁ ∧ VacuumDecay B vac q n₀ n₁ ∧ FluctuationDecay ε fluct q n₀ n₁

theorem coarseSide_two {q n₀ n₁ n : ℕ} (h : CoarseSide q n₀ n₁ n) : CoarseSide q n₀ n₁ (2 * n) :=
  ⟨dvd_mul_of_dvd_right h.1 2, h.2.1.trans (by omega), h.2.2.trans (by omega)⟩

/-- **The two-cube defect from the split**: `cubeDefect(ℓn) ≤ 32B/n + 16 n⁴ ε n`. -/
theorem cubeDefect_le_of_split {N : ℕ} {β B : ℝ} {ℓ : ℕ} {vac fluct : ℕ → ℝ} {ε : ℕ → ℝ} {q n₀ n₁ : ℕ}
    (hs : Split N β ℓ vac fluct q n₀ n₁) (hv : VacuumDecay B vac q n₀ n₁) (hf : FluctuationDecay ε fluct q n₀ n₁)
    {n : ℕ} (hn : CoarseSide q n₀ n₁ n) (hn0 : 0 < n) :
    cubeDefect N β (ℓ * n) ≤ 32 * B / n + 16 * (n : ℝ) ^ 4 * ε n := by
  have h2 := coarseSide_two hn
  have e1 := hs n hn
  have e2 := hs (2 * n) h2
  have v := hv n (2 * n) hn h2 (by omega)
  have f := hf n (2 * n) hn h2 (by omega)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hd : cubeDefect N β (ℓ * n) = 16 * logZ N β (n * ℓ) - logZ N β (2 * n * ℓ) := by
    unfold cubeDefect logZ
    rw [show ℓ * n = n * ℓ by ring, show 2 * (n * ℓ) = 2 * n * ℓ by ring]
  rw [hd, e1, e2]
  have h16 : ((2 * n : ℕ) : ℝ) ^ 4 = 16 * (n : ℝ) ^ 4 := by push_cast; ring
  rw [h16] at v f
  have key : 16 * (vac n + fluct n) - (vac (2 * n) + fluct (2 * n)) =
      16 * (n : ℝ) ^ 4 * ((vac n / (n : ℝ) ^ 4 - vac (2 * n) / (16 * (n : ℝ) ^ 4)) +
        (fluct n / (n : ℝ) ^ 4 - fluct (2 * n) / (16 * (n : ℝ) ^ 4))) := by
    field_simp
    ring
  rw [key]
  have hpos : (0 : ℝ) ≤ 16 * (n : ℝ) ^ 4 := by positivity
  have hb : 16 * (n : ℝ) ^ 4 * (2 * B / (n : ℝ) ^ 5) = 32 * B / n := by
    field_simp
    ring
  calc 16 * (n : ℝ) ^ 4 * ((vac n / (n : ℝ) ^ 4 - vac (2 * n) / (16 * (n : ℝ) ^ 4)) +
        (fluct n / (n : ℝ) ^ 4 - fluct (2 * n) / (16 * (n : ℝ) ^ 4)))
      ≤ 16 * (n : ℝ) ^ 4 * (2 * B / (n : ℝ) ^ 5 + ε n) := mul_le_mul_of_nonneg_left (add_le_add v f) hpos
    _ = 32 * B / n + 16 * (n : ℝ) ^ 4 * ε n := by rw [mul_add, hb]

/-- **One coarse side makes the defect small**: with `n⁴ ε n → 0` there is a coarse side `n ≥ 2` with `32B/n + 16 n⁴ ε n ≤ 1/160`. -/
theorem exists_coarse_side {B : ℝ} {ε : ℕ → ℝ} {q n₀ n₁ : ℕ} (hq : 0 < q)
    (hε : Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * ε n) atTop (𝓝 0)) :
    ∃ n : ℕ, CoarseSide q n₀ n₁ n ∧ 2 ≤ n ∧ 32 * B / n + 16 * (n : ℝ) ^ 4 * ε n ≤ 1 / 160 := by
  have hk : Tendsto (fun k : ℕ => q * k) atTop atTop :=
    tendsto_id.const_mul_atTop' hq
  have h1 : Tendsto (fun k : ℕ => 32 * B / ((q * k : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hk)
  have h2 : Tendsto (fun k : ℕ => 16 * (((q * k : ℕ) : ℝ) ^ 4 * ε (q * k))) atTop (𝓝 (16 * 0)) :=
    (hε.comp hk).const_mul 16
  rw [mul_zero] at h2
  have h3 := h1.add h2
  rw [add_zero] at h3
  obtain ⟨k, hk1, hk2⟩ := ((h3.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 160))).and
    (eventually_ge_atTop (max (max n₀ n₁) 2))).exists
  refine ⟨q * k, ⟨dvd_mul_right q k, Nat.mul_le_mul_left q (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk2)), ?_⟩, ?_, ?_⟩
  · calc n₁ ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk2)
      _ ≤ q * k := Nat.le_mul_of_pos_left k hq
  · calc 2 ≤ k := le_trans (le_max_right _ _) hk2
      _ ≤ q * k := Nat.le_mul_of_pos_left k hq
  · exact (show 32 * B / ((q * k : ℕ) : ℝ) + 16 * ((q * k : ℕ) : ℝ) ^ 4 * ε (q * k) =
        32 * B / ((q * k : ℕ) : ℝ) + 16 * (((q * k : ℕ) : ℝ) ^ 4 * ε (q * k)) by ring).trans_le hk1

/-- **The split at the passage puts one box of bounded physical size on the family.** -/
theorem physicalBox_of_split {N : ℕ} {B : ℝ} {ε : ℕ → ℝ} {lam : ℝ} {q n₀ n₁ : ℕ} {T : Tori} (hq : 0 < q) (hlam : 0 < lam)
    (hε : Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * ε n) atTop (𝓝 0)) (h : PassageSplit N B ε lam q n₀ n₁ T) :
    PhysicalBox N T.l T.β T.a := by
  obtain ⟨n, hn, hn2, hsmall⟩ := exists_coarse_side (B := B) (n₀ := n₀) (n₁ := n₁) hq hε
  have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine ⟨lam * n, 1 / 160, by positivity, by norm_num, by norm_num, ?_⟩
  filter_upwards [h] with x ⟨ℓ, hℓ, hside, vac, fluct, hs, hv, hf⟩
  have hL : 2 ≤ ℓ * n := hn2.trans (Nat.le_mul_of_pos_left n hℓ)
  refine ⟨ℓ * n, hL, ?_, ?_⟩
  · have : T.a x * ((ℓ * n : ℕ) : ℝ) = (T.a x * ℓ) * n := by push_cast; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hside hnr.le
  · exact (boxDefect_le_cubeDefect N (T.β_nonneg x) hL).trans
      ((cubeDefect_le_of_split hs hv hf hn (by omega)).trans hsmall)

/-- **The open input from the fluctuation comparison**: `ChainOpen₃` on every family that carries the split at the passage. -/
theorem chainOpen₃_of_fluctuation {Fam : Set Tori} {B : ℝ} {ε : ℕ → ℝ} {q n₀ n₁ : ℕ} (hq : 0 < q)
    (hε : Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * ε n) atTop (𝓝 0))
    (h : ∀ T ∈ Fam, ∃ lam : ℝ, 0 < lam ∧ PassageSplit 3 B ε lam q n₀ n₁ T) : ChainOpen₃ Fam :=
  chainOpen₃_of_physicalBox fun T hT => by
    obtain ⟨lam, hlam, hp⟩ := h T hT
    exact physicalBox_of_split hq hlam hε hp

/-- **Existence with a mass gap at SU(3)** from Tom's door, their split at the passage with the vacuum part's `n⁻⁵` decay, and the fluctuation part
settling faster than `n⁻⁴`. -/
theorem ym_mass_gap_su3_of_fluctuation {Fam : Set Tori} {B : ℝ} {ε : ℕ → ℝ} {q n₀ n₁ : ℕ} (door : TomDoor₃ Fam) (hq : 0 < q)
    (h : ∀ T ∈ Fam, ∃ lam : ℝ, 0 < lam ∧ PassageSplit 3 B ε lam q n₀ n₁ T)
    (hε : Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * ε n) atTop (𝓝 0)) : JointExistenceWithGapAt gauge₃ :=
  target_su3 door (chainOpen₃_of_fluctuation hq hε h)

/-- **A gap in physical units for every `SU(N)`** from the split at the passage and the fluctuation comparison, with no door. -/
theorem physical_gap_of_fluctuation {N : ℕ} {B : ℝ} {ε : ℕ → ℝ} {lam : ℝ} {q n₀ n₁ : ℕ} {T : Tori} (hq : 0 < q) (hlam : 0 < lam)
    (hε : Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * ε n) atTop (𝓝 0)) (h : PassageSplit N B ε lam q n₀ n₁ T) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in T.l, HasRatio (transfer N (T.side x) (T.β x)) (Real.exp (-(Δ * T.a x))) :=
  gap_of_far (far_of_physicalBox (physicalBox_of_split hq hlam hε h))

end RH.YMLight
