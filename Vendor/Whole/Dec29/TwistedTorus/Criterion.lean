import Vendor.Whole.Dec23.OneBox.OneBox
import Vendor.Whole.Dec23.OneBox.Flux

/-!
# The one-box criterion with two long directions, sector by sector

`RH.OneBox.Box` is the doubling criterion for four equal directions. Here two of the four sides are kept fixed, so `Z t a` depends on two periods, it is a sum of powers in each, and it is unchanged when they are exchanged (`Box2`).
Positivity is asked from the side `2` on.

* `Box2.purity`: if `Z(2L₀, 2L₀) ≥ (1 − u) Z(L₀, 2L₀)²` with `u ≤ 1/80`, then at every `L ≥ 2L₀` there is a period `n = 2^{k+1} L₀` with `Z(2n, L) ≥ (1 − (1/80)(80u)^{2^{k+1}}) Z(n, L)²`.
* `pos_everywhere`: one positive value makes all of them positive.
* **`twist_hasRatio`**: a kernel with a flip whose even sector has the ratio `r` and whose odd sector has every eigenvalue at most `θ` times the top of the even one has the ratio `max r θ` on all of `L²`.

The steps are those of `RH.OneBox.Box` (`Doubling.lean`), by name `Spectral.double`, `Spectral.log_le`, `cross`, `chain`, `exists_top`, `hasRatio_of_eigenbasis`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwistedTorus

open RH.OneBox RH.TransferOperator MeasureTheory

/-- A function of two periods, a sum of powers in each, unchanged when they are exchanged. -/
structure Box2 (Z : ℕ → ℕ → ℝ) : Prop where
  pos : ∀ t a, 2 ≤ t → 2 ≤ a → 0 < Z t a
  spec : ∀ a, 2 ≤ a → Spectral fun t => Z t a
  swap : ∀ t a, 2 ≤ t → 2 ≤ a → Z t a = Z a t

/-- A sum of powers that is positive once is positive always. -/
theorem spec_pos {z : ℕ → ℝ} (h : Spectral z) {p : ℕ} (hp : 2 ≤ p) (hz : 0 < z p) {n : ℕ} (hn : 2 ≤ n) : 0 < z n := by
  obtain ⟨ι, lam, h0, hs⟩ := h
  obtain ⟨i, hi⟩ : ∃ i, 0 < lam i := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ i, lam i = 0 := fun i => le_antisymm (hcon i) (h0 i)
    have h2 := (hs p hp).unique ((hasSum_zero (α := ℝ) (β := ι)).congr_fun fun i => by simp only [h1 i, zero_pow (show p ≠ 0 by omega)])
    linarith
  exact (pow_pos hi n).trans_le (le_hasSum (hs n hn) i fun j _ => pow_nonneg (h0 j) n)

/-- One positive value makes all of them positive. -/
theorem pos_everywhere {Z : ℕ → ℕ → ℝ} (spec : ∀ a, 2 ≤ a → Spectral fun t => Z t a) (swap : ∀ t a, 2 ≤ t → 2 ≤ a → Z t a = Z a t) {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (h : 0 < Z p q)
    {t a : ℕ} (ht : 2 ≤ t) (ha : 2 ≤ a) : 0 < Z t a := by
  have h1 : 0 < Z a q := spec_pos (spec q hq) hp h ha
  have h2 : 0 < Z q a := by rwa [swap q a hq ha]
  exact spec_pos (spec a ha) hq h2 ht

/-- The log-convexity of a sum of powers, asked only from `2` on. -/
theorem log_le' {z : ℕ → ℝ} (h : Spectral z) (hz : ∀ n, 2 ≤ n → 0 < z n) {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) : p * Real.log (z q) ≤ q * Real.log (z p) := by
  let z' : ℕ → ℝ := fun n => if 2 ≤ n then z n else 1
  have h' : Spectral z' := by
    obtain ⟨ι, lam, h0, hs⟩ := h
    exact ⟨ι, lam, h0, fun n hn => by simp only [z', if_pos hn]; exact hs n hn⟩
  have := h'.log_le (fun n => by simp only [z']; split_ifs with hn; exacts [hz n hn, one_pos]) hp hpq
  simpa only [z', if_pos hp, if_pos (hp.trans hpq)] using this

namespace Box2

variable {Z : ℕ → ℕ → ℝ}

/-- **One scale**: a small defect squared, on the cube, and all of it doubled. -/
theorem scale (h : Box2 Z) {M : ℕ} (hM : 2 ≤ M) {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 80) (h0 : 1 - v ≤ Z (2 * M) (2 * M) / Z M (2 * M) ^ 2) :
    1 - 80 * v ^ 2 ≤ Z (2 * (2 * M)) (2 * (2 * M)) / Z (2 * M) (2 * (2 * M)) ^ 2 ∧ (1 - 80 * v ^ 2) * Z (2 * M) (2 * M) ^ 4 ≤ Z (2 * (2 * M)) (2 * (2 * M)) := by
  have m2 : 2 ≤ 2 * M := by omega
  have m4 : 2 ≤ 2 * (2 * M) := by omega
  have p := h.pos
  have d0 := (h.spec (2 * M) m2).double hM (p _ _ hM m2) (p _ _ m2 m2) (by linarith) h0
  have s1 : 1 - 2 * v ≤ Z (2 * M) (2 * (2 * M)) / Z M (2 * (2 * M)) ^ 2 := by
    refine cross (p M (2 * M) hM m2) (p (2 * M) (2 * M) m2 m2) (p _ _ hM m4) ?_ hv0 (by linarith) h0 ?_
    · have := (h.spec M hM).sq_le (n := 2 * M) m2
      rwa [h.swap _ M m4 hM, h.swap _ M m2 hM] at this
    · rw [h.swap (2 * M) (2 * (2 * M)) m2 m4]; exact d0
  have d1 := (h.spec (2 * (2 * M)) m4).double hM (p _ _ hM m4) (p _ _ m2 m4) (by linarith) s1
  have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
  have hv3 : v ^ 2 ≤ 1 / 6400 := by nlinarith
  refine ⟨le_trans (by nlinarith) d1, ?_⟩
  have e0 : (1 - 2 / 3 * v ^ 2) * Z (2 * M) (2 * M) ^ 2 ≤ Z (2 * M) (2 * (2 * M)) := by
    rw [h.swap (2 * M) (2 * (2 * M)) m2 m4]
    exact (le_div_iff₀ (pow_pos (p _ _ m2 m2) 2)).1 d0
  have e1 := chain (pow_pos (p _ _ m2 m2) 2) (by positivity) (by nlinarith) (by positivity) (by nlinarith) e0 d1 (p _ _ m2 m4)
  refine le_trans ?_ e1
  rw [← pow_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg (p _ _ m2 m2).le _)

theorem scales (h : Box2 Z) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 80) (h0 : 1 - u ≤ Z (2 * L₀) (2 * L₀) / Z L₀ (2 * L₀) ^ 2) (k : ℕ) :
    1 - 1 / 80 * (80 * u) ^ 2 ^ k ≤ Z (2 * (2 ^ k * L₀)) (2 * (2 ^ k * L₀)) / Z (2 ^ k * L₀) (2 * (2 ^ k * L₀)) ^ 2 := by
  induction k with
  | zero => simp only [pow_zero, one_mul, pow_one]; linarith
  | succ k ih =>
    have hM : 2 ≤ 2 ^ k * L₀ := hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have hx0 : 0 ≤ (80 * u) ^ 2 ^ k := by positivity
    have hx1 : (80 * u) ^ 2 ^ k ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    have h3 := (h.scale hM (by positivity) (by linarith) ih).1
    have e : 2 ^ (k + 1) * L₀ = 2 * (2 ^ k * L₀) := by ring
    have e' : (80 * u) ^ 2 ^ (k + 1) = ((80 * u) ^ 2 ^ k) ^ 2 := by rw [← pow_mul, pow_succ]
    rw [e, e']
    refine le_trans (le_of_eq ?_) h3
    ring

/-- **Between two scales.** -/
theorem between (h : Box2 Z) {n m L : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (h1 : m ≤ L) (h2 : L ≤ 2 * m) {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) (hw : w * Z n m ^ 4 ≤ Z (2 * n) (2 * m)) :
    w ≤ Z (2 * n) L / Z n L ^ 2 := by
  have hL : 2 ≤ L := hm.trans h1
  have p := h.pos
  have key : ∀ n, 2 ≤ n → ∀ {p q : ℕ}, 2 ≤ p → p ≤ q → (p : ℝ) * Real.log (Z n q) ≤ q * Real.log (Z n p) := fun n hn p' q hp hpq => by
    have := log_le' (h.spec n hn) (fun k hk => p k n hk hn) hp hpq
    rwa [h.swap q n (hp.trans hpq) hn, h.swap p' n hp hn] at this
  have a1 := key n hn hm h1
  have a2 := key (2 * n) (by omega) hL h2
  have hpnm := p n m hn hm
  have a3 := Real.log_le_log (mul_pos hw0 (pow_pos hpnm 4)) hw
  rw [Real.log_mul hw0.ne' (pow_pos hpnm 4).ne', Real.log_pow] at a3
  have a4 : Real.log w ≤ 0 := Real.log_nonpos hw0.le hw1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL2 : (L : ℝ) ≤ 2 * m := by exact_mod_cast h2
  push_cast at a2 a3
  have p1 := p (2 * n) L (by omega) hL
  have p2 := p n L hn hL
  have hP : 0 < Z (2 * n) L / Z n L ^ 2 := div_pos p1 (pow_pos p2 2)
  rw [← Real.log_le_log_iff hw0 hP, Real.log_div p1.ne' (pow_pos p2 2).ne', Real.log_pow]
  push_cast
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * m by positivity)
  have b1 : 2 * (m : ℝ) * Real.log w ≤ (L : ℝ) * Real.log w := mul_le_mul_of_nonpos_right hL2 a4
  have b2 := mul_le_mul_of_nonneg_left a3 hL0.le
  nlinarith

/-- **One box gives the purity at every larger side.** -/
theorem purity (h : Box2 Z) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 80) (h0 : 1 - u ≤ Z (2 * L₀) (2 * L₀) / Z L₀ (2 * L₀) ^ 2) {L : ℕ} (hL : 2 * L₀ ≤ L) :
    ∃ k : ℕ, 1 - 1 / 80 * (80 * u) ^ 2 ^ (k + 1) ≤ Z (2 * (2 ^ (k + 1) * L₀)) L / Z (2 ^ (k + 1) * L₀) L ^ 2 := by
  have hq : L / (2 * L₀) ≠ 0 := (Nat.div_pos hL (by omega)).ne'
  refine ⟨Nat.log 2 (L / (2 * L₀)), ?_⟩
  set k := Nat.log 2 (L / (2 * L₀)) with hk
  have l1 : 2 ^ k * (2 * L₀) ≤ L := (Nat.le_div_iff_mul_le (by omega)).1 (Nat.pow_log_le_self 2 hq)
  have l2 : L < 2 ^ (k + 1) * (2 * L₀) := (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hM : 2 ≤ 2 ^ k * L₀ := hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hx0 : 0 ≤ (80 * u) ^ 2 ^ k := by positivity
  have hx1 : (80 * u) ^ 2 ^ k ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  have hw := (h.scale hM (by positivity) (by linarith) (h.scales hL₀ hu0 hu h0 k)).2
  have e : 2 ^ (k + 1) * L₀ = 2 * (2 ^ k * L₀) := by ring
  have e' : 1 - 1 / 80 * (80 * u) ^ 2 ^ (k + 1) = 1 - 80 * (1 / 80 * (80 * u) ^ 2 ^ k) ^ 2 := by rw [pow_succ 2 k, pow_mul]; ring
  rw [e, e']
  refine h.between (m := 2 * (2 ^ k * L₀)) (by omega) (by omega) (by linarith) ?_ ?_ ?_ hw
  · have : 2 ^ (k + 1) * (2 * L₀) = 2 * (2 * (2 ^ k * L₀)) := by ring
    omega
  · nlinarith
  · nlinarith [sq_nonneg ((80 * u) ^ 2 ^ k)]

end Box2

/-! ## The two sectors of a kernel with a flip -/

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {K : C(X × X, ℝ)}

/-- The eigenvalues of a sector, with the sums of their powers. -/
theorem sector_eig (τ : Twist μ K) (hK : ∀ x y, K (x, y) = K (y, x)) (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f)) {s : ℝ} (hs : s * s = 1) :
    ∃ (ι : Type) (e : HilbertBasis ι ℝ (L2 μ)) (lam : ι → ℝ), (∀ i, 0 ≤ lam i) ∧ (∀ i, kerOp μ (τ.ker s) (e i) = lam i • e i) ∧ ∀ n, 2 ≤ n → HasSum (fun i => lam i ^ n) (τ.sec s n) := by
  obtain ⟨ι, -, e, lam, he, hsum⟩ := hasSum_eigenvalues μ (K := τ.ker s) (τ.ker_symm hK s)
  refine ⟨ι, e, lam, fun i => ?_, he, fun n hn => ?_⟩
  · have h := τ.kerOp_ker_nonneg hpos hs (e i)
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
    simpa using h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have : NeZero (j + 2) := ⟨by omega⟩
    show HasSum _ (trZ μ (τ.ker s) (j + 2))
    rw [trZ_eq_cyclic]
    exact hsum j

/-- `‖T f‖ ≤ Λ ‖f‖` when every eigenvalue is at most `Λ`. -/
theorem norm_le_of_eig {ι : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (e : HilbertBasis ι ℝ H) {T : H →L[ℝ] H} (hsymm : (T : H →ₗ[ℝ] H).IsSymmetric) {lam : ι → ℝ}
    (he : ∀ i, T (e i) = lam i • e i) (hnn : ∀ i, 0 ≤ lam i) {Λ : ℝ} (hΛ : 0 ≤ Λ) (hle : ∀ i, lam i ≤ Λ) (f : H) : ‖T f‖ ≤ Λ * ‖f‖ := by
  have hei : ∀ i (g : H), inner ℝ (e i) (T g) = lam i * inner ℝ (e i) g := fun i g => by
    have h : inner ℝ (T (e i)) g = inner ℝ (e i) (T g) := hsymm (e i) g
    rw [← h, he, real_inner_smul_left]
  have hnorm : ∀ g : H, HasSum (fun i => inner ℝ (e i) g ^ 2) (‖g‖ ^ 2) := fun g => by
    have h := e.hasSum_inner_mul_inner g g
    rw [real_inner_self_eq_norm_sq] at h
    refine h.congr_fun fun i => ?_
    rw [real_inner_comm (e i) g]; ring
  refine le_of_sq_le_sq ?_ (mul_nonneg hΛ (norm_nonneg f))
  rw [mul_pow]
  refine hasSum_le (fun i => ?_) (hnorm (T f)) ((hnorm f).mul_left _)
  rw [hei, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hnn i) (hle i) 2) (sq_nonneg _)

/-- **The ratio of a kernel from its two sectors.** -/
theorem twist_hasRatio (τ : Twist μ K) {r θ : ℝ} (hr : 0 ≤ r) {lam : ℝ} {Ω : L2 μ} (hlam : 0 < lam) (hΩ : ‖Ω‖ = 1) (hTΩ : kerOp μ (τ.ker 1) Ω = lam • Ω)
    (hoff : ∀ f, inner ℝ Ω f = 0 → ‖kerOp μ (τ.ker 1) f‖ ≤ r * lam * ‖f‖) (hodd : ∀ f, ‖kerOp μ (τ.ker (-1)) f‖ ≤ θ * lam * ‖f‖) : HasRatio (kerOp μ K) (max r θ) := by
  set T := kerOp μ K with hT
  have hker : ∀ s f, kerOp μ (τ.ker s) f = (1 / 2 : ℝ) • (T f + s • T (τ.J f)) := τ.kerOp_ker
  -- the two halves of a state
  let P : ℝ → L2 μ → L2 μ := fun s f => (1 / 2 : ℝ) • (f + s • τ.J f)
  have hTP : ∀ s f, T (P s f) = kerOp μ (τ.ker s) f := fun s f => by rw [hker]; simp only [P, map_smul, map_add]
  have hkP : ∀ s, s * s = 1 → ∀ f, kerOp μ (τ.ker s) (P s f) = kerOp μ (τ.ker s) f := fun s hs f => by
    rw [hker, hker]
    simp only [P, map_smul, map_add, τ.J_J, smul_add, smul_smul]
    have e1 : (1 / 2 : ℝ) * (s * (1 / 2) * s) = 1 / 2 * (1 / 2) := by linear_combination (1 / 4 : ℝ) * hs
    have e2 : ∀ x y : L2 μ, (1 / 2 * (1 / 2) : ℝ) • x + (1 / 2 * (1 / 2 * s)) • y + ((1 / 2 * (s * (1 / 2))) • y + (1 / 2 * (s * (1 / 2 * s))) • x) = (1 / 2 : ℝ) • x + (1 / 2 * s) • y := fun x y => by
      have : (1 / 2 * (s * (1 / 2 * s)) : ℝ) = 1 / 4 := by linear_combination (1 / 4 : ℝ) * hs
      rw [this]; module
    exact e2 _ _
  have hsum : ∀ f, P 1 f + P (-1) f = f := fun f => by simp only [P]; module
  have hperp : ∀ f g, inner ℝ (P 1 f) (P (-1) g) = 0 := fun f g => by
    simp only [P, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, conj_trivial]
    rw [τ.inner_J f (τ.J g), τ.J_J, τ.inner_J f g]
    ring
  have hJT : ∀ s, s * s = 1 → ∀ f, τ.J (kerOp μ (τ.ker s) f) = s • kerOp μ (τ.ker s) f := fun s hs f => by
    rw [hker, map_smul, map_add, map_smul, hT, τ.J_kerOp, τ.J_kerOp, τ.J_J, smul_comm s]
    congr 1
    rw [smul_add, smul_smul, hs, one_smul, add_comm]
  have hmem : ∀ s, s * s = 1 → ∀ f, kerOp μ (τ.ker s) f = P s (kerOp μ (τ.ker s) f) := fun s hs f => by
    simp only [P]; rw [hJT s hs, smul_smul, hs]; module
  -- the top state is even
  have hΩe : Ω = P 1 Ω := by
    have h1 := hmem 1 (by norm_num) Ω
    rw [hTΩ] at h1
    have h2 : P 1 (lam • Ω) = lam • P 1 Ω := by simp only [P, map_smul]; module
    rw [h2] at h1
    exact smul_right_injective _ hlam.ne' h1
  have hTΩ' : T Ω = lam • Ω := by
    have h1 := hTP 1 Ω
    rw [← hΩe, hTΩ] at h1
    exact h1
  refine ⟨lam, Ω, hlam, hΩ, hTΩ', fun f hf => ?_⟩
  have hsplit : T f = kerOp μ (τ.ker 1) f + kerOp μ (τ.ker (-1)) f := by rw [← hTP, ← hTP, ← map_add, hsum]
  have hp1 : ‖T f‖ ^ 2 = ‖kerOp μ (τ.ker 1) f‖ ^ 2 + ‖kerOp μ (τ.ker (-1)) f‖ ^ 2 := by
    rw [hsplit, hmem 1 (by norm_num) f, hmem (-1) (by norm_num) f]
    have := norm_add_sq_real (P 1 (kerOp μ (τ.ker 1) f)) (P (-1) (kerOp μ (τ.ker (-1)) f))
    rw [hperp, mul_zero, add_zero] at this
    exact this
  have hp2 : ‖f‖ ^ 2 = ‖P 1 f‖ ^ 2 + ‖P (-1) f‖ ^ 2 := by
    have := norm_add_sq_real (P 1 f) (P (-1) f)
    rw [hperp, mul_zero, add_zero, hsum] at this
    exact this
  have hΩ0 : inner ℝ Ω (P 1 f) = 0 := by
    have h1 : inner ℝ Ω (P (-1) f) = 0 := by rw [hΩe]; exact hperp _ _
    have h2 : inner ℝ Ω (P 1 f + P (-1) f) = 0 := by rw [hsum]; exact hf
    rw [inner_add_right, h1, add_zero] at h2
    exact h2
  have b1 : ‖kerOp μ (τ.ker 1) f‖ ≤ max r θ * lam * ‖P 1 f‖ := by
    rw [← hkP 1 (by norm_num) f]
    exact (hoff _ hΩ0).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hlam.le) (norm_nonneg _))
  have b2 : ‖kerOp μ (τ.ker (-1)) f‖ ≤ max r θ * lam * ‖P (-1) f‖ := by
    rw [← hkP (-1) (by norm_num) f]
    exact (hodd _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hlam.le) (norm_nonneg _))
  have hm : 0 ≤ max r θ := hr.trans (le_max_left _ _)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hp1, mul_pow, hp2]
  have c1 := pow_le_pow_left₀ (norm_nonneg _) b1 2
  have c2 := pow_le_pow_left₀ (norm_nonneg _) b2 2
  nlinarith

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.Box2.purity
#print axioms RH.TwistedTorus.twist_hasRatio
