import Vendor.Whole.Dec30.FreeString.Expect

/-!
# Vertex operators and finite combinations of kicks

* `vtx g p ρ w = ∑_i w_i e^{p² q(ρ_i)/2} cos(p ∑_j ρ_ij log y_j / g)`, `q = quad covF`: the string's `cos`, averaged with the weights `ρ_i` and renormalised. `vop`: multiplication by it,
  a sum of kicks (`vop_ae`).
* `vop_pair`: its two-point function in the vacuum is `½ ∑_ij w_i w'_j exp(p² quad covF ρ_i ρ'_j)`, up to the error of the couplings.
* `InComb P B x`: `x` is a finite combination of kicks of the vacuum with the property `P`, of total weight at most `B`. `phase_taylor`, `taylor_inComb`: `e^{i vtx}` keeps such
  combinations, up to the tail of the exponential series.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.FreeString

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.CircleTime

open scoped Topology InnerProductSpace NNReal ComplexConjugate Real

/-! ## 1. Finite combinations of kicks -/

section combos

variable {κ : Type*} (T : WaveSystem κ) {N : ℕ} [NeZero N] (g : ℝ)

/-- **`x` is a finite combination of kicks with the property `P`, of total weight at most `B`.** -/
def InComb (P : (Fin N → ℝ) → Prop) (B : ℝ) (x : HN N) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (β : ι → ℂ) (c : ι → Fin N → ℝ), (∀ j, P (c j)) ∧ ∑ j, ‖β j‖ ≤ B ∧ x = ∑ j, β j • kick T N g (c j)

variable {T g} {P P' : (Fin N → ℝ) → Prop} {B B' : ℝ} {x y : HN N}

theorem InComb.mono (h : InComb T g P B x) (hP : ∀ c, P c → P' c) (hB : B ≤ B') : InComb T g P' B' x := by
  obtain ⟨ι, i, β, c, h1, h2, h3⟩ := h
  exact ⟨ι, i, β, c, fun j => hP _ (h1 j), h2.trans hB, h3⟩

theorem InComb.zero (P : (Fin N → ℝ) → Prop) : InComb T g P 0 0 :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => 0, fun j => j.elim, by simp, by simp⟩

theorem InComb.single {c : Fin N → ℝ} (h : P c) : InComb T g P 1 (kick T N g c) :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => c, fun _ => h, by simp, by simp⟩

theorem InComb.add (h : InComb T g P B x) (h' : InComb T g P B' y) : InComb T g P (B + B') (x + y) := by
  obtain ⟨ι, i, β, c, h1, h2, h3⟩ := h
  obtain ⟨ι', i', β', c', h1', h2', h3'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim β β', Sum.elim c c', ?_, ?_, ?_⟩
  · rintro (j | j)
    · exact h1 j
    · exact h1' j
  · rw [Fintype.sum_sum_type]; exact add_le_add h2 h2'
  · rw [Fintype.sum_sum_type, h3, h3']; rfl

theorem InComb.smul (h : InComb T g P B x) (a : ℂ) : InComb T g P (‖a‖ * B) (a • x) := by
  obtain ⟨ι, i, β, c, h1, h2, h3⟩ := h
  refine ⟨ι, i, fun j => a * β j, c, h1, ?_, ?_⟩
  · simp only [norm_mul]
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  · rw [h3, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_smul _ _ _

theorem InComb.sum {ι : Type*} (s : Finset ι) {B : ι → ℝ} {x : ι → HN N} (h : ∀ j ∈ s, InComb T g P (B j) (x j)) :
    InComb T g P (∑ j ∈ s, B j) (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InComb.zero P
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem InComb.phase (h : InComb T g P B x) {d : Fin N → ℝ} (hP : ∀ c, P c → P' (d + c)) : InComb T g P' B (phaseOp (strPhase g d) x) := by
  obtain ⟨ι, i, β, c, h1, h2, h3⟩ := h
  refine ⟨ι, i, β, fun j => d + c j, fun j => hP _ (h1 j), h2, ?_⟩
  rw [h3, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, phase_kick]

theorem InComb.nonneg (h : InComb T g P B x) : 0 ≤ B := by
  obtain ⟨ι, i, β, c, -, h2, -⟩ := h
  exact (Finset.sum_nonneg fun j _ => norm_nonneg _).trans h2

theorem InComb.norm_le (h : InComb T g P B x) : ‖x‖ ≤ B := by
  obtain ⟨ι, i, β, c, -, h2, h3⟩ := h
  rw [h3]
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) h2)
  exact Finset.sum_congr rfl fun j _ => by rw [norm_smul, norm_kick, mul_one]

end combos

/-! ## 2. The vertex operators -/

section vertex

variable {N : ℕ}

/-- The renormalised weights. -/
def amp (p : ℝ) (ρ : Fin N → Fin N → ℝ) (w : Fin N → ℝ) (i : Fin N) : ℝ := w i * Real.exp (p ^ 2 * quad covF (ρ i) (ρ i) / 2)

/-- **The renormalised cosine of the string**, averaged with the weights `ρ_i` round the point `i` and summed with the weights `w_i`. -/
def vtx (g p : ℝ) (ρ : Fin N → Fin N → ℝ) (w : Fin N → ℝ) : C(Fin N → ℍ, ℝ) :=
  ⟨fun z => ∑ i, amp p ρ w i * Real.cos (strPhase g (p • ρ i) z), by fun_prop⟩

theorem vtx_apply (g p : ℝ) (ρ : Fin N → Fin N → ℝ) (w : Fin N → ℝ) (z : Fin N → ℍ) : vtx g p ρ w z = ∑ i, amp p ρ w i * Real.cos (strPhase g (p • ρ i) z) := rfl

/-- Multiplication by `vtx`, as a sum of kicks. -/
def vop (g p : ℝ) (ρ : Fin N → Fin N → ℝ) (w : Fin N → ℝ) : HN N →L[ℂ] HN N :=
  ∑ i, ((amp p ρ w i / 2 : ℝ) : ℂ) • (phaseOp (strPhase g (p • ρ i)) + phaseOp (strPhase g (-(p • ρ i))))

variable (g p : ℝ) (ρ : Fin N → Fin N → ℝ) (w : Fin N → ℝ)

theorem vop_apply (F : HN N) : vop g p ρ w F = ∑ i, ((amp p ρ w i / 2 : ℝ) : ℂ) • (phaseOp (strPhase g (p • ρ i)) F + phaseOp (strPhase g (-(p • ρ i))) F) := by
  rw [vop, sum_apply]; rfl

theorem vop_ae (F : HN N) : (vop g p ρ w F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (vtx g p ρ w z : ℂ) * F z := by
  rw [vop_apply]
  filter_upwards [coeFn_sum_smul (fun i => ((amp p ρ w i / 2 : ℝ) : ℂ)) fun i => phaseOp (strPhase g (p • ρ i)) F + phaseOp (strPhase g (-(p • ρ i))) F,
    ae_all_iff.2 fun i => Lp.coeFn_add (phaseOp (strPhase g (p • ρ i)) F) (phaseOp (strPhase g (-(p • ρ i))) F), ae_all_iff.2 fun i => phaseOp_ae (strPhase g (p • ρ i)) F,
    ae_all_iff.2 fun i => phaseOp_ae (strPhase g (-(p • ρ i))) F] with z h1 h2 h3 h4
  rw [h1, vtx_apply, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2, Pi.add_apply, h3, h4, strPhase_neg, ContinuousMap.neg_apply, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
  push_cast
  ring

theorem vop_pow_ae (F : HN N) (k : ℕ) : ((vop g p ρ w ^ k) F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (vtx g p ρ w z : ℂ) ^ k * F z := by
  induction k with
  | zero => exact ae_of_all _ fun z => by simp
  | succ k ih =>
    rw [show (vop g p ρ w ^ (k + 1)) F = vop g p ρ w ((vop g p ρ w ^ k) F) by rw [pow_succ']; rfl]
    filter_upwards [vop_ae g p ρ w ((vop g p ρ w ^ k) F), ih] with z h1 h2
    rw [h1, h2]; ring

theorem abs_vtx_le (z : Fin N → ℍ) : |vtx g p ρ w z| ≤ ∑ i, |amp p ρ w i| := by
  rw [vtx_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

end vertex

/-! ## 3. The exponential series -/

/-- The tail of the exponential series. -/
def tl (S : ℝ) (K : ℕ) : ℝ := Real.exp S - ∑ m ∈ Finset.range K, S ^ m / m.factorial

theorem tl_eq (S : ℝ) (K : ℕ) : tl S K = ∑' m, S ^ (m + K) / (m + K).factorial := by
  have h := (Real.summable_pow_div_factorial S).sum_add_tsum_nat_add K
  have e : Real.exp S = ∑' m, S ^ m / m.factorial := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [tl, e, ← h]; ring

theorem tl_mono {S S' : ℝ} (h0 : 0 ≤ S) (h : S ≤ S') (K : ℕ) : tl S K ≤ tl S' K := by
  rw [tl_eq, tl_eq]
  refine Summable.tsum_le_tsum (fun m => ?_) ((summable_nat_add_iff K).2 (Real.summable_pow_div_factorial S)) ((summable_nat_add_iff K).2 (Real.summable_pow_div_factorial S'))
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 h _) (by positivity)

theorem tl_tendsto (S : ℝ) : Tendsto (tl S) atTop (𝓝 0) := by
  have h := (Real.summable_pow_div_factorial S).hasSum.tendsto_sum_nat
  have e : Real.exp S = ∑' m, S ^ m / m.factorial := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [← e] at h
  have h2 := h.const_sub (Real.exp S)
  rwa [sub_self] at h2

theorem sum_le_exp {S : ℝ} (h0 : 0 ≤ S) (K : ℕ) : ∑ m ∈ Finset.range K, S ^ m / m.factorial ≤ Real.exp S := Real.sum_le_exp_of_nonneg h0 K

section taylor

variable {N : ℕ} (g p : ℝ) (ρ : Fin N → Fin N → ℝ) (w : Fin N → ℝ)

/-- The Taylor polynomial of `e^{i vtx}`. -/
def tay (K : ℕ) (F : HN N) : HN N := ∑ k : Fin K, (Complex.I ^ (k : ℕ) / ((k : ℕ).factorial : ℂ)) • (vop g p ρ w ^ (k : ℕ)) F

/-- **The Taylor polynomial of `e^{i vtx}`, uniformly in the state.** -/
theorem phase_taylor {S : ℝ} (hS : ∑ i, |amp p ρ w i| ≤ S) (K : ℕ) (F : HN N) : ‖phaseOp (vtx g p ρ w) F - tay g p ρ w K F‖ ≤ tl S K * ‖F‖ := by
  have hS0 : 0 ≤ ∑ i, |amp p ρ w i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (phaseOp (vtx g p ρ w) F) (tay g p ρ w K F), phaseOp_ae (vtx g p ρ w) F,
    coeFn_sum_smul (fun k : Fin K => (Complex.I ^ (k : ℕ) / ((k : ℕ).factorial : ℂ))) fun k => (vop g p ρ w ^ (k : ℕ)) F,
    ae_all_iff.2 fun k : Fin K => vop_pow_ae g p ρ w F k] with z h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2]
  have e : (tay g p ρ w K F : (Fin N → ℍ) → ℂ) z = (∑ m ∈ Finset.range K, ((vtx g p ρ w z : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)) * F z := by
    rw [tay, h3, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range (fun m => ((vtx g p ρ w z : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) * F z) K]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h4, mul_pow]; ring
  rw [e, ← sub_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum _ K).trans ?_
  have hn : ‖(vtx g p ρ w z : ℂ) * Complex.I‖ = |vtx g p ρ w z| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hn]
  exact tl_mono (abs_nonneg _) ((abs_vtx_le g p ρ w z).trans hS) K

/-- One more kick by a vertex operator. -/
def Step (P : (Fin N → ℝ) → Prop) (c' : Fin N → ℝ) : Prop := ∃ (c : Fin N → ℝ) (i : Fin N), P c ∧ amp p ρ w i ≠ 0 ∧ (c' = p • ρ i + c ∨ c' = -(p • ρ i) + c)

/-- `k` more kicks. -/
def Reach (P : (Fin N → ℝ) → Prop) : ℕ → (Fin N → ℝ) → Prop
  | 0 => P
  | k + 1 => Step p ρ w (Reach P k)

variable {κ : Type*} {T : WaveSystem κ} [NeZero N] {g p ρ w} {P : (Fin N → ℝ) → Prop} {B S : ℝ} {x : HN N}

theorem InComb.vop (h : InComb T g P B x) : InComb T g (Step p ρ w P) ((∑ i, |amp p ρ w i|) * B) (vop g p ρ w x) := by
  rw [vop_apply, Finset.sum_mul]
  refine InComb.sum _ fun i _ => ?_
  by_cases ha : amp p ρ w i = 0
  · rw [ha]; simpa using InComb.zero (T := T) (g := g) (Step p ρ w P)
  · have h1 := (h.phase (P' := Step p ρ w P) (d := p • ρ i) fun c hc => ⟨c, i, hc, ha, Or.inl rfl⟩).add
      (h.phase (P' := Step p ρ w P) (d := -(p • ρ i)) fun c hc => ⟨c, i, hc, ha, Or.inr rfl⟩)
    refine (h1.smul ((amp p ρ w i / 2 : ℝ) : ℂ)).mono (fun _ h => h) (le_of_eq ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]; ring

theorem InComb.vop_pow (h : InComb T g P B x) (k : ℕ) : InComb T g (Reach p ρ w P k) ((∑ i, |amp p ρ w i|) ^ k * B) ((FreeString.vop g p ρ w ^ k) x) := by
  induction k with
  | zero => simpa [Reach] using h
  | succ k ih =>
    rw [show (FreeString.vop g p ρ w ^ (k + 1)) x = FreeString.vop g p ρ w ((FreeString.vop g p ρ w ^ k) x) by rw [pow_succ']; rfl]
    refine (ih.vop (p := p) (ρ := ρ) (w := w)).mono (fun _ h => h) (le_of_eq ?_)
    ring

/-- **The Taylor polynomial of a combination of kicks is one.** -/
theorem InComb.tay (h : InComb T g P B x) (hS : ∑ i, |amp p ρ w i| ≤ S) (K : ℕ) :
    InComb T g (fun c => ∃ k < K, Reach p ρ w P k c) (Real.exp S * B) (tay g p ρ w K x) := by
  have hS0 : 0 ≤ ∑ i, |amp p ρ w i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 := InComb.sum (T := T) (g := g) (P := fun c => ∃ k < K, Reach p ρ w P k c) (Finset.univ : Finset (Fin K))
    (B := fun k => ‖Complex.I ^ (k : ℕ) / ((k : ℕ).factorial : ℂ)‖ * ((∑ i, |amp p ρ w i|) ^ (k : ℕ) * B))
    (x := fun k => (Complex.I ^ (k : ℕ) / ((k : ℕ).factorial : ℂ)) • (FreeString.vop g p ρ w ^ (k : ℕ)) x) fun k _ =>
      ((h.vop_pow (p := p) (ρ := ρ) (w := w) k).mono (fun c hc => ⟨k, k.2, hc⟩) le_rfl).smul _
  refine h1.mono (fun _ h => h) ?_
  have e : ∀ k : Fin K, ‖Complex.I ^ (k : ℕ) / ((k : ℕ).factorial : ℂ)‖ * ((∑ i, |amp p ρ w i|) ^ (k : ℕ) * B) =
      (∑ i, |amp p ρ w i|) ^ (k : ℕ) / (k : ℕ).factorial * B := fun k => by
    rw [norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast]; ring
  rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun m => (∑ i, |amp p ρ w i|) ^ m / (m.factorial : ℝ)) K]
  exact mul_le_mul_of_nonneg_right ((sum_le_exp hS0 K).trans (Real.exp_le_exp.2 hS)) h.nonneg

end taylor

/-! ## 4. A phase on a state below the vacuum -/

section below

variable {N : ℕ}

/-- **Two phases differ on a state no more than the two fields do on a state above it.** -/
theorem phase_sub_le (s s' : C(Fin N → ℍ, ℝ)) {x o d : HN N} (hx : ∀ᵐ z ∂muN N, ‖x z‖ ≤ ‖o z‖)
    (hd : (d : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ((s z - s' z : ℝ) : ℂ) * o z) : ‖phaseOp s x - phaseOp s' x‖ ≤ ‖d‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Lp.coeFn_sub (phaseOp s x) (phaseOp s' x), phaseOp_ae s x, phaseOp_ae s' x, hx, hd] with z h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, h5, ← sub_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul ?_ h4 (norm_nonneg _) (abs_nonneg _)
  have e : Complex.exp ((s z : ℂ) * Complex.I) - Complex.exp ((s' z : ℂ) * Complex.I) =
      Complex.exp ((s' z : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((s z - s' z : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [e, norm_mul, norm_phase, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

end below

/-! ## 5. The two-point function in the vacuum -/

section pair

variable {κ : Type*} (T : WaveSystem κ) {er : ℕ → ℝ} {g : ℕ → ℝ} (hg : Tuned T er g) {n : ℕ}
include hg

/-- `⟪Ω, ψ_c⟫` for a kick of either momentum. -/
theorem omg_close {c : Fin (n + 1) → ℝ} (hc : ∀ j, |c j| ≤ sz n) (h : ∑ j, c j = 0 ∨ (sz n)⁻¹ ≤ |∑ j, c j|) :
    ‖omg T (g n) c - (if ∑ j, c j = 0 then ((Real.exp (-(quad covF c c / 2)) : ℝ) : ℂ) else 0)‖ ≤ er n := by
  split_ifs with h0
  · exact hg.zero n c hc h0
  · rw [sub_zero]; exact hg.mom n c hc (h.resolve_left h0)

theorem er_nonneg (n : ℕ) : 0 ≤ er n :=
  (norm_nonneg _).trans (hg.zero n 0 (fun j => by simpa using (sz_pos n).le) (by simp))

/-- **The two-point function of the vertex operators in the vacuum.** -/
theorem vop_pair {p : ℝ} {ρ ρ' : Fin (n + 1) → Fin (n + 1) → ℝ} (w w' : Fin (n + 1) → ℝ) (h1 : ∀ i, ∑ j, ρ i j = 1) (h1' : ∀ i, ∑ j, ρ' i j = 1)
    (hb : ∀ i j, |ρ i j| ≤ 1) (hb' : ∀ i j, |ρ' i j| ≤ 1) (hp : 2 * |p| ≤ sz n) (hp' : (sz n)⁻¹ ≤ 2 * |p|) :
    ‖⟪vop (g n) p ρ w (vac T (n + 1) (cpl_nonneg (g n))), vop (g n) p ρ' w' (vac T (n + 1) (cpl_nonneg (g n)))⟫_ℂ -
      (((∑ i, ∑ j, w i * w' j * Real.exp (p ^ 2 * quad covF (ρ i) (ρ' j))) / 2 : ℝ) : ℂ)‖ ≤ (∑ i, |amp p ρ w i|) * (∑ j, |amp p ρ' w' j|) * er n := by
  have her := er_nonneg T hg n
  have k0 : ∀ d : Fin (n + 1) → ℝ, phaseOp (strPhase (g n) d) (vac T (n + 1) (cpl_nonneg (g n))) = kick T (n + 1) (g n) d := fun _ => rfl
  have e1 : ⟪vop (g n) p ρ w (vac T (n + 1) (cpl_nonneg (g n))), vop (g n) p ρ' w' (vac T (n + 1) (cpl_nonneg (g n)))⟫_ℂ =
      ∑ i, ∑ j, ((amp p ρ w i / 2 : ℝ) : ℂ) * ((amp p ρ' w' j / 2 : ℝ) : ℂ) * ((omg T (g n) (p • ρ' j - p • ρ i) + omg T (g n) (p • ρ' j - -(p • ρ i))) +
        (omg T (g n) (-(p • ρ' j) - p • ρ i) + omg T (g n) (-(p • ρ' j) - -(p • ρ i)))) := by
    rw [vop_apply, vop_apply, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [k0, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_kick, Complex.conj_ofReal]
    ring
  have e2 : (((∑ i, ∑ j, w i * w' j * Real.exp (p ^ 2 * quad covF (ρ i) (ρ' j))) / 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, ((amp p ρ w i / 2 : ℝ) : ℂ) * ((amp p ρ' w' j / 2 : ℝ) : ℂ) *
        ((((Real.exp (-(quad covF (p • ρ' j - p • ρ i) (p • ρ' j - p • ρ i) / 2)) : ℝ) : ℂ) + 0) +
        (0 + ((Real.exp (-(quad covF (p • ρ' j - p • ρ i) (p • ρ' j - p • ρ i) / 2)) : ℝ) : ℂ))) := by
    rw [Finset.sum_div, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have q1 : quad covF (p • ρ' j - p • ρ i) (p • ρ' j - p • ρ i) = p ^ 2 * (quad covF (ρ' j) (ρ' j) + quad covF (ρ i) (ρ i) - 2 * quad covF (ρ i) (ρ' j)) := by
      simp only [quad_sub_left, quad_sub_right, quad_smul_left, quad_smul_right]
      rw [quad_symm covF (ρ' j) (ρ i)]; ring
    rw [q1, amp, amp]
    have q2 : Real.exp (p ^ 2 * quad covF (ρ i) (ρ' j)) = Real.exp (p ^ 2 * quad covF (ρ i) (ρ i) / 2) * Real.exp (p ^ 2 * quad covF (ρ' j) (ρ' j) / 2) *
        Real.exp (-(p ^ 2 * (quad covF (ρ' j) (ρ' j) + quad covF (ρ i) (ρ i) - 2 * quad covF (ρ i) (ρ' j)) / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [q2]
    push_cast
    ring
  have hs : ∀ (a : ℝ) (i : Fin (n + 1)), ∑ k, (a • ρ i) k = a := fun a i => by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [← Finset.mul_sum, h1, mul_one]
  have hs' : ∀ (a : ℝ) (i : Fin (n + 1)), ∑ k, (a • ρ' i) k = a := fun a i => by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [← Finset.mul_sum, h1', mul_one]
  have hle : ∀ i j k, |(p • ρ' j) k| + |(p • ρ i) k| ≤ sz n := fun i j k => by
    refine le_trans ?_ hp
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    nlinarith [hb i k, hb' j k, abs_nonneg p]
  have hp0 : 0 < 2 * |p| := lt_of_lt_of_le (inv_pos.2 (sz_pos n)) hp'
  have hpne : p ≠ 0 := fun h => by rw [h] at hp0; simp at hp0
  have t : ∀ i j, ‖((omg T (g n) (p • ρ' j - p • ρ i) + omg T (g n) (p • ρ' j - -(p • ρ i))) +
        (omg T (g n) (-(p • ρ' j) - p • ρ i) + omg T (g n) (-(p • ρ' j) - -(p • ρ i)))) -
      ((((Real.exp (-(quad covF (p • ρ' j - p • ρ i) (p • ρ' j - p • ρ i) / 2)) : ℝ) : ℂ) + 0) +
        (0 + ((Real.exp (-(quad covF (p • ρ' j - p • ρ i) (p • ρ' j - p • ρ i) / 2)) : ℝ) : ℂ)))‖ ≤ 4 * er n := fun i j => by
    have a1 := hg.zero n (p • ρ' j - p • ρ i) (fun k => (abs_sub _ _).trans (hle i j k)) (by
      simp only [Pi.sub_apply]; rw [Finset.sum_sub_distrib, hs, hs', sub_self])
    have a2 := hg.mom n (p • ρ' j - -(p • ρ i)) (fun k => by
      rw [Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add]; exact (abs_add_le _ _).trans (hle i j k)) (by
      simp only [Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add]; rw [Finset.sum_add_distrib, hs, hs', ← two_mul, abs_mul, abs_two]; exact hp')
    have a3 := hg.mom n (-(p • ρ' j) - p • ρ i) (fun k => by
      rw [Pi.sub_apply, Pi.neg_apply, ← neg_add', abs_neg]; exact (abs_add_le _ _).trans (hle i j k)) (by
      simp only [Pi.sub_apply, Pi.neg_apply]; rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, hs, hs', ← neg_add', abs_neg, ← two_mul, abs_mul, abs_two]; exact hp')
    have a4 := hg.zero n (-(p • ρ' j) - -(p • ρ i)) (fun k => by
      rw [Pi.sub_apply, Pi.neg_apply, Pi.neg_apply, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]; exact (abs_sub _ _).trans (hle i j k)) (by
      simp only [Pi.sub_apply, Pi.neg_apply]; rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib, hs, hs', sub_self])
    have q3 : quad covF (-(p • ρ' j) - -(p • ρ i)) (-(p • ρ' j) - -(p • ρ i)) = quad covF (p • ρ' j - p • ρ i) (p • ρ' j - p • ρ i) := by
      rw [show -(p • ρ' j) - -(p • ρ i) = -(p • ρ' j - p • ρ i) by abel, quad_neg_left, quad_neg_right, neg_neg]
    rw [q3] at a4
    set E : ℂ := ((Real.exp (-(quad covF (p • ρ' j - p • ρ i) (p • ρ' j - p • ρ i) / 2)) : ℝ) : ℂ)
    calc _ = ‖((omg T (g n) (p • ρ' j - p • ρ i) - E) + omg T (g n) (p • ρ' j - -(p • ρ i))) + (omg T (g n) (-(p • ρ' j) - p • ρ i) + (omg T (g n) (-(p • ρ' j) - -(p • ρ i)) - E))‖ := by
          congr 1; ring
      _ ≤ (er n + er n) + (er n + er n) := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add a1 a2)) ((norm_add_le _ _).trans (add_le_add a3 a4)))
      _ = 4 * er n := by ring
  rw [e1, e2, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_two]
  refine (mul_le_mul_of_nonneg_left (t i j) (by positivity)).trans (le_of_eq ?_)
  ring

end pair

end RH.GravityLaw.FreeString
