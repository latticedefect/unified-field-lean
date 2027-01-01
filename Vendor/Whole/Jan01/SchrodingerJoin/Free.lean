import Vendor.Whole.Jan01.SchrodingerJoin.Box

/-!
# Every packet of waves in all of space: the hop becomes Schrödinger's equation, with the error

**In plain words.** Take any packet of waves `φ`, whose waves of large momentum are few enough (`∫ (1 + |k|⁴)|φ| < ∞`). Let it run on the face-centred lattice at the spacing `a`, by hopping, and let it run in space by Schrödinger's equation. Both solutions are written down here. They start the same, and at the time `t` they differ,
at every place, by at most `|t| a²/(16 m) ∫ |k|⁴ |φ|`.

* `packet ω φ t x = ∫ e^{i(k·x − t ω(k))} φ(k) dk`. `Tame`: the condition on `φ`. Values in any space, so for spinors too.
* `packet_solves`: with `ω = |k|²/2m` it solves `i ∂_t ψ = −(1/2m) ∇² ψ`. `packet_hops`: with `ω = σ_a(k)/2m`, `σ_a` the tree's `sym`, it solves the same with the hop in the place of `∇²`.
* **`hop_to_schrodinger`**: the theorem.

Used by name: `RH.ThesisCh10.Continuum.sym`, `symbol_rate`.

**What it is not.** No potential here; for that see `Box.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SchrodingerJoin

open MeasureTheory Filter Topology Matrix RH.ThesisCh10.Continuum

/-- Momentum, or place. -/
abbrev K := Fin 3 → ℝ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The phase of the wave `k`. -/
def wave (ω : K → ℝ) (t : ℝ) (x k : K) : ℂ := Complex.exp (Complex.I * ((k ⬝ᵥ x - t * ω k : ℝ) : ℂ))

/-- A packet of waves, each with a factor `c`. -/
def pk (c : K → ℂ) (ω : K → ℝ) (φ : K → F) (t : ℝ) (x : K) : F := ∫ k, (c k * wave ω t x k) • φ k

/-- **The packet of the waves `φ`**, the wave `k` with the energy `ω k`. -/
def packet (ω : K → ℝ) (φ : K → F) (t : ℝ) (x : K) : F := ∫ k, wave ω t x k • φ k

theorem packet_eq (ω : K → ℝ) (φ : K → F) (t : ℝ) (x : K) : packet ω φ t x = pk (fun _ => 1) ω φ t x := by simp [packet, pk]

/-- The waves of large momentum are few. -/
structure Tame (φ : K → F) : Prop where
  meas : AEStronglyMeasurable φ volume
  int : Integrable fun k => (1 + nsq k ^ 2) * ‖φ k‖

/-- A factor that the condition allows. -/
structure Mild (c : K → ℂ) : Prop where
  cont : Continuous c
  bound : ∃ C, 0 ≤ C ∧ ∀ k, ‖c k‖ ≤ C * (1 + nsq k ^ 2)

theorem nsq_cont : Continuous nsq := by unfold nsq; fun_prop

theorem norm_wave (ω : K → ℝ) (t : ℝ) (x k : K) : ‖wave ω t x k‖ = 1 := by
  rw [wave, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

theorem wave_cont {ω : K → ℝ} (hω : Continuous ω) (t : ℝ) (x : K) : Continuous (wave ω t x) := by unfold wave; fun_prop

theorem Tame.integrable {φ : K → F} (h : Tame φ) {c : K → ℂ} (hc : Mild c) : Integrable fun k => c k • φ k := by
  obtain ⟨C, hC, hb⟩ := hc.bound
  refine (h.int.const_mul C).mono' (hc.cont.aestronglyMeasurable.smul h.meas) (.of_forall fun k => ?_)
  rw [norm_smul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _)

theorem Mild.wave {c : K → ℂ} (hc : Mild c) {ω : K → ℝ} (hω : Continuous ω) (t : ℝ) (x : K) : Mild fun k => c k * wave ω t x k :=
  ⟨hc.cont.mul (wave_cont hω t x), by simpa only [norm_mul, norm_wave, mul_one] using hc.bound⟩

theorem mild_one : Mild fun _ => 1 := ⟨continuous_const, 1, zero_le_one, fun k => by rw [norm_one, one_mul]; nlinarith [sq_nonneg (nsq k)]⟩

theorem nsq_le (k : K) : nsq k ≤ 1 + nsq k ^ 2 := by nlinarith [sq_nonneg (nsq k - 1), nsq_nonneg k]

theorem comp_sq_le (k : K) (i : Fin 3) : k i ^ 2 ≤ nsq k := by
  have : nsq k = k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 := by simp [nsq, dotProduct, Fin.sum_univ_three]; ring
  rw [this]; fin_cases i <;> simp <;> nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2)]

theorem comp_le (k : K) (i : Fin 3) : |k i| ≤ 1 + nsq k ^ 2 := by
  have h1 := comp_sq_le k i
  have h2 := nsq_le k
  have h3 : |k i| ≤ (1 + k i ^ 2) / 2 := by nlinarith [sq_nonneg (|k i| - 1), sq_abs (k i)]
  nlinarith [sq_nonneg (nsq k)]

/-- A packet changes along a parameter as its waves do. -/
theorem pk_deriv {φ : K → F} (h : Tame φ) {p : ℝ → K → ℂ} {p' : ℝ → K → ℂ} (m : ∀ s, Mild (p s)) (m' : ∀ s, Mild (p' s)) {C : ℝ} (b : ∀ s k, ‖p' s k‖ ≤ C * (1 + nsq k ^ 2)) (d : ∀ s k, HasDerivAt (fun s => p s k) (p' s k) s) (s : ℝ) :
    HasDerivAt (fun s => ∫ k, p s k • φ k) (∫ k, p' s k • φ k) s :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun k => C * ((1 + nsq k ^ 2) * ‖φ k‖)) univ_mem (.of_forall fun s => (h.integrable (m s)).aestronglyMeasurable) (h.integrable (m s)) (h.integrable (m' s)).aestronglyMeasurable
    (.of_forall fun k s _ => by rw [norm_smul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (b s k) (norm_nonneg _)) (h.int.const_mul C) (.of_forall fun k s _ => (d s k).smul_const _)).2

theorem wave_time (ω : K → ℝ) (x k : K) (t : ℝ) : HasDerivAt (fun t => wave ω t x k) (-Complex.I * ω k * wave ω t x k) t := by
  have h1 : HasDerivAt (fun t : ℝ => k ⬝ᵥ x - t * ω k) (-ω k) t := by simpa using ((hasDerivAt_id t).mul_const (ω k)).const_sub (k ⬝ᵥ x)
  refine ((h1.ofReal_comp.const_mul Complex.I).cexp).congr_deriv ?_
  rw [wave]; push_cast; ring

theorem wave_line (ω : K → ℝ) (t : ℝ) (x w k : K) (s : ℝ) : HasDerivAt (fun s : ℝ => wave ω t (x + s • w) k) (Complex.I * (k ⬝ᵥ w : ℝ) * wave ω t (x + s • w) k) s := by
  have h1 : HasDerivAt (fun s : ℝ => k ⬝ᵥ (x + s • w) - t * ω k) (k ⬝ᵥ w) s := by
    have : (fun s : ℝ => k ⬝ᵥ (x + s • w) - t * ω k) = fun s : ℝ => s * (k ⬝ᵥ w) + (k ⬝ᵥ x - t * ω k) := by funext s; rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    rw [this]; simpa using ((hasDerivAt_id s).mul_const (k ⬝ᵥ w)).add_const (k ⬝ᵥ x - t * ω k)
  refine ((h1.ofReal_comp.const_mul Complex.I).cexp).congr_deriv ?_
  rw [wave]; ring

/-- In time a packet changes by its energies. -/
theorem packet_time {φ : K → F} (h : Tame φ) {ω : K → ℝ} (hω : Continuous ω) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ k, |ω k| ≤ C * (1 + nsq k ^ 2)) (t : ℝ) (x : K) :
    HasDerivAt (fun t => packet ω φ t x) (-Complex.I • pk (fun k => (ω k : ℂ)) ω φ t x) t := by
  have n : ∀ t k, ‖-Complex.I * ω k * wave ω t x k‖ ≤ C * (1 + nsq k ^ 2) := fun t k => by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, norm_wave, one_mul, mul_one, Complex.norm_real]; exact hb k
  refine (pk_deriv h (p := fun t k => wave ω t x k) (p' := fun t k => -Complex.I * ω k * wave ω t x k) (fun t => by simpa using mild_one.wave hω t x)
    (fun t => ⟨by have := wave_cont hω t x; fun_prop, C, hC, n t⟩) n (fun t k => wave_time ω x k t) t).congr_deriv ?_
  rw [pk, ← integral_smul]
  refine integral_congr_ae (.of_forall fun k => ?_)
  simp only [smul_smul, mul_assoc]

/-- The Laplacian in space. -/
def lapx (f : K → F) (x : K) : F := ∑ i : Fin 3, deriv (deriv fun s : ℝ => f (x + s • (Pi.single i 1 : K))) 0

/-- The hop at the spacing `a`. -/
def hopx (a : ℝ) (f : K → F) (x : K) : F := ((1 / (4 * a ^ 2) : ℝ) : ℂ) • ∑ v, (f (x + a • nb v) - f x)

/-- The Laplacian of a packet. -/
theorem lap_packet {φ : K → F} (h : Tame φ) {ω : K → ℝ} (hω : Continuous ω) (t : ℝ) (x : K) : lapx (packet ω φ t) x = -pk (fun k => (nsq k : ℂ)) ω φ t x := by
  have m1 : ∀ i : Fin 3, Mild fun k => Complex.I * ((k ⬝ᵥ (Pi.single i 1 : K) : ℝ) : ℂ) := fun i => ⟨by fun_prop, 1, zero_le_one, fun k => by
    rw [norm_mul, Complex.norm_I, one_mul, one_mul, Complex.norm_real, dotProduct_single_one]; exact comp_le k i⟩
  have m2 : ∀ i : Fin 3, Mild fun k => Complex.I * ((k ⬝ᵥ (Pi.single i 1 : K) : ℝ) : ℂ) * (Complex.I * ((k ⬝ᵥ (Pi.single i 1 : K) : ℝ) : ℂ)) := fun i => ⟨by fun_prop, 1, zero_le_one, fun k => by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul, Complex.norm_real, dotProduct_single_one, Real.norm_eq_abs, abs_mul_abs_self, ← sq]; exact (comp_sq_le k i).trans (nsq_le k)⟩
  have d1 : ∀ i : Fin 3, (deriv fun s : ℝ => packet ω φ t (x + s • (Pi.single i 1 : K))) = fun s => pk (fun k => Complex.I * ((k ⬝ᵥ (Pi.single i 1 : K) : ℝ) : ℂ)) ω φ t (x + s • (Pi.single i 1 : K)) := fun i => by
    funext s
    obtain ⟨C, _, hC⟩ := (m1 i).bound
    exact (pk_deriv h (p := fun s k => wave ω t (x + s • (Pi.single i 1 : K)) k) (fun s => by simpa using mild_one.wave hω t _) (fun s => (m1 i).wave hω t _)
      (fun s k => by rw [norm_mul, norm_wave, mul_one]; exact hC k) (fun s k => wave_line ω t x _ k s) s).deriv
  have d2 : ∀ i : Fin 3, deriv (deriv fun s : ℝ => packet ω φ t (x + s • (Pi.single i 1 : K))) 0 = pk (fun k => Complex.I * ((k ⬝ᵥ (Pi.single i 1 : K) : ℝ) : ℂ) * (Complex.I * ((k ⬝ᵥ (Pi.single i 1 : K) : ℝ) : ℂ))) ω φ t x := fun i => by
    rw [d1]
    obtain ⟨C, _, hC⟩ := (m2 i).bound
    have := (pk_deriv h (p := fun s k => Complex.I * ((k ⬝ᵥ (Pi.single i 1 : K) : ℝ) : ℂ) * wave ω t (x + s • (Pi.single i 1 : K)) k) (fun s => (m1 i).wave hω t _) (fun s => (m2 i).wave hω t _)
      (fun s k => by rw [norm_mul, norm_wave, mul_one]; exact hC k)
      (fun s k => ((wave_line ω t x _ k s).const_mul (Complex.I * ((k ⬝ᵥ (Pi.single i 1 : K) : ℝ) : ℂ))).congr_deriv (by ring)) 0).deriv
    rw [zero_smul, add_zero] at this
    exact this
  rw [lapx, Finset.sum_congr rfl fun i _ => d2 i]
  simp only [pk]
  rw [← integral_finset_sum _ fun i _ => h.integrable ((m2 i).wave hω t x), ← integral_neg]
  refine integral_congr_ae (.of_forall fun k => ?_)
  simp only [dotProduct_single_one, Fin.sum_univ_three, ← add_smul, ← neg_smul]
  congr 1
  have e : nsq k = k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 := by simp [nsq, dotProduct, Fin.sum_univ_three]; ring
  rw [e]; push_cast; linear_combination (((k 0 : ℂ)) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2) * wave ω t x k * Complex.I_mul_I

/-- The twelve hops of a wave. -/
theorem twelve_phases (a : ℝ) (k : K) : ∑ v, (Complex.exp (Complex.I * ((a * (k ⬝ᵥ nb v) : ℝ) : ℂ)) - 1) = -((∑ v, (1 - Real.cos (a * (k ⬝ᵥ nb v))) : ℝ) : ℂ) := by
  have s0 : ∑ v, Real.sin (a * (k ⬝ᵥ nb v)) = 0 := by
    have h := sum_opp fun v => Real.sin (a * (k ⬝ᵥ nb v))
    simp only [nb_opp, dotProduct_neg, mul_neg, Real.sin_neg, Finset.sum_neg_distrib] at h
    linarith
  have e : ∀ v, Complex.exp (Complex.I * ((a * (k ⬝ᵥ nb v) : ℝ) : ℂ)) - 1 = -((1 - Real.cos (a * (k ⬝ᵥ nb v)) : ℝ) : ℂ) + ((Real.sin (a * (k ⬝ᵥ nb v)) : ℝ) : ℂ) * Complex.I := fun v => by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, s0]
  simp

theorem sym_cont (a : ℝ) : Continuous (sym a) := by unfold sym; fun_prop

theorem sym_mem {a : ℝ} (ha : a ≠ 0) (k : K) : 0 ≤ sym a k ∧ sym a k ≤ nsq k :=
  ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => by linarith [Real.cos_le_one (a * (k ⬝ᵥ nb v))]), by linarith [(symbol_rate ha k).1]⟩

/-- The hop of a packet. -/
theorem hop_packet {φ : K → F} (h : Tame φ) {ω : K → ℝ} (hω : Continuous ω) (a t : ℝ) (x : K) : hopx a (packet ω φ t) x = -pk (fun k => (sym a k : ℂ)) ω φ t x := by
  have i1 : ∀ x, Integrable fun k => wave ω t x k • φ k := fun x => by simpa using h.integrable (mild_one.wave hω t x)
  have e : ∀ v, packet ω φ t (x + a • nb v) - packet ω φ t x = ∫ k, ((Complex.exp (Complex.I * ((a * (k ⬝ᵥ nb v) : ℝ) : ℂ)) - 1) * wave ω t x k) • φ k := fun v => by
    rw [packet, packet, ← integral_sub (i1 _) (i1 _)]
    refine integral_congr_ae (.of_forall fun k => ?_)
    have : wave ω t (x + a • nb v) k = Complex.exp (Complex.I * ((a * (k ⬝ᵥ nb v) : ℝ) : ℂ)) * wave ω t x k := by
      rw [wave, wave, ← Complex.exp_add, dotProduct_add, dotProduct_smul, smul_eq_mul]; congr 1; push_cast; ring
    simp only [this, sub_mul, one_mul, sub_smul]
  have i2 : ∀ v, Integrable fun k => ((Complex.exp (Complex.I * ((a * (k ⬝ᵥ nb v) : ℝ) : ℂ)) - 1) * wave ω t x k) • φ k := fun v =>
    h.integrable (Mild.wave ⟨by fun_prop, 2, two_pos.le, fun k => by
      have n1 : ‖Complex.exp (Complex.I * ((a * (k ⬝ᵥ nb v) : ℝ) : ℂ))‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
      have := norm_sub_le (Complex.exp (Complex.I * ((a * (k ⬝ᵥ nb v) : ℝ) : ℂ))) 1
      rw [n1, norm_one] at this
      nlinarith [sq_nonneg (nsq k)]⟩ hω t x)
  rw [hopx, Finset.sum_congr rfl fun v _ => e v, ← integral_finset_sum _ fun v _ => i2 v, ← integral_smul, pk, ← integral_neg]
  refine integral_congr_ae (.of_forall fun k => ?_)
  simp only [← Finset.sum_smul, ← Finset.sum_mul, smul_smul, ← neg_smul, twelve_phases]
  congr 1
  rw [sym]; push_cast; ring

/-- **The packet solves Schrödinger's equation** `i ∂_t ψ = −(1/2m) ∇² ψ`. -/
theorem packet_solves {φ : K → F} (h : Tame φ) (m t : ℝ) (x : K) :
    HasDerivAt (fun t => packet (fun k => nsq k / (2 * m)) φ t x) (-Complex.I • ((-(1 / (2 * m)) : ℝ) : ℂ) • lapx (packet (fun k => nsq k / (2 * m)) φ t) x) t := by
  have c : Continuous fun k => nsq k / (2 * m) := nsq_cont.div_const _
  refine (packet_time h c (C := |1 / (2 * m)|) (abs_nonneg _) (fun k => ?_) t x).congr_deriv ?_
  · rw [div_eq_mul_one_div, mul_comm, abs_mul, abs_of_nonneg (nsq_nonneg k)]; exact mul_le_mul_of_nonneg_left (nsq_le k) (abs_nonneg _)
  · rw [lap_packet h c]; congr 1
    rw [pk, pk, smul_neg, ← neg_smul, ← integral_smul]
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only [smul_smul]; congr 1; push_cast; ring

/-- **The packet on the lattice solves the same equation with the hop** in the place of the Laplacian. -/
theorem packet_hops {φ : K → F} (h : Tame φ) (m : ℝ) {a : ℝ} (ha : a ≠ 0) (t : ℝ) (x : K) :
    HasDerivAt (fun t => packet (fun k => sym a k / (2 * m)) φ t x) (-Complex.I • ((-(1 / (2 * m)) : ℝ) : ℂ) • hopx a (packet (fun k => sym a k / (2 * m)) φ t) x) t := by
  have c : Continuous fun k => sym a k / (2 * m) := (sym_cont a).div_const _
  refine (packet_time h c (C := |1 / (2 * m)|) (abs_nonneg _) (fun k => ?_) t x).congr_deriv ?_
  · rw [div_eq_mul_one_div, mul_comm, abs_mul, abs_of_nonneg (sym_mem ha k).1]; exact mul_le_mul_of_nonneg_left ((sym_mem ha k).2.trans (nsq_le k)) (abs_nonneg _)
  · rw [hop_packet h c]; congr 1
    rw [pk, pk, smul_neg, ← neg_smul, ← integral_smul]
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only [smul_smul]; congr 1; push_cast; ring

theorem phase_near (x y : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  have e : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) = Complex.exp (Complex.I * (y : ℂ)) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [e, norm_mul, mul_comm Complex.I (y : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- **From the hop to Schrödinger.** For every packet of waves the hopping solution and Schrödinger's start the same, and at the time `t` they differ, at every place, by at most `|t| a²/(16 m) ∫ |k|⁴ |φ|`. -/
theorem hop_to_schrodinger {φ : K → F} (h : Tame φ) {m : ℝ} (hm : 0 < m) {a : ℝ} (ha : a ≠ 0) :
    (∀ x, packet (fun k => sym a k / (2 * m)) φ 0 x = packet (fun k => nsq k / (2 * m)) φ 0 x) ∧
    ∀ t x, ‖packet (fun k => sym a k / (2 * m)) φ t x - packet (fun k => nsq k / (2 * m)) φ t x‖ ≤ |t| * a ^ 2 / (16 * m) * ∫ k, nsq k ^ 2 * ‖φ k‖ := by
  refine ⟨fun x => by simp [packet, wave], fun t x => ?_⟩
  have i1 : ∀ {ω : K → ℝ}, Continuous ω → Integrable fun k => wave ω t x k • φ k := fun hω => by simpa using h.integrable (mild_one.wave hω t x)
  have i2 : Integrable fun k => nsq k ^ 2 * ‖φ k‖ := h.int.mono' ((nsq_cont.pow 2).aestronglyMeasurable.mul h.meas.norm) (.of_forall fun k => by
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _))]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  rw [packet, packet, ← integral_sub (i1 ((sym_cont a).div_const _)) (i1 (nsq_cont.div_const _)), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (i2.const_mul _) (.of_forall fun k => ?_)
  rw [← sub_smul, norm_smul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((phase_near _ _).trans ?_) (norm_nonneg _)
  have hr := symbol_rate ha k
  have e : k ⬝ᵥ x - t * (sym a k / (2 * m)) - (k ⬝ᵥ x - t * (nsq k / (2 * m))) = t * ((nsq k - sym a k) / (2 * m)) := by ring
  rw [e, abs_mul, abs_of_nonneg (div_nonneg hr.1 (by positivity)), mul_div_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  calc nsq k - sym a k ≤ a ^ 2 * nsq k ^ 2 / 8 := hr.2
    _ = _ := by field_simp; ring

end RH.SchrodingerJoin

#print axioms RH.SchrodingerJoin.packet_solves
#print axioms RH.SchrodingerJoin.packet_hops
#print axioms RH.SchrodingerJoin.hop_to_schrodinger
