import Vendor.Whole.Dec25.RootIILimit.HeatBench
import Vendor.Whole.Dec26.HalfTurns.Uniformiser

/-!
# The missing link at the ramified prime: Fricke's matrix is the lattice's long-wave step followed by Penrose's crossover

Tom, 2026-12-26: "write the N1 join for Eichler's theta series an then the missing link".

`RH.GravityLaw.RootIILimit.Heat` (`TouchHeat.lean`) names the open link between the lattice and the waves: that the map from one
generation to the next acts on a wave by the Hecke operator at `p`. At a prime that is not ramified the Hecke operator is a sum over
`p + 1` covers. At the ramified prime of a definite quaternion algebra it is one element, the shift by the uniformiser, and
`RH.HalfTurns.uniformiser_is_fricke_jB` writes that element as Fricke's matrix `(0 −1; p 0)`. This file puts that matrix on the
lattice.

* **The long-wave step** (§1). `HeatBench.modeBench` is the evolution of a mode of the linear Gowdy lattice over the time `t`, an
  element of `SL(2, ℝ)`. **`bench_close`**: for `0 < ω ≤ 1` and `t ≥ 0` every entry of it is within `ω · errK t` of
  `longBench t = diag(e^{−t/2}, e^{t/2})`, with `errK t = 2(1 + t)² e^{t/2}`; so **`bench_tendsto`**: as `ω → 0` the bench of
  every mode tends to `longBench t`, uniformly in the mode. Over one touch, `t = 2 · touch (p + 1) = log p`
  (`RH.GravityLaw.HoleLattice.touch_time`), the limit is `diag(1/√p, √p)` (`longBench_touch`): the vacuum's boost, of trace
  `(p + 1)/√p`.
* **Fricke** (§2). **`longBench_mul_cross`**: `longBench (log p) · S = (1/√p) · (0 −1; p 0)`, where `S = (0 −1; 1 0)` is Penrose's
  crossover (`RH.HalfTurns.crossM`, complexified in `longBench_mul_crossM`). **`fricke_limit`**: `√p` times the long-wave bench over
  one touch, followed by the crossover, tends to Fricke's matrix.
* **The uniformiser** (§3). **`uniformiser_is_longwave_cross`**: in the algebras `(−1, −p)`, `p = 4m + 3`, definite and ramified exactly
  at `p`, the FLT tree's uniformiser (through its global stand-in `j`, `RH.CdBalance.cd_shift_jB`) goes under an injective ring map
  to `√p · longBench (2 touch (p + 1)) · S`. Unconditional at `167` (`uniformiser_is_longwave_cross_167`).

So at the ramified prime the generation step that TouchHeat asks for has a candidate written in the lattice's own terms: the
long-wave evolution over one touch, then Penrose's crossover. The crossover has trace `0`, the centre of the bench band
(`RH.PictureJoins.LehmerTurn`); the long-wave step is the vacuum's boost, the top of the bench chain (`bench_chain`).

**Triviality check.** `bench_close` is three mean-value estimates on the mode equation; that long waves barely move is the content,
and the rate `ω` is explicit. `longBench_mul_cross` is a product of `2 × 2` matrices. What the file adds is that the Fricke matrix of
the FLT tree's uniformiser factors through a limit of the lattice's own evolution and the crossover.

**Not claimed.** That the interacting lattice has a Hecke operator; that the step from one generation to the next *is* this product
(the identification is of the long-wave limit of the linear lattice); anything at the primes where the Hecke operator is a sum. No
input of Root I or Root II is discharged.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LongWaveFricke

open Set RH.GravityLaw.RootIILimit.Free RH.GravityLaw.RootIILimit.Heat

/-! ## 1. The long-wave step -/

/-- **The long-wave limit of the bench over the time `t`**: `diag(e^{−t/2}, e^{t/2})`. -/
def longBench (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![Real.exp (-(t / 2)), 0; 0, Real.exp (t / 2)]

/-- The error constant `2(1 + t)² e^{t/2}`. -/
def errK (t : ℝ) : ℝ := 2 * (1 + t) ^ 2 * Real.exp (t / 2)

/-- The mean-value bound on `[0, t]`. -/
theorem grow {f f' : ℝ → ℝ} {C t : ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) (hC : ∀ s ∈ Icc 0 t, |f' s| ≤ C) :
    ∀ s ∈ Icc 0 t, |f s - f 0| ≤ C * s := by
  intro s hs
  have := norm_image_sub_le_of_norm_deriv_le_segment' (fun u _ => (hf u).hasDerivWithinAt) (fun u hu => by
    rw [Real.norm_eq_abs]; exact hC u (Ico_subset_Icc_self hu)) s hs
  simpa using this

theorem sqrt_freq {ω : ℝ} (hω : 0 < ω) (t : ℝ) : √(freq ω t) = √ω * Real.exp (-(t / 2)) := by
  have h : Real.exp (-t) = Real.exp (-(t / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [freq, Real.sqrt_mul hω.le, h, Real.sqrt_sq (Real.exp_pos _).le]

/-- **The long waves barely move**: every entry of the bench is within `ω · errK t` of `longBench t`. -/
theorem bench_close {ω : ℝ} (hω : 0 < ω) (h1 : ω ≤ 1) {a b p q : ℝ → ℝ} (H : Mode ω a b p q) {t : ℝ} (ht : 0 ≤ t)
    (i j : Fin 2) : |modeBench ω a b p q t i j - longBench t i j| ≤ ω * errK t := by
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs20 : 0 < √2 := by positivity
  have hs2le : √2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hW : √(freq ω t) = √ω * Real.exp (-(t / 2)) := sqrt_freq hω t
  have ha0' := H.a0
  have hq0' := H.q0
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at ha0'
  -- the velocities and slopes, before abstracting `√ω`
  have hp : ∀ s ∈ Icc 0 t, |p s| ≤ √ω := fun s hs =>
    Real.abs_le_sqrt (by nlinarith [mode_velocity hω H hs.1, sq_nonneg (q s)])
  have hq : ∀ s ∈ Icc 0 t, |q s| ≤ √ω := fun s hs =>
    Real.abs_le_sqrt (by nlinarith [mode_velocity hω H hs.1, sq_nonneg (p s)])
  have tt : t ∈ Icc 0 t := right_mem_Icc.2 ht
  have ha_s : ∀ s ∈ Icc 0 t, |a s - a 0| ≤ √ω * s := grow H.da hp
  have hb_s : ∀ s ∈ Icc 0 t, |b s| ≤ √ω * s := fun s hs => by simpa [H.b0] using grow H.db hq s hs
  have ha0pos : 0 < a 0 := by rw [H.a0]; positivity
  have hg0 : 0 < √ω := Real.sqrt_pos.2 hω
  have ha_le : ∀ s ∈ Icc 0 t, |a s| ≤ a 0 + √ω * t := fun s hs => by
    have h := ha_s s hs
    have h2 : |a s| ≤ |a s - a 0| + |a 0| := by
      have := abs_add_le (a s - a 0) (a 0); rwa [sub_add_cancel] at this
    rw [abs_of_pos ha0pos] at h2
    nlinarith [hs.2, hg0.le]
  have hf_le : ∀ s ∈ Icc 0 t, freq ω s ^ 2 ≤ ω ^ 2 := fun s hs => by
    have h0 : 0 ≤ freq ω s := (mul_pos hω (Real.exp_pos _)).le
    have h1' : freq ω s ≤ ω := by
      have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hs.1])
      rw [freq]; nlinarith
    nlinarith
  have hp_t : |p t| ≤ ω ^ 2 * (a 0 + √ω * t) * t := by
    have h := grow (C := ω ^ 2 * (a 0 + √ω * t)) H.dp (fun s hs => by
      rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (hf_le s hs) (ha_le s hs) (abs_nonneg _) (sq_nonneg _)) t tt
    simpa [H.p0] using h
  have hq_t : |q t - q 0| ≤ ω ^ 2 * (√ω * t) * t :=
    grow (C := ω ^ 2 * (√ω * t)) H.dq (fun s hs => by
      rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (hf_le s hs) ((hb_s s hs).trans (by nlinarith [hs.2, hg0.le])) (abs_nonneg _)
        (sq_nonneg _)) t tt
  have hat : |a t - a 0| ≤ √ω * t := ha_s t tt
  have hbt : |b t| ≤ √ω * t := hb_s t tt
  -- abstract `√ω = g` and `e^{t/2} = E`
  have hm : modeBench ω a b p q t = !![√2 * (√(freq ω t) * a t), -(√2 * (√(freq ω t) * b t));
      √2 * (p t / √(freq ω t)), -(√2 * (q t / √(freq ω t)))] := rfl
  obtain ⟨E, hE1, hEinv, hE⟩ : ∃ E : ℝ, 1 ≤ E ∧ Real.exp (-(t / 2)) = E⁻¹ ∧ Real.exp (t / 2) = E :=
    ⟨Real.exp (t / 2), Real.one_le_exp (by linarith), Real.exp_neg _, rfl⟩
  have hK0 : errK t = 2 * (1 + t) ^ 2 * E := by rw [errK, hE]
  rw [hm, hW, hEinv, hK0]
  generalize hgdef : √ω = g at *
  have hgg : g * g = ω := by rw [← hgdef]; exact Real.mul_self_sqrt hω.le
  subst hgg
  have ha0 : √2 * g * a 0 = 1 := by rw [ha0']; field_simp
  have hq0 : q 0 = -(g / √2) := by rw [hq0', ha0']; field_simp
  have hE0 : 0 < E := by linarith
  have hgg0 : 0 ≤ g * g := by positivity
  have h2t : √2 * t ≤ 2 * (1 + t) ^ 2 * E := by
    nlinarith [mul_le_mul_of_nonneg_right hs2le ht, mul_le_mul_of_nonneg_left hE1 (sq_nonneg (1 + t)), sq_nonneg t]
  fin_cases i <;> fin_cases j <;> simp only [longBench, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Fin.zero_eta, Fin.mk_one,
    hEinv, hE]
  · have e : √2 * (g * E⁻¹ * a t) - E⁻¹ = √2 * g * E⁻¹ * (a t - a 0) := by
      have : √2 * g * E⁻¹ * a 0 = E⁻¹ := by rw [mul_right_comm, ha0, one_mul]
      linear_combination this
    rw [e, abs_mul, abs_of_pos (by positivity)]
    have hEi : E⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hE1
    calc √2 * g * E⁻¹ * |a t - a 0| ≤ √2 * g * 1 * (g * t) := by gcongr
      _ = g * g * (√2 * t) := by ring
      _ ≤ g * g * (2 * (1 + t) ^ 2 * E) := mul_le_mul_of_nonneg_left h2t hgg0
  · rw [sub_zero, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos hs20, abs_of_pos hg0,
      abs_of_pos (inv_pos.2 hE0)]
    have hEi : E⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hE1
    calc √2 * (g * E⁻¹ * |b t|) ≤ √2 * (g * 1 * (g * t)) := by gcongr
      _ = g * g * (√2 * t) := by ring
      _ ≤ g * g * (2 * (1 + t) ^ 2 * E) := mul_le_mul_of_nonneg_left h2t hgg0
  · rw [sub_zero, abs_mul, abs_div, abs_of_pos hs20, abs_of_pos (by positivity : 0 < g * E⁻¹)]
    have hdiv : √2 * (|p t| / (g * E⁻¹)) = √2 * E * |p t| / g := by field_simp
    rw [hdiv, div_le_iff₀ hg0]
    have key : t + √2 * (g * g) * t ^ 2 ≤ 2 * (1 + t) ^ 2 := by
      have : g * g ≤ 1 := h1
      nlinarith [sq_nonneg t, mul_nonneg (mul_nonneg hg0.le hg0.le) (sq_nonneg t)]
    calc √2 * E * |p t| ≤ √2 * E * ((g * g) ^ 2 * (a 0 + g * t) * t) := by gcongr
      _ = E * g ^ 3 * (t + √2 * (g * g) * t ^ 2) := by linear_combination (E * g ^ 3 * t) * ha0
      _ ≤ E * g ^ 3 * (2 * (1 + t) ^ 2) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = g * g * (2 * (1 + t) ^ 2 * E) * g := by ring
  · have e : -(√2 * (q t / (g * E⁻¹))) - E = -(√2 * E * (q t - q 0) / g) := by
      rw [hq0]; field_simp; ring
    rw [e, abs_neg, abs_div, abs_mul, abs_of_pos (by positivity : 0 < √2 * E), abs_of_pos hg0, div_le_iff₀ hg0]
    have key : √2 * (g * g) * t ^ 2 ≤ 2 * (1 + t) ^ 2 := by
      have : g * g ≤ 1 := h1
      nlinarith [sq_nonneg t, mul_nonneg (mul_nonneg hg0.le hg0.le) (sq_nonneg t)]
    calc √2 * E * |q t - q 0| ≤ √2 * E * ((g * g) ^ 2 * (g * t) * t) := by gcongr
      _ = E * g ^ 3 * (√2 * (g * g) * t ^ 2) := by ring
      _ ≤ E * g ^ 3 * (2 * (1 + t) ^ 2) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = g * g * (2 * (1 + t) ^ 2 * E) * g := by ring

theorem errK_nonneg (t : ℝ) : 0 ≤ errK t := by unfold errK; positivity

/-- **As `ω → 0` the bench of every mode tends to `longBench t`**, uniformly in the mode. -/
theorem bench_tendsto {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ω, 0 < ω → ω < δ → ∀ a b p q : ℝ → ℝ, Mode ω a b p q →
      ∀ i j, |modeBench ω a b p q t i j - longBench t i j| < ε := by
  refine ⟨min 1 (ε / (errK t + 1)), lt_min one_pos (by have := errK_nonneg t; positivity), ?_⟩
  intro ω hω hδ a b p q H i j
  have h1 : ω ≤ 1 := (lt_of_lt_of_le hδ (min_le_left _ _)).le
  have h2 : ω < ε / (errK t + 1) := lt_of_lt_of_le hδ (min_le_right _ _)
  have hK := errK_nonneg t
  have h3 : ω * (errK t + 1) < ε := by rwa [lt_div_iff₀ (by linarith)] at h2
  calc |modeBench ω a b p q t i j - longBench t i j| ≤ ω * errK t := bench_close hω h1 H ht i j
    _ < ε := by nlinarith

/-- **Over one touch the long-wave step is the vacuum's boost**: `longBench (2 · touch (p + 1)) = diag(1/√p, √p)`. -/
theorem longBench_touch {p : ℝ} (hp : 1 < p) :
    longBench (2 * RH.TouchStep.touch (p + 1)) = !![1 / √p, 0; 0, √p] := by
  have hp0 : 0 < p := by linarith
  rw [RH.GravityLaw.HoleLattice.touch_time hp]
  have h := RH.HalfTurns.exp_half_log hp0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [longBench, Real.exp_neg, h]

/-! ## 2. Fricke -/

/-- Penrose's crossover `(0 −1; 1 0)` over `ℝ`. -/
def crossR : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- Fricke's matrix at `p` over `ℝ`. -/
def frickeR (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; p, 0]

/-- **Fricke's matrix is the long-wave step over one touch, then the crossover**:
`longBench (2 touch (p + 1)) · S = (1/√p) · (0 −1; p 0)`. -/
theorem longBench_mul_cross {p : ℝ} (hp : 1 < p) :
    longBench (2 * RH.TouchStep.touch (p + 1)) * crossR = (1 / √p) • frickeR p := by
  have hp0 : 0 < p := by linarith
  have hs : √p * √p = p := Real.mul_self_sqrt hp0.le
  have hs0 : √p ≠ 0 := (Real.sqrt_pos.2 hp0).ne'
  rw [longBench_touch hp]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossR, frickeR, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
    linarith [hs]

/-- The same over `ℂ`, with the tree's `crossM` and `frickeM`. -/
theorem longBench_mul_crossM {p : ℝ} (hp : 1 < p) :
    (longBench (2 * RH.TouchStep.touch (p + 1))).map (fun x : ℝ => (x : ℂ)) * RH.HalfTurns.crossM =
      (((1 / √p : ℝ)) : ℂ) • RH.HalfTurns.frickeM (p : ℂ) := by
  have h := congrArg (Matrix.map · (fun x : ℝ => (x : ℂ))) (longBench_mul_cross hp)
  have hc : RH.HalfTurns.crossM = crossR.map (fun x : ℝ => (x : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [RH.HalfTurns.crossM, crossR]
  have hf : RH.HalfTurns.frickeM (p : ℂ) = (frickeR p).map (fun x : ℝ => (x : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [RH.HalfTurns.frickeM, frickeR]
  have hmul : (longBench (2 * RH.TouchStep.touch (p + 1)) * crossR).map (fun x : ℝ => (x : ℂ)) =
      (longBench (2 * RH.TouchStep.touch (p + 1))).map (fun x : ℝ => (x : ℂ)) * crossR.map (fun x : ℝ => (x : ℂ)) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  rw [hc, hf, ← hmul, h]
  ext i j
  simp [Matrix.map_apply, Matrix.smul_apply]

/-- **`√p` times the long-wave bench over one touch, followed by the crossover, tends to Fricke's matrix.** -/
theorem fricke_limit {p : ℝ} (hp : 1 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ω, 0 < ω → ω < δ → ∀ a b u v : ℝ → ℝ, Mode ω a b u v →
      ∀ i j, |(√p • (modeBench ω a b u v (2 * RH.TouchStep.touch (p + 1)) * crossR)) i j - frickeR p i j| < ε := by
  have hp0 : 0 < p := by linarith
  have hsp : 0 < √p := Real.sqrt_pos.2 hp0
  have ht : 0 ≤ 2 * RH.TouchStep.touch (p + 1) := by
    rw [RH.GravityLaw.HoleLattice.touch_time hp]; exact Real.log_nonneg hp.le
  obtain ⟨δ, hδ, h⟩ := bench_tendsto ht (ε := ε / √p) (by positivity)
  refine ⟨δ, hδ, fun ω hω hωδ a b u v H i j => ?_⟩
  have hF : frickeR p = √p • (longBench (2 * RH.TouchStep.touch (p + 1)) * crossR) := by
    rw [longBench_mul_cross hp, smul_smul, mul_one_div_cancel hsp.ne', one_smul]
  have hM : √p • (modeBench ω a b u v (2 * RH.TouchStep.touch (p + 1)) * crossR) - frickeR p =
      √p • ((modeBench ω a b u v (2 * RH.TouchStep.touch (p + 1)) -
        longBench (2 * RH.TouchStep.touch (p + 1))) * crossR) := by
    rw [hF, ← smul_sub, Matrix.sub_mul]
  have key : ∀ i j, |((modeBench ω a b u v (2 * RH.TouchStep.touch (p + 1)) -
      longBench (2 * RH.TouchStep.touch (p + 1))) * crossR) i j| < ε / √p := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [crossR, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply]
    · exact h ω hω hωδ a b u v H 0 1
    · rw [abs_sub_comm]; exact h ω hω hωδ a b u v H 0 0
    · exact h ω hω hωδ a b u v H 1 1
    · rw [abs_sub_comm]; exact h ω hω hωδ a b u v H 1 0
  rw [← Matrix.sub_apply, hM, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hsp]
  calc √p * _ < √p * (ε / √p) := mul_lt_mul_of_pos_left (key i j) hsp
    _ = ε := by field_simp

/-! ## 3. The uniformiser -/

open RH.Thesis.Ricci.CMOrders in
/-- **The FLT tree's uniformiser is `√p` times the long-wave step over one touch, then the crossover**, in the algebras
`(−1, −p)`, `p = 4m + 3`, definite and ramified exactly at `p`. -/
theorem uniformiser_is_longwave_cross (m : ℤ) (p : ℕ) [Fact p.Prime] (hpm : (p : ℤ) = 4 * m + 3)
    (hdef : QuaternionAlgebra.IsDefiniteRamifiedExactlyAt (-1) (-(4 * (m : ℚ) + 3)) p) :
    ∃ γ : (BB m)ˣ, (γ : BB m) = jB m ∧
      ∃ ρ : BB m →+* Matrix (Fin 2) (Fin 2) ℂ, Function.Injective ρ ∧
        ρ γ = (((√(p : ℝ)) : ℝ) : ℂ) •
          ((longBench (2 * RH.TouchStep.touch ((p : ℝ) + 1))).map (fun x : ℝ => (x : ℂ)) * RH.HalfTurns.crossM) := by
  obtain ⟨γ, hγ, -, -, ρ, hρ, hργ, -, -⟩ := RH.HalfTurns.uniformiser_is_fricke_jB m p hpm hdef
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by linarith)
  refine ⟨γ, hγ, ρ, hρ, ?_⟩
  rw [hργ, longBench_mul_crossM hp1, smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel hsp.ne',
    Complex.ofReal_one, one_smul]
  simp

open RH.Thesis.Ricci.CMOrders in
/-- **At `167`, unconditionally.** -/
theorem uniformiser_is_longwave_cross_167 :
    ∃ γ : (BB 41)ˣ, (γ : BB 41) = jB 41 ∧
      ∃ ρ : BB 41 →+* Matrix (Fin 2) (Fin 2) ℂ, Function.Injective ρ ∧
        ρ γ = (((√(167 : ℝ)) : ℝ) : ℂ) •
          ((longBench (2 * RH.TouchStep.touch ((167 : ℝ) + 1))).map (fun x : ℝ => (x : ℂ)) * RH.HalfTurns.crossM) := by
  haveI : Fact (Nat.Prime 167) := ⟨by norm_num⟩
  have h := uniformiser_is_longwave_cross 41 167 (by norm_num)
    (by convert RH.CdData.isDefiniteRamifiedExactlyAt_167 using 2; norm_num)
  push_cast at h
  exact h

end RH.LongWaveFricke

#print axioms RH.LongWaveFricke.bench_close
#print axioms RH.LongWaveFricke.bench_tendsto
#print axioms RH.LongWaveFricke.longBench_touch
#print axioms RH.LongWaveFricke.longBench_mul_cross
#print axioms RH.LongWaveFricke.longBench_mul_crossM
#print axioms RH.LongWaveFricke.fricke_limit
#print axioms RH.LongWaveFricke.uniformiser_is_longwave_cross
#print axioms RH.LongWaveFricke.uniformiser_is_longwave_cross_167
