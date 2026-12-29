import Vendor.Whole.Dec29.GhysLink.ShearLoop
import Vendor.Whole.Dec29.EraKnot.EraKnot

/-!
# Ghys's theorem for the cycles of the billiard

Tom, 2026-12-29: "Prove Ghys's step. Show the turns of Δ equal Gauss's linking integral with the trefoil; checked, not proved".

* `mv M`: a matrix without negative entries as a change of basis `(τ, λ) ↦ (M τ, λ + log (cτ + d))`. `Links M k`: along it the integral is `4π k`.
* `links_T`, `links_R`: the one shear has `1` (`F_shear`), the other, which is the first turned round by the crossover, `−1`. `Links.mul`: they add up. **`links_Pm`**: the billiard's matrix of `2n` eras has the alternating sum of the epochs, as in `turns_Pm`.
* `Axis.cyclePt`: the cycle on the three-sphere, `(g₄, g₆)` of its lattices with the size taken out. **`cycle_link`**: Gauss's integral of the cycle with the trefoil is that number.
* **`ghys`**: from every point of the three-sphere that is on neither curve, Gauss's linking number of the cycle and the trefoil, two closed curves in space, is the alternating sum of the epochs of its eras.
* **`turns_eq_linking`**: it is the number of times the discriminant runs round zero along the cycle.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GhysLink

open Set MeasureTheory Filter Topology Matrix RH.HopfLink RH.GravityLaw.ClassicalLimit RH.EraKnot
open scoped UpperHalfPlane

/-! ## 1. Words in the two shears -/

/-- A matrix as a change of basis. -/
def mv (M : M2) (b : ℂ × ℂ) : ℂ × ℂ := (mobC M b.1, b.2 + Complex.log (jC M b.1))

theorem mv_mem {M : M2} (hM : Pos M) {b : ℂ × ℂ} (hb : b ∈ Bas) : mv M b ∈ Bas := mobC_im hM hb

theorem mv_mul {M N : M2} (hM : Pos M) (hN : Pos N) {b : ℂ × ℂ} (hb : b ∈ Bas) : mv (M * N) b = mv M (mv N b) := by
  have h : 0 < b.1.im := hb
  have i := mobC_im hN h
  have n := jC_ne hN h
  have m := jC_ne hM i
  have L : Complex.log (jC (M * N) b.1) = Complex.log (jC M (mobC N b.1)) + Complex.log (jC N b.1) := by
    refine eq_of_exp ?_ ?_
    · rw [Complex.exp_add, Complex.exp_log m, Complex.exp_log n, Complex.exp_log (jC_ne (hM.mul hN) h), jC_mul hN h]
    · have p := jC_arg (hM.mul hN) h
      have q := jC_arg hM i
      have r := jC_arg hN h
      simp only [Complex.add_im, Complex.log_im]
      rw [abs_lt]; constructor <;> linarith [Real.pi_pos]
  simp only [mv, mobC_mul hM hN h, L]
  refine Prod.ext rfl ?_
  simp only; ring

/-- `M` gives another basis of the same lattice, and along that change of basis the integral with the trefoil is `4π k`. -/
def Links (M : M2) (k : ℤ) : Prop := Pos M ∧ ∀ b ∈ Bas, Om (mv M b) = Om b ∧ F b (mv M b) = 4 * Real.pi * k

theorem Links.mul {M N : M2} {k l : ℤ} (hM : Links M k) (hN : Links N l) : Links (M * N) (k + l) := by
  refine ⟨hM.1.mul hN.1, fun b hb => ?_⟩
  have m := mv_mem hN.1 hb
  rw [mv_mul hM.1 hN.1 hb]
  refine ⟨(hM.2 _ m).1.trans (hN.2 b hb).1, ?_⟩
  rw [← F_add hb m (mv_mem hM.1 m), (hN.2 b hb).2, (hM.2 _ m).2]; push_cast; ring

theorem links_one : Links 1 0 := by
  refine ⟨turns_one.1, fun b _ => ?_⟩
  have : mv 1 b = b := by simp [mv, mobC, jC]
  rw [this, F_self]; exact ⟨rfl, by simp⟩

theorem links_T₁ : Links !![1, 1; 0, 1] 1 := by
  refine ⟨by simpa using (turns_T 1).1, fun b hb => ?_⟩
  have : mv !![1, 1; 0, 1] b = sT b := by simp [mv, mobC, jC, sT]
  rw [this, F_shear hb]; exact ⟨Om_T b, by simp⟩

/-- **The other shear has `−1`**: it is the first one, turned round by the crossover. -/
theorem links_R₁ : Links !![1, 0; 1, 1] (-1) := by
  refine ⟨turns_R₁.1, fun b hb => ?_⟩
  have h : 0 < b.1.im := hb
  have t0 := ne_zero_of_im h
  have h1 : 0 < (b.1 + 1).im := by simpa using h
  have hc := neg_inv_im h
  have hd : 0 < (-b.1⁻¹ - 1).im := by simpa using hc
  let d : ℂ × ℂ := (-b.1⁻¹ - 1, b.2 - Complex.log (-b.1⁻¹))
  have dm : d ∈ Bas := hd
  have e1 : sS (sT d) = b := by
    refine Prod.ext ?_ ?_
    · simp only [sS, sT, d, sub_add_cancel, inv_neg, inv_inv, neg_neg]
    · simp only [sS, sT, d, sub_add_cancel]
  have e2 : sS d = mv !![1, 0; 1, 1] b := by
    refine Prod.ext ?_ ?_
    · have t1 := ne_zero_of_im h1
      have : -b.1⁻¹ - 1 = -((b.1 + 1) / b.1) := by field_simp; ring
      simp only [sS, d, mv, mobC, jC]
      rw [this, inv_neg, neg_neg, inv_div]; simp
    · have L : Complex.log (-b.1⁻¹ - 1) = Complex.log (-b.1⁻¹) + Complex.log (b.1 + 1) := by
        refine eq_of_exp ?_ ?_
        · rw [Complex.exp_add, Complex.exp_log (ne_zero_of_im hd), Complex.exp_log (ne_zero_of_im hc), Complex.exp_log (ne_zero_of_im h1)]; field_simp; ring
        · have p := arg_up hd
          have q := arg_up hc
          have r := arg_up h1
          simp only [Complex.add_im, Complex.log_im]
          rw [abs_lt]; constructor <;> linarith [Real.pi_pos]
      simp only [sS, d, mv, jC, L]
      simp; ring
  rw [← e2]
  refine ⟨by rw [Om_S dm, ← Om_T d, ← Om_S (sT_mem dm), e1], ?_⟩
  conv_lhs => rw [← e1]
  rw [F_S (sT_mem dm) dm, F_neg dm (sT_mem dm), F_shear dm]; push_cast; ring

theorem links_T (a : ℕ) : Links !![1, (a : ℤ); 0, 1] a := by
  induction a with
  | zero => have := links_one; rw [Matrix.one_fin_two] at this; simpa using this
  | succ a ih =>
    have := ih.mul links_T₁
    have e : !![1, (a : ℤ); 0, 1] * !![1, 1; 0, 1] = (!![1, ((a + 1 : ℕ) : ℤ); 0, 1] : M2) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [e] at this
    exact_mod_cast this

theorem links_R (b : ℕ) : Links !![1, 0; (b : ℤ), 1] (-b) := by
  induction b with
  | zero => have := links_one; rw [Matrix.one_fin_two] at this; simpa using this
  | succ b ih =>
    have := ih.mul links_R₁
    have e : !![1, 0; (b : ℤ), 1] * !![1, 0; 1, 1] = (!![1, 0; ((b + 1 : ℕ) : ℤ), 1] : M2) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [e] at this
    convert this using 1
    push_cast; ring

theorem links_pair {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Links (Am a * Am b) (a - b) := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hb
  have := (links_T a).mul (links_R b)
  have e : (!![1, (a : ℤ); 0, 1] * !![1, 0; (b : ℤ), 1] : M2) = Am a * Am b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Am, Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [e] at this
  convert this using 1; ring

/-- **The billiard's matrix of `2n` eras** has the alternating sum of the epochs. -/
theorem links_Pm {α : ℝ} (h : 0 < α) (n : ℕ) : Links (Pm α (2 * n)) (∑ i ∈ Finset.range n, (⌊cq α (2 * i)⌋ - ⌊cq α (2 * i + 1)⌋)) := by
  induction n with
  | zero => simpa [Pm] using links_one
  | succ n ih =>
    have := ih.mul (links_pair (cq_floor h (2 * n)) (cq_floor h (2 * n + 1)))
    rw [Finset.sum_range_succ, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Pm, Pm, mul_assoc]
    exact this

/-! ## 2. The cycle on the three-sphere -/

/-- The point of the cycle at the time `s`: `g₄ = w₂⁻⁴ E₄`, `g₆ = w₂⁻⁶ E₆` of its lattice, with the size taken out. -/
def cyclePt (M : M2) (y l s : ℝ) : V4 := pt ((w₂ s ^ 4)⁻¹ * e4 (w₁ M y l s / w₂ s)) ((w₂ s ^ 6)⁻¹ * e6 (w₁ M y l s / w₂ s))

/-- The cycle, once round for `t` from `0` to `2π`. -/
def cycleLoop (M : M2) (y l t : ℝ) : V4 := cyclePt M y l (Real.log l / (2 * Real.pi) * t)

section
variable {M : M2} {y l : ℝ} (A : Axis M y l)
include A

/-- The bases along the cycle. -/
def bs (M : M2) (y l s : ℝ) : ℂ × ℂ := (w₁ M y l s / w₂ s, Complex.log (w₂ s))

omit A in
theorem bs_pt (s : ℝ) : Om (bs M y l s) = cyclePt M y l s := by
  have w0 := w₂_ne s
  have e : ∀ n : ℕ, Complex.exp (-(n : ℂ) * Complex.log (w₂ s)) = (w₂ s ^ n)⁻¹ := fun n => by rw [neg_mul, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_log w0]
  have a4 := e 4
  have a6 := e 6
  push_cast at a4 a6
  simp only [Om, zz, ww, bs, cyclePt, a4, a6]

theorem bs_mem (s : ℝ) : bs M y l s ∈ Bas := A.tau_im s

omit A in
theorem bs_smooth (s : ℝ) : ContDiffAt ℝ 2 (bs M y l) s := by
  have ex : ContDiff ℝ 2 fun s : ℝ => ((Real.exp s : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp Real.contDiff_exp
  have ex' : ContDiff ℝ 2 fun s : ℝ => ((Real.exp (-s) : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_neg)
  have s2 : ContDiff ℝ 2 w₂ := (ex.mul contDiff_const).add ex'
  have s1 : ContDiff ℝ 2 (w₁ M y l) := (contDiff_const.mul (ex.mul contDiff_const)).add (contDiff_const.mul ex')
  have w0 := w₂_ne s
  have iv : ContDiffAt ℝ 2 (fun s => (w₂ s)⁻¹) s := ContDiffAt.comp s (g := fun z : ℂ => z⁻¹) ((contDiffAt_inv ℂ w0).restrict_scalars ℝ) s2.contDiffAt
  have q : ContDiffAt ℝ 2 (fun s => w₁ M y l s / w₂ s) s := by simp only [div_eq_mul_inv]; exact s1.contDiffAt.mul iv
  exact q.prodMk (ContDiffAt.comp s (g := Complex.log) ((Complex.contDiffAt_log (w₂_slit s)).restrict_scalars ℝ) s2.contDiffAt)

/-- After one period the basis has changed by the matrix. -/
theorem bs_shift (s : ℝ) : bs M y l (s + Real.log l) = mv M (bs M y l s) := by
  obtain ⟨c1, c2⟩ := A.cycle_closed s
  have w0 := w₂_ne s
  have im := A.tau_im s
  set τ := w₁ M y l s / w₂ s with hτ
  have t1 : w₁ M y l s = τ * w₂ s := by rw [hτ, div_mul_cancel₀ _ w0]
  have j : w₂ (s + Real.log l) = jC M τ * w₂ s := by rw [c2, t1, jC]; ring
  have j0 := jC_ne A.pos im
  have m : w₁ M y l (s + Real.log l) / w₂ (s + Real.log l) = mobC M τ := by
    rw [c1, j, t1, mobC, show (M 0 0 : ℂ) * (τ * w₂ s) + M 0 1 * w₂ s = ((M 0 0 : ℂ) * τ + M 0 1) * w₂ s by ring, mul_div_mul_right _ _ w0]
  have L : Complex.log (w₂ (s + Real.log l)) = Complex.log (w₂ s) + Complex.log (jC M τ) := by
    refine eq_of_exp ?_ ?_
    · rw [Complex.exp_add, Complex.exp_log j0, Complex.exp_log w0, Complex.exp_log (w₂_ne _), j, mul_comm]
    · have a := abs_lt.1 (w₂_arg (s + Real.log l))
      have b := abs_lt.1 (w₂_arg s)
      have c := jC_arg A.pos im
      simp only [Complex.add_im, Complex.log_im]
      rw [abs_lt]; constructor <;> linarith [Real.pi_pos]
  simp only [bs, mv]
  rw [m, L, ← hτ]

/-- The cycle never meets the knot. -/
theorem cycle_off (t u : ℝ) : cycleLoop M y l t ≠ knot u := by
  rw [cycleLoop, ← bs_pt]; exact Om_off (bs_mem A _) u

/-- **Gauss's integral of the cycle with the trefoil** is the number of its matrix. -/
theorem cycle_link {k : ℤ} (hk : Links M k) : Loop (cycleLoop M y l) ∧ I (cycleLoop M y l) knot = k := by
  have hπ := Real.pi_pos
  set c := Real.log l / (2 * Real.pi) with hc
  have cl : ∀ t, c * (t + 2 * Real.pi) = c * t + Real.log l := fun t => by rw [mul_add, hc, div_mul_cancel₀ _ (by positivity)]
  have e : (fun t => Om (bs M y l (c * t))) = cycleLoop M y l := funext fun t => by rw [bs_pt, cycleLoop]
  obtain ⟨L, J⟩ := I_path (β := fun t => bs M y l (c * t)) (fun t => ⟨ContDiffAt.comp t (g := bs M y l) (bs_smooth _) (contDiff_const.mul contDiff_id).contDiffAt, bs_mem A _⟩) fun t => by
    rw [cl, bs_shift A, (hk.2 _ (bs_mem A _)).1]
  rw [e] at L J
  refine ⟨L, ?_⟩
  have e0 : c * (2 * Real.pi) = 0 + Real.log l := by have := cl 0; rwa [zero_add, mul_zero] at this
  rw [mul_zero, e0, bs_shift A, (hk.2 _ (bs_mem A 0)).2] at J
  exact mul_left_cancel₀ (by positivity : (4 * Real.pi) ≠ 0) J
end

/-! ## 3. Ghys's theorem -/

/-- The cycle of `2m` eras that starts at `x`, as a closed curve on the three-sphere. -/
def eraLoop (x : ℝ) (m : ℕ) : ℝ → V4 := cycleLoop (Pm x⁻¹ (2 * m)) x⁻¹ (dn (Pm x⁻¹ (2 * m)) x⁻¹)

section
variable {x : ℝ} (hx : x ∈ PerT) {m : ℕ} (hm : 0 < m) (h : RH.BilliardBound.gaussMap^[2 * m] x = x)
include hx hm h

theorem era_link : Loop (eraLoop x m) ∧ I (eraLoop x m) knot = (∑ i ∈ Finset.range m, (eraLen x (2 * i) - eraLen x (2 * i + 1)) : ℤ) := by
  simp only [eraLen_eq hx]
  exact cycle_link (axis_of_cycle hx hm h) (links_Pm (inv_pos.2 hx.1.1) m)

theorem era_off (t u : ℝ) : eraLoop x m t ≠ knot u := cycle_off (axis_of_cycle hx hm h) t u

/-- **Ghys's theorem for a cycle of the billiard.** Lay the three-sphere out in space from any point `p` that is on neither curve: Gauss's linking number of the cycle and the trefoil is `a₀ − a₁ + a₂ − … − a_{2m−1}`, `aᵢ` the
number of Kasner epochs in the `i`-th era. -/
theorem ghys (p : Sph) (h₁ : ∀ t, eraLoop x m t ≠ p.1) (h₂ : ∀ u, knot u ≠ p.1) :
    gaussLink (fun t => st (spin p.1 (eraLoop x m t))) (fun u => st (spin p.1 (knot u))) = (∑ i ∈ Finset.range m, (eraLen x (2 * i) - eraLen x (2 * i + 1)) : ℤ) := by
  obtain ⟨L, e⟩ := era_link hx hm h
  rw [I_gauss (L.spin p.2) (knot_loop.spin p.2) (fun t k => h₁ t ((spin_eq_pole p.2).1 k)) (fun u k => h₂ u ((spin_eq_pole p.2).1 k)), I_view L knot_loop (era_off hx hm h) p, e]

/-- Almost every point of the sphere is such a point. -/
theorem ghys_views : Dense {p : Sph | (∀ t, eraLoop x m t ≠ p.1) ∧ ∀ u, knot u ≠ p.1} := free_dense (era_link hx hm h).1 knot_loop

/-- **The turns of `Δ` are Gauss's linking number with the trefoil.** If along the cycle the discriminant of the lattice runs round zero `k` times, the cycle and the trefoil have the linking number `k`. -/
theorem turns_eq_linking {k : ℤ} (hk : Winds (fun s => latticeDelta (w₁ (Pm x⁻¹ (2 * m)) x⁻¹ (dn (Pm x⁻¹ (2 * m)) x⁻¹) s) (w₂ s)) (Real.log (dn (Pm x⁻¹ (2 * m)) x⁻¹)) k)
    (p : Sph) (h₁ : ∀ t, eraLoop x m t ≠ p.1) (h₂ : ∀ u, knot u ≠ p.1) : gaussLink (fun t => st (spin p.1 (eraLoop x m t))) (fun u => st (spin p.1 (knot u))) = k := by
  rw [ghys hx hm h p h₁ h₂, hk.unique (era_knot hx hm h)]
end

end RH.GhysLink
