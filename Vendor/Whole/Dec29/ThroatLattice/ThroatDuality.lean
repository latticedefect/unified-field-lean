import Vendor.Whole.Dec29.ThroatLattice.ThroatDefect

/-!
# The throat's cells under the modular S law: Kramers–Wannier duality, and the gap at one width is the flip's cost at the dual width

Tom, 2026-12-29: "its fine we're back lets prove it": the join from the day's codes and flips on the amplituhedron to the fabric and the gap.

**The cells.** Under the throat of width `s = e^{2a} + e^{2b}` (the overlap of two Gaussians widened by `e^a`, `e^b`), each coordinate of a lattice
point is even or odd: a cell that has flipped or not. `ThroatDefect` showed that the throat's weight on these cells is the cell defect's word
weight at the place `x = Qₑ/(Qₑ + Qₒ)`, and that a code's lattice is the code as the cells' rule. Here the two halves of one coordinate are
`Qₑ = K · cellE s` and `Qₒ = K · cellO s` (`thrQ_halves`): `Σ e^{−π s m²/2}` over the even and the odd `m`.

**The number theory.** Jacobi's `θ₃(it) = Σ e^{−π t n²}` obeys the modular `S` law `θ₃(it) = t^{−1/2} θ₃(i/t)` (Poisson summation, Mathlib's
`Real.tsum_exp_neg_mul_int_sq`; `thA_S`). The even half is `θ₃` at twice the width and the whole is `θ₃` at half (`cellE_eq`, `cellE_add_cellO`).
* **`cell_hadamard`**: so the `S` law acts on a coordinate's two halves as the Hadamard transform: at the dual width `1/s`, the even half is
  `√(s/2)(Qₑ + Qₒ)` and the odd half `√(s/2)(Qₑ − Qₒ)`.
* **`kramers_wannier`**: the odds of a flipped cell, `r = Qₒ/Qₑ`, go to `(1 − r)/(1 + r)` at the dual width: Kramers and Wannier's duality,
  the map that exchanges the ordered and the disordered phase of the Ising model.
* **`self_dual_odds`**, **`self_dual_place`**: at the self-dual width `s = 1` the odds are `√2 − 1` and the place `1/√2`. `√2 − 1` is the fixed
  point of the duality map, `e^{−2K_c}` at the critical point of the square-lattice Ising model.

**The physics: the gap.** Weight each lattice point by the parity sign of its coordinates.
* **`throat_signed`**, **`throat_parity_dual`**: over `d` coordinates the throat's mean parity is `((Qₑ − Qₒ)/(Qₑ + Qₒ))ᵈ`. And
  `(Qₑ − Qₒ)/(Qₑ + Qₒ)` at width `s` **is the odds of a flipped cell at the dual width `1/s`**. The parity forgets across `d` cells as
  `e^{−δ d}`, with `δ(s) = log(Qₑ/Qₒ)(1/s)`: **the gap at one width is the cost of one flip at the dual width.**
* **`throat_self_dual`**: at `s = 1` the correlation is `(√2 − 1)ᵈ`, a gap of `log(1 + √2)` per coordinate.

**What it says.** The fabric's flips and their cost are exchanged by the modular involution. A narrow throat (`s` large) sees the dual as wide,
where a flip costs nothing, so the gap closes and the parity is ordered. A wide throat sees the dual as narrow, where a flip is dear, so the
gap opens and the parity forgets at once. The gap is the lowest defect, read on the other side of `τ ↦ −1/τ`. Here the cells are independent,
so the correlation is exactly geometric. Its generating function has its first pole at `δ`, so here the gap is the strip with nothing in
between. For a code the same `S` law is MacWilliams: the throat over a code's lattice at `1/s` is the dual code's at `s`. For self-dual codes
(`E₈`'s, Golay's) the lattice throat is self-dual, which is `RH.ThroatNodes.lattice_throat_poisson` from `RH.PlaneJoins.thetaA_S`.

**What it does not say.** Nothing here is the Yang–Mills gap. The cells are independent parities of one Gaussian lattice, a model in which
the gap is exactly the dual flip cost. That non-commuting flips keep a gap at weak coupling is the open question of the fabric (`RH.FractalFabric`,
`RH.GapToStrip`) and is not touched. The Ising reading of `√2 − 1` is the fixed point of the same map, not a statement about a spin lattice.

**Triviality check.** `kramers_wannier` and `throat_parity_dual` are not the same expression twice: the left side is a sum at width `1/s`, the
right side sums at width `s`, and they meet only through Poisson summation. The self-dual value `√2 − 1` is forced by the duality alone: it is
the positive root of `r(1 + r) = 1 − r`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThroatLattice

open Real Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.Thesis.Throat RH.CellDefect

/-! ## 1. Jacobi's theta on the imaginary axis and the two halves of one coordinate -/

/-- `A t = Σ_n e^{−π t n²}`, Jacobi's `θ₃` at `τ = i t`. -/
def thA (t : ℝ) : ℝ := ∑' n : ℤ, exp (-(π * t) * (n : ℝ) ^ 2)

/-- The even half of one coordinate at width `s`: `Σ_{m even} e^{−π (s/2) m²}`. -/
def cellE (s : ℝ) : ℝ := ∑' m : ℤ, if ((m : ZMod 2) = 0) then exp (-(π * (s / 2)) * (m : ℝ) ^ 2) else 0

/-- The odd half: `Σ_{m odd} e^{−π (s/2) m²}`. -/
def cellO (s : ℝ) : ℝ := ∑' m : ℤ, if ((m : ZMod 2) = 1) then exp (-(π * (s / 2)) * (m : ℝ) ^ 2) else 0

theorem summable_half {s : ℝ} (hs : 0 < s) (e : ZMod 2) :
    Summable fun m : ℤ => if ((m : ZMod 2) = e) then exp (-(π * (s / 2)) * (m : ℝ) ^ 2) else 0 :=
  (summable_gauss (by positivity : 0 < s / 2)).of_nonneg_of_le (fun m => by split_ifs <;> positivity) fun m => by
    split_ifs
    · exact le_refl _
    · positivity

/-- **The S law of `θ₃` on the imaginary axis** (Poisson summation, Mathlib's `Real.tsum_exp_neg_mul_int_sq`). -/
theorem thA_S {t : ℝ} (ht : 0 < t) : thA t = 1 / √t * thA (1 / t) := by
  unfold thA
  have h := Real.tsum_exp_neg_mul_int_sq ht
  rw [← Real.sqrt_eq_rpow] at h
  have e1 : ∀ n : ℤ, exp (-π * t * (n : ℝ) ^ 2) = exp (-(π * t) * (n : ℝ) ^ 2) := fun n => by ring_nf
  have e2 : ∀ n : ℤ, exp (-π / t * (n : ℝ) ^ 2) = exp (-(π * (1 / t)) * (n : ℝ) ^ 2) := fun n => by ring_nf
  simp only [e1, e2] at h
  exact h

/-- The even half is `θ₃` at twice the width: `Σ_k e^{−2π s k²}`. -/
theorem cellE_eq {s : ℝ} : cellE s = thA (2 * s) := by
  unfold cellE thA
  have hinj : Function.Injective fun k : ℤ => 2 * k := fun a b h => by simpa using h
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun k => ?_
    simp only [Int.cast_mul, Int.cast_ofNat]
    rw [if_pos (by push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul])]
    congr 1
    push_cast
    ring
  · intro m hm
    rw [Function.mem_support] at hm
    by_contra hne
    apply hm
    rw [if_neg]
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    obtain ⟨k, hk⟩ := h0
    exact hne ⟨k, by simp [hk]⟩

/-- The two halves make the whole coordinate: `θ₃` at half the width. -/
theorem cellE_add_cellO {s : ℝ} (hs : 0 < s) : cellE s + cellO s = thA (s / 2) := by
  unfold cellE cellO thA
  rw [← (summable_half hs 0).tsum_add (summable_half hs 1)]
  refine tsum_congr fun m => ?_
  rcases z2_cases ((m : ZMod 2)) with h | h
  · rw [if_pos h, if_neg (by rw [h]; decide), add_zero]
  · rw [if_neg (by rw [h]; decide), if_pos h, zero_add]

theorem cellE_pos {s : ℝ} (hs : 0 < s) : 0 < cellE s := by
  unfold cellE
  refine (summable_half hs 0).tsum_pos (fun m => by split_ifs <;> positivity) 0 ?_
  simp

theorem cellO_pos {s : ℝ} (hs : 0 < s) : 0 < cellO s := by
  unfold cellO
  refine (summable_half hs 1).tsum_pos (fun m => by split_ifs <;> positivity) 1 ?_
  simp only [Int.cast_one, if_true]
  positivity

/-! ## 2. The S law on the two halves is the Hadamard transform: Kramers–Wannier -/

/-- **The modular S law acts on a coordinate's two halves as the Hadamard transform.** At the dual width `1/s` the even half is
`√(s/2)` times the sum of the halves at `s`, and the odd half `√(s/2)` times their difference. -/
theorem cell_hadamard {s : ℝ} (hs : 0 < s) :
    cellE (1 / s) = √(s / 2) * (cellE s + cellO s) ∧ cellO (1 / s) = √(s / 2) * (cellE s - cellO s) := by
  have hE1 : cellE (1 / s) = √(s / 2) * thA (s / 2) := by
    rw [cellE_eq, thA_S (by positivity : 0 < s / 2)]
    have hq : 0 < √(s / 2) := Real.sqrt_pos.2 (by positivity)
    rw [show (2 * (1 / s)) = 1 / (s / 2) by field_simp]
    field_simp
  have hS2 : thA (1 / (2 * s)) = √(2 * s) * thA (2 * s) := by
    rw [thA_S (by positivity : 0 < 2 * s)]
    have hq : 0 < √(2 * s) := Real.sqrt_pos.2 (by positivity)
    field_simp
  have hsq : √(2 * s) = 2 * √(s / 2) := by
    rw [show 2 * s = 2 ^ 2 * (s / 2) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  refine ⟨by rw [hE1, cellE_add_cellO hs], ?_⟩
  have hO : cellO (1 / s) = thA (1 / s / 2) - cellE (1 / s) := by
    rw [← cellE_add_cellO (by positivity : 0 < 1 / s)]; ring
  rw [hO, show 1 / s / 2 = 1 / (2 * s) by field_simp, hS2, hsq, hE1, ← cellE_add_cellO hs, ← cellE_eq]
  ring

/-- **Kramers–Wannier.** The odds of an odd cell at the dual width are `(1 − r)/(1 + r)`, `r` the odds at `s`. -/
theorem kramers_wannier {s : ℝ} (hs : 0 < s) :
    cellO (1 / s) / cellE (1 / s) = (1 - cellO s / cellE s) / (1 + cellO s / cellE s) := by
  obtain ⟨h1, h2⟩ := cell_hadamard hs
  have hE := cellE_pos hs
  have hO := cellO_pos hs
  have hq : 0 < √(s / 2) := Real.sqrt_pos.2 (by positivity)
  rw [h1, h2]
  field_simp

/-- **The self-dual width `s = 1`**: the odds are `√2 − 1`, the place `1/√2`. -/
theorem self_dual_odds : cellO 1 / cellE 1 = √2 - 1 := by
  have h := kramers_wannier (s := 1) one_pos
  rw [div_one] at h
  set r := cellO 1 / cellE 1 with hr
  have hr0 : 0 < r := div_pos (cellO_pos one_pos) (cellE_pos one_pos)
  have hq : r * (1 + r) = 1 - r := by
    have h1r : (1 + r) ≠ 0 := by linarith
    field_simp at h
    linarith
  have h2 : (r + 1) ^ 2 = 2 := by nlinarith
  have hs2 : √2 = r + 1 := by
    rw [← h2, Real.sqrt_sq (by linarith)]
  linarith

theorem self_dual_place : cellE 1 / (cellE 1 + cellO 1) = 1 / √2 := by
  have hE := cellE_pos (one_pos : (0 : ℝ) < 1)
  have h := self_dual_odds
  have hO : cellO 1 = (√2 - 1) * cellE 1 := by
    field_simp at h
    linarith
  rw [hO]
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  field_simp
  ring

/-! ## 3. The throat: its halves are these, its parity correlation is the dual odds -/

/-- The throat's width `s = e^{2a} + e^{2b}`. -/
def throatS (a b : ℝ) : ℝ := exp a ^ 2 + exp b ^ 2

/-- The throat's per-coordinate constant. -/
def throatK (a b : ℝ) : ℝ := (exp (a / 2) * 2 ^ (1 / 4 : ℝ)) * (exp (b / 2) * 2 ^ (1 / 4 : ℝ))

theorem throatS_pos (a b : ℝ) : 0 < throatS a b := by unfold throatS; positivity

theorem thrQ_halves (a b : ℝ) :
    thrQ a b 0 = throatK a b * cellE (throatS a b) ∧ thrQ a b 1 = throatK a b * cellO (throatS a b) := by
  have key : ∀ e : ZMod 2, thrQ a b e = throatK a b *
      ∑' m : ℤ, if ((m : ZMod 2) = e) then exp (-(π * (throatS a b / 2)) * (m : ℝ) ^ 2) else 0 := fun e => by
    unfold thrQ
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    simp only [resPart, mul_ite, mul_zero]
    split_ifs
    · rw [thr1_eq]; rfl
    · rfl
  exact ⟨key 0, key 1⟩

/-- The sign of a lattice vector's parity. -/
def parity {d : ℕ} (v : Fin d → ℤ) : ℝ := ∏ i, if (((v i : ℤ) : ZMod 2) = 0) then 1 else -1

/-- **The throat over `ℤᵈ` weighted by a sign on each coordinate's parity**: `(c₀ Qₑ + c₁ Qₒ)ᵈ`. -/
theorem throat_signed (a b : ℝ) {d : ℕ} (c : ZMod 2 → ℝ) :
    HasSum (fun v : Fin d → ℤ => (∏ i, c (((v i : ℤ) : ZMod 2))) *
        (dilateN d a (fun i => (v i : ℝ) / √2) * dilateN d b (fun i => (v i : ℝ) / √2)))
      ((c 0 * thrQ a b 0 + c 1 * thrQ a b 1) ^ d) := by
  classical
  have hall := hasSum_sum (s := (univ : Finset (Fin d → ZMod 2))) fun w _ => (throat_coset a b w).mul_left (∏ i, c (w i))
  have e : ∑ w : Fin d → ZMod 2, (∏ i, c (w i)) * cosetWeight a b w = (c 0 * thrQ a b 0 + c 1 * thrQ a b 1) ^ d := by
    unfold cosetWeight
    simp only [← Finset.prod_mul_distrib]
    rw [sum_moves (fun _ e => c e * if e = 0 then thrQ a b 0 else thrQ a b 1)]
    simp only [if_pos rfl, if_neg (show (1 : ZMod 2) ≠ 0 by decide), Finset.prod_const, Finset.card_univ, Fintype.card_fin, if_true]
  rw [e] at hall
  refine hall.congr_fun fun v => ?_
  rw [Finset.sum_eq_single (redN d v)]
  · rw [if_pos rfl]
    congr 1
  · intro w _ hw
    rw [if_neg (Ne.symm hw), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The throat's parity correlation is the dual odds.** Over `d` coordinates the throat's mean of the parity sign is
`((Qₑ − Qₒ)/(Qₑ + Qₒ))ᵈ`, and `(Qₑ − Qₒ)/(Qₑ + Qₒ)` is the odds of an odd cell at the dual width `1/s`. -/
theorem throat_parity_dual (a b : ℝ) (d : ℕ) :
    HasSum (fun v : Fin d → ℤ => parity v * (dilateN d a (fun i => (v i : ℝ) / √2) * dilateN d b (fun i => (v i : ℝ) / √2)))
        ((thrQ a b 0 - thrQ a b 1) ^ d) ∧
      HasSum (fun v : Fin d → ℤ => dilateN d a (fun i => (v i : ℝ) / √2) * dilateN d b (fun i => (v i : ℝ) / √2))
        ((thrQ a b 0 + thrQ a b 1) ^ d) ∧
      (thrQ a b 0 - thrQ a b 1) / (thrQ a b 0 + thrQ a b 1) = cellO (1 / throatS a b) / cellE (1 / throatS a b) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := throat_signed a b (d := d) (fun e => if e = 0 then 1 else -1)
    have h10 : ((1 : ZMod 2) = 0) ↔ False := by decide
    simp only [h10, if_true, if_false, eq_self_iff_true] at h
    unfold parity
    convert h using 2
    ring
  · have h := throat_signed a b (d := d) (fun _ => 1)
    simp only [Finset.prod_const_one, one_mul] at h
    exact h
  · obtain ⟨hq0, hq1⟩ := thrQ_halves a b
    obtain ⟨h1, h2⟩ := cell_hadamard (throatS_pos a b)
    have hK : 0 < throatK a b := by unfold throatK; positivity
    have hE := cellE_pos (throatS_pos a b)
    have hO := cellO_pos (throatS_pos a b)
    have hq : 0 < √(throatS a b / 2) := Real.sqrt_pos.2 (by have := throatS_pos a b; positivity)
    rw [hq0, hq1, h1, h2]
    field_simp

/-- **At the self-dual width the throat's parity correlation is `(√2 − 1)ᵈ`**: the gap per coordinate is `log(1 + √2)`. -/
theorem throat_self_dual (a b : ℝ) (h : throatS a b = 1) :
    (thrQ a b 0 - thrQ a b 1) / (thrQ a b 0 + thrQ a b 1) = √2 - 1 ∧ throatPlace a b = 1 / √2 := by
  obtain ⟨hq0, hq1⟩ := thrQ_halves a b
  have hK : 0 < throatK a b := by unfold throatK; positivity
  refine ⟨?_, ?_⟩
  · rw [(throat_parity_dual a b 0).2.2, h, div_one]
    exact self_dual_odds
  · unfold throatPlace
    rw [hq0, hq1, h, ← mul_add, mul_div_mul_left _ _ hK.ne']
    exact self_dual_place

end RH.ThroatLattice

end
