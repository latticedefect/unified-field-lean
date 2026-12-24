import Vendor.Whole.Dec23.OneBox.OneBox
import Vendor.Whole.Dec24.TransferCluster.SlicePair

/-!
# Clustering of slice observables on the 4D torus from one small box

* `hasSum_swap_of_nonneg`: a nonnegative double series with known column sums has its row sums summing to the same value.
* `thermal_block`: for weights `μ_i ≥ 0` with `∑ μ_i^{t+s} = S` and symmetric `X`, `Y` of norms at most `α`, `β`, the
  iterated sum `∑_i μ_i^t ∑_j μ_j^s ⟪Y e_i, e_j⟫ ⟪e_j, X e_i⟫` is at most `2 α β S` in absolute value.
* `spectral_cluster`: a symmetric operator with a Hilbert basis of eigenvectors, a top eigenvalue `λ₀` with every other
  `λ_i ≤ r λ₀`, and `Z - λ₀^L ≤ ε λ₀^L` for `Z = ∑ λ_i^L`: the sums `N_{XY} = ∑ λ_i^t ⟪Y e_i, T^{L-t} X e_i⟫`,
  `N_X = ∑ λ_i ⟪e_i, T^{L-1} X e_i⟫`, `N_Y` likewise, have `|N_{XY}/Z - (N_X/Z)(N_Y/Z)| ≤ 8 α β (r^t + r^{L-t} + ε)`.
* `purity_cube_bound`: `RH.OneBox.Box.purity_cube` with its period `n = 2^(k+1) L₀` placed: `n ≤ L`, `L/(2L₀) < 2^(k+1)`.
* `box_spectrum`: one box with defect `≤ u < 1/80` gives, at every side `L ≥ 2L₀`, the ratio `e^{-δ}`, `δ = -log(80u)/L₀`,
  and the thermal weight `Z - λ₀^L ≤ (80u)^(L/(2L₀)) λ₀^L`.
* `torus_cluster`: under `RH.OneBox.SmallBox N β`, for every side `L ≥ L₁`, all continuous slice observables `A`, `B` and
  `0 ≤ t ≤ L`, `|⟨A(U_0) B(U_t)⟩ - ⟨A(U_0)⟩⟨B(U_0)⟩| ≤ C ‖A‖ ‖B‖ (e^{-δ t} + e^{-δ (L - t)} + ε_L)` with `ε_L → 0`.

Why it is here: `RH.OneBox.SmallBox` is the open input of the 4D lattice gap, and this is a consumer of it in the Wilson
expectation `StatementsV3.wilsonExpectation` itself: exponential clustering in time on the periodic lattice `(ℤ/L)⁴`,
uniform in `L`: the finite-volume lattice counterpart of the field `os4_exponential_clustering`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.TransferCluster

open MeasureTheory Filter Topology StatementsV3 RH.TransferOperator

/-! ## Double series -/

/-- **Rows and columns of a nonnegative double series.** If the columns `j ↦ ∑_i f i j = G j` sum to `g`, the rows
`F i = ∑_j f i j` also sum to `g`. -/
theorem hasSum_swap_of_nonneg {ι κ : Type*} {f : ι → κ → ℝ} (hf : ∀ i j, 0 ≤ f i j) {F : ι → ℝ} {G : κ → ℝ}
    {g : ℝ} (hrow : ∀ i, HasSum (f i) (F i)) (hcol : ∀ j, HasSum (fun i => f i j) (G j)) (hG : HasSum G g) :
    HasSum F g := by
  have hs : Summable (fun p : κ × ι => f p.2 p.1) := by
    refine (summable_prod_of_nonneg (fun p => hf p.2 p.1)).2 ⟨fun j => (hcol j).summable, ?_⟩
    have : (fun j => ∑' i, f i j) = G := funext fun j => (hcol j).tsum_eq
    simpa only [this] using hG.summable
  have hp : HasSum (fun p : κ × ι => f p.2 p.1) g := by
    have h1 := (hs.hasSum.prod_fiberwise fun j => hcol j).unique hG
    rw [← h1]
    exact hs.hasSum
  have hq : HasSum (fun p : ι × κ => f p.1 p.2) g := (Equiv.prodComm ι κ).hasSum_iff.2 hp
  exact hq.prod_fiberwise hrow

section block

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}

theorem mul_le_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t s : ℕ) : a ^ t * b ^ s ≤ a ^ (t + s) + b ^ (t + s) := by
  rcases le_total a b with h | h
  · have : a ^ t * b ^ s ≤ b ^ (t + s) := by
      rw [pow_add]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h t) (pow_nonneg hb s)
    linarith [pow_nonneg ha (t + s)]
  · have : a ^ t * b ^ s ≤ a ^ (t + s) := by
      rw [pow_add]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb h s) (pow_nonneg ha t)
    linarith [pow_nonneg hb (t + s)]

theorem abs_mul_abs_le {x y κ : ℝ} (hκ : 0 < κ) : |x| * |y| ≤ (κ * x ^ 2 + y ^ 2 / κ) / 2 := by
  have e : κ * x ^ 2 + y ^ 2 / κ - 2 * (|x| * |y|) = (κ * |x| - |y|) ^ 2 / κ := by
    rw [← sq_abs x, ← sq_abs y]
    field_simp
    ring
  have : 0 ≤ (κ * |x| - |y|) ^ 2 / κ := div_nonneg (sq_nonneg _) hκ.le
  linarith

/-- **The thermal block.** For a Hilbert basis `e`, weights `μ_i ≥ 0` with `∑ μ_i^{t+s} = S`, and symmetric operators
`X`, `Y` with `‖X g‖ ≤ α ‖g‖`, `‖Y g‖ ≤ β ‖g‖`: if `c_i = ∑_j μ_j^s ⟪Y e_i, e_j⟫ ⟪e_j, X e_i⟫`, then `∑_i μ_i^t c_i`
converges to some `w` with `|w| ≤ 2 α β S`. -/
theorem thermal_block (e : HilbertBasis ι ℝ H) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) {t s : ℕ} {S : ℝ}
    (hS : HasSum (fun i => μ i ^ (t + s)) S) {X Y : H →L[ℝ] H}
    (hX : ∀ x y, inner ℝ (X x) y = inner ℝ x (X y)) (hY : ∀ x y, inner ℝ (Y x) y = inner ℝ x (Y y))
    {α β : ℝ} (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hα : ∀ g, ‖X g‖ ≤ α * ‖g‖) (hβ : ∀ g, ‖Y g‖ ≤ β * ‖g‖) {c : ι → ℝ}
    (hc : ∀ i, HasSum (fun j => μ j ^ s * (inner ℝ (Y (e i)) (e j) * inner ℝ (e j) (X (e i)))) (c i)) :
    ∃ w, HasSum (fun i => μ i ^ t * c i) w ∧ |w| ≤ 2 * α * β * S := by
  have hS0 : 0 ≤ S := hS.nonneg fun i => pow_nonneg (hμ i) _
  -- the degenerate cases
  have hzero : (∀ i, c i = 0) → ∃ w, HasSum (fun i => μ i ^ t * c i) w ∧ |w| ≤ 2 * α * β * S := fun h0 => by
    refine ⟨0, ?_, by rw [abs_zero]; positivity⟩
    simp only [h0, mul_zero]
    exact hasSum_zero
  rcases hα0.eq_or_lt with hα0' | hαp
  · refine hzero fun i => (hc i).unique ?_
    have hXe : X (e i) = 0 := by
      have h := hα (e i)
      rw [← hα0', zero_mul] at h
      exact norm_le_zero_iff.1 h
    simp only [hXe, inner_zero_right, mul_zero]
    exact hasSum_zero
  rcases hβ0.eq_or_lt with hβ0' | hβp
  · refine hzero fun i => (hc i).unique ?_
    have hYe : Y (e i) = 0 := by
      have h := hβ (e i)
      rw [← hβ0', zero_mul] at h
      exact norm_le_zero_iff.1 h
    simp only [hYe, inner_zero_left, zero_mul, mul_zero]
    exact hasSum_zero
  -- the main case
  set κ := β / α with hκ
  have hκ0 : 0 < κ := div_pos hβp hαp
  set x : ι → ι → ℝ := fun i j => inner ℝ (e j) (X (e i)) with hx
  set y : ι → ι → ℝ := fun i j => inner ℝ (e j) (Y (e i)) with hy
  have hxs : ∀ i j, x i j = x j i := fun i j => by
    simp only [hx]; rw [← hX (e j) (e i), real_inner_comm]
  have hys : ∀ i j, y i j = y j i := fun i j => by
    simp only [hy]; rw [← hY (e j) (e i), real_inner_comm]
  have hpar : ∀ (Z : H →L[ℝ] H) i, HasSum (fun j => inner ℝ (e j) (Z (e i)) ^ 2) (‖Z (e i)‖ ^ 2) := fun Z i => by
    have h := e.hasSum_inner_mul_inner (Z (e i)) (Z (e i))
    rw [real_inner_self_eq_norm_sq] at h
    refine h.congr_fun fun j => ?_
    rw [real_inner_comm (e j) (Z (e i))]; ring
  have hnX : ∀ i, ‖X (e i)‖ ≤ α := fun i => by simpa [e.orthonormal.1 i] using hα (e i)
  have hnY : ∀ i, ‖Y (e i)‖ ≤ β := fun i => by simpa [e.orthonormal.1 i] using hβ (e i)
  set g : ι → ι → ℝ := fun i j => κ * x i j ^ 2 + y i j ^ 2 / κ with hg
  have hg0 : ∀ i j, 0 ≤ g i j := fun i j => by simp only [hg]; positivity
  have hgs : ∀ i j, g i j = g j i := fun i j => by simp only [hg]; rw [hxs, hys]
  set D : ι → ℝ := fun i => κ * ‖X (e i)‖ ^ 2 + ‖Y (e i)‖ ^ 2 / κ with hD
  have hgD : ∀ i, HasSum (fun j => g i j) (D i) := fun i => ((hpar X i).mul_left κ).add ((hpar Y i).div_const κ)
  have hD0 : ∀ i, 0 ≤ D i := fun i => by simp only [hD]; positivity
  have hDle : ∀ i, D i ≤ 2 * α * β := fun i => by
    have h1 : κ * ‖X (e i)‖ ^ 2 ≤ κ * α ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnX i) 2) hκ0.le
    have h2 : ‖Y (e i)‖ ^ 2 / κ ≤ β ^ 2 / κ :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hnY i) 2) hκ0.le
    have h3 : κ * α ^ 2 + β ^ 2 / κ = 2 * α * β := by rw [hκ]; field_simp; ring
    simp only [hD]; linarith
  set Lp := t + s with hLp
  have hμS : ∀ j, μ j ^ Lp ≤ S := fun j => le_hasSum hS j fun k _ => pow_nonneg (hμ k) _
  have hRs : ∀ i, Summable fun j => μ j ^ Lp * g i j := fun i =>
    Summable.of_nonneg_of_le (fun j => mul_nonneg (pow_nonneg (hμ j) _) (hg0 i j))
      (fun j => mul_le_mul_of_nonneg_right (hμS j) (hg0 i j)) ((hgD i).summable.mul_left S)
  have hT1s : Summable fun i => μ i ^ Lp * D i :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg (hμ i) _) (hD0 i))
      (fun i => mul_le_mul_of_nonneg_left (hDle i) (pow_nonneg (hμ i) _)) (hS.summable.mul_right (2 * α * β))
  set T1 := ∑' i, μ i ^ Lp * D i with hT1
  have hT1le : T1 ≤ 2 * α * β * S := by
    refine hasSum_le (fun i => ?_) hT1s.hasSum (hS.mul_left (2 * α * β))
    rw [mul_comm (2 * α * β)]
    exact mul_le_mul_of_nonneg_left (hDle i) (pow_nonneg (hμ i) _)
  have hR : HasSum (fun i => ∑' j, μ j ^ Lp * g i j) T1 := by
    refine hasSum_swap_of_nonneg (f := fun i j => μ j ^ Lp * g i j)
      (fun i j => mul_nonneg (pow_nonneg (hμ j) _) (hg0 i j)) (fun i => (hRs i).hasSum) (fun j => ?_) hT1s.hasSum
    refine ((hgD j).mul_left (μ j ^ Lp)).congr_fun fun i => ?_
    rw [hgs]
  set h : ι → ι → ℝ := fun i j => (μ i ^ Lp + μ j ^ Lp) * g i j / 2 with hh
  have hH : ∀ i, HasSum (fun j => h i j) ((μ i ^ Lp * D i + ∑' j, μ j ^ Lp * g i j) / 2) := fun i => by
    refine ((((hgD i).mul_left (μ i ^ Lp)).add (hRs i).hasSum).div_const 2).congr_fun fun j => ?_
    simp only [hh]; ring
  have hHs : HasSum (fun i => (μ i ^ Lp * D i + ∑' j, μ j ^ Lp * g i j) / 2) ((T1 + T1) / 2) :=
    (hT1s.hasSum.add hR).div_const 2
  have hterm : ∀ i j, |μ i ^ t * (μ j ^ s * (inner ℝ (Y (e i)) (e j) * inner ℝ (e j) (X (e i))))| ≤ h i j :=
    fun i j => by
      have e1 : inner ℝ (Y (e i)) (e j) = y i j := by simp only [hy]; rw [real_inner_comm]
      rw [e1, show inner ℝ (e j) (X (e i)) = x i j from rfl]
      have h1 := mul_le_add_pow (hμ i) (hμ j) t s
      have h2 := abs_mul_abs_le (x := x i j) (y := y i j) hκ0
      rw [show μ i ^ t * (μ j ^ s * (y i j * x i j)) = (μ i ^ t * μ j ^ s) * (x i j * y i j) by ring, abs_mul,
        abs_of_nonneg (mul_nonneg (pow_nonneg (hμ i) t) (pow_nonneg (hμ j) s)), abs_mul]
      calc μ i ^ t * μ j ^ s * (|x i j| * |y i j|) ≤ (μ i ^ Lp + μ j ^ Lp) * (|x i j| * |y i j|) :=
            mul_le_mul_of_nonneg_right h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ ≤ (μ i ^ Lp + μ j ^ Lp) * ((κ * x i j ^ 2 + y i j ^ 2 / κ) / 2) :=
            mul_le_mul_of_nonneg_left h2 (add_nonneg (pow_nonneg (hμ i) _) (pow_nonneg (hμ j) _))
        _ = h i j := by simp only [hh, hg]; ring
  have hci : ∀ i, |μ i ^ t * c i| ≤ (μ i ^ Lp * D i + ∑' j, μ j ^ Lp * g i j) / 2 := fun i => by
    have hm := (hc i).mul_left (μ i ^ t)
    refine abs_le.2 ⟨?_, ?_⟩
    · have := hasSum_le (fun j => neg_le_of_abs_le (hterm i j)) (hH i).neg hm
      linarith
    · exact hasSum_le (fun j => le_of_abs_le (hterm i j)) hm (hH i)
  have hsum : Summable fun i => μ i ^ t * c i :=
    Summable.of_norm_bounded hHs.summable fun i => by rw [Real.norm_eq_abs]; exact hci i
  refine ⟨∑' i, μ i ^ t * c i, hsum.hasSum, ?_⟩
  have hb : |∑' i, μ i ^ t * c i| ≤ (T1 + T1) / 2 := by
    refine abs_le.2 ⟨?_, ?_⟩
    · have := hasSum_le (fun i => neg_le_of_abs_le (hci i)) hHs.neg hsum.hasSum
      linarith
    · exact hasSum_le (fun i => le_of_abs_le (hci i)) hsum.hasSum hHs
  linarith

/-- On `(e i₀)^⊥` an operator diagonal in `e` is at most `r λ_{i₀}` when every other eigenvalue is. -/
theorem norm_le_of_eigenbasis (e : HilbertBasis ι ℝ H) {T : H →L[ℝ] H} (hsymm : (T : H →ₗ[ℝ] H).IsSymmetric)
    {lam : ι → ℝ} (he : ∀ i, T (e i) = lam i • e i) (hnn : ∀ i, 0 ≤ lam i) {i₀ : ι} {r : ℝ} (hr : 0 ≤ r)
    (h0 : 0 ≤ lam i₀) (hle : ∀ i, i ≠ i₀ → lam i ≤ r * lam i₀) (f : H) (hf : inner ℝ (e i₀) f = 0) :
    ‖T f‖ ≤ r * lam i₀ * ‖f‖ := by
  have hei : ∀ i (g : H), inner ℝ (e i) (T g) = lam i * inner ℝ (e i) g := fun i g => by
    have h : inner ℝ (T (e i)) g = inner ℝ (e i) (T g) := hsymm (e i) g
    rw [← h, he, real_inner_smul_left]
  have hnorm : ∀ g : H, HasSum (fun i => inner ℝ (e i) g ^ 2) (‖g‖ ^ 2) := fun g => by
    have h := e.hasSum_inner_mul_inner g g
    rw [real_inner_self_eq_norm_sq] at h
    refine h.congr_fun fun i => ?_
    rw [real_inner_comm (e i) g]; ring
  have hTnorm : ∀ g : H, HasSum (fun i => lam i ^ 2 * inner ℝ (e i) g ^ 2) (‖T g‖ ^ 2) := fun g => by
    refine (hnorm (T g)).congr_fun fun i => ?_
    rw [hei]; ring
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg hr h0) (norm_nonneg f))
  rw [mul_pow]
  refine hasSum_le (fun i => ?_) (hTnorm f) ((hnorm f).mul_left _)
  by_cases hi : i = i₀
  · rw [hi, hf]; simp
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hnn i) (hle i hi) 2) (sq_nonneg _)

/-- The algebra of the connected two-point function: with `λ ≤ Z ≤ (1 + ε) λ` and the three traces within the stated
distances of `λ a b`, `λ a`, `λ b`, the connected part is at most `8 α β (ρ + ε)`. -/
theorem connected_le {lam Z NXY NX NY a b α β ρ ε : ℝ} (hl : 0 < lam) (hZ1 : lam ≤ Z) (hZ2 : Z ≤ (1 + ε) * lam)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hρ : 0 ≤ ρ) (ha : |a| ≤ α) (hb : |b| ≤ β)
    (hXY : |NXY - lam * (a * b)| ≤ lam * (α * β * (ρ + 2 * ε))) (hX : |NX - lam * a| ≤ lam * (α * ε))
    (hY : |NY - lam * b| ≤ lam * (β * ε)) : |NXY / Z - NX / Z * (NY / Z)| ≤ 8 * α * β * (ρ + ε) := by
  have hα0 : 0 ≤ α := (abs_nonneg a).trans ha
  have hβ0 : 0 ≤ β := (abs_nonneg b).trans hb
  set p := NXY / lam
  set q := NX / lam
  set q' := NY / lam
  set z := Z / lam
  have hz1 : 1 ≤ z := by rw [le_div_iff₀ hl]; linarith
  have hz2 : z ≤ 1 + ε := by rw [div_le_iff₀ hl]; linarith
  have hp : |p - a * b| ≤ α * β * (ρ + 2 * ε) := by
    rw [show p - a * b = (NXY - lam * (a * b)) / lam by
      simp only [p]; rw [sub_div, mul_div_cancel_left₀ _ hl.ne'], abs_div, abs_of_pos hl, div_le_iff₀ hl]
    linarith
  have hq : |q - a| ≤ α * ε := by
    rw [show q - a = (NX - lam * a) / lam by
      simp only [q]; rw [sub_div, mul_div_cancel_left₀ _ hl.ne'], abs_div, abs_of_pos hl, div_le_iff₀ hl]
    linarith
  have hq' : |q' - b| ≤ β * ε := by
    rw [show q' - b = (NY - lam * b) / lam by
      simp only [q']; rw [sub_div, mul_div_cancel_left₀ _ hl.ne'], abs_div, abs_of_pos hl, div_le_iff₀ hl]
    linarith
  have hz0 : 0 < z := by linarith
  have e1 : NXY / Z - NX / Z * (NY / Z) = (p * z - q * q') / z ^ 2 := by
    simp only [p, q, q', z]; field_simp
  have e2 : p * z - q * q' = (p - a * b) * z + a * b * (z - 1) - a * (q' - b) - b * (q - a) - (q - a) * (q' - b) := by
    ring
  have b1 : |(p - a * b) * z| ≤ α * β * (ρ + 2 * ε) * 2 := by
    rw [abs_mul, abs_of_pos hz0]
    exact mul_le_mul hp (by linarith) hz0.le (by positivity)
  have b2 : |a * b * (z - 1)| ≤ α * β * ε := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ z - 1)]
    exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hα0) (by linarith) (by linarith) (by positivity)
  have b3 : |a * (q' - b)| ≤ α * (β * ε) := by
    rw [abs_mul]; exact mul_le_mul ha hq' (abs_nonneg _) hα0
  have b4 : |b * (q - a)| ≤ β * (α * ε) := by
    rw [abs_mul]; exact mul_le_mul hb hq (abs_nonneg _) hβ0
  have b5 : |(q - a) * (q' - b)| ≤ α * ε * (β * ε) := by
    rw [abs_mul]; exact mul_le_mul hq hq' (abs_nonneg _) (by positivity)
  have hεε : α * ε * (β * ε) ≤ α * β * ε := by
    have : α * ε * (β * ε) = α * β * ε * ε := by ring
    rw [this]; exact mul_le_of_le_one_right (by positivity) hε1
  have hnum : |p * z - q * q'| ≤ 8 * α * β * (ρ + ε) := by
    rw [e2]
    have t1 := le_abs_self ((p - a * b) * z)
    have t2 := neg_abs_le ((p - a * b) * z)
    have t3 := le_abs_self (a * b * (z - 1))
    have t4 := neg_abs_le (a * b * (z - 1))
    have t5 := le_abs_self (a * (q' - b))
    have t6 := neg_abs_le (a * (q' - b))
    have t7 := le_abs_self (b * (q - a))
    have t8 := neg_abs_le (b * (q - a))
    have t9 := le_abs_self ((q - a) * (q' - b))
    have t10 := neg_abs_le ((q - a) * (q' - b))
    have hαβρ : 0 ≤ α * β * ρ := by positivity
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith
  rw [e1, abs_div, abs_of_pos (by positivity : 0 < z ^ 2), div_le_iff₀ (by positivity)]
  have hz21 : 1 ≤ z ^ 2 := by nlinarith
  have hR : 0 ≤ 8 * α * β * (ρ + ε) := by positivity
  nlinarith

/-- **Clustering from the spectrum.** `T` symmetric with a Hilbert basis of eigenvectors, eigenvalues `λ_i ≥ 0`, a top
eigenvalue `λ₀ = λ_{i₀} > 0` with every other `λ_i ≤ r λ₀`, `∑ λ_i^L = Z` and `Z - λ₀^L ≤ ε λ₀^L`; `X`, `Y` symmetric
of norms at most `α`, `β`. For `0 < t < L`, the traces `N_{XY} = ∑ λ_i^t ⟪Y e_i, T^{L-t} X e_i⟫`,
`N_X = ∑ λ_i ⟪e_i, T^{L-1} X e_i⟫`, `N_Y` likewise, satisfy
`|N_{XY}/Z - (N_X/Z)(N_Y/Z)| ≤ 8 α β (r^t + r^{L-t} + ε)`. -/
theorem spectral_cluster (e : HilbertBasis ι ℝ H) {T : H →L[ℝ] H} (hs : (T : H →ₗ[ℝ] H).IsSymmetric)
    {lam : ι → ℝ} (hnn : ∀ i, 0 ≤ lam i) (he : ∀ i, T (e i) = lam i • e i) {i₀ : ι} (h0 : 0 < lam i₀) {r : ℝ}
    (hr0 : 0 ≤ r) (hle : ∀ i, i ≠ i₀ → lam i ≤ r * lam i₀) {L t : ℕ} (ht0 : 0 < t) (htL : t < L) {Z ε : ℝ}
    (hZ : HasSum (fun i => lam i ^ L) Z) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hZε : Z - lam i₀ ^ L ≤ ε * lam i₀ ^ L)
    {X Y : H →L[ℝ] H} (hX : ∀ x y, inner ℝ (X x) y = inner ℝ x (X y))
    (hY : ∀ x y, inner ℝ (Y x) y = inner ℝ x (Y y)) {α β : ℝ} (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hα : ∀ g, ‖X g‖ ≤ α * ‖g‖) (hβ : ∀ g, ‖Y g‖ ≤ β * ‖g‖) {NXY NX NY : ℝ}
    (hXY : HasSum (fun i => lam i ^ t * inner ℝ (Y (e i)) ((T ^ (L - t)) (X (e i)))) NXY)
    (hNX : HasSum (fun i => lam i ^ 1 * inner ℝ (e i) ((T ^ (L - 1)) (X (e i)))) NX)
    (hNY : HasSum (fun i => lam i ^ 1 * inner ℝ (e i) ((T ^ (L - 1)) (Y (e i)))) NY) :
    |NXY / Z - NX / Z * (NY / Z)| ≤ 8 * α * β * (r ^ t + r ^ (L - t) + ε) := by
  classical
  have hΩ : ‖e i₀‖ = 1 := e.orthonormal.1 i₀
  have hf := norm_le_of_eigenbasis e hs he hnn hr0 h0.le hle
  set s := L - t with hsdef
  have hs1 : 0 < s := by omega
  have hst : t + s = L := by omega
  have hTe : ∀ (m : ℕ) i (g : H), inner ℝ (e i) ((T ^ m) g) = lam i ^ m * inner ℝ (e i) g := fun m i g => by
    rw [← inner_pow_comm hs, pow_apply_eigen (he i), real_inner_smul_left]
  set μ : ι → ℝ := fun i => if i = i₀ then 0 else lam i with hμdef
  have hμ : ∀ i, 0 ≤ μ i := fun i => by simp only [hμdef]; split_ifs; exacts [le_rfl, hnn i]
  have hμpow : ∀ m, 0 < m → ∀ i, lam i ^ m = (if i = i₀ then lam i₀ ^ m else 0) + μ i ^ m := fun m hm i => by
    simp only [hμdef]
    split_ifs with h
    · subst h; rw [zero_pow hm.ne', add_zero]
    · rw [zero_add]
  have hS : HasSum (fun i => μ i ^ (t + s)) (Z - lam i₀ ^ L) := by
    rw [hst]
    refine (hZ.sub (hasSum_ite_eq i₀ (lam i₀ ^ L))).congr_fun fun i => ?_
    rw [hμpow L (by omega) i]; ring
  have hS0 : 0 ≤ Z - lam i₀ ^ L := hS.nonneg fun i => pow_nonneg (hμ i) _
  -- the trace with two insertions
  obtain ⟨c, hcdef⟩ : ∃ c : ι → ℝ, ∀ i, c i = inner ℝ (Y (e i)) ((T ^ s) (X (e i))) -
      lam i₀ ^ s * (inner ℝ (Y (e i)) (e i₀) * inner ℝ (e i₀) (X (e i))) := ⟨_, fun i => rfl⟩
  have hc : ∀ i, HasSum (fun j => μ j ^ s * (inner ℝ (Y (e i)) (e j) * inner ℝ (e j) (X (e i)))) (c i) := fun i => by
    rw [hcdef]
    refine ((e.hasSum_inner_mul_inner (Y (e i)) ((T ^ s) (X (e i)))).sub (hasSum_ite_eq i₀
      (lam i₀ ^ s * (inner ℝ (Y (e i)) (e i₀) * inner ℝ (e i₀) (X (e i)))))).congr_fun fun j => ?_
    rw [hTe, hμpow s hs1 j]
    split_ifs with hj
    · subst hj; ring
    · ring
  obtain ⟨w, hw, hwle⟩ := thermal_block e μ hμ hS hX hY hα0 hβ0 hα hβ hc
  have P1 : HasSum (fun i => lam i ^ t * (lam i₀ ^ s * (inner ℝ (Y (e i)) (e i₀) * inner ℝ (e i₀) (X (e i)))))
      (lam i₀ ^ s * inner ℝ (Y (e i₀)) ((T ^ t) (X (e i₀)))) := by
    refine ((e.hasSum_inner_mul_inner (Y (e i₀)) ((T ^ t) (X (e i₀)))).mul_left (lam i₀ ^ s)).congr_fun fun i => ?_
    rw [hTe, hY (e i) (e i₀), ← hX (e i₀) (e i), real_inner_comm (Y (e i₀)) (e i),
      real_inner_comm (e i) (X (e i₀))]
    ring
  have P2 : HasSum (fun i => lam i ^ t * c i) (lam i₀ ^ t * c i₀ + w) := by
    refine ((hasSum_ite_eq i₀ (lam i₀ ^ t * c i₀)).add hw).congr_fun fun i => ?_
    rw [hμpow t ht0 i]
    split_ifs with h
    · subst h; ring
    · ring
  have hNXY : NXY = lam i₀ ^ s * inner ℝ (Y (e i₀)) ((T ^ t) (X (e i₀))) + (lam i₀ ^ t * c i₀ + w) := by
    refine hXY.unique ((P1.add P2).congr_fun fun i => ?_)
    rw [hcdef]; ring
  -- the traces with one insertion
  have hone : ∀ (Z' : H →L[ℝ] H) (N' : ℝ), (∀ g, ‖Z' g‖ ≤ (max α β) * ‖g‖) →
      HasSum (fun i => lam i ^ 1 * inner ℝ (e i) ((T ^ (L - 1)) (Z' (e i)))) N' →
      ∀ γ : ℝ, (∀ g, ‖Z' g‖ ≤ γ * ‖g‖) → |N' - lam i₀ ^ L * inner ℝ (e i₀) (Z' (e i₀))| ≤ γ * (Z - lam i₀ ^ L) := by
    intro Z' N' _ hN' γ hγ
    have hL1 : L - 1 + 1 = L := by omega
    have h1 : HasSum (fun i => lam i ^ L * inner ℝ (e i) (Z' (e i))) N' := by
      refine hN'.congr_fun fun i => ?_
      have hp : lam i ^ L = lam i ^ 1 * lam i ^ (L - 1) := by rw [← pow_add]; congr 1; omega
      rw [hTe, hp]; ring
    have h2 := h1.sub (hasSum_ite_eq i₀ (lam i₀ ^ L * inner ℝ (e i₀) (Z' (e i₀))))
    have hS' : HasSum (fun i => μ i ^ L) (Z - lam i₀ ^ L) := by have h := hS; rwa [hst] at h
    have hbd : ∀ i, |lam i ^ L * inner ℝ (e i) (Z' (e i)) -
        (if i = i₀ then lam i₀ ^ L * inner ℝ (e i₀) (Z' (e i₀)) else 0)| ≤ γ * μ i ^ L := fun i => by
      by_cases hi : i = i₀
      · subst hi; simp [hμdef, zero_pow (show L ≠ 0 by omega)]
      · have hin : |inner ℝ (e i) (Z' (e i))| ≤ γ := by
          refine (abs_real_inner_le_norm _ _).trans ?_
          simpa [e.orthonormal.1 i] using hγ (e i)
        simp only [hμdef, if_neg hi, sub_zero, abs_mul, abs_of_nonneg (pow_nonneg (hnn i) L)]
        rw [mul_comm γ]
        exact mul_le_mul_of_nonneg_left hin (pow_nonneg (hnn i) L)
    refine abs_le.2 ⟨?_, ?_⟩
    · have := hasSum_le (fun i => neg_le_of_abs_le (hbd i)) (hS'.mul_left γ).neg h2
      linarith
    · have := hasSum_le (fun i => le_of_abs_le (hbd i)) h2 (hS'.mul_left γ)
      linarith
  have hXmax : ∀ g, ‖X g‖ ≤ (max α β) * ‖g‖ := fun g =>
    (hα g).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg g))
  have hYmax : ∀ g, ‖Y g‖ ≤ (max α β) * ‖g‖ := fun g =>
    (hβ g).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg g))
  have hNXb := hone X NX hXmax hNX α hα
  have hNYb := hone Y NY hYmax hNY β hβ
  -- the bounds
  set a := inner ℝ (e i₀) (X (e i₀)) with ha
  set b := inner ℝ (e i₀) (Y (e i₀)) with hb
  have hnXΩ : ‖X (e i₀)‖ ≤ α := by simpa [hΩ] using hα (e i₀)
  have hnYΩ : ‖Y (e i₀)‖ ≤ β := by simpa [hΩ] using hβ (e i₀)
  have haα : |a| ≤ α := (abs_real_inner_le_norm _ _).trans (by rw [hΩ, one_mul]; exact hnXΩ)
  have hbβ : |b| ≤ β := (abs_real_inner_le_norm _ _).trans (by rw [hΩ, one_mul]; exact hnYΩ)
  have hYΩ : inner ℝ (Y (e i₀)) (e i₀) = b := by rw [hb, real_inner_comm]
  have hcl : ∀ m : ℕ, |inner ℝ (Y (e i₀)) ((T ^ m) (X (e i₀))) - lam i₀ ^ m * (b * a)| ≤
      (r * lam i₀) ^ m * β * α := fun m => by
    have h := inner_pow_sub_le hs h0.le hr0 hΩ (he i₀) hf (Y (e i₀)) (X (e i₀)) m
    rw [hYΩ, ← ha] at h
    refine h.trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hnYΩ hnXΩ (norm_nonneg _) hβ0) (pow_nonneg (mul_nonneg hr0 h0.le) m)
  have hci₀ : |c i₀| ≤ (r * lam i₀) ^ s * β * α := by
    have h := hcl s
    rw [hcdef, hYΩ, ← ha]
    exact h
  have hlamL : lam i₀ ^ L = lam i₀ ^ s * lam i₀ ^ t := by rw [← pow_add, add_comm, hst]
  have hlam0 : 0 < lam i₀ ^ L := pow_pos h0 L
  have hXYb : |NXY - lam i₀ ^ L * (a * b)| ≤ lam i₀ ^ L * (α * β * ((r ^ t + r ^ s) + 2 * ε)) := by
    have e3 : NXY - lam i₀ ^ L * (a * b) = lam i₀ ^ s * (inner ℝ (Y (e i₀)) ((T ^ t) (X (e i₀))) -
        lam i₀ ^ t * (b * a)) + lam i₀ ^ t * c i₀ + w := by
      rw [hNXY, hlamL]; ring
    rw [e3]
    have t1 : |lam i₀ ^ s * (inner ℝ (Y (e i₀)) ((T ^ t) (X (e i₀))) - lam i₀ ^ t * (b * a))| ≤
        lam i₀ ^ L * (α * β * r ^ t) := by
      rw [abs_mul, abs_of_pos (pow_pos h0 s)]
      calc lam i₀ ^ s * |inner ℝ (Y (e i₀)) ((T ^ t) (X (e i₀))) - lam i₀ ^ t * (b * a)| ≤
            lam i₀ ^ s * ((r * lam i₀) ^ t * β * α) := mul_le_mul_of_nonneg_left (hcl t) (pow_pos h0 s).le
        _ = lam i₀ ^ L * (α * β * r ^ t) := by rw [hlamL, mul_pow]; ring
    have t2 : |lam i₀ ^ t * c i₀| ≤ lam i₀ ^ L * (α * β * r ^ s) := by
      rw [abs_mul, abs_of_pos (pow_pos h0 t)]
      calc lam i₀ ^ t * |c i₀| ≤ lam i₀ ^ t * ((r * lam i₀) ^ s * β * α) :=
            mul_le_mul_of_nonneg_left hci₀ (pow_pos h0 t).le
        _ = lam i₀ ^ L * (α * β * r ^ s) := by rw [hlamL, mul_pow]; ring
    have t3 : |w| ≤ lam i₀ ^ L * (α * β * (2 * ε)) := by
      refine hwle.trans ?_
      have : 2 * α * β * (Z - lam i₀ ^ L) ≤ 2 * α * β * (ε * lam i₀ ^ L) :=
        mul_le_mul_of_nonneg_left hZε (by positivity)
      linarith
    calc |lam i₀ ^ s * (inner ℝ (Y (e i₀)) ((T ^ t) (X (e i₀))) - lam i₀ ^ t * (b * a)) + lam i₀ ^ t * c i₀ + w| ≤
          |lam i₀ ^ s * (inner ℝ (Y (e i₀)) ((T ^ t) (X (e i₀))) - lam i₀ ^ t * (b * a))| + |lam i₀ ^ t * c i₀| +
            |w| := (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ lam i₀ ^ L * (α * β * r ^ t) + lam i₀ ^ L * (α * β * r ^ s) + lam i₀ ^ L * (α * β * (2 * ε)) := by
          linarith
      _ = lam i₀ ^ L * (α * β * ((r ^ t + r ^ s) + 2 * ε)) := by ring
  have hXb : |NX - lam i₀ ^ L * a| ≤ lam i₀ ^ L * (α * ε) := by
    refine hNXb.trans ?_
    have := mul_le_mul_of_nonneg_left hZε hα0
    linarith
  have hYb : |NY - lam i₀ ^ L * b| ≤ lam i₀ ^ L * (β * ε) := by
    refine hNYb.trans ?_
    have := mul_le_mul_of_nonneg_left hZε hβ0
    linarith
  have hZ1 : lam i₀ ^ L ≤ Z := by linarith
  have hZ2 : Z ≤ (1 + ε) * lam i₀ ^ L := by linarith
  have hρ : 0 ≤ r ^ t + r ^ s := add_nonneg (pow_nonneg hr0 t) (pow_nonneg hr0 s)
  exact connected_le hlam0 hZ1 hZ2 hε0 hε1 hρ haα hbβ hXYb hXb hYb

end block

/-! ## One box -/

/-- **`RH.OneBox.Box.purity_cube` with its period placed**: the period `n = 2^(k+1) L₀` has `n ≤ L` and
`L / (2 L₀) < 2^(k+1)`. -/
theorem purity_cube_bound {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (h : OneBox.Box Z) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u ≤ 1 / 80) (h0 : 1 - u ≤ Z (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / Z L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2)
    {L : ℕ} (hL : 2 * L₀ ≤ L) :
    ∃ k : ℕ, 2 ^ (k + 1) * L₀ ≤ L ∧ L / (2 * L₀) < 2 ^ (k + 1) ∧
      1 - 1 / 80 * (80 * u) ^ 2 ^ (k + 1) ≤ Z (2 * (2 ^ (k + 1) * L₀)) L L L / Z (2 ^ (k + 1) * L₀) L L L ^ 2 := by
  have hq : L / (2 * L₀) ≠ 0 := (Nat.div_pos hL (by omega)).ne'
  set k := Nat.log 2 (L / (2 * L₀)) with hk
  have l1 : 2 ^ k * (2 * L₀) ≤ L := (Nat.le_div_iff_mul_le (by omega)).1 (Nat.pow_log_le_self 2 hq)
  have l2 : L < 2 ^ (k + 1) * (2 * L₀) :=
    (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_pow_succ_log_self (by norm_num) _)
  refine ⟨k, by rw [pow_succ]; linarith, Nat.lt_pow_succ_log_self (by norm_num) _, ?_⟩
  have hM : 2 ≤ 2 ^ k * L₀ := hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hx0 : 0 ≤ (80 * u) ^ 2 ^ k := by positivity
  have hx1 : (80 * u) ^ 2 ^ k ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  have hw := h.whole hM (by positivity) (by linarith) (h.scales hL₀ hu0 hu h0 k)
  have e : 2 ^ (k + 1) * L₀ = 2 * (2 ^ k * L₀) := by ring
  have e' : 1 - 1 / 80 * (80 * u) ^ 2 ^ (k + 1) = 1 - 80 * (1 / 80 * (80 * u) ^ 2 ^ k) ^ 2 := by
    rw [pow_succ 2 k, pow_mul]; ring
  rw [e, e']
  refine h.between (2 * (2 ^ k * L₀)) (by omega) (by linarith) ?_ ?_ ?_ hw
  · have : 2 ^ (k + 1) * (2 * L₀) = 2 * (2 * (2 ^ k * L₀)) := by ring
    omega
  · nlinarith
  · nlinarith [sq_nonneg ((80 * u) ^ 2 ^ k)]

/-- **One box gives the spectrum at every larger side.** If `boxDefect N β L₀ ≤ u` with `0 < u < 1/80`, then at every
side `L ≥ 2L₀` the transfer operator has a Hilbert basis of eigenvectors with eigenvalues `λ_i ≥ 0`, `∑ λ_i^L` the
partition function, a top `λ_{i₀} > 0` with every other `λ_i ≤ e^{-δ} λ_{i₀}`, `δ = -log(80u)/L₀`, and thermal weight
`Z - λ_{i₀}^L ≤ (80u)^(L/(2L₀)) λ_{i₀}^L`. -/
theorem box_spectrum {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {u : ℝ} (hu0 : 0 < u) (hu : u < 1 / 80)
    (hbox : OneBox.boxDefect N β L₀ ≤ u) (L : ℕ) [NeZero L] (hL : 2 * L₀ ≤ L) :
    ∃ (ι : Type) (_ : Countable ι) (e : HilbertBasis ι ℝ (L2 (sliceHaar N L))) (lam : ι → ℝ) (i₀ : ι),
      (∀ i, 0 ≤ lam i) ∧ (∀ i, transfer N L β (e i) = lam i • e i) ∧ 0 < lam i₀ ∧
      (∀ i, i ≠ i₀ → lam i ≤ Real.exp (-(-Real.log (80 * u) / L₀)) * lam i₀) ∧
      HasSum (fun i => lam i ^ L) (wilsonPartitionFunction N L β) ∧
      wilsonPartitionFunction N L β - lam i₀ ^ L ≤ (80 * u) ^ (L / (2 * L₀)) * lam i₀ ^ L := by
  classical
  obtain ⟨k, hkL, hkdiv, hk⟩ := purity_cube_bound (OneBox.box_boxZ N hβ) hL₀ hu0.le hu.le
    (by unfold OneBox.boxDefect at hbox; linarith) hL
  set n := 2 ^ (k + 1) * L₀ with hn
  have hL₀' : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  have hn2 : 2 ≤ n := hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  obtain ⟨ι, hι, e, lam, he, hs⟩ :=
    hasSum_eigenvalues (sliceHaar N L) (K := transferKernel N L β) (transferKernel_symm β)
  have hnn : ∀ i, 0 ≤ lam i := fun i => by
    have h : 0 ≤ inner ℝ (e i) (kerOp (sliceHaar N L) (transferKernel N L β) (e i)) := transfer_nonneg N L hβ (e i)
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
    simpa using h
  have hZ : ∀ m, 2 ≤ m → HasSum (fun i => lam i ^ m) (OneBox.boxZ N β m L L L) := fun m hm => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [← OneBox.boxZ_cube N L β (j + 2)]
    exact hs j
  set r := Real.exp (-(-Real.log (80 * u) / L₀)) with hr
  have hx : r ^ n = (80 * u) ^ 2 ^ (k + 1) := by
    rw [hr, ← Real.exp_nat_mul, hn]
    push_cast
    rw [show (2 : ℝ) ^ (k + 1) * L₀ * -(-Real.log (80 * u) / L₀) = ((2 ^ (k + 1) : ℕ) : ℝ) * Real.log (80 * u) by
      push_cast; field_simp, Real.exp_nat_mul, Real.exp_log (by linarith)]
  rw [← hx] at hk
  have hx0 : 0 < r ^ n := pow_pos (Real.exp_pos _) n
  have hx1 : r ^ n ≤ 1 := by rw [hx]; exact pow_le_one₀ (by linarith) (by linarith)
  obtain ⟨i₀, h0, htop⟩ := OneBox.exists_top hnn (by omega) (hZ n hn2) (hZ (2 * n) (by omega))
    (OneBox.siteZ_pos _ β) (u := 1 / 80 * r ^ n) (by linarith) hk
  have hratio : ∀ i, i ≠ i₀ → lam i ≤ r * lam i₀ := fun i hi => by
    refine le_of_pow_le_pow_left₀ (n := n) (by omega) (mul_nonneg (Real.exp_pos _).le h0.le) ?_
    rw [mul_pow]
    refine (htop i hi).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg h0.le n))
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hZL : HasSum (fun i => lam i ^ L) (wilsonPartitionFunction N L β) := by
    rw [← OneBox.boxZ_wilson]; exact hZ L (by omega)
  refine ⟨ι, hι, e, lam, i₀, hnn, he, h0, hratio, hZL, ?_⟩
  -- the thermal weight at the period `n`
  set v := 1 / 80 * r ^ n with hv
  have hv0 : 0 < v := by positivity
  have hv1 : v ≤ 1 / 80 := by rw [hv]; nlinarith
  set a := lam i₀ ^ n with ha
  have ha0 : 0 < a := pow_pos h0 n
  have hXs : HasSum (fun i => if i = i₀ then 0 else lam i ^ n) (OneBox.boxZ N β n L L L - a) := by
    refine ((hZ n hn2).sub (hasSum_ite_eq i₀ a)).congr_fun fun i => ?_
    split_ifs with h
    · subst h; rw [ha]; ring
    · ring
  have hYs : HasSum (fun i => if i = i₀ then 0 else lam i ^ (2 * n)) (OneBox.boxZ N β (2 * n) L L L - a ^ 2) := by
    refine ((hZ (2 * n) (by omega)).sub (hasSum_ite_eq i₀ (a ^ 2))).congr_fun fun i => ?_
    split_ifs with h
    · subst h; rw [ha, ← pow_mul, mul_comm n 2]; ring
    · ring
  set Xn := OneBox.boxZ N β n L L L - a with hXn
  set Y2 := OneBox.boxZ N β (2 * n) L L L - a ^ 2 with hY2
  have hX0 : 0 ≤ Xn := hXs.nonneg fun i => by split_ifs; exacts [le_rfl, pow_nonneg (hnn i) n]
  set ρ := v / (1 - v) with hρ
  have hρ1 : ρ ≤ 1 / 79 := by rw [hρ, div_le_iff₀ (by linarith)]; linarith
  have hY : Y2 ≤ ρ * a * Xn := by
    refine hasSum_le (fun i => ?_) hYs (hXs.mul_left (ρ * a))
    split_ifs with h
    · simp
    · rw [mul_comm 2 n, pow_mul, sq]
      exact mul_le_mul_of_nonneg_right (htop i h) (pow_nonneg (hnn i) n)
  have hpos : 0 < OneBox.boxZ N β n L L L := OneBox.siteZ_pos _ β
  have hP : (1 - v) * (a + Xn) ^ 2 ≤ a ^ 2 + Y2 := by
    have h1 : a + Xn = OneBox.boxZ N β n L L L := by rw [hXn]; ring
    have h2 : a ^ 2 + Y2 = OneBox.boxZ N β (2 * n) L L L := by rw [hY2]; ring
    rw [h1, h2]
    exact (le_div_iff₀ (by positivity)).1 hk
  have h1 : (1 - v) * a ^ 2 + 2 * (1 - v) * a * Xn ≤ a ^ 2 + ρ * a * Xn := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - v) (sq_nonneg Xn)]
  have h2 : a * Xn ≤ a * (v * a) := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - 2 * v - ρ by linarith) (mul_nonneg ha0.le hX0)]
  have hXv : Xn ≤ v * a := le_of_mul_le_mul_left h2 ha0
  -- from the period `n` to the side `L`
  have hr1 : r ≤ 1 := by
    rw [hr]
    refine Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (neg_nonneg.2 (Real.log_nonpos (by linarith)
      (by linarith))) hL₀'.le))
  have hLs : HasSum (fun i => if i = i₀ then 0 else lam i ^ L) (wilsonPartitionFunction N L β - lam i₀ ^ L) := by
    refine (hZL.sub (hasSum_ite_eq i₀ (lam i₀ ^ L))).congr_fun fun i => ?_
    split_ifs with h
    · subst h; ring
    · ring
  have hLle : wilsonPartitionFunction N L β - lam i₀ ^ L ≤ lam i₀ ^ (L - n) * Xn := by
    refine hasSum_le (fun i => ?_) hLs (hXs.mul_left (lam i₀ ^ (L - n)))
    split_ifs with h
    · simp
    · have hli : lam i ≤ lam i₀ := (hratio i h).trans (mul_le_of_le_one_left h0.le hr1)
      rw [show L = n + (L - n) by omega, pow_add, Nat.add_sub_cancel_left, mul_comm (lam i₀ ^ (L - n))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hnn i) hli _) (pow_nonneg (hnn i) n)
  have hvle : v ≤ (80 * u) ^ (L / (2 * L₀)) := by
    rw [hv, hx]
    have h80 : (80 * u) ^ 2 ^ (k + 1) ≤ (80 * u) ^ (L / (2 * L₀)) :=
      pow_le_pow_of_le_one (by linarith) (by linarith) hkdiv.le
    have : 0 ≤ (80 * u) ^ 2 ^ (k + 1) := by positivity
    linarith
  calc wilsonPartitionFunction N L β - lam i₀ ^ L ≤ lam i₀ ^ (L - n) * Xn := hLle
    _ ≤ lam i₀ ^ (L - n) * (v * a) := mul_le_mul_of_nonneg_left hXv (pow_nonneg h0.le _)
    _ = v * lam i₀ ^ L := by rw [ha, show L = (L - n) + n by omega, pow_add, Nat.add_sub_cancel]; ring
    _ ≤ (80 * u) ^ (L / (2 * L₀)) * lam i₀ ^ L := mul_le_mul_of_nonneg_right hvle (pow_nonneg h0.le L)

/-! ## The torus -/

/-- A Wilson expectation is at most the sup of its integrand. -/
theorem abs_wilsonExpectation_le {N L : ℕ} [NeZero L] (β : ℝ) {F : LatticeConfig N L → ℝ} {c : ℝ}
    (hc : ∀ U, |F U| ≤ c) : |wilsonExpectation N L β F| ≤ c := by
  unfold wilsonExpectation
  have hZ := wilsonPartitionFunction_pos N L β
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  have hint : Integrable (fun U => c * Real.exp (-wilsonAction N L β U)) (latticeHaar N L) :=
    (continuous_const.mul (Real.continuous_exp.comp (wilsonAction_continuous N L β).neg)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc |∫ U, F U * Real.exp (-wilsonAction N L β U) ∂latticeHaar N L| ≤
        ∫ U, c * Real.exp (-wilsonAction N L β U) ∂latticeHaar N L := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun U => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (hc U) (Real.exp_pos _).le
    _ = c * wilsonPartitionFunction N L β := by rw [integral_const_mul]; rfl

theorem abs_sliceObs_le {N L : ℕ} [NeZero L] (A : C(SliceConfig N L, ℝ)) (s : ZMod L) (U : LatticeConfig N L) :
    |sliceObs A s U| ≤ ‖A‖ := by
  rw [← Real.norm_eq_abs]; exact A.norm_coe_le_norm _

/-- **Torus clustering from one small box.** If `β ≥ 0` and `SmallBox N β`, there are `δ > 0`, `C`, `L₁` and `ε_L → 0`
such that at every side `L ≥ L₁`, for all continuous functions `A`, `B` of the spatial links of a slice and every
`0 ≤ t ≤ L`, `|⟨A(U_0) B(U_t)⟩ - ⟨A(U_0)⟩ ⟨B(U_0)⟩| ≤ C ‖A‖ ‖B‖ (e^{-δ t} + e^{-δ (L - t)} + ε_L)` in the Wilson
expectation on `(ℤ/L)⁴`. -/
theorem torus_cluster {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (h : OneBox.SmallBox N β) :
    ∃ δ > 0, ∃ C : ℝ, ∃ L₁ : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (L : ℕ) [NeZero L], L₁ ≤ L → ∀ (A B : C(SliceConfig N L, ℝ)) (t : ℕ), t ≤ L →
        |wilsonExpectation N L β (fun U => sliceObs A 0 U * sliceObs B t U)
            - wilsonExpectation N L β (sliceObs A 0) * wilsonExpectation N L β (sliceObs B 0)|
          ≤ C * ‖A‖ * ‖B‖ * (Real.exp (-δ * t) + Real.exp (-δ * (L - t)) + ε L) := by
  obtain ⟨L₀, hL₀, hbox⟩ := h
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt hbox (by norm_num : (0 : ℝ) < 1 / 80))
  have hu0 : 0 < u := (le_max_right _ _).trans_lt hu1
  have hbu : OneBox.boxDefect N β L₀ ≤ u := (le_max_left _ _).trans hu1.le
  have hL₀' : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  set δ := -Real.log (80 * u) / L₀ with hδ
  have hδ0 : 0 < δ := div_pos (neg_pos.2 (Real.log_neg (by linarith) (by linarith))) hL₀'
  refine ⟨δ, hδ0, 8, 2 * L₀, fun L => (80 * u) ^ (L / (2 * L₀)), ?_, fun L _ hL A B t htL => ?_⟩
  · exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp
      (Nat.tendsto_div_const_atTop (by omega))
  set ε := (80 * u) ^ (L / (2 * L₀)) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hα0 : 0 ≤ ‖A‖ := norm_nonneg A
  have hβ0 : 0 ≤ ‖B‖ := norm_nonneg B
  have hE0 : 0 ≤ Real.exp (-δ * t) := (Real.exp_pos _).le
  have hE1 : 0 ≤ Real.exp (-δ * (L - t)) := (Real.exp_pos _).le
  -- the two ends `t = 0`, `t = L`
  have hend : (Real.exp (-δ * t) = 1 ∨ Real.exp (-δ * (L - t)) = 1) →
      |wilsonExpectation N L β (fun U => sliceObs A 0 U * sliceObs B t U)
          - wilsonExpectation N L β (sliceObs A 0) * wilsonExpectation N L β (sliceObs B 0)|
        ≤ 8 * ‖A‖ * ‖B‖ * (Real.exp (-δ * t) + Real.exp (-δ * (L - t)) + ε) := fun hone => by
    have h1 := abs_wilsonExpectation_le β (F := fun U => sliceObs A 0 U * sliceObs B t U) (c := ‖A‖ * ‖B‖)
      fun U => by rw [abs_mul]; exact mul_le_mul (abs_sliceObs_le A 0 U) (abs_sliceObs_le B _ U) (abs_nonneg _) hα0
    have h2 := abs_wilsonExpectation_le β (F := sliceObs A 0) (c := ‖A‖) fun U => abs_sliceObs_le A 0 U
    have h3 := abs_wilsonExpectation_le β (F := sliceObs B 0) (c := ‖B‖) fun U => abs_sliceObs_le B 0 U
    have h4 : |wilsonExpectation N L β (sliceObs A 0) * wilsonExpectation N L β (sliceObs B 0)| ≤ ‖A‖ * ‖B‖ := by
      rw [abs_mul]; exact mul_le_mul h2 h3 (abs_nonneg _) hα0
    have h5 : 1 ≤ Real.exp (-δ * t) + Real.exp (-δ * (L - t)) + ε := by
      rcases hone with h | h <;> linarith
    calc _ ≤ |wilsonExpectation N L β (fun U => sliceObs A 0 U * sliceObs B t U)| +
          |wilsonExpectation N L β (sliceObs A 0) * wilsonExpectation N L β (sliceObs B 0)| := abs_sub _ _
      _ ≤ 8 * ‖A‖ * ‖B‖ * 1 := by nlinarith [mul_nonneg hα0 hβ0]
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
  rcases Nat.eq_zero_or_pos t with ht | ht0
  · exact hend (Or.inl (by rw [ht]; simp))
  rcases htL.lt_or_eq with htL' | htL'
  swap
  · exact hend (Or.inr (by rw [htL']; simp))
  -- `0 < t < L`
  obtain ⟨ι, hι, e, lam, i₀, hnn, he, h0, hle, hZ, hth⟩ := box_spectrum hβ hL₀ hu0 hu2 hbu L hL
  have hXY := hasSum_slicePair_eigen N L β e lam he A B ht0 htL'
  have hNX := hasSum_slicePair_eigen N L β e lam he A 1 one_pos (by omega)
  have hNY := hasSum_slicePair_eigen N L β e lam he B 1 one_pos (by omega)
  rw [mulOp_one] at hNX hNY
  simp only [ContinuousLinearMap.id_apply] at hNX hNY
  have hc := spectral_cluster e (transfer_symm N L β) hnn he h0 (Real.exp_pos _).le hle ht0 htL' hZ hε0 hε1
    hth (X := mulOp (sliceHaar N L) A) (Y := mulOp (sliceHaar N L) B)
    (fun x y => mulOp_symm _ A x y) (fun x y => mulOp_symm _ B x y) hα0 hβ0 (norm_mulOp_le _ A) (norm_mulOp_le _ B)
    hXY hNX hNY
  have hone : ∀ C : C(SliceConfig N L, ℝ), (∫ U, sliceObs C 0 U * sliceObs 1 ((1 : ℕ) : ZMod L) U *
      Real.exp (-wilsonAction N L β U) ∂latticeHaar N L) / wilsonPartitionFunction N L β =
      wilsonExpectation N L β (sliceObs C 0) := fun C => by
    unfold wilsonExpectation
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp [sliceObs]
  rw [hone A, hone B] at hc
  have hrt : Real.exp (-(-Real.log (80 * u) / L₀)) ^ t = Real.exp (-δ * t) := by
    rw [← Real.exp_nat_mul, hδ]; ring_nf
  have hrs : Real.exp (-(-Real.log (80 * u) / L₀)) ^ (L - t) = Real.exp (-δ * (L - t)) := by
    rw [← Real.exp_nat_mul, hδ, Nat.cast_sub htL]; ring_nf
  rw [hrt, hrs] at hc
  exact hc

end RH.TransferCluster
