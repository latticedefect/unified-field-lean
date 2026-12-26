import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.PreTrace
import Vendor.Whole.Dec26.QUE.HeckeSpheres

/-!
# Quantum unique ergodicity, third piece: the pretrace formula twisted by Hecke operators, and the amplified inequality

Tom 2026-12-26: "Build it", "Twist pretrace_point by Hecke operators, aim at the ball bound; lift and classification left out".

The tree's `exists_vec` (`ClassicalLimit/PreTrace.lean`) makes, for a point-pair profile `k` vanishing from `R` on and any point `a`
of `ℍ`, a vector `v_a` of `L²(tile)` equal to the folded kernel `fo (k (u(a, ·)))`, whose coefficient on the wave `ψ_j` is
`conj (h(s_j) ψ_j(a))`, `h = hsel k` the Selberg transform. The Hecke twist needs nothing more than Parseval and the Hecke relations:

* **`hasSum_kvec`**, the pretrace formula off the diagonal, with weight `|h|²`: `⟨v_a, v_c⟩ = Σ_j |h(s_j)|² ψ_j(a) conj ψ_j(c)`, for
  every `a, c ∈ ℍ`; **`inner_kvec_eq`**: geometrically it is `∫_tile fo(k_c) conj fo(k_a)`.
* **`twisted_pretrace`**: summing `a` over the sublattices of index `pᵐ` of `⟨1, z⟩` (`allCovers`, `ptH`) and taking `c = z`,
  `Σ_j |h(s_j)|² U_{m+1}(λ_j(p), p) |ψ_j(z)|² = Σ_x ⟨v_{x z}, v_z⟩`: the pretrace formula twisted by the Hecke operator `T_{pᵐ}`
  (`U` the Lucas sequence, `T_{pᵐ}` the eigenvalue from `RH.GravityLaw.HoleLattice.wave_coverSum`).
* **The amplifier**: for a finite set `D` of prime powers `(p, m)` with coefficients `x`, the vector `A = Σ_d x_d Σ_{x} v_{x z}` has
  coefficients `conj (h(s_j) ψ_j(z)) · α_j`, `α_j = Σ_d x_d conj U_{m+1}(λ_j(p), p)` (`inner_ampVec`), so **`hasSum_amp`**:
  `‖A‖² = Σ_j |h(s_j)|² |ψ_j(z)|² |α_j|²`, and **`amplified`**: for every wave `j`,
  `|h(s_j)|² |α_j|² |ψ_j(z)|² ≤ ‖A‖²`: the Iwaniec–Sarnak inequality, the engine of the Bourgain–Lindenstrauss bound.
* **`norm_ampVec_sq`**: `‖A‖²` is the double sum `Σ_{d, d'} conj(x_d) x_{d'} Σ_{x, x'} ⟨v_{x z}, v_{x' z}⟩` over pairs of Hecke points;
  **`inner_kvec_eq_zero`**: a term vanishes unless some element of the reflection group brings one point within `2 rad R` of the
  other (a **Hecke return**); **`amplified_returns`**: `|h(s_j)|² |α_j|² |ψ_j(z)|² ≤ Σ_{d, d'} |x_d| |x_{d'}| Σ_{returning pairs} ‖v‖ ‖v‖`.

What the ball bound still needs, not here: a profile `k_T` with `|h(s_j)| ≥ 1` for `|Im s_j − T| ≤ 1` and the size of `‖v_a‖` for it (the
local Weyl law), the count of Hecke returns near a point (integer matrices of determinant `pᵃ qᵇ` near its stabiliser), and the amplifier
lower bound from `hecke_dichotomy`. Standard axioms.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QUE

open scoped ComplexConjugate
open UpperHalfPlane MeasureTheory Finset RH.BilliardBound RH.GravityLaw.ClassicalLimit RH.GravityLaw.WaveBasis
  RH.GravityLaw.HoleLattice RH.LucasDiophantine

variable {b : HilbertBasis ℕ ℂ H} {ψ : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {lam : ℕ → ℕ → ℂ} {k : ℝ → ℝ} {R : ℝ}

/-! ## The kernel vectors and the pretrace formula off the diagonal -/

theorem inner_self_real (v : H) : inner ℂ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]; rfl

/-- The folded kernel centred at `a`, as a vector of `L²(tile)`. -/
def kvec (hb : IsWaveBasis b ψ s lam) (hk : Prf k R) (a : ℍ) : H := (exists_vec hb hk a).choose

theorem kvec_ae (hb : IsWaveBasis b ψ s lam) (hk : Prf k R) (a : ℍ) :
    (kvec hb hk a : ℍ → ℂ) =ᵐ[volume.restrict tile] fo (fun w => (k (uu a w) : ℂ)) :=
  (exists_vec hb hk a).choose_spec.1

theorem inner_kvec (hb : IsWaveBasis b ψ s lam) (hk : Prf k R) (a : ℍ) (j : ℕ) :
    inner ℂ (b j) (kvec hb hk a) = conj (hsel k (s j) * ψ j a) :=
  (exists_vec hb hk a).choose_spec.2 j

/-- **The pretrace formula off the diagonal**: `⟨v_a, v_c⟩ = Σ_j |h(s_j)|² ψ_j(a) conj ψ_j(c)`. -/
theorem hasSum_kvec (hb : IsWaveBasis b ψ s lam) (hk : Prf k R) (a c : ℍ) :
    HasSum (fun j => ((‖hsel k (s j)‖ ^ 2 : ℝ) : ℂ) * ψ j a * conj (ψ j c)) (inner ℂ (kvec hb hk a) (kvec hb hk c)) := by
  convert b.hasSum_inner_mul_inner (kvec hb hk a) (kvec hb hk c) using 1
  funext j
  rw [← inner_conj_symm (kvec hb hk a) (b j), inner_kvec, inner_kvec, Complex.conj_conj, map_mul]
  have : ((‖hsel k (s j)‖ ^ 2 : ℝ) : ℂ) = hsel k (s j) * conj (hsel k (s j)) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [this]; ring

/-- The same, geometrically: `⟨v_a, v_c⟩ = ∫_tile fo(k_c) conj fo(k_a)`. -/
theorem inner_kvec_eq (hb : IsWaveBasis b ψ s lam) (hk : Prf k R) (a c : ℍ) :
    inner ℂ (kvec hb hk a) (kvec hb hk c) =
      ∫ w in tile, fo (fun w => (k (uu c w) : ℂ)) w * conj (fo (fun w => (k (uu a w) : ℂ)) w) :=
  inner_eq _ _ (kvec_ae hb hk a) (kvec_ae hb hk c)

/-- **Locality**: `⟨v_a, v_c⟩ = 0` unless some element of the reflection group brings `a` within `2 rad R` of `c`. -/
theorem inner_kvec_eq_zero (hb : IsWaveBasis b ψ s lam) (hk : Prf k R) (a c : ℍ)
    (hfar : ∀ g : RH.BilliardBound.W, 2 * rad R < dist (g • a) c) : inner ℂ (kvec hb hk a) (kvec hb hk c) = 0 := by
  rw [inner_kvec_eq]
  refine integral_eq_zero_of_ae (ae_of_all _ fun w => ?_)
  show fo (fun w => (k (uu c w) : ℂ)) w * conj (fo (fun w => (k (uu a w) : ℂ)) w) = 0
  by_contra hne
  have hc : fo (fun w => (k (uu c w) : ℂ)) w ≠ 0 := left_ne_zero_of_mul hne
  have ha : fo (fun w => (k (uu a w) : ℂ)) w ≠ 0 := fun h0 => hne (by rw [h0, map_zero, mul_zero])
  -- a nonzero folded kernel has a nonzero term
  have term : ∀ e : ℍ, fo (fun w => (k (uu e w) : ℂ)) w ≠ 0 → ∃ g : RH.BilliardBound.W, dist (g • w) e ≤ rad R := by
    intro e he
    by_contra hall
    push Not at hall
    apply he
    rw [fo]
    refine (tsum_congr fun g => ?_).trans tsum_zero
    rw [hk.zero_of_dist (by rw [dist_comm]; exact hall g)]; simp
  obtain ⟨g, hg⟩ := term a ha
  obtain ⟨g', hg'⟩ := term c hc
  have key : dist ((g' * g⁻¹) • a) c ≤ 2 * rad R := by
    calc dist ((g' * g⁻¹) • a) c ≤ dist ((g' * g⁻¹) • a) (g' • w) + dist (g' • w) c := dist_triangle _ _ _
      _ = dist a (g • w) + dist (g' • w) c := by
          congr 1
          rw [show g' • w = (g' * g⁻¹) • (g • w) by rw [smul_smul, mul_assoc, inv_mul_cancel, mul_one], dist_smul]
      _ ≤ rad R + rad R := by rw [dist_comm a]; exact add_le_add hg hg'
      _ = 2 * rad R := by ring
  exact absurd key (not_le.mpr (hfar _))

/-! ## The Hecke points of `z` in `ℍ` -/

theorem pt_im_pos {p : ℕ} (hp : 0 < p) (m : ℕ) (x : Σ _ : ℕ, ℕ) (z : ℍ) : 0 < (pt p m x (z : ℂ)).im := by
  have e : pt p m x (z : ℂ) = (((p : ℝ) ^ (m - x.1) : ℝ) * (z : ℂ) + ((x.2 : ℝ) : ℂ)) / (((p : ℝ) ^ x.1 : ℝ) : ℂ) := by
    simp [pt]
  rw [e, Complex.div_ofReal_im, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
  have := z.im_pos
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  positivity

/-- The Hecke point `(p^{m−i} z + b)/pⁱ` of `z`, in `ℍ`. -/
def ptH (p m : ℕ) (x : Σ _ : ℕ, ℕ) (z : ℍ) : ℍ := if h : 0 < p then ⟨pt p m x z, pt_im_pos h m x z⟩ else z

theorem coe_ptH {p : ℕ} (hp : 0 < p) (m : ℕ) (x : Σ _ : ℕ, ℕ) (z : ℍ) : (ptH p m x z : ℂ) = pt p m x z := by
  simp [ptH, hp]

/-- The sum of the kernel vectors over the sublattices of index `pᵐ`: the Hecke operator `T_{pᵐ}` applied to `v`. -/
def coverVec (hb : IsWaveBasis b ψ s lam) (hk : Prf k R) (p m : ℕ) (z : ℍ) : H :=
  ∑ x ∈ allCovers p m, kvec hb hk (ptH p m x z)

theorem inner_coverVec (hb : IsWaveBasis b ψ s lam) (hk : Prf k R) {p : ℕ} (hp : p.Prime) (m : ℕ) (z : ℍ) (j : ℕ) :
    inner ℂ (b j) (coverVec hb hk p m z) = conj (hsel k (s j) * ψ j z) * conj (lucasU (lam j p) (p : ℂ) (m + 1)) := by
  rw [coverVec, inner_sum]
  simp_rw [inner_kvec]
  rw [← map_sum, ← mul_sum, ← map_mul]
  congr 1
  have hc := wave_coverSum (hb j).wave hp m (z : ℂ) z.im_pos
  rw [coverSum_eq] at hc
  have : ∑ x ∈ allCovers p m, ψ j (ptH p m x z) = ∑ x ∈ allCovers p m, ψ j (pt p m x z) :=
    sum_congr rfl fun x _ => by rw [coe_ptH hp.pos]
  rw [this, hc]; ring

/-- **The pretrace formula twisted by `T_{pᵐ}`**: `Σ_j |h(s_j)|² U_{m+1}(λ_j(p), p) |ψ_j(z)|² = Σ_x ⟨v_{x z}, v_z⟩`. -/
theorem twisted_pretrace (hb : IsWaveBasis b ψ s lam) (hk : Prf k R) {p : ℕ} (hp : p.Prime) (m : ℕ) (z : ℍ) :
    HasSum (fun j => ((‖hsel k (s j)‖ ^ 2 : ℝ) : ℂ) * lucasU (lam j p) (p : ℂ) (m + 1) * ((‖ψ j z‖ ^ 2 : ℝ) : ℂ))
      (∑ x ∈ allCovers p m, inner ℂ (kvec hb hk (ptH p m x z)) (kvec hb hk z)) := by
  have hs := hasSum_sum fun x (_ : x ∈ allCovers p m) => hasSum_kvec hb hk (ptH p m x z) z
  convert hs using 1
  funext j
  have hc := wave_coverSum (hb j).wave hp m (z : ℂ) z.im_pos
  rw [coverSum_eq] at hc
  have e : ∑ x ∈ allCovers p m, ψ j (ptH p m x z) = lucasU (lam j p) (p : ℂ) (m + 1) * ψ j z := by
    rw [← hc]; exact sum_congr rfl fun x _ => by rw [coe_ptH hp.pos]
  rw [← sum_mul, ← mul_sum, e]
  have : ((‖ψ j z‖ ^ 2 : ℝ) : ℂ) = ψ j z * conj (ψ j z) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [this]; ring

/-! ## The amplifier -/

/-- The amplifier: `A = Σ_{(p, m) ∈ D} x_{(p, m)} T_{pᵐ} v_z`. -/
def ampVec (hb : IsWaveBasis b ψ s lam) (hk : Prf k R) (D : Finset (ℕ × ℕ)) (x : ℕ × ℕ → ℂ) (z : ℍ) : H :=
  ∑ d ∈ D, x d • coverVec hb hk d.1 d.2 z

/-- The amplifier's value on the wave `j`: `α_j = Σ_{(p, m)} x_{(p, m)} conj U_{m+1}(λ_j(p), p)`. -/
def ampVal (lam : ℕ → ℕ → ℂ) (D : Finset (ℕ × ℕ)) (x : ℕ × ℕ → ℂ) (j : ℕ) : ℂ :=
  ∑ d ∈ D, x d * conj (lucasU (lam j d.1) (d.1 : ℂ) (d.2 + 1))

theorem inner_ampVec (hb : IsWaveBasis b ψ s lam) (hk : Prf k R) {D : Finset (ℕ × ℕ)} (hD : ∀ d ∈ D, d.1.Prime)
    (x : ℕ × ℕ → ℂ) (z : ℍ) (j : ℕ) :
    inner ℂ (b j) (ampVec hb hk D x z) = conj (hsel k (s j) * ψ j z) * ampVal lam D x j := by
  rw [ampVec, inner_sum, ampVal, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [inner_smul_right, inner_coverVec hb hk (hD d hd)]; ring

/-- **Parseval for the amplifier**: `‖A‖² = Σ_j |h(s_j)|² |ψ_j(z)|² |α_j|²`. -/
theorem hasSum_amp (hb : IsWaveBasis b ψ s lam) (hk : Prf k R) {D : Finset (ℕ × ℕ)} (hD : ∀ d ∈ D, d.1.Prime)
    (x : ℕ × ℕ → ℂ) (z : ℍ) :
    HasSum (fun j => ‖hsel k (s j)‖ ^ 2 * ‖ψ j z‖ ^ 2 * ‖ampVal lam D x j‖ ^ 2) (‖ampVec hb hk D x z‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner (ampVec hb hk D x z) (ampVec hb hk D x z)
  rw [inner_self_real] at h
  have e : ∀ j, inner ℂ (ampVec hb hk D x z) (b j) * inner ℂ (b j) (ampVec hb hk D x z) =
      ((‖hsel k (s j)‖ ^ 2 * ‖ψ j z‖ ^ 2 * ‖ampVal lam D x j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [← inner_conj_symm (ampVec hb hk D x z) (b j), Complex.conj_mul', inner_ampVec hb hk hD, norm_mul,
      RCLike.norm_conj, norm_mul]
    push_cast; ring
  simp_rw [e] at h
  exact Complex.hasSum_ofReal.mp h

/-- **The amplified inequality** (Iwaniec–Sarnak): `|h(s_j)|² |α_j|² |ψ_j(z)|² ≤ ‖A‖²` for every wave `j`. -/
theorem amplified (hb : IsWaveBasis b ψ s lam) (hk : Prf k R) {D : Finset (ℕ × ℕ)} (hD : ∀ d ∈ D, d.1.Prime)
    (x : ℕ × ℕ → ℂ) (z : ℍ) (j : ℕ) :
    ‖hsel k (s j)‖ ^ 2 * ‖ampVal lam D x j‖ ^ 2 * ‖ψ j z‖ ^ 2 ≤ ‖ampVec hb hk D x z‖ ^ 2 := by
  have h := le_hasSum (hasSum_amp hb hk hD x z) j fun i _ => by positivity
  linarith [h]

/-- `‖A‖²` as the double sum over pairs of Hecke points. -/
theorem norm_ampVec_sq (hb : IsWaveBasis b ψ s lam) (hk : Prf k R) (D : Finset (ℕ × ℕ)) (x : ℕ × ℕ → ℂ) (z : ℍ) :
    ((‖ampVec hb hk D x z‖ ^ 2 : ℝ) : ℂ) = ∑ d ∈ D, ∑ d' ∈ D, conj (x d) * x d' *
      ∑ y ∈ allCovers d.1 d.2, ∑ y' ∈ allCovers d'.1 d'.2,
        inner ℂ (kvec hb hk (ptH d.1 d.2 y z)) (kvec hb hk (ptH d'.1 d'.2 y' z)) := by
  rw [← inner_self_real, ampVec, sum_inner]
  refine sum_congr rfl fun d _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun d' _ => ?_
  rw [inner_smul_left, inner_smul_right, coverVec, coverVec, sum_inner]
  simp_rw [inner_sum]
  ring

/-- Two Hecke points of `z` **return** when some element of the reflection group brings one within `2 rad R` of the other. -/
def Returns (R : ℝ) (a c : ℍ) : Prop := ∃ g : RH.BilliardBound.W, dist (g • a) c ≤ 2 * rad R

open Classical in
/-- **The amplified inequality, supported on Hecke returns**: only the pairs of Hecke points of `z` that return contribute. -/
theorem amplified_returns (hb : IsWaveBasis b ψ s lam) (hk : Prf k R) {D : Finset (ℕ × ℕ)} (hD : ∀ d ∈ D, d.1.Prime)
    (x : ℕ × ℕ → ℂ) (z : ℍ) (j : ℕ) :
    ‖hsel k (s j)‖ ^ 2 * ‖ampVal lam D x j‖ ^ 2 * ‖ψ j z‖ ^ 2 ≤
      ∑ d ∈ D, ∑ d' ∈ D, ‖x d‖ * ‖x d'‖ * ∑ y ∈ allCovers d.1 d.2, ∑ y' ∈ allCovers d'.1 d'.2,
        if Returns R (ptH d.1 d.2 y z) (ptH d'.1 d'.2 y' z) then
          ‖kvec hb hk (ptH d.1 d.2 y z)‖ * ‖kvec hb hk (ptH d'.1 d'.2 y' z)‖ else 0 := by
  refine (amplified hb hk hD x z j).trans ?_
  have e := norm_ampVec_sq hb hk D x z
  have h1 : ‖ampVec hb hk D x z‖ ^ 2 = ‖((‖ampVec hb hk D x z‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [h1, e]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => (norm_sum_le _ _).trans (sum_le_sum fun d' _ => ?_))
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun y _ => (norm_sum_le _ _).trans
    (sum_le_sum fun y' _ => ?_))) (by positivity)
  split_ifs with hr
  · exact norm_inner_le_norm _ _
  · rw [inner_kvec_eq_zero hb hk _ _ fun g => by
      by_contra hle; exact hr ⟨g, not_lt.mp hle⟩]
    simp

/-! ## The Bourgain–Lindenstrauss amplifier -/

/-- **At every prime `T_p` or `T_{p²}` is large** (the content of `hecke_dichotomy`, on the Lucas numbers):
`p/4 ≤ |U₂(λ, p)|²` or `p/4 ≤ |U₃(λ, p)|²`, `U₂ = λ`, `U₃ = λ² − p`. -/
theorem lucas_dichotomy (l : ℂ) {q : ℝ} (hq : 1 ≤ q) :
    q / 4 ≤ ‖lucasU l (q : ℂ) 2‖ ^ 2 ∨ q / 4 ≤ ‖lucasU l (q : ℂ) 3‖ ^ 2 := by
  have h2 : lucasU l (q : ℂ) 2 = l := by simp [lucasU]
  have h3 : lucasU l (q : ℂ) 3 = l ^ 2 - q := by simp [lucasU]; ring
  rw [h2, h3]
  by_cases h : q / 4 ≤ ‖l‖ ^ 2
  · exact Or.inl h
  · right
    push Not at h
    have hn : q - ‖l‖ ^ 2 ≤ ‖l ^ 2 - (q : ℂ)‖ := by
      have := norm_sub_norm_le (q : ℂ) (l ^ 2)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), norm_pow, norm_sub_rev] at this
      exact this
    have h0 : 0 ≤ q - ‖l‖ ^ 2 := by linarith
    nlinarith [pow_le_pow_left₀ h0 hn 2]

open Classical in
/-- The amplifier of Bourgain and Lindenstrauss, tuned to the eigenvalues `l`: at each prime of `P`, `T_p` with coefficient
`U₂ = λ_p` where `λ_p` is large, `T_{p²}` with coefficient `U₃` otherwise. -/
def blCoeff (l : ℕ → ℂ) (P : Finset ℕ) : ℕ × ℕ → ℂ := fun d =>
  if d.1 ∈ P ∧ d.2 = 1 ∧ (d.1 : ℝ) / 4 ≤ ‖lucasU (l d.1) (d.1 : ℂ) 2‖ ^ 2 then lucasU (l d.1) (d.1 : ℂ) 2
  else if d.1 ∈ P ∧ d.2 = 2 ∧ ¬ (d.1 : ℝ) / 4 ≤ ‖lucasU (l d.1) (d.1 : ℂ) 2‖ ^ 2 then lucasU (l d.1) (d.1 : ℂ) 3 else 0

/-- On the wave it is tuned to, the amplifier is `Σ_{p ∈ P} |U₂|²` or `|U₃|²` prime by prime, at least `Σ_{p ∈ P} p/4`. -/
theorem blAmp_lower (lam : ℕ → ℕ → ℂ) (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) (j : ℕ) :
    ∑ p ∈ P, (p : ℝ) / 4 ≤ ‖ampVal lam (P ×ˢ {1, 2}) (blCoeff (lam j) P) j‖ := by
  classical
  set r : ℕ → ℝ := fun p => if (p : ℝ) / 4 ≤ ‖lucasU (lam j p) (p : ℂ) 2‖ ^ 2 then ‖lucasU (lam j p) (p : ℂ) 2‖ ^ 2
    else ‖lucasU (lam j p) (p : ℂ) 3‖ ^ 2 with hr
  have key : ∀ p ∈ P, blCoeff (lam j) P (p, 1) * (starRingEnd ℂ) (lucasU (lam j p) (p : ℂ) (1 + 1)) +
      blCoeff (lam j) P (p, 2) * (starRingEnd ℂ) (lucasU (lam j p) (p : ℂ) (2 + 1)) = ((r p : ℝ) : ℂ) := by
    intro p hp
    rw [show (1 + 1 : ℕ) = 2 from rfl, show (2 + 1 : ℕ) = 3 from rfl]
    by_cases hg : (p : ℝ) / 4 ≤ ‖lucasU (lam j p) (p : ℂ) 2‖ ^ 2
    · have hg' : (p : ℝ) / 4 ≤ ‖lam j p‖ ^ 2 := by simpa using hg
      have h1 : blCoeff (lam j) P (p, 1) = lucasU (lam j p) (p : ℂ) 2 := by simp [blCoeff, hp, hg']
      have h2 : blCoeff (lam j) P (p, 2) = 0 := by simp [blCoeff, hp, hg']
      simp only [h1, h2, hr, hg, if_true, zero_mul, add_zero]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · have hg' : ¬ (p : ℝ) / 4 ≤ ‖lam j p‖ ^ 2 := by simpa using hg
      have h1 : blCoeff (lam j) P (p, 1) = 0 := by simp [blCoeff, hp, hg']
      have h2 : blCoeff (lam j) P (p, 2) = lucasU (lam j p) (p : ℂ) 3 := by simp [blCoeff, hp, hg']
      simp only [h1, h2, hr, hg, if_false, zero_mul, zero_add]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hval : ampVal lam (P ×ˢ {1, 2}) (blCoeff (lam j) P) j = ((∑ p ∈ P, r p : ℝ) : ℂ) := by
    rw [ampVal, sum_product]
    push_cast
    refine sum_congr rfl fun p hp => ?_
    rw [sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
    exact key p hp
  have hr0 : ∀ p ∈ P, (p : ℝ) / 4 ≤ r p := fun p hp => by
    rw [hr]; dsimp only
    split_ifs with hg
    · exact hg
    · exact (lucas_dichotomy (lam j p) (by exact_mod_cast hP p hp)).resolve_left hg
  rw [hval, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans (sum_le_sum hr0) (le_abs_self _)

/-- **The amplified inequality with the Bourgain–Lindenstrauss amplifier**: for every wave `j` and every set of primes `P`,
`|h(s_j)|² (Σ_{p ∈ P} p/4)² |ψ_j(z)|² ≤ ‖A‖²`, the amplifier tuned to `j`. -/
theorem amplified_BL (hb : IsWaveBasis b ψ s lam) (hk : Prf k R) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (z : ℍ) (j : ℕ) :
    ‖hsel k (s j)‖ ^ 2 * (∑ p ∈ P, (p : ℝ) / 4) ^ 2 * ‖ψ j z‖ ^ 2 ≤
      ‖ampVec hb hk (P ×ˢ {1, 2}) (blCoeff (lam j) P) z‖ ^ 2 := by
  have hD : ∀ d ∈ P ×ˢ ({1, 2} : Finset ℕ), d.1.Prime := fun d hd => hP d.1 (mem_product.mp hd).1
  have h := amplified hb hk hD (blCoeff (lam j) P) z j
  have hl := blAmp_lower lam P (fun p hp => (hP p hp).one_lt.le) j
  have h0 : 0 ≤ ∑ p ∈ P, (p : ℝ) / 4 := sum_nonneg fun p _ => by positivity
  have hsq := pow_le_pow_left₀ h0 hl 2
  calc ‖hsel k (s j)‖ ^ 2 * (∑ p ∈ P, (p : ℝ) / 4) ^ 2 * ‖ψ j z‖ ^ 2
      ≤ ‖hsel k (s j)‖ ^ 2 * ‖ampVal lam (P ×ˢ {1, 2}) (blCoeff (lam j) P) j‖ ^ 2 * ‖ψ j z‖ ^ 2 := by
        gcongr
    _ ≤ _ := h

end RH.QUE
