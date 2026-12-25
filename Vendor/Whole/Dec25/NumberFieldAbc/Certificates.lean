import Vendor.Whole.Dec25.NumberFieldAbc.FormR
import OAI.NumberTheory.ABC.Rational.Residual
import OAI.NumberTheory.ABC.Rational.Agreement
import OAI.NumberTheory.ABC.Rational.ResidualBounds
import OAI.NumberTheory.ABC.Count.PullBounds
import OAI.NumberTheory.ABC.Witt.Expand
import OAI.NumberTheory.ABC.Rational.Split
import OAI.NumberTheory.ABC.Vanishing.Stability
import OAI.NumberTheory.ABC.Effective.Line.Nonvanishing
import Mathlib.RingTheory.WittVector.Compare

/-!
# Polynomial certificates for forms over a ring

OpenAI's certificates (`Effective/Rational/Certificates.lean`, `certificates`) are proved for integer forms at integer
points: the auxiliary polynomial from `Line.nonvanishing`, the three residuals (`residual_of_stability`), and coefficient
pairing (`splitLemma`). Here they are carried to forms over any commutative ring `R` (for us `R = 𝓞 F`), at every prime
`p` with a ring hom `ψ : R →+* W p s (ZMod p)` (`W p s (ZMod p) ≅ ZMod (p ^ s)`) under which the entries at the labels
stay nonzero modulo `p`.

* `residualW`: OpenAI's `residual_of_stability` with the sum relation assumed only in `W p s (ZMod p)`, that is modulo
  `p ^ s` (OpenAI's proof uses the relation only after casting; `lowIncW` is its `low_inc`).
* `HasCert.diagonal`: a certificate survives scaling the rows of all probes by nonzero constants.
* `certificatesR`: certificates at every label for the probes of a form over `R`, reduced by `W.base ∘ ψ`. At the prime
  `p` the integer shadow (`FormR.shadow`) has the same degree data and reduces to the same probes; OpenAI's
  `Line.nonvanishing`, `residualW` and `splitLemma` apply to it.
-/

set_option autoImplicit false

noncomputable section

open MvPolynomial Filter
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Vanishing OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Rational.Representatives
open OAI.NumberTheory.Transcendence.PolyAction

namespace RH.NumberFieldAbc

/-! ## Residuals with the relation modulo `p ^ s` -/

/-- OpenAI's `low_inc`, with the relation in `W p s (ZMod p)`. -/
theorem lowIncW {p s : ℕ} [Fact p.Prime] {σ : Type} {E : ℕ} (F : Form σ E) (ℓ : Fin 3) (z : σ → ℤ)
    (h : ((eval z (F.a 0) : ℤ) : W p s (ZMod p)) + ((eval z (F.a 1) : ℤ) : W p s (ZMod p)) =
      ((eval z (F.a 2) : ℤ) : W p s (ZMod p))) :
    WLow (wt p) 1 (W.map (shift (p := p) (fun i => (z i : W p s (ZMod p))))
      (digitW p s (discrepancy F.a ℓ))) := by
  have hd : ((eval z (discrepancy F.a ℓ) : ℤ) : W p s (ZMod p)) = 0 := by
    unfold discrepancy
    split
    · rw [map_sub, map_add, Int.cast_sub, Int.cast_add, h, sub_self]
    · rw [map_zero, Int.cast_zero]
  rw [digitW, RingHom.comp_apply]
  apply WLow.expandW_shift
  have := ringHom_eval (Int.castRingHom (W p s (ZMod p))) z (discrepancy F.a ℓ)
  rw [eq_intCast, hd] at this
  exact this.symm

/-- OpenAI's `residual_of_stability`, with the sum relation at the labels assumed modulo `p ^ s`. -/
theorem residualW (stability : StabilityLemma) {p s : ℕ} [Fact p.Prime] [NeZero s] {ε ρ : ℝ}
    (h : (s : ℝ) * ρ ≤ ε / 2) {σ ι : Type} {E T : ℕ} (F : Form σ E) (hp : E < p)
    {z : ι → σ → ℤ} {iStar : ι}
    (hz : ∀ i, ((eval (z i) (F.a 0) : ℤ) : W p s (ZMod p)) +
      ((eval (z i) (F.a 1) : ℤ) : W p s (ZMod p)) = ((eval (z i) (F.a 2) : ℤ) : W p s (ZMod p)))
    {f : WP (Fin 2) s (ZMod p)}
    (hf : TargetGood (p := p) ε (T * (p : ℝ) ^ (s - 1)) fromDir f)
    (htarget : waeval (p := p) (A := ZMod p)
      ![eval (z iStar) (F.a 0), eval (z iStar) (F.a 1)] f ≠ 0) :
    HasResidual p s F ε ρ T z iStar := by
  refine ⟨common F f, ?_, fun ℓ => ?_⟩
  · rwa [common_eval]
  · have hd := deg_pull (p := p) (fromDir ℓ) hf.1
    exact ⟨rep F ε ρ T f ℓ,
      deg_rep F ℓ hd (hf.2 ℓ).1,
      energy_rep F ℓ hd,
      fun i => jet_rep stability F hp h hf ℓ _ (lowIncW F ℓ _ (hz i))⟩

/-! ## Scaling rows -/

/-- A certificate survives scaling the rows of every probe by nonzero constants. -/
theorem HasCert.diagonal {σ I Alt Row Col K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
    [Fintype Row] [DecidableEq Row] [DecidableEq Col]
    {z : I → σ → W p s K} {probe : I → Alt → Matrix Row Col K} {first : Alt} {target : I}
    {degree radius : ℝ} (d : Row → K) (hd : ∀ r, d r ≠ 0)
    (h : HasCert z probe first target degree radius) :
    HasCert z (fun i ℓ => Matrix.diagonal d * probe i ℓ) first target degree radius := by
  obtain ⟨G, hdeg, hjet, htar⟩ := h
  let D : Matrix Row Row (WP σ s K) := Matrix.diagonal fun r => C ((d r)⁻¹)
  have key (M : Matrix Row Col K) :
      G * D * (Matrix.diagonal d * M).map (C (σ := σ × Fin s)) = G * M.map C := by
    rw [Matrix.map_mul, Matrix.diagonal_map (map_zero _), Matrix.mul_assoc, ← Matrix.mul_assoc D,
      Matrix.diagonal_mul_diagonal]
    have h1 : (fun r => C ((d r)⁻¹) * (C (σ := σ × Fin s)) (d r)) = fun _ => (1 : WP σ s K) := by
      funext r
      rw [← map_mul, inv_mul_cancel₀ (hd r), map_one]
    rw [h1, Matrix.diagonal_one, Matrix.one_mul]
  refine ⟨G * D, fun c r => ?_, fun i ℓ c c' => ?_, fun c c' => ?_⟩
  · rw [Matrix.mul_diagonal]
    intro m hm
    rw [mul_comm, C_mul'] at hm
    exact hdeg c r m (support_smul hm)
  · rw [key, key]
    exact hjet i ℓ c c'
  · rw [key]
    exact htar c c'

/-! ## Truncated Witt vectors of `ZMod p` -/

/-- `W p s (ZMod p) ≅ ZMod (p ^ s)`. -/
def zmodEquivW (p s : ℕ) [Fact p.Prime] : ZMod (p ^ s) ≃+* W p s (ZMod p) :=
  (TruncatedWittVector.zmodEquivTrunc p s).trans W.mathRingEquiv.symm

theorem intCast_surjective_W (p s : ℕ) [Fact p.Prime] :
    Function.Surjective (Int.cast : ℤ → W p s (ZMod p)) := by
  intro w
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective ((zmodEquivW p s).symm w)
  refine ⟨n, ?_⟩
  rw [← map_intCast (zmodEquivW p s) n, hn, RingEquiv.apply_symm_apply]

/-- The directions of `fromDir` at a pair of nonzero residues with nonzero sum. -/
theorem directionNe {p s : ℕ} [Fact p.Prime] [NeZero s] {u v : ZMod p} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : u + v ≠ 0) (j : Fin 3) :
    W.base (fromDir (R := W p s (ZMod p)) j 0 1) - u / v *
      W.base (fromDir (R := W p s (ZMod p)) j 1 1) ≠ 0 := by
  have h3 : u / v ≠ -1 := by
    intro he
    rw [div_eq_iff hv, neg_one_mul] at he
    apply huv
    rw [he, neg_add_cancel]
  fin_cases j <;> simp [fromDir, hu, hv, sub_eq_zero, Ne.symm h3]

/-! ## Certificates over `R` -/

/-- OpenAI's `certificates` for a form over a ring `R`: for all large primes `p` and every ring hom
`ψ : R →+* W p s (ZMod p)` keeping the entries at the labels nonzero modulo `p`, every label is a target of a
polynomial certificate for the probes reduced by `W.base ∘ ψ`. -/
theorem certificatesR (line : Effective.Line.Nonvanishing) {s : ℕ} [NeZero s] (hs : 3 ≤ s)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) (hεs : 40 ≤ ε * Real.log s)
    {σ ι : Type} [Fintype σ] [DecidableEq σ] {R : Type} [CommRing R] {E : ℕ} (G : FormR R σ E)
    (z : ι → σ → ℤ) (hrel : ∀ i, G.val (z i) 0 + G.val (z i) 1 = G.val (z i) 2)
    (T : ℕ) (hT : s ^ 6 + 2 ≤ T) (haxis : Fintype.card σ ≤ T) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (ψ : R →+* W p s (ZMod p)),
      (∀ i ℓ, W.base (ψ (G.val (z i) ℓ)) ≠ 0) →
      ∀ target : ι, HasCert (fun i j => (z i j : W p s (ZMod p)))
        (fun i ℓ => (G.S ε T ⌊1 / (s : ℝ) ^ 3 * T⌋₊ (z i) ℓ).map (W.base.comp ψ))
        0 target ((s : ℝ) ^ 2 * (T * (p : ℝ) ^ (s - 1)))
        (1 / (s : ℝ) ^ 3 * (T * (p : ℝ) ^ (s - 1))) := by
  have hn := line hε0 hε1 hεs (by omega) hT
  filter_upwards [eventually_gt_atTop E, hn] with p hp haux
  intro inst ψ hne target
  classical
  have hsurj := intCast_surjective_W p s
  let lift : R → ℤ := fun c => if ψ c = 0 then 0 else (hsurj (ψ c)).choose
  have hl : ∀ c, ((lift c : ℤ) : W p s (ZMod p)) = ψ c := by
    intro c
    by_cases h : ψ c = 0
    · simp only [lift, if_pos h, Int.cast_zero, h]
    · simp only [lift, if_neg h]
      exact (hsurj (ψ c)).choose_spec
  have h0 : lift 0 = 0 := by simp [lift]
  let F := G.shadow lift
  have hval : ∀ i ℓ, ((eval (z i) (F.a ℓ) : ℤ) : W p s (ZMod p)) = ψ (G.val (z i) ℓ) :=
    fun i ℓ => G.val_shadow lift h0 ψ hl (z i) ℓ
  have hrelW : ∀ i, ((eval (z i) (F.a 0) : ℤ) : W p s (ZMod p)) +
      ((eval (z i) (F.a 1) : ℤ) : W p s (ZMod p)) = ((eval (z i) (F.a 2) : ℤ) : W p s (ZMod p)) := by
    intro i
    rw [hval, hval, hval, ← map_add, hrel]
  have hsum : W.base (ψ (G.val (z target) 0)) + W.base (ψ (G.val (z target) 1)) ≠ 0 := by
    rw [← map_add, ← map_add, hrel]
    exact hne target 2
  obtain ⟨f, hf, hhit⟩ := haux fromDir fromDir_rightInverse (ψ (G.val (z target) 0))
    (ψ (G.val (z target) 1)) (hne target 1)
    (directionNe (hne target 0) (hne target 1) hsum)
  have hhit' : waeval (p := p) (A := ZMod p)
      ![((eval (z target) (F.a 0) : ℤ) : W p s (ZMod p)),
        ((eval (z target) (F.a 1) : ℤ) : W p s (ZMod p))] f ≠ 0 := by
    rw [hval, hval]
    exact hhit
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hlog : Real.log s ≤ s := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hρ : (s : ℝ) * (1 / (s : ℝ) ^ 3) ≤ ε / 2 := by
    have hspos : (0 : ℝ) < s := by linarith
    have h40 : 40 ≤ ε * s := hεs.trans (mul_le_mul_of_nonneg_left hlog hε0.le)
    rw [show (s : ℝ) * (1 / (s : ℝ) ^ 3) = 1 / s ^ 2 by field_simp]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hρ1 : 1 / (s : ℝ) ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hs1
  have hres : HasResidual p s F ε (1 / (s : ℝ) ^ 3) T z target :=
    residualW stability hρ F hp hrelW hf hhit'
  have hc := splitLemma hres hs (by positivity) hρ1 haxis
  have hl' : ∀ c, ((lift c : ℤ) : ZMod p) = (W.base.comp ψ) c := by
    intro c
    rw [RingHom.comp_apply, ← hl c, map_intCast]
  have hprobe : (fun i ℓ => (G.S ε T ⌊1 / (s : ℝ) ^ 3 * T⌋₊ (z i) ℓ).map (W.base.comp ψ)) =
      fun i ℓ => (((F.S ε T ⌊1 / (s : ℝ) ^ 3 * T⌋₊ (z i) ℓ).map (Int.castRingHom (ZMod p))) :
        Matrix (G.Row ε T ⌊1 / (s : ℝ) ^ 3 * T⌋₊) (Mon σ ⌊1 / (s : ℝ) ^ 3 * T⌋₊) (ZMod p)) := by
    funext i ℓ
    exact (G.S_map_shadow lift h0 (W.base.comp ψ) hl' ε T _ (z i) ℓ).symm
  rw [hprobe]
  exact hc

end RH.NumberFieldAbc
