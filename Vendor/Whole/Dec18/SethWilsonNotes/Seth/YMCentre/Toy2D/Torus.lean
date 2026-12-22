import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.TorusRing

/-!
# The 't Hooft-twisted SU(2) torus and its native Migdal formula (`YMCentre/Toy2D/Torus.lean`)

[AUTHOR: Claude (CLAUDE-T10-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T10-A-B4 (draft in `scratch/claude/t10/b4/`). PATH_PLAN §3 step 1 on the periodic torus.

Lattice: `ZMod L_s × ZMod L_t` with `L_s = m+1`, `L_t = n+1` (`Fin (m+1)` is `ZMod (m+1)`).
`TorusConfig m n = CylConfig (m+1) n × Slice (m+1)`: the cylinder's `n+1` spatial slices and `n`
temporal rows, plus the closing temporal row `p.2` from slice `n` back to slice `0`. The
weight is the genuine Wilson weight (`plaqWeight β`, Haar `sunHaar 2`) on all `A = L_s L_t`
plaquettes: `boltz` carries the `L_s n` cylinder plaquettes, `closePlaq` the `L_s` closing ones.
`torusZ m n β tw` multiplies the holonomy of the closing plaquette `x = last` by the centre
element `(−1)^tw` (`twistAt`), `tw : ZMod 2`.

**`torusZ_hasSum`** (`β > 0`): `Z[tw] = Σ_k (−1)^{k tw} λ_k^A`, `λ_k = κ_k Z_β`, and
**`torusZ_div_hasSum`**: `Z[tw]/Z_β^A = Σ_k (−1)^{k tw} ĉ_k^A` (Euler characteristic 0: the
`d_k = k+1` from the one expanded plaquette cancels the Schur `1/(k+1)` of the closing ring).
Proof: expand only the twisted plaquette (`hasSum_plaqWeight`), swap sum and integral once
(`hasSum_integral_of_summable_integral_norm`, `Σ |a_k| 3^k < ∞`), integrate the closing row
(`ring_insert`), then the cylinder (`cylNum_diag`). No hypothesis or Prop is assumed.
Gates. K1: the SU(2)-specific steps are the centre grading `chiK_negOne_pow_mul` (`−1` acts by
`(−1)^k` on the `(k+1)`-dim irrep) and the Schur dimension `1/(k+1)`; the Migdal shape itself is
not a K1 discriminator (no `U(1)` statement is formalised or claimed here).
K2: the normalised statement uses PATH_PLAN's `cHat` verbatim. K3: `closePlaq_last` (wraparound
`last + 1 = 0`), `closePlaq_time_one` (`L_t = 1`), and every `m, n ≥ 0` (so `L_s, L_t ≥ 1`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Toy2D

open StatementsV3 MeasureTheory
open YMIRBasin.ConcreteHaar (negOne)

variable (m n : ℕ)

/-- Links of the periodic `L_s × L_t` torus, `L_s = m+1`, `L_t = n+1`. -/
abbrev TorusConfig := CylConfig (m + 1) n × Slice (m + 1)

/-- Product Haar measure on all torus links. -/
def torusHaar : Measure (TorusConfig m n) := (cylHaar (m + 1) n).prod (sliceHaar (m + 1))

instance : IsProbabilityMeasure (torusHaar m n) := by unfold torusHaar; infer_instance

/-- Plaquette `x` of the closing row: slice `n`, temporal links `p.2`, slice `0`. -/
def closePlaq (p : TorusConfig m n) (x : Fin (m + 1)) : SUN 2 :=
  plaq (m + 1) (top (m + 1) n p.1) (p.2, sliceAt (m + 1) n p.1 0) x

/-- 't Hooft twist: the centre element `(−1)^tw` on the closing plaquette `x = last`. -/
def twistAt (tw : ZMod 2) (x : Fin (m + 1)) : SUN 2 :=
  if x = Fin.last m then negOne ^ tw.val else 1

/-- Twisted Wilson weight of a torus configuration. -/
def torusWeight (β : ℝ) (tw : ZMod 2) (p : TorusConfig m n) : ℝ :=
  boltz (m + 1) β n p.1 * ∏ x, plaqWeight β (twistAt m tw x * closePlaq m n p x)

/-- Twisted partition function `Z[tw]` (modulo `e^{−β A}`). -/
def torusZ (β : ℝ) (tw : ZMod 2) : ℝ := ∫ p, torusWeight m n β tw p ∂(torusHaar m n)

/-- All plaquette weights except the twisted one. -/
def torusRest (β : ℝ) (p : TorusConfig m n) : ℝ :=
  boltz (m + 1) β n p.1 * ∏ x : Fin m, plaqWeight β (closePlaq m n p x.castSucc)

/-- The `k`-th character term of the twisted weight. -/
def torusTerm (β : ℝ) (tw : ZMod 2) (k : ℕ) (p : TorusConfig m n) : ℝ :=
  aW β k * (-1) ^ (k * tw.val) * (torusRest m n β p * chiK k (closePlaq m n p (Fin.last m)))

theorem twistAt_castSucc (tw : ZMod 2) (x : Fin m) : twistAt m tw x.castSucc = 1 :=
  if_neg (Fin.castSucc_ne_last x)

theorem twistAt_last (tw : ZMod 2) : twistAt m tw (Fin.last m) = negOne ^ tw.val := if_pos rfl

/-- **K3**: the wraparound plaquette closes on the temporal link at `0`. -/
theorem closePlaq_last (p : TorusConfig m n) :
    closePlaq m n p (Fin.last m) = top (m + 1) n p.1 (Fin.last m) * p.2 0 *
      (sliceAt (m + 1) n p.1 0 (Fin.last m))⁻¹ * (p.2 (Fin.last m))⁻¹ := by
  rw [closePlaq, plaq, Fin.last_add_one]

/-- **K3**: at `L_t = 1` the closing row joins the single slice to itself. -/
theorem closePlaq_time_one (p : TorusConfig m 0) (x : Fin (m + 1)) :
    closePlaq m 0 p x = plaq (m + 1) p.1 (p.2, p.1) x := rfl

theorem torusWeight_eq (β : ℝ) (tw : ZMod 2) (p : TorusConfig m n) :
    torusWeight m n β tw p =
      torusRest m n β p * plaqWeight β (negOne ^ tw.val * closePlaq m n p (Fin.last m)) := by
  rw [torusWeight, torusRest, Fin.prod_univ_castSucc, twistAt_last, mul_assoc]
  simp only [twistAt_castSucc, one_mul]

theorem continuous_closePlaq (x : Fin (m + 1)) :
    Continuous fun p : TorusConfig m n => closePlaq m n p x := by
  have ht : Continuous fun p : TorusConfig m n => top (m + 1) n p.1 :=
    (continuous_top (m + 1) n).comp continuous_fst
  have h0 : Continuous fun p : TorusConfig m n => sliceAt (m + 1) n p.1 0 :=
    (continuous_sliceAt (m + 1) 0 n).comp continuous_fst
  unfold closePlaq plaq
  exact ((((continuous_apply x).comp ht).mul ((continuous_apply (x + 1)).comp continuous_snd)).mul
    ((continuous_apply x).comp h0).inv).mul ((continuous_apply x).comp continuous_snd).inv

theorem continuous_torusRest (β : ℝ) : Continuous (torusRest m n β) := by
  have hb : Continuous fun p : TorusConfig m n => boltz (m + 1) β n p.1 :=
    (continuous_boltz (m + 1) β n).comp continuous_fst
  have hp : Continuous fun p : TorusConfig m n =>
      ∏ x : Fin m, plaqWeight β (closePlaq m n p x.castSucc) :=
    continuous_finsetProd _ fun x _ =>
      (continuous_plaqWeight β).comp (continuous_closePlaq m n x.castSucc)
  unfold torusRest
  exact hb.mul hp

theorem continuous_torusTerm (β : ℝ) (tw : ZMod 2) (k : ℕ) :
    Continuous (torusTerm m n β tw k) := by
  unfold torusTerm
  exact continuous_const.mul ((continuous_torusRest m n β).mul
    ((continuous_chiK k).comp (continuous_closePlaq m n (Fin.last m))))

/-- Pointwise: the twisted weight is the sum of its character terms. -/
theorem hasSum_torusTerm {β : ℝ} (hβ : 0 < β) (tw : ZMod 2) (p : TorusConfig m n) :
    HasSum (fun k => torusTerm m n β tw k p) (torusWeight m n β tw p) := by
  have e : (fun k => torusTerm m n β tw k p) = fun k => torusRest m n β p *
      (aW β k * chiK k (negOne ^ tw.val * closePlaq m n p (Fin.last m))) := by
    funext k
    rw [torusTerm, chiK_negOne_pow_mul]
    ring
  rw [torusWeight_eq, e]
  exact (hasSum_plaqWeight hβ (negOne ^ tw.val * closePlaq m n p (Fin.last m))).mul_left
    (torusRest m n β p)

/-- `∫ (k-th term) = (−1)^{k tw} λ_k^A`: closing row (`ring_insert`), then the cylinder. -/
theorem integral_torusTerm (β : ℝ) (tw : ZMod 2) (k : ℕ) :
    ∫ p, torusTerm m n β tw k p ∂(torusHaar m n) =
      (-1) ^ (k * tw.val) * (kappa β k * Zβ β) ^ ((m + 1) * (n + 1)) := by
  rw [torusHaar,
    integral_prod _ (integrable_of_continuous_of_compact _ (continuous_torusTerm m n β tw k))]
  have hin : ∀ c : CylConfig (m + 1) n, ∫ u, torusTerm m n β tw k (c, u) ∂(sliceHaar (m + 1)) =
      aW β k * (-1) ^ (k * tw.val) * (kappa β k * Zβ β) ^ m / ((k : ℝ) + 1) *
        (chiK k (holonomy (sliceAt (m + 1) n c 0)) * chiK k (holonomy (sliceAt (m + 1) n c n)) *
          boltz (m + 1) β n c) := by
    intro c
    have e : ∀ u : Slice (m + 1), torusTerm m n β tw k (c, u) =
        aW β k * (-1) ^ (k * tw.val) * boltz (m + 1) β n c *
          ((∏ x : Fin m, plaqWeight β (plaq (m + 1) (top (m + 1) n c) (u, sliceAt (m + 1) n c 0)
            x.castSucc)) * chiK k (plaq (m + 1) (top (m + 1) n c) (u, sliceAt (m + 1) n c 0)
              (Fin.last m))) := fun u => by
      simp only [torusTerm, torusRest, closePlaq]
      ring
    rw [integral_congr_ae (ae_of_all _ e), integral_const_mul, ring_insert, sliceAt_self]
    ring
  refine (integral_congr_ae (ae_of_all _ hin)).trans ?_
  have hd := cylNum_diag (m + 1) openSU2CharacterStatements β k (continuous_chiK k) n
  rw [cylNum, char_orthonormal openSU2CharacterStatements, if_pos rfl, mul_one] at hd
  rw [integral_const_mul, hd, aW_eq_kappa]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  calc _ = ((k : ℝ) + 1) / ((k : ℝ) + 1) *
        ((-1) ^ (k * tw.val) * (kappa β k * Zβ β) ^ (1 + m + (m + 1) * n)) := by ring
    _ = _ := by rw [div_self hk, one_mul]; ring

/-- **Native torus Migdal formula** (`β > 0`, `L_s = m+1`, `L_t = n+1`, `A = L_s L_t`):
`Z[tw] = Σ_k (−1)^{k tw} (κ_k Z_β)^A`. -/
theorem torusZ_hasSum {β : ℝ} (hβ : 0 < β) (tw : ZMod 2) :
    HasSum (fun k => (-1) ^ (k * tw.val) * (kappa β k * Zβ β) ^ ((m + 1) * (n + 1)))
      (torusZ m n β tw) := by
  obtain ⟨M, hM⟩ := (isCompact_univ.image (continuous_torusRest m n β)).isBounded.exists_norm_le
  have hR : ∀ p, |torusRest m n β p| ≤ M := fun p => by
    have h := hM _ ⟨p, Set.mem_univ _, rfl⟩
    rwa [Real.norm_eq_abs] at h
  have hbd : ∀ k p, ‖torusTerm m n β tw k p‖ ≤ |aW β k| * 3 ^ k * M := fun k p => by
    rw [torusTerm, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, mul_one]
    have h1 := hR p
    have hM0 : 0 ≤ M := (abs_nonneg _).trans h1
    calc |aW β k| * (|torusRest m n β p| * |chiK k (closePlaq m n p (Fin.last m))|)
        ≤ |aW β k| * (M * 3 ^ k) := mul_le_mul_of_nonneg_left (mul_le_mul h1
          (abs_chiK_le k (closePlaq m n p (Fin.last m))) (abs_nonneg _) hM0) (abs_nonneg _)
      _ = |aW β k| * 3 ^ k * M := by ring
  have hI : ∀ k, Integrable (torusTerm m n β tw k) (torusHaar m n) := fun k =>
    integrable_of_continuous_of_compact _ (continuous_torusTerm m n β tw k)
  have hS : Summable fun k => ∫ p, ‖torusTerm m n β tw k p‖ ∂(torusHaar m n) :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg fun p => norm_nonneg _)
      (fun k => integral_norm_le_of_le _ (hbd k)) ((summable_aW hβ).mul_right M)
  have h := hasSum_integral_of_summable_integral_norm hI hS
  have e1 : (fun k => ∫ p, torusTerm m n β tw k p ∂(torusHaar m n)) =
      fun k => (-1) ^ (k * tw.val) * (kappa β k * Zβ β) ^ ((m + 1) * (n + 1)) :=
    funext (integral_torusTerm m n β tw)
  have e2 : ∫ p, ∑' k, torusTerm m n β tw k p ∂(torusHaar m n) = torusZ m n β tw :=
    integral_congr_ae (ae_of_all _ fun p => (hasSum_torusTerm m n hβ tw p).tsum_eq)
  rw [e1, e2] at h
  exact h

/-- **Normalised (K2)**: `Z[tw]/Z_β^A = Σ_k (−1)^{k tw} ĉ_k^A`, PATH_PLAN's §3 step 1. -/
theorem torusZ_div_hasSum {β : ℝ} (hβ : 0 < β) (tw : ZMod 2) :
    HasSum (fun k => (-1) ^ (k * tw.val) * cHat β k ^ ((m + 1) * (n + 1)))
      (torusZ m n β tw / Zβ β ^ ((m + 1) * (n + 1))) := by
  have hZ : Zβ β ^ ((m + 1) * (n + 1)) ≠ 0 := pow_ne_zero _ (Zβ_pos β).ne'
  have h := (torusZ_hasSum m n hβ tw).div_const (Zβ β ^ ((m + 1) * (n + 1)))
  have e : (fun k => (-1) ^ (k * tw.val) * (kappa β k * Zβ β) ^ ((m + 1) * (n + 1)) /
      Zβ β ^ ((m + 1) * (n + 1))) =
        fun k => (-1) ^ (k * tw.val) * cHat β k ^ ((m + 1) * (n + 1)) := by
    funext k
    rw [kappa_eq_cHat openSU2CharacterStatements, mul_pow, ← mul_assoc, mul_div_assoc, div_self hZ,
      mul_one]
  rw [e] at h
  exact h

end YMCentre.Toy2D
