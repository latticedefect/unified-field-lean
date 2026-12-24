import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.CKMean

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter R35.Block.Reflected StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
open YMCentre.Twist.ElectricRP
noncomputable section
namespace R35.Twist
namespace Chunk

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

def Lower (L : ℕ) [NeZero L] (β : ℝ) (l k : ℕ) : Prop :=
  ∀ (S : Finset (Link L)) (x : LatticeConfig 2 L) (z : LatticeSite L) (t m : ℕ),
    k*l ≤ m → m ≤ L → runLinks z t m ⊆ S →
    ∀ f : C(LatticeConfig 2 L × SUN 2, ℝ), (∀ u r, 0 ≤ f (u,r)) →
    (∀ r, Avoids (runLinks z t m) (fun u => f (u,r))) →
    (1-(1-spreadFloor β l)^k) * total β S x (mean f) ≤ total β S x (obs z t m f 1)

theorem advance (β : ℝ) (l k : ℕ) (hl : 4 ≤ l) (ih : Lower L β l k)
    (S : Finset (Link L)) (x : Ω) (z : LatticeSite L) (t n : ℕ)
    (hn : (k+1)*l ≤ n) (hL : n ≤ L) (hs : runLinks z t n ⊆ S)
    (f : C(Ω × SUN 2, ℝ)) (hpos : ∀ u r, 0 ≤ f (u,r))
    (hf : ∀ r, Avoids (runLinks z t n) (fun u => f (u,r))) (b r : SUN 2) :
    let p := spreadFloor β l
    let a := total β S x (mean f)
    p * total β S x (obs z t n f r) + (1-p-(1-p)^(k+1))*a ≤
      total β S x (obs z t n f b) := by
  rw [Nat.succ_mul] at hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show l ≤ n by omega)
  let P := runLinks z t l
  let R := runLinks (skipSite z l) t m
  have hp : P ⊆ runLinks z t (l+m) := run_in z t (by omega)
  have hu : R ⊆ runLinks z t (l+m) := suffix_in z t l m
  let p := spreadFloor β l
  let q := 1-(1-p)^k
  let F := obs z t (l+m) f
  let G := fun a => conditionalMean β R (F a) - q • mean f
  have hA : Supports Rᶜ (mean f) := mean_away f R fun a u v h =>
    hf a u v fun e he => h e fun h' => he (hu h')
  have hG (u : Ω) : 0 ≤ G r u := by
    have hk := ih R u (skipSite z l) t m (by omega) (by omega) (Finset.Subset.refl _)
      (shiftObs z t l f r) (fun v _ => hpos v _) (shift_away z t l m hL f hf r)
    rw [shift_mean, shift_product, total_eq β R u (obs z t (l+m) f r)] at hk
    have ht : total β R u (mean f) = mean f u * refresh R (mass β) u := by
      change refresh R (mean f * mass β) u = _
      rw [pull _ _ _ hA, ContinuousMap.mul_apply]
    rw [ht, ← mul_assoc] at hk
    change 0 ≤ conditionalMean β R (F r) u - q * mean f u
    exact sub_nonneg.mpr (le_of_mul_le_mul_right hk (pinned_mass_pos β R u))
  have he (g : SUN 2) (hg : g^l = b⁻¹*r) (u : Ω) : G b (spread z t g l u) = G r u := by
    have hfix : mean f (spread z t g l u) = mean f u :=
      mean_away f _ hf _ _ fun e he => spread_off z t g l u e fun h => Finset.mem_compl.mp he (hp h)
    change conditionalMean β R (F b) _ - q * mean f _ = conditionalMean β R (F r) u - q * mean f u
    rw [hfix, show conditionalMean β R (F b) (spread z t g l u) = conditionalMean β R (F r) u from
      residual_rotation β z t l m hL f hf b r g hg u]
  have hr := spread_one β S x z t l hl (by omega) (hp.trans hs) (b⁻¹*r) (G b) (G r) hG he
  have ht (a : SUN 2) : total β S x (G a) = total β S x (F a) - q * total β S x (mean f) := by
    unfold G
    rw [map_sub, map_smul, smul_eq_mul, ← FrontBase.sub_total β S R x (hu.trans hs)]
  rw [ht, ht] at hr
  change p * (total β S x (F r) - q * total β S x (mean f)) ≤
    total β S x (F b) - q * total β S x (mean f) at hr
  change p * total β S x (F r) + (1-p-(1-p)^(k+1)) * total β S x (mean f) ≤ total β S x (F b)
  unfold q at hr
  rw [pow_succ]
  linarith only [hr]

theorem lower (β : ℝ) (l : ℕ) (hl : 4 ≤ l) (k : ℕ) : Lower L β l k := by
  induction k with
  | zero =>
    intro S x z t m _ _ _ f hpos _
    rw [pow_zero, sub_self, zero_mul]
    exact total_nonneg β S x (obs z t m f 1) fun u => hpos u _
  | succ k ih =>
    intro S x z t m hn hL hs f hpos hf
    let B := fun r => total β S x (obs z t m f r)
    let a := total β S x (mean f)
    let p := spreadFloor β l
    let d := (1-p)^(k+1)
    have hb (r : SUN 2) : p * B r + (1-p-d)*a ≤ B 1 :=
      advance β l k hl ih S x z t m hn hL hs f hpos hf 1 r
    obtain ⟨hi,hm⟩ := moment β S x z t m f
    have h := integral_mono ((hi.const_mul p).add (integrable_const ((1-p-d)*a)))
      (integrable_const (B 1)) hb
    change (∫ r, p * B r + (1-p-d)*a ∂(sunHaar 2)) ≤ ∫ _r : SUN 2, B 1 ∂(sunHaar 2) at h
    have hB : (∫ r, B r ∂(sunHaar 2)) = a := hm
    rw [integral_add (hi.const_mul p) (integrable_const _), integral_const_mul, hB,
      integral_const, integral_const, probReal_univ, one_smul, one_smul] at h
    change (1-d) * a ≤ B 1
    linarith only [h]

def factor (β : ℝ) (l k : ℕ) : ℝ :=
  spreadFloor β l / (spreadFloor β l + (1-spreadFloor β l)^k)

theorem prob (β : ℝ) (l : ℕ) : 0 < spreadFloor β l ∧ spreadFloor β l ≤ 1 := by
  unfold spreadFloor spreadPrice
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩

theorem factor_pos (β : ℝ) (l k : ℕ) : 0 < factor β l k :=
  div_pos (prob β l).1 (add_pos_of_pos_of_nonneg (prob β l).1
    (pow_nonneg (sub_nonneg.mpr (prob β l).2) k))

/-- Compare any two rotations without dividing by a possibly zero expectation. -/
theorem compare (β : ℝ) (l k : ℕ) (hl : 4 ≤ l) (hk : 0 < k)
    (S : Finset (Link L)) (x : Ω) (z : LatticeSite L) (t m : ℕ)
    (hn : k*l ≤ m) (hL : m ≤ L) (hs : runLinks z t m ⊆ S)
    (f : C(Ω × SUN 2, ℝ)) (hpos : ∀ u r, 0 ≤ f (u,r))
    (hf : ∀ r, Avoids (runLinks z t m) (fun u => f (u,r))) (b r : SUN 2) :
    factor β l k * total β S x (obs z t m f r) ≤ total β S x (obs z t m f b) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let B := fun s => total β S x (obs z t m f s)
  let a := total β S x (mean f)
  let p := spreadFloor β l
  let d := (1-p)^(j+1)
  have hb (s : SUN 2) : p * B r + (1-p-d)*a ≤ B s :=
    advance β l j hl (lower β l hl j) S x z t m hn hL hs f hpos hf s r
  obtain ⟨hi,hm⟩ := moment β S x z t m f
  have h := integral_mono (integrable_const (p * B r + (1-p-d)*a)) hi hb
  change (∫ _s : SUN 2, p * B r + (1-p-d)*a ∂(sunHaar 2)) ≤ ∫ s, B s ∂(sunHaar 2) at h
  rw [integral_const, probReal_univ, one_smul, show (∫ s, B s ∂(sunHaar 2)) = a from hm] at h
  have hp : 0 < p := (prob β l).1
  have hn0 : 0 ≤ 1-p := sub_nonneg.mpr (prob β l).2
  have hd : 0 ≤ d := pow_nonneg hn0 _
  have hpd : 0 < p+d := by positivity
  have hcoef : 0 ≤ 1-p-d := sub_nonneg.mpr
    (pow_le_of_le_one hn0 (sub_le_self 1 hp.le) (Nat.succ_ne_zero j))
  change p/(p+d)*B r ≤ B b
  rw [div_mul_eq_mul_div, div_le_iff₀ hpd]
  linarith only [mul_le_mul_of_nonneg_left (hb b) hpd.le, mul_le_mul_of_nonneg_left h hcoef]

end Chunk
end R35.Twist
