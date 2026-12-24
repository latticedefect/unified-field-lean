import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.WTLimit

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter
namespace R35.Block.Reflected

def horizon (M W : ℕ) := M / (4 * W)

theorem horizon_grows (M W : ℕ → ℕ) (a : ℕ → ℝ) (ha : ∀ k, 0 < a k)
    (hvol : Tendsto (fun k => ((2 * M k : ℕ) : ℝ) * a k) atTop atTop)
    {τ : ℝ} (hτ : 0 < τ) (hal : ∀ᶠ k in atTop, 2 * (W k : ℝ) * a k = τ) :
    Tendsto (fun k => horizon (M k) (W k)) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [hal, hvol.eventually (eventually_ge_atTop (4 * (m : ℝ) * τ))] with k hk hv
  have hw : 0 < W k := by
    by_contra hn
    rw [show W k = 0 by omega, Nat.cast_zero, mul_zero, zero_mul] at hk
    exact hτ.ne hk
  change m ≤ M k / (4 * W k)
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 4 * W k)).mpr
  have hm : (m : ℝ) * (4 * (W k : ℝ)) ≤ (M k : ℝ) := by
    refine le_of_mul_le_mul_right ?_ (mul_pos (by norm_num : (0 : ℝ) < 2) (ha k))
    rw [← hk] at hv
    push_cast at hv
    linarith only [hv]
  exact_mod_cast hm

theorem horizon_room {M n h r S : ℕ} (hl : 2 * M = n * h) (hh : 2 ≤ h)
    (hs : 3 * S + 2 ≤ horizon M (2^r * h)) :
    let ℓ := horizon M (2^r * h)
    let s := S * 2^r
    8 ≤ n ∧ (ℓ+1)*(2^r*h) + s*h ≤ M ∧
      2*(ℓ+1)*(2^r*h) + s*h + s*h ≤ (n - (s + 2^r*(2*ℓ)))*h := by
  intro ℓ s
  let W := 2^r * h
  have hw : h ≤ W := Nat.le_mul_of_pos_left _ (by positivity)
  have hvol : 4 * (ℓ * W) ≤ M := by
    rw [← Nat.mul_assoc, Nat.mul_comm 4 ℓ, Nat.mul_assoc]
    exact Nat.div_mul_le_self M (4 * W)
  have hb : (3 * S + 2) * W ≤ ℓ * W := Nat.mul_le_mul_right W hs
  rw [Nat.add_mul, Nat.mul_assoc] at hb
  have hn : 8 ≤ n := Nat.le_of_mul_le_mul_right (by omega : 8 * h ≤ n * h) (by omega)
  have hs₁ : s * h = S * W := Nat.mul_assoc S (2^r) h
  have hs₂ : (s + 2^r*(2*ℓ))*h = S*W + 2*(ℓ*W) := by
    unfold s W
    ring
  change 8 ≤ n ∧ (ℓ+1)*W + s*h ≤ M ∧
    2*(ℓ+1)*W + s*h + s*h ≤ (n - (s + 2^r*(2*ℓ)))*h
  rw [Nat.sub_mul, hs₂, hs₁, Nat.mul_assoc 2 (ℓ+1) W, Nat.add_mul ℓ 1 W, Nat.one_mul]
  exact ⟨hn, by omega, by omega⟩

end R35.Block.Reflected
