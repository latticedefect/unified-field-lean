import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Filter
open scoped Topology
namespace R35.Twist

theorem compose_cost (d x y z : ℝ) (n : ℕ) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hz : 0 ≤ z)
    (ha : (1-(n:ℝ)*d)*y ≤ (1+(n:ℝ)*d)*x)
    (hb : (1-d)*z ≤ (1+d)*y) :
    (1-((n+1:ℕ):ℝ)*d)*z ≤ (1+((n+1:ℕ):ℝ)*d)*x := by
  rw [Nat.cast_succ, add_mul, one_mul]
  have hn := mul_nonneg (show 0 ≤ (n:ℝ) from Nat.cast_nonneg n) hd
  have hs := add_nonneg hn hd
  rcases le_total z x with h | h
  · linarith only [h, mul_nonneg hs hx, mul_nonneg hs hz]
  rcases le_total 1 ((n:ℝ)*d) with hl | hl
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hl,hd]) hz).trans
      (mul_nonneg (by linarith only [hs]) hx)
  have h₁ := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+d by linarith only [hd])
  have h₂ := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hl)
  linarith only [h₁,h₂,mul_nonneg (mul_nonneg hn hd) (sub_nonneg.mpr h)]

theorem eventual_cost {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, (L:ℝ)^2*d^L ≤ ε := by
  have ht : Tendsto (fun L : ℕ => (L:ℝ)^2*d^L) atTop (𝓝 0) := by
    apply tendsto_pow_const_mul_const_pow_of_lt_one <;> assumption
  exact (ht.eventually (gt_mem_nhds hε)).mono
    fun _ h => h.le

end R35.Twist
