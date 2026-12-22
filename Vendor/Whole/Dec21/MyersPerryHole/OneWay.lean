import Vendor.Whole.Dec21.MyersPerryHole.Vacuum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Nothing crosses the horizon outwards

`XX m μ a r = (r² + a²)^{m+1} − μ r` is the horizon function of the equal-spin hole in dimension `2m + 4`.

* `quad_mp`: `g(v, v) = −v_t² + v_z² + |v_w|² + H k(v)²`.
* `norm_dr`: `g^{-1}(dr, dr) = XX(r)/(P^m S)`: a level set `r = r₊` with `XX(r₊) = 0` is a null hypersurface.
* `dr_le`: for a future-directed causal `v`, `dr(v) ≤ ½ k(v) (P/S − H)` and `0 ≤ k(v)`.
* `trapped`: **a future-directed causal curve that starts at `r ≤ r₊`, with `XX(r₊) = 0`, stays at `r ≤ r₊`.**

On the proof path: one half of `RH.MPHole.region_eq`, the identification of the black-hole region.
-/

set_option autoImplicit false

namespace RH.MPHole

open Set

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The horizon function `(r² + a²)^{m+1} − μ r`. -/
def XX (m : ℕ) (μ a r : ℝ) : ℝ := (r ^ 2 + a ^ 2) ^ (m + 1) - μ * r

/-- `k(v) = Σ k_α v^α`. -/
noncomputable def kv (a : ℝ) (J : Matrix n n ℝ) (x v : Ix n → ℝ) : ℝ := ∑ α, kk a J α x * v α

/-- `dr(v) = Σ ∂_α r v^α`. -/
noncomputable def drv (a : ℝ) (x v : Ix n → ℝ) : ℝ := ∑ α, Dr a x α * v α

variable {m : ℕ} {μ a : ℝ} {J : Matrix n n ℝ} {x v : Ix n → ℝ}

theorem sum_ix' (f : Ix n → ℝ) : ∑ α, f α = f (Sum.inl 0) + f (Sum.inl 1) + ∑ l, f (Sum.inr l) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_two]

/-- `g(v, v)` for a Kerr–Schild metric over Minkowski's. -/
theorem quad_ks (H : (Ix n → ℝ) → ℝ) (k : Ix n → (Ix n → ℝ) → ℝ) :
    quad (ks sgn H k x) v = (∑ α, sgn α * (v α * v α)) + H x * (∑ α, k α x * v α) ^ 2 := by
  unfold quad
  have h : ∀ μ' ν, ks sgn H k x μ' ν * v μ' * v ν
      = (if μ' = ν then sgn μ' * (v μ' * v ν) else 0) + H x * ((k μ' x * v μ') * (k ν x * v ν)) := by
    intro μ' ν
    rw [ks_apply]; split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]

theorem quad_mp : quad (mp m μ a J x) v
    = -(v (Sum.inl 0)) ^ 2 + v (Sum.inl 1) ^ 2 + (∑ l, v (Sum.inr l) ^ 2) + HH m μ a x * kv a J x v ^ 2 := by
  unfold mp
  rw [quad_ks, sum_ix]
  unfold kv
  simp only [← sq]

theorem HH_nonneg (hμ : 0 ≤ μ) (hx : x ∈ dom a) : 0 ≤ HH m μ a x := by
  have h0 : 0 < rr a x := hx
  have := PP_pos hx
  have := SS_pos hx
  unfold HH psi; positivity

/-- `P/S − H = XX(r)/(P^m S)`. -/
theorem PS_sub_HH (hx : x ∈ dom a) : PP a x / SS a x - HH m μ a x = XX m μ a (rr a x) / (PP a x ^ m * SS a x) := by
  have hP := (PP_pos hx).ne'
  have hS := (SS_pos hx).ne'
  have hQ : PP a x ^ m ≠ 0 := pow_ne_zero m hP
  have h : XX m μ a (rr a x) = PP a x ^ m * PP a x - μ * rr a x := by unfold XX PP; rw [pow_succ]
  rw [h]; unfold HH psi
  field_simp

/-- **`g^{-1}(dr, dr) = XX(r)/(P^m S)`**: the level sets of `r` are null exactly where the horizon function vanishes. -/
theorem norm_dr (hcard : Fintype.card n = 2 * (m + 1)) (hJ : IsRot J) (hx : x ∈ dom a) :
    ∑ ρ, ∑ σ, (mp m μ a J x)⁻¹ ρ σ * Dr a x ρ * Dr a x σ = XX m μ a (rr a x) / (PP a x ^ m * SS a x) := by
  have h : ∀ ρ σ, (mp m μ a J x)⁻¹ ρ σ * Dr a x ρ * Dr a x σ = (if ρ = σ then sgn ρ * (Dr a x ρ * Dr a x σ) else 0)
      - HH m μ a x * ((sgn ρ * (kk a J ρ x * Dr a x ρ)) * (sgn σ * (kk a J σ x * Dr a x σ))) := by
    intro ρ σ
    unfold mp
    rw [(mp_vacuumData hcard hJ μ a).ks_inv hx]; split_ifs <;> ring
  have e : ∑ ρ, ∑ σ, HH m μ a x * ((sgn ρ * (kk a J ρ x * Dr a x ρ)) * (sgn σ * (kk a J σ x * Dr a x σ)))
      = HH m μ a x * ((∑ ρ, sgn ρ * (kk a J ρ x * Dr a x ρ)) * ∑ σ, sgn σ * (kk a J σ x * Dr a x σ)) := by
    rw [Finset.sum_mul_sum]; simp only [Finset.mul_sum]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [e, sum_rr_rr hx, sum_kk_dr hJ hx, ← PS_sub_HH hx]; ring

/-! ## The one-way inequality -/

section OneWay

variable (hJ : IsRot J) (hx : x ∈ dom a)
include hJ hx

/-- The square of the spatial vector `V − s K − u G` for `K = (c, k_i)`, `G = ∇r`. -/
theorem square_expand (s u : ℝ) :
    0 ≤ v (Sum.inl 1) ^ 2 + (∑ l, v (Sum.inr l) ^ 2) + s ^ 2 + u ^ 2 * (PP a x / SS a x)
      - 2 * s * (kv a J x v - v (Sum.inl 0)) - 2 * u * drv a x v + 2 * s * u := by
  have hk := sum_kk_kk hJ hx
  have hr := sum_rr_rr hx
  have hm := sum_kk_dr hJ hx
  rw [sum_ix] at hr hm
  have h0 : Dr a x (Sum.inl 0) = 0 := rfl
  have hkv : kv a J x v = v (Sum.inl 0) + cc a x * v (Sum.inl 1) + ∑ l, kk a J (Sum.inr l) x * v (Sum.inr l) := by
    unfold kv; rw [sum_ix']; simp [kk]
  have hdr : drv a x v = Dr a x (Sum.inl 1) * v (Sum.inl 1) + ∑ l, Dr a x (Sum.inr l) * v (Sum.inr l) := by
    unfold drv; rw [sum_ix', h0]; ring
  have hsq : 0 ≤ (v (Sum.inl 1) - s * cc a x - u * Dr a x (Sum.inl 1)) ^ 2
      + ∑ l, (v (Sum.inr l) - s * kk a J (Sum.inr l) x - u * Dr a x (Sum.inr l)) ^ 2 :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun l _ => sq_nonneg _)
  have hexp : ∑ l, (v (Sum.inr l) - s * kk a J (Sum.inr l) x - u * Dr a x (Sum.inr l)) ^ 2
      = (∑ l, v (Sum.inr l) ^ 2) + s ^ 2 * (∑ l, kk a J (Sum.inr l) x ^ 2)
        + u ^ 2 * (∑ l, Dr a x (Sum.inr l) * Dr a x (Sum.inr l))
        - 2 * s * (∑ l, kk a J (Sum.inr l) x * v (Sum.inr l)) - 2 * u * (∑ l, Dr a x (Sum.inr l) * v (Sum.inr l))
        + 2 * s * u * ∑ l, kk a J (Sum.inr l) x * Dr a x (Sum.inr l) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hexp, hk] at hsq
  rw [h0] at hr hm
  have hc : kk a J (Sum.inl 1) x = cc a x := rfl
  rw [hc] at hm
  rw [hkv, hdr, ← hr]
  have e1 : ∑ l, kk a J (Sum.inr l) x * Dr a x (Sum.inr l) = 1 - cc a x * Dr a x (Sum.inl 1) := by linarith
  rw [e1] at hsq
  nlinarith [hsq]

/-- A causal vector moving forward in `t` has `k(v) ≥ 0`. -/
theorem kv_nonneg (hμ : 0 ≤ μ) (hc : quad (mp m μ a J x) v ≤ 0) (hf : 0 < v (Sum.inl 0)) : 0 ≤ kv a J x v := by
  rw [quad_mp] at hc
  have h1 := square_expand (v := v) hJ hx (kv a J x v - v (Sum.inl 0)) 0
  have h2 : 0 ≤ HH m μ a x * kv a J x v ^ 2 := mul_nonneg (HH_nonneg hμ hx) (sq_nonneg _)
  have h3 : (kv a J x v - v (Sum.inl 0)) ^ 2 ≤ v (Sum.inl 0) ^ 2 := by nlinarith
  have := abs_le_of_sq_le_sq h3 hf.le
  linarith [(abs_le.1 this).1]

/-- **The one-way inequality**: `2 dr(v) ≤ k(v) (P/S − H)` for every future-directed causal `v`. -/
theorem dr_le (hμ : 0 ≤ μ) (hc : quad (mp m μ a J x) v ≤ 0) (hf : 0 < v (Sum.inl 0)) :
    2 * drv a x v ≤ kv a J x v * (PP a x / SS a x - HH m μ a x) := by
  have hk := kv_nonneg hJ hx hμ hc hf
  rw [quad_mp] at hc
  rcases hk.lt_or_eq with hpos | hzero
  · have h1 := square_expand (v := v) hJ hx (-(v (Sum.inl 0))) (kv a J x v)
    have h2 : 0 ≤ kv a J x v * (kv a J x v * (PP a x / SS a x - HH m μ a x) - 2 * drv a x v) := by nlinarith
    have := (mul_nonneg_iff_of_pos_left hpos).1 h2
    linarith
  · have hq : kv a J x v = 0 := hzero.symm
    rw [hq] at hc ⊢
    have h1 : ∀ u : ℝ, 2 * u * (drv a x v + v (Sum.inl 0)) ≤ u ^ 2 * (PP a x / SS a x) := by
      intro u
      have h := square_expand (v := v) hJ hx (-(v (Sum.inl 0))) u
      rw [hq] at h; nlinarith
    have hPS : 0 < PP a x / SS a x := div_pos (PP_pos hx) (SS_pos hx)
    have h2 : drv a x v + v (Sum.inl 0) ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have h := h1 ((drv a x v + v (Sum.inl 0)) / (PP a x / SS a x))
      have e : ((drv a x v + v (Sum.inl 0)) / (PP a x / SS a x)) ^ 2 * (PP a x / SS a x)
          = (drv a x v + v (Sum.inl 0)) / (PP a x / SS a x) * (drv a x v + v (Sum.inl 0)) := by
        field_simp
      rw [e] at h
      have : 0 < (drv a x v + v (Sum.inl 0)) / (PP a x / SS a x) * (drv a x v + v (Sum.inl 0)) := by positivity
      nlinarith
    nlinarith

end OneWay

/-- `x^{m+1} − y^{m+1} ≤ (m + 1) x^m (x − y)` for `0 ≤ y ≤ x`. -/
theorem pow_sub_le {p q : ℝ} (hq : 0 ≤ q) (hpq : q ≤ p) (m : ℕ) :
    p ^ (m + 1) - q ^ (m + 1) ≤ (m + 1) * p ^ m * (p - q) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp : 0 ≤ p := hq.trans hpq
    have h1 : q ^ (m + 1) ≤ p ^ (m + 1) := pow_le_pow_left₀ hq hpq _
    have h2 := mul_le_mul_of_nonneg_left ih hp
    have h3 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hpq)
    push_cast
    calc p ^ (m + 1 + 1) - q ^ (m + 1 + 1) = p * (p ^ (m + 1) - q ^ (m + 1)) + q ^ (m + 1) * (p - q) := by ring
      _ ≤ p * ((m + 1) * p ^ m * (p - q)) + p ^ (m + 1) * (p - q) := add_le_add h2 h3
      _ = (m + 1 + 1) * p ^ (m + 1) * (p - q) := by ring

/-- Beyond a root `r₊`, `XX(r)/(P^m S) ≤ 2 (m + 1)/r₊ · (r − r₊)`. -/
theorem XX_le (hμ : 0 ≤ μ) (hx : x ∈ dom a) {rp : ℝ} (hrp : 0 < rp) (h0 : XX m μ a rp = 0) (hr : rp ≤ rr a x) :
    XX m μ a (rr a x) / (PP a x ^ m * SS a x) ≤ 2 * (m + 1) / rp * (rr a x - rp) := by
  have hP := PP_pos hx
  have hS := SS_pos hx
  have hr0 : 0 < rr a x := hx
  have hd : 0 ≤ rr a x - rp := sub_nonneg.2 hr
  have h1 : XX m μ a (rr a x) ≤ (m + 1) * PP a x ^ m * (2 * rr a x * (rr a x - rp)) := by
    have hle : rp ^ 2 + a ^ 2 ≤ PP a x := by unfold PP; nlinarith
    have h2 := pow_sub_le (by positivity) hle m
    have h3 : PP a x - (rp ^ 2 + a ^ 2) ≤ 2 * rr a x * (rr a x - rp) := by unfold PP; nlinarith
    have h4 : (m + 1) * PP a x ^ m * (PP a x - (rp ^ 2 + a ^ 2)) ≤ (m + 1) * PP a x ^ m * (2 * rr a x * (rr a x - rp)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : XX m μ a (rr a x) = PP a x ^ (m + 1) - (rp ^ 2 + a ^ 2) ^ (m + 1) - μ * (rr a x - rp) := by
      unfold XX at h0 ⊢; unfold PP; linear_combination h0
    have h6 := mul_nonneg hμ hd
    linarith
  rw [div_le_iff₀ (by positivity)]
  refine h1.trans ?_
  have h2 : rr a x ≤ SS a x / rp := by
    rw [le_div_iff₀ hrp]; unfold SS; nlinarith [sq_nonneg (a * cc a x)]
  have h3 : 0 ≤ 2 * (m + 1) * PP a x ^ m * (rr a x - rp) := by positivity
  calc (m + 1) * PP a x ^ m * (2 * rr a x * (rr a x - rp)) = 2 * (m + 1) * PP a x ^ m * (rr a x - rp) * rr a x := by ring
    _ ≤ 2 * (m + 1) * PP a x ^ m * (rr a x - rp) * (SS a x / rp) := mul_le_mul_of_nonneg_left h2 h3
    _ = 2 * (m + 1) / rp * (rr a x - rp) * (PP a x ^ m * SS a x) := by ring

/-- **Nothing gets out.** A future-directed causal curve that starts at `r ≤ r₊`, where `r₊ > 0` is a zero of the horizon
function, stays at `r ≤ r₊`. -/
theorem trapped (hJ : IsRot J) (hμ : 0 ≤ μ) {rp : ℝ} (hrp : 0 < rp) (h0 : XX m μ a rp = 0)
    {γ w : ℝ → Ix n → ℝ} {T : ℝ} (hγ : FutureCurve (mp m μ a J) (dom a) γ w T) (hstart : rr a (γ 0) ≤ rp) :
    ∀ s ∈ Icc 0 T, rr a (γ s) ≤ rp := by
  intro s1 hs1
  by_contra hcon
  push Not at hcon
  have hγc : ContinuousOn γ (Icc 0 T) := fun s hs => (hγ.deriv s hs).continuousWithinAt
  have hrc : ContinuousOn (fun s => rr a (γ s)) (Icc 0 T) := continuous_rr.comp_continuousOn hγc
  -- a bound for `k(v)` along the curve
  have hkc : ContinuousOn (fun s => kv a J (γ s) (w s)) (Icc 0 T) := by
    unfold kv
    refine continuousOn_finsetSum _ fun α _ => ContinuousOn.mul ?_ ?_
    · intro s hs
      exact ((contDiffAt_kk (N := 0) (hγ.mem s hs) α).continuousAt.comp_continuousWithinAt (hγc s hs))
    · exact fun s hs => (continuous_apply α).continuousAt.comp_continuousWithinAt (hγ.cont s hs)
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hkc).bddAbove
  have hM' : ∀ s ∈ Icc 0 T, kv a J (γ s) (w s) ≤ M := fun s hs => hM ⟨s, hs, rfl⟩
  -- the last time at or below `r₊`
  have hsub : Icc 0 s1 ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs1.2
  have hcomp : IsCompact (Icc 0 s1 ∩ (fun s => rr a (γ s)) ⁻¹' Iic rp) :=
    isCompact_Icc.of_isClosed_subset ((hrc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  obtain ⟨s0, ⟨hs0, hs0r⟩, hmax⟩ := hcomp.exists_isGreatest ⟨0, ⟨le_rfl, hs1.1⟩, hstart⟩
  have hlt : s0 < s1 := by
    rcases hs0.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hs0r; exact absurd hs0r (not_le.2 hcon)
  have habove : ∀ s ∈ Ioc s0 s1, rp < rr a (γ s) := by
    intro s hs
    by_contra h
    push Not at h
    exact absurd (hmax ⟨⟨hs0.1.trans hs.1.le, hs.2⟩, h⟩) (not_le.2 hs.1)
  -- the derivative of `r` along the curve
  have hder : ∀ s ∈ Ioo s0 s1, HasDerivAt (fun s => rr a (γ s)) (drv a (γ s) (w s)) s := by
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs0.1.trans hs.1.le, hs.2.le.trans hs1.2⟩
    have h1 : HasDerivAt γ (w s) s := (hγ.deriv s hsT).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt hs0.1 hs.1) (lt_of_lt_of_le hs.2 hs1.2))
    have h2 : HasFDerivAt (rr a) (lform (Dr a (γ s))) (γ s) := hasPD_rr (hγ.mem s hsT)
    have h3 := h2.comp_hasDerivAt s h1
    rw [lform_apply] at h3
    exact h3
  set C : ℝ := (m + 1) / rp * max M 0 with hC
  have hbound : ∀ s ∈ Ioo s0 s1, drv a (γ s) (w s) ≤ C * (rr a (γ s) - rp) := by
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs0.1.trans hs.1.le, hs.2.le.trans hs1.2⟩
    have hxs := hγ.mem s hsT
    have hr := (habove s ⟨hs.1, hs.2.le⟩).le
    have h1 := dr_le hJ hxs hμ (hγ.causal s hsT) (hγ.future s hsT)
    have h2 := kv_nonneg hJ hxs hμ (hγ.causal s hsT) (hγ.future s hsT)
    rw [PS_sub_HH hxs] at h1
    have h3 := XX_le (m := m) hμ hxs hrp h0 hr
    have h4 := mul_le_mul_of_nonneg_left h3 h2
    have h5 : kv a J (γ s) (w s) ≤ max M 0 := (hM' s hsT).trans (le_max_left _ _)
    have h6 : 0 ≤ 2 * ((m : ℝ) + 1) / rp * (rr a (γ s) - rp) := mul_nonneg (by positivity) (sub_nonneg.2 hr)
    have h7 := mul_le_mul_of_nonneg_right h5 h6
    have h8 : max M 0 * (2 * ((m : ℝ) + 1) / rp * (rr a (γ s) - rp)) = 2 * (C * (rr a (γ s) - rp)) := by rw [hC]; ring
    linarith
  -- Gronwall
  have hexp : ∀ s, HasDerivAt (fun s => Real.exp (-C * s)) (Real.exp (-C * s) * -C) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul (-C)).exp
  have hF : ∀ s ∈ Ioo s0 s1, HasDerivAt (fun s => (rr a (γ s) - rp) * Real.exp (-C * s))
      (drv a (γ s) (w s) * Real.exp (-C * s) + (rr a (γ s) - rp) * (Real.exp (-C * s) * -C)) s :=
    fun s hs => ((hder s hs).sub_const rp).mul (hexp s)
  have hanti : AntitoneOn (fun s => (rr a (γ s) - rp) * Real.exp (-C * s)) (Icc s0 s1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · exact ((hrc.mono (Icc_subset_Icc hs0.1 hs1.2)).sub continuousOn_const).mul (by fun_prop)
    · rw [interior_Icc]; exact fun s hs => (hF s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hF s hs).deriv]
      have h1 := hbound s hs
      have h2 := Real.exp_pos (-C * s)
      have h3 := mul_le_mul_of_nonneg_right h1 h2.le
      nlinarith
  have hend := hanti (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt.le
  have h1 : 0 < (rr a (γ s1) - rp) * Real.exp (-C * s1) := mul_pos (sub_pos.2 hcon) (Real.exp_pos _)
  have h2 : (rr a (γ s0) - rp) * Real.exp (-C * s0) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hs0r) (Real.exp_pos _).le
  simp only at hend
  linarith

end RH.MPHole
