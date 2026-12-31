import Vendor.Whole.Dec30.EinsteinLimit.OnlyDefs

/-!
# The lowest energy of the lattice is bounded in the units of the classical lattice

`EnergyLe` counts the energy from the lowest one. **`lowest_le`**: as long as `ħ (n + 1)⁴⁸` is small, `ħ · rate · λ₀ ≤ C`, for all `n`, all `ħ` and all times after `σ`. The proof puts a round packet on the configuration in which all points sit at `1/4 + 2i` (`energy_packet`).
So the whole energy of the states of the third demand is bounded: `energy_total`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology InnerProductSpace

/-- The lowest eigenvalue is at most the energy of any state. -/
theorem lamN_mul_le {κ : Type*} (T : WaveSystem κ) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (q : QN (n + 1)) : lamN T (n + 1) 0 ε * ‖embN (n + 1) q‖ ^ 2 ≤ energyN (n + 1) ε q := by
  have := enN_nonneg T n hε q
  rw [enN] at this
  linarith

/-- The point at which the packet sits. -/
def restPt : ℂ := ⟨1 / 4, 2⟩

theorem rest_ball {N : ℕ} {r : ℝ} (hr : r ≤ 1 / 8) : Metric.closedBall (fun _ : Fin N => restPt) r ⊆ tc N := fun ζ hζ i => by
  rw [Metric.mem_closedBall, dist_eq_norm] at hζ
  have h1 := (norm_le_pi_norm (ζ - fun _ => restPt) i).trans (hζ.trans hr)
  have h2 := (Complex.abs_re_le_norm _).trans h1
  have h3 := (Complex.abs_im_le_norm _).trans h1
  simp only [Pi.sub_apply, Complex.sub_re, Complex.sub_im, restPt] at h2 h3
  rw [abs_le] at h2 h3
  refine ⟨by linarith, by linarith, ?_, by linarith⟩
  rw [Complex.normSq_apply]
  nlinarith

/-- The data of the packet at rest: no momentum, the width `i`. -/
def restData (N : ℕ) : Data N := (0, 0, fun _ => 0, fun i j => if i = j then Complex.I else 0, fun _ => restPt)

theorem norm_restPt : ‖restPt‖ ≤ 3 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  norm_num [restPt, abs_of_pos]

theorem lowest_le {L σ : ℝ} (hL : 0 < L) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ {κ : Type*} (T : WaveSystem κ) (n : ℕ) (ħ t : ℝ), 0 < ħ → ħ * ((n : ℝ) + 1) ^ 48 ≤ c → σ ≤ t →
    ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t * lamN T (n + 1) 0 (eps (gRen (fun _ _ => 1) ħ) n t) ≤ C := by
  obtain ⟨b₀, hb₀, hcut⟩ := exists_cutoff_poly
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = 27 + 4 * (8 ^ 5 * b₀) := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  refine ⟨8 * Real.exp 1 ^ 2 * K₂ ^ 2 / L + Real.exp (-2 * σ) / (8 * L), 1 / 3072, by positivity, by norm_num, fun T n ħ t hħ hsmall ht => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (n : ℝ) + 1 := ⟨_, rfl⟩
  rw [← hm] at hsmall
  have hm1 : 1 ≤ m := by rw [hm]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm0 : 0 < m := by linarith
  have e0 : ((n + 1 : ℕ) : ℝ) = m := by rw [hm]; push_cast; ring
  have hpow : ∀ k ≤ 48, ħ * m ^ k ≤ 1 / 3072 := fun k hk => (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 hk) hħ.le).trans hsmall
  have hħ1 : ħ ≤ 1 := by have := hpow 0 (by norm_num); rw [pow_zero, mul_one] at this; linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / (8 * m) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr8 : r ≤ 1 / 8 := by rw [hr]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨χ, hχ⟩ := hcut (n + 1) r (Nat.le_add_left 1 n) hr0 (by linarith)
  have eB : b₀ * ((n + 1 : ℕ) : ℝ) / r ^ 5 = 8 ^ 5 * b₀ * m ^ 6 := by rw [e0, hr]; field_simp
  rw [eB] at hχ
  have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hin : Metric.closedBall (restData (n + 1)).2.2.2.2 r ⊆ tc (n + 1) := rest_ball hr8
  have hpos : ∀ v : Fin (n + 1) × Bool → ℝ, 1 * ∑ j, v j ^ 2 ≤ ∑ i, ∑ j, v i * ((restData (n + 1)).2.2.2.1 i j).im * v j := fun v => by
    rw [one_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [restData, Ne.symm hj]) fun h => absurd (Finset.mem_univ i) h]
    simp only [restData, if_true, Complex.I_im, mul_one]
    exact (pow_two _).le
  have hħr : 8 * Real.exp 1 * (((n + 1 : ℕ) : ℝ) + 1) * ħ ≤ 1 * r ^ 2 := by
    rw [e0, hr, one_mul, div_pow, one_pow, le_div_iff₀ (by positivity)]
    have h1 := hpow 3 (by norm_num)
    have h2 : m ^ 2 ≤ m ^ 3 := pow_le_pow_right₀ hm1 (by norm_num)
    calc 8 * Real.exp 1 * (m + 1) * ħ * (8 * m) ^ 2 = 512 * Real.exp 1 * (ħ * (m ^ 3 + m ^ 2)) := by ring
      _ ≤ 512 * 3 * (ħ * (m ^ 3 + m ^ 3)) := by gcongr
      _ = 3072 * (ħ * m ^ 3) := by ring
      _ ≤ 1 := by linarith
  have hrN : 8 * ((n + 1 : ℕ) : ℝ) * r ≤ 1 := by rw [e0, hr]; exact le_of_eq (by field_simp)
  have hε : 0 ≤ Real.exp (-2 * t) / ħ ^ 2 := by positivity
  have h := energy_packet (A := 3) hχ hr0 (Nat.le_add_left 1 n) hħ hħ1 (by norm_num) (u := restData (n + 1)) (by simp [restData]) one_pos hpos hin hħr hrN
    ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun _ => norm_restPt) (fun j => by simp [restData]) (fun i j => by simp only [restData]; split_ifs <;> simp) (fun i j => by simp only [restData, eq_comm])
    (s := 0) (fun i => by simp [restData]) hε
  obtain ⟨F, hF⟩ : ∃ F : Core (n + 1), F = ⟨pkF ħ χ (restData (n + 1)), core_pkF ħ hχ _ hin⟩ := ⟨_, rfl⟩
  rw [← hF] at h
  have eF : pkS ħ hχ (restData (n + 1)) = embN (n + 1) (toQ F) := by rw [hF]; rfl
  -- the packet is not zero
  have hne : 0 < ‖pkS ħ hχ (restData (n + 1))‖ ^ 2 := by
    refine pow_pos (norm_pos_iff.2 fun h0 => ?_) 2
    have h1 := packet_ge hχ hr0 (Nat.le_add_left 1 n) hħ (u := restData (n + 1)) (by simp [restData]) one_pos hpos hin hħr
    rw [h0, norm_zero] at h1
    have h4 : ENNReal.ofReal (Real.exp (-2 * (restData (n + 1)).2.1.im)) * gI (qF (restData (n + 1)).2.2.2.1) (1 / ħ) = 0 := by simpa using h1
    exact (gI_pos (isForm2_qF one_pos hpos) (1 / ħ)).ne' ((mul_eq_zero.1 h4).resolve_left (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
  have hε' : eps (gRen (fun _ _ => 1) ħ) n t = Real.exp (-2 * t) / ħ ^ 2 := by rw [gRen_eps n (by simpa using hħ.le), mul_one]
  have hρ : ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t = m / (2 * L) * ħ ^ 2 := by rw [gRen_rate n (by simpa using hħ) hL, hm]; ring
  rw [hε', hρ]
  have h2 := lamN_mul_le T n hε (toQ F)
  rw [← eF] at h2
  have hcard : ((Fintype.card (Fin (n + 1) × Bool) : ℕ) : ℝ) = 2 * m := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast; rw [hm]; ring
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 3 + (3 + 1) * (2 * m * 3 + 8 ^ 5 * b₀ * m ^ 6) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hKle : K ≤ K₂ * m ^ 6 := by
    have p0 : 1 ≤ m ^ 6 := one_le_pow₀ hm1
    have p1 : m ≤ m ^ 6 := le_self_pow₀ hm1 (by norm_num)
    rw [hK, hK₂]; linarith
  rw [hcard, e0] at h
  have hw : ħ ^ 2 * (Real.exp (-2 * t) / ħ ^ 2) = Real.exp (-2 * t) := by field_simp
  rw [hw, ← hK] at h
  have hsum : ∑ j : Fin (n + 1) × Bool, (4 * Real.exp 1 * (((restData (n + 1)).2.2.2.2 j.1).im * |(restData (n + 1)).2.2.1 j|) ^ 2 + 4 * Real.exp 1 ^ 2 * K ^ 2 * ħ * (m + 1) / 1) =
      2 * m * (4 * Real.exp 1 ^ 2 * K ^ 2 * ħ * (m + 1)) := by
    simp only [restData, abs_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, div_one]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  rw [hsum] at h
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ‖pkS ħ hχ (restData (n + 1))‖ ^ 2 := ⟨_, rfl⟩
  rw [← hY] at h h2 hne
  have h3 : ħ ^ 2 * lamN T (n + 1) 0 (Real.exp (-2 * t) / ħ ^ 2) ≤ 2 * m * (4 * Real.exp 1 ^ 2 * K ^ 2 * ħ * (m + 1)) + Real.exp (-2 * t) * (4 * m * (0 + 2 * r) ^ 2) := by
    refine le_of_mul_le_mul_right ?_ hne
    calc _ = ħ ^ 2 * (lamN T (n + 1) 0 (Real.exp (-2 * t) / ħ ^ 2) * Y) := by ring
      _ ≤ ħ ^ 2 * energyN (n + 1) (Real.exp (-2 * t) / ħ ^ 2) (toQ F) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := h
  have k1 : K ^ 2 ≤ (K₂ * m ^ 6) ^ 2 := pow_le_pow_left₀ hK0 hKle 2
  have k2 : m + 1 ≤ 2 * m := by linarith
  have k3 : Real.exp (-2 * t) ≤ Real.exp (-2 * σ) := Real.exp_le_exp.2 (by linarith)
  have k4 : ħ * m ^ 15 ≤ 1 := (hpow 15 (by norm_num)).trans (by norm_num)
  calc m / (2 * L) * ħ ^ 2 * lamN T (n + 1) 0 (Real.exp (-2 * t) / ħ ^ 2) = m / (2 * L) * (ħ ^ 2 * lamN T (n + 1) 0 (Real.exp (-2 * t) / ħ ^ 2)) := by ring
    _ ≤ m / (2 * L) * (2 * m * (4 * Real.exp 1 ^ 2 * K ^ 2 * ħ * (m + 1)) + Real.exp (-2 * t) * (4 * m * (0 + 2 * r) ^ 2)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ m / (2 * L) * (2 * m * (4 * Real.exp 1 ^ 2 * (K₂ * m ^ 6) ^ 2 * ħ * (2 * m)) + Real.exp (-2 * σ) * (4 * m * (0 + 2 * r) ^ 2)) := by gcongr
    _ = 8 * Real.exp 1 ^ 2 * K₂ ^ 2 / L * (ħ * m ^ 15) + Real.exp (-2 * σ) / (8 * L) := by rw [hr]; field_simp; ring
    _ ≤ 8 * Real.exp 1 ^ 2 * K₂ ^ 2 / L * 1 + Real.exp (-2 * σ) / (8 * L) := by gcongr
    _ = _ := by ring

/-- **The whole energy of the states of the demands is bounded**: the energy above the lowest one, and the lowest one. -/
theorem energy_total {κ : Type*} (T : WaveSystem κ) {L ħ t E C : ℝ} {n : ℕ} {y : HN (n + 1)} (hy : ‖y‖ = 1) (h : EnergyLe T L ħ n t E y)
    (hC : ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t * lamN T (n + 1) 0 (eps (gRen (fun _ _ => 1) ħ) n t) ≤ C) :
    ∃ q : QN (n + 1), embN (n + 1) q = y ∧ ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t * energyN (n + 1) (eps (gRen (fun _ _ => 1) ħ) n t) q ≤ E + C := by
  obtain ⟨q, h1, h2⟩ := h
  refine ⟨q, h1, ?_⟩
  rw [enN, h1, hy, one_pow, mul_one, mul_sub] at h2
  linarith

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.lowest_le
#print axioms RH.GravityLaw.EinsteinLimit.energy_total
