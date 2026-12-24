import Vendor.Whole.Dec24.GravityLaw.ManyPoints.StateSymmetry

/-!
# The diagonal Hecke operators do not preserve the extensions of states

A state of `N` points on the table is the same as its extension `extN F` to the half planes, which is odd in each point.

* `extN_vol_ae`: states that agree almost everywhere on the table have extensions that agree almost everywhere.
* `heckeDiag_not_state`: there is a state `F` of two points for which the diagonal `T_3` of `extN F` is not almost
  everywhere the extension of any state.

On the proof path: the diagonal Hecke operators commute with the coupled differential expression on the half planes
(`hamH_heckeDiag`), but they take the functions of the state space out of it; restricted to the table they are the operators
`heckeAll`, which do not commute with the coupled Hamiltonian (`heckeAll_not_commutes`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.HeckeTau

open scoped Topology

variable {N : ℕ}

/-- The hyperbolic volume of `N` points of the half plane. -/
abbrev muV (N : ℕ) : Measure (Fin N → ℍ) := Measure.pi fun _ => (volume : Measure ℍ)

theorem mp_pi {φ : Fin N → ℍ → ℍ} (h : ∀ k, MeasurePreserving (φ k) (volume : Measure ℍ) volume) :
    MeasurePreserving (fun (z : Fin N → ℍ) k => φ k (z k)) (muV N) (muV N) := measurePreserving_pi _ _ h

/-- **States that agree almost everywhere have extensions that agree almost everywhere.** -/
theorem extN_vol_ae {F G : (Fin N → ℍ) → ℂ} (h : F =ᵐ[muN N] G) : extN F =ᵐ[muV N] extN G := by
  have h0 : muN N = (muV N).restrict (Set.pi univ fun _ => tile) := (Measure.restrict_pi_pi _ _).symm
  have h1 : ∀ᵐ z ∂muV N, z ∈ Set.pi univ (fun _ : Fin N => tile) → F z = G z := by
    rw [h0] at h
    exact (ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_tile)).1 h
  have h2 : ∀ c : Fin N → W, ∀ᵐ z ∂muV N, (fun k => c k • z k) ∈ Set.pi univ (fun _ : Fin N => tile) →
      F (fun k => c k • z k) = G fun k => c k • z k := fun c =>
    (mp_pi (φ := fun k w => c k • w) fun k => measurePreserving_smul (c k) volume).quasiMeasurePreserving.ae h1
  filter_upwards [ae_all_iff.2 h2] with z hz
  by_cases hg : ∀ k, Good (z k)
  · choose c hc using hg
    have e : (fun k => foldT (z k)) = fun k => c k • z k := funext fun k => foldT_of_mem (hc k)
    rw [extN, extN, e, hz c fun k _ => hc k]
  · push Not at hg
    obtain ⟨k, hk⟩ := hg
    have h0 : ∏ k, sgT (z k) = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (by rw [sgT, ext_of_not hk])
    rw [extN, extN, h0, zero_mul, zero_mul]

theorem heckeDiag_vol_ae (p : ℕ) [Fact p.Prime] {F G : (Fin N → ℍ) → ℂ} (h : F =ᵐ[muV N] G) :
    heckeDiag p F =ᵐ[muV N] heckeDiag p G := by
  have h1 : ∀ k : ℕ, ∀ᵐ z ∂muV N, F (fun j => rgen p k (z j)) = G fun j => rgen p k (z j) := fun k => by
    refine (mp_pi (φ := fun _ => rgen p k) fun _ => ?_).quasiMeasurePreserving.ae h
    by_cases hk : k = p
    · rw [show rgen p k = gen (pp p) 1 0 from funext fun z => by rw [rgen, if_pos hk, up_eq]]
      exact measurePreserving_gen _ _ _
    · rw [show rgen p k = gen 1 (pp p) k from funext fun z => by rw [rgen, if_neg hk, down_eq]]
      exact measurePreserving_gen _ _ _
  filter_upwards [ae_all_iff.2 h1] with z hz
  rw [heckeDiag_eq_sum, heckeDiag_eq_sum]
  exact Finset.sum_congr rfl fun k _ => hz k

theorem rgen_re_down (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k < p) (w : ℍ) : (rgen p k w).re = (w.re + k) / p := by
  rw [rgen, if_neg hk.ne]
  have h := congrArg Complex.re (coe_down p k w)
  have e : ((w : ℂ) + (k : ℤ)) / (p : ℂ) = (((w.re + k) / p : ℝ) : ℂ) + ((w.im / p : ℝ) : ℂ) * Complex.I := by
    rw [← coe_xy w]; push_cast; ring
  rw [e] at h
  simpa using h

/-- The set of configurations of the example: near `(1/3 + 10i/3, 13/30 + 10i/3)`. -/
def boxB : Set (Fin 2 → ℍ) := {v | (17 / 60 < (v 0).re ∧ (v 0).re < 23 / 60) ∧ (v 0).im < 5 ∧
  (23 / 60 < (v 1).re ∧ (v 1).re < 29 / 60) ∧ (v 1).im < 5}

theorem isOpen_boxB : IsOpen boxB := by
  have c0 : ∀ i, Continuous fun v : Fin 2 → ℍ => (v i).re := fun i => continuous_re.comp (continuous_apply i)
  have c1 : ∀ i, Continuous fun v : Fin 2 → ℍ => (v i).im := fun i => continuous_im.comp (continuous_apply i)
  exact ((isOpen_lt continuous_const (c0 0)).inter (isOpen_lt (c0 0) continuous_const)).inter
    ((isOpen_lt (c1 0) continuous_const).inter (((isOpen_lt continuous_const (c0 1)).inter
      (isOpen_lt (c0 1) continuous_const)).inter (isOpen_lt (c1 1) continuous_const)))

/-- Configurations with the first point near the wall `x = 0`, on both sides of it, and the second in the table. -/
def nearW : Set (Fin 2 → ℍ) := {z | (-(1 / 10) < (z 0).re ∧ (z 0).re < 1 / 10) ∧ (9 < (z 0).im ∧ (z 0).im < 11) ∧
  (1 / 5 < (z 1).re ∧ (z 1).re < 2 / 5) ∧ (9 < (z 1).im ∧ (z 1).im < 11)}

theorem isOpen_nearW : IsOpen nearW := by
  have c0 : ∀ i, Continuous fun v : Fin 2 → ℍ => (v i).re := fun i => continuous_re.comp (continuous_apply i)
  have c1 : ∀ i, Continuous fun v : Fin 2 → ℍ => (v i).im := fun i => continuous_im.comp (continuous_apply i)
  exact ((isOpen_lt continuous_const (c0 0)).inter (isOpen_lt (c0 0) continuous_const)).inter
    (((isOpen_lt continuous_const (c1 0)).inter (isOpen_lt (c1 0) continuous_const)).inter
      (((isOpen_lt continuous_const (c0 1)).inter (isOpen_lt (c0 1) continuous_const)).inter
        ((isOpen_lt continuous_const (c1 1)).inter (isOpen_lt (c1 1) continuous_const))))

/-- Near the wall the diagonal `T_3` of the extension of the indicator of `boxB` is `1`, on both sides. -/
theorem hecke_box {z : Fin 2 → ℍ} (hz : z ∈ nearW) : heckeDiag 3 (extN (boxB.indicator fun _ => (1 : ℂ))) z = 1 := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, a7, a8⟩ := hz
  set f : (Fin 2 → ℍ) → ℂ := boxB.indicator fun _ => 1 with hf
  have re' : ∀ {k : ℕ}, k < 3 → ∀ w : ℍ, (rgen 3 k w).re = (w.re + k) / 3 := fun hk w => by
    have := rgen_re_down 3 hk w; exact_mod_cast this
  have im' : ∀ {k : ℕ}, k < 3 → ∀ w : ℍ, (rgen 3 k w).im = w.im / 3 := fun hk w => by
    have := rgen_im_down 3 hk w; exact_mod_cast this
  -- the coordinate `i` decides that the extension vanishes
  have key : ∀ (v : Fin 2 → ℍ) (i : Fin 2), 1 < (v i).im → (∀ (u : Fin 2 → ℍ) (n : ℤ), 0 < (u i).re → (u i).re < 1 / 2 →
      (u i).im = (v i).im → ((u i).re = (v i).re - n ∨ (u i).re = n - (v i).re) → u ∉ boxB) → extN f v = 0 := by
    intro v i h1 h2
    have e := extN_update f v i (v i)
    rw [Function.update_eq_self] at e
    rw [e]
    refine ext_high' h1 fun t ht n hi hr => ?_
    rw [hf, indicator_of_notMem, mul_zero]
    exact h2 _ n (by rw [Function.update_self]; exact ht.1) (by rw [Function.update_self]; exact ht.2.1)
      (by rw [Function.update_self]; exact hi) (by rw [Function.update_self]; exact hr)
  have t3 : extN f (fun j => rgen 3 3 (z j)) = 0 := by
    refine key _ 0 ?_ fun u n _ _ h3 _ hu => ?_
    · show 1 < (rgen 3 3 (z 0)).im
      rw [rgen_im_up]; push_cast; linarith
    · have h4 := hu.2.1
      have h5 : (rgen 3 3 (z 0)).im = ((3 : ℕ) : ℝ) * (z 0).im := rgen_im_up 3 (z 0)
      rw [h3, h5] at h4
      push_cast at h4
      linarith
  have t0 : extN f (fun j => rgen 3 0 (z j)) = 0 := by
    refine key _ 0 ?_ fun u n _ _ _ h4 hu => ?_
    · show 1 < (rgen 3 0 (z 0)).im
      rw [im' (by norm_num)]; linarith
    · have h5 := hu.1.1
      have h6 := hu.1.2
      simp only [re' (show 0 < 3 by norm_num)] at h4
      push_cast at h4
      have h7 : (n : ℝ) < 1 ∧ (-1 : ℝ) < n ∧ (n : ℝ) ≠ 0 := by
        rcases h4 with h4 | h4 <;> refine ⟨by linarith, by linarith, fun h0 => ?_⟩ <;> rw [h0] at h4 <;> linarith
      have h8 : n < 1 := by exact_mod_cast h7.1
      have h9 : -1 < n := by exact_mod_cast h7.2.1
      exact h7.2.2 (by exact_mod_cast (show n = 0 by omega))
  have t2 : extN f (fun j => rgen 3 2 (z j)) = 0 := by
    refine key _ 1 ?_ fun u n _ _ _ h4 hu => ?_
    · show 1 < (rgen 3 2 (z 1)).im
      rw [im' (by norm_num)]; linarith
    · have h5 := hu.2.2.1.1
      have h6 := hu.2.2.1.2
      simp only [re' (show 2 < 3 by norm_num)] at h4
      push_cast at h4
      have h7 : (n : ℝ) < 2 ∧ (-1 : ℝ) < n ∧ (n : ℝ) ≠ 0 ∧ (n : ℝ) ≠ 1 := by
        rcases h4 with h4 | h4 <;> refine ⟨by linarith, by linarith, fun h0 => ?_, fun h0 => ?_⟩ <;> rw [h0] at h4 <;>
          linarith
      have h8 : n < 2 := by exact_mod_cast h7.1
      have h9 : -1 < n := by exact_mod_cast h7.2.1
      rcases (show n = 0 ∨ n = 1 by omega) with h | h
      · exact h7.2.2.1 (by exact_mod_cast h)
      · exact h7.2.2.2 (by exact_mod_cast h)
  have t1 : extN f (fun j => rgen 3 1 (z j)) = 1 := by
    have r0 := re' (show 1 < 3 by norm_num) (z 0)
    have r1 := re' (show 1 < 3 by norm_num) (z 1)
    have i0 := im' (show 1 < 3 by norm_num) (z 0)
    have i1 := im' (show 1 < 3 by norm_num) (z 1)
    push_cast at r0 r1
    have hm : ∀ j, rgen 3 1 (z j) ∈ tile := Fin.forall_fin_two.2
      ⟨mem_tile_of (by rw [r0]; linarith) (by rw [r0]; linarith) (by rw [i0]; linarith),
        mem_tile_of (by rw [r1]; linarith) (by rw [r1]; linarith) (by rw [i1]; linarith)⟩
    rw [extN_tile f hm, hf, indicator_of_mem]
    refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩ <;> simp only [r0, r1, i0, i1] <;> linarith
  rw [heckeDiag_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, t0, t1,
    t2, t3]
  norm_num

/-- **The diagonal Hecke operators do not act on the extensions of states**: there is a state `F` of two points such that
the diagonal `T_3` of its extension is not almost everywhere the extension of any state. -/
theorem heckeDiag_not_state : ∃ F : HN 2, ∀ F' : HN 2, ¬ heckeDiag 3 (extN F) =ᵐ[muV 2] extN F' := by
  let f : (Fin 2 → ℍ) → ℂ := boxB.indicator fun _ => 1
  have hf : MemLp f 2 (muN 2) := (memLp_const 1).indicator isOpen_boxB.measurableSet
  refine ⟨hf.toLp f, fun F' h => ?_⟩
  have h1 : heckeDiag 3 (extN f) =ᵐ[muV 2] extN F' :=
    (heckeDiag_vol_ae 3 (extN_vol_ae hf.coeFn_toLp)).symm.trans h
  obtain ⟨g, hg1, hg2⟩ := exists_W_J
  let φ : Fin 2 → ℍ → ℍ := ![fun w => g • w, id]
  have hφ : ∀ k, MeasurePreserving (φ k) (volume : Measure ℍ) volume := fun k => by
    fin_cases k
    · exact measurePreserving_smul g volume
    · exact MeasurePreserving.id _
  have h2 := (mp_pi hφ).quasiMeasurePreserving.ae h1
  have hflip : ∀ z : Fin 2 → ℍ, (fun k => φ k (z k)) = Function.update z 0 (g • z 0) := fun z => by
    funext k
    fin_cases k <;> simp [φ]
  have hodd : ∀ z : Fin 2 → ℍ, extN F' (Function.update z 0 (g • z 0)) = -extN F' z := fun z => by
    have := extN_oddEach (F' : (Fin 2 → ℍ) → ℂ) 0 z g (z 0)
    simp only [Function.update_eq_self] at this
    rw [this, hg1]; push_cast; ring
  have hpos : 0 < muV 2 nearW := by
    refine isOpen_nearW.measure_pos _ ⟨![ptH 0 (show (0 : ℝ) < 10 by norm_num), ptH (3 / 10) (show (0 : ℝ) < 10 by norm_num)], ?_⟩
    simp only [nearW, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, ptH_re, ptH_im]
    norm_num
  refine hpos.ne' (measure_mono_null (fun z hz => ?_) (ae_iff.1 (h1.and h2)))
  rintro ⟨k1, k2⟩
  have hz' : Function.update z 0 (g • z 0) ∈ nearW := by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hz
    refine ⟨?_, ?_, ?_⟩
    · rw [Function.update_self, hg2, J_re]; exact ⟨by linarith, by linarith⟩
    · rw [Function.update_self, hg2, J_im]; exact a3
    · rw [Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]; exact a4
  rw [hflip, hecke_box hz', hodd] at k2
  rw [hecke_box hz] at k1
  rw [← k1] at k2
  norm_num at k2

end RH.GravityLaw.ManyPoints
