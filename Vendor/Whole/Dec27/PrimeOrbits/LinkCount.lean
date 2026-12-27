import Vendor.Whole.Dec25.PatchGap.HeatL2

/-!
# States counted by the links that carry spin

Tom, 2026-12-27: "there is no wave down here is all plank orbits spins think about that"; "trust me chase this.. I can see it".

`G` a compact group with its Haar probability `ν`, `I` a finite set of links, functions of `z : I → G`. `av i f` (`RH.PatchGap.av`) is the average over the link `i`: it keeps the part of `f` that carries no spin on `i`. `st w i f` is one step of a weight `w` on the link `i`.

* `One u`: on functions of one link of mean zero the step contracts by `u`. For `SU(2)` and Wilson's weight `u` is the ratio of spin `½` (`FirstOrbit.lean`).
* `sq_st_le`: one link of `f` splits into the part with no spin there and the part with spin, and only the second pays `u`.
* **`count_links`**: let `𝒢` be a class of functions kept by every average, in which a function that carries spin on fewer than `k` links is zero. Then the step on all the links contracts `𝒢` by `u^k`. One factor for each link that carries spin, in any volume.

Nothing here is a wave: no momentum, no length, only a count.

What was there: ym_gap's `YMGap/LinkCount.lean` (2026-11-21) has the count for a word of `k` links on the submission's slice, with the Doeblin letter `1 - e^{-2β}/linkZ` (`norm_prodOp_le_of_kernels`). It lists as not there Gauss's law on the count and the sharp letter. Those are `SliceOrbits.lean` and `FirstOrbit.lean`; this file is the count again on this pin, in the form they need: for a class of functions closed under the averages.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.PrimeOrbits

open MeasureTheory Function RH.PatchGap RH.SpectralWeight

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] {I : Type*} [Fintype I] [DecidableEq I]

/-- One step of the weight `w` on the link `i`. -/
def st (w : C(G, ℝ)) (i : I) (f : C(I → G, ℝ)) : C(I → G, ℝ) :=
  ⟨fun z => ∫ g, w g * f (update z i (g * z i)) ∂ν, by
    have h : Continuous (Function.uncurry fun (z : I → G) (g : G) => w g * f (update z i (g * z i))) := by
      refine (w.continuous.comp continuous_snd).mul (f.continuous.comp ?_)
      exact Continuous.update (A := fun _ : I => G) continuous_fst i (continuous_snd.mul ((continuous_apply i).comp continuous_fst))
    have h2 := continuous_parametric_integral_of_continuous (μ := ν) h isCompact_univ
    simpa using h2⟩

theorem st_apply (w : C(G, ℝ)) (i : I) (f : C(I → G, ℝ)) (z : I → G) : st ν w i f z = ∫ g, w g * f (update z i (g * z i)) ∂ν := rfl

theorem av_apply (i : I) (f : C(I → G, ℝ)) (z : I → G) : av ν i f z = ∫ g, f (update z i g) ∂ν := rfl

theorem cu (i : I) (z : I → G) : Continuous fun g => update z i g := continuous_const.update i continuous_id

theorem ig {φ : G → ℝ} (h : Continuous φ) : Integrable φ ν := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `∫ f²`. -/
def nrm (f : C(I → G, ℝ)) : ℝ := ∫ z, f z ^ 2 ∂pr ν I

theorem nrm_nonneg (f : C(I → G, ℝ)) : 0 ≤ nrm ν f := integral_nonneg fun _ => sq_nonneg _

/-! ### Averages and steps on different links commute -/

theorem av_sub (i : I) (f g : C(I → G, ℝ)) : av ν i (f - g) = av ν i f - av ν i g := by
  ext z
  show ∫ h, (f (update z i h) - g (update z i h)) ∂ν = (∫ h, f (update z i h) ∂ν) - ∫ h, g (update z i h) ∂ν
  exact integral_sub (ig ν (f.continuous.comp (cu i z))) (ig ν (g.continuous.comp (cu i z)))

theorem st_sub (w : C(G, ℝ)) (i : I) (f g : C(I → G, ℝ)) : st ν w i (f - g) = st ν w i f - st ν w i g := by
  ext z
  have c : ∀ f : C(I → G, ℝ), Integrable (fun h => w h * f (update z i (h * z i))) ν := fun f => ig ν (w.continuous.mul (f.continuous.comp ((cu i z).comp (continuous_id.mul continuous_const))))
  show ∫ h, w h * (f (update z i (h * z i)) - g (update z i (h * z i))) ∂ν = (∫ h, w h * f (update z i (h * z i)) ∂ν) - ∫ h, w h * g (update z i (h * z i)) ∂ν
  rw [← integral_sub (c f) (c g)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun h => by simp only [mul_sub])

theorem av_zero (i : I) : av ν i (0 : C(I → G, ℝ)) = 0 := by ext z; show ∫ _, (0 : ℝ) ∂ν = 0; simp

theorem av_of_free {i : I} {f : C(I → G, ℝ)} (h : Free i f) : av ν i f = f := by
  ext z
  show ∫ g, f (update z i g) ∂ν = f z
  simp only [show ∀ g, f (update z i g) = f z from fun g => h z g]
  simp

theorem av_idem (i : I) (f : C(I → G, ℝ)) : av ν i (av ν i f) = av ν i f := av_of_free ν (av_free ν i f)

theorem c2 {i j : I} (f : C(I → G, ℝ)) (z : I → G) : Continuous fun p : G × G => f (update (update z j p.1) i p.2) :=
  f.continuous.comp (Continuous.update (A := fun _ : I => G) ((cu j z).comp continuous_fst) i continuous_snd)

theorem av_comm {i j : I} (hij : i ≠ j) (f : C(I → G, ℝ)) : av ν j (av ν i f) = av ν i (av ν j f) := by
  ext z
  show ∫ h, ∫ g, f (update (update z j h) i g) ∂ν ∂ν = ∫ g, ∫ h, f (update (update z i g) j h) ∂ν ∂ν
  rw [integral_integral_swap ((c2 f z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp only [update_comm hij]

theorem av_st {i j : I} (hij : i ≠ j) (w : C(G, ℝ)) (f : C(I → G, ℝ)) : av ν j (st ν w i f) = st ν w i (av ν j f) := by
  ext z
  show ∫ h, ∫ g, w g * f (update (update z j h) i (g * update z j h i)) ∂ν ∂ν = ∫ g, w g * ∫ h, f (update (update z i (g * z i)) j h) ∂ν ∂ν
  have hc : Continuous fun p : G × G => w p.2 * f (update (update z j p.1) i (p.2 * z i)) :=
    (w.continuous.comp continuous_snd).mul ((c2 f z).comp (f := fun p : G × G => (p.1, p.2 * z i)) (by fun_prop))
  simp only [update_of_ne hij]
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp only [integral_const_mul, update_comm hij]

/-! ### One link -/

/-- The step on one link contracts functions of mean zero by `u`. -/
def One (w : C(G, ℝ)) (u : ℝ) : Prop := ∀ φ : C(G, ℝ), ∫ x, φ x ∂ν = 0 → ∫ x, (∫ g, w g * φ (g * x) ∂ν) ^ 2 ∂ν ≤ u ^ 2 * ∫ x, φ x ^ 2 ∂ν

variable {ν}

/-- The mean and the rest, on one link. -/
theorem one_split {w : C(G, ℝ)} {u : ℝ} (hw : ∫ g, w g ∂ν = 1) (h : One ν w u) (φ : C(G, ℝ)) :
    ∫ x, (∫ g, w g * φ (g * x) ∂ν) ^ 2 ∂ν ≤ (∫ x, φ x ∂ν) ^ 2 + u ^ 2 * ∫ x, (φ x - ∫ y, φ y ∂ν) ^ 2 ∂ν := by
  set c := ∫ x, φ x ∂ν with hc
  let ψ : C(G, ℝ) := φ - ContinuousMap.const G c
  have hψ : ∀ x, ψ x = φ x - c := fun x => rfl
  have h0 : ∫ x, ψ x ∂ν = 0 := by
    simp only [hψ]; rw [integral_sub (ig ν φ.continuous) (integrable_const _)]; simp [hc]
  have ci : ∀ (θ : C(G, ℝ)) (x : G), Integrable (fun g => w g * θ (g * x)) ν := fun θ x => ig ν (w.continuous.mul (θ.continuous.comp (continuous_id.mul continuous_const)))
  have hs : ∀ x, ∫ g, w g * φ (g * x) ∂ν = c + ∫ g, w g * ψ (g * x) ∂ν := fun x => by
    have e : ∀ g, w g * φ (g * x) = c * w g + w g * ψ (g * x) := fun g => by rw [hψ]; ring
    simp only [e]
    rw [integral_add ((ig ν w.continuous).const_mul c) (ci ψ x), integral_const_mul, hw, mul_one]
  have hcont : Continuous fun x => ∫ g, w g * ψ (g * x) ∂ν := by
    have h : Continuous (Function.uncurry fun (x : G) (g : G) => w g * ψ (g * x)) := (w.continuous.comp continuous_snd).mul (ψ.continuous.comp (continuous_snd.mul continuous_fst))
    simpa using continuous_parametric_integral_of_continuous (μ := ν) h isCompact_univ
  have hm : ∫ x, ∫ g, w g * ψ (g * x) ∂ν ∂ν = 0 := by
    have hc2 : Continuous fun p : G × G => w p.2 * ψ (p.2 * p.1) := (w.continuous.comp continuous_snd).mul (ψ.continuous.comp (continuous_snd.mul continuous_fst))
    rw [integral_integral_swap (hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp only [integral_const_mul, integral_mul_left_eq_self (μ := ν) (fun x => ψ x), h0, mul_zero, integral_zero]
  simp only [hs]
  have e : ∀ x, (c + ∫ g, w g * ψ (g * x) ∂ν) ^ 2 = c ^ 2 + 2 * c * (∫ g, w g * ψ (g * x) ∂ν) + (∫ g, w g * ψ (g * x) ∂ν) ^ 2 := fun x => by ring
  simp only [e]
  have i1 : Integrable (fun _ : G => c ^ 2) ν := integrable_const _
  have i2 : Integrable (fun x => 2 * c * (∫ g, w g * ψ (g * x) ∂ν)) ν := (ig ν hcont).const_mul _
  have i3 : Integrable (fun x => (∫ g, w g * ψ (g * x) ∂ν) ^ 2) ν := ig ν (hcont.pow 2)
  have i12 : Integrable (fun x => c ^ 2 + 2 * c * (∫ g, w g * ψ (g * x) ∂ν)) ν := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, hm]
  have := h ψ h0
  simp only [hψ] at this ⊢
  simpa using this

/-- **Only the part with spin on the link pays.** -/
theorem sq_st_le {w : C(G, ℝ)} {u : ℝ} (hw : ∫ g, w g ∂ν = 1) (h : One ν w u) (i : I) (f : C(I → G, ℝ)) : nrm ν (st ν w i f) ≤ nrm ν (av ν i f) + u ^ 2 * nrm ν (f - av ν i f) := by
  unfold nrm
  have hup := fun (F : C(I → G, ℝ)) => YMIRBasin.ConcreteLink.integral_pi_update (fun _ : I => ν) (fun z => F z ^ 2) (int_c ν (F.continuous.pow 2)) i
  rw [hup, hup, hup, ← integral_const_mul]
  have cF : ∀ F : C(I → G, ℝ), Continuous fun z => ∫ v, F (update z i v) ^ 2 ∂ν := fun F => cont_integral_update ν i (F.continuous.pow 2)
  rw [← integral_add (int_c ν (cF _)) ((int_c ν (cF _)).const_mul _)]
  refine integral_mono (int_c ν (cF _)) ((int_c ν (cF _)).add ((int_c ν (cF _)).const_mul _)) fun z => ?_
  let φ : C(G, ℝ) := ⟨fun x => f (update z i x), f.continuous.comp (cu i z)⟩
  have h1 := one_split hw h φ
  have e1 : ∀ v, st ν w i f (update z i v) = ∫ g, w g * φ (g * v) ∂ν := fun v => by
    rw [st_apply]; simp only [update_self, update_idem]; rfl
  have e2 : ∀ v, av ν i f (update z i v) = ∫ x, φ x ∂ν := fun v => by rw [av_apply]; simp only [update_idem]; rfl
  have e3 : ∀ v, (f - av ν i f) (update z i v) = φ v - ∫ x, φ x ∂ν := fun v => by rw [ContinuousMap.sub_apply, e2]; rfl
  show ∫ v, st ν w i f (update z i v) ^ 2 ∂ν ≤ (∫ v, av ν i f (update z i v) ^ 2 ∂ν) + u ^ 2 * ∫ v, (f - av ν i f) (update z i v) ^ 2 ∂ν
  simp only [e1, e2, e3]
  simpa using h1

/-- Pythagoras on one link. -/
theorem nrm_split (i : I) (f : C(I → G, ℝ)) : nrm ν (av ν i f) + nrm ν (f - av ν i f) = nrm ν f := by
  unfold nrm
  have hup := fun (F : C(I → G, ℝ)) => YMIRBasin.ConcreteLink.integral_pi_update (fun _ : I => ν) (fun z => F z ^ 2) (int_c ν (F.continuous.pow 2)) i
  have cF : ∀ F : C(I → G, ℝ), Continuous fun z => ∫ v, F (update z i v) ^ 2 ∂ν := fun F => cont_integral_update ν i (F.continuous.pow 2)
  rw [hup, hup, hup, ← integral_add (int_c ν (cF _)) (int_c ν (cF _))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  let φ : C(G, ℝ) := ⟨fun x => f (update z i x), f.continuous.comp (cu i z)⟩
  set c := ∫ x, φ x ∂ν with hc
  have e2 : ∀ v, av ν i f (update z i v) = c := fun v => by rw [av_apply]; simp only [update_idem]; rfl
  have e3 : ∀ v, (f - av ν i f) (update z i v) = φ v - c := fun v => by rw [ContinuousMap.sub_apply, e2]; rfl
  show (∫ v, av ν i f (update z i v) ^ 2 ∂ν) + ∫ v, (f - av ν i f) (update z i v) ^ 2 ∂ν = ∫ v, φ v ^ 2 ∂ν
  simp only [e2, e3]
  have e : ∀ v, (φ v - c) ^ 2 = φ v ^ 2 - 2 * c * φ v + c ^ 2 := fun v => by ring
  simp only [e]
  have i1 : Integrable (fun v => φ v ^ 2) ν := ig ν (φ.continuous.pow 2)
  have i2 : Integrable (fun v => 2 * c * φ v) ν := (ig ν φ.continuous).const_mul _
  have i12 : Integrable (fun v => φ v ^ 2 - 2 * c * φ v) ν := i1.sub i2
  rw [integral_add i12 (integrable_const _), integral_sub i1 i2, integral_const_mul, ← hc]
  simp; ring

/-! ### All the links -/

variable (ν)

/-- The step on the links of a list. -/
def steps (w : C(G, ℝ)) : List I → C(I → G, ℝ) → C(I → G, ℝ)
  | [], f => f
  | i :: l, f => st ν w i (steps w l f)

theorem steps_sub (w : C(G, ℝ)) (l : List I) (f g : C(I → G, ℝ)) : steps ν w l (f - g) = steps ν w l f - steps ν w l g := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [steps, ih, st_sub]

theorem av_steps (w : C(G, ℝ)) {j : I} : ∀ (l : List I), j ∉ l → ∀ f : C(I → G, ℝ), av ν j (steps ν w l f) = steps ν w l (av ν j f)
  | [], _, _ => rfl
  | i :: l, h, f => by
    have h1 : i ≠ j := fun e => h (by simp [e])
    have h2 : j ∉ l := fun e => h (by simp [e])
    simp only [steps]; rw [av_st ν h1, av_steps w l h2]

variable {ν}

/-- **One factor for each link that carries spin.** -/
theorem count_links {w : C(G, ℝ)} {u : ℝ} (hw : ∫ g, w g ∂ν = 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (h : One ν w u) (𝒢 : C(I → G, ℝ) → Prop) (h1 : ∀ i f, 𝒢 f → 𝒢 (av ν i f)) (h2 : ∀ i f, 𝒢 f → 𝒢 (f - av ν i f)) (k : ℕ)
    (hthin : ∀ T : Finset I, T.card < k → ∀ f, 𝒢 f → (∀ i, i ∉ T → av ν i f = f) → (∀ i ∈ T, av ν i f = 0) → f = 0) (f : C(I → G, ℝ)) (hf : 𝒢 f) :
    nrm ν (steps ν w Finset.univ.toList f) ≤ (u ^ k) ^ 2 * nrm ν f := by
  have key : ∀ (l : List I), l.Nodup → ∀ (T : Finset I), (∀ i ∈ T, i ∉ l) → ∀ f, 𝒢 f → (∀ i, i ∉ l → i ∉ T → av ν i f = f) → (∀ i ∈ T, av ν i f = 0) →
      nrm ν (steps ν w l f) ≤ (u ^ (k - T.card)) ^ 2 * nrm ν f := by
    intro l
    induction l with
    | nil =>
      intro _ T _ f hf a b
      rcases lt_or_ge T.card k with hk | hk
      · have : f = 0 := hthin T hk f hf (fun i hi => a i (by simp) hi) b
        subst this
        simp [steps, nrm]
      · rw [Nat.sub_eq_zero_of_le hk]; simp [steps]
    | cons i l ih =>
      intro hnd T hT f hf a b
      obtain ⟨hil, hnd'⟩ := List.nodup_cons.1 hnd
      have hiT : i ∉ T := fun e => hT i e (by simp)
      have s := sq_st_le hw h i (steps ν w l f)
      rw [av_steps ν w l hil, ← steps_sub] at s
      have p1 := ih hnd' T (fun j hj e => hT j hj (by simp [e])) (av ν i f) (h1 i f hf) (fun j hj hjT => by
        by_cases hji : j = i
        · subst hji; exact av_idem ν j f
        · rw [av_comm ν (Ne.symm hji), a j (by simp [hji, hj]) hjT]) (fun j hj => by
        have hji : j ≠ i := fun e => hiT (e ▸ hj)
        rw [av_comm ν (Ne.symm hji), b j hj, av_zero])
      have p2 := ih hnd' (insert i T) (fun j hj e => by
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hil e
        · exact hT j hj (by simp [e])) (f - av ν i f) (h2 i f hf) (fun j hj hjT => by
        have hji : j ≠ i := fun e => hjT (by simp [e])
        have hjT' : j ∉ T := fun e => hjT (by simp [e])
        rw [av_sub, av_comm ν (Ne.symm hji), a j (by simp [hji, hj]) hjT']) (fun j hj => by
        rw [av_sub]
        rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [av_idem, sub_self]
        · have hji : j ≠ i := fun e => hiT (e ▸ hj)
          rw [av_comm ν (Ne.symm hji), b j hj, av_zero, sub_zero])
      rw [Finset.card_insert_of_notMem hiT] at p2
      have hpow : u * u ^ (k - (T.card + 1)) ≤ u ^ (k - T.card) := by
        rcases lt_or_ge T.card k with hk | hk
        · rw [show k - T.card = (k - (T.card + 1)) + 1 by omega, pow_succ]; exact le_of_eq (mul_comm _ _)
        · rw [Nat.sub_eq_zero_of_le hk, Nat.sub_eq_zero_of_le (by omega)]; simpa using hu1
      have hp0 : 0 ≤ u * u ^ (k - (T.card + 1)) := by positivity
      have hsq : u ^ 2 * (u ^ (k - (T.card + 1))) ^ 2 ≤ (u ^ (k - T.card)) ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hp0 hpow 2
      show nrm ν (st ν w i (steps ν w l f)) ≤ _
      calc _ ≤ _ := s
        _ ≤ (u ^ (k - T.card)) ^ 2 * nrm ν (av ν i f) + u ^ 2 * ((u ^ (k - (T.card + 1))) ^ 2 * nrm ν (f - av ν i f)) := add_le_add p1 (mul_le_mul_of_nonneg_left p2 (sq_nonneg u))
        _ ≤ (u ^ (k - T.card)) ^ 2 * nrm ν (av ν i f) + (u ^ (k - T.card)) ^ 2 * nrm ν (f - av ν i f) := by
            rw [← mul_assoc]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hsq (nrm_nonneg ν _))
        _ = _ := by rw [← mul_add, nrm_split]
  have := key Finset.univ.toList (Finset.nodup_toList _) ∅ (by simp) f hf (fun i hi _ => absurd (Finset.mem_toList.2 (Finset.mem_univ i)) hi) (by simp)
  simpa using this

end RH.PrimeOrbits

end
