import Vendor.Whole.Dec23.RotorGap.SignCone
import Vendor.Whole.Dec23.RotorGap.Contraction

/-!
# The inequality of Simon and Lieb for rotors, with a bound given the outside

`ev J 0 F` is the unnormalised mean of `F` at zero field, over all the spins. For a set `A` of sites, `farG J A c y s` is the mean of the
product of the first components at `c` and `y` over the signs of the first components, given their sizes, with the couplings inside
`A` alone. It depends on the spins of `A` only.

* `flip_avg`: the mean of `F` is the mean of its average over the signs of the first components.
* `simon_lieb_cond`: for `x ∉ A`, `y ∈ A`, the mean of `s x 0 · s y 0` is at most `∑_{b ∉ A, c ∈ A} J b c` times the mean of
  `s x 0 · s b 0 · farG J A c y`; and the mean of `farG J A c y` is at most that of `s c 0 · s y 0` (`farG_le`).
* `simon_lieb`: hence, if the mean of `s x 0` given the spins outside a set `B` is at most `ε` and `B` is far enough inside, the mean of
  `s x 0 · s y 0` is at most `ε ∑_{b, c} J b c` times the mean of `s c 0 · s y 0`.

The inequality holds for every number of components: only the signs of one component are used, and they form an Ising ferromagnet.

Why it is here: it turns a decay faster than the inverse of the boundary into exponential decay.
-/

set_option autoImplicit false

namespace RH.RotorGap

open Filter Topology MeasureTheory RH.RotorLeeYang

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-! ## Flipping first components -/

/-- The isometry that changes the sign of the first coordinate. -/
noncomputable def flipU : EuclideanSpace ℝ (Fin (m + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 2)) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i => if i = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

/-- The spin with its first component multiplied by the sign `u`. -/
noncomputable def flip1 (u : ℤˣ) (s : Rotor m) : Rotor m := if u = 1 then s else sphereMap flipU s

theorem comp_flip1 (u : ℤˣ) (s : Rotor m) (i : Fin (m + 2)) : comp i (flip1 u s) = if i = 0 then sg u * comp 0 s else comp i s := by
  rcases Int.units_eq_one_or u with h | h
  · subst h
    simp only [flip1, if_true, sg_one, one_mul]
    split_ifs with hi
    · rw [hi]
    · rfl
  · subst h
    rw [flip1, if_neg (by decide)]
    have e : comp i (sphereMap flipU s) = (flipU (s : EuclideanSpace ℝ (Fin (m + 2)))) i := rfl
    rw [e, flipU, LinearIsometryEquiv.piLpCongrRight_apply]
    by_cases hi : i = 0
    · subst hi; simp [comp]
    · simp [hi, comp]

theorem measurePreserving_flip1 (u : ℤˣ) : MeasurePreserving (flip1 (m := m) u) (rotorMeasure m) (rotorMeasure m) := by
  unfold flip1
  split_ifs
  · exact MeasurePreserving.id _
  · exact ⟨(continuous_sphereMap _).measurable, map_sphereMap _⟩

theorem continuous_flip1 (u : ℤˣ) : Continuous (flip1 (m := m) u) := by
  unfold flip1
  split_ifs
  · exact continuous_id
  · exact continuous_sphereMap _

attribute [irreducible] flip1

/-- The configuration with the first component at `x` multiplied by `σ x`. -/
noncomputable def flipS (σ : V → ℤˣ) (s : V → Rotor m) : V → Rotor m := fun x => flip1 (σ x) (s x)

theorem continuous_flipS (σ : V → ℤˣ) : Continuous (flipS (m := m) σ) :=
  continuous_pi fun x => (continuous_flip1 (σ x)).comp (continuous_apply x)

theorem integral_flipS (σ : V → ℤˣ) {f : (V → Rotor m) → ℝ} (hf : Continuous f) : ∫ s, f (flipS σ s) ∂spins V m = ∫ s, f s ∂spins V m := by
  have h : ∀ x : V, MeasurePreserving (flip1 (σ x)) (rotorMeasure m) (rotorMeasure m) := fun x => measurePreserving_flip1 _
  have hmp : MeasurePreserving (flipS (m := m) σ) (spins V m) (spins V m) :=
    measurePreserving_pi (fun _ : V => rotorMeasure m) (fun _ : V => rotorMeasure m) h
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]

theorem flipS_mul (σ τ : V → ℤˣ) (s : V → Rotor m) : flipS (σ * τ) s = flipS σ (flipS τ s) := by
  funext x
  refine rotor_ext fun i => ?_
  simp only [flipS, comp_flip1, Pi.mul_apply, sg_mul]
  split_ifs <;> ring

/-- **The average over the signs of the first components.** -/
theorem flip_avg {f : (V → Rotor m) → ℝ} (hf : Continuous f) :
    (Fintype.card (V → ℤˣ) : ℝ) * ∫ s, f s ∂spins V m = ∫ s, ∑ σ : V → ℤˣ, f (flipS σ s) ∂spins V m := by
  have h : ∀ σ ∈ (Finset.univ : Finset (V → ℤˣ)), Integrable (fun s => f (flipS σ s)) (spins V m) := fun σ _ =>
    integrable_spinsR (hf.comp (continuous_flipS σ))
  rw [integral_finset_sum _ h]
  simp only [integral_flipS _ hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The sign that makes the first component `≥ 0`. -/
noncomputable def sgnOf (s : V → Rotor m) (x : V) : ℤˣ := if 0 ≤ comp 0 (s x) then 1 else -1

/-- The size of the first component. -/
noncomputable def amp (s : V → Rotor m) (x : V) : ℝ := |comp 0 (s x)|

theorem sgnOf_mul (s : V → Rotor m) (x : V) : sg (sgnOf s x) * comp 0 (s x) = amp s x := by
  unfold sgnOf amp
  split_ifs with h
  · rw [sg_one, one_mul, abs_of_nonneg h]
  · rw [sg_neg_one, abs_of_neg (not_le.1 h)]; ring

theorem amp_nonneg (s : V → Rotor m) (x : V) : 0 ≤ amp s x := abs_nonneg _

theorem amp_le_one (s : V → Rotor m) (x : V) : amp s x ≤ 1 := abs_comp_le 0 _

theorem amp_flipS (σ : V → ℤˣ) (s : V → Rotor m) : amp (flipS σ s) = amp s := by
  funext x
  simp only [amp, flipS, comp_flip1, if_true, abs_mul]
  rcases sg_cases (σ x) with h | h <;> simp [h]

theorem continuous_amp (x : V) : Continuous fun s : V → Rotor m => amp s x := ((continuous_comp 0).comp (continuous_apply x)).abs

/-- The couplings of the signs, given the sizes. -/
noncomputable def ampK (J : V → V → ℝ) (s : V → Rotor m) (x y : V) : ℝ := J x y * (amp s x * amp s y)

theorem ampK_nonneg {J : V → V → ℝ} (hJ : ∀ x y, 0 ≤ J x y) (s : V → Rotor m) (x y : V) : 0 ≤ ampK J s x y :=
  mul_nonneg (hJ x y) (mul_nonneg (amp_nonneg s x) (amp_nonneg s y))

/-- The energy of the other components. -/
noncomputable def perpE (J : V → V → ℝ) (s : V → Rotor m) : ℝ :=
  ∑ x, ∑ y, if x = y then 0 else J x y / 2 * (dotR (s x) (s y) - comp 0 (s x) * comp 0 (s y))

theorem comp_flip_sgn (σ : V → ℤˣ) (s : V → Rotor m) (x : V) : comp 0 (flipS (σ * sgnOf s) s x) = sg (σ x) * amp s x := by
  rw [flipS, comp_flip1, if_pos rfl, Pi.mul_apply, sg_mul, mul_assoc, sgnOf_mul]

theorem pairE_flip (J : V → V → ℝ) (σ : V → ℤˣ) (s : V → Rotor m) : pairE J (flipS (σ * sgnOf s) s) = perpE J s + signE (ampK J s) σ := by
  have hsplit : ∀ t t' : Rotor m, dotR t t' = comp 0 t * comp 0 t' + ∑ i ∈ Finset.univ.erase 0, comp i t * comp i t' := fun t t' => by
    rw [dotR, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 2)))]; rfl
  rw [pairE, perpE, signE, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hxy
  · simp
  · have h1 : ∑ i ∈ Finset.univ.erase 0, comp i (flipS (σ * sgnOf s) s x) * comp i (flipS (σ * sgnOf s) s y)
        = ∑ i ∈ Finset.univ.erase 0, comp i (s x) * comp i (s y) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [flipS, flipS, comp_flip1, comp_flip1, if_neg (Finset.ne_of_mem_erase hi), if_neg (Finset.ne_of_mem_erase hi)]
    rw [hsplit (flipS (σ * sgnOf s) s x), h1, comp_flip_sgn, comp_flip_sgn, hsplit (s x), ampK]; ring

/-- The sum over the signs of a function of the first components. -/
theorem sum_flip (J : V → V → ℝ) (s : V → Rotor m) (F : (V → Rotor m) → ℝ) (Φ : (V → ℤˣ) → ℝ)
    (h : ∀ σ, F (flipS (σ * sgnOf s) s) = Φ σ) :
    ∑ σ : V → ℤˣ, F (flipS σ s) * Real.exp (pairE J (flipS σ s)) = Real.exp (perpE J s) * Zs (ampK J s) Φ := by
  rw [← Equiv.sum_comp (Equiv.mulRight (sgnOf s)), Zs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Equiv.coe_mulRight, h, pairE_flip, Real.exp_add]; ring

/-! ## The mean over all the spins -/

theorem ev_eq (J : V → V → ℝ) (F : (V → Rotor m) → ℝ) : ev J 0 F = ∫ s, F s * Real.exp (pairE J s) ∂spins V m := by
  simp only [ev, totE, zero_mul, add_zero]

theorem ev_mono (J : V → V → ℝ) {F G : (V → Rotor m) → ℝ} (hF : Continuous F) (hG : Continuous G) (h : ∀ s, F s ≤ G s) : ev J 0 F ≤ ev J 0 G := by
  rw [ev_eq, ev_eq]
  have hE := Real.continuous_exp.comp (continuous_pairE (m := m) J)
  exact integral_mono (integrable_spinsR (hF.mul hE)) (integrable_spinsR (hG.mul hE)) fun s => mul_le_mul_of_nonneg_right (h s) (Real.exp_nonneg _)

theorem ev_const_mul (J : V → V → ℝ) (c : ℝ) (F : (V → Rotor m) → ℝ) : ev J 0 (fun s => c * F s) = c * ev J 0 F := by
  simp only [ev, mul_assoc]; exact integral_const_mul c _

theorem ev_sum {ι : Type*} (J : V → V → ℝ) (I : Finset ι) {F : ι → (V → Rotor m) → ℝ} (hF : ∀ i ∈ I, Continuous (F i)) :
    ev J 0 (fun s => ∑ i ∈ I, F i s) = ∑ i ∈ I, ev J 0 (F i) := by
  simp only [ev, Finset.sum_mul]
  exact integral_finset_sum I fun i hi => integrable_spinsR ((hF i hi).mul (continuous_expE J 0))

/-- Comparing two means through their sums over the signs. -/
theorem ev_le_of_flip (J : V → V → ℝ) {F G : (V → Rotor m) → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ s, ∑ σ : V → ℤˣ, F (flipS σ s) * Real.exp (pairE J (flipS σ s)) ≤ ∑ σ : V → ℤˣ, G (flipS σ s) * Real.exp (pairE J (flipS σ s))) :
    ev J 0 F ≤ ev J 0 G := by
  have hE := Real.continuous_exp.comp (continuous_pairE (m := m) J)
  have hF' : Continuous fun s => F s * Real.exp (pairE J s) := hF.mul hE
  have hG' : Continuous fun s => G s * Real.exp (pairE J s) := hG.mul hE
  have hpos : (0 : ℝ) < Fintype.card (V → ℤˣ) := by exact_mod_cast Fintype.card_pos
  rw [ev_eq, ev_eq]
  refine le_of_mul_le_mul_left ?_ hpos
  rw [flip_avg hF', flip_avg hG']
  exact integral_mono (integrable_spinsR (continuous_finset_sum _ fun σ _ => hF'.comp (continuous_flipS σ)))
    (integrable_spinsR (continuous_finset_sum _ fun σ _ => hG'.comp (continuous_flipS σ))) h

/-- The mean over the signs of the product of the first components at `c` and `y`, given their sizes, with the couplings inside `A`. -/
noncomputable def farG (J : V → V → ℝ) (A : Finset V) (c y : V) (s : V → Rotor m) : ℝ :=
  amp s c * amp s y * (Zs (cutA A (ampK J s)) (fun σ => sg (σ c) * sg (σ y)) / Zs (cutA A (ampK J s)) fun _ => 1)

theorem continuous_Zs_amp (J : V → V → ℝ) (A : Finset V) (Φ : (V → ℤˣ) → ℝ) : Continuous fun s : V → Rotor m => Zs (cutA A (ampK J s)) Φ := by
  unfold Zs signE
  refine continuous_finset_sum _ fun σ _ => continuous_const.mul (Real.continuous_exp.comp (continuous_finset_sum _ fun x _ =>
    continuous_finset_sum _ fun y _ => ?_))
  split_ifs
  · exact continuous_const
  · unfold cutA
    split_ifs
    · unfold ampK
      exact ((continuous_const.mul ((continuous_amp x).mul (continuous_amp y))).div_const _).mul continuous_const
    · exact continuous_const

theorem continuous_farG (J : V → V → ℝ) (A : Finset V) (c y : V) : Continuous (farG (m := m) J A c y) :=
  ((continuous_amp c).mul (continuous_amp y)).mul ((continuous_Zs_amp J A _).div (continuous_Zs_amp J A _) fun _ => (Zs_one_pos _).ne')

theorem farG_nonneg {J : V → V → ℝ} (hJ : ∀ x y, 0 ≤ J x y) (A : Finset V) (c y : V) (s : V → Rotor m) : 0 ≤ farG J A c y s :=
  mul_nonneg (mul_nonneg (amp_nonneg _ _) (amp_nonneg _ _))
    (div_nonneg (sign_nonneg (cutA_nonneg A (ampK_nonneg hJ s)) c y) (Zs_one_pos _).le)

theorem farG_flipS (J : V → V → ℝ) (A : Finset V) (c y : V) (σ : V → ℤˣ) (s : V → Rotor m) : farG J A c y (flipS σ s) = farG J A c y s := by
  have e : ampK J (flipS σ s) = ampK J s := by funext x y; simp only [ampK, amp_flipS]
  simp only [farG, amp_flipS, e]

/-- `farG` depends on the spins of `A` only. -/
theorem farG_congr (J : V → V → ℝ) {A : Finset V} {c y : V} (hc : c ∈ A) (hy : y ∈ A) {s s' : V → Rotor m} (h : ∀ v ∈ A, s v = s' v) :
    farG J A c y s = farG J A c y s' := by
  have ha : ∀ v ∈ A, amp s v = amp s' v := fun v hv => by simp only [amp, h v hv]
  have e : cutA A (ampK J s) = cutA A (ampK J s') := by
    funext x z
    unfold cutA ampK
    by_cases hxz : x ∈ A ∧ z ∈ A
    · rw [if_pos hxz, if_pos hxz, ha x hxz.1, ha z hxz.2]
    · rw [if_neg hxz, if_neg hxz]
  simp only [farG, ha c hc, ha y hy, e]

variable {J : V → V → ℝ}

theorem continuous_prod0 (x y : V) : Continuous fun s : V → Rotor m => comp 0 (s x) * comp 0 (s y) :=
  ((continuous_comp 0).comp (continuous_apply x)).mul ((continuous_comp 0).comp (continuous_apply y))

theorem sum_flip_prod (s : V → Rotor m) (x y : V) :
    ∑ σ : V → ℤˣ, comp 0 (flipS σ s x) * comp 0 (flipS σ s y) * Real.exp (pairE J (flipS σ s))
      = Real.exp (perpE J s) * (amp s x * amp s y * Zs (ampK J s) fun σ => sg (σ x) * sg (σ y)) := by
  rw [sum_flip J s (fun s => comp 0 (s x) * comp 0 (s y)) (fun σ => amp s x * amp s y * (sg (σ x) * sg (σ y))) fun σ => by
    rw [comp_flip_sgn, comp_flip_sgn]; ring]
  congr 1
  simp only [Zs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

theorem sum_flip_one (s : V → Rotor m) : ∑ σ : V → ℤˣ, Real.exp (pairE J (flipS σ s)) = Real.exp (perpE J s) * Zs (ampK J s) fun _ => 1 := by
  have := sum_flip J s (fun _ => 1) (fun _ => 1) fun _ => rfl
  simpa only [one_mul] using this

/-- **The far factor is at most the full correlation.** -/
theorem farG_le (hJs : ∀ x y, J x y = J y x) (hJ : ∀ x y, 0 ≤ J x y) (A : Finset V) (c y : V) :
    ev (m := m) J 0 (farG J A c y) ≤ ev (m := m) J 0 fun s => comp 0 (s c) * comp 0 (s y) := by
  refine ev_le_of_flip J (continuous_farG J A c y) (continuous_prod0 c y) fun s => ?_
  simp only [farG_flipS, ← Finset.mul_sum]
  rw [sum_flip_prod, sum_flip_one]
  have hKs : ∀ x y, ampK J s x y = ampK J s y x := fun x y => by unfold ampK; rw [hJs x y]; ring
  have h := sign_mono hKs (ampK_nonneg hJ s) A c y
  have hZ := Zs_one_pos (cutA A (ampK J s))
  have h1 : Zs (cutA A (ampK J s)) (fun σ => sg (σ c) * sg (σ y)) / Zs (cutA A (ampK J s)) (fun _ => 1) * Zs (ampK J s) (fun _ => 1)
      ≤ Zs (ampK J s) fun σ => sg (σ c) * sg (σ y) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hZ]; exact h
  have h2 : 0 ≤ Real.exp (perpE J s) * (amp s c * amp s y) := mul_nonneg (Real.exp_nonneg _) (mul_nonneg (amp_nonneg _ _) (amp_nonneg _ _))
  have h3 := mul_le_mul_of_nonneg_left h1 h2
  unfold farG
  calc _ = Real.exp (perpE J s) * (amp s c * amp s y) * (Zs (cutA A (ampK J s)) (fun σ => sg (σ c) * sg (σ y))
          / Zs (cutA A (ampK J s)) (fun _ => 1) * Zs (ampK J s) fun _ => 1) := by ring
    _ ≤ _ := h3
    _ = _ := by ring

/-- **The inequality of Simon and Lieb for rotors**, the far factor depending on the spins of `A` only. -/
theorem simon_lieb_cond (hJs : ∀ x y, J x y = J y x) (hJ : ∀ x y, 0 ≤ J x y) (A : Finset V) {x y : V} (hx : x ∉ A) (hy : y ∈ A) :
    ev (m := m) J 0 (fun s => comp 0 (s x) * comp 0 (s y))
      ≤ ∑ b ∈ Aᶜ, ∑ c ∈ A, J b c * ev (m := m) J 0 fun s => comp 0 (s x) * comp 0 (s b) * farG J A c y s := by
  have hcont : ∀ b c, Continuous fun s : V → Rotor m => comp 0 (s x) * comp 0 (s b) * farG J A c y s := fun b c =>
    (continuous_prod0 x b).mul (continuous_farG J A c y)
  have hE := Real.continuous_exp.comp (continuous_pairE (m := m) J)
  have e : ∑ b ∈ Aᶜ, ∑ c ∈ A, J b c * ev (m := m) J 0 (fun s => comp 0 (s x) * comp 0 (s b) * farG J A c y s)
      = ev (m := m) J 0 fun s => ∑ b ∈ Aᶜ, ∑ c ∈ A, J b c * (comp 0 (s x) * comp 0 (s b) * farG J A c y s) := by
    rw [ev_sum J Aᶜ (F := fun b s => ∑ c ∈ A, J b c * (comp 0 (s x) * comp 0 (s b) * farG J A c y s))
      fun b _ => continuous_finset_sum _ fun c _ => continuous_const.mul (hcont b c)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ev_sum J A (F := fun c s => J b c * (comp 0 (s x) * comp 0 (s b) * farG J A c y s)) fun c _ => continuous_const.mul (hcont b c)]
    exact Finset.sum_congr rfl fun c _ => (ev_const_mul J _ _).symm
  rw [e]
  refine ev_le_of_flip J (continuous_prod0 x y) (continuous_finset_sum _ fun b _ => continuous_finset_sum _ fun c _ =>
    continuous_const.mul (hcont b c)) fun s => ?_
  have hKs : ∀ x y, ampK J s x y = ampK J s y x := fun x y => by unfold ampK; rw [hJs x y]; ring
  have h := sign_lieb hKs (ampK_nonneg hJ s) A hx hy
  set ZA := Zs (cutA A (ampK J s)) fun _ => 1 with hZA
  have hZ : 0 < ZA := Zs_one_pos _
  rw [sum_flip_prod]
  have hR : ∑ σ : V → ℤˣ, (∑ b ∈ Aᶜ, ∑ c ∈ A, J b c * (comp 0 (flipS σ s x) * comp 0 (flipS σ s b) * farG J A c y (flipS σ s))) * Real.exp (pairE J (flipS σ s))
      = ∑ b ∈ Aᶜ, ∑ c ∈ A, J b c * farG J A c y s * (Real.exp (perpE J s) * (amp s x * amp s b * Zs (ampK J s) fun σ => sg (σ x) * sg (σ b))) := by
    simp only [farG_flipS, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← sum_flip_prod, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [hR]
  have h2 : 0 ≤ Real.exp (perpE J s) * (amp s x * amp s y) / ZA :=
    div_nonneg (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (amp_nonneg _ _) (amp_nonneg _ _))) hZ.le
  have h3 := mul_le_mul_of_nonneg_left h h2
  calc _ = Real.exp (perpE J s) * (amp s x * amp s y) / ZA * (Zs (ampK J s) (fun σ => sg (σ x) * sg (σ y)) * ZA) := by field_simp
    _ ≤ _ := h3
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [farG, ampK, ← hZA]
        ring

/-- The mean over all the spins, in two steps. -/
theorem ev_splice (B : Finset V) {F : (V → Rotor m) → ℝ} (hF : Continuous F) : ev J 0 F = ∫ p, mR J B p F ∂spins V m := by
  have hc : Continuous fun s => F s * Real.exp (pairE J s) := hF.mul (Real.continuous_exp.comp (continuous_pairE J))
  rw [ev_eq, ← integral_splice hc B]
  rfl

/-- **The inequality of Simon and Lieb with a bound given the outside**: if the mean of the first component at `x` given the spins off `B`
is at most `ε`, and every coupling into `A` starts off `B`, then the mean of the product of the first components at `x` and `y ∈ A` is at
most `ε ∑ J b c` times that at `c` and `y`. -/
theorem simon_lieb (hJs : ∀ x y, J x y = J y x) (hJ : ∀ x y, 0 ≤ J x y) {A B : Finset V} (hAB : Disjoint A B) {x y : V} (hx : x ∉ A)
    (hy : y ∈ A) (hbd : ∀ b ∉ A, ∀ c ∈ A, J b c ≠ 0 → b ∉ B) {ε : ℝ} (hε : 0 ≤ ε)
    (hmean : ∀ p : V → Rotor m, |mR J B p fun s => comp 0 (s x)| ≤ ε * mR J B p fun _ => 1) :
    ev (m := m) J 0 (fun s => comp 0 (s x) * comp 0 (s y))
      ≤ ∑ b ∈ Aᶜ, ∑ c ∈ A, J b c * (ε * ev (m := m) J 0 fun s => comp 0 (s c) * comp 0 (s y)) := by
  refine (simon_lieb_cond hJs hJ A hx hy).trans (Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc => ?_)
  by_cases hbc : J b c = 0
  · simp [hbc]
  refine mul_le_mul_of_nonneg_left ?_ (hJ b c)
  have hbB := hbd b (Finset.mem_compl.1 hb) c hc hbc
  have hG := continuous_farG (m := m) J A c y
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (farG_le hJs hJ A c y) hε)
  have hGs : ∀ p s : V → Rotor m, farG J A c y (splice B p s) = farG J A c y p := fun p s => farG_congr J hc hy fun v hv => by
    simp only [splice, if_neg (Finset.disjoint_left.1 hAB hv)]
  have hbs : ∀ p s : V → Rotor m, splice B p s b = p b := fun p s => by simp only [splice, if_neg hbB]
  rw [ev_splice B (F := fun s => comp 0 (s x) * comp 0 (s b) * farG J A c y s) ((continuous_prod0 x b).mul hG), ev_splice B hG,
    ← integral_const_mul]
  have e1 : ∀ p : V → Rotor m, mR J B p (fun s => comp 0 (s x) * comp 0 (s b) * farG J A c y s)
      = comp 0 (p b) * farG J A c y p * mR J B p fun s => comp 0 (s x) := fun p => by
    simp only [mR, hGs, hbs]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun s => by simp only; ring)
  have e2 : ∀ p : V → Rotor m, mR J B p (farG J A c y) = farG J A c y p * mR J B p fun _ => 1 := fun p => by
    simp only [mR, hGs, one_mul]
    rw [← integral_const_mul]
  have hE := Real.continuous_exp.comp (continuous_pairE (m := m) J)
  have hc1 : Continuous fun p : V → Rotor m => mR J B p fun s => comp 0 (s x) * comp 0 (s b) * farG J A c y s :=
    continuous_integral_splice (((continuous_prod0 x b).mul hG).mul hE) B
  have hc2 : Continuous fun p : V → Rotor m => mR J B p (farG J A c y) := continuous_integral_splice (hG.mul hE) B
  refine integral_mono (integrable_spinsR hc1) ((integrable_spinsR hc2).const_mul _) fun p => ?_
  simp only
  rw [e1, e2]
  have h1 := hmean p
  have h2 := farG_nonneg hJ A c y p
  have h3 := abs_comp_le 0 (p b)
  calc _ ≤ |comp 0 (p b) * farG J A c y p * mR J B p fun s => comp 0 (s x)| := le_abs_self _
    _ = |comp 0 (p b)| * farG J A c y p * |mR J B p fun s => comp 0 (s x)| := by rw [abs_mul, abs_mul, abs_of_nonneg h2]
    _ ≤ 1 * farG J A c y p * (ε * mR J B p fun _ => 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h3 h2) h1 (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- The mean of the product of two first components is `≥ 0`. -/
theorem ev_prod_nonneg (hJ : ∀ x y, 0 ≤ J x y) (x y : V) : 0 ≤ ev (m := m) J 0 fun s => comp 0 (s x) * comp 0 (s y) := by
  have h := ev_le_of_flip J (F := fun _ => 0) continuous_const (continuous_prod0 (m := m) x y) fun s => by
    rw [sum_flip_prod]
    simp only [zero_mul, Finset.sum_const_zero]
    exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (mul_nonneg (amp_nonneg _ _) (amp_nonneg _ _)) (sign_nonneg (ampK_nonneg hJ s) x y))
  simpa [ev] using h

end RH.RotorGap
