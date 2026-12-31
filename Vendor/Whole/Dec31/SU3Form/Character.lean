import Vendor.Whole.Dec31.SU3Form.Field
import Lib.ClassField.HeckeL.HeckeContinuation

/-!
# A character of `ℚ(√−7)` of small order, ramified at `√−7` only, is seen at `2`

Tom, 2026-12-31: "Go for SU(3)".

`ψ` is a character of the finite idèles of `E = ℚ(√−7)` with open kernel, trivial on `Eˣ`, unramified away from `√−7`, with `ψ^m = 1`, `m` prime to `7`. No hypothesis beyond these.

* `ψ_gen`: at the prime `(β)`, `β` prime to `√−7`, `ψ` is the inverse of its value at `√−7` on `β`. `at_lam_congr`: and that value depends on `β` modulo `√−7` only, since `1 + √−7 𝓞` is a pro-7 group.
* **`eq_one_of_two`**: if `ψ` is `1` at a prime over `2`, it is trivial. A generator of that prime is `4` modulo `√−7`; `4` generates the squares of `(ℤ/7)ˣ`, and `−1`, which is a unit of `E`, gives the rest.
* **`eq_one_of_sq`**: if `ψ² = 1` it is trivial, because `4 = 2²`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SU3Form

open NumberField IsDedekindDomain Filter Topology

variable {ψ : (FiniteAdeleRing (𝓞 E) E)ˣ →* ℂˣ}

theorem isClosed_ker (ho : IsOpen (ψ.ker : Set (FiniteAdeleRing (𝓞 E) E)ˣ)) : IsClosed (ψ.ker : Set (FiniteAdeleRing (𝓞 E) E)ˣ) := Subgroup.isClosed_of_isOpen _ ho

/-- A character is determined by its local values. -/
theorem one_of_local (ho : IsOpen (ψ.ker : Set (FiniteAdeleRing (𝓞 E) E)ˣ)) {a : (FiniteAdeleRing (𝓞 E) E)ˣ} (h : ∀ v, ψ (locIdele v (ideleAt v a)) = 1) : ψ a = 1 :=
  mem_of_locIdele_mem (H := ψ.ker) (isClosed_ker ho) h

/-- An element of `Eˣ` in the completion at `v`. -/
def at_ (v : HeightOneSpectrum (𝓞 E)) (x : Eˣ) : (v.adicCompletion E)ˣ := Units.map (algebraMap E (v.adicCompletion E)).toMonoidHom x

theorem ideleAt_principal (v : HeightOneSpectrum (𝓞 E)) (x : Eˣ) : ideleAt v (principalIdele x) = at_ v x := Units.ext rfl

theorem val_at (v : HeightOneSpectrum (𝓞 E)) (x : Eˣ) : Valued.v (at_ v x).val = v.valuation E x := v.valuedAdicCompletion_eq_valuation' _

theorem val_alg (v : HeightOneSpectrum (𝓞 E)) (x : E) : Valued.v (algebraMap E (v.adicCompletion E) x) = v.valuation E x := by
  by_cases h : x = 0
  · rw [h, map_zero, map_zero, map_zero]
  · exact val_at v (Units.mk0 x h)

theorem loc_continuous (v : HeightOneSpectrum (𝓞 E)) : Continuous (locIdele v : (v.adicCompletion E)ˣ → (FiniteAdeleRing (𝓞 E) E)ˣ) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have e : (Units.val ∘ (locIdele v : (v.adicCompletion E)ˣ → _)) = fun x : (v.adicCompletion E)ˣ => 1 + singleAdele v (x.val - 1) := by
      funext x; simp [locIdele, unitsMapNonUnital]
    rw [e]
    exact continuous_const.add ((continuous_singleAdele _).comp (Units.continuous_val.sub continuous_const))
  · have e : (fun x : (v.adicCompletion E)ˣ => ((locIdele v x)⁻¹ : (FiniteAdeleRing (𝓞 E) E)ˣ).val) = fun x : (v.adicCompletion E)ˣ => 1 + singleAdele v ((x⁻¹ : (v.adicCompletion E)ˣ).val - 1) := by
      funext x; rw [← map_inv]; simp [locIdele, unitsMapNonUnital]
    rw [e]
    exact continuous_const.add ((continuous_singleAdele _).comp ((Units.continuous_val.comp continuous_inv).sub continuous_const))

/-- `ψ` at `v` is trivial near `1`. -/
theorem near_one (ho : IsOpen (ψ.ker : Set (FiniteAdeleRing (𝓞 E) E)ˣ)) (v : HeightOneSpectrum (𝓞 E)) : ∃ U ∈ 𝓝 (1 : v.adicCompletion E), ∀ x : (v.adicCompletion E)ˣ, x.val ∈ U → ψ (locIdele v x) = 1 := by
  have h1 : (locIdele v) ⁻¹' (ψ.ker : Set (FiniteAdeleRing (𝓞 E) E)ˣ) ∈ 𝓝 (1 : (v.adicCompletion E)ˣ) := (ho.preimage (loc_continuous v)).mem_nhds (by simp)
  rw [Units.isEmbedding_val₀.nhds_eq_comap, mem_comap] at h1
  obtain ⟨U, hU, h2⟩ := h1
  exact ⟨U, by simpa using hU, fun x hx => h2 hx⟩

/-! ## 2. Integers of `E` as local elements -/

/-- A nonzero integer of `E` as an element of `Eˣ`. -/
def nz (β : 𝓞 E) (h : β ≠ 0) : Eˣ := Units.mk0 (β : E) (by simpa using h)

theorem val_one {v : HeightOneSpectrum (𝓞 E)} {β : 𝓞 E} (h : β ≠ 0) (hv : β ∉ v.asIdeal) : Valued.v (at_ v (nz β h)).val = 1 := by
  rw [val_at]
  exact v.valuation_of_algebraMap β |>.trans ((v.intValuation_eq_one_iff).2 hv)

theorem ideleAt_loc (v w : HeightOneSpectrum (𝓞 E)) (x : (v.adicCompletion E)ˣ) (h : w ≠ v) : ideleAt w (locIdele v x) = 1 := ideleAt_locIdele_of_ne h x

/-- If `x` is trivial for `ψ` at every place but `√−7`, it is trivial at `√−7`. -/
theorem at_lam_of_others (ho : IsOpen (ψ.ker : Set (FiniteAdeleRing (𝓞 E) E)ˣ)) (hp : ∀ x : Eˣ, ψ (principalIdele x) = 1) (x : Eˣ) (h : ∀ v ≠ lam, ψ (locIdele v (at_ v x)) = 1) : ψ (locIdele lam (at_ lam x)) = 1 := by
  have h1 : ψ (principalIdele x * (locIdele lam (at_ lam x))⁻¹) = 1 := one_of_local ho fun w => by
    rw [map_mul, map_inv, ideleAt_principal]
    by_cases hw : w = lam
    · subst hw; rw [ideleAt_locIdele, mul_inv_cancel, map_one, map_one]
    · rw [ideleAt_loc _ _ _ hw, inv_one, mul_one]; exact h w hw
  rw [map_mul, hp, one_mul, map_inv, inv_eq_one] at h1
  exact h1

/-- **At the prime `(β)`, `ψ` is the inverse of its value at `√−7` on `β`.** -/
theorem ψ_gen (ho : IsOpen (ψ.ker : Set (FiniteAdeleRing (𝓞 E) E)ˣ)) (hp : ∀ x : Eˣ, ψ (principalIdele x) = 1) (hu : ∀ v ≠ lam, CharUnramifiedAt ψ v) {v : HeightOneSpectrum (𝓞 E)} (hv : v ≠ lam) {β : 𝓞 E} (h : β ≠ 0)
    (e : v.asIdeal = Ideal.span {β}) : ψ (locIdele v (at_ v (nz β h))) = (ψ (locIdele lam (at_ lam (nz β h))))⁻¹ := by
  have h1 : ψ (principalIdele (nz β h) * (locIdele v (at_ v (nz β h)))⁻¹ * (locIdele lam (at_ lam (nz β h)))⁻¹) = 1 := one_of_local ho fun w => by
    have e1 : ideleAt w (principalIdele (nz β h) * (locIdele v (at_ v (nz β h)))⁻¹ * (locIdele lam (at_ lam (nz β h)))⁻¹) = at_ w (nz β h) * (ideleAt w (locIdele v (at_ v (nz β h))))⁻¹ * (ideleAt w (locIdele lam (at_ lam (nz β h))))⁻¹ := by
      rw [map_mul, map_mul, map_inv, map_inv, ideleAt_principal]
    rw [e1]
    by_cases hw : w = lam
    · subst hw; rw [ideleAt_locIdele, ideleAt_loc _ _ _ hv.symm, inv_one, mul_one, mul_inv_cancel, map_one, map_one]
    · rw [ideleAt_loc lam w _ hw, inv_one, mul_one]
      by_cases hwv : w = v
      · subst hwv; rw [ideleAt_locIdele, mul_inv_cancel, map_one, map_one]
      · rw [ideleAt_loc v w _ hwv, inv_one, mul_one]
        refine hu w hw _ (val_one h fun hβ => hwv ?_)
        exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top (by rw [e, Ideal.span_singleton_le_iff_mem]; exact hβ)).symm
  rw [map_mul, map_mul, hp, one_mul, map_inv, map_inv] at h1
  exact inv_injective (mul_eq_one_iff_eq_inv.1 h1)

theorem eq_one_of_pows {G : Type*} [Group G] {g : G} {m n : ℕ} (hc : m.Coprime n) (h1 : g ^ m = 1) (h2 : g ^ n = 1) : g = 1 :=
  orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hc (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2))

/-- **The value at `√−7` of an integer prime to it depends on the integer modulo `√−7` only.** -/
theorem at_lam_congr (ho : IsOpen (ψ.ker : Set (FiniteAdeleRing (𝓞 E) E)ˣ)) {m : ℕ} (hm : m.Coprime 7) (hψ : ∀ a, ψ a ^ m = 1) {β γ : 𝓞 E} (hβ : β ≠ 0) (hγ : γ ≠ 0) (hγl : γ ∉ lam.asIdeal) (hc : s ∣ β - γ) :
    ψ (locIdele lam (at_ lam (nz β hβ))) = ψ (locIdele lam (at_ lam (nz γ hγ))) := by
  obtain ⟨U, hU, h1⟩ := near_one ho lam
  obtain ⟨g, hg⟩ := Valued.mem_nhds.1 hU
  have h7 : Valued.v (algebraMap E (lam.adicCompletion E) (7 : E)) < 1 := by
    rw [val_alg, show (7 : E) = algebraMap (𝓞 E) E 7 from (map_ofNat _ 7).symm, lam.valuation_lt_one_iff_mem]
    exact mem_lam.2 s_dvd_seven
  obtain ⟨g', hg0, hg'⟩ : ∃ g' : WithZero (Multiplicative ℤ), g' ≠ 0 ∧ ∀ x : lam.adicCompletion E, Valued.v x < g' → Valued.v.restrict x < (g : _) :=
    ⟨_, (map_ne_zero _).2 g.ne_zero, fun x hx => (Valuation.restrict_lt_iff_lt_embedding _).2 hx⟩
  obtain ⟨n, hn⟩ := exists_pow_lt₀ h7 (Units.mk0 g' hg0)
  set u := at_ lam (nz β hβ) * (at_ lam (nz γ hγ))⁻¹ with hu
  have hpow : ψ (locIdele lam (u ^ 7 ^ (n + 1))) = 1 := by
    refine h1 _ (hg ?_)
    obtain ⟨c, hc'⟩ := pow_close hc n
    have hγ1 := val_one hγ hγl
    set A : 𝓞 E →+* lam.adicCompletion E := (algebraMap E (lam.adicCompletion E)).comp (algebraMap (𝓞 E) E) with hA
    have eβ : (at_ lam (nz β hβ)).val = A β := rfl
    have eγ : (at_ lam (nz γ hγ)).val = A γ := rfl
    have hA0 : A γ ≠ 0 := eγ ▸ Units.ne_zero _
    have e : (u ^ 7 ^ (n + 1)).val - 1 = A 7 ^ (n + 1) * A c * (A γ ^ 7 ^ (n + 1))⁻¹ := by
      have h2 := congrArg A hc'
      rw [map_sub, map_mul, map_pow, map_pow, map_pow] at h2
      rw [hu, mul_pow, inv_pow, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, eβ, eγ, ← h2]
      field_simp
    refine hg' _ ?_
    have hc1 : Valued.v (A c) ≤ 1 := by
      show Valued.v (algebraMap E (lam.adicCompletion E) (algebraMap (𝓞 E) E c)) ≤ 1
      rw [val_alg]; exact lam.valuation_le_one c
    have hA7 : A 7 = algebraMap E (lam.adicCompletion E) (7 : E) := by rw [map_ofNat, map_ofNat]
    have h7' : Valued.v (A 7) < 1 := by rw [hA7]; exact h7
    have hn' : Valued.v (A 7) ^ n < g' := by rw [hA7]; exact hn
    rw [e, map_mul, map_mul, map_inv₀, map_pow, map_pow, ← eγ, hγ1, one_pow, inv_one, mul_one]
    calc _ ≤ Valued.v (A 7) ^ (n + 1) * 1 := mul_le_mul_right hc1 _
      _ ≤ Valued.v (A 7) ^ n := by rw [mul_one]; exact pow_le_pow_right_of_le_one' h7'.le (Nat.le_succ n)
      _ < g' := hn'
  rw [map_pow, map_pow] at hpow
  have h3 : ψ (locIdele lam u) = 1 := eq_one_of_pows (hm.pow_right (n + 1)) (hψ _) hpow
  rw [hu, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one] at h3
  exact h3

/-! ## 3. The character -/

theorem not_mem_lam_of {n : ℤ} (h : ¬(7 : ℤ) ∣ n) : (n : 𝓞 E) ∉ lam.asIdeal := fun h1 => h (seven_dvd (mem_lam.1 h1))

theorem ne_zero_of_not_mem {β : 𝓞 E} (h : β ∉ lam.asIdeal) : β ≠ 0 := fun e => h (e ▸ zero_mem _)

theorem nz_mul {β γ : 𝓞 E} (hβ : β ≠ 0) (hγ : γ ≠ 0) : nz (β * γ) (mul_ne_zero hβ hγ) = nz β hβ * nz γ hγ := Units.ext (by simp [nz])

/-- An integer prime to `7` is `±4^j` modulo `7`. -/
theorem res_four (n : ℤ) (h : ¬(7 : ℤ) ∣ n) : ∃ (ε : ℤ) (j : ℕ), (ε = 1 ∨ ε = -1) ∧ (7 : ℤ) ∣ n - ε * 4 ^ j := by
  have : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases this with h1 | h1 | h1 | h1 | h1 | h1
  · exact ⟨1, 0, .inl rfl, by norm_num; omega⟩
  · exact ⟨1, 2, .inl rfl, by norm_num; omega⟩
  · exact ⟨-1, 1, .inr rfl, by norm_num; omega⟩
  · exact ⟨1, 1, .inl rfl, by norm_num; omega⟩
  · exact ⟨-1, 2, .inr rfl, by norm_num; omega⟩
  · exact ⟨-1, 0, .inr rfl, by norm_num; omega⟩

theorem four_not_mem : (4 : 𝓞 E) ∉ lam.asIdeal := by
  have := not_mem_lam_of (n := 4) (by norm_num)
  exact_mod_cast this

/-- **If the value of `4` at `√−7` is `1`, the character is trivial.** -/
theorem eq_one_of_four (ho : IsOpen (ψ.ker : Set (FiniteAdeleRing (𝓞 E) E)ˣ)) (hp : ∀ x : Eˣ, ψ (principalIdele x) = 1) (hu : ∀ v ≠ lam, CharUnramifiedAt ψ v) {m : ℕ} (hm : m.Coprime 7) (hψ : ∀ a, ψ a ^ m = 1)
    (h4 : ψ (locIdele lam (at_ lam (nz 4 (ne_zero_of_not_mem four_not_mem)))) = 1) : ψ = 1 := by
  let g : Eˣ →* ℂˣ := (ψ.comp (locIdele lam)).comp (Units.map (algebraMap E (lam.adicCompletion E)).toMonoidHom)
  have hneg : g (-1) = 1 := at_lam_of_others ho hp (-1) fun v hv => hu v hv _ (by
    rw [val_at]; show v.valuation E (-1 : E) = 1; rw [Valuation.map_neg, map_one])
  have hg4 : g (nz 4 (ne_zero_of_not_mem four_not_mem)) = 1 := h4
  -- every integer prime to `√−7`
  have hall : ∀ (β : 𝓞 E) (hβ : β ∉ lam.asIdeal), g (nz β (ne_zero_of_not_mem hβ)) = 1 := fun β hβ => by
    obtain ⟨n, hn⟩ := exists_residue β
    have hn7 : ¬(7 : ℤ) ∣ n := fun h => hβ (mem_lam.2 (by
      have h1 : s ∣ (n : 𝓞 E) := s_dvd_seven.trans (by exact_mod_cast (Int.cast_dvd_cast (α := 𝓞 E) _ _ h))
      simpa using hn.add h1))
    obtain ⟨ε, j, hε, hd⟩ := res_four n hn7
    have hc : s ∣ β - ((ε * 4 ^ j : ℤ) : 𝓞 E) := by
      have h1 : s ∣ ((n - ε * 4 ^ j : ℤ) : 𝓞 E) := s_dvd_seven.trans (by exact_mod_cast (Int.cast_dvd_cast (α := 𝓞 E) _ _ hd))
      have := hn.add h1
      push_cast at this ⊢
      rwa [sub_add_sub_cancel] at this
    have h7 : ¬(7 : ℤ) ∣ ε * 4 ^ j := fun h => hn7 (by simpa using dvd_add hd h)
    have hγ := not_mem_lam_of h7
    have h2 := at_lam_congr ho hm hψ (ne_zero_of_not_mem hβ) (ne_zero_of_not_mem hγ) hγ hc
    refine (show g (nz β _) = g (nz _ (ne_zero_of_not_mem hγ)) from h2).trans ?_
    rcases hε with rfl | rfl
    · have : nz (((1 * 4 ^ j : ℤ)) : 𝓞 E) (ne_zero_of_not_mem hγ) = nz 4 (ne_zero_of_not_mem four_not_mem) ^ j := Units.ext (by simp [nz])
      rw [this, map_pow, hg4, one_pow]
    · have : nz (((-1 * 4 ^ j : ℤ)) : 𝓞 E) (ne_zero_of_not_mem hγ) = -1 * nz 4 (ne_zero_of_not_mem four_not_mem) ^ j := Units.ext (by simp [nz])
      rw [this, map_mul, map_pow, hg4, one_pow, hneg, one_mul]
  -- every place but `√−7`
  have hv : ∀ v ≠ lam, ∀ x : (v.adicCompletion E)ˣ, ψ (locIdele v x) = 1 := fun v hv x => by
    obtain ⟨β, hβ⟩ := (pid.principal v.asIdeal).principal
    have hβ' : v.asIdeal = Ideal.span {β} := hβ
    have h0 : β ≠ 0 := fun e => v.ne_bot (by rw [hβ', e]; simp)
    have hl : β ∉ lam.asIdeal := fun h => hv (HeightOneSpectrum.ext (v.isMaximal.eq_of_le lam.isPrime.ne_top (by rw [hβ', Ideal.span_singleton_le_iff_mem]; exact h)))
    have h1 := ψ_gen ho hp hu hv h0 hβ'
    rw [show ψ (locIdele lam (at_ lam (nz β h0))) = 1 from hall β hl, inv_one] at h1
    have h2 := CharUnramifiedAt.apply_locIdele_eq_zpow (hu v hv) (at_ v (nz β h0))
    have h3 : Valued.v (at_ v (nz β h0)).val = WithZero.exp (-1 : ℤ) := by
      rw [val_at]; exact (v.valuation_of_algebraMap β).trans (v.intValuation_singleton h0 hβ')
    rw [h1, h3, WithZero.log_exp, neg_neg, zpow_one] at h2
    rw [CharUnramifiedAt.apply_locIdele_eq_zpow (hu v hv) x, ← h2, one_zpow]
  -- `√−7`
  have hl : ∀ x : (lam.adicCompletion E)ˣ, ψ (locIdele lam x) = 1 := fun x => by
    obtain ⟨U, hU, h1⟩ := near_one ho lam
    have hc : ContinuousAt (fun y : lam.adicCompletion E => y * (x⁻¹).val) x.val := (continuous_id.mul continuous_const).continuousAt
    have hW : (fun y : lam.adicCompletion E => y * (x⁻¹).val) ⁻¹' U ∩ {0}ᶜ ∈ 𝓝 x.val := inter_mem (hc.preimage_mem_nhds (by simpa using hU)) (isOpen_compl_singleton.mem_nhds x.ne_zero)
    obtain ⟨y, hy, r, rfl⟩ := mem_closure_iff_nhds.1 (HeightOneSpectrum.denseRange_algebraMap (K := E) lam x.val) _ hW
    have hr : r ≠ 0 := fun e => hy.2 (by rw [e, map_zero]; rfl)
    have h2 : ψ (locIdele lam (at_ lam (Units.mk0 r hr) * x⁻¹)) = 1 := h1 _ hy.1
    rw [map_mul, map_mul, at_lam_of_others ho hp _ fun v h => hv v h _, one_mul, map_inv, map_inv, inv_eq_one] at h2
    exact h2
  refine MonoidHom.ext fun a => one_of_local ho fun v => ?_
  by_cases h : v = lam
  · subst h; exact hl _
  · exact hv v h _

/-- **A character that is `1` at a prime over `2` is trivial.** -/
theorem eq_one_of_two (ho : IsOpen (ψ.ker : Set (FiniteAdeleRing (𝓞 E) E)ˣ)) (hp : ∀ x : Eˣ, ψ (principalIdele x) = 1) (hu : ∀ v ≠ lam, CharUnramifiedAt ψ v) {m : ℕ} (hm : m.Coprime 7) (hψ : ∀ a, ψ a ^ m = 1)
    {v : HeightOneSpectrum (𝓞 E)} (h2 : (2 : 𝓞 E) ∈ v.asIdeal) (h : ∀ x : (v.adicCompletion E)ˣ, ψ (locIdele v x) = 1) : ψ = 1 := by
  obtain ⟨β, e, hc⟩ := over_two v h2
  have hv : v ≠ lam := by
    rintro rfl
    exact not_mem_lam_of (n := 2) (by norm_num) (by exact_mod_cast h2)
  have h0 : β ≠ 0 := fun e' => v.ne_bot (by rw [e, e']; simp)
  refine eq_one_of_four ho hp hu hm hψ ?_
  have h1 := ψ_gen ho hp hu hv h0 e
  rw [h, eq_comm, inv_eq_one] at h1
  rw [← at_lam_congr ho hm hψ h0 (ne_zero_of_not_mem four_not_mem) four_not_mem hc, h1]

/-- **A character of order two is trivial.** -/
theorem eq_one_of_sq (ho : IsOpen (ψ.ker : Set (FiniteAdeleRing (𝓞 E) E)ˣ)) (hp : ∀ x : Eˣ, ψ (principalIdele x) = 1) (hu : ∀ v ≠ lam, CharUnramifiedAt ψ v) (hψ : ∀ a, ψ a ^ 2 = 1) : ψ = 1 := by
  refine eq_one_of_four ho hp hu (by norm_num) hψ ?_
  have h2 : (2 : 𝓞 E) ≠ 0 := two_ne_zero
  have e : nz 4 (ne_zero_of_not_mem four_not_mem) = nz 2 h2 ^ 2 := Units.ext (by
    show algebraMap (𝓞 E) E 4 = algebraMap (𝓞 E) E 2 ^ 2
    rw [← map_pow]; norm_num)
  have e' : at_ lam (nz 2 h2 ^ 2) = at_ lam (nz 2 h2) ^ 2 := map_pow _ _ _
  rw [e, e', map_pow, map_pow, hψ]

end RH.SU3Form

end

#print axioms RH.SU3Form.eq_one_of_two
#print axioms RH.SU3Form.eq_one_of_sq
