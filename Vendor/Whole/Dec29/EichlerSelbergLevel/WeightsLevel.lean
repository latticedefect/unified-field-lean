import Vendor.Whole.Dec29.EichlerSelbergLevel.DimLevel
import Vendor.Whole.Dec29.EichlerSelberg.Assemble

/-!
# Eichler–Selberg in weights 4 and 6 at every level `n`

`dim W₂ = dim W₄ = 1` (`finrank_W2`, `finrank_W4`): the period polynomials in weights 4 and 6 are the Eisenstein line
`1 − X^w` alone (`S₄ = S₆ = 0`). On it `T̃_n` is `24 σ_{w+1}(n)` (`hk_eisP_level`), and against `trace_W_level`:

* **`classSum_two_level`**: `Σ_{t² < 4n} (t² − n) H(4n − t²) = −λ₃(n) + [□]·3n/6`;
* **`classSum_four_level`**: `Σ_{t² < 4n} h₄(t, n) H(4n − t²) = −λ₅(n) + [□]·5n²/6`,

at every `n ≥ 1`, `λ_k(n) = Σ_{d ∣ n} min(d, n/d)^k`, `[□] = 1` if `n` is a square (the scalar matrices, `t² = 4n`, which
the tree's `hurwitz12 0 = 0` leaves out of the class sum).
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerSelbergLevel

open RH.EichlerSelberg Polynomial LinearMap RH.LefschetzTau

theorem eisP_ne_zero (w : ℕ) (hw0 : w ≠ 0) : eisP w ≠ 0 := by
  intro h
  have := congrArg (fun R : degreeLT ℂ (w + 1) => (R : ℂ[X]).coeff 0) h
  simp [eisP, coeff_one, coeff_X_pow] at this
  omega

/-- **When `W_w` is the Eisenstein line, `tr(T̃_n | W_w) = 24 σ_{w+1}(n)`.** -/
theorem trace_W_eis (w : ℕ) (hw : Even w) (hw0 : w ≠ 0)
    (hdim : Module.finrank ℂ (Asub w ⊓ Bsub w : Submodule ℂ (degreeLT ℂ (w + 1))) = 1) {n : ℕ} (hn : 0 < n) :
    LinearMap.trace ℂ (Asub w ⊓ Bsub w : Submodule ℂ (degreeLT ℂ (w + 1)))
      ((hk w n Tt).restrict (mapsTo_inf (maps_A_B w (by exact_mod_cast hn.ne') hw (by exact_mod_cast hn))
        (maps_B_A w (by exact_mod_cast hn.ne') hw (by exact_mod_cast hn)))) = 24 * sigmaC w n := by
  set v : Fin 1 → degreeLT ℂ (w + 1) := ![eisP w] with hv
  set ev : Fin 1 → ℂ := ![24 * sigmaC w n] with hev
  have he : ∀ i, hk w n Tt (v i) = ev i • v i := by
    intro i; fin_cases i; exact hk_eisP_level w hw hn
  have hli : LinearIndependent ℂ v := by
    rw [linearIndependent_unique_iff]
    exact eisP_ne_zero w hw0
  have hEW : eisP w ∈ Asub w ⊓ Bsub w :=
    period_mem_W w hw (F := fun _ => 1) (fun _ => rfl) (eisP w) (fun u _ => by simp [eisP, slashF_S])
  have hle : Submodule.span ℂ (Set.range v) ≤ Asub w ⊓ Bsub w := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exact hEW
  have hspan : Submodule.span ℂ (Set.range v) = Asub w ⊓ Bsub w := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [finrank_span_eq_card hli, hdim]; simp
  rw [← trace_restrict_congr (hk w n Tt) _ _ hspan (RH.EichlerNew.mapsTo_span (hk w n Tt) v ev he),
    RH.EichlerNew.trace_restrict_span (hk w n Tt) v hli ev he]
  simp [hev]

/-- The trace formula on an Eisenstein-only `W_w`, in `ℂ`. -/
theorem classSum_eis_C (w : ℕ) (hw : Even w) (hw0 : w ≠ 0)
    (hdim : Module.finrank ℂ (Asub w ⊓ Bsub w : Submodule ℂ (degreeLT ℂ (w + 1))) = 1) {n : ℕ} (hn : 0 < n) :
    24 * sigmaC w n = 24 * (-((RH.WeilES.weightedClassSum n w : ℚ) : ℂ) + hypC w n) + 4 * ((w : ℂ) + 1) * sqC w n := by
  rw [← trace_W_eis w hw hw0 hdim hn, trace_W_level w hw hw0 hn]

/-- **Eichler–Selberg in weight 4 at every level `n ≥ 1`**: `Σ_{t² < 4n} (t² − n) H(4n − t²) = −λ₃(n) + [□]·3n/6`. -/
theorem classSum_two_level {n : ℕ} (hn : 0 < n) :
    RH.WeilES.weightedClassSum n 2 = -lamQ 3 n + sqInd n * 3 * n / 6 := by
  have h := classSum_eis_C 2 (by decide) (by decide) finrank_W2 hn
  have hsq : sqC 2 n = _ := sqC_eq 1 hn
  rw [sigmaC_eq, hypC_eq, hsq] at h
  apply Rat.cast_injective (α := ℂ)
  push_cast at h ⊢
  linear_combination h / 24

/-- **Eichler–Selberg in weight 6 at every level `n ≥ 1`**: `Σ_{t² < 4n} h₄(t, n) H(4n − t²) = −λ₅(n) + [□]·5n²/6`. -/
theorem classSum_four_level {n : ℕ} (hn : 0 < n) :
    RH.WeilES.weightedClassSum n 4 = -lamQ 5 n + sqInd n * 5 * (n : ℚ) ^ 2 / 6 := by
  have h := classSum_eis_C 4 (by decide) (by decide) finrank_W4 hn
  have hsq : sqC 4 n = _ := sqC_eq 2 hn
  rw [sigmaC_eq, hypC_eq, hsq] at h
  apply Rat.cast_injective (α := ℂ)
  push_cast at h ⊢
  linear_combination h / 24

end RH.EichlerSelbergLevel
