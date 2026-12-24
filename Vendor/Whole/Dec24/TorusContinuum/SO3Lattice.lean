import Vendor.Whole.Dec22.HartnollAdelic.SO3Torus
import Vendor.Whole.Dec22.YangMillsTheta.GenusZeta
import Vendor.Whole.Dec22.YangMillsTheta.HeckeLimit

/-!
# SO(3) Yang–Mills in two dimensions: the no-flux sector of the SU(2) lattice, its continuum limit, every genus

The average of the SU(2) theory with and without one unit of 't Hooft flux keeps the integer spins `j = k/2`, the
representations of `SO(3) = SU(2)/{±1}`.

* `hasSum_latticeSO3`: on the `(m + 1) × (n + 1)` lattice torus, `(Z[0] + Z[1])/2 / Z_β^A = ∑_j ĉ_{2j}(β)^A`.
* `tendsto_latticeSO3`: it converges to Hartnoll–Yang's `RH.YangMillsTheta.ymTorusSO3 t` when `β → ∞`, `A/(2β) → t`;
  `tendsto_hecke_torus_twisted`, `tendsto_hecke_SO3`: the same at the Hecke-matched coupling as `q → 1⁺`.
* `ymGenusSO3 g`, `hasSum_ymGenusSO3`: in genus `g`, `(ymGenus g + ymGenusTwisted g)/2 = ∑_j (2j + 1)^{2−2g} e^{−4j(j+1)t}`;
  `hasSum_genusLatticeSO3`: its lattice form `∑_j (2j + 1)^{2−2g} κ_{2j}^{n+1}`; `tendsto_genusSO3`: the continuum limit.
* `mellin_genusHeatSO3`: the area transform in genus `g` is `(1 − 2^{−(2s+2g−2)}) Γ(s) ζ(2s + 2g − 2)`.
* `ymGenusSO3_one`, `genusHeatSO3_one`: genus one is Hartnoll–Yang's torus `ymTorusSO3`, `heatTraceSO3`.

Why it is here: Hartnoll–Yang's adelic model has Archimedean group `SO(3)` and only the torus (`RH.YangMillsTheta.ymTorusSO3`,
`mellin_heatTraceSO3`). This makes their torus the limit of a lattice integral (the flux average of Seth's SU(2) lattice
torus) and carries it to every genus glued by `RH.YangMillsTheta.genusZ`, with the transform at `ζ(2s + 2g − 2)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TorusContinuum

open Real Filter Topology RH.YangMillsTheta RH.BoostRotation RH.ClassGaugeBridge

/-! ## The torus -/

/-- **The no-flux sector of the SU(2) lattice torus is the SO(3) lattice torus**:
`(Z[0] + Z[1])/2 / Z_β^A = ∑_j ĉ_{2j}(β)^A`, `A = (m + 1)(n + 1)`. -/
theorem hasSum_latticeSO3 {β : ℝ} (hβ : 0 < β) (m n : ℕ) :
    HasSum (fun j : ℕ => YMCentre.Toy2D.cHat β (2 * j) ^ ((m + 1) * (n + 1)))
      ((YMCentre.Toy2D.torusZ m n β 0 + YMCentre.Toy2D.torusZ m n β 1) / 2 /
        YMCentre.Toy2D.Zβ β ^ ((m + 1) * (n + 1))) := by
  set f : ℕ → ℝ := fun k => (YMCentre.Toy2D.cHat β k ^ ((m + 1) * (n + 1)) +
    (-1) ^ k * YMCentre.Toy2D.cHat β k ^ ((m + 1) * (n + 1))) / 2 with hf
  have h : HasSum f ((YMCentre.Toy2D.torusZ m n β 0 + YMCentre.Toy2D.torusZ m n β 1) / 2 /
      YMCentre.Toy2D.Zβ β ^ ((m + 1) * (n + 1))) := by
    have h0 := YMCentre.Toy2D.torusZ_div_hasSum m n hβ 0
    have h1 := YMCentre.Toy2D.torusZ_div_hasSum m n hβ 1
    simp only [ZMod.val_zero, mul_zero, pow_zero, one_mul, ZMod.val_one, mul_one] at h0 h1
    have e : (YMCentre.Toy2D.torusZ m n β 0 + YMCentre.Toy2D.torusZ m n β 1) / 2 /
        YMCentre.Toy2D.Zβ β ^ ((m + 1) * (n + 1)) =
        (YMCentre.Toy2D.torusZ m n β 0 / YMCentre.Toy2D.Zβ β ^ ((m + 1) * (n + 1)) +
          YMCentre.Toy2D.torusZ m n β 1 / YMCentre.Toy2D.Zβ β ^ ((m + 1) * (n + 1))) / 2 := by ring
    rw [e]
    exact (h0.add h1).div_const 2
  have hodd : ∀ k, k ∉ Set.range (fun j : ℕ => 2 * j) → f k = 0 := by
    intro k hk
    have hk' : ¬ Even k := fun ⟨j, hj⟩ => hk ⟨j, by show 2 * j = k; omega⟩
    rw [Nat.not_even_iff_odd] at hk'
    simp [hf, hk'.neg_one_pow]
  have hinj : Function.Injective (fun j : ℕ => 2 * j) := fun a b h => by simpa using h
  refine ((hinj.hasSum_iff hodd).2 h).congr_fun fun j => ?_
  simp only [hf, Function.comp, pow_mul, neg_one_sq, one_pow, one_mul]
  ring

/-- **The SO(3) lattice torus converges to Hartnoll–Yang's SO(3) torus.** -/
theorem tendsto_latticeSO3 {ι : Type*} {l : Filter ι} {b : ι → ℝ} {m n : ι → ℕ} {t : ℝ} (ht : 0 < t)
    (hb : Tendsto b l atTop) (hA : Tendsto (fun i => (((m i + 1) * (n i + 1) : ℕ) : ℝ) / (2 * b i)) l (𝓝 t)) :
    Tendsto (fun i => (YMCentre.Toy2D.torusZ (m i) (n i) (b i) 0 + YMCentre.Toy2D.torusZ (m i) (n i) (b i) 1) / 2 /
      YMCentre.Toy2D.Zβ (b i) ^ ((m i + 1) * (n i + 1))) l (𝓝 (ymTorusSO3 t)) := by
  have h := ((tendsto_torus ht hb hA).add (tendsto_torus_twisted ht hb hA)).div_const 2
  refine h.congr fun i => ?_
  ring

/-- The twisted lattice torus at the Hecke-matched coupling converges to `ymTorusTwisted t` as `q → 1⁺`. -/
theorem tendsto_hecke_torus_twisted {ι : Type*} {l : Filter ι} {q : ι → ℝ} {m n : ι → ℕ} {t : ℝ} (ht : 0 < t)
    (hq : Tendsto q l (𝓝[>] 1))
    (hA : Tendsto (fun i => (((m i + 1) * (n i + 1) : ℕ) : ℝ) * rapidity (q i) ^ 2 / 6) l (𝓝 t)) :
    Tendsto (fun i => YMCentre.Toy2D.torusZ (m i) (n i) (matchedCoupling (q i)) 1 /
      YMCentre.Toy2D.Zβ (matchedCoupling (q i)) ^ ((m i + 1) * (n i + 1))) l (𝓝 (ymTorusTwisted t)) := by
  have hgt : ∀ᶠ i in l, 1 < q i := hq.eventually self_mem_nhdsWithin
  refine tendsto_torus_twisted ht (tendsto_matchedCoupling hq) ?_
  have h := (hA.mul_const 3).div (tendsto_matchedCoupling_mul_sq hq) (by norm_num)
  rw [show t * 3 / 3 = t by ring] at h
  refine h.congr' (hgt.mono fun i hi => ?_)
  have h1 := (matchedCoupling_pos hi).ne'
  have h2 := (rapidity_pos' hi).ne'
  simp only [Pi.div_apply]
  field_simp
  ring

/-- **The Hecke-matched SO(3) lattice torus converges to Hartnoll–Yang's SO(3) torus** as `q → 1⁺`. -/
theorem tendsto_hecke_SO3 {ι : Type*} {l : Filter ι} {q : ι → ℝ} {m n : ι → ℕ} {t : ℝ} (ht : 0 < t)
    (hq : Tendsto q l (𝓝[>] 1))
    (hA : Tendsto (fun i => (((m i + 1) * (n i + 1) : ℕ) : ℝ) * rapidity (q i) ^ 2 / 6) l (𝓝 t)) :
    Tendsto (fun i => (YMCentre.Toy2D.torusZ (m i) (n i) (matchedCoupling (q i)) 0 +
      YMCentre.Toy2D.torusZ (m i) (n i) (matchedCoupling (q i)) 1) / 2 /
        YMCentre.Toy2D.Zβ (matchedCoupling (q i)) ^ ((m i + 1) * (n i + 1))) l (𝓝 (ymTorusSO3 t)) := by
  have h := ((tendsto_hecke_torus ht hq hA).add (tendsto_hecke_torus_twisted ht hq hA)).div_const 2
  refine h.congr fun i => ?_
  ring

/-! ## Every genus -/

/-- **Continuum SO(3) Yang–Mills on the closed surface of genus `g`**: the flux average. -/
def ymGenusSO3 (g : ℕ) (t : ℝ) : ℝ := (ymGenus g t + ymGenusTwisted g t) / 2

/-- The same with the Casimir shifted to `(k + 1)²`. -/
def genusHeatSO3 (g : ℕ) (t : ℝ) : ℝ := (genusHeat g t + genusHeatTwisted g t) / 2

theorem summable_genus_twisted (g : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℕ => (-1) ^ k * ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * rexp (-((k : ℝ) * (k + 2)) * t) := by
  refine Summable.of_norm ((summable_genus g ht).congr fun k => ?_)
  rw [mul_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

/-- **SO(3) in genus `g` sums over the integer spins**: `ymGenusSO3 g t = ∑_j (2j + 1)^{2−2g} e^{−4j(j+1)t}`. -/
theorem hasSum_ymGenusSO3 (g : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun j : ℕ => ((2 * j + 1 : ℕ) : ℝ) ^ (2 - 2 * (g : ℤ)) * rexp (-(4 * ((j : ℝ) * (j + 1))) * t))
      (ymGenusSO3 g t) := by
  set f : ℕ → ℝ := fun k => (((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * rexp (-((k : ℝ) * (k + 2)) * t) +
    (-1) ^ k * ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * rexp (-((k : ℝ) * (k + 2)) * t)) / 2 with hf
  have h : HasSum f (ymGenusSO3 g t) :=
    ((summable_genus g ht).hasSum.add (summable_genus_twisted g ht).hasSum).div_const 2
  have hodd : ∀ k, k ∉ Set.range (fun j : ℕ => 2 * j) → f k = 0 := by
    intro k hk
    have hk' : ¬ Even k := fun ⟨j, hj⟩ => hk ⟨j, by show 2 * j = k; omega⟩
    rw [Nat.not_even_iff_odd] at hk'
    simp [hf, hk'.neg_one_pow]
  have hinj : Function.Injective (fun j : ℕ => 2 * j) := fun a b h => by simpa using h
  refine ((hinj.hasSum_iff hodd).2 h).congr_fun fun j => ?_
  simp only [hf, Function.comp, pow_mul, neg_one_sq, one_pow, one_mul]
  have e1 : ((2 * j : ℕ) : ℝ) + 1 = ((2 * j + 1 : ℕ) : ℝ) := by push_cast; ring
  have e2 : -(((2 * j : ℕ) : ℝ) * (((2 * j : ℕ) : ℝ) + 2)) * t = -(4 * ((j : ℝ) * (j + 1))) * t := by
    push_cast; ring
  rw [e1, e2]
  ring

/-- **The SO(3) lattice in genus `g`**: `(Z_g[0] + Z_g[1])/2 / Z_β^{n+1} = ∑_j (2j + 1)^{2−2g} κ_{2j}^{n+1}`. -/
theorem hasSum_genusLatticeSO3 {β : ℝ} (hβ : 0 < β) (g n : ℕ) :
    HasSum (fun j : ℕ => ((2 * j + 1 : ℕ) : ℝ) ^ (2 - 2 * (g : ℤ)) * YMCentre.Toy2D.kappa β (2 * j) ^ (n + 1))
      ((genusZ β g n 0 + genusZ β g n 1) / 2 / YMCentre.Toy2D.Zβ β ^ (n + 1)) := by
  set f : ℕ → ℝ := fun k => (((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * YMCentre.Toy2D.kappa β k ^ (n + 1) +
    (-1) ^ k * ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * YMCentre.Toy2D.kappa β k ^ (n + 1)) / 2 with hf
  have h : HasSum f ((genusZ β g n 0 + genusZ β g n 1) / 2 / YMCentre.Toy2D.Zβ β ^ (n + 1)) := by
    have h0 := genusZ_hasSum hβ g n 0
    have h1 := genusZ_hasSum hβ g n 1
    simp only [ZMod.val_zero, mul_zero, pow_zero, one_mul, ZMod.val_one, mul_one] at h0 h1
    have e : (genusZ β g n 0 + genusZ β g n 1) / 2 / YMCentre.Toy2D.Zβ β ^ (n + 1) =
        (genusZ β g n 0 / YMCentre.Toy2D.Zβ β ^ (n + 1) + genusZ β g n 1 / YMCentre.Toy2D.Zβ β ^ (n + 1)) / 2 := by
      ring
    rw [e]
    exact (h0.add h1).div_const 2
  have hodd : ∀ k, k ∉ Set.range (fun j : ℕ => 2 * j) → f k = 0 := by
    intro k hk
    have hk' : ¬ Even k := fun ⟨j, hj⟩ => hk ⟨j, by show 2 * j = k; omega⟩
    rw [Nat.not_even_iff_odd] at hk'
    simp [hf, hk'.neg_one_pow]
  have hinj : Function.Injective (fun j : ℕ => 2 * j) := fun a b h => by simpa using h
  refine ((hinj.hasSum_iff hodd).2 h).congr_fun fun j => ?_
  simp only [hf, Function.comp, pow_mul, neg_one_sq, one_pow, one_mul]
  have e1 : ((2 * j : ℕ) : ℝ) + 1 = ((2 * j + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [e1]
  ring

/-- **The continuum limit of SO(3) lattice Yang–Mills in genus `g`.** -/
theorem tendsto_genusSO3 (g : ℕ) {ι : Type*} {l : Filter ι} {b : ι → ℝ} {n : ι → ℕ} {t : ℝ} (ht : 0 < t)
    (hb : Tendsto b l atTop) (hA : Tendsto (fun i => ((n i + 1 : ℕ) : ℝ) / (2 * b i)) l (𝓝 t)) :
    Tendsto (fun i => (genusZ (b i) g (n i) 0 + genusZ (b i) g (n i) 1) / 2 / YMCentre.Toy2D.Zβ (b i) ^ (n i + 1)) l
      (𝓝 (ymGenusSO3 g t)) := by
  have h := ((tendsto_genus g ht hb hA).add (tendsto_genus_twisted g ht hb hA)).div_const 2
  refine h.congr fun i => ?_
  ring

/-- **The area transform of SO(3) Yang–Mills in genus `g` is `(1 − 2^{−(2s+2g−2)}) Γ(s) ζ(2s + 2g − 2)`**, the sum over
odd `n` of `Γ(s) n^{−(2s+2g−2)}`. -/
theorem mellin_genusHeatSO3 (g : ℕ) {s : ℂ} (h0 : 0 < s.re) (hs : 3 / 2 < s.re + g) :
    mellin (fun t => (genusHeatSO3 g t : ℂ)) s =
      (1 - 2 ^ (-(2 * s + 2 * g - 2))) * (Complex.Gamma s * riemannZeta (2 * s + 2 * g - 2)) := by
  have hz : 1 < (2 * s + 2 * (g : ℂ) - 2).re := by simp; linarith
  have hsum : Summable fun k : ℕ =>
      ‖(1 + (-1 : ℂ) ^ k) / 2 * ((k : ℂ) + 1) ^ (2 - 2 * (g : ℤ))‖ / (((k : ℝ) + 1) ^ 2) ^ s.re := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (summable_genus_rpow g hs)
    have hb : ‖((1 + (-1 : ℂ) ^ k) / 2)‖ ≤ 1 := by
      rcases neg_one_pow_eq_or ℂ k with h | h <;> rw [h] <;> norm_num
    have hn : ‖((k : ℂ) + 1) ^ (2 - 2 * (g : ℤ))‖ = ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) := by
      rw [norm_zpow, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hp : 0 < (((k : ℝ) + 1) ^ 2) ^ s.re := by positivity
    rw [norm_mul, hn, div_le_div_iff_of_pos_right hp]
    calc ‖(1 + (-1 : ℂ) ^ k) / 2‖ * ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) ≤ 1 * ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := one_mul _
  have h := hasSum_mellin (a := fun k : ℕ => (1 + (-1 : ℂ) ^ k) / 2 * ((k : ℂ) + 1) ^ (2 - 2 * (g : ℤ)))
    (p := fun k : ℕ => ((k : ℝ) + 1) ^ 2) (F := fun t => (genusHeatSO3 g t : ℂ)) (fun k => Or.inr (by positivity)) h0
    (fun t ht => by
      have := Complex.hasSum_ofReal.2 (((hasSum_genusHeat g ht).add (hasSum_genusHeatTwisted g ht)).div_const 2)
      refine this.congr_fun fun k => ?_
      push_cast
      ring)
    hsum
  refine h.unique ?_
  rw [mul_left_comm]
  refine ((hasSum_odd_zeta hz).mul_left (Complex.Gamma s)).congr_fun fun k => ?_
  rw [mul_div_assoc, mul_div_assoc, genus_term]
  ring

/-! ## Genus one is Hartnoll–Yang's torus -/

theorem ymGenusSO3_one : ymGenusSO3 1 = ymTorusSO3 := by
  funext t
  simp only [ymGenusSO3, ymGenus_one, ymGenusTwisted_one, ymTorusSO3]

theorem genusHeatSO3_one : genusHeatSO3 1 = heatTraceSO3 := by
  funext t
  simp only [genusHeatSO3, genusHeat, genusHeatTwisted, ymGenus_one, ymGenusTwisted_one, heatTraceSO3, heatTrace,
    heatTraceTwisted]

theorem genusHeatSO3_eq (g : ℕ) (t : ℝ) : genusHeatSO3 g t = rexp (-t) * ymGenusSO3 g t := by
  simp only [genusHeatSO3, genusHeat, genusHeatTwisted, ymGenusSO3]
  ring

end RH.TorusContinuum
