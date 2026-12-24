import Vendor.Whole.Dec22.YangMillsTheta.ContinuumLimit

/-!
# The flux glues: SU(2) lattice Yang–Mills on a surface of any genus

A surface with one boundary loop is built on product Haar measure `sunHaar 2`, one piece at a time. Its amplitude is a function of the
holonomy `W` of the loop, the flux through the surface.

* `disc β n`: `n + 1` plaquettes with the Wilson weight `YMCentre.Toy2D.plaqWeight β`, each glued to the last along one link.
* `surface β g n`: `g` handles glued on, each with two new links `a`, `b` and the holonomy `a b a⁻¹ b⁻¹`.
* `genusZ β g n tw`: the closed surface, the loop closed on `1`, or on `−1` for one unit of 't Hooft flux. It has `n + 1` faces,
  `2g + n` links and one vertex, so its Euler characteristic is `2 − 2g`.

Proved, for `β > 0`:

* `CharSeries.glue`: two functions of the flux glue along a loop, `∫ F(U) G(U⁻¹ W) dU`, by multiplying their character coefficients and
  dividing by the dimension `k + 1`; `CharSeries.handle`: a handle divides the coefficient by `(k + 1)²`.
* **`surface_glue`**: a surface of genus `g` and one of genus `h`, glued along their loops, are the surface of genus `g + h`, and the numbers of
  plaquettes add.
* **`genusZ_hasSum`**: `Z/Z_β^{n+1} = ∑_k (±1)^k (k + 1)^{2−2g} κ_k^{n+1}`, Migdal's sum in genus `g`.
* `genusZ_one_eq_torusZ`: at genus one it is the partition function of the `(m + 1) × (n + 1)` lattice torus with as many plaquettes.

Why it is here: `RH.MigdalJoin.migdal_torus` glues the flux of the torus only. This is the gluing for every closed surface, on the lattice
measure, and its continuum limit is the input of `RH.YangMillsTheta.mellin_ymGenus`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.YangMillsTheta

open MeasureTheory StatementsV3 YMCentre.Toy2D
open YMIRBasin.ConcreteHaar (negOne)

/-! ## Functions of the flux and their characters -/

/-- `F` is the character series with coefficients `c`, absolutely convergent against the bound `3 ^ k` on the characters. -/
structure CharSeries (c : ℕ → ℝ) (F : SUN 2 → ℝ) : Prop where
  summable : Summable fun k => |c k| * 3 ^ k
  hasSum : ∀ U, HasSum (fun k => c k * chiK k U) (F U)

namespace CharSeries

variable {c d : ℕ → ℝ} {F G : SUN 2 → ℝ}

theorem norm_le (c : ℕ → ℝ) (k : ℕ) (U : SUN 2) : ‖c k * chiK k U‖ ≤ |c k| * 3 ^ k := by
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_chiK_le k U) (abs_nonneg _)

theorem continuous (h : CharSeries c F) : Continuous F := by
  have e : F = fun U => ∑' k, c k * chiK k U := funext fun U => (h.hasSum U).tsum_eq.symm
  rw [e]
  exact continuous_tsum (fun k => continuous_const.mul (continuous_chiK k)) h.summable fun k U => norm_le c k U

/-- The series may be integrated term by term against a continuous function on a compact probability space. -/
theorem integral {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsProbabilityMeasure μ] (h : CharSeries c F) {φ : X → SUN 2} (hφ : Continuous φ) {ψ : X → ℝ} (hψ : Continuous ψ) :
    HasSum (fun k => c k * ∫ x, chiK k (φ x) * ψ x ∂μ) (∫ x, F (φ x) * ψ x ∂μ) := by
  obtain ⟨M, hM⟩ := (isCompact_univ.image hψ).isBounded.exists_norm_le
  have hM' : ∀ x, ‖ψ x‖ ≤ M := fun x => hM _ ⟨x, Set.mem_univ _, rfl⟩
  have hc : ∀ k, Continuous fun x => c k * (chiK k (φ x) * ψ x) := fun k => continuous_const.mul (((continuous_chiK k).comp hφ).mul hψ)
  have hb : ∀ k x, ‖c k * (chiK k (φ x) * ψ x)‖ ≤ |c k| * 3 ^ k * M := fun k x => by
    rw [← mul_assoc, norm_mul]
    exact mul_le_mul (norm_le c k _) (hM' x) (norm_nonneg _) (by positivity)
  have hs := hasSum_integral_of_summable_integral_norm (μ := μ) (F := fun k x => c k * (chiK k (φ x) * ψ x))
    (fun k => integrable_of_continuous_of_compact _ (hc k))
    (Summable.of_nonneg_of_le (fun k => integral_nonneg fun x => norm_nonneg _) (fun k => integral_norm_le_of_le _ (hb k)) (h.summable.mul_right M))
  have e : ∀ x, ∑' k, c k * (chiK k (φ x) * ψ x) = F (φ x) * ψ x := fun x => by
    have := (h.hasSum (φ x)).mul_right (ψ x)
    simp only [mul_assoc] at this
    exact this.tsum_eq
  simp only [e, integral_const_mul] at hs
  exact hs

end CharSeries

/-- **Characters across a shared loop**: `∫ χ_j(U) χ_k(U⁻¹ W) dU` is `χ_k(W)/(k + 1)` for `j = k` and zero otherwise. -/
theorem chiK_glue (j k : ℕ) (W : SUN 2) :
    ∫ U, chiK j U * chiK k (U⁻¹ * W) ∂sunHaar 2 = if j = k then chiK k W / ((k : ℝ) + 1) else 0 := by
  -- conjugating `W` does not change the integral, so it may be averaged
  have h1 : ∀ g : SUN 2, ∫ U, chiK j U * chiK k (U⁻¹ * (g * W * g⁻¹)) ∂sunHaar 2 = ∫ U, chiK j U * chiK k (U⁻¹ * W) ∂sunHaar 2 := by
    intro g
    rw [← integral_conj_invariant (fun U => chiK j U * chiK k (U⁻¹ * (g * W * g⁻¹))) g]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    simp only
    rw [chiK_conj, show (g * U * g⁻¹)⁻¹ * (g * W * g⁻¹) = g * (U⁻¹ * W) * g⁻¹ by group, chiK_conj]
  have hc : Continuous fun p : SUN 2 × SUN 2 => chiK j p.2 * chiK k (p.2⁻¹ * (p.1 * W * p.1⁻¹)) :=
    ((continuous_chiK j).comp continuous_snd).mul ((continuous_chiK k).comp
      (continuous_snd.inv.mul ((continuous_fst.mul continuous_const).mul continuous_fst.inv)))
  have h2 : ∫ U, chiK j U * chiK k (U⁻¹ * W) ∂sunHaar 2 = ∫ g, ∫ U, chiK j U * chiK k (U⁻¹ * (g * W * g⁻¹)) ∂sunHaar 2 ∂sunHaar 2 := by
    simp only [h1, integral_const, probReal_univ, one_smul]
  rw [h2, integral_integral_swap (integrable_of_continuous_of_compact _ hc)]
  have h3 : ∀ U : SUN 2, ∫ g, chiK j U * chiK k (U⁻¹ * (g * W * g⁻¹)) ∂sunHaar 2 = chiK k W / ((k : ℝ) + 1) * (chiK j U * chiK k U) := fun U => by
    rw [integral_const_mul]
    simp only [chiK_mul_comm k U⁻¹]
    rw [schur_junction_native, chiK_inv]; ring
  simp only [h3]
  rw [integral_const_mul, char_orthonormal openSU2CharacterStatements]
  split_ifs <;> simp

/-- The commutator of two links, averaged: `∫∫ χ_k(a b a⁻¹ b⁻¹ W) = χ_k(W)/(k + 1)²`. -/
theorem chiK_handle (k : ℕ) (W : SUN 2) :
    ∫ p : SUN 2 × SUN 2, chiK k (p.1 * p.2 * p.1⁻¹ * p.2⁻¹ * W) ∂(sunHaar 2).prod (sunHaar 2) = chiK k W / ((k : ℝ) + 1) ^ 2 := by
  have hc : Continuous fun p : SUN 2 × SUN 2 => chiK k (p.1 * p.2 * p.1⁻¹ * p.2⁻¹ * W) := (continuous_chiK k).comp
    ((((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_snd.inv).mul continuous_const)
  rw [integral_prod_symm _ (integrable_of_continuous_of_compact _ hc)]
  have h : ∀ b : SUN 2, ∫ a, chiK k (a * b * a⁻¹ * b⁻¹ * W) ∂sunHaar 2 = 1 / ((k : ℝ) + 1) * (chiK k b * chiK k (b⁻¹ * W)) := fun b => by
    simp only [mul_assoc _ b⁻¹ W]
    rw [schur_junction_native]; ring
  simp only [h]
  rw [integral_const_mul, chiK_glue, if_pos rfl]
  field_simp

namespace CharSeries

variable {c d : ℕ → ℝ} {F G : SUN 2 → ℝ}

/-- **Gluing along a loop** multiplies the coefficients and divides by the dimension. -/
theorem glue (hF : CharSeries c F) (hG : CharSeries d G) :
    CharSeries (fun k => c k * d k / ((k : ℝ) + 1)) fun W => ∫ U, F U * G (U⁻¹ * W) ∂sunHaar 2 where
  summable := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (hF.summable.mul_right (∑' j, |d j| * 3 ^ j))
    have hd : |d k| * 3 ^ k ≤ ∑' j, |d j| * 3 ^ j := hG.summable.le_tsum k fun j _ => by positivity
    rw [abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < k + 1 by positivity)]
    have h1 : |c k| * |d k| / ((k : ℝ) + 1) ≤ |c k| * |d k| := div_le_self (by positivity) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    have h3 : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
    calc |c k| * |d k| / ((k : ℝ) + 1) * 3 ^ k ≤ |c k| * |d k| * 3 ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ |c k| * |d k| * 3 ^ k * 3 ^ k := le_mul_of_one_le_right (by positivity) h3
      _ = |c k| * 3 ^ k * (|d k| * 3 ^ k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  hasSum W := by
    have h : HasSum (fun k => c k * ∫ U, chiK k U * G (U⁻¹ * W) ∂sunHaar 2) (∫ U, F U * G (U⁻¹ * W) ∂sunHaar 2) :=
      hF.integral (μ := sunHaar 2) (φ := id) continuous_id (ψ := fun U => G (U⁻¹ * W)) (hG.continuous.comp (continuous_inv.mul continuous_const))
    refine h.congr_fun fun k => ?_
    have h1 := hG.integral (μ := sunHaar 2) (φ := fun U => U⁻¹ * W) (continuous_inv.mul continuous_const) (continuous_chiK k)
    have h2 : ∀ j, d j * ∫ U, chiK j (U⁻¹ * W) * chiK k U ∂sunHaar 2 = if j = k then d k * (chiK k W / ((k : ℝ) + 1)) else 0 := fun j => by
      simp only [mul_comm (chiK j _)]
      rw [chiK_glue]
      by_cases hjk : k = j
      · subst hjk; simp
      · rw [if_neg hjk, if_neg (Ne.symm hjk), mul_zero]
    simp only [h2] at h1
    have h3 := h1.unique (hasSum_ite_eq k _)
    simp only [mul_comm (chiK k _) (G _)]
    rw [h3]; ring

/-- **A handle** divides the coefficient by the square of the dimension. -/
theorem handle (hF : CharSeries c F) :
    CharSeries (fun k => c k / ((k : ℝ) + 1) ^ 2) fun W => ∫ p : SUN 2 × SUN 2, F (p.1 * p.2 * p.1⁻¹ * p.2⁻¹ * W) ∂(sunHaar 2).prod (sunHaar 2) where
  summable := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hF.summable
    rw [abs_div, abs_of_pos (show (0 : ℝ) < ((k : ℝ) + 1) ^ 2 by positivity)]
    exact mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) (one_le_pow₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))) (by positivity)
  hasSum W := by
    have h := hF.integral (μ := (sunHaar 2).prod (sunHaar 2)) (φ := fun p : SUN 2 × SUN 2 => p.1 * p.2 * p.1⁻¹ * p.2⁻¹ * W)
      ((((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_snd.inv).mul continuous_const) (ψ := fun _ => 1) continuous_const
    simp only [mul_one, chiK_handle] at h
    refine h.congr_fun fun k => by ring

end CharSeries

/-! ## Surfaces on the lattice -/

/-- A disc of `n + 1` plaquettes, as a function of the holonomy of its boundary loop: each new plaquette is glued along one link. -/
def disc (β : ℝ) : ℕ → SUN 2 → ℝ
  | 0 => plaqWeight β
  | n + 1 => fun W => ∫ U, disc β n U * plaqWeight β (U⁻¹ * W) ∂sunHaar 2

/-- A surface of genus `g` with `n + 1` plaquettes and one boundary loop: each handle has two new links. -/
def surface (β : ℝ) : ℕ → ℕ → SUN 2 → ℝ
  | 0, n => disc β n
  | g + 1, n => fun W => ∫ p : SUN 2 × SUN 2, surface β g n (p.1 * p.2 * p.1⁻¹ * p.2⁻¹ * W) ∂(sunHaar 2).prod (sunHaar 2)

/-- The partition function of the closed surface of genus `g` with `n + 1` plaquettes, with `tw` units of 't Hooft flux. -/
def genusZ (β : ℝ) (g n : ℕ) (tw : ZMod 2) : ℝ := surface β g n (negOne ^ tw.val)

variable {β : ℝ}

theorem plaqWeight_series (hβ : 0 < β) : CharSeries (fun k => ((k : ℝ) + 1) * (kappa β k * Zβ β)) (plaqWeight β) where
  summable := by simpa only [aW_eq_kappa] using summable_aW hβ
  hasSum U := by simpa only [aW_eq_kappa] using hasSum_plaqWeight hβ U

theorem disc_series (hβ : 0 < β) : ∀ n, CharSeries (fun k => ((k : ℝ) + 1) * (kappa β k * Zβ β) ^ (n + 1)) (disc β n)
  | 0 => by
    show CharSeries _ (plaqWeight β)
    simpa only [zero_add, pow_one] using plaqWeight_series hβ
  | n + 1 => by
    have h := (disc_series hβ n).glue (plaqWeight_series hβ)
    have e : (fun k : ℕ => ((k : ℝ) + 1) * (kappa β k * Zβ β) ^ (n + 1) * (((k : ℝ) + 1) * (kappa β k * Zβ β)) / ((k : ℝ) + 1))
        = fun k : ℕ => ((k : ℝ) + 1) * (kappa β k * Zβ β) ^ (n + 1 + 1) := by
      funext k; have : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    rw [e] at h; exact h

/-- **The amplitude of a surface of genus `g`** with one boundary loop, in characters of its flux. -/
theorem surface_series (hβ : 0 < β) (n : ℕ) :
    ∀ g, CharSeries (fun k => ((k : ℝ) + 1) * (kappa β k * Zβ β) ^ (n + 1) / ((k : ℝ) + 1) ^ (2 * g)) (surface β g n)
  | 0 => by
    show CharSeries _ (disc β n)
    simpa only [mul_zero, pow_zero, div_one] using disc_series hβ n
  | g + 1 => by
    have h := (surface_series hβ n g).handle
    have e : (fun k : ℕ => ((k : ℝ) + 1) * (kappa β k * Zβ β) ^ (n + 1) / ((k : ℝ) + 1) ^ (2 * g) / ((k : ℝ) + 1) ^ 2)
        = fun k : ℕ => ((k : ℝ) + 1) * (kappa β k * Zβ β) ^ (n + 1) / ((k : ℝ) + 1) ^ (2 * (g + 1)) := by
      funext k; rw [div_div, ← pow_add]; rfl
    rw [e] at h; exact h

/-- **Surfaces glue**: genus `g` and genus `h` along their loops give genus `g + h`, and the plaquettes add. -/
theorem surface_glue (hβ : 0 < β) (g h n m : ℕ) (W : SUN 2) :
    ∫ U, surface β g n U * surface β h m (U⁻¹ * W) ∂sunHaar 2 = surface β (g + h) (n + m + 1) W := by
  have h1 := ((surface_series hβ n g).glue (surface_series hβ m h)).hasSum W
  refine h1.unique (((surface_series hβ (n + m + 1) (g + h)).hasSum W).congr_fun fun k => ?_)
  have : ((k : ℝ) + 1) ≠ 0 := by positivity
  congr 1
  rw [show n + m + 1 + 1 = (n + 1) + (m + 1) by ring, mul_add 2 g h, pow_add, pow_add]
  field_simp
  ring

theorem chiK_one (k : ℕ) : chiK k 1 = (k : ℝ) + 1 := by
  have h : YMCentre.Compactified.halfReTr (1 : SUN 2) = 1 := by simp [YMCentre.Compactified.halfReTr]
  rw [chiK, h, Polynomial.Chebyshev.U_eval_one]; push_cast; ring

/-- The dimension to the power of the Euler characteristic. -/
theorem dim_euler (g k : ℕ) : ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) = ((k : ℝ) + 1) ^ 2 / ((k : ℝ) + 1) ^ (2 * g) := by
  rw [zpow_sub₀ (by positivity)]; norm_cast

/-- **Migdal's sum in genus `g`**: `Z/Z_β^{n+1} = ∑_k (−1)^{k tw} (k + 1)^{2−2g} κ_k^{n+1}`, on product Haar measure. -/
theorem genusZ_hasSum (hβ : 0 < β) (g n : ℕ) (tw : ZMod 2) :
    HasSum (fun k : ℕ => (-1) ^ (k * tw.val) * ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * kappa β k ^ (n + 1)) (genusZ β g n tw / Zβ β ^ (n + 1)) := by
  have hZ : Zβ β ^ (n + 1) ≠ 0 := pow_ne_zero _ (Zβ_pos β).ne'
  refine (((surface_series hβ n g).hasSum (negOne ^ tw.val)).div_const (Zβ β ^ (n + 1))).congr_fun fun k => ?_
  have h1 := chiK_negOne_pow_mul k tw.val 1
  rw [mul_one, chiK_one] at h1
  rw [h1, dim_euler, mul_pow]
  field_simp

/-- **Genus one is the lattice torus** with the same number of plaquettes. -/
theorem genusZ_one_eq_torusZ (hβ : 0 < β) (m n : ℕ) (tw : ZMod 2) : genusZ β 1 (m * n + m + n) tw = torusZ m n β tw := by
  have h1 := genusZ_hasSum hβ 1 (m * n + m + n) tw
  have h2 := torusZ_div_hasSum m n hβ tw
  have hA : m * n + m + n + 1 = (m + 1) * (n + 1) := by ring
  simp only [hA, Nat.cast_one, mul_one, sub_self, zpow_zero, kappa_eq_cHat openSU2CharacterStatements] at h1
  exact (div_left_inj' (pow_ne_zero _ (Zβ_pos β).ne')).1 (h1.unique h2)

/-! ## The continuum limit -/

theorem summable_dim_sq {t : ℝ} (ht : 0 < t) : Summable fun k : ℕ => ((k : ℝ) + 1) ^ 2 * Real.exp (-t) ^ k := by
  have hq : ‖Real.exp (-t)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith
  have h := ((summable_pow_mul_geometric_of_norm_lt_one 2 hq).add ((summable_pow_mul_geometric_of_norm_lt_one 1 hq).mul_left 2)).add
    (summable_geometric_of_norm_lt_one hq)
  exact h.congr fun k => by ring

open Filter Topology in
/-- The limit inside the sum over representations, for coefficients that grow at most like the square of the dimension. -/
theorem tendsto_tsum_weight_sq {ι : Type*} {l : Filter ι} {b : ι → ℝ} {A : ι → ℕ} {t : ℝ} (ht : 0 < t) (hb : Tendsto b l atTop)
    (hA : Tendsto (fun i => (A i : ℝ) / (2 * b i)) l (𝓝 t)) (ε : ℕ → ℝ) (hε : ∀ k : ℕ, |ε k| ≤ ((k : ℝ) + 1) ^ 2) :
    Tendsto (fun i => ∑' k, ε k * weight k (b i) ^ A i) l (𝓝 (∑' k : ℕ, ε k * Real.exp (-((k : ℝ) * (k + 2)) * t))) := by
  refine tendsto_tsum_of_dominated_convergence (summable_dim_sq ht) (fun k => (tendsto_weight_pow hb hA k).const_mul (ε k)) ?_
  have h1 := tendsto_weight_pow hb hA 1
  have hlt : Real.exp (-(((1 : ℕ) : ℝ) * ((1 : ℕ) + 2)) * t) < Real.exp (-t) := by
    rw [Real.exp_lt_exp]; push_cast; linarith
  filter_upwards [h1.eventually_lt_const hlt, hb.eventually_gt_atTop 0] with i hi hbi k
  have hw := (weight_pos k hbi).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hw _)]
  have h2 : weight k (b i) ^ A i ≤ Real.exp (-t) ^ k :=
    calc weight k (b i) ^ A i ≤ (weight 1 (b i) ^ k) ^ A i := pow_le_pow_left₀ hw (weight_le_pow k hbi) _
      _ = (weight 1 (b i) ^ A i) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ Real.exp (-t) ^ k := pow_le_pow_left₀ (pow_nonneg (weight_pos 1 hbi).le _) hi.le _
  exact mul_le_mul (hε k) h2 (pow_nonneg hw _) (by positivity)

/-- **Continuum SU(2) Yang–Mills on the closed surface of genus `g`** at area `t`. -/
def ymGenus (g : ℕ) (t : ℝ) : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * Real.exp (-((k : ℝ) * (k + 2)) * t)

/-- The same with one unit of 't Hooft flux. -/
def ymGenusTwisted (g : ℕ) (t : ℝ) : ℝ := ∑' k : ℕ, (-1) ^ k * ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * Real.exp (-((k : ℝ) * (k + 2)) * t)

theorem ymGenus_one : ymGenus 1 = ymTorus := by funext t; simp [ymGenus, ymTorus]

theorem ymGenusTwisted_one : ymGenusTwisted 1 = ymTorusTwisted := by funext t; simp [ymGenusTwisted, ymTorusTwisted]

theorem dim_euler_le (g k : ℕ) : ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) ≤ ((k : ℝ) + 1) ^ 2 := by
  rw [dim_euler]
  exact div_le_self (by positivity) (one_le_pow₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))

theorem kappa_eq_weight (hβ : 0 < β) (k : ℕ) : kappa β k = weight k β := RH.MigdalJoin.kappa_eq_decayRatio hβ k

open Filter Topology in
/-- **The continuum limit in genus `g`**: if `β → ∞` and the number of plaquettes `A` has `A/(2β) → t > 0`, the partition function, per
one-plaquette `Z_β`, tends to `ymGenus g t`. -/
theorem tendsto_genus (g : ℕ) {ι : Type*} {l : Filter ι} {b : ι → ℝ} {n : ι → ℕ} {t : ℝ} (ht : 0 < t) (hb : Tendsto b l atTop)
    (hA : Tendsto (fun i => ((n i + 1 : ℕ) : ℝ) / (2 * b i)) l (𝓝 t)) :
    Tendsto (fun i => genusZ (b i) g (n i) 0 / Zβ (b i) ^ (n i + 1)) l (𝓝 (ymGenus g t)) := by
  refine (tendsto_tsum_weight_sq ht hb hA (fun k => ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ))) fun k => ?_).congr' ?_
  · rw [abs_of_pos (by positivity)]; exact dim_euler_le g k
  · filter_upwards [hb.eventually_gt_atTop 0] with i hi
    rw [← (genusZ_hasSum hi g (n i) 0).tsum_eq]
    exact tsum_congr fun k => by rw [kappa_eq_weight hi]; simp

open Filter Topology in
/-- **The continuum limit in genus `g` with one unit of flux.** -/
theorem tendsto_genus_twisted (g : ℕ) {ι : Type*} {l : Filter ι} {b : ι → ℝ} {n : ι → ℕ} {t : ℝ} (ht : 0 < t) (hb : Tendsto b l atTop)
    (hA : Tendsto (fun i => ((n i + 1 : ℕ) : ℝ) / (2 * b i)) l (𝓝 t)) :
    Tendsto (fun i => genusZ (b i) g (n i) 1 / Zβ (b i) ^ (n i + 1)) l (𝓝 (ymGenusTwisted g t)) := by
  refine (tendsto_tsum_weight_sq ht hb hA (fun k => (-1) ^ k * ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ))) fun k => ?_).congr' ?_
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by positivity)]; exact dim_euler_le g k
  · filter_upwards [hb.eventually_gt_atTop 0] with i hi
    rw [← (genusZ_hasSum hi g (n i) 1).tsum_eq]
    exact tsum_congr fun k => by rw [kappa_eq_weight hi, ZMod.val_one, mul_one]

end RH.YangMillsTheta
