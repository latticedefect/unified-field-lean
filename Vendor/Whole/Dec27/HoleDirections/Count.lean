import Vendor.Whole.Dec27.HoleDirections.Second
import Vendor.Whole.Dec27.HoleDirections.Planes

/-!
# In how many directions a Myers–Perry hole is unstable, by dimension and symmetry

Tom, 2026-12-27: "Prove the count. All of it in Lean for even D, on horizonFn and kap; the flow link stays cited".

The hole turns in `n ≥ 1` planes, in `D = 2n + 2` dimensions, with the spins `a`, the horizon `r` (a root of `horizonFn`) and the surface gravity `kap μ a r > 0`. Its free energy `M - T S - ∑ Ωᵢ Jᵢ`, at its own temperature and rates and with the mass and the momenta left free, is stationary at the hole (`stationary`). `unstable μ a r` is the number of its negative directions there: Mathlib's `sigNeg` of its second derivative, the largest dimension of a space on which that is negative (`unstable_isGreatest`).

* **`size_direction`**, `count_split`: for any spins, a change of size is one negative direction, orthogonal to all changes of the spins at fixed mass; so the number is one more than at fixed mass, and never zero.
* **`apart_value`**: spins of planes that turn with the same `b`, pulled apart at fixed sum, have the value `(r² - b²)/(μ (r² + b²)²) ∑ xᵢ²`, whatever the other spins are. It changes sign at `b² = r²`, in every dimension.
* **`together_stable`**: equal spins changed together at fixed mass are stable, up to the full spin.
* **`count_slow`**, **`count_fast`**: with all spins equal to `b` the number is `1` for `b² ≤ r²` and `n` for `b² > r²`. **`count`**: this with the holes given, for every `b² < (2n-1) r²`. **`block_opens`**: a block of `p` equal spins with `b² > r²` gives at least `p`, whatever the others are.
* `one_slow`, `one_fast`: with one spin the number goes from `1` to `2` at `(D-5) b² = (D-3) r²`, the known threshold.
* **`kap_open`**: at the opening `κ r = (n-1)/2` and every plane has `(½tr U)² = ½` (`open_is_half`). `kerr_opens_cold`: for Kerr, `n = 1`, that is the full spin, `κ = 0`.

**Triviality check.** Nothing here is by definition: the area is the outer root of `horizonFn`, its second derivative comes from the implicit function theorem, and the first law ties `kap` and `mpOm`, which the tree takes from the metric, to it.

**What is not here.** That a negative direction grows under the Ricci flow: Headrick and Wiseman; Monteiro, Perry and Santos; Dias, Figueras, Monteiro, Reall and Santos, cited from memory, not in the tree. Ripples of the horizon that do not lead to another Myers–Perry hole. Odd dimensions.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HoleDirections

open RH.GravityLaw.MyersPerryVacuum (horizonFn mpOm)
open RH.HoleComplexTime (kap)
open RH.SharedLink (plane c0_plane_sq)
open Finset

variable {n : ℕ} {μ : ℝ} {a : Fin n → ℝ} {r : ℝ}

/-! ### The number of negative directions -/

/-- The second derivative of the free energy of the hole at its own temperature and rates. -/
def bend (μ : ℝ) (a : Fin n → ℝ) (r : ℝ) : QuadraticForm ℝ (ℝ × (Fin n → ℝ)) := hess (pot (kap μ a r) fun i => -mpOm a r i) (hole μ a)

/-- **The number of unstable directions of the hole** in its mass and its angular momenta, at fixed temperature and rates. -/
def unstable (μ : ℝ) (a : Fin n → ℝ) (r : ℝ) : ℕ := sigNeg (bend μ a r)

/-- It is the largest dimension of a space of directions on which the second derivative is negative. -/
theorem unstable_isGreatest (μ : ℝ) (a : Fin n → ℝ) (r : ℝ) :
    IsGreatest {d | ∃ V : Submodule ℝ (ℝ × (Fin n → ℝ)), Module.finrank ℝ V = d ∧ ∀ v ∈ V, v ≠ 0 → bend μ a r v < 0} (unstable μ a r) := by
  have h : ∀ V : Submodule ℝ (ℝ × (Fin n → ℝ)), ((-bend μ a r).restrict V).PosDef ↔ ∀ v ∈ V, v ≠ 0 → bend μ a r v < 0 := fun V => by
    constructor
    · intro h v hv h0
      have := h ⟨v, hv⟩ fun h1 => h0 (congrArg Subtype.val h1)
      simpa using this
    · intro h v hv
      have := h v.1 v.2 fun h1 => hv (Subtype.ext h1)
      simpa using this
  have h1 := sigNeg_isGreatest (bend μ a r)
  simp only [h] at h1
  exact h1

/-- **The second derivative in closed form.** -/
theorem bend_form (hr : 0 < r) (hh : horizonFn μ a r = 0) (hκ : 0 < kap μ a r) (m : ℝ) (j : Fin n → ℝ) : bend μ a r (m, j) = 1 / μ * form r a (kap μ a r) m j := by
  obtain ⟨h1, h2⟩ := area_jet hr hh hκ m j
  have h3 : fderiv ℝ areaOf (hole μ a) (m, j) = slope r a (kap μ a r) m j := by rw [slope, eq_div_iff hκ.ne', mul_comm]; exact h1
  rw [bend, hess_pot hr hh hκ, h2, h3]; rfl

theorem two_n (hn : 0 < n) : (0 : ℝ) < 2 * n - 1 := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                                                       linarith

/-- The direction of a change of size: `S`, `J` go like the length to the `2n`, `M` to the `2n - 1`. -/
def sizeDir (a : Fin n → ℝ) : ℝ × (Fin n → ℝ) := (2 * n - 1, fun i => 2 * n * a i)

theorem bend_split (hr : 0 < r) (hh : horizonFn μ a r = 0) (hκ : 0 < kap μ a r) (l : ℝ) (x : Fin n → ℝ) :
    bend μ a r (l • sizeDir a + (0, x)) = l ^ 2 * -(n * (2 * n - 1) / μ) + bend μ a r (0, x) := by
  have e : l • sizeDir a + ((0 : ℝ), x) = (l * (2 * n - 1), fun i => l * (2 * n * a i) + x i) := by
    refine Prod.ext ?_ ?_
    · show l * (2 * n - 1) + 0 = _; ring
    · funext i; rfl
  rw [e, bend_form hr hh hκ, bend_form hr hh hκ, form_split hr hκ (kap_eq hr hh)]; ring

/-- **A change of size is unstable**, in every dimension and for any spins. -/
theorem size_direction (hn : 0 < n) (hr : 0 < r) (hh : horizonFn μ a r = 0) (hκ : 0 < kap μ a r) : bend μ a r (sizeDir a) = -(n * (2 * n - 1) / μ) ∧ bend μ a r (sizeDir a) < 0 := by
  have h := bend_split hr hh hκ 1 0
  have h0 : bend μ a r ((0 : ℝ), (0 : Fin n → ℝ)) = 0 := QuadraticMap.map_zero _
  have e : (1 : ℝ) • sizeDir a + ((0 : ℝ), (0 : Fin n → ℝ)) = sizeDir a := by rw [one_smul]; exact add_zero _
  rw [e, h0] at h
  have hμ := mu_pos hr hh
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : bend μ a r (sizeDir a) = -(n * (2 * n - 1) / μ) := by rw [h]; ring
  exact ⟨h1, by rw [h1]; exact neg_lt_zero.2 (div_pos (mul_pos hn' (two_n hn)) hμ)⟩

/-- **The count splits**: one for the size, and the rest at fixed mass. -/
theorem count_split (hn : 0 < n) (hr : 0 < r) (hh : horizonFn μ a r = 0) (hκ : 0 < kap μ a r) : unstable μ a r = 1 + sigNeg ((bend μ a r).comp (LinearMap.inr ℝ ℝ (Fin n → ℝ))) := by
  obtain ⟨h1, h2⟩ := size_direction hn hr hh hκ
  exact sigNeg_split _ (sizeDir a) (two_n hn).ne' h2 fun l x => by rw [h1]; exact bend_split hr hh hκ l x

/-! ### Spins pulled apart -/

/-- **Equal spins pulled apart** at fixed mass and fixed sum: the value changes sign where the spin equals the radius, whatever the other planes do. -/
theorem apart_value (hr : 0 < r) (hh : horizonFn μ a r = 0) (hκ : 0 < kap μ a r) {b : ℝ} {x : Fin n → ℝ} (hb : ∀ i, x i ≠ 0 → a i = b) (hx : ∑ i, x i = 0) :
    bend μ a r (0, x) = (r ^ 2 - b ^ 2) / (μ * (r ^ 2 + b ^ 2) ^ 2) * ∑ i, x i ^ 2 := by
  have hμ := mu_pos hr hh
  rw [bend_form hr hh hκ, form_apart hr hb hx]; field_simp

theorem sum_sq_pos {x : Fin n → ℝ} (h : x ≠ 0) : 0 < ∑ i, x i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact sum_pos' (fun i _ => sq_nonneg _) ⟨i, mem_univ _, pow_pos (abs_pos.2 hi) 2 |>.trans_eq (sq_abs _)⟩

/-- The changes of the spins of the planes in `B` with sum zero. -/
def apart (B : Finset (Fin n)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {x | (∀ i, i ∉ B → x i = 0) ∧ ∑ i, x i = 0}
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  add_mem' h k := ⟨fun i hi => by rw [Pi.add_apply, h.1 i hi, k.1 i hi, add_zero], by simp only [Pi.add_apply]; rw [sum_add_distrib, h.2, k.2, add_zero]⟩
  smul_mem' c _ h := ⟨fun i hi => by rw [Pi.smul_apply, h.1 i hi, smul_zero], by simp only [Pi.smul_apply, smul_eq_mul]; rw [← mul_sum, h.2, mul_zero]⟩

/-- There are `p - 1` of them for `p` planes. -/
theorem finrank_apart {B : Finset (Fin n)} (hB : B.Nonempty) : Module.finrank ℝ (apart B) + 1 = B.card := by
  classical
  let e : (B → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun y i => if h : i ∈ B then y ⟨i, h⟩ else 0
      map_add' := fun y z => by funext i; by_cases h : i ∈ B <;> simp [h]
      map_smul' := fun c y => by funext i; by_cases h : i ∈ B <;> simp [h] }
  have he : ∀ (y : B → ℝ) (i : Fin n) (h : i ∈ B), e y i = y ⟨i, h⟩ := fun y i h => dif_pos h
  have he0 : ∀ (y : B → ℝ) (i : Fin n), i ∉ B → e y i = 0 := fun y i h => dif_neg h
  have hi : Function.Injective e := fun y z hyz => by
    funext i; have := congrFun hyz i.1; rwa [he y i.1 i.2, he z i.1 i.2] at this
  let s : (B → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
  have hs : ∀ y, s y = ∑ i, y i := fun y => by simp [s]
  have hsum : ∀ y, ∑ i, e y i = s y := fun y => by
    rw [hs, ← sum_subset (subset_univ B) fun i _ hi => he0 y i hi, ← sum_coe_sort B fun i => e y i]
    exact sum_congr rfl fun i _ => he y i.1 i.2
  have hmap : (LinearMap.ker s).map e = apart B := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨fun i hi => he0 y i hi, by rw [hsum]; exact hy⟩
    · rintro ⟨h1, h2⟩
      have ex : e (fun i => x i.1) = x := by
        funext i
        by_cases h : i ∈ B
        · rw [he _ i h]
        · rw [he0 _ i h, h1 i h]
      exact ⟨fun i => x i.1, by show s _ = 0; rw [← hsum, ex]; exact h2, ex⟩
  have hsur : LinearMap.range s = ⊤ := by
    obtain ⟨i, hi⟩ := hB
    refine LinearMap.range_eq_top.2 fun t => ⟨Pi.single ⟨i, hi⟩ t, ?_⟩
    rw [hs]; simp
  have h1 := LinearMap.finrank_range_add_finrank_ker s
  rw [hsur, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  rw [← hmap, ← (Submodule.equivMapOfInjective e hi (LinearMap.ker s)).finrank_eq]
  omega

/-- **A block of `p` equal spins past the radius gives at least `p` unstable directions**, whatever the other spins are. -/
theorem block_opens (hn : 0 < n) (hr : 0 < r) (hh : horizonFn μ a r = 0) (hκ : 0 < kap μ a r) {b : ℝ} {B : Finset (Fin n)} (hB : B.Nonempty) (hb : ∀ i ∈ B, a i = b) (hrb : r ^ 2 < b ^ 2) :
    B.card ≤ unstable μ a r := by
  have hμ := mu_pos hr hh
  have h : Module.finrank ℝ (apart B) ≤ sigNeg ((bend μ a r).comp (LinearMap.inr ℝ ℝ (Fin n → ℝ))) := by
    refine le_sigNeg _ _ fun x hx h0 => ?_
    show bend μ a r (0, x) < 0
    rw [apart_value hr hh hκ (b := b) (fun i hi => hb i (by by_contra h1; exact hi (hx.1 i h1))) hx.2]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) (by positivity)) (sum_sq_pos h0)
  have h1 := finrank_apart hB
  rw [count_split hn hr hh hκ]; omega

/-! ### All spins equal -/

variable {b : ℝ}

theorem kap_equal (hr : 0 < r) (hh : horizonFn μ (fun _ : Fin n => b) r = 0) : kap μ (fun _ : Fin n => b) r * r + 1 / 2 = n * (r ^ 2 / (r ^ 2 + b ^ 2)) := by
  rw [kap_eq hr hh]; simp

/-- **Equal spins changed together** at fixed mass are stable, up to the full spin. -/
theorem together_stable (hn : 0 < n) (hr : 0 < r) (hh : horizonFn μ (fun _ : Fin n => b) r = 0) (hκ : 0 < kap μ (fun _ : Fin n => b) r) {t : ℝ} (ht : t ≠ 0) : 0 < bend μ (fun _ : Fin n => b) r (0, fun _ => t) := by
  have hμ := mu_pos hr hh
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := two_n hn
  rw [bend_form hr hh hκ, form_equal hn hr hκ (kap_equal hr hh)]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e : (n : ℝ) * t ^ 2 - (n * t) ^ 2 / n = 0 := by field_simp; ring
  rw [e, mul_zero, zero_add]
  have ht2 : 0 < (n * t) ^ 2 := by positivity
  have h3 : 0 < b ^ 2 + (2 * n - 1) * r ^ 2 := by have := mul_pos h2 (pow_pos hr 2); positivity
  positivity

/-- **Up to `b² = r²` the size is the only unstable direction**, in every dimension. -/
theorem count_slow (hn : 0 < n) (hr : 0 < r) (hh : horizonFn μ (fun _ : Fin n => b) r = 0) (hκ : 0 < kap μ (fun _ : Fin n => b) r) (hb : b ^ 2 ≤ r ^ 2) : unstable μ (fun _ : Fin n => b) r = 1 := by
  have hμ := mu_pos hr hh
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := two_n hn
  rw [count_split hn hr hh hκ, sigNeg_zero _ fun x => ?_]
  show 0 ≤ bend μ (fun _ : Fin n => b) r (0, x)
  rw [bend_form hr hh hκ, form_equal hn hr hκ (kap_equal hr hh)]
  have h3 : (∑ i, x i) ^ 2 / n ≤ ∑ i, x i ^ 2 := by
    rw [div_le_iff₀ hn', mul_comm]
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := x)
    simpa using this
  have h4 : 0 ≤ (r ^ 2 - b ^ 2) / (r ^ 2 + b ^ 2) ^ 2 * (∑ i, x i ^ 2 - (∑ i, x i) ^ 2 / n) := mul_nonneg (div_nonneg (by linarith) (by positivity)) (by linarith)
  have h5 : 0 < b ^ 2 + (2 * n - 1) * r ^ 2 := by have := mul_pos h2 (pow_pos hr 2); positivity
  positivity

/-- **Past `b² = r²` there are `n`**: the size and the `n - 1` ways to pull the spins apart. -/
theorem count_fast (hn : 0 < n) (hr : 0 < r) (hh : horizonFn μ (fun _ : Fin n => b) r = 0) (hκ : 0 < kap μ (fun _ : Fin n => b) r) (hb : r ^ 2 < b ^ 2) : unstable μ (fun _ : Fin n => b) r = n := by
  have : NeZero n := ⟨hn.ne'⟩
  have h1 := block_opens hn hr hh hκ (B := univ) ⟨0, mem_univ _⟩ (fun i _ => rfl) hb
  rw [card_univ, Fintype.card_fin] at h1
  refine le_antisymm ?_ h1
  rw [count_split hn hr hh hκ]
  have hne : (fun _ => 1 : Fin n → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have h2 := sigNeg_le ((bend μ (fun _ : Fin n => b) r).comp (LinearMap.inr ℝ ℝ (Fin n → ℝ))) (Submodule.span ℝ {fun _ => 1}) fun x hx => by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
    show 0 ≤ bend μ (fun _ : Fin n => b) r (0, t • fun _ => 1)
    by_cases ht : t = 0
    · rw [ht, zero_smul]; exact (QuadraticMap.map_zero _).ge
    · have := together_stable hn hr hh hκ ht
      have e : (t • fun _ => 1 : Fin n → ℝ) = fun _ => t := by funext i; simp
      rw [e]; exact this.le
  rw [finrank_span_singleton hne, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h2
  omega

/-- **Warm means below the full spin**: `κ > 0` exactly when `b² < (2n-1) r²`. -/
theorem warm_iff (hr : 0 < r) (hh : horizonFn μ (fun _ : Fin n => b) r = 0) : 0 < kap μ (fun _ : Fin n => b) r ↔ b ^ 2 < (2 * n - 1) * r ^ 2 := by
  have h := kap_equal hr hh
  have hD : 0 < r ^ 2 + b ^ 2 := by positivity
  have e : kap μ (fun _ : Fin n => b) r * (2 * r * (r ^ 2 + b ^ 2)) = (2 * n - 1) * r ^ 2 - b ^ 2 := by field_simp at h; linarith
  have h1 : 0 < 2 * r * (r ^ 2 + b ^ 2) := by positivity
  rw [← sub_pos (b := b ^ 2), ← e]
  exact (mul_pos_iff_of_pos_right h1).symm

/-- **The count, by dimension.** For every `n ≥ 1`, radius `r` and equal spins `b` below the full spin there is the hole in `D = 2n + 2` dimensions; it is a stationary point of its free energy, and it has one unstable direction for `b² ≤ r²` and `n` for `b² > r²`. -/
theorem count (hn : 0 < n) (hr : 0 < r) (hb : b ^ 2 < (2 * n - 1) * r ^ 2) : ∃ μ, horizonFn μ (fun _ : Fin n => b) r = 0 ∧ 0 < kap μ (fun _ : Fin n => b) r ∧
    fderiv ℝ (pot (kap μ (fun _ : Fin n => b) r) fun i => -mpOm (fun _ : Fin n => b) r i) (hole μ fun _ => b) = 0 ∧ unstable μ (fun _ : Fin n => b) r = if b ^ 2 ≤ r ^ 2 then 1 else n := by
  have hh : horizonFn ((r ^ 2 + b ^ 2) ^ n / r) (fun _ : Fin n => b) r = 0 := by unfold horizonFn; simp; field_simp; ring
  have hκ := (warm_iff hr hh).2 hb
  refine ⟨_, hh, hκ, stationary hr hh hκ, ?_⟩
  split_ifs with h
  · exact count_slow hn hr hh hκ h
  · exact count_fast hn hr hh hκ (not_le.1 h)

/-! ### At the opening -/

/-- **At the opening `κ r = (n - 1)/2`**, `n` the number of planes. -/
theorem kap_open (hr : 0 < r) (hh : horizonFn μ (fun _ : Fin n => b) r = 0) (hb : b ^ 2 = r ^ 2) : kap μ (fun _ : Fin n => b) r * r = (n - 1) / 2 := by
  have h := kap_equal hr hh
  have e : r ^ 2 / (r ^ 2 + b ^ 2) = 1 / 2 := by rw [hb]; field_simp; ring
  rw [e] at h; linarith

/-- **The opening is where the plaquette of a plane has `(½tr U)² = ½`**, an angle of 45°. -/
theorem open_is_half (hr : 0 < r) : RH.SharedLink.c0 (plane r hr.ne' b) ^ 2 = 1 / 2 ↔ b ^ 2 = r ^ 2 := by
  have hD : 0 < r ^ 2 + b ^ 2 := by positivity
  rw [c0_plane_sq, div_eq_div_iff hD.ne' two_ne_zero]
  constructor <;> intro h <;> linarith

/-- **For Kerr the opening is the full spin**: with one plane `b² = r²` exactly at `κ = 0`. -/
theorem kerr_opens_cold (hr : 0 < r) (hh : horizonFn μ (fun _ : Fin 1 => b) r = 0) : kap μ (fun _ : Fin 1 => b) r = 0 ↔ b ^ 2 = r ^ 2 := by
  have h := kap_equal hr hh
  have hD : 0 < r ^ 2 + b ^ 2 := by positivity
  have e : kap μ (fun _ : Fin 1 => b) r * (2 * r * (r ^ 2 + b ^ 2)) = r ^ 2 - b ^ 2 := by push_cast at h; field_simp at h; linarith
  have h1 : 2 * r * (r ^ 2 + b ^ 2) ≠ 0 := by positivity
  constructor
  · intro h0; rw [h0, zero_mul] at e; linarith
  · intro h0
    have e0 : kap μ (fun _ : Fin 1 => b) r * (2 * r * (r ^ 2 + b ^ 2)) = 0 := by rw [e]; linarith
    exact (mul_eq_zero.1 e0).resolve_right h1

/-! ### One spin -/

theorem kap_one (i₀ : Fin n) (hr : 0 < r) (hh : horizonFn μ (Pi.single i₀ b) r = 0) : kap μ (Pi.single i₀ b : Fin n → ℝ) r * r + 1 / 2 = r ^ 2 / (r ^ 2 + b ^ 2) + (n - 1) := by
  rw [kap_eq hr hh, ← add_sum_erase _ _ (mem_univ i₀), Pi.single_eq_same]
  congr 1
  have : ∀ i ∈ univ.erase i₀, r ^ 2 / (r ^ 2 + (Pi.single i₀ b : Fin n → ℝ) i ^ 2) = 1 := fun i hi => by
    rw [Pi.single_eq_of_ne (ne_of_mem_erase hi)]; field_simp; ring
  rw [sum_congr rfl this, sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by have := i₀.isLt; omega)]
  simp

/-- With one spin the size is the only unstable direction as long as `(D-5) b² ≤ (D-3) r²`. -/
theorem one_slow (i₀ : Fin n) (hr : 0 < r) (hh : horizonFn μ (Pi.single i₀ b) r = 0) (hκ : 0 < kap μ (Pi.single i₀ b : Fin n → ℝ) r) (hb : (2 * n - 3) * b ^ 2 ≤ (2 * n - 1) * r ^ 2) :
    unstable μ (Pi.single i₀ b : Fin n → ℝ) r = 1 := by
  have hn : 0 < n := by have := i₀.isLt; omega
  have hμ := mu_pos hr hh
  have h2 := two_n hn
  rw [count_split hn hr hh hκ, sigNeg_zero _ fun x => ?_]
  show 0 ≤ bend μ (Pi.single i₀ b : Fin n → ℝ) r (0, x)
  rw [bend_form hr hh hκ, form_one i₀ hr hκ (kap_one i₀ hr hh)]
  have h3 : 0 ≤ ∑ i ∈ univ.erase i₀, x i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have h4 : 0 ≤ (2 * n - 1) * r ^ 2 - (2 * n - 3) * b ^ 2 := by linarith
  positivity

/-- **With one spin a second direction opens at `(D-5) b² = (D-3) r²`.** -/
theorem one_fast (i₀ : Fin n) (hr : 0 < r) (hh : horizonFn μ (Pi.single i₀ b) r = 0) (hκ : 0 < kap μ (Pi.single i₀ b : Fin n → ℝ) r) (hb : (2 * n - 1) * r ^ 2 < (2 * n - 3) * b ^ 2) :
    unstable μ (Pi.single i₀ b : Fin n → ℝ) r = 2 := by
  have hn : 0 < n := by have := i₀.isLt; omega
  have hμ := mu_pos hr hh
  have h2 := two_n hn
  rw [count_split hn hr hh hκ]
  have hv : ∀ x : Fin n → ℝ, ((bend μ (Pi.single i₀ b : Fin n → ℝ) r).comp (LinearMap.inr ℝ ℝ (Fin n → ℝ))) x = 1 / μ * form r (Pi.single i₀ b) (kap μ (Pi.single i₀ b : Fin n → ℝ) r) 0 x := fun x => bend_form hr hh hκ 0 x
  have hlow : 1 ≤ sigNeg ((bend μ (Pi.single i₀ b : Fin n → ℝ) r).comp (LinearMap.inr ℝ ℝ (Fin n → ℝ))) := by
    have hne : (Pi.single i₀ 1 : Fin n → ℝ) ≠ 0 := fun h => one_ne_zero (by have := congrFun h i₀; rwa [Pi.single_eq_same] at this)
    rw [← finrank_span_singleton (K := ℝ) hne]
    refine le_sigNeg _ _ fun x hx h0 => ?_
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have ht : t ≠ 0 := fun h => h0 (by rw [h, zero_smul])
    rw [hv, form_one i₀ hr hκ (kap_one i₀ hr hh)]
    have e0 : (t • (Pi.single i₀ 1 : Fin n → ℝ)) i₀ = t := by simp
    have e1 : ∑ i ∈ univ.erase i₀, (t • (Pi.single i₀ 1 : Fin n → ℝ)) i ^ 2 = 0 := sum_eq_zero fun i hi => by simp [ne_of_mem_erase hi]
    rw [e0, e1, mul_zero, add_zero]
    refine mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h2 (by linarith)) (by positivity)) (by positivity))
  have hup := sigNeg_le ((bend μ (Pi.single i₀ b : Fin n → ℝ) r).comp (LinearMap.inr ℝ ℝ (Fin n → ℝ))) (LinearMap.ker (LinearMap.proj i₀ : (Fin n → ℝ) →ₗ[ℝ] ℝ)) fun x hx => by
    have hx0 : x i₀ = 0 := hx
    rw [hv, form_one i₀ hr hκ (kap_one i₀ hr hh), hx0]
    have h3 : 0 ≤ ∑ i ∈ univ.erase i₀, x i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    have : 0 ≤ 1 / μ * (1 / r ^ 2 * ∑ i ∈ univ.erase i₀, x i ^ 2) := by positivity
    simpa using this
  have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj i₀ : (Fin n → ℝ) →ₗ[ℝ] ℝ)
  rw [LinearMap.range_eq_top.2 (LinearMap.proj_surjective i₀), finrank_top, Module.finrank_self] at h1
  omega

end RH.HoleDirections

end
