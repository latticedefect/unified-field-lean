import Vendor.Whole.Jan01.PairWaves.FallsNext

/-!
# How the field of slow bodies turns a vector

Tom, 2027-01-02: "Derive it", how fast the field of the other body turns the spin of one that falls in it. Here are the symbols of `slowMetric` (`BeyondNewton.lean`), once along a slow path and once along a vector of space.

* `lowT_space`, `lowT_time`: the lowered symbols between the two, exactly, as polynomials in `ε`.
* `slow_inv_next`: the inverse of the metric is that of flat space up to less than `ε`.
* **`symbols_turn`**: the symbols in the directions of space are `ε³ turnS`, with `turnS = (∂_tU + v·∇U) b + v (b·∇U) − 2 (b·∇V − ∇(b·V)) − ∇U (β + v·b)`.
* `symbols_fall`: twice along the path they are `−ε² ∇U`.

**What it teaches.** The drag `V` comes in by its curl alone: it turns and does not stretch. The potential does both, and the stretch is that of the rulers, `1 + ε²U`.

**Triviality check.** The symbols at this order are in every book on the motion of planets. Here they are limits of the tree's own `christoffel`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology RH.GravityLaw RH.GravityLaw.Linearised RH.GravityLaw.Calculus
open scoped Matrix

/-! ## 1. The lowered symbols between a path and a vector -/

/-- A vector that is one of space, for one who goes slowly: `ε β` in time, `b` in space. -/
def armS (ε β : ℝ) (b : Fin 4 → ℝ) (c : Fin 4) : ℝ := if c = 0 then ε * β else b c

/-- The product in space. -/
def dot4 (v D : Fin 4 → ℝ) : ℝ := v 1 * D 1 + v 2 * D 2 + v 3 * D 3

section next
variable {U ψ : Coord 4 → ℝ} {V : Fin 4 → Coord 4 → ℝ} {p : Coord 4}

/-- The lowered symbols, once along the path and once along the vector. -/
def lowT (U ψ : Coord 4 → ℝ) (V : Fin 4 → Coord 4 → ℝ) (ε : ℝ) (v : Fin 4 → ℝ) (β : ℝ) (b : Fin 4 → ℝ) (p : Coord 4) (l : Fin 4) : ℝ := ∑ a, ∑ c, lowered (slowField U ψ V ε) l a c (spotAt p ε) * dirS ε v a * armS ε β b c

theorem slow_d (hU : ContDiffAt ℝ 2 U p) (hψ : ContDiffAt ℝ 2 ψ p) (hV : ∀ a, ContDiffAt ℝ 2 (V a) p) {ε : ℝ} (hε : ε ≠ 0) (x a b : Fin 4) : coordPartial x (fun q => slowField U ψ V ε q a b) (spotAt p ε) =
    wt ε x * jetA ε (fun x => coordPartial x U p) (fun x => coordPartial x (fun q => 2 * ψ q - 2 * U q ^ 2) p) (fun c x => coordPartial x (V c) p) x a b := by
  have := clock_d (F := entry U ψ V ε a b) (ε := ε) (d := 0) (q := spotAt p ε) (by rw [clock_spot p hε]; exact (entry_smooth hU hψ hV ε a b).differentiableAt (by norm_num)) x
  rw [clock_spot p hε, entry_jetA hU hψ hV] at this; exact this

/-- In the directions of space: `ε` times what turns the vector, and `ε³` times the rest. -/
theorem lowT_space (hU : ContDiffAt ℝ 2 U p) (hψ : ContDiffAt ℝ 2 ψ p) (hV : ∀ a, ContDiffAt ℝ 2 (V a) p) {ε : ℝ} (hε : ε ≠ 0) (v : Fin 4 → ℝ) (β : ℝ) (b : Fin 4 → ℝ) {i : Fin 4} (hi : i ≠ 0) :
    lowT U ψ V ε v β b p i = ε * (2 * along4 v (fun x => coordPartial x U p) * b i + 2 * v i * dot4 b (fun x => coordPartial x U p) - 4 * (dot4 b (fun x => coordPartial x (V i) p) - dot4 b fun x => coordPartial i (V x) p) - 2 * coordPartial i U p * (β + dot4 v b) +
      ε ^ 2 * (β * (-4 * along4 v (fun x => coordPartial x (V i) p) + 2 * v i * coordPartial 0 U p - 4 * coordPartial 0 (V i) p + 4 * dot4 v (fun x => coordPartial i (V x) p) - coordPartial i (fun q => 2 * ψ q - 2 * U q ^ 2) p))) := by
  simp only [lowT, lowered, slow_d hU hψ hV hε]
  generalize hR : coordPartial i (fun q => 2 * ψ q - 2 * U q ^ 2) p = R
  fin_cases i
  · exact absurd rfl hi
  all_goals
    simp [Fin.sum_univ_four, jetA, wt, dirS, armS, along4, dot4] at hR ⊢
    rw [hR]; ring

/-- In the direction of time. -/
theorem lowT_time (hU : ContDiffAt ℝ 2 U p) (hψ : ContDiffAt ℝ 2 ψ p) (hV : ∀ a, ContDiffAt ℝ 2 (V a) p) {ε : ℝ} (hε : ε ≠ 0) (v : Fin 4 → ℝ) (β : ℝ) (b : Fin 4 → ℝ) :
    lowT U ψ V ε v β b p 0 = 2 * dot4 b (fun x => coordPartial x U p) + ε ^ 2 * (2 * β * along4 v (fun x => coordPartial x U p) - 4 * (b 1 * along4 v (fun x => coordPartial x (V 1) p) + b 2 * along4 v (fun x => coordPartial x (V 2) p) + b 3 * along4 v (fun x => coordPartial x (V 3) p)) +
      ε ^ 2 * β * along4 v (fun x => coordPartial x (fun q => 2 * ψ q - 2 * U q ^ 2) p) + β * (2 * coordPartial 0 U p - 4 * ε ^ 2 * dot4 v (fun x => coordPartial 0 (V x) p) + ε ^ 2 * coordPartial 0 (fun q => 2 * ψ q - 2 * U q ^ 2) p) +
      (b 1 * (coordPartial 1 (fun q => 2 * ψ q - 2 * U q ^ 2) p - 4 * dot4 v fun x => coordPartial 1 (V x) p) + b 2 * (coordPartial 2 (fun q => 2 * ψ q - 2 * U q ^ 2) p - 4 * dot4 v fun x => coordPartial 2 (V x) p) + b 3 * (coordPartial 3 (fun q => 2 * ψ q - 2 * U q ^ 2) p - 4 * dot4 v fun x => coordPartial 3 (V x) p)) -
      2 * coordPartial 0 U p * (β + dot4 v b) + 4 * (dot4 b (fun x => coordPartial 0 (V x) p) + ε ^ 2 * β * dot4 v fun x => coordPartial 0 (V x) p) - ε ^ 2 * coordPartial 0 (fun q => 2 * ψ q - 2 * U q ^ 2) p * β) := by
  simp only [lowT, lowered, slow_d hU hψ hV hε]
  simp [Fin.sum_univ_four, jetA, wt, dirS, armS, along4, dot4]; ring

/-! ## 2. The symbols themselves -/

/-- The symbols with any two vectors, from the lowered ones. -/
theorem symbol_low (ε : ℝ) (k : Fin 4) (X Y : Fin 4 → ℝ) : ∑ a, ∑ b, christoffel (slowMetric U ψ V ε) k a b (spotAt p ε) * X a * Y b =
    ε ^ 2 * (1 / 2 * ∑ l, (slowMetric U ψ V ε (spotAt p ε))⁻¹ k l * ∑ a, ∑ b, lowered (slowField U ψ V ε) l a b (spotAt p ε) * X a * Y b) := by
  have e : ∀ a b, christoffel (slowMetric U ψ V ε) k a b (spotAt p ε) = ε ^ 2 * (1 / 2 * ∑ l, (slowMetric U ψ V ε (spotAt p ε))⁻¹ k l * lowered (slowField U ψ V ε) l a b (spotAt p ε)) := fun a b => by
    rw [slowMetric, christoffel_perturb]; rfl
  simp only [e, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The inverse is that of flat space up to less than `ε`. -/
theorem slow_inv_next (U ψ : Coord 4 → ℝ) (V : Fin 4 → Coord 4 → ℝ) (p : Coord 4) (k l : Fin 4) :
    Tendsto (fun ε => ((slowMetric U ψ V ε (spotAt p ε))⁻¹ k l - eta 4 k l) / ε) (𝓝[≠] 0) (𝓝 0) := by
  have ne : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ≠ 0 := self_mem_nhdsWithin
  obtain ⟨I, dn⟩ := slow_inv U ψ V p
  obtain ⟨H, hH⟩ : ∃ H : ℝ → Matrix (Fin 4) (Fin 4) ℝ, H = fun ε => slowField U ψ V ε (spotAt p ε) := ⟨_, rfl⟩
  have HT : Tendsto H (𝓝[≠] 0) (𝓝 (Matrix.of fun a b => partA U a b p)) := by
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    have c : Continuous fun ε : ℝ => partA U a b p + ε * partB V a b p + ε ^ 2 * partC U ψ a b p := by fun_prop
    have t := c.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := {0}ᶜ))
    refine (t.congr' (ne.mono fun ε hε => ?_)).trans (le_of_eq (by simp))
    rw [hH]; show _ = entry U ψ V ε a b (clock ε 0 (spotAt p ε)); rw [clock_spot p hε]; rfl
  have X := ((tendsto_const_nhds (x := eta 4) (f := 𝓝[≠] (0 : ℝ))).mul HT).mul I
  have Xkl := ((continuous_id.matrix_elem k l).tendsto _).comp X
  have id0 : Tendsto (fun ε : ℝ => -ε) (𝓝[≠] 0) (𝓝 0) := by simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun ε : ℝ => ε) (𝓝[≠] 0) (𝓝 0)).neg
  have m := id0.mul Xkl
  rw [zero_mul] at m
  refine m.congr' ?_
  filter_upwards [ne, dn] with ε hε hd
  have s := congrFun (congrFun (inv_step (E := eta 4) (h := slowField U ψ V ε) (p := spotAt p ε) (s := ε ^ 2) eta_det_ne hd) k) l
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, eta_inv] at s
  have s' : (slowMetric U ψ V ε (spotAt p ε))⁻¹ k l = eta 4 k l - ε ^ 2 * (eta 4 * H ε * (slowMetric U ψ V ε (spotAt p ε))⁻¹) k l := by rw [hH]; exact s
  show -ε * (eta 4 * H ε * (slowMetric U ψ V ε (spotAt p ε))⁻¹) k l = _
  rw [s']; field_simp; ring

/-- What the field does to a vector `b` of space that is carried with the velocity `v`. -/
def turnS (U : Coord 4 → ℝ) (V : Fin 4 → Coord 4 → ℝ) (p : Coord 4) (v : Fin 4 → ℝ) (β : ℝ) (b : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  along4 v (fun x => coordPartial x U p) * b i + v i * dot4 b (fun x => coordPartial x U p) - 2 * (dot4 b (fun x => coordPartial x (V i) p) - dot4 b fun x => coordPartial i (V x) p) - coordPartial i U p * (β + dot4 v b)

/-- **The symbols of slow bodies between the path and a vector of space**, in the directions of space: `ε³` times `turnS`. -/
theorem symbols_turn (hU : ContDiffAt ℝ 2 U p) (hψ : ContDiffAt ℝ 2 ψ p) (hV : ∀ a, ContDiffAt ℝ 2 (V a) p) (v : Fin 4 → ℝ) {β : ℝ → ℝ} {b : ℝ → Fin 4 → ℝ} {β₀ : ℝ} {σ : Fin 4 → ℝ} (hβ : Tendsto β (𝓝[≠] 0) (𝓝 β₀)) (hb : ∀ j, j ≠ 0 → Tendsto (fun ε => b ε j) (𝓝[≠] 0) (𝓝 (σ j)))
    {i : Fin 4} (hi : i ≠ 0) : Tendsto (fun ε => (∑ a, ∑ c, christoffel (slowMetric U ψ V ε) i a c (spotAt p ε) * dirS ε v a * armS ε (β ε) (b ε) c) / ε ^ 3) (𝓝[≠] 0) (𝓝 (turnS U V p v β₀ σ i)) := by
  have ne : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ≠ 0 := self_mem_nhdsWithin
  have id0 : Tendsto (fun ε : ℝ => ε) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have sq0 : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[≠] 0) (𝓝 0) := by simpa using id0.pow 2
  have h1 := hb 1 (by decide); have h2 := hb 2 (by decide); have h3 := hb 3 (by decide)
  have dt : ∀ D : Fin 4 → ℝ, Tendsto (fun ε => dot4 (b ε) D) (𝓝[≠] 0) (𝓝 (dot4 σ D)) := fun D => ((h1.mul_const _).add (h2.mul_const _)).add (h3.mul_const _)
  have dv : Tendsto (fun ε => dot4 v (b ε)) (𝓝[≠] 0) (𝓝 (dot4 v σ)) := ((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)
  -- the lowered ones, over `ε`, in space
  have LS : ∀ l, l ≠ 0 → Tendsto (fun ε => lowT U ψ V ε v (β ε) (b ε) p l / ε) (𝓝[≠] 0) (𝓝 (2 * turnS U V p v β₀ σ l)) := fun l hl => by
    have t := (((((hb l hl).const_mul (2 * along4 v fun x => coordPartial x U p)).add ((dt fun x => coordPartial x U p).const_mul (2 * v l))).sub (((dt fun x => coordPartial x (V l) p).sub (dt fun x => coordPartial l (V x) p)).const_mul 4)).sub ((hβ.add dv).const_mul (2 * coordPartial l U p))).add
      (sq0.mul (hβ.mul_const (-4 * along4 v (fun x => coordPartial x (V l) p) + 2 * v l * coordPartial 0 U p - 4 * coordPartial 0 (V l) p + 4 * dot4 v (fun x => coordPartial l (V x) p) - coordPartial l (fun q => 2 * ψ q - 2 * U q ^ 2) p)))
    refine (t.congr' (ne.mono fun ε hε => ?_)).trans (le_of_eq (by congr 1; rw [turnS]; ring))
    rw [lowT_space hU hψ hV hε v _ _ hl, mul_div_cancel_left₀ _ hε]
  -- and the one in time is bounded
  have LT : Tendsto (fun ε => lowT U ψ V ε v (β ε) (b ε) p 0) (𝓝[≠] 0) (𝓝 (2 * dot4 σ fun x => coordPartial x U p)) := by
    have q4 := sq0.mul hβ
    have r := (((((hβ.const_mul 2).mul_const (along4 v fun x => coordPartial x U p)).sub ((((h1.mul_const (along4 v fun x => coordPartial x (V 1) p)).add (h2.mul_const (along4 v fun x => coordPartial x (V 2) p))).add (h3.mul_const (along4 v fun x => coordPartial x (V 3) p))).const_mul 4)).add
      (q4.mul_const (along4 v fun x => coordPartial x (fun q => 2 * ψ q - 2 * U q ^ 2) p))).add (hβ.mul (((tendsto_const_nhds (x := 2 * coordPartial 0 U p)).sub ((sq0.const_mul 4).mul_const (dot4 v fun x => coordPartial 0 (V x) p))).add (sq0.mul_const (coordPartial 0 (fun q => 2 * ψ q - 2 * U q ^ 2) p))))).add
      (((h1.mul_const (coordPartial 1 (fun q => 2 * ψ q - 2 * U q ^ 2) p - 4 * dot4 v fun x => coordPartial 1 (V x) p)).add (h2.mul_const (coordPartial 2 (fun q => 2 * ψ q - 2 * U q ^ 2) p - 4 * dot4 v fun x => coordPartial 2 (V x) p))).add (h3.mul_const (coordPartial 3 (fun q => 2 * ψ q - 2 * U q ^ 2) p - 4 * dot4 v fun x => coordPartial 3 (V x) p)))
    have r' := ((r.sub ((hβ.add dv).const_mul (2 * coordPartial 0 U p))).add (((dt fun x => coordPartial 0 (V x) p).add (q4.mul_const (dot4 v fun x => coordPartial 0 (V x) p))).const_mul 4)).sub ((sq0.mul_const (coordPartial 0 (fun q => 2 * ψ q - 2 * U q ^ 2) p)).mul hβ)
    have t := ((dt fun x => coordPartial x U p).const_mul 2).add (sq0.mul r')
    rw [zero_mul, add_zero] at t
    exact t.congr' (ne.mono fun ε hε => (lowT_time hU hψ hV hε v _ _).symm)
  have J := fun l => slow_inv_next U ψ V p i l
  have I : ∀ l, Tendsto (fun ε => (slowMetric U ψ V ε (spotAt p ε))⁻¹ i l) (𝓝[≠] 0) (𝓝 (eta 4 i l)) := fun l => ((continuous_id.matrix_elem i l).tendsto _).comp (slow_inv U ψ V p).1
  have J0 : Tendsto (fun ε => (slowMetric U ψ V ε (spotAt p ε))⁻¹ i 0 / ε) (𝓝[≠] 0) (𝓝 0) := by
    have e : eta 4 i 0 = 0 := by rw [eta, Matrix.diagonal_apply, if_neg hi]
    simpa [e] using J 0
  have main := ((((J0.mul LT).add ((I 1).mul (LS 1 (by decide)))).add ((I 2).mul (LS 2 (by decide)))).add ((I 3).mul (LS 3 (by decide)))).const_mul (1 / 2)
  refine (main.congr' (ne.mono fun ε hε => ?_)).trans (le_of_eq ?_)
  · rw [symbol_low]; simp only [Fin.sum_univ_four (f := fun l => (slowMetric U ψ V ε (spotAt p ε))⁻¹ i l * _)]
    change _ = ε ^ 2 * (1 / 2 * (_ * lowT U ψ V ε v (β ε) (b ε) p 0 + _ * lowT U ψ V ε v (β ε) (b ε) p 1 + _ * lowT U ψ V ε v (β ε) (b ε) p 2 + _ * lowT U ψ V ε v (β ε) (b ε) p 3)) / ε ^ 3
    field_simp
  · congr 1
    fin_cases i
    · exact absurd rfl hi
    all_goals simp [eta, Matrix.diagonal_apply]

/-- **The symbols of slow bodies twice along the path**: `ε²` times Newton's pull, with its sign. -/
theorem symbols_fall (hU : ContDiffAt ℝ 2 U p) (hψ : ContDiffAt ℝ 2 ψ p) (hV : ∀ a, ContDiffAt ℝ 2 (V a) p) (v : Fin 4 → ℝ) (k : Fin 4) :
    Tendsto (fun ε => (∑ a, ∑ b, christoffel (slowMetric U ψ V ε) k a b (spotAt p ε) * dirS ε v a * dirS ε v b) / ε ^ 2) (𝓝[≠] 0) (𝓝 (if k = 0 then 0 else -coordPartial k U p)) := by
  have ne : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ≠ 0 := self_mem_nhdsWithin
  have T : ∀ {f : ℝ → ℝ}, Continuous f → Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := fun hf => hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have LT : ∀ l, Tendsto (fun ε => lowS U ψ V ε v p l) (𝓝[≠] 0) (𝓝 (if l = 0 then 0 else -2 * coordPartial l U p)) := fun l => by
    by_cases hl : l = 0
    · subst hl
      obtain ⟨r, -, hr⟩ := (lowS_eq hU hψ hV one_ne_zero v).2
      have t := T (f := fun ε => ε * (4 * along4 v (fun x => coordPartial x U p) - 2 * coordPartial 0 U p) + ε ^ 3 * r) (by fun_prop)
      refine (t.congr' (ne.mono fun ε hε => ?_)).trans (le_of_eq (by simp))
      obtain ⟨r', h1, h2⟩ := (lowS_eq hU hψ hV hε v).2
      rw [h1, h2, hr]
    · have t := T (f := fun ε => -2 * coordPartial l U p + ε ^ 2 * (-8 * along4 v (fun x => coordPartial x (V l) p) + 4 * v l * along4 v (fun x => coordPartial x U p) - 2 * coordPartial l ψ p + 4 * (U p * coordPartial l U p) +
        8 * (v 1 * coordPartial l (V 1) p + v 2 * coordPartial l (V 2) p + v 3 * coordPartial l (V 3) p) - 2 * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) * coordPartial l U p)) (by fun_prop)
      refine (t.congr' (ne.mono fun ε hε => ((lowS_eq hU hψ hV hε v).1 l hl).symm)).trans (le_of_eq (by simp [hl]))
  have I : ∀ l, Tendsto (fun ε => (slowMetric U ψ V ε (spotAt p ε))⁻¹ k l) (𝓝[≠] 0) (𝓝 (eta 4 k l)) := fun l => ((continuous_id.matrix_elem k l).tendsto _).comp (slow_inv U ψ V p).1
  have main := (tendsto_finsetSum Finset.univ fun l _ => (I l).mul (LT l)).const_mul (1 / 2)
  refine (main.congr' (ne.mono fun ε hε => ?_)).trans (le_of_eq ?_)
  · rw [symbol_low, mul_div_cancel_left₀ _ (pow_ne_zero 2 hε)]; rfl
  · congr 1
    simp only [eta, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    split_ifs <;> ring
end next

end RH.PairWaves

end

#print axioms RH.PairWaves.lowT_space
#print axioms RH.PairWaves.lowT_time
#print axioms RH.PairWaves.slow_inv_next
#print axioms RH.PairWaves.symbols_turn
#print axioms RH.PairWaves.symbols_fall
