import Vendor.Whole.Dec25.CircleBox.CircleTrace
import Vendor.Whole.Dec25.RootIILimit.PlanckCardy

/-!
# Counting the states up to an energy: Cardy's formula as a count, Kerr's area, and the lattice at a fixed number of points

Tom, 2026-12-30: "Count the states", "Count lattice states up to an energy and compare the growth with A/4"; "read a little more", "quibits entropy please compression".

`count E N` is the number of states of energy at most `N` in a list of states with energies `E` (`System`: a state of energy `0`, no negative energy, a finite partition function at every
temperature).

* **`tendsto_log_count`**: if `t · log Z(t) → κ > 0` as `t → 0`, then `log (count N) / √N → 2√κ`. The number of states follows from the partition function alone (any system).
* **Free fields.** A state of one field moving one way on a circle is its numbers of quanta, `ℕ →₀ ℕ`, with energy `Σ (k + 1) n_k`: the states of energy `n` are the partitions of `n`.
  `Zt_eng`: its partition function. **`cardy_count`**: for `c` fields `log (count N) / √N → 2π√(c/6)`, Cardy's `2π√(cN/6)` as a count. **`log_count_lt`**: the logarithm of the count is below
  `2π√(cN/6)` at every `N > 0`.
* **Kerr.** `upLevel = 6M⁴` and `dnLevel = 6(M⁴ − J²)`. `levels_from_temps`: they are `c` times the level `(c/24)(2πT)²` of thesis chapter 4 §4.1.4d (`cardy_level`), at `c = 12J` and `T_L`, `T_R`:
  one field on a circle `c` times as long. `area_eq_levels`: `A/4 = 2π√(upLevel/6) + 2π√(dnLevel/6)`. `level_gap`: the difference of the levels is `6J²`.
  `holeCount`: the pairs of states of one field, one way up to `upLevel`, the other up to `dnLevel`. **`holeCount_lt`**: `log holeCount < A/4` for every hole.
  **`holeCount_ge`**: for every `ε > 0`, `log holeCount ≥ (1 − ε) A/4` for all large enough `M`, at every spin `0 ≤ a ≤ M` at once. **`photon_count`**: on the photon's hole of `q`,
  `log holeCount/(A/4) → 1` as `q → ∞`.
* **The interacting lattice at a fixed number of points.** **`lattice_count_le`**: the quantised Gowdy lattice of `N` points has at most `(24E)^N` levels up to `E ≥ 1`, at every coupling.
  **`points_need_area`**: so `e^S` levels up to `E` need `N ≥ S / log(24E)` points.

**What is put in.** The two levels of the hole. They come from `charge = 12J` and the temperatures `tL`, `tR`, which are definitions (`FabricEntropy.lean`, `KerrCFT.lean`), and from reading `c` fields on
a circle as one field on a circle `c` times as long, which is an equality of `cN` and not a theorem about gravity. Nothing here derives the free field, its levels or the long circle from the
quantised lattice. `cardy_count` is for a fixed `c` and a large level. On the hole's own circle the level is of the order of `c`, and there `c` free fields do not have Cardy's entropy: the thesis says that
the formula has no small parameter at extremal Kerr, and `hole_entropy_lt` (`PlanckCardy.lean`) has the entropy below `A/4` on every circle of finite length.

**Triviality check.** `tendsto_log_count` is the equivalence of ensembles for this growth and `cardy_count` with `c = 1` the leading term of Hardy and Ramanujan's formula; both are classical, new in the tree
(searched under Hardy, Ramanujan, Cardy, Meinardus, Ingham, Tauberian, partitions, microcanonical; the Tauberian theorems that are there are for powers of the energy). `area_eq_levels` is algebra, and it is
`RH.GravityLaw.RootIILimit.sides_add` (`ActionHeatSides.lean`, `S_L + S_R = A/4`) written with the levels; `sqrt_up`, `sqrt_dn` are its `entropyL_mass`, `entropyR_mass` over `2π`.

Used by name: `logZ`, `tendsto_mesh`, `mesh_lt`, `integral_logZ` (`PlanckIntegral.lean`); `area`, `charge`, `angMom` (`FabricEntropy.lean`), `tL`, `tR` (`KerrCFT.lean`), `rp`, `rm`
(`KerrComplexTime.lean`); `lamN_zero`, `lamN_bounds` (`ManyPoints`), `finite_waves`, `weyl_remainder` (`WeylLaw`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.StateCount

open Filter Topology Set RH.FabricEntropy RH.KerrCFT RH.KerrComplexTime
open RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit.Planck

/-! ## 1. From the partition function to the number of states -/

section general

variable {S : Type*} (E : S → ℝ)

/-- The number of states of energy at most `N`. -/
def count (N : ℝ) : ℕ := {s | E s ≤ N}.ncard

/-- The partition function. -/
def Zt (t : ℝ) : ℝ := ∑' s, Real.exp (-(t * E s))

/-- A list of states with a lowest state of energy `0` and a finite partition function at every temperature. -/
structure System : Prop where
  vac : ∃ s, E s = 0
  nonneg : ∀ s, 0 ≤ E s
  summable : ∀ t, 0 < t → Summable fun s => Real.exp (-(t * E s))

variable {E} (h : System E)
include h

theorem finite_upTo (N : ℝ) : {s | E s ≤ N}.Finite := by
  have h2 := (h.summable 1 one_pos).tendsto_cofinite_zero.eventually (gt_mem_nhds (Real.exp_pos (-N)))
  refine (Filter.eventually_cofinite.1 h2).subset fun s hs => ?_
  have hs : E s ≤ N := hs
  simp only [mem_ofPred_eq, not_lt, one_mul]
  exact Real.exp_le_exp.2 (neg_le_neg hs)

theorem one_le_Zt {t : ℝ} (ht : 0 < t) : 1 ≤ Zt E t := by
  obtain ⟨s, hs⟩ := h.vac
  have := (h.summable t ht).le_tsum s fun _ _ => (Real.exp_pos _).le
  rwa [hs, mul_zero, neg_zero, Real.exp_zero] at this

theorem one_le_count {N : ℝ} (hN : 0 ≤ N) : 1 ≤ count E N := by
  obtain ⟨s, hs⟩ := h.vac
  exact (Set.ncard_pos (finite_upTo h N)).2 ⟨s, by rw [mem_ofPred_eq, hs]; exact hN⟩

theorem log_count_nonneg (N : ℝ) : 0 ≤ Real.log (count E N) := Real.log_natCast_nonneg _

/-- The indicator of the states up to `N` sums to their number. -/
theorem hasSum_count (N : ℝ) : HasSum (fun s => {s | E s ≤ N}.indicator (fun _ => (1 : ℝ)) s) (count E N) := by
  classical
  have hf := finite_upTo h N
  have e : ∑ s ∈ hf.toFinset, {s | E s ≤ N}.indicator (fun _ => (1 : ℝ)) s = count E N := by
    rw [Finset.sum_congr rfl fun s hs => indicator_of_mem (hf.mem_toFinset.1 hs) _, Finset.sum_const, nsmul_eq_mul, mul_one, count, Set.ncard_eq_toFinset_card _ hf]
  rw [← e]
  exact hasSum_sum_of_ne_finset_zero fun s hs => indicator_of_notMem (fun h1 => hs (hf.mem_toFinset.2 h1)) _

/-- **The count is at most `e^{tN} Z(t)`**, at every `t > 0`. -/
theorem count_le {t : ℝ} (ht : 0 < t) (N : ℝ) : (count E N : ℝ) ≤ Real.exp (t * N) * Zt E t := by
  refine hasSum_le (fun s => ?_) (hasSum_count h N) ((h.summable t ht).hasSum.mul_left (Real.exp (t * N)))
  by_cases hs : s ∈ {s | E s ≤ N}
  · rw [indicator_of_mem hs, ← Real.exp_add]
    have hs : E s ≤ N := hs
    exact Real.one_le_exp (by nlinarith)
  · rw [indicator_of_notMem hs]
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

theorem log_count_le {t : ℝ} (ht : 0 < t) {N : ℝ} (hN : 0 ≤ N) : Real.log (count E N) ≤ t * N + Real.log (Zt E t) := by
  have h0 : (0 : ℝ) < count E N := by exact_mod_cast one_le_count h hN
  have h1 := Real.log_le_log h0 (count_le h ht N)
  rwa [Real.log_mul (Real.exp_pos _).ne' (one_pos.trans_le (one_le_Zt h ht)).ne', Real.log_exp] at h1

/-- **The partition function is carried by the states near one energy**: what is above `N` and what is below `M` is small. -/
theorem Zt_le {t η : ℝ} (ht : 0 < t) (h0 : 0 < η) (h1 : η < 1) (M N : ℝ) :
    Zt E t ≤ Real.exp (-(t * M)) * count E N + Real.exp (-(η * t * N)) * Zt E ((1 - η) * t) + Real.exp (η * t * M) * Zt E ((1 + η) * t) := by
  have p1 : 0 < (1 - η) * t := mul_pos (sub_pos.2 h1) ht
  have p2 : 0 < (1 + η) * t := by positivity
  refine hasSum_le (fun s => ?_) (h.summable t ht).hasSum
    ((((hasSum_count h N).mul_left _).add ((h.summable _ p1).hasSum.mul_left _)).add ((h.summable _ p2).hasSum.mul_left _))
  have a1 : 0 ≤ Real.exp (-(η * t * N)) * Real.exp (-((1 - η) * t * E s)) := by positivity
  have a2 : 0 ≤ Real.exp (η * t * M) * Real.exp (-((1 + η) * t * E s)) := by positivity
  have a0 : 0 ≤ Real.exp (-(t * M)) * {s | E s ≤ N}.indicator (fun _ => (1 : ℝ)) s := mul_nonneg (Real.exp_pos _).le (indicator_nonneg (fun _ _ => zero_le_one) _)
  have hηt := mul_pos h0 ht
  by_cases hs : E s ≤ N
  · by_cases hm : M ≤ E s
    · have : Real.exp (-(t * E s)) ≤ Real.exp (-(t * M)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hm ht.le))
      rw [indicator_of_mem (show s ∈ {s | E s ≤ N} from hs), mul_one] at a0 ⊢
      linarith
    · have : Real.exp (-(t * E s)) ≤ Real.exp (η * t * M) * Real.exp (-((1 + η) * t * E s)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_lt_mul_of_pos_left (not_le.1 hm) hηt]
      linarith
  · have : Real.exp (-(t * E s)) ≤ Real.exp (-(η * t * N)) * Real.exp (-((1 - η) * t * E s)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_lt_mul_of_pos_left (not_le.1 hs) hηt]
    linarith

variable {κ : ℝ} (hκ : 0 < κ) (hZ : Tendsto (fun t => t * Real.log (Zt E t)) (𝓝[>] 0) (𝓝 κ))
include hκ hZ

/-- `t` times the logarithm at a multiple of `t`. -/
theorem tendsto_scaled {a : ℝ} (ha : 0 < a) : Tendsto (fun t => t * Real.log (Zt E (a * t))) (𝓝[>] 0) (𝓝 (κ / a)) := by
  have hm : Tendsto (fun t : ℝ => a * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => a * t) (𝓝 0) (𝓝 (a * 0)) := tendsto_id.const_mul a
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos ha ht
  refine ((hZ.comp hm).div_const a).congr fun t => ?_
  simp only [Function.comp]
  field_simp

/-- A tail is at most a quarter of the partition function near `t = 0` when its exponent, times `t`, has a negative limit. -/
theorem tail_small {b a : ℝ} (ha : 0 < a) (hneg : b + κ / a - κ < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.exp (b / t) * Zt E (a * t) ≤ Zt E t / 4 := by
  have h1 : Tendsto (fun t => b + t * Real.log (Zt E (a * t)) - t * Real.log (Zt E t)) (𝓝[>] 0) (𝓝 (b + κ / a - κ)) :=
    ((tendsto_scaled h hκ hZ ha).const_add b).sub hZ
  have h2 : Tendsto (fun t : ℝ => t * Real.log 4) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t * Real.log 4) (𝓝 0) (𝓝 (0 * Real.log 4)) := tendsto_id.mul_const _
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := (h1.add h2).eventually (gt_mem_nhds (by rwa [add_zero]))
  filter_upwards [h3, self_mem_nhdsWithin] with t h4 (ht : 0 < t)
  have z1 : 0 < Zt E (a * t) := one_pos.trans_le (one_le_Zt h (mul_pos ha ht))
  have z0 : 0 < Zt E t := one_pos.trans_le (one_le_Zt h ht)
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (Real.exp_pos _).ne' z1.ne', Real.log_exp, Real.log_div z0.ne' (by norm_num)]
  have h5 : t * (b / t + Real.log (Zt E (a * t)) - Real.log (Zt E t) + Real.log 4) < t * 0 := by
    have : t * (b / t) = b := by field_simp
    linear_combination h4 + this
  have := lt_of_mul_lt_mul_left h5 ht.le
  linarith

/-- **The lower bound along `N = (1 + δ) κ/t²`.** -/
theorem log_count_ge {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : ∀ᶠ t in 𝓝[>] (0 : ℝ), (2 - 2 * δ) * κ / t ≤ Real.log (count E ((1 + δ) * κ / t ^ 2)) := by
  have e1 : 0 < 1 - δ / 2 := by linarith
  have e2 : 0 < 1 + δ / 2 := by linarith
  have n1 : 2 - δ ≠ 0 := by linarith
  have n2 := e1.ne'
  have t1 := tail_small h hκ hZ (b := -(δ / 2 * ((1 + δ) * κ))) e1 (by
    have : -(δ / 2 * ((1 + δ) * κ)) + κ / (1 - δ / 2) - κ = -(κ * (δ / 2) * (δ * (1 - δ / 2) - δ / 2) / (1 - δ / 2)) := by
      rw [← sub_eq_zero, show κ / (1 - δ / 2) = κ * (1 - δ / 2)⁻¹ from div_eq_mul_inv _ _, div_eq_mul_inv]
      linear_combination κ * (1 + δ / 2 * (1 + δ)) * mul_inv_cancel₀ n2
    rw [this, neg_lt_zero]
    have : 0 < δ * (1 - δ / 2) - δ / 2 := by nlinarith
    positivity)
  have t2 := tail_small h hκ hZ (b := δ / 2 * ((1 - δ) * κ)) e2 (by
    have : δ / 2 * ((1 - δ) * κ) + κ / (1 + δ / 2) - κ = -(κ * (δ / 2) * (δ * (1 + δ / 2) - δ / 2) / (1 + δ / 2)) := by field_simp; ring
    rw [this, neg_lt_zero]
    have : 0 < δ * (1 + δ / 2) - δ / 2 := by nlinarith
    positivity)
  have t3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (1 - δ) * κ < t * Real.log (Zt E t) - t * Real.log 2 := by
    have h2 : Tendsto (fun t : ℝ => t * Real.log 2) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => t * Real.log 2) (𝓝 0) (𝓝 (0 * Real.log 2)) := tendsto_id.mul_const _
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h3 := hZ.sub h2
    rw [sub_zero] at h3
    exact h3.eventually (lt_mem_nhds (by nlinarith))
  filter_upwards [t1, t2, t3, self_mem_nhdsWithin] with t k1 k2 k3 (ht : 0 < t)
  have z0 : 0 < Zt E t := one_pos.trans_le (one_le_Zt h ht)
  have k := Zt_le h ht (half_pos h0) (by linarith : δ / 2 < 1) ((1 - δ) * κ / t ^ 2) ((1 + δ) * κ / t ^ 2)
  rw [show -(δ / 2 * t * ((1 + δ) * κ / t ^ 2)) = -(δ / 2 * ((1 + δ) * κ)) / t by field_simp,
    show δ / 2 * t * ((1 - δ) * κ / t ^ 2) = δ / 2 * ((1 - δ) * κ) / t by field_simp, show -(t * ((1 - δ) * κ / t ^ 2)) = -((1 - δ) * κ / t) by field_simp] at k
  have hN : 0 ≤ (1 + δ) * κ / t ^ 2 := by positivity
  have hc : (0 : ℝ) < count E ((1 + δ) * κ / t ^ 2) := by exact_mod_cast one_le_count h hN
  have k4 : Zt E t / 2 ≤ Real.exp (-((1 - δ) * κ / t)) * count E ((1 + δ) * κ / t ^ 2) := by linarith
  have k5 := Real.log_le_log (by positivity) k4
  rw [Real.log_mul (Real.exp_pos _).ne' hc.ne', Real.log_exp, Real.log_div z0.ne' two_ne_zero] at k5
  have k6 : (1 - δ) * κ / t < Real.log (Zt E t) - Real.log 2 := by
    rw [div_lt_iff₀ ht]; linarith
  have : (2 - 2 * δ) * κ / t = (1 - δ) * κ / t + (1 - δ) * κ / t := by ring
  linarith

/-- **The number of states from the partition function**: if `t log Z(t) → κ` as `t → 0`, the logarithm of the number of states of energy at most `N` is `2√κ · √N` to leading order. -/
theorem tendsto_log_count : Tendsto (fun N => Real.log (count E N) / √N) atTop (𝓝 (2 * √κ)) := by
  have hs : 0 < √κ := Real.sqrt_pos.2 hκ
  have hss : √κ * √κ = κ := Real.mul_self_sqrt hκ.le
  -- the temperature that belongs to `N`
  have htt : ∀ a : ℝ, 0 < a → Tendsto (fun N : ℝ => a / √N) atTop (𝓝[>] 0) := fun a ha => by
    refine tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_sqrt_atTop.const_div_atTop a, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with N hN using div_pos ha (Real.sqrt_pos.2 hN)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · -- below
    have hc : Tendsto (fun δ : ℝ => (2 - 2 * δ) * κ / √((1 + δ) * κ)) (𝓝[>] 0) (𝓝 (2 * √κ)) := by
      have c : ContinuousAt (fun δ : ℝ => (2 - 2 * δ) * κ / √((1 + δ) * κ)) 0 := by
        refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
        simpa using hs.ne'
      have e : (2 - 2 * (0 : ℝ)) * κ / √((1 + 0) * κ) = 2 * √κ := by
        rw [mul_zero, sub_zero, add_zero, one_mul, div_eq_iff hs.ne']; linear_combination -2 * hss
      have := c.tendsto
      rw [e] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨δ, h1, h2, h3⟩ := ((hc.eventually (lt_mem_nhds ha)).and (Ioo_mem_nhdsGT one_pos)).exists
    have hd : 0 < (1 + δ) * κ := by positivity
    have hr := Real.sqrt_pos.2 hd
    filter_upwards [(htt _ hr).eventually (log_count_ge h hκ hZ h2 h3), eventually_gt_atTop 0] with N k hN
    have hN' := Real.sqrt_pos.2 hN
    have e : (1 + δ) * κ / (√((1 + δ) * κ) / √N) ^ 2 = N := by
      rw [div_pow, Real.sq_sqrt hd.le, Real.sq_sqrt hN.le]; field_simp
    rw [e] at k
    rw [lt_div_iff₀ hN']
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right h1 hN') (le_trans (le_of_eq ?_) k)
    field_simp
  · -- above
    have h1 : Tendsto (fun N : ℝ => √κ + √κ / √N * Real.log (Zt E (√κ / √N)) / √κ) atTop (𝓝 (√κ + κ / √κ)) :=
      ((hZ.comp (htt _ hs)).div_const _).const_add _
    have e : √κ + κ / √κ = 2 * √κ := by rw [two_mul, div_eq_iff hs.ne' |>.2 hss.symm]
    rw [e] at h1
    filter_upwards [h1.eventually (gt_mem_nhds hb), eventually_gt_atTop 0] with N k hN
    have hN' := Real.sqrt_pos.2 hN
    refine lt_of_le_of_lt ?_ k
    rw [div_le_iff₀ hN']
    refine (log_count_le h (div_pos hs hN') hN.le).trans (le_of_eq ?_)
    have : √N * √N = N := Real.mul_self_sqrt hN.le
    field_simp
    linear_combination -√κ * this

end general

/-! ## 2. Free fields -/

/-- Sums over tuples of products of nonnegative terms (`hasSum_tuples` of `FreeSpeed.lean` is the case of equal factors). -/
theorem hasSum_fin {ι : Type*} {n : ℕ} {g : Fin n → ι → ℝ} (h0 : ∀ k i, 0 ≤ g k i) {z : Fin n → ℝ} (hg : ∀ k, HasSum (g k) (z k)) :
    HasSum (fun f : Fin n → ι => ∏ k, g k (f k)) (∏ k, z k) := by
  induction n with
  | zero =>
    have h1 := hasSum_fintype (fun _ : Fin 0 → ι => (1 : ℝ))
    simp only [Finset.univ_unique, Finset.sum_singleton] at h1
    simpa only [Finset.univ_eq_empty, Finset.prod_empty] using h1
  | succ n ih =>
    have h1 : HasSum (fun f : Fin n → ι => ∏ k : Fin n, g k.succ (f k)) (∏ k : Fin n, z k.succ) := ih (g := fun k => g k.succ) (z := fun k => z k.succ) (fun k i => h0 k.succ i) fun k => hg k.succ
    have hs : Summable fun q : ι × (Fin n → ι) => g 0 q.1 * ∏ k : Fin n, g k.succ (q.2 k) := by
      have p1 : (0 : ι → ℝ) ≤ g 0 := h0 0
      have p2 : (0 : (Fin n → ι) → ℝ) ≤ fun f => ∏ k : Fin n, g k.succ (f k) := fun f => Finset.prod_nonneg fun k _ => h0 k.succ (f k)
      exact Summable.mul_of_nonneg (f := g 0) (g := fun f : Fin n → ι => ∏ k : Fin n, g k.succ (f k)) (hg 0).summable h1.summable p1 p2
    have h2 : HasSum (fun q : ι × (Fin n → ι) => g 0 q.1 * ∏ k : Fin n, g k.succ (q.2 k)) (z 0 * ∏ k : Fin n, z k.succ) :=
      HasSum.mul (f := g 0) (g := fun f : Fin n → ι => ∏ k : Fin n, g k.succ (f k)) (hg 0) h1 hs
    rw [Fin.prod_univ_succ, ← (Fin.consEquiv (fun _ : Fin (n + 1) => ι)).hasSum_iff]
    refine h2.congr_fun fun q => ?_
    rw [Function.comp_apply, Fin.prod_univ_succ]
    rfl

/-- The energy of the numbers of quanta `n`, in units of the lowest frequency: `Σ (k + 1) n_k`. -/
def eng (n : ℕ →₀ ℕ) : ℝ := n.sum fun k m => ((k : ℝ) + 1) * m

theorem eng_nonneg (n : ℕ →₀ ℕ) : 0 ≤ eng n := Finset.sum_nonneg fun k _ => by positivity

/-- The states of the first `K` modes among all states. -/
def firstModes (K : ℕ) (f : Fin K → ℕ) : ℕ →₀ ℕ := (Finsupp.equivFunOnFinite.symm f).embDomain Fin.valEmbedding

theorem firstModes_injective (K : ℕ) : Function.Injective (firstModes K) :=
  (Finsupp.embDomain_injective _).comp Finsupp.equivFunOnFinite.symm.injective

theorem eng_firstModes (K : ℕ) (f : Fin K → ℕ) : eng (firstModes K f) = ∑ k : Fin K, (((k : ℕ) : ℝ) + 1) * f k := by
  rw [eng, firstModes, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ fun k => by simp]
  rfl

theorem mem_firstModes {K : ℕ} {n : ℕ →₀ ℕ} (h : ∀ k ∈ n.support, k < K) : n ∈ range (firstModes K) := by
  refine ⟨fun k => n k, ?_⟩
  ext j
  by_cases hj : j < K
  · have : firstModes K (fun k => n k) (Fin.valEmbedding ⟨j, hj⟩) = n j := by rw [firstModes, Finsupp.embDomain_apply_self]; rfl
    exact this
  · rw [firstModes, Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨k, rfl⟩; exact hj k.2)]
    exact (Finsupp.notMem_support_iff.1 fun h1 => hj (h j h1)).symm

theorem nice_logZ : Nice logZ where
  nonneg _ hx := (logZ_pos hx).le
  anti x hx y hy hxy := neg_lt_neg (Real.log_lt_log (one_sub_pos hx) (by linarith [Real.exp_lt_exp.2 (neg_lt_neg hxy)]))
  cont := by
    refine (ContinuousOn.log (by fun_prop) fun x hx => (one_sub_pos hx).ne').neg
  int := integral_logZ.1

section one

variable {t : ℝ} (ht : 0 < t)
include ht

theorem hasSum_logZ : HasSum (fun k : ℕ => logZ (t * ((k : ℝ) + 1))) (∑' k : ℕ, logZ (t * ((k : ℝ) + 1))) := (mesh_summable nice_logZ ht).hasSum

/-- The partition function of the first `K` modes. -/
theorem hasSum_first (K : ℕ) : HasSum (fun n => (range (firstModes K)).indicator (fun n => Real.exp (-(t * eng n))) n)
    (Real.exp (∑ k ∈ Finset.range K, logZ (t * ((k : ℝ) + 1)))) := by
  rw [← (firstModes_injective K).hasSum_iff fun n hn => indicator_of_notMem hn _]
  have hpos : ∀ k : Fin K, 0 < t * ((k : ℝ) + 1) := fun k => by positivity
  have h := hasSum_fin (g := fun (k : Fin K) (m : ℕ) => Real.exp (-(t * ((k : ℝ) + 1))) ^ m) (fun k m => by positivity)
    fun k => hasSum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (hpos k)))
  have e : ∏ k : Fin K, (1 - Real.exp (-(t * ((k : ℝ) + 1))))⁻¹ = Real.exp (∑ k ∈ Finset.range K, logZ (t * ((k : ℝ) + 1))) := by
    rw [Finset.sum_range fun k => logZ (t * ((k : ℝ) + 1)), Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    show _ = Real.exp (-Real.log (1 - Real.exp (-(t * (((k : ℕ) : ℝ) + 1)))))
    rw [← Real.log_inv, Real.exp_log (inv_pos.2 (one_sub_pos (hpos k)))]
  rw [e] at h
  refine h.congr_fun fun f => ?_
  rw [Function.comp_apply, indicator_of_mem (mem_range_self f), eng_firstModes, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Real.exp_nat_mul]; congr 1; ring

theorem sum_eng_le (F : Finset (ℕ →₀ ℕ)) : ∑ n ∈ F, Real.exp (-(t * eng n)) ≤ Real.exp (∑' k : ℕ, logZ (t * ((k : ℝ) + 1))) := by
  classical
  obtain ⟨K, hK⟩ : ∃ K, ∀ n ∈ F, ∀ k ∈ n.support, k < K := by
    refine ⟨(F.biUnion fun n => n.support).sup id + 1, fun n hn k hk => Nat.lt_succ_of_le ?_⟩
    exact Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨n, hn, hk⟩)
  have h1 : ∑ n ∈ F, Real.exp (-(t * eng n)) = ∑ n ∈ F, (range (firstModes K)).indicator (fun n => Real.exp (-(t * eng n))) n :=
    Finset.sum_congr rfl fun n hn => (indicator_of_mem (mem_firstModes (hK n hn)) (fun n => Real.exp (-(t * eng n)))).symm
  rw [h1]
  refine (sum_le_hasSum F (fun n _ => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _) (hasSum_first ht K)).trans (Real.exp_le_exp.2 ?_)
  exact (hasSum_logZ ht).summable.sum_le_tsum _ fun k _ => (logZ_pos (by positivity)).le

theorem summable_eng : Summable fun n => Real.exp (-(t * eng n)) := summable_of_sum_le (fun _ => (Real.exp_pos _).le) (sum_eng_le ht)

/-- **The partition function of one field moving one way.** -/
theorem Zt_eng : Zt eng t = Real.exp (∑' k : ℕ, logZ (t * ((k : ℝ) + 1))) := by
  refine le_antisymm ((summable_eng ht).tsum_le_of_sum_le (sum_eng_le ht)) ?_
  refine le_of_tendsto' ((Real.continuous_exp.tendsto _).comp (hasSum_logZ ht).tendsto_sum_nat) fun K => ?_
  exact hasSum_le (fun n => indicator_le_self' (fun _ _ => (Real.exp_pos _).le) n) (hasSum_first ht K) (summable_eng ht).hasSum

end one

/-- The energy of `c` fields. -/
def engC (c : ℕ) (n : Fin c → ℕ →₀ ℕ) : ℝ := ∑ i, eng (n i)

theorem hasSum_engC (c : ℕ) {t : ℝ} (ht : 0 < t) : HasSum (fun n => Real.exp (-(t * engC c n))) (Zt eng t ^ c) := by
  have h := hasSum_fin (n := c) (g := fun _ n => Real.exp (-(t * eng n))) (fun _ _ => (Real.exp_pos _).le) fun _ => (summable_eng ht).hasSum
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  refine h.congr_fun fun n => ?_
  rw [engC, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]

theorem system_engC (c : ℕ) : System (engC c) where
  vac := ⟨fun _ => 0, by simp [engC, eng]⟩
  nonneg n := Finset.sum_nonneg fun i _ => eng_nonneg _
  summable _ ht := (hasSum_engC c ht).summable

theorem log_Zt_engC (c : ℕ) {t : ℝ} (ht : 0 < t) : Real.log (Zt (engC c) t) = c * ∑' k : ℕ, logZ (t * ((k : ℝ) + 1)) := by
  rw [Zt, (hasSum_engC c ht).tsum_eq, Real.log_pow, Zt_eng ht, Real.log_exp]

theorem tendsto_engC (c : ℕ) : Tendsto (fun t => t * Real.log (Zt (engC c) t)) (𝓝[>] 0) (𝓝 (c * (Real.pi ^ 2 / 6))) := by
  have h := (tendsto_mesh nice_logZ).const_mul (c : ℝ)
  rw [integral_logZ.2] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [log_Zt_engC c ht]; ring

/-- **Cardy's formula as a count**: the logarithm of the number of states of `c` free fields with energy at most `N` is `2π√(cN/6)` to leading order. -/
theorem cardy_count {c : ℕ} (hc : 0 < c) : Tendsto (fun N => Real.log (count (engC c) N) / √N) atTop (𝓝 (2 * Real.pi * √(c / 6))) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hp := Real.pi_pos
  have h := tendsto_log_count (system_engC c) (by positivity) (tendsto_engC c)
  rwa [show (c : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 * (c / 6) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le, ← mul_assoc] at h

/-- **The count stays below Cardy's formula** at every energy. -/
theorem log_count_lt {c : ℕ} (hc : 0 < c) {N : ℝ} (hN : 0 < N) : Real.log (count (engC c) N) < 2 * Real.pi * √(c * N / 6) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hp := Real.pi_pos
  set r := √(c * N / 6) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r * r = c * N / 6 := Real.mul_self_sqrt (by positivity)
  have ht : 0 < Real.pi * r / N := by positivity
  have h1 := log_count_le (system_engC c) ht hN.le
  rw [log_Zt_engC c ht] at h1
  have h2 := mesh_lt nice_logZ ht
  rw [integral_logZ.2, ← lt_div_iff₀' ht] at h2
  have h3 := mul_lt_mul_of_pos_left h2 hc'
  have e1 : Real.pi * r / N * N = Real.pi * r := by field_simp
  have e2 : (c : ℝ) * (Real.pi ^ 2 / 6 / (Real.pi * r / N)) = Real.pi * r := by
    field_simp
    linear_combination -6 * hr2
  rw [e1] at h1
  rw [e2] at h3
  linarith

/-! ## 3. Kerr -/

/-- The level of the states moving one way: `6M⁴`. -/
def upLevel (M : ℝ) : ℝ := 6 * M ^ 4

/-- The level of the states moving the other way: `6(M⁴ − J²)`. -/
def dnLevel (M a : ℝ) : ℝ := 6 * (M ^ 4 - angMom M a ^ 2)

theorem level_gap (M a : ℝ) : upLevel M - dnLevel M a = 6 * angMom M a ^ 2 := by unfold upLevel dnLevel; ring

section kerr

variable {M a : ℝ} (hM : 0 < M) (h0 : 0 ≤ a) (h1 : a ≤ M)
include hM h0 h1

theorem dnLevel_nonneg : 0 ≤ dnLevel M a := by
  have h2 : a ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h0 h1 2
  have : dnLevel M a = 6 * (M ^ 2 * (M ^ 2 - a ^ 2)) := by unfold dnLevel angMom; ring
  rw [this]
  have := mul_nonneg (sq_nonneg M) (sub_nonneg.2 h2)
  linarith

omit h0 h1 in
theorem sqrt_up : √(upLevel M / 6) = M ^ 2 := by
  rw [show upLevel M / 6 = (M ^ 2) ^ 2 by unfold upLevel; ring]; exact Real.sqrt_sq (sq_nonneg _)

omit h0 h1 in
theorem sqrt_dn : √(dnLevel M a / 6) = M * D M a := by
  rw [show dnLevel M a / 6 = M ^ 2 * (M ^ 2 - a ^ 2) by unfold dnLevel angMom; ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM.le, D]

/-- **A quarter of the area from the two levels**: `A/4 = 2π√(6M⁴/6) + 2π√(6(M⁴ − J²)/6)`. -/
theorem area_eq_levels : area M a / 4 = 2 * Real.pi * √(upLevel M / 6) + 2 * Real.pi * √(dnLevel M a / 6) := by
  have h2 : 0 ≤ M ^ 2 - a ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ h0 h1 2)
  have h3 : √(M ^ 2 - a ^ 2) ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt h2
  rw [area_div_four, sqrt_up hM, sqrt_dn hM]
  unfold rp D
  linear_combination Real.pi * h3

omit h0 h1 in
theorem two_pi_sq_le : 2 * Real.pi * M ^ 2 ≤ 2 * Real.pi * √(upLevel M / 6) + 2 * Real.pi * √(dnLevel M a / 6) := by
  have := Real.pi_pos
  rw [sqrt_up hM]
  have : 0 ≤ 2 * Real.pi * √(dnLevel M a / 6) := by positivity
  linarith

omit h0 in
/-- **The two levels are `c` times the levels `(c/24)(2πT)²`** at `c = 12J` and the hole's two temperatures (thesis chapter 4 §4.1.4d): one field on a circle `c` times as long. -/
theorem levels_from_temps (ha : 0 < a) : upLevel M = charge M a * (charge M a / 24 * (2 * Real.pi * tL M a) ^ 2) ∧
    dnLevel M a = charge M a * (charge M a / 24 * (2 * Real.pi * tR M a) ^ 2) := by
  have hp := Real.pi_pos.ne'
  have h2 : 0 ≤ M ^ 2 - a ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ ha.le h1 2)
  have h3 : √(M ^ 2 - a ^ 2) ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt h2
  have e1 : 2 * Real.pi * tL M a = M / a := by unfold tL rp rm; field_simp; ring
  have e2 : 2 * Real.pi * tR M a = √(M ^ 2 - a ^ 2) / a := by unfold tR rp rm D; field_simp; ring
  rw [e1, e2, div_pow, div_pow, h3]
  unfold upLevel dnLevel charge angMom
  constructor <;> field_simp <;> ring

end kerr

/-- The energy of one field, as `engC 1`. -/
abbrev one : (Fin 1 → ℕ →₀ ℕ) → ℝ := engC 1

/-- **The number of pairs of states of one free field**, one way up to `6M⁴` and the other way up to `6(M⁴ − J²)`. -/
def holeCount (M a : ℝ) : ℕ := count one (upLevel M) * count one (dnLevel M a)

theorem log_holeCount {M a : ℝ} (hM : 0 < M) (h0 : 0 ≤ a) (h1 : a ≤ M) :
    Real.log (holeCount M a) = Real.log (count one (upLevel M)) + Real.log (count one (dnLevel M a)) := by
  have c1 : (count one (upLevel M) : ℝ) ≠ 0 := by
    have := one_le_count (system_engC 1) (show 0 ≤ upLevel M by unfold upLevel; positivity)
    exact Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 this)
  have c2 : (count one (dnLevel M a) : ℝ) ≠ 0 := by
    have := one_le_count (system_engC 1) (dnLevel_nonneg hM h0 h1)
    exact Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 this)
  rw [holeCount, Nat.cast_mul, Real.log_mul c1 c2]

theorem log_one_le {N : ℝ} (hN : 0 ≤ N) : Real.log (count one N) ≤ 2 * Real.pi * √(N / 6) := by
  rcases hN.eq_or_lt with rfl | h
  · have h2 : Tendsto (fun x : ℝ => 2 * Real.pi * √(x / 6)) (𝓝[>] 0) (𝓝 (2 * Real.pi * √(0 / 6))) :=
      ((by fun_prop : Continuous fun x : ℝ => 2 * Real.pi * √(x / 6)).tendsto 0).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have h3 := (log_count_lt one_pos hx).le
    rw [Nat.cast_one, one_mul] at h3
    refine le_trans (Real.log_le_log (by exact_mod_cast one_le_count (system_engC 1) le_rfl) ?_) h3
    exact_mod_cast Set.ncard_le_ncard (fun s hs => le_trans hs hx.le) (finite_upTo (system_engC 1) x)
  · have := (log_count_lt one_pos h).le
    rwa [Nat.cast_one, one_mul] at this

/-- **The logarithm of the count is below a quarter of the area**, for every Kerr hole. -/
theorem holeCount_lt {M a : ℝ} (hM : 0 < M) (h0 : 0 ≤ a) (h1 : a ≤ M) : Real.log (holeCount M a) < area M a / 4 := by
  rw [log_holeCount hM h0 h1, area_eq_levels hM h0 h1]
  have k1 := log_count_lt one_pos (show 0 < upLevel M by unfold upLevel; positivity)
  rw [Nat.cast_one, one_mul] at k1
  exact add_lt_add_of_lt_of_le k1 (log_one_le (dnLevel_nonneg hM h0 h1))

/-- **The count reaches a quarter of the area as the hole grows, at every spin at once.** -/
theorem holeCount_ge {ε : ℝ} (hε : 0 < ε) : ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M a : ℝ, M₀ ≤ M → 0 ≤ a → a ≤ M → (1 - ε) * (area M a / 4) ≤ Real.log (holeCount M a) := by
  have hp := Real.pi_pos
  -- one level, with a constant for the small ones
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 0 ≤ N → (1 - ε / 2) * (2 * Real.pi * √(N / 6)) - C ≤ Real.log (count one N) := by
    have h := cardy_count one_pos
    rw [Nat.cast_one] at h
    have h6 : 0 < √(1 / 6 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    have hlt : (1 - ε / 2) * (2 * Real.pi * √(1 / 6)) < 2 * Real.pi * √(1 / 6) := by
      have : 0 < 2 * Real.pi * √(1 / 6) := by positivity
      nlinarith
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((h.eventually (lt_mem_nhds hlt)).and (eventually_gt_atTop 0))
    refine ⟨2 * Real.pi * √(max N₀ 0 / 6), by positivity, fun N hN => ?_⟩
    rcases le_total N₀ N with h2 | h2
    · obtain ⟨h3, h4⟩ := hN₀ N h2
      rw [lt_div_iff₀ (Real.sqrt_pos.2 h4)] at h3
      have e : √(N / 6) = √(1 / 6) * √N := by rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
      have : 0 ≤ 2 * Real.pi * √(max N₀ 0 / 6) := by positivity
      rw [e]
      nlinarith
    · have h3 := log_count_nonneg (system_engC 1) N
      have h4 : √(N / 6) ≤ √(max N₀ 0 / 6) := Real.sqrt_le_sqrt (by have := le_max_left N₀ 0; linarith)
      have h5 : 2 * Real.pi * √(N / 6) ≤ 2 * Real.pi * √(max N₀ 0 / 6) := by gcongr
      have h6 : 0 ≤ 2 * Real.pi * √(N / 6) := by positivity
      have h7 : (1 - ε / 2) * (2 * Real.pi * √(N / 6)) ≤ 2 * Real.pi * √(N / 6) := by nlinarith
      show (1 - ε / 2) * (2 * Real.pi * √(N / 6)) - 2 * Real.pi * √(max N₀ 0 / 6) ≤ Real.log (count one N)
      linarith [show (0 : ℝ) ≤ Real.log (count one N) from h3]
  refine ⟨1 + 2 * C / ε, by positivity, fun M a hM h0 h1 => ?_⟩
  have hM1 : 1 ≤ M := le_trans (by have : 0 ≤ 2 * C / ε := by positivity
                                   linarith) hM
  have hM0 : 0 < M := by linarith
  have k1 := hC (upLevel M) (by unfold upLevel; positivity)
  have k2 := hC (dnLevel M a) (dnLevel_nonneg hM0 h0 h1)
  have k3 := two_pi_sq_le (a := a) hM0
  rw [log_holeCount hM0 h0 h1, area_eq_levels hM0 h0 h1]
  -- `ε/2 · 2πM² ≥ 2C`
  have k4 : 2 * C ≤ ε / 2 * (2 * Real.pi * M ^ 2) := by
    have k5 : 2 * C / ε ≤ M := by linarith
    rw [div_le_iff₀ hε] at k5
    have k6 : M ≤ M ^ 2 := by nlinarith
    have k7 : M * ε ≤ Real.pi * M ^ 2 * ε := by
      refine mul_le_mul_of_nonneg_right ?_ hε.le
      nlinarith [Real.pi_gt_three, sq_nonneg M]
    linarith
  have k8 : ε / 2 * (2 * Real.pi * M ^ 2) ≤ ε / 2 * (2 * Real.pi * √(upLevel M / 6) + 2 * Real.pi * √(dnLevel M a / 6)) := by gcongr
  linarith

/-- **On the photon's hole of `q`** (`M = (q + 1)/4`, `a = √q/2`) the logarithm of the count over a quarter of the area tends to `1`. -/
theorem photon_count : Tendsto (fun q : ℝ => Real.log (holeCount ((q + 1) / 4) (√q / 2)) / (area ((q + 1) / 4) (√q / 2) / 4)) atTop (𝓝 1) := by
  have hok : ∀ q : ℝ, 0 ≤ q → √q / 2 ≤ (q + 1) / 4 := fun q hq => by nlinarith [Real.sq_sqrt hq, sq_nonneg (√q - 1)]
  have hpos : ∀ q : ℝ, 0 ≤ q → 0 < area ((q + 1) / 4) (√q / 2) / 4 := fun q hq =>
    lt_of_le_of_lt (Real.log_natCast_nonneg _) (holeCount_lt (by positivity) (by positivity) (hok q hq))
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨M₀, -, h⟩ := holeCount_ge (half_pos (sub_pos.2 hx))
    filter_upwards [eventually_ge_atTop (4 * M₀), eventually_ge_atTop 0] with q h1 h2
    rw [lt_div_iff₀ (hpos q h2)]
    refine lt_of_lt_of_le ?_ (h _ _ (by linarith) (by positivity) (hok q h2))
    exact mul_lt_mul_of_pos_right (by linarith) (hpos q h2)
  · filter_upwards [eventually_ge_atTop 0] with q h2
    rw [div_lt_iff₀ (hpos q h2)]
    refine (holeCount_lt (by positivity) (by positivity) (hok q h2)).trans ?_
    exact lt_mul_of_one_lt_left (hpos q h2) hx

/-! ## 4. The interacting lattice at a fixed number of points -/

section lattice

variable {κ : Type*} (T : WaveSystem κ) (N : ℕ) [NeZero N]

/-- One table has at most `24E` levels up to `E ≥ 1` (Weyl's law with its remainder). -/
theorem table_count {E : ℝ} (hE : 1 ≤ E) : {k | T.ev k ≤ E}.Finite ∧ ({k | T.ev k ≤ E}.ncard : ℝ) ≤ 24 * E := by
  have hf := RH.GravityLaw.WeylLaw.finite_waves T.b T.wave T.rep (√E)
  have hs : {k | T.ev k ≤ E} ⊆ {k | |(T.s k).im| ≤ √E} := fun k hk => by
    have hk : 1 / 4 + (T.s k).im ^ 2 ≤ E := hk
    exact Real.abs_le_sqrt (by linarith)
  have h1 : (1 : ℝ) ≤ √E := Real.one_le_sqrt.2 hE
  refine ⟨hf.subset hs, ?_⟩
  have h2 : ({k | T.ev k ≤ E}.ncard : ℝ) ≤ RH.GravityLaw.WeylLaw.waveCount T.s (√E) := by exact_mod_cast Set.ncard_le_ncard hs hf
  have h3 := (abs_le.1 (RH.GravityLaw.WeylLaw.weyl_remainder T.b T.wave T.rep h1)).2
  have h4 : √E ^ (5 / 3 : ℝ) ≤ √E ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  rw [Real.sq_sqrt (by linarith)] at h3 h4
  linarith

/-- **The quantised lattice of `N` points has at most `(24E)^N` levels up to the energy `E`**, at every coupling: a power of the energy, not an exponential of its root. -/
theorem lattice_count_le {ε : ℝ} (hε : 0 ≤ ε) {E : ℝ} (hE : 1 ≤ E) : (count (fun k => lamN T N k ε) E : ℝ) ≤ (24 * E) ^ N := by
  classical
  obtain ⟨g, hg⟩ := lamN_zero T N
  obtain ⟨hf, hc⟩ := table_count T hE
  have hev : ∀ k, 0 ≤ T.ev k := fun k => by
    show (0 : ℝ) ≤ 1 / 4 + (T.s k).im ^ 2
    positivity
  have h1 : count (fun k => lamN T N k ε) E ≤ (Fintype.piFinset fun _ : Fin N => hf.toFinset).card := by
    rw [count, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn g (fun k hk => ?_) g.injective.injOn (Finset.finite_toSet _)
    have hk : lamN T N k ε ≤ E := hk
    have h2 : T.evN (g k) ≤ E := by rw [← hg]; exact (lamN_bounds T N le_rfl hε k).1.trans hk
    refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => hf.mem_toFinset.2 ?_)
    exact (Finset.single_le_sum (f := fun i => T.ev (g k i)) (fun i _ => hev _) (Finset.mem_univ i)).trans h2
  rw [Fintype.card_piFinset_const, ← Set.ncard_eq_toFinset_card _ hf] at h1
  calc (count (fun k => lamN T N k ε) E : ℝ) ≤ ({k | T.ev k ≤ E}.ncard : ℝ) ^ N := by exact_mod_cast h1
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hc N

/-- **`e^S` levels up to the energy `E` need `N ≥ S/log(24E)` points.** -/
theorem points_need_area {ε : ℝ} (hε : 0 ≤ ε) {E : ℝ} (hE : 1 ≤ E) {S : ℝ} (h : Real.exp S ≤ count (fun k => lamN T N k ε) E) : S ≤ N * Real.log (24 * E) := by
  have h1 := Real.log_le_log (Real.exp_pos _) (h.trans (lattice_count_le T N hε hE))
  rwa [Real.log_exp, Real.log_pow] at h1

end lattice

end RH.StateCount
