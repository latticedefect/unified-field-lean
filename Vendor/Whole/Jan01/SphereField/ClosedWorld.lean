import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Jan01.FrontPage.Two
import Vendor.Whole.Dec28.RadiationEntropy.ModeCounts
import Vendor.Whole.Dec30.ShannonGravity.StateCount

/-!
# A closed universe is a world

**In plain words.** Let space be a three-sphere that stays as it is, and time a line. A field on it has a list of waves: `(l + 1)²` of them at the frequency `l + 1` (`RH.RadiationEntropy.modes_count`, `modes_frequency`). One quantum of the field is a world with this list. The field itself is the world whose levels are
the numbers of quanta in each wave. Both can be warm at every temperature: nothing in the closed universe picks one. The sum over all levels of the field is the gas of `RH.RadiationEntropy`.

* `quanta_sum`: for any list of positive energies, the sum of `e^{−E}` over the numbers of quanta is `∏ 1/(1 − e^{−e})`.
* **`quantum R`**, `quantum_sum`: one quantum on the three-sphere of radius `R`, with `Z = ∑ (l + 1)² e^{−β(l + 1)/R}`.
* **`field R`**, **`field_sum`**: the field, with `log Z = ∑ (l + 1)² log 1/(1 − e^{−β(l + 1)/R})`, which is `gasLogZ 1 0 0 κ T` at `κ = 1/R²`, `T = 1/β`.
* **`closed_universe`**: both are finite at every temperature, so each temperature has one state in heat balance (`RH.FrontPage.every_world`).

**What it teaches.** The whole closed universe has a list of energies, and everything comes back. One observer in de Sitter space sees no list and one temperature (`observer_warm`, `not_a_world`).

**What it is not.** The energy of the vacuum, `1/240R`, is left out. The radius does not change with time. The field is the conformally coupled scalar: its frequencies are whole numbers. The level `i` of a degree `l` is a label, not a chosen harmonic.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SphereField

open Set Filter RH.ThermalFlow RH.FrontPage RH.RadiationEntropy RH.StateCount RH.GravityLaw.RootIILimit.Planck
open SpherePacking

open scoped Topology

/-! ## 1. Numbers of quanta -/

/-- The energy of the numbers of quanta `n`. -/
def load {ι : Type*} (e : ι → ℝ) (n : ι →₀ ℕ) : ℝ := n.sum fun k m => e k * m

section quanta
variable {e : ℕ → ℝ} (h0 : ∀ k, 0 < e k) (hs : Summable fun k => logZ (e k))
include h0

theorem load_first (K : ℕ) : HasSum (fun n => (range (firstModes K)).indicator (fun n => Real.exp (-load e n)) n) (Real.exp (∑ k ∈ Finset.range K, logZ (e k))) := by
  rw [← (firstModes_injective K).hasSum_iff fun n hn => indicator_of_notMem hn _]
  have h := hasSum_fin (g := fun (k : Fin K) (m : ℕ) => Real.exp (-e k) ^ m) (fun k m => by positivity)
    fun k => hasSum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (h0 k)))
  have e1 : ∏ k : Fin K, (1 - Real.exp (-e k))⁻¹ = Real.exp (∑ k ∈ Finset.range K, logZ (e k)) := by
    rw [Finset.sum_range fun k => logZ (e k), Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    show _ = Real.exp (-Real.log (1 - Real.exp (-e k)))
    rw [← Real.log_inv, Real.exp_log (inv_pos.2 (one_sub_pos (h0 k)))]
  rw [e1] at h
  refine h.congr_fun fun f => ?_
  have e2 : load e (firstModes K f) = ∑ k : Fin K, e k * f k := by
    rw [load, firstModes, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ fun k => by simp]; rfl
  rw [Function.comp_apply, indicator_of_mem (mem_range_self f), e2, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Real.exp_nat_mul]; congr 1; ring

include hs

/-- **The sum over the numbers of quanta is the product over the waves.** -/
theorem quanta_sum : HasSum (fun n : ℕ →₀ ℕ => Real.exp (-load e n)) (Real.exp (∑' k, logZ (e k))) := by
  classical
  have le : ∀ F : Finset (ℕ →₀ ℕ), ∑ n ∈ F, Real.exp (-load e n) ≤ Real.exp (∑' k, logZ (e k)) := fun F => by
    obtain ⟨K, hK⟩ : ∃ K, ∀ n ∈ F, ∀ k ∈ n.support, k < K := by
      refine ⟨(F.biUnion fun n => n.support).sup id + 1, fun n hn k hk => Nat.lt_succ_of_le ?_⟩
      exact Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨n, hn, hk⟩)
    have h1 : ∑ n ∈ F, Real.exp (-load e n) = ∑ n ∈ F, (range (firstModes K)).indicator (fun n => Real.exp (-load e n)) n :=
      Finset.sum_congr rfl fun n hn => (indicator_of_mem (mem_firstModes (hK n hn)) (fun n => Real.exp (-load e n))).symm
    rw [h1]
    refine (sum_le_hasSum F (fun n _ => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _) (load_first h0 K)).trans (Real.exp_le_exp.2 ?_)
    exact hs.sum_le_tsum _ fun k _ => (logZ_pos (h0 k)).le
  have sm : Summable fun n : ℕ →₀ ℕ => Real.exp (-load e n) := summable_of_sum_le (fun _ => (Real.exp_pos _).le) le
  have eq : ∑' n : ℕ →₀ ℕ, Real.exp (-load e n) = Real.exp (∑' k, logZ (e k)) := by
    refine le_antisymm (sm.tsum_le_of_sum_le le) ?_
    refine le_of_tendsto' ((Real.continuous_exp.tendsto _).comp hs.hasSum.tendsto_sum_nat) fun K => ?_
    exact hasSum_le (fun n => indicator_le_self' (fun _ _ => (Real.exp_pos _).le) n) (load_first h0 K) sm.hasSum
  rw [← eq]; exact sm.hasSum

end quanta

/-- The same for a list with any names. -/
theorem quanta_sum' {ι : Type*} [Countable ι] [Infinite ι] {e : ι → ℝ} (h0 : ∀ k, 0 < e k) (hs : Summable fun k => logZ (e k)) :
    HasSum (fun n : ι →₀ ℕ => Real.exp (-load e n)) (Real.exp (∑' k, logZ (e k))) := by
  obtain ⟨_⟩ := nonempty_denumerable ι
  obtain ⟨σ⟩ : Nonempty (ℕ ≃ ι) := ⟨(Denumerable.eqv ι).symm⟩
  have h := quanta_sum (e := fun k => e (σ k)) (fun k => h0 _) (σ.summable_iff.2 hs)
  rw [σ.tsum_eq fun k => logZ (e k)] at h
  refine ((Finsupp.domCongr (M := ℕ) σ).toEquiv.hasSum_iff).1 (h.congr_fun fun n => ?_)
  show Real.exp (-load e (Finsupp.equivMapDomain σ n)) = _
  rw [load, Finsupp.sum_equivMapDomain]; rfl

/-! ## 2. The three-sphere -/

/-- The waves on the three-sphere: a degree, and one of its harmonics. -/
abbrev Mode := Σ l : ℕ, Fin (Module.finrank ℝ (harmonicHomogeneousSubmodule 4 l))

/-- The frequency of a wave on the three-sphere of radius `R`. -/
def freq (R : ℝ) (m : Mode) : ℝ := ((m.1 : ℝ) + 1) / R

instance modeInf : Infinite Mode := Infinite.of_injective (fun l : ℕ => (⟨l, ⟨0, by rw [modes_count]; positivity⟩⟩ : Mode)) fun _ _ h => congrArg Sigma.fst h

/-- **A sum over the waves is a sum over the degrees with the weight `(l + 1)²`.** -/
theorem mode_sum {Φ : ℝ → ℝ} {A : ℝ} (hΦ : Good A Φ) (h0 : ∀ x, 0 < x → 0 ≤ Φ x) {h : ℝ} (hh : 0 < h) :
    HasSum (fun m : Mode => Φ (h * ((m.1 : ℝ) + 1))) (∑' l : ℕ, ((l : ℝ) + 1) ^ 2 * Φ (h * ((l : ℝ) + 1))) := by
  have f : ∀ l : ℕ, HasSum (fun _ : Fin (Module.finrank ℝ (harmonicHomogeneousSubmodule 4 l)) => Φ (h * ((l : ℝ) + 1))) (((l : ℝ) + 1) ^ 2 * Φ (h * ((l : ℝ) + 1))) := fun l => by
    have := hasSum_fintype fun _ : Fin (Module.finrank ℝ (harmonicHomogeneousSubmodule 4 l)) => Φ (h * ((l : ℝ) + 1))
    have e : ∑ _ : Fin (Module.finrank ℝ (harmonicHomogeneousSubmodule 4 l)), Φ (h * ((l : ℝ) + 1)) = ((l : ℝ) + 1) ^ 2 * Φ (h * ((l : ℝ) + 1)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, modes_count, nsmul_eq_mul]; push_cast; rfl
    rwa [e] at this
  have s2 := summable_sq hΦ one_pos hh
  have sm : Summable fun m : Mode => Φ (h * ((m.1 : ℝ) + 1)) := by
    refine (summable_sigma_of_nonneg fun m => h0 _ (by positivity)).2 ⟨fun l => (f l).summable, ?_⟩
    simpa only [(f _).tsum_eq] using s2
  have := sm.hasSum
  rwa [sm.tsum_sigma' fun l => (f l).summable, tsum_congr fun l => (f l).tsum_eq] at this

/-- `e^{−x}` is such a weight. -/
theorem good_exp : Good 1 fun x => Real.exp (-x) := ⟨by fun_prop, fun x hx => by
  have hx : 0 < x := hx
  rw [abs_of_pos (Real.exp_pos _), one_mul]
  have h1 : Real.exp (-x) ≤ Real.exp (-(x / 2)) := Real.exp_le_exp.2 (by linarith)
  have h2 : 0 < x⁻¹ * Real.exp (-(x / 2)) := by positivity
  linarith⟩

/-- **One quantum in a closed universe** of radius `R`. -/
def quantum (R : ℝ) : World.{0, 0} := World.ofEnergies (freq R)

/-- **The field in a closed universe**: the levels are the numbers of quanta in each wave. -/
def field (R : ℝ) : World.{0, 0} := World.ofEnergies (load (freq R))

/-- **The sum of one quantum**: `(l + 1)²` waves at the frequency `l + 1`. -/
theorem quantum_sum {R β : ℝ} (hR : 0 < R) (hβ : 0 < β) : HasSum (wt (quantum R).energy β) (∑' l : ℕ, ((l : ℝ) + 1) ^ 2 * Real.exp (-(β / R * ((l : ℝ) + 1)))) := by
  refine (mode_sum good_exp (fun _ _ => (Real.exp_pos _).le) (div_pos hβ hR)).congr_fun fun m => ?_
  show Real.exp (-(β * (((m.1 : ℝ) + 1) / R))) = _
  congr 2; ring

/-- **The sum of the field is the gas of the closed universe.** -/
theorem field_sum {R β : ℝ} (hR : 0 < R) (hβ : 0 < β) : HasSum (wt (field R).energy β) (Real.exp (gasLogZ 1 0 0 (1 / R ^ 2) (1 / β))) := by
  have hq : √(1 / R ^ 2) / (1 / β) = β / R := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hR.le]; field_simp
  have g : gasLogZ 1 0 0 (1 / R ^ 2) (1 / β) = ∑' l : ℕ, ((l : ℝ) + 1) ^ 2 * logZ (β / R * ((l : ℝ) + 1)) := by
    rw [gasLogZ, modeSum, modeSum, hq]; simp
  have m := mode_sum good_logZ (fun x hx => (logZ_pos hx).le) (div_pos hβ hR)
  have h := quanta_sum' (e := fun m : Mode => β / R * ((m.1 : ℝ) + 1)) (fun m => by positivity) m.summable
  rw [m.tsum_eq, ← g] at h
  refine h.congr_fun fun n => ?_
  show Real.exp (-(β * load (freq R) n)) = _
  rw [load, load, Finsupp.mul_sum]
  congr 2
  refine Finsupp.sum_congr fun k _ => ?_
  rw [freq]; ring

/-- **A closed universe is a world, and it can be warm at every temperature**: one state for each, and it is `e^{−βE}/Z`. -/
theorem closed_universe {R β : ℝ} (hR : 0 < R) (hβ : 0 < β) :
    (quantum R).Bounded β ∧ (field R).Bounded β ∧ (∃! φ : (field R).State, (field R).Balance β φ) ∧ part (field R).energy β = Real.exp (gasLogZ 1 0 0 (1 / R ^ 2) (1 / β)) := by
  have b := (field_sum hR hβ).summable
  refine ⟨(quantum_sum hR hβ).summable, b, ⟨(field R).warm β b, ((every_world _).warm hβ _).2 ⟨b, rfl⟩, fun φ hφ => ?_⟩, (field_sum hR hβ).tsum_eq⟩
  obtain ⟨_, e⟩ := ((every_world _).warm hβ φ).1 hφ
  exact e

end RH.SphereField
