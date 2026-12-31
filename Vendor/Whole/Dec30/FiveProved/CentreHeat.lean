import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# The heat inequality on the centre: ingredient (1) holds for `ℤ/2` at every coupling, and `twLoss ≤ loss` fails at weak coupling

Brief of 2026-12-30 (from the session that wired the five proved results; Tom: the open input attacked directly, results
built in Lean, no restatement): attack `twLoss ≤ loss` through its two ingredients, (1) the 't Hooft twist raises the mean
action (`RH.TwistAction.twRatio_anti_iff`), (2) the fine theory against its Migdal–Kadanoff coarse theory at the level of
twisted ratios (`RH.TwistBondMove.twRatio_ge_iff`, `RH.TwistJoin.fluxFrac_step_iff`).

The test here is the centre `ℤ/2` of `SU(2)`, the only part of the group the twist sees. Same box `t × a × b × c` (here
periodic), same twist (`RH.TwistBondMove.hooft`: the plane `(0, 1)` at the place `(0, 0)`), same step
`ω ↦ (ω⁴)^{*4}` (`RH.WeakCoupling.mkStep`), same comparison of the box `2t × 2a × 2b × 2c` with Wilson's weight against
the box `t × a × b × c` with the blocked weight. The `ℤ/2` theory is written here on finite sums over general boxes, with
the twist; nothing of the `SU(2)` files is imported. The tree's own `ℤ/2` gauge theory is `RH.FabricDuality.gaugeSum`
(the cube `(ℤ/L)⁴`, no twist, with Wegner's duality, `Vendor/Whole/Dec29/FabricDuality/Wegner.lean`), and the count of
`card_le_en` is the cocycle form of the face code's distance `L²` (`RH.ToricCode.faceCode_parameters`, `sq_le_card_odd`,
with the same `RH.CubeGlue.wrap` at `x_q = 0`). Neither join is written here; both were found after this file was built.

**Ingredient (1) holds for the centre, on every lattice and at every coupling.**
* `sum_sg_nonneg`: a character sum of `ℤ/2` is `|G|` or `0`. **`griffiths`**: Griffiths' first inequality,
  `Σ_σ (−1)^{φ(σ)} e^{Σ c_p (−1)^{σ_p}} ≥ 0` for `c ≥ 0`, through `e^{c x} = sh c · x + ch c` and `Finset.prod_add`.
* `duplicate`: the duplicated system `aa J · zz K ± aa K · zz J` with the second copy written as the first plus `ρ`.
  **`ginibre`**: Ginibre's inequality, `|⟨(−1)^φ⟩_K| ≤ ⟨(−1)^φ⟩_J` whenever `|K_p| ≤ J_p` (Ginibre 1970), written without
  denominators.
* `hasDerivAt_zv`; **`twRatio_antitone`**: for every set of centre signs `s`, `Z_s(β)/Z(β)` does not rise on `β ≥ 0`:
  the twist raises the mean action, plaquette by plaquette (`⟨(−1)^{σ_p}⟩ ≥ |⟨(−1)^{σ_p}⟩_s|`). This is
  `RH.TwistAction.twRatio_anti_iff`'s right side for the centre; for `SU(2)` it is the missing inequality, blocked by
  the frustration `j² = −1` (`RH.FibreGinibre.no_ferro_shift`).

**The heat inequality fails for the centre at weak coupling.**
* The box: `Site`, `ev`, `plaq`, `bL`, `tw` (the 't Hooft twist), `frust`, `en` (the number of frustrated plaquettes),
  `flat`.
* `plane_sum`: each link of a plane `(0, 1)` lies on two of its plaquettes; `tw_plane_sum`: the twist puts one sign in
  each plane. **`exists_frust_plane`**, **`card_le_en`**: every twisted configuration frustrates a plaquette in each of the
  `m₂ m₃` planes `(0, 1)`. No flat field carries the twist of an abelian group.
* `cube012`, `cube013`: each link of a cube lies on two of its faces. **`minimal_is_sheet`**: a twisted configuration
  with exactly `m₂ m₃` frustrated plaquettes has the plaquette field of one flat sheet at a place `(u, v)`.
  **`card_minimal_le`**: at most `m₀ m₁ · #flat` configurations reach it.
* `W`, `zb`, `zb_eq`: the partition function with a weight `w` on `ℤ/2` is `w(0)^{#P} Σ_σ (w(1)/w(0))^{en σ}`.
  `W_zero_ge`, `W_zero_le`, `W_tw_ge`, **`W_tw_le`**: at `0 ≤ q ≤ 1` the twisted ratio of a box is between
  `q^{m₂m₃}/(1 + Cq)` and `q^{m₂m₃}(m₀ m₁ + Cq)`.
* `wil` (Wilson's weight on the centre), `mkw` (the step on the centre). **`mkw_ratio`**: with `q = e^{−2β}`, the
  blocked weight has the ratio `Q = 4 q⁴ G(q⁴)`, `G(u) = (1 + u²)/(1 + 6u² + u⁴) → 1`; in couplings `tanh β' = tanh⁴ 4β`,
  `β' = 4β − log 2 + o(1)`.
* `lossZ2`, `twLossZ2`: `loss` and `twLoss` of the centre. `loss_lt_iff`. **`heat_fails_centre`**: on every box with
  `4ta < 4^{bc}` (every cube of side at least `2`), `twLoss > loss` at every large `β`. The fine twisted ratio is at most
  `(2t)(2a) q^{4bc}(1 + O(q))`, the coarse one at least `4^{bc} q^{4bc}(1 − O(q))`.

**What it teaches.** The two ingredients do not stand on the same footing. The centre satisfies ingredient (1) at every
coupling (`twRatio_antitone`, proved here) and has the other structural inputs tried before, reflection positivity, the
lattice symmetries, extensivity, bond moving, the centre symmetry and 't Hooft's duality (standard for an abelian
lattice gauge theory, not proved here; a single vacuum it lacks in its ordered phase), yet the heat inequality fails for
it (`heat_fails_centre`). So no argument that holds for `ℤ/2`, a correlation inequality of Griffiths or Ginibre type
included, can prove `twLoss ≤ loss`; ingredient (1), if proved for `SU(2)`, would not carry it. The failure has one
mechanism: an abelian twist has no flat field, so it costs a sheet of action of area `bc` (`card_le_en`), and the step's
coupling `4β − log 2` falls short of the `4β` that four fine plaquettes cost, a factor `4` per coarse plaquette, `4^{bc}`
in all. `SU(2)` escapes only because its twist has a flat field (the anticommuting holonomies `i`, `j` of
`RH.TwistedTorus.bg`; `Rigid`, `box_limit`), so at weak coupling its twist costs a determinant and not an area, and the
step's shortfall `log (β/β') → 0` multiplies nothing extensive. Ingredient (2) is therefore where the non-abelian input
has to sit, and it has to be the twisted flat field: the same anticommutation that frustrates the Hopf reduction
(`RH.FibreGinibre.off_sq`, `j² = −1`) is what lets the inequality hold. U(1) sits between: its twist costs a constant
field of action about `βπ²bc/(2ta)` and its step is marginal (`RH.CurvatureBite.light_stays`), so the inequality is
decided at the next order; on paper, not proved here.

**Where it stops.** For `SU(2)` at weak coupling on a fixed box both twisted ratios tend to zero like a power of `β`
(on paper: the determinant of `RH.TwistedTorus.box_limit` against the moduli of commuting flat fields), and
`twLoss ≤ loss` there is
the comparison of the two constants, the fine box `2L` with Wilson's action against the box `L` with the blocked weight.
That comparison, and its continuation to the boxes of the scaling region, is the open input; it is not touched here.

**Triviality check.** `griffiths`, `ginibre`, `twRatio_antitone` are the classical inequalities, proved here on finite
sums; the content for the record is that they hold for the centre with every structural input and do not give the heat
inequality. `heat_fails_centre` is not an identity: it is a strict inequality between two different theories on two
different boxes, from a lower bound on the frustration (`card_le_en`, a parity argument on every plane), the count of the
configurations that reach it (`minimal_is_sheet`, `card_minimal_le`, the cubes force the sheet flat), and the closed form
of the blocked weight (`mkw_ratio`). Its hypothesis `4ta < 4^{bc}` is used: at `bc = 1` the leading terms tie.
-/

noncomputable section

namespace RH.CentreHeat

open Finset

/-! ## Signs of `ℤ/2` and character sums -/

/-- The sign `(−1)^z` of `z : ℤ/2`. -/
def sg (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

theorem zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  exacts [Or.inl rfl, Or.inr rfl]

@[simp] theorem sg_zero : sg 0 = 1 := by simp [sg]

@[simp] theorem sg_one : sg 1 = -1 := by simp [sg]

theorem sg_add (a b : ZMod 2) : sg (a + b) = sg a * sg b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sg] <;> decide

theorem sg_sq (a : ZMod 2) : sg a * sg a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp

theorem abs_sg (a : ZMod 2) : |sg a| = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp

theorem sg_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) : sg (∑ i ∈ s, f i) = ∏ i ∈ s, sg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, sg_add, ih]

/-- **A character sum of `ℤ/2` is never negative**: it is `|G|` or `0`. -/
theorem sum_sg_nonneg {G : Type*} [AddCommGroup G] [Fintype G] (φ : G →+ ZMod 2) : 0 ≤ ∑ x, sg (φ x) := by
  by_cases h : ∃ g, φ g = 1
  · obtain ⟨g, hg⟩ := h
    have hneg : ∑ x, sg (φ x) = -∑ x, sg (φ x) := by
      calc ∑ x, sg (φ x) = ∑ x, sg (φ (x + g)) :=
            (Fintype.sum_equiv (Equiv.addRight g) (fun x => sg (φ (x + g))) (fun y => sg (φ y))
              (fun _ => rfl)).symm
        _ = ∑ x, -sg (φ x) := by
            refine sum_congr rfl fun x _ => ?_
            rw [map_add, sg_add, hg, sg_one]; ring
        _ = -∑ x, sg (φ x) := by rw [sum_neg_distrib]
    linarith
  · simp only [not_exists] at h
    have h0 : ∀ x, φ x = 0 := fun x => (zmod2_cases (φ x)).resolve_right (h x)
    simp [h0]

/-! ## The `ℤ/2` gauge theory on any lattice: Griffiths and Ginibre -/

/-- `ch c`, `sh c`: the even and odd parts of `e^c`. -/
def ch (c : ℝ) : ℝ := (Real.exp c + Real.exp (-c)) / 2

def sh (c : ℝ) : ℝ := (Real.exp c - Real.exp (-c)) / 2

theorem exp_mul_sg (c : ℝ) (z : ZMod 2) : Real.exp (c * sg z) = sh c * sg z + ch c := by
  rcases zmod2_cases z with rfl | rfl <;> simp [ch, sh] <;> ring

theorem sh_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ sh c := by
  unfold sh
  have := Real.exp_le_exp.2 (show -c ≤ c by linarith)
  linarith

theorem ch_pos (c : ℝ) : 0 < ch c := by unfold ch; positivity

variable {Λ P : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype P] [DecidableEq P]
variable (L : P → (Λ → ZMod 2) →+ ZMod 2)

/-- The energy `Σ_p J_p (−1)^{σ_p}` of a configuration `σ` of the links; `L p σ` is the plaquette variable. -/
def ham (J : P → ℝ) (σ : Λ → ZMod 2) : ℝ := ∑ p, J p * sg (L p σ)

/-- The partition function with the couplings `J`. -/
def zz (J : P → ℝ) : ℝ := ∑ σ : Λ → ZMod 2, Real.exp (ham L J σ)

/-- The unnormalised mean of the sign of `φ`. -/
def aa (φ : (Λ → ZMod 2) →+ ZMod 2) (J : P → ℝ) : ℝ := ∑ σ : Λ → ZMod 2, sg (φ σ) * Real.exp (ham L J σ)

omit [DecidableEq P] in
theorem zz_pos (J : P → ℝ) : 0 < zz L J :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

/-- **Griffiths' first inequality** for the `ℤ/2` gauge theory with nonnegative couplings. -/
theorem griffiths (φ : (Λ → ZMod 2) →+ ZMod 2) (c : P → ℝ) (hc : ∀ p, 0 ≤ c p) :
    0 ≤ ∑ σ : Λ → ZMod 2, sg (φ σ) * Real.exp (∑ p, c p * sg (L p σ)) := by
  have key : ∀ σ : Λ → ZMod 2, sg (φ σ) * Real.exp (∑ p, c p * sg (L p σ)) =
      ∑ S ∈ (univ : Finset P).powerset, ((∏ p ∈ S, sh (c p)) * ∏ p ∈ univ \ S, ch (c p)) *
        sg ((φ + ∑ p ∈ S, L p) σ) := by
    intro σ
    rw [Real.exp_sum]
    simp_rw [exp_mul_sg]
    rw [prod_add, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_mul_distrib, AddMonoidHom.add_apply, sg_add, AddMonoidHom.finsetSum_apply, sg_sum]
    ring
  simp_rw [key]
  rw [sum_comm]
  refine sum_nonneg fun S _ => ?_
  rw [← mul_sum]
  exact mul_nonneg (mul_nonneg (prod_nonneg fun p _ => sh_nonneg (hc p))
    (prod_nonneg fun p _ => (ch_pos _).le)) (sum_sg_nonneg _)

omit [DecidableEq P] in
/-- The duplicated system: `aa J · zz K + s · aa K · zz J` with the second copy written as the first plus `ρ`. -/
theorem duplicate (φ : (Λ → ZMod 2) →+ ZMod 2) (J K : P → ℝ) (s : ℝ) :
    aa L φ J * zz L K + s * (aa L φ K * zz L J) =
      ∑ ρ : Λ → ZMod 2, (1 + s * sg (φ ρ)) *
        ∑ σ : Λ → ZMod 2, sg (φ σ) * Real.exp (∑ p, (J p + K p * sg (L p ρ)) * sg (L p σ)) := by
  have e1 : aa L φ J * zz L K + s * (aa L φ K * zz L J) =
      ∑ σ : Λ → ZMod 2, ∑ τ : Λ → ZMod 2,
        (sg (φ σ) + s * sg (φ τ)) * (Real.exp (ham L J σ) * Real.exp (ham L K τ)) := by
    unfold aa zz
    rw [sum_mul_sum, sum_mul_sum, sum_comm (f := fun τ σ => sg (φ τ) * Real.exp (ham L K τ) *
      Real.exp (ham L J σ)), mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun σ _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun τ _ => ?_
    ring
  rw [e1]
  have e2 : ∀ σ : Λ → ZMod 2, ∑ τ : Λ → ZMod 2,
      (sg (φ σ) + s * sg (φ τ)) * (Real.exp (ham L J σ) * Real.exp (ham L K τ)) =
      ∑ ρ : Λ → ZMod 2, (1 + s * sg (φ ρ)) *
        (sg (φ σ) * Real.exp (∑ p, (J p + K p * sg (L p ρ)) * sg (L p σ))) := by
    intro σ
    rw [← Fintype.sum_equiv (Equiv.addLeft σ) (fun ρ => (sg (φ σ) + s * sg (φ (σ + ρ))) *
      (Real.exp (ham L J σ) * Real.exp (ham L K (σ + ρ)))) _ (fun _ => rfl)]
    refine sum_congr rfl fun ρ _ => ?_
    rw [← Real.exp_add]
    have : ham L J σ + ham L K (σ + ρ) = ∑ p, (J p + K p * sg (L p ρ)) * sg (L p σ) := by
      unfold ham
      rw [← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      rw [map_add, sg_add]; ring
    rw [this, map_add, sg_add]
    ring
  simp_rw [e2]
  rw [sum_comm]
  refine sum_congr rfl fun ρ _ => ?_
  rw [mul_sum]

/-- **Ginibre's inequality** for the `ℤ/2` gauge theory: with `|K_p| ≤ J_p` on every plaquette,
`|⟨(−1)^φ⟩_K| ≤ ⟨(−1)^φ⟩_J`, written without denominators. -/
theorem ginibre (φ : (Λ → ZMod 2) →+ ZMod 2) (J K : P → ℝ) (hJK : ∀ p, |K p| ≤ J p) :
    |aa L φ K| * zz L J ≤ aa L φ J * zz L K := by
  have hD : ∀ s : ℝ, (s = 1 ∨ s = -1) → 0 ≤ aa L φ J * zz L K + s * (aa L φ K * zz L J) := by
    intro s hs
    rw [duplicate]
    refine sum_nonneg fun ρ _ => mul_nonneg ?_ (griffiths L φ _ fun p => ?_)
    · rcases hs with rfl | rfl <;> rcases zmod2_cases (φ ρ) with h | h <;> simp [h]
    · have h1 : -J p ≤ K p * sg (L p ρ) := by
        have := neg_abs_le (K p * sg (L p ρ))
        rw [abs_mul, abs_sg, mul_one] at this
        linarith [hJK p]
      linarith
  have h1 := hD 1 (Or.inl rfl)
  have h2 := hD (-1) (Or.inr rfl)
  have hz := zz_pos L J
  have he : |aa L φ K| * zz L J = |aa L φ K * zz L J| := by rw [abs_mul, abs_of_pos hz]
  rw [he, abs_le]
  constructor <;> linarith

/-! ## Ingredient (1) for the centre: the twisted ratio falls as `β` grows -/

omit [DecidableEq P] in
theorem ham_smul (v : P → ℝ) (b : ℝ) (σ : Λ → ZMod 2) :
    ham L (fun p => b * v p) σ = b * ∑ p, v p * sg (L p σ) := by
  unfold ham; rw [mul_sum]; exact sum_congr rfl fun p _ => by ring

omit [DecidableEq P] in
/-- `d/dβ Z(βv) = Σ_p v_p · (unnormalised mean of the plaquette p)`. -/
theorem hasDerivAt_zv (v : P → ℝ) (β : ℝ) :
    HasDerivAt (fun b => zz L (fun p => b * v p)) (∑ p, v p * aa L (L p) (fun p => β * v p)) β := by
  have h : ∀ σ : Λ → ZMod 2, HasDerivAt (fun b => Real.exp (ham L (fun p => b * v p) σ))
      (Real.exp (ham L (fun p => β * v p) σ) * ∑ p, v p * sg (L p σ)) β := by
    intro σ
    simp_rw [ham_smul]
    simpa using ((hasDerivAt_id β).mul_const (∑ p, v p * sg (L p σ))).exp
  have hs := HasDerivAt.fun_sum (u := (univ : Finset (Λ → ZMod 2))) (fun σ _ => h σ)
  unfold zz
  refine hs.congr_deriv ?_
  unfold aa
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun σ _ => sum_congr rfl fun p _ => by ring

/-- **The twist raises the mean action, for the centre `ℤ/2`, on every lattice and at every coupling**: with the centre
signs `s` on the plaquettes, the twisted ratio `Z_s(β)/Z(β)` does not rise as `β ≥ 0` grows. From Ginibre's
inequality, plaquette by plaquette: `⟨(−1)^{σ_p}⟩ ≥ |⟨(−1)^{σ_p}⟩_s|`. -/
theorem twRatio_antitone (s : P → ZMod 2) :
    AntitoneOn (fun β => zz L (fun p => β * sg (s p)) / zz L (fun _ => β)) (Set.Ici 0) := by
  set v : P → ℝ := fun p => sg (s p) with hv
  set one : P → ℝ := fun _ => 1 with hone
  have hfun : (fun β => zz L (fun p => β * sg (s p)) / zz L (fun _ => β)) =
      fun β => zz L (fun p => β * v p) / zz L (fun p => β * one p) := by
    funext β; simp [hv, hone]
  rw [hfun]
  have hd : ∀ β, HasDerivAt (fun b => zz L (fun p => b * v p) / zz L (fun p => b * one p))
      (((∑ p, v p * aa L (L p) (fun p => β * v p)) * zz L (fun p => β * one p) -
        zz L (fun p => β * v p) * ∑ p, one p * aa L (L p) (fun p => β * one p)) /
        zz L (fun p => β * one p) ^ 2) β :=
    fun β => (hasDerivAt_zv L v β).div (hasDerivAt_zv L one β) (zz_pos L _).ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
  · exact fun β _ => (hd β).continuousAt.continuousWithinAt
  · exact fun β _ => (hd β).differentiableAt.differentiableWithinAt
  · intro β hβ
    rw [interior_Ici] at hβ
    have hβ0 : 0 < β := hβ
    rw [(hd β).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    rw [sum_mul, mul_sum, ← sum_sub_distrib]
    refine sum_nonpos fun p _ => ?_
    have hg := ginibre L (L p) (fun p => β * one p) (fun p => β * v p) (fun q => by
      simp only [hv, hone, abs_mul, abs_sg, mul_one, abs_of_pos hβ0, le_refl])
    have h1 : v p * aa L (L p) (fun p => β * v p) ≤ |aa L (L p) (fun p => β * v p)| := by
      calc v p * aa L (L p) (fun p => β * v p) ≤ |v p * aa L (L p) (fun p => β * v p)| := le_abs_self _
        _ = |aa L (L p) (fun p => β * v p)| := by rw [abs_mul, hv, abs_sg, one_mul]
    have hz := zz_pos L (fun p => β * one p)
    have h2 := mul_le_mul_of_nonneg_right h1 hz.le
    simp only [hone, one_mul] at hg h2 ⊢
    linarith

/-! ## The box with the 't Hooft twist in the plane `(0, 1)` -/

section Box

variable (m : Fin 4 → ℕ) [∀ i, NeZero (m i)]

/-- The sites of the periodic box `ℤ/m₀ × ℤ/m₁ × ℤ/m₂ × ℤ/m₃`. -/
abbrev Site := ∀ i : Fin 4, ZMod (m i)

/-- The unit step in the direction `μ`. -/
def ev (μ : Fin 4) : Site m := Pi.single μ 1

/-- The six planes. -/
abbrev Pl := {p : Fin 4 × Fin 4 // p.1 < p.2}

abbrev Link := Site m × Fin 4

abbrev Plaq := Site m × Pl

/-- The plaquette variable of the plane `(μ, ν)` at `x`: the sum of the four link variables round it. -/
def plaq (x : Site m) (μ ν : Fin 4) : (Link m → ZMod 2) →+ ZMod 2 where
  toFun σ := σ (x, μ) + σ (x + ev m μ, ν) + σ (x + ev m ν, μ) + σ (x, ν)
  map_zero' := by simp
  map_add' σ τ := by simp only [Pi.add_apply]; ring

def bL (P : Plaq m) : (Link m → ZMod 2) →+ ZMod 2 := plaq m P.1 P.2.1.1 P.2.1.2

def p01 : Pl := ⟨(0, 1), by decide⟩
def p02 : Pl := ⟨(0, 2), by decide⟩
def p12 : Pl := ⟨(1, 2), by decide⟩
def p03 : Pl := ⟨(0, 3), by decide⟩
def p13 : Pl := ⟨(1, 3), by decide⟩

theorem p02_ne : p02 ≠ p01 := by decide
theorem p12_ne : p12 ≠ p01 := by decide
theorem p03_ne : p03 ≠ p01 := by decide
theorem p13_ne : p13 ≠ p01 := by decide

/-- **The 't Hooft twist**: the centre sign on the plaquettes of the plane `(0, 1)` at the place `(0, 0)`, one for each
`(x₂, x₃)`; the twist `hooft` of `RH.TwistBondMove` on this box. -/
def tw (P : Plaq m) : ZMod 2 := if P.2 = p01 ∧ P.1 0 = 0 ∧ P.1 1 = 0 then 1 else 0

/-- The frustrated plaquettes of `σ` with the signs `s`: those with `s_P + σ_P = 1`. -/
def frust (s : Plaq m → ZMod 2) (σ : Link m → ZMod 2) : Finset (Plaq m) :=
  univ.filter fun P => s P + bL m P σ = 1

def en (s : Plaq m → ZMod 2) (σ : Link m → ZMod 2) : ℕ := (frust m s σ).card

/-- The flat configurations. -/
def flat : Finset (Link m → ZMod 2) := univ.filter fun σ => ∀ P, bL m P σ = 0

theorem ev_apply (μ i : Fin 4) : ev m μ i = if i = μ then 1 else 0 := by
  unfold ev
  by_cases h : i = μ
  · subst h; simp
  · rw [if_neg h, Pi.single_eq_of_ne h]

theorem sum_shift_link (σ : Link m → ZMod 2) (y2 : ZMod (m 2)) (y3 : ZMod (m 3)) (μ ν : Fin 4) (h2 : μ ≠ 2)
    (h3 : μ ≠ 3) :
    ∑ x ∈ univ.filter (fun x : Site m => x 2 = y2 ∧ x 3 = y3), σ (x + ev m μ, ν) =
      ∑ x ∈ univ.filter (fun x : Site m => x 2 = y2 ∧ x 3 = y3), σ (x, ν) := by
  refine Finset.sum_equiv (Equiv.addRight (ev m μ)) (fun x => ?_) (fun x _ => rfl)
  simp [ev_apply, Ne.symm h2, Ne.symm h3]

/-- Each link of a plane `(0, 1)` lies on two of its plaquettes, so their variables add up to `0`. -/
theorem plane_sum (σ : Link m → ZMod 2) (y2 : ZMod (m 2)) (y3 : ZMod (m 3)) :
    ∑ x ∈ univ.filter (fun x : Site m => x 2 = y2 ∧ x 3 = y3), plaq m x 0 1 σ = 0 := by
  simp only [plaq, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sum_add_distrib]
  rw [sum_shift_link m σ y2 y3 0 1 (by decide) (by decide),
    sum_shift_link m σ y2 y3 1 0 (by decide) (by decide)]
  have : ∀ a b : ZMod 2, a + b + a + b = 0 := by decide
  exact this _ _

theorem sum_zmod2 {α : Type*} (S : Finset α) (f : α → ZMod 2) :
    ∑ x ∈ S, f x = ((S.filter fun x => f x = 1).card : ZMod 2) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rcases zmod2_cases (f x) with h | h <;> simp [h]

/-- The site with the coordinates `(0, 0, y₂, y₃)`. -/
def base2 (y2 : ZMod (m 2)) (y3 : ZMod (m 3)) : Site m :=
  Function.update (Function.update (0 : Site m) 2 y2) 3 y3

theorem tw_plane_sum (y2 : ZMod (m 2)) (y3 : ZMod (m 3)) :
    ∑ x ∈ univ.filter (fun x : Site m => x 2 = y2 ∧ x 3 = y3), tw m (x, p01) = 1 := by
  have hf : (univ.filter (fun x : Site m => x 2 = y2 ∧ x 3 = y3)).filter (fun x => tw m (x, p01) = 1) =
      {base2 m y2 y3} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton, tw]
    constructor
    · rintro ⟨⟨h2, h3⟩, h⟩
      split_ifs at h with hc
      · funext i
        fin_cases i
        · simp [base2, hc.1]
        · simp [base2, hc.2]
        · simp [base2, h2]
        · simp [base2, h3]
      · exact absurd h (by decide)
    · rintro rfl
      simp [base2]
  rw [sum_zmod2, hf, card_singleton, Nat.cast_one]

/-- In every plane `(0, 1)` of a twisted configuration there is a frustrated plaquette. -/
theorem exists_frust_plane (σ : Link m → ZMod 2) (y2 : ZMod (m 2)) (y3 : ZMod (m 3)) :
    ∃ x : Site m, x 2 = y2 ∧ x 3 = y3 ∧ (x, p01) ∈ frust m (tw m) σ := by
  have hsum : ∑ x ∈ univ.filter (fun x : Site m => x 2 = y2 ∧ x 3 = y3),
      (tw m (x, p01) + bL m (x, p01) σ) = 1 := by
    rw [sum_add_distrib, tw_plane_sum]
    have : ∀ x, bL m (x, p01) σ = plaq m x 0 1 σ := fun x => rfl
    simp only [this, plane_sum, add_zero]
  rw [sum_zmod2] at hsum
  obtain ⟨x, hx⟩ : ((univ.filter (fun x : Site m => x 2 = y2 ∧ x 3 = y3)).filter
      (fun x => tw m (x, p01) + bL m (x, p01) σ = 1)).Nonempty := by
    rw [← card_pos]
    by_contra h
    rw [Nat.lt_iff_add_one_le, zero_add, not_le, Nat.lt_one_iff] at h
    rw [h, Nat.cast_zero] at hsum
    exact absurd hsum (by decide)
  simp only [mem_filter, mem_univ, true_and] at hx
  exact ⟨x, hx.1.1, hx.1.2, by simp [frust, hx.2]⟩

/-- **Every twisted configuration frustrates at least `m₂ m₃` plaquettes**, one in each plane `(0, 1)`. -/
theorem card_le_en (σ : Link m → ZMod 2) : m 2 * m 3 ≤ en m (tw m) σ := by
  have hsub : (univ : Finset (ZMod (m 2) × ZMod (m 3))) ⊆
      ((frust m (tw m) σ).filter (fun P => P.2 = p01)).image (fun P => (P.1 2, P.1 3)) := by
    rintro ⟨y2, y3⟩ -
    obtain ⟨x, h2, h3, hx⟩ := exists_frust_plane m σ y2 y3
    exact mem_image.2 ⟨(x, p01), mem_filter.2 ⟨hx, rfl⟩, by simp [h2, h3]⟩
  calc m 2 * m 3 = (univ : Finset (ZMod (m 2) × ZMod (m 3))).card := by simp [ZMod.card]
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_image_le
    _ ≤ en m (tw m) σ := card_filter_le _ _

/-- Each link of the cube `(0, 1, 2)` at `x` lies on two of its six faces. -/
theorem cube012 (σ : Link m → ZMod 2) (x : Site m) :
    plaq m x 0 1 σ + plaq m (x + ev m 2) 0 1 σ + plaq m x 0 2 σ + plaq m (x + ev m 1) 0 2 σ + plaq m x 1 2 σ +
      plaq m (x + ev m 0) 1 2 σ = 0 := by
  simp only [plaq, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [add_right_comm x (ev m 2) (ev m 0), add_right_comm x (ev m 2) (ev m 1),
    add_right_comm x (ev m 1) (ev m 0)]
  have h : ∀ a b c d e f g h i j k l : ZMod 2,
      a + b + c + d + (e + f + g + h) + (a + i + e + j) + (c + k + g + l) + (d + l + h + j) + (b + k + f + i) = 0 := by
    intro a b c d e f g h i j k l
    have hx : a + b + c + d + (e + f + g + h) + (a + i + e + j) + (c + k + g + l) + (d + l + h + j) +
        (b + k + f + i) = 2 • (a + b + c + d + e + f + g + h + i + j + k + l) := by abel
    rw [hx, two_nsmul, CharTwo.add_self_eq_zero]
  exact h _ _ _ _ _ _ _ _ _ _ _ _

/-- The same for the cube `(0, 1, 3)`. -/
theorem cube013 (σ : Link m → ZMod 2) (x : Site m) :
    plaq m x 0 1 σ + plaq m (x + ev m 3) 0 1 σ + plaq m x 0 3 σ + plaq m (x + ev m 1) 0 3 σ + plaq m x 1 3 σ +
      plaq m (x + ev m 0) 1 3 σ = 0 := by
  simp only [plaq, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [add_right_comm x (ev m 3) (ev m 0), add_right_comm x (ev m 3) (ev m 1),
    add_right_comm x (ev m 1) (ev m 0)]
  have h : ∀ a b c d e f g h i j k l : ZMod 2,
      a + b + c + d + (e + f + g + h) + (a + i + e + j) + (c + k + g + l) + (d + l + h + j) + (b + k + f + i) = 0 := by
    intro a b c d e f g h i j k l
    have hx : a + b + c + d + (e + f + g + h) + (a + i + e + j) + (c + k + g + l) + (d + l + h + j) +
        (b + k + f + i) = 2 • (a + b + c + d + e + f + g + h + i + j + k + l) := by abel
    rw [hx, two_nsmul, CharTwo.add_self_eq_zero]
  exact h _ _ _ _ _ _ _ _ _ _ _ _

theorem tw_shift (x : Site m) (μ : Fin 4) (h0 : μ ≠ 0) (h1 : μ ≠ 1) : tw m (x + ev m μ, p01) = tw m (x, p01) := by
  simp [tw, ev_apply, Ne.symm h0, Ne.symm h1]

/-- The site `x` with its coordinates `2` and `3` set to `0`. -/
def base01 (x : Site m) : Site m := Function.update (Function.update x 2 0) 3 0

theorem base01_add (x : Site m) : x = base01 m x + (x 2).val • ev m 2 + (x 3).val • ev m 3 := by
  funext i
  fin_cases i <;> simp [base01, ev_apply, nsmul_eq_mul, ZMod.natCast_zmod_val, -ZMod.natCast_val]

theorem shift_nsmul {f : Site m → ZMod 2} {μ : Fin 4} (hf : ∀ x, f (x + ev m μ) = f x) (x : Site m) (k : ℕ) :
    f (x + k • ev m μ) = f x := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, ← add_assoc, hf, ih]

/-- The plaquette field of a sheet of frustration at the place `(u, v)` of the plane `(0, 1)`. -/
def sheetField (u : ZMod (m 0)) (v : ZMod (m 1)) (P : Plaq m) : ZMod 2 :=
  if P.2 = p01 then tw m P + (if P.1 0 = u ∧ P.1 1 = v then 1 else 0) else 0

/-- **The configurations of least frustration are flat sheets**: a twisted configuration with at most `m₂ m₃`
frustrated plaquettes has the plaquette field of one sheet at a place `(u, v)` of the plane `(0, 1)`. From the planes
(`exists_frust_plane`) and the cubes (`cube012`, `cube013`): the frustration is the same at every `(x₂, x₃)`. -/
theorem minimal_is_sheet (σ : Link m → ZMod 2) (hσ : en m (tw m) σ ≤ m 2 * m 3) :
    ∃ u v, ∀ P, bL m P σ = sheetField m u v P := by
  set fr := frust m (tw m) σ with hfr
  set fr01 := fr.filter (fun P => P.2 = p01) with hfr01
  set π : Plaq m → ZMod (m 2) × ZMod (m 3) := fun P => (P.1 2, P.1 3) with hπ
  have hsub : (univ : Finset (ZMod (m 2) × ZMod (m 3))) ⊆ fr01.image π := by
    rintro ⟨y2, y3⟩ -
    obtain ⟨x, h2, h3, hx⟩ := exists_frust_plane m σ y2 y3
    exact mem_image.2 ⟨(x, p01), mem_filter.2 ⟨hx, rfl⟩, by simp [hπ, h2, h3]⟩
  have hcu : (univ : Finset (ZMod (m 2) × ZMod (m 3))).card = m 2 * m 3 := by simp [ZMod.card]
  have c1 : (fr01.image π).card ≤ fr01.card := card_image_le
  have c2 : fr01.card ≤ fr.card := card_filter_le _ _
  have c3 := card_le_card hsub
  have hen : fr.card ≤ m 2 * m 3 := hσ
  -- every frustrated plaquette lies in the plane `(0, 1)`
  have hall : fr01 = fr := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have hin : ∀ P ∈ fr, P.2 = p01 := fun P hP => by
    rw [← hall] at hP; exact (mem_filter.1 hP).2
  -- one frustrated plaquette in each plane
  have hinj : Set.InjOn π fr01 := card_image_iff.1 (by omega)
  -- the plaquettes off the plane `(0, 1)` are flat
  have hoff : ∀ P : Plaq m, P.2 ≠ p01 → bL m P σ = 0 := by
    intro P hP
    have hnot : P ∉ fr := fun h => hP (hin P h)
    have htw : tw m P = 0 := by simp [tw, hP]
    simp only [hfr, frust, mem_filter, mem_univ, true_and, htw, zero_add] at hnot
    exact (zmod2_cases _).resolve_right hnot
  set f : Site m → ZMod 2 := fun x => tw m (x, p01) + plaq m x 0 1 σ with hf
  have hf2 : ∀ x, f (x + ev m 2) = f x := by
    intro x
    have hc := cube012 m σ x
    have e1 : plaq m x 0 2 σ = 0 := hoff (x, p02) p02_ne
    have e2 : plaq m (x + ev m 1) 0 2 σ = 0 := hoff (x + ev m 1, p02) p02_ne
    have e3 : plaq m x 1 2 σ = 0 := hoff (x, p12) p12_ne
    have e4 : plaq m (x + ev m 0) 1 2 σ = 0 := hoff (x + ev m 0, p12) p12_ne
    rw [e1, e2, e3, e4] at hc
    simp only [hf, tw_shift m x 2 (by decide) (by decide)]
    have : ∀ a b c : ZMod 2, a + b + 0 + 0 + 0 + 0 = 0 → c + b = c + a := by decide
    exact this _ _ _ hc
  have hf3 : ∀ x, f (x + ev m 3) = f x := by
    intro x
    have hc := cube013 m σ x
    have e1 : plaq m x 0 3 σ = 0 := hoff (x, p03) p03_ne
    have e2 : plaq m (x + ev m 1) 0 3 σ = 0 := hoff (x + ev m 1, p03) p03_ne
    have e3 : plaq m x 1 3 σ = 0 := hoff (x, p13) p13_ne
    have e4 : plaq m (x + ev m 0) 1 3 σ = 0 := hoff (x + ev m 0, p13) p13_ne
    rw [e1, e2, e3, e4] at hc
    simp only [hf, tw_shift m x 3 (by decide) (by decide)]
    have : ∀ a b c : ZMod 2, a + b + 0 + 0 + 0 + 0 = 0 → c + b = c + a := by decide
    exact this _ _ _ hc
  have hbase : ∀ x, f x = f (base01 m x) := by
    intro x
    conv_lhs => rw [base01_add m x]
    rw [shift_nsmul m hf3, shift_nsmul m hf2]
  -- the frustrated plaquette of the plane `(0, 0)`
  obtain ⟨x₀, hx₀2, hx₀3, hx₀⟩ := exists_frust_plane m σ 0 0
  have hfx₀ : f x₀ = 1 := by
    have h : tw m (x₀, p01) + bL m (x₀, p01) σ = 1 := by simpa [hfr, frust] using hx₀
    exact h
  have hbx₀ : base01 m x₀ = x₀ := by
    funext i; fin_cases i <;> simp [base01, hx₀2, hx₀3]
  have key : ∀ x, f x = 1 ↔ (x 0 = x₀ 0 ∧ x 1 = x₀ 1) := by
    intro x
    constructor
    · intro hx
      have hb : f (base01 m x) = 1 := by rw [← hbase]; exact hx
      have hmem : (base01 m x, p01) ∈ fr01 := by
        refine mem_filter.2 ⟨?_, rfl⟩
        simp only [hfr, frust, mem_filter, mem_univ, true_and]
        exact hb
      have hmem₀ : (x₀, p01) ∈ fr01 := mem_filter.2 ⟨hx₀, rfl⟩
      have heq := hinj hmem hmem₀ (by simp [hπ, base01, hx₀2, hx₀3])
      have hx' : base01 m x = x₀ := congrArg Prod.fst heq
      refine ⟨?_, ?_⟩
      · rw [← hx']; simp [base01]
      · rw [← hx']; simp [base01]
    · rintro ⟨h0, h1⟩
      have : base01 m x = x₀ := by
        funext i; fin_cases i <;> simp [base01, h0, h1, hx₀2, hx₀3]
      rw [hbase, this, hfx₀]
  refine ⟨x₀ 0, x₀ 1, fun P => ?_⟩
  obtain ⟨x, p⟩ := P
  by_cases hp : p = p01
  · subst hp
    simp only [sheetField, if_true]
    have hbl : bL m (x, p01) σ = plaq m x 0 1 σ := rfl
    rw [hbl]
    have hfx : plaq m x 0 1 σ = tw m (x, p01) + f x := by
      simp only [hf]
      have : ∀ a b : ZMod 2, b = a + (a + b) := by decide
      exact this _ _
    rw [hfx]
    congr 1
    by_cases hc : x 0 = x₀ 0 ∧ x 1 = x₀ 1
    · rw [if_pos hc]; exact (key x).2 hc
    · rw [if_neg hc]; exact (zmod2_cases _).resolve_right fun h => hc ((key x).1 h)
  · simp only [sheetField, if_neg hp]
    exact hoff (x, p) hp

theorem mem_flat_sub {σ σ₀ : Link m → ZMod 2} (h : ∀ P, bL m P σ = bL m P σ₀) : σ - σ₀ ∈ flat m := by
  simp [flat, map_sub, h]

/-- **At most `m₀ m₁` sheets of flat configurations reach the least frustration.** -/
theorem card_minimal_le :
    (univ.filter fun σ : Link m → ZMod 2 => en m (tw m) σ ≤ m 2 * m 3).card ≤ m 0 * m 1 * (flat m).card := by
  set A := univ.filter fun σ : Link m → ZMod 2 => en m (tw m) σ ≤ m 2 * m 3
  set Ψ : (Link m → ZMod 2) → (Plaq m → ZMod 2) := fun σ P => bL m P σ
  have h1 : A.card ≤ (flat m).card * (A.image Ψ).card := by
    refine card_le_mul_card_image A _ fun a ha => ?_
    obtain ⟨σ₀, hσ₀, rfl⟩ := mem_image.1 ha
    refine card_le_card_of_injOn (fun σ => σ - σ₀) (fun σ hσ => ?_) (fun σ _ τ _ h => ?_)
    · have hσ' := (mem_filter.1 hσ).2
      exact mem_flat_sub m fun P => congrFun hσ' P
    · simpa using h
  have h2 : A.image Ψ ⊆ (univ : Finset (ZMod (m 0) × ZMod (m 1))).image fun uv => sheetField m uv.1 uv.2 := by
    intro a ha
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 ha
    obtain ⟨u, v, huv⟩ := minimal_is_sheet m σ (mem_filter.1 hσ).2
    exact mem_image.2 ⟨(u, v), mem_univ _, funext fun P => (huv P).symm⟩
  have h3 := (card_le_card h2).trans card_image_le
  have hc : (univ : Finset (ZMod (m 0) × ZMod (m 1))).card = m 0 * m 1 := by simp [ZMod.card]
  calc A.card ≤ (flat m).card * (A.image Ψ).card := h1
    _ ≤ (flat m).card * (m 0 * m 1) := Nat.mul_le_mul_left _ (hc ▸ h3)
    _ = m 0 * m 1 * (flat m).card := by ring

/-! ## The partition functions in the variable `q` at weak coupling -/

/-- `W s q = Σ_σ q^{(frustrated plaquettes)}`: with a weight `w` on `ℤ/2` the partition function is
`w(0)^{#plaquettes} · W s (w(1)/w(0))` (`zb_eq`). -/
def W (s : Plaq m → ZMod 2) (q : ℝ) : ℝ := ∑ σ : Link m → ZMod 2, q ^ en m s σ

theorem zero_mem_flat : (0 : Link m → ZMod 2) ∈ flat m := by simp [flat]

theorem one_le_card_flat : 1 ≤ (flat m).card := card_pos.2 ⟨0, zero_mem_flat m⟩

theorem en_zero_of_flat {σ : Link m → ZMod 2} (h : σ ∈ flat m) : en m 0 σ = 0 := by
  have h' := (mem_filter.1 h).2
  simp [en, frust, h']

theorem one_le_en_zero {σ : Link m → ZMod 2} (h : σ ∉ flat m) : 1 ≤ en m 0 σ := by
  simp only [flat, mem_filter, mem_univ, true_and, not_forall] at h
  obtain ⟨P, hP⟩ := h
  have hP1 : bL m P σ = 1 := (zmod2_cases _).resolve_left hP
  exact card_pos.2 ⟨P, by simp [frust, hP1]⟩

theorem en_tw_le_of_flat {σ : Link m → ZMod 2} (h : σ ∈ flat m) : en m (tw m) σ ≤ m 2 * m 3 := by
  have h' := (mem_filter.1 h).2
  have hfr : frust m (tw m) σ = univ.filter (fun P => tw m P = 1) := by
    ext P; simp [frust, h' P]
  rw [en, hfr]
  have htw : ∀ P : Plaq m, tw m P = 1 → P.2 = p01 ∧ P.1 0 = 0 ∧ P.1 1 = 0 := by
    intro P hP
    by_contra hc
    simp only [tw, if_neg hc] at hP
    exact absurd hP (by decide)
  calc _ ≤ (univ : Finset (ZMod (m 2) × ZMod (m 3))).card := by
        refine card_le_card_of_injOn (fun P => (P.1 2, P.1 3)) (fun _ _ => mem_univ _) ?_
        rintro ⟨x, p⟩ hx ⟨y, r⟩ hy hxy
        have hx' := htw _ (mem_filter.1 hx).2
        have hy' := htw _ (mem_filter.1 hy).2
        simp only [Prod.mk.injEq] at hxy hx' hy'
        refine Prod.ext ?_ (hx'.1.trans hy'.1.symm)
        funext i
        fin_cases i
        · exact hx'.2.1.trans hy'.2.1.symm
        · exact hx'.2.2.trans hy'.2.2.symm
        · exact hxy.1
        · exact hxy.2
    _ = m 2 * m 3 := by simp [ZMod.card]

theorem W_zero_ge {q : ℝ} (hq : 0 ≤ q) : ((flat m).card : ℝ) ≤ W m 0 q := by
  unfold W
  calc ((flat m).card : ℝ) = ∑ σ ∈ flat m, q ^ en m 0 σ := by
        rw [card_eq_sum_ones, Nat.cast_sum]
        exact sum_congr rfl fun σ hσ => by rw [en_zero_of_flat m hσ, pow_zero, Nat.cast_one]
    _ ≤ ∑ σ, q ^ en m 0 σ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => pow_nonneg hq _

theorem W_zero_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    W m 0 q ≤ (flat m).card + (Fintype.card (Link m → ZMod 2) : ℝ) * q := by
  unfold W
  rw [← sum_filter_add_sum_filter_not univ (fun σ => σ ∈ flat m)]
  have hfl : univ.filter (fun σ => σ ∈ flat m) = flat m := by ext; simp
  have e1 : ∑ σ ∈ univ.filter (fun σ => σ ∈ flat m), q ^ en m 0 σ = (flat m).card := by
    rw [hfl, card_eq_sum_ones, Nat.cast_sum]
    exact sum_congr rfl fun σ hσ => by rw [en_zero_of_flat m hσ, pow_zero, Nat.cast_one]
  have e2 : ∑ σ ∈ univ.filter (fun σ => σ ∉ flat m), q ^ en m 0 σ ≤
      (Fintype.card (Link m → ZMod 2) : ℝ) * q := by
    calc _ ≤ ∑ σ ∈ univ.filter (fun σ => σ ∉ flat m), q := sum_le_sum fun σ hσ =>
            pow_le_of_le_one hq0 hq1 (by have := one_le_en_zero m (mem_filter.1 hσ).2; omega)
      _ ≤ ∑ _σ : Link m → ZMod 2, q := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => hq0
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  linarith

theorem W_tw_ge {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : ((flat m).card : ℝ) * q ^ (m 2 * m 3) ≤ W m (tw m) q := by
  unfold W
  calc ((flat m).card : ℝ) * q ^ (m 2 * m 3) = ∑ _σ ∈ flat m, q ^ (m 2 * m 3) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ σ ∈ flat m, q ^ en m (tw m) σ :=
        sum_le_sum fun σ hσ => pow_le_pow_of_le_one hq0 hq1 (en_tw_le_of_flat m hσ)
    _ ≤ ∑ σ, q ^ en m (tw m) σ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => pow_nonneg hq0 _

theorem W_tw_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    W m (tw m) q ≤ ((m 0 * m 1 * (flat m).card : ℕ) : ℝ) * q ^ (m 2 * m 3) +
      (Fintype.card (Link m → ZMod 2) : ℝ) * q ^ (m 2 * m 3 + 1) := by
  unfold W
  rw [← sum_filter_add_sum_filter_not univ (fun σ => en m (tw m) σ ≤ m 2 * m 3)]
  have e1 : ∑ σ ∈ univ.filter (fun σ => en m (tw m) σ ≤ m 2 * m 3), q ^ en m (tw m) σ ≤
      ((m 0 * m 1 * (flat m).card : ℕ) : ℝ) * q ^ (m 2 * m 3) := by
    calc _ ≤ ∑ _σ ∈ univ.filter (fun σ => en m (tw m) σ ≤ m 2 * m 3), q ^ (m 2 * m 3) :=
          sum_le_sum fun σ _ => pow_le_pow_of_le_one hq0 hq1 (card_le_en m σ)
      _ = ((univ.filter (fun σ => en m (tw m) σ ≤ m 2 * m 3)).card : ℝ) * q ^ (m 2 * m 3) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_minimal_le m) (pow_nonneg hq0 _)
  have e2 : ∑ σ ∈ univ.filter (fun σ => ¬ en m (tw m) σ ≤ m 2 * m 3), q ^ en m (tw m) σ ≤
      (Fintype.card (Link m → ZMod 2) : ℝ) * q ^ (m 2 * m 3 + 1) := by
    calc _ ≤ ∑ _σ ∈ univ.filter (fun σ => ¬ en m (tw m) σ ≤ m 2 * m 3), q ^ (m 2 * m 3 + 1) :=
          sum_le_sum fun σ hσ => pow_le_pow_of_le_one hq0 hq1 (by have := (mem_filter.1 hσ).2; omega)
      _ ≤ ∑ _σ : Link m → ZMod 2, q ^ (m 2 * m 3 + 1) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => pow_nonneg hq0 _
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  linarith

/-- The partition function of the box with the weight `w` on `ℤ/2` and the centre signs `s`. -/
def zb (w : ZMod 2 → ℝ) (s : Plaq m → ZMod 2) : ℝ := ∑ σ : Link m → ZMod 2, ∏ P, w (s P + bL m P σ)

theorem zb_eq (w : ZMod 2 → ℝ) (hw : 0 < w 0) (s : Plaq m → ZMod 2) :
    zb m w s = w 0 ^ Fintype.card (Plaq m) * W m s (w 1 / w 0) := by
  unfold zb W
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  have hw' : ∀ z : ZMod 2, w z = w 0 * (w 1 / w 0) ^ (if z = 1 then 1 else 0) := by
    intro z
    rcases zmod2_cases z with rfl | rfl
    · simp
    · simp only [if_true, pow_one]; field_simp
  rw [prod_congr rfl fun P _ => hw' _, prod_mul_distrib, prod_const, card_univ, prod_pow_eq_pow_sum, sum_boole]
  simp [en, frust]

end Box

/-! ## The Migdal–Kadanoff step on the centre, and the heat inequality at weak coupling -/

/-- Wilson's weight on the centre, `w_β(z) = e^{β (−1)^z}`. -/
def wil (β : ℝ) (z : ZMod 2) : ℝ := Real.exp (β * sg z)

/-- **The Migdal–Kadanoff step on the centre**: `ω ↦ (ω⁴)^{*4}`, the fourth power of bond moving and the four-fold
convolution of the decimation, on `ℤ/2`; the step `RH.WeakCoupling.mkStep` of `SU(2)` read on its centre. -/
def mkw (w : ZMod 2 → ℝ) (z : ZMod 2) : ℝ :=
  ∑ z₁ : ZMod 2, ∑ z₂ : ZMod 2, ∑ z₃ : ZMod 2, w z₁ ^ 4 * w z₂ ^ 4 * w z₃ ^ 4 * w (z + z₁ + z₂ + z₃) ^ 4

theorem sum_z2 (f : ZMod 2 → ℝ) : ∑ z, f z = f 0 + f 1 := Fin.sum_univ_two f

/-- The low-temperature variable of the blocked weight: `G u = (1 + u²)/(1 + 6u² + u⁴)`. -/
def G (u : ℝ) : ℝ := (1 + u ^ 2) / (1 + 6 * u ^ 2 + u ^ 4)

theorem den_pos (u : ℝ) : 0 < 1 + 6 * u ^ 2 + u ^ 4 := by positivity

/-- **The step undershoots by four per coarse plaquette**: with `q = e^{−2β}` the fine weight's ratio, the blocked
weight's ratio is `4 q⁴ G(q⁴)`, and `G(q⁴) → 1`. (Equivalently `tanh β' = tanh⁴ 4β`, `β' = 4β − log 2 + o(1)`.) -/
theorem mkw_ratio (β : ℝ) :
    mkw (wil β) 1 / mkw (wil β) 0 = 4 * Real.exp (-2 * β) ^ 4 * G (Real.exp (-2 * β) ^ 4) := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  set b := Real.exp (-4 * β) with hb
  have hb0 : 0 < b := Real.exp_pos _
  have ha : Real.exp (4 * β) = b⁻¹ := by rw [hb, ← Real.exp_neg]; ring_nf
  have w0 : wil β 0 ^ 4 = b⁻¹ := by
    rw [wil, sg_zero, mul_one, ← Real.exp_nat_mul, ← ha]; norm_num
  have w1 : wil β 1 ^ 4 = b := by
    rw [wil, sg_one, ← Real.exp_nat_mul, hb]; ring_nf
  have hq : Real.exp (-2 * β) ^ 4 = b ^ 2 := by
    rw [← Real.exp_nat_mul, hb, ← Real.exp_nat_mul]; ring_nf
  have m0 : mkw (wil β) 0 = b⁻¹ ^ 4 + 6 * b⁻¹ ^ 2 * b ^ 2 + b ^ 4 := by
    simp only [mkw, sum_z2, zero_add, add_zero, h11, w0, w1]
    ring
  have m1 : mkw (wil β) 1 = 4 * b⁻¹ ^ 3 * b + 4 * b⁻¹ * b ^ 3 := by
    simp only [mkw, sum_z2, zero_add, add_zero, h11, w0, w1]
    ring
  rw [m0, m1, hq, G]
  field_simp

theorem G_nonneg (u : ℝ) : 0 ≤ G u := div_nonneg (by positivity) (den_pos u).le

theorem four_mul_G_le_one {u : ℝ} (hu : 0 ≤ u) : 4 * u * G u ≤ 1 := by
  rw [G, mul_div_assoc', div_le_one (den_pos u)]
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ (1 - u) ^ 2 by positivity) 2, sq_nonneg (1 - u), hu]

/-- The fine box `2t × 2a × 2b × 2c` of the box `t × a × b × c`. -/
def dbl (n : Fin 4 → ℕ) : Fin 4 → ℕ := fun i => 2 * n i

instance dbl_neZero (n : Fin 4 → ℕ) [h : ∀ i, NeZero (n i)] (i : Fin 4) : NeZero (dbl n i) :=
  ⟨by have := (h i).ne; unfold dbl; omega⟩

/-- **The free energy the step gives up on the centre**, without the twist (`loss`) and with the 't Hooft twist
(`twLoss`): the coarse box `n` with the blocked weight against the fine box `2n` with Wilson's weight, as
`RH.SameTable.loss` and `RH.TwistBondMove.twLoss` on `SU(2)`. -/
def lossZ2 (n : Fin 4 → ℕ) [∀ i, NeZero (n i)] (β : ℝ) : ℝ :=
  Real.log (zb n (mkw (wil β)) 0) - Real.log (zb (dbl n) (wil β) 0)

def twLossZ2 (n : Fin 4 → ℕ) [∀ i, NeZero (n i)] (β : ℝ) : ℝ :=
  Real.log (zb n (mkw (wil β)) (tw n)) - Real.log (zb (dbl n) (wil β) (tw (dbl n)))

theorem mkw_pos (w : ZMod 2 → ℝ) (hw : ∀ z, 0 < w z) (z : ZMod 2) : 0 < mkw w z := by
  unfold mkw
  refine sum_pos (fun z₁ _ => sum_pos (fun z₂ _ => sum_pos (fun z₃ _ => ?_) univ_nonempty) univ_nonempty)
    univ_nonempty
  have := hw z₁; have := hw z₂; have := hw z₃; have := hw (z + z₁ + z₂ + z₃)
  positivity

theorem W_pos (m : Fin 4 → ℕ) [∀ i, NeZero (m i)] (s : Plaq m → ZMod 2) {q : ℝ} (hq : 0 < q) : 0 < W m s q :=
  sum_pos (fun _ _ => pow_pos hq _) univ_nonempty

theorem zb_pos (m : Fin 4 → ℕ) [∀ i, NeZero (m i)] (w : ZMod 2 → ℝ) (hw : ∀ z, 0 < w z) (s : Plaq m → ZMod 2) :
    0 < zb m w s :=
  sum_pos (fun _ _ => prod_pos fun _ _ => hw _) univ_nonempty

/-- `twLoss > loss` exactly when the fine box's twisted ratio is below the coarse box's. -/
theorem loss_lt_iff (n : Fin 4 → ℕ) [∀ i, NeZero (n i)] (β : ℝ) :
    lossZ2 n β < twLossZ2 n β ↔
      W (dbl n) (tw (dbl n)) (Real.exp (-2 * β)) / W (dbl n) 0 (Real.exp (-2 * β)) <
        W n (tw n) (mkw (wil β) 1 / mkw (wil β) 0) / W n 0 (mkw (wil β) 1 / mkw (wil β) 0) := by
  have hw : ∀ z, 0 < wil β z := fun z => Real.exp_pos _
  have hmk : ∀ z, 0 < mkw (wil β) z := mkw_pos _ hw
  have hq : wil β 1 / wil β 0 = Real.exp (-2 * β) := by
    rw [wil, wil, sg_one, sg_zero, ← Real.exp_sub]; ring_nf
  have hQ : 0 < mkw (wil β) 1 / mkw (wil β) 0 := div_pos (hmk 1) (hmk 0)
  unfold lossZ2 twLossZ2
  rw [zb_eq n _ (hmk 0), zb_eq n _ (hmk 0), zb_eq (dbl n) _ (hw 0), zb_eq (dbl n) _ (hw 0), hq]
  have p1 := pow_pos (hmk 0) (Fintype.card (Plaq n))
  have p2 := pow_pos (hw 0) (Fintype.card (Plaq (dbl n)))
  have hq0 : 0 < Real.exp (-2 * β) := Real.exp_pos _
  have a1 := W_pos n (tw n) hQ
  have a2 := W_pos n 0 hQ
  have a3 := W_pos (dbl n) (tw (dbl n)) hq0
  have a4 := W_pos (dbl n) 0 hq0
  rw [Real.log_mul p1.ne' a2.ne', Real.log_mul p2.ne' a4.ne', Real.log_mul p1.ne' a1.ne',
    Real.log_mul p2.ne' a3.ne', div_lt_div_iff₀ a4 a2]
  rw [← Real.log_lt_log_iff (mul_pos a3 a2) (mul_pos a1 a4), Real.log_mul a3.ne' a2.ne',
    Real.log_mul a1.ne' a4.ne']
  constructor <;> intro h <;> linarith

/-- **The heat inequality fails for the centre at weak coupling.** On every box `t × a × b × c` with
`4ta < 4^{bc}` (every cube of side `≥ 2`), the `ℤ/2` gauge theory with Wilson's weight and its Migdal–Kadanoff step
gives up strictly more free energy with the 't Hooft twist than without, `twLoss > loss`, at every large `β`.
The fine twisted ratio is at most `(2t)(2a) q^{4bc}(1 + O(q))`: every twisted configuration frustrates a sheet of
`(2b)(2c)` plaquettes, and the least ones are the `(2t)(2a)` flat sheets (`card_le_en`, `card_minimal_le`). The coarse
one is at least `Q^{bc}(1 − O(Q))` with `Q = 4q⁴G(q⁴)` (`mkw_ratio`): the step undershoots the sheet's cost by a factor
`4` per coarse plaquette, `4^{bc}` in all, and that beats the `4ta` positions. -/
theorem heat_fails_centre (n : Fin 4 → ℕ) [∀ i, NeZero (n i)] (hn : 4 * (n 0 * n 1) < 4 ^ (n 2 * n 3)) :
    ∀ᶠ β in Filter.atTop, lossZ2 n β < twLossZ2 n β := by
  set M := n 2 * n 3 with hM
  set Cf : ℝ := (Fintype.card (Link (dbl n) → ZMod 2) : ℝ) with hCf
  set Cc : ℝ := (Fintype.card (Link n → ZMod 2) : ℝ) with hCc
  have hCc0 : 0 ≤ Cc := Nat.cast_nonneg _
  have hCf0 : 0 ≤ Cf := Nat.cast_nonneg _
  set h : ℝ → ℝ := fun q => (4 : ℝ) ^ M * G (q ^ 4) ^ M / (1 + Cc * (4 * q ^ 4 * G (q ^ 4))) - Cf * q with hh
  have hcont : ContinuousAt h 0 := by
    have hG : Continuous fun q : ℝ => G (q ^ 4) := by
      unfold G
      exact Continuous.div (by fun_prop) (by fun_prop) fun q => (den_pos _).ne'
    have hden : ∀ q : ℝ, 1 + Cc * (4 * q ^ 4 * G (q ^ 4)) ≠ 0 := fun q => by
      have := G_nonneg (q ^ 4); positivity
    exact (Continuous.sub (Continuous.div (by fun_prop) (by fun_prop) hden) (by fun_prop)).continuousAt
  have h0 : h 0 = (4 : ℝ) ^ M := by simp [hh, G]
  have hlim : Filter.Tendsto (fun β : ℝ => Real.exp (-2 * β)) Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun β : ℝ => 2 * β) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.const_mul_atTop two_pos
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).congr fun β => ?_
    simp [Function.comp, neg_mul]
  have hev : ∀ᶠ β in Filter.atTop, ((4 * (n 0 * n 1) : ℕ) : ℝ) < h (Real.exp (-2 * β)) := by
    have ht := hcont.tendsto.comp hlim
    rw [h0] at ht
    exact ht.eventually (lt_mem_nhds (by exact_mod_cast hn))
  filter_upwards [hev, Filter.eventually_gt_atTop 0] with β hβ hβ0
  rw [loss_lt_iff]
  set q := Real.exp (-2 * β) with hqdef
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := by rw [hqdef]; exact Real.exp_le_one_iff.2 (by linarith)
  rw [mkw_ratio, ← hqdef]
  set Q := 4 * q ^ 4 * G (q ^ 4) with hQdef
  have hGq := G_nonneg (q ^ 4)
  have hQ0 : 0 < Q := by
    have : 0 < G (q ^ 4) := div_pos (by positivity) (den_pos _)
    positivity
  have hQ1 : Q ≤ 1 := by rw [hQdef]; exact four_mul_G_le_one (by positivity)
  -- the fine box
  have Ff1 : (1 : ℝ) ≤ (flat (dbl n)).card := by exact_mod_cast one_le_card_flat (dbl n)
  have hd01 : dbl n 0 * dbl n 1 = 4 * (n 0 * n 1) := by simp only [dbl]; ring
  have hd23 : dbl n 2 * dbl n 3 = 4 * M := by simp only [dbl, hM]; ring
  have fine_up := W_tw_le (dbl n) hq0.le hq1
  have fine_lo := W_zero_ge (dbl n) hq0.le
  rw [hd01, hd23] at fine_up
  have Rf : W (dbl n) (tw (dbl n)) q / W (dbl n) 0 q ≤ q ^ (4 * M) * (((4 * (n 0 * n 1) : ℕ) : ℝ) + Cf * q) := by
    rw [div_le_iff₀ (W_pos (dbl n) 0 hq0)]
    refine fine_up.trans ?_
    push_cast at fine_lo ⊢
    have hp : 0 ≤ q ^ (4 * M) := pow_nonneg hq0.le _
    have e : q ^ (4 * M + 1) = q ^ (4 * M) * q := pow_succ _ _
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left fine_lo (mul_nonneg hp (show (0 : ℝ) ≤ 4 * (n 0 * n 1) by positivity)),
      mul_le_mul_of_nonneg_left (le_trans Ff1 fine_lo) (mul_nonneg (mul_nonneg hp hCf0) hq0.le),
      mul_nonneg (mul_nonneg hp hCf0) hq0.le]
  -- the coarse box
  have Fc1 : (1 : ℝ) ≤ (flat n).card := by exact_mod_cast one_le_card_flat n
  have coarse_lo := W_tw_ge n hQ0.le hQ1
  have coarse_up := W_zero_le n hQ0.le hQ1
  have Rc : Q ^ M / (1 + Cc * Q) ≤ W n (tw n) Q / W n 0 Q := by
    rw [div_le_div_iff₀ (by positivity) (W_pos n 0 hQ0)]
    have hQM : 0 ≤ Q ^ M := pow_nonneg hQ0.le _
    calc Q ^ M * W n 0 Q ≤ Q ^ M * ((flat n).card + Cc * Q) := mul_le_mul_of_nonneg_left coarse_up hQM
      _ ≤ (flat n).card * Q ^ M * (1 + Cc * Q) := by
          nlinarith [mul_nonneg (mul_nonneg hQM hCc0) hQ0.le]
      _ ≤ W n (tw n) Q * (1 + Cc * Q) := mul_le_mul_of_nonneg_right coarse_lo (by positivity)
  -- the comparison
  have hQM : Q ^ M = 4 ^ M * q ^ (4 * M) * G (q ^ 4) ^ M := by
    rw [hQdef, mul_pow, mul_pow, ← pow_mul]
  have key : q ^ (4 * M) * (((4 * (n 0 * n 1) : ℕ) : ℝ) + Cf * q) < Q ^ M / (1 + Cc * Q) := by
    have hpos : 0 < q ^ (4 * M) := pow_pos hq0 _
    have h1 : ((4 * (n 0 * n 1) : ℕ) : ℝ) + Cf * q < 4 ^ M * G (q ^ 4) ^ M / (1 + Cc * Q) := by
      simp only [hh] at hβ; rw [← hQdef] at hβ; linarith
    calc q ^ (4 * M) * (((4 * (n 0 * n 1) : ℕ) : ℝ) + Cf * q)
        < q ^ (4 * M) * (4 ^ M * G (q ^ 4) ^ M / (1 + Cc * Q)) := mul_lt_mul_of_pos_left h1 hpos
      _ = Q ^ M / (1 + Cc * Q) := by rw [hQM]; ring
  linarith

end RH.CentreHeat
