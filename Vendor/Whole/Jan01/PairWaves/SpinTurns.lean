import Vendor.Whole.Jan01.PairWaves.FallingTop
import Vendor.Whole.Jan01.PairWaves.SpinNext
import Vendor.Whole.Jan01.PairWaves.OwnFieldLaw

/-!
# How fast the field of slow bodies turns the spin of one that falls in it

Tom, 2027-01-02: "Derive it". `SpinCarried.lean` has that the spin of a falling body changes only along its path, in any coordinates. Here that is read by one with the body whose axes are lined up with those far away.

* `Rules G U ψ V p`: metrics with the rulers and the clock of `slowMetric` up to what this order does not see; with `Follows` (`OwnFieldLaw.lean`) for their changes. They need not be `slowMetric` itself. `level_time`: a vector at right angles to a slow path is one of space, with `ε v·b` in time.
* `arrow`: the three numbers that one with the body reads of a vector, `b + ε² (U b − ½ (v·b) v)`. **`arrow_length`**: the metric's product of two vectors at right angles to the path is that of their arrows, up to less than `ε²`. So they are read along axes at right angles.
* `spin_parts`: what the two equations of a carried spin say at one place.
* **`spin_turns`**: the arrow of the spin turns at the rate `ε² Ω`, `Ω = 3/2 v × ∇U + 2 ∇ × V − ½ v × (a − ∇U)`, for a body with the velocity `v` and the acceleration `a`. The next term `ψ` of the clock's rate has no part in it.

**What it teaches.** A gyroscope turns against the far stars by three parts: `3/2 v × ∇U` from the bending of space and the slowing of clocks along the way, the curl of the drag, and a part that is there only if the body does not fall freely. No law for a gyroscope is put in: the spin is a flux outside the body (`spin_flux`), and that it is carried comes from the vacuum equations (`spin_kept`).

**Put in.** What `Spins` has: the body's own field to the first order and no shape. That the paths of the family have one place and one velocity at the time `t`, and that their accelerations have a limit.
**What it is not.** That there are such bodies in a field that is not flat: none is built here, as in `SpinAtRest.lean`. The axes of `arrow` are one choice; any other that depends on the place and the velocity alone should give the same turning over a closed path, which is not proved here.
**Triviality check.** The three parts are those of de Sitter (1916), of Lense and Thirring (1918) and of Thomas (1927), and are in Schiff (1960). New in the tree is that they are a limit drawn from Einstein's equations outside the body.
**Checked before.** The turning of a vector in the metric of a mass that moves and spins, by differences at 50 digits, agrees with the rate up to an error that is a quarter at half of `ε`, in every direction. Not in the proof.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology Set RH.ColeyProblems RH.GravityLaw RH.GravityLaw.Linearised RH.GravityLaw.Calculus
open scoped Matrix

/-! ## 1. The rulers and the clock -/

/-- **The metrics `G` have at the place the rulers and the clock of `slowMetric`**, up to what the first order beyond Newton does not see. -/
def Rules (G : ℝ → MetricField 4) (U ψ : Coord 4 → ℝ) (V : Fin 4 → Coord 4 → ℝ) (p : Coord 4) : Prop :=
  ∀ a b, Tendsto (fun ε => (G ε (spotAt p ε) a b - slowMetric U ψ V ε (spotAt p ε) a b) * wt ε a * wt ε b / ε ^ 2) (𝓝[≠] 0) (𝓝 0)

theorem rules_self (U ψ : Coord 4 → ℝ) (V : Fin 4 → Coord 4 → ℝ) (p : Coord 4) : Rules (slowMetric U ψ V) U ψ V p := fun a b => by simp

theorem slow_entry (U ψ : Coord 4 → ℝ) (V : Fin 4 → Coord 4 → ℝ) (p : Coord 4) {ε : ℝ} (hε : ε ≠ 0) (a b : Fin 4) : slowMetric U ψ V ε (spotAt p ε) a b = eta 4 a b + ε ^ 2 * entry U ψ V ε a b p := by
  simp only [slowMetric, perturb, slowField, clock_spot p hε, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]

/-- The product of two vectors, written out. -/
theorem pair_four (g : MetricField 4) (p A B : Coord 4) : pair g p A B = A 0 * (∑ j, g p 0 j * B j) + A 1 * (∑ j, g p 1 j * B j) + A 2 * (∑ j, g p 2 j * B j) + A 3 * (∑ j, g p 3 j * B j) := by
  simp only [pair, dotProduct, Matrix.mulVec, Fin.sum_univ_four (f := fun i => A i * _)]

section rules
variable {U ψ : Coord 4 → ℝ} {V : Fin 4 → Coord 4 → ℝ} {p : Coord 4} {G : ℝ → MetricField 4}

theorem ne0 : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ≠ 0 := self_mem_nhdsWithin
theorem to0 : Tendsto (fun ε : ℝ => ε) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
theorem sq0 : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[≠] 0) (𝓝 0) := by simpa using to0.pow 2

/-- The rulers: `1 + 2ε²U` in every direction, up to less than `ε²`. -/
theorem rules_space (h : Rules G U ψ V p) {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) : Tendsto (fun ε => (G ε (spotAt p ε) i j - if i = j then 1 + 2 * ε ^ 2 * U p else 0) / ε ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  refine (h i j).congr' (ne0.mono fun ε hε => ?_)
  rw [slow_entry U ψ V p hε, wt, wt, if_neg hi, if_neg hj, mul_one, mul_one]
  congr 2
  simp only [eta, Matrix.diagonal_apply, entry, partA, partB, partC, hi, hj, if_false]
  split_ifs <;> ring

theorem rules_one (h : Rules G U ψ V p) {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) : Tendsto (fun ε => G ε (spotAt p ε) i j) (𝓝[≠] 0) (𝓝 (if i = j then 1 else 0)) := by
  have t := (sq0.mul (rules_space h hi hj)).add ((sq0.const_mul (2 * U p)).const_add 1 |>.mul_const (if i = j then (1 : ℝ) else 0))
  refine (t.congr' (ne0.mono fun ε hε => ?_)).trans (le_of_eq (by simp))
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 hε)]; split_ifs <;> ring

/-- The drag of the rulers is less than `ε`. -/
theorem rules_mixed (h : Rules G U ψ V p) {i : Fin 4} (hi : i ≠ 0) : Tendsto (fun ε => G ε (spotAt p ε) i 0 / ε) (𝓝[≠] 0) (𝓝 0) ∧ Tendsto (fun ε => G ε (spotAt p ε) 0 i / ε) (𝓝[≠] 0) (𝓝 0) := by
  constructor
  · have t := (h i 0).add (sq0.const_mul (-4 * V i p))
    refine (t.congr' (ne0.mono fun ε hε => ?_)).trans (le_of_eq (by simp))
    rw [slow_entry U ψ V p hε, wt, wt, if_neg hi, if_pos rfl]
    simp only [eta, Matrix.diagonal_apply, entry, partA, partB, partC, hi, if_false, if_true]; field_simp; ring
  · have t := (h 0 i).add (sq0.const_mul (-4 * V i p))
    refine (t.congr' (ne0.mono fun ε hε => ?_)).trans (le_of_eq (by simp))
    rw [slow_entry U ψ V p hε, wt, wt, if_neg hi, if_pos rfl]
    simp only [eta, Matrix.diagonal_apply, entry, partA, partB, partC, hi, hi.symm, if_false, if_true]; field_simp; ring

theorem rules_time (h : Rules G U ψ V p) : Tendsto (fun ε => G ε (spotAt p ε) 0 0) (𝓝[≠] 0) (𝓝 (-1)) := by
  have t := ((h 0 0).add (sq0.mul (((sq0.mul_const (2 * ψ p - 2 * U p ^ 2)).const_add (2 * U p))))).const_add (-1)
  refine (t.congr' (ne0.mono fun ε hε => ?_)).trans (le_of_eq (by simp))
  rw [slow_entry U ψ V p hε, wt, if_pos rfl]
  simp only [eta, Matrix.diagonal_apply, entry, partA, partB, partC, if_true]; field_simp; ring

/-- The velocity with its index down: `−1` in time and `ε v` in space. -/
theorem rules_speed (h : Rules G U ψ V p) (v : Fin 4 → ℝ) : Tendsto (fun ε => ∑ j, G ε (spotAt p ε) 0 j * dirS ε v j) (𝓝[≠] 0) (𝓝 (-1)) ∧ ∀ i, i ≠ 0 → Tendsto (fun ε => (∑ j, G ε (spotAt p ε) i j * dirS ε v j) / ε) (𝓝[≠] 0) (𝓝 (v i)) := by
  constructor
  · have m := fun i (hi : i ≠ 0) => ((rules_mixed h hi).2.mul sq0).mul_const (v i)
    have t := (((rules_time h).add (m 1 (by decide))).add (m 2 (by decide))).add (m 3 (by decide))
    refine (t.congr' (ne0.mono fun ε hε => ?_)).trans (le_of_eq (by simp))
    simp [Fin.sum_univ_four, dirS]; field_simp
  · intro i hi
    have s := fun j (hj : j ≠ 0) => (rules_one h hi hj).mul_const (v j)
    have t := (((rules_mixed h hi).1.add (s 1 (by decide))).add (s 2 (by decide))).add (s 3 (by decide))
    refine (t.congr' (ne0.mono fun ε hε => ?_)).trans (le_of_eq ?_)
    · simp [Fin.sum_univ_four, dirS]; field_simp
    · congr 1
      fin_cases i
      · exact absurd rfl hi
      all_goals simp

/-- **A vector at right angles to a slow path is one of space**, and its part in time is `ε v·b`. -/
theorem level_time (h : Rules G U ψ V p) (v : Fin 4 → ℝ) {B : ℝ → Coord 4} {σ : Fin 4 → ℝ} (hB : ∀ j, j ≠ 0 → Tendsto (fun ε => B ε j) (𝓝[≠] 0) (𝓝 (σ j))) (o : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), pair (G ε) (spotAt p ε) (B ε) (dirS ε v) = 0) :
    Tendsto (fun ε => B ε 0 / ε) (𝓝[≠] 0) (𝓝 (dot4 v σ)) := by
  obtain ⟨w0, w⟩ := rules_speed h v
  have s := fun j (hj : j ≠ 0) => (hB j hj).mul (w j hj)
  have t := ((((s 1 (by decide)).add (s 2 (by decide))).add (s 3 (by decide))).neg).div w0 (by norm_num)
  refine (t.congr' ?_).trans (le_of_eq (by congr 1; rw [dot4]; ring))
  filter_upwards [ne0, o, w0.eventually_ne (by norm_num : (-1 : ℝ) ≠ 0)] with ε hε ho hw
  rw [pair_four] at ho
  change -(B ε 1 * ((∑ j, G ε (spotAt p ε) 1 j * dirS ε v j) / ε) + B ε 2 * ((∑ j, G ε (spotAt p ε) 2 j * dirS ε v j) / ε) + B ε 3 * ((∑ j, G ε (spotAt p ε) 3 j * dirS ε v j) / ε)) / (∑ j, G ε (spotAt p ε) 0 j * dirS ε v j) = B ε 0 / ε
  generalize ∑ j, G ε (spotAt p ε) 0 j * dirS ε v j = g0 at *
  rw [div_eq_div_iff hw hε]; field_simp; linear_combination (-1 : ℝ) * ho
end rules

/-! ## 2. The arrow of the spin -/

/-- **The spin as one with the body reads it**: along three axes at right angles to each other and to the path, that are lined up with those far away. `b` is the vector, `u` the potential there and `v` the velocity. -/
def arrow (ε u : ℝ) (v : Coord 3) (b : Coord 4) (i : Fin 3) : ℝ := b i.succ + ε ^ 2 * (u * b i.succ - 1 / 2 * (v 0 * b 1 + v 1 * b 2 + v 2 * b 3) * v i)

/-- **It keeps lengths and angles**: the product of two vectors at right angles to the path, by the metric, is that of their arrows, up to less than `ε²`. -/
theorem arrow_length {U ψ : Coord 4 → ℝ} {V : Fin 4 → Coord 4 → ℝ} {p : Coord 4} {G : ℝ → MetricField 4} (h : Rules G U ψ V p) (v : Coord 3) {B C : ℝ → Coord 4} {σ τ : Coord 3}
    (hB : ∀ j : Fin 3, Tendsto (fun ε => B ε j.succ) (𝓝[≠] 0) (𝓝 (σ j))) (hC : ∀ j : Fin 3, Tendsto (fun ε => C ε j.succ) (𝓝[≠] 0) (𝓝 (τ j)))
    (oB : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), pair (G ε) (spotAt p ε) (B ε) (dirS ε (at' 1 v)) = 0) (oC : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), pair (G ε) (spotAt p ε) (C ε) (dirS ε (at' 1 v)) = 0) :
    Tendsto (fun ε => (pair (G ε) (spotAt p ε) (B ε) (C ε) - ∑ i, arrow ε (U p) v (B ε) i * arrow ε (U p) v (C ε) i) / ε ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have four : ∀ {B : ℝ → Coord 4} {σ : Coord 3}, (∀ j : Fin 3, Tendsto (fun ε => B ε j.succ) (𝓝[≠] 0) (𝓝 (σ j))) → ∀ j : Fin 4, j ≠ 0 → Tendsto (fun ε => B ε j) (𝓝[≠] 0) (𝓝 (at' 0 σ j)) := fun {B σ} hB j hj => by
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
    have := hB k; fin_cases k <;> exact this
  have b0 := level_time h (at' 1 v) (four hB) oB
  have c0 := level_time h (at' 1 v) (four hC) oC
  have b1 := hB 0; have b2 := hB 1; have b3 := hB 2; have c1 := hC 0; have c2 := hC 1; have c3 := hC 2
  have sp := fun {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) => rules_space h hi hj
  have mx := fun {i : Fin 4} (hi : i ≠ 0) => rules_mixed h hi
  have n1 : (1 : Fin 4) ≠ 0 := by decide
  have n2 : (2 : Fin 4) ≠ 0 := by decide
  have n3 : (3 : Fin 4) ≠ 0 := by decide
  -- what the rulers add beyond `1 + 2ε²U`
  have e1 := (((b1.mul c1).mul (sp n1 n1)).add ((b1.mul c2).mul (sp n1 n2))).add ((b1.mul c3).mul (sp n1 n3))
  have e2 := (((b2.mul c1).mul (sp n2 n1)).add ((b2.mul c2).mul (sp n2 n2))).add ((b2.mul c3).mul (sp n2 n3))
  have e3 := (((b3.mul c1).mul (sp n3 n1)).add ((b3.mul c2).mul (sp n3 n2))).add ((b3.mul c3).mul (sp n3 n3))
  have f0 := (b0.mul c0).mul (rules_time h)
  have f1 := (b0.mul (((c1.mul (mx n1).2).add (c2.mul (mx n2).2)).add (c3.mul (mx n3).2))).add (c0.mul (((b1.mul (mx n1).1).add (b2.mul (mx n2).1)).add (b3.mul (mx n3).1)))
  -- and the arrows
  have vB := ((b1.const_mul (v 0)).add (b2.const_mul (v 1))).add (b3.const_mul (v 2))
  have vC := ((c1.const_mul (v 0)).add (c2.const_mul (v 1))).add (c3.const_mul (v 2))
  have sh : ∀ {f w : ℝ → ℝ} {l m : ℝ} (i : Fin 3), Tendsto f (𝓝[≠] 0) (𝓝 l) → Tendsto w (𝓝[≠] 0) (𝓝 m) → Tendsto (fun ε => U p * f ε - 1 / 2 * w ε * v i) (𝓝[≠] 0) (𝓝 (U p * l - 1 / 2 * m * v i)) := fun i hf hw => (hf.const_mul _).sub ((hw.const_mul _).mul_const _)
  have q := sq0.mul ((((sh 0 b1 vB).mul (sh 0 c1 vC)).add ((sh 1 b2 vB).mul (sh 1 c2 vC))).add ((sh 2 b3 vB).mul (sh 2 c3 vC)))
  have main := ((((e1.add e2).add e3).add f0).add f1).add ((vB.mul vC).sub q)
  refine (main.congr' (ne0.mono fun ε hε => ?_)).trans (le_of_eq ?_)
  · rw [pair_four]
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, arrow]
    simp only [show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl, Fin.reduceEq, if_true, if_false]
    field_simp; ring
  · congr 1; simp [dot4, at']

/-! ## 3. Along the path -/

section path
variable {ε t : ℝ} {X X' : ℝ → E3} {b : E3}

/-- The path by the clock of slow bodies: its velocity, and how that changes. -/
theorem slow_going (hε : ε ≠ 0) (dX : ∀ s, HasDerivAt X (X' s) s) (ddX : HasDerivAt X' b t) :
    (∀ s, going (slowPath ε fun s => at' s (X s)) s = dirS ε (at' 1 (X' (ε * s)))) ∧ DifferentiableAt ℝ (going (slowPath ε fun s => at' s (X s))) (t / ε) ∧
      ∀ (g : MetricField 4) k, carry g (slowPath ε fun s => at' s (X s)) (going (slowPath ε fun s => at' s (X s))) (t / ε) k =
        (if k = 0 then 0 else ε ^ 2 * at' 0 b k) + ∑ i, ∑ j, christoffel g k i j (spotAt (at' t (X t)) ε) * dirS ε (at' 1 (X' t)) i * dirS ε (at' 1 (X' t)) j := by
  have es : ε * (t / ε) = t := by field_simp
  have sp : slowPath ε (fun s => at' s (X s)) (t / ε) = spotAt (at' t (X t)) ε := by
    funext k; simp only [slowPath, spotAt, es]; rfl
  have l : ∀ u : ℝ, HasDerivAt (fun u : ℝ => ε * u) ε u := fun u => by simpa using (hasDerivAt_id u).const_mul ε
  have dx : ∀ s (k : Fin 4), HasDerivAt (fun s => at' s (X s) k) (at' 1 (X' s) k) s := fun s k => by
    fin_cases k
    · exact hasDerivAt_id' s
    · exact e3_d (dX s) 0
    · exact e3_d (dX s) 1
    · exact e3_d (dX s) 2
  have dv : ∀ k : Fin 4, HasDerivAt (fun s => at' 1 (X' s) k) (at' 0 b k) (ε * (t / ε)) := fun k => by
    rw [es]
    fin_cases k
    · exact hasDerivAt_const _ _
    · exact e3_d ddX 0
    · exact e3_d ddX 1
    · exact e3_d ddX 2
  have d : ∀ k u, HasDerivAt (fun u => slowPath ε (fun s => at' s (X s)) u k) (dirS ε (at' 1 (X' (ε * u))) k) u := fun k u => by
    by_cases hk : k = 0
    · subst hk; simpa [slowPath, dirS] using hasDerivAt_id' u
    · have := HasDerivAt.comp u (dx (ε * u) k) (l u)
      simp only [slowPath, dirS, if_neg hk]; exact this.congr_deriv (by ring)
  have g1 : ∀ s, going (slowPath ε fun s => at' s (X s)) s = dirS ε (at' 1 (X' (ε * s))) := fun s => funext fun k => (d k s).deriv
  have dd : ∀ k, HasDerivAt (fun u => going (slowPath ε fun s => at' s (X s)) u k) (if k = 0 then 0 else ε ^ 2 * at' 0 b k) (t / ε) := fun k => by
    simp only [g1]
    by_cases hk : k = 0
    · subst hk; simp only [dirS, if_true]; exact hasDerivAt_const _ _
    · simp only [dirS, if_neg hk]
      exact ((HasDerivAt.comp (t / ε) (dv k) (l (t / ε))).const_mul ε).congr_deriv (by ring)
  refine ⟨g1, differentiableAt_pi.2 fun k => (dd k).differentiableAt, fun g k => ?_⟩
  have g2 := g1 (t / ε); rw [es] at g2
  have g3 : ∀ i, deriv (fun v => slowPath ε (fun s => at' s (X s)) v i) (t / ε) = dirS ε (at' 1 (X' t)) i := fun i => congrFun g2 i
  simp only [carry, (dd k).deriv, sp, g3, g2]

/-- And how a vector changes along it. -/
theorem slow_carry (hε : ε ≠ 0) (dX : ∀ s, HasDerivAt X (X' s) s) {B : ℝ → Coord 4} (hB : DifferentiableAt ℝ B t) (g : MetricField 4) (k : Fin 4) :
    carry g (slowPath ε fun s => at' s (X s)) (fun s => B (ε * s)) (t / ε) k = ε * deriv (fun s => B s k) t + ∑ i, ∑ j, christoffel g k i j (spotAt (at' t (X t)) ε) * dirS ε (at' 1 (X' t)) i * B t j := by
  have es : ε * (t / ε) = t := by field_simp
  have sp : slowPath ε (fun s => at' s (X s)) (t / ε) = spotAt (at' t (X t)) ε := by
    funext k; simp only [slowPath, spotAt, es]; rfl
  have l : HasDerivAt (fun u : ℝ => ε * u) ε (t / ε) := by simpa using (hasDerivAt_id (t / ε)).const_mul ε
  have dx : ∀ (k : Fin 4), HasDerivAt (fun s => at' s (X s) k) (at' 1 (X' t) k) (ε * (t / ε)) := fun k => by
    rw [es]
    fin_cases k
    · exact hasDerivAt_id' t
    · exact e3_d (dX t) 0
    · exact e3_d (dX t) 1
    · exact e3_d (dX t) 2
  have d : ∀ k, deriv (fun u => slowPath ε (fun s => at' s (X s)) u k) (t / ε) = dirS ε (at' 1 (X' t)) k := fun k => by
    by_cases hk : k = 0
    · subst hk; simpa [slowPath, dirS] using (hasDerivAt_id' (t / ε)).deriv
    · have := HasDerivAt.comp (t / ε) (dx k) l
      simp only [slowPath, dirS, if_neg hk]; exact this.deriv.trans (by ring)
  have db : deriv (fun s => B (ε * s) k) (t / ε) = ε * deriv (fun s => B s k) t := by
    have h : HasDerivAt (fun s => B s k) (deriv (fun s => B s k) t) (ε * (t / ε)) := by rw [es]; exact (differentiableAt_pi.1 hB k).hasDerivAt
    exact (HasDerivAt.comp (t / ε) h l).deriv.trans (by ring)
  simp only [carry, db, sp, d, es]
end path

/-- What the two equations of a carried spin say at one place: how much it changes along the path, and how each of its parts in space changes. -/
theorem spin_parts {G : MetricField 4} {ε t : ℝ} {X X' : ℝ → E3} {b : E3} {B : ℝ → Coord 4} (hε : ε ≠ 0) (dX : ∀ s, HasDerivAt X (X' s) s) (ddX : HasDerivAt X' b t) (s : ∀ T, Spins G (slowPath ε fun s => at' s (X s)) (fun s => B (ε * s)) T) :
    DifferentiableAt ℝ B t ∧ pair G (spotAt (at' t (X t)) ε) (B t) (dirS ε (at' 1 (X' t))) = 0 ∧ ∃ c : ℝ,
      c * pair G (spotAt (at' t (X t)) ε) (dirS ε (at' 1 (X' t))) (dirS ε (at' 1 (X' t))) + pair G (spotAt (at' t (X t)) ε) (B t) (fun k => (if k = 0 then 0 else ε ^ 2 * at' 0 b k) + ∑ i, ∑ j, christoffel G k i j (spotAt (at' t (X t)) ε) * dirS ε (at' 1 (X' t)) i * dirS ε (at' 1 (X' t)) j) = 0 ∧
      ∀ i : Fin 3, ε * deriv (fun s => B s i.succ) t + ∑ a, ∑ j, christoffel G i.succ a j (spotAt (at' t (X t)) ε) * dirS ε (at' 1 (X' t)) a * B t j = c * (ε * at' 1 (X' t) i.succ) := by
  have es : ε * (t / ε) = t := by field_simp
  have sp : slowPath ε (fun s => at' s (X s)) (t / ε) = spotAt (at' t (X t)) ε := by
    funext k; simp only [slowPath, spotAt, es]; rfl
  obtain ⟨g1, g2, g3⟩ := slow_going hε dX ddX
  obtain ⟨gd, ad, ⟨c, hc⟩, perp⟩ := spin_carried (s (t / ε))
  obtain ⟨φ, W, W', h, z, S, θ, hφ, hG, h0, bb, hθ, θ0, e1, e2⟩ := s (t / ε)
  have mem : slowPath ε (fun s => at' s (X s)) (t / ε) ∈ W' := by
    rw [e1.self_of_nhds]; refine hφ.mapsTo ?_
    have w0 : worldline z 0 = 0 := by rw [worldline, bb.here]; simp [ev]
    rw [θ0, w0]; exact h0
  have bd : DifferentiableAt ℝ B t := by
    have l : DifferentiableAt ℝ (fun u : ℝ => u / ε) t := by fun_prop
    have := DifferentiableAt.comp t (g := fun s => B (ε * s)) (f := fun u : ℝ => u / ε) ad l
    refine this.congr_of_eventuallyEq (.of_forall fun u => ?_)
    show B u = B (ε * (u / ε)); congr 1; field_simp
  have g1' := g1 (t / ε); rw [es] at g1'
  have hc' : carry G (slowPath ε fun s => at' s (X s)) (fun s => B (ε * s)) (t / ε) = c • going (slowPath ε fun s => at' s (X s)) (t / ε) := hc
  refine ⟨bd, ?_, c, ?_, fun i => ?_⟩
  · have := perp
    change pair G _ (B (ε * (t / ε))) (going (slowPath ε fun s => at' s (X s)) (t / ε)) = 0 at this
    rwa [sp, g1', es] at this
  · have d := pair_d hG hφ.isOpen_target gd ad g2 mem
    have z0 : (fun u => pair G (slowPath ε (fun s => at' s (X s)) u) (B (ε * u)) (going (slowPath ε fun s => at' s (X s)) u)) = fun _ => 0 := funext fun u => (spin_carried (s u)).2.2.2
    have d0 := (d.congr_of_eventuallyEq (.of_forall fun u => (congrFun z0 u).symm)).unique (hasDerivAt_const _ _)
    rw [hc', (pair_smul _ _ _ _).2, g1', sp, es] at d0
    refine Eq.trans ?_ d0
    congr 2; funext k; exact (g3 G k).symm
  · have := congrFun hc' i.succ
    rw [slow_carry hε dX bd, g1'] at this
    rw [this]; simp only [Pi.smul_apply, smul_eq_mul, dirS, if_neg (Fin.succ_ne_zero i)]

/-! ## 4. The rate -/

/-- The product of two arrows at right angles to both. -/
def cross3 (a b : Coord 3) (i : Fin 3) : ℝ := a (i + 1) * b (i + 2) - a (i + 2) * b (i + 1)
/-- The pull `∇U`, and the curl of the drag `∇ × V`. -/
def pullU (U : Coord 4 → ℝ) (p : Coord 4) (i : Fin 3) : ℝ := coordPartial i.succ U p
def curlV (V : Fin 4 → Coord 4 → ℝ) (p : Coord 4) (i : Fin 3) : ℝ := coordPartial (i + 1).succ (V (i + 2).succ) p - coordPartial (i + 2).succ (V (i + 1).succ) p

/-- **The rate of turning**: `3/2 v × ∇U + 2 ∇ × V − ½ v × (a − ∇U)`, for a body with the velocity `v` and the acceleration `a`. -/
def turnRate (U : Coord 4 → ℝ) (V : Fin 4 → Coord 4 → ℝ) (p : Coord 4) (v a : Coord 3) (i : Fin 3) : ℝ := 3 / 2 * cross3 v (pullU U p) i + 2 * curlV V p i - 1 / 2 * cross3 v (fun j => a j - pullU U p j) i

section rate
variable {U ψ : Coord 4 → ℝ} {V : Fin 4 → Coord 4 → ℝ} {G : ℝ → MetricField 4}

/-- What `Follows` leaves out adds to nothing. -/
theorem follows_sum {p : Coord 4} (hG : Follows G U ψ V p) (i : Fin 4) {P Q : ℝ → Fin 4 → ℝ} {P₀ Q₀ : Fin 4 → ℝ} (hP : ∀ a, Tendsto (fun ε => P ε a) (𝓝[≠] 0) (𝓝 (P₀ a))) (hQ : ∀ a, Tendsto (fun ε => Q ε a) (𝓝[≠] 0) (𝓝 (Q₀ a))) :
    Tendsto (fun ε => ∑ a, ∑ b, (christoffel (G ε) i a b (spotAt p ε) - christoffel (slowMetric U ψ V ε) i a b (spotAt p ε)) * dirS ε 1 a * dirS ε 1 b / ε ^ 4 * (P ε a * Q ε b)) (𝓝[≠] 0) (𝓝 0) := by
  have := tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ fun b _ => (hG i a b).mul ((hP a).mul (hQ b))
  simpa using this

/-- **The field of slow bodies turns the spin of one that falls in it at the rate `ε² turnRate`.** For each small `ε` let a body go on the path `X ε` with the spin `B ε`, in the metric `G ε`, outside which Einstein's vacuum equations hold (`Spins`). At the time `t` the paths have one place and one velocity `v`, their accelerations go to `a` and their spins to `σ`. Then the arrow of the spin changes by `ε² Ω × σ`, `Ω = turnRate`, up to less than `ε²`. -/
theorem spin_turns {t : ℝ} {x v a : E3} {σ : Coord 3} (near : Follows G U ψ V (at' t x)) (rul : Rules G U ψ V (at' t x)) (hU : ContDiffAt ℝ 2 U (at' t x)) (hψ : ContDiffAt ℝ 2 ψ (at' t x)) (hV : ∀ a, ContDiffAt ℝ 2 (V a) (at' t x))
    {X X' : ℝ → ℝ → E3} {A : ℝ → E3} {B : ℝ → ℝ → Coord 4} (dX : ∀ ε s, HasDerivAt (X ε) (X' ε s) s) (ddX : ∀ ε, HasDerivAt (X' ε) (A ε) t) (X0 : ∀ ε, X ε t = x) (X1 : ∀ ε, X' ε t = v)
    (hA : ∀ j : Fin 3, Tendsto (fun ε => A ε j) (𝓝[≠] 0) (𝓝 (a j))) (hB : ∀ j : Fin 3, Tendsto (fun ε => B ε t j.succ) (𝓝[≠] 0) (𝓝 (σ j)))
    (sp : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ T, Spins (G ε) (slowPath ε fun s => at' s (X ε s)) (fun s => B ε (ε * s)) T) (i : Fin 3) :
    Tendsto (fun ε => deriv (fun s => arrow ε (U (at' s (X ε s))) (X' ε s) (B ε s) i) t / ε ^ 2) (𝓝[≠] 0) (𝓝 (cross3 (turnRate U V (at' t x) v a) σ i)) := by
  obtain ⟨p, hp⟩ : ∃ p, p = at' t x := ⟨_, rfl⟩
  rw [← hp] at near rul hU hψ hV ⊢
  obtain ⟨w, hw⟩ : ∃ w : Fin 4 → ℝ, w = at' 1 v := ⟨_, rfl⟩
  -- what holds for each small `ε`
  have parts : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), DifferentiableAt ℝ (B ε) t ∧ pair (G ε) (spotAt p ε) (B ε t) (dirS ε w) = 0 ∧ ∃ c : ℝ,
      c * pair (G ε) (spotAt p ε) (dirS ε w) (dirS ε w) + pair (G ε) (spotAt p ε) (B ε t) (fun k => (if k = 0 then 0 else ε ^ 2 * at' 0 (A ε) k) + ∑ i, ∑ j, christoffel (G ε) k i j (spotAt p ε) * dirS ε w i * dirS ε w j) = 0 ∧
      ∀ i : Fin 3, ε * deriv (fun s => B ε s i.succ) t + ∑ a, ∑ j, christoffel (G ε) i.succ a j (spotAt p ε) * dirS ε w a * B ε t j = c * (ε * w i.succ) := by
    filter_upwards [ne0, sp] with ε hε hs
    have k := spin_parts hε (dX ε) (ddX ε) hs
    rw [X0, X1, ← hp, ← hw] at k; exact k
  have B4 : ∀ j : Fin 4, j ≠ 0 → Tendsto (fun ε => B ε t j) (𝓝[≠] 0) (𝓝 (at' 0 σ j)) := fun j hj => by
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
    have := hB k; fin_cases k <;> exact this
  have A4 : ∀ j : Fin 4, Tendsto (fun ε => at' 0 (A ε) j) (𝓝[≠] 0) (𝓝 (at' 0 a j)) := fun j => by
    fin_cases j
    · exact tendsto_const_nhds
    · exact hA 0
    · exact hA 1
    · exact hA 2
  have β := level_time rul w B4 (parts.mono fun ε h => h.2.1)
  obtain ⟨w0, wi⟩ := rules_speed rul w
  have unit : ∀ k, Tendsto (fun _ : ℝ => dirS 1 w k) (𝓝[≠] 0) (𝓝 (dirS 1 w k)) := fun k => tendsto_const_nhds
  have dS : ∀ (ε : ℝ) a, dirS ε w a = dirS ε 1 a * dirS 1 w a := fun ε a => by unfold dirS; split_ifs <;> simp
  -- twice along the path
  have fall : ∀ k, Tendsto (fun ε => ((if k = 0 then 0 else ε ^ 2 * at' 0 (A ε) k) + ∑ i, ∑ j, christoffel (G ε) k i j (spotAt p ε) * dirS ε w i * dirS ε w j) / ε ^ 2) (𝓝[≠] 0) (𝓝 (if k = 0 then 0 else at' 0 a k - coordPartial k U p)) := fun k => by
    have t1 := symbols_fall hU hψ hV w k
    have t2 := sq0.mul (follows_sum near k unit unit)
    have t3 : Tendsto (fun ε => if k = 0 then 0 else at' 0 (A ε) k) (𝓝[≠] 0) (𝓝 (if k = 0 then 0 else at' 0 a k)) := by
      split_ifs
      · exact tendsto_const_nhds
      · exact A4 k
    refine (((t3.add t1).add t2).congr' (ne0.mono fun ε hε => ?_)).trans (le_of_eq (by congr 1; split_ifs <;> ring))
    have S : ∑ i, ∑ j, christoffel (G ε) k i j (spotAt p ε) * dirS ε w i * dirS ε w j = (∑ i, ∑ j, christoffel (slowMetric U ψ V ε) k i j (spotAt p ε) * dirS ε w i * dirS ε w j) +
        ε ^ 4 * ∑ a, ∑ b, (christoffel (G ε) k a b (spotAt p ε) - christoffel (slowMetric U ψ V ε) k a b (spotAt p ε)) * dirS ε 1 a * dirS ε 1 b / ε ^ 4 * (dirS 1 w a * dirS 1 w b) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [dS ε a, dS ε b]; field_simp; ring
    rw [S]; split_ifs <;> field_simp <;> ring
  -- once along the path and once along the spin
  have turn : ∀ i : Fin 3, Tendsto (fun ε => (∑ a, ∑ j, christoffel (G ε) i.succ a j (spotAt p ε) * dirS ε w a * B ε t j) / ε ^ 3) (𝓝[≠] 0) (𝓝 (turnS U V p w (dot4 w (at' 0 σ)) (at' 0 σ) i.succ)) := fun i => by
    have t1 := symbols_turn hU hψ hV w β B4 (Fin.succ_ne_zero i)
    have q : ∀ c : Fin 4, Tendsto (fun ε => if c = 0 then ε ^ 2 * (B ε t 0 / ε) else B ε t c) (𝓝[≠] 0) (𝓝 (if c = 0 then 0 * dot4 w (at' 0 σ) else at' 0 σ c)) := fun c => by
      split_ifs with hc
      · exact sq0.mul β
      · exact B4 c hc
    have t2 := follows_sum near i.succ unit q
    refine ((t1.add t2).congr' (ne0.mono fun ε hε => ?_)).trans (le_of_eq (by rw [add_zero]))
    have arm : ∀ c, armS ε (B ε t 0 / ε) (B ε t) c = B ε t c := fun c => by
      unfold armS; split_ifs with hc
      · rw [hc]; field_simp
      · rfl
    simp only [arm]
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have d1 : dirS ε 1 b * (if b = 0 then ε ^ 2 * (B ε t 0 / ε) else B ε t b) = ε * B ε t b := by
      unfold dirS; split_ifs with hb
      · rw [hb]; field_simp
      · simp
    rw [dS ε a]
    have e : ∀ Γ Γ' d d' e' b' : ℝ, e' * b' = ε * B ε t b → Γ' * (d * d') * B ε t b / ε ^ 3 + (Γ - Γ') * d * e' / ε ^ 4 * (d' * b') = Γ * (d * d') * B ε t b / ε ^ 3 := fun Γ Γ' d d' e' b' h => by
      rw [show (Γ - Γ') * d * e' / ε ^ 4 * (d' * b') = (Γ - Γ') * d * d' * (e' * b') / ε ^ 4 by ring, h]; field_simp; ring
    exact e _ _ _ _ _ _ d1
  -- the part along the path
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ → ℝ, κ = fun ε => -pair (G ε) (spotAt p ε) (B ε t) (fun k => (if k = 0 then 0 else ε ^ 2 * at' 0 (A ε) k) + ∑ i, ∑ j, christoffel (G ε) k i j (spotAt p ε) * dirS ε w i * dirS ε w j) / pair (G ε) (spotAt p ε) (dirS ε w) (dirS ε w) := ⟨_, rfl⟩
  have uu : Tendsto (fun ε => pair (G ε) (spotAt p ε) (dirS ε w) (dirS ε w)) (𝓝[≠] 0) (𝓝 (-1)) := by
    have s := fun j (hj : j ≠ 0) => (sq0.mul_const (w j)).mul (wi j hj)
    have t := ((w0.add (s 1 (by decide))).add (s 2 (by decide))).add (s 3 (by decide))
    refine (t.congr' (ne0.mono fun ε hε => ?_)).trans (le_of_eq (by simp))
    rw [pair_four]; simp only [dirS, if_true, Fin.reduceEq, if_false, one_mul]; field_simp
  have Gl : ∀ a b, Tendsto (fun ε => G ε (spotAt p ε) a b) (𝓝[≠] 0) (𝓝 (eta 4 a b)) := fun a b => by
    have mz : ∀ {f : ℝ → ℝ}, Tendsto (fun ε => f ε / ε) (𝓝[≠] 0) (𝓝 0) → Tendsto f (𝓝[≠] 0) (𝓝 0) := fun {f} h => by
      have := h.mul to0; rw [zero_mul] at this; exact this.congr' (ne0.mono fun ε hε => div_mul_cancel₀ _ hε)
    rw [eta, Matrix.diagonal_apply]
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha; subst hb; simpa using rules_time rul
    · subst ha; rw [if_neg (Ne.symm hb)]; exact mz (rules_mixed rul hb).2
    · subst hb; rw [if_neg ha]; exact mz (rules_mixed rul ha).1
    · rw [if_neg ha]; exact rules_one rul ha hb
  have B0 : Tendsto (fun ε => B ε t 0) (𝓝[≠] 0) (𝓝 0) := by
    have := β.mul to0; rw [mul_zero] at this; exact this.congr' (ne0.mono fun ε hε => div_mul_cancel₀ _ hε)
  have B' : ∀ j, Tendsto (fun ε => B ε t j) (𝓝[≠] 0) (𝓝 (at' 0 σ j)) := fun j => by
    by_cases hj : j = 0
    · subst hj; exact B0
    · exact B4 j hj
  have κl : Tendsto (fun ε => κ ε / ε ^ 2) (𝓝[≠] 0) (𝓝 (dot4 (at' 0 σ) fun k => at' 0 a k - coordPartial k U p)) := by
    have t := (tendsto_finsetSum Finset.univ fun i _ => (B' i).mul (tendsto_finsetSum Finset.univ fun j _ => (Gl i j).mul (fall j))).neg.div uu (by norm_num)
    refine (t.congr' (ne0.mono fun ε hε => ?_)).trans (le_of_eq ?_)
    · have e : ∀ (B : Fin 4 → ℝ) (g : Fin 4 → Fin 4 → ℝ) (f : Fin 4 → ℝ) (d e : ℝ), -(∑ i, B i * ∑ j, g i j * (f j / e)) / d = -(∑ i, B i * ∑ j, g i j * f j) / d / e := fun B g f d e => by
        have : ∑ i, B i * ∑ j, g i j * (f j / e) = (∑ i, B i * ∑ j, g i j * f j) / e := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_div_assoc, Finset.sum_div]; congr 1
          exact Finset.sum_congr rfl fun j _ => by rw [mul_div_assoc]
        rw [this]; ring
      rw [hκ]; exact e _ _ _ _ _
    · congr 1; simp [Fin.sum_univ_four, eta, Matrix.diagonal_apply, dot4, at']; ring
  -- how the spin's own numbers change
  have Bd : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ i : Fin 3, deriv (fun s => B ε s i.succ) t / ε ^ 2 = κ ε / ε ^ 2 * w i.succ - (∑ a, ∑ j, christoffel (G ε) i.succ a j (spotAt p ε) * dirS ε w a * B ε t j) / ε ^ 3 := by
    filter_upwards [ne0, parts, uu.eventually_ne (by norm_num : (-1 : ℝ) ≠ 0)] with ε hε ⟨_, _, c, c1, c2⟩ hu i
    have e : κ ε = c := by rw [hκ]; show -_ / _ = _; rw [div_eq_iff hu]; linear_combination -c1
    rw [e]; have := c2 i; field_simp; linear_combination this
  have Bt : ∀ j : Fin 3, Tendsto (fun ε => deriv (fun s => B ε s j.succ) t / ε ^ 2) (𝓝[≠] 0) (𝓝 (dot4 (at' 0 σ) (fun k => at' 0 a k - coordPartial k U p) * w j.succ - turnS U V p w (dot4 w (at' 0 σ)) (at' 0 σ) j.succ)) := fun j => by
    have tj : Tendsto (fun ε => (∑ a, ∑ c, christoffel (G ε) j.succ a c (spotAt p ε) * dirS ε w a * B ε t c) / ε ^ 3) (𝓝[≠] 0) (𝓝 (turnS U V p w (dot4 w (at' 0 σ)) (at' 0 σ) j.succ)) := turn j
    exact ((κl.mul_const _).sub tj).congr' (Bd.mono fun ε h => (h j).symm)
  have Bz : ∀ j : Fin 3, Tendsto (fun ε => deriv (fun s => B ε s j.succ) t) (𝓝[≠] 0) (𝓝 0) := fun j => by
    have := (Bt j).mul sq0; rw [mul_zero] at this
    exact this.congr' (ne0.mono fun ε hε => div_mul_cancel₀ _ (pow_ne_zero 2 hε))
  -- and the arrow
  have da : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), deriv (fun s => arrow ε (U (at' s (X ε s))) (X' ε s) (B ε s) i) t / ε ^ 2 = deriv (fun s => B ε s i.succ) t / ε ^ 2 + ((along4 w (fun k => coordPartial k U p) * B ε t i.succ + U p * deriv (fun s => B ε s i.succ) t) -
      1 / 2 * ((((A ε 0 * B ε t 1 + v 0 * deriv (fun s => B ε s (0 : Fin 3).succ) t) + (A ε 1 * B ε t 2 + v 1 * deriv (fun s => B ε s (1 : Fin 3).succ) t)) + (A ε 2 * B ε t 3 + v 2 * deriv (fun s => B ε s (2 : Fin 3).succ) t)) * v i + (v 0 * B ε t 1 + v 1 * B ε t 2 + v 2 * B ε t 3) * A ε i)) := by
    filter_upwards [ne0, parts] with ε hε h
    have b : ∀ j : Fin 3, HasDerivAt (fun s => B ε s j.succ) (deriv (fun s => B ε s j.succ) t) t := fun j => (differentiableAt_pi.1 h.1 j.succ).hasDerivAt
    have b0 : HasDerivAt (fun s => B ε s 1) _ t := b 0
    have b1 : HasDerivAt (fun s => B ε s 2) _ t := b 1
    have b2 : HasDerivAt (fun s => B ε s 3) _ t := b 2
    have x : ∀ j, HasDerivAt (fun s => X' ε s j) (A ε j) t := fun j => e3_d (ddX ε) j
    have dd : ∀ k : Fin 4, HasDerivAt (fun s => at' s (X ε s) k) (w k) t := fun k => by
      rw [hw, ← X1 ε]
      fin_cases k
      · exact hasDerivAt_id' t
      · exact e3_d (dX ε t) 0
      · exact e3_d (dX ε t) 1
      · exact e3_d (dX ε t) 2
    have pt : at' t (X ε t) = p := by rw [X0, hp]
    have u : HasDerivAt (fun s => U (at' s (X ε s))) (along4 w fun k => coordPartial k U p) t := by
      have := Covariance.hasDerivAt_along (f := U) (γ := fun s => at' s (X ε s)) (t := t) (by rw [pt]; exact hU.differentiableAt (by norm_num)) (differentiableAt_pi.2 fun k => (dd k).differentiableAt)
      refine this.congr_deriv ?_
      have w1 : w 0 = 1 := by rw [hw]; rfl
      simp only [fun k => (dd k).deriv, pt, Fin.sum_univ_four, along4, w1]; ring
    have D := (b i).fun_add (((u.fun_mul (b i)).fun_sub (((((x 0).fun_mul b0).fun_add ((x 1).fun_mul b1)).fun_add ((x 2).fun_mul b2)).const_mul (1 / 2) |>.fun_mul (x i))).const_mul (ε ^ 2))
    rw [show deriv (fun s => arrow ε (U (at' s (X ε s))) (X' ε s) (B ε s) i) t = _ from D.deriv, pt, X1]
    field_simp
  have b1 := hB 0; have b2 := hB 1; have b3 := hB 2
  have main := (Bt i).add ((((hB i).const_mul (along4 w fun k => coordPartial k U p)).add ((Bz i).const_mul (U p))).sub (((((((hA 0).mul b1).add ((Bz 0).const_mul (v 0))).add (((hA 1).mul b2).add ((Bz 1).const_mul (v 1)))).add (((hA 2).mul b3).add ((Bz 2).const_mul (v 2)))).mul_const (v i)).add
    ((((b1.const_mul (v 0)).add (b2.const_mul (v 1))).add (b3.const_mul (v 2))).mul (hA i)) |>.const_mul (1 / 2)))
  refine (main.congr' (da.mono fun ε h => h.symm)).trans (le_of_eq ?_)
  congr 1
  rw [hw]
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  all_goals
    simp only [cross3, turnRate, pullU, curlV, turnS, dot4, along4, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
      show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl,
      show ∀ (c : ℝ) (y : Coord 3), at' c y 0 = c from fun _ _ => rfl, show ∀ (c : ℝ) (y : Coord 3), at' c y 1 = y 0 from fun _ _ => rfl, show ∀ (c : ℝ) (y : Coord 3), at' c y 2 = y 1 from fun _ _ => rfl, show ∀ (c : ℝ) (y : Coord 3), at' c y 3 = y 2 from fun _ _ => rfl]
    ring
end rate

end RH.PairWaves

end

#print axioms RH.PairWaves.arrow_length
#print axioms RH.PairWaves.spin_parts
#print axioms RH.PairWaves.spin_turns
