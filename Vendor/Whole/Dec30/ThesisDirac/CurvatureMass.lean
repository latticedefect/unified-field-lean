import Vendor.Whole.Dec30.ThesisDirac.BondMass
import Vendor.Whole.Dec29.RicciMirror.RicciMirror

/-!
# The mass from curvature: one step of the Ricci flow weighs the middle bond against the outer ones

Tom, 2026-12-30: "so fucking prove it and figure it out". Tenth file of the folder.

**Where it was.** The Ricci flow of the thesis on the network at 167, Ollivier's curvature with the distances of the starting graph, is in Lean as `RH.ChemicalPotential.ollivier`, `ricciWalk`, and `RH.RicciMirror.flow`, `weight`, `ricci_mirror_167`: the flow keeps Frobenius. Thesis §4.6.7 has the curvatures of all 19 bonds (Theorem C), the swap (Proposition D), and where the flow ends:
at one weighting, from every start it was tried from with the curvature taken anew at each step (Theorems F and G, computed), with the bond `7 – 8` dead. Tom's note of 2026-09-06 (`CHEMICAL_RICCI_OCCUPATION_MECHANISM`) has the golden block of the walk's tangent in its symmetric form, `|⟨−|Ṡ|+⟩|² = 5/81`, and reads it as the turning of the eigenstates.
New here: the curvatures of the golden chain in Lean, and that what the flow makes on the golden plane is Dirac's mass term.

* `W1_of_dual`: a plan and a potential give the transport distance. `curvature_of`: Ollivier's curvature of a bond, from whole numbers.
* **`curvature_middle`** `= +1/3`, **`curvature_outer`** `= −1/3`. `curvature_34`, `curvature_45` `= 0`, `curvature_813` `= 1/3`.
* `flowed n`: the counts after `n` steps of the tree's flow, `put n` the weight it has put on each bond. **`flow_mass`**: at every step nothing leaves the golden plane, and the part along `γ⁰` is the weight of the middle bond less that of the outer ones, over `√5`.
* **`ricci_mass`**: before the flow that part is zero; one step of the size `h` makes it `−2h/(3√5)`. **`ricci_gap`**: on the 15 cells with the motion this is half the gap, exactly: `(E + ½ − h/6)² = (p − √5/2 − h/(2√5))² + (2h/(3√5))²`.
* `walked n`: the walk itself, each cell's bonds divided by their sum, in the form `3W_ij/√(d_i d_j)`, which is similar to it and on the golden plane symmetric, the note's `S`. **`walk_mass`**, **`walk_slope`**: after one step its part along `γ⁰` is `((9 − 3h)/(9 − h) − (9 + 3h)/√(81 − h²))/√5`, and it starts with the slope `−√5/9`: the matrix element of the note. `walked_kept`: so `kept_motion` holds for it, at every step.

**What it teaches.** What weighs the bonds unequally is the shape of the network. The middle bond is the side of a triangle. The outer ones are sides of pentagons and of nothing shorter. So the one has positive curvature and the others negative, and the flow's first step thins the one and strengthens the others. No colour is needed. The turning of the golden states in Tom's note, `1/9`, is
the slope of the electron's mass term over `√5`, the distance of the two golden values. The rate for the counts, `2/(3√5)`, is another, because they are not divided by their sums. And since the flow keeps Frobenius it puts nothing into the steps to the even waves: red against blue has to come from something that breaks the swap.

**Triviality check.** The curvatures are transport problems on three cells each. That a flow by curvature gives a mass here needs only that the two curvatures differ. It is a mass for a motion that keeps the hands `Z`; for the hands of the weighted step there is none (`own_hands`).
**Put in:** the flow and the size `h` of its step. That the motion keeps the hands `Z`: `HandsStay.lean` shows that no weights can turn them, and what stays put in is that `γ⁵` is not matched to the step again after the flow. **A reading:** that the golden pair is the electron's hands. The thesis reads the flow's parameter as a depth, not a time.
**On the scale:** `weight` is not normalised, and the thesis keeps the total weight. The curvatures do not notice, and neither does the ratio of two bonds, so the mass over an outer bond, `(c/a − 1)/√5`, is the same for both; the mass itself is not.
**Computed, not proved** (thesis §4.6.7, and again here): followed on, the middle bond dies against the outer ones, so the mass goes to `a/√5` for the outer bond `a` (`middle_gone`); and an inequality put between two conjugate bonds dies out.

What is not here: what one step is worth in the world, so no mass of the electron in numbers; other levels.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix RH.MeasurementFrobenius RH.Connect.BrandtGolden RH.ChemicalPotential RH.RicciMirror
open YangMills (level167_two)
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## The transport distance, from a plan and a potential -/

/-- **A plan that costs no more than the value of a potential gives the transport distance.** -/
theorem W1_of_dual {ι : Type*} [Fintype ι] {d : ι → ι → ℝ} {m n f : ι → ℝ} {T : ι → ι → ℝ} {c : ℝ} (hT : IsPlan T m n) (hc : ∑ i, ∑ j, T i j * d i j ≤ c)
    (hf : ∀ i j, m i ≠ 0 → n j ≠ 0 → f i - f j ≤ d i j) (hv : ∑ i, m i * f i - ∑ j, n j * f j = c) : RH.ChemicalPotential.W1 d m n = c := by
  have low : ∀ b ∈ {c | ∃ T, IsPlan T m n ∧ ∑ i, ∑ j, T i j * d i j = c}, c ≤ b := by
    rintro b ⟨S, hS, rfl⟩
    have h1 : ∀ i j, S i j * (f i - f j) ≤ S i j * d i j := fun i j => by
      by_cases h0 : S i j = 0
      · rw [h0, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left (hf i j ?_ ?_) (hS.nonneg i j)
        · intro hm; rw [← hS.fst i] at hm
          exact h0 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => hS.nonneg i k).1 hm j (Finset.mem_univ _))
        · intro hn; rw [← hS.snd j] at hn
          exact h0 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => hS.nonneg k j).1 hn i (Finset.mem_univ _))
    have h2 : ∑ i, ∑ j, S i j * (f i - f j) = c := by
      rw [← hv]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hS.fst]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hS.snd]
    rw [← h2]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
  unfold RH.ChemicalPotential.W1
  exact le_antisymm ((csInf_le ⟨c, low⟩ ⟨T, hT, rfl⟩).trans hc) (le_csInf ⟨_, T, hT, rfl⟩ low)

/-! ## The network at 167 and its distances -/

/-- The table of the step at 2 in the natural numbers. -/
abbrev tab : Fin 15 → Fin 15 → ℕ := YangMills.brandt167

theorem tab_eq (i j : Fin 15) : (tab i j : ℤ) = brandt167 i j := by
  have h : (Matrix.of fun i j => (tab i j : ℤ)) = brandt167 := by decide +kernel
  exact congrFun (congrFun h i) j

/-- The walk of the step at 2. -/
abbrev walk2 : YangMills.Walk (Fin 15) := level167_two.walk

theorem walk2_P (i j : Fin 15) : walk2.P i j = (tab i j : ℝ) / 3 := by
  show ((tab i j : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 1) = _
  norm_num

/-- Two different places with a way between them. -/
def near (i j : Fin 15) : Prop := i ≠ j ∧ (0 < tab i j ∨ 0 < tab j i)

instance : ∀ i j, Decidable (near i j) := fun i j => by unfold near; infer_instance

theorem adj_iff (i j : Fin 15) : (graph walk2.P).Adj i j ↔ near i j := by
  have h : ∀ i j, 0 < walk2.P i j ↔ 0 < tab i j := fun i j => by
    rw [walk2_P]; constructor
    · intro h; by_contra h0
      rw [Nat.le_zero.1 (not_lt.1 h0), Nat.cast_zero, zero_div] at h; exact lt_irrefl _ h
    · intro h; have : (0 : ℝ) < tab i j := by exact_mod_cast h
      positivity
  rw [graph, SimpleGraph.fromRel_adj, h, h, near]

theorem reach (i : Fin 15) : (graph walk2.P).Reachable i 4 := by
  have s : ∀ i j, near i j → (graph walk2.P).Reachable i j := fun i j h => ((adj_iff i j).2 h).reachable
  have r8 := s 8 4 (by decide); have r3 := s 3 4 (by decide); have r5 := s 5 4 (by decide)
  have r6 := (s 6 3 (by decide)).trans r3; have r7 := (s 7 8 (by decide)).trans r8; have r13 := (s 13 8 (by decide)).trans r8
  have r1 := (s 1 3 (by decide)).trans r3; have r10 := (s 10 5 (by decide)).trans r5; have r14 := (s 14 13 (by decide)).trans r13
  have r0 := (s 0 1 (by decide)).trans r1; have r2 := (s 2 1 (by decide)).trans r1; have r9 := (s 9 2 (by decide)).trans r2
  have r11 := (s 11 2 (by decide)).trans r2; have r12 := (s 12 9 (by decide)).trans r9
  fin_cases i <;> first | assumption | exact SimpleGraph.Reachable.refl _

/-- A function that changes by at most 1 along every way changes by at most the number of steps. -/
theorem le_hop {F : Fin 15 → ℤ} (hF : ∀ i j, near i j → F i - F j ≤ 1) (i j : Fin 15) : ((F i - F j : ℤ) : ℝ) ≤ hop walk2.P i j := by
  have w : ∀ {i j : Fin 15} (p : (graph walk2.P).Walk i j), F i - F j ≤ p.length := fun p => by
    induction p with
    | nil => simp
    | cons h p ih => rw [SimpleGraph.Walk.length_cons]; push_cast; have := hF _ _ ((adj_iff _ _).1 h); linarith
  obtain ⟨p, hp⟩ := ((reach i).trans (reach j).symm).exists_walk_length_eq_dist
  have := w p
  rw [hp] at this
  unfold hop; exact_mod_cast this

theorem hop_one {i j : Fin 15} (h : near i j) : hop walk2.P i j = 1 := by
  unfold hop; rw [SimpleGraph.dist_eq_one_iff_adj.2 ((adj_iff i j).2 h), Nat.cast_one]

theorem hop_two {i j : Fin 15} (k : Fin 15) (h : near i k) (h' : near k j) : hop walk2.P i j ≤ 2 := by
  unfold hop
  have := SimpleGraph.dist_le (SimpleGraph.Walk.cons ((adj_iff i k).2 h) (SimpleGraph.Walk.cons ((adj_iff k j).2 h') SimpleGraph.Walk.nil))
  exact_mod_cast this

/-- **Ollivier's curvature of a bond, from a plan and a potential in whole numbers.** -/
theorem curvature_of {a b : Fin 15} (hab : near a b) (t u : Fin 15 → Fin 15 → ℕ) (F : Fin 15 → ℤ) (k : ℤ) (h1 : ∀ i, ∑ j, t i j = tab a i) (h2 : ∀ j, ∑ i, t i j = tab b j)
    (hu : ∀ i j, t i j ≠ 0 → hop walk2.P i j ≤ u i j) (hk : ((∑ i, ∑ j, t i j * u i j : ℕ) : ℤ) = k) (hF : ∀ i j, near i j → F i - F j ≤ 1)
    (hv : ∑ i, (tab a i : ℤ) * F i - ∑ j, (tab b j : ℤ) * F j = k) : ollivier (hop walk2.P) walk2.P a b = 1 - k / 3 := by
  have hW : RH.ChemicalPotential.W1 (hop walk2.P) (walk2.P a) (walk2.P b) = (k : ℝ) / 3 := by
    refine W1_of_dual (T := fun i j => (t i j : ℝ) / 3) (f := fun i => (F i : ℝ)) ⟨fun i j => by positivity, fun i => ?_, fun j => ?_⟩ ?_ ?_ ?_
    · rw [← Finset.sum_div, walk2_P, ← h1 i]; push_cast; rfl
    · rw [← Finset.sum_div, walk2_P, ← h2 j]; push_cast; rfl
    · have e : (k : ℝ) / 3 = ∑ i, ∑ j, (t i j : ℝ) / 3 * u i j := by
        rw [← hk]; push_cast; rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases h0 : t i j = 0
      · rw [h0]; simp
      · exact mul_le_mul_of_nonneg_left (hu i j h0) (by positivity)
    · intro i j _ _
      have := le_hop hF i j
      push_cast at this; exact this
    · have hv' : (k : ℝ) = ∑ i, (tab a i : ℝ) * F i - ∑ j, (tab b j : ℝ) * F j := by rw [← hv]; push_cast; rfl
      simp only [walk2_P]
      rw [hv', sub_div, Finset.sum_div, Finset.sum_div]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  rw [ollivier, if_neg hab.1, hW, hop_one hab, div_one]

/-! ## The three bonds of the golden chain -/

/-- **The outer bond has curvature `−1/3`.** -/
theorem curvature_outer : ollivier (hop walk2.P) walk2.P 4 8 = -(1 / 3) := by
  have h := curvature_of (a := 4) (b := 8) (by decide) (fun i j => if (i = 3 ∧ j = 4) ∨ (i = 5 ∧ j = 7) ∨ (i = 8 ∧ j = 13) then 1 else 0)
    (fun i j => if i = 5 ∧ j = 7 then 2 else 1) ![1, 1, 1, 2, 1, 2, 1, 0, 1, 1, 1, 1, 1, 0, 1] 4 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [h]; norm_num
  · intro i j hij
    have q : (i = 3 ∧ j = 4) ∨ (i = 5 ∧ j = 7) ∨ (i = 8 ∧ j = 13) := by by_contra h0; exact hij (if_neg h0)
    rcases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hop_one (by decide)]; simp
    · simpa using hop_two 6 (by decide) (by decide)
    · rw [hop_one (by decide)]; simp

/-- **The middle bond has curvature `+1/3`**: 7 and 8 have the neighbour 13 in common. -/
theorem curvature_middle : ollivier (hop walk2.P) walk2.P 7 8 = 1 / 3 := by
  have h := curvature_of (a := 7) (b := 8) (by decide) (fun i j => if (i = 6 ∧ j = 7) ∨ (i = 8 ∧ j = 4) ∨ (i = 13 ∧ j = 13) then 1 else 0)
    (fun i j => if i = 13 ∧ j = 13 then 0 else 1) ![0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0] 2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [h]; norm_num
  · intro i j hij
    have q : (i = 6 ∧ j = 7) ∨ (i = 8 ∧ j = 4) ∨ (i = 13 ∧ j = 13) := by by_contra h0; exact hij (if_neg h0)
    rcases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hop_one (by decide)]; simp
    · rw [hop_one (by decide)]; simp
    · unfold hop; rw [SimpleGraph.dist_self]; simp

/-! ## The mass that the Ricci flow makes -/

variable {h : ℝ} (h0 : 0 < h) (h1 : h < 1)

/-- The step at 2 after `n` steps of the tree's Ricci flow: every count multiplied, step by step, by `1 − hκ`, with the curvature of the walk at that step. -/
def flowed (n : ℕ) : Matrix (Fin 15) (Fin 15) ℝ := Matrix.of fun i j => weight level167_two h h0 h1 n i j

/-- The weight that the flow has put on a bond. -/
def put (n : ℕ) (i j : Fin 15) : ℝ := ∏ m ∈ Finset.range n, (1 - h * ollivier (hop walk2.P) (flow level167_two h h0 h1 m).P i j)

theorem flowed_eq (n : ℕ) : flowed h0 h1 n = bond (put h0 h1 n) := by
  ext i j
  have : (brandt167 i j : ℝ) = (tab i j : ℝ) := by rw [← tab_eq]; push_cast; rfl
  rw [bond, Matrix.of_apply, this]; rfl

/-- **The flow keeps Frobenius**, at every step (`RH.RicciMirror`). -/
theorem put_kept (n : ℕ) : Kept (put h0 h1 n) where
  symm i j := Finset.prod_congr rfl fun m _ => by rw [ollivier_symm (hop_symm _)]
  frob i j := Finset.prod_congr rfl fun m _ => by
    rw [ollivier_perm frob167 (hop_perm frob167 (walk_perm level167_two frob167 (by decide +kernel))) fun i j => (family_perm level167_two frob167 (by decide +kernel) h0 h1 m i j).1]

/-- **At every step of the flow** nothing leaves the golden plane, the plane's step is the chain's with the two weights that the flow has put on the outer and on the middle bond, and the mass is their difference over `√5`. -/
theorem flow_mass (n : ℕ) : crossing (flowed h0 h1 n) = 0 ∧ flowed h0 h1 n * plane = plane * chain (put h0 h1 n 4 8) (put h0 h1 n 7 8) ∧
    massShare (flowed h0 h1 n) = (put h0 h1 n 7 8 - put h0 h1 n 4 8) / Real.sqrt 5 := by
  rw [flowed_eq]
  exact ⟨(kept_plane (put_kept h0 h1 n)).1, (kept_plane (put_kept h0 h1 n)).2, kept_mass (put_kept h0 h1 n)⟩

/-- The first step makes the outer bonds stronger and the middle one weaker. -/
theorem first_step : put h0 h1 1 4 8 = 1 + h / 3 ∧ put h0 h1 1 7 8 = 1 - h / 3 := by
  have e : ∀ i j, put h0 h1 1 i j = 1 - h * ollivier (hop walk2.P) walk2.P i j := fun i j => by
    rw [put, Finset.prod_range_one]; rfl
  rw [e, e, curvature_outer, curvature_middle]
  constructor <;> ring

/-- **One step of the Ricci flow makes a mass term**: `2h/(3√5)` in size, for a step of the size `h`. Before it the part along `γ⁰` is zero. -/
theorem ricci_mass : massShare (flowed h0 h1 0) = 0 ∧ massShare (flowed h0 h1 1) = -(2 * h / (3 * Real.sqrt 5)) := by
  constructor
  · rw [(flow_mass h0 h1 0).2.2]; simp [put]
  · rw [(flow_mass h0 h1 1).2.2, (first_step h0 h1).1, (first_step h0 h1).2]; field_simp; ring

/-- **And it is a gap, exactly.** After that step the 15 cells with the motion of the momentum `p` keep the golden plane, and the energies there are `−½ + h/6 ± √((p − √5/2 − h/(2√5))² + (2h/(3√5))²)`. -/
theorem ricci_gap (p E : ℝ) : (flowed h0 h1 1 - (p / 2) • (plane * gZ * planeᵀ)) * plane = plane * (-p • gZ + chain (put h0 h1 1 4 8) (put h0 h1 1 7 8)) ∧
    (E • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (-p • gZ + chain (put h0 h1 1 4 8) (put h0 h1 1 7 8))).det =
    (E + 1 / 2 - h / 6) ^ 2 - (p - (Real.sqrt 5 / 2 + h / (2 * Real.sqrt 5))) ^ 2 - (2 * h / (3 * Real.sqrt 5)) ^ 2 := by
  have hs : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  refine ⟨by rw [flowed_eq]; exact kept_motion (put_kept h0 h1 1) p, ?_⟩
  rw [(first_step h0 h1).1, (first_step h0 h1).2, chain_energies]
  have e1 : (4 * (1 + h / 3) + (1 - h / 3)) / 2 * (Real.sqrt 5)⁻¹ = Real.sqrt 5 / 2 + h / (2 * Real.sqrt 5) := by
    field_simp; linear_combination (-3 : ℝ) * hs
  rw [e1]; field_simp; ring

/-! ## The walk itself, each row divided by its sum -/

/-- The bonds from 4 to its two other neighbours are flat. -/
theorem curvature_34 : ollivier (hop walk2.P) walk2.P 4 3 = 0 := by
  have h := curvature_of (a := 4) (b := 3) (by decide) (fun i j => if (i = 3 ∧ j = 1) ∨ (i = 8 ∧ j = 4) ∨ (i = 5 ∧ j = 6) then 1 else 0)
    (fun _ _ => 1) ![0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0] 3 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [h]; norm_num
  · intro i j hij
    have q : (i = 3 ∧ j = 1) ∨ (i = 8 ∧ j = 4) ∨ (i = 5 ∧ j = 6) := by by_contra h0; exact hij (if_neg h0)
    rcases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hop_one (by decide)] <;> simp

theorem curvature_45 : ollivier (hop walk2.P) walk2.P 4 5 = 0 := by
  have h := curvature_of (a := 4) (b := 5) (by decide) (fun i j => if (i = 3 ∧ j = 6) ∨ (i = 5 ∧ j = 10) ∨ (i = 8 ∧ j = 4) then 1 else 0)
    (fun _ _ => 1) ![0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0] 3 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [h]; norm_num
  · intro i j hij
    have q : (i = 3 ∧ j = 6) ∨ (i = 5 ∧ j = 10) ∨ (i = 8 ∧ j = 4) := by by_contra h0; exact hij (if_neg h0)
    rcases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hop_one (by decide)] <;> simp

theorem curvature_813 : ollivier (hop walk2.P) walk2.P 8 13 = 1 / 3 := by
  have h := curvature_of (a := 8) (b := 13) (by decide) (fun i j => if (i = 4 ∧ j = 8) ∨ (i = 7 ∧ j = 7) ∨ (i = 13 ∧ j = 14) then 1 else 0)
    (fun i j => if i = 7 ∧ j = 7 then 0 else 1) ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [h]; norm_num
  · intro i j hij
    have q : (i = 4 ∧ j = 8) ∨ (i = 7 ∧ j = 7) ∨ (i = 13 ∧ j = 14) := by by_contra h0; exact hij (if_neg h0)
    rcases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hop_one (by decide)]; simp
    · unfold hop; rw [SimpleGraph.dist_self]; simp
    · rw [hop_one (by decide)]; simp

/-- The sum of the weights at a place. -/
def total (n : ℕ) (i : Fin 15) : ℝ := ∑ k, weight level167_two h h0 h1 n i k

/-- **The walk itself**: three times the transition law, `3W_ij/d_i`, written `3W_ij/√(d_i d_j)`. It is similar to the walk; it is symmetric but for the bonds 0 – 1 and 2 – 11, whose two counts differ, and on the golden plane it is the `S` of Tom's note. -/
def walked (n : ℕ) : Matrix (Fin 15) (Fin 15) ℝ := bond fun i j => 3 * put h0 h1 n i j / (Real.sqrt (total h0 h1 n i) * Real.sqrt (total h0 h1 n j))

theorem total_kept (n : ℕ) (i : Fin 15) : total h0 h1 n (frob167 i) = total h0 h1 n i := by
  rw [total, total, ← Equiv.sum_comp frob167]
  exact Finset.sum_congr rfl fun k _ => weight_perm level167_two frob167 (by decide +kernel) h0 h1 n i k

theorem walked_kept (n : ℕ) : Kept fun i j => 3 * put h0 h1 n i j / (Real.sqrt (total h0 h1 n i) * Real.sqrt (total h0 h1 n j)) where
  symm i j := by rw [(put_kept h0 h1 n).symm i j, mul_comm (Real.sqrt _)]
  frob i j := by simp only [(put_kept h0 h1 n).frob, total_kept]

/-- **After one step the walk has the mass** `−((9 + 3h)/√(81 − h²) − (9 − 3h)/(9 − h))/√5`. By `kept_motion` and `chain_energies` it is half a gap on the 15 cells. -/
theorem walk_mass : massShare (walked h0 h1 1) = ((9 - 3 * h) / (9 - h) - (9 + 3 * h) / Real.sqrt (81 - h ^ 2)) / Real.sqrt 5 := by
  have hput : ∀ i j, put h0 h1 1 i j = 1 - h * ollivier (hop walk2.P) walk2.P i j := fun i j => by
    rw [put, Finset.prod_range_one]; rfl
  have hw : ∀ i j, weight level167_two h h0 h1 1 i j = (tab i j : ℝ) * put h0 h1 1 i j := fun i j => rfl
  have hK := put_kept h0 h1 1
  have r4 : total h0 h1 1 4 = (9 + h) / 3 := by
    have e : total h0 h1 1 4 = put h0 h1 1 4 3 + put h0 h1 1 4 5 + put h0 h1 1 4 8 := by
      have b : ∀ k, tab 4 k = if k = 3 ∨ k = 5 ∨ k = 8 then 1 else 0 := by decide +kernel
      simp only [total, hw, b]; simp [Fin.sum_univ_succ]; ring
    rw [e, hput, hput, hput, curvature_34, curvature_45, curvature_outer]; ring
  have r8 : total h0 h1 1 8 = (9 - h) / 3 := by
    have e : total h0 h1 1 8 = put h0 h1 1 4 8 + put h0 h1 1 7 8 + put h0 h1 1 8 13 := by
      have b : ∀ k, tab 8 k = if k = 4 ∨ k = 7 ∨ k = 13 then 1 else 0 := by decide +kernel
      simp only [total, hw, b]; simp [Fin.sum_univ_succ, hK.symm 8 4, hK.symm 8 7]; ring
    rw [e, hput, hput, hput, curvature_outer, curvature_middle, curvature_813]; ring
  have e8 : frob167 8 = 7 := by decide
  have r7 : total h0 h1 1 7 = (9 - h) / 3 := by rw [← e8, total_kept, r8]
  have p8 : (0 : ℝ) < 9 - h := by linarith
  have p4 : (0 : ℝ) < 9 + h := by linarith
  have m1 : Real.sqrt ((9 - h) / 3) * Real.sqrt ((9 - h) / 3) = (9 - h) / 3 := Real.mul_self_sqrt (by positivity)
  have m2 : Real.sqrt ((9 + h) / 3) * Real.sqrt ((9 - h) / 3) = Real.sqrt (81 - h ^ 2) / 3 := by
    rw [← Real.sqrt_mul (by positivity), show (9 + h) / 3 * ((9 - h) / 3) = (81 - h ^ 2) / 3 ^ 2 by ring, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]
  rw [walked, kept_mass (walked_kept h0 h1 1), r4, r7, r8, m1, m2, (first_step h0 h1).1, (first_step h0 h1).2]
  congr 1
  have p3 : (0 : ℝ) < Real.sqrt (81 - h ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  field_simp; ring

/-- **It starts with the slope `−√5/9`**: the matrix element between the two golden states in Tom's note of 2026-09-06, whose square is `5/81`. -/
theorem walk_slope : HasDerivAt (fun h : ℝ => ((9 - 3 * h) / (9 - h) - (9 + 3 * h) / Real.sqrt (81 - h ^ 2)) / Real.sqrt 5) (-(Real.sqrt 5 / 9)) 0 := by
  have hs : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  have h9 : Real.sqrt (81 - (0 : ℝ) ^ 2) = 9 := by rw [show (81 - (0 : ℝ) ^ 2) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have lin : ∀ a b : ℝ, HasDerivAt (fun h : ℝ => a + b * h) b 0 := fun a b => by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a
    refine this.congr_deriv ?_; ring
  have a : HasDerivAt (fun h : ℝ => (9 - 3 * h) / (9 - h)) (-(2 / 9)) 0 := by
    have := (lin 9 (-3)).div (lin 9 (-1)) (by norm_num)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => ?_)
    · norm_num
    · show _ = (9 + -3 * h) / (9 + -1 * h); ring
  have q : HasDerivAt (fun h : ℝ => Real.sqrt (81 - h ^ 2)) 0 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).pow 2).const_sub 81).sqrt (by norm_num)
    refine this.congr_deriv ?_; simp
  have b : HasDerivAt (fun h : ℝ => (9 + 3 * h) / Real.sqrt (81 - h ^ 2)) (1 / 3) 0 := by
    have := (lin 9 3).div q (by rw [h9]; norm_num)
    refine this.congr_deriv ?_; rw [h9]; norm_num
  refine ((a.sub b).div_const _).congr_deriv ?_
  field_simp; linear_combination (3 : ℝ) * hs

end RH.ThesisDirac
