import Vendor.Whole.Jan01.OneLagrangian.Action
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The standing waves of light on the lattice, and the force as what two charges do to them

Tom, 2027-01-01: "so the maxwell lorenzt and then connect to alpha wave mechanism please".

**In plain words.** Tom's derivation chain (appendix I) says what a force is: the vacuum is a cavity, its light is a set of standing waves, two charges are conditions on them, and the force is what the energy of the waves does when the charges move. On a lattice closed on itself the action of `Action.lean` says just that, exactly.

* **`standing_waves`**: the angles of light are a sum of standing waves. Each is turned by the triangles into `μ` times itself, and the cost of light is `3/2 Σ μ c²`, one term for each wave, with no cross terms (`cost_of_waves`).
* **`source_cost`**: put a current `J` into the action. The least that light and the current can cost together is `−Σ j²/(6κμ)`, one term for each wave, `j` the overlap of the current with the wave; and the angles where it is least obey Maxwell's equation with `J` as source (`source_maxwell`).
* **`between`**: so of two currents the part that belongs to both is `−Σ j j'/(3κμ)`: the force between them is a sum over the standing waves of light that both of them touch.
* **`kept_no_work`**: the waves that cost nothing ask of a current that it does no work on them. For the angles that are only a turning of the sites this is that the charge is kept.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneLagrangian

open Matrix Filter Topology RH.ThesisDirac
attribute [-instance] Classical.decEq Classical.propDecidable

variable {S : Type*} [AddCommGroup S] [Fintype S] (d : Way →+ S)

/-- Two angle fields against each other, over all ways of all sites. -/
def pair (θ δ : S → Way → ℝ) : ℝ := ∑ x, ∑ v ∈ ways, θ x v * δ x v

theorem pair_comm (θ δ : S → Way → ℝ) : pair θ δ = pair δ θ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The triangles of two angle fields against each other. -/
theorem round_pair {θ δ : S → Way → ℝ} (hθ : Back d θ) (hδ : Back d δ) : ∑ x, ∑ p ∈ corners, round d θ x p.1 p.2 * round d δ x p.1 p.2 = 3 * pair δ (feel d θ) := by
  have D : HasDerivAt (fun s : ℝ => lightCost d fun x v => θ x v + s * δ x v) (∑ x, ∑ p ∈ corners, round d θ x p.1 p.2 * round d δ x p.1 p.2) 0 := by
    have h := (HasDerivAt.fun_sum (u := Finset.univ) fun (x : S) _ => HasDerivAt.fun_sum (u := corners) fun p _ =>
      (((hasDerivAt_id' (0 : ℝ)).mul_const (round d δ x p.1 p.2)).const_add (round d θ x p.1 p.2)).fun_pow 2).const_mul (1 / 2 : ℝ)
    have e : (fun s : ℝ => lightCost d fun x v => θ x v + s * δ x v) = fun s => 1 / 2 * ∑ x, ∑ p ∈ corners, (round d θ x p.1 p.2 + s * round d δ x p.1 p.2) ^ 2 := by
      funext s; simp only [lightCost, round_add]
    rw [e]
    refine h.congr_deriv ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
    norm_num; ring
  exact D.unique (light_varied d hθ hδ)

theorem cost_eq {θ : S → Way → ℝ} (hθ : Back d θ) : lightCost d θ = 3 / 2 * pair θ (feel d θ) := by
  have h := round_pair d hθ hθ
  rw [lightCost, show ∑ x, ∑ p ∈ corners, round d θ x p.1 p.2 ^ 2 = ∑ x, ∑ p ∈ corners, round d θ x p.1 p.2 * round d θ x p.1 p.2 from
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => sq _, h]; ring

theorem feel_symm {θ δ : S → Way → ℝ} (hθ : Back d θ) (hδ : Back d δ) : pair δ (feel d θ) = pair θ (feel d δ) := by
  have a := round_pair d hθ hδ; have b := round_pair d hδ hθ
  have c : ∑ x, ∑ p ∈ corners, round d θ x p.1 p.2 * round d δ x p.1 p.2 = ∑ x, ∑ p ∈ corners, round d δ x p.1 p.2 * round d θ x p.1 p.2 :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  linarith

/-- The triangles ask only for the angles on the 24 ways. -/
theorem feel_congr {θ δ : S → Way → ℝ} (h : ∀ x, ∀ v ∈ ways, θ x v = δ x v) (x : S) {v : Way} (hv : v ∈ ways) : feel d θ x v = feel d δ x v :=
  Finset.sum_congr rfl fun w hw => by
    rw [Finset.mem_filter] at hw
    rw [round, round, h _ _ hv, h _ _ hw.2, h _ _ hw.1]

theorem feel_add (θ δ : S → Way → ℝ) (x : S) (v : Way) : feel d (fun x v => θ x v + δ x v) x v = feel d θ x v + feel d δ x v := by
  simp only [feel, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun w _ => by simp only [round]; ring

theorem feel_smul (c : ℝ) (θ : S → Way → ℝ) (x : S) (v : Way) : feel d (fun x v => c * θ x v) x v = c * feel d θ x v := by
  simp only [feel, Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by simp only [round]; ring

theorem feel_sum {ι : Type*} (s : Finset ι) (φ : ι → S → Way → ℝ) (x : S) (v : Way) : feel d (fun x v => ∑ n ∈ s, φ n x v) x v = ∑ n ∈ s, feel d (φ n) x v := by
  simp only [feel]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => by simp only [round, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-! ## The waves -/

/-- **The standing waves of light** on the lattice: angle fields that the triangles turn into a multiple of themselves, at right angles to each other, of which every angle field is a sum. -/
structure Standing where
  /-- how many -/
  N : ℕ
  /-- the waves -/
  φ : Fin N → S → Way → ℝ
  /-- what the triangles make of each -/
  μ : Fin N → ℝ
  back : ∀ n, Back d (φ n)
  pos : ∀ n, 0 ≤ μ n
  wave : ∀ n x, ∀ v ∈ ways, feel d (φ n) x v = μ n * φ n x v
  apart : ∀ n m, pair (φ n) (φ m) = if n = m then 1 else 0
  whole : ∀ θ, Back d θ → ∀ x, ∀ v ∈ ways, θ x v = ∑ n, pair θ (φ n) * φ n x v

section Exists

/-- The angles on the 24 ways, as vectors. -/
def angles : Submodule ℝ (EuclideanSpace ℝ (S × ways)) where
  carrier := {e | ∀ x (v : ways), e (x + d v, ⟨-v, ways_neg v v.2⟩) = -e (x, v)}
  add_mem' ha hb x v := by simp only [PiLp.add_apply]; rw [ha, hb]; ring
  zero_mem' x v := by simp
  smul_mem' c a ha x v := by simp only [PiLp.smul_apply, smul_eq_mul]; rw [ha]; ring

/-- A vector as angles on all steps, nought off the 24. -/
def spreadOut (e : EuclideanSpace ℝ (S × ways)) (x : S) (v : Way) : ℝ := if h : v ∈ ways then e (x, ⟨v, h⟩) else 0

theorem spreadOut_on (e : EuclideanSpace ℝ (S × ways)) (x : S) (v : ways) : spreadOut e x v = e (x, v) := by rw [spreadOut, dif_pos v.2]

theorem spreadOut_back {e : EuclideanSpace ℝ (S × ways)} (h : e ∈ angles d) : Back d (spreadOut e) := fun x v => by
  by_cases hv : v ∈ ways
  · rw [spreadOut, spreadOut, dif_pos hv, dif_pos (ways_neg v hv)]; exact h x ⟨v, hv⟩
  · have : -v ∉ ways := fun c => hv (by have := ways_neg _ c; rwa [neg_neg] at this)
    rw [spreadOut, spreadOut, dif_neg hv, dif_neg this, neg_zero]

/-- Angles on the 24 ways as a vector. -/
def pack (θ : S → Way → ℝ) : EuclideanSpace ℝ (S × ways) := WithLp.toLp 2 fun p => θ p.1 p.2

theorem pack_apply (θ : S → Way → ℝ) (x : S) (v : ways) : pack θ (x, v) = θ x v := rfl

theorem pack_mem {θ : S → Way → ℝ} (h : Back d θ) : pack θ ∈ angles d := fun x v => h x v

theorem inner_pair (a b : EuclideanSpace ℝ (S × ways)) : inner ℝ a b = pair (spreadOut a) (spreadOut b) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, pair]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_coe_sort ways]
  exact Finset.sum_congr rfl fun v _ => by rw [spreadOut_on, spreadOut_on]; simp [mul_comm]

/-- What the triangles do, on the vectors. -/
def turnOp : angles d →ₗ[ℝ] angles d where
  toFun e := ⟨pack (feel d (spreadOut e.1)), pack_mem d fun x v => feel_back d (spreadOut_back d e.2) x v⟩
  map_add' a b := by
    ext ⟨x, v⟩
    show feel d (spreadOut (a.1 + b.1)) x v = feel d (spreadOut a.1) x v + feel d (spreadOut b.1) x v
    rw [← feel_add]; refine feel_congr d (fun x v hv => ?_) x v.2
    simp only [spreadOut, dif_pos hv, PiLp.add_apply]
  map_smul' c a := by
    ext ⟨x, v⟩
    show feel d (spreadOut (c • a.1)) x v = c * feel d (spreadOut a.1) x v
    rw [← feel_smul]; refine feel_congr d (fun x v hv => ?_) x v.2
    simp only [spreadOut, dif_pos hv, PiLp.smul_apply, smul_eq_mul]

theorem spread_pack {θ δ : S → Way → ℝ} : pair δ (spreadOut (pack θ)) = pair δ θ :=
  Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v hv => by rw [spreadOut, dif_pos hv, pack_apply]

theorem turnOp_symm : (turnOp d).IsSymmetric := fun a b => by
  have A := spreadOut_back d a.2; have B := spreadOut_back d b.2
  show inner ℝ (pack (feel d (spreadOut a.1))) b.1 = inner ℝ a.1 (pack (feel d (spreadOut b.1)))
  rw [inner_pair, inner_pair, spread_pack, pair_comm, spread_pack]
  exact feel_symm d A B

/-- **Light on a closed lattice is a sum of standing waves.** -/
theorem standing_waves : Nonempty (Standing d) := by
  let hT := turnOp_symm d
  let b := hT.eigenvectorBasis rfl
  have key : ∀ n, turnOp d (b n) = hT.eigenvalues rfl n • b n := fun n => by
    have h := hT.apply_eigenvectorBasis rfl n
    rwa [RCLike.ofReal_real_eq_id, id] at h
  have wv : ∀ n x, ∀ v ∈ ways, feel d (spreadOut (b n).1) x v = hT.eigenvalues rfl n * spreadOut (b n).1 x v := fun n x v hv => by
    have l : feel d (spreadOut (b n).1) x v = hT.eigenvalues rfl n * (b n).1 (x, ⟨v, hv⟩) := congrArg (fun z : angles d => z.1 (x, ⟨v, hv⟩)) (key n)
    rw [l, ← spreadOut_on]
  have ap : ∀ n m, pair (spreadOut (b n).1) (spreadOut (b m).1) = if n = m then 1 else 0 := fun n m => by
    rw [← inner_pair]
    have h := orthonormal_iff_ite.1 b.orthonormal n m
    exact h
  refine ⟨⟨Module.finrank ℝ (angles d), fun n => spreadOut (b n).1, hT.eigenvalues rfl, fun n => spreadOut_back d (b n).2, fun n => ?_, wv, ap, fun θ hθ x v hv => ?_⟩⟩
  · have e : pair (spreadOut (b n).1) (feel d (spreadOut (b n).1)) = hT.eigenvalues rfl n * pair (spreadOut (b n).1) (spreadOut (b n).1) := by
      rw [pair, pair, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v hv => by rw [wv n x v hv]; ring
    rw [ap, if_pos rfl, mul_one] at e
    have c := cost_eq d (spreadOut_back d (b n).2)
    have p : 0 ≤ lightCost d (spreadOut (b n).1) := by rw [lightCost]; positivity
    rw [e] at c; linarith
  · let e : angles d := ⟨pack θ, pack_mem d hθ⟩
    have h := congrArg (fun z : angles d => z.1 (x, ⟨v, hv⟩)) (b.sum_repr e)
    have l : ∑ n, b.repr e n * (b n).1 (x, ⟨v, hv⟩) = θ x v := by
      rw [← pack_apply θ x ⟨v, hv⟩]
      have : (∑ n, b.repr e n • b n : angles d).1 (x, ⟨v, hv⟩) = ∑ n, b.repr e n * (b n).1 (x, ⟨v, hv⟩) := by
        simp [Submodule.coe_sum, PiLp.smul_apply]
      rw [← this]; exact h
    rw [← l]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [b.repr_apply_apply, ← spreadOut_on]
    congr 1
    show inner ℝ (b n).1 (pack θ) = _
    rw [inner_pair, spread_pack, pair_comm]

end Exists

variable {d} (W : Standing d)

/-- **The cost of light is a sum over its waves.** -/
theorem cost_of_waves {θ : S → Way → ℝ} (hθ : Back d θ) : lightCost d θ = 3 / 2 * ∑ n, W.μ n * pair θ (W.φ n) ^ 2 := by
  rw [cost_eq d hθ]
  congr 1
  have f : ∀ x, ∀ v ∈ ways, feel d θ x v = ∑ n, pair θ (W.φ n) * (W.μ n * W.φ n x v) := fun x v hv => by
    rw [feel_congr d (W.whole θ hθ) x hv, feel_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [feel_smul, W.wave n x v hv]
  calc pair θ (feel d θ) = ∑ x, ∑ v ∈ ways, ∑ n, pair θ (W.φ n) * W.μ n * (θ x v * W.φ n x v) := Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v hv => by
        rw [f x v hv, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
    _ = ∑ n, pair θ (W.φ n) * W.μ n * pair θ (W.φ n) := by
        rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        conv_rhs => rw [pair, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ = _ := Finset.sum_congr rfl fun n _ => by ring

theorem pair_of_waves {J θ : S → Way → ℝ} (hθ : Back d θ) : pair J θ = ∑ n, pair J (W.φ n) * pair θ (W.φ n) := by
  calc pair J θ = ∑ x, ∑ v ∈ ways, ∑ n, pair θ (W.φ n) * (J x v * W.φ n x v) := Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v hv => by
        conv_lhs => rw [W.whole θ hθ x v hv]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
    _ = ∑ n, pair θ (W.φ n) * pair J (W.φ n) := by
        rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [show pair J (W.φ n) = ∑ x, ∑ v ∈ ways, J x v * W.φ n x v from rfl, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ = _ := Finset.sum_congr rfl fun n _ => mul_comm _ _

/-! ## A current among the waves -/

/-- The angles that a current makes. -/
def answer (κ : ℝ) (J : S → Way → ℝ) (x : S) (v : Way) : ℝ := ∑ n, -(pair J (W.φ n) / (3 * κ * W.μ n)) * W.φ n x v

theorem answer_back (κ : ℝ) (J : S → Way → ℝ) : Back d (answer W κ J) := fun x v => by
  simp only [answer, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun n _ => by rw [W.back n x v]; ring

theorem answer_pair (κ : ℝ) (J : S → Way → ℝ) (m : Fin W.N) : pair (answer W κ J) (W.φ m) = -(pair J (W.φ m) / (3 * κ * W.μ m)) := by
  have e : pair (answer W κ J) (W.φ m) = ∑ n, -(pair J (W.φ n) / (3 * κ * W.μ n)) * pair (W.φ n) (W.φ m) := by
    simp only [pair, answer, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => by ring
  rw [e, Finset.sum_eq_single m (fun n _ hn => by rw [W.apart, if_neg hn, mul_zero]) fun h => absurd (Finset.mem_univ _) h, W.apart, if_pos rfl, mul_one]

/-- A current that does no work on what costs nothing. -/
def NoWork (J : S → Way → ℝ) : Prop := ∀ n, W.μ n = 0 → pair J (W.φ n) = 0

/-- **The least that light and a current cost together**: for each standing wave `−j²/(6κμ)`, and it is reached by `answer` alone among all waves that cost something. -/
theorem source_cost {κ : ℝ} (hκ : 0 < κ) {J : S → Way → ℝ} (hJ : NoWork W J) {θ : S → Way → ℝ} (hθ : Back d θ) :
    κ * lightCost d θ + pair J θ = -∑ n, pair J (W.φ n) ^ 2 / (6 * κ * W.μ n) + 3 / 2 * κ * ∑ n, W.μ n * (pair θ (W.φ n) - pair (answer W κ J) (W.φ n)) ^ 2 := by
  rw [cost_of_waves W hθ, pair_of_waves W hθ, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [answer_pair]
  rcases eq_or_ne (W.μ n) 0 with h | h
  · rw [h, hJ n h]; simp
  · field_simp; ring

theorem source_least {κ : ℝ} (hκ : 0 < κ) {J : S → Way → ℝ} (hJ : NoWork W J) {θ : S → Way → ℝ} (hθ : Back d θ) :
    -∑ n, pair J (W.φ n) ^ 2 / (6 * κ * W.μ n) ≤ κ * lightCost d θ + pair J θ ∧
      κ * lightCost d (answer W κ J) + pair J (answer W κ J) = -∑ n, pair J (W.φ n) ^ 2 / (6 * κ * W.μ n) := by
  refine ⟨?_, ?_⟩
  · rw [source_cost W hκ hJ hθ]
    have : 0 ≤ ∑ n, W.μ n * (pair θ (W.φ n) - pair (answer W κ J) (W.φ n)) ^ 2 := Finset.sum_nonneg fun n _ => mul_nonneg (W.pos n) (sq_nonneg _)
    have := mul_nonneg hκ.le this
    linarith
  · rw [source_cost W hκ hJ (answer_back W κ J)]; simp

/-- **Those angles obey Maxwell's equation** with the current as the source. -/
theorem source_maxwell {κ : ℝ} (hκ : 0 < κ) {J : S → Way → ℝ} (hB : Back d J) (hJ : NoWork W J) (x : S) {v : Way} (hv : v ∈ ways) : 3 * κ * feel d (answer W κ J) x v = -J x v := by
  rw [W.whole J hB x v hv, show answer W κ J = fun x v => ∑ n, -(pair J (W.φ n) / (3 * κ * W.μ n)) * W.φ n x v from rfl, feel_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [feel_smul, W.wave n x v hv]
  rcases eq_or_ne (W.μ n) 0 with h | h
  · rw [h, hJ n h]; simp
  · field_simp

theorem pair_add (J J' θ : S → Way → ℝ) : pair (fun x v => J x v + J' x v) θ = pair J θ + pair J' θ := by
  simp only [pair, add_mul, Finset.sum_add_distrib]

/-- **The force between two currents is in the waves that both touch**: what the two cost together, less what each costs alone, is `−Σ j j'/(3κμ)`. -/
theorem between (κ : ℝ) (J J' : S → Way → ℝ) :
    -∑ n, pair (fun x v => J x v + J' x v) (W.φ n) ^ 2 / (6 * κ * W.μ n) - -∑ n, pair J (W.φ n) ^ 2 / (6 * κ * W.μ n) - -∑ n, pair J' (W.φ n) ^ 2 / (6 * κ * W.μ n) =
      -∑ n, pair J (W.φ n) * pair J' (W.φ n) / (3 * κ * W.μ n) := by
  simp only [pair_add, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [show 6 * κ * W.μ n = 2 * (3 * κ * W.μ n) by ring]
  generalize 3 * κ * W.μ n = z
  rcases eq_or_ne z 0 with rfl | h
  · simp
  · field_simp; ring

/-! ## The charge -/

omit [Fintype S] in
/-- Angles that are only a turning of the sites cost nothing. -/
theorem turning_free (g : S → ℝ) : Back d (fun x v => g (x + d v) - g x) ∧ ∀ x u w, round d (fun x v => g (x + d v) - g x) x u w = 0 := by
  refine ⟨fun x v => ?_, fun x u w => ?_⟩
  · simp only [map_neg, add_neg_cancel_right]; ring
  · simp only [round, add_assoc, ← map_add, add_sub_cancel]; ring

/-- **A current does no work on a turning of the sites if the charge is kept**, as `charge_kept` has it. -/
theorem kept_no_work {J : S → Way → ℝ} (hB : Back d J) (h : ∀ x, ∑ v ∈ ways, J x v = 0) (g : S → ℝ) : pair J (fun x v => g (x + d v) - g x) = 0 := by
  have a : ∑ x, ∑ v ∈ ways, J x v * g x = 0 := Finset.sum_eq_zero fun x _ => by rw [← Finset.sum_mul, h, zero_mul]
  have b : ∑ x, ∑ v ∈ ways, J x v * g (x + d v) = -∑ x, ∑ v ∈ ways, J x v * g x := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (f := fun x v => J x v * g x), ← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun v => -v) (fun v => -v) (fun v hv => ways_neg v hv) (fun v hv => ways_neg v hv) (fun v _ => neg_neg v) (fun v _ => neg_neg v) fun v _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight (d v)) fun x => J x (-v) * g x, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [Equiv.coe_addRight, hB]; ring
  simp only [pair, mul_sub, Finset.sum_sub_distrib]
  rw [b, a]; ring

end RH.OneLagrangian

#print axioms RH.OneLagrangian.standing_waves
#print axioms RH.OneLagrangian.cost_of_waves
#print axioms RH.OneLagrangian.source_least
#print axioms RH.OneLagrangian.source_maxwell
#print axioms RH.OneLagrangian.between
#print axioms RH.OneLagrangian.kept_no_work
