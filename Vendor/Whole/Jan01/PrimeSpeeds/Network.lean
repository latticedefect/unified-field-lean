import Vendor.Whole.Jan01.PrimeSpeeds.Crystal
import Vendor.Whole.Dec26.QUE.HeckeSpheres
import Vendor.Whole.Dec24.GravityLaw.CoverJoins

/-!
# Hecke's operator as a walk: it goes out at the speed `(p − 1)/(p + 1)`, and Ramanujan's bound is the time dilation of that speed

Tom, 2027-01-01: "Prove it", of the walk in `Crystal.lean`, which was given by its distance alone: that it is the walk on the prime's own network, where Hecke's operator lives.

**What was there**, used by name. The `p + 1` covers of degree `p` and their sum, `coverOp p`, which is Hecke's operator `T_p` (`RH.GravityLaw.HoleLattice.coverOp_eq_heckeOp`); its law on the covers of degree `pᵏ` (`coverOp_coverSum`). The Hecke sphere of radius `k` round a point, the primitive covers of degree `pᵏ`, which are
the places at the distance `k` on the prime's network (`RH.QUE.heckeSphere`, `heckeSet`, with `card_heckeSet` and `cover_split`). The walk of the distance (`Crystal.mean`, `walk_speed`).

* **`hecke_step`**: one step to a cover chosen at random, Hecke's operator over `p + 1` (`heckeStep`), takes the mean over the sphere of radius `k` to `p/(p + 1)` of the next and `1/(p + 1)` of the one before. So Hecke's operator moves the spheres as the walk moves the distance.
* **`hecke_walk`**: `(T_p/(p + 1))ⁿ F (z) = Σ_k prob p n k · (the mean of F over the sphere of radius k round z)`, for every `F` of period one, every `n` and every `z`. The weights `prob p n k` are the chances of the walk of `Crystal.lean` to be at the distance `k`; they are not negative and add up to 1 (`prob_nonneg`, `prob_sum`).
* **`hecke_speed`**: so the mean distance of Hecke's walk over `n` goes to `(p − 1)/(p + 1)`, the speed of the prime.
* **`ramanujan_iff_dilation`**: Ramanujan's bound `|λ| ≤ 2√q` says that one step of the walk leaves a wave at most `√(1 − v²)`, the time dilation at the walk's own speed `v`. `wave_step`: on a Hecke wave `n` steps multiply by `(λ_p/(p + 1))ⁿ`.
* **`tree_step`**, **`tree_walk`**, **`tree_speed`**: on any tree in Mathlib's sense (`SimpleGraph.IsTree`) with `q + 1` neighbours at every place the plain walk has the same distance and the same speed. `nearer_unique`: of the neighbours of a place just one is nearer to the start.

**What it teaches.** The speed of a prime, `(p − 1)/(p + 1)`, is how fast its Hecke operator carries away from a point. The covers are solutions of Einstein's equations where the point is the shape of a Gowdy universe (`deg_isGowdySolution`): who passes at each step to one of the `p + 1` covers at random goes off at that speed. And Ramanujan's
bound is then a statement about that speed alone: of every wave above the constant a step leaves at most the share `√(1 − v²)`.

**Triviality check.** The drift of the walk on a regular tree and the expansion of `T_pⁿ` in spheres are classical. `ramanujan_iff_dilation` is `2√q/(q + 1) = √(1 − ((q − 1)/(q + 1))²)`; one direction was `RH.BoostRotation.decay_le_time_dilation`. New in the tree: that the walk, the spheres and the speed are one statement about `T_p`.

**What it is not.** A proof of Ramanujan's bound. The lattices one prime step apart are not built here as a graph of Mathlib: the distance `k` on the prime's network is the exponent of the primitive covers, as in `HeckeSpheres.lean`, and the two theorems, on `T_p` and on trees, meet in the one walk of the distance. Time dilation is the same formula, not a clock.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeSpeeds.Network

open Finset Filter Topology RH.PrimeSpeeds RH.PrimeSpeeds.Crystal RH.GravityLaw.HoleLattice RH.QUE RH.BilliardBound

/-! ## 1. The chance to be at the distance `k` -/

/-- The chance that the walk with `q + 1` neighbours is at the distance `k` after `n` steps. -/
def prob (q : ℝ) (n k : ℕ) : ℝ := mean q n (Pi.single k 1)

theorem prob_nonneg {q : ℝ} (hq : 0 < q) (n k : ℕ) : 0 ≤ prob q n k :=
  mean_nonneg hq n _ fun j => by rw [Pi.single_apply]; split_ifs <;> norm_num

theorem out_pow_congr (q : ℝ) : ∀ (n j : ℕ) (f g : ℕ → ℝ), (∀ k ≤ j + n, f k = g k) → (out q ^ n) f j = (out q ^ n) g j := by
  intro n
  induction n with
  | zero => exact fun j f g h => h j le_rfl
  | succ n ih =>
    intro j f g h
    rw [pow_succ']
    show out q ((out q ^ n) f) j = out q ((out q ^ n) g) j
    cases j with
    | zero => exact ih 1 f g fun k hk => h k (by omega)
    | succ j =>
      show (q * (out q ^ n) f (j + 2) + (out q ^ n) f j) / (q + 1) = (q * (out q ^ n) g (j + 2) + (out q ^ n) g j) / (q + 1)
      rw [ih (j + 2) f g fun k hk => h k (by omega), ih j f g fun k hk => h k (by omega)]

/-- The mean is the sum over the distances, each with its chance. -/
theorem mean_eq_sum (q : ℝ) (n : ℕ) (f : ℕ → ℝ) : mean q n f = ∑ k ∈ range (n + 1), prob q n k * f k := by
  have h : mean q n f = mean q n (∑ k ∈ range (n + 1), f k • (Pi.single k 1 : ℕ → ℝ)) := by
    refine out_pow_congr q n 0 _ _ fun k hk => ?_
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hk'; exact absurd (mem_range.2 (by omega)) hk'
  rw [h, mean, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl

theorem prob_sum {q : ℝ} (hq : 0 < q) (n : ℕ) : ∑ k ∈ range (n + 1), prob q n k = 1 := by
  have h := mean_eq_sum q n fun _ => 1
  rw [mean_const hq] at h
  simpa using h.symm

/-- One step out or back, on complex functions of the distance. -/
def outC (q : ℝ) (g : ℕ → ℂ) : ℕ → ℂ
  | 0 => g 1
  | k + 1 => (q * g (k + 2) + g k) / (q + 1)

theorem sum_outC (q : ℝ) (n : ℕ) (g : ℕ → ℂ) :
    ∑ k ∈ range (n + 1), (prob q n k : ℂ) * outC q g k = ∑ k ∈ range (n + 2), (prob q (n + 1) k : ℂ) * g k := by
  have hc : ((q : ℂ) + 1) = ((q + 1 : ℝ) : ℂ) := by push_cast; rfl
  have hr : ∀ k, (outC q g k).re = out q (fun j => (g j).re) k := fun k => by
    cases k with
    | zero => rfl
    | succ k => show ((q * g (k + 2) + g k) / ((q : ℂ) + 1)).re = (q * (g (k + 2)).re + (g k).re) / (q + 1); rw [hc, Complex.div_ofReal_re]; simp
  have hi : ∀ k, (outC q g k).im = out q (fun j => (g j).im) k := fun k => by
    cases k with
    | zero => rfl
    | succ k => show ((q * g (k + 2) + g k) / ((q : ℂ) + 1)).im = (q * (g (k + 2)).im + (g k).im) / (q + 1); rw [hc, Complex.div_ofReal_im]; simp
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.re_ofReal_mul, hr]
    rw [← mean_eq_sum, ← mean_succ, mean_eq_sum]
  · simp only [Complex.im_sum, Complex.im_ofReal_mul, hi]
    rw [← mean_eq_sum, ← mean_succ, mean_eq_sum]

/-! ## 2. Hecke's operator on the spheres -/

variable {F : ℂ → ℂ}

theorem sphere_low (p : ℕ) {k : ℕ} (hk : k < 2) (F : ℂ → ℂ) (z : ℂ) : heckeSphere p k F z = coverSum p k F z := by
  rw [coverSum_eq, heckeSphere, heckeSet, filter_true_of_mem]
  rintro ⟨i, b⟩ hx
  simp only [allCovers, mem_sigma, mem_range] at hx
  simp only [IsPrim]; omega

theorem coverOp_sub (p : ℕ) (G H : ℂ → ℂ) (z : ℂ) : coverOp p (fun w => G w - H w) z = coverOp p G z - coverOp p H z := by
  simp only [coverOp, sum_sub_distrib]; ring

theorem sphere_high {p : ℕ} (hp : 0 < p) (k : ℕ) (F : ℂ → ℂ) (z : ℂ) : heckeSphere p (k + 2) F z = coverSum p (k + 2) F z - coverSum p k F z := by
  rw [cover_split hp]; ring

/-- From the start one step of Hecke's operator gives the sphere of radius one. -/
theorem step_zero (p : ℕ) (F : ℂ → ℂ) (z : ℂ) : coverOp p (heckeSphere p 0 F) z = heckeSphere p 1 F z := by
  have e : heckeSphere p 0 F = F := funext fun w => by rw [sphere_low p (by norm_num), coverSum_zero]
  rw [e, sphere_low p (by norm_num), coverSum_one]

/-- From radius one: the sphere of radius two, and `p + 1` ways back. -/
theorem step_one (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : 0 < z.im) :
    coverOp p (heckeSphere p 1 F) z = heckeSphere p 2 F z + (p + 1) * heckeSphere p 0 F z := by
  have e : heckeSphere p 1 F = coverSum p 1 F := funext fun w => sphere_low p (by norm_num) F w
  rw [e, coverOp_coverSum hper hp hz 0, sphere_high hp, sphere_low p (by norm_num)]; ring

/-- From radius `k + 2`: the next sphere, and `p` times the one before. -/
theorem step_high (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : 0 < z.im) (k : ℕ) :
    coverOp p (heckeSphere p (k + 2) F) z = heckeSphere p (k + 3) F z + p * heckeSphere p (k + 1) F z := by
  have e : heckeSphere p (k + 2) F = fun w => coverSum p (k + 2) F w - coverSum p k F w := funext fun w => sphere_high hp k F w
  rw [e, coverOp_sub, coverOp_coverSum hper hp hz (k + 1), sphere_high hp (k + 1)]
  cases k with
  | zero =>
    have e0 : coverSum p 0 F = F := funext fun w => coverSum_zero p F w
    rw [e0, sphere_low p (by norm_num), ← coverSum_one]; ring
  | succ k => rw [coverOp_coverSum hper hp hz k, sphere_high hp k]; ring

/-- The mean of `F` over the Hecke sphere of radius `k` round `z`. -/
def avg (p k : ℕ) (F : ℂ → ℂ) (z : ℂ) : ℂ := heckeSphere p k F z / ((heckeSet p k).card : ℂ)

/-- **One step of the walk**: to one of the `p + 1` covers, each with the same chance. It is Hecke's operator over `p + 1`. -/
def heckeStep (p : ℕ) (F : ℂ → ℂ) (z : ℂ) : ℂ := coverOp p F z / (p + 1)

theorem card_zero (p : ℕ) : (heckeSet p 0).card = 1 := by
  have h : heckeSet p 0 = {⟨0, 0⟩} := by
    ext ⟨i, b⟩
    simp only [heckeSet, allCovers, mem_filter, mem_sigma, mem_range, mem_singleton, IsPrim]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩
      obtain rfl : i = 0 := by omega
      rw [pow_zero] at h2
      obtain rfl : b = 0 := by omega
      rfl
    · intro h; cases h; simp
  rw [h, card_singleton]

theorem avg_zero (p : ℕ) (F : ℂ → ℂ) (z : ℂ) : avg p 0 F z = F z := by
  rw [avg, card_zero, sphere_low p (by norm_num), coverSum_zero]; simp

theorem heckeStep_avg (p k : ℕ) (F : ℂ → ℂ) (z : ℂ) : heckeStep p (avg p k F) z = coverOp p (heckeSphere p k F) z / (((heckeSet p k).card : ℂ) * (p + 1)) := by
  simp only [heckeStep, avg, coverOp]; rw [← sum_div, ← add_div, div_div]

/-- **Hecke's operator moves the spheres as the walk moves the distance**: out with the chance `p/(p + 1)`, back with `1/(p + 1)`. -/
theorem hecke_step (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : 0 < z.im) (k : ℕ) :
    heckeStep p (avg p k F) z = outC p (fun j => avg p j F z) k := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hp1 : (p : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero p)
  have c0 := card_zero p
  have c : ∀ j, ((heckeSet p (j + 1)).card : ℂ) = (p + 1) * (p : ℂ) ^ j := fun j => by rw [card_heckeSet hp _ (by omega)]; push_cast; simp
  rw [heckeStep_avg]
  match k with
  | 0 => rw [step_zero, outC, avg, c0, c 0]; simp
  | 1 => rw [step_one hper hp hz, outC, avg, avg, c 0, c 1, c0]; push_cast; field_simp
  | k + 2 => rw [step_high hper hp hz, outC, avg, avg, c (k + 1), c (k + 2), c k]; push_cast; field_simp; ring

/-- **Hecke's operator, used `n` times, is the walk.** For every function of period one: the mean of `F` after `n` steps, each to one of the `p + 1` covers with the same chance, is the sum over `k` of the chance to be at the distance `k` times the mean of `F` over the Hecke sphere of radius `k`. -/
theorem hecke_walk (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) {p : ℕ} (hp : 0 < p) (n : ℕ) :
    ∀ z : ℂ, 0 < z.im → ((heckeStep p)^[n] F) z = ∑ k ∈ range (n + 1), (prob p n k : ℂ) * avg p k F z := by
  induction n with
  | zero => intro z _; simp [avg_zero, prob, mean_zero]
  | succ n ih =>
    intro z hz
    have hup : 0 < ((p : ℂ) * z).im := im_nat_mul hz hp
    have hdn : ∀ j : ℕ, 0 < ((z + j) / (p : ℂ)).im := fun j => im_div_nat (im_add_nat hz j) hp
    have e : heckeStep p ((heckeStep p)^[n] F) z = ∑ k ∈ range (n + 1), (prob p n k : ℂ) * heckeStep p (avg p k F) z := by
      simp only [heckeStep, coverOp]
      rw [ih _ hup, sum_congr rfl fun j _ => ih _ (hdn j), sum_comm, ← sum_add_distrib, sum_div]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_sum, ← mul_add, mul_div_assoc]
    rw [Function.iterate_succ_apply', e, sum_congr rfl fun k _ => by rw [hecke_step hper hp hz k]]
    exact sum_outC p n _

/-- The mean distance of Hecke's walk after `n` steps. -/
def heckeDist (p n : ℕ) : ℝ := ∑ k ∈ range (n + 1), prob p n k * k

/-- **Hecke's walk goes out at the speed of the prime**, `(p − 1)/(p + 1)`. -/
theorem hecke_speed {p : ℕ} (hp : p.Prime) : Tendsto (fun n : ℕ => heckeDist p n / n) atTop (𝓝 (spd (p : ℝ))) := by
  have e : ∀ n, heckeDist p n = mean p n Crystal.dist := fun n => (mean_eq_sum p n Crystal.dist).symm
  simp only [e]
  exact walk_speed (by exact_mod_cast hp.one_lt)

/-! ## 3. Ramanujan's bound is the time dilation of that speed -/

theorem dilation {q : ℝ} (hq : 0 < q) : √(1 - spd q ^ 2) = 2 * √q / (q + 1) := by
  have h1 : 0 < q + 1 := by linarith
  have e : 1 - spd q ^ 2 = (2 * √q / (q + 1)) ^ 2 := by
    rw [spd, div_pow, div_pow, mul_pow, Real.sq_sqrt hq.le]; field_simp; ring
  rw [e, Real.sqrt_sq (by positivity)]

/-- **Ramanujan's bound is the time dilation of the walk's speed**: `|λ| ≤ 2√q` exactly if one step of the walk, which multiplies the wave by `λ/(q + 1)`, leaves it no more than `√(1 − v²)`, `v` the speed of the walk. -/
theorem ramanujan_iff_dilation {q lam : ℝ} (hq : 0 < q) : |lam| ≤ 2 * √q ↔ |lam / (q + 1)| ≤ √(1 - spd q ^ 2) := by
  have h1 : 0 < q + 1 := by linarith
  rw [dilation hq, abs_div, abs_of_pos h1, div_le_div_iff_of_pos_right h1]

/-- On a Hecke wave `n` steps of the walk multiply by `(λ_p/(p + 1))ⁿ`. -/
theorem wave_step {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∀ z : ℂ, 0 < z.im → ((heckeStep p)^[n] ψ) z = (lam p / (p + 1)) ^ n * ψ z := by
  induction n with
  | zero => intro z _; simp
  | succ n ih =>
    intro z hz
    have hup : 0 < ((p : ℂ) * z).im := im_nat_mul hz hp.pos
    have hdn : ∀ j : ℕ, 0 < ((z + j) / (p : ℂ)).im := fun j => im_div_nat (im_add_nat hz j) hp.pos
    rw [Function.iterate_succ_apply', heckeStep, coverOp, ih _ hup, sum_congr rfl fun j _ => ih _ (hdn j), ← mul_sum, ← mul_add]
    have hw := wave_coverOp h hp hz
    rw [coverOp] at hw
    rw [hw, pow_succ]; ring

/-! ## 4. Any network without a closed loop -/

section Graph

variable {V : Type*} {G : SimpleGraph V}

/-- In a tree a place has one neighbour nearer to the start. -/
theorem nearer_unique (hG : G.IsTree) (o : V) {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b) (da : G.dist o a + 1 = G.dist o v) (db : G.dist o b + 1 = G.dist o v) : a = b := by
  obtain ⟨p, hp⟩ := hG.1.exists_walk_length_eq_dist o a
  obtain ⟨r, hr⟩ := hG.1.exists_walk_length_eq_dist o b
  have h1 : (p.concat ha.symm).IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist _ (by rw [SimpleGraph.Walk.length_concat, hp, da])
  have h2 : (r.concat hb.symm).IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist _ (by rw [SimpleGraph.Walk.length_concat, hr, db])
  have h := congrArg Subtype.val ((hG.2.subsingleton_path o v).elim ⟨_, h1⟩ ⟨_, h2⟩)
  exact (SimpleGraph.Walk.concat_inj h).1

theorem nearer_exists (hG : G.IsTree) (o : V) {v : V} (hv : v ≠ o) : ∃ a, G.Adj v a ∧ G.dist o a + 1 = G.dist o v := by
  obtain ⟨p, hp⟩ := hG.1.exists_walk_length_eq_dist v o
  cases p with
  | nil => exact absurd rfl hv
  | @cons _ a _ h p =>
    refine ⟨a, h, ?_⟩
    rw [SimpleGraph.Walk.length_cons] at hp
    have h1 := SimpleGraph.dist_le p
    have h2 := hG.dist_eq_dist_add_one_of_adj o h
    rw [SimpleGraph.dist_comm (u := o) (v := a), SimpleGraph.dist_comm (u := o) (v := v)] at *
    omega

variable [G.LocallyFinite]

/-- One step of the plain walk on a network: the mean over the neighbours. -/
def netStep (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (v : V) : ℝ := (∑ w ∈ G.neighborFinset v, f w) / G.degree v

/-- **On a tree with `q + 1` neighbours at every place the plain walk moves the distance as in `Crystal.out`.** -/
theorem tree_step (hG : G.IsTree) {q : ℕ} (hd : ∀ v, G.degree v = q + 1) (o : V) (f : ℕ → ℝ) (v : V) :
    netStep G (fun w => f (G.dist o w)) v = out q f (G.dist o v) := by
  classical
  have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
  rw [netStep, hd]
  push_cast
  by_cases hv : v = o
  · subst hv
    have e : ∀ w ∈ G.neighborFinset v, f (G.dist v w) = f 1 := fun w hw => by rw [SimpleGraph.dist_eq_one_iff_adj.2 ((G.mem_neighborFinset v w).1 hw)]
    rw [sum_congr rfl e, sum_const, SimpleGraph.card_neighborFinset_eq_degree, hd, SimpleGraph.dist_self]
    show _ = f 1
    rw [nsmul_eq_mul]; push_cast; field_simp
  · obtain ⟨a, ha, da⟩ := nearer_exists hG o hv
    have hmem : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).2 ha
    have e : ∀ w ∈ (G.neighborFinset v).erase a, f (G.dist o w) = f (G.dist o a + 2) := fun w hw => by
      obtain ⟨h1, h2⟩ := mem_erase.1 hw
      have h3 := (G.mem_neighborFinset v w).1 h2
      rcases hG.dist_eq_dist_add_one_of_adj o h3 with h | h
      · exact absurd (nearer_unique hG o h3 ha h.symm da) h1
      · rw [h, ← da]
    rw [← add_sum_erase _ _ hmem, sum_congr rfl e, sum_const, card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree, hd, ← da]
    show _ = (q * f (G.dist o a + 2) + f (G.dist o a)) / (q + 1)
    rw [nsmul_eq_mul, Nat.add_sub_cancel, add_comm]

/-- **The plain walk on any tree with `q + 1` neighbours is the walk of `Crystal.lean`**: the mean of a function of the distance after `n` steps. -/
theorem tree_walk (hG : G.IsTree) {q : ℕ} (hd : ∀ v, G.degree v = q + 1) (o : V) (n : ℕ) (f : ℕ → ℝ) :
    ((netStep G)^[n] fun w => f (G.dist o w)) o = mean q n f := by
  have h : ∀ (n : ℕ) (f : ℕ → ℝ), ((netStep G)^[n] fun w => f (G.dist o w)) = fun w => (out q ^ n) f (G.dist o w) := fun n => by
    induction n with
    | zero => intro f; rfl
    | succ n ih =>
      intro f
      rw [Function.iterate_succ_apply, show netStep G (fun w => f (G.dist o w)) = fun w => out q f (G.dist o w) from funext fun v => tree_step hG hd o f v, ih, pow_succ]
      rfl
  rw [h]; show (out q ^ n) f (G.dist o o) = _; rw [SimpleGraph.dist_self]; rfl

/-- **Its speed is that of `q`.** -/
theorem tree_speed (hG : G.IsTree) {q : ℕ} (hq : 1 < q) (hd : ∀ v, G.degree v = q + 1) (o : V) :
    Tendsto (fun n : ℕ => ((netStep G)^[n] fun w => (G.dist o w : ℝ)) o / n) atTop (𝓝 (spd (q : ℝ))) := by
  have e : ∀ n, ((netStep G)^[n] fun w => (G.dist o w : ℝ)) o = mean q n Crystal.dist := fun n => tree_walk hG hd o n Crystal.dist
  simp only [e]
  exact walk_speed (by exact_mod_cast hq)

end Graph

end RH.PrimeSpeeds.Network
