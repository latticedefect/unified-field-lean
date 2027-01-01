import Vendor.Whole.Dec30.ThesisDirac.OpenWays
import Vendor.Whole.Dec28.RadiationEntropy.SolidHarmonics

/-!
# Fourteen of the 24 ways see everything up to the quadrupole, and thirteen never do

The 24 ways `±e_μ ± e_ν` of the lattice (`RH.ThesisDirac.ways`) lie on the three-sphere of radius `√2`. They are three frames `fr 0`, `fr 1`, `fr 2` of four axes each, and every way of one frame stands at `60°` or `120°` to every way of another.

* `Sees A`: a polynomial of degree at most two that vanishes on `A` vanishes on the whole sphere. So its values on `A` fix it there.
* **`sees_iff`**: a set of ways that holds one whole frame sees everything up to the quadrupole exactly when it misses at most one axis of each of the other two frames.
* **`fourteen_see`**: so 8 + 3 + 3 = 14 ways are enough. **`thirteen_never`**: no 13 points of space are, on the lattice or off it. **`least_fourteen`**.
* `fourteen_is`: `14 = 1 + 4 + 9`, the harmonics of degree 0, 1 and 2 of `RH.RadiationEntropy.modes_count`.

**Why.** On a frame the even part of the function adds up to its trace (`fr_sum`), so its sums over the three frames are equal. One whole frame gives the odd part and the trace; then in each other frame the fourth axis is known from three.
With two axes of a frame missing, `(v·x)² − (w·x)²` is zero on all other ways, because the frames stand evenly to one another (`fr_cross`).

**What was there.** `RH.ThesisDirac.quad_inj`: all 24 ways fix a symmetric tensor; it is used here. That fourteen points are enough and are the least number is in Emad Mostaque's `FourteenEvents`
(https://github.com/emad-ii/physics), for the density and current of an 8 × 8 matrix. That the same number serves the functions on the sphere, and the rule with the frames, are ours.

**Triviality check.** That 14 is the least is a count of dimensions. The content is `sees_iff`. It does not settle the sets that hold no whole frame: many of those see everything too.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SphereWaves

open MvPolynomial RH.ThesisDirac RH.RadiationEntropy
attribute [-instance] Classical.decEq Classical.propDecidable

/-- A way as a point of space. -/
def pt (v : Fin 4 → ℤ) : Fin 4 → ℝ := fun i => v i

/-- The points `A` **see everything up to the quadrupole**: a polynomial of degree at most two that vanishes on them vanishes on the sphere of radius `√2`, on which the ways lie. -/
def Sees (A : Set (Fin 4 → ℝ)) : Prop :=
  ∀ p : Poly, p.totalDegree ≤ 2 → (∀ x ∈ A, eval x p = 0) → ∀ x : Fin 4 → ℝ, ∑ i, x i ^ 2 = 2 → eval x p = 0

/-- **The three frames**: the ways in the plane `{0, k + 1}` and in the plane of the other two directions. Each is four axes at right angles. -/
def fr (k : Fin 3) : Finset (Fin 4 → ℤ) := ways.filter fun v => v 0 = 0 ↔ v k.succ = 0

theorem fr_ways : ∀ v ∈ ways, ∃ k, v ∈ fr k := by decide +kernel
theorem fr_sub {k : Fin 3} {v : Fin 4 → ℤ} (h : v ∈ fr k) : v ∈ ways := (Finset.mem_filter.1 h).1
theorem fr_card : ∀ k, (fr k).card = 8 := by decide +kernel
theorem fr_neg : ∀ k, ∀ v ∈ fr k, -v ∈ fr k := by decide +kernel
theorem fr_pair : ∀ k (a b : Fin 4), ∑ v ∈ fr k, v a * v b = if a = b then 4 else 0 := by decide +kernel
/-- Two ways of one frame are on one axis or at right angles. -/
theorem fr_same : ∀ k, ∀ v ∈ fr k, ∀ w ∈ fr k, w = v ∨ w = -v ∨ ∑ i, v i * w i = 0 := by decide +kernel
/-- **The frames stand evenly to one another**: ways of two different frames have the product `±1`, the angle `60°` or `120°`. -/
theorem fr_cross : ∀ k l, k ≠ l → ∀ v ∈ fr k, ∀ w ∈ fr l, (∑ i, v i * w i) ^ 2 = 1 := by decide +kernel
theorem ways_sq : ∀ v ∈ ways, ∑ i, v i * v i = 2 := by decide +kernel

/-! ## Polynomials of degree two -/

/-- `x·H·x`. -/
def qf (H : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) : ℝ := ∑ a, ∑ b, H a b * (x a * x b)

theorem qf_pt (H : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℤ) : qf H (pt v) = quad H v := rfl

theorem qf_neg (H : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) : qf H (-x) = qf H x := by simp [qf]

theorem eval_one {p : Poly} (hp : p.IsHomogeneous 1) : ∃ b : Fin 4 → ℝ, ∀ x, eval x p = ∑ i, b i * x i := by
  have c : ∀ i, ∃ b : ℝ, pderiv i p = C b := fun i => ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous (Fin 4)).2 (by simpa using hp.pderiv (i := i)))⟩
  choose b hb using c
  refine ⟨b, fun x => ?_⟩
  have h := congrArg (eval x) (euler4 hp)
  simp only [hb, map_sum, map_mul, eval_X, eval_C, Nat.cast_one, one_mul] at h
  rw [← h]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem eval_two {p : Poly} (hp : p.IsHomogeneous 2) : ∃ H : Matrix (Fin 4) (Fin 4) ℝ, ∀ x, eval x p = qf H x := by
  have c := fun i => eval_one (by simpa using hp.pderiv (i := i) : (pderiv i p).IsHomogeneous 1)
  choose b hb using c
  refine ⟨fun i j => b i j / 2, fun x => ?_⟩
  have h := congrArg (eval x) (euler4 hp)
  simp only [hb, map_sum, map_mul, eval_X, eval_C] at h
  have e : qf (fun i j => b i j / 2) x = (∑ i, x i * ∑ j, b i j * x j) / 2 := by
    show ∑ i, ∑ j, b i j / 2 * (x i * x j) = _
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, h]; push_cast; ring

/-- On the sphere a polynomial of degree at most two is `b·x + x·H·x`, with `H` symmetric: 4 + 10 numbers. -/
theorem form_of {p : Poly} (hp : p.totalDegree ≤ 2) :
    ∃ (b : Fin 4 → ℝ) (H : Matrix (Fin 4) (Fin 4) ℝ), (∀ i j, H i j = H j i) ∧ ∀ x : Fin 4 → ℝ, ∑ i, x i ^ 2 = 2 → eval x p = ∑ i, b i * x i + qf H x := by
  obtain ⟨b, hb⟩ := eval_one (homogeneousComponent_isHomogeneous 1 p)
  obtain ⟨H, hH⟩ := eval_two (homogeneousComponent_isHomogeneous 2 p)
  set c := coeff 0 p with hc
  have e : p = homogeneousComponent 0 p + homogeneousComponent 1 p + homogeneousComponent 2 p := by
    have h3 : ∑ i ∈ Finset.range (p.totalDegree + 1), homogeneousComponent i p = ∑ i ∈ Finset.range 3, homogeneousComponent i p :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => homogeneousComponent_eq_zero i p (by simpa using hi)
    rw [sum_homogeneousComponent] at h3
    conv_lhs => rw [h3]
    simp [Finset.sum_range_succ]
  refine ⟨b, fun i j => (H i j + H j i) / 2 + if i = j then c / 2 else 0, fun i j => by simp only [eq_comm (a := i), add_comm (H i j)], fun x hx => ?_⟩
  have q : qf (fun i j => (H i j + H j i) / 2 + if i = j then c / 2 else 0) x = qf H x + c := by
    have h1 : c = c / 2 * ∑ i, x i ^ 2 := by rw [hx]; ring
    conv_rhs => rw [h1]
    simp only [qf, Fin.sum_univ_four]; simp; ring
  have e' := congrArg (eval x) e
  rw [q, e']
  simp only [map_add, hb, hH, homogeneousComponent_zero, eval_C]; ring

/-- The sum of `x·H·x` over a frame is four times the trace, the same for the three. -/
theorem fr_sum (H : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 3) : ∑ v ∈ fr k, quad H v = 4 * ∑ a, H a a := by
  have f : ∀ a b, ∑ v ∈ fr k, ((v a : ℝ) * v b) = if a = b then 4 else 0 := fun a b => by exact_mod_cast fr_pair k a b
  simp only [quad]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := fr k), ← Finset.mul_sum, f]
  simp [Finset.mul_sum, mul_comm]

/-! ## Which ways are enough -/

/-- `A` misses the axis of `v`. -/
def Misses (A : Finset (Fin 4 → ℤ)) (v : Fin 4 → ℤ) : Prop := v ∉ A ∧ -v ∉ A

theorem pt_sq {v : Fin 4 → ℤ} (h : v ∈ ways) : ∑ i, pt v i ^ 2 = 2 := by
  have := ways_sq v h
  simp only [pt, sq]; exact_mod_cast this

theorem pt_neg (v : Fin 4 → ℤ) : pt (-v) = -pt v := by funext i; simp [pt]

/-- **Which ways see everything up to the quadrupole**: a set of ways with one whole frame does exactly when it misses at most one axis of each other frame. -/
theorem sees_iff {k : Fin 3} {A : Finset (Fin 4 → ℤ)} (hk : fr k ⊆ A) (hA : A ⊆ ways) :
    Sees (pt '' A) ↔ ∀ l, l ≠ k → ∀ v ∈ fr l, ∀ w ∈ fr l, Misses A v → Misses A w → w = v ∨ w = -v := by
  constructor
  · intro h l hl v hv w hw mv mw
    by_contra hne
    push Not at hne
    have o : ∑ i, v i * w i = 0 := ((fr_same l v hv w hw).resolve_left hne.1).resolve_left hne.2
    let L : (Fin 4 → ℤ) → Poly := fun u => ∑ i, C (u i : ℝ) * X i
    have Lh : ∀ u, (L u).IsHomogeneous 1 := fun u => IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_C (Fin 4) (u i : ℝ)).mul (isHomogeneous_X ℝ i)
    have Le : ∀ u z, eval (pt z) (L u) = ((∑ i, u i * z i : ℤ) : ℝ) := fun u z => by simp [L, pt]
    have hz := h (L v ^ 2 - L w ^ 2) ?_ ?_ (pt v) (pt_sq (fr_sub hv))
    · have hv2 := ways_sq v (fr_sub hv)
      have o' : ∑ i, w i * v i = 0 := by rw [← o]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [map_sub, map_pow, map_pow, Le, Le, hv2, o'] at hz
      norm_num at hz
    · exact ((((Lh v).pow 2).sub ((Lh w).pow 2)).totalDegree_le)
    · rintro _ ⟨z, hz, rfl⟩
      have hz : z ∈ A := hz
      obtain ⟨m, hm⟩ := fr_ways z (hA hz)
      rw [map_sub, map_pow, map_pow, Le, Le]
      by_cases hlm : l = m
      · subst hlm
        have t : ∀ u ∈ fr l, Misses A u → ∑ i, u i * z i = 0 := fun u hu mu =>
          ((fr_same l u hu z hm).resolve_left fun e => mu.1 (e ▸ hz)).resolve_left fun e => mu.2 (e ▸ hz)
        rw [t v hv mv, t w hw mw]; simp
      · have a := fr_cross l m hlm v hv z hm
        have b := fr_cross l m hlm w hw z hm
        have a' : ((∑ i, v i * z i : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast a
        have b' : ((∑ i, w i * z i : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast b
        rw [a', b', sub_self]
  · intro h p hp h0
    obtain ⟨b, H, hs, hf⟩ := form_of hp
    have z : ∀ v ∈ A, ∑ i, b i * pt v i + quad H v = 0 := fun v hv => by rw [← qf_pt, ← hf _ (pt_sq (hA hv))]; exact h0 _ ⟨v, hv, rfl⟩
    have n : ∀ v, ∑ i, b i * pt (-v) i = -∑ i, b i * pt v i := fun v => by simp [pt_neg]
    have qn : ∀ v, quad H (-v) = quad H v := fun v => by rw [← qf_pt, pt_neg, qf_neg, qf_pt]
    have on : ∀ v ∈ fr k, ∑ i, b i * pt v i = 0 ∧ quad H v = 0 := fun v hv => by
      have h1 := z v (hk hv)
      have h2 := z (-v) (hk (fr_neg k v hv))
      rw [n, qn] at h2
      constructor <;> linarith
    have b0 : ∀ a, b a = 0 := fun a => by
      have f : ∀ i, ∑ v ∈ fr k, ((v i : ℝ) * v a) = if i = a then 4 else 0 := fun i => by exact_mod_cast fr_pair k i a
      have h1 : ∑ v ∈ fr k, (∑ i, b i * pt v i) * (v a : ℝ) = 4 * b a := by
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        simp only [pt, ← Finset.mul_sum, f]
        simp [mul_comm]
      rw [Finset.sum_eq_zero fun v hv => by rw [(on v hv).1, zero_mul]] at h1
      linarith
    have z' : ∀ v ∈ A, quad H v = 0 := fun v hv => by simpa [b0] using z v hv
    have tr : ∑ a, H a a = 0 := by
      have := fr_sum H k
      rw [Finset.sum_eq_zero fun v hv => (on v hv).2] at this; linarith
    have all : ∀ v ∈ ways, quad H v = 0 := fun v hv => by
      obtain ⟨l, hl⟩ := fr_ways v hv
      by_cases hlk : l = k
      · subst hlk; exact (on v hl).2
      by_cases mv : v ∈ A
      · exact z' v mv
      by_cases mv' : -v ∈ A
      · rw [← qn]; exact z' _ mv'
      have s := fr_sum H l
      rw [tr, mul_zero] at s
      have hne : v ≠ -v := by
        intro e
        have := ways_sq v hv
        have v0 : ∀ i, v i = 0 := fun i => by have := congrFun e i; simp only [Pi.neg_apply] at this; omega
        simp [v0] at this
      have sub : ∑ u ∈ ({v, -v} : Finset (Fin 4 → ℤ)), quad H u = ∑ u ∈ fr l, quad H u := by
        refine Finset.sum_subset (fun u hu => ?_) fun u hu hu' => ?_
        · rcases Finset.mem_insert.1 hu with rfl | hu
          · exact hl
          · rw [Finset.mem_singleton.1 hu]; exact fr_neg l v hl
        · by_cases h1 : u ∈ A
          · exact z' u h1
          by_cases h2 : -u ∈ A
          · rw [← qn]; exact z' _ h2
          exact absurd (by rcases h l hlk v hl u hu ⟨mv, mv'⟩ ⟨h1, h2⟩ with e | e <;> simp [e]) hu'
      rw [Finset.sum_pair hne, qn, s] at sub
      linarith
    have H0 := quad_inj hs all
    intro x hx
    rw [hf x hx, H0]; simp [b0, qf]

/-- A whole frame and three axes of each of the other two, one way from each. -/
def fourteen : Finset (Fin 4 → ℤ) := fr 0 ∪ {![1, 0, 1, 0], ![1, 0, -1, 0], ![0, 1, 0, 1], ![1, 0, 0, 1], ![1, 0, 0, -1], ![0, 1, 1, 0]}

theorem fourteen_card : fourteen.card = 14 := by decide +kernel

/-- **Fourteen ways are enough.** -/
theorem fourteen_see : Sees (pt '' fourteen) := by
  refine (sees_iff (k := 0) (by decide +kernel) (by decide +kernel)).2 ?_
  unfold Misses
  decide +kernel

/-! ## Thirteen are not -/

/-- The fourteen functions: four linear and ten of degree two. -/
def mono : Fin 14 → Poly := ![X 0, X 1, X 2, X 3, X 0 * X 0, X 1 * X 1, X 2 * X 2, X 3 * X 3, X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3, X 2 * X 3]

theorem mono_deg (j : Fin 14) : (mono j).totalDegree ≤ 2 := by
  have o : ∀ i : Fin 4, (X i : Poly).totalDegree ≤ 2 := fun i => by rw [totalDegree_X]; norm_num
  have t : ∀ i k : Fin 4, (X i * X k : Poly).totalDegree ≤ 2 := fun i k => (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])
  fin_cases j <;> first | exact o _ | exact t _ _

/-- **No thirteen points see everything up to the quadrupole**, ways of the lattice or not. -/
theorem thirteen_never (A : Finset (Fin 4 → ℝ)) (h : A.card ≤ 13) : ¬Sees A := fun hs => by
  let L : (Fin 14 → ℝ) →ₗ[ℝ] (A → ℝ) := LinearMap.pi fun x => ∑ j, eval x.1 (mono j) • LinearMap.proj j
  have hk : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega)
  obtain ⟨t, ht, t0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  set p : Poly := ∑ j, C (t j) * mono j with hp
  have ev : ∀ x, eval x p = ∑ j, eval x (mono j) * t j := fun x => by simp [hp, mul_comm]
  have d : p.totalDegree ≤ 2 := (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact mono_deg j))
  have z := hs p d fun x hx => by
    have := congrFun (LinearMap.mem_ker.1 ht) ⟨x, hx⟩
    rw [ev]; simpa [L] using this
  have w : ∀ v ∈ ways, t 0 * v 0 + t 1 * v 1 + t 2 * v 2 + t 3 * v 3 = 0 ∧
      quad !![t 4, t 8 / 2, t 9 / 2, t 10 / 2; t 8 / 2, t 5, t 11 / 2, t 12 / 2; t 9 / 2, t 11 / 2, t 6, t 13 / 2; t 10 / 2, t 12 / 2, t 13 / 2, t 7] v = 0 := fun v hv => by
    have h1 := z (pt v) (pt_sq hv)
    have h2 := z (pt (-v)) (pt_sq (ways_neg v hv))
    rw [ev] at h1 h2
    simp [Fin.sum_univ_succ, mono, pt] at h1 h2
    constructor
    · linarith
    · simp [quad, Fin.sum_univ_four]; linarith
  have H0 := quad_inj (by intro μ ν; fin_cases μ <;> fin_cases ν <;> rfl) fun v hv => (w v hv).2
  have l : ∀ a b c d : ℤ, ![a, b, c, d] ∈ ways → t 0 * a + t 1 * b + t 2 * c + t 3 * d = 0 := fun a b c d hv => (w _ hv).1
  have l1 := l 1 1 0 0 (by decide); have l2 := l 1 (-1) 0 0 (by decide); have l3 := l 0 0 1 1 (by decide); have l4 := l 0 0 1 (-1) (by decide)
  push_cast at l1 l2 l3 l4
  have e := fun i j => congrFun (congrFun H0 i) j
  have e00 := e 0 0; have e11 := e 1 1; have e22 := e 2 2; have e33 := e 3 3; have e01 := e 0 1; have e02 := e 0 2; have e03 := e 0 3
  have e12 := e 1 2; have e13 := e 1 3; have e23 := e 2 3
  simp at e00 e11 e22 e33 e01 e02 e03 e12 e13 e23
  refine t0 (funext fun j => ?_)
  fin_cases j <;> simp <;> linarith

/-- **Fourteen is the least number of points that see everything up to the quadrupole.** -/
theorem least_fourteen : IsLeast {n | ∃ A : Finset (Fin 4 → ℝ), A.card = n ∧ Sees A} 14 := by
  have inj : Function.Injective pt := fun u v h => funext fun i => by have := congrFun h i; simpa [pt] using this
  refine ⟨⟨fourteen.map ⟨pt, inj⟩, by rw [Finset.card_map, fourteen_card], by rw [Finset.coe_map]; exact fourteen_see⟩, ?_⟩
  rintro n ⟨A, rfl, h⟩
  by_contra hn
  exact thirteen_never A (by omega) h

/-- `14 = 1 + 4 + 9`: one constant, four dipoles, nine quadrupoles. -/
theorem fourteen_is : Module.finrank ℝ (Har 0) + Module.finrank ℝ (Har 1) + Module.finrank ℝ (Har 2) = 14 := by simp only [modes_count]; norm_num

end RH.SphereWaves
