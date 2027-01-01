import Vendor.Whole.Jan01.SphereWaves.SpinCount

/-!
# Light and the graviton among the waves of every spin

`SpinCount.lean` counts the massless waves of spin `n/2` on the three-sphere: `ν² − s²`. Here are the cases `s = 1` and `s = 2`, with the field equations that the tree already has.

* `sd F`: the three numbers of the self-dual half of a field `F_ij`. **`sd_chain`**: if `F` obeys Maxwell's equations, they obey the equation of spin one.
* **`light_mem`**: so the field of every mode of light of `RH.RadiationEntropy.lightModes` is a wave of spin one. **`hand_dark`**: of a left-handed mode nothing is seen in this half.
  **`light_onto`**: every wave of spin one is the field of two right-handed modes, one for its real and one for its imaginary part, and of only one such pair. **`spin_one_count`** gives back `light_count_hand`.
* `Curv R`: the symmetries of a curvature without matter, `R_ijkl`. **`curv_chain`**: its self-dual half is a wave of spin two. Gravity is light taken twice: for each choice of the second pair of indices the first pair is a field that obeys Maxwell's equations.
* `riem h`: the curvature of a small change `h_ij` of the metric of flat space. **`graviton_mem`**: if `h` solves Einstein's weak equations in empty space, the curvature is in `spinModes 4 l`.
* **`ripple_graviton`**: one such `h` with such a curvature at every frequency, written out.
* **`graviton_count`**: there are `(l + 1)(l + 5) = ν² − 4` of them for one hand at the frequency `ν = l + 3`. So the lowest graviton of a closed universe has the frequency 3, and there are five of it. `four_spins`: all four counts in one line.

**What it teaches.** The number of waves of a closed universe is that of its points in phase space, `ν²`, less what the spin takes, `s²`. Half a turn more of spin moves the lowest frequency up by one half.

**What was there.** `RH.RadiationEntropy.light_count_hand`, `curl_curl`, `electric`, `bianchi`; for plane waves in flat space the graviton's two polarisations, `RH.GravityLaw.Linearised.finrank_graviton`. The count on the sphere was missing.
The idea that the three counts are one formula came with the scout's reading of `Vacuum.lean` in https://github.com/emad-ii/physics.

**Not here.** That every wave of spin two is the curvature of some `h`. And the frequency is that of the curvature with its weight, as in `spin_scaling`; the change `h` of the metric itself feels the growth of the universe.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SphereWaves

open MvPolynomial SpherePacking RH.RadiationEntropy

/-! ## The self-dual half of a field -/

/-- **The self-dual half** of an antisymmetric `F_ij`, as the three components of a spinor with two indices. -/
def sd (F : Fin 4 → Fin 4 → CPoly) : Fin 3 → CPoly := ![(F 0 1 + F 2 3) - ic * (F 0 2 + F 3 1), -(F 0 3 + F 1 2), -(F 0 1 + F 2 3) - ic * (F 0 2 + F 3 1)]

theorem pd_ic (i : Fin 4) (p : CPoly) : pderiv i (ic * p) = ic * pderiv i p := pderiv_C_mul

/-- **Maxwell's equations are the equation of spin one.** -/
theorem sd_chain {F : Fin 4 → Fin 4 → CPoly} (anti : ∀ i j, F i j = -F j i) (closed : ∀ a b c, pderiv a (F b c) + pderiv b (F c a) + pderiv c (F a b) = 0)
    (co : ∀ j, ∑ i, pderiv i (F i j) = 0) : Chain (n := 2) (sd F) := by
  have z : ∀ i, F i i = 0 := fun i => self_eq_neg.1 (anti i i)
  have d0 := co 0; have d1 := co 1; have d2 := co 2; have d3 := co 3
  have b1 := closed 0 2 3; have b2 := closed 0 3 1; have b3 := closed 0 1 2; have b0 := closed 1 2 3
  simp only [Fin.sum_univ_four, z, anti 1 0, anti 2 0, anti 3 0, anti 2 1, anti 3 1, anti 3 2, map_neg, map_zero] at d0 d1 d2 d3 b0 b1 b2 b3
  have s := ic_sq
  intro k a
  fin_cases k <;> fin_cases a
  · show nab 0 0 ((F 0 1 + F 2 3) - ic * (F 0 2 + F 3 1)) + nab 0 1 (-(F 0 3 + F 1 2)) = 0
    simp only [nab_00, nab_01, anti 3 1, map_add, map_sub, map_neg, pd_ic]
    linear_combination d1 - ic * d2 + b1 - ic * b2 - (pderiv 3 (F 0 2) - pderiv 3 (F 1 3)) * s
  · show nab 1 0 ((F 0 1 + F 2 3) - ic * (F 0 2 + F 3 1)) + nab 1 1 (-(F 0 3 + F 1 2)) = 0
    simp only [nab_10, nab_11, anti 3 1, map_add, map_sub, map_neg, pd_ic]
    linear_combination -ic * d0 - d3 + ic * b0 - b3 - (pderiv 1 (F 0 2) - pderiv 1 (F 1 3)) * s
  · show nab 0 0 (-(F 0 3 + F 1 2)) + nab 0 1 (-(F 0 1 + F 2 3) - ic * (F 0 2 + F 3 1)) = 0
    simp only [nab_00, nab_01, anti 3 1, map_add, map_sub, map_neg, pd_ic]
    linear_combination ic * d0 - d3 - ic * b0 - b3 - (pderiv 1 (F 0 2) - pderiv 1 (F 1 3)) * s
  · show nab 1 0 (-(F 0 3 + F 1 2)) + nab 1 1 (-(F 0 1 + F 2 3) - ic * (F 0 2 + F 3 1)) = 0
    simp only [nab_10, nab_11, anti 3 1, map_add, map_sub, map_neg, pd_ic]
    linear_combination -d1 - ic * d2 - b1 - ic * b2 + (pderiv 3 (F 0 2) - pderiv 3 (F 1 3)) * s

theorem hom_ic {l : ℕ} {p : CPoly} (h : p.IsHomogeneous l) : (ic * p).IsHomogeneous l := by simpa using (isHomogeneous_C (Fin 4) Complex.I).mul h

theorem sd_hom {l : ℕ} {F : Fin 4 → Fin 4 → CPoly} (h : ∀ i j, (F i j).IsHomogeneous l) (k : Fin 3) : (sd F k).IsHomogeneous l := by
  have a := (h 0 1).add (h 2 3)
  have b := hom_ic ((h 0 2).add (h 3 1))
  fin_cases k
  · exact a.sub b
  · exact ((h 0 3).add (h 1 2)).neg
  · exact a.neg.sub b

/-! ## Spin one is light -/

/-- The self-dual half of the field of a potential. -/
def lightS (V : Fin 4 → Poly) : Fin 3 → CPoly := sd fun i j => toC (field V i j)

/-- **The field of a mode of light is a wave of spin one.** -/
theorem light_mem {l : ℕ} {V : Fin 4 → Poly} (h : V ∈ lightModes (l + 1)) : lightS V ∈ spinModes 2 l := by
  have c : Chain (n := 2) (lightS V) := sd_chain (fun i j => by rw [field_anti, map_neg])
    (fun a b c => by simp only [toC_pd, ← map_add, bianchi, map_zero]) fun j => by simp only [toC_pd, ← map_sum, h.2.2 j, map_zero]
  have hom : ∀ i j, (field V i j).IsHomogeneous l := fun i j => (by simpa using (h.1 j).pderiv (i := i) : (pderiv i (V j)).IsHomogeneous l).sub (by simpa using (h.1 i).pderiv (i := j))
  exact ⟨fun k => sd_hom (fun i j => IsHomogeneous.map (hom i j) _) k, c, fun k => wave_of_chain (by norm_num) c k⟩

theorem rsq_ne : rsq ≠ 0 := fun h => by
  have := eval_rsq (x := Pi.single 0 1) (by simp [Fin.sum_univ_four])
  rw [h, map_zero] at this; exact zero_ne_one this

/-- **A hand of light fills one half of the field only**: `F_jk = −s F_0i` for the hand `s`. -/
theorem hand_half {l : ℕ} {s : ℝ} (hs : s * s = 1) {V : Fin 4 → Poly} (h : V ∈ hand l s) :
    field V 2 3 + C s * field V 0 1 = 0 ∧ field V 3 1 + C s * field V 0 2 = 0 ∧ field V 1 2 + C s * field V 0 3 = 0 := by
  obtain ⟨hV, hc⟩ := mem_hand.1 h
  have a := field_anti V
  have z : ∀ i, field V i i = 0 := fun i => self_eq_neg.1 (a i i)
  have e : ∀ i, curl V i = C s * ∑ j, X j * field V j i := fun i => by
    rw [electric hV, hc, Pi.smul_apply, smul_eq_C_mul, C_mul, C_add, C_1]; ring
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  rw [curl_0] at e0; rw [curl_1] at e1; rw [curl_2] at e2; rw [curl_3] at e3
  simp only [cyc, Fin.sum_univ_four, z, a 1 0, a 2 0, a 3 0, a 2 1, a 3 1, a 3 2] at e0 e1 e2 e3
  have r : rsq = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 := by simp [rsq, radialPolynomial, Fin.sum_univ_four]
  have k : ∀ p : Poly, rsq * p = 0 → p = 0 := fun p hp => (mul_eq_zero.1 hp).resolve_left rsq_ne
  rcases mul_self_eq_one_iff.1 hs with rfl | rfl
  · rw [C_1] at e0 e1 e2 e3 ⊢
    refine ⟨k _ ?_, k _ ?_, k _ ?_⟩ <;> rw [r] <;> try simp only [a 3 1]
    · linear_combination X 1 * e0 - X 0 * e1 + X 3 * e2 - X 2 * e3
    · linear_combination X 2 * e0 - X 0 * e2 + X 1 * e3 - X 3 * e1
    · linear_combination X 3 * e0 - X 0 * e3 - X 1 * e2 + X 2 * e1
  · rw [C_neg, C_1] at e0 e1 e2 e3 ⊢
    refine ⟨k _ ?_, k _ ?_, k _ ?_⟩ <;> rw [r] <;> try simp only [a 3 1]
    · linear_combination X 1 * e0 - X 0 * e1 - X 3 * e2 + X 2 * e3
    · linear_combination X 2 * e0 - X 0 * e2 - X 1 * e3 + X 3 * e1
    · linear_combination X 3 * e0 - X 0 * e3 + X 1 * e2 - X 2 * e1

/-- **The left hand is dark in this half.** -/
theorem hand_dark {l : ℕ} {V : Fin 4 → Poly} (h : V ∈ hand l 1) : lightS V = 0 := by
  obtain ⟨h1, h2, h3⟩ := hand_half (by norm_num) h
  have t : ∀ p q : Poly, p + C 1 * q = 0 → toC q + toC p = 0 := fun p q e => by rw [← map_add, ← map_zero toC, ← e, C_1]; congr 1; ring
  funext k
  fin_cases k
  · show (toC _ + toC _) - ic * (toC _ + toC _) = 0
    rw [t _ _ h1, t _ _ h2]; ring
  · show -(toC _ + toC _) = 0
    rw [t _ _ h3, neg_zero]
  · show -(toC _ + toC _) - ic * (toC _ + toC _) = 0
    rw [t _ _ h1, t _ _ h2]; ring

/-- A complex polynomial with real parts zero is zero. -/
theorem re_im_zero {a b : Poly} (h : toC a + ic * toC b = 0) : a = 0 ∧ b = 0 := by
  have k : ∀ d, coeff d a = 0 ∧ coeff d b = 0 := fun d => by
    have := congrArg (coeff d) h
    rw [coeff_add, coeff_C_mul, toC, coeff_map, coeff_map, coeff_zero] at this
    simpa [Complex.ext_iff] using this
  exact ⟨MvPolynomial.ext _ _ fun d => by simpa using (k d).1, MvPolynomial.ext _ _ fun d => by simpa using (k d).2⟩

/-- A right-handed mode whose self-dual half is zero is zero. -/
theorem hand_zero {l : ℕ} {V : Fin 4 → Poly} (h : V ∈ hand l (-1)) (h1 : field V 0 1 + field V 2 3 = 0) (h2 : field V 0 2 + field V 3 1 = 0) (h3 : field V 0 3 + field V 1 2 = 0) : V = 0 := by
  obtain ⟨g1, g2, g3⟩ := hand_half (by norm_num) h
  rw [C_neg, C_1] at g1 g2 g3
  have a := field_anti V
  have two : ∀ p : Poly, p + p = 0 → p = 0 := fun p hp => by
    have : (2 : Poly) * p = 0 := by linear_combination hp
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have f01 : field V 0 1 = 0 := two _ (by linear_combination h1 - g1)
  have f02 : field V 0 2 = 0 := two _ (by linear_combination h2 - g2)
  have f03 : field V 0 3 = 0 := two _ (by linear_combination h3 - g3)
  have f23 : field V 2 3 = 0 := by linear_combination h1 - f01
  have f31 : field V 3 1 = 0 := by linear_combination h2 - f02
  have f12 : field V 1 2 = 0 := by linear_combination h3 - f03
  have all : ∀ i j, field V i j = 0 := fun i j => by
    have z : ∀ i, field V i i = 0 := fun i => self_eq_neg.1 (a i i)
    have n : ∀ i j, field V i j = 0 → field V j i = 0 := fun i j h => by rw [a j i, h, neg_zero]
    fin_cases i <;> fin_cases j
    exacts [z 0, f01, f02, f03, n 0 1 f01, z 1, f12, n 3 1 f31, n 0 2 f02, n 1 2 f12, z 2, f23, n 0 3 f03, f31, n 2 3 f23, z 3]
  funext i
  have e := electric h.1 i
  simp only [all, mul_zero, Finset.sum_const_zero] at e
  refine (mul_eq_zero.1 e.symm).resolve_left fun e' => ?_
  rw [← C_1, ← C_add, C_eq_zero] at e'
  exact absurd e' (by positivity)

theorem toC_smul (r : ℝ) (p : Poly) : toC (r • p) = r • toC p := by
  rw [smul_eq_C_mul, map_mul, toC, map_C, show r • map (algebraMap ℝ ℂ) p = (r : ℂ) • map (algebraMap ℝ ℂ) p from rfl, smul_eq_C_mul]; rfl

theorem lightS_add (V W : Fin 4 → Poly) : lightS (V + W) = lightS V + lightS W := by
  funext k
  fin_cases k <;> simp [lightS, sd, field_add] <;> ring

theorem lightS_smul (r : ℝ) (V : Fin 4 → Poly) : lightS (r • V) = r • lightS V := by
  have m : ∀ (p : CPoly), ic * (r • p) = r • (ic * p) := fun p => mul_smul_comm _ _ _
  funext k
  fin_cases k <;> simp only [lightS, sd, field_smul, toC_smul, Pi.smul_apply, ← smul_add, m, ← smul_sub, ← smul_neg] <;> rfl

/-- Two right-handed modes of light make a wave of spin one: the field of the first plus `i` times that of the second. -/
def pairMap (l : ℕ) : (hand (l + 1) (-1) × hand (l + 1) (-1)) →ₗ[ℝ] spinModes 2 l where
  toFun p := ⟨lightS p.1 + Complex.I • lightS p.2, add_mem (light_mem p.1.2.1) (Submodule.smul_mem _ _ (light_mem p.2.2.1))⟩
  map_add' p q := Subtype.ext (by
    show lightS (p.1.1 + q.1.1) + Complex.I • lightS (p.2.1 + q.2.1) = (lightS p.1 + Complex.I • lightS p.2) + (lightS q.1 + Complex.I • lightS q.2)
    rw [lightS_add, lightS_add, smul_add]; abel)
  map_smul' r p := Subtype.ext (by
    show lightS (r • p.1.1) + Complex.I • lightS (r • p.2.1) = r • (lightS p.1 + Complex.I • lightS p.2)
    rw [lightS_smul, lightS_smul, smul_add, smul_comm])

theorem pairMap_inj (l : ℕ) : Function.Injective (pairMap l) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨⟨V, hV⟩, ⟨W, hW⟩⟩ h
  have h : lightS V + Complex.I • lightS W = 0 := congrArg Subtype.val h
  have h0 : (toC (field V 0 1) + toC (field V 2 3)) - ic * (toC (field V 0 2) + toC (field V 3 1)) + ic * ((toC (field W 0 1) + toC (field W 2 3)) - ic * (toC (field W 0 2) + toC (field W 3 1))) = 0 := by
    have := congrFun h 0; rwa [Pi.add_apply, Pi.smul_apply, smul_eq_C_mul] at this
  have h1 : -(toC (field V 0 3) + toC (field V 1 2)) + ic * -(toC (field W 0 3) + toC (field W 1 2)) = 0 := by
    have := congrFun h 1; rwa [Pi.add_apply, Pi.smul_apply, smul_eq_C_mul] at this
  have h2 : -(toC (field V 0 1) + toC (field V 2 3)) - ic * (toC (field V 0 2) + toC (field V 3 1)) + ic * (-(toC (field W 0 1) + toC (field W 2 3)) - ic * (toC (field W 0 2) + toC (field W 3 1))) = 0 := by
    have := congrFun h 2; rwa [Pi.add_apply, Pi.smul_apply, smul_eq_C_mul] at this
  have s := ic_sq
  have two : ∀ p : CPoly, 2 * p = 0 → p = 0 := fun p hp => (mul_eq_zero.1 hp).resolve_left two_ne_zero
  obtain ⟨a1, b1⟩ := re_im_zero (a := field V 0 1 + field V 2 3) (b := field W 0 1 + field W 2 3) (two _ (by simp only [map_add]; linear_combination h0 - h2))
  obtain ⟨a3, b3⟩ := re_im_zero (a := field V 0 3 + field V 1 2) (b := field W 0 3 + field W 1 2) (by simp only [map_add]; linear_combination -h1)
  obtain ⟨a2, b2⟩ := re_im_zero (a := field V 0 2 + field V 3 1) (b := field W 0 2 + field W 3 1)
    (two _ (by simp only [map_add]; linear_combination ic * (h0 + h2) + 2 * (toC (field V 0 2) + toC (field V 3 1) + ic * (toC (field W 0 2) + toC (field W 3 1))) * s))
  have v := hand_zero hV a1 a2 a3
  have w := hand_zero hW b1 b2 b3
  subst v; subst w; rfl

/-- **Every wave of spin one is light**, and the two right-handed modes that make it are unique. -/
theorem light_onto (l : ℕ) : Function.Bijective (pairMap l) := by
  have c := (light_count_hand (l + 1)).2
  have f : Module.Finite ℝ (hand (l + 1) (-1)) := Module.finite_of_finrank_pos (by rw [c]; exact Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero (by omega)))
  have f' : Module.Finite ℝ (spinModes 2 l) := Module.Finite.trans ℂ _
  refine ⟨pairMap_inj l, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 (pairMap_inj l)⟩
  rw [Module.finrank_prod, c, finrank_real_of_complex, spin_count, ← two_mul]
  congr 1
  have : (l + 1 + 1) ^ 2 = (l + 1) * (l + 2 + 1) + 1 := by ring
  omega

/-- **Spin one**: as many as one hand of light has at the frequency `l + 2`. -/
theorem spin_one_count (l : ℕ) : Module.finrank ℂ (spinModes 2 l) = Module.finrank ℝ (hand (l + 1) (-1)) := by
  rw [spin_count, (light_count_hand (l + 1)).2]
  have : (l + 1 + 1) ^ 2 = (l + 1) * (l + 2 + 1) + 1 := by ring
  omega

/-! ## Spin two is gravity -/

/-- **A curvature without matter**, to the first order: its symmetries, Bianchi's identity, and no trace. -/
structure Curv (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → CPoly) : Prop where
  anti : ∀ i j k l, R i j k l = -R j i k l
  pair : ∀ i j k l, R i j k l = R k l i j
  ring : ∀ i j k l, R i j k l + R i k l j + R i l j k = 0
  closed : ∀ a b c k l, pderiv a (R b c k l) + pderiv b (R c a k l) + pderiv c (R a b k l) = 0
  empty : ∀ j l, ∑ i, R i j i l = 0

/-- The self-dual half of a curvature: the self-dual half in each pair of indices. -/
def two (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → CPoly) (α β : Fin 3) : CPoly := sd (fun i j => sd (R i j) β) α

/-- Its five components. -/
def curvS (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → CPoly) : Fin 5 → CPoly := ![two R 0 0, two R 1 0, two R 2 0, two R 2 1, two R 2 2]

variable {R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → CPoly}

theorem Curv.co (h : Curv R) (j k l : Fin 4) : ∑ i, pderiv i (R i j k l) = 0 := by
  have e : ∀ i, pderiv i (R i j k l) = pderiv k (R i l i j) - pderiv l (R i k i j) := fun i => by
    have := h.closed i k l i j
    rw [h.pair i j k l]
    rw [h.anti l i i j, map_neg] at this
    linear_combination this
  simp only [e, Finset.sum_sub_distrib, ← map_sum, h.empty, map_zero, sub_self]

/-- **With the second pair held fixed the first pair is light**, self-dual half by self-dual half. -/
theorem Curv.light (h : Curv R) (β : Fin 3) : Chain (n := 2) (fun α => two R α β) := by
  refine sd_chain (fun i j => ?_) (fun a b c => ?_) fun j => ?_
  · fin_cases β <;> simp only [sd, h.anti i j] <;> simp <;> ring
  · have k := h.closed a b c
    fin_cases β
    · show pderiv a ((R b c 0 1 + R b c 2 3) - ic * (R b c 0 2 + R b c 3 1)) + pderiv b ((R c a 0 1 + R c a 2 3) - ic * (R c a 0 2 + R c a 3 1)) + pderiv c ((R a b 0 1 + R a b 2 3) - ic * (R a b 0 2 + R a b 3 1)) = 0
      simp only [map_add, map_sub, pd_ic]; linear_combination k 0 1 + k 2 3 - ic * (k 0 2 + k 3 1)
    · show pderiv a (-(R b c 0 3 + R b c 1 2)) + pderiv b (-(R c a 0 3 + R c a 1 2)) + pderiv c (-(R a b 0 3 + R a b 1 2)) = 0
      simp only [map_add, map_neg]; linear_combination -k 0 3 - k 1 2
    · show pderiv a (-(R b c 0 1 + R b c 2 3) - ic * (R b c 0 2 + R b c 3 1)) + pderiv b (-(R c a 0 1 + R c a 2 3) - ic * (R c a 0 2 + R c a 3 1)) + pderiv c (-(R a b 0 1 + R a b 2 3) - ic * (R a b 0 2 + R a b 3 1)) = 0
      simp only [map_add, map_sub, map_neg, pd_ic]; linear_combination -k 0 1 - k 2 3 - ic * (k 0 2 + k 3 1)
  · have k := h.co j
    simp only [Fin.sum_univ_four] at k ⊢
    fin_cases β
    · show pderiv 0 ((R 0 j 0 1 + R 0 j 2 3) - ic * (R 0 j 0 2 + R 0 j 3 1)) + pderiv 1 ((R 1 j 0 1 + R 1 j 2 3) - ic * (R 1 j 0 2 + R 1 j 3 1)) + pderiv 2 ((R 2 j 0 1 + R 2 j 2 3) - ic * (R 2 j 0 2 + R 2 j 3 1)) +
        pderiv 3 ((R 3 j 0 1 + R 3 j 2 3) - ic * (R 3 j 0 2 + R 3 j 3 1)) = 0
      simp only [map_add, map_sub, pd_ic]; linear_combination k 0 1 + k 2 3 - ic * (k 0 2 + k 3 1)
    · show pderiv 0 (-(R 0 j 0 3 + R 0 j 1 2)) + pderiv 1 (-(R 1 j 0 3 + R 1 j 1 2)) + pderiv 2 (-(R 2 j 0 3 + R 2 j 1 2)) + pderiv 3 (-(R 3 j 0 3 + R 3 j 1 2)) = 0
      simp only [map_add, map_neg]; linear_combination -k 0 3 - k 1 2
    · show pderiv 0 (-(R 0 j 0 1 + R 0 j 2 3) - ic * (R 0 j 0 2 + R 0 j 3 1)) + pderiv 1 (-(R 1 j 0 1 + R 1 j 2 3) - ic * (R 1 j 0 2 + R 1 j 3 1)) + pderiv 2 (-(R 2 j 0 1 + R 2 j 2 3) - ic * (R 2 j 0 2 + R 2 j 3 1)) +
        pderiv 3 (-(R 3 j 0 1 + R 3 j 2 3) - ic * (R 3 j 0 2 + R 3 j 3 1)) = 0
      simp only [map_add, map_sub, map_neg, pd_ic]; linear_combination -k 0 1 - k 2 3 - ic * (k 0 2 + k 3 1)

/-- The two pairs can be exchanged, and because there is no trace the middle component is one number, not two. -/
theorem Curv.middle (h : Curv R) : two R 1 1 = two R 2 0 ∧ two R 1 2 = two R 2 1 := by
  have p := h.pair; have a := h.anti
  have s := ic_sq
  have e1 : two R 1 1 = (R 0 3 0 3 + R 0 3 1 2) + (R 1 2 0 3 + R 1 2 1 2) := by
    show -(-(R 0 3 0 3 + R 0 3 1 2) + -(R 1 2 0 3 + R 1 2 1 2)) = _; ring
  have e2 : two R 2 0 = -(((R 0 1 0 1 + R 0 1 2 3) - ic * (R 0 1 0 2 + R 0 1 3 1)) + ((R 2 3 0 1 + R 2 3 2 3) - ic * (R 2 3 0 2 + R 2 3 3 1))) -
      ic * (((R 0 2 0 1 + R 0 2 2 3) - ic * (R 0 2 0 2 + R 0 2 3 1)) + ((R 3 1 0 1 + R 3 1 2 3) - ic * (R 3 1 0 2 + R 3 1 3 1))) := rfl
  have e3 : two R 1 2 = -((-(R 0 3 0 1 + R 0 3 2 3) - ic * (R 0 3 0 2 + R 0 3 3 1)) + (-(R 1 2 0 1 + R 1 2 2 3) - ic * (R 1 2 0 2 + R 1 2 3 1))) := rfl
  have e4 : two R 2 1 = -(-(R 0 1 0 3 + R 0 1 1 2) + -(R 2 3 0 3 + R 2 3 1 2)) - ic * (-(R 0 2 0 3 + R 0 2 1 2) + -(R 3 1 0 3 + R 3 1 1 2)) := rfl
  constructor
  · have a' : ∀ i j k l, R i j k l = R j i l k := fun i j k l => by rw [a i j, p j i, a k l, p l k, neg_neg]
    have z : ∀ i k l, R i i k l = 0 := fun i k l => self_eq_neg.1 (a i i k l)
    have t0 := h.empty 0 0; have t1 := h.empty 1 1; have t2 := h.empty 2 2; have t3 := h.empty 3 3
    simp only [Fin.sum_univ_four, z] at t0 t1 t2 t3
    have b := h.ring 0 1 2 3
    have q1 := p 2 3 0 1; have q2 := p 3 1 0 2; have q3 := p 1 2 0 3
    have half : ∀ x y : CPoly, 2 * (x - y) = 0 → x = y := fun x y hx => sub_eq_zero.1 ((mul_eq_zero.1 hx).resolve_left two_ne_zero)
    refine half _ _ ?_
    rw [e1, e2, p 0 2 0 1, p 2 3 0 2, p 3 1 0 1, p 2 3 3 1, q1, q2, q3]
    rw [a' 1 0 1 0, a' 2 0 2 0, a' 3 0 3 0] at t0
    rw [a' 2 1 2 1, a' 3 1 3 1] at t1
    rw [a' 3 2 3 2] at t2
    rw [a' 3 1 3 1]
    linear_combination t0 + t1 + t2 + t3 + 4 * b - 2 * (R 0 2 0 2 + 2 * R 0 2 3 1 + R 1 3 1 3) * s
  · rw [e3, e4, p 0 3 0 1, p 0 3 2 3, p 0 3 0 2, p 0 3 3 1, p 1 2 0 1, p 1 2 2 3, p 1 2 0 2, p 1 2 3 1]; ring

theorem chain_three {ψ : Fin 3 → CPoly} (h : Chain (n := 2) ψ) (a : Fin 2) : nab a 0 (ψ 0) + nab a 1 (ψ 1) = 0 ∧ nab a 0 (ψ 1) + nab a 1 (ψ 2) = 0 := ⟨h 0 a, h 1 a⟩

theorem chain_five {p₀ p₁ p₂ p₃ p₄ : CPoly} (h : ∀ a, (nab a 0 p₀ + nab a 1 p₁ = 0 ∧ nab a 0 p₁ + nab a 1 p₂ = 0) ∧ nab a 0 p₂ + nab a 1 p₃ = 0 ∧ nab a 0 p₃ + nab a 1 p₄ = 0) :
    Chain (n := 4) ![p₀, p₁, p₂, p₃, p₄] := by
  intro k a
  fin_cases k
  exacts [(h a).1.1, (h a).1.2, (h a).2.1, (h a).2.2]

theorem hom_five {l : ℕ} {p₀ p₁ p₂ p₃ p₄ : CPoly} (h₀ : p₀.IsHomogeneous l) (h₁ : p₁.IsHomogeneous l) (h₂ : p₂.IsHomogeneous l) (h₃ : p₃.IsHomogeneous l) (h₄ : p₄.IsHomogeneous l) (k : Fin 5) :
    (![p₀, p₁, p₂, p₃, p₄] k).IsHomogeneous l := by
  fin_cases k
  exacts [h₀, h₁, h₂, h₃, h₄]

/-- **The self-dual half of a curvature without matter is a wave of spin two.** -/
theorem curv_chain (h : Curv R) : Chain (n := 4) (curvS R) := by
  obtain ⟨m1, m2⟩ := h.middle
  refine chain_five fun a => ⟨chain_three (h.light 0) a, ?_, ?_⟩
  · rw [← m1]; exact (chain_three (h.light 1) a).2
  · rw [← m2]; exact (chain_three (h.light 2) a).2

/-- The curvature of a small change `h` of flat space (twice the usual one). -/
def riem (h : Fin 4 → Fin 4 → CPoly) (i j k l : Fin 4) : CPoly :=
  pderiv j (pderiv k (h i l)) + pderiv i (pderiv l (h j k)) - pderiv i (pderiv k (h j l)) - pderiv j (pderiv l (h i k))

/-- **A change of the metric that solves Einstein's weak equations in empty space has such a curvature.** -/
theorem riem_curv {h : Fin 4 → Fin 4 → CPoly} (sym : ∀ i j, h i j = h j i) (vac : ∀ j l, ∑ i, riem h i j i l = 0) : Curv (riem h) where
  anti i j k l := by simp only [riem]; ring
  pair i j k l := by
    simp only [riem]
    rw [sym i l, sym j k, sym j l, sym i k, pd_comm j k, pd_comm i l, pd_comm i k, pd_comm j l]; ring
  ring i j k l := by
    simp only [riem]
    rw [sym l k, sym l j, sym k j, pd_comm j k, pd_comm l k, pd_comm l j]; ring
  closed a b c k l := by
    simp only [riem, map_add, map_sub]
    simp only [pd_comm b a, pd_comm c a, pd_comm c b]; ring
  empty := vac

/-- A change of the coordinates, `h_ij = ∂_i ξ_j + ∂_j ξ_i`, is no wave: it has no curvature. -/
theorem riem_gauge (ξ : Fin 4 → CPoly) (i j k l : Fin 4) : riem (fun a b => pderiv a (ξ b) + pderiv b (ξ a)) i j k l = 0 := by
  simp only [riem, map_add]
  simp only [pd_comm j i, pd_comm k i, pd_comm l i, pd_comm k j, pd_comm l j, pd_comm l k]
  ring

/-- **The graviton**: the curvature of a solution of Einstein's weak equations in empty space, of degree `l + 2`, is a wave of spin two and degree `l`. -/
theorem graviton_mem {l : ℕ} {h : Fin 4 → Fin 4 → CPoly} (hom : ∀ i j, (h i j).IsHomogeneous (l + 2)) (sym : ∀ i j, h i j = h j i) (vac : ∀ j l, ∑ i, riem h i j i l = 0) :
    curvS (riem h) ∈ spinModes 4 l := by
  have c := curv_chain (riem_curv sym vac)
  have d : ∀ i j a b, (pderiv i (pderiv j (h a b))).IsHomogeneous l := fun i j a b => by simpa using ((hom a b).pderiv (i := j)).pderiv (i := i)
  have r : ∀ i j k m, (riem h i j k m).IsHomogeneous l := fun i j k m => (((d _ _ _ _).add (d _ _ _ _)).sub (d _ _ _ _)).sub (d _ _ _ _)
  have t : ∀ α β, (two (riem h) α β).IsHomogeneous l := fun α β => sd_hom (fun i j => sd_hom (r i j) β) α
  exact ⟨hom_five (t 0 0) (t 1 0) (t 2 0) (t 2 1) (t 2 2), c, fun k => wave_of_chain (by norm_num) c k⟩

/-! ### One graviton at every frequency -/

/-- The direction in which the wave shakes, and the one along which it runs: two complex directions, each of square zero, at right angles. -/
def shake : Fin 4 → CPoly := ![0, 0, 1, ic]
def run : Fin 4 → CPoly := ![1, ic, 0, 0]

/-- The change of the metric `a_i a_j (b·x)^(l + 2)`. -/
def ripple (l : ℕ) (i j : Fin 4) : CPoly := shake i * shake j * (X 0 + ic * X 1) ^ (l + 2)

theorem shake_pd (i k : Fin 4) : pderiv k (shake i) = 0 := by
  fin_cases i
  exacts [map_zero _, map_zero _, pderiv_one, pderiv_C]

theorem run_pd (i k : Fin 4) : pderiv k (run i) = 0 := by
  fin_cases i
  exacts [pderiv_one, pderiv_C, map_zero _, map_zero _]

theorem phase_pd (k : Fin 4) : pderiv k (X 0 + ic * X 1 : CPoly) = run k := by
  rw [map_add, pd_ic, pdc_X, pdc_X]; fin_cases k <;> simp [run]

theorem ripple_pd (l : ℕ) (i j k m : Fin 4) : pderiv k (pderiv m (ripple l i j)) = ((l : CPoly) + 2) * ((l : CPoly) + 1) * (X 0 + ic * X 1) ^ l * (shake i * shake j * run k * run m) := by
  have h : ∀ (n : ℕ) (q : Fin 4), pderiv q ((X 0 + ic * X 1 : CPoly) ^ (n + 1)) = ((n : CPoly) + 1) * (X 0 + ic * X 1) ^ n * run q := fun n q => by
    rw [pderiv_pow, phase_pd]; simp
  have e : pderiv m (ripple l i j) = shake i * shake j * ((((l + 1 : ℕ) : CPoly) + 1) * (X 0 + ic * X 1) ^ (l + 1) * run m) := by
    rw [ripple, pderiv_mul, pderiv_mul, shake_pd, shake_pd, h]; ring
  have n : pderiv k (((l + 1 : ℕ) : CPoly) + 1) = 0 := by rw [map_add, pderiv_one, add_zero]; exact Derivation.map_natCast _ _
  rw [e, pderiv_mul, pderiv_mul, pderiv_mul, pderiv_mul, shake_pd, shake_pd, run_pd, h, n]; push_cast; ring

theorem ripple_riem (l : ℕ) (i j k m : Fin 4) : riem (ripple l) i j k m =
    ((l : CPoly) + 2) * ((l : CPoly) + 1) * (X 0 + ic * X 1) ^ l * ((shake i * run j - shake j * run i) * (shake m * run k - shake k * run m)) := by
  simp only [riem, ripple_pd]; ring

/-- **At every frequency there is a graviton**: `ripple l` solves Einstein's weak equations in empty space, and its curvature is not zero in this half. -/
theorem ripple_graviton (l : ℕ) : (∀ i j, (ripple l i j).IsHomogeneous (l + 2)) ∧ (∀ i j, ripple l i j = ripple l j i) ∧ (∀ j m, ∑ i, riem (ripple l) i j i m = 0) ∧
    curvS (riem (ripple l)) ∈ spinModes 4 l ∧ curvS (riem (ripple l)) ≠ 0 := by
  have s := ic_sq
  have hom : ∀ i j, (ripple l i j).IsHomogeneous (l + 2) := fun i j => by
    have a : ∀ i, (shake i).IsHomogeneous 0 := fun i => by
      fin_cases i
      exacts [isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, isHomogeneous_one _ _, isHomogeneous_C _ _]
    have b : (X 0 + ic * X 1 : CPoly).IsHomogeneous 1 := (isHomogeneous_X ℂ 0).add (hom_ic (isHomogeneous_X ℂ 1))
    have := ((a i).mul (a j)).mul (b.pow (l + 2))
    rw [add_zero, zero_add, one_mul] at this
    exact this
  have sym : ∀ i j, ripple l i j = ripple l j i := fun i j => by simp only [ripple]; ring
  have vac : ∀ j m, ∑ i, riem (ripple l) i j i m = 0 := fun j m => by
    simp only [ripple_riem, Fin.sum_univ_four, show shake 0 = 0 from rfl, show shake 1 = 0 from rfl, show shake 2 = 1 from rfl, show shake 3 = ic from rfl, show run 0 = 1 from rfl, show run 1 = ic from rfl, show run 2 = 0 from rfl,
      show run 3 = 0 from rfl]
    linear_combination -((l : CPoly) + 2) * ((l : CPoly) + 1) * (X 0 + ic * X 1) ^ l * (shake j * shake m + run j * run m) * s
  refine ⟨hom, sym, vac, graviton_mem hom sym vac, fun h => ?_⟩
  have h0 := congrFun h 0
  have e : curvS (riem (ripple l)) 0 = 4 * (((l : CPoly) + 2) * ((l : CPoly) + 1) * (X 0 + ic * X 1) ^ l) := by
    show ((((riem (ripple l) 0 1 0 1 + riem (ripple l) 0 1 2 3) - ic * (riem (ripple l) 0 1 0 2 + riem (ripple l) 0 1 3 1)) + ((riem (ripple l) 2 3 0 1 + riem (ripple l) 2 3 2 3) - ic * (riem (ripple l) 2 3 0 2 + riem (ripple l) 2 3 3 1))) -
      ic * (((riem (ripple l) 0 2 0 1 + riem (ripple l) 0 2 2 3) - ic * (riem (ripple l) 0 2 0 2 + riem (ripple l) 0 2 3 1)) + ((riem (ripple l) 3 1 0 1 + riem (ripple l) 3 1 2 3) - ic * (riem (ripple l) 3 1 0 2 + riem (ripple l) 3 1 3 1)))) = _
    simp only [ripple_riem, show shake 0 = 0 from rfl, show shake 1 = 0 from rfl, show shake 2 = 1 from rfl, show shake 3 = ic from rfl, show run 0 = 1 from rfl, show run 1 = ic from rfl, show run 2 = 0 from rfl, show run 3 = 0 from rfl]
    have q : ic ^ 2 = -1 := by rw [sq]; exact s
    have q4 : ic ^ 4 = 1 := by linear_combination (ic ^ 2 - 1) * q
    have q6 : ic ^ 6 = -1 := by linear_combination (ic ^ 4 - ic ^ 2 + 1) * q
    generalize (X 0 + ic * X 1 : CPoly) ^ l = Y
    ring_nf
    simp only [q, q4, q6]; ring
  rw [e, Pi.zero_apply] at h0
  have v := congrArg (eval (Pi.single 0 1 : Fin 4 → ℂ)) h0
  simp at v
  have : ((l : ℂ) + 2) * (l + 1) ≠ 0 := by exact_mod_cast (by positivity : ((l + 2) * (l + 1) : ℕ) ≠ 0)
  exact this (mul_eq_zero.2 v)

/-- **The graviton's count**: `(l + 1)(l + 5) = ν² − 4` for one hand at the frequency `ν = l + 3`. -/
theorem graviton_count (l : ℕ) : Module.finrank ℂ (spinModes 4 l) = (l + 1) * (l + 5) ∧ (Module.finrank ℂ (spinModes 4 l) : ℝ) = ((l : ℝ) + 3) ^ 2 - 4 := by
  rw [spin_count]; exact ⟨rfl, by push_cast; ring⟩

/-- **The four kinds of massless waves of a closed universe, by one formula**, `ν² − s²` for one hand: scalar waves, a Weyl fermion, light, gravity. -/
theorem four_spins (l : ℕ) : (Module.finrank ℝ (Har l) : ℝ) = ((l : ℝ) + 1) ^ 2 - 0 ^ 2 ∧ (Module.finrank ℂ (weylPos l) : ℝ) = ((l : ℝ) + 3 / 2) ^ 2 - (1 / 2) ^ 2 ∧
    (Module.finrank ℝ (hand (l + 1) (-1)) : ℝ) = ((l : ℝ) + 2) ^ 2 - 1 ^ 2 ∧ (Module.finrank ℂ (spinModes 4 l) : ℝ) = ((l : ℝ) + 3) ^ 2 - 2 ^ 2 := by
  rw [← (spin_zero l 0).2, ← spin_half, ← spin_one_count, spin_count_freq, spin_count_freq, spin_count_freq, spin_count_freq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring

end RH.SphereWaves
