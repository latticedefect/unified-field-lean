import Vendor.Whole.Dec25.ColeyProblems.RamanujanBianchi
import Vendor.Whole.Dec14.HeckeLeeYang.HeckeLeeYang
import Vendor.Whole.Dec22.HartnollAdelic.SymPowerDoor
import Vendor.Whole.Dec22.HartnollAdelic.UnterbergerTower
import Vendor.Whole.Dec21.BilliardBound.HeckeCoset

/-!
# The gravity waves as a ferromagnet, and Ramanujan as the absence of bound magnons

Tom, 2026-12-26: "gravity waves are the lattice pertubations", "tiny time crystals that are little blackhole are little little spinning top
that align with gravity field lines why lee yang works", "its ike feromagnitac induction", "try it".

A Hecke wave is a function of the shape of a lattice in the plane, and its Hecke step at `p` sums it over the `p + 1` sublattices of index `p`
(`RH.BilliardBound.heckeOp_eq_sum`): every lattice is coupled to its neighbours with weight `+1`. Three statements.

* **The waves are a ferromagnet** (`heckeOp_real_nonneg`, `waves_ferromagnet`): the Hecke step sends nonnegative functions to nonnegative
  functions; the constant state, the vacuum, sits on top with `T_p 1 = p + 1` (`heckeOp_one`), and every odd wave is strictly below it,
  `‖λ_p‖ < p + 1` (`lam_lt`, the walls). This is what alignment gives, and it is the first rung of Langlands' tower.
* **Alignment does not give Ramanujan** (`ferromagnet_without_ramanujan`): two disjoint copies of `K₄` form a `3`-regular graph (`p = 2`) whose
  couplings are nonnegative and reciprocal, so the Lee–Yang circle theorem holds for the Ising model they couple at every temperature
  (`RH.HeckeLeeYang.leeYang_circle`); yet the vector `(1, 1, 1, 1, −1, −1, −1, −1)`, orthogonal to the vacuum, has eigenvalue `3 > 2√2`. Lee–Yang
  speaks about the zeros in the field, and every ferromagnet has them on the circle, Ramanujan or not.
* **Ramanujan is the absence of bound magnons** (`tempered_iff`, `rp_iff_no_bound_magnon`): along the tree of `p`-adic lattices the wave's
  profile is Hecke's tower `a_k` (`a₀ = 1`, `a₁ = λ`, `a_{k+2} = λ a_{k+1} − p a_k`, the eigenvalue of `T_{p^k}`). It stays within a constant
  times the band's edge, `|a_k| ≤ C (k + 1) p^{k/2}` for every `k`, exactly when `λ² ≤ 4p`; otherwise it grows like `|α|^k p^{k/2}` with
  `|α| > 1`, a mode pulled out above the band `[−2√p, 2√p]` of the infinite tree. So Root I's `RamanujanPetersson` holds exactly when no wave is a
  bound magnon at any prime.

Triviality check. `heckeOp_real_nonneg` is a sum of nonnegative numbers; its content is the reading. The two-`K₄` witness is an explicit
computation, and it is the point: positivity of the couplings is common to every graph. `tempered_iff` has a real proof in one direction (a
geometric sum against a polynomial bound); in the other it is the unit circle of the Satake parameters. `rp_iff_no_bound_magnon` is the tree's
`RamanujanPetersson` in these words, an equivalence, not a proof of it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColeyProblems

open Filter Topology RH.BilliardBound
open scoped UpperHalfPlane

/-! ## 1. The waves are a ferromagnet -/

/-- **The Hecke step is positive**: it sends a nonnegative function of the lattice to a nonnegative function, the sum over the `p + 1`
sublattices of index `p`. -/
theorem heckeOp_real_nonneg (p : ℕ) [Fact p.Prime] (f : ℍ → ℝ) (hf : ∀ z, 0 ≤ f z) (z : ℍ) :
    ∃ r : ℝ, 0 ≤ r ∧ heckeOp p (fun w => (f w : ℂ)) z = r := by
  refine ⟨∑ k ∈ Finset.range (p + 1), f (rgen p k z), Finset.sum_nonneg fun k _ => hf _, ?_⟩
  rw [heckeOp_eq_sum]
  push_cast
  rfl

/-- **The waves are a ferromagnet, with the vacuum on top and every wave strictly below it**: the Hecke step is positive, the constant
state has `T_p 1 = p + 1`, and every odd Hecke wave has `‖λ_p‖ < p + 1`. -/
theorem waves_ferromagnet (p : ℕ) [Fact p.Prime] :
    (∀ (f : ℍ → ℝ), (∀ z, 0 ≤ f z) → ∀ z, ∃ r : ℝ, 0 ≤ r ∧ heckeOp p (fun w => (f w : ℂ)) z = r) ∧
    (∀ z, heckeOp p (fun _ => (1 : ℂ)) z = p + 1) ∧
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ‖lam p‖ < p + 1 :=
  ⟨fun f hf z => heckeOp_real_nonneg p f hf z, heckeOp_one p, fun _ _ _ h => lam_lt h Fact.out⟩

/-! ## 2. A ferromagnet without Ramanujan -/

/-- Two disjoint copies of `K₄` on `Fin 8`: `i ~ j` when they are different and in the same half. -/
def twoK4 (i j : Fin 8) : ℝ := if i.val / 4 = j.val / 4 ∧ i ≠ j then 1 else 0

/-- The vector `+1` on the first copy and `−1` on the second. -/
def splitVec (i : Fin 8) : ℝ := if i.val < 4 then 1 else -1

theorem twoK4_nonneg (i j : Fin 8) : 0 ≤ twoK4 i j := by
  rw [twoK4]; exact ite_nonneg zero_le_one le_rfl

theorem twoK4_symm (i j : Fin 8) : twoK4 i j = twoK4 j i := by
  fin_cases i <;> fin_cases j <;> simp [twoK4]

theorem twoK4_regular (i : Fin 8) : ∑ j, twoK4 i j = 3 := by
  fin_cases i <;> simp only [twoK4, Fin.sum_univ_eight] <;> norm_num [Fin.ext_iff]

theorem twoK4_eigen (i : Fin 8) : ∑ j, twoK4 i j * splitVec j = 3 * splitVec i := by
  fin_cases i <;> simp [twoK4, splitVec, Fin.sum_univ_eight] <;> norm_num

theorem splitVec_sum : ∑ i, splitVec i = 0 := by
  simp [splitVec, Fin.sum_univ_eight]

theorem two_sqrt_two_lt_three : 2 * Real.sqrt 2 < 3 := by
  have h : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

open RH.HeckeLeeYang RH.Ruelle.NSpinFull in
/-- **A ferromagnet whose Lee–Yang zeros are on the circle and which is not Ramanujan**: two disjoint `K₄` form a `3`-regular graph (`p = 2`)
with nonnegative, symmetric couplings; the Ising model they couple has every Lee–Yang zero on `|z| = 1` at every temperature; and the vector
`(1, 1, 1, 1, −1, −1, −1, −1)`, orthogonal to the vacuum, is an eigenvector with eigenvalue `3 > 2√2`, outside the band `[−2√2, 2√2]`. -/
theorem ferromagnet_without_ramanujan :
    (∀ i j, 0 ≤ twoK4 i j) ∧ (∀ i j, twoK4 i j = twoK4 j i) ∧ (∀ i, ∑ j, twoK4 i j = 3) ∧
    (∀ β : ℝ, 0 < β → ∀ z : ℂ, isingZ 8 (flux (fun _ => 1) twoK4) β (fun _ => z) = 0 → ‖z‖ = 1) ∧
    (∀ i, ∑ j, twoK4 i j * splitVec j = 3 * splitVec i) ∧ (∑ i, splitVec i = 0) ∧ 2 * Real.sqrt 2 < 3 :=
  ⟨twoK4_nonneg, twoK4_symm, twoK4_regular,
    fun _ hβ _ h0 => leeYang_circle (fun _ => zero_le_one) twoK4_nonneg (fun i j => by simp [twoK4_symm i j]) hβ h0,
    twoK4_eigen, splitVec_sum, two_sqrt_two_lt_three⟩

/-! ## 3. Ramanujan as the absence of bound magnons -/

/-- **The wave's profile along the tree of `p`-adic lattices is a spin wave of the band**: Hecke's tower at `p` stays within a constant times the
band's edge `(k + 1) p^{k/2}`. -/
def TemperedProfile (p : ℕ) (lam : ℝ) : Prop :=
  ∃ C : ℝ, ∀ k : ℕ, |RH.BoostRotation.heckePow p lam k| ≤ C * ((k : ℝ) + 1) * Real.sqrt p ^ k

/-- A number above `1` beats every linear bound on its powers. -/
theorem not_pow_le_linear {x A B : ℝ} (hx : 1 < x) : ¬ ∀ k : ℕ, x ^ k ≤ A + B * k := by
  intro h
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) ^ 1) / x ^ n) atTop (𝓝 0) := tendsto_pow_const_div_const_pow_of_one_lt 1 hx
  have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / x ^ n) atTop (𝓝 0) := by
    have := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hx)
    refine this.congr fun n => ?_
    simp [one_div]
  have h2 : Tendsto (fun n : ℕ => (|A| + |B| * ((n : ℝ) ^ 1)) / x ^ n) atTop (𝓝 0) := by
    have := (h0.const_mul |A|).add (h1.const_mul |B|)
    simp only [mul_zero, add_zero] at this
    refine this.congr fun n => ?_
    field_simp
  have hev := (h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  obtain ⟨n, hn⟩ := hev.exists
  have hxn : 0 < x ^ n := pow_pos (by linarith) n
  rw [div_lt_one hxn] at hn
  have := h n
  have hA := le_abs_self A
  have hB : B * n ≤ |B| * n := mul_le_mul_of_nonneg_right (le_abs_self B) (Nat.cast_nonneg n)
  simp only [pow_one] at hn
  linarith

theorem symTrace_comm (α β : ℂ) (k : ℕ) : symTrace β α k = symTrace α β k := by
  unfold symTrace
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega, mul_comm]

/-- **No bound magnon exactly at Ramanujan's bound**: the profile is tempered if and only if `λ² ≤ 4p`. -/
theorem tempered_iff (p : ℕ) [Fact p.Prime] (lam : ℝ) : TemperedProfile p lam ↔ lam ^ 2 ≤ 4 * p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
  have hss : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
  obtain ⟨α, β, hsum, hm⟩ := exists_satake (lam / Real.sqrt p)
  have hT : ∀ k, |RH.BoostRotation.heckePow p lam k| = ‖symTrace α β k‖ * Real.sqrt p ^ k := fun k => by
    have e := towerC_eq_symTrace p lam hsum hm k
    have hc : RH.BoostRotation.heckePow p lam k = towerC p lam k * Real.sqrt p ^ k := by
      unfold towerC; field_simp
    rw [hc, abs_mul, abs_of_pos (pow_pos hs k), ← e, Complex.norm_real, Real.norm_eq_abs]
  have hμ : lam ^ 2 ≤ 4 * p ↔ (lam / Real.sqrt p) ^ 2 ≤ 4 := by
    rw [div_pow, hss, div_le_iff₀ hp0]
  constructor
  · rintro ⟨C, hC⟩
    by_contra hlt
    rw [hμ] at hlt
    push_neg at hlt
    -- the Satake parameters are real, one of them outside the unit circle
    rcases satake_cases hsum hm with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hβ : β = (starRingEnd ℂ) α := by
        have h1 : α * (starRingEnd ℂ) α = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; norm_num
        have h2 : α ≠ 0 := by intro h; rw [h, norm_zero] at ha; norm_num at ha
        exact mul_left_cancel₀ h2 (hm.trans h1.symm)
      have hre : (α + β).re = lam / Real.sqrt p := by rw [hsum]; simp
      rw [hβ, Complex.add_re, Complex.conj_re] at hre
      have hle : |α.re| ≤ 1 := by
        have := Complex.abs_re_le_norm α
        rw [ha] at this; exact this
      have : (lam / Real.sqrt p) ^ 2 ≤ 4 := by
        rw [← hre]; nlinarith [abs_le.1 hle]
      linarith
    · -- real parameters with `αβ = 1` and `(α + β)² > 4`
      set a := α.re with hadef
      set b := β.re with hbdef
      have hαr : α = (a : ℂ) := Complex.ext (by simp [hadef]) (by simp [ha])
      have hβr : β = (b : ℂ) := Complex.ext (by simp [hbdef]) (by simp [hb])
      have hab : a * b = 1 := by
        have := congrArg Complex.re hm
        rw [hαr, hβr] at this; simpa using this
      have hapb : a + b = lam / Real.sqrt p := by
        have := congrArg Complex.re hsum
        rw [hαr, hβr] at this; simpa using this
      -- WLOG `|a| ≥ |b|`; then `|a| > 1 ≥ |b|`
      have key : ∀ x y : ℝ, x * y = 1 → (x + y) ^ 2 > 4 → |y| ≤ |x| →
          (∀ k : ℕ, ‖symTrace (x : ℂ) (y : ℂ) k‖ ≤ C * ((k : ℝ) + 1)) → False := by
        intro x y hxy hgt hyx hbound
        have hxy1 : |x| * |y| = 1 := by rw [← abs_mul, hxy, abs_one]
        have hx1 : 1 < |x| := by
          by_contra hle; push_neg at hle
          have hy1 : |y| ≤ 1 := hyx.trans hle
          have hxe : |x| = 1 := by nlinarith [abs_nonneg x, abs_nonneg y]
          have hye : |y| = 1 := by nlinarith [abs_nonneg x, abs_nonneg y]
          have : (x + y) ^ 2 ≤ 4 := by
            have := abs_add_le x y
            nlinarith [abs_nonneg (x + y), sq_abs (x + y)]
          linarith
        have hy1 : |y| ≤ 1 := by
          by_contra h; push_neg at h; nlinarith
        -- the geometric sum: `symTrace · (x − y) = x^{k+1} − y^{k+1}`
        have hgeom : ∀ k : ℕ, symTrace (x : ℂ) (y : ℂ) k * ((x : ℂ) - y) = (x : ℂ) ^ (k + 1) - (y : ℂ) ^ (k + 1) := by
          intro k
          have h1 := Commute.geom_sum₂_mul (Commute.all (y : ℂ) (x : ℂ)) (k + 1)
          have e : symTrace (x : ℂ) (y : ℂ) k = ∑ i ∈ Finset.range (k + 1), (y : ℂ) ^ i * (x : ℂ) ^ (k + 1 - 1 - i) := by
            unfold symTrace
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_range] at hj
            rw [show k + 1 - 1 - j = k - j by omega, mul_comm]
          rw [e]
          linear_combination (-1 : ℂ) * h1
        have hlow : ∀ k : ℕ, |x| ^ (k + 1) - 1 ≤ C * ((k : ℝ) + 1) * |x - y| := by
          intro k
          have h1 := hgeom k
          have h2 : ‖(x : ℂ) ^ (k + 1) - (y : ℂ) ^ (k + 1)‖ ≥ |x| ^ (k + 1) - 1 := by
            have h3 := norm_sub_norm_le ((x : ℂ) ^ (k + 1)) ((y : ℂ) ^ (k + 1))
            rw [norm_pow, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h3
            have h4 : |y| ^ (k + 1) ≤ 1 := pow_le_one₀ (abs_nonneg y) hy1
            linarith
          rw [← h1, norm_mul] at h2
          have h5 : ‖(x : ℂ) - (y : ℂ)‖ = |x - y| := by
            rw [show (x : ℂ) - (y : ℂ) = ((x - y : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
          rw [h5] at h2
          have h6 := mul_le_mul_of_nonneg_right (hbound k) (abs_nonneg (x - y))
          linarith
        apply not_pow_le_linear (A := 1) (B := |C| * |x - y|) hx1
        intro n
        rcases n with _ | k
        · simp
        · have h1 := hlow k
          have hC : C * ((k : ℝ) + 1) * |x - y| ≤ |C| * ((k : ℝ) + 1) * |x - y| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (abs_nonneg _)
          push_cast
          nlinarith [abs_nonneg C, abs_nonneg (x - y)]
      have hbound : ∀ k : ℕ, ‖symTrace α β k‖ ≤ C * ((k : ℝ) + 1) := fun k => by
        have h1 := hC k
        rw [hT k] at h1
        have hsk : 0 < Real.sqrt p ^ k := pow_pos hs k
        nlinarith
      have hgt : (a + b) ^ 2 > 4 := by rw [hapb]; exact hlt
      rcases le_total |b| |a| with h | h
      · exact key a b hab hgt h (fun k => by rw [← hαr, ← hβr]; exact hbound k)
      · refine key b a (by rw [mul_comm]; exact hab) (by rw [add_comm]; exact hgt) h fun k => ?_
        have hsymm : symTrace (b : ℂ) (a : ℂ) k = symTrace (a : ℂ) (b : ℂ) k := symTrace_comm _ _ k
        rw [hsymm, ← hαr, ← hβr]; exact hbound k
  · intro h
    refine ⟨1, fun k => ?_⟩
    obtain ⟨ha, hb⟩ := norm_satake_of_sq_le hsum hm (hμ.1 h)
    rw [hT k]
    have hn : ‖symTrace α β k‖ ≤ (k : ℝ) + 1 := by
      unfold symTrace
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, norm_pow, ha, hb, one_pow, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; rfl
    have hsk : 0 ≤ Real.sqrt p ^ k := pow_nonneg hs.le k
    nlinarith

/-- **Root I's Ramanujan input is the absence of bound magnons**: `RamanujanPetersson` holds exactly when, at every prime, every odd wave's
profile along the tree of `p`-adic lattices is a spin wave of the band. -/
theorem rp_iff_no_bound_magnon : RH.GravityLaw.WaveRamanujan.RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime → TemperedProfile p (lam p).re := by
  constructor
  · intro h ψ s lam hw p hp
    haveI : Fact p.Prime := ⟨hp⟩
    exact (tempered_iff p _).2 (h ψ s lam hw p hp)
  · intro h ψ s lam hw p hp
    haveI : Fact p.Prime := ⟨hp⟩
    exact (tempered_iff p _).1 (h ψ s lam hw p hp)

end RH.ColeyProblems
