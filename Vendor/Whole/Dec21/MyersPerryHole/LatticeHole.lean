import Vendor.Whole.Dec21.MyersPerryHole.LightLoop
import Vendor.Whole.Dec21.MyersPerryHole.LatticeTurn
import Vendor.Whole.Dec21.MyersPerryHole.Rungs
import Vendor.Whole.Dec14.CodeDescent.CodeDescent

/-!
# The code lattices inside the holes

* `no_lattice`, `no_E8_in_eight`: **E8 does not fit in the thesis's `d = 8` cell**: no eight vectors of an eight-dimensional
  Minkowski space have the Gram matrix of E8 (its determinant is `1`, theirs is `≤ 0`).
* The hole that spins in `m + 1` planes has the rotation space `ℝⁿ`, `n = 2(m + 1)`, and dimension `n + 2`. `latPt c t z y` is the
  event at time `t`, height `z` and place `c y` of the rotation space, `y ∈ ℤⁿ`.
* `LatticeInHole gen J m`: the lattice of the code of `gen` in the hole of dimension `n + 2` that spins by the quarter turn `J`: the
  lattice is even and equal to its dual, `J` maps it to itself, and in the extremal hole with `r₀² = 1/(m + 1)` its shortest
  vectors lie on the event horizon and all longer ones outside the hole. `ham_in_hole` (E8, `d = 10`), `hamPow_in_hole`
  (`d = 8k + 2`), `d16_in_hole` (`d = 18`), `golay_in_hole` (`d = 26`); `e8_in_hole`: the 240 roots of E8, `r₀ = ½`.
* `loop_lattice`: **a light loop whose turn is `−qπ/2` returns every lattice point to a lattice point**, and for every `q` there is
  such a loop; `loop_keeps_iff`: no other loop does. `loop_step`: for integers `a', b'` there is a loop whose turn is that of the
  step `a' + b'J`, `2 √N cos θ = 2a'`.
* `ergo_kerr`, `ergo_prime`: the ergosurface `g_tt = 0` of Kerr's spacetime, and for the hole of `p` (`M = (p + 1)/4`, `a = √p/2`) at
  the polar angle with `λ = 2 √p cos θ`: `r = ((p + 1) ± √((p + 1)² − λ²))/4`, the ergosurfaces of `RH.ErgoTemp`.

On the proof path: the lattices of `RH.MPHole.CodeHole` placed in a spacetime.
-/

set_option autoImplicit false

namespace RH.MPHole

open Set Matrix RH.OpenAIERH.Tensor RH.CodeLadder RH.LatticeTurn

/-! ## 1. E8 does not fit in eight dimensions -/

/-- No `d` vectors of a `d`-dimensional Minkowski space have a Gram matrix of positive determinant. -/
theorem no_lattice {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = Fintype.card (Ix n)) {G : Matrix ι ι ℝ} (hG : 0 < G.det) (F : Matrix ι (Ix n) ℝ) :
    F * minkowski (n := n) * Fᵀ ≠ G := by
  intro h
  obtain ⟨e⟩ := Fintype.card_eq.1 hcard
  have hm : (minkowski (n := n)).det = -1 := by
    unfold minkowski
    rw [Matrix.det_diagonal, Fintype.prod_sum_type]; simp [sgn, Fin.prod_univ_two]
  have h1 : F * minkowski (n := n) * Fᵀ
      = F.submatrix id e * (minkowski (n := n)).submatrix e e * (F.submatrix id e)ᵀ := by
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  rw [← h, h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_submatrix_equiv_self, hm] at hG
  nlinarith [sq_nonneg (F.submatrix id e).det]

/-- **E8 does not fit in the `d = 8` cell's spacetime**, not even far away where the metric is Minkowski's. -/
theorem no_E8_in_eight (F : Matrix (Fin 8) (Ix (Fin 3 × Fin 2)) ℝ) :
    F * minkowski (n := Fin 3 × Fin 2) * Fᵀ ≠ CartanMatrix.E₈.map (Int.cast : ℤ → ℝ) := by
  refine no_lattice (by rw [card_ix 2]; simp) ?_ F
  have : (CartanMatrix.E₈.map (Int.cast : ℤ → ℝ)).det = ((CartanMatrix.E₈.det : ℤ) : ℝ) := (Int.cast_det _).symm
  rw [this, CartanMatrix.E₈_det]; norm_num

/-! ## 2. The lattice in the rotation space -/

/-- An integer matrix over `ℝ`. -/
def realJ {n : ℕ} (J : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ := J.map (Int.cast : ℤ → ℝ)

/-- The event at time `t`, height `z` and place `c y` of the rotation space. -/
def latPt {n : ℕ} (c t z : ℝ) (y : Fin n → ℤ) : Ix (Fin n) → ℝ
  | Sum.inl 0 => t
  | Sum.inl 1 => z
  | Sum.inr i => c * y i

variable {k n m : ℕ} {gen : Matrix (Fin k) (Fin n) (ZMod 2)} {J : Matrix (Fin n) (Fin n) ℤ}

theorem isRot_realJ (h : Turn gen J) : IsRot (realJ J) where
  skew i j := by
    have := congrFun (congrFun h.skew j) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    simp [realJ, this]
  sq i j := by
    have := congrFun (congrFun h.sq i) j
    rw [Matrix.mul_apply] at this
    simp only [realJ, Matrix.map_apply]
    exact_mod_cast this.trans (by rw [Matrix.neg_apply, Matrix.one_apply]; split_ifs <;> simp)

theorem jw_latPt (J : Matrix (Fin n) (Fin n) ℤ) (c t z : ℝ) (y : Fin n → ℤ) (i : Fin n) :
    jw (realJ J) (latPt c t z y) i = c * ((J *ᵥ y) i : ℤ) := by
  simp only [jw, latPt, realJ, Matrix.map_apply, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem latPt_sq (c t z : ℝ) (y : Fin n → ℤ) : ∑ i, latPt c t z y (Sum.inr i) ^ 2 = c ^ 2 * ((y ⬝ᵥ y : ℤ) : ℝ) := by
  simp only [latPt, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The extremal hole with `(m + 1) r₀² = 1` and `a² = (2m + 1) r₀²`: a vector with `y · y = 4`, scaled by `1/√2`, is at the radius
`r₀`. -/
theorem short_on_horizon {r₀ a : ℝ} (h0 : 0 < r₀) (h1 : (m + 1) * r₀ ^ 2 = 1) (ha : a ^ 2 = (2 * m + 1) * r₀ ^ 2)
    {y : Fin n → ℤ} (hy : y ⬝ᵥ y = 4) (t : ℝ) : rr a (latPt (√2)⁻¹ t 0 y) = r₀ := by
  refine rr_unique h0 ?_
  rw [latPt_sq, hy, inv_pow, Real.sq_sqrt (by norm_num)]
  simp only [latPt]; push_cast
  rw [ha]; linear_combination (-2 * r₀ ^ 2) * h1

/-- A longer vector of an even lattice is outside. -/
theorem long_outside {r₀ a : ℝ} (h1 : (m + 1) * r₀ ^ 2 = 1) (ha : a ^ 2 = (2 * m + 1) * r₀ ^ 2)
    {y : Fin n → ℤ} (hy : 4 < y ⬝ᵥ y) (t : ℝ) :
    latPt (√2)⁻¹ t 0 y ∈ dom a ∧ r₀ < rr a (latPt (√2)⁻¹ t 0 y) := by
  have hs : spaceSq (latPt (√2)⁻¹ t 0 y) = ((y ⬝ᵥ y : ℤ) : ℝ) / 2 := by
    unfold spaceSq
    rw [latPt_sq, inv_pow, Real.sq_sqrt (by norm_num)]; simp only [latPt]; ring
  have hy' : (4 : ℝ) < ((y ⬝ᵥ y : ℤ) : ℝ) := by exact_mod_cast hy
  have hsum : r₀ ^ 2 + a ^ 2 = 2 := by rw [ha]; linear_combination 2 * h1
  have hd : latPt (√2)⁻¹ t 0 y ∈ dom a := far_mem (by rw [hs]; nlinarith [sq_nonneg r₀])
  refine ⟨hd, ?_⟩
  have h2 := spaceSq_eq hd
  have hc : cc a (latPt (√2)⁻¹ t 0 y) = 0 := by unfold cc; simp [latPt]
  rw [hs, hc] at h2
  refine lt_of_pow_lt_pow_left₀ 2 (le_of_lt hd) ?_
  nlinarith

/-- The lattice of a code in the hole of dimension `n + 2 = 2m + 4` whose rotation is the quarter turn `J`. -/
structure LatticeInHole (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (J : Matrix (Fin n) (Fin n) ℤ) (m : ℕ) : Prop where
  turn : Turn gen J
  selfDual : EvenSelfDual gen
  dim : Fintype.card (Ix (Fin n)) = 2 * m + 4 ∧ n + 2 = 2 * m + 4
  hole : ∀ μ a : ℝ, 0 < μ → 0 < a → (IsVacuumBlackHole (mp m μ a (realJ J)) (dom a) ↔ muExt m a ≤ μ)
  isometry : ∀ (μ a θ : ℝ) (x v : Ix (Fin n) → ℝ),
    quad (mp m μ a (realJ J) (RH.MPHole.turn (realJ J) θ x)) (RH.MPHole.turn (realJ J) θ v) = quad (mp m μ a (realJ J) x) v
  quarter : ∀ (c t z : ℝ) (y : Fin n → ℤ), y ∈ constrA gen →
    J *ᵥ y ∈ constrA gen ∧ RH.MPHole.turn (realJ J) (Real.pi / 2) (latPt c t z y) = latPt c t z (J *ᵥ y)
  horizon : ∀ r₀ a : ℝ, 0 < r₀ → 0 < a → (m + 1) * r₀ ^ 2 = 1 → a ^ 2 = (2 * m + 1) * r₀ ^ 2 →
    ∀ y ∈ constrA gen, y ≠ 0 → ∀ t : ℝ,
      (y ⬝ᵥ y = 4 ∧ latPt (√2)⁻¹ t 0 y ∈
          frontier (blackHoleRegion (mp m (muExt m a) a (realJ J)) (dom a)) ∩ dom a) ∨
        (4 < y ⬝ᵥ y ∧ latPt (√2)⁻¹ t 0 y ∈ dom a \ blackHoleRegion (mp m (muExt m a) a (realJ J)) (dom a))

theorem latticeInHole_of (h : Turn gen J) (hs : EvenSelfDual gen) (hn : n = 2 * (m + 1)) : LatticeInHole gen J m where
  turn := h
  selfDual := hs
  dim := ⟨by simp [Ix]; omega, by omega⟩
  hole _ _ hμ ha := blackHole_iff (by simpa using hn) (isRot_realJ h) hμ ha
  isometry _ _ θ x v := turn_isometry (isRot_realJ h) θ x v
  quarter c t z y hy := by
    refine ⟨h.mem hy, funext fun α => ?_⟩
    revert α
    refine forall_ix rfl rfl fun i => ?_
    simp only [RH.MPHole.turn, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_add]
    rw [jw_latPt]; rfl
  horizon r₀ a h0 ha h1 h2 y hy hne t := by
    have hr : rExt m a = r₀ := by
      have h3 := rExt_sq (m := m) (a := a)
      have h4 : (2 * (m : ℝ) + 1) * (rExt m a ^ 2 - r₀ ^ 2) = 0 := by rw [h2] at h3; linarith
      have h5 : rExt m a ^ 2 = r₀ ^ 2 := by
        rcases mul_eq_zero.1 h4 with h6 | h6
        · exact absurd h6 (by positivity)
        · linarith
      exact (pow_left_inj₀ (rExt_pos ha).le h0.le two_ne_zero).1 h5
    have h4 : 4 ≤ y ⬝ᵥ y := by
      have hpos : 0 < y ⬝ᵥ y := by
        have h5 : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
        exact lt_of_le_of_ne h5 fun h6 => hne (dotProduct_self_eq_zero.1 h6.symm)
      exact Int.le_of_dvd hpos (hs.1 y hy)
    rcases h4.eq_or_lt with h5 | h5
    · left
      have hrr := short_on_horizon (n := n) h0 h1 h2 h5.symm t
      refine ⟨h5.symm, ?_⟩
      rw [horizon_eq (isRot_realJ h) (muExt_pos ha).le (rExt_pos ha) (XX_extremal ha) (extremal_out ha), hr]
      exact ⟨by show 0 < rr a _; rw [hrr]; exact h0, hrr⟩
    · right
      obtain ⟨hd, hlt⟩ := long_outside (n := n) h1 h2 h5 t
      refine ⟨h5, hd, fun hmem => ?_⟩
      rw [extremal_region (isRot_realJ h) ha, hr] at hmem
      exact absurd hmem.2 (not_le.2 hlt)

/-- **E8 in the `d = 10` hole**, by the Hamming code. -/
theorem ham_in_hole : LatticeInHole hamGen (pairJ 8) 3 := latticeInHole_of ham_turn hamming_rung.1 rfl

/-- **`E8^k` in the hole of dimension `8k + 2`**, `k = j + 1`. -/
theorem hamPow_in_hole (j : ℕ) : LatticeInHole (hamPow (j + 1)) (blockGen fun _ : Fin (j + 1) => pairJ 8) (4 * j + 3) :=
  latticeInHole_of (hamPow_turn _) (hamPow_rung j).1 (by ring)

/-- **`D₁₆⁺` in the `d = 18` hole.** -/
theorem d16_in_hole : LatticeInHole d16Gen (pairJ 16) 7 := latticeInHole_of d16_turn d16_rung.1 rfl

/-- **The Golay lattice in the `d = 26` hole.** -/
theorem golay_in_hole : LatticeInHole golayGen golayJ 11 := latticeInHole_of golay_turn golay_rung.1 rfl

/-- **The 240 roots of E8 on the horizon of the `d = 10` hole** with `r₀ = ½`, `a = √7/2`, `μ = 32`: it is a vacuum black hole, E8 has
240 vectors of the shortest length, each is on the event horizon at every time, and every other non-zero vector of E8 is
outside the hole. -/
theorem e8_in_hole : IsVacuumBlackHole (mp 3 32 (√7 / 2) (realJ (pairJ 8))) (dom (√7 / 2)) ∧
    {y : Fin 8 → ℤ | y ∈ constrA hamGen ∧ y ⬝ᵥ y = 4}.ncard = 240 ∧
    ∀ y ∈ constrA hamGen, y ≠ 0 → ∀ t : ℝ,
      (y ⬝ᵥ y = 4 ∧ latPt (√2)⁻¹ t 0 y ∈
          frontier (blackHoleRegion (mp 3 32 (√7 / 2) (realJ (pairJ 8))) (dom (√7 / 2))) ∩ dom (√7 / 2)) ∨
        (4 < y ⬝ᵥ y ∧ latPt (√2)⁻¹ t 0 y ∈
          dom (√7 / 2) \ blackHoleRegion (mp 3 32 (√7 / 2) (realJ (pairJ 8))) (dom (√7 / 2))) := by
  have h7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have ha : 0 < √7 / 2 := by positivity
  have hr : rExt 3 (√7 / 2) = 1 / 2 := by
    unfold rExt
    rw [show (2 * ((3 : ℕ) : ℝ) + 1) = 7 by norm_num]; field_simp
  have ha2 : (√7 / 2) ^ 2 = 7 / 4 := by rw [div_pow, h7]; norm_num
  have hμ : muExt 3 (√7 / 2) = 32 := by unfold muExt; rw [hr, ha2]; norm_num
  have h := ham_in_hole
  refine ⟨(h.hole 32 _ (by norm_num) ha).2 hμ.le, ?_, ?_⟩
  · have := RH.CodeDescent.units_tower.2.2.2
    rw [RH.CodeDescent.lam_three, ← constrA_hamGen] at this
    exact this
  · have := h.horizon (1 / 2) (√7 / 2) (by norm_num) ha (by norm_num) (by rw [ha2]; norm_num)
    rwa [hμ] at this

/-! ## 3. Light loops on the lattice -/

/-- The end of a light loop from a lattice point, when its turn takes `y` to `y'`. -/
theorem loopEnd_latPt {μ a c t z r2 : ℝ} {y y' : Fin n → ℤ}
    (h : ∀ i, (y' i : ℝ) = Real.cos (loopTurn m μ a (rr a (latPt c t z y)) r2) * y i
      + Real.sin (loopTurn m μ a (rr a (latPt c t z y)) r2) * ((J *ᵥ y) i : ℤ)) :
    loopEnd m μ a (realJ J) (latPt c t z y) r2 = latPt c (t + loopTime m μ a (rr a (latPt c t z y)) r2) z y' := by
  funext α; revert α
  refine forall_ix ?_ ?_ fun i => ?_
  · simp [loopEnd, RH.MPHole.turn, latPt]
  · simp [loopEnd, RH.MPHole.turn, latPt]
  · simp only [loopEnd, RH.MPHole.turn, reduceCtorEq, if_false, add_zero]
    rw [jw_latPt]; simp only [latPt]; rw [h]; ring

/-- **A light loop keeps the lattice exactly when its turn is a multiple of a quarter turn.** -/
theorem loop_keeps_iff (h : Turn gen J) (horth : gen * genᵀ = 0) (hn : 0 < n) (m : ℕ) (μ a r1 r2 : ℝ) :
    (∀ y ∈ constrA gen, ∃ y' ∈ constrA gen, ∀ i, (y' i : ℝ) = Real.cos (loopTurn m μ a r1 r2) * y i
        + Real.sin (loopTurn m μ a r1 r2) * ((J *ᵥ y) i : ℤ)) ↔ ∃ q : ℤ, loopTurn m μ a r1 r2 = q * (Real.pi / 2) :=
  h.keeps_iff horth hn _

/-- **Light loops carry the lattice to itself.** Outside a horizon `r₊`, for every radius `r₁` and every number `q` of quarter turns
there is a turning radius `r₂` such that light from every lattice point at radius `r₁` goes in to `r₂` and comes back to `r₁` at a
lattice point. -/
theorem loop_lattice (h : Turn gen J) (horth : gen * genᵀ = 0) (hn : 0 < n) {μ a rp r1 : ℝ} (hμ : 0 ≤ μ) (ha : 0 < a)
    (hrp : 0 < rp) (h0 : XX m μ a rp = 0) (hout : ∀ r, rp < r → 0 < XX m μ a r) (h1 : rp < r1) (q : ℕ) :
    ∃ r2, rp < r2 ∧ r2 ≤ r1 ∧ loopTurn m μ a r1 r2 = -(q * (Real.pi / 2)) ∧
      ∀ (c t z : ℝ) (y : Fin n → ℤ), y ∈ constrA gen → rr a (latPt c t z y) = r1 →
        ∃ y' ∈ constrA gen, ∃ x, rr a x = r2 ∧ Reaches (mp m μ a (realJ J)) (dom a) (latPt c t z y) x ∧
          Reaches (mp m μ a (realJ J)) (dom a) x (latPt c (t + loopTime m μ a r1 r2) z y') := by
  obtain ⟨r2, h2, h3, h4⟩ := exists_turning hμ ha hrp h0 hout h1 (θ := q * (Real.pi / 2)) (by positivity)
  refine ⟨r2, h2, h3, h4, fun c t z y hy hr => ?_⟩
  obtain ⟨y', hy', he⟩ := (loop_keeps_iff h horth hn m μ a r1 r2).2 ⟨-q, by rw [h4]; push_cast; ring⟩ y hy
  have hd : latPt c t z y ∈ dom a := by show 0 < rr a _; rw [hr]; exact hrp.trans h1
  obtain ⟨x, hx, hx1, hx2⟩ := light_loop (m := m) (isRot_realJ h) hμ ha hd (hrp.trans h2) (by rw [hr]; exact h3)
    fun s hs => hout s (h2.trans_le hs)
  refine ⟨y', hy', x, hx, hx1, ?_⟩
  rw [loopEnd_latPt (y' := y') (by rw [hr]; exact he), hr] at hx2
  exact hx2

/-- **Light loops with the angle of a step `a' + b'J`.** For integers `a', b'` there is a turning radius whose loop turns the rotation
space so that, times `√N`, `N = a'² + b'²`, it maps the lattice into itself by `a' + b'J`; its angle has `2 √N cos θ = 2a'`. -/
theorem loop_step (J : Matrix (Fin n) (Fin n) ℤ) {μ a rp r1 : ℝ} (hμ : 0 ≤ μ) (ha : 0 < a) (hrp : 0 < rp)
    (h0 : XX m μ a rp = 0) (hout : ∀ r, rp < r → 0 < XX m μ a r) (h1 : rp < r1) (a' b' : ℤ) :
    ∃ r2, rp < r2 ∧ r2 ≤ r1 ∧ 2 * √((a' : ℝ) ^ 2 + b' ^ 2) * Real.cos (loopTurn m μ a r1 r2) = 2 * a' ∧
      ∀ (y : Fin n → ℤ) (i : Fin n), (((a' • y + b' • (J *ᵥ y)) i : ℤ) : ℝ)
        = √((a' : ℝ) ^ 2 + b' ^ 2) * (Real.cos (loopTurn m μ a r1 r2) * y i
          + Real.sin (loopTurn m μ a r1 r2) * ((J *ᵥ y) i : ℤ)) := by
  obtain ⟨θ, h3, -, h4⟩ := Turn.step_angle J a' b'
  obtain ⟨N, hN⟩ := exists_nat_gt (θ / (2 * Real.pi))
  have hpi := Real.two_pi_pos
  have h5 : 0 ≤ (N : ℤ) * (2 * Real.pi) - θ := by
    rw [div_lt_iff₀ hpi] at hN; push_cast; linarith
  obtain ⟨r2, hr, hr', he⟩ := exists_turning hμ ha hrp h0 hout h1 h5
  have e : loopTurn m μ a r1 r2 = θ - (N : ℤ) * (2 * Real.pi) := by rw [he]; ring
  refine ⟨r2, hr, hr', ?_, fun y i => ?_⟩
  · rw [e, Real.cos_sub_int_mul_two_pi]; exact h3
  · rw [e, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]; exact h4 y i

/-! ## 4. The ergosurface -/

/-- **The ergosurface of Kerr's spacetime**: `g_tt = 0` exactly where `r² − 2Mr + a² cos² θ = 0`. -/
theorem ergo_kerr {M a : ℝ} {J : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ} {x : Ix (Fin 1 × Fin 2) → ℝ} (hx : x ∈ dom a) :
    mp 0 (2 * M) a J x (Sum.inl 0) (Sum.inl 0) = 0 ↔ rr a x ^ 2 - 2 * M * rr a x + a ^ 2 * cc a x ^ 2 = 0 := by
  have hS := SS_pos hx
  have h : mp 0 (2 * M) a J x (Sum.inl 0) (Sum.inl 0) = -(rr a x ^ 2 - 2 * M * rr a x + a ^ 2 * cc a x ^ 2) / SS a x := by
    unfold mp
    rw [ks_apply]
    simp only [if_true, sgn, kk, HH, psi, pow_zero, one_mul, mul_one]
    field_simp; unfold SS; ring
  rw [h, div_eq_zero_iff, neg_eq_zero]
  exact ⟨fun h => h.resolve_right hS.ne', Or.inl⟩

/-- **The ergosurface of the hole of `p` at a Hecke value.** In Kerr's spacetime with `M = (p + 1)/4`, `a = √p/2`, at the polar angle
with `λ = 2 √p cos θ`: `λ² ≤ 4p`, and `g_tt = 0` exactly at `r = ((p + 1) ± √((p + 1)² − λ²))/4`. -/
theorem ergo_prime {p : ℝ} (hp : 0 < p) {J : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ} {x : Ix (Fin 1 × Fin 2) → ℝ}
    (hx : x ∈ dom (√p / 2)) {lam : ℝ} (hl : lam = 2 * √p * cc (√p / 2) x) :
    lam ^ 2 ≤ 4 * p ∧ (mp 0 (2 * ((p + 1) / 4)) (√p / 2) J x (Sum.inl 0) (Sum.inl 0) = 0 ↔
      rr (√p / 2) x = ((p + 1) + √((p + 1) ^ 2 - lam ^ 2)) / 4 ∨ rr (√p / 2) x = ((p + 1) - √((p + 1) ^ 2 - lam ^ 2)) / 4) := by
  have hs : √p ^ 2 = p := Real.sq_sqrt hp.le
  have hl2 : lam ^ 2 = 4 * p * cc (√p / 2) x ^ 2 := by rw [hl, mul_pow, mul_pow, hs]; ring
  have hle : lam ^ 2 ≤ 4 * p := by rw [hl2]; nlinarith [cc_sq_le hx]
  have hnn : 0 ≤ (p + 1) ^ 2 - lam ^ 2 := by nlinarith [sq_nonneg (p - 1)]
  have hq := Real.sq_sqrt hnn
  refine ⟨hle, ?_⟩
  rw [ergo_kerr hx]
  set r := rr (√p / 2) x
  set s := √((p + 1) ^ 2 - lam ^ 2)
  have h : r ^ 2 - 2 * ((p + 1) / 4) * r + (√p / 2) ^ 2 * cc (√p / 2) x ^ 2
      = (r - ((p + 1) + s) / 4) * (r - ((p + 1) - s) / 4) := by
    rw [div_pow, hs]; linear_combination (1 / 16) * hq - (1 / 16) * hl2
  rw [h, mul_eq_zero, sub_eq_zero, sub_eq_zero]

end RH.MPHole
