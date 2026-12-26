import Vendor.Whole.Dec26.DiracTwistor.SortedValues
import Vendor.Whole.Dec26.DiracTwistor.AngularSimple
import Vendor.Whole.Dec26.DiracTwistor.SpinValue

/-!
# The values of the electron's constant at every spin, from finite pieces

Tom, 2026-12-26: "larger spins, where neighbouring bands can touch".

On the polynomial pairs of degree at most `n` the angular operator with spin, cut down to that piece (`cut`), has `2(n + 1)` values in order (`cutVal`). Without spin they are the whole numbers `±(j + m + 1)`, and by `weyl` each moves no
faster than the spin. So the place in the order names a value for every spin. `gv m j p` is the limit of the values with the name `j` as `n` grows.

* `gv_zero`: without spin it is the whole number `nu m j`.
* **`gv_lipschitz`**: `|gv m j p − gv m j p'| ≤ ‖p − p'‖`, for all spins.
* **`gv_solution`**: it is a value of the electron's constant: there is a bounded solution, and the solutions with different names are at right angles.
* **`gv_strictMono`**: different names have different values, in the order of the whole numbers, at every spin.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Set MeasureTheory Filter Topology Polynomial
open scoped InnerProductSpace ComplexConjugate

/-! ## The names -/

/-- The whole numbers in order: `j + m + 1` for `j ≥ 0` and `j − m` for `j < 0`. -/
def nu (m : ℕ) (j : ℤ) : ℝ := if 0 ≤ j then (j : ℝ) + m + 1 else (j : ℝ) - m

theorem nu_strictMono (m : ℕ) : StrictMono (nu m) := by
  intro i j hij
  have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold nu
  split_ifs with h1 h2 h2
  · linarith
  · omega
  · linarith
  · linarith

/-- Each is a value without spin, of a pair of a degree given by its name. -/
theorem nu_value (m : ℕ) (j : ℤ) : ∃ Φ : ℂ[X] × ℂ[X], Φ ≠ 0 ∧ polT m Φ = ((nu m j : ℝ) : ℂ) • Φ ∧ ∀ n : ℕ, -(n + 1 : ℤ) ≤ j → j ≤ n → Φ ∈ polF n := by
  rcases le_or_gt 0 j with hj | hj
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    obtain ⟨Φ, h0, h⟩ := polT_exists m i (σ := 1) (by norm_num)
    have hv : polT m Φ = ((nu m i : ℝ) : ℂ) • Φ := by rw [h, nu, if_pos hj]; push_cast; ring_nf
    refine ⟨Φ, h0, hv, fun n _ hn => ?_⟩
    obtain ⟨i', hi, hmem⟩ := polT_value_mem m h0 hv
    have e : i' = i := by
      have h1 : nu m i ^ 2 = ((i' + m + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hi
      rw [nu, if_pos hj] at h1
      have h2 : ((i : ℕ) : ℝ) + m + 1 = ((i' + m + 1 : ℕ) : ℝ) := (sq_eq_sq₀ (by positivity) (by positivity)).1 (by exact_mod_cast h1)
      have h3 : i + m + 1 = i' + m + 1 := by exact_mod_cast h2
      omega
    exact polF_mono (by omega) (e ▸ hmem)
  · obtain ⟨i, hi⟩ : ∃ i : ℕ, j = -(i : ℤ) - 1 := ⟨(-j - 1).toNat, by omega⟩
    obtain ⟨Φ, h0, h⟩ := polT_exists m i (σ := -1) (by norm_num)
    have hnu : nu m j = -((i : ℝ) + m + 1) := by rw [nu, if_neg (by omega), hi]; push_cast; ring
    have hv : polT m Φ = ((nu m j : ℝ) : ℂ) • Φ := by rw [h, hnu]; push_cast; ring_nf
    refine ⟨Φ, h0, hv, fun n hn _ => ?_⟩
    obtain ⟨i', hi', hmem⟩ := polT_value_mem m h0 hv
    have e : i' = i := by
      have h1 : nu m j ^ 2 = ((i' + m + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hi'
      rw [hnu, neg_sq] at h1
      have h2 : ((i : ℕ) : ℝ) + m + 1 = ((i' + m + 1 : ℕ) : ℝ) := (sq_eq_sq₀ (by positivity) (by positivity)).1 h1
      have h3 : i + m + 1 = i' + m + 1 := by exact_mod_cast h2
      omega
    exact polF_mono (by omega) (e ▸ hmem)

/-! ## The finite pieces -/

/-- The piece of degree at most `n`, as vectors. -/
def piece (m n : ℕ) : Submodule ℂ (Lp Two 2 angν) := (polF n).map (polι m)

instance (m n : ℕ) : FiniteDimensional ℂ (piece m n) := by
  have := polF_finite n
  exact inferInstanceAs (FiniteDimensional ℂ ((polF n).map (polι m)))

/-- Pairs as vectors. -/
def pieceEquiv (m n : ℕ) : polF n ≃ₗ[ℂ] piece m n := Submodule.equivMapOfInjective (polι m) (polι_injective m) (polF n)

theorem pieceEquiv_coe (m n : ℕ) (y : polF n) : ((pieceEquiv m n y : piece m n) : Lp Two 2 angν) = polι m (y : ℂ[X] × ℂ[X]) := rfl

theorem piece_finrank (m n : ℕ) : Module.finrank ℂ (piece m n) = 2 * (n + 1) := by
  let f : (degreeLT ℂ (n + 1) × degreeLT ℂ (n + 1)) ≃ₗ[ℂ] polF n :=
    { toFun := fun x => ⟨((x.1 : ℂ[X]), (x.2 : ℂ[X])), ⟨x.1.2, x.2.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => (⟨y.1.1, y.2.1⟩, ⟨y.1.2, y.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : Module.finrank ℂ (degreeLT ℂ (n + 1)) = n + 1 := (degreeLTEquiv ℂ (n + 1)).finrank_eq.trans (Module.finrank_fin_fun ℂ)
  have := Module.Finite.equiv (degreeLTEquiv ℂ (n + 1)).symm
  rw [← (pieceEquiv m n).finrank_eq, ← f.finrank_eq, Module.finrank_prod, h1]
  ring

/-- The operator with the spin `p = (aω, aμ)`, cut down to the piece. -/
def cut (m n : ℕ) (p : ℝ × ℝ) : piece m n →ₗ[ℂ] piece m n :=
  (pieceEquiv m n).toLinearMap ∘ₗ (polT m).restrict (polT_mem m n) ∘ₗ (pieceEquiv m n).symm.toLinearMap - (((piece m n).orthogonalProjectionOnto.comp ((spinOp 1 p.1 p.2).comp (piece m n).subtypeL)).toLinearMap)

theorem cut_apply (m n : ℕ) (p : ℝ × ℝ) (y : polF n) :
    ((cut m n p (pieceEquiv m n y) : piece m n) : Lp Two 2 angν) = polι m (polT m y) - (piece m n).starProjection (spinOp 1 p.1 p.2 (polι m y)) := by
  show ((pieceEquiv m n ((polT m).restrict (polT_mem m n) ((pieceEquiv m n).symm (pieceEquiv m n y))) - _ : piece m n) : Lp Two 2 angν) = _
  rw [(pieceEquiv m n).symm_apply_apply, Submodule.coe_sub, pieceEquiv_coe]
  rfl

theorem cut_symm (m n : ℕ) (p : ℝ × ℝ) : (cut m n p).IsSymmetric := fun u v => by
  obtain ⟨u, rfl⟩ := (pieceEquiv m n).surjective u
  obtain ⟨v, rfl⟩ := (pieceEquiv m n).surjective v
  have hu : polι m (u : ℂ[X] × ℂ[X]) ∈ piece m n := ⟨u, u.2, rfl⟩
  have hv : polι m (v : ℂ[X] × ℂ[X]) ∈ piece m n := ⟨v, v.2, rfl⟩
  have hs : ⟪polι m (polT m u), polι m (v : ℂ[X] × ℂ[X])⟫_ℂ = ⟪polι m (u : ℂ[X] × ℂ[X]), polι m (polT m v)⟫_ℂ := green_inner (polPair m u) (polPair m v)
  rw [Submodule.coe_inner, Submodule.coe_inner, cut_apply, cut_apply, pieceEquiv_coe, pieceEquiv_coe, inner_sub_left, inner_sub_right, hs, Submodule.inner_starProjection_left_eq_right,
    ← Submodule.inner_starProjection_left_eq_right, ← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hu, Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hv, spinOp_symm]

theorem cut_sub (m n : ℕ) (p p' : ℝ × ℝ) (x : piece m n) : ‖cut m n p x - cut m n p' x‖ ≤ ‖p - p'‖ * ‖x‖ := by
  obtain ⟨y, rfl⟩ := (pieceEquiv m n).surjective x
  rw [Submodule.coe_norm, Submodule.coe_sub, cut_apply, cut_apply, Submodule.coe_norm, pieceEquiv_coe, sub_sub_sub_cancel_left, ← map_sub, ← ContinuousLinearMap.sub_apply, spinOp_sub]
  refine ((piece m n).norm_starProjection_apply_le _).trans ((spinOp_norm 1 _ _ _).trans ?_)
  rw [pnorm, norm_sub_rev]

/-- The values of the cut operator, in decreasing order. -/
def cutVal (m n : ℕ) (p : ℝ × ℝ) : Fin (2 * (n + 1)) → ℝ := (cut_symm m n p).eigenvalues (piece_finrank m n)

/-- Its directions. -/
def cutVec (m n : ℕ) (p : ℝ × ℝ) : OrthonormalBasis (Fin (2 * (n + 1))) ℂ (piece m n) := (cut_symm m n p).eigenvectorBasis (piece_finrank m n)

theorem cutVal_move (m n : ℕ) (p p' : ℝ × ℝ) (i : Fin (2 * (n + 1))) : |cutVal m n p i - cutVal m n p' i| ≤ ‖p - p'‖ := weyl _ _ _ (cut_sub m n p p') i

/-- **Without spin the list is the list of the whole numbers.** -/
theorem cutVal_zero (m n : ℕ) : cutVal m n 0 = fun i : Fin (2 * (n + 1)) => nu m ((n : ℤ) - ((i : ℕ) : ℤ)) := by
  refine sorted_eq ((cut_symm m n 0).eigenvalues_antitone _) (fun i j hij => nu_strictMono m (by have : (i : ℕ) < j := hij; omega)) fun i => ?_
  obtain ⟨Φ, h0, h, hmem⟩ := nu_value m ((n : ℤ) - i)
  have hi := i.2
  have hΦ : Φ ∈ polF n := hmem n (by omega) (by omega)
  have hne : pieceEquiv m n ⟨Φ, hΦ⟩ ≠ 0 := fun h1 => h0 (congrArg Subtype.val ((pieceEquiv m n).map_eq_zero_iff.1 h1))
  have hz : spinOp 1 ((0 : ℝ × ℝ)).1 ((0 : ℝ × ℝ)).2 (polι m Φ) = 0 := by rw [spinOp_split]; simp
  have he : cut m n 0 (pieceEquiv m n ⟨Φ, hΦ⟩) = ((nu m ((n : ℤ) - i) : ℝ) : ℂ) • pieceEquiv m n ⟨Φ, hΦ⟩ := by
    refine Subtype.ext ?_
    rw [cut_apply, hz, map_zero, sub_zero, h, map_smul]; rfl
  have hE : Module.End.HasEigenvalue (cut m n 0) ((nu m ((n : ℤ) - i) : ℝ) : ℂ) := Module.End.hasEigenvalue_of_hasEigenvector (x := pieceEquiv m n ⟨Φ, hΦ⟩) ⟨Module.End.mem_eigenspace_iff.2 he, hne⟩
  obtain ⟨j, hj⟩ := (cut_symm m n 0).exists_eigenvalues_eq (piece_finrank m n) hE
  exact ⟨j, Complex.ofReal_injective hj⟩

/-! ## The value with a given name, in a finite piece -/

/-- The place of the name `j` in the list. -/
def nth (n : ℕ) (j : ℤ) (h : -(n + 1 : ℤ) ≤ j ∧ j ≤ n) : Fin (2 * (n + 1)) := ⟨((n : ℤ) - j).toNat, by omega⟩

/-- The value with the name `j` in the `n`-th piece. -/
def named (m : ℕ) (j : ℤ) (p : ℝ × ℝ) (n : ℕ) : ℝ := if h : -(n + 1 : ℤ) ≤ j ∧ j ≤ n then cutVal m n p (nth n j h) else nu m j

/-- Its direction. -/
def namedVec (m : ℕ) (j : ℤ) (p : ℝ × ℝ) (n : ℕ) : Lp Two 2 angν := if h : -(n + 1 : ℤ) ≤ j ∧ j ≤ n then ((cutVec m n p (nth n j h) : piece m n) : Lp Two 2 angν) else 0

theorem named_move (m : ℕ) (j : ℤ) (p p' : ℝ × ℝ) (n : ℕ) : |named m j p n - named m j p' n| ≤ ‖p - p'‖ := by
  unfold named
  split_ifs with h
  · exact cutVal_move m n p p' _
  · rw [sub_self, abs_zero]; exact norm_nonneg _

theorem named_zero (m : ℕ) (j : ℤ) (n : ℕ) : named m j 0 n = nu m j := by
  unfold named
  split_ifs with h
  · rw [cutVal_zero]
    simp only [nth]
    congr 1
    omega
  · rfl

theorem named_near (m : ℕ) (j : ℤ) (p : ℝ × ℝ) (n : ℕ) : |named m j p n - nu m j| ≤ ‖p‖ := by
  have := named_move m j p 0 n
  rwa [named_zero, sub_zero] at this

theorem eventually_place (j : ℤ) : ∀ᶠ n : ℕ in atTop, -(n + 1 : ℤ) ≤ j ∧ j ≤ n := by
  filter_upwards [eventually_ge_atTop j.natAbs] with n hn
  omega

theorem named_mono (m : ℕ) {i j : ℤ} (hij : i ≤ j) (p : ℝ × ℝ) : ∀ᶠ n : ℕ in atTop, named m i p n ≤ named m j p n := by
  filter_upwards [eventually_place i, eventually_place j] with n hi hj
  unfold named
  rw [dif_pos hi, dif_pos hj]
  refine (cut_symm m n p).eigenvalues_antitone _ ?_
  show ((n : ℤ) - j).toNat ≤ ((n : ℤ) - i).toNat
  omega

/-- The direction is a pair of polynomials of length one, and the operator multiplies it by the value, up to what sticks out of the piece. -/
theorem namedVec_spec (m : ℕ) (j : ℤ) (p : ℝ × ℝ) {n : ℕ} (h : -(n + 1 : ℤ) ≤ j ∧ j ≤ n) : ∃ x : ℂ[X] × ℂ[X], polι m x = namedVec m j p n ∧ ‖namedVec m j p n‖ = 1 ∧
    polι m (polT m x) = ((named m j p n : ℝ) : ℂ) • namedVec m j p n + (piece m n).starProjection (spinOp 1 p.1 p.2 (namedVec m j p n)) := by
  obtain ⟨y, hy⟩ := (pieceEquiv m n).surjective (cutVec m n p (nth n j h))
  have e1 : namedVec m j p n = polι m (y : ℂ[X] × ℂ[X]) := by rw [namedVec, dif_pos h, ← hy]; rfl
  refine ⟨y, e1.symm, ?_, ?_⟩
  · rw [namedVec, dif_pos h, ← Submodule.coe_norm]; exact (cutVec m n p).orthonormal.1 _
  · have h1 : cut m n p (cutVec m n p (nth n j h)) = ((cutVal m n p (nth n j h) : ℝ) : ℂ) • cutVec m n p (nth n j h) := (cut_symm m n p).apply_eigenvectorBasis (piece_finrank m n) _
    rw [← hy] at h1
    have h2 := congrArg Subtype.val h1
    rw [cut_apply, Submodule.coe_smul, pieceEquiv_coe, ← e1] at h2
    rw [named, dif_pos h, ← h2, sub_add_cancel]

theorem namedVec_perp (m : ℕ) {i j : ℤ} (hij : i ≠ j) (p : ℝ × ℝ) (n : ℕ) : ⟪namedVec m i p n, namedVec m j p n⟫_ℂ = 0 := by
  unfold namedVec
  split_ifs with h1 h2
  · rw [← Submodule.coe_inner]
    refine (cutVec m n p).orthonormal.2 fun h => hij ?_
    have := congrArg Fin.val h
    simp only [nth] at this
    omega
  · rw [inner_zero_right]
  · rw [inner_zero_left]
  · rw [inner_zero_left]

/-! ## The limit -/

/-- A way to go to infinity along which every bounded list has a limit. -/
def far : Ultrafilter ℕ := hyperfilter ℕ

theorem far_le : (far : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

theorem exists_gv (m : ℕ) (j : ℤ) (p : ℝ × ℝ) : ∃ l : ℝ, Tendsto (named m j p) far (𝓝 l) := by
  obtain ⟨l, _, hl⟩ := (isCompact_Icc (a := nu m j - ‖p‖) (b := nu m j + ‖p‖)).ultrafilter_le_nhds' (far.map (named m j p)) (Ultrafilter.mem_map.2 (Filter.univ_mem' fun n => by
    have := abs_le.1 (named_near m j p n)
    show nu m j - ‖p‖ ≤ named m j p n ∧ named m j p n ≤ nu m j + ‖p‖
    constructor <;> linarith))
  exact ⟨l, hl⟩

/-- **The value with the name `j` at the spin `p = (aω, aμ)`.** -/
def gv (m : ℕ) (j : ℤ) (p : ℝ × ℝ) : ℝ := (exists_gv m j p).choose

theorem gv_lim (m : ℕ) (j : ℤ) (p : ℝ × ℝ) : Tendsto (named m j p) far (𝓝 (gv m j p)) := (exists_gv m j p).choose_spec

/-- Without spin it is the whole number. -/
theorem gv_zero (m : ℕ) (j : ℤ) : gv m j 0 = nu m j := tendsto_nhds_unique (gv_lim m j 0) (by rw [show named m j 0 = fun _ => nu m j from funext (named_zero m j)]; exact tendsto_const_nhds)

/-- **It moves no faster than the spin**, however large the spin is. -/
theorem gv_lipschitz (m : ℕ) (j : ℤ) (p p' : ℝ × ℝ) : |gv m j p - gv m j p'| ≤ ‖p - p'‖ := le_of_tendsto ((gv_lim m j p).sub (gv_lim m j p')).abs (Eventually.of_forall (named_move m j p p'))

theorem gv_mono (m : ℕ) (p : ℝ × ℝ) {i j : ℤ} (h : i ≤ j) : gv m i p ≤ gv m j p := le_of_tendsto_of_tendsto (gv_lim m i p) (gv_lim m j p) (far_le (named_mono m h p))

/-! ## Pairs with bounded images are compact -/

/-- Polynomial pairs that are bounded together with their images under the operator without spin lie in a compact set. -/
theorem graph_compact (m : ℕ) (r C : ℝ) : IsCompact (closure {z : Lp Two 2 angν | ∃ y : ℂ[X] × ℂ[X], polι m y = z ∧ ‖polι m y‖ ≤ r ∧ ‖polι m (polT m y)‖ ≤ C}) := by
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  rcases lt_or_ge C 0 with hC | hC0
  · refine (totallyBounded_empty).subset fun z hz => ?_
    obtain ⟨y, _, _, h⟩ := hz
    exact absurd ((norm_nonneg _).trans h) (not_le.2 hC)
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨d, hd⟩ := exists_nat_gt (C / (ε / 2))
  have hd0 : (0 : ℝ) < d := (div_nonneg hC0 (by positivity)).trans_lt hd
  have hball : TotallyBounded (Subtype.val '' (Metric.closedBall (0 : piece m d) r)) := ((isCompact_closedBall (0 : piece m d) r).image continuous_subtype_val).totallyBounded
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.1 hball (ε / 2) (by positivity)
  refine ⟨t, ht, ?_⟩
  rintro _ ⟨y, rfl, h1, h2⟩
  obtain ⟨y', hy', h3, h4⟩ := tail_small (polι_injective m) (T := polT m) (F := polF) (fun x y => green_inner (polPair m x) (polPair m y)) polF_finite (polT_mem m) polF_cover (polT_grow m) d y
  have h5 : polι m y' ∈ Subtype.val '' (Metric.closedBall (0 : piece m d) r) := ⟨⟨polι m y', y', hy', rfl⟩, by rw [mem_closedBall_zero_iff, Submodule.coe_norm]; exact h3.trans h1, rfl⟩
  obtain ⟨c, hc, hdist⟩ := Set.mem_iUnion₂.1 (hcover h5)
  refine Set.mem_iUnion₂.2 ⟨c, hc, ?_⟩
  rw [Metric.mem_ball] at hdist ⊢
  have h6 : ‖polι m y - polι m y'‖ < ε / 2 := by
    have h7 : C < d * (ε / 2) := by rwa [div_lt_iff₀ (by positivity)] at hd
    by_contra h8
    push Not at h8
    nlinarith [mul_le_mul_of_nonneg_left h8 hd0.le]
  calc dist (polι m y) c ≤ dist (polι m y) (polι m y') + dist (polι m y') c := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by rw [dist_eq_norm]; exact add_lt_add h6 hdist
    _ = ε := by ring

/-- A vector in the closure of the graph that satisfies the equation is a solution. -/
theorem closure_solution (m : ℕ) {p : ℝ × ℝ} {l : ℝ} {S : Lp Two 2 angν} (hS : S ≠ 0) (h : (S, (l : ℂ) • S + spinOp 1 p.1 p.2 S) ∈ closure (Set.range fun x : ℂ[X] × ℂ[X] => (polι m x, polι m (polT m x)))) :
    ∃ (Sm Sp : ℝ → ℂ) (f : AngSol 1 p.1 ((m + 1 / 2 : ℝ) : ℂ) p.2 l Sm Sp), f.pair.memL.toLp = S := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 h
  choose s hs using hu
  have h1 : Tendsto (fun n => polι m (s n)) atTop (𝓝 S) := ((continuous_fst.tendsto _).comp hlim).congr fun n => by rw [Function.comp_apply, ← hs n]
  have h2 : Tendsto (fun n => polι m (polT m (s n))) atTop (𝓝 ((l : ℂ) • S + spinOp 1 p.1 p.2 S)) := ((continuous_snd.tendsto _).comp hlim).congr fun n => by rw [Function.comp_apply, ← hs n]
  exact limit_is_solution_vec m hS h1 h2

theorem piece_proj (m : ℕ) (z : Lp Two 2 angν) : Tendsto (fun n => (piece m n).starProjection z) atTop (𝓝 z) := by
  refine Submodule.starProjection_tendsto_self (piece m) (fun a b hab => Submodule.map_mono (polF_mono hab)) z ?_
  rw [top_le_iff, ← Submodule.dense_iff_topologicalClosure_eq_top]
  refine (polι_dense m).mono ?_
  rintro _ ⟨y, rfl⟩
  obtain ⟨n, hn⟩ := polF_cover y
  exact Submodule.mem_iSup_of_mem n ⟨y, hn, rfl⟩

/-- **The limit is a value**, and the directions converge to a solution. -/
theorem gv_vec (m : ℕ) (j : ℤ) (p : ℝ × ℝ) : ∃ S : Lp Two 2 angν, Tendsto (namedVec m j p) far (𝓝 S) ∧ ‖S‖ = 1 ∧ ∃ (Sm Sp : ℝ → ℂ) (f : AngSol 1 p.1 ((m + 1 / 2 : ℝ) : ℂ) p.2 (gv m j p) Sm Sp), f.pair.memL.toLp = S := by
  have hev : ∀ᶠ n : ℕ in (far : Filter ℕ), -(n + 1 : ℤ) ≤ j ∧ j ≤ n := far_le (eventually_place j)
  have hB : ∀ x, ‖spinOp 1 p.1 p.2 x‖ ≤ ‖p‖ * ‖x‖ := fun x => (spinOp_norm 1 p.1 p.2 x).trans (by rw [pnorm])
  -- the directions lie in a compact set
  have hmem : ∀ᶠ n in (far : Filter ℕ), namedVec m j p n ∈ closure {z : Lp Two 2 angν | ∃ y : ℂ[X] × ℂ[X], polι m y = z ∧ ‖polι m y‖ ≤ 1 ∧ ‖polι m (polT m y)‖ ≤ |nu m j| + ‖p‖ + ‖p‖} := by
    filter_upwards [hev] with n hn
    obtain ⟨x, e1, e2, e3⟩ := namedVec_spec m j p hn
    refine subset_closure ⟨x, e1, by rw [e1, e2], ?_⟩
    rw [e3]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, e2, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have := abs_sub_abs_le_abs_sub (named m j p n) (nu m j)
      linarith [named_near m j p n]
    · refine ((piece m n).norm_starProjection_apply_le _).trans ((hB _).trans ?_)
      rw [e2, mul_one]
  obtain ⟨S, _, hS⟩ := (graph_compact m 1 (|nu m j| + ‖p‖ + ‖p‖)).ultrafilter_le_nhds' (far.map (namedVec m j p)) (Ultrafilter.mem_map.2 hmem)
  have hS : Tendsto (namedVec m j p) far (𝓝 S) := hS
  have hS1 : ‖S‖ = 1 := by
    refine tendsto_nhds_unique hS.norm (tendsto_const_nhds.congr' ?_)
    filter_upwards [hev] with n hn
    exact (namedVec_spec m j p hn).choose_spec.2.1.symm
  refine ⟨S, hS, hS1, closure_solution m (fun h => by rw [h, norm_zero] at hS1; exact zero_ne_one hS1) ?_⟩
  -- the images converge as well
  have hBl : Tendsto (fun n => spinOp 1 p.1 p.2 (namedVec m j p n)) far (𝓝 (spinOp 1 p.1 p.2 S)) := ((spinOp 1 p.1 p.2).continuous.tendsto S).comp hS
  have hP : Tendsto (fun n => (piece m n).starProjection (spinOp 1 p.1 p.2 (namedVec m j p n))) far (𝓝 (spinOp 1 p.1 p.2 S)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (g := fun n => ‖spinOp 1 p.1 p.2 (namedVec m j p n) - spinOp 1 p.1 p.2 S‖ + ‖(piece m n).starProjection (spinOp 1 p.1 p.2 S) - spinOp 1 p.1 p.2 S‖) (fun n => ?_) ?_
    · have e : (piece m n).starProjection (spinOp 1 p.1 p.2 (namedVec m j p n)) - spinOp 1 p.1 p.2 S =
          (piece m n).starProjection (spinOp 1 p.1 p.2 (namedVec m j p n) - spinOp 1 p.1 p.2 S) + ((piece m n).starProjection (spinOp 1 p.1 p.2 S) - spinOp 1 p.1 p.2 S) := by rw [map_sub]; abel
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add ((piece m n).norm_starProjection_apply_le _) le_rfl)
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hBl).add (tendsto_iff_norm_sub_tendsto_zero.1 ((piece_proj m (spinOp 1 p.1 p.2 S)).mono_left far_le))
  have hT : Tendsto (fun n => ((named m j p n : ℝ) : ℂ) • namedVec m j p n + (piece m n).starProjection (spinOp 1 p.1 p.2 (namedVec m j p n))) far (𝓝 (((gv m j p : ℝ) : ℂ) • S + spinOp 1 p.1 p.2 S)) :=
    (((Complex.continuous_ofReal.tendsto _).comp (gv_lim m j p)).smul hS).add hP
  refine mem_closure_of_tendsto (hS.prodMk_nhds hT) ?_
  filter_upwards [hev] with n hn
  obtain ⟨x, e1, _, e3⟩ := namedVec_spec m j p hn
  exact ⟨x, Prod.ext e1 e3⟩

/-- Solutions with the same value are parallel vectors. -/
theorem AngSol.parallel {a w k μ : ℝ} {l l' : ℂ} {Sm Sp Sm' Sp' : ℝ → ℂ} (h : AngSol a w k μ l Sm Sp) (h' : AngSol a w k μ l' Sm' Sp') (e : l = l') : ∃ c : ℂ, h'.pair.memL.toLp = c • h.pair.memL.toLp := by
  subst e
  obtain ⟨c, hc⟩ := one_solution h h'
  refine ⟨c, Lp.ext ?_⟩
  filter_upwards [h'.pair.memL.coeFn_toLp, h.pair.memL.coeFn_toLp, Lp.coeFn_smul c (h.pair.memL.toLp (vec Sm Sp)), ae_restrict_mem measurableSet_Ioo] with t e1 e2 e3 ht
  rw [e1, e3, Pi.smul_apply, e2]
  obtain ⟨c1, c2⟩ := hc t ht
  ext i; fin_cases i
  · simp [vec, c1]; ring
  · simp [vec, c2]; ring

/-- **Values with different names never touch**, at any spin. -/
theorem gv_strictMono (m : ℕ) (p : ℝ × ℝ) : StrictMono fun j => gv m j p := by
  intro i j hij
  refine lt_of_le_of_ne (gv_mono m p hij.le) fun heq => ?_
  have heq : gv m i p = gv m j p := heq
  obtain ⟨S, hS, h1, Sm, Sp, f, hf⟩ := gv_vec m i p
  obtain ⟨S', hS', h1', Sm', Sp', f', hf'⟩ := gv_vec m j p
  have hperp : ⟪S, S'⟫_ℂ = 0 := tendsto_nhds_unique (hS.inner hS') (by simp only [namedVec_perp m hij.ne]; exact tendsto_const_nhds)
  obtain ⟨c, hc⟩ := f.parallel f' (by rw [heq])
  rw [hf, hf'] at hc
  rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, h1] at hperp
  have hc0 : c = 0 := by simpa using hperp
  rw [hc, hc0, zero_smul, norm_zero] at h1'
  exact zero_ne_one h1'

end RH.DiracTwistor
