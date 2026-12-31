import Vendor.Whole.Dec31.CurvatureGap.Basic

/-!
# The heat-bath flips on functions with a slope

The sweeps of `FlipContraction.lean` and `HeatBath.lean` follow the oscillation of a function in each link. Here they follow its slope in
each link, measured with the distance `gd` of `Basic.lean`.

**On a finite product of copies of `SU(N)`, for a positive continuous weight `ρ`:**
* `LipBound φ a`: `φ` has slope at most `a i` in the link `i`. `LipMoves ρ J C`: changing the link `j` moves the mean at the link `i ∈ J` of a
  function of slope `d` by at most `C i j · d` times the distance the link `j` moved. `OscMoves ρ J C`: the same with the oscillation `M` in
  place of the slope.
* `lip_flip`: a flip at `i` sends the slopes `a` to `upd C i a` (the slope form of `isFlip`).
* `leak_vec`: the statement of `leak` about the vector of slopes alone.
* **`lip_decay`**: two boundary conditions off `J` change the mean of a function of slopes `a` by at most `2 · 2√N · (∑ w a)/W` (the slope
  form of `boundary_decay`; `gd_le` turns the slopes that are left into oscillations).
* **`smooth_list`**: flipping each link of a list once turns a continuous function of oscillation at most `M`, with slopes outside the list,
  into a function with a slope in every link, and does not change its means. Each flip at `i` adds at most `M ∑_j C i j w j` to the weighted slopes.

**On the slab of `SlabFlip.lean`:**
* `staple_lip`: `staple`, with one more clause: the staple moves by at most as much as the one link that is changed. A link occurs once in a
  cell (`sEdge_injective`, side at least `2`), and `gd` is invariant under translations and inversion.
* `OneInfl ω φ K`, `OneInfl.many`, `slab_one`, `rhoV_one`: for a fixed function `φ` of one link whose mean moves by at most `K` times the
  distance one plaquette moved, the one-link laws of the slab, and of the slab with its last slice held, move by at most
  `infC K i j · gd (z j) (z' j)` (`Infl.many`, `slab_moves`, `rhoV_moves`).
* `lipMoves_rhoV`, `oscMoves_rhoV`: so `LipInfl ω τ` gives `LipMoves`, and `OscInfl ω c` gives `OscMoves`, with the matrices `infC τ`, `infC c`.

Not here: `LipInfl` for any weight. The three theorems of this part are in `Slab.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CurvatureGap

open MeasureTheory StatementsV3 Function RH.SpectralWeight RH.TransferOperator RH.HurwitzGauge

variable {N : ℕ}

/-! ## Flips of a weight on a finite product -/

section flips

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **The slopes of a function**: at most `a i` in the link `i`. -/
def LipBound (φ : (I → SUN N) → ℝ) (a : I → ℝ) : Prop :=
  ∀ i (z z' : I → SUN N), (∀ k, k ≠ i → z k = z' k) → |φ z - φ z'| ≤ a i * gd (z i) (z' i)

/-- The one-link laws at the links of `J`, on functions with a slope. -/
def LipMoves (ρ : (I → SUN N) → ℝ) (J : Finset I) (C : I → I → ℝ) : Prop :=
  ∀ i ∈ J, ∀ j, j ≠ i → ∀ z z' : I → SUN N, (∀ k, k ≠ j → z k = z' k) → ∀ (φ : SUN N → ℝ) (d : ℝ), 0 ≤ d →
    (∀ g g', |φ g - φ g'| ≤ d * gd g g') →
    |mean (sunHaar N) (fun g => ρ (update z i g)) φ - mean (sunHaar N) (fun g => ρ (update z' i g)) φ| ≤
      C i j * d * gd (z j) (z' j)

/-- The one-link laws at the links of `J`, on bounded functions. -/
def OscMoves (ρ : (I → SUN N) → ℝ) (J : Finset I) (C : I → I → ℝ) : Prop :=
  ∀ i ∈ J, ∀ j, j ≠ i → ∀ z z' : I → SUN N, (∀ k, k ≠ j → z k = z' k) → ∀ (φ : SUN N → ℝ) (M : ℝ), Continuous φ →
    (∀ g g', |φ g - φ g'| ≤ M) →
    |mean (sunHaar N) (fun g => ρ (update z i g)) φ - mean (sunHaar N) (fun g => ρ (update z' i g)) φ| ≤
      C i j * M * gd (z j) (z' j)

private theorem update_eq_of_off {i : I} {z z' : I → SUN N} (h : ∀ k, k ≠ i → z k = z' k) (g : SUN N) : update z i g = update z' i g := by
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk, h k hk]

private theorem update_off {i j : I} {z z' : I → SUN N} (h : ∀ k, k ≠ j → z k = z' k) (g : SUN N) :
    ∀ k, k ≠ j → update z i g k = update z' i g k := fun k hk => by
  by_cases hki : k = i
  · subst hki; simp
  · simp [hki, h k hk]

/-- A flip at `i` does not see the link `i`. -/
theorem flip_free (ρ : (I → SUN N) → ℝ) {i : I} (φ : (I → SUN N) → ℝ) {z z' : I → SUN N} (h : ∀ k, k ≠ i → z k = z' k) :
    SpectralWeight.flip (sunHaar N) ρ i φ z = SpectralWeight.flip (sunHaar N) ρ i φ z' := by
  unfold SpectralWeight.flip
  simp only [update_eq_of_off h]

/-- The mean with a boundary condition `y` off `J`. -/
def endMean (ρ : (I → SUN N) → ℝ) (J : Finset I) (y : I → SUN N) (ψ : (I → SUN N) → ℝ) : ℝ :=
  mean (Measure.pi fun _ : I => sunHaar N) (fun z => ρ (ov J y z)) fun z => ψ (ov J y z)

/-- The vector statement of `leak`: the slopes that are left after many sweeps. -/
theorem leak_vec {J : Finset I} {C : I → I → ℝ} (hC0 : ∀ i j, 0 ≤ C i j) {w : I → ℝ} (hw1 : ∀ j ∈ J, 1 ≤ w j) {W : ℝ} (hW : 0 < W)
    (hwW : ∀ j, j ∉ J → W ≤ w j) {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1) (hrow : ∀ i ∈ J, ∑ j, C i j * w j ≤ α * w i) {d : I → ℝ}
    (hd : ∀ k, 0 ≤ d k) {ε : ℝ} (hε : 0 < ε) : ∃ K : ℕ, ∑ j, (sweepVec C J.toList)^[K] d j ≤ ε + SpectralWeight.mass w d / W := by
  have hP : IsFlip (X := fun _ : I => Unit) (fun _ => True) (fun _ _ _ => 0) C J := fun i _ f d _ _ hd =>
    ⟨trivial, fun j x y _ => by rw [sub_self, abs_zero]; exact upd_nonneg hC0 hd j⟩
  obtain ⟨K, -, -, h⟩ := leak (f := fun _ => 0) hP hC0 hw1 hW hwW hα0 hα hrow J.toList J.nodup_toList (by simp) trivial
    (fun i x y _ => by rw [sub_self, abs_zero]; exact hd i) hd hε
  exact ⟨K, h⟩

variable {ρ : (I → SUN N) → ℝ} (hρ : Continuous ρ) (hp : ∀ z, 0 < ρ z)

include hρ hp

/-- A flip at `i` changes with the link `j` through the function and through the law of the link `i`. -/
theorem flip_step (i : I) {φ : (I → SUN N) → ℝ} (hφ : Continuous φ) {z z' : I → SUN N} {e f : ℝ}
    (h1 : ∀ g, |φ (update z i g) - φ (update z' i g)| ≤ e)
    (h2 : |mean (sunHaar N) (fun g => ρ (update z i g)) (fun g => φ (update z' i g)) -
      mean (sunHaar N) (fun g => ρ (update z' i g)) (fun g => φ (update z' i g))| ≤ f) :
    |SpectralWeight.flip (sunHaar N) ρ i φ z - SpectralWeight.flip (sunHaar N) ρ i φ z'| ≤ e + f := by
  have h3 := abs_mean_sub_le (sunHaar N) (hρ.comp (cont_update i z)) (fun _ => hp _) (hφ.comp (cont_update i z))
    (hφ.comp (cont_update i z')) h1
  exact (abs_sub_le _ _ _).trans (add_le_add h3 h2)

/-- **A flip on functions with slopes.** -/
theorem lip_flip {J : Finset I} {C : I → I → ℝ} (hC : LipMoves ρ J C) {i : I} (hi : i ∈ J) {φ : (I → SUN N) → ℝ} (hφ : Continuous φ)
    {a : I → ℝ} (ha : LipBound φ a) (ha0 : ∀ k, 0 ≤ a k) : LipBound (SpectralWeight.flip (sunHaar N) ρ i φ) (upd C i a) := by
  intro j z z' hzz
  unfold upd
  split_ifs with hj
  · subst hj
    rw [flip_free ρ φ hzz, sub_self, abs_zero, zero_mul]
  · have hji : ∀ y : I → SUN N, ∀ g, update y i g j = y j := fun y g => update_of_ne hj _ _
    refine (flip_step hρ hp i hφ (e := a j * gd (z j) (z' j)) (f := C i j * a i * gd (z j) (z' j)) (fun g => ?_)
      (hC i hi j hj z z' hzz _ (a i) (ha0 i) fun g g' => ?_)).trans (le_of_eq (by ring))
    · have h := ha j (update z i g) (update z' i g) (update_off hzz g)
      rwa [hji, hji] at h
    · have h := ha i (update z' i g) (update z' i g') fun k hk => by simp [hk]
      rwa [update_self, update_self] at h

/-- A flip does not raise the oscillation. -/
theorem flip_osc (i : I) {φ : (I → SUN N) → ℝ} (hφ : Continuous φ) {M : ℝ} (hM : ∀ z z', |φ z - φ z'| ≤ M) (z z' : I → SUN N) :
    |SpectralWeight.flip (sunHaar N) ρ i φ z - SpectralWeight.flip (sunHaar N) ρ i φ z'| ≤ M := by
  have h1 : ∀ (y : I → SUN N) (t : ℝ), (∀ g, |φ (update y i g) - t| ≤ M) → |SpectralWeight.flip (sunHaar N) ρ i φ y - t| ≤ M := fun y t h => by
    have h2 := abs_mean_sub_le (sunHaar N) (hρ.comp (cont_update i y)) (fun _ => hp _) (hφ.comp (cont_update i y))
      (continuous_const (y := t)) h
    rwa [mean_const (sunHaar N) (hρ.comp (cont_update i y)) (fun _ => hp _)] at h2
  refine h1 z _ fun g => ?_
  rw [abs_sub_comm]
  refine h1 z' _ fun g' => ?_
  exact hM _ _

theorem endMean_flip {J : Finset I} (y : I → SUN N) {i : I} (hi : i ∈ J) {φ : (I → SUN N) → ℝ} (hφ : Continuous φ) :
    endMean ρ J y (SpectralWeight.flip (sunHaar N) ρ i φ) = endMean ρ J y φ := mean_ov_flip (sunHaar N) hρ hp y hi hφ

/-- **A sweep on functions with slopes** (`sweep_bound`), and it keeps the means. -/
theorem lip_sweep {J : Finset I} {C : I → I → ℝ} (hC : LipMoves ρ J C) (hC0 : ∀ i j, 0 ≤ C i j) (L : List I) (hL : ∀ i ∈ L, i ∈ J) :
    ∀ {φ : (I → SUN N) → ℝ} {a : I → ℝ}, Continuous φ → LipBound φ a → (∀ k, 0 ≤ a k) →
      Continuous (sweep (X := fun _ : I => SUN N) (SpectralWeight.flip (sunHaar N) ρ) L φ) ∧
        LipBound (sweep (X := fun _ : I => SUN N) (SpectralWeight.flip (sunHaar N) ρ) L φ) (sweepVec C L a) ∧
          ∀ y, endMean ρ J y (sweep (X := fun _ : I => SUN N) (SpectralWeight.flip (sunHaar N) ρ) L φ) = endMean ρ J y φ := by
  induction L with
  | nil => exact fun hφ ha _ => ⟨hφ, ha, fun _ => rfl⟩
  | cons i L ih =>
    intro φ a hφ ha ha0
    have hi := hL i (List.mem_cons_self ..)
    obtain ⟨h1, h2, h3⟩ := ih (fun k hk => hL k (List.mem_cons_of_mem _ hk)) (flip_cont (sunHaar N) hρ hp i hφ)
      (lip_flip hρ hp hC hi hφ ha ha0) (upd_nonneg hC0 ha0)
    exact ⟨h1, h2, fun y => (h3 y).trans (endMean_flip hρ hp y hi hφ)⟩

/-- **The decay of a boundary condition on functions with slopes.** -/
theorem lip_decay {J : Finset I} {C : I → I → ℝ} (hC : LipMoves ρ J C) (hC0 : ∀ i j, 0 ≤ C i j) {w : I → ℝ} (hw1 : ∀ j ∈ J, 1 ≤ w j)
    {W : ℝ} (hW : 0 < W) (hwW : ∀ j, j ∉ J → W ≤ w j) {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1)
    (hrow : ∀ i ∈ J, ∑ j, C i j * w j ≤ α * w i) {φ : (I → SUN N) → ℝ} (hφ : Continuous φ) {a : I → ℝ} (ha : LipBound φ a)
    (ha0 : ∀ k, 0 ≤ a k) (y y' : I → SUN N) :
    |endMean ρ J y φ - endMean ρ J y' φ| ≤ 2 * (2 * Real.sqrt N) * (SpectralWeight.mass w a / W) := by
  set D := 2 * Real.sqrt N with hD
  have hD0 : 0 ≤ D := by positivity
  have hit : ∀ K : ℕ, Continuous ((sweep (X := fun _ : I => SUN N) (SpectralWeight.flip (sunHaar N) ρ) J.toList)^[K] φ) ∧
      LipBound ((sweep (X := fun _ : I => SUN N) (SpectralWeight.flip (sunHaar N) ρ) J.toList)^[K] φ) ((sweepVec C J.toList)^[K] a) ∧
        (∀ k, 0 ≤ (sweepVec C J.toList)^[K] a k) ∧
          ∀ y, endMean ρ J y ((sweep (X := fun _ : I => SUN N) (SpectralWeight.flip (sunHaar N) ρ) J.toList)^[K] φ) = endMean ρ J y φ := by
    intro K
    induction K with
    | zero => exact ⟨hφ, ha, ha0, fun _ => rfl⟩
    | succ K ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      obtain ⟨h1, h2, h3⟩ := lip_sweep hρ hp hC hC0 J.toList (fun i hi => Finset.mem_toList.1 hi) ih.1 ih.2.1 ih.2.2.1
      exact ⟨h1, h2, sweepVec_nonneg hC0 _ ih.2.2.1, fun y => (h3 y).trans (ih.2.2.2 y)⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hD1 : 0 < 2 * D + 1 := by positivity
  obtain ⟨K, hsum⟩ := leak_vec hC0 hw1 hW hwW hα0 hα hrow ha0 (ε := ε / (2 * D + 1)) (div_pos hε hD1)
  obtain ⟨hc, hl, h0, hE⟩ := hit K
  set ψ := (sweep (X := fun _ : I => SUN N) (SpectralWeight.flip (sunHaar N) ρ) J.toList)^[K] φ
  have hosc : ∀ z z', |ψ z - ψ z'| ≤ D * (ε / (2 * D + 1) + SpectralWeight.mass w a / W) := fun z z' => by
    have h1 : OscBound (X := fun _ : I => SUN N) ψ fun i => D * (sweepVec C J.toList)^[K] a i := fun i x x' hx => by
      refine (hl i x x' hx).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (gd_le _ _) (h0 i)
    refine (osc_le_sum h1 z z').trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum hD0
  have hclose : ∀ y₁, |endMean ρ J y₁ ψ - ψ y| ≤ D * (ε / (2 * D + 1) + SpectralWeight.mass w a / W) := fun y₁ => by
    have c0 := continuous_ov (G := SUN N) J y₁
    have h1 := abs_mean_sub_le (Measure.pi fun _ : I => sunHaar N) (hρ.comp c0) (fun _ => hp _) (hc.comp c0)
      (continuous_const (y := ψ y)) fun z => hosc _ _
    rwa [mean_const (Measure.pi fun _ : I => sunHaar N) (hρ.comp c0) (fun _ => hp _)] at h1
  have h1 := hclose y
  have h2 := hclose y'
  rw [hE] at h1 h2
  rw [abs_sub_comm] at h2
  have h3 : 2 * D * (ε / (2 * D + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hD1]; nlinarith
  calc |endMean ρ J y φ - endMean ρ J y' φ| ≤ |endMean ρ J y φ - ψ y| + |ψ y - endMean ρ J y' φ| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- **Smoothing**: each link of the list is flipped once. -/
theorem smooth_list {J : Finset I} {C : I → I → ℝ} (hC : OscMoves ρ J C) (hC0 : ∀ i j, 0 ≤ C i j) {w R : I → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hrow : ∀ i ∈ J, ∑ j, C i j * w j ≤ R i) {M : ℝ} (hM0 : 0 ≤ M) (L : List I) (hL : ∀ i ∈ L, i ∈ J) :
    ∀ {φ : (I → SUN N) → ℝ} {a : I → ℝ}, Continuous φ → (∀ k, 0 ≤ a k) → (∀ z z', |φ z - φ z'| ≤ M) →
      (∀ j ∉ L, ∀ z z' : I → SUN N, (∀ k, k ≠ j → z k = z' k) → |φ z - φ z'| ≤ a j * gd (z j) (z' j)) →
      ∃ (ψ : (I → SUN N) → ℝ) (b : I → ℝ), Continuous ψ ∧ (∀ k, 0 ≤ b k) ∧ LipBound ψ b ∧
        SpectralWeight.mass w b ≤ SpectralWeight.mass w a + (L.map fun i => M * R i).sum ∧ ∀ y, endMean ρ J y ψ = endMean ρ J y φ := by
  induction L with
  | nil =>
    intro φ a hφ ha0 _ ha
    exact ⟨φ, a, hφ, ha0, fun j => ha j (by simp), by simp, fun _ => rfl⟩
  | cons i L ih =>
    intro φ a hφ ha0 hM ha
    have hi := hL i (List.mem_cons_self ..)
    set a' : I → ℝ := fun j => if j = i then 0 else a j + C i j * M with ha'
    have ha'0 : ∀ k, 0 ≤ a' k := fun k => by
      simp only [ha']
      split_ifs
      · exact le_rfl
      · exact add_nonneg (ha0 k) (mul_nonneg (hC0 i k) hM0)
    obtain ⟨ψ, b, h1, h2, h3, h4, h5⟩ := ih (fun k hk => hL k (List.mem_cons_of_mem _ hk)) (φ := SpectralWeight.flip (sunHaar N) ρ i φ) (a := a')
      (flip_cont (sunHaar N) hρ hp i hφ) ha'0 (flip_osc hρ hp i hφ hM) fun j hj z z' hzz => by
        simp only [ha']
        split_ifs with hji
        · subst hji
          rw [flip_free ρ φ hzz, sub_self, abs_zero, zero_mul]
        · refine (flip_step hρ hp i hφ (e := a j * gd (z j) (z' j)) (f := C i j * M * gd (z j) (z' j)) (fun g => ?_)
            (hC i hi j hji z z' hzz _ M (hφ.comp (cont_update i z')) fun g g' => hM _ _)).trans (le_of_eq (by ring))
          have h := ha j (by simp [hji, hj]) (update z i g) (update z' i g) (update_off hzz g)
          rwa [update_of_ne hji, update_of_ne hji] at h
    refine ⟨ψ, b, h1, h2, h3, ?_, fun y => (h5 y).trans (endMean_flip hρ hp y hi hφ)⟩
    have hm : SpectralWeight.mass w a' ≤ SpectralWeight.mass w a + M * R i := by
      have e : SpectralWeight.mass w a + M * ∑ j, C i j * w j = ∑ j, w j * (a j + C i j * M) := by
        unfold SpectralWeight.mass
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left (hrow i hi) hM0) _)
      rw [e]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j)
      simp only [ha']
      split_ifs
      · exact add_nonneg (ha0 j) (mul_nonneg (hC0 i j) hM0)
      · exact le_rfl
    rw [List.map_cons, List.sum_cons]
    linarith

end flips

/-! ## The staples move by at most as much as the link -/

private theorem gd_mul_le (a b a' b' : SUN N) : gd (a * b) (a' * b') ≤ gd a a' + gd b b' :=
  (gd_triangle _ (a' * b) _).trans (by rw [gd_mul_right, gd_mul_left])

private theorem gd_mul3_le (a b c a' b' c' : SUN N) : gd (a * b * c) (a' * b' * c') ≤ gd a a' + gd b b' + gd c c' :=
  (gd_mul_le _ _ _ _).trans (add_le_add_left (gd_mul_le _ _ _ _) _)

/-- Three different links, of which at most one is the link `j` that moves. -/
private theorem gd_three {I : Type*} {e : Fin 4 → I} (he : Injective e) {j : I} {z z' : I → SUN N} (h : ∀ k, k ≠ j → z k = z' k)
    {m₁ m₂ m₃ : Fin 4} (h12 : m₁ ≠ m₂) (h13 : m₁ ≠ m₃) (h23 : m₂ ≠ m₃) :
    gd (z (e m₁)) (z' (e m₁)) + gd (z (e m₂)) (z' (e m₂)) + gd (z (e m₃)) (z' (e m₃)) ≤ gd (z j) (z' j) := by
  have h0 : ∀ m, e m ≠ j → gd (z (e m)) (z' (e m)) = 0 := fun m hm => by rw [h _ hm, gd_self]
  have hj := gd_nonneg (z j) (z' j)
  by_cases c1 : e m₁ = j
  · rw [h0 m₂ fun h' => h12 (he (c1.trans h'.symm)), h0 m₃ fun h' => h13 (he (c1.trans h'.symm)), c1]; linarith
  · by_cases c2 : e m₂ = j
    · rw [h0 m₁ c1, h0 m₃ fun h' => h23 (he (c2.trans h'.symm)), c2]; linarith
    · by_cases c3 : e m₃ = j
      · rw [h0 m₁ c1, h0 m₂ c2, c3]; linarith
      · rw [h0 m₁ c1, h0 m₂ c2, h0 m₃ c3]; linarith

variable {n L : ℕ} [NeZero L] (ω : PlaqWeight N)

/-- **A cell through a link is `w(g s)`** (`staple`), **and the staple `s` moves by at most as much as the one link that is changed.** -/
theorem staple_lip (hL : 2 ≤ L) (p : Cl n L) {i : Lk n L} (hi : i ∈ lks p) :
    ∃ s : (Lk n L → SUN N) → SUN N, (∀ z g, ω.w (hl p (update z i g)) = ω.w (g * s z)) ∧
      (∀ z z', (∀ j ∈ lks p, j ≠ i → z j = z' j) → s z = s z') ∧
        ∀ (j : Lk n L) (z z' : Lk n L → SUN N), (∀ k, k ≠ j → z k = z' k) → gd (s z) (s z') ≤ gd (z j) (z' j) := by
  have hone : ∀ (e j : Lk n L) (z z' : Lk n L → SUN N), (∀ k, k ≠ j → z k = z' k) → gd (z e)⁻¹ (z' e)⁻¹ ≤ gd (z j) (z' j) :=
    fun e j z z' h => by
      rw [gd_inv]
      by_cases hej : e = j
      · rw [hej]
      · rw [h e hej, gd_self]; exact gd_nonneg _ _
  rcases p with c | c
  · have hne := upL_ne_loL c
    simp only [lks, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · refine ⟨fun z => (z (loL c))⁻¹, fun z g => ?_, fun z z' h => ?_, hone _⟩
      · simp only [hl, update_self, update_of_ne hne.symm]
      · simp only [h (loL c) (by simp [lks]) hne.symm]
    · refine ⟨fun z => (z (upL c))⁻¹, fun z g => ?_, fun z z' h => ?_, hone _⟩
      · simp only [hl, update_self, update_of_ne hne]
        rw [← ω.inv, mul_inv_rev, inv_inv]
      · simp only [h (upL c) (by simp [lks]) hne]
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi
    have hinj := sEdge_injective hL c
    have hu : ∀ (z : Lk n L → SUN N) (g : SUN N) (m : Fin 4), m ≠ k → update z (sEdge c k) g (sEdge c m) = z (sEdge c m) :=
      fun z g m hm => update_of_ne (fun h => hm (hinj h)) _ _
    have hz : ∀ z z' : Lk n L → SUN N, (∀ j ∈ lks (Sum.inr c), j ≠ sEdge c k → z j = z' j) → ∀ m, m ≠ k →
        z (sEdge c m) = z' (sEdge c m) := fun z z' h m hm =>
      h _ (Finset.mem_image_of_mem _ (Finset.mem_univ m)) fun h' => hm (hinj h')
    fin_cases k
    · refine ⟨fun z => z (sEdge c 1) * (z (sEdge c 2))⁻¹ * (z (sEdge c 3))⁻¹, fun z g => ?_, fun z z' h => ?_, fun j z z' h => ?_⟩
      · have h1 := hu z g 1 (by decide)
        have h2 := hu z g 2 (by decide)
        have h3 := hu z g 3 (by decide)
        simp only [Fin.zero_eta, Fin.isValue] at h1 h2 h3 ⊢
        simp only [hl, update_self, h1, h2, h3, mul_assoc]
      · simp only [hz z z' h 1 (by decide), hz z z' h 2 (by decide), hz z z' h 3 (by decide)]
      · refine (gd_mul3_le _ _ _ _ _ _).trans ?_
        rw [gd_inv, gd_inv]
        exact gd_three hinj h (by decide) (by decide) (by decide)
    · refine ⟨fun z => (z (sEdge c 2))⁻¹ * (z (sEdge c 3))⁻¹ * z (sEdge c 0), fun z g => ?_, fun z z' h => ?_, fun j z z' h => ?_⟩
      · have h1 := hu z g 0 (by decide)
        have h2 := hu z g 2 (by decide)
        have h3 := hu z g 3 (by decide)
        simp only [Fin.mk_one, Fin.isValue] at h1 h2 h3 ⊢
        simp only [hl, update_self, h1, h2, h3]
        rw [mul_assoc, mul_assoc, w_comm]; simp only [mul_assoc]
      · simp only [hz z z' h 0 (by decide), hz z z' h 2 (by decide), hz z z' h 3 (by decide)]
      · refine (gd_mul3_le _ _ _ _ _ _).trans ?_
        rw [gd_inv, gd_inv]
        exact gd_three hinj h (by decide) (by decide) (by decide)
    · refine ⟨fun z => (z (sEdge c 1))⁻¹ * (z (sEdge c 0))⁻¹ * z (sEdge c 3), fun z g => ?_, fun z z' h => ?_, fun j z z' h => ?_⟩
      · have h1 := hu z g 0 (by decide)
        have h2 := hu z g 1 (by decide)
        have h3 := hu z g 3 (by decide)
        simp only [Fin.reduceFinMk, Fin.isValue] at h1 h2 h3 ⊢
        simp only [hl, update_self, h1, h2, h3]
        rw [← ω.inv, show (z (sEdge c 0) * z (sEdge c 1) * g⁻¹ * (z (sEdge c 3))⁻¹)⁻¹ =
          z (sEdge c 3) * (g * ((z (sEdge c 1))⁻¹ * (z (sEdge c 0))⁻¹)) by group, w_comm]
        simp only [mul_assoc]
      · simp only [hz z z' h 0 (by decide), hz z z' h 1 (by decide), hz z z' h 3 (by decide)]
      · refine (gd_mul3_le _ _ _ _ _ _).trans ?_
        rw [gd_inv, gd_inv]
        exact gd_three hinj h (by decide) (by decide) (by decide)
    · refine ⟨fun z => z (sEdge c 2) * (z (sEdge c 1))⁻¹ * (z (sEdge c 0))⁻¹, fun z g => ?_, fun z z' h => ?_, fun j z z' h => ?_⟩
      · have h1 := hu z g 0 (by decide)
        have h2 := hu z g 1 (by decide)
        have h3 := hu z g 2 (by decide)
        simp only [Fin.reduceFinMk, Fin.isValue] at h1 h2 h3 ⊢
        simp only [hl, update_self, h1, h2, h3]
        rw [← ω.inv]; congr 1; group
      · simp only [hz z z' h 0 (by decide), hz z z' h 1 (by decide), hz z z' h 2 (by decide)]
      · refine (gd_mul3_le _ _ _ _ _ _).trans ?_
        rw [gd_inv, gd_inv]
        exact gd_three hinj h (by decide) (by decide) (by decide)

/-! ## The one-link laws of the slab -/

/-- The influence of one plaquette on the mean of one function `φ`: at most `K` times the distance it moved. -/
def OneInfl (φ : SUN N → ℝ) (K : ℝ) : Prop :=
  ∀ l : List (SUN N), l.length ≤ 5 → ∀ a b : SUN N,
    |mean (sunHaar N) (fun g => ω.w (g * a) * (l.map fun s => ω.w (g * s)).prod) φ -
      mean (sunHaar N) (fun g => ω.w (g * b) * (l.map fun s => ω.w (g * s)).prod) φ| ≤ K * gd a b

variable {ω}

/-- Several plaquettes move (`Infl.many`). -/
theorem OneInfl.many {φ : SUN N → ℝ} {K : ℝ} (h : OneInfl ω φ K) {P : Type*} [DecidableEq P] {F : Finset P} (hF : F.card ≤ 6)
    (s s' : P → SUN N) :
    |mean (sunHaar N) (fun g => ∏ p ∈ F, ω.w (g * s p)) φ - mean (sunHaar N) (fun g => ∏ p ∈ F, ω.w (g * s' p)) φ| ≤
      K * ∑ p ∈ F, gd (s p) (s' p) := by
  have key : ∀ T : Finset P, T ⊆ F →
      |mean (sunHaar N) (fun g => ∏ p ∈ F, ω.w (g * s p)) φ -
        mean (sunHaar N) (fun g => ∏ p ∈ F, ω.w (g * T.piecewise s' s p)) φ| ≤ K * ∑ p ∈ T, gd (s p) (s' p) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a T ha ih =>
      intro hT
      have haF : a ∈ F := hT (Finset.mem_insert_self a T)
      have h1 := ih ((Finset.subset_insert a T).trans hT)
      set t := T.piecewise s' s with ht
      have hta : t a = s a := by simp [ht, ha]
      have hins : (insert a T).piecewise s' s = update t a (s' a) := Finset.piecewise_insert _ _ _ a
      have hprod : ∀ (r : P → SUN N) (g : SUN N), ∏ p ∈ F, ω.w (g * r p) =
          ω.w (g * r a) * (((F.erase a).toList.map r).map fun x => ω.w (g * x)).prod := fun r g => by
        rw [← Finset.mul_prod_erase F _ haF, List.map_map, ← Finset.prod_map_toList]
        rfl
      have hmap : (F.erase a).toList.map (update t a (s' a)) = (F.erase a).toList.map t :=
        List.map_congr_left fun p hp => update_of_ne (Finset.ne_of_mem_erase (Finset.mem_toList.1 hp)) _ _
      have h2 := h ((F.erase a).toList.map t)
        (by rw [List.length_map, Finset.length_toList, Finset.card_erase_of_mem haF]; omega) (t a) (s' a)
      have e1 : (fun g => ω.w (g * t a) * (((F.erase a).toList.map t).map fun x => ω.w (g * x)).prod) =
          fun g => ∏ p ∈ F, ω.w (g * t p) := funext fun g => (hprod t g).symm
      have e2 : (fun g => ω.w (g * s' a) * (((F.erase a).toList.map t).map fun x => ω.w (g * x)).prod) =
          fun g => ∏ p ∈ F, ω.w (g * (insert a T).piecewise s' s p) := funext fun g => by
        rw [hins, hprod (update t a (s' a)) g, hmap, update_self]
      rw [e1, e2, hta] at h2
      rw [Finset.sum_insert ha]
      exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))
  have h1 := key F Finset.Subset.rfl
  have e : (fun g => ∏ p ∈ F, ω.w (g * F.piecewise s' s p)) = fun g => ∏ p ∈ F, ω.w (g * s' p) := funext fun g =>
    Finset.prod_congr rfl fun p hp => by rw [Finset.piecewise_eq_of_mem _ _ _ hp]
  rwa [e] at h1

/-- **The one-link laws of the slab** (`slab_moves`). -/
theorem slab_one (hL : 2 ≤ L) {φ : SUN N → ℝ} {K : ℝ} (hK : 0 ≤ K) (h : OneInfl ω φ K) {i j : Lk n L} (hj : j ≠ i)
    {z z' : Lk n L → SUN N} (hzz : ∀ k, k ≠ j → z k = z' k) :
    |mean (sunHaar N) (fun g => rho ω (update z i g)) φ - mean (sunHaar N) (fun g => rho ω (update z' i g)) φ| ≤
      infC K i j * gd (z j) (z' j) := by
  classical
  have hst : ∀ p : Cl n L, ∃ s : (Lk n L → SUN N) → SUN N, i ∈ lks p →
      ((∀ z g, ω.w (hl p (update z i g)) = ω.w (g * s z)) ∧ (∀ z z', (∀ j ∈ lks p, j ≠ i → z j = z' j) → s z = s z') ∧
        ∀ (j : Lk n L) (z z' : Lk n L → SUN N), (∀ k, k ≠ j → z k = z' k) → gd (s z) (s z') ≤ gd (z j) (z' j)) :=
    fun p => by
      by_cases hp : i ∈ lks p
      · obtain ⟨s, hs⟩ := staple_lip ω hL p hp
        exact ⟨s, fun _ => hs⟩
      · exact ⟨fun _ => 1, fun h => absurd h hp⟩
  choose s hs using hst
  have hfac : ∀ y : Lk n L → SUN N, ∃ A : ℝ, 0 < A ∧ ∀ g, rho ω (update y i g) = A * ∏ p ∈ SpectralWeight.star i, ω.w (g * s p y) := fun y => by
    refine ⟨∏ p ∈ Finset.univ.filter (fun p => ¬ i ∈ lks p), ω.w (hl p y), Finset.prod_pos fun _ _ => ω.w_pos _, fun g => ?_⟩
    unfold rho SpectralWeight.star
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p => i ∈ lks p), mul_comm]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun p hp => ?_) (Finset.prod_congr rfl fun p hp => ?_)
    · congr 1
      exact hl_congr p fun k hk => update_of_ne (fun h' : k = i => (Finset.mem_filter.1 hp).2 (by rw [← h']; exact hk)) _ _
    · exact (hs p (Finset.mem_filter.1 hp).2).1 y g
  obtain ⟨A, hA, hA'⟩ := hfac z
  obtain ⟨B, hB, hB'⟩ := hfac z'
  simp only [hA', hB']
  rw [mean_const_mul _ _ _ hA.ne', mean_const_mul _ _ _ hB.ne']
  refine (h.many (card_star_le i) (fun p => s p z) fun p => s p z').trans ?_
  unfold infC
  rw [if_neg hj, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_le_sum fun p hp => ?_
  have hs' := hs p (Finset.mem_filter.1 hp).2
  split_ifs with hjp
  · exact hs'.2.2 j z z' hzz
  · rw [hs'.2.1 z z' fun k hk _ => hzz k fun h' => hjp (h' ▸ hk), gd_self]

/-- **The one-link laws of the slab with the last slice held** (`rhoV_moves`). -/
theorem rhoV_one (hL : 2 ≤ L) {φ : SUN N → ℝ} {K : ℝ} (hK : 0 ≤ K) (h : OneInfl ω φ K) (V : SliceConfig N L) {i j : Lk n L}
    (hj : j ≠ i) {z z' : Lk n L → SUN N} (hzz : ∀ k, k ≠ j → z k = z' k) :
    |mean (sunHaar N) (fun g => rhoV ω V (update z i g)) φ - mean (sunHaar N) (fun g => rhoV ω V (update z' i g)) φ| ≤
      infC K i j * gd (z j) (z' j) := by
  by_cases hi : i ∈ early n L
  · have h1 := slab_one (n := n) hL hK h hj (z := ov (early n L) (still n V) z) (z' := ov (early n L) (still n V) z')
      fun k hk => by unfold ov; split_ifs <;> [exact hzz k hk; rfl]
    unfold rhoV
    simp only [ov_update _ _ hi]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (infC_nonneg hK i j))
    unfold ov
    split_ifs
    · exact le_rfl
    · rw [gd_self]; exact gd_nonneg _ _
  · have hc : ∀ (z : Lk n L → SUN N) (g : SUN N), rhoV ω V (update z i g) = rhoV ω V z * 1 := fun z g => by
      rw [mul_one]; unfold rhoV; congr 1
      funext k
      unfold ov
      split_ifs with hk
      · exact update_of_ne (fun h' : k = i => hi (h' ▸ hk)) _ _
      · rfl
    simp only [hc]
    rw [mean_const_mul _ (fun _ => (1 : ℝ)) φ (rhoV_pos ω V z).ne', mean_const_mul _ (fun _ => (1 : ℝ)) φ (rhoV_pos ω V z').ne',
      sub_self, abs_zero]
    exact mul_nonneg (infC_nonneg hK i j) (gd_nonneg _ _)

theorem infC_mul (τ d : ℝ) (i j : Lk n L) : infC (τ * d) i j = infC τ i j * d := by
  unfold infC
  split_ifs
  · rw [zero_mul]
  · ring

/-- **The slab with the last slice held, on functions with a slope.** -/
theorem lipMoves_rhoV (hL : 2 ≤ L) {τ : ℝ} (hτ : LipInfl ω τ) (V : SliceConfig N L) (J : Finset (Lk n L)) :
    LipMoves (rhoV (n := n) ω V) J (infC τ) := fun i _ j hj z z' hzz φ d hd hφ => by
  have h1 := rhoV_one (ω := ω) hL (mul_nonneg hτ.1 hd) (fun l hl a b => hτ.2 l hl a b φ d hd hφ) V hj hzz
  rwa [infC_mul] at h1

/-- **The slab with the last slice held, on bounded functions.** -/
theorem oscMoves_rhoV (hL : 2 ≤ L) {c : ℝ} (hc : OscInfl ω c) (V : SliceConfig N L) (J : Finset (Lk n L)) :
    OscMoves (rhoV (n := n) ω V) J (infC c) := fun i _ j hj z z' hzz φ M hφ hM => by
  have h1 := rhoV_one (ω := ω) hL (mul_nonneg hc.1 ((abs_nonneg _).trans (hM 1 1))) (fun l hl a b => hc.2 l hl a b φ M hφ hM) V hj hzz
  rwa [infC_mul] at h1

end RH.CurvatureGap

end
