import Vendor.Whole.Dec30.ThesisDirac.FreeWays

/-!
# The curvature of a way is Ricci's

Twenty-eighth file of the folder. What the number of `FreeWays.lean` measures.

* **`wayCurv_is_ricci`**: take any metric `1 + h` with `h` a quadratic field, and put on every way the integral of `h` along it. The curvature of the way `v` is then `Ric(v, v) − ⅓ R g(v, v)`, with the Ricci tensor and the scalar curvature of the linear theory, exactly, for each of the 24 ways. For any smooth field that is the leading order of long waves, since constant and linear fields come from moving the cells.
* `ricTwo`, `scalOne`: the two as they take the field `h_ab = y_c y_d`; `ricTwo_trace`.

**What it teaches.** The ways between the cells have Ricci's curvature in them, not as a limit one has to take but as one sum over 29 ways. The part `⅓ R` is the same on all ways of a site, and where every site has its own number (`WaysEinstein.lean`) it falls into that.

**Triviality check.** One identity of tensors of the fourth order, decided for each of the 12 pairs of ways with its eight neighbours written out (`moment_0` to `moment_11`).
**Not this curvature:** the step of the tree has Ollivier's, with the number of hops as the distance. That one is zero for weights that are the same everywhere (`flat_no_answer`), but on a slope it answers in the first order and is not free of the coordinates (computed). With lengths that follow the metric Ollivier's curvature is Ricci's in smooth spaces, for short distances (Ollivier, 2009; not in Lean).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

attribute [-instance] Classical.decEq Classical.propDecidable

/-- Twice the linear Ricci tensor along `v`, as it takes the field `h_ab = y_c y_d`: `2 v v ∂∂h − v v □h − v v ∂∂ tr h`. -/
def ricTwo (v : Fin 4 → ℤ) (a b c d : Fin 4) : ℤ :=
  v a * v d * (if b = c then 1 else 0) + v a * v c * (if b = d then 1 else 0) + v b * v d * (if a = c then 1 else 0) + v b * v c * (if a = d then 1 else 0) - 2 * (v a * v b * (if c = d then 1 else 0)) - 2 * (v c * v d * (if a = b then 1 else 0))

/-- The linear scalar curvature of the same field, `∂∂h − □ tr h`. -/
def scalOne (a b c d : Fin 4) : ℤ := (if a = c then 1 else 0) * (if b = d then 1 else 0) + (if a = d then 1 else 0) * (if b = c then 1 else 0) - 2 * ((if a = b then 1 else 0) * (if c = d then 1 else 0))

/-- The eight ways side by side with `v`. -/
def side (v : Fin 4 → ℤ) : Finset (Fin 4 → ℤ) := ways.filter fun w => gram v w = 1

/-- What the way from `p` to `q` has of the field `y_c y_d` in `h_ab`, twelve times. -/
def piece (p q : Fin 4 → ℤ) (a b c d : Fin 4) : ℤ := (q a - p a) * (q b - p b) * (3 * ((p c + q c) * (p d + q d)) + (q c - p c) * (q d - p d))

/-- The tensor of the curvature of the way `v`, from a set of ways side by side with it. -/
def ricOf (v : Fin 4 → ℤ) (S : Finset (Fin 4 → ℤ)) (a b c d : Fin 4) : ℤ :=
  32 * (v a * v b * (v c * v d)) - 8 * ∑ w ∈ S, w a * w b * (w c * w d) + ((∑ p ∈ S, ∑ q ∈ S, if gram p q = 1 then piece p q a b c d else 0) - 2 * ∑ p ∈ S, piece p v a b c d)

theorem ricOf_neg (v : Fin 4 → ℤ) (S : Finset (Fin 4 → ℤ)) (a b c d : Fin 4) : ricOf (-v) (S.image fun w => -w) a b c d = ricOf v S a b c d := by
  have i : ∀ f : (Fin 4 → ℤ) → ℤ, ∑ w ∈ S.image (fun w => -w), f w = ∑ w ∈ S, f (-w) := fun f => Finset.sum_image fun x _ y _ h => neg_injective h
  have g : ∀ p q : Fin 4 → ℤ, gram (-p) (-q) = gram p q := fun p q => by simp [gram]
  simp only [ricOf, i, g, piece, Pi.neg_apply]
  congr 1
  · congr 1
    · ring
    · congr 1; exact Finset.sum_congr rfl fun w _ => by ring
  · congr 1
    · exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
    · congr 1; exact Finset.sum_congr rfl fun p _ => by ring

theorem ricTwo_neg (v : Fin 4 → ℤ) (a b c d : Fin 4) : ricTwo (-v) a b c d = ricTwo v a b c d := by simp only [ricTwo, Pi.neg_apply]; ring

theorem side_0 : side ![0, 0, 1, -1] = {![-1, 0, 0, -1], ![-1, 0, 1, 0], ![0, -1, 0, -1], ![0, -1, 1, 0], ![0, 1, 0, -1], ![0, 1, 1, 0], ![1, 0, 0, -1], ![1, 0, 1, 0]} := by decide +kernel

theorem moment_0 : ∀ a b c d, ricOf ![0, 0, 1, -1] {![-1, 0, 0, -1], ![-1, 0, 1, 0], ![0, -1, 0, -1], ![0, -1, 1, 0], ![0, 1, 0, -1], ![0, 1, 1, 0], ![1, 0, 0, -1], ![1, 0, 1, 0]} a b c d = 24 * ricTwo ![0, 0, 1, -1] a b c d - 32 * scalOne a b c d := by decide +kernel

theorem side_1 : side ![0, 0, 1, 1] = {![-1, 0, 0, 1], ![-1, 0, 1, 0], ![0, -1, 0, 1], ![0, -1, 1, 0], ![0, 1, 0, 1], ![0, 1, 1, 0], ![1, 0, 0, 1], ![1, 0, 1, 0]} := by decide +kernel

theorem moment_1 : ∀ a b c d, ricOf ![0, 0, 1, 1] {![-1, 0, 0, 1], ![-1, 0, 1, 0], ![0, -1, 0, 1], ![0, -1, 1, 0], ![0, 1, 0, 1], ![0, 1, 1, 0], ![1, 0, 0, 1], ![1, 0, 1, 0]} a b c d = 24 * ricTwo ![0, 0, 1, 1] a b c d - 32 * scalOne a b c d := by decide +kernel

theorem side_2 : side ![0, 1, -1, 0] = {![-1, 0, -1, 0], ![-1, 1, 0, 0], ![0, 0, -1, -1], ![0, 0, -1, 1], ![0, 1, 0, -1], ![0, 1, 0, 1], ![1, 0, -1, 0], ![1, 1, 0, 0]} := by decide +kernel

theorem moment_2 : ∀ a b c d, ricOf ![0, 1, -1, 0] {![-1, 0, -1, 0], ![-1, 1, 0, 0], ![0, 0, -1, -1], ![0, 0, -1, 1], ![0, 1, 0, -1], ![0, 1, 0, 1], ![1, 0, -1, 0], ![1, 1, 0, 0]} a b c d = 24 * ricTwo ![0, 1, -1, 0] a b c d - 32 * scalOne a b c d := by decide +kernel

theorem side_3 : side ![0, 1, 0, -1] = {![-1, 0, 0, -1], ![-1, 1, 0, 0], ![0, 0, -1, -1], ![0, 0, 1, -1], ![0, 1, -1, 0], ![0, 1, 1, 0], ![1, 0, 0, -1], ![1, 1, 0, 0]} := by decide +kernel

theorem moment_3 : ∀ a b c d, ricOf ![0, 1, 0, -1] {![-1, 0, 0, -1], ![-1, 1, 0, 0], ![0, 0, -1, -1], ![0, 0, 1, -1], ![0, 1, -1, 0], ![0, 1, 1, 0], ![1, 0, 0, -1], ![1, 1, 0, 0]} a b c d = 24 * ricTwo ![0, 1, 0, -1] a b c d - 32 * scalOne a b c d := by decide +kernel

theorem side_4 : side ![0, 1, 0, 1] = {![-1, 0, 0, 1], ![-1, 1, 0, 0], ![0, 0, -1, 1], ![0, 0, 1, 1], ![0, 1, -1, 0], ![0, 1, 1, 0], ![1, 0, 0, 1], ![1, 1, 0, 0]} := by decide +kernel

theorem moment_4 : ∀ a b c d, ricOf ![0, 1, 0, 1] {![-1, 0, 0, 1], ![-1, 1, 0, 0], ![0, 0, -1, 1], ![0, 0, 1, 1], ![0, 1, -1, 0], ![0, 1, 1, 0], ![1, 0, 0, 1], ![1, 1, 0, 0]} a b c d = 24 * ricTwo ![0, 1, 0, 1] a b c d - 32 * scalOne a b c d := by decide +kernel

theorem side_5 : side ![0, 1, 1, 0] = {![-1, 0, 1, 0], ![-1, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 1, 1], ![0, 1, 0, -1], ![0, 1, 0, 1], ![1, 0, 1, 0], ![1, 1, 0, 0]} := by decide +kernel

theorem moment_5 : ∀ a b c d, ricOf ![0, 1, 1, 0] {![-1, 0, 1, 0], ![-1, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 1, 1], ![0, 1, 0, -1], ![0, 1, 0, 1], ![1, 0, 1, 0], ![1, 1, 0, 0]} a b c d = 24 * ricTwo ![0, 1, 1, 0] a b c d - 32 * scalOne a b c d := by decide +kernel

theorem side_6 : side ![1, -1, 0, 0] = {![0, -1, -1, 0], ![0, -1, 0, -1], ![0, -1, 0, 1], ![0, -1, 1, 0], ![1, 0, -1, 0], ![1, 0, 0, -1], ![1, 0, 0, 1], ![1, 0, 1, 0]} := by decide +kernel

theorem moment_6 : ∀ a b c d, ricOf ![1, -1, 0, 0] {![0, -1, -1, 0], ![0, -1, 0, -1], ![0, -1, 0, 1], ![0, -1, 1, 0], ![1, 0, -1, 0], ![1, 0, 0, -1], ![1, 0, 0, 1], ![1, 0, 1, 0]} a b c d = 24 * ricTwo ![1, -1, 0, 0] a b c d - 32 * scalOne a b c d := by decide +kernel

theorem side_7 : side ![1, 0, -1, 0] = {![0, -1, -1, 0], ![0, 0, -1, -1], ![0, 0, -1, 1], ![0, 1, -1, 0], ![1, -1, 0, 0], ![1, 0, 0, -1], ![1, 0, 0, 1], ![1, 1, 0, 0]} := by decide +kernel

theorem moment_7 : ∀ a b c d, ricOf ![1, 0, -1, 0] {![0, -1, -1, 0], ![0, 0, -1, -1], ![0, 0, -1, 1], ![0, 1, -1, 0], ![1, -1, 0, 0], ![1, 0, 0, -1], ![1, 0, 0, 1], ![1, 1, 0, 0]} a b c d = 24 * ricTwo ![1, 0, -1, 0] a b c d - 32 * scalOne a b c d := by decide +kernel

theorem side_8 : side ![1, 0, 0, -1] = {![0, -1, 0, -1], ![0, 0, -1, -1], ![0, 0, 1, -1], ![0, 1, 0, -1], ![1, -1, 0, 0], ![1, 0, -1, 0], ![1, 0, 1, 0], ![1, 1, 0, 0]} := by decide +kernel

theorem moment_8 : ∀ a b c d, ricOf ![1, 0, 0, -1] {![0, -1, 0, -1], ![0, 0, -1, -1], ![0, 0, 1, -1], ![0, 1, 0, -1], ![1, -1, 0, 0], ![1, 0, -1, 0], ![1, 0, 1, 0], ![1, 1, 0, 0]} a b c d = 24 * ricTwo ![1, 0, 0, -1] a b c d - 32 * scalOne a b c d := by decide +kernel

theorem side_9 : side ![1, 0, 0, 1] = {![0, -1, 0, 1], ![0, 0, -1, 1], ![0, 0, 1, 1], ![0, 1, 0, 1], ![1, -1, 0, 0], ![1, 0, -1, 0], ![1, 0, 1, 0], ![1, 1, 0, 0]} := by decide +kernel

theorem moment_9 : ∀ a b c d, ricOf ![1, 0, 0, 1] {![0, -1, 0, 1], ![0, 0, -1, 1], ![0, 0, 1, 1], ![0, 1, 0, 1], ![1, -1, 0, 0], ![1, 0, -1, 0], ![1, 0, 1, 0], ![1, 1, 0, 0]} a b c d = 24 * ricTwo ![1, 0, 0, 1] a b c d - 32 * scalOne a b c d := by decide +kernel

theorem side_10 : side ![1, 0, 1, 0] = {![0, -1, 1, 0], ![0, 0, 1, -1], ![0, 0, 1, 1], ![0, 1, 1, 0], ![1, -1, 0, 0], ![1, 0, 0, -1], ![1, 0, 0, 1], ![1, 1, 0, 0]} := by decide +kernel

theorem moment_10 : ∀ a b c d, ricOf ![1, 0, 1, 0] {![0, -1, 1, 0], ![0, 0, 1, -1], ![0, 0, 1, 1], ![0, 1, 1, 0], ![1, -1, 0, 0], ![1, 0, 0, -1], ![1, 0, 0, 1], ![1, 1, 0, 0]} a b c d = 24 * ricTwo ![1, 0, 1, 0] a b c d - 32 * scalOne a b c d := by decide +kernel

theorem side_11 : side ![1, 1, 0, 0] = {![0, 1, -1, 0], ![0, 1, 0, -1], ![0, 1, 0, 1], ![0, 1, 1, 0], ![1, 0, -1, 0], ![1, 0, 0, -1], ![1, 0, 0, 1], ![1, 0, 1, 0]} := by decide +kernel

theorem moment_11 : ∀ a b c d, ricOf ![1, 1, 0, 0] {![0, 1, -1, 0], ![0, 1, 0, -1], ![0, 1, 0, 1], ![0, 1, 1, 0], ![1, 0, -1, 0], ![1, 0, 0, -1], ![1, 0, 0, 1], ![1, 0, 1, 0]} a b c d = 24 * ricTwo ![1, 1, 0, 0] a b c d - 32 * scalOne a b c d := by decide +kernel

/-- One of each pair of a way and its reverse. -/
theorem half_ways : ∀ v ∈ ways, v ∈ ({![0, 0, 1, -1], ![0, 0, 1, 1], ![0, 1, -1, 0], ![0, 1, 0, -1], ![0, 1, 0, 1], ![0, 1, 1, 0], ![1, -1, 0, 0], ![1, 0, -1, 0], ![1, 0, 0, -1], ![1, 0, 0, 1], ![1, 0, 1, 0], ![1, 1, 0, 0]} : Finset (Fin 4 → ℤ)) ∨ -v ∈ ({![0, 0, 1, -1], ![0, 0, 1, 1], ![0, 1, -1, 0], ![0, 1, 0, -1], ![0, 1, 0, 1], ![0, 1, 1, 0], ![1, -1, 0, 0], ![1, 0, -1, 0], ![1, 0, 0, -1], ![1, 0, 0, 1], ![1, 0, 1, 0], ![1, 1, 0, 0]} : Finset (Fin 4 → ℤ)) := by decide +kernel

theorem side_neg (v : Fin 4 → ℤ) : side (-v) = (side v).image fun w => -w := by
  ext w
  simp only [side, Finset.mem_filter, Finset.mem_image]
  have g : ∀ a b : Fin 4 → ℤ, gram (-a) b = gram a (-b) := fun a b => by simp [gram]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨-w, ⟨ways_neg w h1, by rw [← g]; exact h2⟩, neg_neg w⟩
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩; exact ⟨ways_neg u h1, by rw [g, neg_neg]; exact h2⟩

theorem ricOf_all : ∀ v ∈ ways, ∀ a b c d, ricOf v (side v) a b c d = 24 * ricTwo v a b c d - 32 * scalOne a b c d := by
  have half : ∀ v ∈ ({![0, 0, 1, -1], ![0, 0, 1, 1], ![0, 1, -1, 0], ![0, 1, 0, -1], ![0, 1, 0, 1], ![0, 1, 1, 0], ![1, -1, 0, 0], ![1, 0, -1, 0], ![1, 0, 0, -1], ![1, 0, 0, 1], ![1, 0, 1, 0], ![1, 1, 0, 0]} : Finset (Fin 4 → ℤ)), ∀ a b c d, ricOf v (side v) a b c d = 24 * ricTwo v a b c d - 32 * scalOne a b c d := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [side_0]; exact moment_0
    · rw [side_1]; exact moment_1
    · rw [side_2]; exact moment_2
    · rw [side_3]; exact moment_3
    · rw [side_4]; exact moment_4
    · rw [side_5]; exact moment_5
    · rw [side_6]; exact moment_6
    · rw [side_7]; exact moment_7
    · rw [side_8]; exact moment_8
    · rw [side_9]; exact moment_9
    · rw [side_10]; exact moment_10
    · rw [side_11]; exact moment_11
  intro v hv a b c d
  rcases half_ways v hv with h | h
  · exact half v h a b c d
  · have := half (-v) h a b c d
    rw [side_neg, ricOf_neg, ricTwo_neg] at this; exact this

theorem corners_gram : corners = (ways ×ˢ ways).filter fun p => gram p.1 p.2 = 1 := by
  have h : ∀ p ∈ ways, ∀ q ∈ ways, (q - p ∈ ways ↔ gram p q = 1) := by decide +kernel
  exact Finset.filter_congr fun p hp => h p.1 (Finset.mem_product.1 hp).1 p.2 (Finset.mem_product.1 hp).2

theorem gram_comm (v w : Fin 4 → ℤ) : gram v w = gram w v := Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The sums of `wayCurv`, over the ways side by side with `v`. -/
theorem rim_sum {v : Fin 4 → ℤ} (hv : v ∈ ways) (G : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℤ) : ∑ p ∈ corners, rim v p * G p.1 p.2 = (∑ p ∈ side v, ∑ q ∈ side v, if gram p q = 1 then G p q else 0) - 2 * ∑ p ∈ side v, G p v := by
  have a : ∀ p ∈ ways, ∑ q ∈ ways, (if gram p q = 1 then rim v (p, q) * G p q else 0) = (if gram v p = 1 then ∑ q ∈ side v, (if gram p q = 1 then G p q else 0) else 0) - (if gram v p = 1 then 2 * G p v else 0) := fun p _ => by
    have s : ∀ q ∈ ways, (if gram p q = 1 then rim v (p, q) * G p q else 0) = (if gram v p = 1 then (if gram v q = 1 then (if gram p q = 1 then G p q else 0) else 0) else 0) - (if q = v then (if gram p q = 1 then 2 * G p q else 0) else 0) := fun q _ => by
      simp only [rim]; split_ifs <;> simp_all <;> ring
    rw [Finset.sum_congr rfl s, Finset.sum_sub_distrib, Finset.sum_ite_eq' ways v, if_pos hv, gram_comm p v]
    congr 1
    split_ifs
    · rw [side, Finset.sum_filter]
    · simp
  rw [corners_gram, Finset.sum_filter, Finset.sum_product, Finset.sum_congr rfl a, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.mul_sum]; rfl

theorem spoke_sum {v : Fin 4 → ℤ} (hv : v ∈ ways) (G : (Fin 4 → ℤ) → ℤ) : ∑ w ∈ ways, spoke v w * G w = 8 * G v - 2 * ∑ w ∈ side v, G w := by
  have s : ∀ w ∈ ways, spoke v w * G w = (if w = v then 8 * G w else 0) - (if gram v w = 1 then 2 * G w else 0) := fun w _ => by simp only [spoke]; split_ifs <;> ring
  rw [Finset.sum_congr rfl s, Finset.sum_sub_distrib, Finset.sum_ite_eq' ways v, if_pos hv, ← Finset.sum_filter, Finset.mul_sum]; rfl

theorem way_moment : ∀ v ∈ ways, ∀ a b c d, ∑ w ∈ ways, spoke v w * (4 * (w a * w b * (w c * w d))) + ∑ p ∈ corners, rim v p * piece p.1 p.2 a b c d = 24 * ricTwo v a b c d - 32 * scalOne a b c d := fun v hv a b c d => by
  rw [← ricOf_all v hv, ricOf, spoke_sum hv, rim_sum hv fun p q => piece p q a b c d, ← Finset.mul_sum]; ring

theorem ricTwo_trace (a b c d : Fin 4) : ∑ μ, ricTwo (Pi.single μ 1) a b c d = 2 * scalOne a b c d := by revert a b c d; decide +kernel

/-- What a metric `δ + h` with `h_ab(y) = Σ q_abcd y_c y_d` puts on the way `w` from `y`: the integral of `h(w, w)` along it. -/
def roadField (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (y w : Fin 4 → ℤ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, q a b c d * ((w a : ℝ) * w b * (((y c : ℝ) + w c / 2) * (y d + w d / 2) + w c * w d / 12))

/-- **The curvature of a way is Ricci's.** For every metric that departs from the flat one by a quadratic field the curvature of the way `v` is, exactly, `Ric(v, v) − ⅓ R g(v, v)` of the linear theory. -/
theorem wayCurv_is_ricci (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) {v : Fin 4 → ℤ} (hv : v ∈ ways) :
    wayCurv (roadField q) 0 v = ∑ a, ∑ b, ∑ c, ∑ d, q a b c d * ((ricTwo v a b c d : ℝ) / 2) - 2 / 3 * ∑ a, ∑ b, ∑ c, ∑ d, q a b c d * (scalOne a b c d : ℝ) := by
  have s : ∑ w ∈ ways, (spoke v w : ℝ) * roadField q 0 w = ∑ a, ∑ b, ∑ c, ∑ d, q a b c d / 12 * ((∑ w ∈ ways, spoke v w * (4 * (w a * w b * (w c * w d))) : ℤ) : ℝ) := by
    simp only [roadField, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
    push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by simp only [Pi.zero_apply, Int.cast_zero]; ring
  have r : ∑ p ∈ corners, (rim v p : ℝ) * roadField q (0 + p.1) (p.2 - p.1) = ∑ a, ∑ b, ∑ c, ∑ d, q a b c d / 12 * ((∑ p ∈ corners, rim v p * piece p.1 p.2 a b c d : ℤ) : ℝ) := by
    simp only [roadField, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
    push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by simp only [piece, Pi.sub_apply, zero_add]; push_cast; ring
  have m : ∀ a b c d, ((∑ w ∈ ways, spoke v w * (4 * (w a * w b * (w c * w d))) : ℤ) : ℝ) + ((∑ p ∈ corners, rim v p * piece p.1 p.2 a b c d : ℤ) : ℝ) = 24 * (ricTwo v a b c d : ℝ) - 32 * (scalOne a b c d : ℝ) := fun a b c d => by
    exact_mod_cast way_moment v hv a b c d
  rw [wayCurv, s, r]
  simp only [← Finset.sum_add_distrib, ← mul_add, m]
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

end RH.ThesisDirac
