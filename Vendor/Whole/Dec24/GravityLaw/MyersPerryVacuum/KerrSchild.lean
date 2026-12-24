import Vendor.Whole.Dec24.GravityLaw.Calculus

/-!
# Kerr–Schild metrics: the vacuum equations become linear

The metric `g = η + H k ⊗ k`, with `η = diag ε`, `ε = ±1`, and `k` null and geodesic for `η`. Its inverse is
`η⁻¹ − H k♯ ⊗ k♯` (`inverseMetric_ks`), its Christoffel symbols are explicit (`christoffel_ks`), and it solves the vacuum
equations wherever the perturbation `H k ⊗ k` solves the linear equations of flat space (`ricci_ks_eq_zero`).

On the proof path: the Myers–Perry hole of every even dimension is a metric of this form, so its vacuum equations are linear
identities for `H` and `k`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.MyersPerryVacuum

open scoped BigOperators Topology Matrix
open Filter RH.GravityLaw.Calculus

variable {D : ℕ}

local notation "pd" => coordPartial

/-- The perturbation `h_{ab} = H k_a k_b`. -/
def pert (H : Coord D → ℝ) (k : Fin D → Coord D → ℝ) (a b : Fin D) (q : Coord D) : ℝ := H q * k a q * k b q

/-- The Kerr–Schild metric `diag ε + H k ⊗ k`. -/
def ksMetric (ε : Fin D → ℝ) (H : Coord D → ℝ) (k : Fin D → Coord D → ℝ) : MetricField D :=
  fun q => Matrix.of fun i j => (if i = j then ε i else 0) + pert H k i j q

/-- `k` is null and geodesic for `diag ε` on the open set `V`, and `H`, `k` are of class `C²` there. -/
structure IsKS (ε : Fin D → ℝ) (H : Coord D → ℝ) (k : Fin D → Coord D → ℝ) (V : Set (Coord D)) : Prop where
  isOpen : IsOpen V
  sq : ∀ a, ε a * ε a = 1
  smoothH : ∀ q ∈ V, ContDiffAt ℝ 2 H q
  smoothk : ∀ a, ∀ q ∈ V, ContDiffAt ℝ 2 (k a) q
  null : ∀ q ∈ V, ∑ a, ε a * (k a q * k a q) = 0
  geod : ∀ q ∈ V, ∀ b, ∑ a, ε a * (k a q * pd a (k b) q) = 0

variable {ε : Fin D → ℝ} {H : Coord D → ℝ} {k : Fin D → Coord D → ℝ} {V : Set (Coord D)}

theorem IsKS.dH (h : IsKS ε H k V) {q : Coord D} (hq : q ∈ V) : DifferentiableAt ℝ H q :=
  (h.smoothH q hq).differentiableAt (by norm_num)

theorem IsKS.dk (h : IsKS ε H k V) {q : Coord D} (hq : q ∈ V) (a : Fin D) : DifferentiableAt ℝ (k a) q :=
  (h.smoothk a q hq).differentiableAt (by norm_num)

theorem IsKS.ddH (h : IsKS ε H k V) {q : Coord D} (hq : q ∈ V) (i : Fin D) : DifferentiableAt ℝ (pd i H) q :=
  differentiableAt_coordPartial (h.smoothH q hq) i

theorem IsKS.ddk (h : IsKS ε H k V) {q : Coord D} (hq : q ∈ V) (i a : Fin D) : DifferentiableAt ℝ (pd i (k a)) q :=
  differentiableAt_coordPartial (h.smoothk a q hq) i

/-- `k^a ∂_b k_a = 0`: the null condition, differentiated. -/
theorem IsKS.null' (h : IsKS ε H k V) {q : Coord D} (hq : q ∈ V) (b : Fin D) :
    ∑ a, ε a * (k a q * pd b (k a) q) = 0 := by
  have h1 : pd b (fun q => ∑ a, ε a * (k a q * k a q)) q = 0 := by
    rw [coordPartial_congr_of_isOpen h.isOpen (h := fun _ => 0) h.null hq b, coordPartial_const]
  rw [coordPartial_sum _ fun a _ => ((h.dk hq a).fun_mul (h.dk hq a)).const_mul (ε a)] at h1
  simp only [coordPartial_const_mul, coordPartial_mul (h.dk hq _) (h.dk hq _)] at h1
  have : (2 : ℝ) * ∑ a, ε a * (k a q * pd b (k a) q) = 0 := by
    rw [← h1, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  linarith

theorem IsKS.dpert (h : IsKS ε H k V) {q : Coord D} (hq : q ∈ V) (a b : Fin D) :
    DifferentiableAt ℝ (pert H k a b) q := ((h.dH hq).fun_mul (h.dk hq a)).fun_mul (h.dk hq b)

theorem IsKS.smooth_pert (h : IsKS ε H k V) {q : Coord D} (hq : q ∈ V) (a b : Fin D) :
    ContDiffAt ℝ 2 (pert H k a b) q := ((h.smoothH q hq).mul (h.smoothk a q hq)).mul (h.smoothk b q hq)

theorem IsKS.pd_pert (h : IsKS ε H k V) {q : Coord D} (hq : q ∈ V) (i a b : Fin D) :
    pd i (pert H k a b) q = pd i H q * k a q * k b q + H q * pd i (k a) q * k b q + H q * k a q * pd i (k b) q := by
  unfold pert
  rw [coordPartial_mul ((h.dH hq).fun_mul (h.dk hq a)) (h.dk hq b), coordPartial_mul (h.dH hq) (h.dk hq a)]
  ring

/-! ## The inverse and the Christoffel symbols -/

/-- The inverse of a Kerr–Schild metric, as a right inverse. -/
theorem ks_mul (hs : ∀ a, ε a * ε a = 1) {q : Coord D} (hn : ∑ a, ε a * (k a q * k a q) = 0) :
    ksMetric ε H k q * (Matrix.of fun i j => (if i = j then ε i else 0) - H q * (ε i * k i q) * (ε j * k j q)) = 1 := by
  ext i j
  have e : ∀ b, ((if i = b then ε i else 0) + pert H k i b q) * ((if b = j then ε b else 0) - H q * (ε b * k b q) * (ε j * k j q))
      = (if i = b then ε i * (if b = j then ε b else 0) - ε i * (H q * (ε b * k b q) * (ε j * k j q)) else 0)
        + (if b = j then H q * k i q * k b q * ε b else 0) - H q ^ 2 * k i q * (ε j * k j q) * (ε b * (k b q * k b q)) := by
    intro b
    unfold pert
    split_ifs <;> ring
  simp only [Matrix.mul_apply, ksMetric, Matrix.of_apply, e, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum, hn, Matrix.one_apply]
  split_ifs with hij
  · subst hij; linear_combination (1 - H q * k i q * k i q * ε i) * hs i
  · linear_combination (-(H q * k i q * k j q * ε j)) * hs i

theorem inverseMetric_ks (hs : ∀ a, ε a * ε a = 1) {q : Coord D} (hn : ∑ a, ε a * (k a q * k a q) = 0) :
    inverseMetric (ksMetric ε H k) q =
      Matrix.of fun i j => (if i = j then ε i else 0) - H q * (ε i * k i q) * (ε j * k j q) :=
  inverseMetric_of_mul_eq_one (ks_mul hs hn)

theorem det_ks_ne_zero (hs : ∀ a, ε a * ε a = 1) {q : Coord D} (hn : ∑ a, ε a * (k a q * k a q) = 0) :
    (ksMetric ε H k q).det ≠ 0 :=
  (Matrix.isUnit_det_of_right_inverse (ks_mul (H := H) hs hn)).ne_zero

/-- `k^a ∂_a H`. -/
def Hdot (ε : Fin D → ℝ) (H : Coord D → ℝ) (k : Fin D → Coord D → ℝ) (q : Coord D) : ℝ := ∑ a, ε a * (k a q * pd a H q)

/-- The divergence `∂^a k_a`. -/
def expan (ε : Fin D → ℝ) (k : Fin D → Coord D → ℝ) (q : Coord D) : ℝ := ∑ a, ε a * pd a (k a) q

/-- The Christoffel symbols of a Kerr–Schild metric. -/
def ksGamma (ε : Fin D → ℝ) (H : Coord D → ℝ) (k : Fin D → Coord D → ℝ) (l i j : Fin D) (q : Coord D) : ℝ :=
  ε l * (1 / 2 * (pd i (pert H k j l) q + pd j (pert H k i l) q - pd l (pert H k i j) q)
    + 1 / 2 * (H q * Hdot ε H k q * k l q * k i q * k j q))

theorem christoffel_ks (h : IsKS ε H k V) {q : Coord D} (hq : q ∈ V) (l i j : Fin D) :
    christoffel (ksMetric ε H k) l i j q = ksGamma ε H k l i j q := by
  have e1 : ∀ i a b, pd i (fun q => ksMetric ε H k q a b) q = pd i (pert H k a b) q := by
    intro i a b
    change pd i (fun q => (if a = b then ε a else 0) + pert H k a b q) q = _
    rw [coordPartial_add (differentiableAt_const _) (h.dpert hq a b), coordPartial_const, zero_add]
  have e2 : ∑ m, ε m * k m q * (pd i (pert H k j m) q + pd j (pert H k i m) q - pd m (pert H k i j) q)
      = -(Hdot ε H k q * k i q * k j q) := by
    have : ∀ m, ε m * k m q * (pd i (pert H k j m) q + pd j (pert H k i m) q - pd m (pert H k i j) q)
        = (pd i H q * k j q + H q * pd i (k j) q + pd j H q * k i q + H q * pd j (k i) q) * (ε m * (k m q * k m q))
          + H q * k j q * (ε m * (k m q * pd i (k m) q)) + H q * k i q * (ε m * (k m q * pd j (k m) q))
          - k i q * k j q * (ε m * (k m q * pd m H q)) - H q * k j q * (ε m * (k m q * pd m (k i) q))
          - H q * k i q * (ε m * (k m q * pd m (k j) q)) := by
      intro m; rw [h.pd_pert hq, h.pd_pert hq, h.pd_pert hq]; ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h.null q hq, h.null' hq, h.geod q hq]
    unfold Hdot; ring
  unfold christoffel
  simp only [e1, inverseMetric_ks h.sq (h.null q hq), Matrix.of_apply]
  have e3 : ∀ m, ((if l = m then ε l else 0) - H q * (ε l * k l q) * (ε m * k m q)) *
      (pd i (pert H k j m) q + pd j (pert H k i m) q - pd m (pert H k i j) q)
      = (if l = m then ε l * (pd i (pert H k j m) q + pd j (pert H k i m) q - pd m (pert H k i j) q) else 0)
        - H q * (ε l * k l q) * (ε m * k m q * (pd i (pert H k j m) q + pd j (pert H k i m) q - pd m (pert H k i j) q)) := by
    intro m; split_ifs <;> ring
  simp only [e3, Finset.sum_sub_distrib, ← Finset.mul_sum, e2, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  unfold ksGamma; ring

/-! ## The quadratic part of the Ricci tensor -/

/-- The contraction `Γ^m_{lc} Γ^l_{mj}` of Kerr–Schild symbols, as finite algebra: `x` stands for `k`, `y` for `∂H`, `d a b` for
`∂_b k_a`. -/
theorem quad_alg (ε x y : Fin D → ℝ) (d : Fin D → Fin D → ℝ) (H s : ℝ) (n1 : ∑ a, ε a * (x a * x a) = 0)
    (n2 : ∀ b, ∑ a, ε a * (x a * d a b) = 0) (n3 : ∀ b, ∑ a, ε a * (x a * d b a) = 0) (hs : s = ∑ a, ε a * (x a * y a))
    (Y : Fin D → Fin D → Fin D → ℝ)
    (hY : ∀ m l c, Y m l c = 1 / 2 * ((y l * x c * x m + H * d c l * x m + H * x c * d m l)
      + (y c * x l * x m + H * d l c * x m + H * x l * d m c) - (y m * x l * x c + H * d l m * x c + H * x l * d c m))
      + 1 / 2 * (H * s * x m * x l * x c)) (j c : Fin D) :
    ∑ l, ∑ m, (ε m * Y m l c) * (ε l * Y l m j) =
      1 / 2 * (s ^ 2 - H ^ 2 * (∑ l, ∑ m, ε l * ε m * (d m l * d m l) - ∑ l, ∑ m, ε l * ε m * (d m l * d l m))) * (x j * x c) := by
  set α : Fin D → Fin D → ℝ := fun c l => y l * x c + H * d c l + H * d l c + 1 / 2 * y c * x l + 1 / 2 * (H * s * x l * x c) with hα
  set β : Fin D → Fin D → ℝ := fun c m => -(y m * x c) - H * d c m + H * d m c + 1 / 2 * y c * x m + 1 / 2 * (H * s * x m * x c) with hβ
  have a1 : ∀ c, ∑ l, ε l * (x l * α c l) = s * x c := by
    intro c
    have : ∀ l, ε l * (x l * α c l) = x c * (ε l * (x l * y l)) + H * (ε l * (x l * d c l)) + H * (ε l * (x l * d l c))
        + (1 / 2 * y c + 1 / 2 * (H * s * x c)) * (ε l * (x l * x l)) := by intro l; simp only [hα]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, n1, n2, n3, ← hs]; ring
  have b1 : ∀ c, ∑ l, ε l * (x l * β c l) = -(s * x c) := by
    intro c
    have : ∀ l, ε l * (x l * β c l) = -x c * (ε l * (x l * y l)) + (-H) * (ε l * (x l * d c l)) + H * (ε l * (x l * d l c))
        + (1 / 2 * y c + 1 / 2 * (H * s * x c)) * (ε l * (x l * x l)) := by intro l; simp only [hβ]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, n1, n2, n3, ← hs]; ring
  have f1 : ∀ l, ∑ m, ε m * (x m * (d l m - d m l)) = 0 := by
    intro l
    have : ∀ m, ε m * (x m * (d l m - d m l)) = ε m * (x m * d l m) - ε m * (x m * d m l) := fun m => by ring
    simp only [this, Finset.sum_sub_distrib, n2, n3, sub_zero]
  have key : ∀ l m, (ε m * Y m l c) * (ε l * Y l m j) = 1 / 4 * (
      (ε l * (x l * α c l)) * (ε m * (x m * α j m)) + (ε l * (α c l * β j l)) * (ε m * (x m * x m))
      + H * x j * (ε l * α c l * (ε m * (x m * (d l m - d m l))))
      + (ε l * (x l * x l)) * (ε m * (β c m * α j m)) + (ε l * (x l * β j l)) * (ε m * (x m * β c m))
      + H * x j * (ε m * β c m * (ε l * (x l * (d l m - d m l))))
      + H * x c * (ε m * α j m * (ε l * (x l * (d m l - d l m))))
      + H * x c * (ε l * β j l * (ε m * (x m * (d m l - d l m))))
      + (H ^ 2 * (x j * x c)) * (2 * (ε l * ε m * (d m l * d l m)) - (ε l * ε m * (d m l * d m l)) - (ε m * ε l * (d l m * d l m)))) := by
    intro l m; rw [hY, hY]; simp only [hα, hβ]; ring
  have f2 : ∀ l, ∑ m, ε m * (x m * (d m l - d l m)) = 0 := by
    intro l
    have : ∀ m, ε m * (x m * (d m l - d l m)) = ε m * (x m * d m l) - ε m * (x m * d l m) := fun m => by ring
    simp only [this, Finset.sum_sub_distrib, n2, n3, sub_zero]
  have sw1 : ∑ l, ∑ m, ε m * β c m * (ε l * (x l * (d l m - d m l))) = 0 := by
    rw [Finset.sum_comm]; simp only [← Finset.mul_sum, f2, mul_zero, Finset.sum_const_zero]
  have sw2 : ∑ l, ∑ m, ε m * α j m * (ε l * (x l * (d m l - d l m))) = 0 := by
    rw [Finset.sum_comm]; simp only [← Finset.mul_sum, f1, mul_zero, Finset.sum_const_zero]
  have sw3 : ∑ l, ∑ m, ε m * ε l * (d l m * d l m) = ∑ l, ∑ m, ε l * ε m * (d m l * d m l) := by
    rw [Finset.sum_comm]
  simp only [key, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, sw1, sw2, sw3, f1, f2,
    ← Finset.sum_mul, a1, b1, n1]
  simp only [mul_zero]
  ring

/-! ## The linear equations give the vacuum equations -/

/-- `∂^l h_{al} = Q k_a` with `Q = k^a ∂_a H + H ∂^a k_a`. -/
theorem div_pert (h : IsKS ε H k V) {q : Coord D} (hq : q ∈ V) (a : Fin D) :
    ∑ l, ε l * pd l (pert H k a l) q = (Hdot ε H k q + H q * expan ε k q) * k a q := by
  have : ∀ l, ε l * pd l (pert H k a l) q = k a q * (ε l * (k l q * pd l H q)) + H q * (ε l * (k l q * pd l (k a) q))
      + H q * k a q * (ε l * pd l (k l) q) := by intro l; rw [h.pd_pert hq]; ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, h.geod q hq]
  unfold Hdot expan; ring

theorem IsKS.dHdot (h : IsKS ε H k V) {q : Coord D} (hq : q ∈ V) : DifferentiableAt ℝ (Hdot ε H k) q :=
  DifferentiableAt.fun_sum fun a _ => ((h.dk hq a).fun_mul (h.ddH hq a)).const_mul _

theorem IsKS.dexpan (h : IsKS ε H k V) {q : Coord D} (hq : q ∈ V) : DifferentiableAt ℝ (expan ε k) q :=
  DifferentiableAt.fun_sum fun a _ => (h.ddk hq a a).const_mul _

/-- `k^a ∂_a (∂^b k_b) = − ∂_b k_a ∂^a k^b` (the equation of the expansion along a geodesic congruence of flat space). -/
theorem expan_dot (h : IsKS ε H k V) {q : Coord D} (hq : q ∈ V) :
    ∑ a, ε a * (k a q * pd a (expan ε k) q) = -∑ l, ∑ m, ε l * ε m * (pd l (k m) q * pd m (k l) q) := by
  have h1 : ∀ b, ∑ a, ε a * (pd b (k a) q * pd a (k b) q + k a q * pd b (pd a (k b)) q) = 0 := by
    intro b
    have e : pd b (fun q => ∑ a, ε a * (k a q * pd a (k b) q)) q = 0 := by
      rw [coordPartial_congr_of_isOpen h.isOpen (h := fun _ => 0) (fun q hq => h.geod q hq b) hq b, coordPartial_const]
    rw [coordPartial_sum _ fun a _ => ((h.dk hq a).fun_mul (h.ddk hq a b)).const_mul (ε a)] at e
    rw [← e]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [coordPartial_const_mul, coordPartial_mul (h.dk hq a) (h.ddk hq a b)]
  have h2 : ∀ a, pd a (expan ε k) q = ∑ b, ε b * pd b (pd a (k b)) q := by
    intro a
    unfold expan
    rw [coordPartial_sum _ fun b _ => (h.ddk hq b b).const_mul (ε b)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [coordPartial_const_mul, coordPartial_comm (h.smoothk b q hq)]
  have h3 : ∑ b, ε b * ∑ a, ε a * (pd b (k a) q * pd a (k b) q + k a q * pd b (pd a (k b)) q) = 0 := by
    simp only [h1, mul_zero, Finset.sum_const_zero]
  have h4 : ∑ a, ε a * (k a q * pd a (expan ε k) q) = ∑ b, ∑ a, ε b * ε a * (k a q * pd b (pd a (k b)) q) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h2, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [h4, eq_neg_iff_add_eq_zero, ← h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- **A Kerr–Schild metric is vacuum where its perturbation solves the linear equations.** With `k` null and geodesic,
`Q = k^a ∂_a H + H ∂^a k_a`, and the flat wave operator `□ = ∑ ε_l ∂_l²`: if `□H = 0`, `2 ∂^l H ∂_l k_a + H □k_a = ∂_a Q` and
`2 H ∂^l k_a ∂_l k_b = Q (∂_a k_b + ∂_b k_a)` at `p`, the Ricci tensor vanishes at `p`. -/
theorem ricci_ks_eq_zero (h : IsKS ε H k V) {p : Coord D} (hp : p ∈ V) {Q : Coord D → ℝ}
    (hQ : ∀ q ∈ V, Q q = Hdot ε H k q + H q * expan ε k q) (F1 : ∑ l, ε l * pd l (pd l H) p = 0)
    (F2 : ∀ a, 2 * ∑ l, ε l * (pd l H p * pd l (k a) p) + H p * ∑ l, ε l * pd l (pd l (k a)) p = pd a Q p)
    (F3 : ∀ a b, 2 * H p * ∑ l, ε l * (pd l (k a) p * pd l (k b) p) = Q p * (pd a (k b) p + pd b (k a) p))
    (c j : Fin D) : ricci (ksMetric ε H k) c j p = 0 := by
  have hQd : DifferentiableAt ℝ Q p :=
    ((h.dHdot hp).fun_add ((h.dH hp).fun_mul (h.dexpan hp))).congr_of_eventuallyEq
      (eventually_of_mem (h.isOpen.mem_nhds hp) hQ)
  have hQi : ∀ i, pd i Q p = pd i (Hdot ε H k) p + pd i H p * expan ε k p + H p * pd i (expan ε k) p := by
    intro i
    rw [coordPartial_congr_of_isOpen h.isOpen hQ hp i, coordPartial_add (h.dHdot hp) ((h.dH hp).fun_mul (h.dexpan hp)),
      coordPartial_mul (h.dH hp) (h.dexpan hp)]
    ring
  rw [ricci_of_isOpen h.isOpen (fun q hq l i j => christoffel_ks h hq l i j) hp]
  -- the trace of the symbols vanishes
  have tr0 : ∀ q ∈ V, ∀ a, ∑ l, ksGamma ε H k l l a q = 0 := by
    intro q hq a
    have : ∀ l, ksGamma ε H k l l a q = (1 / 2 * (pd a H q) + 1 / 2 * (H q * Hdot ε H k q * k a q)) * (ε l * (k l q * k l q))
        + H q * (ε l * (k l q * pd a (k l) q)) := by
      intro l; unfold ksGamma; rw [h.pd_pert hq, h.pd_pert hq, h.pd_pert hq]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, h.null q hq, h.null' hq]; ring
  have dM : ∀ l i j, DifferentiableAt ℝ (ksGamma ε H k l i j) p := by
    intro l i j
    unfold ksGamma
    have d1 : ∀ i a b, DifferentiableAt ℝ (pd i (pert H k a b)) p := fun i a b =>
      differentiableAt_coordPartial (h.smooth_pert hp a b) i
    exact ((((d1 _ _ _).fun_add (d1 _ _ _)).fun_sub (d1 _ _ _)).const_mul _ |>.add
      (((((h.dH hp).fun_mul (h.dHdot hp)).fun_mul (h.dk hp _)).fun_mul (h.dk hp _)).fun_mul (h.dk hp _) |>.const_mul _)).const_mul _
  have t2 : ∑ l, pd j (ksGamma ε H k l l c) p = 0 := by
    rw [← coordPartial_sum _ fun l _ => dM l l c,
      coordPartial_congr_of_isOpen h.isOpen (h := fun _ => 0) (fun q hq => tr0 q hq c) hp j, coordPartial_const]
  have t3 : ∑ l, ∑ m, ksGamma ε H k m j c p * ksGamma ε H k l l m p = 0 := by
    rw [Finset.sum_comm]; simp only [← Finset.mul_sum, tr0 p hp, mul_zero, Finset.sum_const_zero]
  -- the quadratic term
  have t4 := quad_alg ε (fun a => k a p) (fun a => pd a H p) (fun a b => pd b (k a) p) (H p) (Hdot ε H k p)
    (h.null p hp) (h.null' hp) (h.geod p hp) rfl
    (fun m l c => 1 / 2 * (pd l (pert H k c m) p + pd c (pert H k l m) p - pd m (pert H k l c) p)
      + 1 / 2 * (H p * Hdot ε H k p * k m p * k l p * k c p))
    (fun m l c => by rw [h.pd_pert hp, h.pd_pert hp, h.pd_pert hp]) j c
  have t4' : ∑ l, ∑ m, ksGamma ε H k m l c p * ksGamma ε H k l j m p =
      1 / 2 * (Hdot ε H k p ^ 2 - H p ^ 2 * (∑ l, ∑ m, ε l * ε m * (pd l (k m) p * pd l (k m) p)
        - ∑ l, ∑ m, ε l * ε m * (pd l (k m) p * pd m (k l) p))) * (k j p * k c p) := by
    rw [← t4]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    have sy : pd l (pert H k j m) p = pd l (pert H k m j) p := by rw [h.pd_pert hp, h.pd_pert hp]; ring
    unfold ksGamma; rw [sy]; ring
  -- the divergence term
  have dd : ∀ i _l a b : Fin D, DifferentiableAt ℝ (pd i (pert H k a b)) p := fun i _ a b =>
    differentiableAt_coordPartial (h.smooth_pert hp a b) i
  set M : Coord D → ℝ := fun q => H q * Hdot ε H k q * k j q * k c q with hMdef
  have hM : DifferentiableAt ℝ M p := (((h.dH hp).fun_mul (h.dHdot hp)).fun_mul (h.dk hp _)).fun_mul (h.dk hp _)
  have g1 : ∀ l, pd l (ksGamma ε H k l j c) p = 1 / 2 * (ε l * pd j (pd l (pert H k c l)) p) + 1 / 2 * (ε l * pd c (pd l (pert H k j l)) p)
      - 1 / 2 * (ε l * pd l (pd l (pert H k j c)) p) + 1 / 2 * (ε l * (k l p * pd l M p)) + 1 / 2 * M p * (ε l * pd l (k l) p) := by
    intro l
    have e : ksGamma ε H k l j c = fun q => ε l * (1 / 2 * (pd j (pert H k c l) q + pd c (pert H k j l) q - pd l (pert H k j c) q)
        + 1 / 2 * (k l q * M q)) := by funext q; unfold ksGamma; simp only [hMdef]; ring
    rw [e, coordPartial_const_mul, coordPartial_add ((((dd _ l _ _).fun_add (dd _ l _ _)).fun_sub (dd _ l _ _)).const_mul _)
      (((h.dk hp l).fun_mul hM).const_mul _), coordPartial_const_mul, coordPartial_const_mul,
      coordPartial_sub ((dd _ l _ _).fun_add (dd _ l _ _)) (dd _ l _ _), coordPartial_add (dd _ l _ _) (dd _ l _ _),
      coordPartial_mul (h.dk hp l) hM, coordPartial_comm (h.smooth_pert hp c l) l j, coordPartial_comm (h.smooth_pert hp j l) l c]
    ring
  have g2 : ∀ i a, ∑ l, ε l * pd i (pd l (pert H k a l)) p = pd i Q p * k a p + Q p * pd i (k a) p := by
    intro i a
    have e : pd i (fun q => ∑ l, ε l * pd l (pert H k a l) q) p = pd i (fun q => Q q * k a q) p :=
      coordPartial_congr_of_isOpen h.isOpen (fun q hq => by rw [div_pert h hq, hQ q hq]) hp i
    rw [coordPartial_sum _ fun l _ => (dd _ l _ _).const_mul _, coordPartial_mul hQd (h.dk hp a)] at e
    simp only [coordPartial_const_mul] at e
    exact e
  have g3 : ∑ l, ε l * (k l p * pd l M p) =
      (Hdot ε H k p ^ 2 + H p * ∑ l, ε l * (k l p * pd l (Hdot ε H k) p)) * (k j p * k c p) := by
    have : ∀ l, ε l * (k l p * pd l M p) = Hdot ε H k p * k j p * k c p * (ε l * (k l p * pd l H p))
        + H p * k j p * k c p * (ε l * (k l p * pd l (Hdot ε H k) p))
        + H p * Hdot ε H k p * k c p * (ε l * (k l p * pd l (k j) p)) + H p * Hdot ε H k p * k j p * (ε l * (k l p * pd l (k c) p)) := by
      intro l
      simp only [hMdef]
      rw [coordPartial_mul (((h.dH hp).fun_mul (h.dHdot hp)).fun_mul (h.dk hp _)) (h.dk hp _),
        coordPartial_mul ((h.dH hp).fun_mul (h.dHdot hp)) (h.dk hp _), coordPartial_mul (h.dH hp) (h.dHdot hp)]
      ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, h.geod p hp]
    rw [show ∑ a, ε a * (k a p * pd a H p) = Hdot ε H k p from rfl]; ring
  have box : ∀ a b, ∑ l, ε l * pd l (pd l (pert H k a b)) p =
      (pd a Q p * k b p + Q p * pd a (k b) p) + (pd b Q p * k a p + Q p * pd b (k a) p) := by
    intro a b
    have : ∀ l, ε l * pd l (pd l (pert H k a b)) p = k a p * k b p * (ε l * pd l (pd l H) p)
        + k b p * (2 * (ε l * (pd l H p * pd l (k a) p)) + H p * (ε l * pd l (pd l (k a)) p))
        + k a p * (2 * (ε l * (pd l H p * pd l (k b) p)) + H p * (ε l * pd l (pd l (k b)) p))
        + 2 * H p * (ε l * (pd l (k a) p * pd l (k b) p)) := by
      intro l
      rw [coordPartial_congr_of_isOpen h.isOpen (fun q hq => h.pd_pert hq l a b) hp l]
      have hH := h.dH hp; have ha := h.dk hp a; have hb := h.dk hp b
      have hH' := h.ddH hp l; have ha' := h.ddk hp l a; have hb' := h.ddk hp l b
      rw [coordPartial_add (((hH'.fun_mul ha).fun_mul hb).fun_add ((hH.fun_mul ha').fun_mul hb)) ((hH.fun_mul ha).fun_mul hb'),
        coordPartial_add ((hH'.fun_mul ha).fun_mul hb) ((hH.fun_mul ha').fun_mul hb), coordPartial_mul (hH'.fun_mul ha) hb,
        coordPartial_mul hH' ha, coordPartial_mul (hH.fun_mul ha') hb, coordPartial_mul hH ha',
        coordPartial_mul (hH.fun_mul ha) hb', coordPartial_mul hH ha]
      ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, F1, F2, F3]; ring
  -- the contraction of the linear equations with `k`
  have ctr : ∑ l, ε l * (k l p * pd l Q p) * k j p
      = -(H p * (∑ l, ∑ m, ε l * ε m * (pd l (k m) p * pd l (k m) p))) * k j p := by
    have c1 : ∑ b, ε b * (k b p * ∑ l, ε l * pd l (pd l (pert H k j b)) p) = ∑ l, ε l * (k l p * pd l Q p) * k j p := by
      have : ∀ b, ε b * (k b p * ∑ l, ε l * pd l (pd l (pert H k j b)) p) = pd j Q p * (ε b * (k b p * k b p))
          + Q p * (ε b * (k b p * pd j (k b) p)) + ε b * (k b p * pd b Q p) * k j p + Q p * (ε b * (k b p * pd b (k j) p)) := by
        intro b; rw [box]; ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, h.null p hp, h.null' hp, h.geod p hp]; ring
    have c2 : ∀ l, ∑ b, ε b * (k b p * pd l (pd l (k b)) p) = -∑ b, ε b * (pd l (k b) p * pd l (k b) p) := by
      intro l
      have e : pd l (fun q => ∑ a, ε a * (k a q * pd l (k a) q)) p = 0 := by
        rw [coordPartial_congr_of_isOpen h.isOpen (h := fun _ => 0) (fun q hq => h.null' hq l) hp l, coordPartial_const]
      rw [coordPartial_sum _ fun a _ => ((h.dk hp a).fun_mul (h.ddk hp l a)).const_mul (ε a)] at e
      rw [eq_neg_iff_add_eq_zero, ← e, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [coordPartial_const_mul, coordPartial_mul (h.dk hp a) (h.ddk hp l a)]
      ring
    rw [← c1]
    have c3 : ∀ b, ε b * (k b p * ∑ l, ε l * pd l (pd l (pert H k j b)) p)
        = ∑ l, (ε l * (pd l (pd l H) p * k j p + 2 * (pd l H p * pd l (k j) p) + H p * pd l (pd l (k j)) p) * (ε b * (k b p * k b p))
          + 2 * ε l * (pd l H p * k j p + H p * pd l (k j) p) * (ε b * (k b p * pd l (k b) p))
          + ε l * H p * k j p * (ε b * (k b p * pd l (pd l (k b)) p))) := by
      intro b
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [coordPartial_congr_of_isOpen h.isOpen (fun q hq => h.pd_pert hq l j b) hp l]
      have hH := h.dH hp; have ha := h.dk hp j; have hb := h.dk hp b
      have hH' := h.ddH hp l; have ha' := h.ddk hp l j; have hb' := h.ddk hp l b
      rw [coordPartial_add (((hH'.fun_mul ha).fun_mul hb).fun_add ((hH.fun_mul ha').fun_mul hb)) ((hH.fun_mul ha).fun_mul hb'),
        coordPartial_add ((hH'.fun_mul ha).fun_mul hb) ((hH.fun_mul ha').fun_mul hb), coordPartial_mul (hH'.fun_mul ha) hb,
        coordPartial_mul hH' ha, coordPartial_mul (hH.fun_mul ha') hb, coordPartial_mul hH ha',
        coordPartial_mul (hH.fun_mul ha) hb', coordPartial_mul hH ha]
      ring
    simp only [c3]
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h.null p hp, h.null' hp, c2, mul_zero, zero_add]
    rw [neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    try simp only [Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have qd : ∑ l, ε l * (k l p * pd l Q p) = ∑ l, ε l * (k l p * pd l (Hdot ε H k) p) + Hdot ε H k p * expan ε k p
      - H p * ∑ l, ∑ m, ε l * ε m * (pd l (k m) p * pd m (k l) p) := by
    have : ∀ l, ε l * (k l p * pd l Q p) = ε l * (k l p * pd l (Hdot ε H k) p) + expan ε k p * (ε l * (k l p * pd l H p))
        + H p * (ε l * (k l p * pd l (expan ε k) p)) := by intro l; rw [hQi]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, expan_dot h hp]
    rw [show ∑ a, ε a * (k a p * pd a H p) = Hdot ε H k p from rfl]; ring
  rw [← Finset.sum_mul, qd] at ctr
  have fin : ∑ l, pd l (ksGamma ε H k l j c) p = 1 / 2 * ((Hdot ε H k p ^ 2 + H p * ∑ l, ε l * (k l p * pd l (Hdot ε H k) p)) * (k j p * k c p))
      + 1 / 2 * M p * expan ε k p := by
    simp only [g1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, g2, g3, box]
    unfold expan; ring
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, fin, t2, t3, t4', hMdef]
  linear_combination (1 / 2 * H p * k c p) * ctr

end RH.GravityLaw.MyersPerryVacuum
