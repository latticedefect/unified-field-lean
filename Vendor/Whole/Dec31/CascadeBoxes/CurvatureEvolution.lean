import Vendor.Whole.Dec24.GravityLaw.Identities.Bianchi

/-!
# How curvature evolves: in empty space the change in time is the change in space

Tom, 2026-12-31: "Go after them". The box is from Emad Mostaque's CASCADE (`Derivations/BianchiEvolution.lean`), in four dimensions in a moving frame. Here for a metric in any dimension, in coordinates. What it rests on is the tree's second identity of Bianchi (`riemann_bianchi_second`).

**In plain words.** Maxwell's equations say how the electric and the magnetic field change in time when one knows how they change in space. Curvature has equations of the same kind. They are not Einstein's equations with something added: they follow. In empty space the curvature has no source, and its change in any one direction, time for one, is known from its change in the others.

* **`curvature_source`**: `∇_m R^m_{kij} = ∇_i R_{kj} − ∇_j R_{ki}`: the source of the curvature is the change of Ricci's tensor. **`no_source`**: in empty space it has none.
* `cov_antisymm_left`, `cov_bianchi_first`, `cov_pair`: the derivative of the curvature has the symmetries of the curvature.
* **`rate_of_pairs`**: the change along `o` of the entries on two other directions is a difference of changes along those: `∇_o R_{ij} = ∇_i R_{oj} − ∇_j R_{oi}`.
* **`evolution`**: two empty spaces that at an event have the same orthonormal frame and the same changes of the curvature in every direction but one have the same change in that one too.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CascadeBoxes

open Filter RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Covariance RH.GravityLaw.Identities

open scoped BigOperators Topology Matrix

variable {n : ℕ} {g : MetricField n} {V : Set (Coord n)} {p : Coord n}

theorem cov_antisymm_right (g : MetricField n) (m l k i j : Fin n) (p : Coord n) : covRiemann g m l k i j p = -covRiemann g m l k j i p := by
  have h : riemann g l k i j = fun q => -riemann g l k j i q := funext fun q => riemann_antisymm g l k i j q
  have h1 : coordPartial m (riemann g l k i j) p = -coordPartial m (riemann g l k j i) p := by
    rw [h, coordPartial, fderiv_fun_neg]; rfl
  simp only [covRiemann]
  rw [h1]
  simp only [riemann_antisymm g _ _ i j p, riemann_antisymm g _ _ _ j p, riemann_antisymm g _ _ i _ p, mul_neg, Finset.sum_neg_distrib]
  ring

/-- **The source of the curvature is the change of Ricci's tensor.** -/
theorem curvature_source (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (h3 : SmoothM 3 g p) (k i j : Fin n) :
    ∑ m, covRiemann g m m k i j p = covDeriv g (ricM g) i k j p - covDeriv g (ricM g) j k i p := by
  have tr : ∀ i j, ∑ m, covRiemann g i m k m j p = covDeriv g (ricM g) i k j p := fun i j => by
    have d : ∀ m, DifferentiableAt ℝ (riemann g m k m j) p := fun m => diffM_riemM hg hp h3 m j m k
    have e1 : coordPartial i (fun q => ricM g q k j) p = ∑ m, coordPartial i (riemann g m k m j) p := by
      rw [← coordPartial_sum _ fun m _ => d m]; rfl
    have e2 : ∑ m, ∑ s, christoffel g m i s p * riemann g s k m j p = ∑ m, ∑ s, christoffel g s i m p * riemann g m k s j p := Finset.sum_comm
    have e3 : ∑ m, ∑ s, christoffel g s i k p * riemann g m s m j p = ∑ s, christoffel g s i k p * ricM g p s j := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
    have e4 : ∑ m, ∑ s, christoffel g s i j p * riemann g m k m s p = ∑ s, christoffel g s i j p * ricM g p k s := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
    simp only [covRiemann, covDeriv, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [e1, e2, e3, e4]; ring
  have h : ∑ m, (covRiemann g m m k i j p + covRiemann g i m k j m p + covRiemann g j m k m i p) = 0 := Finset.sum_eq_zero fun m _ => riemann_bianchi_second hV hg hp h3 m k m i j
  have h1 : ∑ m, covRiemann g i m k j m p = -covDeriv g (ricM g) i k j p := by
    rw [← tr, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun m _ => cov_antisymm_right g i m k j m p
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, tr] at h
  linarith

/-- **In empty space the curvature has no source.** -/
theorem no_source (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (h3 : SmoothM 3 g p) (hv : IsVacuum g V) (k i j : Fin n) : ∑ m, covRiemann g m m k i j p = 0 := by
  have z : ∀ m a b, covDeriv g (ricM g) m a b p = 0 := fun m a b => by
    have h1 : coordPartial m (fun q => ricM g q a b) p = 0 := by
      show coordPartial m (fun q => ricci g a b q) p = 0
      rw [coordPartial_congr_of_isOpen hV (f := fun q => ricci g a b q) (h := fun _ => 0) (fun q hq => hv q hq a b) hp m, coordPartial_const]
    have h2 : ∀ a b, ricM g p a b = 0 := fun a b => hv p hp a b
    simp [covDeriv, h1, h2]
  rw [curvature_source hV hg hp h3, z, z, sub_zero]

/-! ## The symmetries of the derivative -/

/-- The derivative of the curvature as matrices. -/
def covM (g : MetricField n) (m i j : Fin n) (p : Coord n) : Matrix (Fin n) (Fin n) ℝ :=
  dM m (riemM g i j) p + gammaM g m p * riemM g i j p - riemM g i j p * gammaM g m p - ∑ s, christoffel g s m i p • riemM g s j p - ∑ s, christoffel g s m j p • riemM g i s p

theorem covM_apply (m i j l k : Fin n) : covM g m i j p l k = covRiemann g m l k i j p := by
  simp only [covM, covRiemann, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dM, gammaM, riemM, Matrix.of_apply]
  congr 3
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

/-- The metric takes the derivative of the curvature to an antisymmetric matrix. -/
theorem metric_mul_covM (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (h3 : SmoothM 3 g p) (m i j : Fin n) : g p * covM g m i j p + (covM g m i j p)ᵀ * g p = 0 := by
  have hz : ∀ q ∈ V, ∀ i j, g q * riemM g i j q + (riemM g i j q)ᵀ * g q = 0 := fun q hq i j => metric_mul_riemM hV hg hq i j
  have dg : DiffM g p := (hg.smooth p hp).diffM (by norm_num)
  have dR : DiffM (riemM g i j) p := diffM_riemM hg hp h3 i j
  -- differentiate the relation
  have h1 : dM m g p * riemM g i j p + g p * dM m (riemM g i j) p + (dM m (riemM g i j) p)ᵀ * g p + (riemM g i j p)ᵀ * dM m g p = 0 := by
    ext a b
    have h2 : coordPartial m (fun q => (g q * riemM g i j q + (riemM g i j q)ᵀ * g q) a b) p = 0 := by
      rw [coordPartial_congr_of_isOpen hV (h := fun _ => 0) (fun q hq => by rw [hz q hq]; rfl) hp m, coordPartial_const]
    have e : (fun q => (g q * riemM g i j q + (riemM g i j q)ᵀ * g q) a b) = fun q => (∑ c, g q a c * riemM g i j q c b) + ∑ c, riemM g i j q c a * g q c b := funext fun q => by
      simp [Matrix.mul_apply]
    rw [e, coordPartial_add (DifferentiableAt.fun_sum fun c _ => (dg a c).fun_mul (dR c b)) (DifferentiableAt.fun_sum fun c _ => (dR c a).fun_mul (dg c b)),
      coordPartial_sum _ fun c _ => (dg a c).fun_mul (dR c b), coordPartial_sum _ fun c _ => (dR c a).fun_mul (dg c b)] at h2
    simp only [coordPartial_mul (dg a _) (dR _ b), coordPartial_mul (dR _ a) (dg _ b), Finset.sum_add_distrib] at h2
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, dM, Matrix.of_apply, Matrix.zero_apply]
    linarith
  have h4 := dM_metric hV hg hp m
  have r0 := hz p hp
  have s1 : ∀ c : Fin n → ℝ, ∀ R : Fin n → Matrix (Fin n) (Fin n) ℝ, (∀ s, g p * R s + (R s)ᵀ * g p = 0) → g p * (∑ s, c s • R s) + (∑ s, c s • R s)ᵀ * g p = 0 := fun c R hR => by
    rw [Matrix.transpose_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hR, smul_zero]
  have a1 := s1 (fun s => christoffel g s m i p) (fun s => riemM g s j p) fun s => r0 s j
  have a2 := s1 (fun s => christoffel g s m j p) (fun s => riemM g i s p) fun s => r0 i s
  have r1 := r0 i j
  rw [h4] at h1
  obtain ⟨G, hG⟩ : ∃ G, G = gammaM g m p := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = riemM g i j p := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = dM m (riemM g i j) p := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ s, christoffel g s m i p • riemM g s j p := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ s, christoffel g s m j p • riemM g i s p := ⟨_, rfl⟩
  rw [covM]
  rw [← hG, ← hR, ← hD] at h1 ⊢
  rw [← hX, ← hY]
  rw [← hX] at a1; rw [← hY] at a2; rw [← hR] at r1
  have e : g p * (D + G * R - R * G - X - Y) + (D + G * R - R * G - X - Y)ᵀ * g p =
      ((g p * G + Gᵀ * g p) * R + g p * D + Dᵀ * g p + Rᵀ * (g p * G + Gᵀ * g p)) - Gᵀ * (g p * R + Rᵀ * g p) - (g p * R + Rᵀ * g p) * G - (g p * X + Xᵀ * g p) - (g p * Y + Yᵀ * g p) := by
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul]; noncomm_ring
  rw [e, h1, r1, a1, a2]; simp

theorem cov_bianchi_first (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (h3 : SmoothM 3 g p) (m l k i j : Fin n) : covRiemann g m l k i j p + covRiemann g m l i j k p + covRiemann g m l j k i p = 0 := by
  have b := fun (q : Coord n) (hq : q ∈ V) (l k i j : Fin n) => riemann_bianchi_first hV hg hq l k i j
  have d : ∀ l k i j, DifferentiableAt ℝ (riemann g l k i j) p := fun l k i j => diffM_riemM hg hp h3 i j l k
  have h1 : coordPartial m (riemann g l k i j) p + coordPartial m (riemann g l i j k) p + coordPartial m (riemann g l j k i) p = 0 := by
    rw [← coordPartial_add (d _ _ _ _) (d _ _ _ _), ← coordPartial_add ((d _ _ _ _).fun_add (d _ _ _ _)) (d _ _ _ _),
      coordPartial_congr_of_isOpen hV (h := fun _ => 0) (fun q hq => b q hq l k i j) hp m, coordPartial_const]
  have h2 : ∑ s, christoffel g l m s p * riemann g s k i j p + ∑ s, christoffel g l m s p * riemann g s i j k p + ∑ s, christoffel g l m s p * riemann g s j k i p = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => by rw [← mul_add, ← mul_add, b p hp, mul_zero]
  have h4 : ∀ a b' c : Fin n, ∑ s, christoffel g s m a p * riemann g l s b' c p + ∑ s, christoffel g s m a p * riemann g l b' c s p + ∑ s, christoffel g s m a p * riemann g l c s b' p = 0 := fun a b' c => by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => by rw [← mul_add, ← mul_add, b p hp, mul_zero]
  have a1 := h4 k i j; have a2 := h4 i j k; have a3 := h4 j k i
  simp only [covRiemann]
  linarith

/-! ## At an event with an orthonormal frame -/

/-- The derivative of the curvature with all indices below, where the metric is `diag ε`. -/
def low (g : MetricField n) (ε : Fin n → ℝ) (p : Coord n) (m l k i j : Fin n) : ℝ := ε l * covRiemann g m l k i j p

theorem low_left (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (h3 : SmoothM 3 g p) {ε : Fin n → ℝ} (he : g p = Matrix.diagonal ε) (m l k i j : Fin n) : low g ε p m l k i j = -low g ε p m k l i j := by
  have h := congrFun (congrFun (metric_mul_covM hV hg hp h3 m i j) l) k
  rw [he, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply, covM_apply, covM_apply] at h
  rw [low, low]
  have h : ε l * covRiemann g m l k i j p + covRiemann g m k l i j p * ε k = 0 := h
  linarith

/-- The exchange of the two pairs. -/
theorem low_pair (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (h3 : SmoothM 3 g p) {ε : Fin n → ℝ} (he : g p = Matrix.diagonal ε) (m a b c d : Fin n) : low g ε p m a b c d = low g ε p m c d a b := by
  have h1 := fun a b c d => low_left hV hg hp h3 he m a b c d
  have h2 : ∀ a b c d, low g ε p m a b c d = -low g ε p m a b d c := fun a b c d => by rw [low, low, cov_antisymm_right]; ring
  have h3' : ∀ a b c d, low g ε p m a b c d + low g ε p m a c d b + low g ε p m a d b c = 0 := fun a b c d => by
    have := cov_bianchi_first hV hg hp h3 m a b c d
    simp only [low]; linear_combination ε a * this
  have e1 := h3' a b c d; have e2 := h3' b c d a; have e3 := h3' c d a b; have e4 := h3' d a b c
  linarith [h1 a b c d, h1 a b d c, h1 a c b d, h1 a c d b, h1 a d b c, h1 a d c b, h1 b c a d, h1 b c d a, h1 b d a c, h1 b d c a, h1 c d a b, h1 c d b a,
    h2 a b c d, h2 b a c d, h2 a c b d, h2 c a b d, h2 a d b c, h2 d a b c, h2 b c a d, h2 c b a d, h2 b d a c, h2 d b a c, h2 c d a b, h2 d c a b]

/-- **The change along `o` of the curvature on two directions is a difference of its changes along those.** -/
theorem rate_of_pairs (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (h3 : SmoothM 3 g p) (o l k i j : Fin n) : covRiemann g o l k i j p = covRiemann g i l k o j p - covRiemann g j l k o i p := by
  have h := riemann_bianchi_second hV hg hp h3 l k o i j
  rw [cov_antisymm_right g i l k j o p] at h
  linarith

/-- **The change of the curvature in one direction is fixed by its changes in the others.** Two empty spaces with the same frame at an event, `diag ε` with no sign zero, and the same changes of the curvature in every direction but `o`, have the same change along `o`. With `o` the time: what the curvature does next is known from space. -/
theorem evolution {g' : MetricField n} (hV : IsOpen V) (hg : IsMetricOn g V) (hg' : IsMetricOn g' V) (hp : p ∈ V) (h3 : SmoothM 3 g p) (h3' : SmoothM 3 g' p) (hv : IsVacuum g V) (hv' : IsVacuum g' V)
    {ε : Fin n → ℝ} (hε : ∀ a, ε a ≠ 0) (he : g p = Matrix.diagonal ε) (he' : g' p = Matrix.diagonal ε) (o : Fin n)
    (h : ∀ m, m ≠ o → ∀ l k i j, covRiemann g m l k i j p = covRiemann g' m l k i j p) (l k i j : Fin n) : covRiemann g o l k i j p = covRiemann g' o l k i j p := by
  -- entries with the upper index `o`: no source
  have up : ∀ k i j, covRiemann g o o k i j p = covRiemann g' o o k i j p := fun k i j => by
    have a := no_source hV hg hp h3 hv k i j
    have b := no_source hV hg' hp h3' hv' k i j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o)] at a b
    have e : ∑ m ∈ Finset.univ.erase o, covRiemann g m m k i j p = ∑ m ∈ Finset.univ.erase o, covRiemann g' m m k i j p := Finset.sum_congr rfl fun m hm => h m (Finset.ne_of_mem_erase hm) m k i j
    linarith
  have toLow : ∀ l k i j, low g ε p o l k i j = low g' ε p o l k i j → covRiemann g o l k i j p = covRiemann g' o l k i j p := fun l k i j e => mul_left_cancel₀ (hε l) e
  have upL : ∀ k i j, low g ε p o o k i j = low g' ε p o o k i j := fun k i j => by rw [low, low, up]
  by_cases hl : l = o
  · subst hl; exact up k i j
  by_cases hi : i = o
  · subst hi
    exact toLow _ _ _ _ (by rw [low_pair hV hg hp h3 he, low_pair hV hg' hp h3' he', upL])
  by_cases hj : j = o
  · subst hj
    exact toLow _ _ _ _ (by rw [low_pair hV hg hp h3 he, low_pair hV hg' hp h3' he', low_left hV hg hp h3 he, low_left hV hg' hp h3' he', upL])
  · rw [rate_of_pairs hV hg hp h3, rate_of_pairs hV hg' hp h3', h i hi, h j hj]

end RH.CascadeBoxes

#print axioms RH.CascadeBoxes.curvature_source
#print axioms RH.CascadeBoxes.no_source
#print axioms RH.CascadeBoxes.evolution
