import Vendor.Whole.Jan01.TorsionForms.Detect
import Vendor.Whole.Jan01.TorsionForms.OnlyFourSym
import Vendor.Whole.Jan01.TorsionForms.Connection

/-!
# Where there is no spin there is no torsion

On a space-time with any connection that keeps the metric, torsion allowed.

* `lowA`: the curvature of the connection with its first index down. **`lowA_skew`**: it is a turning, because the connection keeps the metric.
* `torF`: the torsion read in a frame. `NoSource`: in every frame at every point both laws are zero, the one of the directions of the frame and the one of its planes.
* **`cartan_empty`**: let the two laws be forms and turn with the frame under special relativity; let the first read some curvature and the second some torsion. There is one number `c` such that on every space-time with every connection that keeps the metric: both laws are zero **if and only if** the connection is that of Christoffel, without torsion, and `Ric = c g`.
`Exists.lean` (`laws_exist`) has two such laws, so the theorem is about something.

**In plain words.** Let space be allowed to have steps in it that do not close. Ask of gravity only that it is counted on volumes and is the same for all who move. Then in empty space the steps are zero and Einstein's equation is what is left.

**What is assumed of how the laws read the torsion**: only that the plane law reads it somewhere. That it sees every torsion (`plane_detects`) and that the frame law reads none (`frame_blind`) are proved.

**What it is not.** Both laws are asked for. From the frame law alone, which does not read torsion, nothing follows about it. The outside version (`Physics/Cartan`, github.com/emad-ii/physics) asks that the plane law detect every torsion and fixes the constant; the question is his, the proofs are our own.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TorsionForms

open Finset Matrix RH.CascadeBoxes RH.FromSymmetry RH.GravityLaw RH.GravityLaw.Covariance RH.GravityLaw.Identities
open scoped Topology

/-! ## The curvature of a connection that keeps the metric -/

/-- The curvature with the first index down. -/
def lowA {n : ℕ} (g : MetricField n) (A : Conn n) (p : Coord n) : Cu n := fun l k i j => (g p * curvA A i j p) l k

theorem lowA_right {n : ℕ} (g : MetricField n) (A : Conn n) (p : Coord n) (l k i j : Fin n) : lowA g A p l k j i = -lowA g A p l k i j := by
  have : curvA A j i p = -curvA A i j p := by simp only [curvA]; abel
  simp only [lowA, this, Matrix.mul_neg, Matrix.neg_apply]

/-- **It is a turning.** -/
theorem lowA_skew {n : ℕ} {g : MetricField n} {V : Set (Coord n)} (hV : IsOpen V) (hg : IsMetricOn g V) {A : Conn n} (hA : ∀ q ∈ V, Keeps g A q) {p : Coord n} (hp : p ∈ V) (hd : ∀ i, DiffM (A i) p) (l k i j : Fin n) :
    lowA g A p k l i j = -lowA g A p l k i j := by
  have gd : DiffM g p := (hg.smooth p hp).diffM (by norm_num)
  have gs : (g p)ᵀ = g p := hg.symm p hp
  have d1 : ∀ i j, dM i (dM j g) p = (dM i g p * A j p + g p * dM i (A j) p) + (dM i g p * A j p + g p * dM i (A j) p)ᵀ := fun i j => by
    have e : dM j g =ᶠ[𝓝 p] fun q => g q * A j q + (g q * A j q)ᵀ := Filter.eventually_of_mem (hV.mem_nhds hp) fun q hq => hA q hq j
    have m : DiffM (fun q => g q * A j q) p := gd.mul (hd j)
    rw [dM_congr i e, ← dM_mul i gd (hd j), ← dM_transpose]
    ext a b; exact Covariance.coordPartial_add i (m a b) (m b a)
  have sym := dM_dM_comm (hg.smooth p hp) i j
  rw [d1, d1, hA p hp i, hA p hp j] at sym
  have key : g p * curvA A i j p + (g p * curvA A i j p)ᵀ = 0 := by
    simp only [curvA, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, transpose_add, transpose_sub, transpose_mul, gs, transpose_transpose, Matrix.mul_assoc] at sym ⊢
    have := sub_eq_zero.2 sym
    rw [← this]; abel
  have := congrFun (congrFun key l) k
  simp only [Matrix.add_apply, transpose_apply, Matrix.zero_apply] at this
  show (g p * curvA A i j p) k l = -(g p * curvA A i j p) l k
  linarith

theorem lowA_gamma {n : ℕ} {g : MetricField n} {V : Set (Coord n)} (hV : IsOpen V) (hg : IsMetricOn g V) {A : Conn n} (h : ∀ q ∈ V, ∀ i, A i q = gammaM g i q) {p : Coord n} (hp : p ∈ V) : lowA g A p = (curv hV hg hp).1 := by
  funext l k i j
  show (g p * curvA A i j p) l k = riemannLow g l k i j p
  rw [riemannLow_eq, curvA_gamma fun i => Filter.eventually_of_mem (hV.mem_nhds hp) fun q hq => h q hq i]

/-- The torsion in the frame `P`. -/
def torF (A : Conn 4) (p : Coord 4) (P : Mat 4) : Tor := fun c i j => ∑ k, P⁻¹ c k * ∑ m, P m i * ∑ n, P n j * tors A p k m n

theorem torF_anti (A : Conn 4) (p : Coord 4) (P : Mat 4) (c i j : Fin 4) : torF A p P c i j = -torF A p P c j i := by
  simp only [torF, ← sum_neg_distrib, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  simp only [tors]; ring

theorem torF_zero {A : Conn 4} {p : Coord 4} {P : Mat 4} (hP : IsUnit P.det) : torF A p P = 0 ↔ tors A p = 0 := by
  constructor
  · intro h
    have h1 : ∀ c, (Matrix.of fun m n => ∑ k, P⁻¹ c k * tors A p k m n : Mat 4) = 0 := fun c => by
      refine conj_cancel hP ?_
      rw [Matrix.mul_zero, Matrix.zero_mul]; ext i j
      have := congrFun (congrFun (congrFun h c) i) j
      rw [conj_apply]
      simp only [torF, Pi.zero_apply] at this
      rw [Matrix.zero_apply, ← this]
      simp only [Matrix.of_apply, mul_sum]
      calc _ = ∑ m, ∑ k, ∑ n, P m i * (P n j * (P⁻¹ c k * tors A p k m n)) := sum_congr rfl fun m _ => sum_comm
        _ = ∑ k, ∑ m, ∑ n, P m i * (P n j * (P⁻¹ c k * tors A p k m n)) := sum_comm
        _ = _ := sum_congr rfl fun k _ => sum_congr rfl fun m _ => sum_congr rfl fun n _ => by ring
    funext k m n
    have h2 : P⁻¹ *ᵥ (fun k => tors A p k m n) = 0 := funext fun c => congrFun (congrFun (h1 c) m) n
    have := congrArg (P *ᵥ ·) h2
    simp only [mulVec_mulVec, Matrix.mul_nonsing_inv _ hP, one_mulVec, mulVec_zero] at this
    exact congrFun this k
  · intro h; funext c i j; simp [torF, h]

/-- **No source**: in every frame at every point of `V` both laws are zero on all axes. -/
def NoSource (i₀ : Fin 4) (Φ : FrameLaw) (B : PlaneLaw) (g : MetricField 4) (A : Conn 4) (V : Set (Coord 4)) : Prop := ∀ p ∈ V, ∀ P : Mat 4, IsUnit P.det → Pᵀ * g p * P = diagonal (lz i₀) → ∀ r : Fin 3 → Fin 4,
  (∀ a, Φ a (fun i => ax (r i)) (torAx (torF A p P) r) (cuN (lz i₀) (pullT P (lowA g A p)) r) = 0) ∧ ∀ a b, B a b (fun i => ax (r i)) (torAx (torF A p P) r) (cuN (lz i₀) (pullT P (lowA g A p)) r) = 0

theorem pullT_anti {n : ℕ} (M : Mat n) {R : Cu n} (h1 : ∀ a b c d, R b a c d = -R a b c d) (h2 : ∀ a b c d, R a b d c = -R a b c d) :
    (∀ a b c d, pullT M R b a c d = -pullT M R a b c d) ∧ ∀ a b c d, pullT M R a b d c = -pullT M R a b c d := by
  constructor <;> intro a b c d
  · simp only [pullT, ← sum_neg_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    rw [h1 p q]; ring
  · simp only [pullT, ← sum_neg_distrib]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    rw [h2 p q r s]; ring

/-- **No spin, no torsion, and Einstein's equation.** -/
theorem cartan_empty (i₀ : Fin 4) {Φ : FrameLaw} (fΦ : ∀ a, IsFormT (Φ a)) (tΦ : ∀ M ∈ Lorentz i₀, TurnsF Φ M) {B : PlaneLaw} (fB : ∀ a b, IsFormT (B a b)) (tB : ∀ M ∈ Lorentz i₀, TurnsP B M) (hB : ∀ a b x t y, B b a x t y = -B a b x t y)
    (readsCurvature : ∃ a, ∃ r : Fin 3 → Fin 4, ∃ R ∈ Alg 4, Φ a (fun i => ax (r i)) 0 (cuN (lz i₀) R r) ≠ Φ a (fun i => ax (r i)) 0 0)
    (readsTorsion : ∃ a b r, ∃ T : Tor, (∀ c i j, T c i j = -T c j i) ∧ OnAxes (B a b) T r ≠ 0) :
    ∃ c : ℝ, ∀ (g : MetricField 4) (V : Set (Coord 4)) (_ : IsOpen V) (_ : IsMetricOn g V), (∀ p ∈ V, IsLorentzianAt g p) → ∀ A : Conn 4, (∀ p ∈ V, Keeps g A p) → (∀ p ∈ V, ∀ i, DiffM (A i) p) →
      (NoSource i₀ Φ B g A V ↔ (∀ p ∈ V, ∀ i, A i p = gammaM g i p) ∧ IsEinstein g c V) := by
  let Φ1 : FluxN 3 := fun a x y => Φ a x 0 y
  have f1 : IsFormN Φ1 := fun a e Ω h1 h2 => by
    obtain ⟨A, hA⟩ := fΦ a e 0 Ω (fun i j => by simp) h1 h2
    refine ⟨A, fun v => ?_⟩
    rw [← hA, show pullY (0 : Fin 4 → Fin 4 → Vec4) v = 0 by funext i j; simp [pullY]]
  have t1 : ∀ M ∈ Lorentz i₀, TurnsN Φ1 M := fun M hM a x y h1 h2 => by
    have := tΦ M hM a x 0 y (fun i j => by simp) h1 h2
    rw [show (fun i j : Fin 3 => M *ᵥ (0 : Fin 3 → Fin 3 → Vec4) i j) = 0 by funext i j; simp] at this; exact this
  obtain ⟨c, hc⟩ := natural_empty i₀ (toFlux_form f1) (fun M hM => toFlux_turns (t1 M hM)) (by
    obtain ⟨a, r, R, hR, hne⟩ := readsCurvature
    refine ⟨a, r, ⟨R, hR⟩, ?_⟩
    have z : mat3 0 = 0 := by funext i j; fin_cases i <;> fin_cases j <;> simp [mat3]
    show Φ1 a _ (mat3 (cu (lz i₀) R r)) ≠ Φ1 a _ (mat3 0)
    rw [mat3_cu _ hR, z]; exact hne)
  refine ⟨c, fun g V hV hg hL A hA hd => ?_⟩
  have E := hc g V hV hg hL
  -- the curvature in a frame is a turning
  have sk : ∀ p ∈ V, ∀ (P : Mat 4) (r : Fin 3 → Fin 4), Skew (cuN (lz i₀) (pullT P (lowA g A p)) r) ∧ ∀ i j, (cuN (lz i₀) (pullT P (lowA g A p)) r i j)ᵀ = -cuN (lz i₀) (pullT P (lowA g A p)) r i j := fun p hp P r => by
    obtain ⟨k1, k2⟩ := pullT_anti P (R := lowA g A p) (fun a b c d => lowA_skew hV hg hA hp (hd p hp) a b c d) fun a b c d => lowA_right g A p a b c d
    constructor
    · intro i j; ext b c; simp only [cuN, upN, Matrix.of_apply, Matrix.neg_apply]; rw [k2 b c (r i) (r j)]; ring
    · intro i j; ext b c; simp only [cuN, upN, transpose_apply, Matrix.of_apply, Matrix.neg_apply]; rw [k1 b c]; ring
  have bl : ∀ p ∈ V, ∀ (P : Mat 4) (T : Tor), (∀ c i j, T c i j = -T c j i) → ∀ a b r, B a b (fun i => ax (r i)) (torAx T r) (cuN (lz i₀) (pullT P (lowA g A p)) r) = OnAxes (B a b) T r := fun p hp P T hT a b r => by
    rw [OnAxes, plane_only fB tB a b _ (torAx_skew hT r) (sk p hp P r).1 (sk p hp P r).2, plane_only fB tB a b _ (torAx_skew hT r) (fun i j => by simp) fun i j => by simp]
  have t0 : ∀ r : Fin 3 → Fin 4, torAx 0 r = 0 := fun r => rfl
  have eq : (∀ p ∈ V, ∀ i, A i p = gammaM g i p) → ∀ p (hp : p ∈ V) (P : Mat 4) a (r : Fin 3 → Fin 4), toFlux Φ1 a (fun i => ax (r i)) (cu (lz i₀) (pull P (curv hV hg hp)).1 r) = Φ a (fun i => ax (r i)) 0 (cuN (lz i₀) (pullT P (lowA g A p)) r) := fun h p hp P a r => by
    show Φ1 a _ (mat3 _) = _
    rw [mat3_cu _ (pull P (curv hV hg hp)).2, lowA_gamma hV hg h hp]; rfl
  constructor
  · intro h
    have flat : ∀ p ∈ V, ∀ i, A i p = gammaM g i p := fun p hp => by
      obtain ⟨P, hP, e⟩ := hasSigns_lz (hL p hp) i₀
      refine (tors_zero_iff hg hV hp (hA p hp)).1 ((torF_zero hP).1 (plane_detects fB tB hB readsTorsion (torF_anti A p P) fun a b r => ?_))
      rw [← bl p hp P _ (torF_anti A p P)]; exact (h p hp P hP e r).2 a b
    refine ⟨flat, E.1 fun p hp P hP e a r => ?_⟩
    have := (h p hp P hP e r).1 a
    rw [(torF_zero hP).2 ((tors_zero_iff hg hV hp (hA p hp)).2 (flat p hp)), t0] at this
    rw [eq flat p hp]; exact this
  · rintro ⟨flat, hE⟩ p hp P hP e r
    have z := (torF_zero (A := A) (p := p) hP).2 ((tors_zero_iff hg hV hp (hA p hp)).2 (flat p hp))
    constructor
    · intro a; rw [z, t0, ← eq flat p hp]; exact E.2 hE p hp P hP e a r
    · intro a b
      rw [bl p hp P _ (torF_anti A p P), onAxes_eq fB tB (torF_anti A p P), z]; simp

end RH.TorsionForms
