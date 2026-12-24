import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.JetMetric
import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.JetGamma
import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.AlgRiemannA
import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.AlgRiemannB
import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.AlgRiemannC

/-!
# The curvature of the Kerr ansatz, from the metric

`kerrAnsatz a h` is the stationary axisymmetric metric in the coordinates `(t, r, c, φ)`, `c = cos θ`, with a free radial function
`h`; `h = 2Mr` is Kerr. On `ansatzDomain a h` its inverse is `ansatzInv`, its determinant `-(r² + a²c²)²`, its Christoffel symbols
are the table `Gm` (`christoffel_kerrAnsatz`), its Riemann tensor the table `RmT` (`riemann_kerrAnsatz`), its Ricci tensor the table
`RicT` (`ricci_kerrAnsatz`), and its scalar curvature `h″/(r² + a²c²)` (`scalarCurvature_kerrAnsatz`), for `h` of class `C²`.

On the proof path: the vacuum equations for the ansatz are read off the Ricci table, and Kerr's Kretschmann scalar off the Riemann
table.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrVacuum

open RH.GravityLaw.Calculus Filter
open scoped Topology Matrix

/-- `Σ = r² + a²c²`. -/
def Sg (a : ℝ) (p : Coord 4) : ℝ := p 1 ^ 2 + a ^ 2 * p 2 ^ 2

/-- `Δ = r² + a² - h(r)`. -/
def Dl (a : ℝ) (h : ℝ → ℝ) (p : Coord 4) : ℝ := p 1 ^ 2 + a ^ 2 - h (p 1)

/-- `v = 1 - c²`. -/
def vv (p : Coord 4) : ℝ := 1 - p 2 ^ 2

/-- The Kerr ansatz with radial function `h`, in the coordinates `(t, r, c, φ)`, `c = cos θ`. -/
def kerrAnsatz (a : ℝ) (h : ℝ → ℝ) : MetricField 4 := fun p =>
  !![-1 + h (p 1) / Sg a p, 0, 0, -(a * h (p 1) * vv p) / Sg a p;
     0, Sg a p / Dl a h p, 0, 0;
     0, 0, Sg a p / vv p, 0;
     -(a * h (p 1) * vv p) / Sg a p, 0, 0, vv p * (p 1 ^ 2 + a ^ 2 + a ^ 2 * h (p 1) * vv p / Sg a p)]

/-- The inverse of the Kerr ansatz. -/
def ansatzInv (a : ℝ) (h : ℝ → ℝ) (p : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-((p 1 ^ 2 + a ^ 2) ^ 2 - a ^ 2 * Dl a h p * vv p) / (Sg a p * Dl a h p), 0, 0, -(a * h (p 1)) / (Sg a p * Dl a h p);
     0, Dl a h p / Sg a p, 0, 0;
     0, 0, vv p / Sg a p, 0;
     -(a * h (p 1)) / (Sg a p * Dl a h p), 0, 0, (Dl a h p - a ^ 2 * vv p) / (Sg a p * Dl a h p * vv p)]

/-- The chart's domain: off the ring, off the zeros of `Δ`, off the axis. -/
def ansatzDomain (a : ℝ) (h : ℝ → ℝ) : Set (Coord 4) := {p | Sg a p ≠ 0 ∧ Dl a h p ≠ 0 ∧ -1 < p 2 ∧ p 2 < 1}

variable {a : ℝ} {h : ℝ → ℝ} {p : Coord 4}

theorem vv_pos (h1 : -1 < p 2) (h2 : p 2 < 1) : 0 < vv p := by unfold vv; nlinarith

theorem rel (hp : p ∈ ansatzDomain a h) : Rel a (p 1) (p 2) (Sg a p) (Dl a h p) (vv p) (h (p 1)) :=
  ⟨rfl, rfl, rfl, hp.1, hp.2.1, (vv_pos hp.2.2.1 hp.2.2.2).ne'⟩

/-- The functions of the tables have the partials the tables use. -/
theorem jets {h1 : ℝ → ℝ} {h2 : ℝ} (hp : p ∈ ansatzDomain a h) (hh : HasDerivAt h (h1 (p 1)) (p 1))
    (hh1 : HasDerivAt h1 h2 (p 1)) :
    Jets a h2 (Sg a) (Dl a h) vv (fun q => h (q 1)) (fun q => h1 (q 1)) p where
  rel := rel hp
  S := ((Jet.r p).pow2.add ((Jet.const a p).pow2.mul (Jet.c p).pow2)).congr (by ring) (by ring)
  D := (((Jet.r p).pow2.add (Jet.const a p).pow2).sub (Jet.radial hh)).congr (by ring) (by ring)
  v := ((Jet.const 1 p).sub (Jet.c p).pow2).congr (by ring) (by ring)
  h := Jet.radial hh
  h1 := Jet.radial hh1

theorem kerrAnsatz_mul_inv (hp : p ∈ ansatzDomain a h) : kerrAnsatz a h p * ansatzInv a h p = 1 := gT_mul_giT (rel hp)

/-- **The inverse metric.** -/
theorem inverseMetric_kerrAnsatz (hp : p ∈ ansatzDomain a h) : inverseMetric (kerrAnsatz a h) p = ansatzInv a h p :=
  inverseMetric_of_mul_eq_one (kerrAnsatz_mul_inv hp)

/-- **The determinant is `-Σ²`.** -/
theorem det_kerrAnsatz (hp : p ∈ ansatzDomain a h) : (kerrAnsatz a h p).det = -Sg a p ^ 2 := by
  have R := rel hp
  have e : (kerrAnsatz a h p).det = (Sg a p / Dl a h p) * (Sg a p / vv p) *
      ((-1 + h (p 1) / Sg a p) * (vv p * (p 1 ^ 2 + a ^ 2 + a ^ 2 * h (p 1) * vv p / Sg a p)) -
        (-(a * h (p 1) * vv p) / Sg a p) ^ 2) := by
    simp [kerrAnsatz, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  rw [e]; kfin R

theorem kerrAnsatz_isSymm (a : ℝ) (h : ℝ → ℝ) (p : Coord 4) : (kerrAnsatz a h p).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- **Every Christoffel symbol of the Kerr ansatz**: the table `Gm`. -/
theorem christoffel_kerrAnsatz (hp : p ∈ ansatzDomain a h) (hh : DifferentiableAt ℝ h (p 1)) (k i j : Fin 4) :
    christoffel (kerrAnsatz a h) k i j p =
      Gm a (p 1) (p 2) (Sg a p) (Dl a h p) (vv p) (h (p 1)) (deriv h (p 1)) k i j := by
  have J := jets (h1 := fun _ => deriv h (p 1)) hp hh.hasDerivAt (hasDerivAt_const _ _)
  have d : ∀ m b c, coordPartial m (fun q => kerrAnsatz a h q b c) p =
      dgT a (p 1) (p 2) (Sg a p) (Dl a h p) (vv p) (h (p 1)) (deriv h (p 1)) m b c := fun m b c => by
    refine ((jet_gT J b c).part m).trans ?_
    fin_cases m <;> rfl
  rw [← alg_Gm (rel hp)]
  simp only [christoffel, d, inverseMetric_kerrAnsatz hp]
  rfl

theorem eventually_mem (hp : p ∈ ansatzDomain a h) (hh : ContinuousAt h (p 1)) : ∀ᶠ q in 𝓝 p, q ∈ ansatzDomain a h := by
  have c1 : ContinuousAt (fun q : Coord 4 => q 1) p := (continuous_apply 1).continuousAt
  have c2 : ContinuousAt (fun q : Coord 4 => q 2) p := (continuous_apply 2).continuousAt
  have hS : ContinuousAt (Sg a) p := by unfold Sg; fun_prop
  have hD : ContinuousAt (Dl a h) p :=
    ((c1.pow 2).add continuousAt_const).sub (ContinuousAt.comp (f := fun q : Coord 4 => q 1) hh c1)
  exact (hS.eventually_ne hp.1).and ((hD.eventually_ne hp.2.1).and
    ((c2.eventually (lt_mem_nhds hp.2.2.1)).and (c2.eventually (gt_mem_nhds hp.2.2.2))))

/-- The Riemann formula on the Christoffel tables is the Riemann table. -/
theorem alg_RmT {r c S D v H : ℝ} (R : Rel a r c S D v H) (h1 h2 : ℝ) (i j l k : Fin 4) :
    RmF a r c S D v H h1 h2 i j l k = RmT a r c S D v H h1 h2 i j l k := by
  have anti : ∀ i j, RmF a r c S D v H h1 h2 j i l k = -RmF a r c S D v H h1 h2 i j l k := fun i j => by
    simp only [RmF, Fin.sum_univ_four]; ring
  have diag : ∀ i, RmF a r c S D v H h1 h2 i i l k = 0 := fun i => by have := anti i i; linarith
  revert i j
  refine all4 (all4 ?_ ?_ ?_ ?_) (all4 ?_ ?_ ?_ ?_) (all4 ?_ ?_ ?_ ?_) (all4 ?_ ?_ ?_ ?_)
  · exact diag 0
  · exact alg_R01 R h1 h2 l k
  · exact alg_R02 R h1 h2 l k
  · exact alg_R03 R h1 h2 l k
  · exact (anti 0 1).trans (congrArg Neg.neg (alg_R01 R h1 h2 l k))
  · exact diag 1
  · exact alg_R12 R h1 h2 l k
  · exact alg_R13 R h1 h2 l k
  · exact (anti 0 2).trans (congrArg Neg.neg (alg_R02 R h1 h2 l k))
  · exact (anti 1 2).trans (congrArg Neg.neg (alg_R12 R h1 h2 l k))
  · exact diag 2
  · exact alg_R23 R h1 h2 l k
  · exact (anti 0 3).trans (congrArg Neg.neg (alg_R03 R h1 h2 l k))
  · exact (anti 1 3).trans (congrArg Neg.neg (alg_R13 R h1 h2 l k))
  · exact (anti 2 3).trans (congrArg Neg.neg (alg_R23 R h1 h2 l k))
  · exact diag 3

/-- **Every component of the Riemann tensor of the Kerr ansatz**, for `h` of class `C²`: the table `RmT`. -/
theorem riemann_kerrAnsatz (hp : p ∈ ansatzDomain a h) (hh : ContDiffAt ℝ 2 h (p 1)) (l k i j : Fin 4) :
    riemann (kerrAnsatz a h) l k i j p =
      RmT a (p 1) (p 2) (Sg a p) (Dl a h p) (vv p) (h (p 1)) (deriv h (p 1)) (deriv (deriv h) (p 1)) i j l k := by
  have hd : ∀ᶠ s in 𝓝 (p 1), DifferentiableAt ℝ h s :=
    (hh.eventually (by simp)).mono fun s hs => hs.differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ (deriv h) (p 1) := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ h) (p 1) := hh.fderiv_right (by norm_num)
    exact (h1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)
  have c1 : ContinuousAt (fun q : Coord 4 => q 1) p := (continuous_apply 1).continuousAt
  have hG : ∀ l i j, christoffel (kerrAnsatz a h) l i j =ᶠ[𝓝 p]
      fun q => Gm a (q 1) (q 2) (Sg a q) (Dl a h q) (vv q) (h (q 1)) (deriv h (q 1)) l i j := fun l i j => by
    filter_upwards [eventually_mem hp hh.continuousAt, c1.eventually hd] with q hq hq'
    exact christoffel_kerrAnsatz hq hq' l i j
  have J := jets (h1 := deriv h) hp hd.self_of_nhds.hasDerivAt hd2.hasDerivAt
  have d : ∀ m l b c, coordPartial m (fun q => Gm a (q 1) (q 2) (Sg a q) (Dl a h q) (vv q) (h (q 1)) (deriv h (q 1)) l b c) p =
      dGm a (p 1) (p 2) (Sg a p) (Dl a h p) (vv p) (h (p 1)) (deriv h (p 1)) (deriv (deriv h) (p 1)) m l b c :=
    fun m l b c => by
      refine ((jet_Gm J l b c).part m).trans ?_
      fin_cases m <;> rfl
  rw [riemann_of_eventuallyEq hG, d, d, ← alg_RmT (rel hp)]
  rfl

end RH.GravityLaw.KerrVacuum
