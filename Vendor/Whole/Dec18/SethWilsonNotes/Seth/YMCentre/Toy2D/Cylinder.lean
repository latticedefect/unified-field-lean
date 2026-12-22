import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.HaarJunction

/-!
# The 2D `SU(2)` Wilson cylinder (`YMCentre/Toy2D/Cylinder.lean`)

[AUTHOR: Claude (CLAUDE-T10-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T10-A-B2 (compiled in scratch; see `logs/`). See `DESIGN.md` §1.2, gate K3.

Lattice: space `Fin L` with PERIODIC neighbour `x + 1` (`[NeZero L]`, so `L ≥ 1`), time slices
`0, …, n` with OPEN (free) temporal boundary. Links: spatial `s_{x,t}` (slice `t`), temporal
`u_{x,t}` (from `(x,t)` to `(x,t+1)`). Configuration of extent `n`, recursively:
`CylConfig L 0 = Slice L`, `CylConfig L (n+1) = CylConfig L n × Row L`, `Row L = (u_{·,n}, s_{·,n+1})`.
Measure: product of `sunHaar 2` over every link (`cylHaar`). Weight: the product over every plaquette
`p = s_{x,t} u_{x+1,t} s_{x,t+1}⁻¹ u_{x,t}⁻¹` of `plaqWeight β p = e^{β} e^{-β(1-½Re tr p)}`, i.e.
`e^{-S_W}` times the constant `e^{β · #plaquettes}` (cancels in `cylCorr`).
Observables: class functions of the spatial holonomy `holonomy s = s 0 ⋯ s (L-1)` of a slice; these
are all gauge-invariant functions of one slice.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Toy2D

open StatementsV3 MeasureTheory

/-- Bounded continuous functions on a compact space are integrable for a finite measure. -/
theorem integrable_of_continuous_of_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image hf).isBounded.exists_norm_le
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x => hC _ ⟨x, Set.mem_univ _, rfl⟩)

/-- Holonomy `s 0 * s 1 * ⋯ * s (m-1)` of a row of links. -/
def holonomy {m : ℕ} (s : Fin m → SUN 2) : SUN 2 := (List.ofFn s).prod

theorem holonomy_succ {m : ℕ} (s : Fin (m + 1) → SUN 2) :
    holonomy s = s 0 * holonomy (fun i => s i.succ) := by
  simp [holonomy, List.ofFn_succ]

theorem continuous_holonomy : ∀ m : ℕ, Continuous (holonomy : (Fin m → SUN 2) → SUN 2)
  | 0 => by
    have : (holonomy : (Fin 0 → SUN 2) → SUN 2) = fun _ => 1 := by funext s; simp [holonomy]
    rw [this]; exact continuous_const
  | m + 1 => by
    have : (holonomy : (Fin (m + 1) → SUN 2) → SUN 2) =
        fun s => s 0 * holonomy (fun i => s i.succ) := funext holonomy_succ
    rw [this]
    exact (continuous_apply 0).mul ((continuous_holonomy m).comp
      (continuous_pi fun i => continuous_apply i.succ))

variable (L : ℕ)

/-- Spatial links of one time slice. -/
abbrev Slice := Fin L → SUN 2

/-- One time row: temporal links `u` and the next slice's spatial links `s'`. -/
abbrev Row := Slice L × Slice L

def sliceHaar : Measure (Slice L) := Measure.pi fun _ => sunHaar 2

instance : IsProbabilityMeasure (sliceHaar L) := by unfold sliceHaar; infer_instance

def rowHaar : Measure (Row L) := (sliceHaar L).prod (sliceHaar L)

instance : IsProbabilityMeasure (rowHaar L) := by unfold rowHaar; infer_instance

/-- Configurations of the cylinder of time extent `n`. -/
def CylConfig : ℕ → Type
  | 0 => Slice L
  | n + 1 => CylConfig n × Row L

instance instTopCyl : (n : ℕ) → TopologicalSpace (CylConfig L n)
  | 0 => inferInstanceAs (TopologicalSpace (Slice L))
  | n + 1 => @instTopologicalSpaceProd _ _ (instTopCyl n) (inferInstanceAs (TopologicalSpace (Row L)))

instance instMeasCyl : (n : ℕ) → MeasurableSpace (CylConfig L n)
  | 0 => inferInstanceAs (MeasurableSpace (Slice L))
  | n + 1 => @Prod.instMeasurableSpace _ _ (instMeasCyl n) (inferInstanceAs (MeasurableSpace (Row L)))

instance instCompactCyl : (n : ℕ) → CompactSpace (CylConfig L n)
  | 0 => inferInstanceAs (CompactSpace (Slice L))
  | n + 1 => by
    have := instCompactCyl n
    exact inferInstanceAs (CompactSpace (CylConfig L n × Row L))

instance instSecondCountableCyl : (n : ℕ) → SecondCountableTopology (CylConfig L n)
  | 0 => inferInstanceAs (SecondCountableTopology (Slice L))
  | n + 1 => by
    have := instSecondCountableCyl n
    exact inferInstanceAs (SecondCountableTopology (CylConfig L n × Row L))

instance instBorelCyl : (n : ℕ) → BorelSpace (CylConfig L n)
  | 0 => inferInstanceAs (BorelSpace (Slice L))
  | n + 1 => by
    have := instBorelCyl n
    have := instSecondCountableCyl L n
    exact inferInstanceAs (BorelSpace (CylConfig L n × Row L))

/-- Product Haar measure on all links of the cylinder. -/
def cylHaar : (n : ℕ) → Measure (CylConfig L n)
  | 0 => sliceHaar L
  | n + 1 => (cylHaar n).prod (rowHaar L)

instance instProbCyl : (n : ℕ) → IsProbabilityMeasure (cylHaar L n)
  | 0 => inferInstanceAs (IsProbabilityMeasure (sliceHaar L))
  | n + 1 => by
    have := instProbCyl n
    exact inferInstanceAs (IsProbabilityMeasure ((cylHaar L n).prod (rowHaar L)))

/-- A configuration of extent `n + 1` is one of extent `n` together with the top row. -/
def cylSplit {n : ℕ} (c : CylConfig L (n + 1)) : CylConfig L n × Row L := c

@[simp] theorem cylSplit_prod {n : ℕ} (p : CylConfig L n × Row L) : cylSplit L (n := n) p = p := rfl

/-- Top slice. -/
def top : (n : ℕ) → CylConfig L n → Slice L
  | 0, c => c
  | _ + 1, c => (cylSplit L c).2.2

/-- Spatial slice at time `t` (`t ≤ n`; clamped to the top otherwise). -/
def sliceAt : (n : ℕ) → CylConfig L n → ℕ → Slice L
  | 0, c, _ => c
  | n + 1, c, t => if t ≤ n then sliceAt n (cylSplit L c).1 t else (cylSplit L c).2.2

theorem sliceAt_self : ∀ (n : ℕ) (c : CylConfig L n), sliceAt L n c n = top L n c
  | 0, _ => rfl
  | n + 1, c => by simp [sliceAt, top]

theorem continuous_top : ∀ n : ℕ, Continuous (top L n)
  | 0 => continuous_id
  | n + 1 => show Continuous fun c : CylConfig L n × Row L => c.2.2 from
      continuous_snd.comp continuous_snd

theorem continuous_sliceAt (t : ℕ) : ∀ n : ℕ, Continuous fun c => sliceAt L n c t
  | 0 => continuous_id
  | n + 1 => by
    by_cases ht : t ≤ n
    · simp only [sliceAt, if_pos ht]
      exact (continuous_sliceAt t n).comp
        (show Continuous fun c : CylConfig L n × Row L => c.1 from continuous_fst)
    · simp only [sliceAt, if_neg ht]
      exact show Continuous fun c : CylConfig L n × Row L => c.2.2 from
        continuous_snd.comp continuous_snd

variable [NeZero L]

/-- Plaquette `s_x u_{x+1} s'_x⁻¹ u_x⁻¹` between bottom slice `s` and row `r = (u, s')`. -/
def plaq (s : Slice L) (r : Row L) (x : Fin L) : SUN 2 :=
  s x * r.1 (x + 1) * (r.2 x)⁻¹ * (r.1 x)⁻¹

/-- Wilson weight of one row of plaquettes. -/
def rowWeight (β : ℝ) (s : Slice L) (r : Row L) : ℝ := ∏ x, plaqWeight β (plaq L s r x)

theorem continuous_rowWeight (β : ℝ) :
    Continuous fun p : Slice L × Row L => rowWeight L β p.1 p.2 := by
  unfold rowWeight plaq
  refine continuous_finsetProd _ fun x _ => (continuous_plaqWeight β).comp ?_
  exact ((((continuous_apply x).comp continuous_fst).mul
    ((continuous_apply (x + 1)).comp (continuous_fst.comp continuous_snd))).mul
    ((continuous_apply x).comp (continuous_snd.comp continuous_snd)).inv).mul
    ((continuous_apply x).comp (continuous_fst.comp continuous_snd)).inv

/-- Boltzmann weight `∏_{plaquettes} plaqWeight` of a cylinder configuration. -/
def boltz (β : ℝ) : (n : ℕ) → CylConfig L n → ℝ
  | 0, _ => 1
  | n + 1, c => boltz β n (cylSplit L c).1 * rowWeight L β (top L n (cylSplit L c).1) (cylSplit L c).2

theorem boltz_succ (β : ℝ) (n : ℕ) (c : CylConfig L (n + 1)) : boltz L β (n + 1) c =
    boltz L β n (cylSplit L c).1 * rowWeight L β (top L n (cylSplit L c).1) (cylSplit L c).2 := by
  rw [boltz]

omit [NeZero L] in
theorem continuous_cylSplit (n : ℕ) : Continuous (cylSplit L (n := n)) := continuous_id

theorem continuous_boltz (β : ℝ) : ∀ n : ℕ, Continuous (boltz L β n)
  | 0 => continuous_const
  | n + 1 => by
    rw [show boltz L β (n + 1) = _ from funext (boltz_succ L β n)]
    have hs := continuous_cylSplit L n
    have hp : Continuous fun c : CylConfig L (n + 1) => (top L n (cylSplit L c).1, (cylSplit L c).2) :=
      ((continuous_top L n).comp (continuous_fst.comp hs)).prodMk (continuous_snd.comp hs)
    -- no expected type here: elaborating `.comp` against it makes `?g (?f x)` unification unfold
    -- `rowWeight` (whnf timeout)
    have hr := (continuous_rowWeight L β).comp hp
    have hb : Continuous fun c : CylConfig L (n + 1) => boltz L β n (cylSplit L c).1 :=
      (continuous_boltz β n).comp (continuous_fst.comp hs)
    exact hb.mul hr

/-- Unnormalized correlator of `f` on slice `0` and `g` on slice `t`. -/
def cylNum (β : ℝ) (n t : ℕ) (f g : SUN 2 → ℝ) : ℝ :=
  ∫ c, f (holonomy (sliceAt L n c 0)) * g (holonomy (sliceAt L n c t)) * boltz L β n c
    ∂(cylHaar L n)

/-- Cylinder partition function (modulo `e^{β · #plaquettes}`). -/
def cylZ (β : ℝ) (n : ℕ) : ℝ := ∫ c, boltz L β n c ∂(cylHaar L n)

/-- Wilson expectation `⟨f(W_0) g(W_t)⟩` on the cylinder of extent `n`. -/
def cylCorr (β : ℝ) (n : ℕ) (f g : SUN 2 → ℝ) (t : ℕ) : ℝ := cylNum L β n t f g / cylZ L β n

/-- Centre-even character polynomial `Σ_j a_j χ_{2j}`. -/
def charPoly (a : ℕ →₀ ℝ) (U : SUN 2) : ℝ := a.sum fun j c => c * chiK (2 * j) U

/-- Connected RP Gram value `⟨ψ(W_0) ψ(W_t)⟩ − ⟨ψ⟩²` of `ψ = charPoly a` (`Θψ = ψ`: real characters). -/
def cylConnGram (β : ℝ) (n : ℕ) (a : ℕ →₀ ℝ) (t : ℕ) : ℝ :=
  cylCorr L β n (charPoly a) (charPoly a) t - cylCorr L β n (charPoly a) (fun _ => 1) 0 ^ 2

theorem continuous_charPoly (a : ℕ →₀ ℝ) : Continuous (charPoly a) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_chiK (2 * j))

end YMCentre.Toy2D
