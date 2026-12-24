import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RSToggle
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.EXField

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
open YMCentre.Compactified (halfReTr)
noncomputable section
namespace R35.Twist

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

def anchor (t : ZMod L) (p : ZMod L × ZMod L) : LatticeSite L :=
  ![t, 0, p.1, p.2]

def wire (t : ZMod L) (p : ZMod L × ZMod L) : C(Ω, ℝ) :=
  ⟨fun U => halfReTr (loop U (anchor t p) 0), by
    have hx (i : ℕ) : Continuous (fun U : Ω => horizontal U (anchor t p) 0 i) := by
      induction i with
      | zero => exact continuous_const
      | succ i ih => exact ih.mul ((continuous_apply _).comp (continuous_apply _))
    exact YMCentre.Toy2D.continuous_halfReTr.comp (hx L)⟩

private theorem wire_neg (x : SUN 2) : halfReTr (negI*x) = -halfReTr x := by
  unfold halfReTr
  rw [coe_mul_SUN]
  change (Matrix.trace ((-1 : Matrix (Fin 2) (Fin 2) ℂ) * x.val)).re / 2 = _
  rw [neg_one_mul, Matrix.trace_neg, Complex.neg_re, neg_div]

theorem wire_toggle (t : ZMod L) (p q : ZMod L × ZMod L) (u : Ω) :
    wire t q (toggle (anchor t p, 1) u) = if q = p then -(wire t q u) else wire t q u := by
  have he : anchor t q = anchor t p ↔ q = p :=
    ⟨fun h => Prod.ext (congrFun h 2) (congrFun h 3), congrArg (anchor t)⟩
  have hx (i : ℕ) (hi : 0 < i) (hl : i ≤ L) :
      horizontal (toggle (anchor t p, 1) u) (anchor t q) 0 i =
        if q = p then negI * horizontal u (anchor t q) 0 i else
          horizontal u (anchor t q) 0 i := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases h0 : i = 0
      · subst i
        simp [horizontal, pt, toggle, he]
      have hn : pt (anchor t q) 0 i ≠ anchor t p := by
        intro h
        have hs := space_pt (v := anchor t q) rfl 0 (show i < L by omega)
        rw [h, show anchor t p 1 = 0 from rfl, ZMod.val_zero] at hs
        exact h0 hs.symm
      rw [horizontal, horizontal, ih (by omega) (by omega)]
      have hn' : (pt (anchor t q) 0 i, (1 : Fin 4)) ≠ (anchor t p, 1) :=
        fun h => hn (congrArg Prod.fst h)
      rw [toggle, if_neg hn']
      by_cases hp : q = p
      · simp only [if_pos hp, mul_assoc]
      · simp only [if_neg hp]
  change halfReTr (horizontal _ (anchor t q) 0 L) =
    if q = p then -halfReTr (horizontal u (anchor t q) 0 L) else
      halfReTr (horizontal u (anchor t q) 0 L)
  rw [hx L (NeZero.pos L) le_rfl]
  by_cases hp : q = p
  · simp only [if_pos hp, wire_neg]
  · simp only [if_neg hp]

omit [NeZero L] in
theorem wire_support (t : ZMod L) (p : ZMod L × ZMod L) (S : Finset (Link L))
    (hs : ∀ v : LatticeSite L, v 0 = t → (v, (1 : Fin 4)) ∈ S) :
    Supports S (wire t p) := by
  intro U V he
  have hx (i : ℕ) : horizontal U (anchor t p) 0 i = horizontal V (anchor t p) 0 i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hu : U (pt (anchor t p) 0 i) 1 = V (pt (anchor t p) 0 i) 1 :=
        he _ (hs _ (by simp [anchor]))
      rw [horizontal, horizontal, ih, hu]
  exact congrArg halfReTr (hx L)

omit [NeZero L] in
theorem wire_boundary {N : ℕ} (hN : 0 < N) (hn : N < L) (p : ZMod L × ZMod L) :
    wire (-1 : ZMod L) p (boundary N) = 1 ∧
    wire (-1 + (N : ZMod L)) p (boundary N) = -1 := by
  let z := anchor (-1) p
  obtain ⟨hl, hr⟩ := boundary_loops hN hn z rfl rfl
  have ht (s : ℕ) : pt (anchor (-1 + (N : ZMod L)) p) 0 s = pt z N s := by
    have hz : anchor (-1 + (N : ZMod L)) p = z + Pi.single (0 : Fin 4) (N : ZMod L) := by
      funext d
      fin_cases d <;> simp [z, anchor]
    simp [pt, hz]
  have hx (i : ℕ) : horizontal (boundary N) (anchor (-1 + (N : ZMod L)) p) 0 i =
      horizontal (boundary N) z N i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [horizontal, horizontal, ih, ht]
  have hc (x : SUN 2) : halfReTr x = Real.cos (phase x) := (cos_phase x).symm
  change halfReTr (loop (boundary N) z 0) = 1 ∧
    halfReTr (horizontal (boundary N) (anchor (-1 + (N : ZMod L)) p) 0 L) = -1
  rw [hx L]
  change _ ∧ halfReTr (loop (boundary N) z N) = -1
  rw [hc, hc, hl, hr, Real.cos_zero, Real.cos_pi]
  exact ⟨rfl, rfl⟩

end R35.Twist
