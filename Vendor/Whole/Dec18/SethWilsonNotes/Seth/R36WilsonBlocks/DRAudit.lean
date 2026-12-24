import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.DRScale

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Filter R35.Twist R35.Block R35.Cut R35.Spokes StatementsV3 YMIRBasin.ConcreteLink
open scoped Topology

#print axioms Real.one_sub_sq_div_two_le_cos
#print axioms Real.add_one_le_exp
#print axioms Matrix.conjTranspose_smul
#print axioms MeasureTheory.integral_integral_swap
#print axioms MeasureTheory.integral_mul_right_eq_self
#print axioms YMCentre.Toy2D.exists_conj_cartan
#print axioms R35.Twist.Mix.left
#print axioms R35.Twist.Mix.right
#print axioms R35.Twist.Mix.inv
#print axioms R35.Twist.Mix.trace
#print axioms R35.Twist.shear_cont
#print axioms R35.Twist.shear_refresh
#print axioms R35.Twist.segment_haar
#print axioms R35.Twist.balanced_roots
#print axioms R35.Twist.spread_mass
#print axioms R35.Twist.edge_in
#print axioms R35.Twist.edge_inj
#print axioms R35.Twist.run_card
#print axioms R35.Twist.run_in
#print axioms R35.Twist.run_free
#print axioms R35.Twist.prefix_eq
#print axioms R35.Twist.prefix_cont
#print axioms R35.Twist.along_away
#print axioms R35.Twist.spread_off
#print axioms R35.Twist.spread_on
#print axioms R35.Twist.spread_product
#print axioms R35.Twist.spread_mix
#print axioms R35.Twist.spread_refresh
#print axioms R35.Twist.spread_one
#print axioms R35.Twist.spread_average
#print axioms R35.Twist.transport_average
#print axioms R35.Twist.run_signed
#print axioms R35.Twist.backPath_fixed
#print axioms R35.Twist.rectangle_signed
#print axioms R35.Twist.price_eventually
#print axioms R35.Twist.physical_rectangles
#print axioms R35.Twist.rectangle_exclusion

example (u : SUN 2) (m : ℕ) (hm : 4 ≤ m) :
    ∃ (p a : ℝ) (g h : SUN 2), 0 ≤ p ∧ p ≤ 1 ∧ a ≤ 1 ∧
      1 - a ≤ 2 * Real.pi ^ 2 / (m:ℝ)^2 ∧
      p • g.val + (1-p) • h.val = a • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      g^m = u ∧ h^m = u := balanced_roots u m hm

example {L : ℕ} [NeZero L] (β : ℝ) (S : Finset (Link L)) (x : LatticeConfig 2 L)
    (z : LatticeSite L) (t m : ℕ) (hm : 4 ≤ m) (hl : m ≤ L) (hs : runLinks z t m ⊆ S)
    (R : C(LatticeConfig 2 L, SUN 2))
    (hr : ∀ u v : LatticeConfig 2 L, (∀ b : Link L, b ∉ runLinks z t m →
       u b.1 b.2 = v b.1 b.2) → R u = R v)
    (f : C(SUN 2, ℝ)) (Y : C(LatticeConfig 2 L, ℝ)) (hy : Supports (runLinks z t m)ᶜ Y)
    (hz : conditionalMean β S Y x = 0)
    (c : ℝ) (hc : 0 < c) (hb : 32 * Real.pi^2 * |β| / m ≤ c^2) :
    let E := fun F => conditionalMean β S F x
    let X := f.comp (transport z t m R)
    2 * E (X*Y) ≤ c * (E (X*X) + E (Y*Y)) :=
  sub_nonpos.mp (run_signed β S x z t m hm hl hs R hr f Y hy hz c hc hb)

example (β : ℕ → ℝ) (h : ℕ → ℕ)
    (hh : ∀ᶠ k in atTop, 4 ≤ h k)
    (hr : Tendsto (fun k => |β k| / (h k:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∀ n : ℕ, ∀ [NeZero (n*h k)] (i j : Fin n)
      (x : LatticeConfig 2 (n*h k)) (z : LatticeSite (n*h k)) (t m d : ℕ),
      Hits (h k) j (z 0 + (t : ZMod (n*h k))) → h k ≤ m → m ≤ n*h k →
      0 < d → d < n*h k → ∀ (f : C(SUN 2, ℝ)) (Y : C(LatticeConfig 2 (n*h k), ℝ)),
      let A := mask (h:=h k) 0 i
      let B := mask (h:=h k) 0 j
      let E := fun F => conditionalMean (β k) (A ∪ B) F (onCollar (A ∪ B) x)
      let X := f.comp (rectangle z t m d)
      Supports (spatialRim 0 B A) Y → E Y = 0 →
      2 * E (X*Y) ≤ 15/34 * (E (X*X) + E (Y*Y)) := by
  filter_upwards [physical_rectangles β h hh hr (15/34) (by norm_num)] with k hk
  intro n _ i j x z t m d ht hm hl hd hd' f Y A B E X hy hz
  exact sub_nonpos.mp (hk n i j (onCollar (A ∪ B) x) z t m d ht hm hl hd hd' f Y hy hz)
