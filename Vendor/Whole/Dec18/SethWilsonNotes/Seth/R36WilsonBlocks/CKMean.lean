import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.CKGeometry

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter R35.Block.Reflected StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
open YMCentre.Twist.ElectricRP
noncomputable section
namespace R35.Twist
namespace Chunk

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

def mean (f : C(Ω × SUN 2, ℝ)) : C(Ω, ℝ) :=
  ⟨fun u => ∫ r, f (u,r) ∂(sunHaar 2), by
    have hc : Continuous (Function.uncurry (fun (u : Ω) (r : SUN 2) => f (u,r))) := f.continuous
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := sunHaar 2) hc isCompact_univ)⟩

theorem mean_away (f : C(Ω × SUN 2, ℝ)) (P : Finset (Link L))
    (hf : ∀ r, Avoids P (fun u => f (u,r))) : Supports Pᶜ (mean f) := by
  intro u v huv
  exact integral_congr_ae (μ:=sunHaar 2) (ae_of_all _ fun r =>
    hf r u v fun b hb => huv b (Finset.mem_compl.mpr hb))

theorem moment (β : ℝ) (S : Finset (Link L)) (x : Ω) (z : LatticeSite L)
    (t m : ℕ) (f : C(Ω × SUN 2, ℝ)) :
    let Z := fun r => total β S x (obs z t m f r)
    Integrable Z (sunHaar 2) ∧ (∫ r, Z r ∂(sunHaar 2)) = total β S x (mean f) := by
  let g := fun (r : SUN 2) (u : Ω) =>
    (obs z t m f r * mass β : C(Ω, ℝ)) (splice S x u)
  have hs : Continuous (fun u : Ω => splice S x u) :=
    ((exchange_cont S).comp (continuous_const.prodMk continuous_id)).fst
  have hcont : Continuous (Function.uncurry g) :=
    (f.continuous.comp ((hs.comp continuous_snd).prodMk
      (continuous_fst.mul ((prefix_cont z t m).comp (hs.comp continuous_snd))))).mul
        ((mass (L:=L) β).continuous.comp (hs.comp continuous_snd))
  have hi : Integrable (Function.uncurry g) ((sunHaar 2).prod H) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hi.integral_prod_left, ?_⟩
  change (∫ r, ∫ u, g r u ∂H ∂(sunHaar 2)) = _
  rw [integral_integral_swap (f := g) hi]
  refine integral_congr_ae (μ:=H) (ae_of_all _ fun u => ?_)
  let v := splice S x u
  change (∫ r, f (v, r * horizontal v z t m) * mass β v ∂(sunHaar 2)) =
    (mean f) v * mass β v
  rw [integral_mul_const]
  exact congrArg (fun a : ℝ => a * mass β v)
    (integral_mul_right_eq_self (μ:=sunHaar 2) (fun r => f (v,r)) (horizontal v z t m))

/-- Moving the prefix while integrating out the tail multiplies the
observed product on the left. Each plaquette through the tail, including
its contribution to the conditional normalizer, has the same value. -/
theorem residual_rotation (β : ℝ) (z : LatticeSite L) (t l m : ℕ) (hl : l+m ≤ L)
    (f : C(Ω × SUN 2, ℝ)) (hf : ∀ r, Avoids (runLinks z t (l+m)) (fun u => f (u,r)))
    (b r g : SUN 2) (hg : g^l = b⁻¹*r) (u : Ω) :
    let R := runLinks (skipSite z l) t m
    conditionalMean β R (obs z t (l+m) f b) (spread z t g l u) =
      conditionalMean β R (obs z t (l+m) f r) u := by
  intro R
  let v := spread z t g l u
  let W := piece β (nearFaces R)
  have fixed (a : Ω) (e : Link L) (he : e ∉ runLinks z t l) :
      splice R v a e.1 e.2 = splice R u a e.1 e.2 := by
    simp only [splice, Prod.mk.eta, v, spread_off z t g l u e he]
  have hw (a : Ω) : W (splice R v a) = W (splice R u a) :=
    suffix_piece β z t l m hl _ _ fun e he => fixed a e (Finset.mem_compl.mp he)
  have ho (a : Ω) : obs z t (l+m) f b (splice R v a) = obs z t (l+m) f r (splice R u a) := by
    have hid : b * horizontal (splice R v a) z t (l+m) =
        r * horizontal (splice R u a) z t (l+m) := by
      unfold R v
      rw [split_product, split_product z t l m (splice _ u a),
        keep_prefix z t l m hl, keep_prefix z t l m hl, read_suffix, read_suffix,
        spread_product z t g l (by omega), hg]
      group
    simp only [obs, ContinuousMap.coe_mk, hid]
    exact hf _ _ _ fun e he => fixed a e fun h => he (run_in z t (Nat.le_add_right l m) h)
  change refresh R (obs z t (l+m) f b * W) v / refresh R W v =
    refresh R (obs z t (l+m) f r * W) u / refresh R W u
  apply congrArg₂ (fun c d : ℝ => c / d)
  · exact integral_congr_ae (μ:=H) (ae_of_all _ fun a => congrArg₂ (· * ·) (ho a) (hw a))
  · exact integral_congr_ae (μ:=H) (ae_of_all _ hw)

def shiftObs (z : LatticeSite L) (t l : ℕ) (f : C(Ω × SUN 2, ℝ)) (r : SUN 2) :
    C(Ω × SUN 2, ℝ) :=
  ⟨fun p => f (p.1, r * horizontal p.1 z t l * p.2),
    f.continuous.comp (continuous_fst.prodMk
      ((continuous_const.mul ((prefix_cont z t l).comp continuous_fst)).mul continuous_snd))⟩

omit [NeZero L] in
theorem shift_away (z : LatticeSite L) (t l m : ℕ) (hl : l+m ≤ L)
    (f : C(Ω × SUN 2, ℝ)) (hf : ∀ r, Avoids (runLinks z t (l+m)) (fun u => f (u,r)))
    (r w : SUN 2) : Avoids (runLinks (skipSite z l) t m) (fun u => shiftObs z t l f r (u,w)) := by
  intro u v huv
  have he := prefix_eq z t l u v fun _ hi =>
    huv _ (separate z t l m hl _ (edge_in z t hi))
  simp only [shiftObs, ContinuousMap.coe_mk, he]
  exact hf _ _ _ fun e hn => huv e fun h => hn (suffix_in z t l m h)

theorem shift_mean (z : LatticeSite L) (t l : ℕ) (f : C(Ω × SUN 2, ℝ)) (r : SUN 2) :
    mean (shiftObs z t l f r) = mean f := by
  ext u
  exact integral_mul_left_eq_self (μ:=sunHaar 2) (fun a => f (u,a)) (r * horizontal u z t l)

omit [NeZero L] in
theorem shift_product (z : LatticeSite L) (t l m : ℕ) (f : C(Ω × SUN 2, ℝ)) (r : SUN 2) :
    obs (skipSite z l) t m (shiftObs z t l f r) 1 = obs z t (l+m) f r := by
  ext u
  simp only [obs, shiftObs, ContinuousMap.coe_mk, one_mul, split_product z t l m, mul_assoc]

end Chunk
end R35.Twist
