import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.JFRect
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.JFIter

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
open scoped Topology
noncomputable section
namespace R35.Twist

theorem family_signed {n h : ℕ} [NeZero (n*h)] {ι : Type} [Fintype ι]
    (β : ℝ) (i j : Fin n) (x : LatticeConfig 2 (n*h))
    (z : ι → LatticeSite (n*h)) (m d : ι → ℕ)
    (ht : ∀ r, Hits h j (z r 0)) (hm : ∀ r, 4 ≤ m r) (hl : ∀ r, m r ≤ n*h)
    (hd : ∀ r, 0 < d r) (hd' : ∀ r, d r < n*h)
    (hsep : ∀ r s, s ≠ r → z r 2 ≠ z s 2 ∧ z r 2 ≠ z s 2 + (d s : ZMod (n*h)))
    (f : C(ι → SUN 2, ℝ)) (Y : C(LatticeConfig 2 (n*h), ℝ))
    (hy : Supports (spatialRim 0 (mask (h:=h) 0 j) (mask (h:=h) 0 i)) Y)
    (hz : conditionalMean β (mask (h:=h) 0 i ∪ mask (h:=h) 0 j) Y x = 0)
    (c : ℝ) (hc : 0 < c) (hb : (∑ r, spreadPrice β (m r)) ≤ c^2) :
    signedPair β (mask (h:=h) 0 i ∪ mask (h:=h) 0 j) c
      (f.comp (pack (fun r => rectRoute (z r) (m r) (d r)))) Y x ≤ 0 := by
  have hs (r) : runLinks (z r) 0 (m r) ⊆ mask (h:=h) 0 j := by
    intro e he
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    rw [mem_mask]
    change Hits h j (pt (z r) 0 a 0)
    simp only [pt, Pi.add_apply, Pi.single_eq_same, Nat.cast_zero,
      Pi.single_eq_of_ne (by decide : (0:Fin 4) ≠ 1), add_zero]
    exact ht r
  refine joint_signed β (mask (h:=h) 0 i ∪ mask (h:=h) 0 j) x _
    (rect_valid _ z m d hm hl hd hd' (fun r e he => Finset.mem_union_right _ (hs r he)) hsep)
    f Y ?_ hz c hc ?_
  · intro r u v huv
    refine hy u v fun e he => huv e ?_
    intro hw
    exact Finset.mem_compl.mp (rim_out _ _ (Finset.mem_inter.mp
      (Finset.mem_filter.mp he).1).1) (hs r hw)
  · change 1 - Real.exp (-(∑ r, spreadPrice β (m r))) ≤ c^2
    linarith only [hb, Real.add_one_le_exp (-(∑ r, spreadPrice β (m r)))]

private theorem family_price {ι : Type} [Fintype ι] (β : ℝ) (h K : ℕ) (m : ι → ℕ)
    (hh : 4 ≤ h) (hK : Fintype.card ι ≤ K) (hm : ∀ r, h ≤ m r) :
    (∑ r, spreadPrice β (m r)) ≤ 32*Real.pi^2 * ((K:ℝ) * (|β| / (h:ℝ))) := by
  have hp : (0:ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hle (r : ι) : spreadPrice β (m r) ≤ spreadPrice β h :=
    div_le_div_of_nonneg_left (by positivity) hp (by exact_mod_cast hm r)
  calc
    _ ≤ ∑ _r : ι, spreadPrice β h := Finset.sum_le_sum (fun r _ => hle r)
    _ = (Fintype.card ι : ℝ) * spreadPrice β h := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (K:ℝ) * spreadPrice β h := mul_le_mul_of_nonneg_right (by exact_mod_cast hK)
      (by unfold spreadPrice; positivity)
    _ = _ := by unfold spreadPrice; ring

/-- The number of measured rectangles can grow with the cutoff. The
bound is uniform in the exterior, the volume and the joint observable. -/
theorem physical_family (β : ℕ → ℝ) (h K : ℕ → ℕ)
    (hh : ∀ᶠ k in atTop, 4 ≤ h k)
    (hr : Tendsto (fun k => (K k:ℝ) * (|β k| / (h k:ℝ))) atTop (𝓝 0))
    (c : ℝ) (hc : 0 < c) :
    ∀ᶠ k in atTop, ∀ n : ℕ, ∀ [NeZero (n*h k)] (i j : Fin n)
      (x : LatticeConfig 2 (n*h k)) (ι : Type) [Fintype ι]
      (z : ι → LatticeSite (n*h k)) (m d : ι → ℕ),
      Fintype.card ι ≤ K k → (∀ r, Hits (h k) j (z r 0)) →
      (∀ r, h k ≤ m r) → (∀ r, m r ≤ n*h k) →
      (∀ r, 0 < d r) → (∀ r, d r < n*h k) →
      (∀ r s, s ≠ r → z r 2 ≠ z s 2 ∧ z r 2 ≠ z s 2 + (d s : ZMod (n*h k))) →
      ∀ (f : C(ι → SUN 2, ℝ)) (Y : C(LatticeConfig 2 (n*h k), ℝ)),
      let A := mask (h:=h k) 0 i
      let B := mask (h:=h k) 0 j
      Supports (spatialRim 0 B A) Y → conditionalMean (β k) (A ∪ B) Y x = 0 →
      signedPair (β k) (A ∪ B) c
        (f.comp (pack (fun r => rectRoute (z r) (m r) (d r)))) Y x ≤ 0 := by
  have hp : Tendsto (fun k => 32*Real.pi^2 * ((K k:ℝ) * (|β k| / (h k:ℝ))))
      atTop (𝓝 0) := by simpa only [mul_zero] using hr.const_mul (32*Real.pi^2)
  filter_upwards [hh, hp.eventually (gt_mem_nhds (by positivity : (0:ℝ) < c^2))] with k hk hb
  intro n _ i j x ι _ z m d hK ht hm hl hd hd' hsep f Y A B hy hz
  exact family_signed (β k) i j x z m d ht (fun r => hk.trans (hm r)) hl hd hd' hsep
    f Y hy hz c hc ((family_price (β k) (h k) (K k) m hk hK hm).trans hb.le)

/-- A violating pair stays separated in conditional mean square from
every continuous joint function of an admissible rectangle family. -/
theorem family_exclusion (β : ℕ → ℝ) (h K : ℕ → ℕ)
    (hh : ∀ᶠ k in atTop, 4 ≤ h k)
    (hr : Tendsto (fun k => (K k:ℝ) * (|β k| / (h k:ℝ))) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∀ n : ℕ, ∀ [NeZero (n*h k)] (i j : Fin n) (x : LatticeConfig 2 (n*h k))
      (X Y : C(LatticeConfig 2 (n*h k), ℝ)),
      let A := mask (h:=h k) 0 i
      let B := mask (h:=h k) 0 j
      let E := fun F => conditionalMean (β k) (A ∪ B) F x
      Supports (spatialRim 0 B A) Y → E Y = 0 →
      15/34 * (E (X*X) + E (Y*Y)) < 2 * E (X*Y) →
      ∀ (ι : Type) [Fintype ι] (z : ι → LatticeSite (n*h k)) (m d : ι → ℕ),
      Fintype.card ι ≤ K k → (∀ r, Hits (h k) j (z r 0)) →
      (∀ r, h k ≤ m r) → (∀ r, m r ≤ n*h k) →
      (∀ r, 0 < d r) → (∀ r, d r < n*h k) →
      (∀ r s, s ≠ r → z r 2 ≠ z s 2 ∧ z r 2 ≠ z s 2 + (d s : ZMod (n*h k))) →
      ∀ f : C(ι → SUN 2, ℝ),
      let W := f.comp (pack (fun r => rectRoute (z r) (m r) (d r)))
      E (X*X) < 6 * E ((X-W)*(X-W)) := by
  filter_upwards [physical_family β h K hh hr (1/100) (by norm_num)] with k hk
  intro n _ i j x X Y A B E hy hz hbad ι _ z m d hK ht hm hl hd hd' hsep f W
  have hw := hk n i j x ι z m d hK ht hm hl hd hd' hsep f Y hy hz
  have ha : total (β k) (A ∪ B) x (X*X) <
      6 * total (β k) (A ∪ B) x ((X-W)*(X-W)) :=
    lt_of_not_ge fun he => (sub_pos.mpr hbad).not_ge (sign_stable (β k) x (A ∪ B) X Y W hw he)
  rw [total_eq, total_eq, ← mul_assoc] at ha
  exact lt_of_mul_lt_mul_right ha (pinned_mass_pos _ _ _).le


def edgeAverage (f : C(SUN 2 × SUN 2, ℝ)) : C(SUN 2, ℝ) :=
  ⟨fun q => ∫ r, f (r, r*q) ∂(sunHaar 2), by
    have hc : Continuous (Function.uncurry (fun q r : SUN 2 => f (r, r*q))) :=
      f.continuous.comp (continuous_snd.prodMk (continuous_snd.mul continuous_fst))
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := sunHaar 2) hc isCompact_univ)⟩

def Simultaneous (f : C(SUN 2 × SUN 2, ℝ)) : Prop :=
  ∀ b r s : SUN 2, f (b*r*b⁻¹,b*s*b⁻¹) = f (r,s)

theorem edgeAverage_conj (f : C(SUN 2 × SUN 2, ℝ)) (hf : Simultaneous f) (b q : SUN 2) :
    edgeAverage f (b*q*b⁻¹) = edgeAverage f q := by
  let F := fun r : SUN 2 => f (r, r*(b*q*b⁻¹))
  calc
    _ = ∫ r, F (r*b⁻¹) ∂(sunHaar 2) :=
      (integral_mul_right_eq_self (μ := sunHaar 2) F b⁻¹).symm
    _ = ∫ r, F (b*r*b⁻¹) ∂(sunHaar 2) :=
      (integral_mul_left_eq_self (μ := sunHaar 2) (fun r => F (r*b⁻¹)) b).symm
    _ = edgeAverage f q := by
      change (∫ r, F (b*r*b⁻¹) ∂(sunHaar 2)) = ∫ r, f (r,r*q) ∂(sunHaar 2)
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      dsimp only [F]
      rw [show b*r*b⁻¹*(b*q*b⁻¹) = b*(r*q)*b⁻¹ by group, hf b r (r*q)]

theorem edgeAverage_unit (f : C(SUN 2 × SUN 2, ℝ)) (q : SUN 2) :
    (∫ r, f (r (),r ()*q) ∂(rotations Unit)) = edgeAverage f q := by
  have hm : MeasurePreserving (fun r : Unit → SUN 2 => r ()) (rotations Unit) (sunHaar 2) :=
    measurePreserving_eval (μ := fun _ : Unit => sunHaar 2) ()
  have hf : AEStronglyMeasurable (fun r : SUN 2 => f (r,r*q))
      (Measure.map (fun r => r ()) (rotations Unit)) :=
    (f.continuous.comp (continuous_id.prodMk (continuous_id.mul continuous_const))).aestronglyMeasurable
  change _ = ∫ r, f (r,r*q) ∂(sunHaar 2)
  refine (integral_map hm.measurable.aemeasurable hf).symm.trans ?_
  rw [hm.map_eq]


variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

def nestedPair (z : LatticeSite L) (m : ℕ) (f : C(SUN 2 × SUN 2, ℝ)) : C(Ω, ℝ) :=
  ⟨fun u => f (rectangle z 0 m 1 u, rectangle z 0 (m+1) 1 u),
   f.continuous.comp ((rectangle z 0 m 1).continuous.prodMk
     (rectangle z 0 (m+1) 1).continuous)⟩

def endFace (z : LatticeSite L) (m : ℕ) (g : C(SUN 2, ℝ)) : C(Ω, ℝ) :=
  ⟨fun u => g (plaquetteHolonomy u (pt z 0 m) 1 2),
    g.continuous.comp (plaquetteHolonomy_continuous _ _ _)⟩

def quotientLift (g : C(SUN 2, ℝ)) : C(SUN 2 × SUN 2, ℝ) :=
  ⟨fun p => g (p.1⁻¹ * p.2), g.continuous.comp (continuous_fst.inv.mul continuous_snd)⟩

omit [NeZero L] in
/-- Every continuous plaquette class function occurs exactly in this family. -/
theorem nested_lift (z : LatticeSite L) (m : ℕ) (g : C(SUN 2, ℝ))
    (hg : ∀ b q, g (b*q*b⁻¹) = g q) :
    Simultaneous (quotientLift g) ∧ nestedPair z m (quotientLift g) = endFace z m g := by
  constructor
  · intro b r s
    change g ((b*r*b⁻¹)⁻¹ * (b*s*b⁻¹)) = g (r⁻¹*s)
    rw [show (b*r*b⁻¹)⁻¹ * (b*s*b⁻¹) = b*(r⁻¹*s)*b⁻¹ by group, hg]
  · ext u
    change g ((rectangle z 0 m 1 u)⁻¹ * rectangle z 0 (m+1) 1 u) =
      g (plaquetteHolonomy u (pt z 0 m) 1 2)
    rw [end_plaquette]
    simpa only [inv_inv] using hg (backPath z 0 m 1 u)⁻¹ (plaquetteHolonomy u (pt z 0 m) 1 2)

/-- For nested rectangles sharing the long run, the Haar projection
of a simultaneous class function is exactly a one-plaquette observable. -/
theorem nested_square (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (z : LatticeSite L) (m : ℕ) (hm : 4 ≤ m) (hl : m < L)
    (hs : runLinks z 0 m ⊆ S)
    (f : C(SUN 2 × SUN 2, ℝ)) (hf : Simultaneous f)
    (Y : C(Ω, ℝ)) (hy : Avoids (runLinks z 0 m) Y) (c : ℝ) :
    let X := nestedPair z m f
    let A := endFace z m (edgeAverage f)
    spreadFloor β m * total β S x ((c • A - Y)*(c • A - Y)) ≤
      total β S x ((c • X - Y)*(c • X - Y)) := by
  intro X A
  let a : Unit → Route L := fun _ => rectRoute z m 1
  have ha : Valid S a := rect_valid S (fun _ : Unit => z) (fun _ => m) (fun _ => 1)
    (fun _ => hm) (fun _ => hl.le) (fun _ => by omega) (fun _ => by omega)
    (fun _ => hs) (fun i j h => False.elim (h (Subsingleton.elim j i)))
  let Q : C(Ω, SUN 2) := (rectangle z 0 m 1)⁻¹ * rectangle z 0 (m+1) 1
  let F : C(Ω × (Unit → SUN 2), ℝ) :=
    ⟨fun p => f (p.2 (), p.2 () * Q p.1), by
      have hr : Continuous (fun p : Ω × (Unit → SUN 2) => p.2 ()) :=
        (continuous_apply ()).comp continuous_snd
      exact f.continuous.comp (hr.prodMk (hr.mul (Q.continuous.comp continuous_fst)))⟩
  have hF (i : Unit) (r : Unit → SUN 2) : Avoids (a i).links (fun u => F (u,r)) := by
    intro u v huv
    have hq : Q u = Q v := end_avoids z m hm hl u v huv
    change f (r (), r () * Q u) = f (r (), r () * Q v)
    rw [hq]
  have hav (u : Ω) : (∫ r, F (u,r) ∂(rotations Unit)) = A u := by
    refine (edgeAverage_unit f (Q u)).trans ?_
    change edgeAverage f ((rectangle z 0 m 1 u)⁻¹ * rectangle z 0 (m+1) 1 u) =
      edgeAverage f (plaquetteHolonomy u (pt z 0 m) 1 2)
    rw [end_plaquette]
    simpa only [inv_inv] using edgeAverage_conj f hf (backPath z 0 m 1 u)⁻¹
      (plaquetteHolonomy u (pt z 0 m) 1 2)
  have hid : rotated (pack a) F 1 = X := by
    ext u
    change F (u, 1 * pack a u) = X u
    rw [one_mul]
    change f (rectangle z 0 m 1 u,
      rectangle z 0 m 1 u * ((rectangle z 0 m 1 u)⁻¹ * rectangle z 0 (m+1) 1 u)) =
      f (rectangle z 0 m 1 u, rectangle z 0 (m+1) 1 u)
    rw [mul_inv_cancel_left]
  have hu := joint_square β S x (pack a) F Y _ c (Real.exp_pos _).le A hav
    (joint_rotate β S x a ha F hF Y (fun _ => hy) c)
  dsimp only at hu
  rw [hid, Fintype.sum_unique] at hu
  exact hu


/-- One signed estimate on the end plaquette suffices for every
jointly gauge-invariant function of the two adjacent lengths. -/
theorem nested_transfer (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (z : LatticeSite L) (m : ℕ) (hm : 4 ≤ m) (hl : m < L)
    (hs : runLinks z 0 m ⊆ S) (Y : C(Ω, ℝ)) (hy : Avoids (runLinks z 0 m) Y)
    (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (he : 1 - spreadFloor β m * (1-d^2) ≤ c^2)
    (hb : ∀ g : C(SUN 2, ℝ), (∀ b q, g (b*q*b⁻¹) = g q) →
       signedPair β S d (endFace z m g) Y x ≤ 0)
    (f : C(SUN 2 × SUN 2, ℝ)) (hf : Simultaneous f) :
    signedPair β S c (nestedPair z m f) Y x ≤ 0 := by
  let g := (c/d) • edgeAverage f
  have hg (b q : SUN 2) : g (b*q*b⁻¹) = g q := by
    simp only [g, ContinuousMap.smul_apply, edgeAverage_conj f hf]
  refine square_transfer β S x _ (endFace z m (edgeAverage f)) Y (spreadFloor β m) c d
    (Real.exp_pos _).le hc hd he (nested_square β S x z m hm hl hs f hf Y hy c) ?_
  have hsc : d • endFace z m g = c • endFace z m (edgeAverage f) := by
    change d • ((c/d) • endFace z m (edgeAverage f)) = _
    rw [smul_smul, mul_div_cancel₀ _ hd.ne']
  rw [← hsc, signed_total]
  have hv (G J : C(Ω, ℝ)) : (d • G)*(d • J) = (d*d) • (G*J) := by
    ext u
    simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  simp only [hv, map_smul, smul_eq_mul]
  have hu := (signed_total _ _ _ _ _ _).mp (hb g hg)
  linarith only [mul_le_mul_of_nonneg_left hu (mul_self_nonneg d)]

theorem nested_necessary (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (z : LatticeSite L) (m : ℕ) (Y : C(Ω, ℝ)) (c : ℝ)
    (hn : ∀ f : C(SUN 2 × SUN 2, ℝ), Simultaneous f →
       signedPair β S c (nestedPair z m f) Y x ≤ 0)
    (g : C(SUN 2, ℝ)) (hg : ∀ b q, g (b*q*b⁻¹) = g q) :
    signedPair β S c (endFace z m g) Y x ≤ 0 := by
  obtain ⟨hf, he⟩ := nested_lift z m g hg
  rw [← he]
  exact hn _ hf

theorem nested_threshold (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (z : LatticeSite L) (m : ℕ) (hm : 4 ≤ m) (hl : m < L)
    (hs : runLinks z 0 m ⊆ S) (Y : C(Ω, ℝ)) (hy : Avoids (runLinks z 0 m) Y)
    (he : spreadPrice β m ≤ 1/25)
    (hb : ∀ g : C(SUN 2, ℝ), (∀ b q, g (b*q*b⁻¹) = g q) →
       signedPair β S (2/5) (endFace z m g) Y x ≤ 0)
    (f : C(SUN 2 × SUN 2, ℝ)) (hf : Simultaneous f) :
    signedPair β S (15/34) (nestedPair z m f) Y x ≤ 0 := by
  refine nested_transfer β S x z m hm hl hs Y hy _ _ (by norm_num) (by norm_num) ?_ hb f hf
  unfold spreadFloor
  linarith only [Real.add_one_le_exp (-(spreadPrice β m)), he]


/-- No sign assumption on the end plaquette, on Y, or on the exterior.
Subtract just the plaquette projection and control all remaining dependence. -/
theorem nested_detail (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (z : LatticeSite L) (m : ℕ) (hm : 4 ≤ m) (hl : m < L)
    (hs : runLinks z 0 m ⊆ S) (Y : C(Ω, ℝ)) (hy : Avoids (runLinks z 0 m) Y)
    (c : ℝ) (hc : 0 < c) (he : 1 - spreadFloor β m ≤ c^2)
    (f : C(SUN 2 × SUN 2, ℝ)) (hf : Simultaneous f) :
    signedPair β S c (nestedPair z m f - endFace z m (edgeAverage f)) Y x ≤ 0 := by
  let A := endFace z m (edgeAverage f)
  let X := nestedPair z m f
  have ha : Avoids (runLinks z 0 m) A := by
    intro u v huv
    have h := (nested_lift z m _ (edgeAverage_conj f hf)).2
    dsimp only [A]
    rw [← h]
    exact congrArg (edgeAverage f) (end_avoids z m hm hl u v huv)
  have hY : Avoids (runLinks z 0 m) (Y + c • A : C(Ω, ℝ)) := by
    intro u v huv
    change Y u + c * A u = Y v + c * A v
    rw [hy u v huv, ha u v huv]
  have hu := nested_square β S x z m hm hl hs f hf (Y + c • A) hY c
  change spreadFloor β m * total β S x
    ((c • A - (Y + c • A))*(c • A - (Y + c • A))) ≤
    total β S x ((c • X - (Y + c • A))*(c • X - (Y + c • A))) at hu
  have h₁ : c • A - (Y + c • A) = -Y := by abel
  have h₂ : c • X - (Y + c • A) = c • (X - A) - Y := by rw [smul_sub]; abel
  rw [h₁, neg_mul_neg, h₂, square_total] at hu
  change signedPair β S c (X - A) Y x ≤ 0
  rw [signed_total]
  apply le_of_mul_le_mul_left _ hc
  linarith only [hu, mul_le_mul_of_nonneg_right he
    (total_nonneg β S x (Y*Y) (fun _ => mul_self_nonneg _))]

theorem physical_nested_detail (β : ℕ → ℝ) (h : ℕ → ℕ)
    (hh : ∀ᶠ k in atTop, 4 ≤ h k)
    (hr : Tendsto (fun k => |β k| / (h k:ℝ)) atTop (𝓝 0))
    (c : ℝ) (hc : 0 < c) :
    ∀ᶠ k in atTop, ∀ n : ℕ, ∀ [NeZero (n*h k)] (i j : Fin n)
      (x : LatticeConfig 2 (n*h k)) (z : LatticeSite (n*h k)) (m : ℕ),
      Hits (h k) j (z 0) → h k ≤ m → m < n*h k →
      ∀ (f : C(SUN 2 × SUN 2, ℝ)), Simultaneous f →
      ∀ (Y : C(LatticeConfig 2 (n*h k), ℝ)),
      let A := mask (h:=h k) 0 i
      let B := mask (h:=h k) 0 j
      Supports (spatialRim 0 B A) Y →
      signedPair (β k) (A ∪ B) c (nestedPair z m f - endFace z m (edgeAverage f)) Y x ≤ 0 := by
  filter_upwards [hh, price_eventually β h hr c hc] with k hk hb
  intro n _ i j x z m ht hm hl f hf Y A B hy
  have hs : runLinks z 0 m ⊆ B := by
    intro e he
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp he
    rw [mem_mask]
    change Hits (h k) j (pt z 0 r 0)
    simp only [pt, Pi.add_apply, Pi.single_eq_same, Nat.cast_zero,
      Pi.single_eq_of_ne (by decide : (0:Fin 4) ≠ 1), add_zero]
    exact ht
  refine nested_detail (β k) (A ∪ B) x z m (hk.trans hm) hl
    (fun e he => Finset.mem_union_right _ (hs he)) Y ?_ c hc ?_ f hf
  · intro u v huv
    refine hy u v fun e he => huv e ?_
    intro hw
    exact Finset.mem_compl.mp (rim_out _ _ (Finset.mem_inter.mp
      (Finset.mem_filter.mp he).1).1) (hs hw)
  · have hp : (0:ℝ) < h k := by exact_mod_cast (by omega : 0 < h k)
    have hle : spreadPrice (β k) m ≤ spreadPrice (β k) (h k) :=
      div_le_div_of_nonneg_left (by positivity) hp (by exact_mod_cast hm)
    unfold spreadFloor
    linarith only [Real.add_one_le_exp (-(spreadPrice (β k) m)), hle, hb]

end R35.Twist
