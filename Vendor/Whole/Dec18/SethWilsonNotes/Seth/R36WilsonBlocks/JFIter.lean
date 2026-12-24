import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.JFData
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.JFHaar

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

variable {ι : Type}

/-- Rotate one transport while leaving every other measured transport fixed. -/
theorem rotate_pack (S : Finset (Link L)) (a : ι → Route L) (ha : Valid S a)
    (i : ι) (r s : ι → SUN 2) (hs : s i = 1) (hr : ∀ j, j ≠ i → s j = r j)
    (g : SUN 2) (hg : g^(a i).m = r i) (u : Ω) :
    s * pack a (spread (a i).z (a i).t g (a i).m u) = r * pack a u := by
  let b := a i
  let v := spread b.z b.t g b.m u
  have hoff : ∀ e : Link L, e ∉ b.links → v e.1 e.2 = u e.1 e.2 :=
    spread_off b.z b.t g b.m u
  funext j
  change s j * (a j).value v = r j * (a j).value u
  by_cases he : j = i
  · subst j
    rw [hs, one_mul]
    change horizontal (spread b.z b.t g b.m u) b.z b.t b.m * b.R v =
      r i * (horizontal u b.z b.t b.m * b.R u)
    have hh : g^b.m = r i := hg
    have ht : b.R v = b.R u := ha.ret i v u hoff
    rw [spread_product b.z b.t g b.m (ha.hi i), hh, ht, mul_assoc]
  · rw [hr j he, ha.other i j he v u hoff]

variable [Fintype ι]

/-- The loss is additive in the exponent. Each comparison uses the full
Wilson weight, so a plaquette can be involved in several comparisons. -/
theorem joint_rotate (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (a : ι → Route L) (ha : Valid S a) (f : C(Ω × (ι → SUN 2), ℝ))
    (hf : ∀ i r, Avoids (a i).links (fun u => f (u, r))) (Y : C(Ω, ℝ))
    (hy : ∀ i, Avoids (a i).links Y) (c : ℝ) (r : ι → SUN 2) :
    Real.exp (-(∑ i, spreadPrice β (a i).m)) *
      total β S x ((c • rotated (pack a) f r - Y)*(c • rotated (pack a) f r - Y)) ≤
    total β S x ((c • rotated (pack a) f 1 - Y)*(c • rotated (pack a) f 1 - Y)) := by
  classical
  let F := fun q : ι → SUN 2 => (c • rotated (pack a) f q - Y)*(c • rotated (pack a) f q - Y)
  let B := fun q => total β S x (F q)
  have step (i : ι) (q w : ι → SUN 2) (hw : w i = 1) (hq : ∀ j, j ≠ i → w j = q j) :
      spreadFloor β (a i).m * B q ≤ B w := by
    refine spread_one β S x (a i).z (a i).t (a i).m (ha.lo i) (ha.hi i) (ha.free i)
      (q i) (F w) (F q) (fun _ => mul_self_nonneg _) ?_
    intro g hg u
    let v := spread (a i).z (a i).t g (a i).m u
    have hv : Y v = Y u := hy i v u (spread_off (a i).z (a i).t g (a i).m u)
    have hfv : f (v, q * pack a u) = f (u, q * pack a u) :=
      hf i _ v u (spread_off (a i).z (a i).t g (a i).m u)
    simp only [F, rotated, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, ContinuousMap.coe_mk,
      rotate_pack S a ha i q w hw hq g hg u]
    change (c * f (v, q * pack a u) - Y v) * (c * f (v, q * pack a u) - Y v) = _
    rw [hfv, hv, smul_eq_mul]
  have iter (s : Finset ι) (q : ι → SUN 2) :
      Real.exp (-(∑ i ∈ s, spreadPrice β (a i).m)) * B q ≤
      B (fun j => if j ∈ s then 1 else q j) := by
    induction s using Finset.induction_on generalizing q with
    | empty => simp
    | @insert i s his ih =>
      let w : ι → SUN 2 := fun j => if j = i then 1 else q j
      have hu := step i q w (by simp [w]) (fun j h => if_neg h)
      rw [Finset.sum_insert his, neg_add, add_comm, Real.exp_add, mul_assoc]
      refine (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans ((ih w).trans_eq ?_)
      apply congrArg B
      funext j
      by_cases hj : j = i
      · subst j
        simp [w]
      · simp [w, hj]
  have hu := iter Finset.univ r
  have he : (fun j => if j ∈ (Finset.univ : Finset ι) then (1 : SUN 2) else r j) = 1 := by
    funext j
    simp
  rw [he] at hu
  exact hu

/-- The full signed residual when the observable may also use *all*
non-designated links. A is its Haar average in the product variables. -/
theorem joint_residual (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (a : ι → Route L) (ha : Valid S a) (f : C(Ω × (ι → SUN 2), ℝ))
    (hf : ∀ i r, Avoids (a i).links (fun u => f (u, r))) (Y : C(Ω, ℝ))
    (hy : ∀ i, Avoids (a i).links Y)
    (A : C(Ω, ℝ)) (hav : ∀ u, (∫ r, f (u, r) ∂(rotations ι)) = A u)
    (c : ℝ) (hc : 0 < c)
    (hb : 1 - Real.exp (-(∑ i, spreadPrice β (a i).m)) ≤ c^2) :
    let X := rotated (pack a) f 1
    let E := fun F => conditionalMean β S F x
    2 * E (X*Y) ≤ c * (E (X*X) + E (Y*Y)) +
      2 * Real.exp (-(∑ i, spreadPrice β (a i).m)) * E (A*Y) := by
  have hu := joint_haar β S x (pack a) f Y _ c (Real.exp_pos _).le hc hb A hav
    (joint_rotate β S x a ha f hf Y hy c)
  dsimp only at hu
  rw [total_eq, total_eq, total_eq, total_eq, ← mul_assoc, ← add_mul, ← mul_assoc,
    ← mul_assoc, ← add_mul] at hu
  exact le_of_mul_le_mul_right hu (pinned_mass_pos _ _ _)

theorem joint_signed (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (a : ι → Route L) (ha : Valid S a) (f : C(ι → SUN 2, ℝ)) (Y : C(Ω, ℝ))
    (hy : ∀ i, Avoids (a i).links Y) (hz : conditionalMean β S Y x = 0)
    (c : ℝ) (hc : 0 < c)
    (hb : 1 - Real.exp (-(∑ i, spreadPrice β (a i).m)) ≤ c^2) :
    signedPair β S c (f.comp (pack a)) Y x ≤ 0 := by
  let F : C(Ω × (ι → SUN 2), ℝ) := ⟨fun q => f q.2, f.continuous.comp continuous_snd⟩
  let k := ∫ r, f r ∂(rotations ι)
  have hu := joint_haar β S x (pack a) F Y _ c (Real.exp_pos _).le hc hb
    (ContinuousMap.const Ω k) (fun _ => rfl)
    (joint_rotate β S x a ha F (fun _ _ _ _ _ => rfl) Y hy c)
  have hid : rotated (pack a) F 1 = f.comp (pack a) := by
    ext u
    change f (1 * pack a u) = f (pack a u)
    rw [one_mul]
  have hky : ContinuousMap.const Ω k * Y = k • Y := by ext; rfl
  have hz' : total β S x Y = 0 := by rw [total_eq, hz, zero_mul]
  dsimp only at hu
  rw [hid, hky, map_smul, hz', smul_zero, mul_zero, add_zero] at hu
  exact (signed_total _ _ _ _ _ _).mpr hu


/-- Transfer a contraction for the projection to the full observable. The
loss is explicit and is measured against the uncontracted variance. -/
theorem square_transfer (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (X A Y : C(Ω, ℝ)) (p c d : ℝ) (hp : 0 ≤ p) (hc : 0 < c) (hd : 0 < d)
    (he : 1 - p*(1-d^2) ≤ c^2)
    (ht : p * total β S x ((c • A - Y)*(c • A - Y)) ≤
      total β S x ((c • X - Y)*(c • X - Y)))
    (ha : signedPair β S d (c • A) (d • Y) x ≤ 0) :
    signedPair β S c X Y x ≤ 0 := by
  have hv (j k : ℝ) (G J : C(Ω, ℝ)) :
      (j • G)*(k • J) = (j*k) • (G*J) := by
    ext u
    simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  rw [signed_total] at ha ⊢
  simp only [hv, map_smul, smul_eq_mul] at ha
  have hu : 2*c*total β S x (A*Y) ≤ c^2*total β S x (A*A) + d^2*total β S x (Y*Y) := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [ha]
  rw [square_total, square_total] at ht
  apply le_of_mul_le_mul_left _ hc
  linarith only [ht, mul_le_mul_of_nonneg_left hu hp, mul_le_mul_of_nonneg_right he
    (total_nonneg β S x (Y*Y) (fun _ => mul_self_nonneg _))]

end R35.Twist
