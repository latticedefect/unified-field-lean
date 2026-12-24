import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.CKRun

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

variable {ι : Type} [Fintype ι]

theorem joint_rotate (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (a : ι → Route L) (ha : Valid S a) (l k : ℕ) (hl : 4 ≤ l) (hk : 0 < k)
    (hm : ∀ i, k*l ≤ (a i).m)
    (f : C(Ω × (ι → SUN 2), ℝ))
    (hf : ∀ i r, Avoids (a i).links (fun u => f (u, r))) (Y : C(Ω, ℝ))
    (hy : ∀ i, Avoids (a i).links Y) (c : ℝ) (r : ι → SUN 2) :
    (factor β l k)^(Fintype.card ι) *
      total β S x ((c • rotated (pack a) f r - Y)*(c • rotated (pack a) f r - Y)) ≤
    total β S x ((c • rotated (pack a) f 1 - Y)*(c • rotated (pack a) f 1 - Y)) := by
  classical
  let F := fun q : ι → SUN 2 => (c • rotated (pack a) f q - Y)*(c • rotated (pack a) f q - Y)
  let B := fun q => total β S x (F q)
  have step (i : ι) (q w : ι → SUN 2) (hq : ∀ j, j ≠ i → w j = q j) :
      factor β l k * B q ≤ B w := by
    let a₀ := a i
    let V := fun (p : Ω × SUN 2) (j : ι) =>
      if j = i then p.2 * a₀.R p.1 else q j * (a j).value p.1
    have hv : Continuous V := by
      apply continuous_pi
      intro j
      by_cases he : j = i
      · simp only [V, if_pos he]
        exact continuous_snd.mul (a₀.R.continuous.comp continuous_fst)
      · simp only [V, if_neg he]
        exact continuous_const.mul ((a j).value.continuous.comp continuous_fst)
    let J : C(Ω × SUN 2, ℝ) :=
      ⟨fun p => (c * f (p.1, V p) - Y p.1)^2,
        ((continuous_const.mul (f.continuous.comp (continuous_fst.prodMk hv))).sub
          (Y.continuous.comp continuous_fst)).pow 2⟩
    have hj (b : SUN 2) : Avoids a₀.links (fun u => J (u,b)) := by
      intro u v huv
      have he : V (u,b) = V (v,b) := by
        funext j
        by_cases h : j = i
        · simp only [V, if_pos h]
          exact congrArg (b * ·) (ha.ret i u v huv)
        · simp only [V, if_neg h, ha.other i j h u v huv]
      have he' : f (u,V (v,b)) = f (v,V (v,b)) := hf i _ u v huv
      simp only [J, ContinuousMap.coe_mk, he, he', hy i u v huv]
    have hid (s : ι → SUN 2) (hs : ∀ j, j ≠ i → s j = q j) :
        obs a₀.z a₀.t a₀.m J (s i) = F s := by
      ext u
      have he : V (u, s i * horizontal u a₀.z a₀.t a₀.m) = s * pack a u := by
        funext j
        change (if j = i then s i * horizontal u a₀.z a₀.t a₀.m * a₀.R u
          else q j * (a j).value u) = s j * (a j).value u
        by_cases h : j = i
        · subst j
          rw [if_pos rfl, mul_assoc]
          rfl
        · rw [if_neg h, hs j h]
      simp only [obs, J, ContinuousMap.coe_mk, he, F, rotated, ContinuousMap.mul_apply,
        ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, sq]
    have hh := compare β l k hl hk S x a₀.z a₀.t a₀.m (hm i) (ha.hi i) (ha.free i)
      J (fun _ _ => sq_nonneg _) hj (w i) (q i)
    rw [hid w hq, hid q (fun _ _ => rfl)] at hh
    exact hh
  have iter (s : Finset ι) (q : ι → SUN 2) :
      (factor β l k)^s.card * B q ≤
      B (fun j => if j ∈ s then 1 else q j) := by
    induction s using Finset.induction_on generalizing q with
    | empty => simp
    | @insert i s his ih =>
      let w : ι → SUN 2 := fun j => if j = i then 1 else q j
      have hu := step i q w (fun j h => if_neg h)
      rw [Finset.card_insert_of_notMem his, pow_succ, mul_assoc]
      refine (mul_le_mul_of_nonneg_left hu (pow_nonneg (factor_pos β l k).le _)).trans ((ih w).trans_eq ?_)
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
  rw [he, Finset.card_univ] at hu
  exact hu

/-- The full signed residual when the observable may also use *all*
non-designated links. A is its Haar average in the product variables. -/
theorem joint_residual (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (a : ι → Route L) (ha : Valid S a) (l k : ℕ) (hl : 4 ≤ l) (hk : 0 < k)
    (hm : ∀ i, k*l ≤ (a i).m) (f : C(Ω × (ι → SUN 2), ℝ))
    (hf : ∀ i r, Avoids (a i).links (fun u => f (u, r))) (Y : C(Ω, ℝ))
    (hy : ∀ i, Avoids (a i).links Y)
    (A : C(Ω, ℝ)) (hav : ∀ u, (∫ r, f (u, r) ∂(rotations ι)) = A u)
    (c : ℝ) (hc : 0 < c)
    (hb : 1 - (factor β l k)^(Fintype.card ι) ≤ c^2) :
    let X := rotated (pack a) f 1
    let E := fun F => conditionalMean β S F x
    2 * E (X*Y) ≤ c * (E (X*X) + E (Y*Y)) +
      2 * (factor β l k)^(Fintype.card ι) * E (A*Y) := by
  have hu := joint_haar β S x (pack a) f Y _ c (pow_nonneg (factor_pos β l k).le _) hc hb A hav
    (joint_rotate β S x a ha l k hl hk hm f hf Y hy c)
  dsimp only at hu
  rw [total_eq, total_eq, total_eq, total_eq, ← mul_assoc, ← add_mul, ← mul_assoc,
    ← mul_assoc, ← add_mul] at hu
  exact le_of_mul_le_mul_right hu (pinned_mass_pos _ _ _)

theorem joint_signed (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (a : ι → Route L) (ha : Valid S a) (l k : ℕ) (hl : 4 ≤ l) (hk : 0 < k)
    (hm : ∀ i, k*l ≤ (a i).m) (f : C(ι → SUN 2, ℝ)) (Y : C(Ω, ℝ))
    (hy : ∀ i, Avoids (a i).links Y) (hz : conditionalMean β S Y x = 0)
    (c : ℝ) (hc : 0 < c)
    (hb : 1 - (factor β l k)^(Fintype.card ι) ≤ c^2) :
    signedPair β S c (f.comp (pack a)) Y x ≤ 0 := by
  let F : C(Ω × (ι → SUN 2), ℝ) := ⟨fun q => f q.2, f.continuous.comp continuous_snd⟩
  let u₀ := ∫ r, f r ∂(rotations ι)
  have hu := joint_haar β S x (pack a) F Y _ c (pow_nonneg (factor_pos β l k).le _) hc hb
    (ContinuousMap.const Ω u₀) (fun _ => rfl)
    (joint_rotate β S x a ha l k hl hk hm F (fun _ _ _ _ _ => rfl) Y hy c)
  have hid : rotated (pack a) F 1 = f.comp (pack a) := by
    ext u
    change f (1 * pack a u) = f (pack a u)
    rw [one_mul]
  have hky : ContinuousMap.const Ω u₀ * Y = u₀ • Y := by ext; rfl
  have hz' : total β S x Y = 0 := by rw [total_eq, hz, zero_mul]
  dsimp only at hu
  rw [hid, hky, map_smul, hz', smul_zero, mul_zero, add_zero] at hu
  exact (signed_total _ _ _ _ _ _).mpr hu



end Chunk
end R35.Twist
