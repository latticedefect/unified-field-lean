import Vendor.Whole.Dec21.BilliardBound.HeckeCount
import Vendor.Whole.Dec18.TurokCmHartnollMp.HeckeTau

/-!
# The Hecke operators on functions of the half plane

`(T_p F)(z) = F(pz) + ∑_{j<p} F((z + j)/p)` for a prime `p` (`heckeOp`), on `RH.HeckeTau`'s maps `up`, `down`. It is
the weight-0 member of `RH.HeckeTau.heckeT`, without the factor `p⁻¹` on the sum.

* `heckeOp_odd`: `T_p` keeps odd automorphic functions odd. The `S` law (`heckeOp_S`) is `RH.HeckeTau`'s argument in
  weight 0, the `T` law is the shift of `j`, and `z ↦ −z̄` turns `j` into `−j` (`heckeOp_J`).
* `heckeOp_heckeOp`: for distinct primes, `T_p T_q F = ∑_{ad = pq, 0 ≤ b < d} F((az + b)/d)` (`heckePQ`) for every
  function of period one. `heckeOp_comm`: so `T_p T_q = T_q T_p`.

On the proof path: the operators whose common eigenfunction is the Hecke wave, `RH.BilliardBound.exists_hecke_wave`.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open UpperHalfPlane hiding I
open RH.HeckeTau (up down coe_up coe_down jbar)

open scoped MatrixGroups ComplexConjugate

/-! ## 1. Functions of period one and the maps `(az + b)/d` -/

/-- `F` has period one. -/
def Per (F : ℍ → ℂ) : Prop := ∀ (n : ℤ) (z : ℍ), F ((n : ℝ) +ᵥ z) = F z

/-- Shifting `b` by a multiple of `d` translates the image by an integer. -/
theorem gen_shift (a d : ℕ+) (b k : ℤ) (z : ℍ) : gen a d (b + d * k) z = (k : ℝ) +ᵥ gen a d b z := by
  apply UpperHalfPlane.ext
  rw [coe_vadd, coe_gen, coe_gen]
  have hd : ((d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast d.ne_zero
  push_cast
  field_simp
  ring

theorem Per.gen {F : ℍ → ℂ} (hF : Per F) (a d : ℕ+) {b b' : ℤ} (h : (d : ℤ) ∣ b' - b) (z : ℍ) :
    F (gen a d b' z) = F (gen a d b z) := by
  obtain ⟨k, hk⟩ := h
  rw [show b' = b + d * k by linarith, gen_shift, hF]

/-- **Reindexing by a unit mod `d`.** -/
theorem sum_gen_mul {F : ℍ → ℂ} (hF : Per F) (a d : ℕ+) {m : ℤ} (hm : IsCoprime m d) (z : ℍ) :
    ∑ i ∈ Finset.range d, F (gen a d (m * i) z) = ∑ i ∈ Finset.range d, F (gen a d i z) := by
  obtain ⟨u, v, huv⟩ := hm
  have hu : (u : ZMod d) * (m : ZMod d) = 1 := by
    have h := congrArg (fun x : ℤ => (x : ZMod d)) huv
    simp only [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_natCast, ZMod.natCast_self, mul_zero,
      add_zero] at h
    exact h
  have hval : ∀ x : ZMod d, ((x.val : ℕ) : ZMod d) = x := ZMod.natCast_zmod_val
  refine Finset.sum_nbij' (fun i => ((m : ZMod d) * i).val) (fun j => ((u : ZMod d) * j).val)
    (fun i _ => Finset.mem_range.2 (ZMod.val_lt _)) (fun j _ => Finset.mem_range.2 (ZMod.val_lt _)) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [hval, ← mul_assoc, hu, one_mul, ZMod.val_natCast_of_lt hi]
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [hval, ← mul_assoc, mul_comm (m : ZMod d), hu, one_mul, ZMod.val_natCast_of_lt hj]
  · intro i _
    refine (hF.gen a d ?_ z)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hval]
    ring

/-- `∑_{j<p} ∑_{i<q} f(i + jq) = ∑_{b<pq} f(b)`. -/
theorem sum_sum_range (f : ℕ → ℂ) (p q : ℕ) :
    ∑ j ∈ Finset.range p, ∑ i ∈ Finset.range q, f (i + j * q) = ∑ b ∈ Finset.range (p * q), f b := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ih, add_mul, one_mul, Finset.sum_range_add]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [add_comm]

/-! ## 2. The operator -/

variable (p : ℕ) [hp : Fact p.Prime]

/-- `p` as a positive natural number. -/
def pp : ℕ+ := ⟨p, hp.out.pos⟩

theorem coe_pp : ((pp p : ℕ+) : ℕ) = p := rfl

/-- **The Hecke operator** `(T_p F)(z) = F(pz) + ∑_{j<p} F((z + j)/p)`. -/
noncomputable def heckeOp (F : ℍ → ℂ) (z : ℍ) : ℂ := F (up p z) + ∑ j ∈ Finset.range p, F (down p j z)

theorem up_eq (z : ℍ) : up p z = gen (pp p) 1 0 z := by
  symm; apply gen_ext; rw [coe_up]; simp [pp]

theorem down_eq (j : ℤ) (z : ℍ) : down p j z = gen 1 (pp p) j z := by
  symm; apply gen_ext; rw [coe_down]; simp [pp]

theorem heckeOp_eq (F : ℍ → ℂ) (z : ℍ) :
    heckeOp p F z = F (gen (pp p) 1 0 z) + ∑ j ∈ Finset.range p, F (gen 1 (pp p) j z) := by
  simp only [heckeOp, up_eq, down_eq]

theorem heckeOp_add (F G : ℍ → ℂ) (z : ℍ) : heckeOp p (fun w => F w + G w) z = heckeOp p F z + heckeOp p G z := by
  simp only [heckeOp, Finset.sum_add_distrib]; ring

theorem heckeOp_smul (c : ℂ) (F : ℍ → ℂ) (z : ℍ) : heckeOp p (fun w => c * F w) z = c * heckeOp p F z := by
  simp only [heckeOp, ← Finset.mul_sum]; ring

theorem continuous_heckeOp {F : ℍ → ℂ} (hF : Continuous F) : Continuous (heckeOp p F) := by
  have h : heckeOp p F = fun z => F (gen (pp p) 1 0 z) + ∑ j ∈ Finset.range p, F (gen 1 (pp p) j z) :=
    funext (heckeOp_eq p F)
  rw [h]
  exact (hF.comp (continuous_gen _ _ _)).add (continuous_finset_sum _ fun j _ => hF.comp (continuous_gen _ _ _))

/-! ## 3. The three laws -/

variable {p}

/-- The `T` law: period one is kept. -/
theorem heckeOp_add_one {F : ℍ → ℂ} (hT : Per F) (τ : ℍ) : heckeOp p F ((1 : ℝ) +ᵥ τ) = heckeOp p F τ := by
  have hup : up p ((1 : ℝ) +ᵥ τ) = ((p : ℤ) : ℝ) +ᵥ up p τ := by
    ext; simp [coe_up, coe_vadd]; ring
  have hdown : ∀ j : ℕ, down p j ((1 : ℝ) +ᵥ τ) = down p ((j + 1 : ℕ) : ℤ) τ := by
    intro j; ext; simp [coe_down, coe_vadd]; ring
  set f : ℕ → ℂ := fun j ↦ F (down p (j : ℤ) τ) with hf
  have hlast : f p = f 0 := by
    have : down p ((p : ℕ) : ℤ) τ = ((1 : ℤ) : ℝ) +ᵥ down p ((0 : ℕ) : ℤ) τ := by
      ext; simp [coe_down, coe_vadd]; field_simp [RH.HeckeTau.p_ne_zero p]; ring
    simp only [hf]
    rw [this, hT]
  have key : ∑ j ∈ Finset.range p, f (j + 1) = ∑ j ∈ Finset.range p, f j := by
    have h1 := Finset.sum_range_succ' f p
    have h2 := Finset.sum_range_succ f p
    linear_combination -h1 + h2 + hlast
  unfold heckeOp
  rw [hup, hT]
  congr 1
  simp only [hdown]
  exact key

/-- The `S` law, `RH.HeckeTau.heckeT_S` in weight 0. -/
theorem heckeOp_S {F : ℍ → ℂ} (hS : ∀ (γ : SL(2, ℤ)) (z : ℍ), F (γ • z) = F z) (τ : ℍ) :
    heckeOp p F (ModularGroup.S • τ) = heckeOp p F τ := by
  have hA : F (up p (ModularGroup.S • τ)) = F (down p 0 τ) := by rw [RH.HeckeTau.up_S, hS]
  have hB0 : F (down p ((0 : ℕ) : ℤ) (ModularGroup.S • τ)) = F (up p τ) := by
    rw [Nat.cast_zero, RH.HeckeTau.down0_S, hS]
  have hBj : ∀ j ∈ Finset.Ico 1 p, F (down p (j : ℤ) (ModularGroup.S • τ)) = F (down p ((jbar p j : ℕ) : ℤ) τ) := by
    intro j hj
    obtain ⟨m, hm⟩ := RH.HeckeTau.dvd_jbar hj
    have h : (j : ℤ) * (jbar p j : ℤ) + 1 = p * (m : ℤ) := by exact_mod_cast hm
    rw [← RH.HeckeTau.gam_smul (j : ℤ) (jbar p j : ℤ) m h τ, hS]
  have hsum : ∑ j ∈ Finset.Ico 1 p, F (down p (j : ℤ) (ModularGroup.S • τ)) =
      ∑ j ∈ Finset.Ico 1 p, F (down p (j : ℤ) τ) := by
    rw [Finset.sum_congr rfl hBj]
    exact Finset.sum_nbij' (jbar p) (jbar p) (fun j hj ↦ RH.HeckeTau.jbar_mem hj)
      (fun j hj ↦ RH.HeckeTau.jbar_mem hj) (fun j hj ↦ RH.HeckeTau.jbar_jbar hj)
      (fun j hj ↦ RH.HeckeTau.jbar_jbar hj) (fun _ _ ↦ rfl)
  have hsplit : ∀ g : ℕ → ℂ, ∑ j ∈ Finset.range p, g j = g 0 + ∑ j ∈ Finset.Ico 1 p, g j := fun g ↦ by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.out.pos]
  unfold heckeOp
  rw [hsplit, hsplit, hA, hB0, hsum]
  simp only [Nat.cast_zero]
  ring

/-- A function invariant under `S` and `T` is invariant under `SL₂(ℤ)`. -/
theorem invariant_of_ST {G : ℍ → ℂ} (hS : ∀ z, G (ModularGroup.S • z) = G z)
    (hT : ∀ z, G (ModularGroup.T • z) = G z) (γ : SL(2, ℤ)) (z : ℍ) : G (γ • z) = G z := by
  let H : Subgroup SL(2, ℤ) :=
    { carrier := {γ | ∀ z, G (γ • z) = G z}
      one_mem' := fun z => by rw [one_smul]
      mul_mem' := fun ha hb z => by rw [mul_smul, ha, hb]
      inv_mem' := fun {a} ha z => by rw [← ha (a⁻¹ • z), smul_inv_smul] }
  have h : Subgroup.closure {ModularGroup.S, ModularGroup.T} ≤ H :=
    (Subgroup.closure_le H).2 (by rintro _ (rfl | rfl); exacts [hS, hT])
  rw [SpecialLinearGroup.SL2Z_generators] at h
  exact h (Subgroup.mem_top γ) z

theorem up_J (τ : ℍ) : up p (J • τ) = J • up p τ := by
  apply UpperHalfPlane.ext
  rw [coe_up, coe_J_smul, coe_J_smul, coe_up, map_mul, map_natCast]
  ring

theorem down_J (j : ℤ) (τ : ℍ) : down p j (J • τ) = J • down p (-j) τ := by
  apply UpperHalfPlane.ext
  rw [coe_down, coe_J_smul, coe_J_smul, coe_down, map_div₀, map_add, map_natCast, map_intCast]
  push_cast
  ring

/-- The reflection law: `z ↦ −z̄` changes the sign. -/
theorem heckeOp_J {F : ℍ → ℂ} (hT : Per F) (hJ : ∀ z, F (J • z) = -F z) (τ : ℍ) :
    heckeOp p F (J • τ) = -heckeOp p F τ := by
  have h1 : ∑ j ∈ Finset.range p, F (down p (j : ℤ) (J • τ)) = -∑ j ∈ Finset.range p, F (down p (j : ℤ) τ) := by
    have e : ∀ j : ℕ, F (down p (j : ℤ) (J • τ)) = -F (gen 1 (pp p) (-1 * j) τ) := fun j => by
      rw [down_J, hJ, down_eq, neg_one_mul]
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_neg_distrib]
    congr 1
    have h := sum_gen_mul hT 1 (pp p) (m := -1) (isCoprime_one_left.neg_left) τ
    rw [coe_pp] at h
    rw [h]
    exact Finset.sum_congr rfl fun j _ => by rw [down_eq]
  unfold heckeOp
  rw [up_J, hJ, h1]
  ring

/-- **`T_p` keeps odd automorphic functions odd.** -/
theorem heckeOp_odd {F : ℍ → ℂ} (hF : Odd F) : Odd (heckeOp p F) := by
  have hSL : ∀ (γ : SL(2, ℤ)) (z : ℍ), F (γ • z) = F z := fun γ z => by
    obtain ⟨g, hg1, hg2⟩ := exists_W_SL γ
    rw [← hg2, hF, hg1]; simp
  have hJ : ∀ z, F (J • z) = -F z := fun z => by
    obtain ⟨g, hg1, hg2⟩ := exists_W_J
    rw [← hg2, hF, hg1]; simp
  have hPer : Per F := fun n z => by rw [← modular_T_zpow_smul, hSL]
  have hSL' : ∀ (γ : SL(2, ℤ)) (z : ℍ), heckeOp p F (γ • z) = heckeOp p F z :=
    invariant_of_ST (heckeOp_S hSL) fun z => by rw [modular_T_smul]; exact heckeOp_add_one hPer z
  intro g z
  obtain ⟨s, h | h⟩ := W_cases g
  · rw [h.2, hSL', h.1]; simp
  · rw [h.2, heckeOp_J hPer hJ, hSL', h.1]; simp

theorem Odd.per {F : ℍ → ℂ} (hF : Odd F) : Per F := fun n z => by
  obtain ⟨g, hg1, hg2⟩ := exists_W_SL (ModularGroup.T ^ n)
  rw [← modular_T_zpow_smul, ← hg2, hF, hg1]; simp

/-! ## 4. Two primes -/

variable (p) (q : ℕ) [hq : Fact q.Prime]

/-- `T_{pq} F (z) = ∑_{ad = pq, 0 ≤ b < d} F((az + b)/d)`, for distinct primes. -/
noncomputable def heckePQ (F : ℍ → ℂ) (z : ℍ) : ℂ :=
  F (gen (pp p * pp q) 1 0 z) + ∑ b ∈ Finset.range p, F (gen (pp q) (pp p) b z) +
    ∑ b ∈ Finset.range q, F (gen (pp p) (pp q) b z) + ∑ b ∈ Finset.range (p * q), F (gen 1 (pp p * pp q) b z)

theorem heckePQ_comm (F : ℍ → ℂ) (z : ℍ) : heckePQ p q F z = heckePQ q p F z := by
  unfold heckePQ
  rw [mul_comm (pp p) (pp q), mul_comm p q]
  ring

variable {p q}

theorem coprime_pq (hpq : p ≠ q) : IsCoprime (q : ℤ) ((pp p : ℕ+) : ℕ) := by
  rw [coe_pp, Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
  exact (Nat.coprime_primes hq.out hp.out).2 (Ne.symm hpq)

/-- **`T_p T_q = T_{pq}`** on functions of period one, for distinct primes. -/
theorem heckeOp_heckeOp {F : ℍ → ℂ} (hF : Per F) (hpq : p ≠ q) (z : ℍ) :
    heckeOp p (heckeOp q F) z = heckePQ p q F z := by
  have hp0 : (p : ℂ) ≠ 0 := RH.HeckeTau.p_ne_zero p
  have hq0 : (q : ℂ) ≠ 0 := RH.HeckeTau.p_ne_zero q
  have e1 : up q (up p z) = gen (pp p * pp q) 1 0 z := by
    symm; apply gen_ext; rw [coe_up, coe_up, PNat.mul_coe, coe_pp, coe_pp]; simp; ring
  have e2 : ∀ i : ℕ, down q i (up p z) = gen (pp p) (pp q) i z := fun i => by
    symm; apply gen_ext; rw [coe_down, coe_up]; simp [pp]
  have e3 : ∀ j : ℕ, up q (down p j z) = gen (pp q) (pp p) (q * j) z := fun j => by
    symm; apply gen_ext; rw [coe_up, coe_down]; simp [pp, PNat.mul_coe]; ring
  have e4 : ∀ i j : ℕ, down q i (down p j z) = gen 1 (pp p * pp q) ((j + i * p : ℕ) : ℤ) z := fun i j => by
    symm; apply gen_ext; rw [coe_down, coe_down, PNat.mul_coe, coe_pp, coe_pp]; simp; field_simp; ring
  have s3 := sum_gen_mul hF (pp q) (pp p) (coprime_pq hpq) z
  have s4 := sum_sum_range (fun b => F (gen 1 (pp p * pp q) (b : ℤ) z)) q p
  rw [coe_pp] at s3
  have s4' : ∑ j ∈ Finset.range p, ∑ i ∈ Finset.range q, F (gen 1 (pp p * pp q) ((j + i * p : ℕ) : ℤ) z) =
      ∑ b ∈ Finset.range (p * q), F (gen 1 (pp p * pp q) (b : ℤ) z) := by
    rw [Finset.sum_comm, s4, mul_comm q p]
  unfold heckeOp heckePQ
  simp only [e1, e2, e3, e4, Finset.sum_add_distrib]
  rw [s3, s4']
  ring

/-- **`T_p T_q = T_q T_p`** on functions of period one. -/
theorem heckeOp_comm {F : ℍ → ℂ} (hF : Per F) (z : ℍ) : heckeOp p (heckeOp q F) z = heckeOp q (heckeOp p F) z := by
  by_cases hpq : p = q
  · subst hpq; rfl
  · rw [heckeOp_heckeOp hF hpq, heckeOp_heckeOp hF (Ne.symm hpq), heckePQ_comm]

end RH.BilliardBound
