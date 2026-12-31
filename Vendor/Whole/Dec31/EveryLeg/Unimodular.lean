import Vendor.Whole.Dec31.EveryLeg.Global
import Vendor.Whole.Dec24.WittEight.Mordell

/-!
# With any legs on it, the bundle stays even unimodular; `E8` stays `E8`

Tom, 2026-12-31: "modify my shit to match or use".

* `SelfDual B L`: a vector whose pairings with `L` are integers is in `L`. **`dual_L'`**: Kneser's neighbour of a self-dual lattice is self-dual.
* **`dual_many`**: joined legs keep it, for any finite set of legs at once. `e8Rung_dual`: the bundle `E8^{k+1}` has it.
* **`rungMany_evenUnimodular`**: so at every rank `8(k + 1)`, and for every finite set `S` of primes, the bundle with the legs `S` put on is an even unimodular lattice, a member of the same genus.
* **`rungMany_eight`**: at rank 8 it is isometric to `E8`, by Mordell's theorem (`RH.WittEight.mordellRank8`): put on any legs and `E8` comes back. So at rank 8 the one class of the moduli is the lattices' own.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EveryLeg

open RH.AbsoluteShtuka RH.GlobalShtuka Finset

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V}

/-- A vector whose pairings with `L` are integers is in `L`. -/
def SelfDual (B : LinearMap.BilinForm ℚ V) (L : AddSubgroup V) : Prop := ∀ x, (∀ y ∈ L, ∃ z : ℤ, B x y = z) → x ∈ L

/-- **Kneser's neighbour of a self-dual lattice is self-dual.** -/
theorem dual_L' (K : KneserData B) (h : SelfDual B K.L) : SelfDual B K.L' := by
  intro x hx
  have hp0 := K.p_ne_zero
  have hpy : (K.p : ℤ) • K.y ∈ K.M := ⟨K.L.zsmul_mem K.hy _, 1, by rw [map_zsmul, LinearMap.smul_apply, K.hyv, zsmul_eq_mul]; push_cast; ring⟩
  obtain ⟨c, hc⟩ := hx _ (K.M_le_L' hpy)
  rw [map_zsmul, zsmul_eq_mul] at hc
  have hxy : B x K.y = c * (K.p : ℚ)⁻¹ := by rw [eq_mul_inv_iff_mul_eq₀ hp0, mul_comm]; exact_mod_cast hc
  have e : ∀ z, B (x - c • K.w) z = B x z - c * ((K.p : ℚ)⁻¹ * B K.v z) := fun z => by
    rw [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, K.B_w_left, zsmul_eq_mul]
  have hL : x - c • K.w ∈ K.L := by
    refine h _ fun z hz => ?_
    obtain ⟨a, ha⟩ := K.integral z hz K.v K.hv
    have hM : z - a • K.y ∈ K.M := ⟨K.L.sub_mem hz (K.L.zsmul_mem K.hy _), 0, by rw [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, K.hyv, ha, zsmul_eq_mul]; push_cast; ring⟩
    obtain ⟨b, hb⟩ := hx _ (K.M_le_L' hM)
    refine ⟨b, ?_⟩
    rw [e, K.symm K.v z, ha, ← hb, map_sub, map_zsmul, hxy, zsmul_eq_mul]; ring
  have hM : x - c • K.w ∈ K.M := by
    obtain ⟨a, ha⟩ := hx _ K.w_mem_L'
    obtain ⟨d, hd⟩ := K.hvv
    rw [K.B_w_right] at ha
    have ha' : B x K.v = K.p * a := by rw [← ha, mul_inv_cancel_left₀ hp0]
    refine ⟨hL, a - 2 * c * d, ?_⟩
    rw [e, ha', hd]; push_cast; field_simp
  have := K.L'.add_mem (K.M_le_L' hM) (K.L'.zsmul_mem K.w_mem_L' c)
  rwa [sub_add_cancel] at this

variable {L : AddSubgroup V} {A : ℕ → AddSubgroup V} {S : Finset ℕ}

omit [Module ℚ V] in
open Classical in
/-- One multiplier prime to `p` carries the lattice at `p` into `many`. -/
theorem exists_mul (h : Fam L A S) {p : ℕ} (hp : p.Prime) : ∃ m : ℕ, m.Coprime p ∧ ∀ y ∈ (if p ∈ S then A p else L), m • y ∈ many L A S := by
  have key : ∀ T : Finset ℕ, T ⊆ S → p ∉ T → ∃ m : ℕ, m.Coprime p ∧ ∀ q ∈ T, ∀ y ∈ loc L q, m • y ∈ loc (A q) q := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ _ => ⟨1, Nat.coprime_one_left p, fun q hq => absurd hq (notMem_empty q)⟩
    | insert q T hq ih =>
      intro hT hpT
      obtain ⟨m, hm, h1⟩ := ih ((subset_insert q T).trans hT) fun h2 => hpT (mem_insert_of_mem h2)
      have hqS : q ∈ S := hT (mem_insert_self q T)
      obtain ⟨a, ha⟩ := h.pow_down hqS
      have hqp : q ≠ p := fun e => hpT (e ▸ mem_insert_self q T)
      refine ⟨m * q ^ a, Nat.Coprime.mul_left hm (Nat.Coprime.pow_left a ((Nat.coprime_primes (h.prime q hqS) hp).2 hqp)), fun r hr y hy => ?_⟩
      rcases mem_insert.1 hr with e | hr
      · subst e
        rw [mul_smul]
        obtain ⟨n, hn, hy⟩ := hy
        have h5 : r ^ a • y ∈ loc (A r) r := ⟨n, hn, by rw [smul_comm]; exact ha _ hy⟩
        exact AddSubgroup.nsmul_mem _ h5 m
      · rw [mul_comm, mul_smul]; exact AddSubgroup.nsmul_mem _ (h1 r hr y hy) _
  obtain ⟨m, hm, h1⟩ := key (S.erase p) (erase_subset p S) (notMem_erase p S)
  refine ⟨m, hm, fun y hy => mem_many.2 fun q hq => ?_⟩
  by_cases hqp : q = p
  · subst hqp; exact AddSubgroup.nsmul_mem _ (le_loc _ _ hy) m
  · have h2 : y ∈ loc L q := by
      by_cases hpS : p ∈ S
      · rw [if_pos hpS] at hy; rw [← h.loc_off hpS hq hqp]; exact le_loc _ _ hy
      · rw [if_neg hpS] at hy; exact le_loc _ _ hy
    by_cases hqS : q ∈ S
    · rw [if_pos hqS]; exact h1 q (mem_erase.2 ⟨hqp, hqS⟩) _ h2
    · rw [if_neg hqS]; exact AddSubgroup.nsmul_mem _ h2 m

/-- **Joined legs keep self-duality.** -/
theorem dual_many (h : Fam L A S) (hL : SelfDual B L) (hA : ∀ p ∈ S, SelfDual B (A p)) : SelfDual B (many L A S) := by
  classical
  refine fun x hx => mem_many.2 fun p hp => ?_
  obtain ⟨m, hm, h1⟩ := exists_mul h hp
  have hF : SelfDual B (if p ∈ S then A p else L) := by split_ifs with h2; exacts [hA p h2, hL]
  refine ⟨m, hm, hF _ fun y hy => ?_⟩
  obtain ⟨z, hz⟩ := hx _ (h1 y hy)
  exact ⟨z, by rw [← hz, map_nsmul, map_nsmul, LinearMap.smul_apply]⟩

/-! ## The bundle -/

theorem glue_dual {m n : ℕ} {A : AddSubgroup (Fin m → ℚ)} {C : AddSubgroup (Fin n → ℚ)} (hA : SelfDual (halfDot m) A) (hC : SelfDual (halfDot n) C) : SelfDual (halfDot (m + n)) (glue A C) := by
  intro x hx
  refine mem_glue.2 ⟨hA _ fun y hy => ?_, hC _ fun y hy => ?_⟩
  · obtain ⟨z, hz⟩ := hx (Fin.append y 0) (append_mem_glue.2 ⟨hy, C.zero_mem⟩)
    refine ⟨z, ?_⟩
    rw [halfDot_split, restrL_append, restrR_append, map_zero, add_zero] at hz; exact hz
  · obtain ⟨z, hz⟩ := hx (Fin.append 0 y) (append_mem_glue.2 ⟨A.zero_mem, hy⟩)
    refine ⟨z, ?_⟩
    rw [halfDot_split, restrL_append, restrR_append, map_zero, zero_add] at hz; exact hz

theorem e8_selfDual : SelfDual (halfDot 8) e8 := fun x hx => RH.WittEight.e8_dual x fun y hy => by
  obtain ⟨z, hz⟩ := hx y hy
  exact ⟨z, by rw [halfDot_apply] at hz; linarith⟩

/-- **The bundle `E8^{k+1}` is self-dual.** -/
theorem e8Rung_dual : ∀ k, SelfDual (halfDot (8 * (k + 1))) (e8Rung k)
  | 0 => e8_selfDual
  | k + 1 => glue_dual (e8Rung_dual k) e8_selfDual

variable (k : ℕ)

theorem rungMany_dual (hS : ∀ p ∈ S, p.Prime) : SelfDual (halfDot (8 * (k + 1))) (rungMany k S) :=
  dual_many (fam_rung k hS) (e8Rung_dual k) fun p hp => by
    rw [rungLeg_eq k (hS p hp)]
    exact dual_L' _ (by rw [rungStep_L]; exact e8Rung_dual k)

/-- **With any legs on it the bundle is even unimodular**, at every rank `8(k + 1)`. -/
theorem rungMany_evenUnimodular (hS : ∀ p ∈ S, p.Prime) :
    RH.AbsoluteShtuka.IsIntegral (halfDot (8 * (k + 1))) (rungMany k S) ∧ RH.AbsoluteShtuka.IsEven (halfDot (8 * (k + 1))) (rungMany k S) ∧ SelfDual (halfDot (8 * (k + 1))) (rungMany k S) :=
  ⟨rung_integral k hS, rung_even k hS, rungMany_dual k hS⟩

/-- **Put any set of legs on `E8` and it is `E8` again.** -/
theorem rungMany_eight (hS : ∀ p ∈ S, p.Prime) : RH.D16Rung.IsIsom (rungMany 0 S) e8 := by
  obtain ⟨h1, h2, h3⟩ := rungMany_evenUnimodular 0 hS
  refine RH.WittEight.mordellRank8 (A := rungMany 0 S) (fun x hx y hy => ?_) (fun x hx => ?_) fun x hx => h3 x fun y hy => ?_
  · obtain ⟨t, ht⟩ := h1 x hx y hy; exact ⟨t, by rw [halfDot_apply] at ht; linarith⟩
  · obtain ⟨t, ht⟩ := h2 x hx; exact ⟨t, by rw [halfDot_apply] at ht; linarith⟩
  · obtain ⟨t, ht⟩ := hx y hy; exact ⟨t, by rw [halfDot_apply, ht]; ring⟩

end RH.EveryLeg

end

#print axioms RH.EveryLeg.dual_L'
#print axioms RH.EveryLeg.rungMany_evenUnimodular
#print axioms RH.EveryLeg.rungMany_eight
