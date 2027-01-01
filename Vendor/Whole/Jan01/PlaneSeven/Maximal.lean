import Vendor.Whole.Jan01.PlaneSeven.Loop
import Vendor.Whole.Dec15.CdData.RamifiedExactly
import Vendor.Whole.Dec14.CdBalance.CdGammaTwo
import Vendor.Nov06.MaximalLam1
import Vendor.Whole.Dec31.RootTriangle.DeuringNodes

/-!
# The network's cell 12 is the full symmetry ring of a curve, and its two loops are the golden Frobenius

Tom, 2027-01-01: "chase this and keep working".

**Used by name.** `RH.RootTriangle.deuring` (Deuring's theorem from the tree's Fermat inputs: every maximal order of the algebra ramified at `p` and infinity is the
endomorphism ring of a supersingular curve), `RH.CdData.isDefiniteRamifiedExactlyAt_of_aniso_iff`, `RH.CdBalance.trd_nrd_int_gen`,
`RH.MaximalLam1.isIntegral_of_isOrder_vendored`, and `Loop.lean`.

**Proved here.**
* `ramified`: the quaternion algebra `(−7, −167)` over `ℚ` is definite and ramified exactly at 167.
* **`cell_twelve_maximal`**: the lattice of cell 12 (`RH.LevelTheta.Gz 12`), as the ring `O12`, is a maximal order of it. The arithmetic: `167 ∣ 7v² + w²` forces
  `167 ∣ v` and `167 ∣ w`, since `−7` is not a square modulo 167.
* **`cell_twelve_ring`**, no hypothesis: in characteristic 167 there is a supersingular curve whose endomorphism ring is exactly the lattice of cell 12. It has an
  endomorphism of degree 2, and **each endomorphism of degree 2, up to its sign, solves `f² + f + 2 = 0`**, the golden Frobenius polynomial of `B₂(167)`.

**Not here.** That this curve is `cm7` (`j = −3375`). Both have an endomorphism with the same equation, and the network puts cell 12 at `j = −3375`
(`RH.SupersingularJ`); the last step needs that a loop of degree 2 puts `j` on the diagonal of `Φ₂` (`phi2_diag`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneSeven

open QuaternionAlgebra RH.LevelTheta RH.AlphaDigits
open scoped Quaternion

/-! ## The algebra -/

theorem not_square_neg_seven : ∀ r : ZMod 167, r ^ 2 ≠ -7 := by decide +kernel

theorem aniso_167 (s t : ZMod 167) (h : s ^ 2 + 7 * t ^ 2 = 0) : s = 0 ∧ t = 0 := by
  have : Fact (Nat.Prime 167) := ⟨by norm_num⟩
  have ht : t = 0 := by
    by_contra ht
    refine not_square_neg_seven (s / t) ?_
    field_simp
    linear_combination h
  subst ht
  exact ⟨pow_eq_zero_iff (two_ne_zero) |>.1 (by simpa using h), rfl⟩

/-- **The algebra `(−7, −167)` is ramified exactly at 167 and infinity.** -/
theorem ramified : IsDefiniteRamifiedExactlyAt (-7 : ℚ) (-167) 167 := by
  have h := RH.CdData.isDefiniteRamifiedExactlyAt_of_aniso_iff (-7) (-167) 167 (by norm_num) (by norm_num) (by norm_num) ?_
  · exact_mod_cast h
  intro P hP
  constructor
  · intro h
    by_contra h167
    by_cases h2 : P = 2
    · subst h2
      obtain ⟨z, hz⟩ := RH.CdData.exists_sq_two (-7 * 1 ^ 2 + -167 * 0 ^ 2 - -7 * -167 * 0 ^ 2) (by norm_num)
      exact RH.CdData.not_aniso_of_int_sq (-7) (-167) 1 0 0 z hz (by norm_num) h
    by_cases h7 : P = 7
    · subst h7
      obtain ⟨z, hz⟩ := RH.CdData.exists_sq_of_odd (p := 7) (by norm_num) (-7 * 0 ^ 2 + -167 * 1 ^ 2 - -7 * -167 * 0 ^ 2) (by norm_num)
      exact RH.CdData.not_aniso_of_int_sq (-7) (-167) 0 1 0 z hz (by norm_num) h
    exact RH.CdData.not_aniso_odd h2 (-7) (-167) (RH.CdData.not_dvd_neg_of_ne 7 (by norm_num) h7) (RH.CdData.not_dvd_neg_of_ne 167 (by norm_num) h167) h
  · rintro rfl
    have := RH.CdData.aniso_of_nonresidue (p := 167) 7 (fun s t h => aniso_167 s t (by push_cast at h; exact h))
    push_cast at this ⊢
    exact this

/-! ## The order -/

theorem emb_zsmul (n : ℤ) (x : Fin 4 → ℤ) : emb (n • x) = n • emb x := by
  ext <;> simp [emb] <;> ring

/-- The lattice of cell 12 in the algebra, as a linear map. -/
def embL : (Fin 4 → ℤ) →ₗ[ℤ] ℍ[ℚ, -7, -167] where
  toFun := emb
  map_add' := emb_add
  map_smul' := emb_zsmul

/-- **The ring of cell 12.** -/
def O12 : Submodule ℤ ℍ[ℚ, -7, -167] := LinearMap.range embL

theorem mem_O12 {q : ℍ[ℚ, -7, -167]} : q ∈ O12 ↔ ∃ x, emb x = q := LinearMap.mem_range

theorem isOrder_O12 : IsOrder O12 where
  one_mem := mem_O12.2 ⟨_, emb_one⟩
  mul_mem := by
    rintro a b ha hb
    obtain ⟨x, rfl⟩ := mem_O12.1 ha
    obtain ⟨y, rfl⟩ := mem_O12.1 hb
    exact mem_O12.2 ⟨_, (emb_mul x y).symm⟩
  spanTop := by
    refine top_unique fun q _ => ?_
    have h : ∀ x, emb x ∈ Submodule.span ℚ (O12 : Set ℍ[ℚ, -7, -167]) := fun x => Submodule.subset_span (mem_O12.2 ⟨x, rfl⟩)
    have e : q = (-q.re - q.imI + q.imJ + q.imK) • emb ![1, 0, 0, 0] + (2 * q.imI - 2 * q.imK) • emb ![0, 1, 0, 0] +
        (-q.imJ - 7 * q.imK) • emb ![0, 0, 1, 0] + (-2 * q.imJ) • emb ![0, 0, 0, 1] := by
      ext <;> simp [emb] <;> ring
    rw [e]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (h _)) (Submodule.smul_mem _ _ (h _))) (Submodule.smul_mem _ _ (h _))) (Submodule.smul_mem _ _ (h _))
  fg := by
    rw [O12, LinearMap.range_eq_map]
    exact Submodule.FG.map _ Module.Finite.fg_top

theorem dvd_of_norm {v w : ℤ} (h : (167 : ℤ) ∣ 7 * v ^ 2 + w ^ 2) : (167 : ℤ) ∣ v ∧ (167 : ℤ) ∣ w := by
  have hz : ((w : ZMod 167)) ^ 2 + 7 * ((v : ZMod 167)) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 167).2 h
    push_cast at this
    linear_combination this
  obtain ⟨h1, h2⟩ := aniso_167 _ _ hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 167).1 h2, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 167).1 h1⟩

/-- **The arithmetic of maximality**: whole traces against the basis and a whole norm put an element in the lattice. -/
theorem coords_twelve {a b c d : ℚ} {t0 t1 t2 t3 n : ℤ} (h0 : 2 * a = t0) (h1 : -a - 7 * b = t1) (h2 : 2 * b + 334 * d = t2)
    (h3 : -a - b + 167 * c - 167 * d = t3) (hn : a ^ 2 + 7 * b ^ 2 + 167 * c ^ 2 + 1169 * d ^ 2 = n) :
    ∃ z0 z1 z2 z3 : ℤ, a = -z0 - z1 / 2 - z3 / 2 ∧ b = z1 / 2 - z2 / 7 + z3 / 14 ∧ c = -z3 / 2 ∧ d = -z2 / 7 + z3 / 14 := by
  have ea : a = t0 / 2 := by linarith
  have eb : b = -((t0 + 2 * t1 : ℤ) : ℚ) / 14 := by push_cast; linarith
  have ed : d = ((7 * t2 + t0 + 2 * t1 : ℤ) : ℚ) / 2338 := by push_cast; linarith
  have ec : c = ((2 * t3 + t0 + t2 : ℤ) : ℚ) / 334 := by push_cast; linarith
  have hE : 1169 * t0 ^ 2 + 167 * (t0 + 2 * t1) ^ 2 + 7 * (2 * t3 + t0 + t2) ^ 2 + (7 * t2 + t0 + 2 * t1) ^ 2 = 4676 * n := by
    have : ((1169 * t0 ^ 2 + 167 * (t0 + 2 * t1) ^ 2 + 7 * (2 * t3 + t0 + t2) ^ 2 + (7 * t2 + t0 + 2 * t1) ^ 2 : ℤ) : ℚ) = ((4676 * n : ℤ) : ℚ) := by
      rw [ea, eb, ec, ed] at hn
      push_cast at hn ⊢
      linear_combination 4676 * hn
    exact_mod_cast this
  obtain ⟨⟨V, hV⟩, ⟨W, hW⟩⟩ := dvd_of_norm (v := 2 * t3 + t0 + t2) (w := 7 * t2 + t0 + 2 * t1) ⟨28 * n - 7 * t0 ^ 2 - (t0 + 2 * t1) ^ 2, by linarith⟩
  obtain ⟨z2, hz2⟩ : ∃ z2 : ℤ, V + W = -2 * z2 := ⟨-((V + W) / 2), by omega⟩
  obtain ⟨z1, hz1⟩ : ∃ z1 : ℤ, t0 + 2 * t1 + W = -7 * z1 := ⟨-((t0 + 2 * t1 + W) / 7), by omega⟩
  obtain ⟨z0, hz0⟩ : ∃ z0 : ℤ, t0 + z1 - V = -2 * z0 := ⟨-((t0 + z1 - V) / 2), by omega⟩
  have q2 : (V : ℚ) + W = -2 * z2 := by exact_mod_cast hz2
  have q1 : (t0 : ℚ) + 2 * t1 + W = -7 * z1 := by exact_mod_cast hz1
  have q0 : (t0 : ℚ) + z1 - V = -2 * z0 := by exact_mod_cast hz0
  rw [hV] at ec
  rw [hW] at ed
  push_cast at eb ec ed
  refine ⟨z0, z1, z2, -V, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith

/-- **Cell 12 is a maximal order.** -/
theorem cell_twelve_maximal : IsMaximalOrder O12 := by
  refine ⟨isOrder_O12, fun Λ hΛ hle => le_antisymm (fun x hx => ?_) hle⟩
  have hint : ∀ y ∈ Λ, (∃ m : ℤ, 2 * y.re = m) ∧ ∃ m : ℤ, nrd y = m := fun y hy =>
    RH.CdBalance.trd_nrd_int_gen y (RH.MaximalLam1.isIntegral_of_isOrder_vendored hΛ hy)
  have hm : ∀ z, x * emb z ∈ Λ := fun z => hΛ.mul_mem hx (hle (mem_O12.2 ⟨z, rfl⟩))
  obtain ⟨⟨t0, ht0⟩, ⟨n, hn⟩⟩ := hint x hx
  obtain ⟨⟨t1, ht1⟩, -⟩ := hint _ (hm ![0, 1, 0, 0])
  obtain ⟨⟨t2, ht2⟩, -⟩ := hint _ (hm ![0, 0, 1, 0])
  obtain ⟨⟨t3, ht3⟩, -⟩ := hint _ (hm ![0, 0, 0, 1])
  simp [emb] at ht1 ht2 ht3
  simp only [nrd] at hn
  obtain ⟨z0, z1, z2, z3, h0, h1, h2, h3⟩ := coords_twelve (a := x.re) (b := x.imI) (c := x.imJ) (d := x.imK) ht0
    (t1 := t1) (by rw [← ht1]; ring) (t2 := t2) (by rw [← ht2]; ring) (t3 := t3) (by rw [← ht3]; ring) (n := n) (by rw [← hn]; ring)
  refine mem_O12.2 ⟨![z0, z1, z2, z3], ?_⟩
  ext
  · rw [h0]; simp [emb]
  · rw [h1]; simp [emb]
  · rw [h2]; simp [emb]
  · rw [h3]; simp [emb]

/-! ## The curve -/

theorem nrd_emb (x : Fin 4 → ℤ) : nrd (emb x) = ((qfZ 12 x : ℤ) : ℚ) / 2 := by
  rw [qf_twelve]
  simp only [nrd, emb]
  push_cast
  ring

/-- **The cell 12 of the network is the full endomorphism ring of a supersingular curve, and its loops are the golden Frobenius.** In characteristic 167 there is a
curve whose endomorphism ring is the lattice of cell 12; it has endomorphisms of degree 2, and each of them, or its negative, solves `f² + f + 2 = 0`. -/
theorem cell_twelve_ring {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] [Fact (Nat.Prime 167)] [CharP κ 167] [Algebra (ZMod 167) κ]
    [Algebra.IsAlgebraic (ZMod 167) κ] :
    ∃ (X : WeierstrassCurve κ) (_ : X.IsElliptic), (∀ P : X.toAffine.Point, 167 • P = 0 → P = 0) ∧
      ∃ θ : ↥(WeierstrassCurve.rationalEndSubring κ X) →+* ℍ[ℚ, -7, -167], Function.Injective θ ∧ Set.range θ = (O12 : Set ℍ[ℚ, -7, -167]) ∧
        (∃ f, nrd (θ f) = 2) ∧ ∀ f, nrd (θ f) = 2 → f * f + f + 2 = 0 ∨ (-f) * (-f) + (-f) + 2 = 0 := by
  obtain ⟨X, hX, hss, θ, hθ, hr⟩ := RH.RootTriangle.deuring (κ := κ) 167 (-7) (-167) ramified O12 cell_twelve_maximal
  refine ⟨X, hX, hss, θ, hθ, hr, ?_, fun f hf => ?_⟩
  · have hm : emb ![0, 1, 0, 0] ∈ Set.range θ := by rw [hr]; exact mem_O12.2 ⟨_, rfl⟩
    obtain ⟨f, hf⟩ := hm
    refine ⟨f, ?_⟩
    rw [hf, nrd_emb, qf_twelve]
    simp
    norm_num
  · have hm : θ f ∈ O12 := by rw [← SetLike.mem_coe, ← hr]; exact ⟨f, rfl⟩
    obtain ⟨x, hx⟩ := mem_O12.1 hm
    have hq : qfZ 12 x = 2 * 2 := by
      rw [← hx, nrd_emb] at hf
      have : ((qfZ 12 x : ℤ) : ℚ) = ((2 * 2 : ℤ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    obtain ⟨y, hy, he⟩ := loops_are_golden x ((mem_shell_iff 12 2 (by norm_num) x).2 hq)
    have cm : (((-1 : ℤ) : ℚ) : ℍ[ℚ, -7, -167]) = -1 := by ext <;> simp
    rw [rGolden_eq, cm, neg_one_mul, sub_neg_eq_add] at he
    rcases hy with rfl | rfl
    · left
      apply hθ
      rw [map_add, map_add, map_mul, map_zero, map_ofNat, ← hx]
      exact he
    · right
      apply hθ
      rw [map_add, map_add, map_mul, map_neg, map_zero, map_ofNat, ← hx, ← emb_neg]
      exact he

end RH.PlaneSeven
