import Mathlib
import Vendor.Whole.Dec24.WittRoots.AutE8Coords
import Vendor.Whole.Dec24.WittRoots.AutE8Checks

/-!
# AutE8: `|Aut(E8 ⊕ E8)| = 2 · 696729600²`

The `aut` clause of `RH.GlobalShtuka.IsGenusOfLattices` at rank 16 for the class `E8 ⊕ E8`:
`RH.WittRoots.AutE8E8 : autCard e8e8R = 2 * 696729600 ^ 2` (`RealInterface.lean`), proved here as `autE8E8`.

**The count.** Order the 16 simple roots of `E8 ⊕ E8` as the chain `0, 2, 3, 4, 1, 5, 6, 7` of each `E₈` (Mathlib's
labelling; prefixes `A₁ ⊂ A₂ ⊂ A₃ ⊂ A₄ ⊂ D₅ ⊂ E₆ ⊂ E₇ ⊂ E₈`), the first `E₈`, then the second (`v16`, `S16`). By
orbit–stabilizer (`card_stab_cons`), the order of the stabilizer of the first `k` simple roots is the size of the orbit of
the next one times the order of the stabilizer of the first `k + 1`. Each orbit is the set `F` of roots with the products
of the next simple root against the fixed ones (`level`): an isometry keeps these products, and conversely any two such
roots are joined by a certified path of reflections in roots orthogonal to the fixed ones (`reach_path`, the paths of
`AutE8Data.lean`). The orbit sizes are
* `480 = 2 · 240` for the first root (`level_zero`: the 240 roots of the first block by reflections, and the swap of the
  blocks, `swapR`);
* `56, 27, 16, 5, 4, 3, 2` within the first `E₈` (`level_lo`), a root of the second block being orthogonal to the
  first;
* `240, 56, 27, 16, 5, 4, 3, 2` within the second `E₈` (`level_hi`), a root of the first block orthogonal to all eight
  simple roots of the first being `0`;
* and an isometry fixing all 16 simple roots is the identity (`stab_top`, `fix_all`).
`2 · 240 · 56 · 27 · 16 · 5 · 4 · 3 · 2 · 240 · 56 · 27 · 16 · 5 · 4 · 3 · 2 = 2 · 696729600²`, and
`240 · 56 · 27 · 16 · 5 · 4 · 3 · 2 = 696729600 = |W(E₈)|`.

Found in the tree and used by name: see `AutE8Coords.lean` (the basis `RH.OpenAIERH.Tensor.rootB` of `cA`,
`RH.CodeLadder.rung16`, `RH.E8Hodge.roots_eq_rootList`) and `AutE8Checks.lean` (`RH.E8Hodge.rootList`).
-/

set_option autoImplicit false

namespace RH.WittRoots

open Matrix

namespace AutE8

theorem mem_R240 {a : V8} (h : bE a a = 2) : a ∈ R240 := rootList_eq ▸ mem_rootList h

theorem R240_nodup : R240.Nodup := rootList_eq ▸ RH.E8Hodge.rootList_nodup

/-! ## 1. The two blocks -/

/-- A vector of the first `E₈`. -/
def zl (a : V8) : Z := (a, 0)

/-- A vector of the second `E₈`. -/
def zr (a : V8) : Z := (0, a)

theorem bZ_zl_zl (a c : V8) : bZ (zl a) (zl c) = bE a c := by simp [bZ, zl, bE_zero_left]
theorem bZ_zr_zr (a c : V8) : bZ (zr a) (zr c) = bE a c := by simp [bZ, zr, bE_zero_left]
theorem bZ_zl_zr (a c : V8) : bZ (zl a) (zr c) = 0 := by simp [bZ, zl, zr, bE_zero_left, bE_zero_right]
theorem bZ_zr_zl (a c : V8) : bZ (zr a) (zl c) = 0 := by simp [bZ, zl, zr, bE_zero_left, bE_zero_right]

theorem zl_injective : Function.Injective zl := fun _ _ h => congrArg Prod.fst h
theorem zr_injective : Function.Injective zr := fun _ _ h => congrArg Prod.snd h

theorem sig8_root (k : ℕ) : bE (sig8 k) (sig8 k) = 2 := by
  rw [bE_eq]
  exact bEf_e8v _

/-! ## 2. The chain of the 16 simple roots -/

/-- The `k`-th simple root of `E8 ⊕ E8`: the chain of the first `E₈`, then of the second. -/
def v16 (k : ℕ) : Z := if k < 8 then zl (sig8 k) else zr (sig8 (k - 8))

/-- The first `k` simple roots, the last first. -/
def S16 : ℕ → List Z
  | 0 => []
  | k + 1 => v16 k :: S16 k

theorem S16_lo : ∀ k, k ≤ 8 → S16 k = (S8 k).map zl
  | 0, _ => rfl
  | k + 1, hk => by
    rw [show S16 (k + 1) = v16 k :: S16 k from rfl, S16_lo k (by omega),
      show S8 (k + 1) = sig8 k :: S8 k from rfl, List.map_cons, v16, if_pos (by omega)]

theorem S16_hi : ∀ k, k ≤ 8 → S16 (8 + k) = (S8 k).map zr ++ (S8 8).map zl
  | 0, _ => by
    show S16 8 = [] ++ (S8 8).map zl
    rw [List.nil_append]
    exact S16_lo 8 le_rfl
  | k + 1, hk => by
    rw [show S16 (8 + (k + 1)) = v16 (8 + k) :: S16 (8 + k) from rfl, S16_hi k (by omega),
      show S8 (k + 1) = sig8 k :: S8 k from rfl, List.map_cons, v16, if_neg (by omega),
      show 8 + k - 8 = k by omega, List.cons_append]

/-! ## 3. The levels -/

/-- **The first level**: the orbit of the first simple root is all 480 roots. -/
theorem level_zero (hends : (paths8 0).map (endpt (sig8 0)) = F8 0)
    (hchain : (paths8 0).all (chainB (S8 0) (sig8 0) (sig8 0)) = true) :
    Nat.card (stabZ (S16 0)) = ((F8 0).length + (F8 0).length) * Nat.card (stabZ (S16 1)) := by
  have hvv : bZ (zl (sig8 0)) (zl (sig8 0)) = 2 := by rw [bZ_zl_zl, sig8_root]
  have hroot : ∀ a ∈ F8 0, bE a a = 2 := fun a ha => ((condB_iff _ _ _).1 (List.mem_filter.1 ha).2).1
  have hF : ((F8 0).map zl ++ (F8 0).map zr).Nodup := by
    refine List.nodup_append.2 ⟨(R240_nodup.filter _).map zl_injective, (R240_nodup.filter _).map zr_injective,
      fun x hx y hy hxy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
    have h0 : a = 0 := congrArg Prod.fst hxy
    have := hroot a ha
    rw [h0, bE_zero_left] at this
    exact absurd this (by norm_num)
  have hcl : ∀ a, condB (S8 0) (sig8 0) a = true → condZ [] (zl (sig8 0)) (zl a) := fun a h =>
    ⟨by rw [bZ_zl_zl]; exact ((condB_iff _ _ _).1 h).1, fun _ hs => absurd hs List.not_mem_nil⟩
  have hcr : ∀ a, condB (S8 0) (sig8 0) a = true → condZ [] (zl (sig8 0)) (zr a) := fun a h =>
    ⟨by rw [bZ_zr_zr]; exact ((condB_iff _ _ _).1 h).1, fun _ hs => absurd hs List.not_mem_nil⟩
  have hin : ∀ a, bE a a = 2 → a ∈ F8 0 := fun a h =>
    List.mem_filter.2 ⟨mem_R240 h, (condB_iff _ _ _).2 ⟨h, fun _ hs => absurd hs List.not_mem_nil⟩⟩
  have hmem : ∀ z, condZ [] (zl (sig8 0)) z ↔ z ∈ (F8 0).map zl ++ (F8 0).map zr := by
    intro z
    constructor
    · intro hc
      rcases root_split hc.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hz : z = zl z.1 := Prod.ext rfl h2
        rw [hz]
        exact List.mem_append_left _ (List.mem_map_of_mem (hin _ h1))
      · have hz : z = zr z.2 := Prod.ext h1 rfl
        rw [hz]
        exact List.mem_append_right _ (List.mem_map_of_mem (hin _ h2))
    · intro hz
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
        exact hcl a (List.mem_filter.1 ha).2
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
        exact hcr a (List.mem_filter.1 ha).2
  have hreach : ∀ z ∈ (F8 0).map zl ++ (F8 0).map zr, Reach [] (zl (sig8 0)) z := by
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
      rw [← hends] at ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      exact reach_path hvv zl bZ_zl_zl (S8 0) (sig8 0) hcl p (sig8 0) (reach_self _ _)
        (List.all_eq_true.1 hchain p hp)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
      rw [← hends] at ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      have hsw : Reach [] (zl (sig8 0)) (zr (sig8 0)) :=
        MulAction.mem_orbit_iff.2 ⟨⟨swapR, swapR_mem⟩, swapR_toR (zl (sig8 0))⟩
      exact reach_path hvv zr bZ_zr_zr (S8 0) (sig8 0) hcr p (sig8 0) hsw (List.all_eq_true.1 hchain p hp)
  have h := level hvv ((F8 0).map zl ++ (F8 0).map zr) hF hmem hreach
  simp only [List.length_append, List.length_map] at h
  have hv0 : v16 0 = zl (sig8 0) := if_pos (by norm_num)
  rw [show S16 1 = v16 0 :: S16 0 from rfl, hv0, show S16 0 = [] from rfl]
  exact h

/-- **A level inside the first `E₈`.** -/
theorem level_lo (k : ℕ) (hk : k < 8) (hconn : ∃ s ∈ S8 k, bEf (sig8 k) s ≠ 0)
    (hends : (paths8 k).map (endpt (sig8 k)) = F8 k)
    (hchain : (paths8 k).all (chainB (S8 k) (sig8 k) (sig8 k)) = true) :
    Nat.card (stabZ (S16 k)) = (F8 k).length * Nat.card (stabZ (S16 (k + 1))) := by
  have hv : v16 k = zl (sig8 k) := if_pos hk
  have hS : S16 k = (S8 k).map zl := S16_lo k hk.le
  have hvv : bZ (zl (sig8 k)) (zl (sig8 k)) = 2 := by rw [bZ_zl_zl, sig8_root]
  have hcl : ∀ a, condZ ((S8 k).map zl) (zl (sig8 k)) (zl a) ↔ condB (S8 k) (sig8 k) a = true := by
    intro a
    rw [condB_iff]
    simp only [condZ, bZ_zl_zl, List.forall_mem_map]
  have hmem : ∀ z, condZ ((S8 k).map zl) (zl (sig8 k)) z ↔ z ∈ (F8 k).map zl := by
    intro z
    constructor
    · intro hc
      rcases root_split hc.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hz : z = zl z.1 := Prod.ext rfl h2
        rw [hz] at hc ⊢
        exact List.mem_map_of_mem (List.mem_filter.2 ⟨mem_R240 h1, (hcl z.1).1 hc⟩)
      · exfalso
        obtain ⟨s, hs, hne⟩ := hconn
        have hz : z = zr z.2 := Prod.ext h1 rfl
        have := hc.2 (zl s) (List.mem_map_of_mem hs)
        rw [hz, bZ_zr_zl, bZ_zl_zl, bE_eq] at this
        exact hne this.symm
    · intro hz
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
      exact (hcl a).2 (List.mem_filter.1 ha).2
  have hreach : ∀ z ∈ (F8 k).map zl, Reach ((S8 k).map zl) (zl (sig8 k)) z := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
    rw [← hends] at ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    exact reach_path hvv zl bZ_zl_zl (S8 k) (sig8 k) (fun a h => (hcl a).2 h) p (sig8 k) (reach_self _ _)
      (List.all_eq_true.1 hchain p hp)
  have h := level hvv ((F8 k).map zl) ((R240_nodup.filter _).map zl_injective) hmem hreach
  rw [List.length_map] at h
  rw [show S16 (k + 1) = v16 k :: S16 k from rfl, hv, hS]
  exact h

/-- **A level inside the second `E₈`.** -/
theorem level_hi (k : ℕ) (hk : k < 8) (hends : (paths8 k).map (endpt (sig8 k)) = F8 k)
    (hchain : (paths8 k).all (chainB (S8 k) (sig8 k) (sig8 k)) = true) :
    Nat.card (stabZ (S16 (8 + k))) = (F8 k).length * Nat.card (stabZ (S16 (8 + k + 1))) := by
  have hv : v16 (8 + k) = zr (sig8 k) := by
    rw [v16, if_neg (by omega), show 8 + k - 8 = k by omega]
  have hS : S16 (8 + k) = (S8 k).map zr ++ (S8 8).map zl := S16_hi k hk.le
  have hvv : bZ (zr (sig8 k)) (zr (sig8 k)) = 2 := by rw [bZ_zr_zr, sig8_root]
  have hcr : ∀ a, condZ ((S8 k).map zr ++ (S8 8).map zl) (zr (sig8 k)) (zr a) ↔
      condB (S8 k) (sig8 k) a = true := by
    intro a
    rw [condB_iff]
    simp only [condZ, List.forall_mem_append, List.forall_mem_map, bZ_zr_zr, bZ_zr_zl, implies_true,
      and_true]
  have hmem : ∀ z, condZ ((S8 k).map zr ++ (S8 8).map zl) (zr (sig8 k)) z ↔ z ∈ (F8 k).map zr := by
    intro z
    constructor
    · intro hc
      rcases root_split hc.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso
        have hz : z = zl z.1 := Prod.ext rfl h2
        have h0 : z.1 = 0 := eq_zero_of_orth fun j => by
          have := hc.2 (zl (e8v j)) (List.mem_append_right _ (List.mem_map_of_mem (S8_all j)))
          rwa [hz, bZ_zl_zl, bZ_zr_zl] at this
        rw [h0, bE_zero_left] at h1
        exact absurd h1 (by norm_num)
      · have hz : z = zr z.2 := Prod.ext h1 rfl
        rw [hz] at hc ⊢
        exact List.mem_map_of_mem (List.mem_filter.2 ⟨mem_R240 h2, (hcr z.2).1 hc⟩)
    · intro hz
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
      exact (hcr a).2 (List.mem_filter.1 ha).2
  have hreach : ∀ z ∈ (F8 k).map zr, Reach ((S8 k).map zr ++ (S8 8).map zl) (zr (sig8 k)) z := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
    rw [← hends] at ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    exact reach_path hvv zr bZ_zr_zr (S8 k) (sig8 k) (fun a h => (hcr a).2 h) p (sig8 k) (reach_self _ _)
      (List.all_eq_true.1 hchain p hp)
  have h := level hvv ((F8 k).map zr) ((R240_nodup.filter _).map zr_injective) hmem hreach
  rw [List.length_map] at h
  rw [show S16 (8 + k + 1) = v16 (8 + k) :: S16 (8 + k) from rfl, hv, hS]
  exact h

/-- **The last level**: an isometry of `E8 ⊕ E8` fixing its 16 simple roots is the identity. -/
theorem stab_top : Nat.card (stabZ (S16 16)) = 1 := by
  apply card_stab_of_eq_bot
  intro g hg
  have hg' : g ∈ stabZ (S16 (8 + 8)) := hg
  rw [S16_hi 8 le_rfl] at hg'
  have hfix := (mem_stabZ.1 hg').2
  exact fix_all (fun j => hfix _ (List.mem_append_right _ (List.mem_map_of_mem (S8_all j))))
    (fun j => hfix _ (List.mem_append_left _ (List.mem_map_of_mem (S8_all j))))

end AutE8

open AutE8 in
/-- **`|Aut(E8 ⊕ E8)| = 2 · 696729600²`**: the isometries of `ℝ¹⁶` carrying `E8 ⊕ E8` (`e8e8R`, the real points of
Construction A of Hamming ⊕ Hamming) onto itself number `2 · 696729600²`. -/
theorem autE8E8 : AutE8E8 := by
  show autCard e8e8R = 2 * 696729600 ^ 2
  have h0 : autCard e8e8R = Nat.card (stabZ (S16 0)) := by
    rw [autCard_eq, ← stabL_nil]
    rfl
  have l0 := level_zero ends0 chain0
  have l1 := level_lo 1 (by norm_num) (conn 1 (by decide)) ends1 chain1
  have l2 := level_lo 2 (by norm_num) (conn 2 (by decide)) ends2 chain2
  have l3 := level_lo 3 (by norm_num) (conn 3 (by decide)) ends3 chain3
  have l4 := level_lo 4 (by norm_num) (conn 4 (by decide)) ends4 chain4
  have l5 := level_lo 5 (by norm_num) (conn 5 (by decide)) ends5 chain5
  have l6 := level_lo 6 (by norm_num) (conn 6 (by decide)) ends6 chain6
  have l7 := level_lo 7 (by norm_num) (conn 7 (by decide)) ends7 chain7
  have h8 := level_hi 0 (by norm_num) ends0 chain0
  have h9 := level_hi 1 (by norm_num) ends1 chain1
  have h10 := level_hi 2 (by norm_num) ends2 chain2
  have h11 := level_hi 3 (by norm_num) ends3 chain3
  have h12 := level_hi 4 (by norm_num) ends4 chain4
  have h13 := level_hi 5 (by norm_num) ends5 chain5
  have h14 := level_hi 6 (by norm_num) ends6 chain6
  have h15 := level_hi 7 (by norm_num) ends7 chain7
  simp only [Nat.reduceAdd] at l1 l2 l3 l4 l5 l6 l7 h8 h9 h10 h11 h12 h13 h14 h15
  rw [h0, l0, l1, l2, l3, l4, l5, l6, l7, h8, h9, h10, h11, h12, h13, h14, h15, stab_top, len0, len1, len2, len3,
    len4, len5, len6, len7]
  norm_num

end RH.WittRoots

#print axioms RH.WittRoots.AutE8.autCard_eq_of_isometric
#print axioms RH.WittRoots.AutE8.level_zero
#print axioms RH.WittRoots.AutE8.level_lo
#print axioms RH.WittRoots.AutE8.level_hi
#print axioms RH.WittRoots.AutE8.stab_top
#print axioms RH.WittRoots.autE8E8
