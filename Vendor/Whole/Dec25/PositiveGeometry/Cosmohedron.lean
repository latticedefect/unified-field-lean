import Vendor.Whole.Dec25.PositiveGeometry.CosmohedronPoints
import Vendor.Whole.Dec25.PositiveGeometry.PolyhedronFaces

/-!
# The cosmohedron is a polytope, and its faces are the Matryoshkas

Tom, 2026-12-25: "now prove the cosmohedron as a polytope".

Arkani-Hamed, Figueiredo, Vazão proposed the cosmohedron as the polytope of the cosmological wavefunction (arXiv:2412.19881); its face structure is the main
theorem of Ardila-Mantilla, Arkani-Hamed, Figueiredo, Vazão, arXiv:2603.03425 (Theorem 1.1 and its §4). Here it is proved for the inequality description of
the second paper with `a = 1` and `b(P) = t(n − t)` (`cosmohedron n ε`, in `CosmohedronPoints`), for every `n ≥ 1` and `0 < ε < 1/(n + 2)⁵`.

* **`cosmohedron_eq_convexHull`**: it is the convex hull of finitely many points: a polytope.
* **`cosmohedron_faces`**: its nonempty exposed faces, ordered by inclusion, are the Matryoshkas of the `(n + 2)`-gon ordered by containment, reversed. The
  face of `M` is the set of the points at which the inequality of every subdivision made of polygons of `M` is an equality.
* `exists_strict`: some point satisfies every inequality of a nonempty set of chords strictly, so the polytope fills its hyperplane.

**How the proof goes.** It is not the paper's, which builds the normal fan and compares neighbouring vertices. With this `b` the correction term counts
separated pairs (`sum_bfun`), so the slack of the inequalities is modular up to the algebra of sets (`slack_modular`). The tight sets at a point are
therefore closed under union and intersection (`tight_union_inter`), and split along a chord they contain (`tight_split`). Two tight sets never cross, for small
`ε` (`union_nonCrossing`): that is the associahedron's inequality `X_c + X_d = X_{c∪d} + X_{c∩d} + (positive)`. The smallest tight set with a given chord
orders the chords, the order gives a weight, and the tight sets are the family of the weight (`exists_weight`). So a point has a Matryoshka
(`Matryoshka.lean`), and every Matryoshka has a point (`exists_point`). The rest is `Polyhedron.facesIso`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PositiveGeometry.Cosmo

open Finset

section Points

variable {n : ℕ} {ε : ℝ} {x : Fin n → ℝ}

/-- `A` is a set of non-crossing diagonals whose inequality is an equality at `x`. -/
def T (ε : ℝ) (x : Fin n → ℝ) (A : Finset Chord) : Prop := A ⊆ diagonals n ∧ NonCrossing A ∧ slack ε x A = 0

/-- The slack is modular, up to the pairs that both sets separate and their intersection does not. -/
theorem slack_modular (ε : ℝ) (x : Fin n → ℝ) (A B : Finset Chord) : slack ε x A + slack ε x B =
    slack ε x (A ∪ B) + slack ε x (A ∩ B) + ε * (((sepSet n A ∩ sepSet n B).card : ℝ) - (sepSet n (A ∩ B)).card) := by
  have h1 := sum_union_inter (s₁ := A) (s₂ := B) (f := XX x)
  have h2 : ((sepSet n A ∪ sepSet n B).card : ℝ) + (sepSet n A ∩ sepSet n B).card = (sepSet n A).card + (sepSet n B).card := by
    exact_mod_cast card_union_add_card_inter _ _
  unfold slack
  rw [sepSet_union]
  linear_combination -h1 - ε * h2

theorem sepSet_inter_subset (A B : Finset Chord) : sepSet n (A ∩ B) ⊆ sepSet n A ∩ sepSet n B :=
  subset_inter (sepSet_mono inter_subset_left) (sepSet_mono inter_subset_right)

/-- **Uncrossing**: tight sets are closed under union and intersection, and a pair separated by both is separated by the intersection. -/
theorem tight_union_inter (hε : 0 < ε) (hx : ∀ A ⊆ diagonals n, NonCrossing A → 0 ≤ slack ε x A) {A B : Finset Chord} (hA : T ε x A)
    (hB : T ε x B) (h : NonCrossing (A ∪ B)) : T ε x (A ∪ B) ∧ T ε x (A ∩ B) ∧ sepSet n (A ∩ B) = sepSet n A ∩ sepSet n B := by
  have hUd : A ∪ B ⊆ diagonals n := union_subset hA.1 hB.1
  have hId : A ∩ B ⊆ diagonals n := inter_subset_left.trans hA.1
  have hInc : NonCrossing (A ∩ B) := hA.2.1.mono inter_subset_left
  have h1 := slack_modular ε x A B
  rw [hA.2.2, hB.2.2] at h1
  have h2 := hx _ hUd h
  have h3 := hx _ hId hInc
  have h4 : ((sepSet n (A ∩ B)).card : ℝ) ≤ (sepSet n A ∩ sepSet n B).card := by
    exact_mod_cast card_le_card (sepSet_inter_subset A B)
  have h5 : 0 ≤ ε * (((sepSet n A ∩ sepSet n B).card : ℝ) - (sepSet n (A ∩ B)).card) := mul_nonneg hε.le (sub_nonneg.2 h4)
  refine ⟨⟨hUd, h, by linarith⟩, ⟨hId, hInc, by linarith⟩, ?_⟩
  have h6 : ε * (((sepSet n A ∩ sepSet n B).card : ℝ) - (sepSet n (A ∩ B)).card) = 0 := by linarith
  have h7 := sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left hε.ne')
  exact eq_of_subset_of_card_le (sepSet_inter_subset A B) (by exact_mod_cast h7.le)

/-- **Splitting along a chord**: between two nested tight sets, the smaller with the chord `E`, the chords of the larger under `E` can be added alone, and so can
the others. -/
theorem tight_split (hx : ∀ A ⊆ diagonals n, NonCrossing A → 0 ≤ slack ε x A) {A B : Finset Chord} (hA : T ε x A)
    (hB : T ε x B) (hAB : A ⊆ B) {E : Chord} (hE : E ∈ A) :
    T ε x (A ∪ B.filter fun c => Sub c E) ∧ T ε x (A ∪ B.filter fun c => ¬ Sub c E) := by
  set P := A ∪ B.filter fun c => Sub c E with hP
  set Q := A ∪ B.filter fun c => ¬ Sub c E with hQ
  have hPB : P ⊆ B := union_subset hAB (filter_subset _ _)
  have hQB : Q ⊆ B := union_subset hAB (filter_subset _ _)
  have hU : P ∪ Q = B := by
    ext c
    simp only [hP, hQ, mem_union, mem_filter]
    constructor
    · rintro ((h | h) | (h | h))
      · exact hAB h
      · exact h.1
      · exact hAB h
      · exact h.1
    · intro h
      by_cases h1 : Sub c E
      · exact Or.inl (Or.inr ⟨h, h1⟩)
      · exact Or.inr (Or.inr ⟨h, h1⟩)
  have hI : P ∩ Q = A := by
    ext c
    simp only [hP, hQ, mem_inter, mem_union, mem_filter]
    constructor
    · rintro ⟨h | h, h' | h'⟩
      · exact h
      · exact h
      · exact h'
      · exact absurd h.2 h'.2
    · exact fun h => ⟨Or.inl h, Or.inl h⟩
  have hsep : sepSet n P ∩ sepSet n Q = sepSet n A := by
    refine Subset.antisymm (fun p hp => ?_) (subset_inter (sepSet_mono subset_union_left) (sepSet_mono subset_union_left))
    obtain ⟨hp1, hp2⟩ := mem_inter.1 hp
    obtain ⟨hpl, c, hc, hcs⟩ := mem_sepSet.1 hp1
    obtain ⟨_, d, hd, hds⟩ := mem_sepSet.1 hp2
    refine mem_sepSet.2 ⟨hpl, ?_⟩
    rcases mem_union.1 hc with hcA | hcB
    · exact ⟨c, hcA, hcs⟩
    rcases mem_union.1 hd with hdA | hdB
    · exact ⟨d, hdA, hds⟩
    obtain ⟨hcB, hcE⟩ := mem_filter.1 hcB
    obtain ⟨hdB, hdE⟩ := mem_filter.1 hdB
    have hEB := hAB hE
    have key : ∀ u v, In c u → Sep d u v → ¬ In c v → ¬ (In E u ∧ In E v) := by
      rintro u v _ hduv _ ⟨h1, h2⟩
      have h3 : ∀ z z', In E z → In E z' → In d z → In d z' := by
        intro z z' hz hz' hdz
        rcases sub_or_sub (hB.2.1 d hdB E hEB) (hB.2.1 E hEB d hdB) hdz hz with h4 | h4
        · exact absurd h4 hdE
        · exact hz'.of_sub h4
      exact hduv ⟨h3 u v h1 h2, h3 v u h2 h1⟩
    refine ⟨E, hE, ?_⟩
    by_cases hu : In c p.1
    · have hv : ¬ In c p.2 := fun h => hcs ⟨fun _ => h, fun _ => hu⟩
      intro h
      exact key p.1 p.2 hu hds hv ⟨hu.of_sub hcE, h.1 (hu.of_sub hcE)⟩
    · have hv : In c p.2 := by
        by_contra h
        exact hcs ⟨fun h1 => absurd h1 hu, fun h1 => absurd h1 h⟩
      intro h
      exact key p.2 p.1 hv hds.symm hu ⟨hv.of_sub hcE, h.2 (hv.of_sub hcE)⟩
  have h1 := slack_modular ε x P Q
  rw [hU, hI, hsep, hB.2.2, hA.2.2, sub_self, mul_zero, add_zero, add_zero] at h1
  have h2 := hx P (hPB.trans hB.1) (hB.2.1.mono hPB)
  have h3 := hx Q (hQB.trans hB.1) (hB.2.1.mono hQB)
  exact ⟨⟨hPB.trans hB.1, hB.2.1.mono hPB, by linarith⟩, ⟨hQB.trans hB.1, hB.2.1.mono hQB, by linarith⟩⟩

/-- **The associahedron's inequality**: for crossing chords `X_c + X_d = X_{c∪d} + X_{c∩d} + (d₁ − c₁)(d₂ − c₂)`. -/
theorem XX_cross (x : Fin n → ℝ) {c d : Chord} (h : Crosses c d) :
    XX x c + XX x d = XX x (c.1, d.2) + XX x (d.1, c.2) + ((d.1 : ℝ) - c.1) * ((d.2 : ℝ) - c.2) := by
  obtain ⟨a, b⟩ := c
  obtain ⟨a', b'⟩ := d
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  have hu : under (a, b) x + under (a', b') x = under (a, b') x + under (a', b) x := by
    unfold under
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [In]
    by_cases p1 : a < (i : ℕ) + 1 <;> by_cases p2 : a' < (i : ℕ) + 1 <;> by_cases p3 : (i : ℕ) + 1 < b <;>
      by_cases p4 : (i : ℕ) + 1 < b' <;> first
      | (exfalso; omega)
      | simp only [p1, p2, p3, p4, and_self, and_true, and_false, if_true, if_false, add_zero, zero_add]
  simp only [XX, Nat.cast_choose_two]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  linear_combination hu

theorem under_base (x : Fin n → ℝ) : under (base n) x = ∑ i, x i :=
  sum_congr rfl fun i _ => if_pos ⟨Nat.succ_pos _, Nat.succ_lt_succ i.2⟩

/-- **Two tight sets never cross**, for small `ε`. -/
theorem union_nonCrossing (hε : 0 < ε) (hεn : 4 * ε * (n : ℝ) ^ 2 < 1) (ht : ∑ i, x i = ((n + 1).choose 2 : ℝ))
    (hx : ∀ A ⊆ diagonals n, NonCrossing A → 0 ≤ slack ε x A) {A B : Finset Chord} (hA : T ε x A) (hB : T ε x B) :
    NonCrossing (A ∪ B) := by
  have hsingle : ∀ c : Chord, NonCrossing {c} := by
    intro c a ha b hb
    rw [mem_singleton.1 ha, mem_singleton.1 hb]
    simp [Crosses]
  have hb : ∀ A : Finset Chord, 0 ≤ ε * ((sepSet n A).card : ℝ) ∧ ε * ((sepSet n A).card : ℝ) ≤ ε * (n : ℝ) ^ 2 := fun A =>
    ⟨by positivity, mul_le_mul_of_nonneg_left (card_sepSet_le n A) hε.le⟩
  have hlow : ∀ c ∈ diagonals n, -(ε * (n : ℝ) ^ 2) ≤ XX x c := by
    intro c hc
    have h1 := hx {c} (singleton_subset_iff.2 hc) (hsingle c)
    rw [slack, sum_singleton] at h1
    linarith [(hb {c}).2]
  have hup : ∀ {A : Finset Chord}, T ε x A → ∀ c ∈ A, XX x c ≤ ε * (n : ℝ) ^ 2 := by
    intro A hA c hc
    have h1 := hx (A.erase c) ((erase_subset _ _).trans hA.1) (hA.2.1.mono (erase_subset _ _))
    have h2 := hA.2.2
    rw [slack, ← add_sum_erase A _ hc] at h2
    rw [slack] at h1
    linarith [(hb A).1, (hb (A.erase c)).2]
  have key : ∀ {A B : Finset Chord}, T ε x A → T ε x B → ∀ c ∈ A, ∀ d ∈ B, ¬ Crosses c d := by
    intro A B hA hB c hc d hd hcd
    have hcd' := hcd
    obtain ⟨h1, h2, h3⟩ := hcd'
    have hcm := mem_diagonals.1 (hA.1 hc)
    have hdm := mem_diagonals.1 (hB.1 hd)
    have h4 := XX_cross x hcd
    have h5 : -(ε * (n : ℝ) ^ 2) ≤ XX x (c.1, d.2) := by
      by_cases h : (c.1, d.2) = base n
      · rw [h, XX, under_base, ht]
        simp only [base, Nat.sub_zero, sub_self]
        have : 0 ≤ ε * (n : ℝ) ^ 2 := by positivity
        linarith
      · exact hlow _ (mem_diagonals.2 ⟨hdm.1, by simp only; omega, h⟩)
    have h6 : -(ε * (n : ℝ) ^ 2) ≤ XX x (d.1, c.2) := by
      by_cases h : d.1 + 2 ≤ c.2
      · refine hlow _ (mem_diagonals.2 ⟨hcm.1, h, fun h' => ?_⟩)
        have := congrArg Prod.fst h'
        simp only [base] at this
        omega
      · have h7 : under (d.1, c.2) x = 0 := by
          unfold under
          refine sum_eq_zero fun i _ => if_neg fun h8 => ?_
          unfold In at h8
          simp only at h8
          omega
        have h8 : c.2 - d.1 = 1 := by omega
        rw [XX, h7, h8]
        have : 0 ≤ ε * (n : ℝ) ^ 2 := by positivity
        simp
        linarith
    have h7 : (1 : ℝ) ≤ ((d.1 : ℝ) - c.1) * ((d.2 : ℝ) - c.2) := by
      have h8 : (1 : ℝ) ≤ (d.1 : ℝ) - c.1 := by
        have : (c.1 : ℝ) + 1 ≤ d.1 := by exact_mod_cast h1
        linarith
      have h9 : (1 : ℝ) ≤ (d.2 : ℝ) - c.2 := by
        have : (c.2 : ℝ) + 1 ≤ d.2 := by exact_mod_cast h3
        linarith
      nlinarith
    linarith [hup hA c hc, hup hB d hd]
  intro c hc d hd
  rcases mem_union.1 hc with hc | hc <;> rcases mem_union.1 hd with hd | hd
  · exact hA.2.1 c hc d hd
  · exact key hA hB c hc d hd
  · exact key hB hA c hc d hd
  · exact hB.2.1 c hc d hd

/-- **The tight sets at a point are the family of a weight.** -/
theorem exists_weight (hε : 0 < ε) (hεn : 4 * ε * (n : ℝ) ^ 2 < 1) (ht : ∑ i, x i = ((n + 1).choose 2 : ℝ))
    (hx : ∀ A ⊆ diagonals n, NonCrossing A → 0 ≤ slack ε x A) :
    ∃ N y, N ⊆ diagonals n ∧ NonCrossing N ∧ ∀ A ⊆ diagonals n, NonCrossing A → (slack ε x A = 0 ↔ Fam n N y A) := by
  classical
  have hnc : ∀ {A B : Finset Chord}, T ε x A → T ε x B → NonCrossing (A ∪ B) := fun hA hB => union_nonCrossing hε hεn ht hx hA hB
  have hun : ∀ {A B : Finset Chord}, T ε x A → T ε x B → T ε x (A ∪ B) := fun hA hB => (tight_union_inter hε hx hA hB (hnc hA hB)).1
  have hin : ∀ {A B : Finset Chord}, T ε x A → T ε x B → T ε x (A ∩ B) := fun hA hB => (tight_union_inter hε hx hA hB (hnc hA hB)).2.1
  have h0 : T ε x ∅ := ⟨empty_subset _, fun c hc => absurd hc (notMem_empty _), by simp [slack, sepSet]⟩
  -- the largest tight set
  obtain ⟨N, hNm, hNmax⟩ := exists_max_image ((diagonals n).powerset.filter fun A => T ε x A) card
    ⟨∅, mem_filter.2 ⟨mem_powerset.2 (empty_subset _), h0⟩⟩
  have hN : T ε x N := (mem_filter.1 hNm).2
  have hNtop : ∀ A, T ε x A → A ⊆ N := by
    intro A hA
    have h1 := hun hN hA
    have h2 := hNmax (N ∪ A) (mem_filter.2 ⟨mem_powerset.2 h1.1, h1⟩)
    rw [eq_of_subset_of_card_le subset_union_left h2]
    exact subset_union_right
  -- the smallest tight set with a given chord
  have hleast : ∀ C ∈ N, ∃ G, T ε x G ∧ C ∈ G ∧ ∀ A, T ε x A → C ∈ A → G ⊆ A := by
    intro C hC
    obtain ⟨G, hGm, hGmin⟩ := exists_min_image ((diagonals n).powerset.filter fun A => T ε x A ∧ C ∈ A) card
      ⟨N, mem_filter.2 ⟨mem_powerset.2 hN.1, hN, hC⟩⟩
    obtain ⟨hG, hCG⟩ := (mem_filter.1 hGm).2
    refine ⟨G, hG, hCG, fun A hA hCA => ?_⟩
    have h1 := hin hG hA
    have h2 := hGmin (G ∩ A) (mem_filter.2 ⟨mem_powerset.2 h1.1, h1, mem_inter.2 ⟨hCG, hCA⟩⟩)
    rw [← eq_of_subset_of_card_le inter_subset_left h2]
    exact inter_subset_right
  choose! G hGT hGC hGmin using hleast
  have hGN : ∀ C ∈ N, G C ⊆ N := fun C hC => hNtop _ (hGT C hC)
  have htrans : ∀ C ∈ N, ∀ D ∈ G C, G D ⊆ G C := fun C hC D hD => hGmin D (hGN C hC hD) _ (hGT C hC) hD
  let y : Chord → ℕ := fun C => (N.filter fun D => C ∈ G D).card
  have hsub : ∀ C ∈ N, ∀ D ∈ G C, (N.filter fun F => C ∈ G F) ⊆ N.filter fun F => D ∈ G F := by
    intro C hC D hD F hF
    obtain ⟨hFN, hCF⟩ := mem_filter.1 hF
    exact mem_filter.2 ⟨hFN, htrans F hFN C hCF hD⟩
  have hyle : ∀ C ∈ N, ∀ D ∈ G C, y C ≤ y D := fun C hC D hD => card_le_card (hsub C hC D hD)
  have hyeq : ∀ C ∈ N, ∀ D ∈ G C, y D ≤ y C → C ∈ G D := by
    intro C hC D hD h
    have h1 := eq_of_subset_of_card_le (hsub C hC D hD) h
    have h2 : D ∈ N.filter fun F => D ∈ G F := mem_filter.2 ⟨hGN C hC hD, hGC D (hGN C hC hD)⟩
    rw [← h1] at h2
    exact (mem_filter.1 h2).2
  refine ⟨N, y, hN.1, hN.2.1, fun A hA hAnc => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hAT : T ε x A := ⟨hA, hAnc, h⟩
    refine ⟨hNtop A hAT, fun u v hu hv C hC hCs D hD hDs hmax => ?_⟩
    have hCN := hNtop A hAT hC
    have h1 : (u, v) ∈ sepSet n (G C) ∩ sepSet n (G D) := mem_inter.2
      ⟨mem_sepSet.2 ⟨⟨mem_labels.2 hu, mem_labels.2 hv⟩, C, hGC C hCN, hCs⟩,
        mem_sepSet.2 ⟨⟨mem_labels.2 hu, mem_labels.2 hv⟩, D, hGC D hD, hDs⟩⟩
    rw [← (tight_union_inter hε hx (hGT C hCN) (hGT D hD) (hnc (hGT C hCN) (hGT D hD))).2.2] at h1
    obtain ⟨_, F, hF, hFs⟩ := mem_sepSet.1 h1
    obtain ⟨hFC, hFD⟩ := mem_inter.1 hF
    have hFN := hGN C hCN hFC
    have h2 : D ∈ G F := hyeq D hD F hFD (hmax F hFN hFs)
    exact hGmin C hCN A hAT hC (htrans C hCN F hFC h2)
  · -- a set of the family has, with each chord, the smallest tight set of the chord
    have hclosed : ∀ C ∈ A, G C ⊆ A := by
      intro C hC D hD
      have hCN := h.1 hC
      have hDN := hGN C hCN hD
      by_cases hCD : C = D
      · rwa [← hCD]
      obtain ⟨u, v, hu, hv, hs1, hs2, hbet⟩ := exists_path hN.1 hN.2.1 hCN hDN hCD
      refine h.2 u v hu hv C hC hs1 D hDN hs2 fun E hE hEs => ?_
      rcases hbet E hE hEs with rfl | rfl | hopp
      · exact hyle _ hCN D hD
      · exact le_rfl
      · refine hyle E hE D ?_
        by_contra hDE
        have hA2 := hun (hGT C hCN) (hGT E hE)
        obtain ⟨hP, hQ⟩ := tight_split hx (hGT E hE) hA2 subset_union_right (hGC E hE)
        rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h3 := hGmin C hCN _ hP (mem_union_right _ (mem_filter.2 ⟨mem_union_left _ (hGC C hCN), h1⟩)) hD
          rcases mem_union.1 h3 with h4 | h4
          · exact hDE h4
          · exact h2 (mem_filter.1 h4).2
        · have h3 := hGmin C hCN _ hQ (mem_union_right _ (mem_filter.2 ⟨mem_union_left _ (hGC C hCN), h2⟩)) hD
          rcases mem_union.1 h3 with h4 | h4
          · exact hDE h4
          · exact (mem_filter.1 h4).2 h1
    obtain ⟨B, hBm, hBmax⟩ := exists_max_image (A.powerset.filter fun B => T ε x B) card
      ⟨∅, mem_filter.2 ⟨mem_powerset.2 (empty_subset _), h0⟩⟩
    obtain ⟨hBA, hB⟩ := mem_filter.1 hBm
    have hBA := mem_powerset.1 hBA
    have hAB : A ⊆ B := by
      intro C hC
      have h1 := hun hB (hGT C (h.1 hC))
      have h2 := hBmax _ (mem_filter.2 ⟨mem_powerset.2 (union_subset hBA (hclosed C hC)), h1⟩)
      rw [eq_of_subset_of_card_le subset_union_left h2]
      exact mem_union_right _ (hGC C (h.1 hC))
    rw [subset_antisymm hAB hBA]
    exact hB.2.2

end Points

/-! ## The theorem -/

/-- The Matryoshkas of the `(n + 2)`-gon, ordered by containment. -/
abbrev Matryoshkas (n : ℕ) : Type := {M : Finset (Finset ℕ) // IsMatryoshka n M}

/-- The subdivisions: sets of non-crossing diagonals. -/
abbrev Subdivision (n : ℕ) : Type := {A : Finset Chord // A ⊆ diagonals n ∧ NonCrossing A}

instance (n : ℕ) : Finite (Subdivision n) :=
  Finite.of_injective (β := {A : Finset Chord // A ∈ (diagonals n).powerset}) (fun A => ⟨A.1, mem_powerset.2 A.2.1⟩)
    fun _ _ h => Subtype.ext (congrArg (fun C => C.1) h)

/-- The bound on `ε`. -/
theorem four_mul_lt {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / ((n : ℝ) + 2) ^ 5) : 4 * ε * (n : ℝ) ^ 2 < 1 := by
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [lt_div_iff₀ (by positivity)] at hε'
  have h1 : 4 * (n : ℝ) ^ 2 ≤ ((n : ℝ) + 2) ^ 5 := by
    have h2 : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h3 : (4 : ℝ) ≤ ((n : ℝ) + 2) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) (by linarith : (3 : ℝ) ≤ (n : ℝ) + 2) 3
      linarith
    calc 4 * (n : ℝ) ^ 2 ≤ ((n : ℝ) + 2) ^ 3 * ((n : ℝ) + 2) ^ 2 := mul_le_mul h3 h2 (by positivity) (by positivity)
      _ = ((n : ℝ) + 2) ^ 5 := by ring
  calc 4 * ε * (n : ℝ) ^ 2 = ε * (4 * (n : ℝ) ^ 2) := by ring
    _ ≤ ε * ((n : ℝ) + 2) ^ 5 := mul_le_mul_of_nonneg_left h1 hε.le
    _ < 1 := hε'

/-- `under c` as a continuous linear functional. -/
def underL (n : ℕ) (c : Chord) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, if In c ((i : ℕ) + 1) then ContinuousLinearMap.proj i else 0

theorem underL_apply {n : ℕ} (c : Chord) (x : Fin n → ℝ) : underL n c x = under c x := by
  rw [underL, _root_.sum_apply, under]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The left-hand side of the inequality of a subdivision. -/
def lhs (n : ℕ) (A : Subdivision n) : (Fin n → ℝ) →L[ℝ] ℝ := ∑ c ∈ A.1, underL n c

/-- The right-hand side. -/
def rhs (n : ℕ) (ε : ℝ) (A : Subdivision n) : ℝ := -ε * ∑ P ∈ cells n A.1, bfun n P + ∑ c ∈ A.1, ((c.2 - c.1).choose 2 : ℝ)

theorem lhs_apply {n : ℕ} (A : Subdivision n) (x : Fin n → ℝ) :
    lhs n A x = ∑ c ∈ A.1, XX x c + ∑ c ∈ A.1, ((c.2 - c.1).choose 2 : ℝ) := by
  rw [lhs, _root_.sum_apply, ← sum_add_distrib]
  exact sum_congr rfl fun c _ => by rw [underL_apply, XX]; ring

/-- The cosmohedron is a polyhedron. -/
theorem cosmohedron_eq_poly (n : ℕ) (ε : ℝ) :
    cosmohedron n ε = Polyhedron.poly (lhs n) (rhs n ε) (∑ i, ContinuousLinearMap.proj i) ((n + 1).choose 2 : ℝ) := by
  ext x
  have h1 : (∑ i : Fin n, (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x = ∑ i, x i := by
    rw [_root_.sum_apply]; rfl
  simp only [cosmohedron, Polyhedron.poly, Set.mem_ofPred_eq, h1]
  refine and_congr_right fun _ => ⟨fun h A => ?_, fun h A hA hnc => ?_⟩
  · rw [lhs_apply, rhs]
    have := h A.1 A.2.1 A.2.2
    linarith
  · have := h ⟨A, hA, hnc⟩
    rw [lhs_apply, rhs] at this
    linarith

theorem mem_tight_iff {n : ℕ} {ε : ℝ} {x : Fin n → ℝ} (A : Subdivision n) :
    A ∈ Polyhedron.tight (lhs n) (rhs n ε) x ↔ Tight ε x A.1 := by
  simp only [Polyhedron.tight, Set.mem_ofPred_eq, lhs_apply, rhs, Tight]
  constructor <;> intro h <;> linarith

section Main

variable {n : ℕ} {ε : ℝ}

/-- **Every point has a Matryoshka**: the inequalities that are equalities at the point are those of the subdivisions made of its polygons. -/
theorem exists_matryoshka (hn : 1 ≤ n) (hε : 0 < ε) (hε' : ε < 1 / ((n : ℝ) + 2) ^ 5) {x : Fin n → ℝ} (hx : x ∈ cosmohedron n ε) :
    ∃ M : Matryoshkas n, ∀ A ⊆ diagonals n, NonCrossing A → (Tight ε x A ↔ cells n A ⊆ M.1) := by
  obtain ⟨h1, h2⟩ := (mem_cosmohedron_iff hn).1 hx
  obtain ⟨N, y, hN, hnc, hf⟩ := exists_weight hε (four_mul_lt hn hε hε') h1 h2
  refine ⟨⟨nest n N y, isMatryoshka_nest hn hN hnc⟩, fun A hA hAnc => ?_⟩
  rw [tight_iff hn hA hAnc, hf A hA hAnc]
  exact ⟨cells_mem_nest hn hN hnc, fam_of_cells hn hN hnc hA hAnc⟩

/-- **Every Matryoshka has a point.** -/
theorem exists_point_of_matryoshka (hn : 1 ≤ n) (hε : 0 < ε) (hε' : ε < 1 / ((n : ℝ) + 2) ^ 5) (M : Matryoshkas n) :
    ∃ x ∈ cosmohedron n ε, ∀ A ⊆ diagonals n, NonCrossing A → (Tight ε x A ↔ cells n A ⊆ M.1) := by
  obtain ⟨N, y, hN, hnc, hM⟩ := exists_nest hn M.2
  obtain ⟨x, hx, hf⟩ := exists_point hn hε hε' hN hnc y
  refine ⟨x, hx, fun A hA hAnc => ?_⟩
  rw [hf A hA hAnc, ← hM]
  exact ⟨cells_mem_nest hn hN hnc, fam_of_cells hn hN hnc hA hAnc⟩

/-- A Matryoshka is the union of the subdivisions made of its polygons. -/
theorem exists_subdivision (hn : 1 ≤ n) (M : Matryoshkas n) {X : Finset ℕ} (hX : X ∈ M.1) :
    ∃ A ⊆ diagonals n, NonCrossing A ∧ cells n A ⊆ M.1 ∧ X ∈ cells n A := by
  obtain ⟨N, y, hN, hnc, hM⟩ := exists_nest hn M.2
  rw [← hM] at hX ⊢
  obtain ⟨m, hm⟩ := mem_nest.1 hX
  have hl := level_subset N y m
  exact ⟨level N y m, hl.trans hN, hnc.mono hl, cells_mem_nest hn hN hnc (fam_level n N y m), hm⟩

theorem le_iff_cells (hn : 1 ≤ n) (M M' : Matryoshkas n) :
    M ≤ M' ↔ ∀ A ⊆ diagonals n, NonCrossing A → cells n A ⊆ M.1 → cells n A ⊆ M'.1 := by
  constructor
  · intro h A _ _ h1
    exact h1.trans h
  · intro h X hX
    obtain ⟨A, hA, hnc, h1, h2⟩ := exists_subdivision hn M hX
    exact h A hA hnc h1 h2

/-- The Matryoshka of a point. -/
def matryoshkaOf (hn : 1 ≤ n) (hε : 0 < ε) (hε' : ε < 1 / ((n : ℝ) + 2) ^ 5) (x : cosmohedron n ε) : Matryoshkas n :=
  (exists_matryoshka hn hε hε' x.2).choose

theorem matryoshkaOf_spec (hn : 1 ≤ n) (hε : 0 < ε) (hε' : ε < 1 / ((n : ℝ) + 2) ^ 5) (x : cosmohedron n ε) :
    ∀ A ⊆ diagonals n, NonCrossing A → (Tight ε x.1 A ↔ cells n A ⊆ (matryoshkaOf hn hε hε' x).1) :=
  (exists_matryoshka hn hε hε' x.2).choose_spec

/-- **The faces of the cosmohedron are the Matryoshkas.** For `n ≥ 1` and `0 < ε < 1/(n + 2)⁵` the nonempty exposed faces of the cosmohedron, ordered by
inclusion, are the Matryoshkas of the `(n + 2)`-gon, ordered by containment, reversed. The face of `M` is the set of the points at which the inequality of
every subdivision made of polygons of `M` is an equality. -/
theorem cosmohedron_faces (hn : 1 ≤ n) (hε : 0 < ε) (hε' : ε < 1 / ((n : ℝ) + 2) ^ 5) :
    ∃ Φ : Polyhedron.Faces (cosmohedron n ε) ≃o (Matryoshkas n)ᵒᵈ, ∀ M : Matryoshkas n,
      ((Φ.symm (OrderDual.toDual M)).1 : Set (Fin n → ℝ)) =
        {x | x ∈ cosmohedron n ε ∧ ∀ A ⊆ diagonals n, NonCrossing A → cells n A ⊆ M.1 → Tight ε x A} := by
  have hP := cosmohedron_eq_poly n ε
  have hsurj : Function.Surjective (matryoshkaOf hn hε hε') := by
    intro M
    obtain ⟨x, hx, hxM⟩ := exists_point_of_matryoshka hn hε hε' M
    refine ⟨⟨x, hx⟩, le_antisymm ?_ ?_⟩
    · refine (le_iff_cells hn _ _).2 fun A hA hnc h => (hxM A hA hnc).1 ((matryoshkaOf_spec hn hε hε' ⟨x, hx⟩ A hA hnc).2 h)
    · refine (le_iff_cells hn _ _).2 fun A hA hnc h => (matryoshkaOf_spec hn hε hε' ⟨x, hx⟩ A hA hnc).1 ((hxM A hA hnc).2 h)
  have hle : ∀ x x' : cosmohedron n ε, matryoshkaOf hn hε hε' x ≤ matryoshkaOf hn hε hε' x' ↔
      Polyhedron.tight (lhs n) (rhs n ε) x.1 ⊆ Polyhedron.tight (lhs n) (rhs n ε) x'.1 := by
    intro x x'
    rw [le_iff_cells hn]
    constructor
    · intro h A hA
      rw [mem_tight_iff] at hA ⊢
      exact (matryoshkaOf_spec hn hε hε' x' A.1 A.2.1 A.2.2).2 (h A.1 A.2.1 A.2.2 ((matryoshkaOf_spec hn hε hε' x A.1 A.2.1 A.2.2).1 hA))
    · intro h A hA hnc h1
      have h2 := h ((mem_tight_iff ⟨A, hA, hnc⟩).2 ((matryoshkaOf_spec hn hε hε' x A hA hnc).2 h1))
      exact (matryoshkaOf_spec hn hε hε' x' A hA hnc).1 ((mem_tight_iff ⟨A, hA, hnc⟩).1 h2)
  have hface : ∀ (M : Matryoshkas n), {x | ∃ h : x ∈ cosmohedron n ε, M ≤ matryoshkaOf hn hε hε' ⟨x, h⟩} =
      {x | x ∈ cosmohedron n ε ∧ ∀ A ⊆ diagonals n, NonCrossing A → cells n A ⊆ M.1 → Tight ε x A} := by
    intro M
    ext x
    constructor
    · rintro ⟨h, h1⟩
      exact ⟨h, fun A hA hnc h2 => (matryoshkaOf_spec hn hε hε' ⟨x, h⟩ A hA hnc).2 (h2.trans h1)⟩
    · rintro ⟨h, h1⟩
      exact ⟨h, (le_iff_cells hn _ _).2 fun A hA hnc h2 => (matryoshkaOf_spec hn hε hε' ⟨x, h⟩ A hA hnc).1 (h1 A hA hnc h2)⟩
  revert hsurj hle hface
  generalize matryoshkaOf hn hε hε' = g
  revert g
  rw [hP]
  intro g hsurj hle hface
  obtain ⟨Φ, hΦ⟩ := Polyhedron.facesIso g hsurj hle
  exact ⟨Φ, fun M => (hΦ M).trans (hface M)⟩

/-- Some point satisfies the inequality of every nonempty set of chords strictly. -/
theorem exists_strict (hn : 1 ≤ n) (hε : 0 < ε) (hε' : ε < 1 / ((n : ℝ) + 2) ^ 5) :
    ∃ x ∈ cosmohedron n ε, ∀ A ⊆ diagonals n, NonCrossing A → A.Nonempty → -ε * ∑ P ∈ cells n A, bfun n P < ∑ c ∈ A, XX x c := by
  obtain ⟨x, hx, hf⟩ := exists_point hn hε hε' (empty_subset _) (fun c hc => absurd hc (notMem_empty _)) (fun _ => 0)
  refine ⟨x, hx, fun A hA hnc hne => lt_of_le_of_ne (hx.2 A hA hnc) fun h => ?_⟩
  have h1 := ((hf A hA hnc).1 h.symm).1
  exact hne.ne_empty (subset_empty.1 h1)

theorem isCompact_cosmohedron (hn : 1 ≤ n) (hε : 0 < ε) : IsCompact (cosmohedron n ε) := by
  have hcl : IsClosed (cosmohedron n ε) := by rw [cosmohedron_eq_poly]; exact Polyhedron.isClosed_poly
  -- every coordinate is bounded below, and the sum is fixed
  have hlow : ∀ x ∈ cosmohedron n ε, ∀ i, -(ε * (n : ℝ) ^ 2) ≤ x i := by
    intro x hx i
    obtain ⟨h1, h2⟩ := (mem_cosmohedron_iff hn).1 hx
    have hpos : 0 ≤ ε * (n : ℝ) ^ 2 := by positivity
    have hu : under ((i : ℕ), (i : ℕ) + 2) x = x i := by
      rw [under, sum_eq_single i]
      · rw [if_pos]; exact ⟨by simp only; omega, by simp only; omega⟩
      · intro j _ hj
        refine if_neg fun h => hj (Fin.ext ?_)
        unfold In at h
        simp only at h
        omega
      · exact fun h => absurd (mem_univ i) h
    by_cases hb : ((i : ℕ), (i : ℕ) + 2) = base n
    · have h3 : under ((i : ℕ), (i : ℕ) + 2) x = ((n + 1).choose 2 : ℝ) := by rw [hb, under_base, h1]
      rw [hu] at h3
      rw [h3]
      have : (0 : ℝ) ≤ ((n + 1).choose 2 : ℝ) := Nat.cast_nonneg _
      linarith
    · have hd : ((i : ℕ), (i : ℕ) + 2) ∈ diagonals n := mem_diagonals.2 ⟨by have := i.2; simp only; omega, le_rfl, hb⟩
      have h3 := h2 {((i : ℕ), (i : ℕ) + 2)} (singleton_subset_iff.2 hd) (by
        intro a ha b hb
        rw [mem_singleton.1 ha, mem_singleton.1 hb]
        simp [Crosses])
      rw [slack, sum_singleton, XX, hu] at h3
      have h4 := mul_le_mul_of_nonneg_left (card_sepSet_le n {((i : ℕ), (i : ℕ) + 2)}) hε.le
      have h5 : (0 : ℝ) ≤ (((i : ℕ) + 2 - (i : ℕ)).choose 2 : ℝ) := Nat.cast_nonneg _
      simp only at h3
      linarith
  refine (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := -(ε * (n : ℝ) ^ 2))
    (b := ((n + 1).choose 2 : ℝ) + n * (ε * (n : ℝ) ^ 2))).of_isClosed_subset hcl fun x hx i _ => ⟨hlow x hx i, ?_⟩
  have h1 := hx.1
  rw [← add_sum_erase univ _ (mem_univ i)] at h1
  have h2 : -(n * (ε * (n : ℝ) ^ 2)) ≤ ∑ j ∈ univ.erase i, x j := by
    have h3 : ∑ j ∈ univ.erase i, -(ε * (n : ℝ) ^ 2) ≤ ∑ j ∈ univ.erase i, x j := sum_le_sum fun j _ => hlow x hx j
    rw [sum_const, nsmul_eq_mul] at h3
    have h4 : ((univ.erase i).card : ℝ) ≤ n := by
      have := card_le_card (erase_subset i univ)
      rw [card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have h5 : 0 ≤ ε * (n : ℝ) ^ 2 := by positivity
    nlinarith
  linarith

/-- **The cosmohedron is a polytope**: the convex hull of finitely many points. -/
theorem cosmohedron_eq_convexHull (hn : 1 ≤ n) (hε : 0 < ε) : ∃ s : Finset (Fin n → ℝ), cosmohedron n ε = convexHull ℝ (s : Set (Fin n → ℝ)) := by
  have h := isCompact_cosmohedron hn hε
  rw [cosmohedron_eq_poly] at h ⊢
  exact Polyhedron.exists_convexHull h

end Main

end RH.PositiveGeometry.Cosmo

#print axioms RH.PositiveGeometry.Cosmo.exists_weight
#print axioms RH.PositiveGeometry.Cosmo.cosmohedron_faces
#print axioms RH.PositiveGeometry.Cosmo.cosmohedron_eq_convexHull
#print axioms RH.PositiveGeometry.Cosmo.exists_strict
