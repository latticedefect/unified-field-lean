import Vendor.Whole.Dec24.WittEight.D4Glue
import Vendor.Whole.Dec15.HurwitzShtuka.HurwitzShtuka

/-!
# The genus of `D₄` has class number one

`RH.HurwitzShtuka.d4Moduli` has one class, "the genus of `D₄` has class number one; here it is data". The tree has it for
the Kneser neighbours of `D₄` (`RH.BilliardBound.d4_kneser_one_class`), and lists the whole genus as missing
(`Vendor/Whole/Dec22/HartnollAdelic/ShtukaOneClass.lean`). Here is the whole genus.

* **`SameGenus A B`**: at every prime `p` a rational isometry carries `B ⊗ ℤ_(p)` onto `A ⊗ ℤ_(p)`
  (`RH.AbsoluteShtuka.localize`), for lattices of `ℚⁿ` with the dot product.
* **`d4Like_of_genus`**: a lattice in the genus of `D₄` is `D4Like`: integral, even, its dual generated over it by two
  vectors of odd norm with product in `½ + ℤ`. A vector is in a subgroup when a multiple prime to `p` is, for every `p`
  (`mem_of_local`).
* **`d4_of_d4Like`**: such a lattice is `D₄`. Glued with `D₄` it is an even unimodular lattice of rank 8, so it has as many
  vectors of norm 2 as `D₄`, 24 (`card_eq`); so it contains a `D₄` frame (`frame4`), hence a copy of `D₄`; and an even lattice
  between `D₄` and its dual is `D₄` (`mem_d4_of_dual`).
* **`d4_class_one`**: every lattice in the genus of `D₄` is `D₄`, by an invertible isometry of `ℚ⁴`;
  **`d4_genus_iff`**: the genus of `D₄` is its isometry class.
-/

set_option autoImplicit false

namespace RH.WittEight

open Matrix RH.WittRoots RH.AbsoluteShtuka RH.HurwitzShtuka

/-! ## 1. `D₄` -/

theorem mem_d4_iff {x : V4} : x ∈ d4 ↔ ∃ c : Fin 4 → ℤ, (2 : ℤ) ∣ c 0 + c 1 + c 2 + c 3 ∧ ∀ i, x i = c i := by
  rw [mem_d4]
  exact exists_congr fun c => and_congr_right fun _ => ⟨fun h i => by rw [← h]; rfl, fun h => funext fun i => (h i).symm⟩

theorem vec_mem_d4 (c : Fin 4 → ℤ) (h : (2 : ℤ) ∣ c 0 + c 1 + c 2 + c 3) : (fun i => (c i : ℚ)) ∈ d4 :=
  mem_d4_iff.2 ⟨c, h, fun _ => rfl⟩

theorem dot4 (x y : V4) : x ⬝ᵥ y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  simp [dotProduct, Fin.sum_univ_four]

/-- The two spinor-type glue vectors of `D₄`. -/
def sD : V4 := fun _ => 1 / 2
def tD : V4 := ![1, 0, 0, 0]

/-- **`D₄` itself.** -/
theorem d4Like_d4 : D4Like d4 sD tD where
  int x hx y hy := d4_integral x hx y hy
  even x hx := d4_even x hx
  aN x hx := by
    obtain ⟨c, ⟨k, hk⟩, hc⟩ := mem_d4_iff.1 hx
    refine ⟨k, ?_⟩
    have : (c 0 + c 1 + c 2 + c 3 : ℚ) = 2 * k := by exact_mod_cast hk
    rw [dot4, hc, hc, hc, hc]
    simp only [sD]
    linarith
  bN x hx := by
    obtain ⟨c, -, hc⟩ := mem_d4_iff.1 hx
    exact ⟨c 0, by rw [dot4, hc]; simp [tD]⟩
  aa := ⟨0, by rw [dot4]; simp only [sD]; norm_num⟩
  bb := ⟨0, by rw [dot4]; simp [tD]⟩
  ab := ⟨0, by rw [dot4]; simp [tD, sD]⟩
  a2 := mem_d4_iff.2 ⟨fun _ => 1, by norm_num, fun i => by simp [sD]⟩
  b2 := mem_d4_iff.2 ⟨![2, 0, 0, 0], by simp, fun i => by fin_cases i <;> simp [tD]⟩
  dual x hx := by
    obtain ⟨c0, h0⟩ := hx _ (vec_mem_d4 ![1, 0, 0, -1] (by simp))
    obtain ⟨c1, h1⟩ := hx _ (vec_mem_d4 ![0, 1, 0, -1] (by simp))
    obtain ⟨c2, h2⟩ := hx _ (vec_mem_d4 ![0, 0, 1, -1] (by simp))
    obtain ⟨m, hm⟩ := hx _ (vec_mem_d4 ![0, 0, 0, 2] (by simp))
    rw [dot4] at h0 h1 h2 hm
    simp at h0 h1 h2 hm
    refine ⟨m, c0 + c1 + c2, mem_d4_iff.2 ⟨![c0 - (c0 + c1 + c2), c1, c2, 0], ⟨0, by simp; ring⟩, fun i => ?_⟩⟩
    fin_cases i <;> simp [sD, tD] <;> linarith

/-- The simple roots of `D₄`, in the order of `dDiag 4`. -/
def aD4 : Fin 4 → V4 := ![![1, -1, 0, 0], ![0, 1, -1, 0], ![0, 0, 1, -1], ![0, 0, 1, 1]]

theorem aD4_mem (i : Fin 4) : aD4 i ∈ d4 := by
  refine mem_d4_iff.2 ?_
  fin_cases i
  · exact ⟨![1, -1, 0, 0], by simp, fun j => by fin_cases j <;> simp [aD4]⟩
  · exact ⟨![0, 1, -1, 0], by simp, fun j => by fin_cases j <;> simp [aD4]⟩
  · exact ⟨![0, 0, 1, -1], by simp, fun j => by fin_cases j <;> simp [aD4]⟩
  · exact ⟨![0, 0, 1, 1], by simp, fun j => by fin_cases j <;> simp [aD4]⟩

theorem aD4_gram (i j : Fin 4) : aD4 i ⬝ᵥ aD4 j = ((dDiag 4).cartan i j : ℚ) := by
  rw [cartan_d4, dot4]
  fin_cases i <;> fin_cases j <;> (simp [aD4]; try norm_num)

set_option linter.unnecessarySeqFocus false in
/-- `D₄` is the `ℤ`-span of its simple roots. -/
theorem d4_span {x : V4} (hx : x ∈ d4) : ∃ c : Fin 4 → ℤ, x = ∑ i, c i • aD4 i := by
  obtain ⟨c, ⟨k, hk⟩, hc⟩ := mem_d4_iff.1 hx
  have hk' : (c 0 + c 1 + c 2 + c 3 : ℚ) = 2 * k := by exact_mod_cast hk
  refine ⟨![c 0, c 0 + c 1, k - c 3, k], funext fun i => ?_⟩
  rw [hc]
  fin_cases i <;> simp [Fin.sum_univ_four, aD4] <;> linarith

/-- **An even vector of the dual of `D₄` is in `D₄`**: the nonzero classes of the dual have odd norm. -/
theorem mem_d4_of_dual {x : V4} (h : ∀ i, ∃ k : ℤ, x ⬝ᵥ aD4 i = k) (he : ∃ k : ℤ, x ⬝ᵥ x = 2 * k) : x ∈ d4 := by
  have hd : ∀ y ∈ d4, ∃ z : ℤ, x ⬝ᵥ y = z := by
    intro y hy
    obtain ⟨c, rfl⟩ := d4_span hy
    choose k hk using h
    refine ⟨∑ i, c i * k i, ?_⟩
    rw [dotProduct_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℚ, dotProduct_smul, hk, smul_eq_mul, Int.cast_mul]
  obtain ⟨i, j, hij⟩ := d4Like_d4.dual x hd
  obtain ⟨n, hn, e⟩ := eq_comb hij
  obtain ⟨r, hr⟩ := d4Like_d4.even n hn
  obtain ⟨p, hp⟩ := d4Like_d4.aN n hn
  obtain ⟨q, hq⟩ := d4Like_d4.bN n hn
  obtain ⟨k, hk⟩ := he
  have hss : sD ⬝ᵥ sD = 1 := by rw [dot4]; simp only [sD]; norm_num
  have htt : tD ⬝ᵥ tD = 1 := by rw [dot4]; simp [tD]
  have hst : sD ⬝ᵥ tD = 1 / 2 := by rw [dot4]; simp [tD, sD]
  rw [e, dot_comb, hr, hp, hq, hss, htt, hst] at hk
  have hz : i * i + i * j + j * j = 2 * (k - r - (i * p + j * q)) := by
    have : ((i * i + i * j + j * j : ℤ) : ℚ) = ((2 * (k - r - (i * p + j * q)) : ℤ) : ℚ) := by
      push_cast
      linear_combination hk
    exact_mod_cast this
  have hev : Even (i * i + i * j + j * j) := ⟨_, hz.trans (two_mul _)⟩
  have hpar : Even i ∧ Even j := by
    rcases Int.even_or_odd i with hi | hi <;> rcases Int.even_or_odd j with hj | hj
    · exact ⟨hi, hj⟩
    all_goals
      exfalso
      simp only [Int.even_add, Int.even_mul] at hev
      simp only [← Int.not_even_iff_odd] at hi hj
      tauto
  rw [e, add_assoc]
  exact d4.add_mem hn (mem_of_even d4Like_d4 hpar.1 hpar.2)

/-! ## 2. A lattice with the discriminant form of `D₄` is `D₄` -/

theorem card_roots_d4 : (roots4 d4).ncard = 24 := by
  have h : roots4 d4 = castVec 4 '' {y | y ∈ RH.CodeDescent.lam 2 ∧ y ⬝ᵥ y = 2} := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hn⟩
      rw [castVec_dot] at hn
      exact ⟨y, ⟨hy, by exact_mod_cast hn⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, by rw [castVec_dot, hn]; norm_num⟩
  have hinj : Function.Injective (castVec 4) := fun a b hab => funext fun i => by
    have : ((a i : ℤ) : ℚ) = b i := congrFun hab i
    exact_mod_cast this
  rw [h, Set.ncard_image_of_injective _ hinj]
  exact d4_lattice.2.1

/-- Half the Cartan matrix of `D₄` and its inverse. -/
def gD4 : Matrix (Fin 4) (Fin 4) ℚ := !![1, -1/2, 0, 0; -1/2, 1, -1/2, -1/2; 0, -1/2, 1, 0; 0, -1/2, 0, 1]
def giD4 : Matrix (Fin 4) (Fin 4) ℚ := !![2, 2, 1, 1; 2, 4, 2, 2; 1, 2, 2, 1; 1, 2, 1, 2]

theorem gD4_mul : gD4 * giD4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gD4, giD4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem gD4_cartan (i j : Fin 4) : ((dDiag 4).cartan i j : ℚ) = 2 * gD4 i j := by
  rw [cartan_d4]
  fin_cases i <;> fin_cases j <;> simp [gD4] <;> norm_num

/-- **A lattice of rank 4 with the discriminant form of `D₄` is `D₄`.** -/
theorem d4_of_d4Like {N : AddSubgroup V4} {a b : V4} (h : D4Like N a b) :
    ∃ g : V4 ≃ₗ[ℚ] V4, (∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) ∧ d4 = N.map (g : V4 →+ V4) := by
  obtain ⟨hfin, hcard⟩ := card_eq h d4Like_d4
  rw [card_roots_d4] at hcard
  obtain ⟨β, hβN, hβ⟩ := frame4 h.int hfin hcard
  obtain ⟨g, hg, hgβ⟩ := exists_frame_equivK gD4_mul (fun i j => (hβ i j).trans (gD4_cartan i j))
    (fun i j => (aD4_gram i j).trans (gD4_cartan i j))
  refine ⟨g, hg, le_antisymm (fun x hx => ?_) ?_⟩
  · obtain ⟨c, rfl⟩ := d4_span hx
    refine ⟨∑ i, c i • β i, sum_mem fun i _ => N.zsmul_mem (hβN i) (c i), ?_⟩
    show g (∑ i, c i • β i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, hgβ]
  · rintro _ ⟨x, hx, rfl⟩
    refine mem_d4_of_dual (fun i => ?_) ?_
    · obtain ⟨z, hz⟩ := h.int x hx (β i) (hβN i)
      refine ⟨z, ?_⟩
      show g x ⬝ᵥ aD4 i = z
      rw [← hgβ, hg, hz]
    · obtain ⟨z, hz⟩ := h.even x hx
      exact ⟨z, (hg x x).trans hz⟩

/-! ## 3. Lattices and primes -/

/-- **Local to global**: a vector is in a subgroup when, for every prime `p`, a multiple of it prime to `p` is. -/
theorem mem_of_local {M : Type*} [AddCommGroup M] (G : AddSubgroup M) (x : M)
    (h : ∀ p : ℕ, p.Prime → ∃ m : ℕ, ¬ p ∣ m ∧ m • x ∈ G) : x ∈ G := by
  have h1 : addOrderOf (x : M ⧸ G) = 1 := by
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    intro p hp hd
    obtain ⟨m, hm, hmx⟩ := h p hp
    refine hm (hd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.2 ?_))
    rw [← QuotientAddGroup.mk_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).2 hmx
  exact (QuotientAddGroup.eq_zero_iff x).1 (AddMonoid.addOrderOf_eq_one_iff.1 h1)

theorem int_of_local (q : ℚ) (h : ∀ p : ℕ, p.Prime → ∃ m : ℕ, ¬ p ∣ m ∧ ∃ z : ℤ, (m : ℚ) * q = z) :
    ∃ z : ℤ, q = z := by
  obtain ⟨z, hz⟩ := mem_of_local (Int.castAddHom ℚ).range q fun p hp => by
    obtain ⟨m, hm, z, hz⟩ := h p hp
    exact ⟨m, hm, z, by rw [nsmul_eq_mul, hz]; rfl⟩
  exact ⟨z, hz.symm⟩

/-- **The genus**: at every prime `p` a rational isometry carries `B ⊗ ℤ_(p)` onto `A ⊗ ℤ_(p)`. -/
def SameGenus {n : ℕ} (A B : AddSubgroup (Fin n → ℚ)) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ f : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ), (∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ y) ∧
    f '' localize B p = localize A p

/-- Isometric lattices are in one genus. -/
theorem sameGenus_of_map {n : ℕ} {A B : AddSubgroup (Fin n → ℚ)} (g : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ))
    (hg : ∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) (h : A = B.map (g : (Fin n → ℚ) →+ (Fin n → ℚ))) : SameGenus A B := by
  subst h
  refine fun p _ => ⟨g, hg, ?_⟩
  ext x
  constructor
  · rintro ⟨y, ⟨m, hm, hy⟩, rfl⟩
    exact ⟨m, hm, _, hy, map_nsmul g m y⟩
  · rintro ⟨m, hm, y, hy, hyx⟩
    refine ⟨g.symm x, ⟨m, hm, ?_⟩, g.apply_symm_apply x⟩
    have : m • g.symm x = y := g.injective (by rw [map_nsmul, g.apply_symm_apply]; exact hyx.symm)
    rwa [this]

/-- The genus at `p`, on vectors. -/
theorem SameGenus.at {n : ℕ} {A B : AddSubgroup (Fin n → ℚ)} (h : SameGenus A B) {p : ℕ} (hp : p.Prime) :
    ∃ f : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ), (∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ y) ∧
      (∀ x ∈ A, ∃ m : ℕ, ¬ p ∣ m ∧ ∃ y, f y = x ∧ m • y ∈ B) ∧
      ∀ y ∈ B, ∃ m : ℕ, ¬ p ∣ m ∧ m • f y ∈ A := by
  obtain ⟨f, hf, hfL⟩ := h p hp
  have h1 : ¬ p ∣ 1 := hp.one_lt.ne' ∘ Nat.dvd_one.1
  refine ⟨f, hf, fun x hx => ?_, fun y hy => ?_⟩
  · have hx' : x ∈ localize A p := ⟨1, h1, by rwa [one_nsmul]⟩
    rw [← hfL] at hx'
    obtain ⟨y, ⟨m, hm, hy⟩, rfl⟩ := hx'
    exact ⟨m, hm, y, rfl, hy⟩
  · have hy' : f y ∈ localize A p := by
      rw [← hfL]
      exact ⟨y, ⟨1, h1, by rwa [one_nsmul]⟩, rfl⟩
    exact hy'

/-! ## 4. The genus of `D₄` -/

theorem nsmul_dot {n : ℕ} (m : ℕ) (x y : Fin n → ℚ) : (m • x) ⬝ᵥ y = m * (x ⬝ᵥ y) := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_dotProduct, smul_eq_mul]

theorem dot_nsmul {n : ℕ} (m : ℕ) (x y : Fin n → ℚ) : x ⬝ᵥ (m • y) = m * (x ⬝ᵥ y) := by
  rw [dotProduct_comm, nsmul_dot, dotProduct_comm]

/-- **The dual at a prime**: a vector of the dual of `N` is, at `p`, in the image of the dual of `D₄`. -/
theorem dual_at {N : AddSubgroup V4} {p : ℕ} (hp : p.Prime) {f : V4 ≃ₗ[ℚ] V4} (hf : ∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ y)
    (hB : ∀ y ∈ d4, ∃ m : ℕ, ¬ p ∣ m ∧ m • f y ∈ N) {y : V4} (hy : ∀ n ∈ N, ∃ z : ℤ, f y ⬝ᵥ n = z) :
    ∃ M : ℕ, ¬ p ∣ M ∧ ∃ i j : ℤ, M • y - i • sD - j • tD ∈ d4 := by
  choose m hm hmN using fun i => hB _ (aD4_mem i)
  refine ⟨∏ i, m i, fun h => ?_, d4Like_d4.dual _ fun d hd => ?_⟩
  · obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
    exact hm i hi
  · obtain ⟨c, rfl⟩ := d4_span hd
    have h1 : ∀ i, ∃ z : ℤ, ((∏ i, m i) • y) ⬝ᵥ aD4 i = z := fun i => by
      obtain ⟨z, hz⟩ := hy _ (hmN i)
      rw [dot_nsmul, hf] at hz
      obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
      refine ⟨r * z, ?_⟩
      rw [nsmul_dot, hr]
      push_cast
      rw [← hz]
      ring
    choose z hz using h1
    refine ⟨∑ i, c i * z i, ?_⟩
    rw [dotProduct_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℚ, dotProduct_smul, hz, smul_eq_mul, Int.cast_mul]

/-- **A lattice in the genus of `D₄` has the discriminant form of `D₄`.** -/
theorem d4Like_of_genus {N : AddSubgroup V4} (h : SameGenus N d4) : ∃ a b, D4Like N a b := by
  have hint : ∀ x ∈ N, ∀ y ∈ N, ∃ z : ℤ, x ⬝ᵥ y = z := fun x hx y hy => int_of_local _ fun p hp => by
    obtain ⟨f, hf, hA, -⟩ := h.at hp
    obtain ⟨m, hm, u, rfl, hu⟩ := hA x hx
    obtain ⟨m', hm', v, rfl, hv⟩ := hA y hy
    obtain ⟨z, hz⟩ := d4Like_d4.int _ hu _ hv
    refine ⟨m * m', hp.not_dvd_mul hm hm', z, ?_⟩
    rw [← hz, nsmul_dot, dot_nsmul, hf]
    push_cast
    ring
  have heven : ∀ x ∈ N, ∃ z : ℤ, x ⬝ᵥ x = 2 * z := fun x hx => by
    obtain ⟨z, hz⟩ := int_of_local ((x ⬝ᵥ x) / 2) fun p hp => by
      obtain ⟨f, hf, hA, -⟩ := h.at hp
      obtain ⟨m, hm, u, rfl, hu⟩ := hA x hx
      obtain ⟨z, hz⟩ := d4Like_d4.even _ hu
      refine ⟨m * m, hp.not_dvd_mul hm hm, z, ?_⟩
      rw [nsmul_dot, dot_nsmul] at hz
      rw [hf]
      push_cast
      linarith
    exact ⟨z, by linarith⟩
  -- the glue vectors, from the prime 2
  obtain ⟨f, hf, hA, hB⟩ := h.at Nat.prime_two
  obtain ⟨m, hm, hmN⟩ := hB _ d4Like_d4.a2
  obtain ⟨m', hm', hmN'⟩ := hB _ d4Like_d4.b2
  obtain ⟨r, hr⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
  obtain ⟨r', hr'⟩ : ∃ r', m' = 2 * r' + 1 := ⟨m' / 2, by omega⟩
  have hss : sD ⬝ᵥ sD = 1 := by rw [dot4]; simp only [sD]; norm_num
  have htt : tD ⬝ᵥ tD = 1 := by rw [dot4]; simp [tD]
  have hst : sD ⬝ᵥ tD = 1 / 2 := by rw [dot4]; simp [tD, sD]
  have ha2 : (2 : ℤ) • (m • f sD) ∈ N := by
    rw [map_zsmul] at hmN
    rwa [smul_comm]
  have hb2 : (2 : ℤ) • (m' • f tD) ∈ N := by
    rw [map_zsmul] at hmN'
    rwa [smul_comm]
  have hgl : ∀ (c : V4) (k : ℕ), (∀ d ∈ d4, ∃ z : ℤ, c ⬝ᵥ d = z) → (2 : ℤ) • (k • f c) ∈ N →
      ∀ x ∈ N, ∃ z : ℤ, (k • f c) ⬝ᵥ x = z := by
    intro c k hc h2 x hx
    refine int_of_local _ fun p hp => ?_
    by_cases hp2 : p = 2
    · subst hp2
      obtain ⟨l, hl, u, rfl, hu⟩ := hA x hx
      obtain ⟨z, hz⟩ := hc _ hu
      refine ⟨l, hl, k * z, ?_⟩
      rw [dot_nsmul] at hz
      rw [nsmul_dot, hf]
      push_cast
      rw [← hz]
      ring
    · obtain ⟨z, hz⟩ := hint _ h2 x hx
      refine ⟨2, fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd), z, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℚ, smul_dotProduct, smul_eq_mul] at hz
      exact_mod_cast hz
  refine ⟨m • f sD, m' • f tD, hint, heven, hgl _ _ d4Like_d4.aN ha2, hgl _ _ d4Like_d4.bN hb2,
    ⟨2 * r * r + 2 * r, ?_⟩, ⟨2 * r' * r' + 2 * r', ?_⟩, ⟨2 * r * r' + r + r', ?_⟩, ha2, hb2, fun x hx => ?_⟩
  · rw [nsmul_dot, dot_nsmul, hf, hss, hr]; push_cast; ring
  · rw [nsmul_dot, dot_nsmul, hf, htt, hr']; push_cast; ring
  · rw [nsmul_dot, dot_nsmul, hf, hst, hr, hr']; push_cast; ring
  -- the dual
  obtain ⟨y, rfl⟩ := f.surjective x
  obtain ⟨M, hM, i, j, hij⟩ := dual_at Nat.prime_two hf hB hx
  obtain ⟨R, hR⟩ : ∃ R, M = 2 * R + 1 := ⟨M / 2, by omega⟩
  refine ⟨i, j, mem_of_local _ _ fun p hp => ?_⟩
  by_cases hp2 : p = 2
  · subst hp2
    have hD : (M • y - i • sD - j • tD) + ((i * (1 - M * m)) • sD + (j * (1 - M * m')) • tD) ∈ d4 := by
      refine d4.add_mem hij (mem_of_even d4Like_d4 (Even.mul_left ?_ i) (Even.mul_left ?_ j))
      · exact ⟨-(2 * R * r + R + r), by rw [hR, hr]; push_cast; ring⟩
      · exact ⟨-(2 * R * r' + R + r'), by rw [hR, hr']; push_cast; ring⟩
    obtain ⟨l, hl, hlN⟩ := hB _ hD
    refine ⟨l * M, Nat.prime_two.not_dvd_mul hl hM, ?_⟩
    have e : (M • y - i • sD - j • tD) + ((i * (1 - M * m)) • sD + (j * (1 - M * m')) • tD) =
        M • (y - i • (m • sD) - j • (m' • tD)) := by module
    rw [e, map_nsmul, map_sub, map_sub, map_zsmul, map_zsmul, map_nsmul, map_nsmul] at hlN
    rwa [mul_nsmul']
  · obtain ⟨g, hg, hA', hB'⟩ := h.at hp
    obtain ⟨u, hu⟩ := g.surjective (f y)
    obtain ⟨Q, hQ, i', j', hij'⟩ := dual_at hp hg hB' (y := u) (by rw [hu]; exact hx)
    have hD : (2 : ℤ) • (M • u - M • u) + (2 * Q) • u ∈ d4 := by
      have h1 := d4.add_mem (d4.zsmul_mem hij' 2)
        (d4.add_mem (d4.zsmul_mem d4Like_d4.a2 i') (d4.zsmul_mem d4Like_d4.b2 j'))
      convert h1 using 1
      module
    rw [sub_self, smul_zero, zero_add] at hD
    obtain ⟨l, hl, hlN⟩ := hB' _ hD
    rw [map_nsmul, hu] at hlN
    have h2 : ¬ p ∣ 2 := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd)
    refine ⟨l * (2 * Q), hp.not_dvd_mul hl (hp.not_dvd_mul h2 hQ), ?_⟩
    have e : (l * (2 * Q)) • (f y - i • (m • f sD) - j • (m' • f tD)) =
        l • ((2 * Q) • f y) - (l * Q * i : ℤ) • ((2 : ℤ) • (m • f sD)) - (l * Q * j : ℤ) • ((2 : ℤ) • (m' • f tD)) := by
      module
    rw [e]
    exact N.sub_mem (N.sub_mem hlN (N.zsmul_mem ha2 _)) (N.zsmul_mem hb2 _)

/-- **The genus of `D₄` has class number one**: every lattice of `ℚ⁴` in the genus of `D₄` is carried onto `D₄` by an
invertible isometry of the dot product. The statement that `RH.HurwitzShtuka.d4Moduli` takes as data. -/
theorem d4_class_one {N : AddSubgroup V4} (h : SameGenus N d4) :
    ∃ g : V4 ≃ₗ[ℚ] V4, (∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) ∧ d4 = N.map (g : V4 →+ V4) := by
  obtain ⟨a, b, hab⟩ := d4Like_of_genus h
  exact d4_of_d4Like hab

/-- **The genus of `D₄` is its isometry class.** -/
theorem d4_genus_iff {N : AddSubgroup V4} : SameGenus N d4 ↔ RH.D16Rung.IsIsom N d4 := by
  constructor
  · intro h
    obtain ⟨g, hg, hgN⟩ := d4_class_one h
    exact ⟨g.toLinearMap, hg, hgN.symm⟩
  · rintro ⟨f, hf, hfN⟩
    have hinj : Function.Injective f := fun x y hxy => by
      have : (x - y) ⬝ᵥ (x - y) = 0 := by rw [← hf, map_sub, hxy, sub_self, zero_dotProduct]
      exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 this)
    let e := LinearEquiv.ofInjectiveEndo f hinj
    have he : ∀ x, e x = f x := fun x => congrFun (LinearEquiv.coe_ofInjectiveEndo f _) x
    refine sameGenus_of_map e.symm (fun x y => ?_) ?_
    · rw [← hf, ← he, ← he, e.apply_symm_apply, e.apply_symm_apply]
    · rw [← hfN]
      ext x
      constructor
      · intro hx
        exact ⟨f x, ⟨x, hx, rfl⟩, by rw [← he]; exact e.symm_apply_apply x⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        have : e.symm (f y) = y := by rw [← he]; exact e.symm_apply_apply y
        show e.symm (f y) ∈ N
        rwa [this]

end RH.WittEight

#print axioms RH.WittEight.mem_d4_iff
#print axioms RH.WittEight.vec_mem_d4
#print axioms RH.WittEight.dot4
#print axioms RH.WittEight.d4Like_d4
#print axioms RH.WittEight.aD4_mem
#print axioms RH.WittEight.aD4_gram
#print axioms RH.WittEight.d4_span
#print axioms RH.WittEight.mem_d4_of_dual
#print axioms RH.WittEight.card_roots_d4
#print axioms RH.WittEight.gD4_mul
#print axioms RH.WittEight.gD4_cartan
#print axioms RH.WittEight.d4_of_d4Like
#print axioms RH.WittEight.mem_of_local
#print axioms RH.WittEight.int_of_local
#print axioms RH.WittEight.sameGenus_of_map
#print axioms RH.WittEight.SameGenus.at
#print axioms RH.WittEight.nsmul_dot
#print axioms RH.WittEight.dot_nsmul
#print axioms RH.WittEight.dual_at
#print axioms RH.WittEight.d4Like_of_genus
#print axioms RH.WittEight.d4_class_one
#print axioms RH.WittEight.d4_genus_iff
