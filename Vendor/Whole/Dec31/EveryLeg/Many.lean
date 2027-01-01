import Vendor.Whole.Dec14.AbsoluteShtuka.AbsoluteShtuka

/-!
# One modification with a whole set of primes as legs

Tom, 2026-12-31: "GLN is right mine it", "modify my shit to match or use".

`RH.AbsoluteShtuka.LegModification` allows any finite set of legs, and every instance in the tree has one. constantterm/gln's shtuka over the integers (`ShtukaTheory`, joins record §625) is one modification with every prime of a window as a leg. Here the tree's one-leg modifications of a lattice `L`, one at each prime,
are joined into one.

* `loc L p`: the lattice at `p`. `mem_of_loc`: a vector that is in `L` at every prime is in `L`.
* **`many L A S`**: the vectors that are in `A p` at each `p ∈ S` and in `L` at every other prime. **`loc_many`**: so its lattice at `p ∈ S` is that of `A p`, and elsewhere that of `L`.
* **`down_many`**, **`up_many`**: its two indices are the products of the indices at the legs. `everyLeg`: a `LegModification` with `legs = S`.
* `many_empty`, `many_singleton`: no leg gives `L`, one leg gives `A p`. **`step_down`**, **`step_up`**: a leg `q` put on a configuration `S` is a step at `q` alone, with the indices of the one leg `A q`. **`many_union`**: so the legs can be put on in any order, all at once or one after the other.
* `integral_many`, `even_many`: it is integral and even if each `A p` is.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EveryLeg

open RH.AbsoluteShtuka Finset

variable {V : Type*} [AddCommGroup V]

/-! ## The lattice at a prime -/

/-- The lattice at `p`: the vectors with a multiple prime to `p` in `L`. -/
def loc (L : AddSubgroup V) (p : ℕ) : AddSubgroup V where
  carrier := {x | ∃ m : ℕ, m.Coprime p ∧ m • x ∈ L}
  zero_mem' := ⟨1, Nat.coprime_one_left p, by rw [smul_zero]; exact L.zero_mem⟩
  add_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m * n, Nat.Coprime.mul_left hm hn, ?_⟩
    rw [smul_add]
    refine L.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact L.nsmul_mem hx n
    · rw [mul_smul]; exact L.nsmul_mem hy m
  neg_mem' := by rintro x ⟨m, hm, hx⟩; exact ⟨m, hm, by rw [smul_neg]; exact L.neg_mem hx⟩

theorem mem_loc {L : AddSubgroup V} {p : ℕ} {x : V} : x ∈ loc L p ↔ ∃ m : ℕ, m.Coprime p ∧ m • x ∈ L := Iff.rfl

/-- It is the tree's `localize`. -/
theorem coe_loc (L : AddSubgroup V) {p : ℕ} (hp : p.Prime) : (loc L p : Set V) = localize L p := by
  ext x
  constructor
  · rintro ⟨m, hm, hx⟩; exact ⟨m, (Nat.Prime.coprime_iff_not_dvd hp).1 hm.symm, hx⟩
  · rintro ⟨m, hm, hx⟩; exact ⟨m, ((Nat.Prime.coprime_iff_not_dvd hp).2 hm).symm, hx⟩

theorem le_loc (L : AddSubgroup V) (p : ℕ) : L ≤ loc L p := fun x hx => ⟨1, Nat.coprime_one_left p, by rwa [one_smul]⟩

theorem loc_mono {H K : AddSubgroup V} (h : H ≤ K) (p : ℕ) : loc H p ≤ loc K p := fun _ ⟨m, hm, hx⟩ => ⟨m, hm, h hx⟩

theorem mem_loc_of_smul {L : AddSubgroup V} {p m : ℕ} (hm : m.Coprime p) {x : V} (h : m • x ∈ loc L p) : x ∈ loc L p := by
  obtain ⟨n, hn, hx⟩ := h
  exact ⟨n * m, Nat.Coprime.mul_left hn hm, by rwa [mul_smul]⟩

theorem gcd_smul_mem {L : AddSubgroup V} {m k : ℕ} {x : V} (h1 : m • x ∈ L) (h2 : k • x ∈ L) : (m.gcd k) • x ∈ L := by
  have e : (m.gcd k) • x = m.gcdA k • (m • x) + m.gcdB k • (k • x) := by
    rw [← natCast_zsmul, Nat.gcd_eq_gcd_ab, add_smul, mul_comm, mul_smul, mul_comm (k : ℤ), mul_smul, natCast_zsmul, natCast_zsmul]
  rw [e]; exact L.add_mem (L.zsmul_mem h1 _) (L.zsmul_mem h2 _)

/-- **A vector that is in `L` at every prime is in `L`.** -/
theorem mem_of_loc {L : AddSubgroup V} {x : V} (h : ∀ p : ℕ, p.Prime → x ∈ loc L p) : x ∈ L := by
  classical
  have h0 : ∃ m : ℕ, 0 < m ∧ m • x ∈ L := by
    obtain ⟨m, hm, hx⟩ := h 2 Nat.prime_two
    refine ⟨m, Nat.pos_of_ne_zero fun h0 => ?_, hx⟩
    rw [h0, Nat.coprime_zero_left] at hm; norm_num at hm
  obtain ⟨hpos, hmem⟩ := Nat.find_spec h0
  set m := Nat.find h0 with hm
  by_cases h1 : m = 1
  · rw [h1, one_smul] at hmem; exact hmem
  · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨k, hk, hkx⟩ := h p hp
    have h2 := gcd_smul_mem hmem hkx
    have h3 : m ≤ m.gcd k := Nat.find_min' h0 ⟨Nat.gcd_pos_of_pos_left k hpos, h2⟩
    have h4 : m.gcd k = m := le_antisymm (Nat.gcd_le_left k hpos) h3
    have h5 : p ∣ k := hpm.trans (h4 ▸ Nat.gcd_dvd_right m k)
    exact absurd (Nat.Coprime.eq_one_of_dvd hk.symm h5) hp.one_lt.ne'

/-- Two lattices with the same lattice at every prime are equal. -/
theorem ext_loc {G G' : AddSubgroup V} (h : ∀ p : ℕ, p.Prime → loc G p = loc G' p) : G = G' :=
  le_antisymm (fun _ hx => mem_of_loc fun p hp => h p hp ▸ le_loc G p hx) fun _ hx => mem_of_loc fun p hp => (h p hp).symm ▸ le_loc G' p hx

/-- A power of `p` and a number prime to `p` put a vector in a lattice between them. -/
theorem mem_of_pow {L : AddSubgroup V} {p a m : ℕ} (hm : m.Coprime p) {x : V} (h1 : p ^ a • x ∈ L) (h2 : m • x ∈ L) : x ∈ L := by
  have h := gcd_smul_mem h1 h2
  rwa [(Nat.Coprime.pow_right a hm).symm, one_smul] at h

/-! ## Indices that are prime to each other -/

theorem relIndex_inf_coprime {A B K : AddSubgroup V} (hA : A.relIndex K ≠ 0) (hB : B.relIndex K ≠ 0) (h : (A.relIndex K).Coprime (B.relIndex K)) :
    (A ⊓ B).relIndex K = A.relIndex K * B.relIndex K := by
  have h1 : A.relIndex K ∣ (A ⊓ B).relIndex K := AddSubgroup.relIndex_dvd_of_le_left K inf_le_left
  have h2 : B.relIndex K ∣ (A ⊓ B).relIndex K := AddSubgroup.relIndex_dvd_of_le_left K inf_le_right
  have h3 : (A ⊓ B).relIndex K ≠ 0 := AddSubgroup.relIndex_inf_ne_zero hA hB
  exact le_antisymm AddSubgroup.relIndex_inf_le (Nat.le_of_dvd (Nat.pos_of_ne_zero h3) (h.mul_dvd_of_dvd_of_dvd h1 h2))

theorem relIndex_inf_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (H : ℕ → AddSubgroup V) (K : AddSubgroup V) (h : ∀ p ∈ S, ∃ a, (H p).relIndex K = p ^ a) :
    (S.inf H).relIndex K = ∏ p ∈ S, (H p).relIndex K := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [inf_empty, prod_empty, AddSubgroup.relIndex_eq_one]; exact le_top
  | insert q S hq ih =>
    have ih' := ih (fun p hp => hS p (mem_insert_of_mem hp)) fun p hp => h p (mem_insert_of_mem hp)
    obtain ⟨a, ha⟩ := h q (mem_insert_self q S)
    have hq' := hS q (mem_insert_self q S)
    have hc : ((H q).relIndex K).Coprime ((S.inf H).relIndex K) := by
      rw [ih', ha]
      refine Nat.Coprime.prod_right fun p hp => ?_
      obtain ⟨b, hb⟩ := h p (mem_insert_of_mem hp)
      rw [hb]
      exact Nat.Coprime.pow a b ((Nat.coprime_primes hq' (hS p (mem_insert_of_mem hp))).2 fun e => hq (e ▸ hp))
    rw [inf_insert, relIndex_inf_coprime ?_ ?_ hc, prod_insert hq, ih']
    · rw [ha]; exact pow_ne_zero _ hq'.ne_zero
    · rw [ih']; exact prod_ne_zero_iff.2 fun p hp => by
        obtain ⟨b, hb⟩ := h p (mem_insert_of_mem hp)
        rw [hb]; exact pow_ne_zero _ (hS p (mem_insert_of_mem hp)).ne_zero

/-! ## The legs joined -/

/-- One-leg modifications of `L` at the primes of `S`: `A p` differs from `L` only at `p`. -/
structure Fam (L : AddSubgroup V) (A : ℕ → AddSubgroup V) (S : Finset ℕ) : Prop where
  prime : ∀ p ∈ S, p.Prime
  down : ∀ p ∈ S, ∃ a, (L ⊓ A p).relIndex L = p ^ a
  up : ∀ p ∈ S, ∃ b, (L ⊓ A p).relIndex (A p) = p ^ b

open Classical in
/-- **The legs of `S` put on `L` at once**: the vectors that are in `A p` at each `p ∈ S`, and in `L` at every other prime. -/
def many (L : AddSubgroup V) (A : ℕ → AddSubgroup V) (S : Finset ℕ) : AddSubgroup V := ⨅ p : ℕ, ⨅ _ : p.Prime, loc (if p ∈ S then A p else L) p

variable {L : AddSubgroup V} {A : ℕ → AddSubgroup V} {S T : Finset ℕ}

open Classical in
theorem mem_many {x : V} : x ∈ many L A S ↔ ∀ p : ℕ, p.Prime → x ∈ loc (if p ∈ S then A p else L) p := by simp only [many, AddSubgroup.mem_iInf]

theorem Fam.sub (h : Fam L A T) (hS : S ⊆ T) : Fam L A S := ⟨fun p hp => h.prime p (hS hp), fun p hp => h.down p (hS hp), fun p hp => h.up p (hS hp)⟩

/-- A power of `p` carries `L` into `A p`. -/
theorem Fam.pow_down (h : Fam L A S) {p : ℕ} (hp : p ∈ S) : ∃ a : ℕ, ∀ x ∈ L, p ^ a • x ∈ A p := by
  obtain ⟨a, ha⟩ := h.down p hp
  exact ⟨a, fun x hx => (ha ▸ AddSubgroup.nsmul_relIndex_mem (L ⊓ A p) hx : p ^ a • x ∈ L ⊓ A p).2⟩

/-- A power of `p` carries `A p` into `L`. -/
theorem Fam.pow_up (h : Fam L A S) {p : ℕ} (hp : p ∈ S) : ∃ b : ℕ, ∀ x ∈ A p, p ^ b • x ∈ L := by
  obtain ⟨b, hb⟩ := h.up p hp
  exact ⟨b, fun x hx => (hb ▸ AddSubgroup.nsmul_relIndex_mem (L ⊓ A p) hx : p ^ b • x ∈ L ⊓ A p).1⟩

/-- Off its leg, `A p` is `L`. -/
theorem Fam.loc_off (h : Fam L A S) {p q : ℕ} (hp : p ∈ S) (hq : q.Prime) (hne : q ≠ p) : loc (A p) q = loc L q := by
  have hc : ∀ k : ℕ, (p ^ k).Coprime q := fun k => Nat.Coprime.pow_left k ((Nat.coprime_primes (h.prime p hp) hq).2 hne.symm)
  obtain ⟨a, ha⟩ := h.pow_down hp
  obtain ⟨b, hb⟩ := h.pow_up hp
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨m, hm, hx⟩ := hx; exact mem_loc_of_smul hm (mem_loc_of_smul (hc b) (le_loc _ _ (hb _ hx)))
  · obtain ⟨m, hm, hx⟩ := hx; exact mem_loc_of_smul hm (mem_loc_of_smul (hc a) (le_loc _ _ (ha _ hx)))

open Classical in
/-- **The lattice of `many` at each prime**: that of `A p` at a leg, that of `L` elsewhere. -/
theorem loc_many (h : Fam L A S) {p : ℕ} (hp : p.Prime) : loc (many L A S) p = loc (if p ∈ S then A p else L) p := by
  refine le_antisymm (fun x ⟨m, hm, hx⟩ => mem_loc_of_smul hm (mem_many.1 hx p hp)) fun x hx => ?_
  -- a common multiplier, prime to `p`, that carries `L` into `A q` for every other leg `q`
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
        refine AddSubgroup.nsmul_mem _ ?_ m
        obtain ⟨n, hn, hy⟩ := hy
        exact ⟨n, hn, by rw [smul_comm]; exact ha _ hy⟩
      · rw [mul_comm, mul_smul]; exact AddSubgroup.nsmul_mem _ (h1 r hr y hy) _
  obtain ⟨m, hm, h1⟩ := key (S.erase p) (erase_subset p S) (notMem_erase p S)
  obtain ⟨n, hn, hy⟩ := hx
  refine ⟨m * n, Nat.Coprime.mul_left hm hn, mem_many.2 fun q hq => ?_⟩
  by_cases hqp : q = p
  · subst hqp; rw [mul_smul]; exact AddSubgroup.nsmul_mem _ (le_loc _ _ hy) m
  · have h2 : n • x ∈ loc L q := by
      by_cases hpS : p ∈ S
      · rw [if_pos hpS] at hy; rw [← h.loc_off hpS hq hqp]; exact le_loc _ _ hy
      · rw [if_neg hpS] at hy; exact le_loc _ _ hy
    rw [mul_smul]
    by_cases hqS : q ∈ S
    · rw [if_pos hqS]; exact h1 q (mem_erase.2 ⟨hqp, hqS⟩) _ h2
    · rw [if_neg hqS]; exact AddSubgroup.nsmul_mem _ h2 m

theorem loc_many_leg (h : Fam L A S) {p : ℕ} (hp : p ∈ S) : loc (many L A S) p = loc (A p) p := by rw [loc_many h (h.prime p hp), if_pos hp]
theorem loc_many_off (h : Fam L A S) {p : ℕ} (hp : p.Prime) (hS : p ∉ S) : loc (many L A S) p = loc L p := by rw [loc_many h hp, if_neg hS]

/-- With no legs it is `L`. -/
theorem many_empty (L : AddSubgroup V) (A : ℕ → AddSubgroup V) : many L A ∅ = L :=
  ext_loc fun p hp => loc_many_off ⟨fun p hp => absurd hp (notMem_empty p), fun p hp => absurd hp (notMem_empty p), fun p hp => absurd hp (notMem_empty p)⟩ hp (notMem_empty p)

/-- With one leg it is the one-leg modification. -/
theorem many_singleton {p : ℕ} (h : Fam L A {p}) : many L A {p} = A p := by
  refine ext_loc fun q hq => ?_
  by_cases e : q = p
  · subst e; exact loc_many_leg h (mem_singleton_self q)
  · rw [loc_many_off h hq (fun h1 => e (mem_singleton.1 h1)), h.loc_off (mem_singleton_self p) hq e]

/-! ## Its indices -/

/-- In `L`, being in `A p` at `p` is being in `A p`. -/
theorem Fam.mem_iff (h : Fam L A S) {p : ℕ} (hp : p ∈ S) {x : V} (hx : x ∈ L) : x ∈ loc (A p) p ↔ x ∈ A p := by
  refine ⟨fun ⟨m, hm, h1⟩ => ?_, fun h1 => le_loc _ _ h1⟩
  obtain ⟨a, ha⟩ := h.pow_down hp
  exact mem_of_pow hm (ha x hx) h1

/-- In `A p`, being in `L` at `p` is being in `L`. -/
theorem Fam.mem_iff' (h : Fam L A S) {p : ℕ} (hp : p ∈ S) {x : V} (hx : x ∈ A p) : x ∈ loc L p ↔ x ∈ L := by
  refine ⟨fun ⟨m, hm, h1⟩ => ?_, fun h1 => le_loc _ _ h1⟩
  obtain ⟨b, hb⟩ := h.pow_up hp
  exact mem_of_pow hm (hb x hx) h1

theorem inf_many (h : Fam L A S) : L ⊓ many L A S = S.inf A ⊓ L := by
  ext x
  rw [AddSubgroup.mem_inf, AddSubgroup.mem_inf, and_comm]
  refine and_congr_left fun hx => ?_
  rw [mem_many, Finset.inf_eq_iInf]
  simp only [AddSubgroup.mem_iInf]
  constructor
  · intro h1 p hp; have h2 := h1 p (h.prime p hp); rw [if_pos hp] at h2; exact (h.mem_iff hp hx).1 h2
  · intro h1 p hp
    by_cases hS : p ∈ S
    · rw [if_pos hS]; exact le_loc _ _ (h1 p hS)
    · rw [if_neg hS]; exact le_loc _ _ hx

/-- **The step down is the product of the steps down at the legs.** -/
theorem down_many (h : Fam L A S) : (L ⊓ many L A S).relIndex L = ∏ p ∈ S, (L ⊓ A p).relIndex L := by
  have e : ∀ p, (A p).relIndex L = (L ⊓ A p).relIndex L := fun p => by rw [inf_comm, AddSubgroup.inf_relIndex_right]
  rw [inf_many h, AddSubgroup.inf_relIndex_right, relIndex_inf_prod h.prime A L fun p hp => by rw [e]; exact h.down p hp]
  exact prod_congr rfl fun p _ => e p

theorem inf_many' (h : Fam L A S) : L ⊓ many L A S = S.inf (loc L) ⊓ many L A S := by
  ext x
  rw [AddSubgroup.mem_inf, AddSubgroup.mem_inf]
  refine and_congr_left fun hx => ?_
  rw [Finset.inf_eq_iInf]
  simp only [AddSubgroup.mem_iInf]
  refine ⟨fun h1 p _ => le_loc _ _ h1, fun h1 => mem_of_loc fun p hp => ?_⟩
  by_cases hS : p ∈ S
  · exact h1 p hS
  · rw [← loc_many_off h hp hS]; exact le_loc _ _ hx

/-- At a leg, `many` and `A p` have the same index over `L`. -/
theorem relIndex_leg (h : Fam L A S) {p : ℕ} (hp : p ∈ S) : (loc L p).relIndex (many L A S) = (L ⊓ A p).relIndex (A p) := by
  obtain ⟨b, hb⟩ := h.pow_up hp
  have key : ∀ M : AddSubgroup V, loc M p = loc (A p) p → M ⊔ loc L p = loc (A p) p ⊔ loc L p := fun M hM => by
    refine le_antisymm (sup_le_sup_right (hM ▸ le_loc M p) _) (sup_le ?_ le_sup_right)
    intro y hy
    obtain ⟨m, hm, h1⟩ := (hM ▸ hy : y ∈ loc M p)
    obtain ⟨n, hn, h2⟩ := hy
    have h3 : p ^ b • y ∈ loc L p := ⟨n, hn, by rw [smul_comm]; exact hb _ h2⟩
    have h4 : (p ^ b).gcd m = 1 := (Nat.Coprime.pow_right b hm).symm
    have h5 := gcd_smul_mem (L := M ⊔ loc L p) (m := p ^ b) (k := m) (x := y) (AddSubgroup.mem_sup_right h3) (AddSubgroup.mem_sup_left h1)
    rwa [h4, one_smul] at h5
  have h1 := key _ (loc_many_leg h hp)
  have h2 := key (A p) rfl
  have h3 : L ⊓ A p = loc L p ⊓ A p := by
    ext x; rw [AddSubgroup.mem_inf, AddSubgroup.mem_inf]; exact and_congr_left fun hx => (h.mem_iff' hp hx).symm
  rw [h3, AddSubgroup.inf_relIndex_right, ← AddSubgroup.relIndex_sup_right, h1, ← h2, AddSubgroup.relIndex_sup_right]

/-- **The step up is the product of the steps up at the legs.** -/
theorem up_many (h : Fam L A S) : (L ⊓ many L A S).relIndex (many L A S) = ∏ p ∈ S, (L ⊓ A p).relIndex (A p) := by
  rw [inf_many' h, AddSubgroup.inf_relIndex_right, relIndex_inf_prod h.prime (loc L) _ fun p hp => by rw [relIndex_leg h hp]; exact h.up p hp]
  exact prod_congr rfl fun p hp => relIndex_leg h hp

theorem primeFactors_prod_pow (hS : ∀ p ∈ S, p.Prime) {f : ℕ → ℕ} (hf : ∀ p ∈ S, ∃ a, f p = p ^ a) : ∏ p ∈ S, f p ≠ 0 ∧ (∏ p ∈ S, f p).primeFactors ⊆ S := by
  have h0 : ∏ p ∈ S, f p ≠ 0 := prod_ne_zero_iff.2 fun p hp => by obtain ⟨a, ha⟩ := hf p hp; rw [ha]; exact pow_ne_zero _ (hS p hp).ne_zero
  refine ⟨h0, fun q hq => ?_⟩
  obtain ⟨hq1, hq2, _⟩ := Nat.mem_primeFactors.1 hq
  obtain ⟨p, hp, h1⟩ := (Prime.dvd_finsetProd_iff hq1.prime _).1 hq2
  obtain ⟨a, ha⟩ := hf p hp
  rw [ha] at h1
  rw [(Nat.prime_dvd_prime_iff_eq hq1 (hS p hp)).1 (hq1.dvd_of_dvd_pow h1)]; exact hp

/-- **One modification with every prime of `S` as a leg.** -/
def everyLeg (h : Fam L A S) : LegModification V where
  L := L
  L' := many L A S
  legs := S
  legs_prime := h.prime
  down_ne_zero := by rw [down_many h]; exact (primeFactors_prod_pow h.prime h.down).1
  up_ne_zero := by rw [up_many h]; exact (primeFactors_prod_pow h.prime h.up).1
  down_legs := by rw [down_many h]; exact (primeFactors_prod_pow h.prime h.down).2
  up_legs := by rw [up_many h]; exact (primeFactors_prod_pow h.prime h.up).2

/-! ## One leg after the other -/

/-- The index of a lattice over `loc J' p` sees only its lattice at `p`. -/
theorem relIndex_of_loc {J' M M' : AddSubgroup V} {p a : ℕ} (h1 : loc M p = loc M' p) (h2 : ∀ y ∈ loc M p, p ^ a • y ∈ loc J' p) : (loc J' p).relIndex M = (loc J' p).relIndex M' := by
  have key : ∀ N : AddSubgroup V, loc N p = loc M p → N ⊔ loc J' p = loc M p ⊔ loc J' p := fun N hN => by
    refine le_antisymm (sup_le_sup_right (hN ▸ le_loc N p) _) (sup_le (fun y hy => ?_) le_sup_right)
    obtain ⟨m, hm, h3⟩ := (hN ▸ hy : y ∈ loc N p)
    have h5 := gcd_smul_mem (L := N ⊔ loc J' p) (m := p ^ a) (k := m) (x := y) (AddSubgroup.mem_sup_right (h2 y hy)) (AddSubgroup.mem_sup_left h3)
    rwa [show (p ^ a).gcd m = 1 from (Nat.Coprime.pow_right a hm).symm, one_smul] at h5
  rw [← AddSubgroup.relIndex_sup_right, key M rfl, ← key M' h1.symm, AddSubgroup.relIndex_sup_right]

/-- Between the legs `S` and `S ∪ {q}` only the place `q` changes. -/
theorem mem_insert_iff [DecidableEq ℕ] {q : ℕ} (hq : q.Prime) {x : V} (hx : x ∈ many L A S) : x ∈ many L A (insert q S) ↔ x ∈ loc (A q) q := by
  classical
  refine ⟨fun h => by have := mem_many.1 h q hq; rwa [if_pos (mem_insert_self q S)] at this, fun h => mem_many.2 fun p hp => ?_⟩
  by_cases e : p = q
  · subst e; rwa [if_pos (mem_insert_self p S)]
  · have := mem_many.1 hx p hp
    by_cases hS : p ∈ S
    · rw [if_pos (mem_insert_of_mem hS)]; rwa [if_pos hS] at this
    · rw [if_neg fun h1 => (mem_insert.1 h1).elim e hS]; rwa [if_neg hS] at this

theorem mem_insert_iff' [DecidableEq ℕ] {q : ℕ} (hq : q.Prime) (hqS : q ∉ S) {x : V} (hx : x ∈ many L A (insert q S)) : x ∈ many L A S ↔ x ∈ loc L q := by
  classical
  refine ⟨fun h => by have := mem_many.1 h q hq; rwa [if_neg hqS] at this, fun h => mem_many.2 fun p hp => ?_⟩
  by_cases e : p = q
  · subst e; rwa [if_neg hqS]
  · have := mem_many.1 hx p hp
    by_cases hS : p ∈ S
    · rw [if_pos hS]; rwa [if_pos (mem_insert_of_mem hS)] at this
    · rw [if_neg hS]; rwa [if_neg fun h1 => (mem_insert.1 h1).elim e hS] at this

/-- **Putting the leg `q` on a configuration `S` is a step at `q` alone**, down by the index of the one leg `A q`. -/
theorem step_down [DecidableEq ℕ] {q : ℕ} (h : Fam L A (insert q S)) (hqS : q ∉ S) : (many L A S ⊓ many L A (insert q S)).relIndex (many L A S) = (L ⊓ A q).relIndex L := by
  have hqi := mem_insert_self q S
  have hq := h.prime q hqi
  have hS := h.sub (subset_insert q S)
  obtain ⟨a, ha⟩ := h.pow_down hqi
  have e1 : many L A S ⊓ many L A (insert q S) = loc (A q) q ⊓ many L A S := by
    ext x; rw [AddSubgroup.mem_inf, AddSubgroup.mem_inf, and_comm]; exact and_congr_left fun hx => mem_insert_iff hq hx
  have e2 : L ⊓ A q = loc (A q) q ⊓ L := by
    ext x; rw [AddSubgroup.mem_inf, AddSubgroup.mem_inf, and_comm]; exact and_congr_left fun hx => (h.mem_iff hqi hx).symm
  rw [e1, e2, AddSubgroup.inf_relIndex_right, AddSubgroup.inf_relIndex_right]
  refine relIndex_of_loc (a := a) (loc_many_off hS hq hqS) fun y hy => ?_
  rw [loc_many_off hS hq hqS] at hy
  obtain ⟨m, hm, hy⟩ := hy
  exact ⟨m, hm, by rw [smul_comm]; exact ha _ hy⟩

/-- Up by the index of the one leg `A q`. -/
theorem step_up [DecidableEq ℕ] {q : ℕ} (h : Fam L A (insert q S)) (hqS : q ∉ S) : (many L A S ⊓ many L A (insert q S)).relIndex (many L A (insert q S)) = (L ⊓ A q).relIndex (A q) := by
  have hqi := mem_insert_self q S
  have hq := h.prime q hqi
  obtain ⟨b, hb⟩ := h.pow_up hqi
  have e1 : many L A S ⊓ many L A (insert q S) = loc L q ⊓ many L A (insert q S) := by
    ext x; rw [AddSubgroup.mem_inf, AddSubgroup.mem_inf]; exact and_congr_left fun hx => mem_insert_iff' hq hqS hx
  have e2 : L ⊓ A q = loc L q ⊓ A q := by
    ext x; rw [AddSubgroup.mem_inf, AddSubgroup.mem_inf]; exact and_congr_left fun hx => (h.mem_iff' hqi hx).symm
  rw [e1, e2, AddSubgroup.inf_relIndex_right, AddSubgroup.inf_relIndex_right]
  refine relIndex_of_loc (a := b) (loc_many_leg h hqi) fun y hy => ?_
  rw [loc_many_leg h hqi] at hy
  obtain ⟨m, hm, hy⟩ := hy
  exact ⟨m, hm, by rw [smul_comm]; exact hb _ hy⟩

/-- The further legs, as one-leg modifications of the configuration `S`. -/
theorem fam_step [DecidableEq ℕ] (h : Fam L A (S ∪ T)) (hd : Disjoint S T) : Fam (many L A S) (fun q => many L A (insert q S)) T := by
  have key : ∀ q ∈ T, Fam L A (insert q S) ∧ q ∉ S := fun q hq =>
    ⟨h.sub (insert_subset (mem_union_right S hq) subset_union_left), fun h1 => disjoint_left.1 hd h1 hq⟩
  exact ⟨fun q hq => h.prime q (mem_union_right S hq), fun q hq => by rw [step_down (key q hq).1 (key q hq).2]; exact h.down q (mem_union_right S hq),
    fun q hq => by rw [step_up (key q hq).1 (key q hq).2]; exact h.up q (mem_union_right S hq)⟩

/-- **The legs can be put on in any order**: the legs `T` put on the configuration `S` give the configuration `S ∪ T`. -/
theorem many_union [DecidableEq ℕ] (h : Fam L A (S ∪ T)) (hd : Disjoint S T) : many (many L A S) (fun q => many L A (insert q S)) T = many L A (S ∪ T) := by
  have h' := fam_step h hd
  refine ext_loc fun p hp => ?_
  by_cases hT : p ∈ T
  · rw [loc_many_leg h' hT, loc_many_leg h (mem_union_right S hT)]
    exact loc_many_leg (h.sub (insert_subset (mem_union_right S hT) subset_union_left)) (mem_insert_self p S)
  · rw [loc_many_off h' hp hT]
    by_cases hS : p ∈ S
    · rw [loc_many_leg (h.sub subset_union_left) hS, loc_many_leg h (mem_union_left T hS)]
    · rw [loc_many_off (h.sub subset_union_left) hp hS, loc_many_off h hp fun h1 => (mem_union.1 h1).elim hS hT]

/-! ## The form -/

variable [Module ℚ V] {B : LinearMap.BilinForm ℚ V}

theorem int_of_loc {q : ℚ} (h : ∀ p : ℕ, p.Prime → ∃ m : ℕ, m.Coprime p ∧ ∃ z : ℤ, (m : ℚ) * q = z) : ∃ z : ℤ, q = z := by
  have h1 : q ∈ (Int.castAddHom ℚ).range := mem_of_loc fun p hp => by
    obtain ⟨m, hm, z, hz⟩ := h p hp
    exact ⟨m, hm, z, by rw [nsmul_eq_mul, hz]; rfl⟩
  obtain ⟨z, hz⟩ := h1
  exact ⟨z, hz.symm⟩

theorem integral_many (hL : IsIntegral B L) (hA : ∀ p ∈ S, IsIntegral B (A p)) : IsIntegral B (many L A S) := by
  classical
  intro x hx y hy
  refine int_of_loc fun p hp => ?_
  have hF : IsIntegral B (if p ∈ S then A p else L) := by split_ifs with h1; exacts [hA p h1, hL]
  obtain ⟨m, hm, h1⟩ := mem_many.1 hx p hp
  obtain ⟨n, hn, h2⟩ := mem_many.1 hy p hp
  obtain ⟨z, hz⟩ := hF _ h1 _ h2
  refine ⟨m * n, Nat.Coprime.mul_left hm hn, z, ?_⟩
  rw [← hz, map_nsmul, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, nsmul_eq_mul]; push_cast; ring

theorem even_many (hL : IsEven B L) (hA : ∀ p ∈ S, IsEven B (A p)) : IsEven B (many L A S) := by
  classical
  intro x hx
  obtain ⟨z, hz⟩ := int_of_loc (q := B x x / 2) fun p hp => by
    have hF : IsEven B (if p ∈ S then A p else L) := by split_ifs with h1; exacts [hA p h1, hL]
    obtain ⟨m, hm, h1⟩ := mem_many.1 hx p hp
    obtain ⟨z, hz⟩ := hF _ h1
    refine ⟨m * m, Nat.Coprime.mul_left hm hm, z, ?_⟩
    rw [map_nsmul, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at hz
    push_cast; linarith
  exact ⟨z, by linarith⟩

end RH.EveryLeg

end

#print axioms RH.EveryLeg.loc_many
#print axioms RH.EveryLeg.down_many
#print axioms RH.EveryLeg.up_many
#print axioms RH.EveryLeg.step_down
#print axioms RH.EveryLeg.step_up
#print axioms RH.EveryLeg.many_union
#print axioms RH.EveryLeg.integral_many
#print axioms RH.EveryLeg.even_many
