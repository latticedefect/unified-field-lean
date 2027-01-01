import Mathlib
import Vendor.Whole.Dec31.ThesisCh5.FlipOrbits
import Vendor.Whole.Dec31.JL167.JL
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 5 §5.3.8, §5.5.5: Bowen–Lanford for the isogeny network, and the pencil over the fourteen newforms

Thesis chapter 5 (September text); work list items 139, 140, 224, 225, 226 (the combinatorial half of Bowen–Lanford,
the pencil's product over the newforms, the parity obstruction).

## 1. Periodic points counted by their exact periods (any map)

For any `f : X → X` whose periodic points of each period are finite: the points of period `n` are the disjoint union, over
`d ∣ n`, of the points of exact period `d` (`card_periodic_eq_sum`), and the points of exact period `d` fall into orbits of
exactly `d` points each (`card_exact_eq_mul`). So `#Fix(fⁿ) = Σ_{d∣n} d·π_d` with `π_d` the number of periodic orbits of
length `d` (`periodic_eq_orbit_sum`). Mathlib's `Function.minimalPeriod` and its lemmas; no counting theorem of this
kind was in the tree (searched: minimal period, periodic points, necklace, Bowen).

## 2. The edge shift of a multigraph

For a relation `A` on a finite set of states, the chains `s : ℕ → E` with `A (s k) (s (k + 1))` under the shift
(`shift`). Its points of period `n ≥ 1` are the closed paths of length `n` (`fixEquiv`), counted by the trace of the
`n`-th power of the 0/1 matrix of `A` (`card_path`, `card_fix`). For a multigraph `B` (a nonnegative integer matrix) the
states are the edges, `A e e'` when `e` ends where `e'` starts, and the trace is `tr Bⁿ` (`edge_trace`).

## 3. At 167: the `π_d` of the thesis are the prime flip-orbits

`FlipOrbits.orbitWeight B167 d = d · π_d` where `π_d` is **the number of prime closed orbits of length `d` of the directed
2-isogeny flip dynamics** (`orbitWeight_eq_orbits`, by Möbius uniqueness against `FlipOrbits.walks_are_orbit_sums`); with
the tree's `FlipOrbits.prime_orbits_167`, `π_d = 4, 23, 10, 57, 56, 294, 348, 1633, 2380, 10138, 17319, 66881`
(`prime_orbits_167_counted`). This is the combinatorial half of Bowen–Lanford; `FlipOrbits.det_as_orbits` is the
analytic half (the determinant as the exponential of the orbit sums).

## 4. The pencil

* Item 140: `det((1 + 2t²)I − tB) = (1 + 2t²)^{15} det(I − uB)` with `u = t/(1 + 2t²)` (`pencil_rescale`).
* **Item 224: `det((1 + 2u²)I − uB₂(167)) = (1 − u)(1 − 2u) Π_f (1 − a_f(2)u + 2u²)`, the product over the fourteen newforms
  of `S₂(Γ₀(167))`** (the roots of the characteristic polynomial of `T₂`, by the tree's Jacquet–Langlands
  `JL167.jl167_charpoly`) (`pencil_newforms`).
* Item 225: the out-degree sum is `45`, odd, so `|E| − |V| = 45/2 − 15` is not an integer and no undirected multigraph has
  these data; the symmetrised matrix has row sums in `{3, 4, 5}`; and Möbius inversion of the pencil's power sums
  `c₁ = tr B = 4`, `c₂ = tr(B² − 4) = −10` gives `2π₂ = c₂ − c₁ = −14`, i.e. `π₂ = −7 < 0` (`pencil_parity`): the pencil is
  not the zeta function of a graph, as the chapter itself found.
-/

open Function

namespace RH.ThesisCh5.BowenLanford

/-! ## 1. Periodic points by exact period -/

section Dynamics

variable {X : Type*} (f : X → X)

/-- The orbit of `x`. -/
def orbit (x : X) : Set X := Set.range fun i : ℕ => f^[i] x

/-- The periodic orbits of length `d`: the **prime orbits**. -/
def primeOrbits (d : ℕ) : Set (Set X) := {o | ∃ x, minimalPeriod f x = d ∧ o = orbit f x}

/-- The number of prime orbits of length `d`. -/
noncomputable def primeCount (d : ℕ) : ℕ := (primeOrbits f d).ncard

variable {f}

theorem orbit_of_mem {x y : X} (hx : x ∈ periodicPts f) (hy : y ∈ orbit f x) : orbit f y = orbit f x := by
  obtain ⟨i, rfl⟩ := hy
  obtain ⟨d, hd, hper⟩ := hx
  ext z
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨j + i, ?_⟩
    show f^[j + i] x = f^[j] (f^[i] x)
    rw [iterate_add_apply]
  · rintro ⟨j, rfl⟩
    refine ⟨d * (i + 1) - i + j, ?_⟩
    show f^[d * (i + 1) - i + j] (f^[i] x) = f^[j] x
    rw [← iterate_add_apply]
    have : d * (i + 1) - i + j + i = j + d * (i + 1) := by
      have : i ≤ d * (i + 1) := by nlinarith
      omega
    rw [this, iterate_add_apply, (hper.mul_const (i + 1)).eq]

theorem self_mem_orbit (x : X) : x ∈ orbit f x := ⟨0, rfl⟩

theorem orbit_eq_image {x : X} (hx : x ∈ periodicPts f) :
    orbit f x = (fun i => f^[i] x) '' Set.Iio (minimalPeriod f x) := by
  ext z
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j % minimalPeriod f x, Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts hx), iterate_mod_minimalPeriod_eq⟩
  · rintro ⟨j, -, rfl⟩; exact ⟨j, rfl⟩

theorem ncard_orbit {x : X} (hx : x ∈ periodicPts f) : (orbit f x).ncard = minimalPeriod f x := by
  rw [orbit_eq_image hx, Set.InjOn.ncard_image iterate_injOn_Iio_minimalPeriod, Set.ncard_eq_toFinset_card',
    Set.toFinset_Iio, Nat.card_Iio]

variable (f)

/-- Points of period `n`. -/
def per (n : ℕ) : Set X := {x | IsPeriodicPt f n x}

/-- Points of exact period `d`. -/
def exact (d : ℕ) : Set X := {x | minimalPeriod f x = d}

theorem exact_subset {d : ℕ} : exact f d ⊆ per f d := fun x hx => by
  rw [exact, Set.mem_setOf_eq] at hx; rw [per, Set.mem_setOf_eq, ← hx]; exact isPeriodicPt_minimalPeriod f x

variable {f}

/-- **`#Fix(fⁿ) = Σ_{d∣n} #(exact period d)`.** -/
theorem card_periodic_eq_sum (hfin : ∀ n, 0 < n → (per f n).Finite) {n : ℕ} (hn : 0 < n) :
    (per f n).ncard = ∑ d ∈ n.divisors, (exact f d).ncard := by
  classical
  set S := (hfin n hn).toFinset
  have hmap : ∀ x ∈ S, minimalPeriod f x ∈ n.divisors := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    exact Nat.mem_divisors.2 ⟨hx.minimalPeriod_dvd, hn.ne'⟩
  rw [Set.ncard_eq_toFinset_card _ (hfin n hn), Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdn := Nat.dvd_of_mem_divisors hd
  have : exact f d = ↑(S.filter fun x => minimalPeriod f x = d) := by
    ext x
    simp only [exact, Set.mem_setOf_eq, Finset.coe_filter, Set.Finite.mem_toFinset, S, per]
    constructor
    · intro h; refine ⟨?_, h⟩; rw [isPeriodicPt_iff_minimalPeriod_dvd, h]; exact hdn
    · exact And.right
  rw [this, Set.ncard_coe_finset]

/-- **The points of exact period `d ≥ 1` are `d` times the prime orbits of length `d`.** -/
theorem card_exact_eq_mul (hfin : ∀ n, 0 < n → (per f n).Finite) {d : ℕ} (hd : 0 < d) :
    (exact f d).ncard = d * primeCount f d := by
  classical
  have hfd : (exact f d).Finite := (hfin d hd).subset (exact_subset f)
  set S := hfd.toFinset
  have hper : ∀ x ∈ S, x ∈ periodicPts f := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    have hx' : minimalPeriod f x = d := hx
    exact mk_mem_periodicPts hd (hx' ▸ isPeriodicPt_minimalPeriod f x)
  rw [Set.ncard_eq_toFinset_card _ hfd, Finset.card_eq_sum_card_image (orbit f) S]
  have himage : ((S.image (orbit f) : Finset (Set X)) : Set (Set X)) = primeOrbits f d := by
    ext o
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.Finite.mem_toFinset, S, exact, primeOrbits,
      Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  have hfiber : ∀ o ∈ S.image (orbit f), (S.filter fun x => orbit f x = o).card = d := by
    intro o ho
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 ho
    have hxd : minimalPeriod f x = d := by rw [Set.Finite.mem_toFinset] at hxS; exact hxS
    have hxp := hper x hxS
    have : ((S.filter fun y => orbit f y = orbit f x) : Set X) = orbit f x := by
      ext y
      simp only [Finset.coe_filter, Set.Finite.mem_toFinset, S, exact, Set.mem_setOf_eq]
      constructor
      · rintro ⟨-, hy⟩; rw [← hy]; exact self_mem_orbit y
      · intro hy
        refine ⟨?_, orbit_of_mem hxp hy⟩
        obtain ⟨i, rfl⟩ := hy
        rw [minimalPeriod_apply_iterate hxp, hxd]
    rw [← Set.ncard_coe_finset, this, ncard_orbit hxp, hxd]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm, primeCount, ← himage,
    Set.ncard_coe_finset]

/-- **`#Fix(fⁿ) = Σ_{d∣n} d·π_d`.** -/
theorem periodic_eq_orbit_sum (hfin : ∀ n, 0 < n → (per f n).Finite) {n : ℕ} (hn : 0 < n) :
    (per f n).ncard = ∑ d ∈ n.divisors, d * primeCount f d := by
  rw [card_periodic_eq_sum hfin hn]
  exact Finset.sum_congr rfl fun d hd => card_exact_eq_mul hfin (Nat.pos_of_mem_divisors hd)

end Dynamics

/-! ## 2. The edge shift -/

section Shift

variable {E : Type*} [Fintype E] [DecidableEq E] (A : E → E → Prop) [DecidableRel A]

/-- The chains of the relation `A`. -/
def Chain := {s : ℕ → E // ∀ k, A (s k) (s (k + 1))}

/-- The shift. -/
def shift (s : Chain A) : Chain A := ⟨fun k => s.1 (k + 1), fun k => s.2 (k + 1)⟩

variable {A}

theorem shift_iterate (s : Chain A) (m : ℕ) : ((shift A)^[m] s).1 = fun k => s.1 (k + m) := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply, ih]
    funext k; rfl

variable (A)

/-- A path of length `n` from `i` to `j`. -/
def IsPath (n : ℕ) (i j : E) (w : Fin (n + 1) → E) : Prop :=
  w 0 = i ∧ w (Fin.last n) = j ∧ ∀ k : Fin n, A (w k.castSucc) (w k.succ)

instance (n : ℕ) (i j : E) : DecidablePred (IsPath A n i j) := fun _ => by unfold IsPath; infer_instance

/-- The 0/1 matrix of `A`. -/
def adj : Matrix E E ℕ := fun e e' => if A e e' then 1 else 0

theorem card_path_zero (i j : E) : Fintype.card {w // IsPath A 0 i j w} = (1 : Matrix E E ℕ) i j := by
  by_cases h : i = j
  · subst h
    rw [Matrix.one_apply_eq, Fintype.card_eq_one_iff]
    refine ⟨⟨fun _ => i, rfl, rfl, fun k => k.elim0⟩, fun w => ?_⟩
    apply Subtype.ext; funext k; rw [Fin.fin_one_eq_zero k]; exact w.2.1
  · rw [Matrix.one_apply_ne h, Fintype.card_eq_zero_iff]
    exact ⟨fun w => h (w.2.1.symm.trans w.2.2.1)⟩

/-- Splitting off the first step. -/
def pathEquiv (n : ℕ) (i j : E) :
    {w // IsPath A (n + 1) i j w} ≃ Σ k : {k // A i k}, {t // IsPath A n k.1 j t} where
  toFun w := ⟨⟨w.1 (Fin.succ 0), by
      have := w.2.2.2 0
      rw [Fin.castSucc_zero, w.2.1] at this; exact this⟩,
    ⟨Fin.tail w.1, rfl, by
      show w.1 (Fin.succ (Fin.last n)) = j
      rw [Fin.succ_last]; exact w.2.2.1,
     fun k => by
      show A (w.1 (Fin.succ k.castSucc)) (w.1 (Fin.succ k.succ))
      rw [Fin.succ_castSucc]; exact w.2.2.2 k.succ⟩⟩
  invFun p := ⟨(Fin.cons i p.2.1 : Fin (n + 2) → E), rfl, by
      rw [← Fin.succ_last, Fin.cons_succ]; exact p.2.2.2.1,
    fun k => by
      refine Fin.cases ?_ (fun k => ?_) k
      · rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, p.2.2.1]; exact p.1.2
      · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]; exact p.2.2.2.2 k⟩
  left_inv w := by
    apply Subtype.ext
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · show (Fin.cons i (Fin.tail w.1) : Fin (n + 2) → E) 0 = w.1 0
      rw [Fin.cons_zero, w.2.1]
    · show (Fin.cons i (Fin.tail w.1) : Fin (n + 2) → E) k.succ = w.1 k.succ
      rw [Fin.cons_succ]; rfl
  right_inv p := by
    refine Sigma.subtype_ext (Subtype.ext ?_) ?_
    · show (Fin.cons i p.2.1 : Fin (n + 2) → E) (Fin.succ 0) = p.1.1
      rw [Fin.cons_succ]; exact p.2.2.1
    · show Fin.tail (Fin.cons i p.2.1 : Fin (n + 2) → E) = p.2.1
      exact Fin.tail_cons _ _

/-- **Paths are counted by the matrix powers**: `#paths(n, i, j) = (Aⁿ)_{ij}`. -/
theorem card_path (n : ℕ) (i j : E) : Fintype.card {w // IsPath A n i j w} = (adj A ^ n) i j := by
  induction n generalizing i j with
  | zero => rw [pow_zero]; exact card_path_zero A i j
  | succ n ih =>
    rw [Fintype.card_congr (pathEquiv A n i j), Fintype.card_sigma, pow_succ', Matrix.mul_apply]
    simp only [ih]
    rw [← Finset.sum_subtype (Finset.univ.filter (A i)) (by simp) (fun k => (adj A ^ n) k j), Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [adj]; split_ifs <;> simp

variable {A}

theorem chain_mod {n : ℕ} (s : Chain A) (hs : (shift A)^[n] s = s) (k : ℕ) : s.1 k = s.1 (k % n) := by
  have hper : ∀ m, s.1 (m + n) = s.1 m := fun m => by
    have := congrFun (congrArg Subtype.val hs) m; rw [shift_iterate] at this; exact this
  have : ∀ q r, s.1 (r + n * q) = s.1 r := by
    intro q; induction q with
    | zero => intro r; simp
    | succ q ih => intro r; rw [Nat.mul_succ, ← add_assoc, hper, ih]
  conv_lhs => rw [← Nat.mod_add_div k n]
  exact this _ _

/-- The periodic extension of a closed path of length `n`. -/
def extend {n : ℕ} (hn : 0 < n) (w : Fin (n + 1) → E) : ℕ → E :=
  fun k => w ⟨k % n, by have := Nat.mod_lt k hn; omega⟩

omit [Fintype E] [DecidableEq E] in
theorem extend_chain {n : ℕ} (hn : 0 < n) {i : E} {w : Fin (n + 1) → E} (hw : IsPath A n i i w) (k : ℕ) :
    A (extend hn w k) (extend hn w (k + 1)) := by
  obtain ⟨hw0, hwn, hw⟩ := hw
  show A (w ⟨k % n, _⟩) (w ⟨(k + 1) % n, _⟩)
  rcases Nat.lt_or_ge (k % n + 1) n with h | h
  · have e : (k + 1) % n = k % n + 1 := by
      rw [Nat.add_mod, Nat.one_mod_eq_one.2 (by omega)]; exact Nat.mod_eq_of_lt h
    have := hw ⟨k % n, by omega⟩
    simp only [Fin.castSucc_mk, Fin.succ_mk] at this
    convert this using 3
  · have hk : k % n = n - 1 := by have := Nat.mod_lt k hn; omega
    have e : (k + 1) % n = 0 := by
      rw [Nat.add_mod, hk]
      rcases Nat.lt_or_ge 1 n with h1 | h1
      · rw [Nat.mod_eq_of_lt h1, Nat.sub_add_cancel hn, Nat.mod_self]
      · have : n = 1 := by omega
        subst this; simp
    have := hw ⟨n - 1, by omega⟩
    simp only [Fin.castSucc_mk, Fin.succ_mk] at this
    have hlast : w ⟨n - 1 + 1, by omega⟩ = w ⟨0, by omega⟩ := by
      rw [show (⟨n - 1 + 1, _⟩ : Fin (n + 1)) = Fin.last n from Fin.ext (by simp; omega), hwn]
      exact hw0.symm
    rw [hlast] at this
    convert this using 3

omit [Fintype E] [DecidableEq E] in
theorem extend_periodic {n : ℕ} (hn : 0 < n) (w : Fin (n + 1) → E) (k : ℕ) :
    extend hn w (k + n) = extend hn w k := by
  show w ⟨(k + n) % n, _⟩ = w ⟨k % n, _⟩
  congr 1; exact Fin.ext (Nat.add_mod_right k n)

/-- A closed path as a periodic chain. -/
def extendChain {n : ℕ} (hn : 0 < n) {i : E} (w : {w // IsPath A n i i w}) : Chain A :=
  ⟨extend hn w.1, extend_chain hn w.2⟩

theorem extendChain_periodic {n : ℕ} (hn : 0 < n) {i : E} (w : {w // IsPath A n i i w}) :
    (shift A)^[n] (extendChain hn w) = extendChain hn w := by
  apply Subtype.ext
  rw [shift_iterate]
  funext k
  exact extend_periodic hn w.1 k

variable (A)

/-- The periodic chains of period `n ≥ 1` are the closed paths of length `n`. -/
def fixEquiv (n : ℕ) (hn : 0 < n) :
    {s : Chain A // (shift A)^[n] s = s} ≃ Σ i : E, {w // IsPath A n i i w} where
  toFun s := ⟨s.1.1 0, ⟨fun k => s.1.1 k, rfl, by
      have := congrFun (congrArg Subtype.val s.2) 0
      rw [shift_iterate] at this; simpa using this,
    fun k => s.1.2 k⟩⟩
  invFun p := ⟨extendChain hn p.2, extendChain_periodic hn p.2⟩
  left_inv s := by
    apply Subtype.ext; apply Subtype.ext; funext k
    exact (chain_mod s.1 s.2 k).symm
  right_inv p := by
    obtain ⟨i, w, hw0, hwn, hw⟩ := p
    have hwi : ∀ k : Fin (n + 1), extend hn w k = w k := by
      intro k
      show w ⟨k.1 % n, _⟩ = w k
      rcases Nat.lt_or_ge k.1 n with h | h
      · congr 1; exact Fin.ext (Nat.mod_eq_of_lt h)
      · have hk : k = Fin.last n := Fin.ext (by have := k.2; simp only [Fin.val_last]; omega)
        subst hk
        rw [hwn, ← hw0]; congr 1; (try exact Fin.ext (by simp))
    refine Sigma.subtype_ext ?_ ?_
    · show w ⟨0 % n, _⟩ = i
      rw [← hw0]; congr 1
    · funext k; exact hwi k

/-- **The periodic points of the shift of period `n ≥ 1` are counted by `tr Aⁿ`.** -/
theorem card_fix (n : ℕ) (hn : 0 < n) :
    Nat.card {s : Chain A // (shift A)^[n] s = s} = (adj A ^ n).trace := by
  rw [Nat.card_congr (fixEquiv A n hn), Nat.card_eq_fintype_card, Fintype.card_sigma, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ => card_path A n i i

theorem per_finite (n : ℕ) (hn : 0 < n) : (per (shift A) n).Finite := by
  have : Finite {s : Chain A // (shift A)^[n] s = s} := Finite.of_equiv _ (fixEquiv A n hn).symm
  have h' : Finite (per (shift A) n) := this
  exact @Set.toFinite _ _ h'

theorem ncard_per (n : ℕ) (hn : 0 < n) : (per (shift A) n).ncard = (adj A ^ n).trace := by
  rw [← card_fix A n hn, ← Nat.card_coe_set_eq]; rfl

end Shift

/-! ## The multigraph's edges -/

section Edges

variable {V : Type*} [Fintype V] [DecidableEq V] (B : Matrix V V ℕ)

/-- The edges of the multigraph `B`: `B i j` labelled edges from `i` to `j`. -/
abbrev Edge := Σ p : V × V, Fin (B p.1 p.2)

/-- `e` ends where `e'` starts. -/
def follows (e e' : Edge B) : Prop := e.1.2 = e'.1.1

instance : DecidableRel (follows B) := fun _ _ => by unfold follows; infer_instance

/-- The tail matrix `S e v = [e ends at v]` and the head matrix `T v e = [e starts at v]`. -/
def Smat : Matrix (Edge B) V ℕ := fun e v => if e.1.2 = v then 1 else 0
def Tmat : Matrix V (Edge B) ℕ := fun v e => if e.1.1 = v then 1 else 0

theorem adj_eq : adj (follows B) = Smat B * Tmat B := by
  ext e e'
  simp only [adj, follows, Smat, Tmat, Matrix.mul_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, if_true]

theorem T_mul_S : Tmat B * Smat B = B := by
  ext i j
  simp only [Smat, Tmat, Matrix.mul_apply, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_sigma, Finset.sum_eq_single (i, j)]
  · simp
  · intro p _ hp
    apply Finset.sum_eq_zero; intro f _
    split_ifs with h1 h2 <;> first | rfl | exact absurd (Prod.ext h2 h1) hp
  · simp

theorem pow_ST (n : ℕ) : (Smat B * Tmat B) ^ (n + 1) = Smat B * (Tmat B * Smat B) ^ n * Tmat B := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]

/-- **On the edges, the trace is `tr Bⁿ`.** -/
theorem edge_trace (n : ℕ) (hn : 0 < n) : (adj (follows B) ^ n).trace = (B ^ n).trace := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [zero_add, adj_eq, pow_ST, Matrix.trace_mul_comm, ← Matrix.mul_assoc, T_mul_S, ← pow_succ']

end Edges

/-! ## 3. At 167 -/

open RH.Thesis.Framework.Brandt (B167)
open RH.ThesisCh5.FlipOrbits (walks orbitWeight)

/-- A nonnegative integer matrix as a multigraph. -/
def natOf {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℕ := fun i j => (B i j).toNat

theorem natOf_cast {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) (hB : ∀ i j, 0 ≤ B i j) :
    (natOf B).map (Nat.cast : ℕ → ℤ) = B := by
  ext i j; simp [natOf, Int.toNat_of_nonneg (hB i j)]

/-- The flip dynamics of a multigraph `B`: the shift on its edge chains. -/
abbrev flipOf {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) := shift (follows (natOf B))

theorem walks_eq_of {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) (hB : ∀ i j, 0 ≤ B i j) (n : ℕ) (hn : 0 < n) :
    ((per (flipOf B) n).ncard : ℤ) = walks B n := by
  rw [ncard_per _ n hn, edge_trace _ n hn, walks]
  conv_rhs => rw [← natOf_cast B hB]
  have : (natOf B).map (Nat.cast : ℕ → ℤ) = (natOf B).map (Nat.castRingHom ℤ) := rfl
  rw [this, ← Matrix.map_pow]; simp [Matrix.trace]

/-- **`N_d = d·π_d`, `π_d` the number of prime closed orbits of length `d` of the flip dynamics**, for every
nonnegative integer matrix. -/
theorem orbitWeight_eq_orbits_of {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) (hB : ∀ i j, 0 ≤ B i j) (d : ℕ) (hd : 0 < d) :
    orbitWeight B d = d * primeCount (flipOf B) d := by
  have hfin : ∀ n, 0 < n → (per (flipOf B) n).Finite := fun n hn => per_finite _ n hn
  have h : ∀ n > 0, ∑ e ∈ n.divisors, ((e * primeCount (flipOf B) e : ℕ) : ℤ) = walks B n := by
    intro n hn
    rw [← walks_eq_of B hB n hn, periodic_eq_orbit_sum hfin hn, Nat.cast_sum]
  have h' : ∀ n > 0, ∑ e ∈ n.divisors, orbitWeight B e = walks B n :=
    RH.ThesisCh5.FlipOrbits.walks_are_orbit_sums B
  have u1 := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq.1 h) d hd
  have u2 := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq.1 h') d hd
  push_cast at u1
  exact u2.symm.trans u1

theorem count_of {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) (hB : ∀ i j, 0 ≤ B i j) {d : ℕ} (hd : 0 < d) {m : ℕ}
    (h : orbitWeight B d = d * m) : primeCount (flipOf B) d = m := by
  have := (orbitWeight_eq_orbits_of B hB d hd).symm.trans h
  exact_mod_cast mul_left_cancel₀ (by exact_mod_cast hd.ne' : (d : ℤ) ≠ 0) this

/-- The flip dynamics of the directed 2-isogeny network at 167. -/
abbrev flip := flipOf B167

theorem orbitWeight_eq_orbits (d : ℕ) (hd : 0 < d) : orbitWeight B167 d = d * primeCount flip d :=
  orbitWeight_eq_orbits_of B167 RH.JL167.B167_nonneg d hd

/-- **The prime flip-orbits at 167, counted**: `π_d = 4, 23, 10, 57, 56, 294, 348, 1633, 2380, 10138, 17319, 66881`. -/
theorem prime_orbits_167_counted :
    primeCount flip 1 = 4 ∧ primeCount flip 2 = 23 ∧ primeCount flip 3 = 10 ∧ primeCount flip 4 = 57 ∧
    primeCount flip 5 = 56 ∧ primeCount flip 6 = 294 ∧ primeCount flip 7 = 348 ∧ primeCount flip 8 = 1633 ∧
    primeCount flip 9 = 2380 ∧ primeCount flip 10 = 10138 ∧ primeCount flip 11 = 17319 ∧
    primeCount flip 12 = 66881 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := RH.ThesisCh5.FlipOrbits.prime_orbits_167
  have k := fun (d : ℕ) (hd : 0 < d) (m : ℕ) (h : orbitWeight B167 d = d * m) =>
    count_of B167 RH.JL167.B167_nonneg hd h
  exact ⟨k 1 (by norm_num) 4 (by exact_mod_cast h1), k 2 (by norm_num) 23 (by exact_mod_cast h2),
    k 3 (by norm_num) 10 (by exact_mod_cast h3), k 4 (by norm_num) 57 (by exact_mod_cast h4),
    k 5 (by norm_num) 56 (by exact_mod_cast h5), k 6 (by norm_num) 294 (by exact_mod_cast h6),
    k 7 (by norm_num) 348 (by exact_mod_cast h7), k 8 (by norm_num) 1633 (by exact_mod_cast h8),
    k 9 (by norm_num) 2380 (by exact_mod_cast h9), k 10 (by norm_num) 10138 (by exact_mod_cast h10),
    k 11 (by norm_num) 17319 (by exact_mod_cast h11), k 12 (by norm_num) 66881 (by exact_mod_cast h12)⟩

open RH.ThesisCh4.Cascade (Bm)

theorem nonneg_197 : ∀ i j, 0 ≤ Bm RH.FillM8.c197 i j := by
  letI : ∀ i j, Decidable (0 ≤ Bm RH.FillM8.c197 i j) := fun i j => Int.decLe _ _
  decide

theorem nonneg_263 : ∀ i j, 0 ≤ Bm RH.FillM8.c263 i j := by
  letI : ∀ i j, Decidable (0 ≤ Bm RH.FillM8.c263 i j) := fun i j => Int.decLe _ _
  decide

theorem nonneg_349 : ∀ i j, 0 ≤ Bm RH.ThesisCh4.c349 i j := by
  letI : ∀ i j, Decidable (0 ≤ Bm RH.ThesisCh4.c349 i j) := fun i j => Int.decLe _ _
  decide

theorem weights_263 :
    orbitWeight (Bm RH.FillM8.c263) 1 = 1 * 2 ∧ orbitWeight (Bm RH.FillM8.c263) 2 = 2 * 35 ∧
    orbitWeight (Bm RH.FillM8.c263) 3 = 3 * 8 ∧ orbitWeight (Bm RH.FillM8.c263) 4 = 4 * 77 ∧
    orbitWeight (Bm RH.FillM8.c263) 5 = 5 * 46 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem weights_349 :
    orbitWeight (Bm RH.ThesisCh4.c349) 1 = 1 * 3 ∧ orbitWeight (Bm RH.ThesisCh4.c349) 2 = 2 * 43 ∧
    orbitWeight (Bm RH.ThesisCh4.c349) 3 = 3 * 6 ∧ orbitWeight (Bm RH.ThesisCh4.c349) 4 = 4 * 97 ∧
    orbitWeight (Bm RH.ThesisCh4.c349) 5 = 5 * 42 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `N_d = d·m` in `ℤ` gives `π_d = m`. -/
theorem count_of' {k : ℕ} {B : Matrix (Fin k) (Fin k) ℤ} (hB : ∀ i j, 0 ≤ B i j) {d m : ℕ} (hd : 0 < d)
    (h : orbitWeight B d = (d : ℤ) * (m : ℤ)) : primeCount (flipOf B) d = m := count_of B hB hd h

/-- **Item 226: the prime flip-orbits of the tower**, `d ≤ 5`: at 197 `π_d = 1, 26, 4, 55, 30` (from the tree's
`FlipOrbits.prime_orbits_197`), at 263 `2, 35, 8, 77, 46`, at 349 `3, 43, 6, 97, 42`, each a count of prime orbits. -/
theorem prime_orbits_197_counted :
    primeCount (flipOf (Bm RH.FillM8.c197)) 1 = 1 ∧ primeCount (flipOf (Bm RH.FillM8.c197)) 2 = 26 ∧
    primeCount (flipOf (Bm RH.FillM8.c197)) 3 = 4 ∧ primeCount (flipOf (Bm RH.FillM8.c197)) 4 = 55 ∧
    primeCount (flipOf (Bm RH.FillM8.c197)) 5 = 30 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := RH.ThesisCh5.FlipOrbits.prime_orbits_197
  exact ⟨count_of' nonneg_197 (by norm_num) (by rw [a1]; norm_num),
    count_of' nonneg_197 (by norm_num) (by rw [a2]; norm_num), count_of' nonneg_197 (by norm_num) (by rw [a3]; norm_num),
    count_of' nonneg_197 (by norm_num) (by rw [a4]; norm_num), count_of' nonneg_197 (by norm_num) (by rw [a5]; norm_num)⟩

theorem prime_orbits_263_counted :
    primeCount (flipOf (Bm RH.FillM8.c263)) 1 = 2 ∧ primeCount (flipOf (Bm RH.FillM8.c263)) 2 = 35 ∧
    primeCount (flipOf (Bm RH.FillM8.c263)) 3 = 8 ∧ primeCount (flipOf (Bm RH.FillM8.c263)) 4 = 77 ∧
    primeCount (flipOf (Bm RH.FillM8.c263)) 5 = 46 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := weights_263
  exact ⟨count_of' nonneg_263 (by norm_num) (by rw [a1]; norm_num),
    count_of' nonneg_263 (by norm_num) (by rw [a2]; norm_num), count_of' nonneg_263 (by norm_num) (by rw [a3]; norm_num),
    count_of' nonneg_263 (by norm_num) (by rw [a4]; norm_num), count_of' nonneg_263 (by norm_num) (by rw [a5]; norm_num)⟩

theorem prime_orbits_349_counted :
    primeCount (flipOf (Bm RH.ThesisCh4.c349)) 1 = 3 ∧ primeCount (flipOf (Bm RH.ThesisCh4.c349)) 2 = 43 ∧
    primeCount (flipOf (Bm RH.ThesisCh4.c349)) 3 = 6 ∧ primeCount (flipOf (Bm RH.ThesisCh4.c349)) 4 = 97 ∧
    primeCount (flipOf (Bm RH.ThesisCh4.c349)) 5 = 42 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := weights_349
  exact ⟨count_of' nonneg_349 (by norm_num) (by rw [a1]; norm_num),
    count_of' nonneg_349 (by norm_num) (by rw [a2]; norm_num), count_of' nonneg_349 (by norm_num) (by rw [a3]; norm_num),
    count_of' nonneg_349 (by norm_num) (by rw [a4]; norm_num), count_of' nonneg_349 (by norm_num) (by rw [a5]; norm_num)⟩

/-! ## 4. The pencil -/

open Polynomial

/-- `B₂(167)` over `ℂ`. -/
noncomputable abbrev BC : Matrix (Fin 15) (Fin 15) ℂ := B167.map (Int.castRingHom ℂ)

/-- **Item 140**: `det((1 + 2t²)I − tB) = (1 + 2t²)^{15} det(I − uB)`, `u = t/(1 + 2t²)`. -/
theorem pencil_rescale (t : ℂ) (ht : 1 + 2 * t ^ 2 ≠ 0) :
    ((1 + 2 * t ^ 2) • (1 : Matrix (Fin 15) (Fin 15) ℂ) - t • BC).det =
      (1 + 2 * t ^ 2) ^ 15 * (1 - (t / (1 + 2 * t ^ 2)) • BC).det := by
  have : (1 + 2 * t ^ 2) • (1 : Matrix (Fin 15) (Fin 15) ℂ) - t • BC =
      (1 + 2 * t ^ 2) • (1 - (t / (1 + 2 * t ^ 2)) • BC) := by
    rw [smul_sub, smul_smul, mul_div_cancel₀ _ ht]
  rw [this, Matrix.det_smul, Fintype.card_fin]

/-- `charpoly(T₂ | S₂(Γ₀(167)))`. -/
noncomputable abbrev P2 : ℂ[X] := LinearMap.charpoly RH.JL167.T2

/-- The characteristic polynomial of `B₂(167)` over `ℂ` is `(X − 3)·charpoly(T₂ | S₂(Γ₀(167)))` (the tree's JL). -/
theorem charpoly_BC : BC.charpoly = (X - C 3) * P2 := by
  rw [Matrix.charpoly_map, ← RH.JL167.jl167_charpoly, mul_comm]

theorem T2_roots_card : P2.roots.card = 14 := by
  rw [IsAlgClosed.card_roots_eq_natDegree, LinearMap.charpoly_natDegree, RH.ThesisCh5.VacuumPrime.cusp_dims.1]

theorem P2_eval (t : ℂ) : P2.eval t = (P2.roots.map fun a => t - a).prod := by
  have hP : (P2.roots.map fun a => X - C a).prod = P2 :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq (LinearMap.charpoly_monic _) IsAlgClosed.card_roots_eq_natDegree
  conv_lhs => rw [← hP]
  rw [eval_multiset_prod, Multiset.map_map]
  congr 1; apply Multiset.map_congr rfl; intro a _; simp

/-- **Item 224: the pencil is the product over the fourteen newforms.**
`det((1 + 2u²)I − uB₂(167)) = (1 − u)(1 − 2u) Π_f (1 − a_f(2)u + 2u²)`, the product over the roots of
`charpoly(T₂ | S₂(Γ₀(167)))`, i.e. the `T₂`-eigenvalues of the fourteen newforms of level 167. -/
theorem pencil_newforms (u : ℂ) :
    ((1 + 2 * u ^ 2) • (1 : Matrix (Fin 15) (Fin 15) ℂ) - u • BC).det =
      (1 - u) * (1 - 2 * u) * (P2.roots.map fun a => 1 - a * u + 2 * u ^ 2).prod := by
  by_cases hu : u = 0
  · subst hu; simp
  · have key : (1 + 2 * u ^ 2) • (1 : Matrix (Fin 15) (Fin 15) ℂ) - u • BC =
        u • (Matrix.scalar (Fin 15) ((1 + 2 * u ^ 2) / u) - BC) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply,
        smul_eq_mul]
      split_ifs
      · rw [mul_sub, mul_div_cancel₀ _ hu]; ring
      · ring
    rw [key, Matrix.det_smul, Fintype.card_fin, ← Matrix.eval_charpoly, charpoly_BC, eval_mul, P2_eval]
    simp only [eval_sub, eval_X, eval_C]
    have h15 : u ^ 15 = u * (P2.roots.map fun _ => u).prod := by
      rw [Multiset.map_const', Multiset.prod_replicate, T2_roots_card]; ring
    have hfac : u * ((1 + 2 * u ^ 2) / u - 3) = (1 - u) * (1 - 2 * u) := by
      rw [mul_sub, mul_div_cancel₀ _ hu]; ring
    have hm : (P2.roots.map fun _ => u).prod * (P2.roots.map fun a => (1 + 2 * u ^ 2) / u - a).prod =
        (P2.roots.map fun a => 1 - a * u + 2 * u ^ 2).prod := by
      rw [← Multiset.prod_map_mul]
      congr 1; apply Multiset.map_congr rfl; intro a _
      show u * ((1 + 2 * u ^ 2) / u - a) = 1 - a * u + 2 * u ^ 2
      rw [mul_sub, mul_div_cancel₀ _ hu]; ring
    rw [h15]
    calc u * (P2.roots.map fun _ => u).prod *
          (((1 + 2 * u ^ 2) / u - 3) * (P2.roots.map fun a => (1 + 2 * u ^ 2) / u - a).prod)
        = (u * ((1 + 2 * u ^ 2) / u - 3)) *
          ((P2.roots.map fun _ => u).prod * (P2.roots.map fun a => (1 + 2 * u ^ 2) / u - a).prod) := by ring
      _ = _ := by rw [hfac, hm]

/-- **Item 225: the parity obstruction.** The out-degree sum of `B₂(167)` is `45`, odd, so `|E| − |V|` would be `15/2`;
the symmetrised matrix `max(B_ij, B_ji)` has row sums in `{3, 4, 5}`; and the pencil's power sums `c₁ = tr B = 4`,
`c₂ = tr(B² − 4I) = −10` give `c₂ − c₁ = 2·(−7)`: Möbius inversion of the pencil makes `π₂ = −7`, not a count. -/
theorem pencil_parity :
    (∑ i, ∑ j, B167 i j = 45 ∧ ¬ (2 : ℤ) ∣ 45) ∧
    (∀ i, ∑ j, max (B167 i j) (B167 j i) ∈ ({3, 4, 5} : Finset ℤ)) ∧
    ((B167 ^ 2 - 4 • (1 : Matrix (Fin 15) (Fin 15) ℤ)).trace - B167.trace = 2 * (-7)) := by
  refine ⟨⟨by decide +kernel, by decide⟩, by decide +kernel, by decide +kernel⟩

end RH.ThesisCh5.BowenLanford

#print axioms RH.ThesisCh5.BowenLanford.card_periodic_eq_sum
#print axioms RH.ThesisCh5.BowenLanford.card_exact_eq_mul
#print axioms RH.ThesisCh5.BowenLanford.periodic_eq_orbit_sum
#print axioms RH.ThesisCh5.BowenLanford.card_path
#print axioms RH.ThesisCh5.BowenLanford.card_fix
#print axioms RH.ThesisCh5.BowenLanford.edge_trace
#print axioms RH.ThesisCh5.BowenLanford.orbitWeight_eq_orbits
#print axioms RH.ThesisCh5.BowenLanford.prime_orbits_167_counted
#print axioms RH.ThesisCh5.BowenLanford.prime_orbits_197_counted
#print axioms RH.ThesisCh5.BowenLanford.prime_orbits_263_counted
#print axioms RH.ThesisCh5.BowenLanford.prime_orbits_349_counted
#print axioms RH.ThesisCh5.BowenLanford.pencil_rescale
#print axioms RH.ThesisCh5.BowenLanford.pencil_newforms
#print axioms RH.ThesisCh5.BowenLanford.pencil_parity
