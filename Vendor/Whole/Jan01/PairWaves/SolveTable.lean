import Vendor.Whole.Dec30.WaysJoins.WaveCosines

/-!
# The rule of `Solve.lean`, and its row

`pc` is the rule, `rowN` its row at the way `(0, 1, 1, 0)` (**`row_table`**), `moveN` the move that is left over, `turnTo` the signed permutation that carries that way to another.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open RH.ThesisDirac RH.WaysJoins RH.ThesisCh8
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. Adding up by halves -/

section nil
variable {A : Type*} [CommRing A]

/-- A list of numbers at numbered places, against a function. -/
def evF (f : ℕ → A) (L : List (ℕ × ℤ)) : A := (L.map fun e => (e.2 : A) * f e.1).sum

theorem evF_append (f : ℕ → A) (L M : List (ℕ × ℤ)) : evF f (L ++ M) = evF f L + evF f M := by simp [evF]

/-- Every place adds up to 0: the list is parted by the last digit of the place, again and again. -/
def nilB : ℕ → List (ℕ × ℤ) → Bool
  | _, [] => true
  | 0, e :: L => (e :: L).all (fun e => Nat.beq e.1 0) && decide (((e :: L).map fun e => e.2).sum = 0)
  | n + 1, e :: L => nilB n (((e :: L).filter fun e => Nat.beq (e.1 % 2) 0).map fun e => (e.1 / 2, e.2)) && nilB n (((e :: L).filter fun e => !Nat.beq (e.1 % 2) 0).map fun e => (e.1 / 2, e.2))

theorem evF_part (f : ℕ → A) (L : List (ℕ × ℤ)) :
    evF f L = evF (fun k => f (2 * k)) ((L.filter fun e => Nat.beq (e.1 % 2) 0).map fun e => (e.1 / 2, e.2)) + evF (fun k => f (2 * k + 1)) ((L.filter fun e => !Nat.beq (e.1 % 2) 0).map fun e => (e.1 / 2, e.2)) := by
  induction L with
  | nil => simp [evF]
  | cons a L ih =>
    have c : ∀ (g : ℕ → A) (b : ℕ × ℤ) (M : List (ℕ × ℤ)), evF g (b :: M) = (b.2 : A) * g b.1 + evF g M := fun _ _ _ => by simp [evF]
    rw [c, ih]
    by_cases h : a.1 % 2 = 0
    · have h1 : Nat.beq (a.1 % 2) 0 = true := by rw [h]; rfl
      have h2 : 2 * (a.1 / 2) = a.1 := by omega
      rw [List.filter_cons_of_pos (by simpa using h1), List.filter_cons_of_neg (by simp [h1]), List.map_cons, c]
      simp only [h2]; ring
    · have h0 : a.1 % 2 = 1 := by omega
      have h1 : Nat.beq (a.1 % 2) 0 = false := by rw [h0]; rfl
      have h2 : 2 * (a.1 / 2) + 1 = a.1 := by omega
      rw [List.filter_cons_of_neg (by simp [h1]), List.filter_cons_of_pos (by simp [h1]), List.map_cons, c]
      simp only [h2]; ring

theorem evF_nil : ∀ (n : ℕ) (L : List (ℕ × ℤ)), nilB n L = true → ∀ f : ℕ → A, evF f L = 0 := by
  intro n
  induction n with
  | zero =>
    intro L h f
    cases L with
    | nil => simp [evF]
    | cons e L =>
      rw [nilB, Bool.and_eq_true] at h
      have z : ∀ a ∈ e :: L, a.1 = 0 := fun a ha => Nat.eq_of_beq_eq_true (List.all_eq_true.1 h.1 a ha)
      have s := of_decide_eq_true h.2
      have all : ∀ M : List (ℕ × ℤ), (∀ a ∈ M, a.1 = 0) → evF f M = (((M.map fun e => e.2).sum : ℤ) : A) * f 0 := fun M => by
        induction M with
        | nil => intro _; simp [evF]
        | cons a M ih =>
          intro hz
          have c : evF f (a :: M) = (a.2 : A) * f a.1 + evF f M := by simp [evF]
          rw [c, ih fun b hb => hz b (List.mem_cons_of_mem _ hb), hz a List.mem_cons_self]
          simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul]
      have this := all _ z
      rw [this, s]; simp
  | succ n ih =>
    intro L h f
    cases L with
    | nil => simp [evF]
    | cons e L =>
      rw [nilB, Bool.and_eq_true] at h
      rw [evF_part, ih _ h.1, ih _ h.2, add_zero]

end nil

/-! ## 2. Signed permutations of the axes -/

theorem gramL_sum (v w : V4) : gramL v w = ∑ i, v i * w i := by rw [gramL, Fin.sum_univ_four]

/-- A permutation of the four axes with signs. -/
def act (σ : Fin 4 → Fin 4) (ε : Fin 4 → ℤ) (x : V4) : V4 := fun i => ε i * x (σ i)

section act
variable {σ : Fin 4 → Fin 4} {ε : Fin 4 → ℤ}

theorem act_add (x y : V4) : act σ ε (x + y) = act σ ε x + act σ ε y := by funext i; simp only [act, Pi.add_apply]; ring
theorem act_sub (x y : V4) : act σ ε (x - y) = act σ ε x - act σ ε y := by funext i; simp only [act, Pi.sub_apply]; ring
theorem act_zero : act σ ε 0 = 0 := by funext i; simp [act]

variable (hσ : Function.Injective σ) (hε : ∀ i, ε i * ε i = 1)
include hσ hε

theorem gram_act (x y : V4) : gramL (act σ ε x) (act σ ε y) = gramL x y := by
  rw [gramL_sum, gramL_sum]
  have h := (Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ)).sum_comp fun i => x i * y i
  rw [← h]; refine Finset.sum_congr rfl fun i _ => ?_
  show ε i * x (σ i) * (ε i * y (σ i)) = x (σ i) * y (σ i)
  linear_combination x (σ i) * y (σ i) * hε i

theorem act_back : ∃ τ : V4 → V4, (∀ x, act σ ε (τ x) = x) ∧ (∀ x, τ (act σ ε x) = x) ∧ ∃ s : Equiv.Perm (Fin 4), ∀ x i, τ x i = ε (s i) * x (s i) := by
  let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ)
  have h1 : ∀ i, σ (e.symm i) = i := fun i => e.apply_symm_apply i
  have h2 : ∀ i, e.symm (σ i) = i := fun i => e.symm_apply_apply i
  refine ⟨fun x i => ε (e.symm i) * x (e.symm i), fun x => ?_, fun x => ?_, e.symm, fun _ _ => rfl⟩
  · funext i; show ε i * (ε (e.symm (σ i)) * x (e.symm (σ i))) = x i; rw [h2]; linear_combination x i * hε i
  · funext i; show ε (e.symm i) * (ε (e.symm i) * x (σ (e.symm i))) = x i; rw [h1]; linear_combination x i * hε (e.symm i)

/-- A sum over a set that the turn keeps. -/
theorem sum_act {M : Type*} [AddCommMonoid M] {S : Finset V4} (hS : ∀ x, x ∈ S ↔ act σ ε x ∈ S) (f : V4 → M) : ∑ x ∈ S, f (act σ ε x) = ∑ x ∈ S, f x := by
  obtain ⟨τ, h1, h2, -⟩ := act_back hσ hε
  exact Finset.sum_nbij' (act σ ε) τ (fun x hx => (hS x).1 hx) (fun x hx => (hS _).2 (by rwa [h1])) (fun x _ => h2 x) (fun x _ => h1 x) fun _ _ => rfl

end act

theorem entry_le {v : V4} {n : ℤ} (h : gramL v v ≤ n) (i : Fin 4) : v i * v i ≤ n := by
  have a := mul_self_nonneg (v 0); have b := mul_self_nonneg (v 1); have c := mul_self_nonneg (v 2); have d := mul_self_nonneg (v 3)
  rw [gramL] at h; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- The ways are the whole vectors with the square 2. -/
theorem mem_ways_iff (v : V4) : v ∈ ways ↔ gramL v v = 2 := by
  rw [ways, Finset.mem_filter, Fintype.mem_piFinset, gramL_sum]
  constructor
  · rintro ⟨-, h⟩; rw [← h]; exact Finset.sum_congr rfl fun i _ => (sq _).symm
  · intro h
    refine ⟨fun i => ?_, by rw [← h]; exact Finset.sum_congr rfl fun i _ => sq _⟩
    have e := entry_le (v := v) (n := 2) (by rw [gramL_sum]; exact h.le) i
    have u : v i ≤ 1 := by nlinarith
    have l : -1 ≤ v i := by nlinarith
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- The sites with the square at most 12. -/
def cubeL : List V4 := [-3, -2, -1, 0, 1, 2, 3].flatMap fun a => [-3, -2, -1, 0, 1, 2, 3].flatMap fun b => [-3, -2, -1, 0, 1, 2, 3].flatMap fun c => [-3, -2, -1, 0, 1, 2, 3].flatMap fun d => [![a, b, c, d]]

def siteL : List V4 := cubeL.filter fun s => decide (gramL s s ≤ 12 ∧ gramL s s % 2 = 0)

def near12 : Finset V4 := siteL.toFinset

/-- The 96 of the square 6. -/
def sixL : List V4 := siteL.filter fun s => decide (gramL s s = 6)

def six : Finset V4 := sixL.toFinset

theorem mem_near (s : V4) : s ∈ near12 ↔ gramL s s ≤ 12 ∧ gramL s s % 2 = 0 := by
  rw [near12, List.mem_toFinset, siteL, List.mem_filter, decide_eq_true_eq]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have b : ∀ i, s i ∈ ([-3, -2, -1, 0, 1, 2, 3] : List ℤ) := fun i => by
    have e := entry_le h.1 i
    have u : s i ≤ 3 := by nlinarith
    have l : -3 ≤ s i := by nlinarith
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have e : s = ![s 0, s 1, s 2, s 3] := by funext i; fin_cases i <;> rfl
  simp only [cubeL, List.mem_flatMap, List.mem_singleton]
  exact ⟨s 0, b 0, s 1, b 1, s 2, b 2, s 3, b 3, e⟩

theorem mem_six (s : V4) : s ∈ six ↔ gramL s s = 6 := by
  rw [six, List.mem_toFinset, sixL, List.mem_filter, decide_eq_true_eq]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have := (mem_near s).2 (by rw [h]; decide)
  rwa [near12, List.mem_toFinset] at this

/-! ## 3. The rule -/

/-- The number of the rule, in the square `a` of the line between the middles (twice), the product `b` of the two ways, and the products `c`, `d` of that line with each. -/
def pcK (a b c d : ℤ) : ℤ :=
  if a = 0 then (if b.natAbs = 2 then 24 else 0)
  else if a = 2 then (if b * c * d = -1 then -7 else 0)
  else if a = 4 then (if b = 0 then (if c = 0 ∧ d = 0 then 4 else if c.natAbs = 2 ∧ d.natAbs = 2 then -8 else 0) else 0)
  else if a = 6 then (if b * c * d = 1 ∧ b.natAbs = 1 ∧ c.natAbs = 1 then 3 else 0)
  else if a = 8 then (if b.natAbs = 2 then (if c = 0 ∧ d = 0 then -2 else if b * c * d = 8 ∧ c.natAbs = 2 then -1 else if b * c * d = 32 ∧ c.natAbs = 4 then 8 else 0) else 0)
  else if a = 12 then (if b = 0 ∧ c.natAbs = 2 ∧ d.natAbs = 2 then 1 else 0)
  else if a = 14 then (if b * c * d = 5 ∧ b.natAbs = 1 then -1 else 0)
  else if a = 16 then (if b * c * d = 32 ∧ b.natAbs = 2 ∧ c.natAbs = 4 then -1 else 0) else 0

/-- The number of the rule for the way `v` from a site and the way `w`, with `m` from the middle of `v` to that of `w`, twice. -/
def pc (v w m : V4) : ℤ := pcK (gramL m m) (gramL v w) (gramL m v) (gramL m w)

/-- **A load put through the rule.** -/
def solveR (t : V4 → V4 → ℝ) (x v : V4) : ℝ := (∑ s ∈ near12, ∑ w ∈ ways, (pc v w (s + s + w - v) : ℝ) * t (x + s) w) / 512

/-- **What the curvature then makes of it**: the load itself, its sum over the 24, and its sum over the 96. -/
def wide (t : V4 → V4 → ℝ) (x v : V4) : ℝ := (192 * t x v - 12 * ∑ w ∈ ways, t (x + w) v + ∑ s ∈ six, t (x + s) v) / 256

/-- The way that is checked. -/
def v0 : V4 := ![0, 1, 1, 0]

def rowN0 : List (ℕ × ℤ) := [(21589040, -1), (16746950, 1), (26312888, 1), (20998640, -1), (22061288, -1), (16747040, 1), (26312978, 1), (21470888, -1), (22113030, -1), (22114488, -1), (22113840, -1), (20998470, -1), (21050310, 1), (26312232, 1), (21051768, 1), (16747752, 1), (22113768, -1), (21470790, -1), (26299038, 1), (20932140, -1), (21995022, 1), (26837040, 3), (21050238, 1), (26364648, 3), (22113120, -2), (16746222, 1), (26312160, -8), (22060632, 3), (21588240, 3), (16734558, 1), (20933598, -1), (21996480, 1), (17272560, 3), (21051696, 1), (16800168, 3), (22114578, -2), (16747680, -8), (26313618, 1), (22062090, 3), (21589698, 3), (21457830, -1), (22048320, -1), (20932950, -1), (16209030, 3), (25774968, 3), (21051048, 4), (16799520, 3), (26365458, 3), (22113930, -1), (21470952, 3), (20998560, -7), (16747032, 4), (26312970, 4), (22061442, 3), (21589050, -7), (21050400, 1), (26312322, 1), (21051858, 1), (16747842, 1), (21994950, 1)]
def rowN1 : List (ℕ × ℤ) := [(26312088, 1), (21996408, 1), (16747608, 1), (20985366, -1), (21575856, -1), (20932878, -1), (16681350, 3), (26247288, 3), (21995760, 4), (17271840, 3), (26837778, 3), (22113858, -1), (21470880, -7), (20998488, 3), (16746960, 4), (26312898, 4), (22061370, -7), (21588978, 3), (26299128, 1), (20932230, -2), (26246640, 3), (21995112, 1), (25774248, 3), (21050328, 1), (22113210, -1), (21470232, 3), (20997840, 3), (16746312, 1), (26312250, -8), (16734648, 1), (20933688, -2), (16682160, 3), (21996570, 1), (16209768, 3), (21051786, 1), (22114668, -1), (21471690, 3), (20999298, 3), (16747770, -8), (26313708, 1), (20933040, -1), (21589140, -1), (21995040, 1), (26312178, 1), (21996498, 1), (16747698, 1), (20932968, -1), (22061460, -1), (20932320, -1), (20933778, -1), (22113832, -1), (22048150, -1), (21575758, -1), (17271742, -1), (26837680, -1), (16799350, -1), (26365288, -1), (22113760, 8), (22061272, -1), (21588880, -1)]
def rowN2 : List (ℕ × ℤ) := [(25774150, -1), (22113112, -1), (16209670, -1), (22114570, -1), (26363992, -1), (16733902, 1), (26299840, 1), (21575920, 3), (20932942, -1), (21051040, -8), (16799512, 3), (26365450, 3), (22113922, -2), (16747024, 1), (26312962, 1), (21589042, 3), (16800970, -1), (22113688, -1), (26246470, -1), (22113040, -1), (16681990, -1), (22114498, -1), (26298310, 1), (26311432, 1), (16733830, -8), (26299768, -8), (22048240, -7), (21575848, -7), (20932870, 8), (21995752, -8), (17271832, -7), (26837770, -7), (21050968, -8), (16799440, -7), (26365378, -7), (22113850, 24), (16746952, -8), (26312890, -8), (22061362, -7), (21588970, -7), (16735288, 1), (16748410, 1), (20984710, 3), (26299120, 4), (21575200, 3), (20932222, -1), (16680694, -1), (26246632, 3), (25774240, -7), (17271184, -1), (26837122, 3), (21050320, 4), (26364730, -7), (22113202, -1), (20997832, 3), (26312242, 4), (21588322, 3), (20986168, 3), (16734640, 4), (21576658, 3)]
def rowN3 : List (ℕ × ℤ) := [(20933680, -1), (16682152, 3), (26248090, -1), (16209760, -7), (17272642, 3), (26838580, -1), (21051778, 4), (16800250, -7), (22114660, -1), (20999290, 3), (16747762, 4), (21589780, 3), (25773592, -1), (20985520, 3), (16733992, 1), (26299930, 1), (20933032, -2), (16209112, 3), (25775050, 3), (21051130, -8), (22114012, -1), (20998642, 3), (16747114, 1), (26313052, 1), (16210570, -1), (26836240, -1), (16733758, 1), (26299696, 1), (22048168, 3), (20932798, -1), (21995680, -8), (17271760, 3), (26837698, 3), (22113778, -2), (16746880, 1), (26312818, 1), (22061290, 3), (17273218, -1), (21457030, 3), (26299048, 4), (22047520, 3), (20932150, -1), (26246560, -7), (21995032, 4), (16208230, -1), (25774168, 3), (26837050, -7), (16798720, -1), (26364658, 3), (22113130, -1), (21470152, 3), (26312170, 4), (22060642, 3), (21458488, 3), (16734568, 4), (22048978, 3), (20933608, -1), (16682080, -7), (21996490, 4), (16209688, 3)]
def rowN4 : List (ℕ × ℤ) := [(25775626, -1), (17272570, -7), (16800178, 3), (26366116, -1), (22114588, -1), (21471610, 3), (16747690, 4), (22062100, 3), (26298400, 1), (26311522, 1), (21457840, -7), (20985448, -7), (16733920, -8), (26299858, -8), (20932960, 24), (16681432, -7), (26247370, -7), (21995842, -8), (16209040, -7), (25774978, -7), (21051058, -8), (22113940, 8), (21470962, -7), (20998570, -7), (16747042, -8), (26312980, -8), (16735378, 1), (16748500, 1), (20932312, -1), (26364820, -1), (20933770, -1), (16800340, -1), (20933122, -1), (26245840, -1), (21457768, 3), (16733848, 1), (26299786, 1), (20932888, -2), (16681360, 3), (26247298, 3), (21995770, -8), (22113868, -1), (21470890, 3), (16746970, 1), (26312908, 1), (16682818, -1), (20932240, -1), (26837140, -1), (20933698, -1), (17272660, -1), (21457930, -1), (20985538, -1), (20933050, 8), (16681522, -1), (26247460, -1), (16209130, -1), (25775068, -1), (21471052, -1), (20998660, -1), (20932978, -1)]
def rowN5 : List (ℕ × ℤ) := [(22113032, -1), (22114490, -1), (20985350, -1), (22113842, -1), (26299112, 1), (21050312, 1), (16734632, 1), (21051770, 1), (21457670, -1), (22113770, -1), (16733102, 1), (26299040, -8), (22047512, 3), (21575120, 3), (20932142, -1), (21995024, 1), (26837042, 3), (21050240, 1), (26364650, 3), (22113122, -2), (26312162, 1), (16734560, -8), (26300498, 1), (22048970, 3), (21576578, 3), (20933600, -1), (21996482, 1), (17272562, 3), (21051698, 1), (16800170, 3), (22114580, -2), (16747682, 1), (21457832, 3), (20985440, -7), (16733912, 4), (26299850, 4), (22048322, 3), (21575930, -7), (20932952, -1), (16209032, 3), (25774970, 3), (21051050, 4), (16799522, 3), (26365460, 3), (22113932, -1), (21470954, -1), (22061444, -1), (26299202, 1), (21050402, 1), (16734722, 1), (21051860, 1), (26298968, 1), (21994952, 1), (16734488, 1), (21996410, 1), (21457760, -7), (20985368, 3), (16733840, 4), (26299778, 4), (22048250, -7)]
def rowN6 : List (ℕ × ℤ) := [(21575858, 3), (20932880, -1), (16681352, 3), (26247290, 3), (21995762, 4), (17271842, 3), (26837780, 3), (22113860, -1), (20998490, -1), (21588980, -1), (21457112, 3), (20984720, 3), (16733192, 1), (26299130, -8), (20932232, -2), (26246642, 3), (21995114, 1), (25774250, 3), (21050330, 1), (22113212, -1), (26312252, 1), (21458570, 3), (20986178, 3), (16734650, -8), (26300588, 1), (20933690, -2), (16682162, 3), (21996572, 1), (16209770, 3), (21051788, 1), (22114670, -1), (16747772, 1), (21576020, -1), (20933042, -1), (26299058, 1), (21995042, 1), (16734578, 1), (21996500, 1), (22048340, -1), (20932970, -1), (20932322, -1), (20933780, -1), (21575922, -1), (16733832, 1), (26299770, 1), (20985522, -1), (22048170, -1), (16733922, 1), (26299860, 1), (21457770, -1)]

/-- The row of the rule for the way `(0, 1, 1, 0)`: a link as one whole number (`RH.WaysJoins.link`), and its number. -/
def rowN : List (ℕ × ℤ) := rowN0 ++ rowN1 ++ rowN2 ++ rowN3 ++ rowN4 ++ rowN5 ++ rowN6

def moveN0 : List (ℕ × ℕ) := [(21523358, 34428029184), (21523448, 34425927936), (21523350, 34428027132), (21522702, 34428029184), (21524160, 34428029184), (21523278, 34426980604), (21522630, 33355337976), (21524088, 35502821624), (21523440, 34423839000), (21522792, 34425927936), (21524250, 34425927936), (21522558, 34428029184), (21524016, 34428029184), (21523368, 34430118168), (21522720, 33351135480), (21524178, 35498619128), (21523530, 34426976508), (21522648, 34425927936), (21524106, 34425927936), (21523458, 34425929980), (21522622, 33891156224), (21524080, 34964898048), (21523432, 34431172864), (21522550, 33890109696), (21524008, 34963851520), (21521902, 34428029184), (21523360, 34393358592), (21524818, 34428029184), (21522712, 37645064448), (21524170, 31202613504), (21523522, 34426970368), (21523288, 34426986752), (21522640, 37651343616), (21524098, 31208892672), (21521992, 34425927936), (21523450, 34460598528), (21524908, 34425927936), (21522802, 33890105600), (21524260, 34963847424), (21523378, 34422784256), (21522730, 33889059072), (21524188, 34962800896), (21523352, 34428027140), (21522704, 34428029184), (21524162, 34428029184), (21523280, 34426980612), (21522632, 33355337992), (21524090, 35502821640), (21523442, 34423838952), (21522794, 34425927936), (21524252, 34425927936), (21522560, 34428029184), (21524018, 34428029184), (21523370, 34430118120), (21522722, 33351135496), (21524180, 35498619144), (21523532, 34426976516), (21522650, 34425927936), (21524108, 34425927936), (21523460, 34425929988), (21523362, 34428029184), (21523452, 34425927936)]

/-- The move that is left over: a site, and how it is moved, each as one whole number. -/
def moveN : List (ℕ × ℕ) := moveN0

def rowF : Form := rowN.map fun e => (link e.1, e.2)

/-- Four whole numbers out of one. -/
def unvec (n : ℕ) : V4 := ![((n % 512 : ℕ) : ℤ) - 256, ((n / 512 % 512 : ℕ) : ℤ) - 256, ((n / 262144 % 512 : ℕ) : ℤ) - 256, ((n / 134217728 % 512 : ℕ) : ℤ) - 256]

def moveF : List (V4 × V4) := moveN.map fun e => ((link e.1).1, unvec e.2)

/-- That list is the rule at `v0`. -/
theorem row_table : (siteL.flatMap fun s => (wayL.map fun w => ((s, w), pc v0 w (s + s + w - v0))).filter fun e => decide (e.2 ≠ 0)) = rowF := by decide +kernel

/-! ## 4. The turn that carries `v0` to a way -/

def nzL (w : V4) : List (Fin 4) := (List.finRange 4).filter fun i => decide (w i ≠ 0)
def zzL (w : V4) : List (Fin 4) := (List.finRange 4).filter fun i => decide (w i = 0)

def perm4 (w : V4) (k : Fin 4) : Fin 4 := if k = (nzL w).getD 0 0 then 1 else if k = (nzL w).getD 1 0 then 2 else if k = (zzL w).getD 0 0 then 0 else 3
def sign4 (w : V4) (k : Fin 4) : ℤ := if w k = 0 then 1 else w k

def turnTo (w : V4) : V4 → V4 := act (perm4 w) (sign4 w)

theorem turn_table : ∀ w ∈ ways, (∀ i j, perm4 w i = perm4 w j → i = j) ∧ (∀ i, sign4 w i * sign4 w i = 1) ∧ turnTo w v0 = w := by decide +kernel

end RH.PairWaves

end

#print axioms RH.PairWaves.row_table
#print axioms RH.PairWaves.turn_table
