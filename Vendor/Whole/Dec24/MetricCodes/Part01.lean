import Vendor.Whole.Dec24.MetricCodes.CohnElkiesBridge
-- PORT: the import `SpherePacking` (the sphere-packing file of the source repository) is the tree module
-- Vendor.P2M.Definitions.Def_SpherePacking, imported through CohnElkiesBridge, which adds the four
-- declarations this file uses that the tree module lacks.
-- PORT: the source file (114,406 lines) is split at top-level boundaries into Part01 ... Part10, each
-- importing the one before; the lines are unchanged.

namespace MetricCodes

noncomputable section

open scoped BigOperators InnerProductSpace

instance numeralTwoAtLeast : Nat.AtLeastTwo 2 := ⟨by decide⟩

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev BinaryWord (n : ℕ) := Fin n → Bool

def hammingDist {n : ℕ} (x y : BinaryWord n) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ y i).card

@[simp] theorem hammingDist_self {n : ℕ} (x : BinaryWord n) :
    hammingDist x x = 0 := by
  simp [hammingDist]

def binaryWeight {n : ℕ} (x : BinaryWord n) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

def IsBinaryCode {n : ℕ} (d : ℕ) (C : Finset (BinaryWord n)) : Prop :=
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → x ≠ y → d ≤ hammingDist x y

abbrev JohnsonSphere (n w : ℕ) :=
  {x : BinaryWord n // binaryWeight x = w}

def hammingCorrelation {n : ℕ} (x y : BinaryWord n) : ℝ :=
  1 - 2 * (hammingDist x y : ℝ) / (n : ℝ)

@[simp] theorem hammingCorrelation_self {n : ℕ} (x : BinaryWord n) :
    hammingCorrelation x x = 1 := by
  simp [hammingCorrelation]

theorem hammingCorrelation_le_of_dist_le
    {n d : ℕ} (hn : 0 < n) {x y : BinaryWord n}
    (hd : d ≤ hammingDist x y) :
    hammingCorrelation x y ≤ 1 - 2 * (d : ℝ) / (n : ℝ) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd' : (d : ℝ) ≤ (hammingDist x y : ℝ) := by
    exact_mod_cast hd
  unfold hammingCorrelation
  have hdiv :
      2 * (d : ℝ) / (n : ℝ) ≤
        2 * (hammingDist x y : ℝ) / (n : ℝ) := by
    exact (div_le_div_iff_of_pos_right hn').2 (by linarith)
  linarith

def sphericalEntropy (u : ℝ) : ℝ :=
  (1 + u) * Real.logb 2 (1 + u) - u * Real.logb 2 u

@[simp] theorem sphericalEntropy_zero : sphericalEntropy 0 = 0 := by
  simp [sphericalEntropy]

theorem sphericalEntropy_eq_log_add {u : ℝ} (hu : 0 < u) :
    sphericalEntropy u =
      Real.logb 2 (1 + u) +
        u * Real.logb 2 ((1 + u) / u) := by
  have hu' : u ≠ 0 := hu.ne'
  have hone : 1 + u ≠ 0 := by linarith
  rw [Real.logb_div hone hu']
  unfold sphericalEntropy
  ring

def binaryEntropy (u : ℝ) : ℝ :=
  -(u * Real.logb 2 u) -
    (1 - u) * Real.logb 2 (1 - u)

@[simp] theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy]

theorem binaryEntropy_nonneg {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    0 ≤ binaryEntropy u := by
  have h₁ : Real.logb 2 u ≤ 0 :=
    Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) hu hu'
  have h₂ : Real.logb 2 (1 - u) ≤ 0 :=
    Real.logb_nonpos (by norm_num : (1 : ℝ) < 2)
      (by linarith) (by linarith)
  unfold binaryEntropy
  have hleft : u * Real.logb 2 u ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hu h₁
  have hright : (1 - u) * Real.logb 2 (1 - u) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) h₂
  linarith

def Gamma (a b : ℝ) : ℝ :=
  ((a - b) * (1 + a + b)) /
    ((1 + 2 * a) * Real.sqrt (a * (1 + a)))

theorem Gamma_eq_sub (a b : ℝ) :
    Gamma a b =
      (a * (1 + a) - b * (1 + b)) /
        ((1 + 2 * a) * Real.sqrt (a * (1 + a))) := by
  unfold Gamma
  congr 1
  ring

def classicalThreshold (s : ℝ) : ℝ :=
  (1 / Real.sqrt (1 - s ^ 2) - 1) / 2

@[simp] theorem classicalThreshold_zero : classicalThreshold 0 = 0 := by
  simp [classicalThreshold]

theorem classicalThreshold_pos {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    0 < classicalThreshold s := by
  have hrad : 0 < 1 - s ^ 2 := by nlinarith
  have hsqrt : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.2 hrad
  have hsqrt' : Real.sqrt (1 - s ^ 2) < 1 := by
    apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).2
    nlinarith
  have hrecip : 1 < 1 / Real.sqrt (1 - s ^ 2) := by
    apply (lt_div_iff₀ hsqrt).2
    simpa using hsqrt'
  unfold classicalThreshold
  linarith

def booleanHarmonicDimension (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => n.choose (k + 1) - n.choose k

theorem booleanHarmonicDimension_succ (n k : ℕ) :
    booleanHarmonicDimension n (k + 1) =
      n.choose (k + 1) - n.choose k := rfl

theorem sum_booleanHarmonicDimension (n L : ℕ) (hL : 2 * L ≤ n) :
    (∑ k ∈ Finset.range (L + 1), booleanHarmonicDimension n k) =
      n.choose L := by
  induction L generalizing n with
  | zero =>
      simp [booleanHarmonicDimension]
  | succ L ih =>
      have hprev : 2 * L ≤ n := by omega
      have hhalf : L < n / 2 := by omega
      have hmono : n.choose L ≤ n.choose (L + 1) :=
        Nat.choose_le_succ_of_lt_half_left hhalf
      rw [Finset.sum_range_succ, ih n hprev]
      change n.choose L + (n.choose (L + 1) - n.choose L) =
        n.choose (L + 1)
      omega

def hammingFibreDimension (n k : ℕ) : ℕ :=
  booleanHarmonicDimension n k

def johnsonFibreDimension (n w p q : ℕ) : ℕ :=
  booleanHarmonicDimension w p *
    booleanHarmonicDimension (n - w) q

def hammingJacobiEntry (n k i : ℕ) : ℝ :=
  (((i : ℝ) - (k : ℝ) + 1) *
    ((n : ℝ) - (i : ℝ) - (k : ℝ))) /
    ((n : ℝ) * Real.sqrt (((i : ℝ) + 1) * ((n : ℝ) - (i : ℝ))))

theorem hammingJacobiEntry_pos {n k i : ℕ}
    (hn : 0 < n) (hki : k ≤ i) (hi : i + k < n) :
    0 < hammingJacobiEntry n k i := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hki' : (k : ℝ) ≤ i := by exact_mod_cast hki
  have hi' : (i : ℝ) + (k : ℝ) < n := by exact_mod_cast hi
  have hzero : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold hammingJacobiEntry
  apply div_pos
  · apply mul_pos <;> linarith
  · apply mul_pos hn'
    apply Real.sqrt_pos.2
    apply mul_pos <;> linarith

def hammingJacobiMatrix (n k L : ℕ) :
    Matrix (Fin (L - k + 1)) (Fin (L - k + 1)) ℝ :=
  fun p q =>
    if p.val + 1 = q.val then
      hammingJacobiEntry n k (k + p.val)
    else if q.val + 1 = p.val then
      hammingJacobiEntry n k (k + q.val)
    else
      0

theorem hammingJacobiMatrix_symmetric (n k L : ℕ) :
    (hammingJacobiMatrix n k L).transpose =
      hammingJacobiMatrix n k L := by
  ext p q
  simp only [Matrix.transpose_apply]
  by_cases hpq : p.val + 1 = q.val
  · have hqp : q.val + 1 ≠ p.val := by omega
    simp [hammingJacobiMatrix, hpq, hqp]
  · by_cases hqp : q.val + 1 = p.val
    · simp [hammingJacobiMatrix, hpq, hqp]
    · simp [hammingJacobiMatrix, hpq, hqp]

def hammingGamma (a b : ℝ) : ℝ :=
  (2 * (a - b) * (1 - a - b)) /
    Real.sqrt (a * (1 - a))

def johnsonJ1 (w p : ℕ) : ℝ :=
  (w : ℝ) / 2 - (p : ℝ)

def johnsonJ2 (n w q : ℕ) : ℝ :=
  ((n - w : ℕ) : ℝ) / 2 - (q : ℝ)

def johnsonJ (n j : ℕ) : ℝ :=
  (n : ℝ) / 2 - (j : ℝ)

def johnsonM (n w : ℕ) : ℝ :=
  (n : ℝ) / 2 - (w : ℝ)

def johnsonSigma (n w p q : ℕ) : ℝ :=
  johnsonJ1 w p + johnsonJ2 n w q

def johnsonDelta (n w p q : ℕ) : ℝ :=
  johnsonJ2 n w q - johnsonJ1 w p

def johnsonLastDegree (n w p q : ℕ) : ℕ :=
  min w (min (w - p + q) (n - w + p - q))

def johnsonMu (n w p q j : ℕ) : ℝ :=
  (johnsonM n w / 2) *
    (johnsonJ2 n w q * (johnsonJ2 n w q + 1) -
      johnsonJ1 w p * (johnsonJ1 w p + 1)) /
    (johnsonJ n j * (johnsonJ n j + 1))

def johnsonNu (n w p q j : ℕ) : ℝ :=
  Real.sqrt
      ((johnsonJ n j ^ 2 - johnsonM n w ^ 2) *
        (johnsonJ n j ^ 2 - johnsonDelta n w p q ^ 2) *
        ((johnsonSigma n w p q + 1) ^ 2 - johnsonJ n j ^ 2)) /
    (2 * johnsonJ n j *
      Real.sqrt ((2 * johnsonJ n j - 1) *
        (2 * johnsonJ n j + 1)))

def johnsonDiagonal (n w p q j : ℕ) : ℝ :=
  ((n : ℝ) * johnsonMu n w p q j - johnsonM n w ^ 2) /
    ((w : ℝ) * ((n - w : ℕ) : ℝ))

def johnsonEdge (n w p q j : ℕ) : ℝ :=
  ((n : ℝ) * johnsonNu n w p q j) /
    ((w : ℝ) * ((n - w : ℕ) : ℝ))

def johnsonZonalDiagonal (n w j : ℕ) : ℝ :=
  johnsonDiagonal n w 0 0 j

def johnsonZonalEdge (n w j : ℕ) : ℝ :=
  johnsonEdge n w 0 0 j

def johnsonHattedDiagonal (n w p q j : ℕ) : ℝ :=
  if j = 0 then 0
  else johnsonDiagonal n w p q j ^ 2 / johnsonZonalDiagonal n w j

def johnsonHattedEdge (n w p q j : ℕ) : ℝ :=
  johnsonEdge n w p q j ^ 2 / johnsonZonalEdge n w j

theorem johnsonHattedDiagonal_nonneg {n w p q j : ℕ}
    (hzero : 0 < johnsonZonalDiagonal n w j) :
    0 ≤ johnsonHattedDiagonal n w p q j := by
  unfold johnsonHattedDiagonal
  split <;> positivity

def johnsonJacobiMatrix (n w p q L : ℕ) :
    Matrix (Fin (L - (p + q) + 1))
      (Fin (L - (p + q) + 1)) ℝ :=
  fun i j =>
    if i = j then
      johnsonHattedDiagonal n w p q (p + q + i.val)
    else if i.val + 1 = j.val then
      johnsonHattedEdge n w p q (p + q + i.val)
    else if j.val + 1 = i.val then
      johnsonHattedEdge n w p q (p + q + j.val)
    else
      0

@[simp] theorem johnsonJacobiMatrix_diag (n w p q L : ℕ)
    (i : Fin (L - (p + q) + 1)) :
    johnsonJacobiMatrix n w p q L i i =
      johnsonHattedDiagonal n w p q (p + q + i.val) := by
  simp [johnsonJacobiMatrix]

theorem johnsonJacobiMatrix_symmetric (n w p q L : ℕ) :
    (johnsonJacobiMatrix n w p q L).transpose =
      johnsonJacobiMatrix n w p q L := by
  ext i j
  simp only [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst j
    rfl
  · have hji : j ≠ i := Ne.symm hij
    by_cases hup : i.val + 1 = j.val
    · have hdown : j.val + 1 ≠ i.val := by omega
      simp [johnsonJacobiMatrix, hij, hji, hup, hdown]
    · by_cases hdown : j.val + 1 = i.val
      · simp [johnsonJacobiMatrix, hij, hji, hup, hdown]
      · simp [johnsonJacobiMatrix, hij, hji, hup, hdown]

end

noncomputable section

open scoped BigOperators

namespace Boolean

abbrev Function (n : ℕ) := Finset (Fin n) → ℝ

abbrev Level (n k : ℕ) := {S : Finset (Fin n) // S.card = k}

@[simp] theorem card_level (n k : ℕ) :
    Fintype.card (Level n k) = n.choose k := by
  simp [Level, Fintype.card_finset_len]

def raiseAt {n : ℕ} (a : Fin n) (f : Function n) (S : Finset (Fin n)) : ℝ :=
  if a ∈ S then f (S.erase a) else 0

def lowerAt {n : ℕ} (a : Fin n) (f : Function n) (S : Finset (Fin n)) : ℝ :=
  if a ∈ S then 0 else f (insert a S)

def raise {n : ℕ} (f : Function n) (S : Finset (Fin n)) : ℝ :=
  ∑ a : Fin n, raiseAt a f S

def lower {n : ℕ} (f : Function n) (S : Finset (Fin n)) : ℝ :=
  ∑ a : Fin n, lowerAt a f S

def IsLevel {n : ℕ} (k : ℕ) (f : Function n) : Prop :=
  ∀ S : Finset (Fin n), S.card ≠ k → f S = 0

def IsHarmonic {n : ℕ} (k : ℕ) (f : Function n) : Prop :=
  IsLevel k f ∧ ∀ S : Finset (Fin n), lower f S = 0

variable {n : ℕ}

theorem lowerAt_raiseAt_of_ne (f : Function n) (a b : Fin n)
    (hab : a ≠ b) (S : Finset (Fin n)) :
    lowerAt a (raiseAt b f) S = raiseAt b (lowerAt a f) S := by
  classical
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · simp [lowerAt, raiseAt, ha, hb, Finset.mem_erase, hab]
  · simp [lowerAt, raiseAt, ha, hb]
  · simp [lowerAt, raiseAt, ha, hb, Finset.mem_erase, hab,
      Finset.erase_insert_of_ne hab]
  · simp [lowerAt, raiseAt, ha, hb, Finset.mem_insert, hab.symm]

theorem lowerAt_raiseAt_self (f : Function n) (a : Fin n)
    (S : Finset (Fin n)) :
    lowerAt a (raiseAt a f) S = if a ∈ S then 0 else f S := by
  classical
  by_cases ha : a ∈ S
  · simp [lowerAt, ha]
  · simp [lowerAt, raiseAt, ha, Finset.erase_insert ha]

theorem raiseAt_lowerAt_self (f : Function n) (a : Fin n)
    (S : Finset (Fin n)) :
    raiseAt a (lowerAt a f) S = if a ∈ S then f S else 0 := by
  classical
  by_cases ha : a ∈ S
  · simp [lowerAt, raiseAt, ha, Finset.insert_erase ha]
  · simp [raiseAt, ha]

theorem lowerAt_raise (f : Function n) (a : Fin n)
    (S : Finset (Fin n)) :
    lowerAt a (raise f) S =
      ∑ b : Fin n, lowerAt a (raiseAt b f) S := by
  classical
  by_cases ha : a ∈ S <;> simp [lowerAt, raise, ha]

theorem raiseAt_lower (f : Function n) (a : Fin n)
    (S : Finset (Fin n)) :
    raiseAt a (lower f) S =
      ∑ b : Fin n, raiseAt a (lowerAt b f) S := by
  classical
  by_cases ha : a ∈ S <;> simp [raiseAt, lower, ha]

theorem sum_mem_indicator (S : Finset (Fin n)) (x : ℝ) :
    (∑ a : Fin n, if a ∈ S then x else 0) = (S.card : ℝ) * x := by
  classical
  calc
    (∑ a : Fin n, if a ∈ S then x else 0) = ∑ a ∈ S, x := by
      simp
    _ = (S.card : ℝ) * x := by simp

theorem lower_raise_sub_raise_lower (f : Function n)
    (S : Finset (Fin n)) :
    lower (raise f) S - raise (lower f) S =
      ((n : ℝ) - 2 * (S.card : ℝ)) * f S := by
  classical
  change
    (∑ a : Fin n, lowerAt a (raise f) S) -
      (∑ a : Fin n, raiseAt a (lower f) S) = _
  simp_rw [lowerAt_raise, raiseAt_lower]
  have hswap :
      (∑ a : Fin n, ∑ b : Fin n, raiseAt a (lowerAt b f) S) =
        ∑ b : Fin n, ∑ a : Fin n, raiseAt a (lowerAt b f) S := by
    exact Finset.sum_comm
  rw [hswap, ← Finset.sum_sub_distrib]
  have hcross (a : Fin n) :
      (∑ b : Fin n, lowerAt a (raiseAt b f) S) -
        (∑ b : Fin n, raiseAt b (lowerAt a f) S) =
          lowerAt a (raiseAt a f) S - raiseAt a (lowerAt a f) S := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_single a
    · intro b _ hba
      rw [lowerAt_raiseAt_of_ne f a b hba.symm S]
      exact sub_self _
    · simp
  simp_rw [hcross, lowerAt_raiseAt_self, raiseAt_lowerAt_self]
  have hterm (a : Fin n) :
      (if a ∈ S then (0 : ℝ) else f S) -
          (if a ∈ S then f S else 0) =
        f S - 2 * (if a ∈ S then f S else 0) := by
    by_cases ha : a ∈ S <;> simp [ha] ; ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, sum_mem_indicator]
  simp
  ring

theorem lower_raise_sub_raise_lower_of_level {k : ℕ}
    (f : Function n) (hf : IsLevel k f) (S : Finset (Fin n)) :
    lower (raise f) S - raise (lower f) S =
      ((n : ℝ) - 2 * (k : ℝ)) * f S := by
  by_cases hS : S.card = k
  · simpa [hS] using lower_raise_sub_raise_lower f S
  · rw [lower_raise_sub_raise_lower, hf S hS]
    simp

theorem lower_raise_of_harmonic {k : ℕ} (f : Function n)
    (hf : IsHarmonic k f) (S : Finset (Fin n)) :
    lower (raise f) S = ((n : ℝ) - 2 * (k : ℝ)) * f S := by
  have hcomm := lower_raise_sub_raise_lower_of_level f hf.1 S
  have hzero : raise (lower f) S = 0 := by
    simp [raise, raiseAt, hf.2]
  simpa [hzero] using hcomm

theorem raise_add (f g : Function n) :
    raise (f + g) = raise f + raise g := by
  classical
  funext S
  change
    (∑ a : Fin n, if a ∈ S then f (S.erase a) + g (S.erase a) else 0) =
      (∑ a : Fin n, if a ∈ S then f (S.erase a) else 0) +
        (∑ a : Fin n, if a ∈ S then g (S.erase a) else 0)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ S <;> simp [ha]

theorem raise_smul (c : ℝ) (f : Function n) :
    raise (c • f) = c • raise f := by
  classical
  funext S
  simp only [raise, raiseAt, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ S <;> simp [ha]

theorem lower_add (f g : Function n) :
    lower (f + g) = lower f + lower g := by
  classical
  funext S
  change
    (∑ a : Fin n, if a ∈ S then 0 else f (insert a S) + g (insert a S)) =
      (∑ a : Fin n, if a ∈ S then 0 else f (insert a S)) +
        (∑ a : Fin n, if a ∈ S then 0 else g (insert a S))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ S <;> simp [ha]

theorem lower_smul (c : ℝ) (f : Function n) :
    lower (c • f) = c • lower f := by
  classical
  funext S
  simp only [lower, lowerAt, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ S <;> simp [ha]

def raiseLinear (n : ℕ) : Function n →ₗ[ℝ] Function n where
  toFun := raise
  map_add' := raise_add
  map_smul' := raise_smul

def lowerLinear (n : ℕ) : Function n →ₗ[ℝ] Function n where
  toFun := lower
  map_add' := lower_add
  map_smul' := lower_smul

@[simp] theorem raiseLinear_apply (f : Function n) :
    raiseLinear n f = raise f := rfl

theorem IsLevel.raise {k : ℕ} {f : Function n} (hf : IsLevel k f) :
    IsLevel (k + 1) (raise f) := by
  classical
  intro S hS
  unfold MetricCodes.Boolean.raise
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : a ∈ S
  · have herase : (S.erase a).card ≠ k := by
      intro he
      apply hS
      calc
        S.card = (S.erase a).card + 1 :=
          (Finset.card_erase_add_one ha).symm
        _ = k + 1 := by rw [he]
    simp [raiseAt, ha, hf (S.erase a) herase]
  · simp [raiseAt, ha]

theorem IsLevel.lower {k : ℕ} {f : Function n}
    (hf : IsLevel (k + 1) f) :
    IsLevel k (lower f) := by
  classical
  intro S hS
  unfold MetricCodes.Boolean.lower
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : a ∈ S
  · simp [lowerAt, ha]
  · have hinsert : (insert a S).card ≠ k + 1 := by
      intro hi
      have hcard : S.card + 1 = k + 1 := by
        simpa only [Finset.card_insert_of_notMem ha] using hi
      exact hS (Nat.add_right_cancel hcard)
    simp [lowerAt, ha, hf (insert a S) hinsert]

def raised {n : ℕ} (f : Function n) : ℕ → Function n
  | 0 => f
  | r + 1 => raise (raised f r)

@[simp] theorem raised_succ (f : Function n) (r : ℕ) :
    raised f (r + 1) = raise (raised f r) := rfl

theorem IsLevel.raised {k : ℕ} {f : Function n}
    (hf : IsLevel k f) (r : ℕ) :
    IsLevel (k + r) (raised f r) := by
  induction r with
  | zero =>
      change IsLevel k f
      exact hf
  | succ r ih =>
      simpa [Nat.add_assoc] using ih.raise

def harmonicCoefficient (n k r : ℕ) : ℝ :=
  (r : ℝ) * ((n : ℝ) - 2 * (k : ℝ) - (r : ℝ) + 1)

@[simp] theorem harmonicCoefficient_zero (n k : ℕ) :
    harmonicCoefficient n k 0 = 0 := by
  simp [harmonicCoefficient]

theorem harmonicCoefficient_succ (n k r : ℕ) :
    harmonicCoefficient n k (r + 1) =
      harmonicCoefficient n k r +
        ((n : ℝ) - 2 * ((k + r : ℕ) : ℝ)) := by
  simp [harmonicCoefficient, Nat.cast_add, Nat.cast_one]
  ring

theorem lower_raised_succ_of_harmonic {k : ℕ}
    (f : Function n) (hf : IsHarmonic k f) (r : ℕ) :
    lower (raised f (r + 1)) =
      harmonicCoefficient n k (r + 1) • raised f r := by
  induction r with
  | zero =>
      funext S
      simpa [raised, harmonicCoefficient, Pi.smul_apply, smul_eq_mul] using
        lower_raise_of_harmonic f hf S
  | succ r ih =>
      have hlevel : IsLevel (k + (r + 1)) (raised f (r + 1)) :=
        hf.1.raised (r + 1)
      funext S
      have hcomm :=
        lower_raise_sub_raise_lower_of_level
          (raised f (r + 1)) hlevel S
      rw [ih, raise_smul] at hcomm
      have hsum := sub_eq_iff_eq_add.mp hcomm
      calc
        lower (raised f ((r + 1) + 1)) S =
            ((n : ℝ) - 2 * ((k + (r + 1) : ℕ) : ℝ)) *
                raised f (r + 1) S +
              harmonicCoefficient n k (r + 1) * raised f (r + 1) S := by
          simpa only [raised_succ, Pi.smul_apply, smul_eq_mul] using hsum
        _ = harmonicCoefficient n k ((r + 1) + 1) *
              raised f (r + 1) S := by
          rw [harmonicCoefficient_succ n k (r + 1)]
          ring
        _ = (harmonicCoefficient n k ((r + 1) + 1) •
              raised f (r + 1)) S := by
          simp [Pi.smul_apply, smul_eq_mul]

def toggle (a : Fin n) (S : Finset (Fin n)) : Finset (Fin n) :=
  if a ∈ S then S.erase a else insert a S

@[simp] theorem toggle_toggle (a : Fin n) (S : Finset (Fin n)) :
    toggle a (toggle a S) = S := by
  classical
  by_cases ha : a ∈ S
  · simp [toggle, ha, Finset.insert_erase ha]
  · simp [toggle, ha, Finset.erase_insert ha]

def toggleEquiv (a : Fin n) : Finset (Fin n) ≃ Finset (Fin n) where
  toFun := toggle a
  invFun := toggle a
  left_inv := toggle_toggle a
  right_inv := toggle_toggle a

def dot (f g : Function n) : ℝ :=
  ∑ S : Finset (Fin n), f S * g S

theorem dot_raiseAt_eq_lowerAt (a : Fin n) (f g : Function n) :
    dot (raiseAt a f) g = dot f (lowerAt a g) := by
  classical
  unfold dot
  calc
    (∑ S : Finset (Fin n), raiseAt a f S * g S) =
        ∑ S : Finset (Fin n),
          raiseAt a f (toggle a S) * g (toggle a S) := by
      symm
      exact (toggleEquiv a).sum_comp
        (fun S : Finset (Fin n) => raiseAt a f S * g S)
    _ = ∑ S : Finset (Fin n), f S * lowerAt a g S := by
      apply Finset.sum_congr rfl
      intro S _
      by_cases ha : a ∈ S
      · simp [toggle, raiseAt, lowerAt, ha]
      · simp [toggle, raiseAt, lowerAt, ha, Finset.erase_insert ha]

theorem dot_raise_eq_lower (f g : Function n) :
    dot (raise f) g = dot f (lower g) := by
  classical
  calc
    dot (raise f) g = ∑ a : Fin n, dot (raiseAt a f) g := by
      simp only [dot, raise, Finset.sum_mul]
      exact Finset.sum_comm
    _ = ∑ a : Fin n, dot f (lowerAt a g) := by
      apply Finset.sum_congr rfl
      intro a _
      exact dot_raiseAt_eq_lowerAt a f g
    _ = dot f (lower g) := by
      simp only [dot, lower, Finset.mul_sum]
      exact Finset.sum_comm

theorem dot_comm (f g : Function n) : dot f g = dot g f := by
  classical
  unfold dot
  apply Finset.sum_congr rfl
  intro S _
  exact mul_comm _ _

theorem dot_smul_right (f g : Function n) (c : ℝ) :
    dot f (c • g) = c * dot f g := by
  classical
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  ring

def normSq (f : Function n) : ℝ := dot f f

theorem normSq_nonneg (f : Function n) : 0 ≤ normSq f := by
  unfold normSq dot
  apply Finset.sum_nonneg
  intro S _
  exact mul_self_nonneg (f S)

@[simp] theorem normSq_eq_zero_iff (f : Function n) :
    normSq f = 0 ↔ f = 0 := by
  classical
  change (∑ S : Finset (Fin n), f S * f S) = 0 ↔ f = 0
  constructor
  · intro h
    have hz :=
      (Finset.sum_mul_self_eq_zero_iff
        (Finset.univ : Finset (Finset (Fin n))) f).mp h
    funext S
    exact hz S (Finset.mem_univ S)
  · intro h
    subst f
    simp

end Boolean

end

noncomputable section

open scoped BigOperators Matrix InnerProductSpace

structure ProjectionFamily (X : Type*) (D d : ℕ) where
  projection : X → Matrix (Fin D) (Fin D) ℝ
  symmetric : ∀ x, (projection x)ᵀ = projection x
  idempotent : ∀ x, projection x * projection x = projection x
  trace_eq : ∀ x, Matrix.trace (projection x) = (d : ℝ)

namespace ProjectionFamily

variable {X : Type*} {D d : ℕ}

def overlap (P : ProjectionFamily X D d) (x y : X) : ℝ :=
  Matrix.trace (P.projection x * P.projection y)

@[simp] theorem overlap_self (P : ProjectionFamily X D d) (x : X) :
    P.overlap x x = (d : ℝ) := by
  unfold overlap
  rw [P.idempotent x, P.trace_eq x]

theorem overlap_eq_trace_sq (P : ProjectionFamily X D d) (x y : X) :
    P.overlap x y =
      Matrix.trace
        ((P.projection x * P.projection y)ᴴ *
          (P.projection x * P.projection y)) := by
  unfold overlap
  rw [Matrix.conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    P.symmetric x, P.symmetric y]
  symm
  calc
    Matrix.trace
        ((P.projection y * P.projection x) *
          (P.projection x * P.projection y)) =
        Matrix.trace
          ((P.projection y * (P.projection x * P.projection x)) *
            P.projection y) := by
          congr 1
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace
          ((P.projection y * P.projection x) * P.projection y) := by
          rw [P.idempotent x]
    _ = Matrix.trace
          (P.projection y * (P.projection x * P.projection y)) := by
          rw [Matrix.mul_assoc]
    _ = Matrix.trace
          ((P.projection x * P.projection y) * P.projection y) := by
          exact Matrix.trace_mul_comm _ _
    _ = Matrix.trace
          (P.projection x * (P.projection y * P.projection y)) := by
          rw [Matrix.mul_assoc]
    _ = Matrix.trace (P.projection x * P.projection y) := by
          rw [P.idempotent y]

theorem overlap_nonneg (P : ProjectionFamily X D d) (x y : X) :
    0 ≤ P.overlap x y := by
  rw [P.overlap_eq_trace_sq]
  exact
    (Matrix.posSemidef_conjTranspose_mul_self
      (P.projection x * P.projection y)).trace_nonneg

theorem sq_trace_le_dimension_mul_trace_sq
    (A : Matrix (Fin D) (Fin D) ℝ) :
    (Matrix.trace A) ^ 2 ≤
      (D : ℝ) * Matrix.trace (Aᵀ * A) := by
  classical
  have hdiag :
      (Matrix.trace A) ^ 2 ≤
        (D : ℝ) * ∑ i : Fin D, (A i i) ^ 2 := by
    simpa [Matrix.trace] using
      (sq_sum_le_card_mul_sum_sq
        (s := (Finset.univ : Finset (Fin D)))
        (f := fun i : Fin D => A i i))
  have hterm (i : Fin D) :
      (A i i) ^ 2 ≤ ∑ j : Fin D, (A i j) ^ 2 :=
    Finset.single_le_sum
      (fun j _ => sq_nonneg (A i j)) (Finset.mem_univ i)
  have hsum :
      (∑ i : Fin D, (A i i) ^ 2) ≤
        ∑ i : Fin D, ∑ j : Fin D, (A i j) ^ 2 :=
    Finset.sum_le_sum (fun i _ => hterm i)
  have htrace :
      Matrix.trace (Aᵀ * A) =
        ∑ i : Fin D, ∑ j : Fin D, (A i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, pow_two]
    rw [Finset.sum_comm]
  calc
    (Matrix.trace A) ^ 2 ≤
        (D : ℝ) * ∑ i : Fin D, (A i i) ^ 2 := hdiag
    _ ≤ (D : ℝ) *
        (∑ i : Fin D, ∑ j : Fin D, (A i j) ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg D)
    _ = (D : ℝ) * Matrix.trace (Aᵀ * A) := by rw [htrace]

theorem sum_symmetric (P : ProjectionFamily X D d)
    (C : Finset X) :
    (∑ x ∈ C, P.projection x)ᵀ =
      ∑ x ∈ C, P.projection x := by
  classical
  ext i j
  simp only [Matrix.transpose_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro x _
  have h := congrFun (congrFun (P.symmetric x) i) j
  simpa [Matrix.transpose_apply] using h

theorem sum_overlap_eq_trace_mul_sum (P : ProjectionFamily X D d)
    (C : Finset X) :
    (∑ x ∈ C, ∑ y ∈ C, P.overlap x y) =
      Matrix.trace
        ((∑ x ∈ C, P.projection x) *
          (∑ y ∈ C, P.projection y)) := by
  classical
  simp only [overlap, Matrix.trace_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem card_mul_rank_sq_le_dimension_mul_sum_overlap
    (P : ProjectionFamily X D d) (C : Finset X) :
    ((C.card : ℝ) * (d : ℝ)) ^ 2 ≤
      (D : ℝ) * (∑ x ∈ C, ∑ y ∈ C, P.overlap x y) := by
  classical
  let A : Matrix (Fin D) (Fin D) ℝ :=
    ∑ x ∈ C, P.projection x
  have htrace : Matrix.trace A = (C.card : ℝ) * (d : ℝ) := by
    dsimp [A]
    simp [Matrix.trace_sum, P.trace_eq]
  have hsym : Aᵀ = A := P.sum_symmetric C
  have hcs := sq_trace_le_dimension_mul_trace_sq A
  rw [htrace, hsym, ← P.sum_overlap_eq_trace_mul_sum C] at hcs
  exact hcs

end ProjectionFamily

section Gram

variable {X E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gram_double_sum_nonneg (C : Finset X) (q : X → E) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, ⟪q x, q y⟫_ℝ := by
  classical
  calc
    0 ≤ ⟪∑ x ∈ C, q x, ∑ x ∈ C, q x⟫_ℝ :=
      real_inner_self_nonneg
    _ = ∑ x ∈ C, ∑ y ∈ C, ⟪q x, q y⟫_ℝ := by
      simp only [sum_inner, inner_sum]
      rw [Finset.sum_comm]

end Gram

section Certificate

variable {X E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D d : ℕ}

theorem projection_certificate_mul
    (P : ProjectionFamily X D d)
    (C : Finset X)
    (t : X → X → ℝ)
    (q : X → E)
    {s lam : ℝ}
    (hd : 0 < d)
    (hs : s < 1)
    (hgap : s < lam)
    (hdiag : ∀ x ∈ C, t x x = 1)
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → t x y ≤ s)
    (hgram : ∀ x ∈ C, ∀ y ∈ C,
      ⟪q x, q y⟫_ℝ = (t x y - lam) * P.overlap x y) :
    (C.card : ℝ) * (lam - s) * (d : ℝ) ≤
      (1 - s) * (D : ℝ) := by
  classical
  let f : X → X → ℝ :=
    fun x y => (t x y - s) * P.overlap x y
  have hfeature (x : X) (hx : x ∈ C)
      (y : X) (hy : y ∈ C) :
      f x y =
        (lam - s) * P.overlap x y + ⟪q x, q y⟫_ℝ := by
    dsimp [f]
    rw [hgram x hx y hy]
    ring
  have hgram_nonneg :
      0 ≤ ∑ x ∈ C, ∑ y ∈ C, ⟪q x, q y⟫_ℝ :=
    gram_double_sum_nonneg C q
  have hfeature_sum :
      (∑ x ∈ C, ∑ y ∈ C, f x y) =
        (lam - s) * (∑ x ∈ C, ∑ y ∈ C, P.overlap x y) +
          (∑ x ∈ C, ∑ y ∈ C, ⟪q x, q y⟫_ℝ) := by
    calc
      (∑ x ∈ C, ∑ y ∈ C, f x y) =
          ∑ x ∈ C, ∑ y ∈ C,
            ((lam - s) * P.overlap x y + ⟪q x, q y⟫_ℝ) := by
              apply Finset.sum_congr rfl
              intro x hx
              apply Finset.sum_congr rfl
              intro y hy
              exact hfeature x hx y hy
      _ = (lam - s) * (∑ x ∈ C, ∑ y ∈ C, P.overlap x y) +
          (∑ x ∈ C, ∑ y ∈ C, ⟪q x, q y⟫_ℝ) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlower :
      (lam - s) * (∑ x ∈ C, ∑ y ∈ C, P.overlap x y) ≤
        ∑ x ∈ C, ∑ y ∈ C, f x y := by
    rw [hfeature_sum]
    exact le_add_of_nonneg_right hgram_nonneg
  have hrow (x : X) (hx : x ∈ C) :
      (∑ y ∈ C, f x y) ≤ (1 - s) * (d : ℝ) := by
    calc
      (∑ y ∈ C, f x y) ≤
          ∑ y ∈ C, if y = x then f x x else 0 := by
            apply Finset.sum_le_sum
            intro y hy
            by_cases hyx : y = x
            · subst y
              simp
            · have hnonpos : f x y ≤ 0 := by
                exact mul_nonpos_of_nonpos_of_nonneg
                  (sub_nonpos.mpr
                    (hsep x hx y hy (Ne.symm hyx)))
                  (P.overlap_nonneg x y)
              simpa [hyx] using hnonpos
      _ = f x x := by simp [hx]
      _ = (1 - s) * (d : ℝ) := by
        dsimp [f]
        rw [hdiag x hx, P.overlap_self x]
  have hupper :
      (∑ x ∈ C, ∑ y ∈ C, f x y) ≤
        (C.card : ℝ) * (1 - s) * (d : ℝ) := by
    calc
      (∑ x ∈ C, ∑ y ∈ C, f x y) ≤
          ∑ x ∈ C, (1 - s) * (d : ℝ) :=
            Finset.sum_le_sum (fun x hx => hrow x hx)
      _ = (C.card : ℝ) * (1 - s) * (d : ℝ) := by
        simp
        ring
  have hoverlap :
      ((C.card : ℝ) * (d : ℝ)) ^ 2 ≤
        (D : ℝ) * (∑ x ∈ C, ∑ y ∈ C, P.overlap x y) :=
    P.card_mul_rank_sq_le_dimension_mul_sum_overlap C
  have hD : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
  have hgap_pos : 0 < lam - s := sub_pos.mpr hgap
  have hmain :
      (lam - s) * ((C.card : ℝ) * (d : ℝ)) ^ 2 ≤
        (D : ℝ) * ((C.card : ℝ) * (1 - s) * (d : ℝ)) := by
    calc
      (lam - s) * ((C.card : ℝ) * (d : ℝ)) ^ 2 ≤
          (lam - s) *
            ((D : ℝ) * (∑ x ∈ C, ∑ y ∈ C, P.overlap x y)) :=
              mul_le_mul_of_nonneg_left hoverlap hgap_pos.le
      _ = (D : ℝ) *
          ((lam - s) *
            (∑ x ∈ C, ∑ y ∈ C, P.overlap x y)) := by ring
      _ ≤ (D : ℝ) * (∑ x ∈ C, ∑ y ∈ C, f x y) :=
        mul_le_mul_of_nonneg_left hlower hD
      _ ≤ (D : ℝ) *
          ((C.card : ℝ) * (1 - s) * (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hupper hD
  by_cases hC : C.Nonempty
  · have hcard : 0 < (C.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hC
    have hrank : 0 < (d : ℝ) := by exact_mod_cast hd
    have hcancel :
        ((C.card : ℝ) * (d : ℝ)) *
            ((C.card : ℝ) * (lam - s) * (d : ℝ)) ≤
          ((C.card : ℝ) * (d : ℝ)) *
            ((1 - s) * (D : ℝ)) := by
      calc
        ((C.card : ℝ) * (d : ℝ)) *
            ((C.card : ℝ) * (lam - s) * (d : ℝ)) =
            (lam - s) * ((C.card : ℝ) * (d : ℝ)) ^ 2 := by ring
        _ ≤ (D : ℝ) *
            ((C.card : ℝ) * (1 - s) * (d : ℝ)) := hmain
        _ = ((C.card : ℝ) * (d : ℝ)) *
            ((1 - s) * (D : ℝ)) := by ring
    exact le_of_mul_le_mul_left hcancel (mul_pos hcard hrank)
  · have hempty : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
    subst C
    simpa using
      (mul_nonneg (sub_nonneg.mpr hs.le) (Nat.cast_nonneg D))

theorem projection_certificate
    (P : ProjectionFamily X D d)
    (C : Finset X)
    (t : X → X → ℝ)
    (q : X → E)
    {s lam : ℝ}
    (hd : 0 < d)
    (hs : s < 1)
    (hgap : s < lam)
    (hdiag : ∀ x ∈ C, t x x = 1)
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → t x y ≤ s)
    (hgram : ∀ x ∈ C, ∀ y ∈ C,
      ⟪q x, q y⟫_ℝ = (t x y - lam) * P.overlap x y) :
    (C.card : ℝ) ≤
      ((1 - s) / (lam - s)) * ((D : ℝ) / (d : ℝ)) := by
  have hrank : 0 < (d : ℝ) := by exact_mod_cast hd
  have hgap_pos : 0 < lam - s := sub_pos.mpr hgap
  have hmul :=
    projection_certificate_mul P C t q hd hs hgap hdiag hsep hgram
  have hdiv :
      (C.card : ℝ) * (d : ℝ) ≤
        ((1 - s) * (D : ℝ)) / (lam - s) := by
    apply (le_div_iff₀ hgap_pos).2
    calc
      ((C.card : ℝ) * (d : ℝ)) * (lam - s) =
          (C.card : ℝ) * (lam - s) * (d : ℝ) := by ring
      _ ≤ (1 - s) * (D : ℝ) := hmul
  calc
    (C.card : ℝ) ≤
        (((1 - s) / (lam - s)) * (D : ℝ)) / (d : ℝ) := by
          apply (le_div_iff₀ hrank).2
          calc
            (C.card : ℝ) * (d : ℝ) ≤
                ((1 - s) * (D : ℝ)) / (lam - s) := hdiv
            _ = ((1 - s) / (lam - s)) * (D : ℝ) := by ring
    _ = ((1 - s) / (lam - s)) * ((D : ℝ) / (d : ℝ)) := by ring

end Certificate

end

noncomputable section

open scoped BigOperators Matrix

namespace Boolean

variable {n : ℕ}

def sign (b : Bool) : ℝ := if b then -1 else 1

@[simp] theorem sign_mul_self (b : Bool) : sign b * sign b = 1 := by
  cases b <;> simp [sign]

def character (x : BinaryWord n) (S : Finset (Fin n)) : ℝ :=
  ∏ a ∈ S, sign (x a)

@[simp] theorem character_mul_self
    (x : BinaryWord n) (S : Finset (Fin n)) :
    character x S * character x S = 1 := by
  classical
  unfold character
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro a _
  exact sign_mul_self (x a)

def twist (x : BinaryWord n) (f : Function n) (S : Finset (Fin n)) : ℝ :=
  character x S * f S

theorem twist_smul (x : BinaryWord n) (c : ℝ) (f : Function n) :
    twist x (c • f) = c • twist x f := by
  funext S
  simp [twist, mul_left_comm]

theorem dot_twist (x : BinaryWord n) (f g : Function n) :
    dot (twist x f) (twist x g) = dot f g := by
  classical
  unfold dot
  apply Finset.sum_congr rfl
  intro S _
  unfold twist
  calc
    (character x S * f S) * (character x S * g S) =
        (character x S * character x S) * (f S * g S) := by ring
    _ = f S * g S := by rw [character_mul_self, one_mul]

theorem IsLevel.twist {k : ℕ} {f : Function n}
    (hf : IsLevel k f) (x : BinaryWord n) :
    IsLevel k (twist x f) := by
  intro S hS
  change character x S * f S = 0
  rw [hf S hS, mul_zero]

abbrev CoordinateFunction (n : ℕ) := Fin n → Function n

def coordinateDot (f g : CoordinateFunction n) : ℝ :=
  ∑ a : Fin n, dot (f a) (g a)

def deleteChannel (i : ℕ) (f : Function n) : CoordinateFunction n :=
  fun a => (Real.sqrt (i : ℝ))⁻¹ • lowerAt a f

def addChannel (i : ℕ) (f : Function n) : CoordinateFunction n :=
  fun a => (Real.sqrt ((n : ℝ) - (i : ℝ)))⁻¹ • raiseAt a f

theorem sum_not_mem_indicator (S : Finset (Fin n)) (z : ℝ) :
    (∑ a : Fin n, if a ∈ S then 0 else z) =
      ((n : ℝ) - (S.card : ℝ)) * z := by
  classical
  have hterm (a : Fin n) :
      (if a ∈ S then (0 : ℝ) else z) =
        z - (if a ∈ S then z else 0) := by
    by_cases ha : a ∈ S <;> simp [ha]
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [sum_mem_indicator]
  simp
  ring

theorem sum_dot_lowerAt (f g : Function n) :
    (∑ a : Fin n, dot (lowerAt a f) (lowerAt a g)) =
      ∑ S : Finset (Fin n), (S.card : ℝ) * f S * g S := by
  classical
  calc
    (∑ a : Fin n, dot (lowerAt a f) (lowerAt a g)) =
        ∑ a : Fin n, dot (raiseAt a (lowerAt a f)) g := by
      apply Finset.sum_congr rfl
      intro a _
      exact (dot_raiseAt_eq_lowerAt a (lowerAt a f) g).symm
    _ = ∑ a : Fin n, ∑ S : Finset (Fin n),
          (if a ∈ S then f S else 0) * g S := by
      apply Finset.sum_congr rfl
      intro a _
      unfold dot
      apply Finset.sum_congr rfl
      intro S _
      rw [raiseAt_lowerAt_self]
    _ = ∑ S : Finset (Fin n), ∑ a : Fin n,
          (if a ∈ S then f S else 0) * g S := by
      exact Finset.sum_comm
    _ = ∑ S : Finset (Fin n), (S.card : ℝ) * f S * g S := by
      apply Finset.sum_congr rfl
      intro S _
      rw [← Finset.sum_mul, sum_mem_indicator]

theorem sum_dot_raiseAt (f g : Function n) :
    (∑ a : Fin n, dot (raiseAt a f) (raiseAt a g)) =
      ∑ S : Finset (Fin n),
        ((n : ℝ) - (S.card : ℝ)) * f S * g S := by
  classical
  calc
    (∑ a : Fin n, dot (raiseAt a f) (raiseAt a g)) =
        ∑ a : Fin n, dot f (lowerAt a (raiseAt a g)) := by
      apply Finset.sum_congr rfl
      intro a _
      exact dot_raiseAt_eq_lowerAt a f (raiseAt a g)
    _ = ∑ a : Fin n, ∑ S : Finset (Fin n),
          f S * (if a ∈ S then 0 else g S) := by
      apply Finset.sum_congr rfl
      intro a _
      unfold dot
      apply Finset.sum_congr rfl
      intro S _
      rw [lowerAt_raiseAt_self]
    _ = ∑ S : Finset (Fin n), ∑ a : Fin n,
          f S * (if a ∈ S then 0 else g S) := by
      exact Finset.sum_comm
    _ = ∑ S : Finset (Fin n),
          ((n : ℝ) - (S.card : ℝ)) * f S * g S := by
      apply Finset.sum_congr rfl
      intro S _
      rw [← Finset.mul_sum, sum_not_mem_indicator]
      ring

theorem sum_dot_lowerAt_of_level {i : ℕ} (f g : Function n)
    (hf : IsLevel i f) :
    (∑ a : Fin n, dot (lowerAt a f) (lowerAt a g)) =
      (i : ℝ) * dot f g := by
  classical
  rw [sum_dot_lowerAt]
  calc
    (∑ S : Finset (Fin n), (S.card : ℝ) * f S * g S) =
        ∑ S : Finset (Fin n), (i : ℝ) * f S * g S := by
      apply Finset.sum_congr rfl
      intro S _
      by_cases hS : S.card = i
      · simp [hS]
      · simp [hf S hS]
    _ = (i : ℝ) * dot f g := by
      simp only [dot, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      ring

theorem sum_dot_raiseAt_of_level {i : ℕ} (f g : Function n)
    (hf : IsLevel i f) :
    (∑ a : Fin n, dot (raiseAt a f) (raiseAt a g)) =
      ((n : ℝ) - (i : ℝ)) * dot f g := by
  classical
  rw [sum_dot_raiseAt]
  calc
    (∑ S : Finset (Fin n),
          ((n : ℝ) - (S.card : ℝ)) * f S * g S) =
        ∑ S : Finset (Fin n),
          ((n : ℝ) - (i : ℝ)) * f S * g S := by
      apply Finset.sum_congr rfl
      intro S _
      by_cases hS : S.card = i
      · simp [hS]
      · simp [hf S hS]
    _ = ((n : ℝ) - (i : ℝ)) * dot f g := by
      simp only [dot, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      ring

theorem dot_smul_left (f g : Function n) (c : ℝ) :
    dot (c • f) g = c * dot f g := by
  rw [dot_comm, dot_smul_right, dot_comm]

theorem dot_add_right (f g h : Function n) :
    dot f (g + h) = dot f g + dot f h := by
  classical
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem normSq_raise_of_level {i : ℕ}
    (f : Function n) (hf : IsLevel i f) :
    normSq (raise f) = normSq (lower f) +
      ((n : ℝ) - 2 * (i : ℝ)) * normSq f := by
  have hcomm :
      lower (raise f) =
        raise (lower f) + ((n : ℝ) - 2 * (i : ℝ)) • f := by
    funext S
    have h :=
      sub_eq_iff_eq_add.mp
        (lower_raise_sub_raise_lower_of_level f hf S)
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_comm] using h
  calc
    normSq (raise f) = dot (raise f) (raise f) := rfl
    _ = dot f (lower (raise f)) := dot_raise_eq_lower f (raise f)
    _ = dot f
          (raise (lower f) + ((n : ℝ) - 2 * (i : ℝ)) • f) := by
      rw [hcomm]
    _ = dot f (raise (lower f)) +
          dot f (((n : ℝ) - 2 * (i : ℝ)) • f) :=
      dot_add_right f (raise (lower f))
        (((n : ℝ) - 2 * (i : ℝ)) • f)
    _ = normSq (lower f) +
          ((n : ℝ) - 2 * (i : ℝ)) * normSq f := by
      rw [dot_smul_right, dot_comm f (raise (lower f)),
        dot_raise_eq_lower]
      rfl

theorem raise_eq_zero_iff_of_level {i : ℕ}
    (hi : 2 * i < n) (f : Function n) (hf : IsLevel i f) :
    raise f = 0 ↔ f = 0 := by
  constructor
  · intro hraise
    have hzero : normSq (raise f) = 0 := by
      rw [hraise]
      simp [normSq, dot]
    have hidentity := normSq_raise_of_level f hf
    rw [hzero] at hidentity
    have hi' : (2 : ℝ) * (i : ℝ) < (n : ℝ) := by
      exact_mod_cast hi
    have hpos : 0 < (n : ℝ) - 2 * (i : ℝ) := by linarith
    have hnonneg := normSq_nonneg (lower f)
    have hfn := normSq_nonneg f
    have hnorm : normSq f = 0 := by nlinarith
    exact (normSq_eq_zero_iff f).mp hnorm
  · intro hfzero
    subst f
    change raiseLinear n (0 : Function n) = 0
    exact map_zero (raiseLinear n)

abbrev LayerFunction (n k : ℕ) := Level n k → ℝ

def layerExtend {n k : ℕ} (f : LayerFunction n k) : Function n :=
  fun S => if h : S.card = k then f ⟨S, h⟩ else 0

def layerRestrict (k : ℕ) (f : Function n) : LayerFunction n k :=
  fun S => f S.val

theorem isLevel_layerExtend {k : ℕ} (f : LayerFunction n k) :
    IsLevel k (layerExtend f) := by
  intro S hS
  simp [layerExtend, hS]

@[simp] theorem layerRestrict_layerExtend {k : ℕ}
    (f : LayerFunction n k) :
    layerRestrict k (layerExtend f) = f := by
  funext S
  simp [layerRestrict, layerExtend, S.property]

theorem layerExtend_layerRestrict_of_level {k : ℕ}
    (f : Function n) (hf : IsLevel k f) :
    layerExtend (layerRestrict k f) = f := by
  funext S
  by_cases hS : S.card = k
  · simp [layerExtend, layerRestrict, hS]
  · simp [layerExtend, hS, hf S hS]

theorem layerExtend_injective {k : ℕ} :
    Function.Injective (layerExtend (n := n) (k := k)) := by
  intro f g h
  have := congrArg (layerRestrict k) h
  simpa using this

def layerExtendLinear (n k : ℕ) :
    LayerFunction n k →ₗ[ℝ] Function n where
  toFun := layerExtend
  map_add' := by
    intro f g
    funext S
    by_cases hS : S.card = k <;>
      simp [layerExtend, hS, Pi.add_apply]
  map_smul' := by
    intro c f
    funext S
    by_cases hS : S.card = k <;>
      simp [layerExtend, hS, Pi.smul_apply, smul_eq_mul]

def layerRestrictLinear (n k : ℕ) :
    Function n →ₗ[ℝ] LayerFunction n k where
  toFun := layerRestrict k
  map_add' := by
    intro f g
    rfl
  map_smul' := by
    intro c f
    rfl

def layerUp (n k : ℕ) :
    LayerFunction n k →ₗ[ℝ] LayerFunction n (k + 1) :=
  (layerRestrictLinear n (k + 1)).comp
    ((raiseLinear n).comp (layerExtendLinear n k))

def layerDown (n k : ℕ) :
    LayerFunction n (k + 1) →ₗ[ℝ] LayerFunction n k :=
  (layerRestrictLinear n k).comp
    ((lowerLinear n).comp (layerExtendLinear n (k + 1)))

@[simp] theorem layerUp_apply {k : ℕ} (f : LayerFunction n k) :
    layerUp n k f = layerRestrict (k + 1) (raise (layerExtend f)) := rfl

@[simp] theorem layerDown_apply {k : ℕ}
    (f : LayerFunction n (k + 1)) :
    layerDown n k f = layerRestrict k (lower (layerExtend f)) := rfl

theorem layerUp_injective {k : ℕ} (hk : 2 * k < n) :
    Function.Injective (layerUp n k) := by
  intro f g hfg
  have hflevel : IsLevel (k + 1) (raise (layerExtend f)) :=
    (isLevel_layerExtend f).raise
  have hglevel : IsLevel (k + 1) (raise (layerExtend g)) :=
    (isLevel_layerExtend g).raise
  have hrestrict :
      layerRestrict (k + 1) (raise (layerExtend f)) =
        layerRestrict (k + 1) (raise (layerExtend g)) := by
    simpa only [layerUp_apply] using hfg
  have hfull : raise (layerExtend f) = raise (layerExtend g) := by
    calc
      raise (layerExtend f) =
          layerExtend (layerRestrict (k + 1) (raise (layerExtend f))) :=
        (layerExtend_layerRestrict_of_level _ hflevel).symm
      _ = layerExtend
          (layerRestrict (k + 1) (raise (layerExtend g))) := by
        rw [hrestrict]
      _ = raise (layerExtend g) :=
        layerExtend_layerRestrict_of_level _ hglevel
  have hdifflevel : IsLevel k (layerExtend f - layerExtend g) := by
    intro S hS
    simp [Pi.sub_apply, layerExtend, hS]
  have hraisezero : raise (layerExtend f - layerExtend g) = 0 := by
    change raiseLinear n (layerExtend f - layerExtend g) = 0
    rw [map_sub, raiseLinear_apply, raiseLinear_apply, hfull, sub_self]
  have hdiffzero : layerExtend f - layerExtend g = 0 :=
    (raise_eq_zero_iff_of_level hk _ hdifflevel).mp hraisezero
  apply layerExtend_injective
  exact sub_eq_zero.mp hdiffzero

def layerDot {n k : ℕ} (f g : LayerFunction n k) : ℝ :=
  ∑ S : Level n k, f S * g S

theorem dot_layerExtend {k : ℕ} (f g : LayerFunction n k) :
    dot (layerExtend f) (layerExtend g) = layerDot f g := by
  classical
  unfold dot layerDot
  refine Finset.sum_congr_set
    {S : Finset (Fin n) | S.card = k}
    (fun S => layerExtend f S * layerExtend g S)
    (fun S : Level n k => f S * g S) ?_ ?_
  · intro S hS
    change S.card = k at hS
    simp [layerExtend, hS]
  · intro S hS
    change S.card ≠ k at hS
    simp [layerExtend, hS]

theorem layerUp_layerDown_adjoint {k : ℕ}
    (f : LayerFunction n k) (g : LayerFunction n (k + 1)) :
    layerDot (layerUp n k f) g = layerDot f (layerDown n k g) := by
  rw [← dot_layerExtend, ← dot_layerExtend]
  have hup :
      layerExtend (layerUp n k f) = raise (layerExtend f) := by
    rw [layerUp_apply]
    exact layerExtend_layerRestrict_of_level _
      (isLevel_layerExtend f).raise
  have hdown :
      layerExtend (layerDown n k g) = lower (layerExtend g) := by
    rw [layerDown_apply]
    exact layerExtend_layerRestrict_of_level _
      (isLevel_layerExtend g).lower
  rw [hup, hdown, dot_raise_eq_lower]

theorem layerUp_toMatrix_transpose (n k : ℕ) :
    LinearMap.toMatrix' (layerUp n k) =
      (LinearMap.toMatrix' (layerDown n k))ᵀ := by
  classical
  ext T S
  change
    layerUp n k (Pi.single S 1) T =
      layerDown n k (Pi.single T 1) S
  have hadjoint := layerUp_layerDown_adjoint
    (n := n) (k := k) (Pi.single S 1) (Pi.single T 1)
  simpa [layerDot, Pi.single_apply] using hadjoint

theorem layerUp_matrix_rank {k : ℕ} (hk : 2 * k < n) :
    (LinearMap.toMatrix' (layerUp n k)).rank = n.choose k := by
  classical
  have hker : LinearMap.ker (layerUp n k) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (layerUp_injective hk)
  have hrange := (layerUp n k).finrank_range_add_finrank_ker
  rw [hker, finrank_bot, add_zero,
    Module.finrank_fintype_fun_eq_card, card_level] at hrange
  have hlin :
      (LinearMap.toMatrix' (layerUp n k)).mulVecLin =
        layerUp n k := by
    simpa only [Matrix.toLin'_apply'] using
      Matrix.toLin'_toMatrix' (layerUp n k)
  change
    Module.finrank ℝ
      (LinearMap.range
        (LinearMap.toMatrix' (layerUp n k)).mulVecLin) =
      n.choose k
  rw [hlin]
  exact hrange

theorem layerDown_matrix_rank {k : ℕ} (hk : 2 * k < n) :
    (LinearMap.toMatrix' (layerDown n k)).rank = n.choose k := by
  classical
  calc
    (LinearMap.toMatrix' (layerDown n k)).rank =
        ((LinearMap.toMatrix' (layerDown n k))ᵀ).rank :=
      (Matrix.rank_transpose _).symm
    _ = (LinearMap.toMatrix' (layerUp n k)).rank := by
      rw [← layerUp_toMatrix_transpose n k]
    _ = n.choose k := layerUp_matrix_rank hk

theorem layerDown_surjective {k : ℕ} (hk : 2 * k < n) :
    Function.Surjective (layerDown n k) := by
  classical
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, card_level]
  have hlin :
      (LinearMap.toMatrix' (layerDown n k)).mulVecLin =
        layerDown n k := by
    simpa only [Matrix.toLin'_apply'] using
      Matrix.toLin'_toMatrix' (layerDown n k)
  calc
    Module.finrank ℝ (LinearMap.range (layerDown n k)) =
        (LinearMap.toMatrix' (layerDown n k)).rank := by
      change
        Module.finrank ℝ (LinearMap.range (layerDown n k)) =
          Module.finrank ℝ
            (LinearMap.range
              (LinearMap.toMatrix' (layerDown n k)).mulVecLin)
      rw [hlin]
    _ = n.choose k := layerDown_matrix_rank hk

theorem finrank_ker_layerDown {k : ℕ} (hk : 2 * k < n) :
    Module.finrank ℝ (LinearMap.ker (layerDown n k)) =
      n.choose (k + 1) - n.choose k := by
  have hrange : LinearMap.range (layerDown n k) = ⊤ :=
    LinearMap.range_eq_top.mpr (layerDown_surjective hk)
  have hcod : Module.finrank ℝ (LayerFunction n k) = n.choose k := by
    change Module.finrank ℝ (Level n k → ℝ) = n.choose k
    rw [Module.finrank_fintype_fun_eq_card, card_level]
  have hdomain :
      Module.finrank ℝ (LayerFunction n (k + 1)) =
        n.choose (k + 1) := by
    change
      Module.finrank ℝ (Level n (k + 1) → ℝ) = n.choose (k + 1)
    rw [Module.finrank_fintype_fun_eq_card, card_level]
  have hrank := (layerDown n k).finrank_range_add_finrank_ker
  rw [hrange, finrank_top, hcod, hdomain] at hrank
  exact Nat.eq_sub_of_add_eq' hrank

def harmonicLayer (n : ℕ) :
    (k : ℕ) → Submodule ℝ (LayerFunction n k)
  | 0 => ⊤
  | k + 1 => LinearMap.ker (layerDown n k)

theorem harmonicLayer_finrank (n k : ℕ) (hk : 2 * k ≤ n) :
    Module.finrank ℝ (harmonicLayer n k) =
      MetricCodes.hammingFibreDimension n k := by
  cases k with
  | zero =>
      change Module.finrank ℝ (⊤ : Submodule ℝ (LayerFunction n 0)) =
        MetricCodes.hammingFibreDimension n 0
      rw [finrank_top,
        Module.finrank_fintype_fun_eq_card, card_level]
      simp [MetricCodes.hammingFibreDimension, MetricCodes.booleanHarmonicDimension]
  | succ k =>
      have hbelow : 2 * k < n := by omega
      change
        Module.finrank ℝ (LinearMap.ker (layerDown n k)) =
          n.choose (k + 1) - n.choose k
      exact finrank_ker_layerDown (n := n) (k := k) hbelow

theorem deleteChannel_isometry {i : ℕ} (hi : 0 < i)
    (f g : Function n) (hf : IsLevel i f) :
    coordinateDot (deleteChannel i f) (deleteChannel i g) = dot f g := by
  classical
  have hi' : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  have hs : Real.sqrt (i : ℝ) ≠ 0 := (Real.sqrt_pos.2 hi').ne'
  have hsqr : Real.sqrt (i : ℝ) * Real.sqrt (i : ℝ) = (i : ℝ) :=
    Real.mul_self_sqrt hi'.le
  have hscalar :
      (Real.sqrt (i : ℝ))⁻¹ * (Real.sqrt (i : ℝ))⁻¹ * (i : ℝ) = 1 := by
    calc
      (Real.sqrt (i : ℝ))⁻¹ * (Real.sqrt (i : ℝ))⁻¹ * (i : ℝ) =
          (Real.sqrt (i : ℝ))⁻¹ * (Real.sqrt (i : ℝ))⁻¹ *
            (Real.sqrt (i : ℝ) * Real.sqrt (i : ℝ)) := by rw [hsqr]
      _ = 1 := by field_simp [hs]
  calc
    coordinateDot (deleteChannel i f) (deleteChannel i g) =
        ((Real.sqrt (i : ℝ))⁻¹ * (Real.sqrt (i : ℝ))⁻¹) *
          (∑ a : Fin n, dot (lowerAt a f) (lowerAt a g)) := by
      simp only [coordinateDot, deleteChannel, dot_smul_left,
        dot_smul_right, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = ((Real.sqrt (i : ℝ))⁻¹ * (Real.sqrt (i : ℝ))⁻¹) *
          ((i : ℝ) * dot f g) := by rw [sum_dot_lowerAt_of_level f g hf]
    _ = ((Real.sqrt (i : ℝ))⁻¹ * (Real.sqrt (i : ℝ))⁻¹ *
          (i : ℝ)) * dot f g := by ring
    _ = dot f g := by rw [hscalar, one_mul]

theorem addChannel_isometry {i : ℕ} (hi : i < n)
    (f g : Function n) (hf : IsLevel i f) :
    coordinateDot (addChannel i f) (addChannel i g) = dot f g := by
  classical
  have hi' : (i : ℝ) < (n : ℝ) := by exact_mod_cast hi
  have hpos : 0 < (n : ℝ) - (i : ℝ) := sub_pos.mpr hi'
  have hs : Real.sqrt ((n : ℝ) - (i : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.2 hpos).ne'
  have hsqr :
      Real.sqrt ((n : ℝ) - (i : ℝ)) *
          Real.sqrt ((n : ℝ) - (i : ℝ)) = (n : ℝ) - (i : ℝ) :=
    Real.mul_self_sqrt hpos.le
  have hscalar :
      (Real.sqrt ((n : ℝ) - (i : ℝ)))⁻¹ *
          (Real.sqrt ((n : ℝ) - (i : ℝ)))⁻¹ *
            ((n : ℝ) - (i : ℝ)) = 1 := by
    calc
      (Real.sqrt ((n : ℝ) - (i : ℝ)))⁻¹ *
          (Real.sqrt ((n : ℝ) - (i : ℝ)))⁻¹ *
            ((n : ℝ) - (i : ℝ)) =
        (Real.sqrt ((n : ℝ) - (i : ℝ)))⁻¹ *
          (Real.sqrt ((n : ℝ) - (i : ℝ)))⁻¹ *
            (Real.sqrt ((n : ℝ) - (i : ℝ)) *
              Real.sqrt ((n : ℝ) - (i : ℝ))) := by rw [hsqr]
      _ = 1 := by field_simp [hs]
  calc
    coordinateDot (addChannel i f) (addChannel i g) =
        ((Real.sqrt ((n : ℝ) - (i : ℝ)))⁻¹ *
          (Real.sqrt ((n : ℝ) - (i : ℝ)))⁻¹) *
            (∑ a : Fin n, dot (raiseAt a f) (raiseAt a g)) := by
      simp only [coordinateDot, addChannel, dot_smul_left,
        dot_smul_right, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = ((Real.sqrt ((n : ℝ) - (i : ℝ)))⁻¹ *
          (Real.sqrt ((n : ℝ) - (i : ℝ)))⁻¹) *
            (((n : ℝ) - (i : ℝ)) * dot f g) := by
      rw [sum_dot_raiseAt_of_level f g hf]
    _ = ((Real.sqrt ((n : ℝ) - (i : ℝ)))⁻¹ *
          (Real.sqrt ((n : ℝ) - (i : ℝ)))⁻¹ *
            ((n : ℝ) - (i : ℝ))) * dot f g := by ring
    _ = dot f g := by rw [hscalar, one_mul]

theorem dot_lowerAt_raiseAt (a : Fin n) (f g : Function n) :
    dot (lowerAt a f) (raiseAt a g) = 0 := by
  classical
  unfold dot
  apply Finset.sum_eq_zero
  intro S _
  by_cases ha : a ∈ S <;> simp [lowerAt, raiseAt, ha]

theorem deleteChannel_orthogonal_addChannel (i j : ℕ)
    (f g : Function n) :
    coordinateDot (deleteChannel i f) (addChannel j g) = 0 := by
  classical
  unfold coordinateDot deleteChannel addChannel
  apply Finset.sum_eq_zero
  intro a _
  rw [dot_smul_left, dot_smul_right, dot_lowerAt_raiseAt]
  simp

def harmonicNormFactor (n k r : ℕ) : ℝ :=
  ∏ j ∈ Finset.range r, harmonicCoefficient n k (j + 1)

@[simp] theorem harmonicNormFactor_zero (n k : ℕ) :
    harmonicNormFactor n k 0 = 1 := by
  simp [harmonicNormFactor]

theorem harmonicCoefficient_pos {n k r : ℕ}
    (hr : 0 < r) (hbound : 2 * k + r ≤ n) :
    0 < harmonicCoefficient n k r := by
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hbound' :
      (2 : ℝ) * (k : ℝ) + (r : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hbound
  unfold harmonicCoefficient
  apply mul_pos hr'
  linarith

theorem harmonicNormFactor_pos {n k r : ℕ}
    (hbound : 2 * k + r ≤ n) :
    0 < harmonicNormFactor n k r := by
  unfold harmonicNormFactor
  apply Finset.prod_pos
  intro j hj
  have hj' : j < r := Finset.mem_range.mp hj
  apply harmonicCoefficient_pos (Nat.succ_pos j)
  exact (Nat.add_le_add_left (Nat.succ_le_of_lt hj') (2 * k)).trans hbound

theorem dot_raised_succ_of_harmonic {k : ℕ}
    (f g : Function n) (hg : IsHarmonic k g) (r : ℕ) :
    dot (raised f (r + 1)) (raised g (r + 1)) =
      harmonicCoefficient n k (r + 1) *
        dot (raised f r) (raised g r) := by
  calc
    dot (raised f (r + 1)) (raised g (r + 1)) =
        dot (raise (raised f r)) (raise (raised g r)) := rfl
    _ = dot (raised f r) (lower (raise (raised g r))) :=
      dot_raise_eq_lower (raised f r) (raise (raised g r))
    _ = dot (raised f r) (lower (raised g (r + 1))) := rfl
    _ = dot (raised f r)
          (harmonicCoefficient n k (r + 1) • raised g r) := by
      rw [lower_raised_succ_of_harmonic g hg r]
    _ = harmonicCoefficient n k (r + 1) *
          dot (raised f r) (raised g r) := by
      rw [dot_smul_right]

theorem dot_raised_of_harmonic {k : ℕ}
    (f g : Function n) (hg : IsHarmonic k g) (r : ℕ) :
    dot (raised f r) (raised g r) =
      harmonicNormFactor n k r * dot f g := by
  induction r with
  | zero => simp [raised, harmonicNormFactor]
  | succ r ih =>
      rw [dot_raised_succ_of_harmonic f g hg r, ih]
      simp only [harmonicNormFactor, Finset.prod_range_succ]
      ring

def harmonicEmbedding (k r : ℕ) (f : Function n) : Function n :=
  (Real.sqrt (harmonicNormFactor n k r))⁻¹ • raised f r

def wordHarmonicEmbedding (x : BinaryWord n) (k r : ℕ)
    (f : Function n) : Function n :=
  twist x (harmonicEmbedding k r f)

theorem harmonicEmbedding_isometry {k : ℕ}
    (f g : Function n) (hg : IsHarmonic k g) (r : ℕ)
    (hbound : 2 * k + r ≤ n) :
    dot (harmonicEmbedding k r f) (harmonicEmbedding k r g) =
      dot f g := by
  have hpos : 0 < harmonicNormFactor n k r :=
    harmonicNormFactor_pos hbound
  have hs : Real.sqrt (harmonicNormFactor n k r) ≠ 0 :=
    (Real.sqrt_pos.2 hpos).ne'
  have hsqr :
      Real.sqrt (harmonicNormFactor n k r) *
          Real.sqrt (harmonicNormFactor n k r) =
        harmonicNormFactor n k r :=
    Real.mul_self_sqrt hpos.le
  have hscalar :
      (Real.sqrt (harmonicNormFactor n k r))⁻¹ *
          (Real.sqrt (harmonicNormFactor n k r))⁻¹ *
            harmonicNormFactor n k r = 1 := by
    calc
      (Real.sqrt (harmonicNormFactor n k r))⁻¹ *
          (Real.sqrt (harmonicNormFactor n k r))⁻¹ *
            harmonicNormFactor n k r =
        (Real.sqrt (harmonicNormFactor n k r))⁻¹ *
          (Real.sqrt (harmonicNormFactor n k r))⁻¹ *
            (Real.sqrt (harmonicNormFactor n k r) *
              Real.sqrt (harmonicNormFactor n k r)) := by rw [hsqr]
      _ = 1 := by field_simp [hs]
  calc
    dot (harmonicEmbedding k r f) (harmonicEmbedding k r g) =
        ((Real.sqrt (harmonicNormFactor n k r))⁻¹ *
          (Real.sqrt (harmonicNormFactor n k r))⁻¹) *
            dot (raised f r) (raised g r) := by
      simp only [harmonicEmbedding, dot_smul_left, dot_smul_right]
      ring
    _ = ((Real.sqrt (harmonicNormFactor n k r))⁻¹ *
          (Real.sqrt (harmonicNormFactor n k r))⁻¹) *
            (harmonicNormFactor n k r * dot f g) := by
      rw [dot_raised_of_harmonic f g hg r]
    _ = ((Real.sqrt (harmonicNormFactor n k r))⁻¹ *
          (Real.sqrt (harmonicNormFactor n k r))⁻¹ *
            harmonicNormFactor n k r) * dot f g := by ring
    _ = dot f g := by rw [hscalar, one_mul]

theorem wordHarmonicEmbedding_isometry {k : ℕ}
    (x : BinaryWord n) (f g : Function n)
    (hg : IsHarmonic k g) (r : ℕ) (hbound : 2 * k + r ≤ n) :
    dot (wordHarmonicEmbedding x k r f)
        (wordHarmonicEmbedding x k r g) = dot f g := by
  unfold wordHarmonicEmbedding
  rw [dot_twist]
  exact harmonicEmbedding_isometry f g hg r hbound

theorem IsLevel.harmonicEmbedding {k : ℕ} {f : Function n}
    (hf : IsLevel k f) (r : ℕ) :
    IsLevel (k + r) (harmonicEmbedding k r f) := by
  intro S hS
  change
    (Real.sqrt (harmonicNormFactor n k r))⁻¹ *
      MetricCodes.Boolean.raised f r S = 0
  rw [(MetricCodes.Boolean.IsLevel.raised hf r) S hS, mul_zero]

theorem IsLevel.wordHarmonicEmbedding {k : ℕ} {f : Function n}
    (hf : IsLevel k f) (x : BinaryWord n) (r : ℕ) :
    IsLevel (k + r) (wordHarmonicEmbedding x k r f) := by
  exact (hf.harmonicEmbedding r).twist x

theorem mem_harmonicLayer_iff {k : ℕ} (f : LayerFunction n k) :
    f ∈ harmonicLayer n k ↔ IsHarmonic k (layerExtend f) := by
  classical
  cases k with
  | zero =>
      constructor
      · intro _
        refine ⟨isLevel_layerExtend f, ?_⟩
        intro S
        unfold lower
        apply Finset.sum_eq_zero
        intro a _
        by_cases ha : a ∈ S
        · simp [lowerAt, ha]
        · have hcard : (insert a S).card ≠ 0 :=
            Finset.card_ne_zero_of_mem (Finset.mem_insert_self a S)
          simp [lowerAt, ha, layerExtend]
      · intro _
        exact Submodule.mem_top
  | succ k =>
      constructor
      · intro hf
        change f ∈ LinearMap.ker (layerDown n k) at hf
        have hdown : layerDown n k f = 0 := LinearMap.mem_ker.mp hf
        refine ⟨isLevel_layerExtend f, ?_⟩
        have hrestrict :
            layerRestrict k (lower (layerExtend f)) = 0 := by
          simpa only [layerDown_apply] using hdown
        have hlower : lower (layerExtend f) = 0 := by
          calc
            lower (layerExtend f) =
                layerExtend (layerRestrict k (lower (layerExtend f))) :=
              (layerExtend_layerRestrict_of_level _
                (isLevel_layerExtend f).lower).symm
            _ = layerExtend (0 : LayerFunction n k) := by rw [hrestrict]
            _ = 0 := by
              change layerExtendLinear n k (0 : LayerFunction n k) = 0
              exact map_zero (layerExtendLinear n k)
        exact fun S => congrFun hlower S
      · intro hf
        change f ∈ LinearMap.ker (layerDown n k)
        apply LinearMap.mem_ker.mpr
        rw [layerDown_apply]
        have hlower : lower (layerExtend f) = 0 := funext hf.2
        rw [hlower]
        change layerRestrictLinear n k (0 : Function n) = 0
        exact map_zero (layerRestrictLinear n k)

abbrev EuclideanLayer (n k : ℕ) := EuclideanSpace ℝ (Level n k)

def harmonicEuclideanLayer (n k : ℕ) :
    Submodule ℝ (EuclideanLayer n k) :=
  (harmonicLayer n k).map
    (WithLp.linearEquiv 2 ℝ (LayerFunction n k)).symm.toLinearMap

theorem harmonicEuclideanLayer_finrank
    (n k : ℕ) (hk : 2 * k ≤ n) :
    Module.finrank ℝ (harmonicEuclideanLayer n k) =
      MetricCodes.hammingFibreDimension n k := by
  calc
    Module.finrank ℝ (harmonicEuclideanLayer n k) =
        Module.finrank ℝ (harmonicLayer n k) := by
      change
        Module.finrank ℝ
            ((harmonicLayer n k).map
              (WithLp.linearEquiv 2 ℝ (LayerFunction n k)).symm.toLinearMap) =
          Module.finrank ℝ (harmonicLayer n k)
      exact
        (WithLp.linearEquiv 2 ℝ (LayerFunction n k)).symm.finrank_map_eq
          (harmonicLayer n k)
    _ = MetricCodes.hammingFibreDimension n k := harmonicLayer_finrank n k hk

def harmonicOrthonormalBasis
    (n k : ℕ) (hk : 2 * k ≤ n) :
    OrthonormalBasis (Fin (MetricCodes.hammingFibreDimension n k)) ℝ
      (harmonicEuclideanLayer n k) :=
  (stdOrthonormalBasis ℝ (harmonicEuclideanLayer n k)).reindex
    (finCongr (harmonicEuclideanLayer_finrank n k hk))

def harmonicBasisFunction
    (n k : ℕ) (hk : 2 * k ≤ n)
    (p : Fin (MetricCodes.hammingFibreDimension n k)) : Function n :=
  layerExtend
    (WithLp.ofLp ((harmonicOrthonormalBasis n k hk p).val))

theorem harmonicBasisFunction_isHarmonic
    (n k : ℕ) (hk : 2 * k ≤ n)
    (p : Fin (MetricCodes.hammingFibreDimension n k)) :
    IsHarmonic k (harmonicBasisFunction n k hk p) := by
  let b := harmonicOrthonormalBasis n k hk p
  have hmem : b.val ∈ harmonicEuclideanLayer n k := b.property
  change
    b.val ∈
      (harmonicLayer n k).map
        (WithLp.linearEquiv 2 ℝ (LayerFunction n k)).symm.toLinearMap
    at hmem
  obtain ⟨g, hg, heq⟩ := (Submodule.mem_map).mp hmem
  have hcoef : WithLp.ofLp b.val = g := by
    have h := congrArg
      (fun z : EuclideanLayer n k => WithLp.ofLp z) heq.symm
    simpa using h
  change IsHarmonic k (layerExtend (WithLp.ofLp b.val))
  apply (mem_harmonicLayer_iff (WithLp.ofLp b.val)).mp
  rw [hcoef]
  exact hg

def hammingWindowDimension (n k L : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (L - k + 1), n.choose (k + j)

abbrev HammingWindowIndex (n k L : ℕ) :=
  Σ j : Fin (L - k + 1), Level n (k + j.val)

theorem hammingWindowIndex_card (n k L : ℕ) :
    Fintype.card (HammingWindowIndex n k L) =
      hammingWindowDimension n k L := by
  classical
  rw [Fintype.card_sigma]
  simp only [card_level]
  unfold hammingWindowDimension
  refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_range.mpr j.isLt
  · intro i _ j _ hij
    exact Fin.ext hij
  · intro j hj
    refine ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩
  · intro j _
    rfl

def hammingWindowIndexEquiv (n k L : ℕ) :
    HammingWindowIndex n k L ≃ Fin (hammingWindowDimension n k L) :=
  Fintype.equivOfCardEq (by
    simpa using hammingWindowIndex_card n k L)

def hammingRecurrenceWeight
    (n k L : ℕ) (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (j : Fin (L - k + 1)) : ℝ :=
  Real.sqrt (n.choose (k + j.val) : ℝ) * v j

def hammingRecurrenceNormalization
    (n k L : ℕ) (v : EuclideanSpace ℝ (Fin (L - k + 1))) : ℝ :=
  ∑ j : Fin (L - k + 1), hammingRecurrenceWeight n k L v j

def hammingFibreAmplitude
    (n k L : ℕ) (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (j : Fin (L - k + 1)) : ℝ :=
  Real.sqrt
    (hammingRecurrenceWeight n k L v j /
      hammingRecurrenceNormalization n k L v)

theorem hammingRecurrenceWeight_nonneg
    (n k L : ℕ) (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (hv : ∀ j : Fin (L - k + 1), 0 ≤ v j)
    (j : Fin (L - k + 1)) :
    0 ≤ hammingRecurrenceWeight n k L v j := by
  exact mul_nonneg (Real.sqrt_nonneg _) (hv j)

theorem hammingRecurrenceNormalization_pos
    {n k L : ℕ} (hkL : k ≤ L) (hLn : L + k ≤ n)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (hunit : ‖v‖ = 1)
    (hv : ∀ j : Fin (L - k + 1), 0 ≤ v j) :
    0 < hammingRecurrenceNormalization n k L v := by
  classical
  have hvzero : v ≠ 0 := by
    intro hzero
    simp [hzero] at hunit
  obtain ⟨j, hj⟩ : ∃ j : Fin (L - k + 1), 0 < v j := by
    by_contra hnone
    simp only [not_exists, not_lt] at hnone
    apply hvzero
    apply PiLp.ext
    intro i
    change v i = 0
    exact le_antisymm (hnone i) (hv i)
  have hlevel : k + j.val ≤ n := by
    have hjbound := j.isLt
    omega
  have hdimension : 0 < (n.choose (k + j.val) : ℝ) := by
    exact_mod_cast Nat.choose_pos hlevel
  unfold hammingRecurrenceNormalization
  apply Finset.sum_pos'
  · intro i _
    exact hammingRecurrenceWeight_nonneg n k L v hv i
  · refine ⟨j, Finset.mem_univ j, ?_⟩
    exact mul_pos (Real.sqrt_pos.2 hdimension) hj

theorem hammingFibreAmplitude_sq
    {n k L : ℕ} (hkL : k ≤ L) (hLn : L + k ≤ n)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (hunit : ‖v‖ = 1)
    (hv : ∀ j : Fin (L - k + 1), 0 ≤ v j)
    (j : Fin (L - k + 1)) :
    hammingFibreAmplitude n k L v j ^ 2 =
      hammingRecurrenceWeight n k L v j /
        hammingRecurrenceNormalization n k L v := by
  unfold hammingFibreAmplitude
  apply Real.sq_sqrt
  exact div_nonneg
    (hammingRecurrenceWeight_nonneg n k L v hv j)
    (hammingRecurrenceNormalization_pos hkL hLn v hunit hv).le

theorem hammingFibreAmplitude_sq_sum
    {n k L : ℕ} (hkL : k ≤ L) (hLn : L + k ≤ n)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (hunit : ‖v‖ = 1)
    (hv : ∀ j : Fin (L - k + 1), 0 ≤ v j) :
    (∑ j : Fin (L - k + 1), hammingFibreAmplitude n k L v j ^ 2) =
      1 := by
  simp_rw [hammingFibreAmplitude_sq hkL hLn v hunit hv]
  rw [← Finset.sum_div]
  change
    hammingRecurrenceNormalization n k L v /
      hammingRecurrenceNormalization n k L v = 1
  exact div_self
    (hammingRecurrenceNormalization_pos hkL hLn v hunit hv).ne'

theorem harmonicBasisFunction_dot
    (n k : ℕ) (hk : 2 * k ≤ n)
    (p q : Fin (MetricCodes.hammingFibreDimension n k)) :
    dot (harmonicBasisFunction n k hk p)
        (harmonicBasisFunction n k hk q) =
      if p = q then 1 else 0 := by
  classical
  unfold harmonicBasisFunction
  rw [dot_layerExtend]
  have h := (harmonicOrthonormalBasis n k hk).inner_eq_ite p q
  simpa [layerDot, PiLp.inner_apply, Real.inner_apply, mul_comm] using h

theorem dot_eq_layerDot_of_level {i : ℕ}
    (f g : Function n) (hf : IsLevel i f) (hg : IsLevel i g) :
    dot f g = layerDot (layerRestrict i f) (layerRestrict i g) := by
  rw [← dot_layerExtend,
    layerExtend_layerRestrict_of_level f hf,
    layerExtend_layerRestrict_of_level g hg]

def hammingWindowFibreMatrix
    (n k L : ℕ) (hk : 2 * k ≤ n)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (x : BinaryWord n) :
    Matrix (HammingWindowIndex n k L)
      (Fin (MetricCodes.hammingFibreDimension n k)) ℝ :=
  fun T p =>
    hammingFibreAmplitude n k L v T.1 *
      wordHarmonicEmbedding x k T.1.val
        (harmonicBasisFunction n k hk p) T.2.val

theorem hammingWindowFibreMatrix_transpose_mul
    {n k L : ℕ} (hk : 2 * k ≤ n)
    (hkL : k ≤ L) (hLn : L + k ≤ n)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (hunit : ‖v‖ = 1)
    (hv : ∀ j : Fin (L - k + 1), 0 ≤ v j)
    (x : BinaryWord n) :
    (hammingWindowFibreMatrix n k L hk v x)ᵀ *
        hammingWindowFibreMatrix n k L hk v x = 1 := by
  classical
  ext p q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  change
    (∑ T : HammingWindowIndex n k L,
      hammingWindowFibreMatrix n k L hk v x T p *
        hammingWindowFibreMatrix n k L hk v x T q) =
      if p = q then 1 else 0
  calc
    (∑ T : HammingWindowIndex n k L,
      hammingWindowFibreMatrix n k L hk v x T p *
        hammingWindowFibreMatrix n k L hk v x T q) =
      ∑ j : Fin (L - k + 1),
        hammingFibreAmplitude n k L v j ^ 2 *
          dot
            (wordHarmonicEmbedding x k j.val
              (harmonicBasisFunction n k hk p))
            (wordHarmonicEmbedding x k j.val
              (harmonicBasisFunction n k hk q)) := by
        simp only [hammingWindowFibreMatrix]
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro j _
        change
          (∑ S : Level n (k + j.val),
            (hammingFibreAmplitude n k L v j *
              wordHarmonicEmbedding x k j.val
                (harmonicBasisFunction n k hk p) S.val) *
            (hammingFibreAmplitude n k L v j *
              wordHarmonicEmbedding x k j.val
                (harmonicBasisFunction n k hk q) S.val)) =
            hammingFibreAmplitude n k L v j ^ 2 *
              dot
                (wordHarmonicEmbedding x k j.val
                  (harmonicBasisFunction n k hk p))
                (wordHarmonicEmbedding x k j.val
                  (harmonicBasisFunction n k hk q))
        calc
          (∑ S : Level n (k + j.val),
            (hammingFibreAmplitude n k L v j *
              wordHarmonicEmbedding x k j.val
                (harmonicBasisFunction n k hk p) S.val) *
            (hammingFibreAmplitude n k L v j *
              wordHarmonicEmbedding x k j.val
                (harmonicBasisFunction n k hk q) S.val)) =
              hammingFibreAmplitude n k L v j ^ 2 *
                (∑ S : Level n (k + j.val),
                  wordHarmonicEmbedding x k j.val
                    (harmonicBasisFunction n k hk p) S.val *
                  wordHarmonicEmbedding x k j.val
                    (harmonicBasisFunction n k hk q) S.val) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro S _
                ring
          _ = hammingFibreAmplitude n k L v j ^ 2 *
              dot
                (wordHarmonicEmbedding x k j.val
                  (harmonicBasisFunction n k hk p))
                (wordHarmonicEmbedding x k j.val
                  (harmonicBasisFunction n k hk q)) := by
                congr 1
                exact
                  (dot_eq_layerDot_of_level
                    (wordHarmonicEmbedding x k j.val
                      (harmonicBasisFunction n k hk p))
                    (wordHarmonicEmbedding x k j.val
                      (harmonicBasisFunction n k hk q))
                    (MetricCodes.Boolean.IsLevel.wordHarmonicEmbedding
                      (harmonicBasisFunction_isHarmonic n k hk p).1
                      x j.val)
                    (MetricCodes.Boolean.IsLevel.wordHarmonicEmbedding
                      (harmonicBasisFunction_isHarmonic n k hk q).1
                      x j.val)).symm
    _ = ∑ j : Fin (L - k + 1),
          hammingFibreAmplitude n k L v j ^ 2 *
            (if p = q then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        have hjbound : 2 * k + j.val ≤ n := by
          have hj := j.isLt
          omega
        rw [wordHarmonicEmbedding_isometry x
          (harmonicBasisFunction n k hk p)
          (harmonicBasisFunction n k hk q)
          (harmonicBasisFunction_isHarmonic n k hk q)
          j.val hjbound, harmonicBasisFunction_dot]
    _ = (if p = q then 1 else 0) := by
        by_cases hpq : p = q
        · simp [hpq, hammingFibreAmplitude_sq_sum hkL hLn v hunit hv]
        · simp [hpq]

def hammingFibreMatrix
    (n k L : ℕ) (hk : 2 * k ≤ n)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (x : BinaryWord n) :
    Matrix (Fin (hammingWindowDimension n k L))
      (Fin (MetricCodes.hammingFibreDimension n k)) ℝ :=
  fun i p =>
    hammingWindowFibreMatrix n k L hk v x
      ((hammingWindowIndexEquiv n k L).symm i) p

theorem hammingFibreMatrix_transpose_mul
    {n k L : ℕ} (hk : 2 * k ≤ n)
    (hkL : k ≤ L) (hLn : L + k ≤ n)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (hunit : ‖v‖ = 1)
    (hv : ∀ j : Fin (L - k + 1), 0 ≤ v j)
    (x : BinaryWord n) :
    (hammingFibreMatrix n k L hk v x)ᵀ *
        hammingFibreMatrix n k L hk v x = 1 := by
  classical
  ext p q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  change
    (∑ i : Fin (hammingWindowDimension n k L),
      hammingWindowFibreMatrix n k L hk v x
        ((hammingWindowIndexEquiv n k L).symm i) p *
      hammingWindowFibreMatrix n k L hk v x
        ((hammingWindowIndexEquiv n k L).symm i) q) =
      if p = q then 1 else 0
  calc
    (∑ i : Fin (hammingWindowDimension n k L),
      hammingWindowFibreMatrix n k L hk v x
        ((hammingWindowIndexEquiv n k L).symm i) p *
      hammingWindowFibreMatrix n k L hk v x
        ((hammingWindowIndexEquiv n k L).symm i) q) =
      ∑ T : HammingWindowIndex n k L,
        hammingWindowFibreMatrix n k L hk v x T p *
          hammingWindowFibreMatrix n k L hk v x T q :=
        (hammingWindowIndexEquiv n k L).symm.sum_comp
          (fun T =>
            hammingWindowFibreMatrix n k L hk v x T p *
              hammingWindowFibreMatrix n k L hk v x T q)
    _ = (if p = q then 1 else 0) := by
        have h := congrArg
          (fun M : Matrix
              (Fin (MetricCodes.hammingFibreDimension n k))
              (Fin (MetricCodes.hammingFibreDimension n k)) ℝ => M p q)
          (hammingWindowFibreMatrix_transpose_mul
            hk hkL hLn v hunit hv x)
        simpa [Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.one_apply] using h

def hammingProjectionFamily
    {n k L : ℕ} (hk : 2 * k ≤ n)
    (hkL : k ≤ L) (hLn : L + k ≤ n)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (hunit : ‖v‖ = 1)
    (hv : ∀ j : Fin (L - k + 1), 0 ≤ v j) :
    MetricCodes.ProjectionFamily (BinaryWord n)
      (hammingWindowDimension n k L)
      (MetricCodes.hammingFibreDimension n k) where
  projection x :=
    hammingFibreMatrix n k L hk v x *
      (hammingFibreMatrix n k L hk v x)ᵀ
  symmetric x := by
    simp [Matrix.transpose_mul]
  idempotent x := by
    let A := hammingFibreMatrix n k L hk v x
    change (A * Aᵀ) * (A * Aᵀ) = A * Aᵀ
    calc
      (A * Aᵀ) * (A * Aᵀ) = A * ((Aᵀ * A) * Aᵀ) := by
        simp [Matrix.mul_assoc]
      _ = A * Aᵀ := by
        rw [hammingFibreMatrix_transpose_mul hk hkL hLn
          v hunit hv x, Matrix.one_mul]
  trace_eq x := by
    rw [Matrix.trace_mul_comm,
      hammingFibreMatrix_transpose_mul hk hkL hLn v hunit hv x]
    simp

theorem sign_mul_eq_difference_indicator (b c : Bool) :
    sign b * sign c =
      1 - 2 * (if b ≠ c then (1 : ℝ) else 0) := by
  cases b <;> cases c <;> norm_num [sign]

theorem sum_sign_mul_eq_hammingDist
    (x y : BinaryWord n) :
    (∑ a : Fin n, sign (x a) * sign (y a)) =
      (n : ℝ) - 2 * (MetricCodes.hammingDist x y : ℝ) := by
  classical
  calc
    (∑ a : Fin n, sign (x a) * sign (y a)) =
        ∑ a : Fin n,
          (1 - 2 * (if x a ≠ y a then (1 : ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro a _
      exact sign_mul_eq_difference_indicator (x a) (y a)
    _ = (n : ℝ) - 2 * (MetricCodes.hammingDist x y : ℝ) := by
      have hcount :
          (∑ a : Fin n,
            if x a ≠ y a then (1 : ℝ) else 0) =
              (MetricCodes.hammingDist x y : ℝ) := by
        simpa only [MetricCodes.hammingDist] using
          (Finset.sum_boole (R := ℝ)
            (fun a : Fin n => x a ≠ y a)
            (Finset.univ : Finset (Fin n)))
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hcount]
      simp

def hammingAxis (x : BinaryWord n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2
    (fun a : Fin n => (Real.sqrt (n : ℝ))⁻¹ * sign (x a))

theorem hammingAxis_inner {n : ℕ} (hn : 0 < n)
    (x y : BinaryWord n) :
    @inner ℝ (EuclideanSpace ℝ (Fin n)) _
      (hammingAxis x) (hammingAxis y) =
        MetricCodes.hammingCorrelation x y := by
  classical
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hs :
      Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt hn'.le
  have hsne : Real.sqrt (n : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr hn').ne'
  calc
    @inner ℝ (EuclideanSpace ℝ (Fin n)) _
        (hammingAxis x) (hammingAxis y) =
      ∑ a : Fin n,
        ((Real.sqrt (n : ℝ))⁻¹ * sign (x a)) *
          ((Real.sqrt (n : ℝ))⁻¹ * sign (y a)) := by
        rw [PiLp.inner_apply]
        apply Finset.sum_congr rfl
        intro a _
        simp [hammingAxis, mul_comm]
    _ = ((Real.sqrt (n : ℝ))⁻¹ *
          (Real.sqrt (n : ℝ))⁻¹) *
        (∑ a : Fin n, sign (x a) * sign (y a)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
    _ = ((Real.sqrt (n : ℝ))⁻¹ *
          (Real.sqrt (n : ℝ))⁻¹) *
        ((n : ℝ) - 2 * (MetricCodes.hammingDist x y : ℝ)) := by
        rw [sum_sign_mul_eq_hammingDist]
    _ = MetricCodes.hammingCorrelation x y := by
        unfold MetricCodes.hammingCorrelation
        field_simp [hsne, hn'.ne'] ; nlinarith [hs]

theorem character_insert
    (x : BinaryWord n) (a : Fin n) (S : Finset (Fin n))
    (ha : a ∉ S) :
    character x (insert a S) = sign (x a) * character x S := by
  classical
  simp [character, ha]

theorem character_erase
    (x : BinaryWord n) (a : Fin n) (S : Finset (Fin n))
    (ha : a ∈ S) :
    character x S = sign (x a) * character x (S.erase a) := by
  have h := character_insert x a (S.erase a)
    (by simp)
  simpa [Finset.insert_erase ha] using h

theorem lowerAt_twist
    (x : BinaryWord n) (a : Fin n) (f : Function n) :
    lowerAt a (twist x f) =
      sign (x a) • twist x (lowerAt a f) := by
  classical
  funext S
  by_cases ha : a ∈ S
  · simp [lowerAt, ha, twist]
  · simp [lowerAt, ha, twist, character_insert x a S ha,
      mul_assoc]

theorem raiseAt_twist
    (x : BinaryWord n) (a : Fin n) (f : Function n) :
    raiseAt a (twist x f) =
      sign (x a) • twist x (raiseAt a f) := by
  classical
  funext S
  by_cases ha : a ∈ S
  · simp only [raiseAt, ha, ite_true, twist,
      Pi.smul_apply, smul_eq_mul]
    rw [character_erase x a S ha]
    calc
      character x (S.erase a) * f (S.erase a) =
          (sign (x a) * sign (x a)) *
            (character x (S.erase a) * f (S.erase a)) := by
        rw [sign_mul_self, one_mul]
      _ = sign (x a) *
          ((sign (x a) * character x (S.erase a)) *
            f (S.erase a)) := by
        ring
  · simp [raiseAt, ha, twist]

def matrixHilbertSchmidtFeature
    {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (A : Matrix ι ρ ℝ) : EuclideanSpace ℝ (ι × ρ) :=
  WithLp.toLp 2 (fun p : ι × ρ => A p.1 p.2)

theorem matrixHilbertSchmidtFeature_inner
    {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (A B : Matrix ι ρ ℝ) :
    @inner ℝ (EuclideanSpace ℝ (ι × ρ)) _
      (matrixHilbertSchmidtFeature A)
      (matrixHilbertSchmidtFeature B) =
        Matrix.trace (Aᵀ * B) := by
  classical
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [matrixHilbertSchmidtFeature, Real.inner_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]

@[simp] theorem matrixHilbertSchmidtFeature_sub
    {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (A B : Matrix ι ρ ℝ) :
    matrixHilbertSchmidtFeature (A - B) =
      matrixHilbertSchmidtFeature A -
        matrixHilbertSchmidtFeature B := by
  apply PiLp.ext
  intro p
  rfl

@[simp] theorem matrixHilbertSchmidtFeature_smul
    {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (c : ℝ) (A : Matrix ι ρ ℝ) :
    matrixHilbertSchmidtFeature (c • A) =
      c • matrixHilbertSchmidtFeature A := by
  apply PiLp.ext
  intro p
  rfl

def matrixAxisLift {κ ι ρ : Type*}
    (z : κ → ℝ) (A : Matrix ι ρ ℝ) :
    Matrix (κ × ι) ρ ℝ :=
  fun p j => z p.1 * A p.2 j

theorem matrixAxisLift_transpose_mul
    {κ ι ρ : Type*} [Fintype κ] [Fintype ι] [Fintype ρ]
    (z w : κ → ℝ) (A B : Matrix ι ρ ℝ) :
    (matrixAxisLift z A)ᵀ * matrixAxisLift w B =
      (∑ a : κ, z a * w a) • (Aᵀ * B) := by
  classical
  ext i j
  change
    (∑ p : κ × ι,
      (z p.1 * A p.2 i) * (w p.1 * B p.2 j)) =
      (∑ a : κ, z a * w a) *
        (∑ r : ι, A r i * B r j)
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

def matrixAxisResidual
    {X κ : Type*} [Fintype κ] {D d : ℕ}
    (P : MetricCodes.ProjectionFamily X D d)
    (axis : X → κ → ℝ)
    (B : Matrix (κ × Fin D) (Fin D) ℝ)
    (c : ℝ) (x : X) :
    Matrix (κ × Fin D) (Fin D) ℝ :=
  matrixAxisLift (axis x) (P.projection x) -
    c • (B * P.projection x)

def matrixAxisGramFeature
    {X κ : Type*} [Fintype κ] {D d : ℕ}
    (P : MetricCodes.ProjectionFamily X D d)
    (axis : X → κ → ℝ)
    (B : Matrix (κ × Fin D) (Fin D) ℝ)
    (c : ℝ) (x : X) :
    EuclideanSpace ℝ ((κ × Fin D) × Fin D) :=
  matrixHilbertSchmidtFeature (matrixAxisResidual P axis B c x)

theorem matrixAxisResidual_gram
    {X κ : Type*} [Fintype κ] {D d : ℕ}
    (P : MetricCodes.ProjectionFamily X D d)
    (axis : X → κ → ℝ)
    (B : Matrix (κ × Fin D) (Fin D) ℝ)
    (c lam : ℝ)
    (hB : Bᵀ * B = 1)
    (haxis : ∀ x : X,
      Bᵀ * matrixAxisLift (axis x) (P.projection x) =
        c • P.projection x)
    (hsq : c ^ 2 = lam)
    (x y : X) :
    @inner ℝ (EuclideanSpace ℝ ((κ × Fin D) × Fin D)) _
      (matrixAxisGramFeature P axis B c x)
      (matrixAxisGramFeature P axis B c y) =
        ((∑ a : κ, axis x a * axis y a) - lam) *
          P.overlap x y := by
  classical
  let Lx : Matrix (κ × Fin D) (Fin D) ℝ :=
    matrixAxisLift (axis x) (P.projection x)
  let Ly : Matrix (κ × Fin D) (Fin D) ℝ :=
    matrixAxisLift (axis y) (P.projection y)
  let Gx : Matrix (κ × Fin D) (Fin D) ℝ :=
    B * P.projection x
  let Gy : Matrix (κ × Fin D) (Fin D) ℝ :=
    B * P.projection y
  have haxisx : Bᵀ * Lx = c • P.projection x := by
    simpa only [Lx] using haxis x
  have haxisy : Bᵀ * Ly = c • P.projection y := by
    simpa only [Ly] using haxis y
  have hleft : Lxᵀ * B = c • P.projection x := by
    calc
      Lxᵀ * B = (Bᵀ * Lx)ᵀ := by
        simp [Matrix.transpose_mul]
      _ = (c • P.projection x)ᵀ := by rw [haxisx]
      _ = c • P.projection x := by
        rw [Matrix.transpose_smul, P.symmetric x]
  have hLL :
      @inner ℝ (EuclideanSpace ℝ ((κ × Fin D) × Fin D)) _
        (matrixHilbertSchmidtFeature Lx)
        (matrixHilbertSchmidtFeature Ly) =
          (∑ a : κ, axis x a * axis y a) * P.overlap x y := by
    dsimp [Lx, Ly]
    rw [matrixHilbertSchmidtFeature_inner,
      matrixAxisLift_transpose_mul, P.symmetric x,
      Matrix.trace_smul]
    simp [MetricCodes.ProjectionFamily.overlap]
  have hLG :
      @inner ℝ (EuclideanSpace ℝ ((κ × Fin D) × Fin D)) _
        (matrixHilbertSchmidtFeature Lx)
        (matrixHilbertSchmidtFeature Gy) =
          c * P.overlap x y := by
    rw [matrixHilbertSchmidtFeature_inner]
    dsimp [Gy]
    rw [← Matrix.mul_assoc, hleft]
    simp [MetricCodes.ProjectionFamily.overlap]
  have hGL :
      @inner ℝ (EuclideanSpace ℝ ((κ × Fin D) × Fin D)) _
        (matrixHilbertSchmidtFeature Gx)
        (matrixHilbertSchmidtFeature Ly) =
          c * P.overlap x y := by
    rw [matrixHilbertSchmidtFeature_inner]
    dsimp [Gx]
    rw [Matrix.transpose_mul, P.symmetric x,
      Matrix.mul_assoc, haxisy]
    simp [MetricCodes.ProjectionFamily.overlap]
  have hGG :
      @inner ℝ (EuclideanSpace ℝ ((κ × Fin D) × Fin D)) _
        (matrixHilbertSchmidtFeature Gx)
        (matrixHilbertSchmidtFeature Gy) =
          P.overlap x y := by
    rw [matrixHilbertSchmidtFeature_inner]
    dsimp [Gx, Gy]
    rw [Matrix.transpose_mul, P.symmetric x]
    change
      Matrix.trace
        ((P.projection x * Bᵀ) * (B * P.projection y)) =
          P.overlap x y
    calc
      Matrix.trace
          ((P.projection x * Bᵀ) * (B * P.projection y)) =
        Matrix.trace
          (P.projection x * ((Bᵀ * B) * P.projection y)) := by
            congr 1
            simp [Matrix.mul_assoc]
      _ = P.overlap x y := by
        rw [hB, Matrix.one_mul]
        rfl
  change
    @inner ℝ (EuclideanSpace ℝ ((κ × Fin D) × Fin D)) _
      (matrixHilbertSchmidtFeature (Lx - c • Gx))
      (matrixHilbertSchmidtFeature (Ly - c • Gy)) =
        ((∑ a : κ, axis x a * axis y a) - lam) *
          P.overlap x y
  simp only [matrixHilbertSchmidtFeature_sub,
    matrixHilbertSchmidtFeature_smul,
    inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right,
    hLL, hLG, hGL, hGG]
  rw [← hsq]
  ring

@[simp] theorem harmonicNormFactor_succ (n k r : ℕ) :
    harmonicNormFactor n k (r + 1) =
      harmonicNormFactor n k r * harmonicCoefficient n k (r + 1) := by
  simp [harmonicNormFactor, Finset.prod_range_succ]

theorem raise_harmonicEmbedding {k : ℕ}
    (f : Function n) (r : ℕ)
    (hbound : 2 * k + (r + 1) ≤ n) :
    raise (harmonicEmbedding k r f) =
      Real.sqrt (harmonicCoefficient n k (r + 1)) •
        harmonicEmbedding k (r + 1) f := by
  have hfactor : 0 < harmonicNormFactor n k r :=
    harmonicNormFactor_pos (by omega)
  have hcoefficient : 0 < harmonicCoefficient n k (r + 1) :=
    harmonicCoefficient_pos (by omega) hbound
  have hfactorne : Real.sqrt (harmonicNormFactor n k r) ≠ 0 :=
    (Real.sqrt_pos.mpr hfactor).ne'
  have hcoefficientne :
      Real.sqrt (harmonicCoefficient n k (r + 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr hcoefficient).ne'
  unfold harmonicEmbedding
  rw [raise_smul, ← raised_succ, smul_smul,
    harmonicNormFactor_succ, Real.sqrt_mul hfactor.le]
  congr 1
  field_simp [hfactorne, hcoefficientne]

theorem lower_harmonicEmbedding {k : ℕ}
    (f : Function n) (hf : IsHarmonic k f) (r : ℕ)
    (hbound : 2 * k + (r + 1) ≤ n) :
    lower (harmonicEmbedding k (r + 1) f) =
      Real.sqrt (harmonicCoefficient n k (r + 1)) •
        harmonicEmbedding k r f := by
  have hfactor : 0 < harmonicNormFactor n k r :=
    harmonicNormFactor_pos (by omega)
  have hcoefficient : 0 < harmonicCoefficient n k (r + 1) :=
    harmonicCoefficient_pos (by omega) hbound
  have hfactorne : Real.sqrt (harmonicNormFactor n k r) ≠ 0 :=
    (Real.sqrt_pos.mpr hfactor).ne'
  have hcoefficientne :
      Real.sqrt (harmonicCoefficient n k (r + 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr hcoefficient).ne'
  unfold harmonicEmbedding
  rw [lower_smul, lower_raised_succ_of_harmonic f hf r,
    smul_smul, smul_smul, harmonicNormFactor_succ,
    Real.sqrt_mul hfactor.le]
  congr 1
  field_simp [hfactorne, hcoefficientne] ;
    nlinarith [Real.sq_sqrt hcoefficient.le]

def hammingSourceChannelCoefficient
    (n k L : ℕ)
    (m i : Fin (L - k + 1)) : ℝ :=
  MetricCodes.hammingJacobiMatrix n k L m i *
    Real.sqrt (n.choose (k + m.val) : ℝ) /
      Real.sqrt (n.choose (k + i.val) : ℝ)

theorem hammingSourceChannelCoefficient_mul_sqrt_choose
    {n k L : ℕ} (hkL : k ≤ L) (hLn : L + k ≤ n)
    (m i : Fin (L - k + 1)) :
    hammingSourceChannelCoefficient n k L m i *
        Real.sqrt (n.choose (k + i.val) : ℝ) =
      MetricCodes.hammingJacobiMatrix n k L m i *
        Real.sqrt (n.choose (k + m.val) : ℝ) := by
  have hi := i.isLt
  have hlevel : k + i.val ≤ n := by omega
  have hchoose : 0 < (n.choose (k + i.val) : ℝ) := by
    exact_mod_cast Nat.choose_pos hlevel
  have hsqrt : Real.sqrt (n.choose (k + i.val) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr hchoose).ne'
  unfold hammingSourceChannelCoefficient
  field_simp [hsqrt]

theorem hammingSourceChannelCoefficient_nonneg
    {n k L : ℕ} (hn : 0 < n)
    (hkL : k ≤ L) (hLn : L + k ≤ n)
    (m i : Fin (L - k + 1)) :
    0 ≤ hammingSourceChannelCoefficient n k L m i := by
  have hm := m.isLt
  have hi := i.isLt
  have hentry : 0 ≤ MetricCodes.hammingJacobiMatrix n k L m i := by
    unfold MetricCodes.hammingJacobiMatrix
    split_ifs with hforward hbackward
    · exact (MetricCodes.hammingJacobiEntry_pos hn
        (by omega) (by omega)).le
    · exact (MetricCodes.hammingJacobiEntry_pos hn
        (by omega) (by omega)).le
    · exact le_rfl
  unfold hammingSourceChannelCoefficient
  exact div_nonneg
    (mul_nonneg hentry (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

theorem hammingRecurrenceWeight_eigenrecurrence
    {n k L : ℕ} (hkL : k ≤ L) (hLn : L + k ≤ n)
    (v : EuclideanSpace ℝ (Fin (L - k + 1))) (lam : ℝ)
    (heigen :
      Matrix.toEuclideanLin (MetricCodes.hammingJacobiMatrix n k L) v =
        lam • v)
    (m : Fin (L - k + 1)) :
    (∑ i : Fin (L - k + 1),
      hammingSourceChannelCoefficient n k L m i *
        hammingRecurrenceWeight n k L v i) =
      lam * hammingRecurrenceWeight n k L v m := by
  classical
  have hcoordinate := congrArg
    (fun z : EuclideanSpace ℝ (Fin (L - k + 1)) => z m)
      heigen
  change
    (∑ i : Fin (L - k + 1),
      MetricCodes.hammingJacobiMatrix n k L m i * v i) =
      lam * v m at hcoordinate
  calc
    (∑ i : Fin (L - k + 1),
      hammingSourceChannelCoefficient n k L m i *
        hammingRecurrenceWeight n k L v i) =
      ∑ i : Fin (L - k + 1),
        (MetricCodes.hammingJacobiMatrix n k L m i * v i) *
          Real.sqrt (n.choose (k + m.val) : ℝ) := by
            apply Finset.sum_congr rfl
            intro i _
            unfold hammingRecurrenceWeight
            have h := hammingSourceChannelCoefficient_mul_sqrt_choose
              hkL hLn m i
            calc
              hammingSourceChannelCoefficient n k L m i *
                  (Real.sqrt (n.choose (k + i.val) : ℝ) * v i) =
                (hammingSourceChannelCoefficient n k L m i *
                  Real.sqrt (n.choose (k + i.val) : ℝ)) * v i := by
                    ring
              _ = (MetricCodes.hammingJacobiMatrix n k L m i *
                    Real.sqrt (n.choose (k + m.val) : ℝ)) * v i := by
                      rw [h]
              _ = (MetricCodes.hammingJacobiMatrix n k L m i * v i) *
                    Real.sqrt (n.choose (k + m.val) : ℝ) := by
                      ring
    _ = (∑ i : Fin (L - k + 1),
          MetricCodes.hammingJacobiMatrix n k L m i * v i) *
        Real.sqrt (n.choose (k + m.val) : ℝ) := by
          rw [Finset.sum_mul]
    _ = lam * hammingRecurrenceWeight n k L v m := by
          rw [hcoordinate]
          unfold hammingRecurrenceWeight
          ring

theorem hammingRecurrenceWeight_pos_of_pos
    {n k L : ℕ} (hkL : k ≤ L) (hLn : L + k ≤ n)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (hv : ∀ i : Fin (L - k + 1), 0 < v i)
    (i : Fin (L - k + 1)) :
    0 < hammingRecurrenceWeight n k L v i := by
  have hi := i.isLt
  unfold hammingRecurrenceWeight
  apply mul_pos
  · apply Real.sqrt_pos.mpr
    exact_mod_cast Nat.choose_pos (show k + i.val ≤ n by omega)
  · exact hv i

theorem hammingFibreAmplitude_pos_of_pos
    {n k L : ℕ} (hkL : k ≤ L) (hLn : L + k ≤ n)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (hunit : ‖v‖ = 1)
    (hv : ∀ i : Fin (L - k + 1), 0 < v i)
    (i : Fin (L - k + 1)) :
    0 < hammingFibreAmplitude n k L v i := by
  unfold hammingFibreAmplitude
  apply Real.sqrt_pos.mpr
  exact div_pos
    (hammingRecurrenceWeight_pos_of_pos hkL hLn v hv i)
    (hammingRecurrenceNormalization_pos hkL hLn v hunit
      (fun j => (hv j).le))

def hammingAdjacentBlockCoefficient
    (n k L : ℕ)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (lam : ℝ)
    (target source : Fin (L - k + 1)) : ℝ :=
  Real.sqrt
    (hammingSourceChannelCoefficient n k L source target *
      hammingRecurrenceWeight n k L v target /
        (lam * hammingRecurrenceWeight n k L v source))

theorem hammingAdjacentBlockCoefficient_sq
    {n k L : ℕ} (hn : 0 < n)
    (hkL : k ≤ L) (hLn : L + k ≤ n)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (hv : ∀ i : Fin (L - k + 1), 0 < v i)
    (lam : ℝ) (hlam : 0 < lam)
    (target source : Fin (L - k + 1)) :
    hammingAdjacentBlockCoefficient n k L v lam target source ^ 2 =
      hammingSourceChannelCoefficient n k L source target *
        hammingRecurrenceWeight n k L v target /
          (lam * hammingRecurrenceWeight n k L v source) := by
  unfold hammingAdjacentBlockCoefficient
  apply Real.sq_sqrt
  exact div_nonneg
    (mul_nonneg
      (hammingSourceChannelCoefficient_nonneg hn hkL hLn
        source target)
      (hammingRecurrenceWeight_pos_of_pos hkL hLn v hv target).le)
    (mul_pos hlam
      (hammingRecurrenceWeight_pos_of_pos hkL hLn v hv source)).le

theorem hammingAdjacentBlockCoefficient_sq_sum
    {n k L : ℕ} (hn : 0 < n)
    (hkL : k ≤ L) (hLn : L + k ≤ n)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (hv : ∀ i : Fin (L - k + 1), 0 < v i)
    (lam : ℝ) (hlam : 0 < lam)
    (heigen :
      Matrix.toEuclideanLin (MetricCodes.hammingJacobiMatrix n k L) v =
        lam • v)
    (source : Fin (L - k + 1)) :
    (∑ target : Fin (L - k + 1),
      hammingAdjacentBlockCoefficient n k L v lam target source ^ 2) =
      1 := by
  classical
  simp_rw [hammingAdjacentBlockCoefficient_sq
    hn hkL hLn v hv lam hlam]
  rw [← Finset.sum_div,
    hammingRecurrenceWeight_eigenrecurrence
      hkL hLn v lam heigen source]
  exact div_self
    (mul_pos hlam
      (hammingRecurrenceWeight_pos_of_pos hkL hLn v hv source)).ne'

theorem hammingAdjacentBlockCoefficient_amplitude_identity
    {n k L : ℕ} (hn : 0 < n)
    (hkL : k ≤ L) (hLn : L + k ≤ n)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (hunit : ‖v‖ = 1)
    (hv : ∀ i : Fin (L - k + 1), 0 < v i)
    (lam : ℝ) (hlam : 0 < lam)
    (target source : Fin (L - k + 1)) :
    hammingAdjacentBlockCoefficient n k L v lam target source *
        hammingFibreAmplitude n k L v target *
        Real.sqrt
          (hammingSourceChannelCoefficient n k L source target) =
      hammingAdjacentBlockCoefficient n k L v lam target source ^ 2 *
        Real.sqrt lam * hammingFibreAmplitude n k L v source := by
  have hcoefficient :=
    hammingSourceChannelCoefficient_nonneg hn hkL hLn source target
  have hsource :=
    hammingRecurrenceWeight_pos_of_pos hkL hLn v hv source
  have hnormal := hammingRecurrenceNormalization_pos
    hkL hLn v hunit (fun i => (hv i).le)
  have hleft :
      0 ≤ hammingAdjacentBlockCoefficient n k L v lam target source *
        hammingFibreAmplitude n k L v target *
        Real.sqrt
          (hammingSourceChannelCoefficient n k L source target) := by
    exact mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _)
        (hammingFibreAmplitude_pos_of_pos
          hkL hLn v hunit hv target).le)
      (Real.sqrt_nonneg _)
  have hright :
      0 ≤ hammingAdjacentBlockCoefficient n k L v lam target source ^ 2 *
        Real.sqrt lam * hammingFibreAmplitude n k L v source := by
    exact mul_nonneg
      (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
      (hammingFibreAmplitude_pos_of_pos
        hkL hLn v hunit hv source).le
  have hsquare :
      (hammingAdjacentBlockCoefficient n k L v lam target source *
        hammingFibreAmplitude n k L v target *
        Real.sqrt
          (hammingSourceChannelCoefficient n k L source target)) ^ 2 =
      (hammingAdjacentBlockCoefficient n k L v lam target source ^ 2 *
        Real.sqrt lam * hammingFibreAmplitude n k L v source) ^ 2 := by
    simp only [mul_pow]
    rw [hammingAdjacentBlockCoefficient_sq
      hn hkL hLn v hv lam hlam target source,
      hammingFibreAmplitude_sq
        hkL hLn v hunit (fun i => (hv i).le) target,
      Real.sq_sqrt hcoefficient,
      Real.sq_sqrt hlam.le,
      hammingFibreAmplitude_sq
        hkL hLn v hunit (fun i => (hv i).le) source]
    field_simp [hlam.ne', hsource.ne', hnormal.ne']
  nlinarith

theorem hammingAdjacentBlockCoefficient_amplitude_sum
    {n k L : ℕ} (hn : 0 < n)
    (hkL : k ≤ L) (hLn : L + k ≤ n)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (hunit : ‖v‖ = 1)
    (hv : ∀ i : Fin (L - k + 1), 0 < v i)
    (lam : ℝ) (hlam : 0 < lam)
    (heigen :
      Matrix.toEuclideanLin (MetricCodes.hammingJacobiMatrix n k L) v =
        lam • v)
    (source : Fin (L - k + 1)) :
    (∑ target : Fin (L - k + 1),
      hammingAdjacentBlockCoefficient n k L v lam target source *
        hammingFibreAmplitude n k L v target *
        Real.sqrt
          (hammingSourceChannelCoefficient n k L source target)) =
      Real.sqrt lam * hammingFibreAmplitude n k L v source := by
  simp_rw [hammingAdjacentBlockCoefficient_amplitude_identity
    hn hkL hLn v hunit hv lam hlam]
  rw [← Finset.sum_mul, ← Finset.sum_mul,
    hammingAdjacentBlockCoefficient_sq_sum
      hn hkL hLn v hv lam hlam heigen source]
  simp

theorem IsLevel.smul {i : ℕ} {f : Function n}
    (hf : IsLevel i f) (c : ℝ) : IsLevel i (c • f) := by
  intro S hS
  change c * f S = 0
  rw [hf S hS, mul_zero]

theorem IsLevel.lowerAt {i : ℕ} {f : Function n}
    (hf : IsLevel (i + 1) f) (a : Fin n) :
    IsLevel i (MetricCodes.Boolean.lowerAt a f) := by
  classical
  intro S hS
  by_cases ha : a ∈ S
  · change (if a ∈ S then 0 else f (insert a S)) = 0
    rw [if_pos ha]
  · have hinsert : (insert a S).card ≠ i + 1 := by
      intro hcard
      apply hS
      have hinsertcard := Finset.card_insert_of_notMem ha
      omega
    change (if a ∈ S then 0 else f (insert a S)) = 0
    rw [if_neg ha, hf (insert a S) hinsert]

theorem IsLevel.raiseAt {i : ℕ} {f : Function n}
    (hf : IsLevel i f) (a : Fin n) :
    IsLevel (i + 1) (MetricCodes.Boolean.raiseAt a f) := by
  classical
  intro S hS
  by_cases ha : a ∈ S
  · have herase : (S.erase a).card ≠ i := by
      intro hcard
      apply hS
      have herasecard := Finset.card_erase_add_one ha
      omega
    change (if a ∈ S then f (S.erase a) else 0) = 0
    rw [if_pos ha, hf (S.erase a) herase]
  · change (if a ∈ S then f (S.erase a) else 0) = 0
    rw [if_neg ha]

def hammingWindowBasis (n k L : ℕ)
    (T : HammingWindowIndex n k L) : Function n :=
  fun S => if S = T.2.val then 1 else 0

theorem isLevel_hammingWindowBasis (n k L : ℕ)
    (T : HammingWindowIndex n k L) :
    IsLevel (k + T.1.val) (hammingWindowBasis n k L T) := by
  classical
  intro S hS
  unfold hammingWindowBasis
  split_ifs with heq
  · subst S
    exact False.elim (hS T.2.property)
  · rfl

theorem dot_hammingWindowBasis (n k L : ℕ)
    (S T : HammingWindowIndex n k L) :
    dot (hammingWindowBasis n k L S)
        (hammingWindowBasis n k L T) =
      if S.2.val = T.2.val then 1 else 0 := by
  classical
  by_cases h : S.2.val = T.2.val
  · unfold dot hammingWindowBasis
    rw [if_pos h, Finset.sum_eq_single S.2.val]
    · rw [if_pos rfl, if_pos h]
      norm_num
    · intro U _ hU
      rw [if_neg hU, zero_mul]
    · simp
  · have h' : T.2.val ≠ S.2.val := Ne.symm h
    simp [dot, hammingWindowBasis, h, h']

def hammingAdjacentChannel (n k L : ℕ)
    (target source : Fin (L - k + 1))
    (f : Function n) : CoordinateFunction n :=
  if target.val + 1 = source.val then
    deleteChannel (k + source.val) f
  else if source.val + 1 = target.val then
    addChannel (k + source.val) f
  else
    0

theorem coordinateDot_comm (f g : CoordinateFunction n) :
    coordinateDot f g = coordinateDot g f := by
  classical
  unfold coordinateDot
  apply Finset.sum_congr rfl
  intro a _
  exact dot_comm (f a) (g a)

theorem hammingAdjacentChannel_isometry
    {n k L : ℕ} (hkL : k ≤ L) (hLn : L + k ≤ n)
    (target source : Fin (L - k + 1))
    (hadjacent : target.val + 1 = source.val ∨
      source.val + 1 = target.val)
    (f g : Function n) (hf : IsLevel (k + source.val) f) :
    coordinateDot
      (hammingAdjacentChannel n k L target source f)
      (hammingAdjacentChannel n k L target source g) =
      dot f g := by
  have hs := source.isLt
  have ht := target.isLt
  rcases hadjacent with hdelete | hadd
  · simp only [hammingAdjacentChannel, hdelete, ↓reduceIte]
    exact deleteChannel_isometry (by omega) f g hf
  · have hnot : target.val + 1 ≠ source.val := by omega
    simp only [hammingAdjacentChannel, hnot, hadd, ↓reduceIte]
    exact addChannel_isometry (by omega) f g hf

theorem hammingAdjacentChannel_orthogonal
    (n k L : ℕ)
    (target source other : Fin (L - k + 1))
    (hne : source ≠ other)
    (f g : Function n) :
    coordinateDot
      (hammingAdjacentChannel n k L target source f)
      (hammingAdjacentChannel n k L target other g) = 0 := by
  classical
  have hvalne : source.val ≠ other.val := by
    intro h
    exact hne (Fin.ext h)
  have hvalne' : other.val ≠ source.val := Ne.symm hvalne
  by_cases hsourceDelete : target.val + 1 = source.val
  · by_cases hotherDelete : target.val + 1 = other.val
    · exfalso
      apply hne
      apply Fin.ext
      omega
    · by_cases hotherAdd : other.val + 1 = target.val
      · simpa [hammingAdjacentChannel, hsourceDelete,
          hotherDelete, hotherAdd, hvalne, hvalne'] using
          (deleteChannel_orthogonal_addChannel
            (k + source.val) (k + other.val) f g)
      · simp [hammingAdjacentChannel, hsourceDelete,
          hotherAdd, hvalne,           coordinateDot, dot]
  · by_cases hsourceAdd : source.val + 1 = target.val
    · by_cases hotherDelete : target.val + 1 = other.val
      · calc
          coordinateDot
              (hammingAdjacentChannel n k L target source f)
              (hammingAdjacentChannel n k L target other g) =
            coordinateDot
              (hammingAdjacentChannel n k L target other g)
              (hammingAdjacentChannel n k L target source f) :=
                coordinateDot_comm _ _
          _ = 0 := by
            simpa [hammingAdjacentChannel, hsourceDelete,
              hsourceAdd, hotherDelete, hvalne, hvalne'] using
              (deleteChannel_orthogonal_addChannel
                (k + other.val) (k + source.val) g f)
      · by_cases hotherAdd : other.val + 1 = target.val
        · exfalso
          apply hne
          apply Fin.ext
          omega
        · simp [hammingAdjacentChannel, hsourceDelete,
            hsourceAdd, hotherDelete, hotherAdd,
            coordinateDot, dot]
    · simp [hammingAdjacentChannel, hsourceDelete,
        hsourceAdd, coordinateDot, dot]

theorem hammingAdjacentChannel_isLevel
    (n k L : ℕ)
    (target source : Fin (L - k + 1))
    (f : Function n)
    (hf : IsLevel (k + source.val) f)
    (a : Fin n) :
    IsLevel (k + target.val)
      (hammingAdjacentChannel n k L target source f a) := by
  classical
  by_cases hdelete : target.val + 1 = source.val
  · have hsource :
        IsLevel ((k + target.val) + 1) f := by
      convert hf using 1 ; omega
    simpa [hammingAdjacentChannel, hdelete, deleteChannel] using
      (hsource.lowerAt a).smul
        (Real.sqrt (k + source.val : ℝ))⁻¹
  · by_cases hadd : source.val + 1 = target.val
    · have hsource := (hf.raiseAt a).smul
        (Real.sqrt ((n : ℝ) - (k + source.val : ℝ)))⁻¹
      have htarget : k + source.val + 1 = k + target.val := by
        omega
      simpa [hammingAdjacentChannel, hdelete, hadd,
        addChannel, htarget] using hsource
    · intro S hS
      simp [hammingAdjacentChannel, hdelete, hadd]

theorem hammingAdjacentChannel_restricted_coordinateDot
    (n k L : ℕ)
    (target source other : Fin (L - k + 1))
    (f g : Function n)
    (hf : IsLevel (k + source.val) f)
    (hg : IsLevel (k + other.val) g) :
    (∑ a : Fin n,
      ∑ S : Level n (k + target.val),
        hammingAdjacentChannel n k L target source f a S.val *
          hammingAdjacentChannel n k L target other g a S.val) =
      coordinateDot
        (hammingAdjacentChannel n k L target source f)
        (hammingAdjacentChannel n k L target other g) := by
  classical
  unfold coordinateDot
  apply Finset.sum_congr rfl
  intro a _
  simpa [layerDot, layerRestrict] using
    (dot_eq_layerDot_of_level
      (hammingAdjacentChannel n k L target source f a)
      (hammingAdjacentChannel n k L target other g a)
      (hammingAdjacentChannel_isLevel n k L target source f hf a)
      (hammingAdjacentChannel_isLevel n k L target other g hg a)).symm

theorem hammingSourceChannelCoefficient_eq_zero_of_not_adjacent
    (n k L : ℕ)
    (source target : Fin (L - k + 1))
    (hnot : ¬ (target.val + 1 = source.val ∨
      source.val + 1 = target.val)) :
    hammingSourceChannelCoefficient n k L source target = 0 := by
  have hforward : source.val + 1 ≠ target.val := by
    intro h
    exact hnot (Or.inr h)
  have hbackward : target.val + 1 ≠ source.val := by
    intro h
    exact hnot (Or.inl h)
  simp [hammingSourceChannelCoefficient,
    MetricCodes.hammingJacobiMatrix, hforward, hbackward]

def hammingWindowChannelMatrix
    (n k L : ℕ)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (lam : ℝ) :
    Matrix (Fin n × HammingWindowIndex n k L)
      (HammingWindowIndex n k L) ℝ :=
  fun p Q =>
    hammingAdjacentBlockCoefficient n k L v lam p.2.1 Q.1 *
      hammingAdjacentChannel n k L p.2.1 Q.1
        (hammingWindowBasis n k L Q) p.1 p.2.2.val

theorem hammingWindowChannelMatrix_pairing
    (n k L : ℕ)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (lam : ℝ)
    (Q R : HammingWindowIndex n k L) :
    (∑ p : Fin n × HammingWindowIndex n k L,
      hammingWindowChannelMatrix n k L v lam p Q *
        hammingWindowChannelMatrix n k L v lam p R) =
      ∑ target : Fin (L - k + 1),
        (hammingAdjacentBlockCoefficient n k L v lam target Q.1 *
          hammingAdjacentBlockCoefficient n k L v lam target R.1) *
        coordinateDot
          (hammingAdjacentChannel n k L target Q.1
            (hammingWindowBasis n k L Q))
          (hammingAdjacentChannel n k L target R.1
            (hammingWindowBasis n k L R)) := by
  classical
  unfold hammingWindowChannelMatrix
  rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro target _
  calc
    (∑ S : Level n (k + target.val),
      ∑ a : Fin n,
        (hammingAdjacentBlockCoefficient n k L v lam target Q.1 *
          hammingAdjacentChannel n k L target Q.1
            (hammingWindowBasis n k L Q) a S.val) *
        (hammingAdjacentBlockCoefficient n k L v lam target R.1 *
          hammingAdjacentChannel n k L target R.1
            (hammingWindowBasis n k L R) a S.val)) =
      (hammingAdjacentBlockCoefficient n k L v lam target Q.1 *
        hammingAdjacentBlockCoefficient n k L v lam target R.1) *
        (∑ a : Fin n,
          ∑ S : Level n (k + target.val),
            hammingAdjacentChannel n k L target Q.1
                (hammingWindowBasis n k L Q) a S.val *
              hammingAdjacentChannel n k L target R.1
                (hammingWindowBasis n k L R) a S.val) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro S _
          ring
    _ = (hammingAdjacentBlockCoefficient n k L v lam target Q.1 *
        hammingAdjacentBlockCoefficient n k L v lam target R.1) *
        coordinateDot
          (hammingAdjacentChannel n k L target Q.1
            (hammingWindowBasis n k L Q))
          (hammingAdjacentChannel n k L target R.1
            (hammingWindowBasis n k L R)) := by
          rw [hammingAdjacentChannel_restricted_coordinateDot
            n k L target Q.1 R.1
            (hammingWindowBasis n k L Q)
            (hammingWindowBasis n k L R)
            (isLevel_hammingWindowBasis n k L Q)
            (isLevel_hammingWindowBasis n k L R)]

theorem hammingWindowChannelMatrix_transpose_mul
    {n k L : ℕ} (hn : 0 < n)
    (hkL : k ≤ L) (hLn : L + k ≤ n)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (hv : ∀ i : Fin (L - k + 1), 0 < v i)
    (lam : ℝ) (hlam : 0 < lam)
    (heigen :
      Matrix.toEuclideanLin (MetricCodes.hammingJacobiMatrix n k L) v =
        lam • v) :
    (hammingWindowChannelMatrix n k L v lam)ᵀ *
      hammingWindowChannelMatrix n k L v lam = 1 := by
  classical
  ext Q R
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  rw [hammingWindowChannelMatrix_pairing]
  rcases Q with ⟨source, S⟩
  rcases R with ⟨other, T⟩
  by_cases heq : source = other
  · subst other
    calc
      (∑ target : Fin (L - k + 1),
        (hammingAdjacentBlockCoefficient n k L v lam target source *
          hammingAdjacentBlockCoefficient n k L v lam target source) *
        coordinateDot
          (hammingAdjacentChannel n k L target source
            (hammingWindowBasis n k L ⟨source, S⟩))
          (hammingAdjacentChannel n k L target source
            (hammingWindowBasis n k L ⟨source, T⟩))) =
        ∑ target : Fin (L - k + 1),
          hammingAdjacentBlockCoefficient n k L v lam target source ^ 2 *
            dot (hammingWindowBasis n k L ⟨source, S⟩)
              (hammingWindowBasis n k L ⟨source, T⟩) := by
          apply Finset.sum_congr rfl
          intro target _
          by_cases hadjacent : target.val + 1 = source.val ∨
              source.val + 1 = target.val
          · rw [hammingAdjacentChannel_isometry
              hkL hLn target source hadjacent
              (hammingWindowBasis n k L ⟨source, S⟩)
              (hammingWindowBasis n k L ⟨source, T⟩)
              (isLevel_hammingWindowBasis n k L ⟨source, S⟩)]
            ring
          · have hzero :=
              hammingSourceChannelCoefficient_eq_zero_of_not_adjacent
                n k L source target hadjacent
            have hblock :
                hammingAdjacentBlockCoefficient
                  n k L v lam target source = 0 := by
              simp [hammingAdjacentBlockCoefficient, hzero]
            simp [hblock]
      _ = (∑ target : Fin (L - k + 1),
            hammingAdjacentBlockCoefficient n k L v lam target source ^ 2) *
          dot (hammingWindowBasis n k L ⟨source, S⟩)
            (hammingWindowBasis n k L ⟨source, T⟩) := by
          rw [Finset.sum_mul]
      _ = if (⟨source, S⟩ : HammingWindowIndex n k L) =
            (⟨source, T⟩ : HammingWindowIndex n k L)
          then 1 else 0 := by
          rw [hammingAdjacentBlockCoefficient_sq_sum
            hn hkL hLn v hv lam hlam heigen source, one_mul,
            dot_hammingWindowBasis]
          by_cases hST : S = T
          · subst T
            simp
          · have hval : S.val ≠ T.val := by
              intro h
              exact hST (Subtype.ext h)
            have hsigma :
                (⟨source, S⟩ : HammingWindowIndex n k L) ≠
                  (⟨source, T⟩ : HammingWindowIndex n k L) := by
              intro h
              have hsecond : S.val = T.val :=
                congrArg (fun Z : HammingWindowIndex n k L => Z.2.val) h
              exact hval hsecond
            simp [hval, hsigma]
  · have hsigma :
        (⟨source, S⟩ : HammingWindowIndex n k L) ≠
          (⟨other, T⟩ : HammingWindowIndex n k L) := by
      intro h
      exact heq
        (congrArg (fun Z : HammingWindowIndex n k L => Z.1) h)
    rw [if_neg hsigma]
    apply Finset.sum_eq_zero
    intro target _
    rw [hammingAdjacentChannel_orthogonal
      n k L target source other heq
      (hammingWindowBasis n k L ⟨source, S⟩)
      (hammingWindowBasis n k L ⟨other, T⟩)]
    ring

def hammingChannelMatrix
    (n k L : ℕ)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (lam : ℝ) :
    Matrix (Fin n × Fin (hammingWindowDimension n k L))
      (Fin (hammingWindowDimension n k L)) ℝ :=
  fun p q =>
    hammingWindowChannelMatrix n k L v lam
      (p.1, (hammingWindowIndexEquiv n k L).symm p.2)
      ((hammingWindowIndexEquiv n k L).symm q)

theorem hammingChannelMatrix_transpose_mul
    {n k L : ℕ} (hn : 0 < n)
    (hkL : k ≤ L) (hLn : L + k ≤ n)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (hv : ∀ i : Fin (L - k + 1), 0 < v i)
    (lam : ℝ) (hlam : 0 < lam)
    (heigen :
      Matrix.toEuclideanLin (MetricCodes.hammingJacobiMatrix n k L) v =
        lam • v) :
    (hammingChannelMatrix n k L v lam)ᵀ *
      hammingChannelMatrix n k L v lam = 1 := by
  classical
  let e := hammingWindowIndexEquiv n k L
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  change
    (∑ p : Fin n × Fin (hammingWindowDimension n k L),
      hammingWindowChannelMatrix n k L v lam
          (p.1, e.symm p.2) (e.symm i) *
        hammingWindowChannelMatrix n k L v lam
          (p.1, e.symm p.2) (e.symm j)) =
      if i = j then 1 else 0
  have hwindow := congrArg
    (fun M : Matrix (HammingWindowIndex n k L)
        (HammingWindowIndex n k L) ℝ =>
      M (e.symm i) (e.symm j))
    (hammingWindowChannelMatrix_transpose_mul
      hn hkL hLn v hv lam hlam heigen)
  simp only [Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.one_apply] at hwindow
  rw [Fintype.sum_prod_type] at hwindow ⊢
  calc
    (∑ a : Fin n,
      ∑ t : Fin (hammingWindowDimension n k L),
        hammingWindowChannelMatrix n k L v lam
            (a, e.symm t) (e.symm i) *
          hammingWindowChannelMatrix n k L v lam
            (a, e.symm t) (e.symm j)) =
      ∑ a : Fin n,
        ∑ T : HammingWindowIndex n k L,
          hammingWindowChannelMatrix n k L v lam
              (a, T) (e.symm i) *
            hammingWindowChannelMatrix n k L v lam
              (a, T) (e.symm j) := by
          apply Finset.sum_congr rfl
          intro a _
          exact e.symm.sum_comp
            (fun T : HammingWindowIndex n k L =>
              hammingWindowChannelMatrix n k L v lam
                  (a, T) (e.symm i) *
                hammingWindowChannelMatrix n k L v lam
                  (a, T) (e.symm j))
    _ = (if e.symm i = e.symm j then 1 else 0) := hwindow
    _ = (if i = j then 1 else 0) := by
      simp

theorem hammingPositiveRadicalSymmetrization
    {d e a b N r : ℝ}
    (hd : 0 < d) (he : 0 < e)
    (ha : 0 < a) (hb : 0 < b) (hN : 0 < N)
    (hcross : d * b = e * a) :
    (r / (N * a)) * Real.sqrt d =
      (r / (N * Real.sqrt (a * b))) * Real.sqrt e := by
  have hradical :
      Real.sqrt d * Real.sqrt b =
        Real.sqrt e * Real.sqrt a := by
    calc
      Real.sqrt d * Real.sqrt b = Real.sqrt (d * b) :=
        (Real.sqrt_mul hd.le b).symm
      _ = Real.sqrt (e * a) := by rw [hcross]
      _ = Real.sqrt e * Real.sqrt a :=
        Real.sqrt_mul he.le a
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  calc
    (r / (N * a)) * Real.sqrt d =
        (r * Real.sqrt d) / (N * a) := by ring
    _ = (r * Real.sqrt e) /
          (N * (Real.sqrt a * Real.sqrt b)) := by
      apply (div_eq_div_iff
        (mul_ne_zero hN.ne' ha.ne')
        (mul_ne_zero hN.ne' (mul_ne_zero hsa hsb))).mpr
      calc
        (r * Real.sqrt d) *
            (N * (Real.sqrt a * Real.sqrt b)) =
          r * N * Real.sqrt a *
            (Real.sqrt d * Real.sqrt b) := by ring
        _ = r * N * Real.sqrt a *
            (Real.sqrt e * Real.sqrt a) := by rw [hradical]
        _ = (r * Real.sqrt e) *
            (N * (Real.sqrt a * Real.sqrt a)) := by ring
        _ = (r * Real.sqrt e) * (N * a) := by
          rw [Real.mul_self_sqrt ha.le]
    _ = (r / (N * Real.sqrt (a * b))) * Real.sqrt e := by
      rw [Real.sqrt_mul ha.le]
      ring

def hammingDeletionChannelSquare (n k i : ℕ) : ℝ :=
  (((i : ℝ) - (k : ℝ) + 1) *
    ((n : ℝ) - (i : ℝ) - (k : ℝ))) /
      ((n : ℝ) * ((i : ℝ) + 1))

def hammingInsertionChannelSquare (n k i : ℕ) : ℝ :=
  (((i : ℝ) - (k : ℝ) + 1) *
    ((n : ℝ) - (i : ℝ) - (k : ℝ))) /
      ((n : ℝ) * ((n : ℝ) - (i : ℝ)))

theorem hammingDeletionChannelSquare_mul_sqrt_choose
    {n k i : ℕ} (hn : 0 < n)
    (_ : k ≤ i) (hboundary : i + k < n) :
    hammingDeletionChannelSquare n k i *
        Real.sqrt (n.choose i : ℝ) =
      MetricCodes.hammingJacobiEntry n k i *
        Real.sqrt (n.choose (i + 1) : ℝ) := by
  have hi : i < n := by omega
  have hd : 0 < (n.choose i : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt hi)
  have he : 0 < (n.choose (i + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show i + 1 ≤ n by omega)
  have ha : 0 < (i : ℝ) + 1 := by positivity
  have hb : 0 < (n : ℝ) - (i : ℝ) := by
    exact sub_pos.mpr (by exact_mod_cast hi)
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcross :
      (n.choose i : ℝ) * ((n : ℝ) - (i : ℝ)) =
        (n.choose (i + 1) : ℝ) * ((i : ℝ) + 1) := by
    have h := congrArg (fun z : ℕ => (z : ℝ))
      (Nat.choose_succ_right_eq n i)
    simpa [Nat.cast_sub (Nat.le_of_lt hi)] using h.symm
  unfold hammingDeletionChannelSquare MetricCodes.hammingJacobiEntry
  exact hammingPositiveRadicalSymmetrization
    (r := (((i : ℝ) - (k : ℝ) + 1) *
      ((n : ℝ) - (i : ℝ) - (k : ℝ))))
    hd he ha hb hN hcross

theorem hammingInsertionChannelSquare_mul_sqrt_choose
    {n k i : ℕ} (hn : 0 < n)
    (_ : k ≤ i) (hboundary : i + k < n) :
    hammingInsertionChannelSquare n k i *
        Real.sqrt (n.choose (i + 1) : ℝ) =
      MetricCodes.hammingJacobiEntry n k i *
        Real.sqrt (n.choose i : ℝ) := by
  have hi : i < n := by omega
  have hd : 0 < (n.choose i : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt hi)
  have he : 0 < (n.choose (i + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show i + 1 ≤ n by omega)
  have ha : 0 < (i : ℝ) + 1 := by positivity
  have hb : 0 < (n : ℝ) - (i : ℝ) := by
    exact sub_pos.mpr (by exact_mod_cast hi)
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcross :
      (n.choose i : ℝ) * ((n : ℝ) - (i : ℝ)) =
        (n.choose (i + 1) : ℝ) * ((i : ℝ) + 1) := by
    have h := congrArg (fun z : ℕ => (z : ℝ))
      (Nat.choose_succ_right_eq n i)
    simpa [Nat.cast_sub (Nat.le_of_lt hi)] using h.symm
  have hradical := hammingPositiveRadicalSymmetrization
    (r := (((i : ℝ) - (k : ℝ) + 1) *
      ((n : ℝ) - (i : ℝ) - (k : ℝ))))
    he hd hb ha hN hcross.symm
  unfold hammingInsertionChannelSquare MetricCodes.hammingJacobiEntry
  convert hradical using 1 ; ring_nf

theorem hammingSourceChannelCoefficient_eq_deletion
    {n k L : ℕ} (hn : 0 < n)
    (hkL : k ≤ L) (hLn : L + k ≤ n)
    (source target : Fin (L - k + 1))
    (hadjacent : target.val + 1 = source.val) :
    hammingSourceChannelCoefficient n k L source target =
      hammingDeletionChannelSquare n k (k + target.val) := by
  have hs := source.isLt
  have ht := target.isLt
  have hboundary : k + target.val + k < n := by omega
  have hdimension : 0 < (n.choose (k + target.val) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show k + target.val ≤ n by omega)
  have hroot : Real.sqrt (n.choose (k + target.val) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr hdimension).ne'
  apply mul_right_cancel₀ hroot
  rw [hammingSourceChannelCoefficient_mul_sqrt_choose
    hkL hLn source target]
  have hnot : source.val + 1 ≠ target.val := by omega
  have hdegree : k + source.val = (k + target.val) + 1 := by omega
  simpa [MetricCodes.hammingJacobiMatrix, hnot, hadjacent, hdegree] using
    (hammingDeletionChannelSquare_mul_sqrt_choose
      hn (show k ≤ k + target.val by omega) hboundary).symm

theorem hammingSourceChannelCoefficient_eq_insertion
    {n k L : ℕ} (hn : 0 < n)
    (hkL : k ≤ L) (hLn : L + k ≤ n)
    (source target : Fin (L - k + 1))
    (hadjacent : source.val + 1 = target.val) :
    hammingSourceChannelCoefficient n k L source target =
      hammingInsertionChannelSquare n k (k + source.val) := by
  have hs := source.isLt
  have ht := target.isLt
  have hboundary : k + source.val + k < n := by omega
  have hdimension : 0 < (n.choose (k + target.val) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show k + target.val ≤ n by omega)
  have hroot : Real.sqrt (n.choose (k + target.val) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr hdimension).ne'
  apply mul_right_cancel₀ hroot
  rw [hammingSourceChannelCoefficient_mul_sqrt_choose
    hkL hLn source target]
  have hdegree : k + target.val = (k + source.val) + 1 := by omega
  simpa [MetricCodes.hammingJacobiMatrix, hadjacent, hdegree] using
    (hammingInsertionChannelSquare_mul_sqrt_choose
      hn (show k ≤ k + source.val by omega) hboundary).symm

theorem dot_lowerAt_eq_raiseAt (a : Fin n) (f g : Function n) :
    dot (lowerAt a f) g = dot f (raiseAt a g) := by
  calc
    dot (lowerAt a f) g = dot g (lowerAt a f) :=
      dot_comm _ _
    _ = dot (raiseAt a g) f :=
      (dot_raiseAt_eq_lowerAt a g f).symm
    _ = dot f (raiseAt a g) := dot_comm _ _

theorem sum_dot_twist_raiseAt
    (x : BinaryWord n) (f g : Function n) :
    (∑ a : Fin n, dot f (twist x (raiseAt a g))) =
      dot f (twist x (raise g)) := by
  classical
  unfold dot twist raise
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem sum_dot_twist_lowerAt
    (x : BinaryWord n) (f g : Function n) :
    (∑ a : Fin n, dot f (twist x (lowerAt a g))) =
      dot f (twist x (lower g)) := by
  classical
  unfold dot twist lower
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

def hammingAxisTensor (x : BinaryWord n) (f : Function n) :
    CoordinateFunction n :=
  fun a => hammingAxis x a • f

theorem coordinateDot_deleteChannel_hammingAxisTensor
    (i : ℕ) (x : BinaryWord n) (f g : Function n) :
    coordinateDot (deleteChannel i f)
      (hammingAxisTensor x (twist x g)) =
      ((Real.sqrt (i : ℝ))⁻¹ *
        (Real.sqrt (n : ℝ))⁻¹) *
        dot f (twist x (raise g)) := by
  classical
  unfold coordinateDot deleteChannel hammingAxisTensor
  simp only [dot_smul_left, dot_smul_right,
    hammingAxis, PiLp.toLp_apply]
  change
    (∑ a : Fin n,
      ((Real.sqrt (n : ℝ))⁻¹ * sign (x a)) *
        ((Real.sqrt (i : ℝ))⁻¹ *
          dot (lowerAt a f) (twist x g))) = _
  simp_rw [dot_lowerAt_eq_raiseAt,
    raiseAt_twist, dot_smul_right]
  calc
    (∑ a : Fin n,
      ((Real.sqrt (n : ℝ))⁻¹ * sign (x a)) *
        ((Real.sqrt (i : ℝ))⁻¹ *
          (sign (x a) * dot f (twist x (raiseAt a g))))) =
      ((Real.sqrt (i : ℝ))⁻¹ *
        (Real.sqrt (n : ℝ))⁻¹) *
        (∑ a : Fin n, dot f (twist x (raiseAt a g))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          calc
            ((Real.sqrt (n : ℝ))⁻¹ * sign (x a)) *
                ((Real.sqrt (i : ℝ))⁻¹ *
                  (sign (x a) * dot f (twist x (raiseAt a g)))) =
              ((Real.sqrt (i : ℝ))⁻¹ *
                (Real.sqrt (n : ℝ))⁻¹) *
                  ((sign (x a) * sign (x a)) *
                    dot f (twist x (raiseAt a g))) := by
                      ring
            _ = ((Real.sqrt (i : ℝ))⁻¹ *
                (Real.sqrt (n : ℝ))⁻¹) *
                  dot f (twist x (raiseAt a g)) := by
                    rw [sign_mul_self, one_mul]
    _ = ((Real.sqrt (i : ℝ))⁻¹ *
        (Real.sqrt (n : ℝ))⁻¹) *
        dot f (twist x (raise g)) := by
          rw [sum_dot_twist_raiseAt]

theorem coordinateDot_addChannel_hammingAxisTensor
    (i : ℕ) (x : BinaryWord n) (f g : Function n) :
    coordinateDot (addChannel i f)
      (hammingAxisTensor x (twist x g)) =
      ((Real.sqrt ((n : ℝ) - (i : ℝ)))⁻¹ *
        (Real.sqrt (n : ℝ))⁻¹) *
        dot f (twist x (lower g)) := by
  classical
  unfold coordinateDot addChannel hammingAxisTensor
  simp only [dot_smul_left, dot_smul_right,
    hammingAxis, PiLp.toLp_apply]
  change
    (∑ a : Fin n,
      ((Real.sqrt (n : ℝ))⁻¹ * sign (x a)) *
        ((Real.sqrt ((n : ℝ) - (i : ℝ)))⁻¹ *
          dot (raiseAt a f) (twist x g))) = _
  simp_rw [dot_raiseAt_eq_lowerAt,
    lowerAt_twist, dot_smul_right]
  calc
    (∑ a : Fin n,
      ((Real.sqrt (n : ℝ))⁻¹ * sign (x a)) *
        ((Real.sqrt ((n : ℝ) - (i : ℝ)))⁻¹ *
          (sign (x a) * dot f (twist x (lowerAt a g))))) =
      ((Real.sqrt ((n : ℝ) - (i : ℝ)))⁻¹ *
        (Real.sqrt (n : ℝ))⁻¹) *
        (∑ a : Fin n, dot f (twist x (lowerAt a g))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          calc
            ((Real.sqrt (n : ℝ))⁻¹ * sign (x a)) *
                ((Real.sqrt ((n : ℝ) - (i : ℝ)))⁻¹ *
                  (sign (x a) * dot f (twist x (lowerAt a g)))) =
              ((Real.sqrt ((n : ℝ) - (i : ℝ)))⁻¹ *
                (Real.sqrt (n : ℝ))⁻¹) *
                  ((sign (x a) * sign (x a)) *
                    dot f (twist x (lowerAt a g))) := by
                      ring
            _ = ((Real.sqrt ((n : ℝ) - (i : ℝ)))⁻¹ *
                (Real.sqrt (n : ℝ))⁻¹) *
                  dot f (twist x (lowerAt a g)) := by
                    rw [sign_mul_self, one_mul]
    _ = ((Real.sqrt ((n : ℝ) - (i : ℝ)))⁻¹ *
        (Real.sqrt (n : ℝ))⁻¹) *
        dot f (twist x (lower g)) := by
          rw [sum_dot_twist_lowerAt]

theorem hammingSqrtDivProduct
    {r a b : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (r / (a * b)) =
      (Real.sqrt a)⁻¹ * (Real.sqrt b)⁻¹ * Real.sqrt r := by
  rw [Real.sqrt_div hr, Real.sqrt_mul ha.le]
  field_simp [(Real.sqrt_pos.mpr ha).ne',
    (Real.sqrt_pos.mpr hb).ne']

theorem hammingSourceChannelCoefficient_sqrt_deletion
    {n k L : ℕ} (hn : 0 < n)
    (hkL : k ≤ L) (hLn : L + k ≤ n)
    (source target : Fin (L - k + 1))
    (hadjacent : target.val + 1 = source.val) :
    Real.sqrt (hammingSourceChannelCoefficient n k L source target) =
      (Real.sqrt (n : ℝ))⁻¹ *
        (Real.sqrt (k + source.val : ℝ))⁻¹ *
          Real.sqrt (harmonicCoefficient n k source.val) := by
  have hs := source.isLt
  have hcoefficient : 0 < harmonicCoefficient n k source.val :=
    harmonicCoefficient_pos (by omega) (by omega)
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsreal : 0 < (k + source.val : ℝ) := by
    exact_mod_cast (show 0 < k + source.val by omega)
  have hnum :
      (((k + target.val : ℕ) : ℝ) - (k : ℝ) + 1) *
          ((n : ℝ) - ((k + target.val : ℕ) : ℝ) - (k : ℝ)) =
        harmonicCoefficient n k source.val := by
    have hval : source.val = target.val + 1 := by omega
    rw [hval]
    simp only [harmonicCoefficient, Nat.cast_add, Nat.cast_one]
    ring
  have hden :
      ((k + target.val : ℕ) : ℝ) + 1 =
        ((k + source.val : ℕ) : ℝ) := by
    exact_mod_cast (show k + target.val + 1 = k + source.val by omega)
  rw [hammingSourceChannelCoefficient_eq_deletion
    hn hkL hLn source target hadjacent]
  unfold hammingDeletionChannelSquare
  rw [hnum, hden]
  simpa only [Nat.cast_add] using
    hammingSqrtDivProduct hcoefficient.le hnreal hsreal

theorem hammingSourceChannelCoefficient_sqrt_insertion
    {n k L : ℕ} (hn : 0 < n)
    (hkL : k ≤ L) (hLn : L + k ≤ n)
    (source target : Fin (L - k + 1))
    (hadjacent : source.val + 1 = target.val) :
    Real.sqrt (hammingSourceChannelCoefficient n k L source target) =
      (Real.sqrt (n : ℝ))⁻¹ *
        (Real.sqrt ((n : ℝ) - (k + source.val : ℝ)))⁻¹ *
          Real.sqrt (harmonicCoefficient n k target.val) := by
  have hs := source.isLt
  have ht := target.isLt
  have hcoefficient : 0 < harmonicCoefficient n k target.val :=
    harmonicCoefficient_pos (by omega) (by omega)
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsreal : 0 < (n : ℝ) - (k + source.val : ℝ) := by
    have hdegree : k + source.val < n := by omega
    exact sub_pos.mpr (by exact_mod_cast hdegree)
  have hnum :
      (((k + source.val : ℕ) : ℝ) - (k : ℝ) + 1) *
          ((n : ℝ) - ((k + source.val : ℕ) : ℝ) - (k : ℝ)) =
        harmonicCoefficient n k target.val := by
    have hval : target.val = source.val + 1 := by omega
    rw [hval]
    simp only [harmonicCoefficient, Nat.cast_add, Nat.cast_one]
    ring
  rw [hammingSourceChannelCoefficient_eq_insertion
    hn hkL hLn source target hadjacent]
  unfold hammingInsertionChannelSquare
  rw [hnum]
  simpa only [Nat.cast_add] using
    hammingSqrtDivProduct hcoefficient.le hnreal hsreal

theorem hammingAdjacentChannel_axis_inner
    {n k L : ℕ} (hn : 0 < n)
    (hkL : k ≤ L) (hLn : L + k ≤ n)
    (x : BinaryWord n)
    (target source : Fin (L - k + 1))
    (f h : Function n) (hh : IsHarmonic k h) :
    coordinateDot
      (hammingAdjacentChannel n k L target source f)
      (hammingAxisTensor x (wordHarmonicEmbedding x k target.val h)) =
      Real.sqrt (hammingSourceChannelCoefficient n k L source target) *
        dot f (wordHarmonicEmbedding x k source.val h) := by
  classical
  have hs := source.isLt
  have ht := target.isLt
  by_cases hdelete : target.val + 1 = source.val
  · simp only [hammingAdjacentChannel, hdelete, ↓reduceIte]
    unfold wordHarmonicEmbedding
    rw [coordinateDot_deleteChannel_hammingAxisTensor]
    rw [raise_harmonicEmbedding h target.val (by omega),
      twist_smul, dot_smul_right,
      hammingSourceChannelCoefficient_sqrt_deletion
        hn hkL hLn source target hdelete]
    have hval : target.val + 1 = source.val := hdelete
    rw [hval]
    simp only [Nat.cast_add]
    ring
  · by_cases hadd : source.val + 1 = target.val
    · simp only [hammingAdjacentChannel, hdelete,
        hadd, ↓reduceIte]
      unfold wordHarmonicEmbedding
      rw [coordinateDot_addChannel_hammingAxisTensor]
      have hval : target.val = source.val + 1 := by omega
      rw [hval,
        lower_harmonicEmbedding h hh source.val (by omega),
        twist_smul, dot_smul_right,
        hammingSourceChannelCoefficient_sqrt_insertion
          hn hkL hLn source target hadd]
      rw [hval]
      simp only [Nat.cast_add]
      ring
    · have hzero :=
        hammingSourceChannelCoefficient_eq_zero_of_not_adjacent
          n k L source target (by tauto)
      simp [hammingAdjacentChannel, hdelete, hadd,
        hammingAxisTensor, coordinateDot, dot, hzero]

theorem dot_hammingWindowBasis_apply
    (n k L : ℕ) (Q : HammingWindowIndex n k L)
    (f : Function n) :
    dot (hammingWindowBasis n k L Q) f = f Q.2.val := by
  classical
  unfold dot hammingWindowBasis
  rw [Finset.sum_eq_single Q.2.val]
  · rw [if_pos rfl, one_mul]
  · intro S _ hS
    rw [if_neg hS, zero_mul]
  · simp

theorem hammingAdjacentChannel_restricted_axisDot
    (n k L : ℕ) (x : BinaryWord n)
    (target source : Fin (L - k + 1))
    (f g : Function n)
    (hf : IsLevel (k + source.val) f)
    (hg : IsLevel (k + target.val) g) :
    (∑ a : Fin n,
      ∑ S : Level n (k + target.val),
        hammingAdjacentChannel n k L target source f a S.val *
          (hammingAxis x a * g S.val)) =
      coordinateDot
        (hammingAdjacentChannel n k L target source f)
        (hammingAxisTensor x g) := by
  classical
  unfold coordinateDot
  apply Finset.sum_congr rfl
  intro a _
  simpa [layerDot, layerRestrict, hammingAxisTensor,
    Pi.smul_apply, smul_eq_mul] using
    (dot_eq_layerDot_of_level
      (hammingAdjacentChannel n k L target source f a)
      (hammingAxisTensor x g a)
      (hammingAdjacentChannel_isLevel n k L target source f hf a)
      (hg.smul (hammingAxis x a))).symm

theorem hammingWindowChannelMatrix_transpose_axis_fibre
    {n k L : ℕ} (hn : 0 < n) (hk : 2 * k ≤ n)
    (hkL : k ≤ L) (hLn : L + k ≤ n)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (hunit : ‖v‖ = 1)
    (hv : ∀ i : Fin (L - k + 1), 0 < v i)
    (lam : ℝ) (hlam : 0 < lam)
    (heigen :
      Matrix.toEuclideanLin (MetricCodes.hammingJacobiMatrix n k L) v =
        lam • v)
    (x : BinaryWord n) :
    (hammingWindowChannelMatrix n k L v lam)ᵀ *
      matrixAxisLift (fun a : Fin n => hammingAxis x a)
        (hammingWindowFibreMatrix n k L hk v x) =
      Real.sqrt lam • hammingWindowFibreMatrix n k L hk v x := by
  classical
  ext Q p
  simp only [Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul]
  change
    (∑ z : Fin n × HammingWindowIndex n k L,
      (hammingAdjacentBlockCoefficient n k L v lam z.2.1 Q.1 *
        hammingAdjacentChannel n k L z.2.1 Q.1
          (hammingWindowBasis n k L Q) z.1 z.2.2.val) *
      (hammingAxis x z.1 *
        (hammingFibreAmplitude n k L v z.2.1 *
          wordHarmonicEmbedding x k z.2.1.val
            (harmonicBasisFunction n k hk p) z.2.2.val))) =
      Real.sqrt lam *
        (hammingFibreAmplitude n k L v Q.1 *
          wordHarmonicEmbedding x k Q.1.val
            (harmonicBasisFunction n k hk p) Q.2.val)
  rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_sigma]
  let h : Function n := harmonicBasisFunction n k hk p
  have hh : IsHarmonic k h :=
    harmonicBasisFunction_isHarmonic n k hk p
  calc
    (∑ target : Fin (L - k + 1),
      ∑ S : Level n (k + target.val),
      ∑ a : Fin n,
        (hammingAdjacentBlockCoefficient n k L v lam target Q.1 *
          hammingAdjacentChannel n k L target Q.1
            (hammingWindowBasis n k L Q) a S.val) *
        (hammingAxis x a *
          (hammingFibreAmplitude n k L v target *
            wordHarmonicEmbedding x k target.val h S.val))) =
      ∑ target : Fin (L - k + 1),
        (hammingAdjacentBlockCoefficient n k L v lam target Q.1 *
          hammingFibreAmplitude n k L v target) *
        coordinateDot
          (hammingAdjacentChannel n k L target Q.1
            (hammingWindowBasis n k L Q))
          (hammingAxisTensor x
            (wordHarmonicEmbedding x k target.val h)) := by
          apply Finset.sum_congr rfl
          intro target _
          rw [Finset.sum_comm, ←
            hammingAdjacentChannel_restricted_axisDot
              n k L x target Q.1
              (hammingWindowBasis n k L Q)
              (wordHarmonicEmbedding x k target.val h)
              (isLevel_hammingWindowBasis n k L Q)
              (IsLevel.wordHarmonicEmbedding hh.1 x target.val),
            Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro S _
          ring
    _ = (∑ target : Fin (L - k + 1),
          hammingAdjacentBlockCoefficient n k L v lam target Q.1 *
            hammingFibreAmplitude n k L v target *
              Real.sqrt
                (hammingSourceChannelCoefficient n k L Q.1 target)) *
          dot (hammingWindowBasis n k L Q)
            (wordHarmonicEmbedding x k Q.1.val h) := by
          simp_rw [hammingAdjacentChannel_axis_inner
            hn hkL hLn x _ Q.1
            (hammingWindowBasis n k L Q) h hh]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro target _
          ring
    _ = Real.sqrt lam *
          (hammingFibreAmplitude n k L v Q.1 *
            wordHarmonicEmbedding x k Q.1.val h Q.2.val) := by
          rw [hammingAdjacentBlockCoefficient_amplitude_sum
            hn hkL hLn v hunit hv lam hlam heigen Q.1,
            dot_hammingWindowBasis_apply]
          ring

theorem hammingChannelMatrix_transpose_axis_fibre
    {n k L : ℕ} (hn : 0 < n) (hk : 2 * k ≤ n)
    (hkL : k ≤ L) (hLn : L + k ≤ n)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (hunit : ‖v‖ = 1)
    (hv : ∀ i : Fin (L - k + 1), 0 < v i)
    (lam : ℝ) (hlam : 0 < lam)
    (heigen :
      Matrix.toEuclideanLin (MetricCodes.hammingJacobiMatrix n k L) v =
        lam • v)
    (x : BinaryWord n) :
    (hammingChannelMatrix n k L v lam)ᵀ *
      matrixAxisLift (fun a : Fin n => hammingAxis x a)
        (hammingFibreMatrix n k L hk v x) =
      Real.sqrt lam • hammingFibreMatrix n k L hk v x := by
  classical
  let e := hammingWindowIndexEquiv n k L
  ext i p
  simp only [Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul]
  change
    (∑ z : Fin n × Fin (hammingWindowDimension n k L),
      hammingWindowChannelMatrix n k L v lam
          (z.1, e.symm z.2) (e.symm i) *
        (hammingAxis x z.1 *
          hammingWindowFibreMatrix n k L hk v x
            (e.symm z.2) p)) =
      Real.sqrt lam *
        hammingWindowFibreMatrix n k L hk v x (e.symm i) p
  have hwindow := congrArg
    (fun M : Matrix (HammingWindowIndex n k L)
        (Fin (MetricCodes.hammingFibreDimension n k)) ℝ =>
      M (e.symm i) p)
    (hammingWindowChannelMatrix_transpose_axis_fibre
      hn hk hkL hLn v hunit hv lam hlam heigen x)
  simp only [Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul] at hwindow
  rw [Fintype.sum_prod_type] at hwindow ⊢
  calc
    (∑ a : Fin n,
      ∑ t : Fin (hammingWindowDimension n k L),
        hammingWindowChannelMatrix n k L v lam
            (a, e.symm t) (e.symm i) *
          (hammingAxis x a *
            hammingWindowFibreMatrix n k L hk v x
              (e.symm t) p)) =
      ∑ a : Fin n,
        ∑ T : HammingWindowIndex n k L,
          hammingWindowChannelMatrix n k L v lam
              (a, T) (e.symm i) *
            (hammingAxis x a *
              hammingWindowFibreMatrix n k L hk v x T p) := by
          apply Finset.sum_congr rfl
          intro a _
          exact e.symm.sum_comp
            (fun T : HammingWindowIndex n k L =>
              hammingWindowChannelMatrix n k L v lam
                  (a, T) (e.symm i) *
                (hammingAxis x a *
                  hammingWindowFibreMatrix n k L hk v x T p))
    _ = Real.sqrt lam *
      hammingWindowFibreMatrix n k L hk v x (e.symm i) p :=
        hwindow

theorem matrixAxisLift_mul
    {κ ι ρ σ : Type*} [Fintype ρ]
    (z : κ → ℝ) (A : Matrix ι ρ ℝ) (C : Matrix ρ σ ℝ) :
    matrixAxisLift z (A * C) = matrixAxisLift z A * C := by
  classical
  ext p j
  simp only [matrixAxisLift, Matrix.mul_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem hammingChannelMatrix_transpose_axis_projection
    {n k L : ℕ} (hn : 0 < n) (hk : 2 * k ≤ n)
    (hkL : k ≤ L) (hLn : L + k ≤ n)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (hunit : ‖v‖ = 1)
    (hv : ∀ i : Fin (L - k + 1), 0 < v i)
    (lam : ℝ) (hlam : 0 < lam)
    (heigen :
      Matrix.toEuclideanLin (MetricCodes.hammingJacobiMatrix n k L) v =
        lam • v)
    (x : BinaryWord n) :
    (hammingChannelMatrix n k L v lam)ᵀ *
      matrixAxisLift (fun a : Fin n => hammingAxis x a)
        ((hammingProjectionFamily hk hkL hLn
          v hunit (fun i => (hv i).le)).projection x) =
      Real.sqrt lam •
        ((hammingProjectionFamily hk hkL hLn
          v hunit (fun i => (hv i).le)).projection x) := by
  let A := hammingFibreMatrix n k L hk v x
  change
    (hammingChannelMatrix n k L v lam)ᵀ *
      matrixAxisLift (fun a : Fin n => hammingAxis x a)
        (A * Aᵀ) =
      Real.sqrt lam • (A * Aᵀ)
  rw [matrixAxisLift_mul, ← Matrix.mul_assoc,
    hammingChannelMatrix_transpose_axis_fibre
      hn hk hkL hLn v hunit hv lam hlam heigen x,
    Matrix.smul_mul]

def hammingProjectionGramFeature
    {n k L : ℕ} (hk : 2 * k ≤ n)
    (hkL : k ≤ L) (hLn : L + k ≤ n)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (hunit : ‖v‖ = 1)
    (hv : ∀ i : Fin (L - k + 1), 0 < v i)
    (lam : ℝ) (x : BinaryWord n) :
    EuclideanSpace ℝ
      ((Fin n × Fin (hammingWindowDimension n k L)) ×
        Fin (hammingWindowDimension n k L)) :=
  matrixAxisGramFeature
    (hammingProjectionFamily hk hkL hLn
      v hunit (fun i => (hv i).le))
    (fun (y : BinaryWord n) (a : Fin n) => hammingAxis y a)
    (hammingChannelMatrix n k L v lam)
    (Real.sqrt lam) x

theorem hammingProjectionGramFeature_inner
    {n k L : ℕ} (hn : 0 < n) (hk : 2 * k ≤ n)
    (hkL : k ≤ L) (hLn : L + k ≤ n)
    (v : EuclideanSpace ℝ (Fin (L - k + 1)))
    (hunit : ‖v‖ = 1)
    (hv : ∀ i : Fin (L - k + 1), 0 < v i)
    (lam : ℝ) (hlam : 0 < lam)
    (heigen :
      Matrix.toEuclideanLin (MetricCodes.hammingJacobiMatrix n k L) v =
        lam • v)
    (x y : BinaryWord n) :
    @inner ℝ
      (EuclideanSpace ℝ
        ((Fin n × Fin (hammingWindowDimension n k L)) ×
          Fin (hammingWindowDimension n k L))) _
      (hammingProjectionGramFeature hk hkL hLn
        v hunit hv lam x)
      (hammingProjectionGramFeature hk hkL hLn
        v hunit hv lam y) =
      (MetricCodes.hammingCorrelation x y - lam) *
        (hammingProjectionFamily hk hkL hLn
          v hunit (fun i => (hv i).le)).overlap x y := by
  have hgram := matrixAxisResidual_gram
    (hammingProjectionFamily hk hkL hLn
      v hunit (fun i => (hv i).le))
    (fun (z : BinaryWord n) (a : Fin n) => hammingAxis z a)
    (hammingChannelMatrix n k L v lam)
    (Real.sqrt lam) lam
    (hammingChannelMatrix_transpose_mul
      hn hkL hLn v hv lam hlam heigen)
    (fun z => hammingChannelMatrix_transpose_axis_projection
      hn hk hkL hLn v hunit hv lam hlam heigen z)
    (Real.sq_sqrt hlam.le) x y
  change
    @inner ℝ
      (EuclideanSpace ℝ
        ((Fin n × Fin (hammingWindowDimension n k L)) ×
          Fin (hammingWindowDimension n k L))) _
      (hammingProjectionGramFeature hk hkL hLn
        v hunit hv lam x)
      (hammingProjectionGramFeature hk hkL hLn
        v hunit hv lam y) =
      (MetricCodes.hammingCorrelation x y - lam) *
        (hammingProjectionFamily hk hkL hLn
          v hunit (fun i => (hv i).le)).overlap x y
  have haxis' :
      (∑ a : Fin n, hammingAxis x a * hammingAxis y a) =
        MetricCodes.hammingCorrelation x y := by
    simpa only [PiLp.inner_apply, Real.inner_apply, mul_comm] using
      hammingAxis_inner hn x y
  change
    @inner ℝ
      (EuclideanSpace ℝ
        ((Fin n × Fin (hammingWindowDimension n k L)) ×
          Fin (hammingWindowDimension n k L))) _
      (matrixAxisGramFeature
        (hammingProjectionFamily hk hkL hLn
          v hunit (fun i => (hv i).le))
        (fun (z : BinaryWord n) (a : Fin n) => hammingAxis z a)
        (hammingChannelMatrix n k L v lam)
        (Real.sqrt lam) x)
      (matrixAxisGramFeature
        (hammingProjectionFamily hk hkL hLn
          v hunit (fun i => (hv i).le))
        (fun (z : BinaryWord n) (a : Fin n) => hammingAxis z a)
        (hammingChannelMatrix n k L v lam)
        (Real.sqrt lam) y) = _
  rw [← haxis']
  exact hgram

end Boolean

end

section

open scoped BigOperators
open Finset

def wordSupport {n : ℕ} (x : BinaryWord n) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i = true

@[simp] theorem mem_wordSupport {n : ℕ} (x : BinaryWord n) (i : Fin n) :
    i ∈ wordSupport x ↔ x i = true := by
  simp [wordSupport]

def wordOfSupport {n : ℕ} (s : Finset (Fin n)) : BinaryWord n :=
  fun i => decide (i ∈ s)

@[simp] theorem wordOfSupport_apply {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    wordOfSupport s i = true ↔ i ∈ s := by
  simp [wordOfSupport]

@[simp] theorem wordSupport_wordOfSupport {n : ℕ} (s : Finset (Fin n)) :
    wordSupport (wordOfSupport s) = s := by
  ext i
  simp

@[simp] theorem wordOfSupport_wordSupport {n : ℕ} (x : BinaryWord n) :
    wordOfSupport (wordSupport x) = x := by
  funext i
  cases h : x i <;> simp [wordOfSupport, wordSupport, h]

def binaryWordEquivFinset (n : ℕ) : BinaryWord n ≃ Finset (Fin n) where
  toFun := wordSupport
  invFun := wordOfSupport
  left_inv := wordOfSupport_wordSupport
  right_inv := wordSupport_wordOfSupport

theorem wordOfSupport_injective {n : ℕ} :
    Function.Injective (wordOfSupport (n := n)) :=
  (binaryWordEquivFinset n).symm.injective

theorem binaryWeight_eq_card_wordSupport {n : ℕ} (x : BinaryWord n) :
    binaryWeight x = (wordSupport x).card := by
  rfl

theorem hammingDist_comm {n : ℕ} (x y : BinaryWord n) :
    hammingDist x y = hammingDist y x := by
  unfold hammingDist
  congr 1
  ext i
  simp [ne_comm]

theorem hammingDist_eq_card_support_sdiff {n : ℕ}
    (x y : BinaryWord n) :
    hammingDist x y =
      (wordSupport x \ wordSupport y).card +
      (wordSupport y \ wordSupport x).card := by
  have hsets :
      (Finset.univ.filter fun i => x i ≠ y i) =
        (wordSupport x \ wordSupport y) ∪
        (wordSupport y \ wordSupport x) := by
    ext i
    cases hx : x i <;> cases hy : y i <;>
      simp [wordSupport, hx, hy]
  have hdisj :
      Disjoint (wordSupport x \ wordSupport y)
        (wordSupport y \ wordSupport x) := by
    apply Finset.disjoint_left.mpr
    intro i hxy hyx
    exact (Finset.mem_sdiff.mp hxy).2 (Finset.mem_sdiff.mp hyx).1
  unfold hammingDist
  rw [hsets, Finset.card_union_of_disjoint hdisj]

theorem hammingDist_eq_two_mul_of_binaryWeight_eq {n : ℕ}
    (x y : BinaryWord n) (hweight : binaryWeight x = binaryWeight y) :
    hammingDist x y = 2 * (wordSupport x \ wordSupport y).card := by
  have hcard : (wordSupport x).card = (wordSupport y).card := by
    simpa [binaryWeight_eq_card_wordSupport] using hweight
  have hdiff :
      (wordSupport x \ wordSupport y).card =
        (wordSupport y \ wordSupport x).card :=
    Finset.card_sdiff_comm hcard
  rw [hammingDist_eq_card_support_sdiff, ← hdiff, two_mul]

def johnsonDist {n w : ℕ} (x y : JohnsonSphere n w) : ℕ :=
  (wordSupport (x : BinaryWord n) \ wordSupport (y : BinaryWord n)).card

theorem hammingDist_eq_two_mul_johnsonDist {n w : ℕ}
    (x y : JohnsonSphere n w) :
    hammingDist (x : BinaryWord n) (y : BinaryWord n) =
      2 * johnsonDist x y := by
  apply hammingDist_eq_two_mul_of_binaryWeight_eq
  exact x.property.trans y.property.symm

theorem johnsonDist_eq_weight_sub_inter {n w : ℕ}
    (x y : JohnsonSphere n w) :
    johnsonDist x y =
      w - (wordSupport (x : BinaryWord n) ∩
        wordSupport (y : BinaryWord n)).card := by
  unfold johnsonDist
  rw [Finset.card_sdiff, Finset.inter_comm]
  rw [← binaryWeight_eq_card_wordSupport, x.property]

def binaryTranslate {n : ℕ} (x y : BinaryWord n) : BinaryWord n :=
  fun i => Bool.xor (x i) (y i)

@[simp] theorem binaryTranslate_involutive {n : ℕ} (x y : BinaryWord n) :
    binaryTranslate x (binaryTranslate x y) = y := by
  funext i
  change Bool.xor (x i) (Bool.xor (x i) (y i)) = y i
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

theorem binaryTranslate_injective {n : ℕ} (x : BinaryWord n) :
    Function.Injective (binaryTranslate x) := by
  intro y z h
  have := congrArg (binaryTranslate x) h
  simpa using this

theorem hammingDist_binaryTranslate {n : ℕ} (z x y : BinaryWord n) :
    hammingDist (binaryTranslate z x) (binaryTranslate z y) =
      hammingDist x y := by
  unfold hammingDist
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    binaryTranslate, ne_eq]
  -- PORT: at this pin `simp only` leaves the left filter membership folded; it is unfolded by `simp` first
  simpa using not_congr Bool.xor_right_inj

theorem binaryWeight_binaryTranslate {n : ℕ} (x y : BinaryWord n) :
    binaryWeight (binaryTranslate x y) = hammingDist x y := by
  unfold binaryWeight hammingDist
  congr 1
  ext i
  simp [binaryTranslate]

def weightShell (n w : ℕ) : Finset (BinaryWord n) :=
  Finset.univ.filter fun x => binaryWeight x = w

@[simp] theorem mem_weightShell {n w : ℕ} (x : BinaryWord n) :
    x ∈ weightShell n w ↔ binaryWeight x = w := by
  simp [weightShell]

theorem weightShell_eq_image (n w : ℕ) :
    weightShell n w =
      ((Finset.univ : Finset (Fin n)).powersetCard w).image wordOfSupport := by
  ext x
  constructor
  · intro hx
    have hw : binaryWeight x = w := (mem_weightShell x).mp hx
    refine Finset.mem_image.mpr
      ⟨wordSupport x, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        wordOfSupport_wordSupport x⟩
    simpa [binaryWeight_eq_card_wordSupport] using hw
  · intro hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    apply (mem_weightShell _).mpr
    rw [binaryWeight_eq_card_wordSupport, wordSupport_wordOfSupport]
    exact (Finset.mem_powersetCard.mp hs).2

theorem card_weightShell (n w : ℕ) :
    (weightShell n w).card = n.choose w := by
  rw [weightShell_eq_image, Finset.card_image_of_injective _ wordOfSupport_injective,
    Finset.card_powersetCard]
  simp

def hammingSphere {n : ℕ} (x : BinaryWord n) (r : ℕ) :
    Finset (BinaryWord n) :=
  Finset.univ.filter fun y => hammingDist x y = r

@[simp] theorem mem_hammingSphere {n r : ℕ} (x y : BinaryWord n) :
    y ∈ hammingSphere x r ↔ hammingDist x y = r := by
  simp [hammingSphere]

theorem hammingSphere_eq_image {n : ℕ} (x : BinaryWord n) (r : ℕ) :
    hammingSphere x r = (weightShell n r).image (binaryTranslate x) := by
  ext y
  constructor
  · intro hy
    have hd : hammingDist x y = r := (mem_hammingSphere x y).mp hy
    refine Finset.mem_image.mpr
      ⟨binaryTranslate x y, (mem_weightShell _).mpr ?_,
        binaryTranslate_involutive x y⟩
    simpa [binaryWeight_binaryTranslate] using hd
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    apply (mem_hammingSphere _ _).mpr
    rw [← binaryWeight_binaryTranslate, binaryTranslate_involutive]
    exact (mem_weightShell _).mp hz

theorem card_hammingSphere {n : ℕ} (x : BinaryWord n) (r : ℕ) :
    (hammingSphere x r).card = n.choose r := by
  rw [hammingSphere_eq_image,
    Finset.card_image_of_injective _ (binaryTranslate_injective x),
    card_weightShell]

def localizedCode {n : ℕ} (C : Finset (BinaryWord n))
    (z : BinaryWord n) (w : ℕ) : Finset (BinaryWord n) :=
  C.filter fun x => binaryWeight (binaryTranslate z x) = w

@[simp] theorem mem_localizedCode {n w : ℕ} (C : Finset (BinaryWord n))
    (z x : BinaryWord n) :
    x ∈ localizedCode C z w ↔
      x ∈ C ∧ binaryWeight (binaryTranslate z x) = w := by
  simp [localizedCode]

def translateLocalizedCode {n : ℕ} (C : Finset (BinaryWord n))
    (z : BinaryWord n) (w : ℕ) : Finset (BinaryWord n) :=
  (localizedCode C z w).image (binaryTranslate z)

theorem translateLocalizedCode_subset_weightShell {n w : ℕ}
    (C : Finset (BinaryWord n)) (z : BinaryWord n) :
    translateLocalizedCode C z w ⊆ weightShell n w := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact (mem_weightShell _).mpr ((mem_localizedCode C z x).mp hx).2

theorem card_translateLocalizedCode {n w : ℕ}
    (C : Finset (BinaryWord n)) (z : BinaryWord n) :
    (translateLocalizedCode C z w).card = (localizedCode C z w).card := by
  exact Finset.card_image_of_injective _ (binaryTranslate_injective z)

theorem translateLocalizedCode_isBinaryCode {n d w : ℕ}
    (C : Finset (BinaryWord n)) (z : BinaryWord n)
    (hC : IsBinaryCode d C) :
    IsBinaryCode d (translateLocalizedCode C z w) := by
  intro x hx y hy hxy
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  rw [hammingDist_binaryTranslate]
  apply hC ((mem_localizedCode C z u).mp hu).1
    ((mem_localizedCode C z v).mp hv).1
  intro huv
  exact hxy (congrArg (binaryTranslate z) huv)

theorem localization_double_count {n : ℕ}
    (C : Finset (BinaryWord n)) (w : ℕ) :
    (∑ z : BinaryWord n, (localizedCode C z w).card) =
      C.card * n.choose w := by
  calc
    (∑ z : BinaryWord n, (localizedCode C z w).card) =
        ∑ z : BinaryWord n, ∑ x ∈ C,
          if binaryWeight (binaryTranslate z x) = w then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      change
        (C.filter fun x => binaryWeight (binaryTranslate z x) = w).card =
          ∑ x ∈ C,
            if binaryWeight (binaryTranslate z x) = w then 1 else 0
      exact Finset.card_filter
        (fun x => binaryWeight (binaryTranslate z x) = w) C
    _ = ∑ x ∈ C, ∑ z : BinaryWord n,
          if binaryWeight (binaryTranslate z x) = w then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ x ∈ C, (hammingSphere x w).card := by
      apply Finset.sum_congr rfl
      intro x hx
      calc
        (∑ z : BinaryWord n,
            if binaryWeight (binaryTranslate z x) = w then 1 else 0) =
            (Finset.univ.filter fun z : BinaryWord n =>
              binaryWeight (binaryTranslate z x) = w).card :=
          (Finset.card_filter
            (fun z : BinaryWord n =>
              binaryWeight (binaryTranslate z x) = w)
            Finset.univ).symm
        _ = (hammingSphere x w).card := by
          congr 1
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            mem_hammingSphere, binaryWeight_binaryTranslate]
          rw [hammingDist_comm]
    _ = C.card * n.choose w := by
      simp [card_hammingSphere]

theorem bassalygo_elias_bound {n d w B : ℕ}
    (C : Finset (BinaryWord n)) (hC : IsBinaryCode d C)
    (hB : ∀ D : Finset (BinaryWord n),
      D ⊆ weightShell n w → IsBinaryCode d D → D.card ≤ B) :
    C.card * n.choose w ≤ 2 ^ n * B := by
  calc
    C.card * n.choose w =
        ∑ z : BinaryWord n, (localizedCode C z w).card :=
      (localization_double_count C w).symm
    _ ≤ ∑ _z : BinaryWord n, B := by
      apply Finset.sum_le_sum
      intro z hz
      rw [← card_translateLocalizedCode C z]
      exact hB (translateLocalizedCode C z w)
        (translateLocalizedCode_subset_weightShell C z)
        (translateLocalizedCode_isBinaryCode C z hC)
    _ = 2 ^ n * B := by
      simp

def precedingBinomial (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => n.choose k

theorem choose_monotone_to_half (n : ℕ) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ n / 2) :
    n.choose i ≤ n.choose j := by
  have hi : 2 * i ≤ n := by omega
  have hj' : 2 * j ≤ n := by omega
  rw [← sum_booleanHarmonicDimension n i hi,
    ← sum_booleanHarmonicDimension n j hj']
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

def johnsonAmbientDimension (n a L : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc a L, booleanHarmonicDimension n j

theorem johnsonAmbientDimension_eq (n a L : ℕ)
    (haL : a ≤ L) (hL : L ≤ n / 2) :
    johnsonAmbientDimension n a L =
      n.choose L - precedingBinomial n a := by
  unfold johnsonAmbientDimension
  induction L generalizing a with
  | zero =>
      have ha : a = 0 := by omega
      subst a
      simp [booleanHarmonicDimension, precedingBinomial]
  | succ L ih =>
      by_cases htop : a = L + 1
      · subst a
        simp [booleanHarmonicDimension, precedingBinomial]
      · have ha' : a ≤ L := by omega
        have hhalf : L < n / 2 := by omega
        have hchoose : n.choose L ≤ n.choose (L + 1) :=
          Nat.choose_le_succ_of_lt_half_left hhalf
        have hbase : precedingBinomial n a ≤ n.choose L := by
          cases a with
          | zero => simp [precedingBinomial]
          | succ a =>
              apply choose_monotone_to_half n
              · omega
              · exact hhalf.le
        have hinter :
            Finset.Icc a (L + 1) =
              insert (L + 1) (Finset.Icc a L) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hinter, Finset.sum_insert (by simp),
          ih a ha' hhalf.le, booleanHarmonicDimension_succ]
        exact Nat.sub_add_sub_cancel hchoose hbase

theorem johnsonAmbientDimension_eq_of_fibre (n p q L : ℕ)
    (hpq : p + q ≤ L) (hL : L ≤ n / 2) :
    johnsonAmbientDimension n (p + q) L =
      n.choose L - precedingBinomial n (p + q) :=
  johnsonAmbientDimension_eq n (p + q) L hpq hL

end

end MetricCodes

namespace SpherePacking

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Metric
open scoped ENNReal InnerProductSpace Topology

attribute [-instance]
  CohnElkies.numeralTwoAtLeast
  CohnElkies.euclideanFiniteDimensional
  CohnElkies.euclideanBorelSpace

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

attribute [-instance] MetricCodes.numeralTwoAtLeast in

structure UnitPacking (n : ℕ) where
  centers : Set (Euclidean n)
  separation : centers.Pairwise (fun x y => (2 : ℝ) ≤ dist x y)

def covered {n : ℕ} (P : UnitPacking n) : Set (Euclidean n) :=
  ⋃ x ∈ P.centers, ball x (1 : ℝ)

def unitFiniteDensity {n : ℕ} (P : UnitPacking n) (R : ℝ) : ℝ≥0∞ :=
  volume (covered P ∩ ball (0 : Euclidean n) R) /
    volume (ball (0 : Euclidean n) R)

def upperDensity {n : ℕ} (P : UnitPacking n) : ℝ≥0∞ :=
  Filter.limsup (unitFiniteDensity P) Filter.atTop

def packingConstant (n : ℕ) : ℝ≥0∞ :=
  ⨆ P : UnitPacking n, upperDensity P

end

noncomputable section

set_option autoImplicit false

open Filter Real
open scoped Nat Topology

def factorialLogError (n : ℕ) : ℝ :=
  Real.log (n.factorial : ℝ) / (n : ℝ) - Real.log (n : ℝ) + 1

theorem tendsto_log_natCast_div_natCast :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ))
      atTop (nhds 0) := by
  have h :=
    (Real.tendsto_pow_log_div_mul_add_atTop
      (1 : ℝ) 0 1 (by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h.congr ?_
  intro n
  simp

theorem tendsto_log_two_mul_natCast_div_natCast :
    Tendsto (fun n : ℕ =>
      Real.log (2 * (n : ℝ)) / (n : ℝ)) atTop (nhds 0) := by
  have hc := tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)
  have hs := hc.add tendsto_log_natCast_div_natCast
  have heq :
      (fun n : ℕ =>
        Real.log 2 / (n : ℝ) + Real.log (n : ℝ) / (n : ℝ)) =ᶠ[atTop]
      (fun n : ℕ => Real.log (2 * (n : ℝ)) / (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hn)
    rw [Real.log_mul (by norm_num) hn', add_div]
  simpa using hs.congr' heq

theorem tendsto_log_stirlingSeq_div_natCast :
    Tendsto
      (fun n : ℕ => Real.log (Stirling.stirlingSeq n) / (n : ℝ))
      atTop (nhds 0) := by
  have hlog :
      Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n))
        atTop (nhds (Real.log (Real.sqrt Real.pi))) :=
    (Real.continuousAt_log (by positivity)).tendsto.comp
      Stirling.tendsto_stirlingSeq_sqrt_pi
  have hinv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa [div_eq_mul_inv] using hlog.mul hinv

theorem factorialLogError_eq (n : ℕ) (hn : n ≠ 0) :
    factorialLogError n =
      Real.log (Stirling.stirlingSeq n) / (n : ℝ) +
        (1 / 2 : ℝ) * Real.log (2 * (n : ℝ)) / (n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have he : Real.exp (1 : ℝ) ≠ 0 := (Real.exp_pos 1).ne'
  have hst := Stirling.log_stirlingSeq_formula n
  rw [Real.log_div hn' he, Real.log_exp] at hst
  have hlog : Real.log ((n : ℝ) * 2) = Real.log (2 * (n : ℝ)) := by
    rw [mul_comm]
  unfold factorialLogError
  field_simp [hn']
  nlinarith [hst, hlog]

theorem tendsto_factorialLogError :
    Tendsto factorialLogError atTop (nhds 0) := by
  have hhalf :=
    tendsto_log_two_mul_natCast_div_natCast.const_mul (1 / 2 : ℝ)
  have hsum := tendsto_log_stirlingSeq_div_natCast.add hhalf
  have heq :
      (fun n : ℕ =>
        Real.log (Stirling.stirlingSeq n) / (n : ℝ) +
          (1 / 2 : ℝ) * (Real.log (2 * (n : ℝ)) / (n : ℝ))) =ᶠ[atTop]
        factorialLogError := by
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    rw [factorialLogError_eq n hn]
    ring
  simpa using hsum.congr' heq

theorem scaled_log_factorial_identity (m n : ℕ)
    (hm : m ≠ 0) (hn : n ≠ 0) :
    Real.log (m.factorial : ℝ) / (n : ℝ) -
        ((m : ℝ) / (n : ℝ)) * Real.log (n : ℝ) =
      ((m : ℝ) / (n : ℝ)) *
        (factorialLogError m + Real.log ((m : ℝ) / (n : ℝ)) - 1) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [Real.log_div hm' hn']
  unfold factorialLogError
  field_simp [hm', hn']
  ring_nf

theorem tendsto_scaled_log_factorial_sub
    (k : ℕ → ℕ) (u : ℝ)
    (hk : Tendsto k atTop atTop)
    (hratio : Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ))
      atTop (nhds u))
    (hu : u ≠ 0) :
    Tendsto
      (fun n : ℕ =>
        Real.log ((k n).factorial : ℝ) / (n : ℝ) -
          ((k n : ℝ) / (n : ℝ)) * Real.log (n : ℝ))
      atTop (nhds (u * Real.log u - u)) := by
  have herror :
      Tendsto (fun n : ℕ => factorialLogError (k n))
        atTop (nhds 0) :=
    tendsto_factorialLogError.comp hk
  have hlog :
      Tendsto (fun n : ℕ => Real.log ((k n : ℝ) / (n : ℝ)))
        atTop (nhds (Real.log u)) :=
    (Real.continuousAt_log hu).tendsto.comp hratio
  have hproduct :=
    hratio.mul ((herror.add hlog).sub (tendsto_const_nhds (x := (1 : ℝ))))
  have heq :
      (fun n : ℕ =>
        ((k n : ℝ) / (n : ℝ)) *
          (factorialLogError (k n) +
            Real.log ((k n : ℝ) / (n : ℝ)) - 1)) =ᶠ[atTop]
      (fun n : ℕ =>
        Real.log ((k n).factorial : ℝ) / (n : ℝ) -
          ((k n : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) := by
    filter_upwards [hk.eventually (eventually_ne_atTop (0 : ℕ)),
      eventually_ne_atTop (0 : ℕ)] with n hkn hn
    exact (scaled_log_factorial_identity (k n) n hkn hn).symm
  simpa only [zero_add, mul_sub, mul_one] using hproduct.congr' heq

theorem log_add_choose_div_eq (a b n : ℕ) :
    Real.log (((a + b).choose a : ℝ)) / (n : ℝ) =
      Real.log ((a + b).factorial : ℝ) / (n : ℝ) -
        Real.log (a.factorial : ℝ) / (n : ℝ) -
        Real.log (b.factorial : ℝ) / (n : ℝ) := by
  rw [Nat.cast_add_choose ℝ]
  rw [Real.log_div (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  ring

theorem tendsto_log_add_choose_div
    (k l : ℕ → ℕ) (u v : ℝ)
    (hk : Tendsto k atTop atTop)
    (hl : Tendsto l atTop atTop)
    (hku : Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ))
      atTop (nhds u))
    (hlv : Tendsto (fun n : ℕ => (l n : ℝ) / (n : ℝ))
      atTop (nhds v))
    (hu : 0 < u) (hv : 0 < v) :
    Tendsto
      (fun n : ℕ =>
        Real.log (((k n + l n).choose (k n) : ℝ)) / (n : ℝ))
      atTop
      (nhds ((u + v) * Real.log (u + v) -
        u * Real.log u - v * Real.log v)) := by
  have hsum : Tendsto (fun n : ℕ => k n + l n) atTop atTop := by
    apply tendsto_atTop_mono (f := k)
    · intro n
      omega
    · exact hk
  have hsumratio :
      Tendsto (fun n : ℕ => ((k n + l n : ℕ) : ℝ) / (n : ℝ))
        atTop (nhds (u + v)) := by
    simpa only [Nat.cast_add, add_div] using hku.add hlv
  have htotal :=
    tendsto_scaled_log_factorial_sub (fun n => k n + l n)
      (u + v) hsum hsumratio (ne_of_gt (add_pos hu hv))
  have hfirst := tendsto_scaled_log_factorial_sub k u hk hku hu.ne'
  have hsecond := tendsto_scaled_log_factorial_sub l v hl hlv hv.ne'
  have hcomb := (htotal.sub hfirst).sub hsecond
  have heq :
      (fun n : ℕ =>
        (Real.log ((k n + l n).factorial : ℝ) / (n : ℝ) -
          (((k n + l n : ℕ) : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) -
          (Real.log ((k n).factorial : ℝ) / (n : ℝ) -
            ((k n : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) -
          (Real.log ((l n).factorial : ℝ) / (n : ℝ) -
            ((l n : ℝ) / (n : ℝ)) * Real.log (n : ℝ))) =ᶠ[atTop]
  (fun n : ℕ =>
        Real.log (((k n + l n).choose (k n) : ℝ)) / (n : ℝ)) := by
    apply Eventually.of_forall
    intro n
    change _ = Real.log (((k n + l n).choose (k n) : ℝ)) / (n : ℝ)
    rw [log_add_choose_div_eq]
    push_cast
    ring
  have hlimit :
      ((u + v) * Real.log (u + v) - (u + v)) -
          (u * Real.log u - u) - (v * Real.log v - v) =
        (u + v) * Real.log (u + v) -
          u * Real.log u - v * Real.log v := by
    ring
  rw [← hlimit]
  exact hcomb.congr' heq

end

end SpherePacking
