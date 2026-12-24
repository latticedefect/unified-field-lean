import Vendor.Whole.Dec23.QueensKerr.CellRotations
import Vendor.Whole.Dec18.TurokCmHartnollMp.IcosianCorners
import Vendor.Nov22.HeckeTouch

/-!
# The Hecke operator at 3 on the icosians, and its gap

The cell's quaternion algebra `(φ − 3, 3φ)` is ramified at `3` (`HorizonMap.lean`); exchanging that place with its split real place gives the
icosians `(−1, −1)` over `ℚ(√5)` (Čerednik–Drinfeld, cited), for which `3` is unramified with residue field `𝔽₉`. There the Hecke operator at
`3` has degree `N(3) + 1 = 10`.

* **The ten neighbours** (`nbr`): `1 + u` for ten units `u` of trace `1`, sixth roots of unity, each of reduced norm `3` (`nbr_nrd`),
  pairwise inequivalent under the units (`nbr_inequiv`). The cell's `h = 1 + c` (`CellRotations.lean`) has the same form: `1 + ζ₆` has
  norm `3` and turns by `π/6`. That the ten are all the neighbours, `1200 = 120 · 10` icosians of norm `3`, is Eichler's count
  (cited; enumerated in `scratch/icosian_t3.sage`).
* **The classes of level `p`**: for a prime above `p` with `φ ≡ r`, the icosians reduce to `2 × 2` matrices over `𝔽_p` (`Level.red`; `r` a
  root of `x² − x − 1` and `J² = −1`, `Level.valid`), and the classes of Eichler orders of that level are the orbits of the 120 units on
  the projective line (`RH.LevelJoin`, cited), here computed (`lvP_orbits`).
* **The operator** (`lvP_counts`): from every point of a class the ten neighbours fall into the classes with the counts `T_p`, the
  same from every point of the class, so the operator is well defined on classes.
* **Half-step families at `q = 9`** (`fam31`, `fam41`, `fam61`): row sums `10`, balanced for the class sizes, with Ramanujan's bound
  `|λ| ≤ 2√9 = 6` on the matter (`ramanujan31`, `ramanujan41`, `ramanujan61`).
* **The matter** (`matter31`, `matter41`, `matter61`): eigenvalues `2`, `−4`, and the golden pair `−√5 φ`, `−√5/φ`, the roots of
  `x² + 5x + 5`. These are the Hecke eigenvalues at the prime `3` of the Hilbert modular forms of levels `31`, `41`, `61` over `ℚ(√5)`
  (LMFDB `2.2.5.1-31.1-a`, `-41.1-a`, `-61.1-a`, checked against the database, not in Lean).
* **The gap** (`gap31`, `gap41`, `gap61`): through `RH.HeckeTouch` every matter eigenvalue is `6 cos θ` at a real angle and stays at
  least `(√9 − 1)² = 4` below the vacuum `10 = 6 cosh η₉`.

On the proof path: the icosian levels as half-step families with their Ramanujan bound proved, the input that `RH.TowerDoors` takes as
cited, and the gap of `RH.BoostRotation` and `RH.HeckeTouch` at the prime `3` of the cell.
-/

set_option autoImplicit false

namespace RH.QueensKerr

open GoldenIcosian YangMills RH.TouchStep

/-! ## The ten neighbours at 3 -/

/-- Ten units of trace `1` (real part `½`), sixth roots of unity, in doubled coordinates `(a, b) = (a + bφ)/2`. -/
def nbrUnits : List Q8 :=
  [⟨(1, 0), (1, 0), (1, 0), (1, 0)⟩,
    ⟨(1, 0), (1, 0), (1, 0), (-1, 0)⟩,
    ⟨(1, 0), (1, 0), (-1, 0), (1, 0)⟩,
    ⟨(1, 0), (1, 0), (-1, 0), (-1, 0)⟩,
    ⟨(1, 0), (1, -1), (0, 0), (0, 1)⟩,
    ⟨(1, 0), (1, -1), (0, 0), (0, -1)⟩,
    ⟨(1, 0), (0, 1), (1, -1), (0, 0)⟩,
    ⟨(1, 0), (0, 1), (-1, 1), (0, 0)⟩,
    ⟨(1, 0), (0, 0), (0, 1), (1, -1)⟩,
    ⟨(1, 0), (0, 0), (0, 1), (-1, 1)⟩]

/-- **The neighbours at 3**: `1 + u`. -/
def nbr : List Q8 := nbrUnits.map fun u => ⟨u.x0 + one, u.x1, u.x2, u.x3⟩

/-- Conjugation in doubled coordinates. -/
def cnj (p : Q8) : Q8 := ⟨p.x0, -p.x1, -p.x2, -p.x3⟩

/-- Three times an icosian. -/
def tri (p : Q8) : Q8 := ⟨p.x0 + p.x0 + p.x0, p.x1 + p.x1 + p.x1, p.x2 + p.x2 + p.x2, p.x3 + p.x3 + p.x3⟩

/-- The ten `u` are units of trace `1`, and each `1 + u` has reduced norm `3` (`nrdRaw` is four times the norm). -/
theorem nbr_nrd : (nbrUnits.all fun u => units.contains u && u.x0 == (1, 0)) = true ∧
    (nbr.all fun a => a.nrdRaw == (12, 0)) = true := by decide +kernel

/-- **The ten are pairwise inequivalent**: no `a b⁻¹ = a b̄/3` with `a ≠ b` is a unit. -/
theorem nbr_inequiv : (nbr.all fun a => nbr.all fun b => a == b ||
    units.all fun v => RH.IcosianCorners.imul a (cnj b) != tri v) = true ∧ nbr.Nodup := by decide +kernel

/-! ## Reduction modulo a prime of degree one -/

/-- A prime above `p` of degree one, `φ ≡ r`, a splitting `i ↦ [[0, −1], [1, 0]]`, `j ↦ [[ja, jb], [jb, −ja]]`, and the class of
every point of `P¹(𝔽_p)` (`0, …, p − 1` and `∞ = p`) with a representative of each class. -/
structure Level where
  p : ℕ
  r : ℕ
  ja : ℕ
  jb : ℕ
  cls : List ℕ
  rep : List ℕ

namespace Level

variable (L : Level)

/-- `r` is a root of `x² − x − 1` and `J² = −1` modulo `p`: the reduction is a ring homomorphism. -/
def valid : Bool := (L.r * L.r + L.p - L.r - 1) % L.p == 0 && (L.ja * L.ja + L.jb * L.jb + 1) % L.p == 0

/-- `(a + bφ)/2` modulo the prime. -/
def redZ (z : Z2) : ℕ := (((z.1 + z.2 * (L.r : ℤ)) * (((L.p + 1) / 2 : ℕ) : ℤ)) % (L.p : ℤ)).toNat

/-- The `2 × 2` matrix of an icosian modulo the prime, `(m₀₀, m₀₁, m₁₀, m₁₁)`. -/
def red (q : Q8) : ℕ × ℕ × ℕ × ℕ :=
  let x0 := L.redZ q.x0; let x1 := L.redZ q.x1; let x2 := L.redZ q.x2; let x3 := L.redZ q.x3
  ((x0 + x2 * L.ja + x3 * (L.p - L.jb)) % L.p, (L.p - x1 + x2 * L.jb + x3 * L.ja) % L.p,
    (x1 + x2 * L.jb + x3 * L.ja) % L.p, (x0 + x2 * (L.p - L.ja) + x3 * L.jb) % L.p)

/-- Inverse modulo `p` by Fermat. -/
def pinv (x : ℕ) : ℕ := x ^ (L.p - 2) % L.p

/-- The action of a matrix on `P¹(𝔽_p)`, with `∞ = p`. -/
def act (m : ℕ × ℕ × ℕ × ℕ) (k : ℕ) : ℕ :=
  if k = L.p then (if m.2.2.1 % L.p = 0 then L.p else m.1 * L.pinv m.2.2.1 % L.p)
  else
    let den := (m.2.2.1 * k + m.2.2.2) % L.p
    if den = 0 then L.p else (m.1 * k + m.2.1) % L.p * L.pinv den % L.p

def clsOf (k : ℕ) : ℕ := L.cls.getD k 0

/-- The class labels are invariant under the 120 units. -/
def invariant : Bool := units.all fun u => (List.range (L.p + 1)).all fun k => L.clsOf (L.act (L.red u) k) == L.clsOf k

/-- Every point is reached by a unit from the representative of its class. -/
def transitive : Bool :=
  (List.range (L.p + 1)).all fun k => units.any fun u => L.act (L.red u) (L.rep.getD (L.clsOf k) 0) == k

/-- The number of points in class `i`. -/
def classSize (i : ℕ) : ℕ := ((List.range (L.p + 1)).filter fun k => L.clsOf k == i).length

/-- From every point `k`, the number of the ten neighbours landing in class `j` is `T (class of k) j`. -/
def countsAgree (T : List (List ℕ)) : Bool :=
  (List.range (L.p + 1)).all fun k => (List.range L.rep.length).all fun j =>
    (nbr.filter fun a => L.clsOf (L.act (L.red a) k) == j).length == (T.getD (L.clsOf k) []).getD j 0

end Level

/-! ### Level `31`: `φ ↦ 13`, `J = [[4, 13], [13, −4]]` -/

/-- The splitting of the icosians modulo the prime above `31` with `φ ≡ 13`. -/
def lv31 : Level := ⟨31, 13, 4, 13, [0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0], [0, 1]⟩

theorem lv31_valid : lv31.valid = true := by decide +kernel

/-- **The classes of level `31`** are the orbits of the icosian units: the labels are invariant, every point of a class is reached from
its representative, and the classes have 20, 12 points. -/
theorem lv31_orbits : lv31.invariant = true ∧ lv31.transitive = true ∧
    (List.range 2).map lv31.classSize = [20, 12] := by decide +kernel

/-- **The operator at 3 on level `31`**: from every point of class `i` the ten neighbours land 7, 3; 5, 5
times in the classes. -/
theorem lv31_counts : lv31.countsAgree [[7, 3], [5, 5]] = true := by decide +kernel

/-- The Brandt matrix at 3 of level `31`. -/
def T31 : Fin 2 → Fin 2 → ℕ := ![![7, 3], ![5, 5]]

/-- The classes' sizes, proportional to their masses. -/
def size31 : Fin 2 → ℝ := ![20, 12]

/-- **Level `31` is a half-step family at `q = 9`**: ten neighbours from every class, balanced for the sizes. -/
def fam31 : HalfStepFamily (Fin 2) where
  q := 9
  count := T31
  mass := size31
  mass_pos := by intro i; fin_cases i <;> norm_num [size31]
  ward := by decide
  balance := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [size31, T31]

/-! ### Level `41`: `φ ↦ 7`, `J = [[0, 9], [9, −0]]` -/

/-- The splitting of the icosians modulo the prime above `41` with `φ ≡ 7`. -/
def lv41 : Level := ⟨41, 7, 0, 9, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 4]⟩

theorem lv41_valid : lv41.valid = true := by decide +kernel

/-- **The classes of level `41`** are the orbits of the icosian units: the labels are invariant, every point of a class is reached from
its representative, and the classes have 30, 12 points. -/
theorem lv41_orbits : lv41.invariant = true ∧ lv41.transitive = true ∧
    (List.range 2).map lv41.classSize = [30, 12] := by decide +kernel

/-- **The operator at 3 on level `41`**: from every point of class `i` the ten neighbours land 6, 4; 10, 0
times in the classes. -/
theorem lv41_counts : lv41.countsAgree [[6, 4], [10, 0]] = true := by decide +kernel

/-- The Brandt matrix at 3 of level `41`. -/
def T41 : Fin 2 → Fin 2 → ℕ := ![![6, 4], ![10, 0]]

/-- The classes' sizes, proportional to their masses. -/
def size41 : Fin 2 → ℝ := ![30, 12]

/-- **Level `41` is a half-step family at `q = 9`**: ten neighbours from every class, balanced for the sizes. -/
def fam41 : HalfStepFamily (Fin 2) where
  q := 9
  count := T41
  mass := size41
  mass_pos := by intro i; fin_cases i <;> norm_num [size41]
  ward := by decide
  balance := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [size41, T41]

/-! ### Level `61`: `φ ↦ 18`, `J = [[0, 11], [11, −0]]` -/

/-- The splitting of the icosians modulo the prime above `61` with `φ ≡ 18`. -/
def lv61 : Level := ⟨61, 18, 0, 11, [0, 0, 1, 0, 1, 0, 2, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 2, 0, 0, 1, 0, 1, 2, 1, 2, 1, 1, 2, 1, 2, 1, 0, 1, 0, 0, 2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 2, 2, 0, 1, 2, 0, 1, 0, 1, 0, 0], [0, 2, 6]⟩

theorem lv61_valid : lv61.valid = true := by decide +kernel

/-- **The classes of level `61`** are the orbits of the icosian units: the labels are invariant, every point of a class is reached from
its representative, and the classes have 30, 20, 12 points. -/
theorem lv61_orbits : lv61.invariant = true ∧ lv61.transitive = true ∧
    (List.range 3).map lv61.classSize = [30, 20, 12] := by decide +kernel

/-- **The operator at 3 on level `61`**: from every point of class `i` the ten neighbours land 4, 4, 2; 6, 1, 3; 5, 5, 0
times in the classes. -/
theorem lv61_counts : lv61.countsAgree [[4, 4, 2], [6, 1, 3], [5, 5, 0]] = true := by decide +kernel

/-- The Brandt matrix at 3 of level `61`. -/
def T61 : Fin 3 → Fin 3 → ℕ := ![![4, 4, 2], ![6, 1, 3], ![5, 5, 0]]

/-- The classes' sizes, proportional to their masses. -/
def size61 : Fin 3 → ℝ := ![30, 20, 12]

/-- **Level `61` is a half-step family at `q = 9`**: ten neighbours from every class, balanced for the sizes. -/
def fam61 : HalfStepFamily (Fin 3) where
  q := 9
  count := T61
  mass := size61
  mass_pos := by intro i; fin_cases i <;> norm_num [size61]
  ward := by decide
  balance := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [size61, T61]

/-! ## Ramanujan's bound -/

theorem ramanujan31 : fam31.Ramanujan := by
  intro u hu
  simp only [fam31, T31, size31, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hu ⊢
  have h1 : u 1 = -(5 / 3) * u 0 := by linarith
  rw [h1]; push_cast
  nlinarith [sq_nonneg (u 0)]

theorem ramanujan41 : fam41.Ramanujan := by
  intro u hu
  simp only [fam41, T41, size41, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hu ⊢
  have h1 : u 1 = -(5 / 2) * u 0 := by linarith
  rw [h1]; push_cast
  nlinarith [sq_nonneg (u 0)]

theorem ramanujan61 : fam61.Ramanujan := by
  intro u hu
  simp only [fam61, T61, size61, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hu ⊢
  have h2 : u 2 = -(5 / 2) * u 0 - (5 / 3) * u 1 := by linarith
  rw [h2]; push_cast
  nlinarith [sq_nonneg (u 0 + 280 / 681 * u 1), sq_nonneg (u 1)]

/-! ## The matter -/

/-- **Level 31**: the matter is the eigenvalue `2`, on `(3, −5)`. -/
theorem matter31 : (∀ i, ∑ j, (fam31.count i j : ℝ) * (![3, -5] : Fin 2 → ℝ) j = 2 * (![3, -5] : Fin 2 → ℝ) i) ∧
    ∑ i, fam31.mass i * (![3, -5] : Fin 2 → ℝ) i = 0 := by
  constructor
  · intro i; fin_cases i <;> simp [fam31, T31, Fin.sum_univ_two] <;> norm_num
  · simp [fam31, size31, Fin.sum_univ_two]; norm_num

/-- **Level 41**: the matter is the eigenvalue `−4`, on `(2, −5)`. -/
theorem matter41 : (∀ i, ∑ j, (fam41.count i j : ℝ) * (![2, -5] : Fin 2 → ℝ) j = -4 * (![2, -5] : Fin 2 → ℝ) i) ∧
    ∑ i, fam41.mass i * (![2, -5] : Fin 2 → ℝ) i = 0 := by
  constructor
  · intro i; fin_cases i <;> simp [fam41, T41, Fin.sum_univ_two] <;> norm_num
  · simp [fam41, size41, Fin.sum_univ_two]; norm_num

/-- `T² + 5T + 5` at level 61 is `5/2` times the projection on the vacuum: it kills the matter. -/
theorem T61_relation (u : Fin 3 → ℝ) (i : Fin 3) :
    ∑ j, (fam61.count i j : ℝ) * ∑ k, (fam61.count j k : ℝ) * u k + 5 * ∑ j, (fam61.count i j : ℝ) * u j + 5 * u i
      = 5 / 2 * ∑ k, fam61.mass k * u k := by
  fin_cases i <;> simp [fam61, T61, size61, Fin.sum_univ_three] <;> ring

/-- **Level 61**: every matter eigenvalue is a root of `x² + 5x + 5`, that is `−√5 φ` or `−√5/φ`. -/
theorem matter61 {v : Fin 3 → ℝ} {lam : ℝ} (hv : ∀ i, ∑ j, (fam61.count i j : ℝ) * v j = lam * v i)
    (hperp : ∑ i, fam61.mass i * v i = 0) (hne : v ≠ 0) :
    lam ^ 2 + 5 * lam + 5 = 0 ∧ (lam = -(√5 * Real.goldenRatio) ∨ lam = -(√5 * Real.goldenRatio⁻¹)) := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
  have key := T61_relation v i
  rw [hperp, mul_zero] at key
  simp only [hv] at key
  have e : ∑ j, (fam61.count i j : ℝ) * (lam * v j) = lam * (lam * v i) := by
    rw [← hv i, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e] at key
  have hq : lam ^ 2 + 5 * lam + 5 = 0 := by
    have : (lam ^ 2 + 5 * lam + 5) * v i = 0 := by linear_combination key
    exact (mul_eq_zero.1 this).resolve_right hi
  refine ⟨hq, ?_⟩
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hf : (lam + √5 * Real.goldenRatio) * (lam + √5 * Real.goldenRatio⁻¹) = 0 := by
    rw [Real.inv_goldenRatio, Real.goldenRatio, Real.goldenConj]
    linear_combination hq + (lam + (√5 ^ 2 + 4) / 4) * h5
  rcases mul_eq_zero.1 hf with h | h
  · left; linarith
  · right; linarith

/-! ## The gap -/

/-- **The gap at level 31**: the matter `2` is `6 cos θ` at a real angle, and it stays `(√9 − 1)² = 4` below the vacuum's touch. -/
theorem gap31 : (∃ θ : ℝ, (2 : ℝ) = 2 * √(fam31.q : ℝ) * Real.cos θ) ∧
    2 * √(fam31.q : ℝ) * (Real.cosh (touch ((fam31.q : ℝ) + 1)) - 1) ≤ 2 * √(fam31.q : ℝ) * Real.cosh (touch ((fam31.q : ℝ) + 1)) - |(2 : ℝ)| ∧
    (√(fam31.q : ℝ) - 1) ^ 2 = 4 := by
  have hne : (![3, -5] : Fin 2 → ℝ) ≠ 0 := fun h => by simpa using congrFun h 0
  refine ⟨RH.HeckeTouch.cusp_real_angle_vendored fam31 (by norm_num [fam31]) ramanujan31 _ 2 matter31.1 matter31.2 hne,
    RH.HeckeTouch.cusp_gap_to_touch fam31 ramanujan31 _ 2 matter31.1 matter31.2 hne, ?_⟩
  simp [fam31, show √(9 : ℝ) = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; norm_num

/-- **The gap at level 41**: the matter `−4` is `6 cos θ`, and stays `4` below the touch. -/
theorem gap41 : (∃ θ : ℝ, (-4 : ℝ) = 2 * √(fam41.q : ℝ) * Real.cos θ) ∧
    2 * √(fam41.q : ℝ) * (Real.cosh (touch ((fam41.q : ℝ) + 1)) - 1) ≤ 2 * √(fam41.q : ℝ) * Real.cosh (touch ((fam41.q : ℝ) + 1)) - |(-4 : ℝ)| := by
  have hne : (![2, -5] : Fin 2 → ℝ) ≠ 0 := fun h => by simpa using congrFun h 0
  exact ⟨RH.HeckeTouch.cusp_real_angle_vendored fam41 (by norm_num [fam41]) ramanujan41 _ _ matter41.1 matter41.2 hne,
    RH.HeckeTouch.cusp_gap_to_touch fam41 ramanujan41 _ _ matter41.1 matter41.2 hne⟩

/-- **The gap at level 61**: every matter eigenvalue is `6 cos θ` at a real angle and stays `4` below the touch. -/
theorem gap61 {v : Fin 3 → ℝ} {lam : ℝ} (hv : ∀ i, ∑ j, (fam61.count i j : ℝ) * v j = lam * v i)
    (hperp : ∑ i, fam61.mass i * v i = 0) (hne : v ≠ 0) :
    (∃ θ : ℝ, lam = 2 * √(fam61.q : ℝ) * Real.cos θ) ∧
    2 * √(fam61.q : ℝ) * (Real.cosh (touch ((fam61.q : ℝ) + 1)) - 1) ≤ 2 * √(fam61.q : ℝ) * Real.cosh (touch ((fam61.q : ℝ) + 1)) - |lam| :=
  ⟨RH.HeckeTouch.cusp_real_angle_vendored fam61 (by norm_num [fam61]) ramanujan61 v lam hv hperp hne,
    RH.HeckeTouch.cusp_gap_to_touch fam61 ramanujan61 v lam hv hperp hne⟩

end RH.QueensKerr
