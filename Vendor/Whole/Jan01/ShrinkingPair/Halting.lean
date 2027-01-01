import Vendor.Whole.Jan01.ShrinkingPair.FiveBodies
import OAI.MathematicalPhysics.NewtonianGravity.Four.NewtonianHaltingProbability
import Mathlib.Computability.Halting

/-!
# The chance that six bodies last is a number no computer can work out

Tom, 2027-01-01: "does this solve the halting problem". No: it shows that gravity is as hard as that problem. Six or more equal bodies start at random, with Gaussian places and speeds, and the question is the chance that they are still all there after one unit of time.

* **`gaussian_halting_probability`**: that chance is the halting probability of a universal machine: the chance that a program written by coin tosses stops. OpenAI's theorem (Paper IV of family 391), compiled here.
* **`newton_solves_halting`**: so a computer that could work out this number to any accuracy asked for would decide which programs stop. **`survival_not_computable`**: by Turing's theorem (Mathlib's `ComputablePred.halting_problem`) there is none.
* **`survival_irrational`**, `survival_mem`: the chance is not a fraction, and it lies strictly between `0` and `1`.
* **`computable_iff_five`**: for two or more bodies, the number can be computed exactly when there are at most five. Up to five it is `1` (`survival_eq_one`, from `almost_every_motion_lasts`).
* **`known_from_below`**: a computer can list every binary fraction below the number. So it can come as close as it likes from below, and it never knows how close it is.
* **`end_not_computable_from_start`**: with positive chance six bodies fly off at a time that no program can work out, even when it is given the exact start. OpenAI's theorem that this time is random relative to the start (`gaussian_random_lifetimes`), in one step.
* `chance_not_computable`: the same for every universal machine (Chaitin). `computableReal_iff`: "computable" here is the same as in OpenAI's files.

**Whose proof.** The theorem on gravity is OpenAI's (openai/math at `a2bbc6fd79ca`, Apache-2.0), and so are the two steps of Chaitin's argument (`Codes.compile`, `Codes.decide_halts`). New here: the join to Mathlib's computable functions and halting problem, the irrationality, and the threshold at five.

**Triviality check.** That a halting probability is not computable is Chaitin's theorem of 1975. That this chance is one is the whole content, and it is OpenAI's.

**Not here.** Whether a program can decide, from six given starts, if those six last. The joins to the halting problem are for equal masses and the time `1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.Halting

open Set Filter Topology MeasureTheory
open RH.SixBodies (V Config Phase Mass IsNewtonianMotion)

/-! ## 1. OpenAI's statement -/

/-- A prefix-free partial function with a recursively enumerable graph.
The code of a program is the list of its bits as natural numbers. -/
structure PrefixMachine where
  outputs : List Bool → ℕ → Prop
  enumerable : REPred fun n => ∃ (p : List Bool) (i : ℕ),
    Encodable.encode (p.map Bool.toNat, i) = n ∧ outputs p i
  prefix_free : ∀ ⦃p q i j⦄, outputs p i → outputs q j → p <+: q → p = q ∧ i = j

def PrefixMachine.halts (U : PrefixMachine) (p : List Bool) := ∃ i, U.outputs p i

/-- A fixed prefix simulates each machine, including non-halting inputs. -/
def PrefixMachine.Universal (U : PrefixMachine) : Prop :=
  ∀ V : PrefixMachine, ∃ c : List Bool,
    (∀ p i, U.outputs (c ++ p) i ↔ V.outputs p i) ∧
    (∀ p, p <+: c → U.halts p → p = c)

open Classical

/-- OpenAI's `gaussianHaltingProbability`, word for word: for each choice of position or velocity coordinate, there is a universal
prefix machine whose halting probability equals the probability of survival
to time one under independent standard Gaussian launches. For every output w,
its weight is the joint probability of survival and decoding w from that
coordinate at time one. -/
def GaussianHaltingProbability : Prop := ∀ {n d : ℕ} (_ : 6 ≤ n) (_ : d = 2 ∨ d = 3)
    (velocity : Bool) (i : Fin n) (j : Fin d),
    let g := Measure.pi fun _ : Fin n => ProbabilityTheory.stdGaussian (V d)
    let μ := g.prod g
    let survives := fun z f => IsNewtonianMotion (fun _ : Fin n => 1 / (n : ℝ))
      (d := d) z (Icc 0 1) f
    let decode := fun x : ℝ => padicValNat 2 (Nat.log 2 (Nat.log 2 ⌊|x|⌋₊))
    ∃ U : PrefixMachine, U.Universal ∧
      μ.real {z | ∃ f, survives z f} =
        ∑' p, (if U.halts p then (2⁻¹ : ℝ) ^ p.length else 0) ∧
      ∀ w, μ.real {z | ∃ f, survives z f ∧
        decode ((if velocity then (f 1).2 else (f 1).1) i j) = w} =
          ∑' p, if U.outputs p w then (2⁻¹ : ℝ) ^ p.length else 0

/-- **The chance that six or more bodies last is a halting probability** (OpenAI's `gaussianHaltingProbability`, compiled here). -/
theorem gaussian_halting_probability : GaussianHaltingProbability := fun hn hd velocity i j => by
  obtain ⟨U, hU, h1, h2⟩ := OAI.MathematicalPhysics.NewtonianMotion.gaussianHaltingProbability hn hd velocity i j
  exact ⟨⟨U.outputs, U.enumerable, U.prefix_free⟩, fun V => hU ⟨V.outputs, V.enumerable, V.prefix_free⟩, h1, h2⟩

/-! ## 2. Numbers that a computer can work out -/

/-- A real number that a computer can work out: a program that, given `n`, returns a whole number within `1` of `2ⁿ x`. So `x` is known to within `1/2ⁿ`, for every `n` asked for. -/
def ComputableReal (x : ℝ) : Prop := ∃ f : ℕ → ℤ, Computable f ∧ ∀ n, |x * 2 ^ n - f n| ≤ 1

open OAI.MathematicalPhysics.NewtonianGravity.Four (Comp ans Codes.tag Codes.comp_tag Codes.compile Codes.decide_halts IsOmega)

theorem encode_ofNat (n : ℕ) : Encodable.encode (n : ℤ) = 2 * n := rfl

theorem encode_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := rfl

/-- The positive part of a whole number is computable from it. -/
theorem computable_toNat : Computable Int.toNat := by
  have h : Computable fun z : ℤ => if Encodable.encode z % 2 = 0 then Encodable.encode z / 2 else 0 :=
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0)) (Primrec.nat_div.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0)).to_comp
  refine h.of_eq fun z => ?_
  cases z with
  | ofNat n => rw [Int.ofNat_eq_natCast, encode_ofNat]; simp
  | negSucc n => rw [encode_negSucc]; simp [Nat.add_mod]

/-- The negative part too. -/
theorem computable_neg_toNat : Computable fun z : ℤ => (-z).toNat := by
  have h : Computable fun z : ℤ => if Encodable.encode z % 2 = 0 then 0 else Encodable.encode z / 2 + 1 :=
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0)) (Primrec.const 0) (Primrec.succ.comp (Primrec.nat_div.comp Primrec.encode (Primrec.const 2)))).to_comp
  refine h.of_eq fun z => ?_
  cases z with
  | ofNat n => rw [Int.ofNat_eq_natCast, encode_ofNat]; simp
  | negSucc n =>
    rw [encode_negSucc]
    have e : (2 * n + 1) / 2 = n := by omega
    simp [Nat.add_mod, e, Int.neg_negSucc]

/-- The difference of two natural numbers, as a whole number, is computable. -/
theorem computable_sub : Computable fun z : ℕ × ℕ => (z.1 : ℤ) - z.2 := by
  refine Computable.encode_iff.1 ?_
  have h : Computable fun z : ℕ × ℕ => if z.2 ≤ z.1 then 2 * (z.1 - z.2) else 2 * (z.2 - z.1 - 1) + 1 :=
    (Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst) (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1))))).to_comp
  refine h.of_eq fun z => ?_
  split_ifs with h
  · rw [← Nat.cast_sub h, encode_ofNat]
  · have e : (z.1 : ℤ) - z.2 = Int.negSucc (z.2 - z.1 - 1) := by omega
    rw [e, encode_negSucc]

/-- **The same as OpenAI's notion.** -/
theorem computableReal_iff {x : ℝ} : ComputableReal x ↔ Comp 0 x := by
  have hhalf : Comp 0 (2⁻¹ : ℝ) := by
    effective
    exact fun _ => two_ne_zero
  constructor
  · rintro ⟨f, hf, h⟩
    have ha : Comp 0 fun n => (f n).toNat := Comp.computable_iff.2 (computable_toNat.comp hf)
    have hb : Comp 0 fun n => (-f n).toNat := Comp.computable_iff.2 (computable_neg_toNat.comp hf)
    have hc : Comp 0 fun _ : ℕ => x := by
      refine Comp.of_error (ι := ℕ) (s := fun _ n => (((f n).toNat : ℝ) - ((-f n).toNat : ℝ)) * 2⁻¹ ^ n) (e := fun _ n => 2⁻¹ ^ n) (by effective) (by effective) (fun _ n => ?_)
        fun _ _ he => exists_pow_lt_of_lt_one he (inv_lt_one_of_one_lt₀ one_lt_two)
      have e1 : ((f n).toNat : ℝ) - ((-f n).toNat : ℝ) = f n := by exact_mod_cast congrArg (Int.cast (R := ℝ)) (Int.toNat_sub_toNat_neg (f n))
      have e2 : x - (f n : ℝ) * 2⁻¹ ^ n = (x * 2 ^ n - f n) * 2⁻¹ ^ n := by
        rw [sub_mul, mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
      rw [e1, e2, abs_mul, abs_of_pos (show (0 : ℝ) < 2⁻¹ ^ n by positivity)]
      exact mul_le_of_le_one_left (by positivity) (h n)
    exact hc.app (x := 0) (by effective)
  · intro hx
    have hp : Comp 0 fun (n : ℕ) (z : ℕ × ℕ) => |x * 2 ^ n - ((z.1 : ℝ) - z.2)| < 1 := by effective
    obtain ⟨g, hg, h⟩ := hp.search fun n => by
      refine ⟨((⌊x * 2 ^ n⌋).toNat, (-⌊x * 2 ^ n⌋).toNat), ?_⟩
      have e1 : ((⌊x * 2 ^ n⌋).toNat : ℝ) - ((-⌊x * 2 ^ n⌋).toNat : ℝ) = (⌊x * 2 ^ n⌋ : ℤ) := by exact_mod_cast congrArg (Int.cast (R := ℝ)) (Int.toNat_sub_toNat_neg ⌊x * 2 ^ n⌋)
      rw [e1, abs_lt]
      constructor <;> linarith [Int.floor_le (x * 2 ^ n), Int.lt_floor_add_one (x * 2 ^ n)]
    have h1 : Computable fun n => (g n).1 := Comp.computable_iff.1 hg.fst
    have h2 : Computable fun n => (g n).2 := Comp.computable_iff.1 hg.snd
    exact ⟨fun n => ((g n).1 : ℤ) - (g n).2, computable_sub.comp (h1.pair h2), fun n => by push_cast; exact (h n).le⟩

/-- Every fraction is computable. -/
theorem computableReal_rat (q : ℚ) : ComputableReal q := computableReal_iff.2 (by effective)

/-! ## 3. Chaitin's theorem, on Mathlib's halting problem -/

/-- The chance that a program written by coin tosses stops. -/
def PrefixMachine.chance (U : PrefixMachine) : ℝ := ∑' p, if U.halts p then (2⁻¹ : ℝ) ^ p.length else 0

/-- "Recursively enumerable" in Mathlib's sense and in OpenAI's (their private lemma of the same name). -/
theorem enumerable_iff (out : List Bool → ℕ → Prop) :
    Comp 0 out ↔ REPred fun n => ∃ (p : List Bool) (i : ℕ), Encodable.encode (p.map Bool.toNat, i) = n ∧ out p i := by
  rw [← Comp.re_iff]
  have hc := Comp.rule_code (o := 0)
  constructor
  · intro h
    effective
  · intro h
    have he : out = fun p i => ∃ (q : List Bool) (k : ℕ), Encodable.encode (q.map Bool.toNat, k) = Encodable.encode (p.map Bool.toNat, i) ∧ out q k := by
      funext p i
      refine propext ⟨fun hp => ⟨p, i, rfl, hp⟩, ?_⟩
      rintro ⟨q, k, eq, hq⟩
      obtain ⟨e, rfl⟩ := Prod.mk.inj (Encodable.encode_injective eq)
      have inj : Function.Injective Bool.toNat := by intro x y; cases x <;> cases y <;> simp
      exact List.map_injective_iff.mpr inj e ▸ hq
    rw [he]
    exact Comp.curry (h.comp (hc.comp (show Comp 0 (fun x : List Bool × ℕ => (x.1.map Bool.toNat, x.2)) from by effective)))

/-- The machine in OpenAI's general setting, with no oracle. -/
def PrefixMachine.toFour (U : PrefixMachine) : OAI.MathematicalPhysics.NewtonianGravity.Four.PrefixMachine 0 := ⟨U.outputs, (enumerable_iff _).2 U.enumerable, U.prefix_free⟩

theorem PrefixMachine.Universal.toFour {U : PrefixMachine} (hU : U.Universal) : U.toFour.Universal := fun V => hU ⟨V.outputs, (enumerable_iff _).1 V.enumerable, V.prefix_free⟩

attribute [local effective] Codes.comp_tag in
/-- **A computer that knew the chance would decide which programs stop**: for every input `k`, the question whether the program `c` stops on `k`. -/
theorem solves_halting {U : PrefixMachine} (hU : U.Universal) (hx : ComputableReal U.chance) (k : ℕ) : ComputablePred fun c : Nat.Partrec.Code => (c.eval k).Dom := by
  let P : ℕ → Prop := fun n => ((Denumerable.ofNat Nat.Partrec.Code n).eval k).Dom
  have hP : Comp 0 P := Comp.re_iff.2 (Partrec.comp (ComputablePred.halting_problem_re k) (Primrec.ofNat Nat.Partrec.Code).to_comp)
  obtain ⟨c, hc⟩ := Codes.compile U.toFour hU.toFour (G := fun n i => P n ∧ i = 0) (by effective) fun _ _ _ hi hj => hi.2.trans hj.2.symm
  have hd := Codes.decide_halts U.toFour (p := 0) Comp.orcl (computableReal_iff.1 hx)
  have hg : Comp 0 fun n => (ans (U.toFour.halts (c ++ Codes.tag n))).toNat := by effective
  have e : ∀ n, (ans (U.toFour.halts (c ++ Codes.tag n))).toNat = 1 ↔ P n := fun n => by
    have h1 : U.toFour.halts (c ++ Codes.tag n) ↔ P n := ⟨fun ⟨i, hi⟩ => ((hc n i).1 hi).1, fun h => ⟨0, (hc n 0).2 ⟨h, rfl⟩⟩⟩
    rw [Bool.toNat_eq_one, OAI.MathematicalPhysics.NewtonianGravity.Four.ans_eq_true, h1]
  have h2 : ComputablePred fun n => (ans (U.toFour.halts (c ++ Codes.tag n))).toNat = 1 :=
    ⟨inferInstance, Primrec.eq.decide.to_comp.comp (Comp.computable_iff.1 hg) (Computable.const 1)⟩
  obtain ⟨_, h3⟩ := h2.of_eq e
  have h4 : Computable fun c : Nat.Partrec.Code => decide (P (Encodable.encode c)) := h3.comp Computable.encode
  exact (Computable.computablePred h4).of_eq fun c => by simp [P]

/-- **Chaitin's theorem**: the halting probability of a universal machine is not computable. -/
theorem chance_not_computable {U : PrefixMachine} (hU : U.Universal) : ¬ ComputableReal U.chance := fun h => ComputablePred.halting_problem 0 (solves_halting hU h 0)

/-! ## 4. The chance that the bodies last -/

/-- The chance that `n` equal bodies in `d` dimensions, of total mass `1`, with independent standard Gaussian places and velocities, move for one unit of time under Newton's gravity without a collision and without flying off. -/
def survival (n d : ℕ) : ℝ :=
  ((Measure.pi fun _ : Fin n => ProbabilityTheory.stdGaussian (V d)).prod (Measure.pi fun _ : Fin n => ProbabilityTheory.stdGaussian (V d))).real
    {z | ∃ f, IsNewtonianMotion (fun _ : Fin n => 1 / (n : ℝ)) (d := d) z (Icc 0 1) f}

variable {n d : ℕ}

theorem survival_is_a_halting_chance (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3) : ∃ U : PrefixMachine, U.Universal ∧ survival n d = U.chance := by
  obtain ⟨U, hU, h, -⟩ := gaussian_halting_probability hn hd false ⟨0, by omega⟩ ⟨0, by omega⟩
  exact ⟨U, hU, h⟩

/-- **A computer that could work out the chance that six bodies last would solve the halting problem.** -/
theorem newton_solves_halting (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3) (hx : ComputableReal (survival n d)) (k : ℕ) : ComputablePred fun c : Nat.Partrec.Code => (c.eval k).Dom := by
  obtain ⟨U, hU, h⟩ := survival_is_a_halting_chance hn hd
  exact solves_halting hU (h ▸ hx) k

/-- **No computer can work out the chance that six bodies last.** -/
theorem survival_not_computable (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3) : ¬ ComputableReal (survival n d) := fun h => ComputablePred.halting_problem 0 (newton_solves_halting hn hd h 0)

/-- The chance is not a fraction. -/
theorem survival_irrational (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3) : Irrational (survival n d) := by
  rintro ⟨q, hq⟩
  exact survival_not_computable hn hd (hq ▸ computableReal_rat q)

/-- It is strictly between `0` and `1`: some six bodies last, and some do not. -/
theorem survival_mem (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3) : survival n d ∈ Ioo (0 : ℝ) 1 := by
  have h := survival_irrational hn hd
  refine ⟨lt_of_le_of_ne measureReal_nonneg fun h0 => h ⟨0, by rw [← h0]; simp⟩, lt_of_le_of_ne measureReal_le_one fun h1 => h ⟨1, by rw [h1]; simp⟩⟩

/-- Up to five bodies the chance is `1`. -/
theorem survival_eq_one (h2 : 2 ≤ n) (h5 : n ≤ 5) (hd : d = 2 ∨ d = 3) : survival n d = 1 := by
  have h1 := almost_every_motion_lasts h2 h5 hd (fun _ : Fin n => 1 / (n : ℝ)) fun _ => by positivity
  have h3 := (OAI.MathematicalPhysics.NewtonianGravity.Four.gaussianLaunch_density n d).ac.ae_le h1
  have h4 : {z | ∃ f, IsNewtonianMotion (fun _ : Fin n => 1 / (n : ℝ)) (d := d) z (Icc 0 1) f} =ᵐ[OAI.MathematicalPhysics.NewtonianGravity.Four.gaussianLaunch n d] univ := by
    refine ae_eq_univ.2 ?_
    filter_upwards [h3] with z ⟨f, hf⟩ using ⟨f, hf.1, fun t _ => hf.2 t (mem_univ t)⟩
  exact (measureReal_congr h4).trans probReal_univ

/-- **The chance can be computed exactly up to five bodies.** -/
theorem computable_iff_five (h2 : 2 ≤ n) (hd : d = 2 ∨ d = 3) : ComputableReal (survival n d) ↔ n ≤ 5 := by
  refine ⟨fun h => ?_, fun h5 => ?_⟩
  · by_contra hc
    exact survival_not_computable (by omega) hd h
  · rw [survival_eq_one h2 h5 hd]
    simpa using computableReal_rat 1

/-- **The number is known from below**: a computer can list all the binary fractions `a/2ᵇ` that are less than it. -/
theorem known_from_below (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3) : REPred fun k : ℕ => (k.unpair.1 : ℝ) / 2 ^ k.unpair.2 < survival n d := by
  obtain ⟨U, hU, h⟩ := survival_is_a_halting_chance hn hd
  have h1 : Comp 0 (OAI.MathematicalPhysics.NewtonianGravity.Four.lower (survival n d)) := IsOmega.comp_lower ⟨U.toFour, hU.toFour, h.symm⟩
  refine Comp.re_iff.1 (Comp.of_iff (q := fun k : ℕ => OAI.MathematicalPhysics.NewtonianGravity.Four.lower (survival n d) ((k.unpair.1 : ℚ) / 2 ^ k.unpair.2)) (fun k => ?_) (by effective))
  rw [OAI.MathematicalPhysics.NewtonianGravity.Four.real_lower]
  push_cast
  rfl

/-! ## 5. One given start -/

/-- **With positive chance, not even the exact start tells a computer when the bodies fly off.** The set of starts that fly off to infinity in a finite time (`Explosive`), at a time that no program can work out, even when it may read every digit of the masses, the places and the velocities (`launchOracle`), has positive chance. From OpenAI's `gaussian_random_lifetimes`: for these starts the time is random in Martin-Löf's sense, relative to the start. -/
theorem end_not_computable_from_start (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3) :
    0 < OAI.MathematicalPhysics.NewtonianGravity.Four.gaussianLaunch n d
      {z | (OAI.MathematicalPhysics.NewtonianGravity.Four.Results.equalMass n).Explosive .future z ∧
        ¬ Comp (OAI.MathematicalPhysics.NewtonianGravity.Four.launchOracle (OAI.MathematicalPhysics.NewtonianGravity.Four.massOracle (OAI.MathematicalPhysics.NewtonianGravity.Four.Results.equalMass n)) z)
          (((OAI.MathematicalPhysics.NewtonianGravity.Four.Results.equalMass n).vf d).life .future z).toReal} :=
  (OAI.MathematicalPhysics.NewtonianGravity.Four.Results.gaussian_random_lifetimes hn hd).2.trans_le (measure_mono fun _ hz => ⟨(hz .future).1, (hz .future).2.not_comp⟩)

end RH.ShrinkingPair.Halting

end

#print axioms RH.ShrinkingPair.Halting.gaussian_halting_probability
#print axioms RH.ShrinkingPair.Halting.computableReal_iff
#print axioms RH.ShrinkingPair.Halting.solves_halting
#print axioms RH.ShrinkingPair.Halting.chance_not_computable
#print axioms RH.ShrinkingPair.Halting.newton_solves_halting
#print axioms RH.ShrinkingPair.Halting.survival_not_computable
#print axioms RH.ShrinkingPair.Halting.survival_irrational
#print axioms RH.ShrinkingPair.Halting.survival_mem
#print axioms RH.ShrinkingPair.Halting.computable_iff_five
#print axioms RH.ShrinkingPair.Halting.known_from_below
#print axioms RH.ShrinkingPair.Halting.end_not_computable_from_start
