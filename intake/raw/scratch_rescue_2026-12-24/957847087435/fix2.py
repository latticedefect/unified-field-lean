p='/Users/tomblackburn/Developer/rh-lean/Vendor/Whole/Dec23/ChemicalPotential/ChargedGas.lean'
s=open(p).read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a)
    s=s.replace(a,b)
r("""pair of a Hecke eigenvalue `λ = 2√q cosh m` is `√q e^{±m}`, so `m` is the chemical potential (over the temperature).
""","""pair of a Hecke eigenvalue `λ = 2√q cosh m` is `√q e^{±m}`, so there are two potentials (over the temperature): `½ log q` for the
number of quanta, the same for both species, which lowers the energy `s log q` to `(s − ½) log q`; and `m` for the charge.
""")
r("""* `ramanujan_iff_imaginary`, `real_iff_photonic`: Ramanujan's bound says that the potential is imaginary; above it the potential is
  real, and""","""* `ramanujan_iff_imaginary`, `real_iff_photonic`: Ramanujan's bound says that the charge's potential is imaginary; above it that
  potential is real, and""")
r("""* `tagged_pair`: OpenAI's tags""","""* `joint_response`: over a set of states the potentials of two primes act on one another by the covariance of the two eigenvalues.
* `tagged_pair`: OpenAI's tags""")
r("""/-- **Hartnoll–Yang's gas at `q` is a charged pair of energy `(s − ½) log q`**: the Frobenius pair `√q e^{±m}` at `q^{−s}`. -/""",
"""/-- **Hartnoll–Yang's gas at `q` is a charged pair of energy `(s − ½) log q`**: the Frobenius pair `√q e^{±m}` at `q^{−s}`. The `½ log q` is
the potential common to both species. -/""")
r("""/-- **Ramanujan's bound says that the potential is imaginary**: `|λ| ≤ 2√q` iff `λ = 2√q cosh (iθ)` for a real `θ`. -/""",
"""/-- **Ramanujan's bound says that the charge's potential is imaginary**: `|λ| ≤ 2√q` iff `λ = 2√q cosh (iθ)` for a real `θ`. The potential
of each species is then `½ log q ± iθ`. -/""")
r("""/-! ## 5. Tags, zeros, the walk, the depth -/
""","""/-! ## 5. Two primes -/

/-- The gas of a set of states at two primes: the states have the eigenvalues `lam a`, `mu a` at the primes `q`, `r`, and `u`, `v` are the
fugacities there. -/
def jointZ {A : Type*} [Fintype A] (lam mu : A → ℝ) (q r u v : ℝ) : ℝ :=
  ∑ a, 1 / (1 - lam a * u + q * u ^ 2) * (1 / (1 - mu a * v + r * v ^ 2))

theorem hasDerivAt_factor (lam q : ℝ) : HasDerivAt (fun u => 1 / (1 - lam * u + q * u ^ 2)) lam 0 := by
  have h := ((((hasDerivAt_id (0 : ℝ)).const_mul lam).const_sub 1).add (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul q)).inv (by simp)
  refine (h.congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp [one_div]

/-- **The potentials of two primes act on one another by a covariance**: at zero fugacity the mixed derivative of the logarithm of the gas
of a set of states is the mean of `λμ` minus the product of the means. It vanishes for one state. -/
theorem joint_response {A : Type*} [Fintype A] [Nonempty A] (lam mu : A → ℝ) (q r : ℝ) :
    deriv (fun u => deriv (fun v => Real.log (jointZ lam mu q r u v)) 0) 0 =
      (∑ a, lam a * mu a) / Fintype.card A - (∑ a, lam a) / Fintype.card A * ((∑ a, mu a) / Fintype.card A) := by
  have hcard : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set G : A → ℝ → ℝ := fun a u => 1 / (1 - lam a * u + q * u ^ 2) with hG
  have hG0 : ∀ a, G a 0 = 1 := fun a => by simp [hG]
  have hGd : ∀ a, HasDerivAt (G a) (lam a) 0 := fun a => hasDerivAt_factor (lam a) q
  have hs0 : ∑ a, G a 0 = Fintype.card A := by simp [hG0]
  have hsd : HasDerivAt (fun u => ∑ a, G a u) (∑ a, lam a) 0 := HasDerivAt.fun_sum fun a _ => hGd a
  have hnum : HasDerivAt (fun u => ∑ a, G a u * mu a) (∑ a, lam a * mu a) 0 :=
    HasDerivAt.fun_sum fun a _ => (hGd a).mul_const (mu a)
  have hev : (fun u => deriv (fun v => Real.log (jointZ lam mu q r u v)) 0) =ᶠ[nhds 0]
      fun u => (∑ a, G a u * mu a) / ∑ a, G a u := by
    filter_upwards [hsd.continuousAt.eventually_ne (by rw [hs0]; exact hcard)] with u hu
    have h1 : HasDerivAt (fun v => jointZ lam mu q r u v) (∑ a, G a u * mu a) 0 :=
      HasDerivAt.fun_sum fun a _ => (hasDerivAt_factor (mu a) r).const_mul (G a u)
    have h0 : jointZ lam mu q r u 0 = ∑ a, G a u := by simp [jointZ, hG]
    have h2 := h1.log (by rw [h0]; exact hu)
    rw [h2.deriv, h0]
  rw [hev.deriv_eq, (hnum.fun_div hsd (by rw [hs0]; exact hcard)).deriv, hs0]
  simp only [hG0, one_mul]
  field_simp

/-! ## 6. Tags, zeros, the walk, the depth -/
""")
open(p,'w').write(s)
