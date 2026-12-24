p='/Users/tomblackburn/Developer/rh-lean/Vendor/Whole/Dec23/ChemicalPotential/ChargedGas.lean'
s=open(p).read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a)
    s=s.replace(a,b)
r("""|>.add_const (r ^ 2)) hd.ne'
  refine h.congr_deriv ?_
  ring""","""|>.add_const (r ^ 2)) hd.ne'
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply]
  ring""")
r("""show 1 - 2 * r * 1 + r ^ 2 = (1 - r) ^ 2 by ring]
  have := hr.ne'
  field_simp
  ring

/-- **At the imaginary potential `π`""","""show 1 - 2 * r * 1 + r ^ 2 = (1 - r) ^ 2 by ring,
    div_eq_div_iff (pow_ne_zero 2 hr.ne') hr.ne']
  ring

/-- **At the imaginary potential `π`""")
r("""show 1 - 2 * r * -1 + r ^ 2 = (1 + r) ^ 2 by ring]
  have := hr.ne'
  field_simp
  ring""","""show 1 - 2 * r * -1 + r ^ 2 = (1 + r) ^ 2 by ring,
    div_eq_div_iff (pow_ne_zero 2 hr.ne') hr.ne']
  ring""")
r("""  rw [← abs_of_pos hl, ← abs_mul, abs_of_pos hl]
""","""  rw [show |s.re - 1 / 2| * Real.log q = |(s.re - 1 / 2) * Real.log q| by rw [abs_mul, abs_of_pos hl]]
""")
a=s.index("  convert H using 1\n  · funext Q"); b=s.index("theorem chargeProb_sum")
s=s[:a]+"""  have hv : (((1 - r) / (1 + r) * poissonK r θ : ℝ) : ℂ) = (((1 - r) ^ 2 : ℝ) : ℂ) *
      (1 / (1 - (Complex.exp (θ * Complex.I) + (Complex.exp (θ * Complex.I))⁻¹) * r + (r : ℂ) ^ 2)) := by
    rw [hc, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add,
      ← Complex.ofReal_div, ← Complex.ofReal_mul]
    congr 1
    have hd : 1 - 2 * r * Real.cos θ + r ^ 2 ≠ 0 := by
      have := Real.cos_le_one θ
      have : 0 < (1 - r) ^ 2 := pow_pos (by linarith) 2
      nlinarith
    unfold poissonK
    rw [show 1 - 2 * Real.cos θ * r + r ^ 2 = 1 - 2 * r * Real.cos θ + r ^ 2 by ring]
    field_simp
    ring
  rw [hv]
  refine H.congr_fun fun Q => ?_
  rw [← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  unfold chargeProb
  field_simp
  ring

"""+s[b:]
r("""    refine h2.congr_deriv ?_
    simp only [id]
    ring""","""    refine h2.congr_deriv ?_
    simp only [id, Pi.neg_apply]
    ring""")
r("""  rw [← Finset.mul_sum]
  have := hl.ne'
  simp only [id]
  field_simp
  ring""","""  rw [← Finset.mul_sum, ← mul_assoc, div_mul_cancel₀ _ hl.ne']
  simp only [id]
  ring""")
open(p,'w').write(s)
