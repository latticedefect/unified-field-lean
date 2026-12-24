import subprocess
R='/Users/tomblackburn/Developer/rh-lean/'
S='/private/tmp/claude-501/s/957847087435/scratchpad/'
# notes
p=R+'intake/raw/plans_2026-12-23/chemical_potential/NOTES.md'; s=open(p).read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
r("`RH.ChemicalPotential`, 58 theorems","`RH.ChemicalPotential`, 60 theorems")
r("""With `λ = 2√q cosh m`, the Frobenius pair is `√q e^{±m}`; `m` is the chemical potential over the temperature, `(s − ½) log q` the energy.
""","""With `λ = 2√q cosh m`, the Frobenius pair is `√q e^{±m}`. There are two potentials (over the temperature): `½ log q` for the number of
quanta, common to both species, which lowers the energy `s log q` to `(s − ½) log q`, and `m` for the charge. "The potential is imaginary"
is said of `m` only: each species' potential is `½ log q ± iθ` (`CHECK_CHEMICAL_HEIGHTS` B1 corrects the shorter sentence in the thesis).
""")
r("""2. **Real and imaginary.** Ramanujan's bound says that `m` is""","""2. **Real and imaginary.** Ramanujan's bound says that the charge's potential `m` is""")
r("""
## Put in, not derived""","""11. **Two primes.** For a set of states, the potentials of two primes act on one another by the covariance of the two eigenvalues,
    `Tr(T_qT_r)/h − Tr T_q Tr T_r/h²` in terms of the states' eigenvalues (`joint_response`); zero for one state. This is the response of
    `CHEMICAL_POTENTIAL_FRAMEWORK_REVIEW` §3 and `CHEMICAL_POTENTIAL_SAGE_TESTS` §1 at zero fugacity.

## Put in, not derived""")
r("""- The joint response of several primes: the covariance `Tr(P T_q T_r)/h − Tr(P T_q) Tr(P T_r)/h²` of the mixture over the states
  (`CHEMICAL_POTENTIAL_FRAMEWORK_REVIEW` §3). It is the one place where different primes' potentials act on one another.
""","""- The values of the two-prime response at level 167 (`274/225` for `2, 7`, `282/225` for `3, 5`), and the response away from zero
  fugacity.
- The sources on the graph at level 167 (`CHEMICAL_POTENTIAL_SAGE_TESTS` §3–5): the golden pair does not see the cells `0, 11, 12`; the edge
  `(7, 8)` moves only the golden pair; eight edges mix it with the rest.
""")
a=s.index("In full: `CHEMICAL-POTENTIAL-ROUTE`")
s=s[:a]+"""In full: `CHEMICAL-POTENTIAL-ROUTE`, `CHEMICAL_POTENTIAL_FRAMEWORK_REVIEW`, `CHEMICAL_POTENTIAL_RICCI_RELATIONSHIP`,
`CHEMICAL_POTENTIAL_SAGE_TESTS`, `CHEMICAL_RICCI_OCCUPATION_MECHANISM`, `CHEMICAL_DETERMINANT_ACTION`, `LEPTON_BANACH_CHEMICAL_RICCI`,
`CHECK_CHEMICAL_HEIGHTS` (all 2026-09-06), `READING_THERMO.md`, and the Lean of the modules in the table that the joins use. In part:
`DERIVATION_FROM_HARTNOLL_PRIMON` (§A.3–A.4 and the lines with "charge" or "chemical"), `E8_CM_BPS_HARTNOLL_BRIDGE`, `THE_PICTURE` and
`CONNECT_CH04–CH11` (those lines only).
"""
open(p,'w').write(s)
# shared files: same edit on the working copy and on HEAD's copy
head=lambda f: subprocess.run(['git','show','HEAD:'+f],cwd=R,capture_output=True,text=True,check=True).stdout
M=['ChargedGas','ColourCharge','FluxColour','HartnollLevel']
state="""| `plans_2026-12-23/chemical_potential/` (Lean in the tree: `Vendor.Whole.Dec23.ChemicalPotential.{ChargedGas, ColourCharge, HartnollLevel, FluxColour}`, `RH.ChemicalPotential`, 60 theorems, standard axioms, on `RH.TensorPhysics`, `RH.FabricEntropy`, `RH.PrimonAverage`, `RH.BilliardBound` (`HYLevel`), `RH.Bootstrap.Kerr`, `RH.HeckeLeeYang`, `YangMills.Walk`, `RH.ColourGlue`, `RH.FluxQuantumNumbers`; no receipt) | the chemical potential and the charge on one gas (Tom: "We did some work with chemical potentials that was really promising", "Wire together, charge as well", "we link up with some of the Hartnell work"). For `λ = 2√q cosh m` Hartnoll–Yang's gas at `q` is a charged pair of energy `(s − ½) log q` and potential `m`: two of OpenAI's Bose modes, at `ε ∓ μ`, convergent exactly for `|μ| < ε` (`pair_hasSum`, `pair_summable_iff`, `gas_prime`), with their occupations and density as mean charge and response (`hasDerivAt_grand`, `hasDerivAt_meanCharge`). Ramanujan's bound is an imaginary `m` (`ramanujan_iff_imaginary`); a real `m` is the rapidity of the hole's temperatures (`potential_temps`); a pole is off `Re s = ½` by `|Re m|/log q` (`pole_re`); the photon, `m = ½ log q`, condenses at `s = 1` at every prime (`photon_condenses`), and at every level it wins, with positive mean charge (`level_pressure`). **Charge**: the sector `Q` is `r^{|Q|}/(1 − r²)` (`charge_expansion`), the Hecke angle is the variable of the charge's characteristic function (`charge_law`), which is the Kerr kernel `κ₊/(1/(2r₊) − Ω₊ cos θ)` up to its constant (`kerr_charge`), and `yRung (p + 1)` is the probability of charge zero (`neutral_rung`). **Colour**: a step `2π/N` of the imaginary potential is the centre of `SU(N)` (`colour_twist`, `quarkGas_period`), neutral words have `N ∣ Q` (`neutral_charge`, `hadrons`, `centre_projection`); a full electric turn on the charges `2/3`, `−1/3` is the centre, so neutral words have integral electric charge (`electric_turn`, `electric_integral`); the vacuum fluxes' `ℤ₃` charge is a triality and the corner swap is conjugation (`flux_triality`, `swap_conj`). Also `average_neutral`, `tagged_pair`, `joint_response` (two primes respond by a covariance), `ising_zero_imaginary`, `second_law`, `equilibrium_iff`, `walk_mode`, `depth_stationary`. Put in: the electric charges, the colour of a flux, the depth equation's constants. Not in Lean: the Ricci step as a chemical equilibrium, pair production, the two-prime response's values at level 167. No door (joins) |
"""
B='Vendor/Whole/Dec23/ChemicalPotential/'
n=lambda m: sum(l.startswith('theorem ') for l in open(R+B+m+'.lean'))
bl=[('ChargedGas','no door: the chemical potential of Hartnoll-Yang\'s charged gas on OpenAI\'s Bose functions (Tom: "Wire together, charge as well"): convergence exactly below the energy (pair_summable_iff), mean charge and response (hasDerivAt_grand, hasDerivAt_meanCharge), Ramanujan\'s bound as an imaginary potential (ramanujan_iff_imaginary), poles off the line by the real part (pole_re), the photon condensing at s = 1 (photon_condenses), the charge\'s law and its Kerr characteristic function (charge_law, kerr_charge, neutral_rung), two primes (joint_response), tags, Ising zeros, the walk\'s entropy, the depth equation; joins, not a route'),
('ColourCharge','no door: a step 2 pi/N of the imaginary potential is the centre of SU(N) (colour_twist, quarkGas_period), neutral words have charge divisible by N (neutral_charge, hadrons, centre_projection), electric charges 2/3 and -1/3 (put in) give integral neutral words (electric_turn, electric_period, electric_integral); joins, not a route'),
('HartnollLevel','no door: Hartnoll-Yang\'s l = 0 sector at every level in the potential: the local factor is the charged pair (hyFactor_potential, hyFactor_charge), the free energy density is the photon\'s pressure at the potentials (1/2) log p (hyL_photon_pressure, level_pressure); takes Ramanujan\'s bound for the other states, as hy_level_photon; joins, not a route'),
('FluxColour','no door: the Z3 charge of the vacuum\'s fluxes as a triality, the corner swap as colour conjugation (flux_triality, swap_conj, flux_neutral, vacuum_three, vacuum_four); the colour of a flux is a definition; joins, not a route')]
ins=lambda t: ''.join(f"UNFILED({d})\t{n(m)}\t0\t{B}{m}.lean\n" for m,d in bl)
def state_e(t):
    k='| `plans_2026-12-23/kronecker_fill/`'; assert t.count('\n'+k)==1; return t.replace('\n'+k,'\n'+state+k)
def back_e(t): return t+('' if t.endswith('\n') else '\n')+ins(t)
def mods_e(t):
    k='Vendor.Whole.Dec23.CubeGlue.CubeFlux\t'; assert t.count('\n'+k)==1
    return t.replace('\n'+k,'\n'+''.join(f"Vendor.Whole.Dec23.ChemicalPotential.{m}\t{B}{m}.lean\t\t.\t\t\t\n" for m in M)+k)
def view_e(t):
    k="    'RH.ColourGlue': 4,\n"; assert t.count(k)==1; return t.replace(k,k+"    'RH.ChemicalPotential': 4,\n")
def vend_e(t):
    k='import Vendor.Whole.Dec23.CubeGlue.Colour\n'; assert t.count(k)==1
    return t.replace(k,''.join(f'import Vendor.Whole.Dec23.ChemicalPotential.{m}\n' for m in M)+k)
import os
for f,e in [('dag/STATE.md',state_e),('dag/backlog.tsv',back_e),('scripts/intake_modules.tsv',mods_e),('scripts/viewer.py',view_e),('Vendor.lean',vend_e)]:
    w=open(R+f).read(); assert 'ChemicalPotential' not in w or f=='dag/STATE.md' and 'RH.ChemicalPotential' not in w, f
    h=head(f); open(R+f,'w').write(e(w)); q=S+'head/'+f; os.makedirs(os.path.dirname(q),exist_ok=True); open(q,'w').write(e(h)); print(f, 'worktree==HEAD before' if w==h else 'worktree had other edits')
