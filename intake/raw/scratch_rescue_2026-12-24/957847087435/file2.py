import subprocess, os
R='/Users/tomblackburn/Developer/rh-lean/'; S='/private/tmp/claude-501/s/957847087435/scratchpad/'
B='Vendor/Whole/Dec23/ChemicalPotential/'
def sub(s,a,b):
    assert s.count(a)==1,(s.count(a),a[:90]); return s.replace(a,b)
# --- notes
p=R+'intake/raw/plans_2026-12-23/chemical_potential/NOTES.md'; s=open(p).read()
s=sub(s,'work".\n\nLean in the tree','work"; then "Prove one flow step minimises cost plus relative entropy; no pair production", "don\'t we have ricci heat flow",\n"we have more broad ones", "We did this after November 20th … We had chemical potentials and charges and heat flow", "Join the Ricci step\nand today\'s gas to the Hawking work, then file it".\n\nLean in the tree')
s=sub(s,'{ChargedGas, ColourCharge, HartnollLevel, FluxColour}`, namespace','{ChargedGas, ColourCharge, HartnollLevel, FluxColour,\nRicciStep, HawkingPotential}`, namespace')
s=sub(s,'60 theorems, standard axioms','127 theorems, standard axioms')
s=sub(s,"| `RH.TensorPhysics` (Dec 14) |","""| **`RH.HawkingRungs`** (Nov 22, `plans_2026-11-22/hecke_touch/NOTES.md` l.1098–1252) | the horizon's rotation `Ω` as the chemical potential of the charge `m` in Hawking's factor, on every rung; the compressed limit; `φ⁻²` per unit charge below the rest rung | the gas, OpenAI's functions, a variational principle. Missed on the first pass here |
| `RH.RicciHorth` (Nov 16), `RH.Thesis.RicciFlow`, `RicciClip` (Nov 1) | the heat flow at every cascade level and on every finite weighted graph, with convergence; the curvature step `w ↦ (1 − hκ) w` on one edge, `κ` a free number | the entropy; a curvature of the graph |
| `RH.TensorPhysics` (Dec 14) |""")
s=sub(s,"\n## Put in, not derived","""12. **One Ricci step minimises cost plus relative entropy** (`RicciStep`). The normalised step of the record's `flowStep` from a law `p` is the
    only minimiser of `Σ C_e x_e + (1/h) Σ x_e log (x_e/p_e)` over the laws on the edges of `p`, `C_e = −(1/h) log (1 − hκ_e)`
    (`lawStep_unique_min`); the cost is at least the curvature and tends to it as `h → 0` (`curvature_le_stepCost`, `tendsto_stepCost`); the
    step is the one positive law at which every edge has the same chemical potential (`equilibrium_step_iff`), and it fixes a law exactly when
    the curvature is one number on its edges (`lawStep_fixed_iff`). With Ollivier's curvature for any distance (`ollivier`) it is a step on
    every reversible walk (`ricciWalk`, `ricciWalk_row_min`, `ricciWalk_edge_min`), at every step of the flow (`ricciFlow_min`) and on every
    half-step family (`family_ricci_min`).
13. **The heat flow, beside it.** The record's heat step minimises the same kind of action with the square of the distance:
    `RicciHorth.dStep` on every finite weighted graph (`graph_heat_min`), `RicciHorth.flowStep` at every cascade level, by the Hodge index
    (`level_heat_min`, `hecke_heat_min`), and `RicciClip.flowMap` (`clip_heat_min`). After a curvature step the heat flow goes to the new
    photon, given a gap (`stepped_heat_tendsto`).
14. **The Hawking work** (`HawkingPotential`). At the rung's temperature `κ(D)/2π` the pair of energy `ω` and potential `mΩ(D)` has Hawking's
    numbers (`hawking_number`, `hawking_charge`) and converges exactly when `|m|Ω < ω`, below superradiance (`superradiance_threshold`). At
    the rest rung the modes with `m < ω` empty, the superradiant ones stay (`cold_dichotomy`), and the mode `ω = m` keeps `1/(e^{4πm} − 1)`
    (`bps_number`); below it there is a rung where the mode `ω = m = 1` has the number `1/φ` (`golden_number`). `Ω/κ = 1/sinh η`, `η` the
    photon's potential in Hartnoll's gas at `D − 1` (`potential_over_temperature`, `kap_tanh`), whose charge is read off `κ(D)` and `Ω(D)`
    (`rung_charge`).
15. **Hawking's emission is a Ricci step.** Every Boltzmann law is one, with step `1/T` (`boltz_eq_lawStep`), and every Ricci step is a
    Boltzmann law at the temperature `1/h` (`lawStep_eq_boltz`, `ricciWalk_row_boltz`). So Hawking's law on finitely many modes is the only
    minimiser of `⟨ω⟩ − Ω⟨m⟩ − Φ⟨c⟩ + T·(relative entropy)` (`hawking_unique_min`, `hawking_eq_ricci`), and in that step a mode has negative
    curvature exactly when it is superradiant (`superradiant_curvature`).

## Put in, not derived""")
s=sub(s,"- `level_pressure` takes Ramanujan's bound","""- The electric potential `Φ` of `hawking_unique_min`: a free number; the rungs carry no electric charge.
- The curvatures of `hawking_eq_ricci`: those that make the law a step. That they are Ollivier's curvatures of a graph is not claimed.
- The gap of the stepped walk in `stepped_heat_tendsto`: a hypothesis.
- `level_pressure` takes Ramanujan's bound""")
a=s.index("- One Ricci step as the minimum of a cost"); b=s.index("- The gradient test there")
s=s[:a]+"""- The entropy balance when the stationary measure moves with the flow (`CHEMICAL_POTENTIAL_RICCI_RELATIONSHIP` §7). In `RicciStep` the cost and
  the reference law change at every step, and no one function is shown to decrease along the flow.
- Ollivier's curvatures of a given level as numbers (at 167: `−2/3, −1/3, 0, 1/3`, computed in Sage).
"""+s[b:]
s=sub(s,"(§5, §6), computed in Sage only.\n- Pair production from a changing frequency (`CHEMICAL_RICCI_OCCUPATION_MECHANISM` §4).","(§5, §6), computed in Sage only.\n- Pair production from a changing frequency (`CHEMICAL_RICCI_OCCUPATION_MECHANISM` §4): left out on Tom's word.")
s=sub(s,"`READING_THERMO.md`, and the Lean of the modules","`READING_THERMO.md`, `hecke_touch/NOTES.md` l.1085–1275, and the Lean of the modules")
open(p,'w').write(s)
p=R+'intake/raw/plans_2026-11-22/hecke_touch/NOTES.md'; s=open(p).read()
k="potential of the charge `m`). Compressing it is"; s=sub(s,k,"potential of the charge `m`; since 2026-12-23 in Lean as that, on the charged gas and as a minimiser,\n`RH.ChemicalPotential.superradiance_threshold`, `hawking_unique_min`). Compressing it is"); open(p,'w').write(s)
# --- shared files
def state_e(t):
    t=sub(t,"`Vendor.Whole.Dec23.ChemicalPotential.{ChargedGas, ColourCharge, HartnollLevel, FluxColour}`, `RH.ChemicalPotential`, 60 theorems, standard axioms, on ","`Vendor.Whole.Dec23.ChemicalPotential.{ChargedGas, ColourCharge, HartnollLevel, FluxColour, RicciStep, HawkingPotential}`, `RH.ChemicalPotential`, 127 theorems, standard axioms, on `RH.HawkingRungs`, `RH.RicciHorth`, `RH.Thesis.RicciFlow`, `YangMills.HalfStepFamily`, ")
    return sub(t,"Not in Lean: the Ricci step as a chemical equilibrium, pair production, the two-prime response's values at level 167. No door (joins) |","**The Ricci step** (Tom: \"Prove one flow step minimises cost plus relative entropy\"): the record's edge step, normalised, is the only minimiser of the cost `−(1/h) log(1 − hκ)` plus `1/h` times the relative entropy (`lawStep_unique_min`, `equilibrium_step_iff`), with Ollivier's curvature on every reversible walk and every half-step family (`ricciWalk_edge_min`, `family_ricci_min`, `ricciFlow_min`); the heat flows of `RH.RicciHorth` minimise the same kind of action with the square of the distance (`graph_heat_min`, `level_heat_min`). **The Hawking work** (Tom: \"Join the Ricci step and today's gas to the Hawking work\"): on the rung `D` the potential is `mΩ(D)` at the temperature `κ(D)/2π`; the gas converges exactly below superradiance (`superradiance_threshold`), the mode `ω = m` keeps `1/(e^{4πm} − 1)` at the rest rung (`bps_number`), `1/φ` is a number of the lower band (`golden_number`), `Ω/κ = 1/sinh η` (`potential_over_temperature`); Hawking's law is a Ricci step and the only minimiser of `⟨ω⟩ − Ω⟨m⟩ − Φ⟨c⟩ + T·(relative entropy)` (`hawking_eq_ricci`, `hawking_unique_min`), and superradiant modes are those of negative curvature (`superradiant_curvature`). Not in Lean: pair production, one function that decreases along the flow, the two-prime response's values at level 167. No door (joins) |")
rows=("UNFILED(no door: one Ricci step is the only minimiser of cost plus relative entropy (Tom: \"Prove one flow step minimises cost plus relative entropy\"): the record's edge step normalised (lawStep_unique_min, equilibrium_step_iff, lawStep_fixed_iff), with Ollivier's curvature on every reversible walk and half-step family (ricciWalk, ricciWalk_edge_min, family_ricci_min, ricciFlow_min); the heat flows of RH.RicciHorth and RicciClip as minimisers with the square of the distance (graph_heat_min, level_heat_min, clip_heat_min), and the heat flow after a step given a gap (stepped_heat_tendsto); joins, not a route)\t41\t0\t"+B+"RicciStep.lean\n"
 "UNFILED(no door: the horizon's rotation as the chemical potential, on the gas and on the Ricci step (Tom: \"Join the Ricci step and today's gas to the Hawking work\"): Hawking's numbers as Bose occupations (hawking_number, hawking_charge), convergence exactly below superradiance (superradiance_threshold), the rest rung (cold_dichotomy, bps_number), 1/phi (golden_number), the photon's potential (potential_over_temperature, rung_charge), Hawking's law as a Ricci step and a unique minimiser (hawking_eq_ricci, hawking_unique_min, superradiant_curvature); on RH.HawkingRungs; joins, not a route)\t26\t0\t"+B+"HawkingPotential.lean\n")
def back_e(t): return t+('' if t.endswith('\n') else '\n')+rows
def mods_e(t):
    k=f"Vendor.Whole.Dec23.ChemicalPotential.HartnollLevel\t{B}HartnollLevel.lean\t\t.\t\t\t\n"
    return sub(t,k,k+''.join(f"Vendor.Whole.Dec23.ChemicalPotential.{m}\t{B}{m}.lean\t\t.\t\t\t\n" for m in('HawkingPotential','RicciStep')))
def vend_e(t):
    k='import Vendor.Whole.Dec23.ChemicalPotential.HartnollLevel\n'
    return sub(t,k,k+''.join(f'import Vendor.Whole.Dec23.ChemicalPotential.{m}\n' for m in('HawkingPotential','RicciStep')))
sh=[('dag/STATE.md',state_e),('dag/backlog.tsv',back_e),('scripts/intake_modules.tsv',mods_e),('Vendor.lean',vend_e)]
if __name__=='__main__':
    for f,e in sh: w=open(R+f).read(); open(R+f,'w').write(e(w)); print('edited',f)
