import subprocess, os, sys
sys.path.insert(0,'/private/tmp/claude-501/s/957847087435/scratchpad')
R='/Users/tomblackburn/Developer/rh-lean/'; S='/private/tmp/claude-501/s/957847087435/scratchpad/'
src=open(S+'file2.py').read(); exec(src[:src.index('# --- notes')]); exec(src[src.index('def state_e'):src.index("if __name__")])
def git(*x, env=None, inp=None):
    r=subprocess.run(['git',*x],cwd=R,capture_output=True,text=True,input=inp,env=env); assert r.returncode==0,(x,r.stderr); return r.stdout.strip()
msg='''Dec23: one Ricci step minimises cost plus relative entropy, and the step and the charged gas joined to the Hawking rungs, RicciStep and HawkingPotential (Tom: "Prove one flow step minimises cost plus relative entropy", "Join the Ricci step and today's gas to the Hawking work, then file it")

RicciStep: the record's edge step flowStep h kappa w = (1 - h kappa) w, normalised, is the only minimiser of sum C_e x_e + (1/h) relative entropy over the laws on the same edges, C_e = -(1/h) log(1 - h kappa_e) (step_decomp, lawStep_unique_min); the cost is at least the curvature and tends to it as h -> 0; the step is the one positive law with one chemical potential on every edge (equilibrium_step_iff), and fixes a law exactly when the curvature is constant on its edges (lawStep_fixed_iff). With Ollivier's curvature 1 - W1/d (at most 1, so every 0 < h < 1) it is a step on every reversible walk, again a reversible walk (ricciWalk, ricciWalk_c), its rows and its edge law the only minimisers (ricciWalk_row_min, ricciWalk_edge_min), at every step of the flow (ricciFlow_min) and on every half-step family (family_ricci_min). The heat flows of RH.RicciHorth, on every finite weighted graph and at every cascade level, and of RicciClip minimise the same kind of action with the square of the distance (graph_heat_min, level_heat_min, clip_heat_min); after a curvature step the heat flow goes to the new photon, given a gap (stepped_heat_tendsto). No one function is shown to decrease along the flow.

HawkingPotential, on RH.HawkingRungs (2026-11-22), missed by this folder's first commit: at the rung's temperature kappa(D)/2 pi the pair of energy omega and potential m Omega(D) has Hawking's numbers (hawking_number, hawking_charge) and converges exactly below superradiance, |m| Omega < omega (superradiance_threshold); at the rest rung the modes with m < omega empty and the superradiant ones stay (cold_dichotomy), the mode omega = m keeps 1/(e^(4 pi m) - 1) (bps_number); below it a rung has the number 1/phi (golden_number). Omega/kappa = 1/sinh eta, eta the photon's potential in Hartnoll's gas (potential_over_temperature, kap_tanh, rung_charge). Every Boltzmann law is a Ricci step and conversely (boltz_eq_lawStep, lawStep_eq_boltz); Hawking's law is the only minimiser of <omega> - Omega <m> - Phi <c> + T relative entropy (hawking_unique_min, hawking_eq_ricci; Phi a free number), and a mode has negative curvature in that step exactly when it is superradiant (superradiant_curvature).

67 new theorems (127 in the folder), standard axioms; peak about 7 GB. NOTES, STATE row and hecke_touch NOTES corrected in place, backlog, intake_modules; Vendor.lean with these modules' lines only; committed from a private index holding HEAD plus this change's blobs only.

Co-Authored-By: Claude Opus 5.6 <noreply@anthropic.com>
'''
base=git('rev-parse','HEAD'); env=dict(os.environ,GIT_INDEX_FILE=S+'idx2')
if os.path.exists(S+'idx2'): os.remove(S+'idx2')
d=[l for l in git('diff','-U0','--','intake/raw/plans_2026-11-22/hecke_touch/NOTES.md').split('\n') if l[:1] in '+-' and l[:3] not in('+++','---')]; assert len(d)<=4,d
git('read-tree',base,env=env)
new=['Vendor/Whole/Dec23/ChemicalPotential','intake/raw/plans_2026-12-23/chemical_potential','intake/raw/plans_2026-11-22/hecke_touch/NOTES.md']
git('add',*new,env=env)
for f,e in sh:
    t=subprocess.run(['git','show',base+':'+f],cwd=R,capture_output=True,text=True,check=True).stdout
    h=git('hash-object','-w','--stdin',inp=e(t)); git('update-index','--cacheinfo','100644,'+h+','+f,env=env)
assert git('rev-parse','HEAD')==base
r=subprocess.run(['git','commit','-q','-F','-'],cwd=R,env=env,capture_output=True,text=True,input=msg); print(r.returncode,r.stdout,r.stderr)
assert git('rev-parse','HEAD~1')==base
git('reset','-q','--',*new,*[f for f,_ in sh])
print(git('log','-1','--format=%h parent %p')); print(git('show','--stat','--format=','HEAD')); print('left:',git('status','--short','--',*new,*[f for f,_ in sh]))
