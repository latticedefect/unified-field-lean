import re, json
SRC='/Users/tomblackburn/Developer/rh-lean/Vendor/Whole/Nov05/EFBridge.lean'
L=open(SRC).read().split('\n')
J=json.load(open('decls.json')); D=J['decls']; X=set(J['X'])
SUBNS=['Xi','ArchKernel','ExplicitFormulaWindows','ArchWeld','GuinandWeil','PoleTerms','Assembly','TheSwing']
MATHLIB=[l for l in L[:404] if l.startswith('import Mathlib')]
def rename_ns(t):
    for s in SUBNS:
        t=re.sub(r'\bRH\.Thesis\.'+s+r'\b','RH.FieldWeilLevels.'+s,t)
    t=re.sub(r'^namespace RH\.Thesis$','namespace RH.FieldWeilLevels',t,flags=re.M)
    t=re.sub(r'^(namespace RH\.FieldWeilLevels(\.\w+)?)$',r'\1\nopen RH.Thesis',t,flags=re.M)
    t=re.sub(r'^end RH\.Thesis$','end RH.FieldWeilLevels',t,flags=re.M)
    return t
def unprivate(t):
    t=re.sub(r'^(@\[[^\]]*\]\s*)?private ',r'\1',t,flags=re.M)
    return t
struct_re=re.compile(r'^(section|noncomputable section|end\b|namespace |open |variable )')
# comment state
incom=[False]*len(L); depth=0
for i,l in enumerate(L):
    incom[i]=depth>0; j=0
    while j<len(l):
        if depth==0 and l.startswith('--',j): break
        if l.startswith('/-',j): depth+=1; j+=2; continue
        if depth>0 and l.startswith('-/',j): depth-=1; j+=2; continue
        j+=1
def emit(lo,hi,select,insert_var=False):
    """lines lo..hi (1-based incl.); structural lines + selected decl chunks"""
    out=[]; starts={d['p']:d for d in D}
    i=lo-1
    while i<hi:
        if i in starts:
            d=starts[i]
            if select(d): out.append('\n'.join(L[d['p']:d['e']]))
            i=d['e']; continue
        l=L[i]
        if not incom[i] and struct_re.match(l):
            out.append(l)
            if insert_var and l.startswith('namespace '):
                out.append('\nvariable (Ξ : ℂ → ℂ) [RH.FieldWeilLevels.Xi.ZeroData Ξ]\n')
        i+=1
    return '\n'.join(out)
def tidy(t):
    t=re.sub(r'\n{3,}','\n\n',t)
    # drop empty section/namespace pairs
    for _ in range(3):
        t=re.sub(r'section\n+((?:open|variable) [^\n]*\n+)*namespace (\S+)\n+((?:open|variable|noncomputable section|end)[^\n]*\n+)*?end \2\n+end\n','',t)
    return t
HDR_COMMON='set_option autoImplicit false\n'
# ---------- Window A / B
gen=lambda d: d['name'] not in X
genA=lambda d: d['name'] not in X and not (469<=d['h']+1<=1366 or 2362<=d['h']+1<=5137)
wa=emit(418,6095,genA); wb=emit(6096,9702,gen)
def wrap_module(imports,body,doc):
    return '\n'.join(imports)+'\n\n'+doc+'\n'+HDR_COMMON+'\n'+body+'\n'
imports_base=['import Definitions.Def_RH_Thesis_WeilForm','import Definitions.Def_RH_Thesis_Xi','import Definitions.Def_RH_Thesis_Zeros']+MATHLIB
open('WindowA.body','w').write(tidy(unprivate(rename_ns(wa))))
open('WindowB.body','w').write(tidy(unprivate(rename_ns(wb))))
# ---------- Hadamard / ZeroSide (Ξ)
HAD_EXCL={'xi_differentiable','xi_zero','xi_one','xi_eq_completed','xi_zero_iff','completedRiemannZeta₀_growth_on_strip','xi_growth','stability_of_formula_of_rh','xi_one_sub'}
ZS_EXCL={'logDeriv_xi_split','completedRiemannZeta_ne_zero_of_one_lt_re','driver','logDeriv_xi_line_split','driver_eq_rightLine','driver_split_zeroLine','driver_eq_piZeroSum','weilForm_eq_zeroSum_complex','explicit_formula_windows_weighted'}
had=emit(469,1366,lambda d: d['name'] not in HAD_EXCL, insert_var=True)+'\n'+emit(2362,5137,lambda d: d['name'] not in HAD_EXCL, insert_var=True)
zs=emit(6096,9702,lambda d: d['name'] in X and d['name'] not in ZS_EXCL, insert_var=True)
PRELUDE_NAMES=['xi_differentiable','xi_zero','xi_one','xi_growth','xi_one_sub','xi_strip']
XN=sorted((X-HAD_EXCL-ZS_EXCL)|set(PRELUDE_NAMES), key=len, reverse=True)
json.dump(XN,open('xnames.json','w'))
def xi_transform(t):
    t=rename_ns(unprivate(t))
    # protect declaration headers
    def prot(m): return m.group(1)+'@@'+m.group(2)
    t=re.sub(r'^((?:@\[[^\]]*\]\s*)?(?:noncomputable )?(?:protected )?(?:theorem|lemma|def|instance|abbrev) )(\S+)',prot,t,flags=re.M)
    t=re.sub(r"(?<![\w.'@])xi(?![\w'₀-₉])",'Ξ',t)
    for n in XN:
        if n.startswith('_inst'): continue
        t=re.sub(r"(?<![\w.'@])"+re.escape(n)+r"(?![\w'₀-₉])",'('+n+' Ξ)',t)
    t=t.replace('@@','')
    for dn in ['xiDivisor','XiZeros','xiFactor','xiProduct','xiQuotient','logDerivDiff','zeroTerm','xiZerosReflect']:
        w='('+dn+' Ξ)'
        t=re.sub(r'(?<=[\[,] )'+re.escape(w)+r'(?=\s*[,\]])',dn,t)
        t=re.sub(r'(?<=\[)'+re.escape(w)+r'(?=\s*[,\]])',dn,t)
        t=re.sub(r'(\bunfold(?: \S+)*?) '+re.escape(w),r'\1 '+dn,t)
        t=re.sub(r'(\bunfold(?: \S+)*?) '+re.escape(w),r'\1 '+dn,t)
    return t
open('Hadamard.body','w').write(tidy(xi_transform(had)))
open('ZeroSide.body','w').write(tidy(xi_transform(zs)))
print('ok', len(wa.split('\n')), len(wb.split('\n')), len(had.split('\n')), len(zs.split('\n')))
