# Writes the Lean tables and derivative lemmas of KerrVacuum from the exact tensors of tables.sage.
import sys
QUIET=True; load('tables.sage'); load('compact.sage')
OUT='../../KerrVacuum/'
def poly(P0):
    """expression tree of a polynomial"""
    ts=[]
    for co,mo in zip(P0.coefficients(),P0.monomials()):
        assert co.denominator()==1
        fs=[('v',str(x),e) for x,e in zip(P0.parent().gens(),mo.exponents()[0]) if e>0]
        ts.append((ZZ(co),fs))
    return ts
def tree(x):
    """rational function -> (numerator factors, denominator factors) with S,D,v recognised; integer content"""
    x=F(x)
    if x==0: return None
    fa=x.factor(); u=QQ(fa.unit()); num=[];den=[]; ev=[0,0]
    for p,e in fa:
        p=P(p)
        def put(name,e):
            (num if e>0 else den).append((name,abs(e)))
        if p==S: put('S',e)
        elif p==-S: put('S',e); u*=(-1)**e
        elif p==P(A-h): put('D',e)
        elif p==P(h-A): put('D',e); u*=(-1)**e
        elif p==c-1: ev[0]+=e
        elif p==c+1: ev[1]+=e
        elif p in P.gens(): put(str(p),e)
        else:
            fc=compact(p); u*=QQ(fc.unit())^e
            for q,e1 in fc:
                if len(q.monomials())==1 and q.degree()==1:
                    u*=q.lc()^(e*e1); put(str(q/q.lc()),e*e1)
                else: put(q,e*e1)
    k=min(ev,key=abs) if ev[0]*ev[1]>0 else 0
    if k: (num if k>0 else den).append(('v',abs(k))); u*=(-1)**k
    ev=[ev[0]-k,ev[1]-k]
    for q,e in zip((c-1,c+1),ev):
        if e: (num if e>0 else den).append((q,abs(e)))
    return u,num,den
def pw(b,e): return b if e==1 else ('pow',b,e)
SQ=('add',('pow',('x','r'),int(2)),('pow',('x','a'),int(2)))
def sym(n): return SQ if n=='A' else ('x',n)
def ptree(p):
    out=None
    for co,fs in (sorted(poly(p),key=lambda z:z[0]<0)):
        t=None
        if abs(co)!=1 or not fs: t=('n',int(abs(co)))
        for _,n,e in fs:
            f=pw(sym(n),int(e)); t=f if t is None else ('mul',t,f)
        if out is None: out=('neg',t) if co<0 else t
        else: out=('sub',out,t) if co<0 else ('add',out,t)
    return out
def ex(x):
    if F(x)==0: return ('n',int(0))
    u,num,den=tree(x)
    def pr(l,k):
        t=('n',int(k)) if k!=1 else None
        for n,e in l:
            f=pw(sym(n) if isinstance(n,str) else ptree(n),int(e)); t=f if t is None else ('mul',t,f)
        return t if t is not None else ('n',int(1))
    n=pr(num,abs(u.numerator())); d=pr(den,u.denominator())
    t=n if d==('n',int(1)) else ('div',n,d)
    return ('neg',t) if u<0 else t
PR={'add':(1,'+'),'sub':(1,'-'),'mul':(2,'*'),'div':(2,'/')}
def s(t,m,l=0):
    k=t[0]
    if k=='n': return str(t[1])
    if k=='x': return m.get(t[1],t[1])
    if k=='pow': return s(t[1],m,3)+' ^ '+str(t[2]) if t[1][0]=='x' else '('+s(t[1],m)+') ^ '+str(t[2])
    if k=='neg':
        r0='-'+s(t[1],m,3); return '('+r0+')' if l>0 else r0
    q,o=PR[k]; r0=s(t[1],m,q)+' '+o+' '+s(t[2],m,q+1); return '('+r0+')' if l>q else r0
def jet(t):
    k=t[0]
    if k=='n': return '(Jet.const %d p)'%t[1]
    if k=='x': return {'a':'(Jet.const a p)','r':'(Jet.r p)','c':'(Jet.c p)','S':'J.S','D':'J.D','v':'J.v','h':'J.h','h1':'J.h1'}[t[1]]
    if k=='pow': return '%s.pow%d'%(jet(t[1]),t[2])
    if k=='neg': return '%s.neg'%jet(t[1])
    if k=='div': return '(%s.div %s (by have := J.S0; have := J.D0; have := J.v0; positivity))'%(jet(t[1]),jet(t[2]))
    return '(%s.%s %s)'%(jet(t[1]),k,jet(t[2]))
SC=[]; SEEN={}
def asc(e):
    # long entries become scalar definitions of their own, so that each is elaborated once
    if e=='0': return e
    if len(e)<60: return e
    if e not in SEEN:
        SEEN[e]='ent%d'%(len(SEEN)+1)
        SC.append('@[kerr_tab] def %s %s : ℝ :=\n  %s\n\n'%(SEEN[e],ARG2,e))
    return SEEN[e]+' a r c S D v h '+EXTRA[0]
EXTRA=['h1 h2']
def mat(f): return '!!['+';\n      '.join(', '.join(asc(s(ex(f(i,j)),{})) for j in R4) for i in R4)+']'
def ten(f): return '![\n    '+',\n    '.join(mat(lambda i,j:f(l,i,j)) for l in R4)+']'
def W(e,f):
    EXTRA[0]=e; r0=f(); EXTRA[0]='h1 h2'; return r0
HEAD='''set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.GravityLaw.KerrVacuum

'''
ARG='(a r c S D v h : ℝ)'; ARG1='(a r c S D v h h1 : ℝ)'; ARG2='(a r c S D v h h1 h2 : ℝ)'
o='''/-!
# The tables of the Kerr ansatz

The metric, its inverse, the first partials of the metric, the Christoffel symbols and their partials, the Riemann and Ricci
tensors of the Kerr ansatz, as functions of the numbers `a, r, c`, `S = r² + a²c²`, `D = r² + a² - h`, `v = 1 - c²` and the values
`h, h1, h2` of the radial function and its two derivatives.

On the proof path: `KerrVacuum` proves that the tensors defined from the metric are equal to these tables.
-/

'''+HEAD
o+='/-- The metric `g_{ij}`, `(t, r, c, φ)`. -/\n@[kerr_tab] def gT '+ARG+' : Matrix (Fin 4) (Fin 4) ℝ :=\n    !![-1 + h / S, 0, 0, -(a * h * v) / S;\n      0, S / D, 0, 0;\n      0, 0, S / v, 0;\n      -(a * h * v) / S, 0, 0, v * (r ^ 2 + a ^ 2 + a ^ 2 * h * v / S)]\n\n'
o+='/-- The inverse metric `g^{ij}`. -/\n@[kerr_tab] def giT '+ARG+' : Matrix (Fin 4) (Fin 4) ℝ :=\n    !![-((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * D * v) / (S * D), 0, 0, -(a * h) / (S * D);\n      0, D / S, 0, 0;\n      0, 0, v / S, 0;\n      -(a * h) / (S * D), 0, 0, (D - a ^ 2 * v) / (S * D * v)]\n\n'
o+='@@SC@@'
o+='/-- `∂_r g_{ij}`. -/\n@[kerr_tab] def gTr '+ARG1+' : Matrix (Fin 4) (Fin 4) ℝ :=\n    '+W('h1 0',lambda:mat(lambda i,j:pd(g[i,j],1)))+'\n\n'
o+='/-- `∂_c g_{ij}`. -/\n@[kerr_tab] def gTc '+ARG+' : Matrix (Fin 4) (Fin 4) ℝ :=\n    '+W('0 0',lambda:mat(lambda i,j:pd(g[i,j],2)))+'\n\n'
T='Fin 4 → Matrix (Fin 4) (Fin 4) ℝ'
o+='/-- The Christoffel symbols `Γ^l_{ij}`, at `l i j`. -/\n@[kerr_tab] def Gm '+ARG1+' : '+T+' :=\n  '+W('h1 0',lambda:ten(lambda l,i,j:Gam[l,i,j]))+'\n\n'
o+='/-- `∂_r Γ^l_{ij}`. -/\n@[kerr_tab] def Gmr '+ARG2+' : '+T+' :=\n  '+ten(lambda l,i,j:pd(Gam[l,i,j],1))+'\n\n'
o+='/-- `∂_c Γ^l_{ij}`. -/\n@[kerr_tab] def Gmc '+ARG1+' : '+T+' :=\n  '+W('h1 0',lambda:ten(lambda l,i,j:pd(Gam[l,i,j],2)))+'\n\n'
o+='/-- The Ricci tensor `R_{kj}`. -/\n@[kerr_tab] def RicT '+ARG2+' : Matrix (Fin 4) (Fin 4) ℝ :=\n    '+mat(lambda i,j:Ric[i,j])+'\n\n'
for i in R4:
    for j in range(i+1,4):
        o+='/-- The Riemann components `R^l_{k%d%d}`, at `l k`. -/\n@[kerr_tab] def R%d%d %s : Matrix (Fin 4) (Fin 4) ℝ :=\n    %s\n\n'%(i,j,i,j,ARG2,mat(lambda l,k:Rm[l,k,i,j]))
o+='''/-- The Riemann tensor `R^l_{kij}`, at `i j l k`. -/
def RmT (a r c S D v h h1 h2 : ℝ) : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
'''
X=' a r c S D v h h1 h2'
o+='  ![\n    '+',\n    '.join('!['+', '.join('0' if i==j else ('R%d%d'%(i,j)+X if i<j else '-R%d%d'%(j,i)+X) for j in R4)+']' for i in R4)+']\n\n'
o+='end RH.GravityLaw.KerrVacuum\n'
o=o.replace('@@SC@@','/-! The longer entries of the tables, each a function of the same numbers. -/\n\n'+''.join(SC))
open(OUT+'Tables.lean','w').write('import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.Attr\nimport Mathlib.Data.Matrix.Mul\nimport Mathlib.LinearAlgebra.Matrix.Notation\nimport Mathlib.Data.Real.Basic\n\n'+o)

# jets of the Christoffel symbols
m={'r':'q 1','c':'q 2','S':'S q','D':'D q','v':'v q','h':'h q','h1':'h1 q'}
mp={'r':'p 1','c':'p 2','S':'S p','D':'D p','v':'v p','h':'h p','h1':'h1 p'}
class Mp(dict): pass
o='''/-!
# The partials of the Christoffel table

Each entry of the Christoffel table `Gm` of the Kerr ansatz, as a function on the chart, has the partials of the tables `Gmr` and `Gmc`.

On the proof path: these partials enter the Riemann tensor of the Kerr ansatz.
-/

'''+HEAD+'''variable {a h2 : ℝ} {S D v h h1 : Coord 4 → ℝ} {p : Coord 4}

'''
names={}
for l in R4:
    for i in R4:
        for j in range(i,4):
            x=Gam[l,i,j]
            if x==0: continue
            n='jet_%d%d%d'%(l,i,j); names[l,i,j]=names[l,j,i]=n
            def par(t,m): return s(t,m)
            o+='theorem %s (J : Jets a h2 S D v h h1 p) : Jet (fun q => %s) p\n    (%s)\n    (%s) :=\n  Jet.congr %s\n    (by kfin J.rel) (by kfin J.rel)\n\n'%(n,s(ex(x),m),s(ex(pd(x,1)),{**mp,'h2':'h2'}),s(ex(pd(x,2)),mp),jet(ex(x)))
o+='''/-- **The partials of every Christoffel symbol of the table.** -/
theorem jet_Gm (J : Jets a h2 S D v h h1 p) (l i j : Fin 4) :
    Jet (fun q => Gm a (q 1) (q 2) (S q) (D q) (v q) (h q) (h1 q) l i j) p
      (Gmr a (p 1) (p 2) (S p) (D p) (v p) (h p) (h1 p) h2 l i j)
      (Gmc a (p 1) (p 2) (S p) (D p) (v p) (h p) (h1 p) l i j) := by
  fin_cases l <;> fin_cases i <;> fin_cases j
  exacts ['''+',\n    '.join(', '.join('%s J'%names[l,i,j] if (l,i,j) in names else 'Jet.const 0 p' for j in R4) for l in R4 for i in R4)+''']

end RH.GravityLaw.KerrVacuum
'''
open(OUT+'JetGamma.lean','w').write('import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.Rel\n\n'+o)
# consistency: every printed tree evaluates to the tensor it came from
gex={(0,0):('add',('neg',('n',int(1))),('div',('x','h'),('x','S'))),
 (1,1):('div',('x','S'),('x','D')),(2,2):('div',('x','S'),('x','v')),
 (0,3):('div',('neg',('mul',('mul',('x','a'),('x','h')),('x','v'))),('x','S')),
 (3,3):('mul',('x','v'),('add',SQ,('div',('mul',('mul',('pow',('x','a'),int(2)),('x','h')),('x','v')),('x','S'))))}
o='''/-!
# The partials of the metric table

Each entry of the metric table `gT` of the Kerr ansatz, as a function on the chart, has the partials of the tables `gTr` and `gTc`.

On the proof path: these partials enter the Christoffel symbols of the Kerr ansatz.
-/

'''+HEAD+'''variable {a h2 : ℝ} {S D v h h1 : Coord 4 → ℝ} {p : Coord 4}

'''
nm={}
for (i,j),t in gex.items():
    n='jet_g%d%d'%(i,j); nm[i,j]=nm[j,i]=n
    o+='theorem %s (J : Jets a h2 S D v h h1 p) : Jet (fun q => %s) p\n    (%s)\n    (%s) :=\n  Jet.congr %s\n    (by kfin J.rel) (by kfin J.rel)\n\n'%(n,s(t,m),s(ex(pd(g[i,j],1)),mp),s(ex(pd(g[i,j],2)),mp),jet(t))
o+='''/-- **The partials of every component of the metric table.** -/
theorem jet_gT (J : Jets a h2 S D v h h1 p) (i j : Fin 4) :
    Jet (fun q => gT a (q 1) (q 2) (S q) (D q) (v q) (h q) i j) p
      (gTr a (p 1) (p 2) (S p) (D p) (v p) (h p) (h1 p) i j)
      (gTc a (p 1) (p 2) (S p) (D p) (v p) (h p) i j) := by
  fin_cases i <;> fin_cases j
  exacts ['''+',\n    '.join(', '.join('%s J'%nm[i,j] if (i,j) in nm else 'Jet.const 0 p' for j in R4) for i in R4)+''']

end RH.GravityLaw.KerrVacuum
'''
open(OUT+'JetMetric.lean','w').write('import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.Rel\n\n'+o)
