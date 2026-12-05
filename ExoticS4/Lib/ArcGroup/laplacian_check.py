# Exact check of  d∂ + ∂d = 2w - Cas/2  on the weight-w part of Λ((u sl2[u])^*), w <= N.
# Usage: python3 -I laplacian_check.py 5
import itertools, sys
from fractions import Fraction as Fr
N=int(sys.argv[1])
# basis of n^- = u^{-1} sl2[u^{-1}] : (a,j), a in 'ehf', j=1..N ; generator (a,j) <-> a u^{-j}
gens=[(a,j) for j in range(1,N+1) for a in 'ehf']
idx={g:i for i,g in enumerate(gens)}
br0={('e','f'):[('h',1)],('f','e'):[('h',-1)],('h','e'):[('e',2)],('e','h'):[('e',-2)],('h','f'):[('f',-2)],('f','h'):[('f',2)]}
def br(x,y,mode):  # bracket in n^- (mode=-1) truncated at N
    (a,i),(b,j)=x,y
    if i+j>N: return []
    return [((c,i+j),co) for c,co in br0.get((a,b),[])]
def wedge_gen(g,mono):  # g ∧ mono, returns (sign, mono') or None
    if g in mono: return None
    pos=sum(1 for m in mono if idx[m]<idx[g])
    new=tuple(sorted(mono+(g,),key=lambda m:idx[m]))
    return ((-1)**pos,new)
def add(d,k,v):
    if v!=0:
        d[k]=d.get(k,0)+v
        if d[k]==0: del d[k]
# ∂ : homology boundary of n^- on Λ n^-
def bd(mono):
    out={}
    k=len(mono)
    for i in range(k):
        for j in range(i+1,k):
            rest=mono[:i]+mono[i+1:j]+mono[j+1:]
            for g,co in br(mono[i],mono[j],-1):
                r=wedge_gen(g,rest)
                if r: add(out,r[1],Fr(co)*r[0]*(-1)**(i+j+1))
    return out
# d : CE differential of n = u sl2[u] on Λ(n^*), n^* identified with n^- via trace form:
# ξ(a,j) <-> dual(a) u^{-j}: dual(e)=f, dual(f)=e, dual(h)=h/2.
# pairing <a u^{-i}, b u^{j}> = δ_ij tr(ab): tr(ef)=1, tr(hh)=2.
tr={('e','f'):1,('f','e'):1,('h','h'):2}
def pair(x,y): return tr.get((x[0],y[0]),0) if x[1]==y[1] else 0
ngens=gens  # basis of n: (a,j) <-> a u^j
dualb={}    # dual basis in n^-: for n-basis elt x, the element of n^- pairing 1 with x
for (a,j) in gens:
    da={'e':('f',1),'f':('e',1),'h':('h',Fr(1,2))}[a]
    dualb[(a,j)]=((da[0],j),da[1])
def dgen(y):  # y in n^- as functional on n: (dy)(x1,x2) = -y([x1,x2]); dy = -sum_{x1<x2} y([x1,x2]) x1^* ∧ x2^*
    out={}
    for p in range(len(gens)):
        for q in range(p+1,len(gens)):
            x1,x2=gens[p],gens[q]
            val=sum(Fr(co)*pair(y,g) for g,co in br(x1,x2,1))
            if val!=0:
                (g1,c1),(g2,c2)=dualb[x1],dualb[x2]
                r=wedge_gen(g1,(g2,))
                add(out,r[1],-val*c1*c2*r[0])
    return out
dg={g:dgen(g) for g in gens}
def mulmono(m1,m2):
    s=1; cur=m2
    for g in reversed(m1):
        r=wedge_gen(g,cur)
        if r is None: return None
        s*=r[0]; cur=r[1]
    return s,cur
def dmono(mono):
    out={}
    for i,g in enumerate(mono):
        left=mono[:i]; right=mono[i+1:]
        for m2,c in dg[g].items():
            r=mulmono(m2,right)
            if r is None: continue
            r2=mulmono(left,r[1])
            if r2 is None: continue
            add(out,r2[1],c*r[0]*r2[0]*(-1)**i)
    return out
def act(a,mono):  # adjoint action of constant a in sl2 on Λ n^-
    out={}
    for i,g in enumerate(mono):
        for c,co in br0.get((a,g[0]),[]):
            rest=mono[:i]+mono[i+1:]
            r=wedge_gen((c,g[1]),rest)
            if r: add(out,r[1],Fr(co)*r[0]*(-1)**i)
    return out
def lin(f,vec):
    out={}
    for m,c in vec.items():
        for m2,c2 in f(m).items(): add(out,m2,c*c2)
    return out
def weight(m): return sum(g[1] for g in m)
for w in range(1,N+1):
    monos=[m for k in range(1,w+1) for m in itertools.combinations(gens,k) if weight(m)==w]
    ok=True; vals={(2,-Fr(1,2)):True,(-2,Fr(1,2)):True,(1,-Fr(1,4)):True,(-1,Fr(1,4)):True}
    for m in monos:
        v={m:Fr(1)}
        L={}
        for k_,c in lin(dmono,bd(m)).items(): add(L,k_,c)
        for k_,c in lin(bd,dmono(m)).items(): add(L,k_,c)
        # Casimir = ef+fe+h^2/2
        C={}
        for (x,y,co) in [('e','f',1),('f','e',1),('h','h',Fr(1,2))]:
            for k_,c in lin(lambda mm:act(x,mm),act(y,m)).items(): add(C,k_,c*co)
        # test L = alpha*w*id + beta*C : collect residual for candidates
        for (al,be) in list(vals):
            R=dict(L); add(R,m,-al*w)
            for k_,c in C.items(): add(R,k_,-be*c)
            if R: vals[(al,be)]=False
        dd=lin(dmono,dmono(m)); bb=lin(bd,bd(m))
        if dd or bb: ok=False
    print(w,len(monos),"d2=0,∂2=0:",ok,"L = a*w + b*Cas for (a,b) in",[(str(a),str(b)) for (a,b),v in vals.items() if v])
