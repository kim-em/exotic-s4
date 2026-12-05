# Exact check, for modes up to 5, of the two identities to which the Laplacian identity reduces
# (ExoticS4.ArcGroup.laplacian_eq_of): (b) the antisymmetrisation of
#   s(x,y) = x.δ(y) - δ([x,y]) - y.δ(x) + (1/2) Σ_a ([x^a,x]⊗[x_a,y] + [x_a,x]⊗[x^a,y])
# lies in const∧L, and (a) bracket(δ(z u^m)) = -2(m-1) z u^m.  Usage: python3 -I cocycle_check.py
from fractions import Fraction as Fr
import itertools
br0={('e','f'):[('h',1)],('f','e'):[('h',-1)],('h','e'):[('e',2)],('e','h'):[('e',-2)],('h','f'):[('f',-2)],('f','h'):[('f',2)]}
def add(d,k,v):
    if v!=0:
        d[k]=d.get(k,0)+v
        if d[k]==0: del d[k]
def br(x,y):  # basis elts (a,i),(b,j) of L = sl2[u]
    return {(c,x[1]+y[1]):Fr(co) for c,co in br0.get((x[0],y[0]),[])}
def brv(X,Y):
    out={}
    for x,cx in X.items():
        for y,cy in Y.items():
            for g,c in br(x,y).items(): add(out,g,cx*cy*c)
    return out
dual=[('e','f',Fr(1)),('f','e',Fr(1)),('h','h',Fr(1,2))]  # (x_a, x^a) with coefficient
def delta(x):  # x basis elt (z,m)
    z,m=x; out={}
    for i in range(1,m):
        for a,a2,co in dual:
            for g,c in br((z,0),(a2,0)).items():
                add(out,((a,i),(g[0],m-i)),Fr(1,2)*co*c)
    return out
def deltav(X):
    out={}
    for x,cx in X.items():
        for t,c in delta(x).items(): add(out,t,cx*c)
    return out
def act(x,T):  # x basis elt acting on tensor
    out={}
    for (p,q),c in T.items():
        for g,c2 in br(x,p).items(): add(out,(g,q),c*c2)
        for g,c2 in br(x,q).items(): add(out,(p,g),c*c2)
    return out
def s(x,y):
    out={}
    for t,c in act(x,delta(y)).items(): add(out,t,c)
    for t,c in deltav(br(x,y)).items(): add(out,t,-c)
    for t,c in act(y,delta(x)).items(): add(out,t,-c)
    for a,a2,co in dual:
        for (p,q) in [(a2,a),(a,a2)]:
            for g1,c1 in br((p,0),x).items():
                for g2,c2 in br((q,0),y).items(): add(out,(g1,g2),Fr(1,2)*co*c1*c2)
    return out
def antisym_mod_const(T):
    out={}
    for (p,q),c in T.items():
        if p[1]==0 or q[1]==0: continue
        add(out,(p,q),c); add(out,(q,p),-c)
    return out
bad=0
for m in range(0,6):
    for n in range(0,6):
        for a in 'ehf':
            for b in 'ehf':
                r=antisym_mod_const(s((a,m),(b,n)))
                if r: bad+=1; print("FAIL",a,m,b,n,r) if bad<4 else None
print("failures:",bad)
# (a): bracket(delta(x)) = -2(m-1) x for m>=1
ok=True
for m in range(1,7):
    for a in 'ehf':
        out={}
        for (p,q),c in delta((a,m)).items():
            for g,c2 in br(p,q).items(): add(out,g,c*c2)
        exp={(a,m):Fr(-2*(m-1))} if m!=1 else {}
        if out!=exp: ok=False
print("(a) ok:",ok)
