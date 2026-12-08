# The group of the complement of the three surgery tori in X(0,0,0), and of the exterior
# W(w03, w12, w45), as a graph of groups (blueprint/spikes/X-twisted-unknot-family.md,
# Section 9). GAP 4; for example
#
#   nix shell nixpkgs#gap -c gap -q scripts/torus-triple-complement.g
#
# Output: the complement of the three tori has H1 = Z^3 and 270 homomorphisms to S3 (a
# group with three generators has at most 216); killing one meridian leaves a free group
# of rank two and killing two leaves Z; and W(w) with its caps has trivial group when a
# twist number is zero. All of this for each of the cap slopes tried.
#
# Vertex O (X (2.4)-(2.5), path order): generators p, q, y, b = x4, c = x5.
# Cable bar: stable letter t67. Handle bar j: circle factor = fibre of its first seam,
# strand meridians a, e, meridian l of the curve c_j, stable letter t for the second seam.
# The drilled bar group is <a, e, l | [ae, l]> x Z; filling with twist number w imposes
# l = (ae)^w.

F := FreeGroup("p","q","y","b","c","t67",
  "a03","e03","l03","t03","a12","e12","l12","t12","a45","e45","l45","t45");
AssignGeneratorVariables(F);
cm := function(u,v) return u*v*u^-1*v^-1; end;

# Seam fibres and leg sections in pi_1(O). In each seam the three sections R, S, D commute
# with the fibre X and satisfy R S D = X^e (Table 1); this is checked in the bundle group
# by scripts/check-torus-triple-bundle.py.
x7 := c*q*y;; x6 := b^2*p*q;; z := (p*q*y)^-1;;
al := (c*b)^-1;;            # the loop A
x3 := al^2*z;;              # fibre of seam 3, central in <p, q, y, al>
s38 := p^-1*al;;            # (s38)^2 = y x3
s39 := al*z;;               # (s39)^2 = z x3
s18 := (b*x7)^-1*y;;        # leg 8 of seam 1
s29 := (b*c)^-1*z;;         # leg 9 of seam 2

relO := [ b^-1*q*b*p^-1, b^-1*p*b*(p*q*p^-1)^-1, cm(b,y), cm(c,p),
          c^-1*q*c*((q*y)*q*(q*y)^-1)^-1, c^-1*y*c*((q*y)*y*(q*y)^-1)^-1, x7*q^2 ];

# Cable bar: seam 6 -> seam 7 by x6 -> -x7, x_r -> x_s - x7 (Table 2, k = 1).
relCable := [ t67*q*t67^-1*(c*x7^-1)^-1, t67*b*t67^-1*(q*y*q^-1*x7^-1)^-1,
              t67*(b*p)*t67^-1*q^-1, t67*x6*t67^-1*x7 ];

# Handle bar. First seam: fibre Xi, self legs R, S, external leg D, Euler number ei, self
# twist ki. Second seam likewise; eps is the sign of the external match.
bar := function(a,e,l,t, Xi,R,S,D,ei,ki, Xj,Rp,Sp,Dp,ej,kj, eps)
  local s, r;
  s := Xi;
  r := [ cm(s,a), cm(s,e), cm(s,l), cm(a*e,l),
         R^-1*a*s^ki, S^-1*l*a^-1*l^-1, D^-1*cm(a,l)^-1*s^(ei-ki),
         t*Xj*t^-1*s^(-eps) ];
  if eps = 1 then
    Append(r, [ t*Rp*t^-1*(e*s^kj)^-1, t*Sp*t^-1*(l*e^-1*l^-1)^-1,
                t*Dp*t^-1*(cm(e,l)^-1*s^(ej-kj))^-1 ]);
  else
    Append(r, [ t*Rp*t^-1*(e^-1*s^(-kj))^-1, t*Sp*t^-1*(e*l*e*l^-1*e^-1)^-1,
                t*Dp*t^-1*(cm(e,l)*s^(-(ej-kj)))^-1 ]);
  fi;
  return r;
end;
rel03 := bar(a03,e03,l03,t03, p,x6,x3,c,3,2,  x3,s38,s39,p,1,1,  1);
rel12 := bar(a12,e12,l12,t12, y,b,x7,s18,1,1, z,b,c,s29,1,0,    -1);
rel45 := bar(a45,e45,l45,t45, b,x6,y,z,2,1,   c,p,x7,z,1,2,     -1);
relW := Concatenation(relO, relCable, rel03, rel12, rel45);

# Cap words: the circuits of X (2.3). A self passage reads l^-1 (first seam, from R to S)
# or t^-1 l^-1 t, t^-1 l^-1 e^-1 t (second seam, eps = 1, -1); an external passage reads
# a t; slot changes read b^-1 (0|6), c (2|3), y^-1 b (1|3), q^-1 (1|7) and 1 elsewhere.
m0 := l03*b^-1*t67^-1*t45^-1*e45*l45*t45*a03*t03;   # based at 0:3, torus <p, x3>
m1 := t03^-1*l03^-1*t03*c*t12^-1*a12^-1*y^-1*b;     # based at 3:8, torus <x3, s38>
m2 := l12^-1*q^-1*t67*l45^-1;                       # based at 1:4, torus <y, b>
m3 := t12^-1*l12^-1*e12^-1*t12*t45^-1*a45^-1;       # based at 2:4, torus <z, b>
tor := [[p,x3],[x3,s38],[y,b],[z,b]];
caps := function(n)   # cap slopes m_j + n[j][1] u_j + n[j][2] v_j
  return List([1..4], j -> [m0,m1,m2,m3][j]*tor[j][1]^n[j][1]*tor[j][2]^n[j][2]);
end;
mu := [a03*e03, a12*e12, a45*e45];;  lam := [l03,l12,l45];;
fill := w -> List([1..3], i -> lam[i]*mu[i]^(-w[i]));

simplified := function(rels)
  local P;
  P := PresentationFpGroup(F/rels); TzOptions(P).printLevel := 0; TzGoGo(P);
  return FpGroupPresentation(P);
end;
homs := function(rels, Q)
  local H, fg, rl;
  H := simplified(rels); fg := FreeGeneratorsOfFpGroup(H); rl := RelatorsOfFpGroup(H);
  return Number(Tuples(Elements(Q), Length(fg)),
    tup -> ForAll(rl, r -> MappedWord(r, fg, tup) = One(Q)));
end;

zero := [[0,0],[0,0],[0,0],[0,0]];;
slopes := [zero, [[1,0],[1,0],[1,0],[1,0]], [[0,1],[0,1],[0,1],[0,1]],
           [[-1,2],[1,-1],[2,1],[-1,3]]];;
S3 := SymmetricGroup(3);;

Print("H1 of the exterior of the tori in W: ", AbelianInvariants(F/relW), "\n");
for n in slopes do
  C := Concatenation(relW, caps(n));
  Print("cap slopes ", n, "\n");
  Print("  H1 of the complement: ", AbelianInvariants(F/C), "\n");
  Print("  #Hom(complement, S3) = ", homs(C, S3), " (free of rank three: 216)\n");
  for S in [[1],[2],[3],[1,2],[1,3],[2,3]] do
    H := simplified(Concatenation(C, lam{S}));
    Print("  killing meridians ", S, ": ", Length(GeneratorsOfGroup(H)), " generators, ",
          Length(RelatorsOfFpGroup(H)), " relators after Tietze\n");
  od;
  for w in [[0,0,0],[0,0,1],[2,0,1],[1,0,-3]] do
    H := simplified(Concatenation(C, fill(w)));
    Print("  X", w, ": ", Length(GeneratorsOfGroup(H)), " generators after Tietze\n");
  od;
od;
QUIT;
