# GM.3 singular diagonal: explicit branch models

`ExoticS4/Lib/Movie/ProjectionBranch.lean` follows merged #279 and risk spike S8
(#293, committed report `0c5e1972c`). It proves local-model results, without
claiming a generic normal-form atlas or global event finiteness. GM.2 retains
height critical-value separation and slab decomposition.

## Proved

For the Whitney projection `(u,v) ↦ (u,v²,uv)`, the distinct-source incidence is
exactly `(s,((0,v),(0,-v)))`, `v ≠ 0`. Its closure is one closed embedded
sheet parametrized by `(s,v)`. The added diagonal is exactly the spatial
projected rank-drop track; the differential is computed from the projection.
There are no triple points, compact chart cores have compact closures, and
all fibers of the flag height `u+v²` are finite (at most two ordered pairs).
Source homeomorphisms and parameter-dependent injective target coordinate
changes transport the entire closure. With source shear `(x,y) ↦ (x−y²,y)`
and target map `(u,v,w) ↦ (v,−w,u+v)`, this is S8 §2.1's R1 model.

More generally, for every continuous even height `q(s,y)`, the projected
family `((t−q(s,y))y,y²,t)` has exact off-diagonal incidence
`(s,((q(s,y),y),(q(s,y),−y)))`, `y ≠ 0`. The same formula with `y=0`
gives its full closure as a closed embedded sheet. Smooth `q` gives a smooth
resolution and a jointly smooth actual four-dimensional lift, retaining depth
`y`. A constructed smooth ambient left inverse proves that each lift is a
topological embedding with injective differential. These facts apply even to
S8's flat oscillatory negative control: compactifying the incidence alone does
not control exceptional events.

For S8 §2.3's MM7 height `q(s,y)=y⁴−sy²`, the unordered quotient coordinate
`ξ=y²` gives height `ξ²−sξ`. Its computed reduced Jacobian is `J=2ξ−s`;
the inward derivative is the constant two. The R2 locus is precisely
`ξ=s/2`, `s>0`; interior R2 cusps are absent, and the boundary exceptional
set is precisely the singleton `(0,0)`. Lean also constructs a genuine
distinct-source R2 configuration in every positive-radius diagonal tube,
with exact source separation `2|y|`. Fixed-radius diagonal deletion therefore
loses real events. The proof does not use such a deletion.

## Remaining inputs and proof obligations

No `sorry`, axiom, assumed transversality, or assumed derivative surjectivity
is added. The models are actual polynomial projection/lift maps, not supplied
scalar value paths. However, the following are still unproved:

- Construction of the smooth divided difference and time-dependent implicit
  source charts for an arbitrary embedded family near a projected rank drop.
- A single supported perturbation realizing simultaneous 5-jets, preserving
  closed protected collars and stationary parameter-end collars with a C⁵
  stability budget. The existing Lipschitz budget alone does not supply this.
- Generic boundary nondegeneracy, other branch confluences and mixed
  Morse/branch models, partial-diagonal triples, global finite model cover,
  oriented/framed template realization, and exceptional-model exhaustiveness.

Step 2a is therefore still partial, step 2b has not been asserted, and step 3
remains open. The chart transport lemma assumes the displayed model identity;
it does not disguise a normal-form existence theorem. The split-projection
and open-chart smooth-restriction adapters remain follow-on work.

## Analysis feedback and paper check

Feedback was appended to S8's PR body (no GitHub comments). In committed S8
§5.1, `h=b u²/2+c u⁴/24+…` gives `∂ξJ=c/12`, after normalizing `s=σ`,
not `c/6`. MM7 checks this: the fourth height derivative is 24 and `∂ξJ=2`.
The local lower bound for the R2 graph derivative needs a strict margin below
its central value. S8 §4's statement that nonzero 5-jet boundary data is
*necessary* for local finiteness is too strong: `h=u⁶−su²`, `J=3ξ²−s`, has
one boundary exceptional point despite `∂ξJ(0,0)=0`. It is a sufficient generic
condition for the proposed argument.

No false assertion in F was found. F lines 587–588 compress the geometric
genericity input, and lines 599–601 consume ball comparisons respected by the
marking. They do not provide the missing generic atlas or finite-event proof.
