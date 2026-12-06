# GM.3: smooth branch divided differences

`ExoticS4/Lib/Movie/ProjectionDividedDifference.lean` supplies the analytic
division in S8 §3, following #300's explicit R1/MM7 models. It uses the pinned
Tau Ceti Hadamard average rather than choosing a divisor or supplying its rank.

Let `f : P × ℝ → W` be jointly smooth; `P` retains isotopy time and the first
source coordinate. For midpoint `m` and half-secant `u`, define

```
G(p,m,u) = hadamardFactor f (p,m-u) (p,m+u) (0,1).
```

This constructed function is jointly C∞ and even in `u`. The actual source
difference is `f(p,m+u)-f(p,m-u)=2u • G(p,m,u)`. For `u ≠ 0`, incidence is
exactly `G=0`. At `u=0`, `G` is the actual projected differential in direction
`(0,1)`. For a normalized slice projection `(x,y) ↦ (x,g(x,y))`, its spatial
differential is injective exactly when this diagonal value is nonzero.
On the shared-first-coordinate configuration, differentiation at an incidence
point gives `d(centeredDifference)=2u • dG`; the derivative of `2u` contributes
zero because `G=0`. The full normalized double-point equation additionally
retains its first-coordinate difference.

The actual normalized ambient model is `(x,f(s,x,y),y)`, in four-space when
`W=ℝ²`. Joint smoothness is proved; an explicit smooth coordinate reader
recovers `(x,y)`, proving topological embeddedness and injectivity of the
lift differential. Thus the incidence identities concern the projection of
an actual embedded model, not an independently supplied difference equation.

These statements do not construct adapted source/target coordinates for an
arbitrary embedded family. The first projected coordinate is normalized to
the first source coordinate in this model; obtaining that chart requires
the parameter-dependent implicit-function argument and the rank-one
projection bound from embeddedness. No theorem here assumes or concludes
rank-drop-jet transversality, regularity of `G⁻¹(0)`, generic boundary jets,
or a finite event cover. Those remain the next proof boundary. In particular
zero sets at `u=0` can have extra components without genericity, so we do not
assert that `G⁻¹(0)` is the closure of all off-diagonal incidences.

The general local-finiteness argument still requires supported simultaneous
5-jets, C⁵ smallness relative to closed protected collars and stationary
parameter ends, and the reduced-Jacobian nondegeneracy in S8. One can work
with the smooth even function in `u` and repeated Hadamard division; a
parameter-dependent C∞ extension in `ξ=u²` must be proved if that quotient
form is used. The installed even-function theorem is scalar and has finite
regularity, so it is not silently used as a joint smooth-family chart.

No new axiom, sorry, supplied transversality or derivative surjectivity is
added. This is not a scalar value-path lemma. Step 2a remains partial; flag
genericity and exhaustive oriented/framed exceptional models remain open.
No new paper defect was found at F 587–588 or 599–601. S8 coefficient and
necessity feedback remains recorded in #293's PR body and the #300 notes.
