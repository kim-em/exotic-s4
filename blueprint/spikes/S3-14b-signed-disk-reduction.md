# S3-14b. Signed disk comparison at the common reduction

**Verdict: REPAIR.** The signed ball marking now has a checked specialization theorem.
Constructing its common geometric coefficient model and reading it at the chosen place
remain open. The auxiliary arithmetic in [S3-14](S3-14-good-prime-tail.md) still gives no
geometric certificate at 41.

## The comparison

Fix the integral coefficient ring $A = \mathbf Z[1/b_0]$ of F §2.5, with one even
$b_0$ chosen before the prime or the family. At the chosen characteristic $\ell$,
assume $\ell\nmid b_0$. The coefficient maps to $\mathbf F_\ell$ and each recipient
residue field $\kappa$ agree through $\mathbf F_\ell\to\kappa$. In the project,
$G_k$ consists of the matching disks, the dg disk turns, the ordinary lasagna theory
and its signed geometric marking, over a field $k$. For a geometric ball $B$ with
outgoing framed link $L$ and ordered incoming links $L_i$, write $\lambda_L$ for the
graded identification of ordinary labels with the computed disk states. The marking at
this reduction is the equation
$$
  \lambda_L(\operatorname{ev}(B;v_i)) =
  \operatorname{op}_{\rm disk}(B)\left(\bigotimes_i\lambda_{L_i}(v_i)\right).
$$
It uses the actual split input, its signed exterior movie, and the same framed ball charts
at both readings. At arity zero it compares the unlabelled ball evaluations. For a
cylinder it intertwines the actual signed cobordism map. Reordering its homogeneous
inputs acts by the Koszul sign in the original homological degrees (F l.1272–1302).

[Lean: SignedDiskReduction.lean](../../ExoticS4/Lib/Gluing/SignedDiskReduction.lean) fixes
one $A$-model of the two operations for every such ball. `IntegralSignedBallOps.Fiber`
identifies the two operations with the genuine ordinary and signed disk evaluations on all
labels of the specified fiber. Flatness of the local Hom makes its map to the
generic fiber injective. The further hypothesis that evaluations on generic labels
detect equality of modeled operations belongs to the geometric reading. F l.1560–1567
uses rational detection in free local Homs of the local equations. The existing
`SignedBallMarking.ball_eq` in the generic fiber then proves equality in the integral
Hom, via injectivity of $x\mapsto 1\otimes x$.
`specializeMarkingAtPrime` applies the special-fiber reading to that equality and
returns the existing `SignedBallMarking` over the allowed field. The two fiber readings
use the same geometry and the residue reading uses its own computed link homology.
This matters even for free chain terms. The two-term complex
$A\xrightarrow{\ell}A$ is acyclic over the fraction field and has zero differential
over $\mathbf F_\ell$.

The paper builds the integral local model by putting elementary signed movie maps,
inverses, homotopies, and bends over $A$, detecting normalized local equations in
free Homs, and inserting those models in arbitrary exteriors (F l.1547–1575). It
uses rational compatibility in place of a marking on arbitrary integral ordinary
labels (F l.1547–1550). In Lean the chosen generic marking, the common local Hom model
and its faithful generic reading, and the reduced evaluator, graded labels and their
geometric readings are still inputs. The reduction applies once these are supplied.
The disks and dg turns are those of the supplied evaluator. The placed comparison
with the page cuts and the puncture requires the geometric sewing using those same
disks. In particular, the boundary class (b\in H^{-1,-2}(B)) comes from the
equatorial bar cycle with both ball primitives of F l.4178–4204. The unary signed
ball comparison gives the cylinder equation. Identifying this bar cycle and its
puncture action requires the marked boundary sewing.

## Transfer audit at the same place

| Comparison | Scalar extension transports | Further geometric or arithmetic input |
| --- | --- | --- |
| Sweep | Comparison maps and identities on the common integral local models. This includes the signed local movies used in placing a sweep when those movies and their homotopies have been modeled over $A$. | The placed open/closed page, source and target Hom maps, and compression and seam comparisons on the actual cuts. In particular the reflected passage factors, pole bounds and length-decreasing comparison must be supplied in the placed bars. M l.1470–1495. |
| Seed | An integral primitive for $\operatorname{vac}_{P(X_*)}b$ specializes over every allowed field where its cleared denominator is invertible. This accounts for the further fixed exclusions independently of the twists. | The marked cancellation for $X_{1,1}$, its identification with the seed on the same punctured theory, and the integral vacuum, $b$, and primitive. The paper obtains the primitive by localizing the particular rationally zero class. F l.4230–4267, M l.919–929 and 1045–1058. |
| Packet | Once the required bar maps and relations are proved over $\mathbf F_\ell$, extension to $\kappa$ carries the cones and their finite-word identities. A boundary witnessing an eventual relation maps to a boundary at each retained index, so the cutoff works for all recipient fields. | Both zero-twist restrictions, local unipotence on the packet Homs including cross-Homs from disk-filled packets, and the compatible diagonal evaluation. These supply the finite comparisons from which a cutoff is obtained over $\mathbf F_\ell$. M l.1414–1446, 1619–1651, 1664–1698 and 1736–1785. |
| Recipient | The same local signed equations and the donor relation already proved over the prime field. | The actual placed generic pin and recipient tower, the derived fibers and surviving vacuum of its one-color comparison, the integral profile classes and the torsion-free descent, and compatibility with $b$, $\beta$, and the multicolor comparisons. M l.587–622, 663–679, 781–806. |

## Quantifiers and TRL

X l.442–446 and 8156–8180 use one characteristic-zero detector. The Lean marking
from that setup has no selected-family or eventual-cutoff quantifier. X l.1330–1331,
1415–1417 and M l.563–583, 1637–1651 first fix the good place, then choose the pairs,
then restrict to a tail. The order `left i < right i` excludes the ordered fixed
detection pair `(279047, 20173)` from the current family. Both valuations at 41 equal
two, and these finite valuations give no membership proof for a selected tail.
F l.1547–1575 only establishes existence of $b_0$, M l.1054–1057 leaves the seed prime
exclusions implicit, and M l.1651 gives class-dependent twist bounds. Certifying
characteristic 41 or a numerical cutoff would require those extra data. The paper's
order of choices checks out.

The ball specialization implication advances to TRL 5. I.19's detector handoff and
I.23's common placed geometry and cutoff stay at TRL 4. C7 still requires the marked
satellite and Heegaard comparisons and stays at TRL 4 for the joint handoff.
