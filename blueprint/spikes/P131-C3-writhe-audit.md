# C3 total-writhe audit

Worker `p131-c3-writhe-audit-pi`, 14 December 2026. Source:
[complete framing and signed-ball referee report](/home/kim/spc4-work/decisions/ref-f-framing-check.md),
Sections 1–3 (F 1276–1282 and 1294–1306). No new cited Lean input is introduced.

The audit found **no use of componentwise self-writhe as a global quantum
shift**. The existing algebraic crossing complexes already use the framed
normalization at every crossing leaf, including mixed crossings. This is not
a proof that the geometric C3 normalization has been constructed: the actual
global diagram, its framing/push-off comparison and the signed spherical
movie implementation remain construction obligations.

The relevant identity is

```
w(L) = lk(L,L⁺) = Σᵢ fr(Kᵢ) + 2 Σᵢ<ⱼ lk(Kᵢ,Kⱼ)
     = w_tot(D) + Σᵢ kᵢ,       kᵢ = −deg(fᵢ(vᵢᵇᵇ)).
```

The extra shift relative to an unframed complex is F's `q^(−w(L))`.
`Diagram.complex` is already framed at each crossing, so its remaining
integer normal-framing correction is `q^(−Σᵢ kᵢ)`, not a second application
of `q^(−w_tot(D))`. A stored `FoamCat` shift `n` means F's `q^(−n)`.

The following table records every family found by repository-wide searches
for writhe and framed quantum/grading/normalization shifts, together with all
uses of `selfWrithe`, `FrameLedger.total`, and the component framing correction.
Names below are in `ExoticS4`, with the indicated namespaces.

| Declarations | Audit finding |
| --- | --- |
| `Gl2.Tangle.FoamCat.posCrossing`, `negCrossing`; `Gl2.Tangle.Diagram.complex`, `complex_compose`; `Gl2.Tangle.FoamCat.compose` | These construct the framed complex crossing by crossing. Every positive/negative leaf is treated, independently of component incidence. Tensor composition adds shifts; reglue/close preserve the crossing leaves. Hence mixed crossings are included, as required by total writhe. |
| `Movie.Diagram.crossingSign`; `Movie.DiagramDecoration.crossingContribution`, `selfWrithe`; `Movie.FramedDiagram.ledger`; `Movie.FrameLedger.total`, `insertCurl`, `total_insertCurl`, `twist`, `total_twist` | Correct component framing bookkeeping. `total` takes a component index and computes its self-writhe plus its correction. None is used to sum component framings into a global grading. |
| `Movie.CurlTransport.total_preserved`, `BlackboardTransport.total_preserved`; `Movie.MM7Endpoints.Presentation.decorated`, `total`; `Movie.MM7Endpoints.ReferenceClip`'s component-transport proofs | Preserve the component normal framing; do not assert preservation of a componentwise sum through a merge or use that sum as a quantum shift. |
| `Movie.R3Placement.self_writhe`, `transport`; `Movie.R3Placement.mixedFramed_selfWrithe`; the exceptional-quadruple placed/depth still self-writhe and transport declarations; `ProjectionGenericityAssembly`'s assembled self-writhe statements | Zero self-writhe for distinct physical strands is used only for component framing transport. Their mixed signed crossing complexes remain in `Diagram.complex`. |
| `Movie.SmoothSphericalCrossings.framingCorrection`, `framingCorrection_mul_inverse_rotation`, `framingCorrection_eq_blackboardDegree` | The correction already has the correct covector sign: negative degree of the blackboard vector in the original ordered normal coordinates. It has not been silently substituted for a total-link writhe. |
| `Movie.CurlEndpoints.source`, `target`, `compensated_shift`; `Gl2.Tangle.FoamCat.reidemeisterOnePos`, `reidemeisterOneNeg`; `Gl2.Tangle.ReidemeisterDiagram.positiveStrand`, `negativeStrand`; `SweepAround.r1DotComparison`, `r1DotComparisonEquiv`, `Gl2.Tangle.ReidemeisterEvent.r1_clip_support`, `r1_sandwich_gradePart` | These are one-crossing/curl calculations or their contextual extensions, using stored shifts ±1 (and the +2 balancing shift between opposite curls). At a curl the crossing is a self-crossing; there is no missing mixed contribution. |
| `Gl2.Tangle.FoamCat.shiftCx`, the shift transport declarations in `Movie/Framing.lean`; `Movie.frameOnly_product_eval`, `frameOnly_readings_homotopic` | These take a supplied integer shift and preserve maps/coefficient tests. They do not compute writhe or choose a geometric normalization. |
| `Movie.SphericalMovieData.quantumDegree`, `shiftedTarget`, `targetNormalization`; `Movie.SignedSphericalMovies.evaluate`, `evaluate_mem`; `Gl2.Tangle.Diagram.linkComplex`; `Gl2.Tangle.FoamCat.Reduced.mapFromShift`, `mapFromShift_mem` | Degree and normalization are supplied geometric data; the actual GM/C3 instance is still missing. Evaluation uses the supplied raw crossing complex and outgoing degree. No formula replaces total writhe with componentwise self-writhe. |
| `KhovanovGluingInputs.roundShift`, `bend_grade`; `DiskTurnBallReadings.roundShift`, `bend_grade` | These are supplied rounding/bending shifts, with degree compatibility as an explicit obligation, not a computation from component framing numbers. |
| `Gl2.Tangle.BaseChange.decorationBC_selfWrithe`, `decorationUnBC_selfWrithe` and framing/movie base-change adapters in `MovieBaseChange.lean` | Preserve the supplied incidence, component corrections and existing crossing complexes under scalar extension. They introduce no global writhe formula. |
| `Spikes.U01.trefoilLine`, `OddLine` | Explicitly in native oriented-PD normalization before any framed shift. The crossing counts count all crossings; no global framed grading is claimed. |
| `PageCalculation.centered_writhe_zero_of_linking` | Uses the algebraic count `nPos−nNeg` of all inter-family crossings. This is the mixed contribution and is not replaced by self-writhe. |
| `Gl2.Tangle.FoamCat.parallelCleared`, `parallelIncreasing`, `parallelMatrix`; `SweepAlgebra.PoleSeries.totalOrder`, `prodMixed` | Writhe increase/decrease names a local signed crossing passage, including mixed crossings. Pole-order bounds count such passages, not component framings. |
| `ArtinBraidBurau.writhe`, `writheInt`; Burau determinant formulas `det_burauRep`, `det_reducedBurauRep` | Braid exponent sum counts every signed generator, independently of component labels. These are Laurent determinant exponents, not a framed Khovanov normalization. |

The identifiers in this table are also located by their filenames when a
nested local namespace is omitted. The self-writhe/framing search has no
additional grading consumer.

## Branch scope and coordination

Main was audited at `541a6063f1795194f2ec3553a87b7fcc931ec834`.
Among PRs #2186 onward, the C3 work is #2186 (merged finite cuts, graph and
squares), #2194 (merged matching radial collars), and open
[#2196](https://github.com/kim-em/exotic-s4/pull/2196), worker p128's global
diagram continuation. Its fetched head was `fbe0ae074c` and its published
Lean delta adds `SmoothLinkCuts.lean`, `SmoothLinkGraph.lean` and
`SmoothProjectionSquares.lean`; it adds no grading or writhe computation.
The grading and framing files audited above are identical to main there.
The other open C3 PR, #2122, is a documentation-only route audit. All 69 open
PR titles/bodies and the 40 most recent PRs were checked; the other open PRs
#2186 onward concern C7 or satellite topology. No GitHub comments were posted.
This PR edits none of p128's Lean files or their interfaces.

## Algebraic regression and limits

[`FramedWrithe.lean`](../../ExoticS4/Lib/Movie/FramedWrithe.lean) explicitly
defines all-crossing writhe, mixed writhe, total corrected writhe and F's
quantum-shift exponent. It proves the decomposition into component framings
plus mixed writhe. The finite crossing-data regression uses two actual
positive crossing leaves, arbitrary component corrections `(f₁,f₂)`, the
Hopf component incidence and the one-component incidence after reconnection.
It tests `w(H₊(f₁,f₂))=f₁+f₂+2`, preservation of total writhe 2 in the
zero-correction merge, failure of the componentwise replacement, and the
resulting saddle-degree difference. It also checks the actual raw cube's
quantum shifts, so the test is not confined to the new numerical definition.

These finite decorated expressions do not certify an embedded Hopf link,
its saddle or its push-off calculation. No geometric existence hypothesis,
axiom, `sorry` or new cited statement is added. Realized total self-linking,
movie coverage, signed normalization and ball comparison remain open.

## Paper check

PI-013 remains **IMPLICIT / open**: F 1276–1282 checks with total writhe, the
negative covector-degree correction, the ETW (3-2)/MWW Def. 2.5 q-convention
translations, and standard collinear blackboard-framed endpoints (only stated
at F 1291) with twist-free planar rounding. Unframed ETW with the boundary
total-writhe shift has no extra interior relative-H¹ framing obstruction.

PI-015 remains **GAP / open**, cross-referenced from PI-006. F 1297–1298's
snake-identity justification fails in both fibres: it does not fix a bend's
sign or compare left and right closures. The repair needs calibrated units,
MWW sweep-around (Theorem 1.1, §4.2, §6.5), opposite-parity cup/cap calibration
in shaded models, and full movie functoriality with Koszul signs for same-side
P/Q bends. MWW §4.3 and §5–6 omits the input-ball/composition Koszul symmetry.
Lee homology's even homological degrees remove those signs on homology, but
not inside the crossing complexes. The signed Ren–Willis/ETW comparison, or
the direct equivariant MWW construction with its `X²=1` sweep-around check,
is still required at F 1302–1306.

Validation: regenerated `ExoticS4/CILint.lean` immediately before the final
full local `nice -n 10 lake build` (35,951 jobs), which passed, and again
immediately before the final full local `nice -n 10 lake lint`, which passed.
The added module produced no warnings. All nine added public theorems were
checked with `#print axioms`: only `propext`, `Classical.choice` and
`Quot.sound`, with no `sorryAx`. The issue table has no duplicate identifiers;
PI-013 is still IMPLICIT/open and PI-015 GAP/open. Main.lean and PLAN.md
are byte-for-byte unchanged from main. No dependency or toolchain changed.
