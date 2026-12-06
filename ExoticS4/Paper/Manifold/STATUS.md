# Status: the manifold `X(K₀, K₁)` of paper X, Section 2 (`ExoticS4/Paper/Manifold/`)

Goal (item 5 of `blueprint/astra-skeleton-review.md`): construct the closed smooth four-manifold
`X = O ∪_Y Z = W ∪ (four caps T² × D²)` of X l.457-462 as a type with
`ChartedSpace (EuclideanSpace ℝ (Fin 4))` and `IsManifold (𝓡 4) ∞` instances, prove a marked
presentation of `π₁` of the exterior `W`, derive `Pi1.BarTransport`, hence `π₁(X) = 1`, and prove
`χ(X) = 2`. Then replace the fields `simplyConnected`, `euler`, `exterior_free`, `bars` of
`KnotBarSphere` (`Paper/Construction.lean`) by these constructions.

**Nothing in `Paper/Construction.lean` has been replaced yet.** What exists is the gluing
foundation, the bundle of four-holed spheres over the pair of pants as a glued Hausdorff smooth
manifold (`BundleSpace`), its corner filling `OSpace` = `O°` (also a Hausdorff smooth manifold), an algebraic cross-check
model of `O°`, and the torus-linear maps. Lean constructs collars for all eight seams
and the eleven local slots. The global A-end chart realizes the framed inverse half-turn
of T3 in `OSpace`. The geometric Table 1 homology comparison, assembled exterior,
closed manifold and its topology (`π₁`, `χ`) remain open.

**Decision (coordinator, 2026-12-05): Route B.** `O°` is built from product blocks; `Core.lean`
is kept as a cross-check only.

## Done (builds, no `sorry`, no axioms beyond the standard three)

| File | Content |
|---|---|
| `OpenGlue.lean` | `OpenGlue e`: two spaces glued along an open partial homeomorphism `e`. Both pieces are open subspaces; Hausdorff if the graph of `e` is closed in `M × N` (`OpenGlue.t2Space`); compact if covered by two compact images (`OpenGlue.compactSpace`); a `C^n` manifold with both inclusions local diffeomorphisms if `e` and `e.symm` are `C^n` (`OpenGlue.chartedSpace`, `OpenGlue.isManifold`, `isLocalDiffeomorph_inl/inr`). Built on `TauCeti.chartedSpaceOfIsOpenEmbedding`. |
| `OpenGlueMap.lean` | (also `isClosed_graph_partialHomeomorph`: the Hausdorff property of the next gluing is checked on the two pieces separately.) Maps out of a gluing: `OpenGlue.lift`; `OpenPartialHomeomorph.unionOfCompatible`; `OpenGlue.partialHomeomorph` (an open partial homeomorphism out of `OpenGlue e` from compatible ones on the two pieces, i.e. the attaching map of the next piece when its attaching region lies across earlier pieces) with `contMDiffOn_partialHomeomorph` and `contMDiffOn_partialHomeomorph_symm`; `OpenGlue.preconnectedSpace`. With `OpenGlue.lean` this is everything needed to attach pieces one at a time. |
| `OpensGlue.lean` | `Opens.restr`: the open partial homeomorphism between two open subsets of a vector space induced by an ambient one, with smoothness both ways. `OpenGlue.isClosed_graph_of_proj`: the closed-graph (Hausdorff) criterion for gluing two charts of a bundle fiberwise over the overlap of their bases. |
| `Twist.lean` | `twist c θ ρ`: rotation about `c` by `θ ρ(|z - c|²)`; exact inverse `twist c (-θ) ρ`; smoothness; `profile`, `twist_of_le` (rigid rotation inside), `twist_of_ge` (identity outside). |
| `Bundle.lean` | **`BundleSpace`**: the interior of the bundle of X l.467-475, glued from `blockA = fiber × baseA` and `blockB = fiber × baseB` (open subsets of `ℂ²`; fiber `ℂ ∖ {-1, 1, 3}`, base `ℂ ∖ {0, 1}`) by the fiberwise map `pw (-1)` (identity, inverse half-twist, full twist on the components of the overlap; see "Sign of the transition over `C`"). Instances `ChartedSpace (ℂ × ℂ)`, `IsManifold 𝓘(ℝ, ℂ × ℂ) ∞`, `T2Space`. `BundleSpace.proj` with `range_proj = ℂ ∖ {0, 1}`. `halfTwist_punctures`, `fullTwist_punctures`. |
| `Corner.lean` | **`OSpace`**: the interior of `O` (X l.513-518), `BundleSpace` glued to `fillBlock = {|α| < 1/4, 1/2 < |β| < 2}` (`S¹ × D² × I`) by `fillGlue`: `α = w - 1`, `β = (f - 1)/(w - 1)²`, so the loop of `α` is `x₇ + 2x₀`. Instances `ChartedSpace (ℂ × ℂ)`, `IsManifold 𝓘(ℝ, ℂ × ℂ) ∞`, `T2Space`. `pw_eq_self`: the bundle transitions are trivial near the hole `q` over the end `C`. |
| `CornerMeridian.lean` | `bundleQ_homotopic_cornerLocalQ` identifies the marked global `q` with the filling annular generator, using a positive-radius homotopy from `1/8` to `1/64` and an explicit upper-half-plane base tail to `w = 1 + i/8`. The attaching-chart equality is proved pointwise in `OSpace`. No enclosing-word or node base-circle comparison is assumed. |
| `NodeBasing.lean` | `cornerNodeLoop` is the regular fiber based by a straight tail to `cornerFiberPoint = 1 + i/64`. `loopX7_homotopic_cornerNode` proves it is homotopic to the original `loopX7`, by an upper-half-plane tail homotopy and transport through the region fixed by the full twist. The homotopy and class equality persist in `OSpace`. `fillInv_corner_reference` identifies the point with the fiber coordinate at `(α, β) = (i/8, -i)` in the attaching chart. The meridian-radius comparison is proved in `CornerMeridian.lean`; `NodeCircle.lean` completes the node base-circle comparison. |
| `NodeCircle.lean` | `loopCAt_cornerBaseLoop` compares the triangular node base loop with the small C circle using star-convex homotopies in the two slit charts. The two semicircles agree pointwise with the filling coordinates, with one negative annular turn on each half. `loopX7_homotopic_bundleQ_invSquare_inO` and `ospace_corner` prove the global corner relation `x₇ = q⁻²`, using exactly the same approach tail as the marked q-meridian. No enclosing-word comparison is assumed. |
| `PathSquare.lean` | `pathOn`; `pathOn_homotopic_of_starConvex`; `homotopic_of_square` (a map of the square gives bottom · right ≃ left · top, with the four sides arbitrary paths agreeing pointwise, so no endpoint casts); `conj_of_three_squares`. |
| `BundleLoops.lean` | Loops in `BundleSpace` at `bundleBase` (fiber coordinate `fiberBase = 3i`, above the holes so that straight-tailed Artin loops have product `p q y` counterclockwise; fixed by both twists): `fiberLoop γ`, `loopB` (`b = x₄`), `loopC` (`x₅`). **Monodromy (HNN) relations** `loopB_conj : γ · b ≃ b · (halfTwist 1 ∘ γ)` and `loopC_conj : γ · x₅ ≃ x₅ · (fullTwist 1 ∘ γ)` for every fiber loop `γ`, and the same for fiber paths between points fixed by the twist (`loopBAt_conj`, `loopCAt_conj`), and `loopBAt_comm`, `loopCAt_comm` for paths fixed pointwise (`[b, y] = 1`, `[x₅, p] = 1`, `[x₇, y] = 1`). `fibA_homotopic_of_starConvex`. `ptA`, `ptB`, `ptA_eq_ptB`. |
| `ArtinComparison.lean` | `artinQ_halfTwist_homotopic`: the first planar Artin comparison `σ₁(q) ≃ p`, by a jointly continuous family of residual twists of straight-tailed moving meridians. All punctures are avoided throughout. `bundleQ_trans_loopB_homotopic` and its version in `OSpace` give `q b ≃ b p`; `ospace_braid_q` is the unconditional first braid relation in `π₁ OSpace` in path order. No enclosing-loop or corner comparison is assumed. |
| `ArtinBraidP.lean` | `artinP_halfTwist_homotopic`: the second planar Artin comparison `σ₁(p) ≃ p q p⁻¹`, using star-convex slit planes `ℂ ∖ [-1, ∞)` and `ℂ ∖ ((-∞, -1] ∪ [1, ∞))` and `fibA_homotopic_of_starConvex`. `bundleP_trans_loopB_homotopic`, `bundleP_trans_loopB_homotopic_inO`, and `ospace_braid_p` prove the second braid relation of (2.4) unconditionally in `BundleSpace` and `OSpace`. |
| `ArtinNodeWord.lean` | `fullTwist_meridianTailY_return_homotopic`: the planar node enclosing-word comparison `σ₂²(τ) τ⁻¹ ≃ q y`, interpolating the twist profile to a piecewise-linear ramp inside the puncture-free annulus around `2` and splitting at `5/2 - (25/16)i` across three star-convex slit regions. `loopX7_homotopic_loopC_QY` and `loopX7_homotopic_loopC_QY_inO` prove `x₇ ≃ x₅ (q y)` of (2.5) unconditionally. |
| `FiberGeneration.lean` | The specified `p`, `q`, `y` Artin meridians generate the fundamental group of the punctured fiber at `fiberBase` (X l.734–745). Van Kampen uses a three-set cover with path-connected intersections and cyclic generators detected by degree one. `BundleGeneration.lean` carries this result through the bundle-chart gluing. |
| `OSpaceBundleRel.lean` | **`ospace_bundleRel`**: unconditional `Pi1.BundleRel` in `PathGroup OSpace oBase` on the explicit marked loops `oLoopP`, `oLoopQ`, `oLoopY`, `oLoopB`, `oLoopX5`, together with `ospace_bundleRel_fundamentalGroup` (reversed loops in Mathlib's `FundamentalGroup OSpace oBase`) and the canonical homomorphism `ospaceBundleHom : Pi1.BundleGroup →* PathGroup OSpace oBase`. |
| `Core.lean` | `KnotBar.Core : Opens (EuclideanSpace ℝ (Fin 4))`, the interior `O°` of the bundle piece with the corner filled, as the complement in `ℂ²` of three curves. `bundleSet`, `coreSet`, the chart `cornerChart`, `coreSet_eq` (`O°` = bundle ∪ corner divisor). |
| `Monomial.lean` | `monomial A` on `(ℂ ∖ 0)²` for an integer matrix `A`, strict functoriality `monomial_mul`, smoothness, `monomialHomeomorph`; the match matrix `T(k)` of (2.2) and `polygon_monodromy` (the four circuits of (2.3) have product `1`). |
| `OpenGlueVanKampen.lean` | `OpenGlue.isPushout_fundamentalGroupoid` proves the full groupoid pushout for every open attachment. `OpenGlue.isPushout_fundamentalGroupoidOn` proves the marked-basepoint version, with all three component-meeting hypotheses explicit. The actual open-image cover is proved; its overlap is the image of the attaching source. Applies to `bundleGlue`, `fillGlue` and future bar maps, including disconnected attaching regions. It does not construct the bars or their marked presentation. |
| `BarVanKampen.lean` | `overlapHomeomorph` identifies the overlap of the actual `BarAttachment.Space` with the full disjoint union of both pants parameter spaces. The pants and bar are proved path connected. Two explicit distinct markings meet every overlap component; for a path-connected receiving space they also meet both piece components. `BarAttachment.isPushout_fundamentalGroupoidOn` discharges all three component-meeting conditions and gives the marked groupoid pushout. `BarAttachment.pathConnectedSpace` permits successive attachments. Seam pairs and certified geometric knot bars remain input data; no full exterior presentation is asserted. |
| `OSpaceVanKampen.lean` | The two bundle charts, corner filling, and their relevant overlap give path connectedness of `BundleSpace` and `OSpace`. The corner attachment has a marked groupoid pushout at one explicit overlap point. Any chain of certified two-pants bars over `OSpace` stays path connected and has a two-point marked groupoid pushout at each stage. |
| `CableBar.lean` | Splits the filled C chart into the unit-radius section and its annular radius, preserving the orbit and exceptional core. The bar is a product with an open interval. Its open gluing takes two supplied end charts. Cylinder transport and the disappearance of the bar group when the core image dies are proved. The concrete tapered matching charts for bar 67 remain. |
| `BundleGeneration.lean` | The two lower-overlap comparisons are `loopB` and `loopC`. Together with the three marked fiber meridians and the corner surjection, this proves `ospaceBundleHom_surjective` and `ospace_imageP_eq_top` (X l.744–745). `ospace_hom_eq_one_of_barTransport` kills the whole core image once the marked bar transports hold. |
| `OSpaceGeneration.lean` | The corner filling adds no generator (X l.744–745). Contraction of the disc coordinate puts every based filling loop in the overlap, so van Kampen proves `bundleInclusion_fundamentalGroup_surjective` at every bundle basepoint. |
| `HandleBarsVanKampen.lean` | Marked groupoid pushouts on the constructed seam collars of bars `12` and `45`, including the second pushout for `TwoHandleBarsSpace`. Certified bar pieces and shear coefficients are inputs. |
| `BarSelfTransport.lean` | In the actual two-pants attachment, transport fixes the product circle fiber. A path through the self cuff gives the section equation `τ ℓ₀ τ⁻¹ = xᵢ^(a+b) ℓ₁⁻¹` for the two self legs. The external cuff has its own section transport formula. |
| `BarVanKampenCollapse.lean` | If a group homomorphism kills the path-connected core containing the two attaching seams, it kills the entire image of the attached certified knot bar, for any basing. The collar equations transfer the product fiber and both normal-generating self cuffs into the core. |

The bar 45 attachment reverses the fiber and pants parameters at seam 4, keeping the
same tapered collar images. `BarFortyFiveMarking.lean` proves that for zero external twist
the actual strip inverts the seam-coordinate regular fiber and preserves the external
section (X l.604, 615–617). `BarFortyFiveTransport.lean` proves that the self-transport
satisfying the cuff equation also fixes the external section if its projected loop lies
in the opposite pants image and that image is abelian. The projected comparison is
an explicit input until the product-bar boundary marking is available.
`GlobalBarTransport.lean` converts the based C-end equation to the `Pi1.BarTransport`
condition using the geometric corner relation. The C-end global loop comparisons and
B-end image containment are inputs. `Pi1.BarTransport.of_stages` lets the later geometric
comparisons use the earlier cable and bar 45 conclusions.

In `PolygonWords.lean` the four directed circuits of (2.3) use the strip indices
of `barMatch`. Consecutive endpoints meet at the actual Table 1 labels and each exposed
strip occurs once. Their graph words are the four existing meridian basis words
(X l.658–669, 844–855). The geometric basis theorem takes the stable-letter isomorphism
and the image of each based exterior passage as inputs.

## The model of `O` (new; not in the paper)

The paper describes `O` by monodromy and a handle attachment. We use an algebraic model, which
gives every seam and slot explicit holomorphic coordinates.

* Bundle: `{(z, w) ∈ ℂ² : w ≠ 0, 1; z² ≠ w; z ≠ 1}`. Base `w ∈ ℂ ∖ {0, 1}` (ends `B` at `0`, `C`
  at `1`, `A` at `∞`), fiber `ℂ ∖ {±√w, 1}` (holes `p, q = ∓√w`, `y = 1`, outer hole `z = ∞`).
  Around `w = 0` the roots exchange by a positive half-turn (`σ₁`); around `w = 1` the root `√w`
  circles `y = 1` once (`σ₂²`).
* The eight seams are the links of the curves at infinity of a normal crossing compactification,
  and `xᵢ` is the meridian of curve `i`:
  `0`: parabola `z² = w`; `1`: `z = 1`; `2`: `z = ∞`; `3`: `w = ∞`; `4`: `w = 0`; `5`: `w = 1`;
  `6`: second exceptional curve `E₂` of the tangency of the parabola with `w = 0` at the origin;
  `7`: exceptional curve `E` of the triple point `(1, 1)`.
  Auxiliary slopes: `x₁₀` is the meridian of the first exceptional curve `E₁` at the origin (a
  `(-2)`-curve, giving the order-two fiber of seam `6`); `x₈`, `x₉` are the meridians of the
  `(-2)`-curves resolving the two `ℤ/2` quotient points on `w = ∞` (coordinates `w = s⁻²`,
  `z = t/s`, `(s, t) ∼ (-s, -t)`).
* Corner filling with meridian `x₇ + 2x₀` = adding the open orbit of the toric divisor with ray
  `(2, 1)` at the crossing of the parabola with `E`. In `α = z - 1`, `β = (w - z²)/(z - 1)³` this
  is `{α = 0, β ≠ 0}`, and `O° = {β ≠ 0, (1+α)² + βα³ ≠ 0, 2 + α + βα² ≠ 0} ⊂ ℂ²`.

Checks done by hand against the paper (not yet Lean statements):
* Meridian classes: `x₆ = 2b + 2x` (multiplicities of parabola, line and `E₁` on `E₂`),
  `x₁₀ = b + x`, `x₇ = x + y + x₅`, and with the corner relation `x₅ = -3x - y`, `x₇ = -2x`;
  winding of `β` gives `x₃ ↦ 1 = 4·1 + (-3)`, agreeing with `x₃ = 4x + y - 2b`. All agree with
  Table 1 (X l.580-595).
* Leg labels of Table 1 are the crossing patterns of the curves (e.g. seam `0` after filling
  meets `3, 6, 5`; seam `7` meets `1, 5` and the corner divisor).
* `χ = 1 - χ(curves) = 1 - (1 + 0 + 0 - 1 - 1) = 2`, as in X l.706-709.

The certificate that this is the paper's bundle will be the relations (2.4)-(2.5)
(`Pi1.BundleRel`) for explicit loops; see step 4.

## Is `X` one of the OpenAI library's `X(p, q, r)`? No.

`/home/kim/openai-math/lean/OAI/Yamabe/Surgery` constructs `filling = X(3, 4, 0)` of "The exact
Yamabe invariant of an exotic four-sphere". Section 4 of that paper says so directly ("The
construction in [X] also uses a bundle over a pair of pants, with different monodromy", l.458),
and the data differ: there the core is `M_{0,5} ∪ ℂ*` with eight product seams, twelve slots, each
seam meeting three others, three ordinary bars and one crossing bar; here `Y` has six product
seams and two cable seams with an exceptional fiber, eleven slots, three handle bars and one
cable bar, and two bars are replaced by `S¹ × H(K)` for knots.

Reuse of its machinery:
* The OAI construction is not a gluing of the paper's pieces: it glues two closed blocks
  (`BlockAssembly`, `StarGlue`) into a closed manifold and then performs two torus surgeries
  (`TorusSurgery`, a point-set regluing with `mark : X ≃ manifold`). It lives in a private
  manifold language (`Yamabe.Manifolds.Space/Model/MeasuredManifold`, 364 files) with one adapter
  to Mathlib. Porting that stack to Lean v4.37 costs more than using TauCeti's gluing, which is
  native Mathlib `ChartedSpace`. Not ported.
* Worth porting when the topology starts (generic parts):
  `OAI/Yamabe/Surgery/DiscreteConnection/{HorizontalSections,SimpleConnectivity}.lean`
  (`DiscreteConnection.simply`: a connected space on which every flat discrete connection has a
  horizontal section is simply connected), and the cell-counting Euler characteristic
  `EulerValuation` of `OAI/Yamabe/Surgery/EulerCharacteristic/{HomologicalFormula,Valuation,Pants}.lean`
  (`EulerValuation.value`: on a compact space the valuation computed from open cells is the
  singular Euler characteristic; values for convex bodies, tori and the pair of pants). The Euler
  characteristic predicate itself is already ported
  (`Lib/HomotopySphere/AugmentedSingular/EulerOpenCover.lean`, with homotopy invariance).

## Available infrastructure (survey)

* Mathlib: no gluing of manifolds, no collars, no van Kampen. `ChartedSpace` on `Opens`, products,
  disjoint sums, `Circle`.
* TauCeti (`.lake/packages/TauCeti/TauCeti`):
  `Geometry/Manifold/Gluing/Basic.lean` (`chartedSpaceOfIsOpenEmbedding`,
  `isManifold_chartedSpaceOfIsOpenEmbedding`: a space covered by open embeddings of manifolds
  with smooth transitions is a manifold; used here), `Gluing/GlueData.lean` (same for
  `TopCat.GlueData`), `Gluing/Boundary.lean` (`BoundaryPushout`: two manifolds with boundary and
  collars glued along a boundary diffeomorphism; needs half-space models and collars, so not used),
  `Instances/Quotient.lean` (quotient by a free properly discontinuous action),
  `ConnectedSum/Basic.lean` (same open-gluing pattern with a Hausdorff proof).
  `AlgebraicTopology/FundamentalGroup/VanKampen/{Basic,Cover,Presentation/*}.lean` (based van
  Kampen for covers with path-connected triple intersections, as a presentation),
  `FundamentalGroupoid/Pushout.lean` (`isPushout_fundamentalGroupoidOn`: two-set groupoid van
  Kampen on a set of basepoints, no connectedness assumption: this is the form needed for the
  graph of spaces of Theorem 2.2), `FundamentalGroupoid/CoverGeneration.lean`.
* This repository: `Lib/HomotopySphere` (recognition from `SimplyConnectedSpace` and
  `HasEulerCharacteristic ℚ X 2`), `Topology/Pi1` (all group theory of Lemma 2.1, Theorem 2.2,
  Proposition 2.3, conditional on `BundleRel`, `BarTransport` and a graph-of-groups presentation).

## Plan

All pieces are open manifolds; all attachments are gluings along open sets (`OpenGlue`), so no
boundary, corner or smoothing occurs. `X` is `O°`, four open bars and four open caps.

### The open design decision: how to coordinatize the ends of `O°`

The bars attach along the seams and the caps along slot collars, and the cap gluing is only well
defined if, around each polygon, the transitions slot chart → seam chart → strip → seam chart →
slot chart are *exactly* torus-linear (then `monomial_mul` and `polygon_monodromy` close the
circuit). There are two ways to get such coordinates.

* **Route A (algebraic `Core`, as in `Core.lean`).** Seam `i` gets a chart (base coordinate on
  curve `i`, defining function of curve `i`): `β` for seam `0`; `(1+α)² + βα³` for `4`;
  `2 + α + βα²` for `5`; `z - 1` for `1`; `1/z` for `2`; `s` (mod `±`) for `3`; blow-up
  coordinates for `6`, `7`. At a slot the two defining functions are coordinates `(u, v)`.
  Problem: the base projection of a seam chart must agree near each of its three legs with the
  level sets of the neighbouring defining function, and three such germs do not come from one
  holomorphic function. One has to interpolate with cutoff functions and prove that the
  interpolated chart is still a diffeomorphism onto a product (a quantitative inverse function
  argument for each seam). This is analysis, and it is where Route A is expensive.
* **Route B (synthetic blocks; recommended).** Build `O°` itself from product blocks, following
  the paper's own description (X l.493-523): over each base end the fiber splits into a
  stationary part and a rotating disc, the mapping torus of a rigid rotation is a quotient of a
  product by a translation, and the transition annulus is a block `T² × I × I` whose two gluings
  absorb the twist (`(a, t, r) ↦ (r, a, t)` on the stationary side, `(a, t, r) ↦ [(r, a + πt), t]`
  on the rotating side: this is (2.1), `x₆ = 2x₄ + w_B`). No cutoff function is needed, every
  transition is affine on torus coordinates, and the relations (2.4)-(2.5) come out of groupoid
  van Kampen as HNN relations, as in the paper. Cost: `O°` is then a glued space, so its
  Hausdorff property is a (routine, closed-graph) proof, and `Core.lean` becomes a cross-check
  rather than the definition. The OAI library made the same choice (`BlockAssembly`, `StarGlue`).

`Core.lean` remains correct and useful under either route (it gives `H₁`, `χ` and Table 1 by
inspection), but Route B does not depend on it.

### Representation of blocks

With a circle times an interval written as an annulus in `ℂ ∖ 0`, the blocks `T² × I × I`,
`S¹ × D² × I`, `S¹ × (planar surface) × I` and (planar surface) × (planar surface) are open subsets
of `ℂ² ≅ ℝ⁴`, so they are manifolds modelled on `EuclideanSpace ℝ (Fin 4)` for free and their
transitions are `monomial` maps or products of planar maps. The caps `T² × D²` have no interval
factor and are not open subsets of `ℝ⁴`; take them as the quotient of `ℝ² × D²` by `ℤ²`
(`TauCeti/Geometry/Manifold/Instances/Quotient.lean`) or as an `OpenGlue` of two copies of
`S¹ × I × D²`. `Σ₁,₁ × S¹ × I` is likewise an `OpenGlue` of planar blocks.

### Sign of the transition over `C` (fixed)

A counterclockwise loop around `w = 0` crosses the slit `(-∞, 0]` of `baseA` downwards, and one
around `w = 1` crosses the slit `[1, ∞)` upwards. With the same sign of twist on both lower
quadrants the two monodromies therefore have opposite handedness (`σ₁` and `σ₂⁻²`), which is
not the bundle of the paper. `pw s` now uses `halfTwist s` on the lower left quadrant and
`fullTwist (-s)` on the lower right quadrant. The check is the relation
`x₇ = x₅ (q y)` of (2.5): with the wrong sign it reads `x₇ = x₅ (q y)⁻¹`.

### Fibers in block coordinates

In `BundleSpace` the holes are fixed and the twists live in the annuli `3/2 ≤ |f - c| ≤ 2`. Over
a small circle around an end of the base, the loop `ℓ_r(t) = (θ₀ - θ ρ(r) t, t)` (angle about the
twist centre, base angle) is closed for every radius `r`, and interpolates between the loop at
fixed `f` outside the annulus and (loop at fixed `f` inside) `- (θ/2π) w`, where `w` is the
angular loop. So at `C` (`θ = 2π`): `x₇ = x₅ + w_C` is the loop at fixed `f` in the inner disc,
and seam `7` is a product in block coordinates; at `B` (`θ = π`) the inner part is the quotient
by the half-turn and `x₆ = 2x₄ + w_B`. This is (2.1), and it is why `fillGlue` uses the loop of
`ω = w - 1` at fixed `f` for `x₇`.

### Steps

1. **Blocks and seam charts** (bundle, corner, seven seam collars and eleven slots constructed).
   The bundle is
   `BundleSpace` (two blocks; the twists are explicit cutoff rotations `twist`, whose inverses
   are exact, so no chart interpolation is needed). In block coordinates the holes are fixed, so
   the regions near the holes over the whole base, and the inner and outer parts of the fiber
   over the ends of the base, are literal products, and the node annuli carry the twist as
   `(r, θ - θ₀ ρ(r) t, t)`. The corner block `S¹ × D² × I` with meridian `x₇ + 2x₀` is glued
   by a `monomial` chart to the product region `{f near q} × {w near 1}` (which lies across both
   blocks: `OpenGlue.partialHomeomorph`), giving `O°`. Table 1 compares the three oriented sections
   of each product seam `S¹ × Pᵢ × (0, 1)` after removing the exceptional fibers.
   `SeamData.lean` states every row integrally (`tableOne`), together
   with midpoint and exceptional-meridian identities and the local Euler relation. These are
   proved in free lattices; the identification with geometric seam classes is still to be built.
   `StationarySeams.lean` constructs smooth charts across both bundle blocks and into `OSpace`:
   `seamOneChart` has target `{0 < |f−3| < 1/4} × (ℂ ∖ {0,1})`, and `seamTwoChart` has target
   `{5 < |f|} × (ℂ ∖ {0,1})`. Both directions are proved smooth, and corner filling is proved
   to preserve their exact targets. These are the annulus-times-pants collars for seams 1 and 2.
   `StationarySections.lean` constructs all six marked paths for rows 1 and 2 of
   Table 1 (X l.525–535, 580–595). The A paths agree pointwise with the midpoint
   tracks `x₈` and `x₉` at the R12 marks. The B and C paths are the positive base
   circles in the four named inner slots. The measured fiber degrees in A, B, C
   order are `(1,0,0)`, and the degrees about the two base punctures are
   `(−1,1,0)` and `(−1,0,1)`. This computes the relative Euler sums
   `e₁=e₂=1` in the actual stationary charts.
   `BaseEndSeams.lean` constructs charts for seams 4 and 5 across both slit blocks and into
   `OSpace`, with smoothness both ways. Their exact targets are respectively
   `{f ∉ punctures, 2 < |f|} × {0 < |w| < 1/4}` and
   `{f ∉ punctures, 2 < |f−2|} × {0 < |w−1| < 1/4}`: the stationary pants times a base-end
   annulus (X l.500–512). `stationaryRegionOSpaceChart` also handles arbitrary stationary open
   regions depending on both coordinates. These charts do not yet identify any Table 1 class.
   `SlotCompatibility.lean` proves exact equality of inverse coordinates on stationary overlaps,
   including comparison with the earlier fiber-only seam charts. `StationarySlots.lean` gives
   smooth slot charts `1|4` and `1|7` with target the product of two radius-`1/4` punctured discs,
   in coordinates `(f−3,w)` and `(f−3,w−1)`. Both agree exactly with seam 1; `1|4` also agrees
   exactly with seam 4. No seam 7 collar is inferred from the local `1|7` chart.
   `SeamSeven.lean` adds the smooth rotating product chart over C, with exact target
   `{f ∉ punctures, |f−2| < 3/2} × {0 < |w−1| < 1/4}`, and exact inverse agreement with
   slot `1|7`. Every non-core point of the filling lies in this product region; its inverse
   coordinates agree exactly with the filling inclusion in `OSpace`. The regular-fiber
   rotation extends in the corner chart as `(α,β) ↦ (λα,λ⁻²β)`, jointly smoothly in `λ ∈ S¹`.
   It is free off `α=0`; at a core point its stabilizer in `OSpace` is exactly `{1,−1}`.
   `SeamSevenSections.lean` constructs torus-slope loops inside the actual filling block,
   proves their normalized coordinate winding numbers using `Circle.degree`, and realizes
   section 11 with weights `(1,−1)`. The identities `x₁₁=x₇+x₀` and
   `2x₁₁=x₇+meridian` hold as pointwise identities of the torus parametrizations.
   The orbit coordinate `α²β` is invariant under the fiber, rotates once under section 11,
   and twice under the meridian. The meridian bounds an explicit disk in the filling block.
   All these results are proved without `sorry`; no global Table 1 class is assumed.
   `OuterSlots.lean` constructs the remaining directly stationary slots `2|4` and `2|5`.
   Their coordinates `(1/f,w)` and `(1/f,w−1)` use the positive outer-hole meridian, and
   their exact targets are a radius-`1/8` punctured disk times a radius-`1/4` punctured disk.
   Both directions are smooth across both bundle blocks and in `OSpace`; their inverse
   coordinates agree exactly with seam 2 and, respectively, seams 4 and 5. No global
   Table 1 class is assigned by these local chart theorems. All proofs are without `sorry`.
   `SeamSix.lean` constructs the half-turn collar across both B-end slit blocks, using
   `z=f√w` and the opposite-slit root. The root sign change cancels the rigid bundle
   transition exactly; both directions are smooth in `OSpace`. Its exact range is
   `{0<|w|<1/4, z²≠w, |z|²<(3/2)²|w|}`, including the exceptional core `z=0`.
   `SeamSixSections.lean` constructs the jointly smooth regular-fiber rotation with weights
   `(1,2)`, preserving the full collar. The orbit coordinate `z²/w` is `f²` in both actual
   bundle blocks, omits `1`, and has norm less than `(3/2)²`. In a smaller solid-torus
   neighborhood, the action is free off the core and has stabilizer exactly `{1,−1}` on
   the core, also after inclusion into `OSpace`. Section 10 has weights `(1,1)`; the identity
   `2x₁₀=x₆+meridian` holds pointwise, the orbit winds once under section 10 and twice under
   the meridian, actual coordinate-loop degrees are computed with `Circle.degree`, and the
   meridian bounds an explicit disk. All proofs are without `sorry`. Identification with
   the other two geometric legs, the stationary/rotating node slopes and the global
   three-leg Euler relation of Table 1 are not asserted.
   `FixedHoleSlots.lean` constructs both stationary A-end slots in `OSpace`, with positive
   coordinates `(f−3,1/w)` and `(1/f,1/w)`. The `(1,2)` candidate and its `(1,1)` midpoint
   have their coordinate degrees measured by `Circle.degree`; the midpoint tracks are read
   in the seam 1 and 2 receiving charts at the R12 radii. `OuterMeridian.lean` proves the
   based clockwise enclosing circle is `(p q y)⁻¹`. `FixedHoleTransport.lean` compares the
   two based twice-around candidates, using actual meridians and the inverse product of the
   two local stationary base legs. They agree in `π₁ BundleSpace` before corner filling
   and the comparison persists in `OSpace`.
   `SeamZero.lean` descends `(a,s) = (f²−1,f√w/√(f²))` across the two slit blocks.
   Its exact range is a punctured disk times `ℂ ∖ {0,1,−1}`. `SeamZeroFilling.lean`
   changes the normal coordinate to an annulus variable `d` and attaches the base point
   `s=1` through the actual corner formula. The new core there is `(α,β)=(0,d/4)`,
   and the entire smooth chart is an annulus times `ℂ ∖ {0,−1}`. The fill block keeps
   its original radial bounds. The two actual slot comparisons are `(a,s) ↦
   (s√(1+a),s²)` on `0|6` and `(a,s) ↦ (−√(1+a),s²)` on `0|5`. The former sends
   a positive turn of `s` to the seam 6 fiber, and the positive `a` coordinate reads
   the corresponding orbit leg. On `0|5` the positive C leg keeps `a` fixed.

   For the geometric row 0 of Table 1 (X l.580–595), use the fiber coordinate
   `d=(√(1+a)−1)/ρ(s)` with `ρ(s)=(s−1)²/(1+100|s−1|²)`. At the B leg and the
   p-sheet C leg, `a` stays fixed and `s−1` has winding zero. At the A leg the two
   exchanged tags in T3 also each have final ambient germ angle `2π` under `V H V`.
   Each tag is moved by two of the three positive half-twists. The framed comparison
   contributes `+π` on each of the two turns of A. The fiber frame `√(f²)−1` is
   `f−1` near q and `−f−1` near p, so its signs compensate the slit exchange. Its
   lift makes one positive turn in all. The lifted base `s` makes one clockwise
   outer turn so `s−1` has winding `−1` there. The resulting winding of `d` is
   `1−2(−1)=3`, giving `x₃+x₆+x₅=3x₀` in the product seam. This A-leg comparison
   and the Euler relation use the mathematical isotopy of T3.

   `ExchangedAEndSlot.lean` gives the smooth `0|3` chart `(d,1/s)` at the outer
   leg of the lifted base. The A transport above has weights `(3,1)` in that chart.
   To make the angular track linear in the new coordinates, straighten the lifted
   angle of `√(f²)−1` to the angle of `1/s` and use the single-valued argument of
   `1−1/s` to compensate the difference between `(s−1)²` and `s²`. At fixed lifted
   base radius a smooth radial change puts the orbit at the chosen `|d|`.
   These corrections are periodic and supported at the exchanged holes, which
   keeps the fixed-hole comparisons of T3 valid. The positive seam 3 leg reads
   the angle of `d/(1/s)³`, so the seam 0 fiber projects with degree one.
   The chart and slope projection are proved in Lean.

   `SeamSevenFilling.lean` combines the rotating C-end product chart with the
   actual fill block in one smooth weighted chart `(α,β)`. `SeamSevenCable.lean`
   preserves the orbit variable `z=α²β` and uses reciprocal positive radial
   rescalings to get `1/2<|β|<2` at every point of the disk `|z−1|<3/2` with `2`
   deleted. It realizes the circle orbits on the full collar, using freeness off
   `α=0` and the order-two stabilizer on that core. `NodeSlots.lean` constructs
   smooth charts `4|6` and `5|7` using the two lifts of the base argument. On the
   stationary side the node coordinates are unchanged. On the rotating side
   the B coordinate rescales by `√|w|` to the seam 6 coordinate and the C
   projection reads `1/(f−2)` up to the positive base radius. The actual
   outer-leg angular projections are `a−2d` and `a−d` as in X l.537–539.

   For the geometric Euler sums of rows 4–7 of Table 1 (X l.580–595), measure
   fiber angle by `w` for seam 4, `w−1` for seam 5, the first half-turn
   coordinate for seam 6 away from its exceptional core, and `α` for seam 7
   away from its exceptional core. On seams 4 and 5 the stationary legs keep
   that angle constant. The rotating node sections contribute respectively two
   and one turns. The two ordinary legs on seam 6 contribute zero: the `0|6`
   formula keeps `s` fixed and `√(1+a)` stays in the right half-plane, and the
   node `x₄` keeps the rescaled first coordinate fixed. Section 10 contributes
   one turn. On seam 7 the `1|7` leg keeps `α` fixed, while both the node `x₅`
   and the exceptional section `x₁₁=x₇+x₀` make one positive turn of `α`.
   This gives `e₄=2, e₅=1, e₆=1, e₇=2` in the respective product lattices.

   For seam 3 (X l.474–504), `AEndTracks.lean` verifies the noncolliding comparison
   of the three-twist and rigid-turn tracks. `AEndFramedIsotopy.lean` integrates their
   prescribed finite disk motion and corrects the full-plane endpoint, with the middle
   and reciprocal outer frames turning positively through a half-turn. `AEndChart.lean`
   pastes the four sector comparisons in the original slit bundle. Its exact range is
   `‖w‖ > 1`, `a ≠ 0`, `a²w ≠ 4`, and both directions are smooth in the `OSpace` atlas.
   `AEndOrbits.lean` identifies the fibers of `(a²w, ‖w‖)` with the free orbits of
   `(a,w) ↦ (u a,w/u²)`. [T3](../../../blueprint/spikes/T3.md) works out the based
   comparisons with the stationary candidates and the geometric Table 1 rows 1–3.
   `AEndSections.lean` checks the fixed-slot projections on the actual stationary
   paths. The based orbit comparisons in the new global chart and the geometric
   Table 1 homology identifications remain open in Lean.
2. **Bars** (coefficient checks, smooth shears and boundary degrees done; geometric bars open).
   Open bars
   `S¹ × N` with `N` an open three-manifold: `Σ₁,₁° × (0, 1)` for
   bar 45; a cable seam times an interval for bar 67; `H(K)°` for bars 03, 12. `H(K)` needs a
   smooth knot exterior. TauCeti's knots are PD codes, so `H(K)` has to enter through an
   interface (`structure KnotBarPiece`: an open three-manifold with the genus-two boundary
   marking of X l.652-656 given by collar embeddings, and `π₁` generated as in (2.6)),
   with the product bar `Σ₁,₁ × I` and the distinct knot-bar marking from the satellite
   construction of X l.926-963 for `K(p)`. Attaching maps: on each attaching pair of pants the shear by a map `pants → S¹`
   with the boundary degrees `h_{ir}` of X l.636-648. `SeamData.sectionCoefficient` gives
   explicit integer coefficients; their eight Euler sums and all twelve match equations
   (including the exceptional match) are proved, and the cable matrix is proved to preserve
   `2 section − fiber`. `PantsShear.lean` now constructs the explicit maps
   `(u,z) ↦ (u phase(z)^a phase(z−1)^b,z)` on annulus-times-pants coordinates. They preserve
   fiber radius, are smooth both ways, have exact inverses, and compose by adding exponents.
   `PantsDegree.lean` proves actual `Circle.degree` values `(a,b,−a−b)` on explicit
   counterclockwise circles about `0,1` and a clockwise outer circle. `exists_shear_degrees`
   realizes every zero-sum triple; `exists_coefficientChange_shear` realizes any change
   preserving the Euler sum; `sectionCoefficient_shear` applies this to the chosen `h_ir`
   relative to the reference coefficients `(0,0,e_i)`. All are proved without `sorry`.
   Identification of these planar legs with the geometric seam markings still belongs to
   the seam collars. `KnotBarPiece.lean` now supplies the geometric input interface:
   a compact connected oriented smooth genus-two marking (singular Euler characteristic `−2`),
   three disjoint smooth annular cuff collars, the complementary attaching pants with their
   exact positive-leg collar coordinates, and an open smooth three-manifold with this collared
   end and a compact core. The actual based cuff loops are mapped to the marked generators by
   an explicit isomorphism with (2.6); normal generation of the two actual self-circle classes
   is then proved from meridian normal generation, rather than assumed separately. The two
   attaching pants collars and the collars in the actual product bar `S¹ × H` are constructed
   and proved smooth in both directions. `BarPantsCollar.lean` realizes the coefficient changes
   on the actual `Circle × (pants × ℝ)` parameter manifold as global smooth diffeomorphisms,
   with exact inverses and additive composition. Composing them with the geometric collars
   gives two disjoint attaching images, combined into one open partial homeomorphism from
   the disjoint union of parameter manifolds, proved smooth in both directions. The actual
   boundary section loops have fiber degree increased by `(a,b,−a−b)`, realizing all Euler-sum
   preserving changes and the chosen `h_ir` relative to the reference coefficients. The exact
   images of these legs in the marked self/external cuff collars are proved, including their
   reversals. This supplies the bar side of an attachment; it does not identify the reference
   coefficients with a geometric seam marking or prove the closed-graph gluing criterion.
   `GenusTwoPantsEnds.lean`, `GenusTwoSurface.lean` and `GenusTwoRegions.lean` construct
   `StandardMarking.MarkedSurface` by gluing the six ends of two planar pants to the two halves
   of each of three annular cuffs. The attaching graph is closed. Compact truncated pants and
   bounded cuff intervals cover the quotient. The cuffs are disjoint embedded circles, the
   pants are their exact complement, and the external cuff separates two connected open
   regions. The positive leg loops have the prescribed cuff parametrizations at heights
   `±1`, pointwise. `GenusTwoSmooth.lean` proves that the six transitions are smooth in
   both directions and equips `MarkedSurface` with a smooth atlas and the full annular and
   pants charts. `GenusTwoEuler.lean` proves singular Euler characteristic `−2` by the
   open cover by the two pants and three cuffs, with six half-cylinder overlap components.
   `GenusTwoCuffOrientation.lean` shows that on each cuff half exactly one of the angle
   and height directions reverses. With the opposite polar orientation on each cuff,
   all six transitions preserve the complex orientation on the pants. The patch
   orientations agree on overlaps and give `orientedGenusTwoMarking : GenusTwoMarking`.
   `UnknotBarMarking.lean` distinguishes the two external words: the product bar uses a
   nontrivial boundary commutator (X l.624–632, 720–721), and the `K(1)` knot bar has
   trivial external word (X l.878–884, 959–963). The group isomorphism between these
   models therefore cannot identify the external cuffs. `ProductBarTorus.lean` constructs the
   smooth product interior `((S¹ × S¹) ∖ {(-1, -1)}) × ℝ` and computes its actual path-order
   fundamental group using the cover by the two open cylinders. The positive coordinate
   circles give its marked free basis. `ProductBarPuncture.lean` identifies the square
   boundary with the commutator of this basis and moves it by a based radial homotopy to
   a small square around the puncture. `ProductBarCore.lean` constructs the compact rounded
   regular domain with equation `t² + 1/2 ≤ 2 + Re(u) + Re(v)` and a smooth collar of its
   whole boundary. The open interior is a product over the cut torus, and the positive
   and negative sheets of the boundary each project homeomorphically to that cut torus.
   In half-angle coordinates around the missing point the cut is a round disk and the
   zero-height locus is the external circle. `ProductBarCut.lean` opens the puncture
   radially and fixes the cutting circles pointwise. It gives a homeomorphism between
   the two product interiors and computes the rounded interior's fundamental group,
   carrying the two cutting loops and the small puncture meridian to their specified
   free-group words. `ProductBarExternal.lean` gives the actual open external annulus
   in half-angle polar coordinates with a real normal parameter. Its zero slice is the
   smooth embedded external cuff. Its complement consists of the disjoint positive
   and negative sheets, each diffeomorphic to the cut torus by projection.
   `ProductBarSelf.lean` gives the other two smooth annular collars, disjoint from each
   other and the external annulus, and proves that both self cuffs move to the exact
   based generator loops in the middle slice of the rounded interior.
   `ProductBarBasedCuffs.lean` gives the ambient product orientation, its restriction
   to the core and open interior, and the induced orientation of the boundary.
   At depth one half in the actual smooth whole-core collar, the two self curves
   have the specified free-generator classes after basing along the tracks of
   their basepoints. `ProductBarPants.lean` gives the two smooth planar charts on the
   complement of the actual cuffs. It uses a smooth radial comparison of the cut
   and punctured tori, then stereographic and exponential polar coordinates on the
   slit cylinder, followed by a fractional linear change of the puncture labels.
   `ProductBarPantsLegs.lean` gives the six signed cuff levels on their correct
   sheets and proves the pointwise normalization on the four self legs, with the
   external end fixed. The proof computes their fractional linear parametrizations
   and adjusts each through its centered disk. The external strip and radial-cut
   comparison preserve the half-angle direction. `ProductBarPantsExternal.lean`
   fills the raw exterior end coordinate across the puncture, computes its
   positive real orientation, and normalizes the two external legs at a common
   positive depth in their sheets. `ProductBarMarkedPants.lean` gives both smooth
   charts with all six pointwise leg formulas and the rescaled annular collars.
   The based external cuff comparison, the full `CollaredGenusTwoEnd` construction,
   and the geometric knot bars including `K(1)` remain open.
   `BarAttachment.lean` constructs the simultaneous two-pants attachment to any receiving space
   from an explicit seam-side open embedding of the full disconnected collar parameters.
   Its constructor combines two disjoint seam collars; the bar-side map uses the actual sheared
   collars above. The attaching source, target, point identifications and intersections are exact;
   both pieces remain open embedded subspaces, and preconnectedness is preserved. For a Hausdorff
   receiving space the quotient is Hausdorff exactly when the joint seam/bar collar image is
   closed; properness, which can be checked separately on each pants, is sufficient.
   These certificates are not asserted for missing
   geometric seams. The attaching map and its inverse are smooth in the pieces' native models
   given smooth seam coordinates. `AttachToO` specializes the construction to `OSpace`, but does
   not supply a geometric seam input. `BarFourModel.lean` now transports the certified bar's
   product atlas and the existing `OSpace` atlas to `EuclideanSpace ℝ (Fin 4)`, with identity
   diffeomorphisms comparing the native and transported atlases. It supplies a common-model
   `ChartedSpace` and proves `IsManifold (𝓡 4) ∞` for each simultaneous bar attachment from
   smooth seam parameters; both inclusions are local diffeomorphisms. The `OSpace` specialization
   consumes the original `ℂ × ℂ` seam smoothness certificates. This adds no geometric input:
   concrete bar instances, seam pairs, their closed-graph certificates, orientation and Table 1
   identifications remain open, so no unconditional smooth exterior `W` is yet asserted.
   `BarFundamentalGroup.lean` computes the actual path-order fundamental group of every
   certified handle bar as `ℤ × π₁ H`, with the counterclockwise fiber sent to `+1` and
   the actual based cuff loops preserved. Composing with the certified (2.6) comparison
   gives the marked bar presentation. The positive fiber and the two geometric self cuffs
   normally generate the actual four-dimensional group, and the fiber is central.
   An explicit square transports the positive fiber along every path in `Circle × H`,
   even with varying circle coordinate; the homotopy persists under any continuous
   attachment map. These results do not identify seam-side loops or assert `BarTransport`
   for the exterior: the required seam markings and a concrete bar are still missing.
   `SatelliteGroup.lean` constructs the actual quotient of the link/companion coproduct
   imposing `μ_J = λ_T` and `λ_J = μ_T` (X l.956–961), with its constituent maps, torus-word
   matching and universal property. Meridian normal generation, and then self-circle normal
   generation in the nested knot-bar quotient (2.6), are proved from explicit constituent
   certificates. These include `λ_J ∈ normalClosure {μ_D}`, justified geometrically by deleting
   the first component and leaving the unknotted crossing circle; linking number zero alone
   is not used to infer it. `SatelliteFilling.lean` proves that an infinite cyclic companion
   with meridian `1 ∈ ℤ` and trivial longitude reduces to meridional filling of the link group,
   by an isomorphism fixing every link-side element. This is the group part of the `p = 1`
   specialization, not a geometric proof that `K(1)` is an unknot. `SatelliteCompanion.lean`
   constructs `TorusKnotGroup p` (`⟨b_T, r | b_T² = r^p⟩`, matching `KnotBarSphere.companion₁/₂`
   definitionally) with its (3.1) peripheral pair `(μ_T, λ_T)`, proves centrality of `b_T²`,
   peripheral commutation, meridian normal generation for odd `p`, the abelianization map, and
   the `p = 1` isomorphism `TorusKnotGroup 1 ≃* Multiplicative ℤ`. `SatelliteLink.lean` constructs
   the four-plat crossing-circle presentation `LinkGroup` for `L = D(0) ∪ J` (X l.926–955, 1030–1039),
   proves `l_J = DoubleTwist.w u v`, commutation of both peripheral pairs `(m_J, l_J)` and `(l_D, m_D)`,
   `normalClosure {m_D, m_J} = ⊤`, `l_J ∈ normalClosure {m_D}`, meridional filling to `ℤ`, the
   parity sign character of X l.1010–1014, and the `1/n` twist-filling isomorphism to
   `DoubleTwistGroup n`. `SatelliteBarGroups.lean` assembles `SatelliteKnotGroup p`,
   `SatelliteBarGroup p`, unconditional meridian and self-circle normal generation for odd `p`,
   the `p = 1` specialization `unknotBarGroupEquiv`, and `satelliteBarGroups : ExoticS4.BarGroups`
   with `satelliteBarGroups_companion₁/₂`. `SatelliteCompanionExterior.lean` constructs the actual
   embedded `T(2,p)` for odd `p`, its compact smooth exterior with boundary, and the open exterior
   of its closed normal tube. Its manifold boundary is exactly the image of the normal sphere
   bundle and carries embedded meridians. `SatelliteVanKampen.lean` turns an open gluing along
   a parametrized torus collar into a two-set cover and computes its based group after supplying
   the two constituent group identifications and the four boundary slope readings. The
   comparison preserves the two constituent inclusions and the actual overlap word for the
   common gluing meridian. `CompanionLongitude.lean` constructs an oriented solid torus inside the smooth normal tube, the preferred longitude on its half-radius boundary, the zero Hurewicz class of its based loop, and the marked satellite bicollar. The comparison with the based presentation, the exterior of `L`, and their
   constituent peripheral identifications remain open, so this comparison has not been
   instantiated for `K(p)`.
   `StationaryTaper.lean` and `SeamBarCollars.lean` construct smooth tapered stationary seam
   collars `seamOneCollar`, `seamTwoCollar`, `seamFourCollar`, `seamFiveCollar` in `OSpace`
   (tapering at all three pants punctures so slots remain exposed and `‖f‖ = 2` / `‖f - 2‖ = 2`
   degenerations escape `OSpace`), prove forward and inverse `C^∞` smoothness and pairwise
   disjointness across all four collars, and assemble `barTwelveSeamPair` and
   `barFortyFiveSeamPair : SeamPair OSpace`. `SeamBarAttachment.lean` introduces
   `CollaredGenusTwoEnd.IsClosedRays` (needed because `core_disjoint_tail` alone does not rule
   out `s → +∞` accumulating on `core`) and `SeamPair.HasClosedTruncations`, proves the general
   Hausdorff theorem `t2Space_of_closedTruncations`, proves `HasClosedTruncations` in `OSpace`
   for both concrete seam pairs, lifts disjoint seam pairs across `OpenGlue.inl`, and establishes
   `T2Space`, `IsManifold (𝓡 4) ∞`, and `PathConnectedSpace` preservation for `BarTwelveSpace`,
   `BarFortyFiveSpace`, and sequential `TwoHandleBarsSpace`. `CableCoreMatch.lean` constructs
   the global smooth solid-torus matching diffeomorphism
   `cableCoreDiffeo : seamSixCoreBlock ≃ₘ fillBlock` across both order-two cores (`z = 0` and
   `α = 0`), proving `x₆ ↦ -x₇`, `x₁₀ ↦ x₁₁ - x₇`, `2x₁₀ - x₆ ↦ 2x₁₁ - x₇`, positive-real
   orbit scaling `z²/w ↦ α²β`, and disjointness in `OSpace`. The full seam 0 and 7 charts
   above use the original `fillSet` bounds via their radial coordinate changes.
   None of these new files contains `sorry` or a new axiom.
3. **Caps and the closed manifold** (cap attachments proved from marked exterior charts).
   `PolygonCircuits.lean` uses `monomial_mul` and `polygon_monodromy` to prove that
   all four signed returns of (2.3) are the identity. `PolygonFrame.lean` uses the
   product of the matrices still to be traversed as the cumulative frame at each
   strip. The unit-torus frame is a smooth diffeomorphism and the frames agree
   pointwise across each match. They are the identity at both ends of the circuit.
   The strip maps retain both the attaching radius and the marked meridian.
   `PolygonCap.lean` constructs the four open `T² × D²` caps and annular attachments
   in the common four-dimensional atlas. The exterior and cap embeddings cover the
   glued space. The inner solid caps have disjoint images, and the radial parallels
   run from the overlap tori to the cores. A marked exterior meridian agrees
   pointwise with the disk circle and is nullhomotopic after attachment.
   The smoothness, Hausdorff and compactness theorems take smooth receiving charts,
   closed attaching graphs and a compact cover, respectively. The remaining
   geometric input is the single exterior `W°` with its sectorwise slot and match
   charts identified with these frames and admitting the compact cover and cut
   of X l.692–715.
4. **`π₁`** (`Pi1.BundleRel` in `OSpace` done unconditionally; open-gluing and two-pants bar van
   Kampen done; exterior bar-transport and graph-of-groups presentation open).
   The monodromy squares `loopB_conj`, `loopC_conj` prove the relations that *hold*, which is
   all `Pi1.exterior_theorem` uses; groupoid van Kampen is needed for a full presentation.
   a. **Explicit loops done** in `FiberMeridians.lean` and `ArtinLoops.lean`: `artinP`, `artinQ`,
      `artinY` are counterclockwise radius-`1/8` circles with straight tails from `fiberBase = 3i`;
      `bundleP`, `bundleQ`, `bundleY` are their images in the fiber of `BundleSpace`. All paths
      are proved to miss the punctures. The `y` meridian is fixed by the half-twist and the `p`
      meridian by the full twist (`artinY_halfTwist`, `artinP_fullTwist`).
      **All three planar Artin comparisons done** in `ArtinComparison.lean`, `ArtinBraidP.lean`,
      and `ArtinNodeWord.lean`:
      `artinQ_halfTwist_homotopic` proves `σ₁(q) ≃ p` by moving `q` on the upper semicircle
      and applying the residual half-twist; `bundleQ_trans_loopB_homotopic` and `ospace_braid_q`
      give the first field of `BundleRel`. `artinP_halfTwist_homotopic` proves `σ₁(p) ≃ p q p⁻¹`
      using star-convex slit planes `ℂ ∖ [-1, ∞)` and `ℂ ∖ ((-∞, -1] ∪ [1, ∞))`, giving
      `bundleP_trans_loopB_homotopic` and `ospace_braid_p`.
      `fullTwist_meridianTailY_return_homotopic` proves `σ₂²(τ) τ⁻¹ ≃ q y` across three
      star-convex slit regions after a puncture-avoiding ramp interpolation in the C-end twist
      annulus, giving `loopX7_homotopic_loopC_QY` and `loopX7_homotopic_loopC_QY_inO`.
   b. **Done:** `loopX7` is the regular fiber at `meridianTop 3`, based along the same tail as
      `bundleY`; `loopX7_comm_bundleY` proves `[x₇,y] = 1`, and
      `loopX7_comm_bundleY_inO` transports it into `OSpace`. This uses `nodeLoop_comm` in
      `TransportLoops.lean`, `loopCAt_comm`, and the bound `meridianCircleY_inner`.
      `bundleY_comm_loopB` and `bundleP_comm_loopC` prove the other two commutators in
      (2.4)–(2.5). `nodeLoop_homotopic` proves the node identity before identifying the
      twisted-tail loop with the word `q y`.
   c. **Local filling and global corner comparison done.** `CornerLoops.lean` proves that every
      loop at fixed `β` contracts in the `α` disc (`fillSlice_nullhomotopic`), and proves the
      local coordinate relation `(δ, γ⁻²) = (constant, γ)⁻²` in `π₁ OSpace`
      (`fillProductLoop_corner_relation`). For once-winding coordinate loops these are the
      slopes `x₇` and `q`, since `ζ = α²β`, `ω = α`. `NodeBasing.lean` now proves
      `loopX7 ≃ cornerNodeLoop`, whose inner point `1 + i/64` is exactly the fiber coordinate
      at `(α, β) = (i/8, -i)` of the attaching chart. Both tails lie above the punctures; the
      connector is fixed pointwise by the full twist. **Meridian comparison done** in `CornerMeridian.lean`: `bundleQ_homotopic_cornerLocalQ`
      identifies `bundleQ` with the filling annular generator, based by the corner fiber tail
      followed by an upper-half-plane base tail to `w = 1 + i/8`. The radius shrinks from `1/8`
      to `1/64` through positive radii; every intermediate loop misses all punctures, and the
      attaching-chart equality is proved pointwise in `OSpace`.
      **Base-circle comparison done** in `NodeCircle.lean`: the two slit charts are proved
      star-convex; three chart homotopies compare the triangular node loop with the small C
      circle along the same upper-half-plane base tail. The two semicircles agree pointwise
      with the filling coordinates, where the disc coordinate contracts and the annular
      coordinate makes two negative turns. `loopX7_homotopic_bundleQ_invSquare_inO` and
      `ospace_corner` prove `x₇ = q⁻²` for the explicit globally based marked loops, without
      either remaining planar enclosing-word comparison.
   d. **Conversion and unconditional `OSpace` relations done** in `PathGroup.lean`,
      `BundleRelations.lean`, and `OSpaceBundleRel.lean`: `PathGroup` is the opposite of Mathlib's
      `FundamentalGroup`, `pathClass_trans` respects path order, and `pathGroupEquiv` reverses the
      marked loops to return to Mathlib's group. `bundleRel_of_homotopies` checks all six fields
      of `Pi1.BundleRel` from explicit path identities; `bundleRel_map` and `bundleRel_inverses`
      give functoriality and the inverse-loop convention. **`ospace_bundleRel`** discharges all
      seven path-homotopy inputs unconditionally on `OSpace`, yielding `ospace_bundleRel_fundamentalGroup`
      and `ospaceBundleHom : Pi1.BundleGroup →* PathGroup OSpace oBase` without `sorry` or new axioms.
   e. **Open-gluing van Kampen done** in `OpenGlueVanKampen.lean`: both the full groupoid
      pushout and the marked-basepoint pushout are proved for the actual images of the two
      pieces of every `OpenGlue`. The latter retains all three component-meeting hypotheses,
      so disconnected overlaps are allowed. The overlap is `inl e '' e.source`.
      The existing `bundleGlue` and `fillGlue` are instances. `BarVanKampen.lean` now applies
      the marked theorem to `BarAttachment.Space` using two explicit distinct points, one on
      each pants component. The pants parameter space and the actual knot-bar product are
      proved path connected; all overlap component-meeting conditions are discharged. A
      path-connected receiving space suffices for the two piece conditions, and the resulting
      attachment stays path connected for the next step. Its overlap is homeomorphic to the
      full disjoint union of both pants parameter spaces. `OSpaceVanKampen.lean` proves path
      connectedness of `OSpace`, its corner filling and its corner overlap, and discharges the
      marked van Kampen conditions for the corner attachment and each stage of an iterated
      two-pants attachment. `HandleBarsVanKampen.lean` applies the pushouts to the constructed
      collars `12` and `45` singly and in `TwoHandleBarsSpace`, with certified bar pieces and
      shear exponents as inputs.
   f. **Local bar transport and normal-generation collapse done** for `KnotBarPiece`.
      `BarSelfTransport.lean` proves the product-fiber and leg transport equations of (2.2),
      including the negative sign on the transported self section. `BarVanKampenCollapse.lean`
      proves the knot-bar part of X l.840–843, 897–898 whenever the two seams factor through a
      path-connected core whose image has been killed.
   The five marked loops generate `π₁ OSpace` by `BundleGeneration.lean` (X l.744–745).
   The full exterior calculation still needs
   geometric instances for all four bars, the global Table 1 markings and opposite-seam
   comparison at bar `45` needed for `Pi1.BarTransport` (X l.746–815), and the graph-of-groups
   presentation and geometric meridian words (X l.844–855). The cable bar `67` has solid-torus
   ends (X l.619–623, 646–647), so its attachment requires a separate geometric input from the two-pants
   construction. Then the caps: `Pi1.fillingEquiv`.
   `TableOneHomology.lean` applies degree-one Hurewicz in the actual direction of
   each based loop and proves that the marked classes `x,y,b` generate singular
   `H₁(O; ℤ)` (X l.564–595). It sends the existing Table 1 lattice column to
   this homology, preserving the Euler relations. Rows 0, 1, 2, 4, 5, 7 and 11
   match the marked core paths, including the actual `(1,−1)` section 11 in the
   filling: contraction of its disk coordinate leaves the negative annular
   generator, based by the established `q` approach. The based candidates
   for rows 3, 8 and 9 have the displayed classes. Independence of the three
   generators, the remaining geometric orbit comparisons and the section 10
   comparison remain open.
5. **`χ`** (not started). Either Mayer-Vietoris for `HasEulerCharacteristic` over the cover by
   blocks (every overlap, bar and cap has a circle factor; the bundle contributes
   `χ(F) χ(pants) = 2`), or a port of OAI's `EulerValuation` cell count.

Steps 1-3 are the bulk (the comparable part of `OAI/Yamabe/Surgery` is several tens of thousands
of lines).

## Risks and open points

* The orientation and sign conventions of the monodromy (X l.469-470) are matched by eye; the
  mirror convention would give `-X`. Step 4 settles this, since (2.4) distinguishes them.
* `Paper/Construction.lean` asks for `Cut X` and `TorusCap X` (interfaces of `Lib/Gluing`); these
  can be produced from the open pieces once step 3 exists.
