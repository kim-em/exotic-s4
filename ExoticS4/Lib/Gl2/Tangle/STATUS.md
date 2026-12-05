# Status of `ExoticS4/Lib/Gl2/Tangle/`

Goal: layer 2 of the gl₂ foundation (Route S nodes K.1 and the complexes that K.4 needs, see
`blueprint/blueprint-F.md`): a Bar-Natan-style category of flat tangles and cobordisms with
planar composition, the crossing complexes in the grading and framing conventions of
F l.1272-1283, their composition, and Reidemeister invariance.

## Design

Layer 1 (`ExoticS4/Lib/Gl2/{Colour,Arc,Basis}.lean`) builds the arc algebra in the colouring
model: morphisms are functions on colourings, composition is pointwise. That model has no
closed circles and no planar composition. Here the same generic-fibre evaluation is used with
matrices instead of functions.

* A **web** (`Web C E`) is an oriented 1-manifold with boundary, presented as a permutation
  `next` of its arcs `E` that is cut after the arcs `out c`, `c : C`. The orientation is the one
  induced by a checkerboard shading (BHPW, arXiv:1903.12194, Prop. 3.4, cited at F l.1213-1215),
  not a tangle orientation. A surgery is `next ↦ swap a a' * next`, so every saddle is
  orientable by construction.
* A **state** is a colouring `E → Bool` constant along uncut junctions. A cobordism is a matrix
  on colourings supported on pairs of states with equal boundary colours.
* `IsFoam P k W W' d M`: `M` is a `k`-combination of composites of dots (`X_p`, degree 2),
  saddles (`r_s`, degree 1), births and deaths (`r_s⁻¹`, degree -1) and renamings, with
  `P : Pigments R` from layer 1. This is the image of the cobordism category in the generic
  fibre, which is faithful because the morphism spaces are free over `k[T]` (F Lemma 2.2).
* `FoamCat P k C`: webs with a quantum shift; a `k`-linear category. A cobordism of degree `d`
  raises the shift by `d`.

## Done (builds, no `sorry`)

| File | Content |
|---|---|
| `Web.lean` | `Web`, `Web.Adm`, surgery, `addCircle`, `relabel`, and the planar operations `tensor` (disjoint union), `reindex` (glue ends), `reglue` (permute incoming ends); matrices on colourings, `Web.Supported`, `Web.proj`, `Web.tmul` with the interchange law `tmul_mul_tmul`. |
| `Foam.lean` | generator matrices, `IsFoam` (closed under the planar operations by construction), `IsFoam.supported`, the `k`-linear category `FoamCat P k C`. |
| `Cx.lean` | `Cx A`: finite complexes over the additive envelope `Mat_ A` with a degree function; chain maps, `Cx.Homotopic`, `Cx.HEquiv` (refl, symm, trans); additive functors act (`Cx.map`, `HEquiv.map`). `Pairing`: biadditive functors of two variables. |
| `Planar.lean` | the functors `FoamCat.reindex f` (glue ends), `FoamCat.reglue θ` (permute incoming ends) and the pairing `FoamCat.tensor` (disjoint union; functoriality is the interchange law). |
| `CxTensor.lean` | `Pairing.tensor`: tensor product of complexes with `d(x ⊗ y) = dx ⊗ y + (-1)^{deg x} x ⊗ dy` (F l.1283); `tensorMap`, functoriality, invariance under homotopy in each variable, `Pairing.tensorHEquiv`. |
| `Crossing.lean` | `Cx.twoTerm`; `FoamCat.saddle`; `FoamCat.posCrossing` (other smoothing with shift `-1` at `h = -1`, oriented at `h = 0`) and `negCrossing` (oriented at `h = 0`, other with shift `1` at `h = 1`); `FoamCat.compose` (planar composition of two complexes) and `composeHEquiv` (it preserves homotopy equivalences). |
| `Relations.lean` | Bar-Natan's sphere relations in the model: `Web.birthMat_mul_deathMat` (sphere is zero), `Web.birthMat_mul_dotMat_mul_deathMat` (dotted sphere is the identity). |
| `Diagram.lean` | `Diagram`: flat web and signed-crossing leaves; tensor, reglue and close constructors; `Diagram.complex` evaluates recursively using the signed tensor. `DiagramContext.map` extends any local chain map; `map_homotopic` proves locality of homotopies. These are cut-permutation expressions; planarity and geometric realization are not certified. |
| `Morse.lean` | Explicit birth, death and saddle matrices as chain maps between shifted flat diagrams; `Morse` event syntax and its map evaluator. |
| `DiagramChecks.lean` | Two-crossing cube cardinality/degrees and the Koszul minus sign at the bottom vertex; Morse map entries are definitionally the generator matrices. |
| `Local.lean` | `Web.deathMat_mul_birthMat_apply` and `Web.neck_cutting`: the identity of a web with an extra circle is the sum of the two complementary dotted cap-cup composites, over the equivariant lattice. |
| `Reidemeister/Basic.lean` | `Cx.single`, `FoamCat.swapArcs`, the curl (`posCurl`, `negCurl`, `curlStrand`) and the bigon (`bigon`). |

## Skeleton (statements with `sorry`)

| File | Statement |
|---|---|
| `Reidemeister/One.lean` | `reidemeisterOne_pos`, `reidemeisterOne_neg`: the curls are the strand with shift `1`, `-1` (F's `q⁻¹`, `q`) at `h = 0`. |
| `Reidemeister/Two.lean` | `reidemeisterTwo_antiparallel`, `reidemeisterTwo_parallel`. |

These statements were derived by hand from the gluing combinatorics described in
`Reidemeister/Basic.lean` and have not been validated by a proof or a computation. Whoever
claims one should first check the resolutions.

Not stated: Reidemeister III, the 15 concrete movie comparisons, sweep-around, and general
cobordism functoriality. The diagram evaluator and Morse maps now exist, but **R1/R2/R3 forward
and inverse chain maps are still missing** (K.4.D.Rmaps). They cannot be obtained as explicit
definitions by choosing witnesses from the admitted `Nonempty (Cx.HEquiv ...)` statements.
Each MM1–MM15 has its own claimable PLAN row. Each needs its two *actual* clips, not a pair of
arbitrary chain maps given the name of a movie move. After constructing those clips, use
Bar-Natan Section 8.3 / Astra 3.E: bending and cancellation, simple local Hom space, then a
nonzero coefficient computation fixing the scalar to **+1**. The generic locality step is
already proved by `DiagramContext.map_homotopic`. No projectivization is permitted.

## Conventions checked against F

* Degrees: F l.1279-1280 gives `-χ + (|P| + |Q|)/2` plus 2 per dot. Saddle between two-strand
  tangles: `-1 + 2 = 1`; birth and death: `-1`; identity: `0`. These are the degrees in `IsFoam`.
* Shift convention. In `FoamCat` a cobordism of degree `d` goes from shift `n` to shift `n + d`.
  F l.1200 has `qʲ` raising the degrees of Hom spaces by `j`, so shift `n` here is F's `q⁻ⁿ`.
* F l.1281-1282 (positive crossing: oriented smoothing at `h = 0`, other at `h = -1`; positive
  curl shifts by `q⁻¹` with no shift in `h`) determine the quantum shifts: the positive crossing
  is `q (other) ⟶ (oriented)` in F's notation, shifts `-1, 0` here. See the module docstring of
  `Crossing.lean` for the curl computation. F does not state the shifts of the crossing complex
  itself, only the curl normalization; the two sentences are consistent with each other and with
  the degree formula. No convention problem found so far, but the curl computation is not yet a
  theorem.
* Which smoothing is "oriented" needs the orientation of the tangle. A web here is oriented by
  its shading, so `posCrossing` and `negCrossing` take the smoothing as an argument.

## The fibre `T = 0`

Per decision S5 (`blueprint/blueprint-F.md` 5.7) only `T = 0` over a field is needed. `FoamCat`
is the lattice over `k[T]` in the generic fibre, like `Arc` in layer 1. All complexes, chain maps
and homotopies are built in `FoamCat`; `Cx.map` and `HEquiv.map` carry them through any additive
functor, in particular through reduction modulo `T`. Not done: the quotient `FoamCat₀` (as
`Arc₀` in `Lib/Gl2/Fibre.lean`), and the comparison functor from the full subcategory of
`FoamCat` on webs without closed components to `Arc`.

## Not done

1. Geometric planarity, oriented blue boundaries and realization of the presented diagram
   expressions. `Diagram.complex` now evaluates expressions with arbitrarily many crossings.
2. Reidemeister I, II, III as `Cx.HEquiv`. None is proved. Neck cutting is proved in
   `Local.lean`. Missing for R I: packaging delooping and Gaussian elimination in `Cx`.
   R II and R III then follow Bar-Natan's
   arXiv:math/0410495 Section 4; `composeHEquiv` already makes them local.
3. The gl₂ signs of Ehrig-Tubbenhauer-Wedrich. In the shaded model every saddle is orientable
   and its matrix is `r_s` with no sign choice; the claim to be checked is that this is the
   sign-coherent choice, i.e. that the Reidemeister and movie maps built from these saddles
   satisfy the movie moves on the nose.
4. Composition of `reindex` functors and associativity of `tensor` up to relabelling (operad
   axioms of the planar algebra).

## Next steps requested by the coordinator (not started)

See `PLAN.md` rows K.1c, K.1d, K.4.D, K.4.cert, C1.movie.

1. `FoamCat₀` and the adapter to `DGCat`/`GComplex`, with the comparison to `Arc₀`. `Cx` here is
   a category of complexes with chain maps, not a dg category; the adapter is the Hom complex
   of matrices of all degrees with the commutator differential.
2. Movie moves as local certificates (rank one Hom space after bending, plus one coefficient).
   Needs the Reidemeister and Morse chain maps as definitions (K.4.D).
3. Movie-functor fields for `FunctorialGl2Theory`.

## Commutator adapter (K.1d, k1d)

`CxDG.lean` constructs `Cx.homComplex₀ K L` from all matrices, with differential
`f ≫ d - d ≫ sgn f` and parity given by the difference of target and source
degrees. It proves square-zero, the Leibniz rule, the internal grading, and that
existing chain maps are cocycles and existing homotopies are precisely boundaries.
`Cx.homComplexMap₀` makes the construction compatible with any linear functor,
including specialization once the reduction of PR #119 is available.

The subscript zero means that the input category's arrows preserve quantum degree;
all homological degrees are present. `Cx.FinModel`, `finModel` and `dgCat₀` give a
small object model using `Fin n` indices, as required by the current `DGCat` universe.
This does not yet assemble arrows of every quantum degree. It also does not prove
the normal-form comparison of generated foam lattices with `Arc₀`; K.1d remains
incomplete. No claim about the geometric realization of the annular complex in
PR #111 follows from this adapter.
