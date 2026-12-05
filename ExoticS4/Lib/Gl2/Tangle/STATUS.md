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
* `FoamCat P k C`: webs with a quantum shift; a `k`-linear category.

## Done (builds, no `sorry`)

| File | Content |
|---|---|
| `Web.lean` | `Web`, `Web.Adm`, surgery, `addCircle`, `relabel`, and the planar operations `tensor` (disjoint union), `reindex` (glue ends), `reglue` (permute incoming ends); matrices on colourings, `Web.Supported`, `Web.proj`, `Web.tmul` with the interchange law `tmul_mul_tmul`. |
| `Foam.lean` | generator matrices, `IsFoam` (closed under the planar operations by construction), `IsFoam.supported`, the `k`-linear category `FoamCat P k C`. |
