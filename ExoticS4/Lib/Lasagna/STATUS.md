# Status of `ExoticS4/Lib/Lasagna/`

Goal: the skein lasagna module of Morrison-Walker-Wedrich ("MWW", arXiv:1907.12194, Section 5.2)
as an actual definition, parametrized by a lasagna algebra, with the properties the end-game
uses: diffeomorphism invariance, `S₀(B⁴; L) ≅ H(L)`, and `rank S₀(S⁴) ≤ 1`.

`LasagnaTheory k` (`Module.lean`), the field `lasagna` of `DerivedGluingTheory`, is no longer
an independent interface. Its only data are a `LasagnaAlgebra k` and the proof that `H ∅` is
spanned by the evaluation of the empty diagram; `S`, `invariance`, `sphere_rank` and
`torusPairs` are definitions and theorems about the skein quotient (reviews
`blueprint/astra-skeleton-review.md` items 4, 6, 11 and the second review, finding 6 and risk 2).
What is still a parameter is the lasagna algebra itself: nothing yet forces `G.lasagna.algebra`
to be Khovanov homology (item 3 of "Not done").

## Design

| MWW | Here |
|---|---|
| framed oriented link in `S³` | `FramedLink`: the cone in `ℝ⁴ ∖ 0` and a scale-invariant defining germ `f : ℝ⁴ → ℝ²` |
| framed oriented surface | `IsFramedSurface`: closed set, zero set of a submersion germ `f : W → ℝ²` |
| input ball | `IsBallChart`: `β : ℝ⁴ → W`, near the closed unit ball injective, `IsLocalDiffeomorphAt`, orientation preserving |
| `W` with boundary, `L ⊂ ∂W` | `W` without boundary, reference germ `c`; fillings agree with `c` outside a compact set |
| lasagna filling (Def 5.2) | `Filling H W o c` |
| lasagna diagram of `B⁴` with labels | `BallFilling H ℓ = Filling H ℝ⁴ std (cone ℓ)` |
| isotopy rel boundary | `Filling.Isotopic` (compactly supported `TauCeti.Diffeotopy`) |
| replacing a ball by a filling | `Filling.IsSubst`, a relation between `F`, `G`, `F'` |
| lasagna algebra (Def 5.1) | `LasagnaAlgebra k`: `H`, `ev`, multilinearity, `ev_isotopic`, `ev_radial`, `ev_subst` |
| `S₀(W; L)` (Def 5.3) | `Skein A W o c`, quotient of the free module by `Skein.Rel` |

Points where the encoding differs from the text of MWW, and why it is the same module:

1. Surfaces are radial near the boundary spheres ("relative to the collar", X l.202-210).
2. Ambient isotopies may move the input balls and reindex them. In MWW this follows from the
   naturality of the lasagna algebra under diffeomorphisms isotopic to the identity
   (Definition 5.1, fourth item); here it is part of `ev_isotopic`.
3. Diffeomorphisms of `S³` do not act as separate data: the action of `g` is the evaluation of
   the mapping cylinder of `g` (MWW Definition 5.1, fifth item). Reparametrizing a ball chart
   is therefore a consequence of `IsSubst`, not a separate relation.
4. Naturality under diffeomorphisms of the ball rel boundary that are not isotopic to the
   identity (part of MWW Definition 5.1, fourth item) is not required of a `LasagnaAlgebra`. The
   skein module does not use it.
5. Gradings are dropped.

## Interface to `Lib/Gl2`

`LasagnaAlgebra k` is the parameter. Its one-input-ball part is a functorial link homology for
links in `S³` and cobordisms in `S³ × I` up to isotopy rel boundary, which includes the
sweep-around move. Building a `LasagnaAlgebra` from Khovanov homology is MWW Theorems 1.1, 4.4
and 5.2: functoriality in `ℝ³ × I`, the sweep-around move, monoidality, and the tree
construction for several input balls. None of this is done. For detection the algebra must
moreover have `H ∅` spanned by the evaluation of the empty diagram: this is the hypothesis `hA`
of `Skein.rank_sphere_le_one`, true for Khovanov homology since `Kh(∅) = k`.

## Done (builds, no `sorry`)

| File | Content |
|---|---|
| `Surface.lean` | `E2`, `stdOrientation`, `FramedLink`, `SurfaceData`, `IsFramedSurface`, `IsBallChart` |
| `Filling.lean` | `Filling`, `BallFilling`, `Filling.updateLabel`, `Filling.Isotopic`, `Filling.IsInUnitBall`, `Filling.IsSubst`, `Filling.IsRadial` |
| `Skein.lean` | `LasagnaAlgebra`, `Skein.Rel`, `Skein`, `Skein.mk`, `Skein.span_range_mk`, `Skein.lift` and the relations as equalities of classes |
| `Map.lean` | `Filling.map` (push-forward along an orientation-preserving diffeomorphism), `Filling.Isotopic.map`, `Filling.IsSubst.map`, `Skein.mapEquiv`, `Skein.mapEquivOfCompact`, `Skein.exists_mapEquiv_of_diffeomorph` (the form `∃ o'` used by the headline) |
| `Compress.lean` | `Filling.empty`, `Filling.capped`, `Filling.pullback` (a filling inside a ball, read in the chart of the ball), `IsBallChart.exists_factor`, `Skein.exists_mk_eq_smul_mk_empty`: a filling inside an embedded ball is a multiple of the empty filling |
| `Sphere.lean` | `Filling.exists_notMem` (a filling of a connected manifold misses a point), `exists_isBallChart_sphere` (stereographic ball, orientation corrected by a reflection), `Skein.rank_sphere_le_one`, `Skein.rank_standardS4_le_one` |
| `Torus.lean` | `torusGerm`, `torusSurface`, `isFramedSurface_torusSurface`, `Filling.torusPairs` (`j` oppositely oriented pairs of parallel copies of the core of an injective local diffeomorphism `T² × ℝ² → W`, product framing, no input balls), `Skein.mk_torusPairs_zero` |
| `Module.lean` | `TorusCap` (injective local diffeomorphism; `TorusCap.bijective_mfderiv`), `LasagnaTheory` (a lasagna algebra with `span_empty`), `LasagnaTheory.S`, `.cls`, `.invariance`, `.sphere_rank`, `.torusPairs`, `.torusPairs_zero`, `.isEmpty_diffeo_of_linearIndependent` |
| `Scalar.lean` | `LasagnaAlgebra.scalar` (every link has homology `k`, evaluation is the product of the labels), `LasagnaTheory.scalar`: a non-zero inhabitant, not Khovanov homology |
| `Ball.lean` | `Filling.radial`, `Filling.scale`, `Filling.isSubst_radial_scale`, `Skein.ev_scale`, `Skein.mk_eq_mk_radial`, `Skein.ballEquiv : Skein A ℝ⁴ std (cone ℓ) ≃ₗ[k] A.H ℓ` (MWW Example 5.4) |

## Not done

1. `S₀(S⁴) ≠ 0` (so `S₀(S⁴) ≅ k`). Not used by the headline. It needs an evaluation of
   fillings of `S⁴` that is independent of the ball, which is more than the three relations give
   directly.
2. The comparison of the skein quotient with the face categories and caps of
   `Lib/Gluing/Theory.lean` is done at the level of the interface: `ClosedEvaluation` has an
   evaluation `evalFilling` of fillings respecting the three relations, `fromLasagna` is
   `Skein.lift` of it, and `torusPos` is the value of `pos` on `Filling.torusPairs`. What remains
   is the construction of `evalFilling` and `pos` (part of node C3), and the rule for transverse
   fillings with non-empty cut tangle, which is not recorded.
3. A `LasagnaAlgebra` from Khovanov homology (node C5a), and a definition
   `khovanovLasagnaTheory : LasagnaTheory k` so that `DerivedGluingTheory.lasagna` can be
   required to equal it. This is blocked: `FunctorialGl2Theory` (node C1) consists of the disk
   categories on matching objects and contains no crossings, link diagrams or cobordism maps,
   so it does not determine a link homology. What is needed, in order: (a) Khovanov homology of
   tangle and link diagrams with sign-correct functoriality under movies (blueprint-F K.4);
   (b) the sweep-around move (K.7, MWW Theorem 1.1); (c) a smooth-to-diagram layer: a
   `FramedLink` (a cone in `ℝ⁴`) has a diagram, isotopic links have diagrams related by
   Reidemeister moves, and the surface of a `BallFilling` with one input ball has a movie;
   (d) MWW Theorem 5.2, the tree construction for several input balls. `LasagnaAlgebra.scalar`
   (`Scalar.lean`) is a non-zero inhabitant used only to show that the axioms are consistent;
   `LasagnaTheory.empty_ne_zero` excludes the zero algebra.
