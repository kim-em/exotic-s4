# GM.6a and GM.5b: actual-filling adapters and remaining existence

Scope: F l.587–601 and 700–701. The original statements of
`isotopic_local_generation` and `exists_isotopic_balls_off_cut` remain admitted.
None of the new modules adds a `sorry`, axiom or admitted definition.

`Movie/Motion.lean` keeps `RealizesMotion` and `BallSupportedChange` unchanged and
constructs `Movie.move F Φ` using the existing orientation-preserving
`Filling.map`. TauCeti proves that every time slice of a diffeotopy preserves the
ambient orientation. Compactness of the closed ambient manifold makes the boundary
condition at infinity vacuous. Links and dependent labels are exactly those of `F`;
charts compose with `Φ.final`, and the full defining function pulls back along its
inverse. Composition agrees with successive transports. A realization of `G` by `Φ`
leaves only a stationary reindex/chart-germ/framed-germ discrepancy between
`move F Φ` and `G`; that discrepancy is a ball-supported comparison in any supplied
oriented ball. This handles a terminal change that an ambient endpoint factorization
alone would otherwise miss.

`Movie/Fragmentation.lean` takes a finite ordered list of actual diffeotopies, each
supported throughout time in its specified oriented ball. It recursively constructs
every intermediate filling, proves that its endpoint is the image by the product of
the factors, and lifts an exact endpoint factorization of the original motion to
`Relation.EqvGen BallSupportedChange F G`, including the stationary terminal change.
The list is an explicit input, never selected from an admitted existence theorem.

The unproved GM.6a step is producing that finite list for an arbitrary smooth
ambient diffeotopy. A source search at the pinned TauCeti revision
`1b626015c500a5dcdeedabfe87e3fcd52cf28248` found isotopy extension, relative support
control, shrinking, finite disc configurations and composition, but no smooth
fragmentation implementation. Isotopy extension on one compact subset alone does
not construct finitely many local factors covering an arbitrary motion. A proof
still needs spatial localization and finite time subdivision, with control of the
residual motion after each factor. The adapter requires one supplied oriented ball
for the stationary terminal discrepancy; a general local-chart existence lemma will
also discharge that routine input when the ambient fragmentation theorem is built.

`Movie/DiscPlacement.lean` applies TauCeti's
`SmoothEmbedding.exists_diffeotopy_eqOn_of_pairwise_disjoint` in a preconnected open
set `U`, then transports the entire filling. Source and target families are oriented
global smooth embeddings of `E4`, each family with disjoint ranges. Each original
closed input ball is only required to lie in the image of a common compact source
set `A`; equality of its chart with the supplied embedding is unnecessary. If the
target ranges avoid a supplied forbidden set `Z`, every transported input ball avoids
`Z`. The realizing motion has compact support inside `U`, protecting its complement
throughout. This result is proved for arbitrary `Z`, with no transversality premise.

The unproved GM.5b step is constructing those configurations from the project's
collared `IsBallChart` data and the fixed regular cut. In particular the original
chart maps are only smooth and injective near the closed unit ball; they cannot be
passed directly as global `SmoothEmbedding E4 X` values. One must extend their
parametrizations to global source embeddings covering the compact input balls with
pairwise disjoint open ranges, choose small target embeddings off the regular cut,
and provide a common compact source set covering all input balls. The new theorem
then handles every label, chart and framed-germ obligation.

Paper audit: no counterexample or contradiction was found. F l.587–601 compresses
the local reduction and relative movie argument; the stronger ambient-fragmentation
statement in `Geometric.lean` remains a formalization obligation, not an explicit
statement proved there. F l.700–701 invokes shrinking and collar extension to clear
a level; the required configurations have not yet been constructed in Lean. These
are unverified steps, not demonstrated defects in the paper. No claim about
Carter–Saito completeness, a cut transverse for all isotopy times, arbitrary chart
isotopy, or movie-functor realization is made.
