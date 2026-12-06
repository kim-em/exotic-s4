# Proposed Tau Ceti roadmaps for the standard prerequisites of the exotic S^4 proof

Survey date 2026-12-05, against TauCetiRoadmap `main` b469b77 (900 roadmaps, 310 open PRs) and
TauCeti `main` 1b626015c. "Standard" means published, citable mathematics. The paper-specific
theory of the companion [F] (the coherent disk algebra, C(M;p), sweep operators, width reduction)
is deliberately excluded: it belongs in this repo, not in Tau Ceti.

Node labels (F.n, I.n, II.n, III.n, G.n) refer to `blueprint-khovanov.md`.

## Already covered (no new roadmap; cite as suppliers)

| Prerequisite | Owner |
|---|---|
| Khovanov homology R1-R3, integral computations, cobordism maps up to sign | KhovanovHomology (L4, L7) |
| Bar-Natan cobordism category, tangles, canopolis | KhovanovHomology L2-L3, Foams L4, L7 |
| Robert-Wagner gl(N) foam evaluation, foam 2-category | Foams L1-L4 |
| Temperley-Lieb, noncrossing matchings, Jones-Wenzl | TemperleyLieb |
| dg categories, derived tensor, perfect modules, Morita, Drinfeld quotients, HH of dg categories, Koszul duality | DGAInfinity L1-L8, L11 |
| t-structures, hearts | Mathlib, TauCeti `Triangulated/TStructure`, BridgelandStability 1.1 |
| Stable / presentable infinity-categories | open PR 2270 (InfinityCategoryTheory family) |
| Complete reducibility, Peter-Weyl, Takeuchi (char 0), jet groups, Iwahori | TauCeti code (`Algebra/AlgebraicGroup`, `LoopGroup/Jet`) |
| Deligne-Milne neutral Tannakian recognition | MotivesAndAlgebraicCycles 6.1-6.2 |
| Pseudocharacters | IntegralHeckeAndGaloisDeterminants L0-1, TauCeti `RingTheory/Pseudocharacter` |
| SL_2 character varieties of free/surface groups, Fricke | SurfaceGroupCharacterVarieties L4, L7; NonabelianLevelStructures L5 |
| Quasi-hereditary algebras | open PR 3393 (StratifiedAlgebras) |
| Graphs of groups, amalgams, HNN, Bass-Serre | FreeGroupsAndLimitGroups L4 |
| van Kampen (open cover), Poincare duality, UCT, Hurewicz, Whitehead | AlgebraicTopology L1, 6.4, 8.3-8.7 |
| Seifert fibred spaces (closed base), knot exteriors, torus knots, two-bridge knots, loop theorem | GeometricTopology 4.4, 4.10-4.11, 5.1, 8.1, 8.4 |
| Gluing along boundary, corners, collars, connected sum, generalized Schoenflies | GeometricTopology 1.1-1.4, 2.2; DifferentialGeometry 5.5b |
| Freedman / disc embedding | FourManifolds L3 |
| Kirby calculus, framed-link handlebodies | FourManifolds 1.4 |
| Binary quartic I, J; elliptic surface canonical bundle formula; curve genus, Hurwitz, Luroth | ArithmeticStatisticsPartI 0.3; NeronModelsPartII L4; AlgebraicCurves |
| Lang-Weil; Dickson; Goursat; Dirichlet; Artin-Tate; valuation rings | SieveMethodsAndPrimePatterns L5; ArithmeticGaloisRepresentations 4.4; Mathlib |

## Proposed new roadmaps

### A. Link homology (the invariant itself)

| # | Name | Scope | Blueprint nodes | Main suppliers |
|---|---|---|---|---|
| A1 | Gl2LinkHomologyFunctoriality | gl2 / Ehrig-Tubbenhauer-Wedrich tangle complexes over Foams, the signed movie functor with no sign ambiguity, functoriality for link cobordisms in S^3 x I (sweep-around). | F.1, F.3, gap 2 | Foams L4, L6, L7; KhovanovHomology L4, L7; DiagrammaticCoherence L1 |
| A2 | EquivariantKhovanovHomology | Khovanov homology over A = R[X]/(X^2 - hX - t) (incl. Q[T], X^2 = T), Lee homology and its spectral sequence, Rasmussen s and the slice-genus bound. Fills the "GeometricTopology, Part II" slot GT names for Lee/Rasmussen. | F.1, FLAG 3 | KhovanovHomology L3, L5, L7; Foams 0.8, 1.3 |
| A3 | KhovanovArcAlgebras | Khovanov's H^n, Brundan-Stroppel (extended) arc algebras K^m_n, cellularity and quasi-heredity, tangle bimodules, bigraded Hochschild homology of internally graded algebras (incl. k[X]/X^2 and low-weight arc algebras), comparison with the gl2 foam matching algebra. | F.2, III.2, gap 12, early targets 19-20 | Foams 2.12; PR 3393; HochschildHomologyAndHKR; ZigzagPreprojective; TemperleyLieb L1 |
| A4 | AnnularKhovanovHomology | Sutured annular Khovanov homology with its sl_2 action, links in thickened surfaces (Asaeda-Przytycki-Sikora), Rozansky-Willis homology of links in S^1 x S^2 and #S^1 x S^2. | II.1, III.2, Section 7 | KhovanovHomology; TemperleyLiebOperatorAlgebras L4; A1 |
| A5 | SkeinLasagnaModules | Morrison-Walker-Wedrich lasagna modules, S_0^2(B^4; L) = Kh(L), diffeomorphism invariance, S_0^2(S^4) = k, Manolescu-Neithalath 2-handle and connected-sum formulas. Blob homology as a later layer. | G.3a, G.3b (alternative end-game), gap 2 | A1; FourManifolds 1.4; GeometricTopology L1; C4 |

### B. Representation theory and homological algebra (Section 7 and Parts III-IV)

| # | Name | Scope | Nodes | Suppliers |
|---|---|---|---|---|
| B1 | CohomologyOfGroupSchemesAndCurrentAlgebras | Rational cohomology as derived functors, Hochschild-Serre for normal subgroup schemes, pro-algebraic groups, Chevalley-Eilenberg cohomology of g[t] and g[[t]], Garland-Lepowsky / Kostant for sl_2[t], H^*(G[[u]], M) for jet groups. | III.5, III.9, III.10 | ReductiveGroups 1.1; AffineLieAlgebras A1; MotivesAndAlgebraicCycles 6.3; TauCeti `LoopGroup/Jet` |
| B2 | NonsymmetricTannakaReconstruction | EGNO Ch. 5: a tensor category with a (non-symmetric) fiber functor is Comod(H) for a bialgebra / Hopf algebra H; graded and pro-finite versions. | III.7 | MotivesAndAlgebraicCycles 6.2, 6.4; PresentationsOfMonoidalCategories |
| B3 | RealizationAndSimpleMindedCollections | Filtered enhancements, Beilinson realization D^b(heart) -> D, D^b(A) as stable hull (one-variable and E_2 multi-variable), simple-minded collections and their finite-length hearts. | III.3, III.4, III.13, FLAG 8 | PR 2270 StableInfinityCategories L3-4; BridgelandStability 1.1, 8.2; EtaleDualityAndPerverseSheaves L2 |
| B4 | LocalizationOfDGCategories | Ore and derived localization of dg algebras and categories (Braun-Chuang-Lazarev), localization at homogeneous Hom-cohomology denominators, compatibility of Drinfeld quotients with derived tensor and coends. | F.24, II.5, FLAG 11, gap 17 | DGAInfinity L5-7; Mathlib `OreLocalization` |

### C. Higher algebra: dropped

The infinity-operadic framework (E_n operads, factorization homology, enriched infinity-categories,
SO(2) homotopy fixed points) serves only the construction of the coherent disk algebra of [F]
(F.4-F.7), which is paper-specific and lives in this repo. The repo models that layer with
explicit bigraded dg categories and two-sided bar constructions (`ExoticS4/Lib/Homological`),
so what Tau Ceti needs to supply is dg-level, covered by DGAInfinity plus B3, B4 and the DGAInfinity
extension below.

### D. Low-dimensional topology (Part I and the end-game)

| # | Name | Scope | Nodes | Suppliers |
|---|---|---|---|---|
| D1 | GraphManifolds | Seifert pieces with boundary, boundary sections, relative Euler numbers and additivity under gluing along tori, graph manifolds and their pi_1 as a graph of groups; cable spaces as examples. | I.1, I.2 | GT 8.4-8.5; FreeGroupsAndLimitGroups L4; TauCeti `SeifertFibration` |
| D2 | SurfaceBundlesAndMappingClassGroupsOfSpheres | Surface bundles over surfaces and graphs, monodromy pi_1(B) -> Mod(F), pi_1 as extension; T^2-bundles over S^1 by GL_2(Z) conjugacy; Mod(S_{0,n}) and Mod(D_n) with half twists, Artin map B_n -> Mod(D_n), Mod(S_{0,4}); torus diffeos isotopic to linear maps. | I.1, I.4, I.6 | PR 271 SurfaceTopology L9; MappingClassGroups... L0; AlgebraicTopology 5.2; TauCeti `MappingTorus`, `BraidGroup` |
| D3 | GraphsOfSpaces | Graph-of-spaces realization of a graph of groups; van Kampen: pi_1 of a graph of spaces = pi_1 of its graph of groups. | I.9, I.11 | AlgebraicTopology L1; FreeGroupsAndLimitGroups 4.2, 4.5 |
| D4 | TanglesLongKnotsAndSatellites | Long knots and string links, exteriors of tangles in B^3 (pi_1 of two parallel strands of a long knot), satellite groups as amalgams over the companion torus, double twist knots J(4,2n) and their presentations. | I.10, I.12 | GT 4.10, 4.11, 5.1; TauCeti `KnotGroup` |
| D5 | FourDimensionalTorusSurgery | Smooth T^2 x D^2 surgery and caps on T^2 x S^1 ends, with corners; logarithmic transforms; dependence only on the boundary matrix; effect on pi_1 and chi. | I.4, I.5 | GT 1.3, 1.5, 1.7.2; TauCeti `Gluing/Prod`; OAI prior art |
| D6 | SurfacesInFourManifolds | Embedded surfaces in a general 4-manifold with framings as data, normal Euler number, parallel push-offs, isotopy rel boundary; link cobordisms in S^3 x I, B^4 and pasted pieces. | 1.3, G.3a, F.9 | GT 1.5, 6.5; KhovanovHomology L7; FourManifolds 3.2 |
| D8 | CerfTheory | One-parameter families of functions on compact triads, relative versions with corners; births, deaths, exchanges; handle-move normal form; proof of Cerf's theorem pi_0 Diff^+(S^3) = 0. | F.11, F.26 (paper's route only) | MorseTheory L1-2; GT 1.3.1, 3.4; HomotopySpheres 1.2 |
| D9 | GeometricTopologyPartII | The slot GT already points at: proof of hyperbolic Dehn surgery, deformation spaces and cusp shapes, Neumann-Zagier Lemma 4.1, SL_2 character varieties of knot groups (Culler-Shalen). | I.18 (replaceable) | GT L7 |

### E. Algebraic geometry and arithmetic (Prop 3.2-3.4)

| # | Name | Scope | Nodes | Suppliers |
|---|---|---|---|---|
| E1 | GenusOneCurvesAndJacobians | Weil's formula Jac(z^2 = g) = E_{I,J} via the 2-covering; j-map of a genus-one fibration and its degree from I, J. | I.22 | ArithmeticStatisticsPartI 0.3, PartII 1.5; NeronModelsPartII 2.1; EllipticCurves |
| E2 | EllipticSurfaceClassification | p_g, q, chi of elliptic surfaces; p_g > 0 implies not uniruled; Castelnuovo's rationality criterion. | I.22 | NeronModelsPartII 4.1; SchemeAndStackFoundations; AlgebraicCurves |
| E3 | JetSchemesAndArcSpaces | J_n(X) over any base, smoothness and surjectivity of jet maps for smooth X, jet differentials, regular-sequence criteria for jet rings. | III.14, III.19 | ReductiveGroupsPartII RG2.3.7; Mathlib smoothness; TauCeti KoszulComplex |
| E4 | ElementaryGenerationOverLocalRings | SL_n(R) = E_n(R) for local and semilocal R (incl. k[u]/u^N), SK_1 vanishing. | III.9, III.14, early target 8 | ChevalleyGroups L3; AlgebraicKTheory |

### Extensions of existing roadmaps (instead of new roadmaps)

- DGAInfinity: two-sided bar constructions B(M, C, N) over (bigraded) dg categories as an explicit
  model of the derived tensor product, and coends over dg categories (survey: present only for
  algebras, DGAInfinity 2.4).
- AlgebraicTopology or FourManifolds: HomotopyFourSphereRecognition (was D7).
- TemperleyLieb: TL(+-2) Karoubi envelope = Rep(SL_2) / Rep(GL_2) / Rep(PGL_2) (was part of A6).
- SchurWeyl (RepresentationTheory): FFT for tuples of matrices under conjugation, char 0 and integral
  rank two (was part of A6).
- SurfaceGroupCharacterVarieties: tr(A^n) via Chebyshev and SL_2 word-trace identities (was part of E5).
- SchemeAndStackFoundations: good reduction at almost all primes, Zariski density of infinitely
  many curves (was part of E5).

- GeometricTopology 9.1: Heegaard surfaces of handlebodies and compression bodies, pants decompositions with prescribed cuffs (I.24).

## Not proposed

- Deligne interpolation categories: off the critical path.
- The [F] theory itself (coherent disk algebra, C(M;p), sweep operators): paper-specific.
