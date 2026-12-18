# Generality audit: proposals (2026-12-05)

Consolidated from four read-only audits of the batch (roadmap-prs.tsv). Tiers: A = restructure one
of our open PRs; B = rewrite a merged roadmap to consume a batch PR; C = new roadmap for an unowned
general theory.

## Tier A: restructure our open PRs

A1. 3771 -> GlNLinkHomologyFunctoriality: rank-general sign-fixed functoriality (ETW
    arXiv:1703.06691 Thm 4.5, Rem 4.21; MWW sweep-around). Takes colored complexes from 3924 (removing
    duplication); keeps a rank-two layer (Bar-Natan comparison, view from behind). Open point: colored
    sweep-around not found in MWW. Cost ~1.5-2x rank-2. Unblocks A2, A3.
A2. 3777 lasagna: Layers 2-5, 8 take an abstract functorial link homology; gl(N) via
    Manolescu-Neithalath, MWW. N=2-specific parts stay.
A3. 3778 annular: sl_N action (Queffelec-Rose 1506.08188), annular theories as traces of the foam
    2-category (QRS 1802.04131). Cheap.
A4. 3784: (G,X)-structures, developing map, Ehresmann-Thurston in general (Goldman); plumbing in
    dimension 2n (Browder V.2); lens spaces L(p; q1..qn) all odd dimensions (Milnor torsion §12);
    §2.1 consumes all-n Procesi-Donkin (3794).
A5. 3775: bundle classification over 1-dim bases for any fibre (Steenrod §§11-13); dedupe §5.4
    with 3773 §6.3.
A6. 3781: framing torsor / Euler obstruction for any oriented codim-2 neat submanifold;
    isotopy extension, gluing, Morse position dimension-free (Hirsch Ch. 8); §7.1 -> corollary of 3921.
A7. 3300: linkage for all fields incl. mixed case (Andersen 2003, check hypotheses); Weyl
    filtrations of tensor products integrally over Z[v^±] (Lusztig based modules).
A8. 3786 + 3922: one Hopf-algebroid reconstruction for nonsymmetric fiber functors over R
    (Bruguieres 1994; Phung Ho Hai 2008) in 3786, 3922 specializes; 3786 §5.4 Radford projection for
    any Hopf algebra; 3922 §3.5 Deligne 2002 moderate growth / Coulembier-Etingof-Ostrik.
A9. 3789: birational invariants and uniruledness in every dimension (Hartshorne II.8, Kollar IV.1.11);
    Weierstrass / j-degree in every characteristic (Ogg, T. Saito); Zariski's Castelnuovo in char p.
A10. 3792: mld / lct of pairs via contact loci (Mustata 2002, Ein-Mustata-Yasuda 2003), Mather-Jacobian
    discrepancies (de Fernex-Docampo, Ishii).
A11. 3783: Garland-Lepowsky for every symmetrizable Kac-Moody algebra, parabolic, dominant lambda; sl2
    cases corollaries.
A12. Smaller: 3780 Novikov additivity in dim 4k; 3787 stable hull from exact infinity-categories
    (Klemenc); 3797 §0.3 Fricke-Klein over every ring; 3798 smoothness certificates for complete
    intersections; 3921 non-orientable surfaces; 3795 isotropic groups (Petrov-Stavrova) and Suslin
    over polynomial rings; 3794 quiver-representation invariants and O_n, Sp_n invariants; 3776 Layer 7
    as N=2 web algebras; 3790 arbitrary degree (Fisher 2018).

## Tier B: merged roadmaps that become corollaries of batch PRs

B1. ArithmeticStatisticsPartII (ternary cubic invariants, stabilizers, degree 3-5 descent,
    minimisation) -> consume 3790 (move the stabilizer theorem into 3790).
B2. KhovanovHomology §7.5 -> corollary of 3921; §7.8 -> corollary of 3771.
B3. Cerf one-parameter theorem: GaugeQuiltFieldTheory §3.1 and HeegaardFloer M.5 -> corollaries of 3782.
B4. Milnor conjecture proved three times -> one slice-torus-axioms proof (Livingston, Lewark), owned by
    GeometricTopology, consumed by 3774/3924/CombinatorialHeegaardFloer.
B5. FourManifolds §1.6, HomotopySpheres E8 plumbing -> corollaries of A4 plumbing.
B6. HilbertModularSurfaces §5.1, NeronModels...PartII §6.1 -> consume 3789 (after A9).
B7. SchurWeyl Layer 8 (over C) -> q=1 case of quantum Schur-Weyl over any ring; Brauer -> BMW at q=1.
B8. ArithmeticLocallySymmetricSpaces ALS.4.5 (Kostant) -> finite-type case of A11.

## Tier C: new roadmaps for unowned general theories

C1. TwoKacMoodyAlgebras: U(g) for symmetrizable data (KL, Cautis-Lauda, Rouquier, Brundan's
    isomorphism), nondegeneracy, K0, Chuang-Rouquier, Rickard complexes, Kang-Kashiwara, categorified
    skew Howe (Foams as a 2-rep of U(gl_m)).
C2. TensorProductAlgebrasAndKnotHomology (Webster): T^lambda, RT categorification for every simple g,
    Losev-Webster uniqueness, comparisons with foams and Brundan-Stroppel.
C3. SpidersAndWebs: sl_n webs (Cautis-Kamnitzer-Morrison), Kuperberg rank 2, type C (BERT), BCD
    (Sartori-Tubbenhauer), Elias light ladders; TL is n=2.
C4. SoergelBimodules: Elias-Khovanov calculus, HOMFLYPT / triply graded homology, Rouquier complexes.
C5. DiffeomorphismGroupsOf3Manifolds: Smale conjecture (Hatcher), generalized Smale (Bamler-Kleiner,
    Gabai).
C6. h- and s-cobordism, pseudo-isotopy and two-parameter Cerf theory (Cerf 1970), Kirby calculus.
C7. GeometricMotivicIntegration (Kontsevich, Denef-Loeser, Batyrev), from Cluckers-Loeser (merged).
C8. DGAndStableInfinityCategories comparison (Cohn, Haugseng): dg statements in 3787/3788 become
    corollaries.
C9. Smaller: Tannaka duality for stacks (Lurie, Bhatt-Halpern-Leistner, Hall-Rydh); multivariate
    resultants and discriminants (Jouanolou); odd Khovanov homology; complexes of groups (Bridson-
    Haefliger III.C); Weil local rigidity; general Birman-Hilden; walled Brauer and BMW algebras;
    topological Poincare n >= 5 (Newman); modular data / Kazhdan-Lusztig-Finkelberg.

## Execution (Kim approved A + C1-C3, C5 on 2026-12-05)

Wave 1 (running): 3787 julianAI review; A1 (3771 rank-general); A4 (3784); A7 (3300); A8 (3786+3922).
Wave 2 (queued): A9+A10+A11 (3789, 3792, 3783); A5+A6 (3775, 3781); A12 small items; C5 (Smale).
Wave 3 (queued): A2+A3 (3777, 3778; after A1); C1+C2 (2-Kac-Moody, Webster); C3 (webs; after A7).
Held: Tier B and remaining Tier C until the batch merges.

## Held until most of the batch has merged (Kim, 2026-12-06)

Start these once most batch PRs are on `main` (tracked in Kim's TODO list):

- Tier B (B1-B8): rewrite merged roadmaps to consume batch PRs.
- Tier C remainder: C4 SoergelBimodules, C6 h/s-cobordism and two-parameter Cerf theory, C7
  GeometricMotivicIntegration, C8 DG versus stable infinity-categories, C9 smaller items.
- New gaps found after the audit: BGG category O; Brundan-Kleshchev
  (cyclotomic Hecke / KLR isomorphism); Chapman's topological invariance of Whitehead torsion;
  s-cobordism theorem and Kirby calculus (overlaps C6); motivic integration (overlaps C7); a
  KacMoodyPartII extension for Lusztig's canonical basis of tensor products; MotivesAndAlgebraicCycles
  §5.2 as a corollary of the Hopf-algebroid reconstruction of TannakianCategoriesAndHopfAlgebroids (3786).

Pulled forward (Kim, 2026-12-07): SingularRicciFlows, written now because the Ricci-flow layers of
DiffeomorphismGroupsOfThreeManifolds (4019) consume it.

## Execution of the held work (Kim chose "start what has merged", 2026-12-18)

Brief: roadmap-heldwork-brief.md. About five agents at a time.

Wave 1: B1 (ArithmeticStatisticsPartII <- 3790); B3 (Cerf one-parameter in GaugeQuiltFieldTheory and
HeegaardFloer <- 3782); B6 (HilbertModularSurfaces, NeronModels PartII <- 3789); B8
(ArithmeticLocallySymmetricSpaces <- 3783); B2 §7.5 then B4 without 3774 (KhovanovHomology <- 3921;
slice-torus Milnor conjecture in GeometricTopology, consumed by EquivariantGlNLinkHomology and
CombinatorialHeegaardFloer).
Wave 2: C6 with s-cobordism, Kirby calculus and Chapman; C4 SoergelBimodules; BGG category O;
Brundan-Kleshchev; MotivesAndAlgebraicCycles §5.2 <- 3786.
Wave 3: C7 GeometricMotivicIntegration; C8 DG versus stable infinity-categories (new roadmap only);
KacMoodyPartII canonical bases of tensor products; B7 (Schur-Weyl, Brauer, BMW); C9 items.
Waiting on open PRs: B2 §7.8 (3771); B4 for 3774; B5 (3784); C8 rewrites of 3787 and 3788.
Found in B6: Castelnuovo-Zariski and Hodge-degree-one rationality are buried in NeronModels PartII §6.1
(the F_2 model list); split them into their own PartII section and retarget EllipticSurfaces §§1.5, 4.2,
HilbertModularSurfaces, K3Surfaces, LogCalabiYauPairs. Wait for PR 4629 (PartII layer split) to settle.
B6's PartII §6.1 half dropped: it would be a supplier cycle (EllipticSurfaces consumes PartII §6.1).
Found in B8 (7144): ALS.4.14 in CBirkbeck's draft PR 4856 (Kostant for split reductive groups) should become the
same corollary; CohomologyOfGroupSchemesAndCurrentAlgebras -> RationalHomotopyModels -> ALS.F.5 loop can switch to
TauCeti.LieModule.Cohomology; that README's Convention 10 still says relative cochains are missing at the pin.
Found in B4 (7156): only CombinatorialHeegaardFloer proved the Milnor conjecture on main. After merge: 3771's
IsSliceTorusBound and §9.3 and 3774 §7.5 should consume GeometricTopology §6.6; check 3784. Unowned: quasi-positive
knots, Lewark's slice-Bennequin (Rudolph sources unverified). After B2 (7143): KhovanovHomology §7.6 Euler count could
become a corollary of KnottedSurfaceMovies §2.3.
Found in B1 (7157): roadmap-level loop ArithmeticStatisticsPartII -> GenusOne -> Heights §3.17/3.18a -> ArithmeticStatisticsPartII §1.12 (no section cycle); 7157 and 4629 both edit ArithmeticStatisticsPartII §§1.6-1.7.
Found in C6 (7153, 7162, 7166): later consumers HomotopySpheres §§1.3-1.7, FourManifolds Wh gaps and §1.4, AlgebraicKTheory's Whitehead torsion sentence, PR 6675 (Reshetikhin-Turaev) §0.2, 3784 (Chapman for lens spaces). Bass-Heller-Swan might move to GeneralAlgebraicKTheory.
Found in BGG O (7170): 4041 §9.4 should consume it; later corollaries LocallyAnalyticRepresentationsOfLocalGroups §§4.1-4.5, SpringerResolutionAndCharacteristicCycles §11.3, HigherHidaAndColemanTheory §6.5; 7170 must take SoergelBimodules section numbers once that PR exists.
Found in C4 (7172): 7170 should cite SoergelBimodules §§1.2-1.4, §4.2, §4.5; 3771 and 3778 should consume 7172 later; a matrix-factorization (KR gl(N)) roadmap may be worth proposing.
Found in BK (7174): SymmetricGroupBlocks §2.2 could become a corollary of its blocks result; TemperleyLieb §5.1 could take graded cellular algebras from it; 4629 could list it as a KLRAlgebras consumer.
Found in C7 (7175): PR 6898 (DonaldsonThomasTheoryDictionary §10.2) should consume §§0.3, 4.1, 4.2, 4.4; JetSchemesAndArcSpaces §7.1 silently assumes Greenberg constructibility; no roadmap owns A'Campo's formula or the negativity lemma.
B7 (2026-12-18): no corollary possible on main. Classical Schur-Weyl is already a Tau Ceti theorem; no quantum Schur-Weyl at q=1 is owned (PR 6767 owns the q-Schur algebra over Z[q^±]). Follow-ups running: SchurWeyl §9.1 cites TauCeti.BrauerAlgebra; new BMWAlgebras roadmap (C9) with Hu's type C duality, symplectic half of SchurWeyl §9.3 as q=1 corollary.
Found in KMII (7176): 4041 Layer 10 can cover every symmetric type via KMII Layer 7 (Bao-Wang Thm 2.12(1)); QuantumGroupsAtRootsOfUnity 6.1-6.2 and part of 2.1 can become corollaries; integrality over Z outside finite type unowned.
Found in C9 Tannaka stacks (7182): ArcTopologyAndDescent's gap:algebraic-space-perf-tannaka can point to 7182 §4.4; AnalyticStacks §1.2 can cite §4.2; TannakianCategories §1.3 could become a corollary via Schappi 2015.
Found in geometric KLR (7184): 7174 §4.1 should cite §5.4 (steps 2-4 become corollaries of §§6.1-6.2); 4041 Layer 10 should cite §§8.2-8.4, 5.5; KacMoodyPartII's Scope line on the geometric construction is stale (after 7176).
C9 complexes of groups (2026-12-18): already owned by PR 7160 (CATZeroSpacesPartII, Layer 14, other author). Follow-up after 7160 merges: extension adding Gersten-Stallings triangles of groups (§14.9), and §§14.2-14.3 citing TauCeti/GroupTheory/GraphOfGroups. Bass-Serre stays in FreeGroupsAndLimitGroups (corollary would be a cycle).
Found in C9 odd Khovanov (7187): later consumers 3776 (arc algebras, pi=1), 3778 (Layers 1-2), 3774 (unified/pullback), 3771 (Layer 7); no diagrammatic signature formula is owned (blocks sigma-thinness, ORS Prop 1.8).
Found in B7 follow-ups (7178, 7188): after 7188 merges, SchurWeyl should cite BMW 4.1 (two-cup-cap) and 8.2 (symplectic half of §9.3); SchurWeyl harmonic tensors/shape spaces duplicate TauCeti.harmonicTensors and TauCeti.orthShapeSpace.
Found in C9 resultants (7190): later corollaries ArithmeticDynamics §§0.4, 0.9-0.15, SymmetricPolynomialsAndBinaryForms §5.4, AnalyticNumberTheoryPartII §5.4, ArithmeticStatisticsPartI §0.3, PartII §0.22, GenusOneCurvesAndJacobians, SchemeAndStackFoundations Jacobian certificate.
Found in C9 KLF (7192): later consumers PRs 6695, 6794, 6675; admissible levels (Creutzig-Huang-Yang) unowned, may deserve a roadmap.
Found in C9 Weil rigidity (7194): MappingClassGroupsAndCanonicalRepresentations §1.3 first item becomes a corollary; 3784 §3.3 should consume §1.4.
