/-
Unified Reidemeister I–III strictness, mirror involution, empty-foam/circle Hom scope,
Type I bent/symmetry catalog, and MM7 recut obstruction/repair assembly (C3 / K.4 / K.7).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.DiagramChecks
public import ExoticS4.Lib.Gl2.Tangle.MirrorTable
public import ExoticS4.Lib.Gl2.Tangle.Movie.EmptyHom
public import ExoticS4.Lib.Gl2.Tangle.Movie.HomScope
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM7
public import ExoticS4.Lib.Gl2.Tangle.Movie.ParallelChecks
public import ExoticS4.Lib.Gl2.Tangle.Movie.RecutCrossing
public import ExoticS4.Lib.Gl2.Tangle.Movie.RecutObstruction
public import ExoticS4.Lib.Gl2.Tangle.Movie.TransportedClipFragments
public import ExoticS4.Lib.Gl2.Tangle.Movie.TypeIBent
public import ExoticS4.Lib.Gl2.Tangle.Movie.TypeISymmetry
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.One
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Three
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Two
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.TwoReflect
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.TwoStrictness

/-!
# Unified Reidemeister I–III Strictness, Mirror Duality, Type I Catalog, and MM7 Recut Assembly

Pure-library assembly unifying four core pillars of the shaded `gl(2)` tangle/movie layer
(Bar-Natan §8.3, Figures 11–12; Paper F l.587–605, 1194–1283, 1302–1354; MWW Lemma 3.11;
C3 / K.4 / K.7):

1. **Unified Reidemeister I–III homotopy-equivalence & strictness package
   (`ReidemeisterStrictnessCatalog`)**:
   Assembles the explicit `Cx.HEquiv` equivalences for R1 (both curl signs), R2 (antiparallel and
   parallel alignments), and R3 (both uniform signs and all four mixed-sign braid triples), their
   endomorphism `GComplex.DeformationRetract`s (unreduced and reduced), non-chain-isomorphism
   strictness obstructions for R1/R2/two-crossing cubes over any nontrivial coefficient ring,
   antiparallel R2 crossing-exchange reflection invariance, opposite-saddle dot identity, and
   `DiagramChecks` cube-degree / Koszul-sign / Morse-generator matrix checks.
2. **Mirror-table duality & empty-foam / circle-Hom scope characterization
   (`MirrorAndHomScopePackage`)**:
   Combines `Diagram.exchange` involution, `Diagram.mirror` shift/base/table/resolution duality,
   `Diagram.mirrorMap_entry` / `Diagram.mirrorEquiv_entry` transposition, `emptyFoam` scalar
   normalization (`CrossinglessCertificateTarget` holds over `R`, with arbitrary-coordinate
   homotopy comparison), and the unconditional bare-circle obstruction (two orthogonal nontrivial
   delooping idempotents summing to `𝟙`, ruling out `CrossinglessCertificateTarget X.circleObject`
   for every exterior `X` over any nontrivial ring, including `(emptyFoam P).circleObject`).
3. **Complete Type I bent & symmetry-orbit movie catalog (`TypeIClipCatalog`)**:
   Unifies all 8 standard `TypeI.Case` clips (`MM1–MM4`) and all 4 bent `TypeIBent` clips into a
   single 12-case inductive catalog `TypeIClipCase`, extending `ComparisonData`, `SymmetryOrbit`
   transport, duality, framing/context invariance, time reversal (`ReversibleClip`), admissible
   `+1` coefficients, and integral `SimpleLocalHom` certificates uniformly to all 12 clips,
   alongside `ParallelChecks` placement and cancellation checks.
4. **MM7 raw `-1` phase requirement, unrecut syntax obstruction & crossing-subdivision recut
   repair (`MM7RecutRepairPackage`)**:
   Combines the raw MM7 `-1` evaluation and necessary phase theorem (together with exact `-1`
   phase repair, duality obstruction of the raw clip, and context/symmetry propagation of the
   repaired clip), the `RecutObstruction` `reglues`/R2-weight loop obstruction (extended to
   reversible-clip weight negation and showing `CubeRecut.absorbReglue` strictly changes `reglues`
   by a chain isomorphism), constructed crossing-subdivision recuts (`negativeSubdivide`,
   `positiveSubdivide`, functorial placement and round-trip identities), and multi-clip pasting of
   `TransportedClipFragments` signed-fragment / signed-shell `LeeSquare`s.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.Movie.ReidemeisterRecutTypeIAssembly

open CategoryTheory
open scoped Web Manifold ContDiff
open ExoticS4.Gl2.Tangle
open ExoticS4.Gl2.Tangle.Movie
open ExoticS4.Gl2.Tangle.MovieTool
open ExoticS4.Gl2.Tangle.MovieMove

/-! ### Section 1: Unified Reidemeister I–III Homotopy-Equivalence & Strictness Package -/

section ReidemeisterStrictness

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Generic degree-support obstruction: a complex containing a summand with nonzero identity
in a homological degree absent from `L` admits no degree-zero chain isomorphism to `L`. -/
theorem not_chainIso_of_missing_degree {A : Type*} [Category A] [Preadditive A]
    {K L : Cx A} (i : K.X.ι) (hi : 𝟙 (K.X.X i) ≠ 0)
    (h : ∀ j, L.deg j ≠ K.deg i) : ¬ Nonempty (K ≅ L) := by
  rintro ⟨e⟩
  have hzero (j : L.X.ι) : e.hom.f i j = 0 := by
    by_contra hn
    exact h j ((e.hom.deg i j hn).trans (add_zero _))
  have he := congrArg (fun f : K ⟶ K => f.f i i) e.hom_inv_id
  apply hi
  simpa only [Cx.comp_f, Cx.id_f, Mat_.comp_apply, Mat_.id_apply_self, hzero,
    Limits.zero_comp, Finset.sum_const_zero] using he.symm

/-- Every object of `FoamCat P k C` has nonzero identity morphism over a nontrivial ring,
detected on the constant-false admissible state. -/
theorem foam_id_ne_zero [Nontrivial R] {C : Type} (X : FoamCat P k C) :
    (𝟙 X : X ⟶ X) ≠ 0 := by
  intro h
  have he : (X.web.proj : Matrix _ _ R) (fun _ => false) (fun _ => false) = 0 :=
    congrArg (fun f : X ⟶ X => f.val (fun _ => false) (fun _ => false)) h
  rw [Web.proj_apply_self, Web.chi_pos (show X.web.Adm (fun _ => false) from fun _ _ => rfl)] at he
  exact one_ne_zero he

/-- No degree-zero chain isomorphism implements positive R1 on the unreduced curl cube:
its `false` vertex lies in homological degree `-1` while the strand target lies in degree `0`. -/
theorem posCurl_not_chainIso [Nontrivial R] :
    ¬ Nonempty (FoamCat.posCurl (P := P) (k := k) ≅
      Cx.single (FoamCat.curlStrand.shiftBy 1) 0) :=
  not_chainIso_of_missing_degree false (foam_id_ne_zero _) (fun _ => (by decide : (0 : ℤ) ≠ -1))

/-- No degree-zero chain isomorphism implements negative R1 on the unreduced curl cube:
its `true` vertex lies in homological degree `+1` while the strand target lies in degree `0`. -/
theorem negCurl_not_chainIso [Nontrivial R] :
    ¬ Nonempty (FoamCat.negCurl (P := P) (k := k) ≅
      Cx.single (FoamCat.curlStrand.shiftBy (-1)) 0) :=
  not_chainIso_of_missing_degree true (foam_id_ne_zero _) (fun _ => (by decide : (0 : ℤ) ≠ 1))

/-- No degree-zero chain isomorphism implements parallel R2 on the unreduced four-vertex cube:
its `(false, false)` vertex lies in homological degree `-1`. -/
theorem parallelBigon_not_chainIso [Nontrivial R] :
    ¬ Nonempty (FoamCat.bigon ((FoamCat.swapArcs (P := P) (k := k)).posCrossing Bool.false_ne_true)
      (FoamCat.swapArcs.negCrossing Bool.false_ne_true) ≅
      Cx.single FoamCat.swapArcs 0) :=
  not_chainIso_of_missing_degree (false, false) (foam_id_ne_zero _)
    (fun _ => (by decide : (0 : ℤ) ≠ -1))

/-- No degree-zero chain isomorphism collapses the `DiagramChecks.twoCrossings` cube to any
single degree-zero flat web complex over a nontrivial ring. -/
theorem twoCrossings_not_chainIso_single [Nontrivial R] (X : FoamCat P k (Bool ⊕ Bool)) :
    ¬ Nonempty ((Diagram.twoCrossings (P := P) (k := k)).complex ≅ Cx.single X 0) :=
  not_chainIso_of_missing_degree (false, false) (foam_id_ne_zero _)
    (fun _ => (by decide : (0 : ℤ) ≠ -1))

/-- Positive R1 induces an explicit deformation retraction on the bigraded endomorphism complex. -/
def posCurlHomRetract :
    let K := FoamCat.posCurl (P := P) (k := k)
    let L := Cx.single (FoamCat.curlStrand (P := P) (k := k) |>.shiftBy 1) 0
    GComplex.DeformationRetract (FoamCat.homComplex K K) (FoamCat.homComplex L L) :=
  FoamCat.homDeformationRetract FoamCat.reidemeisterOnePos FoamCat.reidemeisterOnePos
    (fun _ => rfl) (fun _ => rfl)

/-- Negative R1 induces an explicit deformation retraction on the bigraded endomorphism complex. -/
def negCurlHomRetract :
    let K := FoamCat.negCurl (P := P) (k := k)
    let L := Cx.single (FoamCat.curlStrand (P := P) (k := k) |>.shiftBy (-1)) 0
    GComplex.DeformationRetract (FoamCat.homComplex K K) (FoamCat.homComplex L L) :=
  FoamCat.homDeformationRetract FoamCat.reidemeisterOneNeg FoamCat.reidemeisterOneNeg
    (fun _ => rfl) (fun _ => rfl)

/-- Parallel R2 induces an explicit deformation retraction on the bigraded endomorphism complex. -/
def parallelHomRetract :
    let K := FoamCat.bigon
      ((FoamCat.swapArcs (P := P) (k := k)).posCrossing Bool.false_ne_true)
      (FoamCat.swapArcs.negCrossing Bool.false_ne_true)
    let L := Cx.single (FoamCat.swapArcs (P := P) (k := k)) 0
    GComplex.DeformationRetract (FoamCat.homComplex K K) (FoamCat.homComplex L L) :=
  FoamCat.homDeformationRetract FoamCat.parallelEquiv FoamCat.parallelEquiv
    (fun _ => rfl) (fun _ => rfl)

/-- Antiparallel R2 also retracts on the reduced bigraded endomorphism complex. -/
def antiparallelReducedHomRetract :
    let K := FoamCat.bigon (FoamCat.posCrossing₀ (P := P) (k := k)) FoamCat.negCrossing₀
    let L := Cx.single (FoamCat.swapArcs (P := P) (k := k)) 0
    GComplex.DeformationRetract (FoamCat.Reduced.homComplex K K)
      (FoamCat.Reduced.homComplex L L) :=
  FoamCat.Reduced.homDeformationRetract FoamCat.antiparallelEquiv FoamCat.antiparallelEquiv
    (fun _ => rfl) (fun _ => rfl)

/-- Parallel R2 also retracts on the reduced bigraded endomorphism complex. -/
def parallelReducedHomRetract :
    let K := FoamCat.bigon
      ((FoamCat.swapArcs (P := P) (k := k)).posCrossing Bool.false_ne_true)
      (FoamCat.swapArcs.negCrossing Bool.false_ne_true)
    let L := Cx.single (FoamCat.swapArcs (P := P) (k := k)) 0
    GComplex.DeformationRetract (FoamCat.Reduced.homComplex K K)
      (FoamCat.Reduced.homComplex L L) :=
  FoamCat.Reduced.homDeformationRetract FoamCat.parallelEquiv FoamCat.parallelEquiv
    (fun _ => rfl) (fun _ => rfl)

/-- Uniform index over all ten elementary Reidemeister I–III moves (2 R1, 2 R2, 2 uniform R3,
and 4 mixed-sign braid R3). -/
inductive ReidemeisterMoveKind
  /-- Positive framing curl removal (shift `+1` in `FoamCat`, `q⁻¹` in Paper F). -/
  | r1Pos
  /-- Negative framing curl removal (shift `-1` in `FoamCat`, `q` in Paper F). -/
  | r1Neg
  /-- Antiparallel Reidemeister II bigon removal. -/
  | r2Antiparallel
  /-- Parallel Reidemeister II bigon removal. -/
  | r2Parallel
  /-- Uniform-sign braid Reidemeister III (`true` positive, `false` negative). -/
  | r3Uniform (positive : Bool)
  /-- Mixed-sign braid Reidemeister III with outer sign `p` and middle sign `q`. -/
  | r3Mixed (p q : Bool)
  deriving DecidableEq, Fintype

/-- There are exactly 10 elementary Reidemeister I–III move kinds in the catalog. -/
theorem card_reidemeisterMoveKind : Fintype.card ReidemeisterMoveKind = 10 := by
  decide

namespace ReidemeisterMoveKind

/-- Boundary cut type of the Reidemeister move. -/
def boundary : ReidemeisterMoveKind → Type
  | .r1Pos | .r1Neg => Unit
  | .r2Antiparallel | .r2Parallel => Bool
  | .r3Uniform _ | .r3Mixed _ _ => Fin 3

/-- Source diagram of the Reidemeister move. -/
def source : (m : ReidemeisterMoveKind) → Diagram P k m.boundary
  | .r1Pos => ReidemeisterDiagram.positiveCurl
  | .r1Neg => ReidemeisterDiagram.negativeCurl
  | .r2Antiparallel => ReidemeisterDiagram.antiparallelBigon
  | .r2Parallel => ReidemeisterDiagram.parallelBigon
  | .r3Uniform pos => ReidemeisterThree.left pos
  | .r3Mixed p q => ReidemeisterDiagram.mixedR3Left p q

/-- Target diagram of the Reidemeister move. -/
def target : (m : ReidemeisterMoveKind) → Diagram P k m.boundary
  | .r1Pos => ReidemeisterDiagram.positiveStrand
  | .r1Neg => ReidemeisterDiagram.negativeStrand
  | .r2Antiparallel => ReidemeisterDiagram.r2Strands
  | .r2Parallel => ReidemeisterDiagram.r2Strands
  | .r3Uniform pos => ReidemeisterThree.right pos
  | .r3Mixed p q => ReidemeisterDiagram.mixedR3Right p q

/-- Explicit homotopy equivalence realizing each elementary Reidemeister I–III move. -/
def equiv : (m : ReidemeisterMoveKind) →
    Cx.HEquiv (m.source (P := P) (k := k)).complex (m.target (P := P) (k := k)).complex
  | .r1Pos => FoamCat.reidemeisterOnePos
  | .r1Neg => FoamCat.reidemeisterOneNeg
  | .r2Antiparallel => FoamCat.antiparallelEquiv
  | .r2Parallel => FoamCat.parallelEquiv
  | .r3Uniform pos => ReidemeisterThree.uniformEquiv pos
  | .r3Mixed p q => ReidemeisterThree.mixedEquiv p q

/-- Place any elementary Reidemeister I–III homotopy equivalence in an arbitrary exterior. -/
def inContext (m : ReidemeisterMoveKind) {D : Type} (H : DiagramContext P k m.boundary D) :
    Cx.HEquiv (H.plug m.source).complex (H.plug m.target).complex :=
  H.mapHEquiv m.equiv

/-- Mirror image of any elementary Reidemeister I–III homotopy equivalence. -/
def mirrorEquiv (m : ReidemeisterMoveKind) :
    Cx.HEquiv (m.source (P := P) (k := k)).mirror.complex
      (m.target (P := P) (k := k)).mirror.complex :=
  Diagram.mirrorEquiv m.equiv

/-- Every elementary Reidemeister I–III move has explicit forward/backward cancellation
homotopies in arbitrary exterior contexts and after common quantum shifts. -/
theorem roundTrip_inContext (m : ReidemeisterMoveKind) {D : Type}
    (H : DiagramContext P k m.boundary D) (n : ℤ) :
    Cx.Homotopic
        ((FoamCat.shiftCx n).map ((m.inContext H).hom ≫ (m.inContext H).inv))
        (𝟙 ((FoamCat.shiftCx n).obj (H.plug m.source).complex)) ∧
      Cx.Homotopic
        ((FoamCat.shiftCx n).map ((m.inContext H).inv ≫ (m.inContext H).hom))
        (𝟙 ((FoamCat.shiftCx n).obj (H.plug m.target).complex)) :=
  ⟨by simpa only [FoamCat.shiftCx, CategoryTheory.Functor.map_id] using
      (m.inContext H).hom_inv.map (FoamCat.shiftFunctor P k D n),
   by simpa only [FoamCat.shiftCx, CategoryTheory.Functor.map_id] using
      (m.inContext H).inv_hom.map (FoamCat.shiftFunctor P k D n)⟩

end ReidemeisterMoveKind

/-- Both surviving and circle entries of the explicit antiparallel R2 projection are strictly
fixed under simultaneous crossing-arc and strand exchange (MWW Lemma 3.11). -/
theorem antiparallel_projection_reflect_both (σ : Bool ⊕ Bool → Bool) (τ : Bool → Bool) :
    (FoamCat.RII.isoC (P := P) (k := k)).inv.val (σ ∘ Sum.swap) (τ ∘ not) =
        (FoamCat.RII.isoC (P := P) (k := k)).inv.val σ τ ∧
      (-(FoamCat.RII.beta ≫ FoamCat.RII.edgeB) ≫
          (FoamCat.RII.isoC (P := P) (k := k)).inv).val (σ ∘ Sum.swap) (τ ∘ not) =
        (-(FoamCat.RII.beta ≫ FoamCat.RII.edgeB) ≫
          (FoamCat.RII.isoC (P := P) (k := k)).inv).val σ τ :=
  ⟨FoamCat.RII.isoC_inv_reflect σ τ, FoamCat.RII.circleEntry_reflect σ τ⟩

/-- Unified Reidemeister I–III homotopy-equivalence, endomorphism-retraction, strictness,
reflection-invariance, and diagram-evaluator catalog (`One`, `Two`, `Three`, `TwoReflect`,
`TwoStrictness`, `DiagramChecks`). -/
structure ReidemeisterStrictnessCatalog (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Nontrivial R] where
  /-- Explicit homotopy equivalence for every elementary Reidemeister I–III move. -/
  moveEquiv : (m : ReidemeisterMoveKind) →
    Cx.HEquiv (m.source (P := P) (k := k)).complex (m.target (P := P) (k := k)).complex
  /-- Antiparallel R2 endomorphism deformation retraction. -/
  antiparallelRetract :
    GComplex.DeformationRetract
      (FoamCat.homComplex
        (FoamCat.bigon (FoamCat.posCrossing₀ (P := P) (k := k)) FoamCat.negCrossing₀)
        (FoamCat.bigon (FoamCat.posCrossing₀ (P := P) (k := k)) FoamCat.negCrossing₀))
      (FoamCat.homComplex (Cx.single (FoamCat.swapArcs (P := P) (k := k)) 0)
        (Cx.single (FoamCat.swapArcs (P := P) (k := k)) 0))
  /-- Parallel R2 endomorphism deformation retraction. -/
  parallelRetract :
    GComplex.DeformationRetract
      (FoamCat.homComplex
        (FoamCat.bigon ((FoamCat.swapArcs (P := P) (k := k)).posCrossing Bool.false_ne_true)
          (FoamCat.swapArcs.negCrossing Bool.false_ne_true))
        (FoamCat.bigon ((FoamCat.swapArcs (P := P) (k := k)).posCrossing Bool.false_ne_true)
          (FoamCat.swapArcs.negCrossing Bool.false_ne_true)))
      (FoamCat.homComplex (Cx.single (FoamCat.swapArcs (P := P) (k := k)) 0)
        (Cx.single (FoamCat.swapArcs (P := P) (k := k)) 0))
  /-- Positive R1 endomorphism deformation retraction. -/
  posCurlRetract :
    GComplex.DeformationRetract
      (FoamCat.homComplex (FoamCat.posCurl (P := P) (k := k)) (FoamCat.posCurl (P := P) (k := k)))
      (FoamCat.homComplex (Cx.single ((FoamCat.curlStrand (P := P) (k := k)).shiftBy 1) 0)
        (Cx.single ((FoamCat.curlStrand (P := P) (k := k)).shiftBy 1) 0))
  /-- Negative R1 endomorphism deformation retraction. -/
  negCurlRetract :
    GComplex.DeformationRetract
      (FoamCat.homComplex (FoamCat.negCurl (P := P) (k := k)) (FoamCat.negCurl (P := P) (k := k)))
      (FoamCat.homComplex (Cx.single ((FoamCat.curlStrand (P := P) (k := k)).shiftBy (-1)) 0)
        (Cx.single ((FoamCat.curlStrand (P := P) (k := k)).shiftBy (-1)) 0))
  /-- Antiparallel R2 cannot be a degree-zero chain isomorphism on the unreduced cube. -/
  antiparallelNotIso :
    ¬ Nonempty (FoamCat.bigon (FoamCat.posCrossing₀ (P := P) (k := k)) FoamCat.negCrossing₀ ≅
      Cx.single FoamCat.swapArcs 0)
  /-- Parallel R2 cannot be a degree-zero chain isomorphism on the unreduced cube. -/
  parallelNotIso :
    ¬ Nonempty (FoamCat.bigon
      ((FoamCat.swapArcs (P := P) (k := k)).posCrossing Bool.false_ne_true)
      (FoamCat.swapArcs.negCrossing Bool.false_ne_true) ≅
      Cx.single FoamCat.swapArcs 0)
  /-- Positive R1 cannot be a degree-zero chain isomorphism on the unreduced curl cube. -/
  posCurlNotIso :
    ¬ Nonempty (FoamCat.posCurl (P := P) (k := k) ≅ Cx.single (FoamCat.curlStrand.shiftBy 1) 0)
  /-- Negative R1 cannot be a degree-zero chain isomorphism on the unreduced curl cube. -/
  negCurlNotIso :
    ¬ Nonempty (FoamCat.negCurl (P := P) (k := k) ≅ Cx.single (FoamCat.curlStrand.shiftBy (-1)) 0)
  /-- Crossing-exchange reflection fixes both entries of the antiparallel R2 projection. -/
  antiparallelReflect : ∀ (σ : Bool ⊕ Bool → Bool) (τ : Bool → Bool),
    (FoamCat.RII.isoC (P := P) (k := k)).inv.val (σ ∘ Sum.swap) (τ ∘ not) =
        (FoamCat.RII.isoC (P := P) (k := k)).inv.val σ τ ∧
      (-(FoamCat.RII.beta ≫ FoamCat.RII.edgeB) ≫
          (FoamCat.RII.isoC (P := P) (k := k)).inv).val (σ ∘ Sum.swap) (τ ∘ not) =
        (-(FoamCat.RII.beta ≫ FoamCat.RII.edgeB) ≫
          (FoamCat.RII.isoC (P := P) (k := k)).inv).val σ τ
  /-- Opposite saddles compose to the sum of dots on the two shaded arcs. -/
  oppositeSaddles : ∀ {C E : Type} [Fintype E] [DecidableEq E] (W : Web C E) (a b : E),
    W.saddleMat P a b ⬝ (W.surgery a b).saddleMat P a b = W.dotMat P a + W.dotMat P b
  /-- The `twoCrossings` cube has degrees `(-1, 0, 0, 1)`, 4 vertices, and Koszul sign `-1`. -/
  twoCrossingsCheck :
    let K := (Diagram.twoCrossings (P := P) (k := k)).complex
    (K.deg (false, false), K.deg (false, true), K.deg (true, false), K.deg (true, true)) =
        (-1, 0, 0, 1) ∧
      Fintype.card K.X.ι = 4 ∧
      (K.deg (false, false)).negOnePow = -1
  /-- Birth, death, and saddle Morse chain maps retain exact generator matrices. -/
  morseEntries : ∀ {C : Type} (X : FoamCat P k C),
    (X.birthMap.f () ()).val = X.web.birthMat P ∧
      (X.deathMap.f () ()).val = X.web.deathMat P ∧
      ∀ {a b : X.E} (h : a ≠ b), ((X.saddleMap h).f () ()).val = X.web.saddleMat P a b

/-- Canonical inhabitant of `ReidemeisterStrictnessCatalog`. -/
def reidemeisterStrictnessCatalog [Nontrivial R] :
    ReidemeisterStrictnessCatalog P k where
  moveEquiv := ReidemeisterMoveKind.equiv
  antiparallelRetract := FoamCat.antiparallelHomRetract
  parallelRetract := parallelHomRetract
  posCurlRetract := posCurlHomRetract
  negCurlRetract := negCurlHomRetract
  antiparallelNotIso := FoamCat.antiparallel_not_chainIso
  parallelNotIso := parallelBigon_not_chainIso
  posCurlNotIso := posCurl_not_chainIso
  negCurlNotIso := negCurl_not_chainIso
  antiparallelReflect := antiparallel_projection_reflect_both
  oppositeSaddles := Web.saddleMat_mul_surgery_saddleMat P
  twoCrossingsCheck :=
    ⟨Diagram.twoCrossings_degrees, Diagram.twoCrossings_vertices,
      Diagram.twoCrossings_koszul_sign⟩
  morseEntries := fun X =>
    ⟨Diagram.birthMap_entry X, Diagram.deathMap_entry X, fun h => Diagram.saddleMap_entry X h⟩

end ReidemeisterStrictness

/-! ### Section 2: Mirror-Table Duality & Empty-Foam / Circle-Hom Scope Characterization -/

section MirrorAndHomScope

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}

/-- Exchanging the two arcs at every crossing is an involution on the smoothing arcs. -/
theorem diagram_exchange_involutive {C : Type} :
    (D : Diagram P k C) → (x : D.smoothing.E) → D.exchange (D.exchange x) = x
  | .flat _, _ => rfl
  | .positive _ a b _, x => Equiv.swap_apply_self a b x
  | .negative _ a b _, x => Equiv.swap_apply_self a b x
  | .tensor D E, x => by
    rcases x with x | x
    · exact congrArg Sum.inl (diagram_exchange_involutive D x)
    · exact congrArg Sum.inr (diagram_exchange_involutive E x)
  | .reglue _ D, x => diagram_exchange_involutive D x
  | .close _ D, x => diagram_exchange_involutive D x

/-- Mirroring shifts the base degree of every crossing so that `base + mirror.base = -1`. -/
theorem mirror_base_add_self {C : Type} (D : Diagram P k C) (c : D.Crossing) :
    D.mirror.base (D.mirrorCrossing c) + D.base c = -1 := by
  rw [D.mirror_base c]
  ring

/-- The smoothing shifts of a diagram and its mirror sum to minus the crossing count. -/
theorem mirror_shift_add_self {C : Type} (D : Diagram P k C) :
    D.mirror.smoothing.shift + D.smoothing.shift = -((Fintype.card D.Crossing : ℕ) : ℤ) := by
  rw [D.mirror_shift]
  ring

/-- The table code of `D.exchange` is involutive at every arc of a tabulated diagram. -/
theorem table_exchange_code_involutive {C : Type} {D : Diagram P k C} {d : TableData}
    (T : D.Table d) (x : D.smoothing.E) :
    d.exchange (d.exchange (T.arc.code x)) = T.arc.code x := by
  rw [← T.code_exchange, ← T.code_exchange, diagram_exchange_involutive]

variable [Invertible (2 : R)]

/-- The empty-foam coordinate of the identity endomorphism is `+1`. -/
theorem emptyCoordinate_id :
    emptyCoordinate P (𝟙 (emptyFoam P)) = 1 := by
  change (emptyFoam P).web.proj (fun e => nomatch e) (fun e => nomatch e) = 1
  simp [emptyFoam, Web.proj, Web.Adm, Web.chi]

/-- Two empty-foam endomorphisms with equal sole matrix coordinate are equal. -/
theorem emptyHom_ext {f g : emptyFoam P ⟶ emptyFoam P}
    (h : emptyCoordinate P f = emptyCoordinate P g) : f = g :=
  (emptyHomEquiv P).injective h

/-- The empty-foam coordinate is multiplicative under composition. -/
theorem emptyCoordinate_comp (f g : emptyFoam P ⟶ emptyFoam P) :
    emptyCoordinate P (f ≫ g) = emptyCoordinate P f * emptyCoordinate P g := by
  conv_lhs => rw [← empty_scalar P f, ← empty_scalar P g]
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, map_smul, map_smul,
    emptyCoordinate_id, smul_eq_mul, smul_eq_mul, mul_one]

/-- Generalized empty-program homotopy comparison: any two maps between complexes reduced to
`emptyFoam P` whose reduced coordinates coincide (at any scalar, not only `1`) are homotopic. -/
theorem compare_empty_programs_eq {K L : Cx (FoamCat P R Empty)} {n : ℤ}
    (r : Cx.ReductionToSingle (emptyFoam P) n K)
    (s : Cx.ReductionToSingle (emptyFoam P) n L) {φ ψ : K ⟶ L}
    (h : emptyCoordinate P ((r.equiv.inv ≫ φ ≫ s.equiv.hom).f () ()) =
      emptyCoordinate P ((r.equiv.inv ≫ ψ ≫ s.equiv.hom).f () ())) :
    Cx.Homotopic φ ψ := by
  have hred : r.equiv.inv ≫ φ ≫ s.equiv.hom = r.equiv.inv ≫ ψ ≫ s.equiv.hom :=
    Cx.single_entry_ext (emptyHom_ext h)
  have h1 : Cx.Homotopic (r.equiv.hom ≫ (r.equiv.inv ≫ φ ≫ s.equiv.hom) ≫ s.equiv.inv) φ := by
    have hL : Cx.Homotopic ((r.equiv.hom ≫ r.equiv.inv) ≫ φ) (𝟙 K ≫ φ) :=
      r.equiv.hom_inv.comp_left φ
    have hR : Cx.Homotopic (φ ≫ (s.equiv.hom ≫ s.equiv.inv)) (φ ≫ 𝟙 L) :=
      s.equiv.hom_inv.comp_right φ
    rw [Category.id_comp] at hL
    rw [Category.comp_id] at hR
    have hstep : Cx.Homotopic (r.equiv.hom ≫ (r.equiv.inv ≫ φ ≫ s.equiv.hom) ≫ s.equiv.inv)
        (φ ≫ s.equiv.hom ≫ s.equiv.inv) := by
      simpa only [Category.assoc] using hL.comp_left (s.equiv.hom ≫ s.equiv.inv)
    exact hstep.trans hR
  have h2 : Cx.Homotopic (r.equiv.hom ≫ (r.equiv.inv ≫ ψ ≫ s.equiv.hom) ≫ s.equiv.inv) ψ := by
    have hL : Cx.Homotopic ((r.equiv.hom ≫ r.equiv.inv) ≫ ψ) (𝟙 K ≫ ψ) :=
      r.equiv.hom_inv.comp_left ψ
    have hR : Cx.Homotopic (ψ ≫ (s.equiv.hom ≫ s.equiv.inv)) (ψ ≫ 𝟙 L) :=
      s.equiv.hom_inv.comp_right ψ
    rw [Category.id_comp] at hL
    rw [Category.comp_id] at hR
    have hstep : Cx.Homotopic (r.equiv.hom ≫ (r.equiv.inv ≫ ψ ≫ s.equiv.hom) ≫ s.equiv.inv)
        (ψ ≫ s.equiv.hom ≫ s.equiv.inv) := by
      simpa only [Category.assoc] using hL.comp_left (s.equiv.hom ≫ s.equiv.inv)
    exact hstep.trans hR
  rw [hred] at h1
  exact h1.symm.trans h2

/-- Over `R`, `emptyFoam P` satisfies `CrossinglessCertificateTarget`, witnessed by
`emptySimple`. -/
theorem emptyFoam_crossinglessCertificate :
    FoamCat.CrossinglessCertificateTarget (emptyFoam P) :=
  ⟨emptySimple P 0, Cx.single_entry_ext (emptyHom_ext (by
    simp only [emptySimple, Cx.singleSimpleLocalHom, Cx.singleMap, Cx.id_f, Cx.single,
      Mat_.id_apply_self, emptyCoordinate_id]
    exact (emptyHomEquiv P).apply_symm_apply 1))⟩

section CircleProjectors

variable [CommRing k] [Algebra k R] {C : Type}

/-- The complementary degree-zero delooping projector onto the upper-shift summand of a circle. -/
def upperCircleProjector (X : FoamCat P k C) : X.circleObject ⟶ X.circleObject :=
  X.circleDotCap ≫ X.circleCup

/-- The upper and lower delooping projectors sum to the identity on `X.circleObject`. -/
theorem upper_add_lowerCircleProjector (X : FoamCat P k C) :
    upperCircleProjector X + FoamCat.lowerCircleProjector X = 𝟙 X.circleObject :=
  FoamCat.circle_resolution X

/-- The upper circle projector is idempotent. -/
theorem upperCircleProjector_idempotent (X : FoamCat P k C) :
    upperCircleProjector X ≫ upperCircleProjector X = upperCircleProjector X := by
  simpa only [upperCircleProjector, Category.assoc, Category.id_comp] using
    congrArg (fun f => X.circleDotCap ≫ f ≫ X.circleCup) (FoamCat.circleCup_dotCap X)

/-- The upper and lower circle projectors are mutually orthogonal. -/
theorem upper_lowerCircleProjector_orthogonal (X : FoamCat P k C) :
    upperCircleProjector X ≫ FoamCat.lowerCircleProjector X = 0 ∧
      FoamCat.lowerCircleProjector X ≫ upperCircleProjector X = 0 :=
  ⟨by rw [upperCircleProjector, FoamCat.lowerCircleProjector, Category.assoc,
      ← Category.assoc X.circleCup, FoamCat.circleCup_cap, Limits.zero_comp, Limits.comp_zero],
   by rw [upperCircleProjector, FoamCat.lowerCircleProjector, Category.assoc,
      ← Category.assoc X.circleDotCup, FoamCat.circleDotCup_dotCap, Limits.zero_comp,
      Limits.comp_zero]⟩

/-- The upper circle projector is also never a scalar multiple of the identity over a nontrivial
ring whenever `X` has an admissible state. -/
theorem upperCircleProjector_ne_smul [Nontrivial R] (X : FoamCat P k C)
    (σ : X.E → Bool) (hσ : X.web.Adm σ) (c : k) :
    upperCircleProjector X ≠ c • 𝟙 X.circleObject := by
  intro h
  apply FoamCat.lowerCircleProjector_ne_smul X σ hσ (1 - c)
  have hsum := upper_add_lowerCircleProjector X
  rw [h] at hsum
  rw [sub_smul, one_smul]
  exact eq_sub_of_add_eq' hsum

/-- Sharp scope contrast at the empty web: `emptyFoam P` satisfies `CrossinglessCertificateTarget`,
whereas adjoining a single bare circle `(emptyFoam P).circleObject` unconditionally violates it. -/
theorem emptyFoam_vs_circle_scope [Nontrivial R] :
    FoamCat.CrossinglessCertificateTarget (emptyFoam P) ∧
      ¬ FoamCat.CrossinglessCertificateTarget (emptyFoam P).circleObject :=
  ⟨emptyFoam_crossinglessCertificate, FoamCat.circle_no_identityCertificate_constant (emptyFoam P)⟩

end CircleProjectors

/-- Unified mirror-table duality and empty-foam / circle-Hom scope package (`MirrorTable`,
`EmptyHom`, `HomScope`). -/
structure MirrorAndHomScopePackage (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Nontrivial R] where
  /-- Arc exchange at crossings is involutive on every diagram. -/
  exchangeInvolutive : ∀ {C : Type} (D : Diagram P k C) (x : D.smoothing.E),
    D.exchange (D.exchange x) = x
  /-- Mirroring flips crossing base degrees around `-1` and sums smoothing shifts to
  `-|Crossing|`. -/
  mirrorDegreeDuality : ∀ {C : Type} (D : Diagram P k C),
    (∀ c : D.Crossing, D.mirror.base (D.mirrorCrossing c) + D.base c = -1) ∧
      D.mirror.smoothing.shift + D.smoothing.shift = -((Fintype.card D.Crossing : ℕ) : ℤ)
  /-- Mirroring transposes every state matrix entry of chain maps and equivalences. -/
  mirrorEntryTranspose : ∀ {C : Type} {D E : Diagram P k C} (φ : E.complex ⟶ D.complex)
      {i : D.complex.X.ι} {σ : D.smoothing.E → Bool}, D.IsState i σ →
      ∀ (j : E.complex.X.ι) (τ : E.smoothing.E → Bool),
        Diagram.entry (Diagram.mirrorMap φ).f (D.mirrorVertex i) (σ ∘ D.mirrorArc.symm)
          (E.mirrorVertex j) (τ ∘ E.mirrorArc.symm) = Diagram.entry φ.f j τ i σ
  /-- Mirror table resolutions flip all crossing bits and transport colours along `mirrorArc`. -/
  mirrorTableResolution : ∀ {C : Type} {D : Diagram P k C} {d : TableData}
      (T : D.Table d) {A B : ℕ},
      (∀ c < d.fst.length, B.testBit c = !A.testBit c) →
      T.mirror.resolution B = D.mirrorVertex (T.resolution A)
  /-- Over `R`, `emptyFoam P` has linear equivalence to `R` and satisfies
  `CrossinglessCertificateTarget`. -/
  emptyHomEquiv : (emptyFoam P ⟶ emptyFoam P) ≃ₗ[R] R
  /-- `emptyFoam P` satisfies `CrossinglessCertificateTarget` over `R`. -/
  emptyCertificate : FoamCat.CrossinglessCertificateTarget (emptyFoam P)
  /-- Any two maps between complexes reduced to `emptyFoam P` with matching coordinate are
  homotopic. -/
  emptyCompareEq : ∀ {K L : Cx (FoamCat P R Empty)} {n : ℤ}
      (r : Cx.ReductionToSingle (emptyFoam P) n K)
      (s : Cx.ReductionToSingle (emptyFoam P) n L) {φ ψ : K ⟶ L},
      emptyCoordinate P ((r.equiv.inv ≫ φ ≫ s.equiv.hom).f () ()) =
        emptyCoordinate P ((r.equiv.inv ≫ ψ ≫ s.equiv.hom).f () ()) →
      Cx.Homotopic φ ψ
  /-- Every bare-circle extension decomposes into two orthogonal non-scalar idempotents and
  fails `CrossinglessCertificateTarget`. -/
  circleObstruction : ∀ {C : Type} (X : FoamCat P k C),
    upperCircleProjector X + FoamCat.lowerCircleProjector X = 𝟙 X.circleObject ∧
      (upperCircleProjector X ≫ FoamCat.lowerCircleProjector X = 0 ∧
        FoamCat.lowerCircleProjector X ≫ upperCircleProjector X = 0) ∧
      ¬ FoamCat.CrossinglessCertificateTarget X.circleObject

/-- Canonical inhabitant of `MirrorAndHomScopePackage`. -/
def mirrorAndHomScopePackage [CommRing k] [Algebra k R] [Nontrivial R] :
    MirrorAndHomScopePackage P k where
  exchangeInvolutive := fun D x => diagram_exchange_involutive D x
  mirrorDegreeDuality := fun D => ⟨mirror_base_add_self D, mirror_shift_add_self D⟩
  mirrorEntryTranspose := fun {_ _ _} φ {_ _} hσ j τ => Diagram.mirrorMap_entry φ hσ j τ
  mirrorTableResolution := fun {_ _ _} T {_ _} h => T.mirror_resolution h
  emptyHomEquiv := MovieTool.emptyHomEquiv P
  emptyCertificate := emptyFoam_crossinglessCertificate
  emptyCompareEq := fun {_ _ _} r s {_ _} h => compare_empty_programs_eq r s h
  circleObstruction := fun X =>
    ⟨upper_add_lowerCircleProjector X, upper_lowerCircleProjector_orthogonal X,
      FoamCat.circle_no_identityCertificate_constant X⟩

end MirrorAndHomScope

/-! ### Section 3: Complete Type I Bent & Symmetry-Orbit Movie Catalog -/

section TypeICatalog

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Unified index covering all 12 proved Type I movie clips: the 8 standard `MM1–MM4` clips
(`TypeI.Case`) and the 4 retained-cut bent R2 clips (`TypeIBent`). -/
inductive TypeIClipCase
  /-- One of the 8 standard `MM1–MM4` Type I clips. -/
  | standard (c : TypeI.Case)
  /-- One of the 4 bent R2 Type I clips (alignment `parallel`, retained cut `b`). -/
  | bent (parallel b : Bool)
  deriving DecidableEq, Fintype

/-- The unified Type I catalog contains exactly 12 clips (8 standard + 4 bent). -/
theorem card_typeIClipCase : Fintype.card TypeIClipCase = 12 := by
  decide

namespace TypeIClipCase

/-- Boundary cut type of each Type I clip. -/
def boundary : TypeIClipCase → Type
  | .standard c => c.boundary
  | .bent _ _ => Unit

/-- Exact starting and ending diagram of each Type I clip. -/
def endpoint : (c : TypeIClipCase) → Diagram P k c.boundary
  | .standard c => TypeI.endpoint c
  | .bent parallel b => Bent.bigon parallel b

/-- Actual two-event moving clip for each Type I case. -/
def moving : (c : TypeIClipCase) →
    Movie (ReidemeisterEvent (P := P) (k := k)) (c.endpoint) (c.endpoint)
  | .standard c => TypeI.moving c
  | .bent parallel b => TypeIBent.moving parallel b

/-- Stationary comparison clip on the same exact endpoint. -/
def stationary (c : TypeIClipCase) :
    Movie (ReidemeisterEvent (P := P) (k := k)) (c.endpoint) (c.endpoint) :=
  .identity c.endpoint

/-- Every one of the 12 Type I clips is homotopic to its stationary movie with scalar `+1`. -/
theorem comparison : (c : TypeIClipCase) →
    Cx.Homotopic ((c.moving (P := P) (k := k)).map ReidemeisterEvent.map)
      ((c.stationary (P := P) (k := k)).map ReidemeisterEvent.map)
  | .standard c => TypeI.comparison c
  | .bent parallel b => TypeIBent.comparison parallel b

/-- Uniform `ComparisonData` packaging for all 12 Type I clips. -/
def comparisonData (c : TypeIClipCase) : ComparisonData (P := P) (k := k) :=
  .ofMaps ((c.moving (P := P) (k := k)).map ReidemeisterEvent.map)
    ((c.stationary (P := P) (k := k)).map ReidemeisterEvent.map)

/-- Scalar `+1` comparison propagates across the full algebraic `SymmetryOrbit` for all 12 clips
(extending `TypeI.orbit_comparison` uniformly to all 4 bent clips). -/
theorem orbit_comparison (c : TypeIClipCase) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (c.comparisonData) d) : d.Holds :=
  o.holds c.comparison

/-- Dualizing any of the 12 Type I clips preserves its comparison with positive identity. -/
theorem dual_comparison (c : TypeIClipCase) :
    Cx.Homotopic
      (FoamCat.dualChain ((c.moving (P := P) (k := k)).map ReidemeisterEvent.map))
      (𝟙 (FoamCat.dualCx c.endpoint.complex)) := by
  simpa only [stationary, Movie.map, FoamCat.dualChain, FoamCat.dualCx, Cx.dualHom_id] using
    FoamCat.dualChain_homotopic (c.comparison (P := P) (k := k))

/-- All 12 Type I comparisons survive arbitrary presented exterior placement and common quantum
shifts. -/
theorem framed_inContext (c : TypeIClipCase) {D : Type}
    (H : DiagramContext P k c.boundary D) (n : ℤ) :
    Cx.Homotopic
      ((FoamCat.shiftCx n).map ((Movie.inContext H c.moving).map ReidemeisterEvent.map))
      ((FoamCat.shiftCx n).map ((Movie.inContext H c.stationary).map ReidemeisterEvent.map)) :=
  (H.map_homotopic c.comparison).map (FoamCat.shiftFunctor P k D n)

/-- Duality, common framing offset, and arbitrary exterior placement compose with scalar `+1`
for all 12 Type I clips. -/
theorem framed_placed_dual_comparison (c : TypeIClipCase) {D : Type}
    (H : DiagramContext P k c.boundary D) (n : ℤ) :
    Cx.Homotopic
      (FoamCat.dualChain ((FoamCat.shiftCx n).map
        ((Movie.inContext H c.moving).map ReidemeisterEvent.map)))
      (FoamCat.dualChain ((FoamCat.shiftCx n).map
        ((Movie.inContext H c.stationary).map ReidemeisterEvent.map))) :=
  FoamCat.dualChain_homotopic (c.framed_inContext H n)

/-- Crossingless reduced foam object for each of the 12 Type I clips. -/
def reducedObject : (c : TypeIClipCase) → FoamCat P k c.boundary
  | .standard c => TypeI.reducedObject c
  | .bent _ _ => FoamCat.curlStrand

/-- Explicit endpoint cancellation equivalence for each of the 12 Type I clips. -/
def cancellation : (c : TypeIClipCase) →
    Cx.HEquiv (c.endpoint (P := P) (k := k)).complex (Cx.single c.reducedObject 0)
  | .standard c => TypeI.cancellation c
  | .bent parallel b => Bent.toCommonStrand parallel b

/-- Local Hom reduction for each of the 12 Type I clips. -/
def reduction (c : TypeIClipCase) : Cx.LocalHomReduction
    (c.endpoint (P := P) (k := k)).complex c.endpoint.complex
    (Cx.single c.reducedObject 0) (Cx.single c.reducedObject 0) :=
  .ofHEquivs c.cancellation c.cancellation

/-- Every admissible state of the reduced clip detects coefficient `+1` for all 12 clips. -/
theorem moving_coefficient : (c : TypeIClipCase) →
    (σ : (c.reducedObject (P := P) (k := k)).E → Bool) →
    (c.reducedObject (P := P) (k := k)).web.Adm σ →
    FoamCat.singleCoefficient c.reducedObject σ
      (c.reduction.bend (c.moving.map ReidemeisterEvent.map)) = 1
  | .standard c, σ, hσ => TypeI.moving_coefficient c σ hσ
  | .bent parallel b, σ, hσ => TypeIBent.moving_coefficient parallel b σ hσ

/-- Coefficient `+1` survives every common quantum framing offset for all 12 clips. -/
theorem framed_coefficient : (c : TypeIClipCase) → (n : ℤ) →
    (σ : (c.reducedObject (P := P) (k := k)).E → Bool) →
    (c.reducedObject (P := P) (k := k)).web.Adm σ →
    FoamCat.singleCoefficient (FoamCat.shiftObj c.reducedObject n) σ
      (FoamCat.shiftSingle n (c.reduction.bend (c.moving.map ReidemeisterEvent.map))) = 1
  | .standard c, n, σ, hσ => TypeI.framed_coefficient c n σ hσ
  | .bent parallel b, n, σ, hσ => TypeIBent.framed_coefficient parallel b n σ hσ

/-- Every admissible reduced state still detects `+1` after duality (and any framing offset)
for all 12 Type I clips. -/
theorem framed_dual_reduced_coefficient (c : TypeIClipCase) (n : ℤ)
    (σ : (c.reducedObject (P := P) (k := k)).E → Bool)
    (hσ : (c.reducedObject (P := P) (k := k)).web.Adm σ) :
    FoamCat.movieCoefficient
      (K := FoamCat.dualCx (Cx.single (FoamCat.shiftObj c.reducedObject n) 0))
      (L := FoamCat.dualCx (Cx.single (FoamCat.shiftObj c.reducedObject n) 0)) () () σ σ
      (FoamCat.dualChain (FoamCat.shiftSingle n
        (c.reduction.bend (c.moving.map ReidemeisterEvent.map)))) = 1 :=
  c.framed_coefficient n σ hσ

/-- Every one of the 12 Type I clips lies in the invertible `ReversibleClip` fragment. -/
def reversible : (c : TypeIClipCase) →
    ReversibleClip (c.endpoint (P := P) (k := k)) c.endpoint
  | .standard c => TypeI.reversible c
  | .bent false b => .inContext (Bent.exterior b) (TypeI.reversible .mm4Antiparallel)
  | .bent true b => .inContext (Bent.exterior b) (TypeI.reversible .mm4Parallel)

/-- Each `ReversibleClip` evaluates to the exact moving clip of the catalog. -/
theorem reversible_toMovie : (c : TypeIClipCase) →
    (c.reversible (P := P) (k := k)).toMovie = c.moving
  | .standard c => TypeI.reversible_toMovie c
  | .bent false _ => rfl
  | .bent true _ => rfl

/-- All 12 Type I clips are syntactically fixed under time reversal. -/
theorem reverse_reversible : (c : TypeIClipCase) →
    (c.reversible (P := P) (k := k)).reverse = c.reversible
  | .standard c => TypeI.reverse_reversible c
  | .bent false _ => rfl
  | .bent true _ => rfl

/-- Time reversal preserves the scalar `+1` comparison for all 12 Type I clips. -/
theorem reversed_comparison (c : TypeIClipCase) :
    Cx.Homotopic ((c.reversible (P := P) (k := k)).reverse.toMovie.map ReidemeisterEvent.map)
      (c.stationary.map ReidemeisterEvent.map) := by
  simpa only [reverse_reversible, reversible_toMovie] using c.comparison (P := P) (k := k)

/-- Reduced endomorphisms of all 12 Type I clips are spanned by the identity in the generated
foam lattice (Bar-Natan Lemma 8.6). -/
theorem reduced_scalar : (c : TypeIClipCase) →
    (f : c.reducedObject (P := P) (k := k) ⟶ c.reducedObject) →
      ∃ a : k, f = a • 𝟙 c.reducedObject
  | .standard c => TypeI.reduced_scalar c
  | .bent _ _ => fun f => FoamCat.curlStrand_scalar (P := P) (k := k) 0 f

/-- Integral rank-one `SimpleLocalHom` certificate for all 12 Type I clips over `ℤ`. -/
def integralSimple [CharZero R] (c : TypeIClipCase) :
    Cx.SimpleLocalHom (k := ℤ)
      (Cx.single (c.reducedObject (P := P) (k := ℤ)) 0)
      (Cx.single (c.reducedObject (P := P) (k := ℤ)) 0) :=
  FoamCat.identitySimple _ (c.reduced_scalar) Int.cast_injective 0

/-- Both moving and stationary reduced clips have integral coordinate `+1` for all 12 clips. -/
theorem integral_coefficients [CharZero R] (c : TypeIClipCase) :
    (c.integralSimple (P := P)).coefficient
        (c.reduction.bend (c.moving.map ReidemeisterEvent.map)) = 1 ∧
      (c.integralSimple (P := P)).coefficient
        (c.reduction.bend (c.stationary.map ReidemeisterEvent.map)) = 1 :=
  ⟨(FoamCat.identityHomEquiv_eq_one_iff _ c.reduced_scalar Int.cast_injective _
      (fun _ => false) (fun _ _ => rfl)).mpr (c.moving_coefficient _ (fun _ _ => rfl)),
   (FoamCat.identityHomEquiv_eq_one_iff _ c.reduced_scalar Int.cast_injective _
      (fun _ => false) (fun _ _ => rfl)).mpr
      (FoamCat.reduced_identity_coefficient _ _ (fun _ _ => rfl) c.cancellation)⟩

end TypeIClipCase

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The `ParallelChecks.parallelBigon` diagram agrees definitionally with
`ReidemeisterDiagram.parallelBigon`. -/
theorem parallelBigon_eq_reidemeister :
    MovieTool.parallelBigon (P := P) (k := k) = ReidemeisterDiagram.parallelBigon := rfl

/-- Complete Type I bent, symmetry-orbit, time-reversal, and parallel-check catalog
(`TypeIBent`, `TypeISymmetry`, `ParallelChecks`, `TypeICertificates`). -/
structure TypeIClipCatalog (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] where
  /-- Explicit endpoint cancellation equivalence for all 12 Type I clips. -/
  clipCancellation : (c : TypeIClipCase) →
    Cx.HEquiv (c.endpoint (P := P) (k := k)).complex (Cx.single c.reducedObject 0)
  /-- Scalar `+1` comparison across the full algebraic `SymmetryOrbit` for all 12 clips. -/
  orbitHolds : ∀ (c : TypeIClipCase) {d : ComparisonData (P := P) (k := k)},
    SymmetryOrbit c.comparisonData d → d.Holds
  /-- Dualized, framed, and placed comparisons hold with scalar `+1` for all 12 clips. -/
  framedPlacedDual : ∀ (c : TypeIClipCase) {D : Type} (H : DiagramContext P k c.boundary D) (n : ℤ),
    Cx.Homotopic
      (FoamCat.dualChain ((FoamCat.shiftCx n).map
        ((Movie.inContext H c.moving).map ReidemeisterEvent.map)))
      (FoamCat.dualChain ((FoamCat.shiftCx n).map
        ((Movie.inContext H c.stationary).map ReidemeisterEvent.map)))
  /-- All 12 clips are syntactically fixed under `ReversibleClip.reverse` and retain scalar `+1`. -/
  reversibleFixed : ∀ (c : TypeIClipCase),
    (c.reversible (P := P) (k := k)).reverse = c.reversible ∧
      Cx.Homotopic ((c.reversible (P := P) (k := k)).reverse.toMovie.map ReidemeisterEvent.map)
        (c.stationary.map ReidemeisterEvent.map)
  /-- Every admissible reduced state tests to `+1` after any framing offset and duality. -/
  framedDualCoeff : ∀ (c : TypeIClipCase) (n : ℤ)
      (σ : (c.reducedObject (P := P) (k := k)).E → Bool),
      (c.reducedObject (P := P) (k := k)).web.Adm σ →
      FoamCat.movieCoefficient
        (K := FoamCat.dualCx (Cx.single (FoamCat.shiftObj c.reducedObject n) 0))
        (L := FoamCat.dualCx (Cx.single (FoamCat.shiftObj c.reducedObject n) 0)) () () σ σ
        (FoamCat.dualChain (FoamCat.shiftSingle n
          (c.reduction.bend (c.moving.map ReidemeisterEvent.map)))) = 1
  /-- Bent parallel R2 cancellation holds in every bent exterior with matching coefficient `+1`. -/
  parallelChecks :
    (∀ {C E : Type} (X : FoamCat P k E) (θ : Equiv.Perm (Bool ⊕ E)) (f : C ↪ Bool ⊕ E),
      Cx.Homotopic
        ((placedParallel (DiagramContext.bent X θ f)).inv ≫
          (placedParallel (DiagramContext.bent X θ f)).hom)
        (𝟙 ((DiagramContext.bent X θ f).plug ReidemeisterDiagram.r2Strands).complex)) ∧
    (∀ s : Bool,
      FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s)
        ((FoamCat.RII.parallelEquiv (P := P) (k := k)).inv ≫
          (FoamCat.RII.parallelEquiv (P := P) (k := k)).hom) = 1)

/-- Canonical inhabitant of `TypeIClipCatalog`. -/
def typeIClipCatalog : TypeIClipCatalog P k where
  clipCancellation := TypeIClipCase.cancellation
  orbitHolds := fun c {_} o => c.orbit_comparison o
  framedPlacedDual := fun c {_} H n => c.framed_placed_dual_comparison H n
  reversibleFixed := fun c => ⟨c.reverse_reversible, c.reversed_comparison⟩
  framedDualCoeff := fun c n σ hσ => c.framed_dual_reduced_coefficient n σ hσ
  parallelChecks :=
    ⟨fun X θ f => bent_parallel_cancel X θ f, parallelCancellation_coefficient⟩

/-- Integral certificate bundle discharging `MM1–MM4` `CertificateTarget`s and giving `+1`
integral Hom coordinates on all 12 Type I clips in characteristic zero. -/
theorem typeI_integral_certificates [CharZero R] :
    MM1.CertificateTarget (P := P) (k := ℤ) ∧
      MM2.CertificateTarget (P := P) (k := ℤ) ∧
      MM3.CertificateTarget (P := P) (k := ℤ) ∧
      MM4.CertificateTarget (P := P) (k := ℤ) ∧
      ∀ c : TypeIClipCase,
        (c.integralSimple (P := P)).coefficient
            (c.reduction.bend (c.moving.map ReidemeisterEvent.map)) = 1 ∧
          (c.integralSimple (P := P)).coefficient
            (c.reduction.bend (c.stationary.map ReidemeisterEvent.map)) = 1 :=
  ⟨TypeI.mm1_integral_certificate, TypeI.mm2_integral_certificate,
    TypeI.mm3_integral_certificate, TypeI.mm4_integral_certificate,
    fun c => c.integral_coefficients⟩

end TypeICatalog

/-! ### Section 4: MM7 Raw `-1` Phase Requirement, Unrecut Obstruction & Recut Repair -/

section MM7AndRecut

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Applying the required `-1` normalization phase repairs the raw MM7 clip to exact identity
on `ReidemeisterDiagram.positiveStrand.complex`. -/
theorem mm7_negated_eq_identity :
    Cx.smulMap (-1 : k) (MM7.moving (P := P) (k := k)) =
      𝟙 ReidemeisterDiagram.positiveStrand.complex := by
  rw [MM7.moving_eq_minus_identity]
  refine Cx.hom_ext (Mat_.hom_ext _ _ fun i j => ?_)
  simp only [Cx.smulMap, neg_one_smul, neg_neg]

/-- The `-1`-phased MM7 clip is homotopic to identity, and hence survives every exterior placement,
common quantum shift, and algebraic `SymmetryOrbit`. -/
def mm7RepairedComparison : ComparisonData (P := P) (k := k) :=
  .ofMaps (Cx.smulMap (-1 : k) (MM7.moving (P := P) (k := k)))
    (𝟙 ReidemeisterDiagram.positiveStrand.complex)

/-- The repaired MM7 comparison holds with scalar `+1`. -/
theorem mm7RepairedComparison_holds :
    (mm7RepairedComparison (P := P) (k := k)).Holds :=
  .of_eq mm7_negated_eq_identity

/-- Any algebraic `SymmetryOrbit` member of the `-1`-repaired MM7 clip holds with scalar `+1`. -/
theorem mm7Repaired_orbit_holds {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm7RepairedComparison (P := P) (k := k)) d) : d.Holds :=
  o.holds mm7RepairedComparison_holds

/-- In any exterior context and after any common quantum shift, the `-1`-repaired MM7 clip is
strictly the identity chain map. -/
theorem mm7_negated_inContext {D : Type} (H : DiagramContext P k Unit D) (n : ℤ) :
    (FoamCat.shiftCx n).map
        (H.map (Cx.smulMap (-1 : k) (MM7.moving (P := P) (k := k)))) =
      𝟙 ((FoamCat.shiftCx n).obj (H.plug ReidemeisterDiagram.positiveStrand).complex) := by
  rw [mm7_negated_eq_identity, H.map_id, CategoryTheory.Functor.map_id]

/-- Necessity of the `-1` phase at the homotopy level: any scalar `c : k` making
`Cx.smulMap c MM7.moving` homotopic to the stationary identity must satisfy
`algebraMap k R c = -1`. -/
theorem mm7_phased_homotopic_requires_neg_one (c : k)
    (h : Cx.Homotopic (Cx.smulMap c (MM7.moving (P := P) (k := k)))
      (𝟙 ReidemeisterDiagram.positiveStrand.complex)) :
    algebraMap k R c = -1 := by
  have heq := Cx.single_homotopic_eq h
  apply MM7.required_phase (P := P) (k := k) c false
  rw [heq]
  exact FoamCat.movieCoefficient_identity
    ((FoamCat.curlStrand (P := P) (k := k)).shiftBy 1) 0 (fun _ => false)
    ((FoamCat.curlStrand_adm (P := P) (k := k) (fun _ => false)).mpr rfl)

/-- Dualizing the unphased raw MM7 clip does not remove its `-1` obstruction: the dualized raw
clip still equals `Cx.smulMap (-1 : k) (𝟙 _)` and is not homotopic to identity. -/
theorem mm7_raw_dual_not_homotopic_identity [Nontrivial R] :
    FoamCat.dualChain (MM7.moving (P := P) (k := k)) =
        Cx.smulMap (-1 : k)
          (𝟙 (FoamCat.dualCx ReidemeisterDiagram.positiveStrand.complex)) ∧
      ¬ Cx.Homotopic (FoamCat.dualChain (MM7.moving (P := P) (k := k)))
        (𝟙 (FoamCat.dualCx ReidemeisterDiagram.positiveStrand.complex)) := by
  have hdual : FoamCat.dualChain (MM7.moving (P := P) (k := k)) =
      Cx.smulMap (-1 : k)
        (𝟙 (FoamCat.dualCx ReidemeisterDiagram.positiveStrand.complex)) := by
    rw [MM7.moving_eq_minus_identity, FoamCat.dualChain_smul]
    simp only [FoamCat.dualChain, FoamCat.dualCx, Cx.dualHom_id]
  refine ⟨hdual, fun h => ?_⟩
  have hd : (FoamCat.dualCx (ReidemeisterDiagram.positiveStrand (P := P) (k := k)).complex).d =
      0 := Mat_.hom_ext _ _ fun _ _ => Subtype.ext Matrix.transpose_zero
  have heq : FoamCat.dualChain (MM7.moving (P := P) (k := k)) =
      𝟙 (FoamCat.dualCx (ReidemeisterDiagram.positiveStrand (P := P) (k := k)).complex) :=
    Cx.hom_ext (by simpa only [hd, Limits.zero_comp, Limits.comp_zero, zero_add] using h.some.eq)
  have hneg : Cx.smulMap (-1 : k)
        (𝟙 (FoamCat.dualCx (ReidemeisterDiagram.positiveStrand (P := P) (k := k)).complex)) =
      𝟙 (FoamCat.dualCx (ReidemeisterDiagram.positiveStrand (P := P) (k := k)).complex) :=
    hdual.symm.trans heq
  have h2 : FoamCat.movieCoefficient
      (K := FoamCat.dualCx (ReidemeisterDiagram.positiveStrand (P := P) (k := k)).complex)
      (L := FoamCat.dualCx (ReidemeisterDiagram.positiveStrand (P := P) (k := k)).complex)
      () () (fun _ => false) (fun _ => false)
      (𝟙 (FoamCat.dualCx (ReidemeisterDiagram.positiveStrand (P := P) (k := k)).complex)) = 1 := by
    simp only [FoamCat.movieCoefficient, Cx.id_f, Mat_.id_apply_self, FoamCat.id_val,
      Web.proj_apply_self]
    exact Web.chi_pos ((FoamCat.curlStrand_adm (P := P) (k := k) (fun _ => false)).mpr rfl)
  have h1 : FoamCat.movieCoefficient
      (K := FoamCat.dualCx (ReidemeisterDiagram.positiveStrand (P := P) (k := k)).complex)
      (L := FoamCat.dualCx (ReidemeisterDiagram.positiveStrand (P := P) (k := k)).complex)
      () () (fun _ => false) (fun _ => false)
      (Cx.smulMap (-1 : k)
        (𝟙 (FoamCat.dualCx (ReidemeisterDiagram.positiveStrand (P := P) (k := k)).complex))) =
      -1 := by
    rw [FoamCat.movieCoefficient_smul, h2, map_neg, map_one, mul_one]
  rw [hneg] at h1
  have h20 : (2 : R) = 0 := by linear_combination h1 - h2
  exact (isUnit_of_invertible (2 : R)).ne_zero h20

/-- Reversing an elementary `ReidemeisterEvent` negates its `RecutObstruction.eventWeight`. -/
theorem eventWeight_reverse {C : Type} {X Y : Diagram P k C} (e : ReidemeisterEvent X Y) :
    RecutObstruction.eventWeight e.reverse = -RecutObstruction.eventWeight e := by
  cases e <;> rfl

/-- Time-reversing any `ReversibleClip` negates its net R2 weight. -/
theorem reversible_reverse_weight {C : Type} {X Y : Diagram P k C}
    (m : ReversibleClip (P := P) (k := k) X Y) :
    RecutObstruction.weight m.reverse.toMovie = -RecutObstruction.weight m.toMovie := by
  induction m with
  | identity _ => rfl
  | event e => exact eventWeight_reverse e
  | «then» m n hm hn =>
    change RecutObstruction.weight n.reverse.toMovie + RecutObstruction.weight m.reverse.toMovie =
      -(RecutObstruction.weight m.toMovie + RecutObstruction.weight n.toMovie)
    rw [hm, hn]
    ring
  | inContext _ _ hm => exact hm

/-- No literal loop in the unrecut `Movie ReidemeisterEvent` syntax can have any nonzero net R2
weight (in particular, MM7's weight `-1` is syntactically obstructed without recutting). -/
theorem no_unrecut_nonzero_weight_loop {C : Type} {X : Diagram P k C}
    (m : Movie (ReidemeisterEvent (P := P) (k := k)) X X) {w : ℤ} (hw : w ≠ 0) :
    RecutObstruction.weight m ≠ w := by
  rw [RecutObstruction.loop_weight_zero m]
  exact hw.symm

/-- Presentation recuts genuinely bypass the `RecutObstruction` `reglues` invariant:
`CubeRecut.absorbReglue` strictly reduces `reglues` by `1` while constructing a chain
isomorphism. -/
theorem absorbReglue_breaks_reglues {C : Type} (X : FoamCat P k C) (θ : Equiv.Perm C) :
    RecutObstruction.reglues (Diagram.reglue θ (.flat X)) -
        RecutObstruction.reglues (Diagram.flat ((FoamCat.reglue θ).obj X)) = 1 ∧
      Nonempty ((Diagram.reglue θ (.flat X)).complex ≅
        (Diagram.flat ((FoamCat.reglue θ).obj X)).complex) :=
  ⟨by change (0 + 1 : ℤ) - 0 = 1; omega, ⟨(CubeRecut.absorbReglue X θ).iso⟩⟩

/-- Performing a constructed negative crossing subdivision followed by its reverse evaluates
strictly to the identity chain map, including inside any exterior `DiagramContext`. -/
theorem negativeSubdivide_roundTrip_inContext {C D : Type}
    (H : DiagramContext P k C D) (X : FoamCat P k C) (c : X.E) {a b : X.E} (h : a ≠ b) :
    (Recut.inContext H ((Recut.negativeSubdivide X c h).then
      (.reverse (Recut.negativeSubdivide X c h)))).iso.hom =
      𝟙 (H.plug (.negative X a b h)).complex := by
  rw [Recut.iso_inContext, Recut.iso_then]
  simp only [Recut.iso, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id, H.map_id]

/-- Performing a constructed positive crossing subdivision followed by its reverse evaluates
strictly to the identity chain map, including inside any exterior `DiagramContext`. -/
theorem positiveSubdivide_roundTrip_inContext {C D : Type}
    (H : DiagramContext P k C D) (X : FoamCat P k C) (c : X.E) {a b : X.E} (h : a ≠ b) :
    (Recut.inContext H ((Recut.positiveSubdivide X c h).then
      (.reverse (Recut.positiveSubdivide X c h)))).iso.hom =
      𝟙 (H.plug (.positive X a b h)).complex := by
  rw [Recut.iso_inContext, Recut.iso_then]
  simp only [Recut.iso, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id, H.map_id]

/-- Every constructed crossing subdivision recut commutes with the full differential inside any
exterior `DiagramContext`. -/
theorem crossingSubdivide_comm_inContext {C D : Type}
    (H : DiagramContext P k C D) (X : FoamCat P k C) (c : X.E) {a b : X.E} (h : a ≠ b) :
    (H.plug (.negative X a b h)).complex.d ≫
        (Recut.inContext H (Recut.negativeSubdivide X c h)).iso.hom.f =
      (Recut.inContext H (Recut.negativeSubdivide X c h)).iso.hom.f ≫
        (H.plug (.negative (X.subdivide c) (Web.recutTail c a) (Web.recutTail c b)
          (FoamCat.recutTail_ne c h))).complex.d ∧
    (H.plug (.positive X a b h)).complex.d ≫
        (Recut.inContext H (Recut.positiveSubdivide X c h)).iso.hom.f =
      (Recut.inContext H (Recut.positiveSubdivide X c h)).iso.hom.f ≫
        (H.plug (.positive (X.subdivide c) (Web.recutTail c a) (Web.recutTail c b)
          (FoamCat.recutTail_ne c h))).complex.d :=
  ⟨(Recut.inContext H (Recut.negativeSubdivide X c h)).comm,
   (Recut.inContext H (Recut.positiveSubdivide X c h)).comm⟩

section FragmentPasting

open scoped Manifold ContDiff
open ExoticS4.Movie

universe w

/-- Multi-clip pasting of `TransportedClipFragments.LeeSquare.of_signed_fragment`:
if each of `N` successive disk clips is compared by a signed local fragment in a `SignedBallAtlas`
with matching cut-filling transport `filling`, the concatenated `clipComposite` satisfies the
global `LeeSquare` from cut `0` to cut `N`. -/
theorem leeSquare_clipComposite_of_signed_fragments
    {RLee : Type} [CommRing RLee] [Algebra k RLee] [Invertible (2 : RLee)]
    {E : Type} {Event : {E' : Type} → Diagram P k E' → Diagram P k E' → Type*}
    (readEvent : ∀ {E' : Type} {D D' : Diagram P k E'},
      Event D D' → Cx.HEquiv D.complex D'.complex)
    (φ : R →ₐ[k] RLee)
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {S : Syntax.{0, w} (Filling H X o c)}
    {ι : Type w} {B : ι → BallReadingContext S}
    {D D' : ℕ → Diagram P k E}
    {left : ∀ i, DiskMotionReading Event (D i) (D (i + 1))}
    {right : ∀ i, DiskMotionReading Event (D' i) (D' (i + 1))}
    (filling : ∀ i, (Cx.map (FoamCat.readSpecialization P φ)).obj (D i).complex ⟶
      (Cx.map (FoamCat.readSpecialization P φ)).obj (D' i).complex)
    (F : Filling H X o c) (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) (N : ℕ)
    (hstep : ∀ i < N,
      ∃ (evaluate : S.Presentation →
          ((Cx.map (FoamCat.readSpecialization P φ)).obj (D i).complex ⟶
            (Cx.map (FoamCat.readSpecialization P φ)).obj (D' (i + 1)).complex))
        (_ : SignedBallAtlas B evaluate)
        (a b : unitInterval) (m n p q : S.Presentation),
        S.represents m (fillingAt F Φ a) ∧
          S.represents n (fillingAt F Φ b) ∧
          S.represents p (fillingAt F Φ a) ∧
          S.represents q (fillingAt F Φ b) ∧
          Relation.EqvGen (S.signedMoves evaluate).step p q ∧
          Cx.Homotopic
            ((Cx.map (FoamCat.readSpecialization P φ)).map ((left i).equiv readEvent).hom ≫
              filling (i + 1)) (evaluate m) ∧
          Cx.Homotopic
            (filling i ≫
              (Cx.map (FoamCat.readSpecialization P φ)).map ((right i).equiv readEvent).hom)
            (evaluate n)) :
    DiskMotionReading.LeeSquare readEvent φ
      (DiskMotionReading.clipComposite D left N)
      (DiskMotionReading.clipComposite D' right N) (filling 0) (filling N) := by
  refine DiskMotionReading.LeeSquare.clipComposite readEvent φ filling N fun i hi => ?_
  rcases hstep i hi with
    ⟨evaluate, atlas, a, b, m, n, p, q, hm, hn, hp, hq, hfrag, hL, hR⟩
  exact DiskMotionReading.LeeSquare.of_signed_fragment readEvent φ evaluate atlas F Φ a b
    hm hn hp hq hfrag hL hR

/-- Multi-clip pasting of `TransportedClipFragments.LeeSquare.of_signed_shell`:
a finite sequence of classified shell covers supplies a global `LeeSquare` across the
concatenated `clipComposite`. -/
theorem leeSquare_clipComposite_of_signed_shells
    {RLee : Type} [CommRing RLee] [Algebra k RLee] [Invertible (2 : RLee)]
    {E : Type} {Event : {E' : Type} → Diagram P k E' → Diagram P k E' → Type*}
    (readEvent : ∀ {E' : Type} {D D' : Diagram P k E'},
      Event D D' → Cx.HEquiv D.complex D'.complex)
    (φ : R →ₐ[k] RLee)
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {S : Syntax.{0, w} (Filling H X o c)}
    {ι : Type w} {B : ι → BallReadingContext S}
    {D D' : ℕ → Diagram P k E}
    {left : ∀ i, DiskMotionReading Event (D i) (D (i + 1))}
    {right : ∀ i, DiskMotionReading Event (D' i) (D' (i + 1))}
    (filling : ∀ i, (Cx.map (FoamCat.readSpecialization P φ)).obj (D i).complex ⟶
      (Cx.map (FoamCat.readSpecialization P φ)).obj (D' i).complex)
    (F : Filling H X o c) (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X)
    {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    {flag : FlagFamily M} {catalogue : FlagModelCatalogue} (N : ℕ)
    (hstep : ∀ i < N,
      ∃ (evaluate : S.Presentation →
          ((Cx.map (FoamCat.readSpecialization P φ)).obj (D i).complex ⟶
            (Cx.map (FoamCat.readSpecialization P φ)).obj (D' (i + 1)).complex))
        (_ : SignedBallAtlas B evaluate)
        (_ : DecoratedShellReading (S.signedMoves evaluate) flag catalogue (shellFilling F Φ))
        (s t : ℝ) (_ : FiniteModelCoverOn catalogue flag s t) (m n : S.Presentation),
        S.represents m (shellFilling F Φ s) ∧
          S.represents n (shellFilling F Φ t) ∧
          Cx.Homotopic
            ((Cx.map (FoamCat.readSpecialization P φ)).map ((left i).equiv readEvent).hom ≫
              filling (i + 1)) (evaluate m) ∧
          Cx.Homotopic
            (filling i ≫
              (Cx.map (FoamCat.readSpecialization P φ)).map ((right i).equiv readEvent).hom)
            (evaluate n)) :
    DiskMotionReading.LeeSquare readEvent φ
      (DiskMotionReading.clipComposite D left N)
      (DiskMotionReading.clipComposite D' right N) (filling 0) (filling N) := by
  refine DiskMotionReading.LeeSquare.clipComposite readEvent φ filling N fun i hi => ?_
  rcases hstep i hi with
    ⟨evaluate, atlas, shell, s, t, cover, m, n, hm, hn, hL, hR⟩
  exact DiskMotionReading.LeeSquare.of_signed_shell readEvent φ evaluate atlas F Φ
    shell cover hm hn hL hR

end FragmentPasting

/-- Unified MM7 phase-requirement, unrecut syntax-obstruction, crossing-subdivision recut, and
transported signed-fragment comparison package (`MM7`, `RecutObstruction`, `RecutCrossing`,
`TransportedClipFragments`). -/
structure MM7RecutRepairPackage (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Nontrivial R] where
  /-- Constructed negative-crossing subdivision recut on any arc of any web. -/
  negativeSubdivideRecut : ∀ {C : Type} (X : FoamCat P k C) (c : X.E) {a b : X.E} (h : a ≠ b),
    Recut (.negative X a b h)
      (.negative (X.subdivide c) (Web.recutTail c a) (Web.recutTail c b)
        (FoamCat.recutTail_ne c h))
  /-- Constructed positive-crossing subdivision recut on any arc of any web. -/
  positiveSubdivideRecut : ∀ {C : Type} (X : FoamCat P k C) (c : X.E) {a b : X.E} (h : a ≠ b),
    Recut (.positive X a b h)
      (.positive (X.subdivide c) (Web.recutTail c a) (Web.recutTail c b)
        (FoamCat.recutTail_ne c h))
  /-- The raw MM7 composite equals `-1 • 𝟙` and is not homotopic to `+1 • 𝟙`. -/
  rawMinusIdentity :
    MM7.moving (P := P) (k := k) =
        Cx.smulMap (-1 : k) (𝟙 ReidemeisterDiagram.positiveStrand.complex) ∧
      ¬ Cx.Homotopic (MM7.moving (P := P) (k := k))
        (𝟙 ReidemeisterDiagram.positiveStrand.complex)
  /-- Any scalar normalizing `MM7.moving` to identity up to homotopy must map to `-1` in `R`. -/
  requiredPhase : ∀ c : k,
    Cx.Homotopic (Cx.smulMap c (MM7.moving (P := P) (k := k)))
      (𝟙 ReidemeisterDiagram.positiveStrand.complex) → algebraMap k R c = -1
  /-- Negating `MM7.moving` yields strict identity, propagating across all `SymmetryOrbit`s. -/
  repairedOrbit :
    Cx.smulMap (-1 : k) (MM7.moving (P := P) (k := k)) =
        𝟙 ReidemeisterDiagram.positiveStrand.complex ∧
      ∀ {d : ComparisonData (P := P) (k := k)},
        SymmetryOrbit (mm7RepairedComparison (P := P) (k := k)) d → d.Holds
  /-- Every unrecut loop in `Movie ReidemeisterEvent` has R2 weight `0 ≠ -1`. -/
  unrecutObstruction : ∀ {C : Type} {X : Diagram P k C}
      (m : Movie (ReidemeisterEvent (P := P) (k := k)) X X),
    RecutObstruction.weight m = 0 ∧ RecutObstruction.weight m ≠ -1
  /-- Constructed crossing-subdivision recuts exist for both positive and negative crossings
  on any arc and commute with the differential in arbitrary contexts. -/
  crossingSubdivide : ∀ {C D : Type} (H : DiagramContext P k C D)
      (X : FoamCat P k C) (c : X.E) {a b : X.E} (h : a ≠ b),
    (H.plug (.negative X a b h)).complex.d ≫
        (Recut.inContext H (Recut.negativeSubdivide X c h)).iso.hom.f =
      (Recut.inContext H (Recut.negativeSubdivide X c h)).iso.hom.f ≫
        (H.plug (.negative (X.subdivide c) (Web.recutTail c a) (Web.recutTail c b)
          (FoamCat.recutTail_ne c h))).complex.d ∧
    (H.plug (.positive X a b h)).complex.d ≫
        (Recut.inContext H (Recut.positiveSubdivide X c h)).iso.hom.f =
      (Recut.inContext H (Recut.positiveSubdivide X c h)).iso.hom.f ≫
        (H.plug (.positive (X.subdivide c) (Web.recutTail c a) (Web.recutTail c b)
          (FoamCat.recutTail_ne c h))).complex.d
  /-- `CubeRecut.absorbReglue` strictly breaks the `reglues` syntax count by a chain isomorphism. -/
  recutBreaksReglues : ∀ {C : Type} (X : FoamCat P k C) (θ : Equiv.Perm C),
    RecutObstruction.reglues (Diagram.reglue θ (.flat X)) -
        RecutObstruction.reglues (Diagram.flat ((FoamCat.reglue θ).obj X)) = 1 ∧
      Nonempty ((Diagram.reglue θ (.flat X)).complex ≅
        (Diagram.flat ((FoamCat.reglue θ).obj X)).complex)
  /-- Shell-clock fillings agree with collared time-slice fillings for transported clips. -/
  shellClockFilling : ∀ {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
      {c : SurfaceData X} (F : Filling H X o c)
      (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) (s : ℝ),
    ExoticS4.Movie.shellFilling F Φ s =
      ExoticS4.Movie.fillingAt F Φ
        ⟨TauCeti.collaredSmoothTransition s, TauCeti.collaredSmoothTransition_mem s⟩

/-- Canonical inhabitant of `MM7RecutRepairPackage`. -/
def mm7RecutRepairPackage [Nontrivial R] : MM7RecutRepairPackage P k where
  negativeSubdivideRecut := fun {_} X c {_ _} h => Recut.negativeSubdivide X c h
  positiveSubdivideRecut := fun {_} X c {_ _} h => Recut.positiveSubdivide X c h
  rawMinusIdentity := ⟨MM7.moving_eq_minus_identity, MM7.not_homotopic_identity⟩
  requiredPhase := mm7_phased_homotopic_requires_neg_one
  repairedOrbit := ⟨mm7_negated_eq_identity, fun o => mm7Repaired_orbit_holds o⟩
  unrecutObstruction := fun m =>
    ⟨RecutObstruction.loop_weight_zero m, RecutObstruction.no_unrecut_mm7 m⟩
  crossingSubdivide := fun {_ _} H X c {_ _} h => crossingSubdivide_comm_inContext H X c h
  recutBreaksReglues := fun X θ => absorbReglue_breaks_reglues X θ
  shellClockFilling := fun F Φ s => ExoticS4.Movie.shellFilling_eq_fillingAt F Φ s

end MM7AndRecut

/-! ### Section 5: Master Assembly Package -/

section MasterAssembly

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Master pure-library package uniting all four pillars:
1. `ReidemeisterStrictnessCatalog` (R1–R3 equivalences, retractions, strictness, reflection),
2. `MirrorAndHomScopePackage` (mirror involution/tables, empty-foam normalization, circle scope),
3. `TypeIClipCatalog` (12 standard + bent Type I clips, symmetry orbits, reversal, parallel checks),
4. `MM7RecutRepairPackage` (MM7 raw `-1` phase, unrecut obstruction, crossing recuts, clips). -/
structure ReidemeisterRecutTypeIPackage (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Nontrivial R] where
  /-- Pillar 1: Reidemeister I–III homotopy equivalences, strictness, reflection, and checks. -/
  reidemeister : ReidemeisterStrictnessCatalog P k
  /-- Pillar 2: Mirror-table duality and empty-foam vs. bare-circle Hom scope. -/
  mirrorAndScope : MirrorAndHomScopePackage P k
  /-- Pillar 3: Complete 12-clip Type I bent, symmetry-orbit, and parallel-check catalog. -/
  typeICatalog : TypeIClipCatalog P k
  /-- Pillar 4: MM7 raw `-1` phase, unrecut syntax obstruction, crossing recuts, and shell clips. -/
  mm7AndRecut : MM7RecutRepairPackage P k

/-- Canonical inhabitant of the master `ReidemeisterRecutTypeIPackage`. -/
def reidemeisterRecutTypeIPackage [Nontrivial R] :
    ReidemeisterRecutTypeIPackage P k where
  reidemeister := reidemeisterStrictnessCatalog
  mirrorAndScope := mirrorAndHomScopePackage
  typeICatalog := typeIClipCatalog
  mm7AndRecut := mm7RecutRepairPackage

end MasterAssembly

end ExoticS4.Gl2.Tangle.Movie.ReidemeisterRecutTypeIAssembly
