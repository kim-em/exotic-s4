/-
Paper X, Sections 8–10 (Geometric Foundation #4):
Pointed handle filtrations, stage-zero cable resolution, collar return rotation &
vacuum trace equivalence, zeroth-to-positive handle comparison with matched cable scalars,
and full-boundary transverse gauge & cleaved sewing strictness bridge.
-/
module

public import ExoticS4.Paper.Handles.Sewing
public import ExoticS4.Paper.Handles.Pages
public import ExoticS4.Paper.Handles.CableUnitLift
public import ExoticS4.Paper.Handles.CableCollarPlacement
public import ExoticS4.Paper.Handles.CableVacuumTrace
public import ExoticS4.Paper.Handles.MatchedCableScalars
public import ExoticS4.Paper.Handles.Relative
public import ExoticS4.Paper.Handles.CableLegs
public import ExoticS4.Paper.Handles.CleavedCable
public import ExoticS4.Paper.Handles.BoundarySewing
public import ExoticS4.Paper.Handles.BoundaryLayer
public import ExoticS4.Paper.Polygon

/-!
# Pointed Handle Filtration Assembly (Geometric Foundation #4)

This module assembles the four pillars of **Geometric Foundation #4**
(`blueprint/spikes/GEOMETRIC-INPUTS.md` lines 30–31 & 40; Paper X, Sections 8–10,
l.5155–5721, 5796–6089, 6380–6523, 8003–8038) toward `PolygonData` and `Detection`:

1. **Stage-Zero Cable Unit & Counit Resolution Assembly (`StageZeroCablePackage`)**:
   - Constructs right-module `CounitResolution`s from exhaustive `RightModule.Filtration`s
     (with or without a quasi-isomorphic reading model) and deduces Proposition 9.2
     (`M.HasRelativeBound 0`).
   - Packages the stage-zero even-block factorization of the empty-return trace point
     (`StageZeroEvenBlockData`), constructing `CableResolution` for `cableUnitOfTrace`
     and identifying it with `PolygonData.cabUnitMap` (Foundation #4 First Lemma:
     `R.HasRelativeBound 0` and `(LeftModule.cone unit).HasRelativeBound 0`).
   - Bridges `StageZeroCablePackage` with `CleavedCable`, deriving bidegree `(-2, 2)`
     first-leg actions, length-zero pairing injectivity on every connective right test,
     and `CohGE 0` of the cleaved cable cofiber `cleavedCableCofiber`.
2. **Collar Return Rotation, Exchanged-Cuff & Vacuum Trace Equivalence
   (`CableReturnEquivariancePackage`)**:
   - Composes `CableCollarPlacement` (`collarReturnTrace_quasiIso`, `exchangedCollarTrace`,
     `allEvenTraceUnit`, `allEvenTraceAug`, `cableScalar_placement_rotation_boundary`,
     `cableScalar_placement_rotation_fractions`) with `CableVacuumTrace`
     (`cableVacuum_quasiIso`, `cableVacuum_compare_insert`, `cableVacuum_cohHLE`) and
     `CableLegs`.
   - Delivers the direct exchanged-cuff-to-vacuum quasi-isomorphism, all-even vacuum unit
     evaluation, cohomological and localized rotation equivariance on joint ordinary
     fractions, and the lift of the vacuum trace point to `(CableLegs.regular tests).Hom`.
3. **Zeroth-to-Positive Handle Comparison & `MatchedArcs.cableScalarModule` Identification
   (`PositiveHandleComparisonPackage`)**:
   - Extracts strictness, positive (`≥ 1`) and non-exceptional (`≥ 2`) graph layer bounds,
     and both-sided `H_δ^0` isomorphisms from `PositiveComparison` and `PuncturedTorusBounds`.
   - Constructs `PuncturedTorusBounds` directly from `PositiveComparison` (and transports
     it along strict functors) and proves that `PuncturedTorusBounds` forces relative bound
     zero on both classical modules.
   - Identifies the zeroth handle piece with `MatchedArcs.cableScalarModule` along
     cable-leg quasi-isomorphisms, preserving the ordered leg actions, arc-derivative
     connection rule, and injectivity of matched scalar pairing through the positive handle
     inclusion and into `PolygonData`.
4. **Full-Boundary Transverse Gauge & Cleaved Sewing Strictness Bridge
   (`BoundaryComparisonGaugePackage`)**:
   - Proves that the surviving transverse gauge class in `BoundaryComparison` obstructs
     quasi-full-faithfulness of `toSharp Finset.univ` whenever `toSharp` is surjective on
     objects, while every proper cuff subset `I ≠ Finset.univ` has strict `sharpToR I`.
   - Composes `LocalizedBoundary.axisStrict` with `LocalizedBoundary.strict`, tracks marked
     first jets through the full square, integrates `TestedCuffCone` and tensor base-change
     splittings (`cuff_split_after_tensor`), and propagates strictness and exterior slot
     retention through `SewnCofibers` and `CommonCut` into `PolygonData`.
5. **Grand Unified Foundation #4 Assembly (`PointedHandleFiltrationPackage`)**:
   - Combines all four packages on a `PolygonData S` into one theorem delivering
     Proposition 9.3, Corollary 8.4, Theorem 8.5(1)–(3), Theorem 10.6, and the cleaved
     cable & vacuum-trace comparisons.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace ExoticS4.Paper.Handles.PointedHandleFiltrationAssembly

open DGCat GComplex ExoticS4.Handles Strict TensorProduct

/-! ### Section 1: Stage-Zero Cable Unit & Counit Resolution Assembly -/

section StageZeroCable

variable {k : Type} [Field k]

/-- Construct a `CounitResolution` directly from an exhaustive right-module filtration
whose layers all have relative bound zero (Paper X, Lemma 9.1 & Proposition 9.2,
l.5796–5839). -/
def counitResolutionOfFiltration {C : DGCat k} {M : C.RightModule}
    (F : M.Filtration) (hLayer : ∀ n, (F.layer n).HasRelativeBound 0) :
    CounitResolution M where
  layer := F.layer
  layer_bound := hLayer
  tested_filtration T _ :=
    ⟨F.test T,
      ⟨_, Hom.id _, Hom.id _,
        (Hom.id _).quasiIso_of_bijective Function.bijective_id,
        (Hom.id _).quasiIso_of_bijective Function.bijective_id⟩,
      F.test_layer T⟩

/-- Transport a right-module counit filtration across an objectwise quasi-isomorphism
`read : A.Hom M`, matching `CableResolution.ofCounitFiltration` on the right-module side
(Paper X, Proposition 9.2, l.5796–5839). -/
def counitResolutionOfFiltrationRead {C : DGCat k} {A M : C.RightModule}
    (F : A.Filtration) (read : A.Hom M) (hRead : ∀ b, (read.app b).QuasiIso)
    (hLayer : ∀ n, (F.layer n).HasRelativeBound 0) :
    CounitResolution M where
  layer := F.layer
  layer_bound := hLayer
  tested_filtration T _ :=
    ⟨(F.test T).postcompose (barMapRight read T) (barMapRight_quasiIso read T hRead),
      ⟨_, Hom.id _, Hom.id _,
        (Hom.id _).quasiIso_of_bijective Function.bijective_id,
        (Hom.id _).quasiIso_of_bijective Function.bijective_id⟩,
      F.test_layer T⟩

/-- Proposition 9.2 from a quasi-isomorphic right-module counit tower: the target sewing
module has relative bound zero (X l.5830–5839). -/
theorem right_bound_of_counit_filtration_read {C : DGCat k} {A M : C.RightModule}
    (F : A.Filtration) (read : A.Hom M) (hRead : ∀ b, (read.app b).QuasiIso)
    (hLayer : ∀ n, (F.layer n).HasRelativeBound 0) :
    M.HasRelativeBound 0 :=
  (counitResolutionOfFiltrationRead F read hRead hLayer).bound

/-- Any `LeftModule.Hom` out of the representable module `J.yoneda j` is uniquely
determined by the image of `J.id j`. -/
theorem yoneda_hom_eq_ofElement {J : DGCat k} {R : J.LeftModule} {j : J.Obj}
    (φ : (J.yoneda j).Hom R) {x : (R.obj j).V}
    (hx : (R.obj j).d x = 0) (hxdeg : x ∈ (R.obj j).deg 0 0)
    (hmark : (φ.app j).f (J.id j) = x) :
    φ = R.ofElement j x hx hxdeg := by
  cases φ with
  | mk app nat =>
    change (app j).f (J.id j) = x at hmark
    congr 1
    funext b
    apply Hom.ext
    apply LinearMap.ext
    intro f
    have hnat := nat j b f (J.id j)
    change (app b).f (J.compL j j b f (J.id j)) = R.actL j b f ((app j).f (J.id j)) at hnat
    rw [J.compL_id, hmark] at hnat
    exact hnat

/-- When a chain comparison `read` sends the length-zero trace point `cableTracePoint`
to a closed `(0, 0)` cycle `x`, `cableUnitOfTrace` coincides with `R.ofElement j x`
(X l.5988–5996). -/
theorem cableUnitOfTrace_eq_ofElement {D J : DGCat k} (T : DGFunctor D D) (e : D.Obj)
    (emptyReturn : (D.Hom e (T.obj e)).V)
    (closed : (D.Hom e (T.obj e)).d emptyReturn = 0)
    (degree : emptyReturn ∈ (D.Hom e (T.obj e)).deg 0 0)
    (R : J.LeftModule) (j : J.Obj)
    (read : Hom (Trace.twistedComplex (Bimodule.diagonal D) T) (R.obj j))
    {x : (R.obj j).V} (hx : (R.obj j).d x = 0) (hxdeg : x ∈ (R.obj j).deg 0 0)
    (hmark : read.f (cableTracePoint T e emptyReturn) = x) :
    cableUnitOfTrace T e emptyReturn closed degree R j read = R.ofElement j x hx hxdeg :=
  yoneda_hom_eq_ofElement _ hx hxdeg
    ((cableUnitOfTrace_id T e emptyReturn closed degree R j read).trans hmark)

/-- Stage-zero even-block decomposition of the empty-return cable trace lift
(Geometric Foundation #4 First Lemma; Paper X, Proposition 9.3, l.5975–6010).
Bundles the empty return arrow, its trace comparison into the cable-leg module `R`,
the nonnegative target layers, and the tested stage-zero factorization through the
band unit, all-even adjunction unit, and complementary diagonal blocks. -/
structure StageZeroEvenBlockData (D J : DGCat k) (cable : J.LeftModule) (legVac : J.Obj) where
  /-- Return endofunctor on the pants band category `D`. -/
  returnEndo : DGFunctor D D
  /-- Base object in `D` supporting the empty return arrow. -/
  baseObj : D.Obj
  /-- The empty return arrow at trace length zero. -/
  emptyReturn : (D.Hom baseObj (returnEndo.obj baseObj)).V
  /-- The empty return arrow is closed. -/
  emptyReturnClosed : (D.Hom baseObj (returnEndo.obj baseObj)).d emptyReturn = 0
  /-- The empty return arrow has bidegree `(0, 0)`. -/
  emptyReturnDeg : emptyReturn ∈ (D.Hom baseObj (returnEndo.obj baseObj)).deg 0 0
  /-- Chain comparison reading the twisted trace into the cable vacuum. -/
  read : Hom (Trace.twistedComplex (Bimodule.diagonal D) returnEndo) (cable.obj legVac)
  /-- Nonnegative tested target layers of the cable filtration. -/
  targetLayer : ℕ → J.LeftModule
  /-- Every target layer has relative bound zero. -/
  targetLayerBound : ∀ n, (targetLayer n).HasRelativeBound 0
  /-- Tested stage-zero factorization through the band unit, all-even block, and
  complementary diagonal blocks. -/
  testedEvenBlock : ∀ T : J.RightModule, T.CohGE 0 →
    ∃ F : Filtration (barTensor T cable),
      QuasiIsomorphic (barTensor T (targetLayer 0)) (F.stage 0) ∧
      (∀ n, QuasiIsomorphic (barTensor T (targetLayer (n + 1))) (cone (F.next n))) ∧
      ∃ (bands even other : GComplex k)
        (bandUnit : Hom (barTensor T (J.yoneda legVac)) bands)
        (adjUnit : Hom bands even)
        (join : Hom (even.prod other) (F.stage 0)),
        (cone bandUnit).CohGE 1 ∧ (cone adjUnit).CohGE 1 ∧
        other.CohGE 0 ∧ join.QuasiIso ∧
        (F.incl 0).comp ((join.comp (Hom.inl even other)).comp (adjUnit.comp bandUnit)) =
          barMap T (cableUnitOfTrace returnEndo baseObj emptyReturn emptyReturnClosed
            emptyReturnDeg cable legVac read)

namespace StageZeroEvenBlockData

variable {D J : DGCat k} {cable : J.LeftModule} {legVac : J.Obj}
  (P : StageZeroEvenBlockData D J cable legVac)

/-- The pointed cable unit morphism induced from the empty return arrow. -/
def unit : (J.yoneda legVac).Hom cable :=
  cableUnitOfTrace P.returnEndo P.baseObj P.emptyReturn P.emptyReturnClosed
    P.emptyReturnDeg cable legVac P.read

/-- The image of the empty return trace point in `cable.obj legVac`. -/
def vacPoint : (cable.obj legVac).V :=
  P.read.f (cableTracePoint P.returnEndo P.baseObj P.emptyReturn)

/-- The read trace point is closed. -/
theorem vacPoint_closed : (cable.obj legVac).d P.vacPoint = 0 :=
  (P.read.comm_apply _).symm.trans
    (by rw [cableTracePoint_closed _ _ _ P.emptyReturnClosed, map_zero])

/-- The read trace point has bidegree `(0, 0)`. -/
theorem vacPoint_deg : P.vacPoint ∈ (cable.obj legVac).deg 0 0 :=
  P.read.deg_le 0 0 (cableTracePoint_deg _ _ _ P.emptyReturnDeg)

/-- Build the `CableResolution` for the empty-return unit via `CableResolution.ofEvenBlock`
(Paper X, l.5975–6007). -/
def toCableResolution : CableResolution P.unit :=
  CableResolution.ofEvenBlock P.unit P.targetLayer P.targetLayerBound P.testedEvenBlock

/-- **Foundation #4 First Lemma**: the cable module and the cofiber of its stage-zero
empty-return unit both have relative bound zero (X l.6003–6010). -/
theorem bounds : cable.HasRelativeBound 0 ∧ (LeftModule.cone P.unit).HasRelativeBound 0 :=
  P.toCableResolution.bounds

/-- Transport the stage-zero `CableResolution` to `cable.ofElement` whenever `P.read`
maps the empty return trace point to `x`. -/
def toCableResolutionOfMark {x : (cable.obj legVac).V}
    (hx : (cable.obj legVac).d x = 0) (hxdeg : x ∈ (cable.obj legVac).deg 0 0)
    (hmark : P.vacPoint = x) :
    CableResolution (cable.ofElement legVac x hx hxdeg) :=
  (cableUnitOfTrace_eq_ofElement P.returnEndo P.baseObj P.emptyReturn P.emptyReturnClosed
    P.emptyReturnDeg cable legVac P.read hx hxdeg hmark) ▸ P.toCableResolution

/-- Length-zero pairing with the read empty-return trace point is injective on `H_δ^0`
for every connective right test `T` (X l.6447–6451). -/
theorem pair_injective (T : J.RightModule) (hT : T.CohGE 0)
    (ξ : (T.obj legVac).H) (hξ : ξ ∈ (T.obj legVac).Hδ 0)
    (h0 : (barPairWith T cable legVac P.vacPoint P.vacPoint_closed P.vacPoint_deg).mapH ξ = 0) :
    ξ = 0 :=
  cable.pair_injective_of_cofiber_bound legVac P.vacPoint P.vacPoint_closed P.vacPoint_deg
    P.bounds.2 T hT ξ hξ h0

end StageZeroEvenBlockData

/-- Any `StageZeroEvenBlockData` over `CableLegs.category M.cableOrdinaryTests` whose read
empty-return point equals `M.cabUnit` directly supplies a `CableResolution M.cabUnitMap`
for `PolygonData` (Foundation #4 First Lemma). -/
def polygonCableResolutionOfEvenBlock [CharZero k] {G : DerivedGluingTheory k}
    {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}
    {S : VacuumSewing G K pin} (M : PolygonData S) {D : DGCat k}
    (P : StageZeroEvenBlockData D (CableLegs.category M.cableOrdinaryTests) M.Rcab ())
    (hMark : P.vacPoint = M.cabUnit) :
    CableResolution M.cabUnitMap :=
  P.toCableResolutionOfMark M.cabUnit_closed M.cabUnit_deg hMark

/-- Bundled stage-zero cable and cleaved sewing resolution package over
`CableLegs.category tests` (Foundation #4 Deliverable 1; Paper X, Propositions 9.2–9.3,
l.5796–6010, 6398–6416). -/
structure StageZeroCablePackage (tests : Set (MvPolynomial (Fin 2) k))
    (Rext E : DGCat k) (sewCat : DGCat k) where
  /-- The cable left module over the bigraded leg-coefficient category. -/
  cable : (CableLegs.category tests).LeftModule
  /-- The closed `(0, 0)` cable vacuum unit. -/
  cabUnit : (cable.obj ()).V
  /-- Closedness of the cable vacuum unit. -/
  cabUnitClosed : (cable.obj ()).d cabUnit = 0
  /-- Bidegree `(0, 0)` of the cable vacuum unit. -/
  cabUnitDeg : cabUnit ∈ (cable.obj ()).deg 0 0
  /-- Pointed cable resolution realizing Proposition 9.3. -/
  cableRes : CableResolution (cable.ofElement () cabUnit cabUnitClosed cabUnitDeg)
  /-- Sewing right module controlled by a counit resolution. -/
  sewMod : sewCat.RightModule
  /-- Tested counit resolution realizing Proposition 9.2. -/
  counitRes : CounitResolution sewMod
  /-- Exterior-to-match polygon bimodule in the cleaved tensor. -/
  polygon : Bimodule Rext E
  /-- Match-to-scalar handle bimodule in the cleaved tensor. -/
  handle : Bimodule E (DGCat.scalar k)

namespace StageZeroCablePackage

variable {tests : Set (MvPolynomial (Fin 2) k)} {Rext E sewCat : DGCat k}

/-- Construct a `StageZeroCablePackage` from a `CableCounit` tower and a right-module
counit filtration with quasi-isomorphic reading. -/
def ofCableCounit {A sewMod : sewCat.RightModule}
    (cable : (CableLegs.category tests).LeftModule)
    (cabUnit : (cable.obj ()).V)
    (cabUnitClosed : (cable.obj ()).d cabUnit = 0)
    (cabUnitDeg : cabUnit ∈ (cable.obj ()).deg 0 0)
    (counit : CableCounit cable () cabUnit)
    (F : A.Filtration) (read : A.Hom sewMod) (hRead : ∀ b, (read.app b).QuasiIso)
    (hLayer : ∀ n, (F.layer n).HasRelativeBound 0)
    (polygon : Bimodule Rext E) (handle : Bimodule E (DGCat.scalar k)) :
    StageZeroCablePackage tests Rext E sewCat where
  cable := cable
  cabUnit := cabUnit
  cabUnitClosed := cabUnitClosed
  cabUnitDeg := cabUnitDeg
  cableRes := counit.resolution cabUnitClosed cabUnitDeg
  sewMod := sewMod
  counitRes := counitResolutionOfFiltrationRead F read hRead hLayer
  polygon := polygon
  handle := handle

/-- Construct a `StageZeroCablePackage` directly from `PolygonData` and a right-module
counit resolution. -/
def ofPolygonData [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
    {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
    (M : PolygonData S) (sewMod : sewCat.RightModule) (counitRes : CounitResolution sewMod)
    (polygon : Bimodule Rext E) (handle : Bimodule E (DGCat.scalar k)) :
    StageZeroCablePackage M.cableOrdinaryTests Rext E sewCat where
  cable := M.Rcab
  cabUnit := M.cabUnit
  cabUnitClosed := M.cabUnit_closed
  cabUnitDeg := M.cabUnit_deg
  cableRes := M.cableResolution
  sewMod := sewMod
  counitRes := counitRes
  polygon := polygon
  handle := handle

variable (P : StageZeroCablePackage tests Rext E sewCat)

/-- The pointed map from the regular leg module `CableLegs.regular tests` into `P.cable`. -/
def unit : (CableLegs.regular tests).Hom P.cable :=
  P.cable.ofElement () P.cabUnit P.cabUnitClosed P.cabUnitDeg

/-- Proposition 9.3: both `P.cable` and the cofiber of `P.unit` have relative bound zero
(X l.6003–6010). -/
theorem cable_bounds :
    P.cable.HasRelativeBound 0 ∧ (LeftModule.cone P.unit).HasRelativeBound 0 :=
  P.cableRes.bounds

/-- Proposition 9.2: the sewing right module has relative bound zero (X l.5837–5839). -/
theorem sewing_bound : P.sewMod.HasRelativeBound 0 :=
  P.counitRes.bound

/-- The pointed cable unit sends the regular leg identity to `P.cabUnit`. -/
theorem unit_id :
    (P.unit.app ()).f ((CableLegs.category tests).id ()) = P.cabUnit := by
  rw [unit, LeftModule.ofElement_app, LeftModule.id_actL]

/-- Acting by either leg's first squared-trace coefficient on `P.unit` lands in bidegree
`(-2, 2)` (X l.5850–5855, 6066–6081). -/
theorem unit_first_deg (i : Fin 2) :
    (P.unit.app ()).f (CableLegs.coeff tests i 1) ∈ (P.cable.obj ()).deg (-2) 2 :=
  (P.unit.app ()).deg_le _ _ (CableLegs.coeff_deg tests i 1)

/-- For every connective right module `T` over `CableLegs.category tests`, pairing with
`P.cabUnit` at bar length zero is injective on `H_δ^0 (T.obj ())` (X l.6447–6451). -/
theorem pair_injective (T : (CableLegs.category tests).RightModule) (hT : T.CohGE 0)
    (ξ : (T.obj ()).H) (hξ : ξ ∈ (T.obj ()).Hδ 0)
    (h0 : (barPairWith T P.cable () P.cabUnit P.cabUnitClosed P.cabUnitDeg).mapH ξ = 0) :
    ξ = 0 :=
  P.cable.pair_injective_of_cofiber_bound () P.cabUnit P.cabUnitClosed P.cabUnitDeg
    P.cable_bounds.2 T hT ξ hξ h0

/-- The regular right module `(CableLegs.category tests).coyoneda ()` is connective
because the leg coefficient ring is order-graded in diagonal degree zero. -/
theorem cableLegs_coyoneda_cohGE (tests : Set (MvPolynomial (Fin 2) k)) :
    ((CableLegs.category tests).coyoneda ()).CohGE 0 :=
  fun _ => ofOrderGrading_cohGE (CableLegs.presentation tests).homogeneousPart
    (CableLegs.presentation tests).homogeneousPart_isInternal

/-- Testing `P.cable_bounds.1` against the regular leg right module yields
`(P.cable.obj ()).CohGE 0`. -/
theorem cable_obj_cohGE : (P.cable.obj ()).CohGE 0 :=
  CohGE.of_surjective _ (coyonedaAug_quasiIso P.cable ()).2
    (P.cable_bounds.1 _ (cableLegs_coyoneda_cohGE tests))

/-- Testing `P.cable_bounds.2` against the regular leg right module yields
`((LeftModule.cone P.unit).obj ()).CohGE 0`. -/
theorem unit_cone_obj_cohGE : ((LeftModule.cone P.unit).obj ()).CohGE 0 :=
  CohGE.of_surjective _ (coyonedaAug_quasiIso (LeftModule.cone P.unit) ()).2
    (P.cable_bounds.2 _ (cableLegs_coyoneda_cohGE tests))

/-- At zero lengths in both bars of the cleaved tensor, `cleavedCableMap` sends the
regular leg identity to `P.cabUnit` while fixing the exterior and match entries
(X l.5988–5994, 6448–6453). -/
theorem cleaved_pair_unit (r : Rext.Obj) (m : E.Obj)
    (p : (P.polygon.obj r m).V) (q : (P.handle.obj m (scalarObj k)).V) :
    ((cleavedCableMap P.polygon P.handle P.unit).app r ()).f
      ((barPair ((innerCable P.handle (CableLegs.regular tests)).right ())
        (P.polygon.left r) m).f
        ((barPair ((Bimodule.ofLeftModule (CableLegs.regular tests)).right ())
          (P.handle.left m) (scalarObj k)).f
          ((CableLegs.category tests).id () ⊗ₜ[k] q) ⊗ₜ[k] p)) =
      (barPair ((innerCable P.handle P.cable).right ()) (P.polygon.left r) m).f
        ((barPair ((Bimodule.ofLeftModule P.cable).right ())
          (P.handle.left m) (scalarObj k)).f
          (P.cabUnit ⊗ₜ[k] q) ⊗ₜ[k] p) := by
  simpa only [P.unit_id] using
    cleavedCableMap_pair P.polygon P.handle P.unit r m () p q ((CableLegs.category tests).id ())

/-- The cleaved pointing square commutes with bar reassociation as a strict bimodule map
(X l.6398–6403). -/
theorem cleaved_reassociate :
    (Bimodule.associatorInvHom P.polygon P.handle (Bimodule.ofLeftModule P.cable)).comp
        (cleavedCableMap P.polygon P.handle P.unit) =
      ((Bimodule.Hom.id (P.polygon.tensor P.handle)).tensor
        (Bimodule.ofLeftModuleHom P.unit)).comp
        (Bimodule.associatorInvHom P.polygon P.handle
          (Bimodule.ofLeftModule (CableLegs.regular tests))) :=
  cleavedCableMap_reassociate P.polygon P.handle P.unit

/-- Sewing the pointed cable unit cofiber into the cleaved double bar gives an objectwise
quasi-isomorphism with the ordinary cone in the reassociated bar order (X l.6448–6451). -/
theorem cleaved_cofiber_quasiIso (r : Rext.Obj) :
    (cleavedCableCofiberComparison P.polygon P.handle P.unit r ()).QuasiIso :=
  cleavedCableCofiberComparison_quasiIso P.polygon P.handle P.unit r ()

/-- Whenever the exterior-handle bimodule `P.polygon.tensor P.handle` has relative bound
zero over the ground scalar category at exterior object `r`, the sewn cofiber
`cleavedCableCofiber P.polygon P.handle P.unit` has cohomology in `δ ≥ 0` at `(r, ())`
(X l.6003–6010, 6448–6451). -/
theorem cleaved_cofiber_cohGE (r : Rext.Obj)
    (hPH : ((P.polygon.tensor P.handle).left r).HasRelativeBound 0) :
    ((cleavedCableCofiber P.polygon P.handle P.unit).obj r ()).CohGE 0 := by
  let φ := (Bimodule.ofLeftModuleHom P.unit).right ()
  let L := (P.polygon.tensor P.handle).left r
  have hRightCone : (RightModule.cone φ).CohGE 0 := fun _ => P.unit_cone_obj_cohGE
  have hBar : (barTensor (RightModule.cone φ) L).CohGE 0 := hPH (RightModule.cone φ) hRightCone
  have hCone : (cone (barMapRight φ L)).CohGE 0 :=
    CohGE.of_surjective (rightBarCone φ L)
      ((rightBarCone φ L).quasiIso_of_bijective (rightBarCone_bijective φ L)).2 hBar
  exact CohGE.of_injective _ (P.cleaved_cofiber_quasiIso r).1 hCone

end StageZeroCablePackage

end StageZeroCable

/-! ### Section 2: Collar Return Rotation, Exchanged-Cuff & Vacuum Trace Equivalence -/

section CableReturnEquivariance

variable {k : Type} [Field k]

/-- Bundled collar return rotation, exchanged-cuff orbit contraction, all-even adjunction
trace, and strict vacuum trace equivalence (Foundation #4 Deliverable 2; Paper X,
l.5844–5901, 5975–5994). -/
structure CableReturnEquivariancePackage where
  /-- Strict monoidal pants band category `D`. -/
  pants : StrictMonoidalDGCat k
  /-- Half-turn seam return endofunctor `T : D → D`. -/
  returnEndo : DGFunctor pants.cat pants.cat
  /-- Geometric vacuum complex modeled by the cut cylinder. -/
  vacuum : GComplex k
  /-- Marked geometric self-gluing map from the cut cylinder to `vacuum`. -/
  glue : Hom (cableCutHom pants returnEndo) vacuum
  /-- The marked self-gluing map is a quasi-isomorphism. -/
  glueQuasiIso : glue.QuasiIso
  /-- Collar category `L` placed in the pants category. -/
  collar : DGCat k
  /-- Return endofunctor `Φ : L → L` on the collar. -/
  collarReturn : DGFunctor collar collar
  /-- Placement functor `F : L → D`. -/
  place : DGFunctor collar pants.cat
  /-- Right adjoint `G : D → L` to collar placement. -/
  adjRight : DGFunctor pants.cat collar
  /-- Normalized adjunction realizing the all-even block counit. -/
  adj : NormalizedAdjunction place adjRight
  /-- Natural quasi-isomorphism witnessing equivariance of `place` with the returns. -/
  placeEquiv : (place.compFunctor collarReturn).NatQuasiIso (returnEndo.compFunctor place)
  /-- Auxiliary category for the exchanged-cuff orbit factorization. -/
  exchangedCat : DGCat k
  /-- First half-turn functor `D' → D`. -/
  exchFwd : DGFunctor exchangedCat pants.cat
  /-- Second half-turn functor `D → D'`. -/
  exchBwd : DGFunctor pants.cat exchangedCat
  /-- Identification of the composite exchanged return with `returnEndo`. -/
  exchEquiv : (exchFwd.compFunctor exchBwd).NatQuasiIso returnEndo
  /-- Joint target category `E` receiving the two-bank collar placement. -/
  jointCat : DGCat k
  /-- Joint return endofunctor `U : E → E`. -/
  jointReturn : DGFunctor jointCat jointCat
  /-- Two-bank placement `L ⊗ D → E`. -/
  twoBankPlace : DGFunctor (collar.tensor pants.cat) jointCat
  /-- Equivariant return comparison for the two-bank placement. -/
  twoBankEquiv :
    (twoBankPlace.compFunctor (collarReturn.tensor returnEndo)).NatQuasiIso
      (jointReturn.compFunctor twoBankPlace)

namespace CableReturnEquivariancePackage

variable (P : CableReturnEquivariancePackage (k := k))

/-- Direct chain comparison from the normalized twisted pants trace to the geometric
vacuum complex (X l.5857–5864). -/
def traceToVacuum :
    Hom (Trace.twistedComplex (Bimodule.diagonal P.pants.cat) P.returnEndo) P.vacuum :=
  P.glue.comp (traceToCableCut P.pants P.returnEndo)

/-- The twisted pants trace is quasi-isomorphic to the geometric vacuum complex
(X l.5860–5861). -/
theorem traceToVacuum_quasiIso : P.traceToVacuum.QuasiIso :=
  cableVacuum_quasiIso P.pants P.returnEndo P.glue P.glueQuasiIso

/-- Direct chain comparison from the exchanged-cuff orbit trace to the geometric vacuum
complex, contracting the exchanged seam and removing the two empty unit collars
(X l.5865–5871). -/
def exchangedToVacuum :
    Hom (Trace.complex (Trace.orbitCoefficient P.exchFwd P.exchBwd)) P.vacuum :=
  P.traceToVacuum.comp (exchangedCollarTrace P.returnEndo P.exchFwd P.exchBwd P.exchEquiv)

/-- The exchanged-cuff orbit trace is quasi-isomorphic to the geometric vacuum complex
(X l.5865–5871). -/
theorem exchangedToVacuum_quasiIso : P.exchangedToVacuum.QuasiIso := by
  change Function.Bijective (P.traceToVacuum.comp
    (exchangedCollarTrace P.returnEndo P.exchFwd P.exchBwd P.exchEquiv)).mapH
  rw [show _ = P.traceToVacuum.mapH ∘ₗ
    (exchangedCollarTrace P.returnEndo P.exchFwd P.exchBwd P.exchEquiv).mapH from
      LinearMap.ext (Hom.mapH_comp _ _)]
  exact P.traceToVacuum_quasiIso.comp
    (exchangedCollarTrace_quasiIso P.returnEndo P.exchFwd P.exchBwd P.exchEquiv)

/-- Proposition 9.3 upper bound: once the pants Homs and their return-twisted Homs have
`CohHLE 0` (Proposition 7.2), the geometric vacuum complex satisfies `CohHLE 0`
(X l.5850–5864). -/
theorem vacuum_cohHLE
    (hHom : ∀ a b, (P.pants.cat.Hom a b).CohHLE 0)
    (hTwisted : ∀ a b, (P.pants.cat.Hom a (P.returnEndo.obj b)).CohHLE 0) :
    P.vacuum.CohHLE 0 :=
  cableVacuum_cohHLE P.pants P.returnEndo P.glue P.glueQuasiIso hHom hTwisted

/-- Composite map from the collar trace through the all-even summand and counit
augmentation all the way to the geometric vacuum complex (X l.5975–5994). -/
def collarToVacuumViaAllEven :
    Hom (Trace.complex ((Bimodule.diagonal P.collar).twist P.collarReturn)) P.vacuum :=
  P.traceToVacuum.comp
    ((allEvenTraceAug P.place P.adjRight P.adj P.returnEndo).comp
      (allEvenTraceUnit P.place P.adjRight P.adj P.collarReturn P.returnEndo P.placeEquiv))

/-- On a marked length-zero collar return arrow, the all-even unit followed by the
all-even augmentation and vacuum trace comparison lands at the transported return arrow
in `P.vacuum` (X l.5988–5994). -/
theorem collarToVacuumViaAllEven_point (b : P.collar.Obj)
    (v : (P.collar.Hom b (P.collarReturn.obj b)).V) :
    P.collarToVacuumViaAllEven.f (cableTracePoint P.collarReturn b v) =
      P.traceToVacuum.f
        (cableTracePoint P.returnEndo (P.place.obj b)
          (P.pants.cat.compL _ _ _ (P.placeEquiv.η b)
            ((P.place.map b (P.collarReturn.obj b)).f v))) :=
  congrArg P.traceToVacuum.f
    (allEvenTraceUnit_aug P.place P.adjRight P.adj P.collarReturn P.returnEndo P.placeEquiv b v)

/-- When the transported return arrow matches the cast of a cut-cylinder arrow `x` at
`P.place.obj b`, `collarToVacuumViaAllEven` evaluates directly to `P.glue` applied to the
twisted trace insertion of `x` (X l.5860–5861, 5988–5994). -/
theorem collarToVacuumViaAllEven_cut_arrow (b : P.collar.Obj)
    (v : (P.collar.Hom b (P.collarReturn.obj b)).V)
    (x : (P.pants.cat.Hom (P.pants.mul.obj (P.pants.unitObj, P.place.obj b))
      (P.pants.mul.obj (P.returnEndo.obj (P.place.obj b), P.pants.unitObj))).V)
    (hx : P.pants.cat.compL _ _ _ (P.placeEquiv.η b)
        ((P.place.map b (P.collarReturn.obj b)).f v) =
      (P.pants.cat.castHom (P.pants.unit_mul (P.place.obj b))
        (P.pants.mul_unit (P.returnEndo.obj (P.place.obj b)))).f x) :
    P.collarToVacuumViaAllEven.f (cableTracePoint P.collarReturn b v) =
      P.glue.f ((DGBicat.twistedTraceInsert P.pants.toDGBicat.tautologicalBimodule
        (cableSeamTwist P.pants P.returnEndo)
        (cableVacuum P.pants P.returnEndo)
        (cableVacuum P.pants P.returnEndo) (P.place.obj b)).f x) := by
  rw [P.collarToVacuumViaAllEven_point, hx]
  exact cableVacuum_compare_insert P.pants P.returnEndo P.glue (P.place.obj b) x

/-- On the two-bank placement `L ⊗ D → E`, rotating a closed even-degree crossing letter
`u` across a closed return `v` beside any closed pants trace cycle `z` produces an
explicit length-one boundary (X l.5888–5901). -/
theorem placed_scalar_rotation_boundary (b c : P.collar.Obj)
    {u : (P.collar.Hom b c).V} {v : (P.collar.Hom c (P.collarReturn.obj b)).V}
    {i j q r : ℤ}
    (hu : u ∈ (P.collar.Hom b c).deg (2 * i) q)
    (hv : v ∈ (P.collar.Hom c (P.collarReturn.obj b)).deg j r)
    (hdu : (P.collar.Hom b c).d u = 0)
    (hdv : (P.collar.Hom c (P.collarReturn.obj b)).d v = 0)
    (z : (Trace.twistedComplex (Bimodule.diagonal P.pants.cat) P.returnEndo).V)
    (hz : (Trace.twistedComplex (Bimodule.diagonal P.pants.cat) P.returnEndo).d z = 0) :
    let place := Trace.equivariantPlacement P.collarReturn P.returnEndo
      P.twoBankPlace P.jointReturn P.twoBankEquiv
    (Trace.twistedComplex (Bimodule.diagonal P.jointCat) P.jointReturn).d
        (place.f (Trace.insertOne ((Bimodule.diagonal P.collar).twist P.collarReturn) c b u v
          ⊗ₜ[k] z)) =
      place.f (cableTracePoint P.collarReturn c
        (P.collar.compL c (P.collarReturn.obj b) (P.collarReturn.obj c)
          ((P.collarReturn.map b c).f u) v) ⊗ₜ[k] z) -
      place.f (cableTracePoint P.collarReturn b
        (P.collar.compL b c (P.collarReturn.obj b) v u) ⊗ₜ[k] z) :=
  cableScalar_placement_rotation_boundary P.collarReturn b c P.returnEndo P.jointReturn
    P.twoBankPlace P.twoBankEquiv hu hv hdu hdv z hz

/-- Consequence on cohomology: the two rotated placed scalar contractions represent the
same cohomology class in the joint twisted trace (X l.5888–5901). -/
theorem placed_scalar_rotation_cls_eq (b c : P.collar.Obj)
    {u : (P.collar.Hom b c).V} {v : (P.collar.Hom c (P.collarReturn.obj b)).V}
    {i j q r : ℤ}
    (hu : u ∈ (P.collar.Hom b c).deg (2 * i) q)
    (hv : v ∈ (P.collar.Hom c (P.collarReturn.obj b)).deg j r)
    (hdu : (P.collar.Hom b c).d u = 0)
    (hdv : (P.collar.Hom c (P.collarReturn.obj b)).d v = 0)
    (z : (Trace.twistedComplex (Bimodule.diagonal P.pants.cat) P.returnEndo).V)
    (hz : (Trace.twistedComplex (Bimodule.diagonal P.pants.cat) P.returnEndo).d z = 0)
    (hl : (Trace.twistedComplex (Bimodule.diagonal P.jointCat) P.jointReturn).d
      ((Trace.equivariantPlacement P.collarReturn P.returnEndo
        P.twoBankPlace P.jointReturn P.twoBankEquiv).f
        (cableTracePoint P.collarReturn c
          (P.collar.compL c (P.collarReturn.obj b) (P.collarReturn.obj c)
            ((P.collarReturn.map b c).f u) v) ⊗ₜ[k] z)) = 0)
    (hr : (Trace.twistedComplex (Bimodule.diagonal P.jointCat) P.jointReturn).d
      ((Trace.equivariantPlacement P.collarReturn P.returnEndo
        P.twoBankPlace P.jointReturn P.twoBankEquiv).f
        (cableTracePoint P.collarReturn b
          (P.collar.compL b c (P.collarReturn.obj b) v u) ⊗ₜ[k] z)) = 0) :
    let E := Trace.twistedComplex (Bimodule.diagonal P.jointCat) P.jointReturn
    let place := Trace.equivariantPlacement P.collarReturn P.returnEndo
      P.twoBankPlace P.jointReturn P.twoBankEquiv
    E.cls (place.f (cableTracePoint P.collarReturn c
        (P.collar.compL c (P.collarReturn.obj b) (P.collarReturn.obj c)
          ((P.collarReturn.map b c).f u) v) ⊗ₜ[k] z)) hl =
      E.cls (place.f (cableTracePoint P.collarReturn b
        (P.collar.compL b c (P.collarReturn.obj b) v u) ⊗ₜ[k] z)) hr :=
  cls_eq_of_sub_eq_d _ hl hr _
    (P.placed_scalar_rotation_boundary b c hu hv hdu hdv z hz)

/-- Localization equivariance: after inverting any submonoid `S` of scalars (such as
joint ordinary squared-trace denominators on the two cable legs), the two rotated scalar
actions on localized trace modules are identical (X l.5888–5901). -/
theorem placed_scalar_rotation_fractions (b c : P.collar.Obj)
    {u : (P.collar.Hom b c).V} {v : (P.collar.Hom c (P.collarReturn.obj b)).V}
    {i j q r : ℤ}
    (hu : u ∈ (P.collar.Hom b c).deg (2 * i) q)
    (hv : v ∈ (P.collar.Hom c (P.collarReturn.obj b)).deg j r)
    (hdu : (P.collar.Hom b c).d u = 0)
    (hdv : (P.collar.Hom c (P.collarReturn.obj b)).d v = 0)
    {A M N : Type*} [CommRing A] [AddCommMonoid M] [Module A M]
    [AddCommMonoid N] [Module A N]
    [Module A (Trace.twistedComplex (Bimodule.diagonal P.pants.cat) P.returnEndo).H]
    [Module A (Trace.twistedComplex (Bimodule.diagonal P.jointCat) P.jointReturn).H]
    (S : Submonoid A)
    (locD : (Trace.twistedComplex (Bimodule.diagonal P.pants.cat) P.returnEndo).H →ₗ[A] M)
    (locE : (Trace.twistedComplex (Bimodule.diagonal P.jointCat) P.jointReturn).H →ₗ[A] N)
    [IsLocalizedModule S locD] [IsLocalizedModule S locE] (left right : M →ₗ[A] N)
    (hLeft :
      let Q := (Bimodule.diagonal P.collar).twist P.collarReturn
      ∀ z, left (locD z) = locE ((Trace.equivariantPlacement P.collarReturn P.returnEndo
        P.twoBankPlace P.jointReturn P.twoBankEquiv).mapH₂
        ((Trace.complex Q).cls (Trace.insertZero Q c ((Q.left c).actL b c u v))
          (Trace.d_actL_closed Q c b hdu hdv)) z))
    (hRight :
      let Q := (Bimodule.diagonal P.collar).twist P.collarReturn
      ∀ z, right (locD z) = locE ((Trace.equivariantPlacement P.collarReturn P.returnEndo
        P.twoBankPlace P.jointReturn P.twoBankEquiv).mapH₂
        ((Trace.complex Q).cls (Trace.insertZero Q b ((Q.right b).actR b c v u))
          (Trace.d_actR_closed Q c b hdu hdv)) z)) :
    left = right :=
  cableScalar_placement_rotation_fractions P.collarReturn b c P.returnEndo P.jointReturn
    P.twoBankPlace P.twoBankEquiv hu hv hdu hdv S locD locE left right hLeft hRight

/-- Lift a vacuum chain comparison `readVacuum : Hom P.vacuum (cable.obj ())` over
`CableLegs.category tests` to the pointed regular cable unit morphism via
`cableUnitOfTrace` (X l.5860–5861, 5988–5996). -/
def vacuumUnitLift {tests : Set (MvPolynomial (Fin 2) k)}
    (cable : (CableLegs.category tests).LeftModule)
    (readVacuum : Hom P.vacuum (cable.obj ()))
    (a : P.pants.cat.Obj)
    (x : (P.pants.cat.Hom (P.pants.mul.obj (P.pants.unitObj, a))
      (P.pants.mul.obj (P.returnEndo.obj a, P.pants.unitObj))).V)
    (hx : (P.pants.cat.Hom (P.pants.mul.obj (P.pants.unitObj, a))
      (P.pants.mul.obj (P.returnEndo.obj a, P.pants.unitObj))).d x = 0)
    (hd : x ∈ (P.pants.cat.Hom (P.pants.mul.obj (P.pants.unitObj, a))
      (P.pants.mul.obj (P.returnEndo.obj a, P.pants.unitObj))).deg 0 0) :
    (CableLegs.regular tests).Hom cable :=
  let cast := P.pants.cat.castHom (P.pants.unit_mul a) (P.pants.mul_unit (P.returnEndo.obj a))
  cableUnitOfTrace P.returnEndo a (cast.f x) (cast.map_closed hx) (cast.map_mem_deg hd)
    cable () (readVacuum.comp P.traceToVacuum)

/-- Evaluating `vacuumUnitLift` on the regular identity reproduces the geometric cut
insertion read through `P.glue` and `readVacuum` (X l.5860–5861, 5990–5996). -/
theorem vacuumUnitLift_id {tests : Set (MvPolynomial (Fin 2) k)}
    (cable : (CableLegs.category tests).LeftModule)
    (readVacuum : Hom P.vacuum (cable.obj ()))
    (a : P.pants.cat.Obj)
    (x : (P.pants.cat.Hom (P.pants.mul.obj (P.pants.unitObj, a))
      (P.pants.mul.obj (P.returnEndo.obj a, P.pants.unitObj))).V)
    (hx : (P.pants.cat.Hom (P.pants.mul.obj (P.pants.unitObj, a))
      (P.pants.mul.obj (P.returnEndo.obj a, P.pants.unitObj))).d x = 0)
    (hd : x ∈ (P.pants.cat.Hom (P.pants.mul.obj (P.pants.unitObj, a))
      (P.pants.mul.obj (P.returnEndo.obj a, P.pants.unitObj))).deg 0 0) :
    ((P.vacuumUnitLift cable readVacuum a x hx hd).app ()).f
        ((CableLegs.category tests).id ()) =
      readVacuum.f (P.glue.f ((DGBicat.twistedTraceInsert
        P.pants.toDGBicat.tautologicalBimodule
        (cableSeamTwist P.pants P.returnEndo)
        (cableVacuum P.pants P.returnEndo)
        (cableVacuum P.pants P.returnEndo) a).f x)) := by
  unfold vacuumUnitLift
  rw [cableUnitOfTrace_id]
  exact congrArg readVacuum.f (cableVacuum_compare_insert P.pants P.returnEndo P.glue a x)

end CableReturnEquivariancePackage

/-- Joint cable-leg grading and ordinary-denominator verification: every joint ordinary
denominator and its inverse have bidegree `(0, 0)`, and at any admissible nontrivial point
both ordered leg first coefficients act nontrivially on the regular unit in bidegree
`(-2, 2)` (X l.5850–5855, 6066–6081). -/
theorem cableLegs_ordered_actions {R : Type*} [CommRing R] [Algebra k R] [Nontrivial R]
    (tests : Set (MvPolynomial (Fin 2) k))
    (r : Fin 2 → R) (hr : ∀ f : tests, IsUnit (MvPolynomial.aeval r f.val)) :
    (∀ f : tests,
      let A := (CableLegs.category tests).Hom () ()
      let d := (CableLegs.presentation tests).read f 0
      d ∈ A.deg 0 0 ∧ ∃ e : CableLegs.Ring tests, e ∈ A.deg 0 0 ∧ d * e = 1) ∧
    (∀ i : Fin 2,
      let A := CableLegs.category tests
      let L := CableLegs.regular tests
      let x := L.actL () () (CableLegs.coeff tests i 1) (A.id ())
      x = CableLegs.coeff tests i 1 ∧ x ∈ (L.obj ()).deg (-2) 2 ∧ x ≠ 0) :=
  ⟨fun f => CableLegs.ordinary_denominator tests f,
    fun i =>
      let h := CableLegs.regular_first_on_unit tests r hr i
      ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

end CableReturnEquivariance

/-! ### Section 3: Zeroth-to-Positive Handle Comparison & `MatchedArcs.cableScalarModule` -/

section PositiveHandleComparison

variable {k : Type} [Field k]

/-- A representable right module `C.coyoneda a` has relative bound zero:
`Hom(-, a) ⊗^L_C T ≃ T a`. -/
theorem coyoneda_hasRelativeBound (C : DGCat k) (a : C.Obj) :
    (C.coyoneda a).HasRelativeBound 0 := fun T hT =>
  CohGE.of_injective (coyonedaAug T a) (coyonedaAug_quasiIso T a).1 (hT a)

/-- Any chain map `φ : Hom A B` whose cone has `CohGE 1` induces an isomorphism on
diagonal degree `0` cohomology (injective on `H_δ^0` and `H_δ^1`, surjective onto `H_δ^0`). -/
theorem lowest_cohomology_bijective_of_cone_cohGE_one {A B : GComplex k} (φ : Hom A B)
    (hCone : (cone φ).CohGE 1) :
    (∀ ξ ∈ A.Hδ 0, φ.mapH ξ = 0 → ξ = 0) ∧
    (∀ ξ ∈ A.Hδ 1, φ.mapH ξ = 0 → ξ = 0) ∧
    (∀ η ∈ B.Hδ 0, ∃ ξ ∈ A.Hδ 0, φ.mapH ξ = η) :=
  ⟨fun ξ hξ h0 => injective_of_cone_cohGE φ (hCone.mono (by omega)) ξ hξ h0,
    fun ξ hξ h0 => injective_of_cone_cohGE φ hCone ξ hξ h0,
    fun η hη => φ.surjectiveBelow_of_cone hCone (by omega) hη⟩

/-- If `B` has `CohGE 0` and `(cone φ).CohGE 1`, then the source `A` also has `CohGE 0`. -/
theorem source_cohGE_zero_of_cone_cohGE_one {A B : GComplex k} (φ : Hom A B)
    (hB : B.CohGE 0) (hCone : (cone φ).CohGE 1) : A.CohGE 0 := by
  intro m hm
  rw [eq_bot_iff]
  intro ξ hξ
  rw [Submodule.mem_bot]
  have h0 : φ.mapH ξ = 0 := by
    have hmem := φ.mapH_mem_Hδ hξ
    rw [hB m hm, Submodule.mem_bot] at hmem
    exact hmem
  exact injective_of_cone_cohGE φ (hCone.mono (by omega)) ξ hξ h0

/-- In `PuncturedTorusBounds J`, both classical modules automatically inherit relative bound
zero from `R_bound`, `R_right_bound`, and the cofiber bounds `≥ 1` (X l.5470–5475). -/
theorem puncturedTorus_classical_bounds {J : DGCat k} (PT : PuncturedTorusBounds J) :
    PT.classical.HasRelativeBound 0 ∧ PT.classicalRight.HasRelativeBound 0 := by
  constructor
  · intro T hT
    have hCone : (cone (barMap T PT.comparison)).CohGE 1 :=
      CohGE.of_injective _ (leftBarCone_quasiIso T PT.comparison).1 (PT.cofiber_bound T hT)
    exact source_cohGE_zero_of_cone_cohGE_one (barMap T PT.comparison) (PT.R_bound T hT) hCone
  · intro T hT
    have hCone : (cone (barMapRight PT.comparisonRight T)).CohGE 1 :=
      CohGE.of_surjective _
        ((rightBarCone PT.comparisonRight T).quasiIso_of_bijective
          (rightBarCone_bijective PT.comparisonRight T)).2
        (PT.cofiber_right_bound T hT)
    exact source_cohGE_zero_of_cone_cohGE_one (barMapRight PT.comparisonRight T)
      (PT.R_right_bound T hT) hCone

/-- In `PuncturedTorusBounds J`, the left comparison induces an isomorphism on `H_δ^0`
for every connective right test `T`, and the right comparison induces an isomorphism on
`H_δ^0` for every connective left test `T` (X l.5470–5475). -/
theorem puncturedTorus_lowest_cohomology_bijective {J : DGCat k} (PT : PuncturedTorusBounds J) :
    (∀ T : J.RightModule, T.CohGE 0 →
      (∀ ξ ∈ (barTensor T PT.classical).Hδ 0, (barMap T PT.comparison).mapH ξ = 0 → ξ = 0) ∧
      (∀ η ∈ (barTensor T PT.R).Hδ 0,
        ∃ ξ ∈ (barTensor T PT.classical).Hδ 0, (barMap T PT.comparison).mapH ξ = η)) ∧
    (∀ T : J.LeftModule, T.CohGE 0 →
      (∀ ξ ∈ (barTensor PT.classicalRight T).Hδ 0,
        (barMapRight PT.comparisonRight T).mapH ξ = 0 → ξ = 0) ∧
      (∀ η ∈ (barTensor PT.RRight T).Hδ 0,
        ∃ ξ ∈ (barTensor PT.classicalRight T).Hδ 0,
          (barMapRight PT.comparisonRight T).mapH ξ = η)) := by
  constructor
  · intro T hT
    have hCone : (cone (barMap T PT.comparison)).CohGE 1 :=
      CohGE.of_injective _ (leftBarCone_quasiIso T PT.comparison).1 (PT.cofiber_bound T hT)
    have h := lowest_cohomology_bijective_of_cone_cohGE_one (barMap T PT.comparison) hCone
    exact ⟨h.1, h.2.2⟩
  · intro T hT
    have hCone : (cone (barMapRight PT.comparisonRight T)).CohGE 1 :=
      CohGE.of_surjective _
        ((rightBarCone PT.comparisonRight T).quasiIso_of_bijective
          (rightBarCone_bijective PT.comparisonRight T)).2
        (PT.cofiber_right_bound T hT)
    have h := lowest_cohomology_bijective_of_cone_cohGE_one
      (barMapRight PT.comparisonRight T) hCone
    exact ⟨h.1, h.2.2⟩

/-- Build a `PuncturedTorusBounds C` at any base object `a : C.Obj` directly from a
`PositiveComparison F` (`F : C → D`), identifying `classical` with `C.yoneda a` /
`C.coyoneda a` and `R` with the restricted representable modules of `D` (X l.5470–5475,
5525–5539). -/
def puncturedTorusBoundsOfPositiveComparison {C D : DGCat k} {F : C.DGFunctor D}
    (P : PositiveComparison F) (a : C.Obj) : PuncturedTorusBounds C where
  classical := C.yoneda a
  R := F.restrictLeft (D.yoneda (F.obj a))
  comparison := F.yonedaMap a
  R_bound T hT := by
    have hSrc := yoneda_hasRelativeBound C a T hT
    have hCof : (cone (barMap T (F.yonedaMap a))).CohGE 0 :=
      (CohGE.of_injective _ (leftBarCone_quasiIso T (F.yonedaMap a)).1
        ((P.strict a).1 T hT)).mono (by omega)
    exact cohGE_of_cone (barMap T (F.yonedaMap a)) hSrc hCof
  cofiber_bound := (P.strict a).1
  classicalRight := C.coyoneda a
  RRight := F.restrictRight (D.coyoneda (F.obj a))
  comparisonRight := F.coyonedaMap a
  R_right_bound T hT := by
    have hSrc := coyoneda_hasRelativeBound C a T hT
    have hCof : (cone (barMapRight (F.coyonedaMap a) T)).CohGE 0 :=
      (CohGE.of_surjective _
        ((rightBarCone (F.coyonedaMap a) T).quasiIso_of_bijective
          (rightBarCone_bijective (F.coyonedaMap a) T)).2
        ((P.strict a).2 T hT)).mono (by omega)
    exact cohGE_of_cone (barMapRight (F.coyonedaMap a) T) hSrc hCof
  cofiber_right_bound := (P.strict a).2

/-- Restrict a `PuncturedTorusBounds C` along any strict, object-surjective dg functor
`j : J → C` (passing from the page to the joint jet parameter category `J`;
X l.5470–5475, 8139–8142). -/
def puncturedTorusBoundsRestrict {J C : DGCat k} (j : J.DGFunctor C)
    (hsurj : Function.Surjective j.obj) (hj : j.IsStrict)
    (PT : PuncturedTorusBounds C) : PuncturedTorusBounds J where
  classical := j.restrictLeft PT.classical
  R := j.restrictLeft PT.R
  comparison := j.restrictLeftMap PT.comparison
  R_bound := PT.R_bound.restrictAlongStrict j hsurj hj
  cofiber_bound :=
    LeftModule.HasRelativeBound.restrictCone j PT.comparison
      (PT.cofiber_bound.restrictAlongStrict j hsurj hj)
  classicalRight := j.restrictRight PT.classicalRight
  RRight := j.restrictRight PT.RRight
  comparisonRight := j.restrictRightMap PT.comparisonRight
  R_right_bound := PT.R_right_bound.restrict_of_strict j hsurj hj
  cofiber_right_bound :=
    RightModule.HasRelativeBound.restrictCone j PT.comparisonRight
      (PT.cofiber_right_bound.restrict_of_strict j hsurj hj)

/-- Zeroth-to-positive handle comparison paired with the matched-arc cable scalar module
`MatchedArcs.cableScalarModule` (Foundation #4 Deliverable 3; Paper X, Corollary 8.4,
Theorem 8.5(2), Section 10, l.5388–5405, 6076–6089, 6417–6453). -/
structure PositiveHandleComparisonPackage (C D : DGCat k) where
  /-- Classical-to-handle dg functor `F : C → D`. -/
  handleFunctor : C.DGFunctor D
  /-- Positive double-filtration comparison for `handleFunctor`. -/
  positive : PositiveComparison handleFunctor
  /-- Joint ordinary squared-trace tests on the two cable legs. -/
  legTests : Set (MvPolynomial (Fin 2) k)
  /-- Active meridian/longitude chart data for the matched scalar ring. -/
  matchedActive : MatchedArcs.ActiveData k
  /-- Additional ordinary tests on the matched chart. -/
  matchedTests : Set (MvPolynomial MatchedArcs.Coordinate k)
  /-- Whether the final first-jet localization is applied. -/
  final : Bool
  /-- The zeroth-stage handle right module over the two cable legs. -/
  zerothHandle : (CableLegs.category legTests).RightModule
  /-- Identification of `MatchedArcs.cableScalarModule` with the zeroth handle piece,
  retaining both ordered leg actions (Foundation #4 First Lemma). -/
  zerothIdent :
    (MatchedArcs.cableScalarModule matchedActive legTests matchedTests final).Hom zerothHandle
  /-- The zeroth-stage identification is an objectwise quasi-isomorphism. -/
  zerothIdentQuasiIso : ∀ a, (zerothIdent.app a).QuasiIso
  /-- Inclusion of the zeroth handle piece into the full handle right module over the
  cable legs (whose cofiber captures the positive layers `p > 0`). -/
  fullHandle : (CableLegs.category legTests).RightModule
  /-- Zeroth-to-full handle right-module map. -/
  zerothToFull : zerothHandle.Hom fullHandle
  /-- Relative bound `≥ 1` on the positive handle cofiber over the cable legs. -/
  positiveCofiberBound : (RightModule.cone zerothToFull).HasRelativeBound 1

namespace PositiveHandleComparisonPackage

variable {C D : DGCat k} (P : PositiveHandleComparisonPackage C D)

/-- The matched arc ring associated to `P`. -/
abbrev scalarRing : Type :=
  MatchedArcs.Ring P.matchedActive (MatchedArcs.cableTests P.legTests P.matchedTests) P.final

/-- The canonical matched cable scalar right module `MatchedArcs.cableScalarModule`. -/
abbrev scalarMod : (CableLegs.category P.legTests).RightModule :=
  MatchedArcs.cableScalarModule P.matchedActive P.legTests P.matchedTests P.final

/-- Corollary 8.4: the handle functor is strict on both sides (X l.5391–5393). -/
theorem handle_strict : P.handleFunctor.IsStrict :=
  P.positive.strict

/-- Every feasible positive graph layer `(p, n)` (`0 < p`, `2p ≤ n`) has relative bound
at least `1` on both left and right sides (Corollary 8.4, X l.5391–5393). -/
theorem positive_layer_bounds (a : C.Obj) (p n : ℕ) (hp : 0 < p) (hn : 2 * p ≤ n) :
    (P.positive.leftLayer a p n).HasRelativeBound 1 ∧
      (P.positive.rightLayer a p n).HasRelativeBound 1 :=
  ⟨fun T hT => (P.positive.left_layer_bound a p n T hT).mono (positive_degree hp hn),
    fun T hT => (P.positive.right_layer_bound a p n T hT).mono (positive_degree hp hn)⟩

/-- Every non-exceptional positive graph layer `(p, n) ≠ (1, 2)` has relative bound at
least `2` on both left and right sides (Theorem 8.5(3), X l.5587–5595). -/
theorem nonexceptional_layer_bounds (a : C.Obj) (p n : ℕ) (hp : 0 < p) (hn : 2 * p ≤ n)
    (he : p ≠ 1 ∨ n ≠ 2) :
    (P.positive.leftLayer a p n).HasRelativeBound 2 ∧
      (P.positive.rightLayer a p n).HasRelativeBound 2 :=
  ⟨fun T hT => (P.positive.left_layer_bound a p n T hT).mono (nonexceptional_degree hp hn he),
    fun T hT => (P.positive.right_layer_bound a p n T hT).mono (nonexceptional_degree hp hn he)⟩

/-- The induced `PuncturedTorusBounds C` at any object `a : C.Obj`. -/
def puncturedTorus (a : C.Obj) : PuncturedTorusBounds C :=
  puncturedTorusBoundsOfPositiveComparison P.positive a

/-- On `H_δ^0`, the zeroth-to-full handle representable map is an isomorphism against
every connective test on either side (X l.5388–5405, 5525–5539). -/
theorem handle_lowest_isomorphism (a : C.Obj) :
    (∀ T : C.RightModule, T.CohGE 0 →
      (∀ ξ ∈ (barTensor T (C.yoneda a)).Hδ 0,
        (barMap T (P.handleFunctor.yonedaMap a)).mapH ξ = 0 → ξ = 0) ∧
      (∀ η ∈ (barTensor T (P.handleFunctor.restrictLeft
          (D.yoneda (P.handleFunctor.obj a)))).Hδ 0,
        ∃ ξ ∈ (barTensor T (C.yoneda a)).Hδ 0,
          (barMap T (P.handleFunctor.yonedaMap a)).mapH ξ = η)) ∧
    (∀ T : C.LeftModule, T.CohGE 0 →
      (∀ ξ ∈ (barTensor (C.coyoneda a) T).Hδ 0,
        (barMapRight (P.handleFunctor.coyonedaMap a) T).mapH ξ = 0 → ξ = 0) ∧
      (∀ η ∈ (barTensor (P.handleFunctor.restrictRight
          (D.coyoneda (P.handleFunctor.obj a))) T).Hδ 0,
        ∃ ξ ∈ (barTensor (C.coyoneda a) T).Hδ 0,
          (barMapRight (P.handleFunctor.coyonedaMap a) T).mapH ξ = η)) :=
  puncturedTorus_lowest_cohomology_bijective (P.puncturedTorus a)

/-- The zeroth handle module inherits connectivity `CohGE 0` from
`MatchedArcs.cableScalarModule_cohGE` via `P.zerothIdent`. -/
theorem zerothHandle_cohGE : P.zerothHandle.CohGE 0 := fun a =>
  CohGE.of_surjective (P.zerothIdent.app a) (P.zerothIdentQuasiIso a).2
    (MatchedArcs.cableScalarModule_cohGE P.matchedActive P.legTests P.matchedTests P.final a)

/-- Right multiplication on `P.scalarMod` reads the ordered polygon coefficients
`cableCoeff`, and the total arc derivative satisfies the Leibniz connection rule for the
two cable leg actions (X l.6082–6089, 6423–6432). -/
theorem matched_leg_action_and_derivative (x : P.scalarRing) :
    (∀ (i : Fin 2) (n : ℕ),
      P.scalarMod.actR () () x (CableLegs.coeff P.legTests i n) =
        x * MatchedArcs.cableCoeff P.matchedActive
          (MatchedArcs.cableTests P.legTests P.matchedTests) P.final i n) ∧
    (∀ y : CableLegs.Ring P.legTests,
      (MatchedArcs.cableChart P.matchedActive P.legTests P.matchedTests P.final).derivative
          (P.scalarMod.actR () () x y) =
        P.scalarMod.actR () ()
          ((MatchedArcs.cableChart P.matchedActive P.legTests P.matchedTests P.final).derivative x)
          y +
        P.scalarMod.actR () () x ((CableLegs.presentation P.legTests).derivative y)) :=
  ⟨fun i n =>
    MatchedArcs.cableScalarModule_act_coeff P.matchedActive P.legTests P.matchedTests P.final x i n,
    fun y =>
    MatchedArcs.cableScalarModule_derivative_act P.matchedActive P.legTests P.matchedTests
      P.final x y⟩

/-- Composite linear map from the matched scalar ring into the cohomology of
`barTensor P.fullHandle Rcab`, factoring through `cableScalarModule`, `zerothHandle`,
and `zerothToFull` (X l.6439–6451). -/
def fullHandleScalarMap (Rcab : (CableLegs.category P.legTests).LeftModule)
    (cabUnit : (Rcab.obj ()).V) (hc : (Rcab.obj ()).d cabUnit = 0)
    (hd : cabUnit ∈ (Rcab.obj ()).deg 0 0) :
    P.scalarRing →ₗ[k] (barTensor P.fullHandle Rcab).H :=
  (barMapRight P.zerothToFull Rcab).mapH ∘ₗ
    (barMapRight P.zerothIdent Rcab).mapH ∘ₗ
    (barPairWith P.scalarMod Rcab () cabUnit hc hd).mapH ∘ₗ
    MatchedArcs.cableScalarClass P.matchedActive P.legTests P.matchedTests P.final

/-- Every matched scalar lands in diagonal degree zero inside `H(P.fullHandle ⊗^L Rcab)`. -/
theorem fullHandleScalarMap_mem_Hδ (Rcab : (CableLegs.category P.legTests).LeftModule)
    (cabUnit : (Rcab.obj ()).V) (hc : (Rcab.obj ()).d cabUnit = 0)
    (hd : cabUnit ∈ (Rcab.obj ()).deg 0 0) (x : P.scalarRing) :
    P.fullHandleScalarMap Rcab cabUnit hc hd x ∈ (barTensor P.fullHandle Rcab).Hδ 0 :=
  Hom.mapH_mem_Hδ _ (Hom.mapH_mem_Hδ _ (Hom.mapH_mem_Hδ _
    (MatchedArcs.cableScalarClass_mem P.matchedActive P.legTests P.matchedTests P.final x)))

/-- **Zeroth-to-positive matched scalar survival**: given a `CableResolution` for
`Rcab.ofElement () cabUnit`, the matched scalar ring injects into
`H_δ^0(P.fullHandle ⊗^L Rcab)` across both the zeroth handle identification and the
positive handle cofiber (Foundation #4; X l.6439–6451). -/
theorem fullHandleScalarMap_injective (Rcab : (CableLegs.category P.legTests).LeftModule)
    (cabUnit : (Rcab.obj ()).V) (hc : (Rcab.obj ()).d cabUnit = 0)
    (hd : cabUnit ∈ (Rcab.obj ()).deg 0 0)
    (res : CableResolution (Rcab.ofElement () cabUnit hc hd)) :
    Function.Injective (P.fullHandleScalarMap Rcab cabUnit hc hd) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hRcabObj : (Rcab.obj ()).CohGE 0 := by
    have hCoy : ((CableLegs.category P.legTests).coyoneda ()).CohGE 0 := fun _ =>
      ofOrderGrading_cohGE (CableLegs.presentation P.legTests).homogeneousPart
        (CableLegs.presentation P.legTests).homogeneousPart_isInternal
    exact CohGE.of_surjective _ (coyonedaAug_quasiIso Rcab ()).2 (res.bounds.1 _ hCoy)
  have hCone : (cone (barMapRight P.zerothToFull Rcab)).CohGE 1 :=
    CohGE.of_surjective _
      ((rightBarCone P.zerothToFull Rcab).quasiIso_of_bijective
        (rightBarCone_bijective P.zerothToFull Rcab)).2
      (P.positiveCofiberBound Rcab (fun _ => hRcabObj))
  let clsX := MatchedArcs.cableScalarClass P.matchedActive P.legTests P.matchedTests P.final x
  have hClsMem : clsX ∈ (P.scalarMod.obj ()).Hδ 0 :=
    MatchedArcs.cableScalarClass_mem P.matchedActive P.legTests P.matchedTests P.final x
  let paired := (barPairWith P.scalarMod Rcab () cabUnit hc hd).mapH clsX
  have hPairedMem : paired ∈ (barTensor P.scalarMod Rcab).Hδ 0 := Hom.mapH_mem_Hδ _ hClsMem
  let inZeroth := (barMapRight P.zerothIdent Rcab).mapH paired
  have hZerothMem : inZeroth ∈ (barTensor P.zerothHandle Rcab).Hδ 0 :=
    Hom.mapH_mem_Hδ _ hPairedMem
  have hZeroInZeroth : inZeroth = 0 :=
    (lowest_cohomology_bijective_of_cone_cohGE_one (barMapRight P.zerothToFull Rcab) hCone).1
      inZeroth hZerothMem hx
  have hBarIdentQI : (barMapRight P.zerothIdent Rcab).QuasiIso :=
    barMapRight_quasiIso P.zerothIdent Rcab P.zerothIdentQuasiIso
  have hPairedZero : paired = 0 :=
    hBarIdentQI.1 (hZeroInZeroth.trans (map_zero (barMapRight P.zerothIdent Rcab).mapH).symm)
  have hClsZero : clsX = 0 :=
    Rcab.pair_injective_of_cofiber_bound () cabUnit hc hd res.bounds.2 P.scalarMod
      (MatchedArcs.cableScalarModule_cohGE P.matchedActive P.legTests P.matchedTests P.final)
      clsX hClsMem hPairedZero
  exact (injective_iff_map_eq_zero _).mp
    (MatchedArcs.cableScalarClass_injective P.matchedActive P.legTests P.matchedTests P.final)
    x hClsZero

/-- Specialize `PositiveHandleComparisonPackage` to `PolygonData S` when the zeroth handle
piece is identified with `M.afMod` and embeds into `fullHandle` with positive cofiber
bound `≥ 1`. -/
def ofPolygonData [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
    {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
    (M : PolygonData S)
    (fullHandle : (CableLegs.category M.cableOrdinaryTests).RightModule)
    (zerothToFull : M.afMod.Hom fullHandle)
    (hPos : (RightModule.cone zerothToFull).HasRelativeBound 1) :
    PositiveHandleComparisonPackage (DGCat.ofAlgebra M.SH) M.handleAlg where
  handleFunctor := M.classicalToHandle
  positive := M.handlePositive
  legTests := M.cableOrdinaryTests
  matchedActive := M.matchedActive
  matchedTests := M.matchedTests
  final := true
  zerothHandle := M.afMod
  zerothIdent :=
    { app := fun _ => Hom.id _
      natural := fun _ _ _ _ => rfl }
  zerothIdentQuasiIso := fun _ => (Hom.id _).quasiIso_of_bijective Function.bijective_id
  fullHandle := fullHandle
  zerothToFull := zerothToFull
  positiveCofiberBound := hPos

end PositiveHandleComparisonPackage

end PositiveHandleComparison

/-! ### Section 4: Full-Boundary Transverse Gauge & Cleaved Sewing Strictness Bridge -/

section BoundaryComparisonGauge

variable {k : Type} [Field k]

/-- **Transverse gauge obstruction**: in `BoundaryComparison S R pants placed`, the map
`toSharp Finset.univ : S → Ssharp Finset.univ` vanishes identically on `H_δ^1`, while
`Ssharp Finset.univ` carries a nonzero `H_δ^1` transverse gauge class. Consequently, if
`toSharp Finset.univ` is surjective on objects, it CANNOT be quasi-fully-faithful
(Paper X, Theorem 8.5(3), l.5692–5713). -/
theorem boundaryComparison_not_quasiFullyFaithful_toSharp {S R : DGCat k}
    {pants : S.DGFunctor R} {E : Finset (Fin 3) → DGCat k}
    {placed : ∀ I, (E I).DGFunctor R}
    (B : BoundaryComparison S R pants placed)
    (hsurj : Function.Surjective (B.toSharp Finset.univ).obj) :
    ¬ (B.toSharp Finset.univ).IsQuasiFullyFaithful := by
  intro hQFF
  obtain ⟨b, z, hzMem, hne⟩ := B.full_gauge
  obtain ⟨s, rfl⟩ := hsurj b
  have hMapQI : ((B.toSharp Finset.univ).map s s).QuasiIso := hQFF s s
  obtain ⟨y, hy⟩ := hMapQI.2 z
  obtain ⟨y', hy'Mem, hy'Eq⟩ := ((B.toSharp Finset.univ).map s s).exists_mem_Hδ_of_mapH_mem
    (by rwa [hy])
  rw [B.classical s s, Submodule.mem_bot] at hy'Mem
  rw [hy'Mem, map_zero] at hy'Eq
  exact hne (hy.symm.trans hy'Eq.symm)

/-- Proper-boundary composite strictness: for any proper cuff subset `I ≠ Finset.univ`,
when `starToSharp I` is surjective on objects, the composite
`(starToSharp I).comp (sharpToR I)` is strict; when `toSharp I` is surjective on objects,
`pants` itself is strict (Theorem 8.5(3), X l.5476–5487, 5645–5691). -/
theorem proper_boundary_composite_strict {S R : DGCat k}
    {pants : S.DGFunctor R} {E : Finset (Fin 3) → DGCat k}
    {placed : ∀ I, (E I).DGFunctor R}
    (B : BoundaryComparison S R pants placed) (I : Finset (Fin 3)) (hI : I ≠ Finset.univ) :
    ((Function.Surjective (B.starToSharp I).obj) →
      ((B.starToSharp I).comp (B.sharpToR I)).IsStrict) ∧
    ((Function.Surjective (B.toSharp I).obj) → pants.IsStrict) :=
  ⟨fun hsurj => (B.independent_axes I).comp hsurj (B.proper_boundary I hI),
    fun hsurj => B.pants_triangle I ▸ (B.toSharp_strict I).comp hsurj (B.proper_boundary I hI)⟩

/-- Full-boundary localized composite strictness and first-jet transport: for any
`LocalizedBoundary B cuff markedJets`, when `L.axisFirstJet` is surjective on objects,
the composite `L.axisFirstJet.comp L.fullFirstJet` is strict, and each marked cuff first
jet is preserved all the way into `L.fullSquare.targetJets` (X l.5483–5487, 5714–5719). -/
theorem localizedBoundary_strict_and_firstJet {ι : Type} {S R : DGCat k}
    {pants : S.DGFunctor R} {E : Finset (Fin 3) → DGCat k}
    {placed : ∀ I, (E I).DGFunctor R}
    {B : BoundaryComparison S R pants placed} {cuff : ι → Fin 3}
    {markedJets : Fin 3 → ι → FirstJet (E Finset.univ)}
    (L : LocalizedBoundary B cuff markedJets) :
    L.axisFirstJet.IsStrict ∧
    L.fullFirstJet.IsStrict ∧
    (Function.Surjective L.axisFirstJet.obj →
      (L.axisFirstJet.comp L.fullFirstJet).IsStrict) ∧
    (∀ i, (markedJets (cuff i) i).PreservedBy (L.fullSquare.targetJets i)
      (((B.fullToSharp Finset.univ).comp (B.sharpToR Finset.univ)).comp L.fullSquare.target)) :=
  ⟨L.axisStrict, L.strict,
    fun hsurj => L.axisStrict.comp hsurj L.strict,
    fun i => ((L.placed_source i).comp (L.fullSquare.preserves i)).comp
      (L.fullSquare.targetLocalization.preserves i)⟩

/-- Strictness propagation and exterior slot retention through a `SewnCofibers`
comparison for a localized full-boundary arrow (X l.8017–8038). -/
theorem sewnCofibers_fullBoundary_strict_and_retains {ι : Type} {S R : DGCat k}
    {pants : S.DGFunctor R} {E : Finset (Fin 3) → DGCat k}
    {placed : ∀ I, (E I).DGFunctor R}
    {B : BoundaryComparison S R pants placed} {cuff : ι → Fin 3}
    {markedJets : Fin 3 → ι → FirstJet (E Finset.univ)}
    (L : LocalizedBoundary B cuff markedJets)
    {F G : DGCat k} {g : F.DGFunctor G}
    (P : SewnCofibers L.fullFirstJet g) :
    g.IsStrict ∧
      ∀ {Z : DGCat k} (slot : Z.DGFunctor F), P.Retains slot →
        ∃ place : Z.DGFunctor P.exterior, place.comp P.exteriorTarget = slot.comp g := by
  refine ⟨P.strict L.strict, ?_⟩
  intro Z slot ⟨place, hplace⟩
  refine ⟨place, ?_⟩
  rw [← P.exterior_square, ← hplace]
  rfl

/-- Summary of the common-cut cofiber and extension-of-scalars quasi-isomorphisms in both
forward and reflected readings (X l.8031–8038). -/
theorem commonCut_cofibers_and_extensions {J E U V : DGCat k}
    (jE : J.DGFunctor E) (jU : J.DGFunctor U) (f : U.DGFunctor V) :
    (∀ e u, ∃ q : Hom
      ((((Bimodule.diagonal E).restrictTarget jE).tensor (replaceLocalLast jU f).cofiber).obj e u)
      ((replaceCutLast jE jU f).cofiber.obj e u), q.QuasiIso) ∧
    (∀ u e, ∃ q : Hom
      ((replaceCutFirst jE jU f).cofiber.obj u e)
      (((replaceLocalFirst jU f).cofiber.tensor (Bimodule.ofFunctor jE)).obj u e), q.QuasiIso) ∧
    (∀ a b, ((extendCutLast jE jU f).app a b).QuasiIso) ∧
    (∀ a b, ((extendCutFirst jE jU f).app a b).QuasiIso) :=
  ⟨replaceCutLast_cofiber jE jU f, replaceCutFirst_cofiber jE jU f,
    extendCutLast_quasiIso jE jU f, extendCutFirst_quasiIso jE jU f⟩

/-- Base-change bridge from a fiberwise simultaneous holonomy splitting to a `TestedCuffCone`
connectivity bound `CohGE 1` (Paper X, l.5606–5644). -/
theorem cuff_split_base_change_and_cone {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]
    (A B : W →ₗ[R] W) (r : W × W →ₗ[R] W)
    (hr : ∀ x, r (A x - x, B x - x) = x) (T : Type) [AddCommGroup T] [Module R T]
    {E : GComplex k} (coneModel : TestedCuffCone E) :
    (∃ s : (T ⊗[R] W) × (T ⊗[R] W) →ₗ[R] (T ⊗[R] W),
      ∀ x, s (A.lTensor T x - x, B.lTensor T x - x) = x) ∧
    E.CohGE 1 :=
  ⟨cuff_split_after_tensor A B r hr T, coneModel.cohGE⟩

/-- Full-boundary transverse gauge, first-jet localization, and cleaved sewing strictness
bridge specialized to `PolygonData` (Foundation #4 Deliverable 4; Paper X, Theorem 8.5,
l.5454–5721, 7954–8038). -/
structure BoundaryComparisonGaugePackage [CharZero k] {G : DerivedGluingTheory k}
    {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}
    (S : VacuumSewing G K pin) where
  /-- The underlying polygon data carrying the four pants boundary comparisons and
  localized first-jet squares. -/
  polygon : PolygonData S

namespace BoundaryComparisonGaugePackage

variable [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
  {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  (P : BoundaryComparisonGaugePackage S)

/-- Theorem 8.5(1): every slot map `jetToSlot e : J_e → E_e` is strict (X l.5454–5470). -/
theorem all_slots_strict (e : Fin 11) : (P.polygon.jetToSlot e).IsStrict :=
  P.polygon.thm_8_5_1 e

/-- Theorem 8.5(2): every classical seam map `classicalToSeam i : S_i → R_i` is strict
(X l.5470–5472). -/
theorem all_seams_strict (i : Fin 8) : (P.polygon.classicalToSeam i).IsStrict :=
  P.polygon.thm_8_5_2 i

/-- Theorem 8.5(3), proper boundary: for every pants `i : Fin 4` and every proper cuff
subset `I ≠ Finset.univ`, `sharpToR I` is strict (X l.5476–5482). -/
theorem all_proper_boundaries_strict (i : Fin 4) (I : Finset (Fin 3)) (hI : I ≠ Finset.univ) :
    ((P.polygon.boundary i).sharpToR I).IsStrict :=
  (P.polygon.boundary i).proper_boundary I hI

/-- Theorem 8.5(3), full boundary: for every pants `i : Fin 4`, the localized full-cuff
arrow `fullFirstJet` and its transverse-axis arrow `axisFirstJet` are strict
(X l.5483–5487, 5714–5719). -/
theorem all_full_boundaries_strict (i : Fin 4) :
    (P.polygon.boundaryFirstJet i).axisFirstJet.IsStrict ∧
      (P.polygon.boundaryFirstJet i).fullFirstJet.IsStrict :=
  ⟨(P.polygon.boundaryFirstJet i).axisStrict, P.polygon.thm_8_5_3 i⟩

/-- On every pants `i : Fin 4`, the full central extension `Ssharp Finset.univ` carries
a nonvanishing degree-one transverse gauge class (X l.5692–5713). -/
theorem all_full_gauges_nonvanishing (i : Fin 4) :
    ∃ a : ((P.polygon.boundary i).Ssharp Finset.univ).Obj,
      ∃ x ∈ (((P.polygon.boundary i).Ssharp Finset.univ).Hom a a).Hδ 1, x ≠ 0 :=
  (P.polygon.boundary i).full_gauge

/-- On every pants `i : Fin 4`, if `toSharp Finset.univ` is surjective on objects, it
cannot be quasi-fully-faithful due to the surviving transverse gauge class. -/
theorem pants_toSharp_not_quasiFullyFaithful (i : Fin 4)
    (hsurj : Function.Surjective ((P.polygon.boundary i).toSharp Finset.univ).obj) :
    ¬ ((P.polygon.boundary i).toSharp Finset.univ).IsQuasiFullyFaithful :=
  boundaryComparison_not_quasiFullyFaithful_toSharp (P.polygon.boundary i) hsurj

/-- On every pants `i : Fin 4`, the marked first-jet denominator at slot `pantsSlot i 0`
is preserved all the way to `(P.polygon.boundaryFirstJet i).fullSquare.targetJets ()`
(X l.5458–5469, 5483–5487). -/
theorem all_boundary_slot_first_jets (i : Fin 4) :
    let L := P.polygon.boundaryFirstJet i
    let B := P.polygon.boundary i
    let place := (P.polygon.slotToCuffs i 0).comp (B.fullToSharp Finset.univ)
    (P.polygon.slotFirstJet (pantsSlot i 0)).PreservedBy (L.fullSquare.targetJets ())
      ((place.comp (B.sharpToR Finset.univ)).comp L.fullSquare.target) :=
  P.polygon.boundary_slot_first_jet i

/-- Both-sided tested cofiber estimates on the localized full-boundary arrow of pants `i`:
every connective right or left test yields `CohGE 1` (X l.5488–5491, 5714–5715). -/
theorem full_boundary_tested_cofibers (i : Fin 4)
    (a : (P.polygon.boundaryFirstJet i).SsharpFirstJet.Obj) :
    (∀ T : (P.polygon.boundaryFirstJet i).SsharpFirstJet.RightModule, T.CohGE 0 →
      (barTensor T ((P.polygon.boundaryFirstJet i).fullFirstJet.leftCofiber a)).CohGE 1) ∧
    (∀ T : (P.polygon.boundaryFirstJet i).SsharpFirstJet.LeftModule, T.CohGE 0 →
      (barTensor ((P.polygon.boundaryFirstJet i).fullFirstJet.rightCofiber a) T).CohGE 1) :=
  ⟨fun T hT => strict_left_test (P.polygon.thm_8_5_3 i) a T hT,
    fun T hT => strict_right_test (P.polygon.thm_8_5_3 i) a T hT⟩

/-- Any sewn seam replacement `SewnCofibers` built over pants `i`'s localized full
boundary yields a strict sewn functor and preserves retained exterior slots
(X l.8017–8038). -/
theorem sewn_full_boundary_strict (i : Fin 4) {F G' : DGCat k} {g : F.DGFunctor G'}
    (Q : SewnCofibers (P.polygon.boundaryFirstJet i).fullFirstJet g) :
    g.IsStrict ∧
      ∀ {Z : DGCat k} (slot : Z.DGFunctor F), Q.Retains slot →
        ∃ place : Z.DGFunctor Q.exterior, place.comp Q.exteriorTarget = slot.comp g :=
  sewnCofibers_fullBoundary_strict_and_retains (P.polygon.boundaryFirstJet i) Q

/-- Any sewn replacement `SewnCofibers` built over the handle map `classicalToHandle`
yields a strict sewn functor (Corollary 8.4 + X l.8034–8038). -/
theorem sewn_handle_strict {F G' : DGCat k} {g : F.DGFunctor G'}
    (Q : SewnCofibers P.polygon.classicalToHandle g) : g.IsStrict :=
  Q.strict P.polygon.cor_8_4

end BoundaryComparisonGaugePackage

end BoundaryComparisonGauge

/-! ### Section 5: Grand Unified Foundation #4 Assembly -/

section UnifiedFoundation4

variable {k : Type} [Field k] [CharZero k]

/-- Grand unified **Geometric Foundation #4** package on a `PolygonData S`, joining:
1. `StageZeroCablePackage` (Proposition 9.2–9.3 + cleaved cable cofiber),
2. `CableReturnEquivariancePackage` (collar return rotation, exchanged-cuff & vacuum
   trace equivalence),
3. `PositiveHandleComparisonPackage` (Corollary 8.4 + zeroth-to-positive handle comparison
   with `MatchedArcs.cableScalarModule`), and
4. `BoundaryComparisonGaugePackage` (Theorem 8.5(1)–(3) + transverse gauge obstruction +
   cleaved sewing strictness). -/
structure PointedHandleFiltrationPackage {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
    {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}
    (S : VacuumSewing G K pin) (Rext E sewCat : DGCat k) where
  /-- The target polygon data for `S`. -/
  polygonData : PolygonData S
  /-- Stage-zero cable and cleaved sewing package built on `polygonData`. -/
  stageZero : StageZeroCablePackage polygonData.cableOrdinaryTests Rext E sewCat
  /-- Agreement of the stage-zero cable module with `polygonData.Rcab`. -/
  stageZeroCableEq : stageZero.cable = polygonData.Rcab
  /-- Collar return rotation, exchanged-cuff, and vacuum trace equivalence package. -/
  returnEquiv : CableReturnEquivariancePackage (k := k)
  /-- Full handle right module receiving `polygonData.afMod` as its zeroth piece. -/
  fullHandle : (CableLegs.category polygonData.cableOrdinaryTests).RightModule
  /-- Zeroth-to-full handle right-module map. -/
  zerothToFull : polygonData.afMod.Hom fullHandle
  /-- Positive cofiber bound `≥ 1` on `zerothToFull`. -/
  positiveCofiberBound : (RightModule.cone zerothToFull).HasRelativeBound 1

namespace PointedHandleFiltrationPackage

variable {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {Rext E sewCat : DGCat k}
  (P : PointedHandleFiltrationPackage S Rext E sewCat)

/-- The positive handle comparison package extracted from `P`. -/
def positiveComparison :
    PositiveHandleComparisonPackage (DGCat.ofAlgebra P.polygonData.SH) P.polygonData.handleAlg :=
  PositiveHandleComparisonPackage.ofPolygonData P.polygonData P.fullHandle
    P.zerothToFull P.positiveCofiberBound

/-- The full-boundary gauge and strictness package extracted from `P`. -/
def boundaryGauge : BoundaryComparisonGaugePackage S :=
  ⟨P.polygonData⟩

/-- **Foundation #4 Master Theorem**: delivers Proposition 9.2–9.3, the vacuum and
exchanged-cuff trace quasi-isomorphisms, Corollary 8.4 (with positive and non-exceptional
graph layer bounds), Theorem 8.5(1)–(3) (with full-boundary transverse gauge classes),
and Theorem 10.6 (connective `N_f`, matched scalar survival in both `fullHandle ⊗^L Rcab`
and `H_δ^0 N_f`, and nonconstant order-zero polygon traces) in a single unified statement. -/
theorem master_pointed_handle_filtration :
    -- (1) Stage-zero cable & sewing bounds (Propositions 9.2–9.3)
    (P.polygonData.Rcab.HasRelativeBound 0 ∧
      (LeftModule.cone P.polygonData.cabUnitMap).HasRelativeBound 0 ∧
      P.stageZero.sewMod.HasRelativeBound 0) ∧
    -- (2) Vacuum & exchanged-cuff trace quasi-isomorphisms
    (P.returnEquiv.traceToVacuum.QuasiIso ∧
      P.returnEquiv.exchangedToVacuum.QuasiIso) ∧
    -- (3) Handle strictness, positive & non-exceptional layers, matched scalar survival
    (P.polygonData.classicalToHandle.IsStrict ∧
      (∀ p n, 0 < p → 2 * p ≤ n → (P.polygonData.layer p n).HasRelativeBound 1) ∧
      Function.Injective (P.positiveComparison.fullHandleScalarMap
        P.polygonData.Rcab P.polygonData.cabUnit P.polygonData.cabUnit_closed
        P.polygonData.cabUnit_deg)) ∧
    -- (4) Theorem 8.5(1)–(3) strictness & full-boundary transverse gauge
    ((∀ e : Fin 11, (P.polygonData.jetToSlot e).IsStrict) ∧
      (∀ i : Fin 8, (P.polygonData.classicalToSeam i).IsStrict) ∧
      (∀ i : Fin 4, (P.polygonData.boundaryFirstJet i).fullFirstJet.IsStrict) ∧
      (∀ i : Fin 4, ∃ a x,
        x ∈ (((P.polygonData.boundary i).Ssharp Finset.univ).Hom a a).Hδ 1 ∧ x ≠ 0)) ∧
    -- (5) Theorem 10.6 & Lemma 10.1
    (P.polygonData.Nf.CohGE 0 ∧
      Function.Injective P.polygonData.cableScal ∧
      Function.Injective P.polygonData.scal ∧
      (∀ (j : Fin 4) (c : k), algebraMap k P.polygonData.Af c ≠ P.polygonData.t j)) :=
  ⟨⟨P.polygonData.prop_9_3.1, P.polygonData.prop_9_3.2, P.stageZero.sewing_bound⟩,
    ⟨P.returnEquiv.traceToVacuum_quasiIso, P.returnEquiv.exchangedToVacuum_quasiIso⟩,
    ⟨P.polygonData.cor_8_4,
      fun p n hp hn => P.polygonData.cor_8_4_positive p n hp hn,
      P.positiveComparison.fullHandleScalarMap_injective
        P.polygonData.Rcab P.polygonData.cabUnit P.polygonData.cabUnit_closed
        P.polygonData.cabUnit_deg P.polygonData.cableResolution⟩,
    ⟨P.boundaryGauge.all_slots_strict,
      P.boundaryGauge.all_seams_strict,
      fun i => (P.boundaryGauge.all_full_boundaries_strict i).2,
      fun i =>
        let ⟨a, x, hx, hne⟩ := P.boundaryGauge.all_full_gauges_nonvanishing i
        ⟨a, x, hx, hne⟩⟩,
    ⟨P.polygonData.thm_10_6_Nf, P.polygonData.cableScal_injective,
      P.polygonData.thm_10_6_injective, fun j c => P.polygonData.t_nonconstant j c⟩⟩

end PointedHandleFiltrationPackage

end UnifiedFoundation4

end ExoticS4.Paper.Handles.PointedHandleFiltrationAssembly
