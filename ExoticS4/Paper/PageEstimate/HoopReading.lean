module

public import ExoticS4.Lib.Gluing.MarkedExcisionReading
public import ExoticS4.Lib.Gluing.MarkedCylinderHom
public import ExoticS4.Lib.Strict.RelativeBankSewing
public import ExoticS4.Paper.PageEstimate.MarkedCollarTest

/-!
# The internal node reading in the marked hoop row

The internal node of the active bank uses the actual lifted band. The three
annuli of (11.1) outside that bank use their identity band.
-/

@[expose] public noncomputable section

namespace ExoticS4.PageCalculation

open DGCat Strict
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
  {o : X.Orientation} {T : ThomModel} {S : cut.Seam}
  {C : S.ProductCollar} {B : MarkedBanks k T C} {F : FaceTheory k o cut T}

local notation "Node" => B.bands.relTensor B.negative B.positive

/-- Read the two signed coefficients of the upper-cap saddle at the actual
lifted node band, in reflected order. The endpoints are the two placed links
with their full lifts (X l.7321–7332, l.7377–7387, F l.245–266, l.943–962). -/
def hoopNodeMap (r : B.Reading F) {s t : F.Link} {p q : B.bands.Conf}
    {a : S.PieceTangle .neg (B.profile p)} {b : S.PieceTangle .pos (B.profile p)}
    {a' : S.PieceTangle .neg (B.profile q)} {b' : S.PieceTangle .pos (B.profile q)}
    (hs : C.Reading s (B.profile p) a b) (ht : C.Reading t (B.profile q) a' b')
    (band : C.BandTangle (B.profile p) (B.profile q)) :
    let A := B.bandObj p q band
    GComplex.Hom
      (((B.negative.homModule (B.negObj p a) (B.negObj q a')).obj A).tensor
        ((B.positive.homModule (B.posObj p b) (B.posObj q b')).obj A))
      (F.C.Hom (F.obj s) (F.obj t)) :=
  let x : (Node).Obj := ⟨p, B.negObj p a, B.posObj p b⟩
  let y : (Node).Obj := ⟨q, B.negObj q a', B.posObj q b'⟩
  (F.C.castHom (r.atEnds _ _ _ _ hs) (r.atEnds _ _ _ _ ht)).comp <|
    (r.functor.map x y).comp <|
      B.bands.relTensorInsert B.negative B.positive x y (B.bandObj p q band)

/-- The saddle reads at bar length zero in the given meridional Reading. This
calculation uses only that Reading, so it precedes the quasi-isomorphism test
for marked sewing (X l.6817–6821, F l.263–266, l.561–574). -/
theorem hoopNodeMap_pair (r : B.Reading F) {s t : F.Link} {p q : B.bands.Conf}
    {a : S.PieceTangle .neg (B.profile p)} {b : S.PieceTangle .pos (B.profile p)}
    {a' : S.PieceTangle .neg (B.profile q)} {b' : S.PieceTangle .pos (B.profile q)}
    (hs : C.Reading s (B.profile p) a b) (ht : C.Reading t (B.profile q) a' b')
    (band : C.BandTangle (B.profile p) (B.profile q))
    (m : ((B.negative.homModule (B.negObj p a) (B.negObj q a')).obj (B.bandObj p q band)).V)
    (l : ((B.positive.homModule (B.posObj p b) (B.posObj q b')).obj (B.bandObj p q band)).V) :
    let x : (Node).Obj := ⟨p, B.negObj p a, B.posObj p b⟩
    let y : (Node).Obj := ⟨q, B.negObj q a', B.posObj q b'⟩
    (hoopNodeMap r hs ht band).f (m ⊗ₜ[k] l) =
      (F.C.castHom (r.atEnds _ _ _ _ hs) (r.atEnds _ _ _ _ ht)).f
        (r.place x y 0 (B.bandObj p q band) m l) :=
  let x : (Node).Obj := ⟨p, B.negObj p a, B.posObj p b⟩
  let y : (Node).Obj := ⟨q, B.negObj q a', B.posObj q b'⟩
  congrArg (F.C.castHom (r.atEnds s p a b hs) (r.atEnds t q a' b' ht)).f
    ((r.place x y).total_pair (B.bandObj p q band) m l)

/-- With the supplied marked sewing reductions, the node Hom is the
transverse-cylinder insertion of `Reading.excision` at the same two ends
(X l.6817–6821, F l.263–266, l.569–586). -/
theorem hoopNodeMap_eq_excision (r : B.Reading F) (reduce : ∀ x y, r.Reduction x y)
    {s t : F.Link} {p q : B.bands.Conf}
    {a : S.PieceTangle .neg (B.profile p)} {b : S.PieceTangle .pos (B.profile p)}
    {a' : S.PieceTangle .neg (B.profile q)} {b' : S.PieceTangle .pos (B.profile q)}
    (hs : C.Reading s (B.profile p) a b) (ht : C.Reading t (B.profile q) a' b')
    (band : C.BandTangle (B.profile p) (B.profile q)) :
    hoopNodeMap r hs ht band = (r.excision reduce).insertAtEnds hs ht band := rfl

variable {R E : DGCat k} {Exterior : Type} [TopologicalSpace Exterior]
  {pt : R.Obj} {vacuum : R.DGFunctor E}
  {read : (s : SurfaceData Exterior) → FramedLift T s → E.Obj}

/-- The outer three-annulus map keeps the other bank fixed. Its Hom map
places the reflected active-bank coefficient beside the identity of the
passive bank before source localization (X l.6803–6819). -/
def MarkedPageCollar.activeBank (H : MarkedPageCollar pt vacuum read)
    (x : (H.left.Cat PUnit.unit).Obj) :
    DGFunctor (H.right.Cat PUnit.unit) H.Local :=
  ((inrFunctor _ _ x).comp
    ((pageBands H.band).bankSewing H.right H.left PUnit.unit)).comp H.localize

/-- At the outer identity band the hooped bank contributes the reflected
saddle and the passive bank contributes its identity (X l.6803–6819). -/
theorem MarkedPageCollar.activeBank_map (H : MarkedPageCollar pt vacuum read)
    (x : (H.left.Cat PUnit.unit).Obj) {u v : (H.right.Cat PUnit.unit).Obj}
    (s : ((H.right.Cat PUnit.unit).Hom u v).V) :
    ((H.activeBank x).map u v).f s =
      (H.localize.map ⟨PUnit.unit, u, x⟩ ⟨PUnit.unit, v, x⟩).f
        (((pageBands H.band).bankSewing H.right H.left PUnit.unit).onTensor
          s ((H.left.Cat PUnit.unit).id x)) := rfl

/-- Compose the actual node reading, the placement in the reflected active
bank, and the three-annulus insertion. The placement identifies the node
Hom with the required shifted active-bank Hom. The second bank carries its
identity (X l.6813–6821, l.7377–7387, F l.251–266). -/
def MarkedPageCollar.hoopSaddleMap (H : MarkedPageCollar pt vacuum read)
    {U : GComplex k} {u v : (H.right.Cat PUnit.unit).Obj}
    (x : (H.left.Cat PUnit.unit).Obj)
    {s t : F.Link} {p q : B.bands.Conf}
    {a : S.PieceTangle .neg (B.profile p)} {b : S.PieceTangle .pos (B.profile p)}
    {a' : S.PieceTangle .neg (B.profile q)} {b' : S.PieceTangle .pos (B.profile q)}
    (r : B.Reading F)
    (hs : C.Reading s (B.profile p) a b) (ht : C.Reading t (B.profile q) a' b')
    (band : C.BandTangle (B.profile p) (B.profile q))
    (diskPlacement : GComplex.Hom U
      (((B.negative.homModule (B.negObj p a) (B.negObj q a')).obj (B.bandObj p q band)).tensor
        ((B.positive.homModule (B.posObj p b) (B.posObj q b')).obj (B.bandObj p q band))))
    (bankPlacement : GComplex.Hom (F.C.Hom (F.obj s) (F.obj t))
      ((H.right.Cat PUnit.unit).Hom u v)) :
    GComplex.Hom U (H.Local.Hom ((H.activeBank x).obj u) ((H.activeBank x).obj v)) :=
  ((H.activeBank x).map u v).comp
    (bankPlacement.comp ((hoopNodeMap r hs ht band).comp diskPlacement))

variable {A : DGCat k}

/-- A closed shifted disk chain yields the tested reflected saddle after its
marked placement. This construction applies to `hoopSaddleMap` and keeps
the source fractions throughout (X l.6833–6839, l.6871–6876). -/
def testedVacuumMovie (v : R.DGFunctor A) {source target : A.Obj} {U : GComplex k}
    (place : GComplex.Hom U (A.Hom target source))
    (s : U.V) (closed : U.d s = 0) (degree : s ∈ U.deg 0 0) (N : R.RightModule) :
    GComplex.Hom (barTensor N (vacuumHom v source)) (barTensor N (vacuumHom v target)) :=
  barMap N (vacuumHomMap v (place.f s)
    ((place.comm_apply s).symm.trans (closed ▸ map_zero place.f)) (place.deg_le _ _ degree))

/-- Sewing commutes on the whole tested bar with the reflected saddle.
In particular arbitrary interior fraction letters and the right test
coefficient remain the same on both sides (X l.6817–6821, l.6833–6839). -/
theorem testedVacuumMovie_sew (v : R.DGFunctor A) (sew : A.DGFunctor E)
    {source target : A.Obj} {U : GComplex k} (place : GComplex.Hom U (A.Hom target source))
    (s : U.V) (closed : U.d s = 0) (degree : s ∈ U.deg 0 0) (N : R.RightModule) :
    (barMap N (vacuumHomComparison v sew target)).comp
        (testedVacuumMovie v place s closed degree N) =
      (testedVacuumMovie (v.comp sew) ((sew.map target source).comp place) s closed degree N).comp
        (barMap N (vacuumHomComparison v sew source)) := by
  let sourceHom := vacuumHom v source
  let targetHom := vacuumHom v target
  let sewnFrom := vacuumHom (v.comp sew) (sew.obj source)
  let sewnTo := vacuumHom (v.comp sew) (sew.obj target)
  let u : (A.Hom target source).V := place.f s
  let saddle (a : R.Obj) : (sourceHom.obj a).V →ₗ[k] (targetHom.obj a).V :=
    (A.compL target source (v.obj a)).flip u
  let saddle' (a : R.Obj) : (sewnFrom.obj a).V →ₗ[k] (sewnTo.obj a).V :=
    (E.compL (sew.obj target) (sew.obj source) (sew.obj (v.obj a))).flip
      ((sew.map target source).f u)
  let before (a : R.Obj) : (sourceHom.obj a).V →ₗ[k] (sewnFrom.obj a).V :=
    (sew.map source (v.obj a)).f
  let after (a : R.Obj) : (targetHom.obj a).V →ₗ[k] (sewnTo.obj a).V :=
    (sew.map target (v.obj a)).f
  refine GComplex.Hom.ext (LinearMap.ext fun z => ?_)
  change barMapV false N after (barMapV false N saddle z) =
    barMapV false N saddle' (barMapV false N before z)
  exact (barMapV_comp false false N after saddle z).trans <|
    (barMapV_congr false N
      (g := fun a => after a ∘ₗ saddle a) (g' := fun a => saddle' a ∘ₗ before a)
      (fun a x => sew.map_comp target source (v.obj a) u x) z).trans <|
    (barMapV_comp false false N saddle' before z).symm

/-- Identify the sewn objects with the two prescribed readings and carry the
same vacuum action across the square (X l.6817–6821, l.6833–6839). -/
theorem testedVacuumMovie_sewAlong (v : R.DGFunctor A) (sew : A.DGFunctor E)
    (w : R.DGFunctor E) (hv : v.comp sew = w)
    {source target : A.Obj} {source' target' : E.Obj}
    (hs : sew.obj source = source') (ht : sew.obj target = target')
    {U : GComplex k} (place : GComplex.Hom U (A.Hom target source))
    (s : U.V) (closed : U.d s = 0) (degree : s ∈ U.deg 0 0) (N : R.RightModule) :
    let marked := (E.castHom ht hs).comp ((sew.map target source).comp place)
    (barMap N (vacuumHomComparisonAlong v sew target w target' hv ht)).comp
        (testedVacuumMovie v place s closed degree N) =
      (testedVacuumMovie w marked s closed degree N).comp
        (barMap N (vacuumHomComparisonAlong v sew source w source' hv hs)) := by
  cases hv
  cases hs
  cases ht
  exact testedVacuumMovie_sew v sew place s closed degree N

/-- The saddle square for the actual lifted page endpoints. The local
arrow is obtained from `hoopSaddleMap` when its bank endpoints are the
restrictions of the two links (X l.6813–6821, l.6833–6839). -/
theorem MarkedPageCollar.testSaddle_sew (H : MarkedPageCollar pt vacuum read)
    (s t : SurfaceData Exterior) (ls : FramedLift T s) (lt : FramedLift T t)
    (hs : H.annuli.HasEmptyStrips s ls) (ht : H.annuli.HasEmptyStrips t lt)
    {U : GComplex k}
    (place : GComplex.Hom U (H.Local.Hom
      (H.localize.obj (H.bankPair t lt)) (H.localize.obj (H.bankPair s ls))))
    (a : U.V) (closed : U.d a = 0) (degree : a ∈ U.deg 0 0) (N : R.RightModule) :
    let marked := (E.castHom (H.sew_link t lt ht) (H.sew_link s ls hs)).comp
      ((H.sew.map (H.localize.obj (H.bankPair t lt)) (H.localize.obj (H.bankPair s ls))).comp place)
    (barMap N (H.compareParallel t lt ht)).comp
        (testedVacuumMovie H.vacuum place a closed degree N) =
      (testedVacuumMovie vacuum marked a closed degree N).comp
        (barMap N (H.compareParallel s ls hs)) :=
  testedVacuumMovie_sewAlong H.vacuum H.sew vacuum H.sew_vacuum
    (H.sew_link s ls hs) (H.sew_link t lt ht) place a closed degree N

end ExoticS4.PageCalculation
