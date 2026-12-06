module

public import ExoticS4.Lib.Gluing.MarkedExcisionReading
public import ExoticS4.Lib.Gluing.ReflectedBankStack
public import ExoticS4.Paper.Sewing.KnotCapBoundary

/-!
# Knot-cap evaluation through marked excision

For cap coefficients presented in a marked relative Hom, apply the signed
word reading, then evaluate the independent face Hom. Composition gives the
pre-handle balance. The terminal positive coefficient uses the same
splitting-surface evaluation and the geometrically marked vacuum
(F l.554–576, 692–713, X l.3613–3619, 3758–3763).
-/

@[expose] public noncomputable section

namespace ExoticS4.Sewing

open DGCat Strict TensorProduct Cut.Seam.ProductCollar

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
  {o : X.Orientation} {Th : ThomModel} {seam : cut.Seam} {C : seam.ProductCollar}
  {face : FaceTheory k o cut Th}
  (exc : MarkedExcision face C)
  {D : DGCat k} (eval : DGFunctor face.C D)

local notation "A" => exc.bands.relTensor exc.negative exc.positive
local notation "E" => exc.compare.comp eval

variable {T J S : DGCat k}

/-- The band index for the reflected appending uses the reversed order of
the two actual foot charts, with their original framed lifted readings
(F l.692–713, 1515–1545, X l.3613–3619). -/
theorem reflectedFootIndex {p q r : exc.bands.Conf}
    {a : C.BandTangle (exc.profile p) (exc.profile q)}
    {b : C.BandTangle (exc.profile q) (exc.profile r)}
    {ab : C.BandTangle (exc.profile p) (exc.profile r)}
    (stack : C.Stacks a b ab)
    (ha : C.BandRegular (a.surface.pullback C.reverseBand))
    (hb : C.BandRegular (b.surface.pullback C.reverseBand))
    (hab : C.BandRegular (ab.surface.pullback C.reverseBand)) :
    exc.bands.mulObj (exc.bandObj r q (b.reflect hb)) (exc.bandObj q p (a.reflect ha)) =
      exc.bandObj r p (ab.reflect hab) :=
  exc.band_stack (stack.reflected (a.read_reflect ha) (b.read_reflect hb) (ab.read_reflect hab))

section Placed

variable {B : DGCat k} (read : DGFunctor B D)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate a placed kernel in the independent Hom, retaining both exterior
actions. This applies to a single comparison for each incident piece
(X l.3244–3272, 3613–3619). -/
def evaluatePlacedKernel (a : DGFunctor T B) (b : DGFunctor S B) {P : Bimodule T S}
    (place : P.Hom ((Bimodule.ofFunctor a).restrictTarget b)) :
    P.Hom ((Bimodule.ofFunctor (a.comp read)).restrictTarget (b.comp read)) where
  app x y := (read.map (a.obj x) (b.obj y)).comp (place.app x y)
  natural_right x x' y z f :=
    (congrArg (read.map (a.obj x) (b.obj y)).f (place.natural_right x x' y z f)).trans
      (read.map_comp (a.obj x) (a.obj x') (b.obj y) ((a.map x x').f f) ((place.app x' y).f z))
  natural_left x y y' f z :=
    (congrArg (read.map (a.obj x) (b.obj y')).f (place.natural_left x y y' f z)).trans
      (read.map_comp (a.obj x) (b.obj y) (b.obj y') ((place.app x y).f z) ((b.map y y').f f))

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the last positive piece with its boundary reflected into the
same splitting-surface category as the compression. The given placement
reads the positive coefficient against the collared empty tangle
(F l.607–610, X l.3613–3619, 3758–3763). -/
def evaluatePlacedPositive (s : DGFunctor S B) (vac : B.Obj) {M : S.RightModule}
    (place : M.Hom (s.restrictRight (B.coyoneda vac))) :
    M.Hom ((s.comp read).restrictRight (D.coyoneda (read.obj vac))) where
  app b := (read.map (s.obj b) vac).comp (place.app b)
  natural b b' f m :=
    (congrArg (read.map (s.obj b) vac).f (place.natural b b' f m)).trans
      (read.map_comp (s.obj b) (s.obj b') vac ((s.map b b').f f) ((place.app b').f m))

/-- The terminal product piece has an explicit positive evaluation, with
the identity read at the marked vacuum (X l.3613–3619, 3775–3777). -/
theorem evaluatePlacedPositive_id (vac : B.Obj) :
    let positive := evaluatePlacedPositive read (DGFunctor.id B) vac
      ((DGFunctor.id B).coyonedaMap vac)
    (positive.app vac).f (B.id vac) = D.id (read.obj vac) :=
  read.map_id vac

/-- Paste the two evaluated kernels and contract with the positive cap
at the same splitting-surface evaluation (X l.3758–3763). The placed Hom
model can have boundary. -/
def knotCapPairOfPlacement (t : DGFunctor T B) (j : DGFunctor J B) (s : DGFunctor S B)
    (vac : B.Obj) {P : Bimodule T J} {Q : Bimodule J S} {M : S.RightModule}
    (p : P.Hom ((Bimodule.ofFunctor t).restrictTarget j))
    (q : Q.Hom ((Bimodule.ofFunctor j).restrictTarget s))
    (pos : M.Hom (s.restrictRight (B.coyoneda vac))) :
    ((P.tensor Q).tensorRight M).Hom
      ((t.comp read).restrictRight (D.coyoneda (read.obj vac))) :=
  knotCapPairFromBoundary (s.comp read) (t.comp read) (read.obj vac)
    (CompressionBoundaryReading.ofHom (t.comp read) (j.comp read) (s.comp read)
      (evaluatePlacedKernel read t j p) (evaluatePlacedKernel read j s q))
    (evaluatePlacedPositive read s vac pos)

end Placed

/-- The positive product unit is the identity at the evaluation of the
actual empty link of the independent face (F l.607–610, X l.3775–3777). -/
theorem evaluatePlacedPositive_marked_id :
    let vac := exc.vacuum
    let positive := evaluatePlacedPositive E (DGFunctor.id A) vac
      ((DGFunctor.id A).coyonedaMap vac)
    let mark := congrArg eval.obj exc.compare_vacuum
    (D.castHom mark mark).f ((positive.app vac).f ((A).id vac)) =
      D.id (eval.obj face.vacObj) :=
  (congrArg (D.castHom _ _).f (evaluatePlacedPositive_id E exc.vacuum)).trans
    (D.castHom_id_obj _)

/-- Evaluate two pre-handle kernels and the positive cap through a common
marked Hom presentation. The torus stays contravariant, the splitting
surface has the two opposite variances, and the entire outer coend is
contracted by co-Yoneda (X l.3758–3763). -/
def knotCapPairOfExcision (t : DGFunctor T A) (j : DGFunctor J A) (s : DGFunctor S A)
    {P : Bimodule T J} {Q : Bimodule J S} {M : S.RightModule}
    (p : P.Hom ((Bimodule.ofFunctor t).restrictTarget j))
    (q : Q.Hom ((Bimodule.ofFunctor j).restrictTarget s))
    (pos : M.Hom (s.restrictRight ((A).coyoneda exc.vacuum))) :
    ((P.tensor Q).tensorRight M).Hom
      ((t.comp E).restrictRight (D.coyoneda ((E).obj exc.vacuum))) :=
  knotCapPairOfPlacement E t j s exc.vacuum p q pos

end ExoticS4.Sewing

namespace ExoticS4.MarkedBanks

open DGCat Strict

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
  {o : X.Orientation} {Th : ThomModel} {seam : cut.Seam} {C : seam.ProductCollar}
  {B : MarkedBanks k Th C} {face : FaceTheory k o cut Th}
  (r : B.Reading face) {D : DGCat k} (eval : DGFunctor face.C D)

local notation "A" => B.bands.relTensor B.negative B.positive
local notation "M(" x "," y ")" => B.negative.homModule (x).2.1 (y).2.1
local notation "L(" x "," y ")" => B.positive.homModule (x).2.2 (y).2.2

/-- Both signed collar absorptions survive evaluation of the independent
face, along with each internal differential. The two foot indices can
differ and none of the three inputs needs to be closed
(F l.554–576, X l.3613–3619, 3758–3763). -/
theorem Reading.evaluatedCrossing_d (x y : (A).Obj)
    {a b : (B.bands.Cat x.1 y.1).Obj}
    (m : ((M(x,y)).obj b).V) (f : ((B.bands.Cat x.1 y.1).Hom a b).V)
    (l : ((L(x,y)).obj a).V) :
    let value := (eval.map (r.obj x) (r.obj y)).f
    let e := r.place x y
    (D.Hom (eval.obj (r.obj x)) (eval.obj (r.obj y))).d (value (e.crossing m f l)) =
      value (e 0 b m ((L(x,y)).actL a b f l)) -
      value (e 0 a ((M(x,y)).actR a b m f) l) -
      value (e.crossing (((M(x,y)).obj b).d m) f l) -
      value (e.crossing (((M(x,y)).obj b).sgn m) (((B.bands.Cat x.1 y.1).Hom a b).d f) l) -
      value (e.crossing (((M(x,y)).obj b).sgn m) (((B.bands.Cat x.1 y.1).Hom a b).sgn f)
        (((L(x,y)).obj a).d l)) := by
  simp only [← map_sub, ← (eval.map (r.obj x) (r.obj y)).comm_apply,
    (r.place x y).crossing_d (r.differential x y)]

end ExoticS4.MarkedBanks
