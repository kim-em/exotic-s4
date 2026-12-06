/-
Length-zero placement of a local cup at the actual lifted cut tangles
(F l.254–266, 578–586, 692–698, 1272–1283).
-/
module

public import ExoticS4.Lib.Gluing.MarkedCylinderHom
public import ExoticS4.Lib.Strict.RelativeBank
public import ExoticS4.Lib.Gl2.Tangle.Movie.Reduction
public import ExoticS4.Lib.Gl2.Tangle.Shift

/-!
# Placing a disk birth across two lifted ends

The local foam cup acts in the negative bank while the positive bank
and the joining band are stationary. Its relative insertion has the
same coefficient on both sides of the two-sided cap bar.
-/

@[expose] public noncomputable section

namespace ExoticS4.MarkedExcision

open DGCat Strict

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
  {o : X.Orientation} {T : ThomModel} {S : cut.Seam}
  {F : FaceTheory k o cut T} {C : S.ProductCollar} (E : MarkedExcision F C)

/-- Place an arrow supported on the negative bank at two actual lifted
ends with identical joining profiles and positive banks
(F l.254–266, 578–586). -/
def placeNegative {s t : F.Link} {p : E.bands.Conf}
    {a a' : S.PieceTangle .neg (E.profile p)} {b : S.PieceTangle .pos (E.profile p)}
    (hs : C.Reading s (E.profile p) a b) (ht : C.Reading t (E.profile p) a' b) :
    GComplex.Hom ((E.negative.Cat p).Hom (E.negObj p a) (E.negObj p a'))
      (F.C.Hom (F.obj s) (F.obj t)) :=
  (F.C.castHom (E.compare_obj _ _ _ _ hs) (E.compare_obj _ _ _ _ ht)).comp
    ((E.compare.map (E.readingObj p a b) (E.readingObj p a' b)).comp
      (DGBicat.negativeBankMap E.negative E.positive (E.posObj p b) (E.negObj p a) (E.negObj p a')))

end ExoticS4.MarkedExcision

namespace ExoticS4.MarkedExcision

open CategoryTheory Gl2 Gl2.Tangle DGCat

variable {k R : Type} [Field k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R} {B : Type}

/-- The full dg Hom of a crossingless exterior before and after adding
a bare circle. Both objects retain their original shift (F l.1196–1200). -/
def birthDisk (W : FoamCat P k B) : DGCat k :=
  FoamCat.dgCatOn (fun b : Bool => Cx.single (if b then W.circleObject else W) 0)

/-- Read the canonical birth chain map using a quantum shift on its target. -/
def birthMapToShift (W : FoamCat P k B) :
    Cx.single W 0 ⟶ (FoamCat.shiftCx (-1)).obj (Cx.single W.circleObject 0) :=
  W.birthMap ≫ eqToHom (Cx.map_single (FoamCat.shiftFunctor P k B (-1)) W.circleObject 0).symm

/-- The ordinary Morse cup between the unshifted local tangles. The stored
quantum degree is `-1`, as in the signed birth evaluator (F l.1272–1283). -/
def birthLetter (W : FoamCat P k B) : ((birthDisk W).Hom false true).V :=
  FoamCat.homIncl _ _ (-1) (birthMapToShift W).f

theorem birthLetter_closed (W : FoamCat P k B) :
    ((birthDisk W).Hom false true).d (birthLetter W) = 0 :=
  FoamCat.homIncl_closed (-1) (birthMapToShift W)

theorem birthLetter_deg (W : FoamCat P k B) :
    birthLetter W ∈ ((birthDisk W).Hom false true).deg 0 (-1) :=
  FoamCat.homIncl_deg (-1) (birthMapToShift W)

section Placement

variable {X : ClosedSmooth4} {cut : Cut X} {o : X.Orientation}
  {T : ThomModel} {S : cut.Seam} {F : FaceTheory k o cut T}
  {C : S.ProductCollar} (E : MarkedExcision F C)
  {s t : F.Link} {p : E.bands.Conf}
  {a a' : S.PieceTangle .neg (E.profile p)} {b : S.PieceTangle .pos (E.profile p)}
  (hs : C.Reading s (E.profile p) a b) (ht : C.Reading t (E.profile p) a' b)
  (W : FoamCat P k B) (J : DGFunctor (birthDisk W) (E.negative.Cat p))
  (emptyObj : J.obj false = E.negObj p a) (circleObj : J.obj true = E.negObj p a')

/-- The geometric bank placement, followed by the stationary joining-band
insertion, lands in the Hom of the actual lifted ends (F l.578–586, 692–698). -/
def birthPlacement :
    GComplex.Hom ((birthDisk W).Hom false true) (F.C.Hom (F.obj s) (F.obj t)) :=
  (E.placeNegative hs ht).comp
    (((E.negative.Cat p).castHom emptyObj circleObj).comp (J.map false true))

/-- The birth uses the actual foam matrix in the common face category,
with the original phase represented as a scalar (F l.578–586, 1272–1283). -/
def placedBirth (phase : k) : (F.C.Hom (F.obj s) (F.obj t)).H :=
  (E.birthPlacement hs ht W J emptyObj circleObj).mapH
    (phase • ((birthDisk W).Hom false true).cls (birthLetter W) (birthLetter_closed W))

/-- The placed class retains both degrees of the local Morse arrow
(F l.1200, 1272–1283). -/
theorem placedBirth_deg (phase : k) :
    E.placedBirth hs ht W J emptyObj circleObj phase ∈ (F.C.Hom (F.obj s) (F.obj t)).Hdeg 0 (-1) :=
  (E.birthPlacement hs ht W J emptyObj circleObj).mapH_mem_Hdeg
    (Submodule.smul_mem _ _ (((birthDisk W).Hom false true).cls_mem_Hdeg
      (birthLetter_closed W) (birthLetter_deg W)))

/-- The two cap actions on the same placed disk give identical bar classes,
with the same scalar even for nonrepresentable exterior caps (F l.692–698).
The comparison uses the signed length-one word, with both exterior classes
retained. -/
theorem placedBirth_balance (phase : k) (M : F.C.RightModule) (L : F.C.LeftModule)
    (m : (M.obj (F.obj t)).H) (x : (L.obj (F.obj s)).H) :
    (barPair M L (F.obj t)).mapH₂ m
        ((L.act (F.obj s) (F.obj t)).mapH₂
          (E.placedBirth hs ht W J emptyObj circleObj phase) x) =
      (barPair M L (F.obj s)).mapH₂
        ((M.act (F.obj s) (F.obj t)).mapH₂ m
          (E.placedBirth hs ht W J emptyObj circleObj phase)) x :=
  barPair_balance M L m (E.placedBirth hs ht W J emptyObj circleObj phase) x

/-- A nonzero balanced disk pairing detects any discrepancy between two
independently chosen phases (F l.692–698, 1272–1283). -/
theorem placedBirth_balance_iff_phase_eq (phaseNeg phasePos : k)
    (M : F.C.RightModule) (L : F.C.LeftModule)
    (m : (M.obj (F.obj t)).H) (x : (L.obj (F.obj s)).H)
    (nonzero : (barPair M L (F.obj t)).mapH₂ m
      ((L.act (F.obj s) (F.obj t)).mapH₂ (E.placedBirth hs ht W J emptyObj circleObj 1) x) ≠ 0) :
    (barPair M L (F.obj t)).mapH₂ m
        ((L.act (F.obj s) (F.obj t)).mapH₂
          (E.placedBirth hs ht W J emptyObj circleObj phaseNeg) x) =
      (barPair M L (F.obj s)).mapH₂
        ((M.act (F.obj s) (F.obj t)).mapH₂ m
          (E.placedBirth hs ht W J emptyObj circleObj phasePos)) x ↔ phaseNeg = phasePos := by
  have balance := E.placedBirth_balance hs ht W J emptyObj circleObj (1 : k) M L m x
  simp only [placedBirth, map_smul, LinearMap.smul_apply, one_smul] at balance nonzero ⊢
  rw [← balance]
  exact (smul_left_injective k nonzero).eq_iff

end Placement

end ExoticS4.MarkedExcision
