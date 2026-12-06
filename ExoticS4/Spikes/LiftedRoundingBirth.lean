/-
Consume the placed rounding test at the lifted face objects
(F l.578–586, 692–698, 709–713).
-/
module

public import ExoticS4.Lib.Gluing.LiftedDiskBirth
public import ExoticS4.Spikes.PlacedRoundingBirth

/-! # The dotted rounding test through marked face excision -/

@[expose] public noncomputable section

namespace ExoticS4.Spikes.RoundingBirth

open DGCat Gl2 Gl2.Tangle Gl2.Tangle.FoamCat SphereIndex

variable {k R B : Type} [Field k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R} {X : ClosedSmooth4} {cut : Cut X} {o : X.Orientation}
  {T : ThomModel} {F : FaceTheory k o cut T} {S : cut.Seam} {C : S.ProductCollar}
  (E : MarkedExcision F C) {p : E.bands.Conf}
  (b : S.PieceTangle .pos (E.profile p)) (W : FoamCat P k B)
  (J : DGFunctor (dgCatOn (cx (sphereWeb W))) (E.negative.Cat p))
  (a : SphereIndex → S.PieceTangle .neg (E.profile p)) (t : SphereIndex → F.Link)
  (objects : ∀ i, J.obj i = E.negObj p (a i))
  (read : ∀ i, C.Reading (t i) (E.profile p) (a i) b)

/-- At the actual lifted face objects, the calibrated dotted sphere
retains the exterior class with the product of the two Morse phases
and the dot convention (F l.692–698, 1272–1283). The objects here use the
quantum-normalized sphere presentation. -/
theorem lifted_dotted_phases (M : F.C.RightModule) (L : F.C.LeftModule)
    (cup cap : Bool) (dot : DotConvention)
    (m : (M.obj (F.obj (t source))).H) (x : (L.obj (F.obj (t source))).H) :
    let K := E.liftedNegativePlacement b J a t objects read
    placedPair K M L (i := source) (j := equator) (l := source)
        (if cup then -W.circleCup else W.circleCup)
        (if cap.xor (dot == .dual) then -W.circleDotCap else W.circleDotCap) m x =
      if (cup.xor cap).xor (dot == .dual) then -((barPair M L (F.obj (t source))).mapH₂ m x)
      else (barPair M L (F.obj (t source))).mapH₂ m x :=
  placed_dotted_phases M L W (E.liftedNegativePlacement b J a t objects read) cup cap dot m x

end ExoticS4.Spikes.RoundingBirth
