module

public import ExoticS4.Lib.Gl2.Tangle.Morse
public import ExoticS4.Lib.Gl2.Tangle.Quantum
public import ExoticS4.Lib.Gl2.Tangle.Dual
public import ExoticS4.Lib.Gl2.Tangle.CxDual
public import ExoticS4.Paper.PageEstimate.HoopReading

/-! # The reflected disk saddle of the hoop calculation -/

@[expose] public noncomputable section

namespace ExoticS4.PageCalculation

open CategoryTheory Gl2 Gl2.Tangle

variable {k R W : Type} [Field k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

set_option backward.isDefEq.respectTransparency false

/-- The disk Hom for the reflected saddle. The chosen ordered disk web
and its surgery carry the shifts in the crossing differential
(X l.7377–7387, F l.245–250, l.1272–1283). -/
abbrev reflectedHoopDisk (D : FoamCat P k W) (a b : D.E) : GComplex k :=
  FoamCat.homComplex
    (Cx.dual FoamCat.dualFunctor (Cx.single (D.surgery a b) 0))
    (Cx.dual FoamCat.dualFunctor (Cx.single D 0))

/-- The local saddle is the opposite chain map of the actual foam
saddle matrix, with its chosen integral sign retained
(X l.7377–7387, F l.245–250, l.1279–1283). -/
def reflectedHoopSaddle (D : FoamCat P k W) {a b : D.E} (h : a ≠ b) (ε : ℤˣ) :
    (reflectedHoopDisk D a b).V :=
  FoamCat.matrixIncl _ _
    (Cx.dualHom FoamCat.dualFunctor (Cx.smulMap (((ε : ℤ) : k)) (D.saddleMap h))).f

/-- The reflected saddle is closed with the shifts already built into the
two disk terms (X l.7377–7387, F l.1279–1283). -/
theorem reflectedHoopSaddle_closed (D : FoamCat P k W) {a b : D.E} (h : a ≠ b) (ε : ℤˣ) :
    (reflectedHoopDisk D a b).d (reflectedHoopSaddle D h ε) = 0 :=
  (FoamCat.matrixIncl_d _ _ _).trans
    ((congrArg (FoamCat.matrixIncl _ _)
      (Cx.Hom.closed (k := k)
        (Cx.dualHom FoamCat.dualFunctor (Cx.smulMap (((ε : ℤ) : k)) (D.saddleMap h))))).trans
      (map_zero _))

/-- The local saddle between the shifted disk objects acts in bidegree
`(0, 0)` (X l.6874–6876, l.7377–7387, F l.1279–1283). -/
theorem reflectedHoopSaddle_deg (D : FoamCat P k W) {a b : D.E} (h : a ≠ b) (ε : ℤˣ) :
    reflectedHoopSaddle D h ε ∈ (reflectedHoopDisk D a b).deg 0 0 :=
  FoamCat.matrixIncl_homog _ _ _ _
    (Cx.dualHom FoamCat.dualFunctor (Cx.smulMap (((ε : ℤ) : k)) (D.saddleMap h))).deg

/-- Use the actual closed disk saddle in the reflected test after its
marked placement. Use `MarkedPageCollar.hoopSaddleMap` for the node and
the three outer annuli (X l.6813–6821, l.6833–6839, l.7377–7387). -/
def testedReflectedHoop (D : FoamCat P k W) {a b : D.E} (h : a ≠ b) (ε : ℤˣ)
    {A E : DGCat k} (vacuum : A.DGFunctor E) {source target : E.Obj}
    (place : GComplex.Hom (reflectedHoopDisk D a b) (E.Hom target source))
    (N : A.RightModule) :
    GComplex.Hom (DGCat.barTensor N (vacuumHom vacuum source))
      (DGCat.barTensor N (vacuumHom vacuum target)) :=
  testedVacuumMovie vacuum place (reflectedHoopSaddle D h ε)
    (reflectedHoopSaddle_closed D h ε) (reflectedHoopSaddle_deg D h ε) N

end ExoticS4.PageCalculation
