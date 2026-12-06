/- Standard closed R1 formulas for MM12 (F l.1282; Bar-Natan l.1897–1908). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.BentMorse
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM12

/-!
# Standard-presentation transport for the decorated MM12 components

The closed shaded R1 maps are conjugated by the actual subdivision and relabelling
cylinders. The decorated positive removal and negative insertion retain the dot on
the core, with its minus sign. Bar-Natan's raw decorated MM12 comparison is an
opposite-sign comparison (l.1897–1908); identifying a sign correction with the ETW
oriented normalization is a separate obligation.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle.MovieMove.MM12Transport
open CategoryTheory
open MovieTool.BentMorse
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Close the strand dot with exactly the shifts used by the two decorated R1 maps. -/
def coreDot : (circle (P := P) (k := k)).shiftBy (-1) ⟶ circle.shiftBy 1 :=
  (FoamCat.reindex (noCuts Unit)).map FoamCat.curlCoreDot

/-- The closed dotted cup before changing the bare core's arc labels. -/
def dotCup : (circle (P := P) (k := k)).shiftBy (-1) ⟶ circle.circleObject :=
  (FoamCat.reindex (noCuts Unit)).map FoamCat.curlCore.circleDotCup

/-- The closed dotted cap in the same exact core-circle presentation. -/
def dotCap : (circle (P := P) (k := k)).circleObject ⟶ circle.shiftBy 1 :=
  (FoamCat.reindex (noCuts Unit)).map FoamCat.curlCore.circleDotCap

/-- The decorated positive R1 projection, conjugated by the specified closed cylinders
(F l.1282; Bar-Natan l.1902–1908). -/
theorem positiveProjection_dotDifference :
    (circlePairIso (P := P) (k := k) 0).hom ≫
      (FoamCat.reindex (noCuts Unit)).map (eqToHom FoamCat.posCurl_last.symm) ≫
      (FoamCat.reindex (noCuts Unit)).map FoamCat.positiveCurlProjectionFoam ≫
      (dividedCircleIso 1).inv = dotCap - circle.circleCap ≫ coreDot := by
  simp [circlePairIso, dividedCircleIso, FoamCat.positiveCurlProjectionFoam,
    Functor.map_comp, Functor.map_sub, Category.assoc, dotCap, coreDot,
    reindex_circleCap, circle]

/-- The decorated negative R1 inclusion retains the core-dot correction with a minus
sign after closure and cancellation of both endpoint cylinders. -/
theorem negativeInclusion_dotDifference :
    (dividedCircleIso (P := P) (k := k) (-1)).hom ≫
      (FoamCat.reindex (noCuts Unit)).map FoamCat.negativeCurlInclusionFoam ≫
      (FoamCat.reindex (noCuts Unit)).map (eqToHom FoamCat.negCurl_first) ≫
      (circlePairIso 0).inv = dotCup - coreDot ≫ circle.circleCup := by
  simp [circlePairIso, dividedCircleIso, FoamCat.negativeCurlInclusionFoam,
    Functor.map_comp, Functor.map_sub, Category.assoc, dotCup, coreDot,
    reindex_circleCup, circle]

/-- Closing the dotted cup gives the actual dotted cup of the closed core. -/
theorem dotCup_eq : dotCup (P := P) (k := k) = circle.circleDotCup := by
  exact FoamCat.hom_ext (Matrix.ext fun σ τ => by
    simp [dotCup, circle, FoamCat.reindex, FoamCat.circleDotCup, FoamCat.homMk,
      Web.dotMat, Web.proj, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Web.birthMat, ← mul_assoc, Web.chi_mul_chi, FoamCat.shiftBy,
      FoamCat.curlCore, Web.Adm,
      Web.addCircle, Web.reindex, Equiv.optionCongr, Function.comp_def, FoamCat.circleObject])

/-- Closing the decorated cap gives the actual dotted cap of the closed core. -/
theorem dotCap_eq : dotCap (P := P) (k := k) = circle.circleDotCap := by
  exact FoamCat.hom_ext (Matrix.ext fun σ τ => by
    simp [dotCap, circle, FoamCat.reindex, FoamCat.circleDotCap, FoamCat.homMk,
      Web.dotMat, Web.proj, Matrix.diagonal_mul, Web.deathMat,
      ← mul_assoc, Web.chi_mul_chi, FoamCat.shiftBy,
      FoamCat.curlCore, Web.Adm, Web.addCircle, Web.reindex,
      Equiv.optionCongr, Function.comp_def, FoamCat.circleObject])

end ExoticS4.Gl2.Tangle.MovieMove.MM12Transport
