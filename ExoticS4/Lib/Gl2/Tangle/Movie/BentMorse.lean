/- Bent R1 and Morse endpoints (F l.1272–1283; Bar-Natan §8.3, Figure 13). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Bent
public import ExoticS4.Lib.Gl2.Tangle.Morse
public import ExoticS4.Lib.Gl2.Tangle.Shift
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.One

/-!
# Closed curls and turned saddles

These are specified closures of the standard shaded R1 and saddle maps. The
cylinders remove the redundant strand arc before closing it, so the surviving
object is one bare circle. Both choices of retained cut are given for saddles.
These presentations do not assert the geometric completeness of MM11–MM15.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle.MovieTool.BentMorse
open CategoryTheory Equiv
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Close every cut of a presented web. -/
def noCuts (C : Type) : Empty ↪ C := ⟨Empty.elim, fun e => nomatch e⟩

/-- Closing cuts commutes with the undotted cup, with exactly its raw grading. -/
theorem reindex_circleCup {C D : Type} (f : D ↪ C) (X : FoamCat P k C) :
    (FoamCat.reindex f).map X.circleCup = ((FoamCat.reindex f).obj X).circleCup := by
  apply FoamCat.hom_ext
  ext σ τ
  simp [FoamCat.reindex, FoamCat.circleCup, FoamCat.homMk, Web.birthMat, Web.proj,
    Matrix.diagonal_mul, Web.reindex_adm, FoamCat.shiftBy, ← mul_assoc, Web.chi_mul_chi, and_assoc,
    and_left_comm, and_comm]

/-- Closing cuts also commutes with the undotted cap. -/
theorem reindex_circleCap {C D : Type} (f : D ↪ C) (X : FoamCat P k C) :
    (FoamCat.reindex f).map X.circleCap = ((FoamCat.reindex f).obj X).circleCap := by
  apply FoamCat.hom_ext
  ext σ τ
  simp only [FoamCat.reindex, Web.proj, FoamCat.circleObject, Int.reduceNeg,
    FoamCat.circleCap, FoamCat.homMk, Web.reindex_adm, Web.addCircle_adm,
    Set.mem_range, not_exists, Matrix.diagonal_mul, Web.deathMat, ← mul_assoc,
    Web.chi_mul_chi, and_assoc, Units.mul_left_inj]
  by_cases h : σ ∘ some = τ
  all_goals simp_all only [Function.comp_def, Web.bdIn, Web.addCircle,
    Function.Embedding.trans_apply, Function.Embedding.some_apply,
    optionCongr_apply, Option.map_some, Web.bdOut, and_true, and_false]
  apply Web.chi_congr
  simp only [← h]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.1⟩⟩

/-- The bare closed core of the standard R1 strand. -/
def circle : FoamCat P k Empty := (FoamCat.reindex (noCuts Unit)).obj FoamCat.curlCore

/-- The surviving circle still carrying the redundant arc of the standard curl. -/
def dividedCircle : FoamCat P k Empty :=
  (FoamCat.reindex (noCuts Unit)).obj FoamCat.curlStrand

/-- The oriented resolution of the closed curl, with its second bare circle. -/
def circlePair : FoamCat P k Empty :=
  (FoamCat.reindex (noCuts Unit)).obj FoamCat.curlCircle

/-- The actual cylinder from the bare closed core to the divided circle. -/
def dividedCircleIso (n : ℤ) :
    (circle (P := P) (k := k)).shiftBy n ≅ dividedCircle.shiftBy n :=
  (FoamCat.reindex (noCuts Unit)).mapIso (FoamCat.curlStrandIso n)

/-- The actual relabelling cylinder from two bare circles to the oriented resolution. -/
def circlePairIso (n : ℤ) :
    (circle (P := P) (k := k)).circleObject.shiftBy n ≅ circlePair.shiftBy n :=
  (FoamCat.reindex (noCuts Unit)).mapIso (FoamCat.curlCircleIso n)

/-- The closed standard positive R1 inclusion is precisely an undotted cup in
bare-core coordinates; the surviving strand and oriented resolution cylinders cancel. -/
theorem positiveInclusion_cup :
    (dividedCircleIso (P := P) (k := k) 1).hom ≫
      (FoamCat.reindex (noCuts Unit)).map FoamCat.positiveCurlInclusionFoam ≫
      (FoamCat.reindex (noCuts Unit)).map (eqToHom FoamCat.posCurl_last) ≫
      (circlePairIso 0).inv = circle.circleCup := by
  simp [dividedCircleIso, circlePairIso, FoamCat.positiveCurlInclusionFoam,
    Functor.map_comp, Category.assoc, reindex_circleCup, circle]

/-- The closed standard negative R1 projection is the undotted cap in the same
coordinates. This is the map-level dictionary for the upward MM12 formula. -/
theorem negativeProjection_cap :
    (circlePairIso (P := P) (k := k) 0).hom ≫
      (FoamCat.reindex (noCuts Unit)).map FoamCat.negativeCurlProjectionFoam ≫
      (dividedCircleIso (-1)).inv = circle.circleCap := by
  simp [dividedCircleIso, circlePairIso, FoamCat.negativeCurlProjectionFoam,
    FoamCat.negCurl_first, Functor.map_comp, Category.assoc, reindex_circleCap, circle]

/-- Canonical empty presentation, with a specified shift. -/
def empty (n : ℤ) : FoamCat P k Empty :=
  ⟨Empty, ⟨1, Function.Embedding.refl Empty⟩, n⟩

/-- Canonical circle presentation used by cup/cap movie clips. -/
def bareCircle (n : ℤ) : FoamCat P k Empty := (empty 0).withCircle n

/-- Match the closed core's single arc to the newborn circle arc. -/
def circleArc : Unit ≃ Option Empty where
  toFun _ := none
  invFun _ := ()
  left_inv _ := rfl
  right_inv x := match x with | none => rfl | some e => nomatch e

/-- The core closure and a newborn bare circle differ by an explicit renaming. -/
def bareCircleIso (n : ℤ) :
    (circle (P := P) (k := k)).shiftBy n ≅ bareCircle n :=
  (FoamCat.relabelIso (circle.shiftBy n) circleArc).trans
    (eqToIso (congrArg (fun W : Web Empty (Option Empty) =>
      (⟨Option Empty, W, (0 : ℤ) + n⟩ : FoamCat P k Empty))
      (Web.ext (Equiv.ext (fun x => match x with
        | none => rfl | some e => nomatch e))
        (Function.Embedding.ext (fun e => nomatch e)))))

/-- Canonical pair of bare circles in the same arc type as the MM12 clips. -/
def barePair (n : ℤ) : FoamCat P k Empty := (bareCircle 0).withCircle n

/-- The closed oriented resolution is the canonical bare pair, via actual cylinders. -/
def barePairIso (n : ℤ) :
    (circlePair (P := P) (k := k)).shiftBy n ≅ barePair n :=
  (circlePairIso n).symm.trans
    ((FoamCat.relabelIso (circle.circleObject.shiftBy n) (Equiv.optionCongr circleArc)).trans
      (eqToIso (congrArg (fun W : Web Empty (Option (Option Empty)) =>
        (⟨Option (Option Empty), W, (0 : ℤ) + n⟩ : FoamCat P k Empty))
        (Web.ext (Equiv.ext (fun x => match x with
          | none => rfl | some none => rfl | some (some e) => nomatch e))
          (Function.Embedding.ext (fun e => nomatch e))))))

/-- Close the actual signed standard R1 complex, retaining its two terms. -/
def closedCurl (positive : Bool) : Cx (FoamCat P k Empty) :=
  (Cx.map (FoamCat.reindex (noCuts Unit))).obj
    (if positive then FoamCat.posCurl else FoamCat.negCurl)

/-- The framed shift of the surviving closed circle (F l.1282). -/
def curlShift (positive : Bool) : ℤ := if positive then 1 else -1

/-- Select the existing explicit signed R1 contraction. -/
def localCurlEquiv : (positive : Bool) →
    Cx.HEquiv (if positive then FoamCat.posCurl else FoamCat.negCurl)
      (Cx.single ((FoamCat.curlStrand (P := P) (k := k)).shiftBy (curlShift positive)) 0)
  | false => FoamCat.reidemeisterOneNeg
  | true => FoamCat.reidemeisterOnePos

/-- Both signed closed R1 endpoints contract to a specified bare circle.
No endpoint cylinder, inclusion, projection or homotopy is supplied by the caller. -/
def closedCurlEquiv (positive : Bool) :
    Cx.HEquiv (closedCurl (P := P) (k := k) positive)
      (Cx.single (circle.shiftBy (curlShift positive)) 0) :=
  ((localCurlEquiv positive).map (FoamCat.reindex (noCuts Unit))).trans
    ((Cx.HEquiv.ofIso (eqToIso (Cx.map_single (FoamCat.reindex (noCuts Unit)) _ 0))).trans
      (Cx.HEquiv.ofIso (Cx.singleIso (dividedCircleIso (curlShift positive)).symm 0)))

/-- The round trip of each closed standard curl has coefficient +1 in both pigment states. -/
theorem closedCurl_coefficient (positive s : Bool) :
    FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s)
      ((closedCurlEquiv (P := P) (k := k) positive).inv ≫
        (closedCurlEquiv positive).hom) = 1 :=
  (FoamCat.movieCoefficient_homotopic (closedCurlEquiv positive).inv_hom () ()
    (fun _ => s) (fun _ => s) (fun _ => rfl) (fun _ => rfl)).trans
      (FoamCat.movieCoefficient_identity (circle.shiftBy (curlShift positive)) 0 _
        (fun _ _ => rfl))

/-- Closed R1 contraction with exactly the newborn-circle presentation as survivor. -/
def closedCurlToBare (positive : Bool) :
    Cx.HEquiv (closedCurl (P := P) (k := k) positive)
      (Cx.single (bareCircle (curlShift positive)) 0) :=
  (closedCurlEquiv positive).trans
    (Cx.HEquiv.ofIso (Cx.singleIso (bareCircleIso (curlShift positive)) 0))

/-- Retain one cut of the elementary Morse saddle. The other strand is turned closed. -/
def saddleSource (split b : Bool) : FoamCat P k Unit :=
  (FoamCat.reindex (Bent.cut b)).obj
    (if split then FoamCat.swapArcs else FoamCat.twoArcs)

/-- The exact other endpoint, including the saddle's raw quantum shift +1. -/
def saddleTarget (split b : Bool) : FoamCat P k Unit :=
  (FoamCat.reindex (Bent.cut b)).obj
    (if split then FoamCat.swapArcs.surgery false true
      else FoamCat.twoArcs.surgery false true)

/-- The explicit saddle matrix in each of the four turned presentations. -/
def saddle (split b : Bool) : saddleSource (P := P) (k := k) split b ⟶ saddleTarget split b :=
  match split with
  | false => (FoamCat.reindex (Bent.cut b)).map (FoamCat.twoArcs.saddle Bool.false_ne_true)
  | true => (FoamCat.reindex (Bent.cut b)).map (FoamCat.swapArcs.saddle Bool.false_ne_true)

/-- The opposite retained cut of the circle smoothing is related by swapping the two arcs. -/
theorem rightCircle_web :
    (saddleSource (P := P) (k := k) false true).web.relabel (swap false true) =
      (FoamCat.curlCircle (P := P) (k := k)).web :=
  Web.ext (Equiv.ext (fun b => by cases b <;> rfl))
    (Function.Embedding.ext (fun ⟨⟩ => rfl))

/-- Both cup/cap placements have explicit cylinders to the same local smoothing. -/
def saddleSourceIso : (split b : Bool) → saddleSource (P := P) (k := k) split b ≅
    (if split then FoamCat.curlStrand else FoamCat.curlCircle)
  | false, false => Iso.refl _
  | false, true => (FoamCat.relabelIso _ (swap false true)).trans
      (eqToIso (congrArg (fun W : Web Unit Bool =>
        (⟨Bool, W, (0 : ℤ)⟩ : FoamCat P k Unit)) rightCircle_web))
  | true, b => Bent.strandIso b

/-- The other endpoint is the opposite smoothing with raw shift +1. -/
theorem saddleTarget_eq (split b : Bool) : saddleTarget (P := P) (k := k) split b =
    (saddleSource (!split) b).shiftBy 1 := by
  cases split <;> simp [saddleTarget, saddleSource, FoamCat.surgery, FoamCat.shiftBy,
    FoamCat.swapArcs, FoamCat.twoArcs, Web.surgery, FoamCat.reindex]

/-- The target cylinder includes the opposite smoothing's raw quantum shift. -/
def saddleTargetIso (split b : Bool) : saddleTarget (P := P) (k := k) split b ≅
    (if !split then FoamCat.curlStrand else FoamCat.curlCircle).shiftBy 1 :=
  (eqToIso (saddleTarget_eq split b)).trans
    ((FoamCat.shiftFunctor P k Unit 1).mapIso (saddleSourceIso (!split) b))

/-- The turned saddle expressed at the common, exact source and target presentations. -/
def commonSaddle (split b : Bool) :
    (if split then FoamCat.curlStrand (P := P) (k := k) else FoamCat.curlCircle) ⟶
      (if !split then FoamCat.curlStrand else FoamCat.curlCircle).shiftBy 1 :=
  (saddleSourceIso split b).inv ≫ saddle (P := P) (k := k) split b ≫
    (saddleTargetIso split b).hom

/-- The corresponding actual chain map between the crossingless endpoints. -/
def saddleMap (split b : Bool) :
    Cx.single (saddleSource (P := P) (k := k) split b) 0 ⟶
      Cx.single (saddleTarget split b) 0 := Cx.singleMap (saddle split b) 0

/-- Close the remaining cut: a two-circle merge or a one-circle split. -/
def closedSaddle (split b : Bool) :
    (FoamCat.reindex (noCuts Unit)).obj (saddleSource (P := P) (k := k) split b) ⟶
      (FoamCat.reindex (noCuts Unit)).obj (saddleTarget split b) :=
  (FoamCat.reindex (noCuts Unit)).map (saddle split b)

end ExoticS4.Gl2.Tangle.MovieTool.BentMorse
