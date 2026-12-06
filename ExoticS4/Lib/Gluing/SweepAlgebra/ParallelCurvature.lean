module

public import ExoticS4.Lib.Annular.PortPotential
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Two
public import Mathlib.Tactic.Module

/-!
# The curvature coefficient on the two parallel crossing resolutions

In the chart of F l.1641–1661 both physical strands point up. Choose the
checkerboard conventions ordinary on the left and dual on the right. The
shaded outgoing ports are top left and bottom right, in that order.
The shaded incoming ports are bottom left and top right. Therefore the
physical potential is the sum with weight `wRight` on the two shaded
outgoing ports minus the sum with weight `wLeft` on the two shaded incoming
ports. The two reverse saddles below are the actual degree-one foam maps.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.FoamCat

open CategoryTheory Annular.PlanarStack
open scoped Web

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R}

/-- The parallel resolutions of F l.1641–1645 in the fixed shaded port labels.
`false` is the oriented through smoothing and `true` is the turnback. -/
abbrev parallelResolution (turnback : Bool) : FoamCat P k Bool :=
  ⟨Bool, ⟨if turnback then Equiv.swap false true else 1, Function.Embedding.refl Bool⟩, 0⟩

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
private theorem parallelResolution_surgery (b : Bool) :
    (parallelResolution (P := P) (k := k) b).web.surgery false true =
      (parallelResolution (!b) : FoamCat P k Bool).web := by
  let web (p : Equiv.Perm Bool) : Web Bool Bool := ⟨p, Function.Embedding.refl Bool⟩
  cases b with
  | false => exact congrArg web (mul_one (Equiv.swap false true))
  | true => exact congrArg web (Equiv.swap_mul_self false true)

/-- Surgery between the two parallel resolutions, with the degree-one shift
in the target (F l.1642–1645). -/
def parallelSaddle (b : Bool) :
    parallelResolution (P := P) (k := k) b ⟶ shiftObj (parallelResolution (!b)) 1 :=
  homMk ((parallelResolution (P := P) (k := k) b).web.saddleMat P false true) (by
    change IsFoam P k _ (parallelResolution (P := P) (k := k) (!b)).web 1 _
    rw [← parallelResolution_surgery b]
    exact IsFoam.saddle _ false true Bool.false_ne_true)

/-- The two saddle factors of the curvature block, with their quantum shifts
retained (F l.1652–1659). -/
def parallelDoubleSaddle (b : Bool) :
    parallelResolution (P := P) (k := k) b ⟶ shiftObj (parallelResolution b) 2 :=
  match b with
  | false => parallelSaddle false ≫ shiftMap 1 (parallelSaddle true)
  | true => parallelSaddle true ≫ shiftMap 1 (parallelSaddle false)

private theorem parallelDoubleSaddle_val (b : Bool) :
    (parallelDoubleSaddle (P := P) (k := k) b).val =
      let W := (parallelResolution (P := P) (k := k) b).web
      W.dotMat P false + W.dotMat P true := by
  calc
    _ = (parallelResolution (P := P) (k := k) b).web.saddleMat P false true ⬝
        (parallelResolution (P := P) (k := k) (!b)).web.saddleMat P false true := by
      cases b <;> rfl
    _ = _ := by
      rw [← parallelResolution_surgery b]
      exact Web.saddleMat_mul_surgery_saddleMat P _ _ _

/-- The fixed-upward chart has normalization `a = -1` for the chosen shaded
saddles and weight difference `wLeft - wRight`. This identifies both square
blocks of F l.1646–1659 as the signed port potential on the actual resolutions. -/
theorem parallelDoubleSaddle_curvature (b : Bool) (wLeft wRight : k) :
    (wRight - wLeft) • parallelDoubleSaddle (P := P) b =
      portPotential (parallelResolution b) (fun _ => wRight) (fun _ => wLeft) := by
  apply FoamCat.hom_ext
  rw [smul_val, parallelDoubleSaddle_val, portPotential, Fintype.sum_bool]
  let dot := (parallelResolution (P := P) (k := k) b).web.dotMat P
  cases b with
  | false =>
    change (wRight - wLeft) • (dot false + dot true) =
      (wRight • dot true - wLeft • dot true) + (wRight • dot false - wLeft • dot false)
    module
  | true =>
    change (wRight - wLeft) • (dot false + dot true) =
      (wRight • dot true - wLeft • dot false) + (wRight • dot false - wLeft • dot true)
    module

end ExoticS4.Gl2.Tangle.FoamCat
