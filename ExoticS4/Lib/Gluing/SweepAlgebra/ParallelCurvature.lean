module

public import ExoticS4.Lib.Annular.PortPotential
public import ExoticS4.Lib.Gl2.Tangle.Movie.MorseDual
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

/-- The composite at either resolution has the two outgoing dot matrices
(F l.1652–1659). -/
theorem parallelDoubleSaddle_val (b : Bool) :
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

/-- The lower homological term of the signed parallel crossing (F l.1641–1645). -/
abbrev parallelSource (negative : Bool) : FoamCat P k Bool :=
  shiftObj (parallelResolution (!negative)) (if negative then 0 else -1)

/-- The upper homological term of the signed parallel crossing (F l.1641–1645). -/
abbrev parallelTarget (negative : Bool) : FoamCat P k Bool :=
  shiftObj (parallelResolution negative) (if negative then 1 else 0)

/-- The ordinary saddle, with the actual quantum shifts of the chosen crossing. -/
def parallelDifferential (negative : Bool) :
    parallelSource (P := P) (k := k) negative ⟶ parallelTarget negative :=
  homMk (parallelSaddle (P := P) (k := k) (!negative)).val (by
    cases negative <;> exact (parallelSaddle _).property)

/-- The signed reverse saddle in F l.1646–1651. Its target shift stores the
intrinsic quantum degree two before the weight of degree `(2, -2)` is applied.
The reverse saddle lowers the ordinary homological degree by one. -/
def parallelPerturbation (negative : Bool) (wLeft wRight : k) :
    parallelTarget (P := P) (k := k) negative ⟶ shiftObj (parallelSource negative) 2 :=
  (wRight - wLeft) •
    (homMk (parallelSaddle (P := P) (k := k) negative).val (by
      cases negative <;> exact (parallelSaddle _).property) :
        parallelTarget negative ⟶ shiftObj (parallelSource negative) 2)

/-- The ordinary foam entry is the entry of the stated shaded crossing
(F l.1281–1283 and 1641–1651). Both matrices use the same two arc labels. -/
theorem parallel_ordinary (negative : Bool) :
    (parallelDifferential (P := P) (k := k) negative).val =
      (if negative then
        ((parallelResolution (P := P) (k := k) false).saddle Bool.false_ne_true).val
       else (((parallelResolution (P := P) (k := k) true).shiftBy (-1)).saddle
          Bool.false_ne_true).val) := by
  cases negative <;> rfl

/-- In the given shifts the two compositions of the ordinary saddle and the
perturbation are the port potential, in the actual generated foam lattices
(F l.1646–1661). -/
theorem parallel_weightedSquare (negative : Bool) (wLeft wRight : k) :
    let d := parallelDifferential (P := P) (k := k) negative
    let α := parallelPerturbation (P := P) negative wLeft wRight
    let outWeight := fun _ : Bool => wRight
    let inWeight := fun _ : Bool => wLeft
    d ≫ α = portPotential (parallelSource negative) outWeight inWeight ∧
      α ≫ shiftMap 2 d = portPotential (parallelTarget negative) outWeight inWeight := by
  cases negative <;> constructor <;>
    simp only [parallelPerturbation, Linear.comp_smul, Linear.smul_comp] <;>
    apply FoamCat.hom_ext <;>
    first
    | exact congrArg Subtype.val (parallelDoubleSaddle_curvature (P := P) true wLeft wRight)
    | exact congrArg Subtype.val (parallelDoubleSaddle_curvature (P := P) false wLeft wRight)

private theorem parallelSaddle_transpose (b : Bool) :
    (parallelSaddle (P := P) (k := k) b).val.transpose =
      (parallelSaddle (P := P) (k := k) (!b)).val := by
  have h := Web.surgery_saddleMat P (parallelResolution (P := P) (k := k) b).web false true
  rw [parallelResolution_surgery b] at h
  change ((parallelResolution (P := P) (k := k) b).web.saddleMat P false true).transpose =
    (parallelResolution (P := P) (k := k) (!b)).web.saddleMat P false true
  simpa only [Web.saddleMat, Matrix.diagonal_transpose] using h.symm

/-- In the chart with the incoming and outgoing ports exchanged, reflection
exchanges the two ordinary saddles and takes the reverse entry to the one
with exchanged port weights. Both entries agree on the nose in the foam
matrix coordinates (F l.1638–1661 and 2693–2700). -/
theorem parallel_reflectedEntries (negative : Bool) (wLeft wRight : k) :
    (dualMap (parallelDifferential (P := P) (k := k) negative)).val =
      (parallelDifferential (P := P) (k := k) (!negative)).val ∧
    (-dualMap (parallelPerturbation (P := P) negative wLeft wRight)).val =
      (parallelPerturbation (P := P) (!negative) wRight wLeft).val := by
  constructor
  · exact parallelSaddle_transpose (!negative)
  · change -((wRight - wLeft) • (parallelSaddle (P := P) (k := k) negative).val).transpose =
      (wLeft - wRight) • (parallelSaddle (P := P) (k := k) (!negative)).val
    rw [Matrix.transpose_smul, parallelSaddle_transpose]
    exact (neg_smul (wRight - wLeft) _).symm.trans (congrArg (· • _) (neg_sub wRight wLeft))

/-- With the unsigned opposite-complex convention for the ordinary crossing,
the reflected perturbation is the negative transpose. Both bent square blocks
are the negatives of the transposed potentials (F l.1638–1640). -/
theorem parallel_reflectedSquare (negative : Bool) (wLeft wRight : k) :
    let d := parallelDifferential (P := P) (k := k) negative
    let α := parallelPerturbation (P := P) negative wLeft wRight
    let outWeight := fun _ : Bool => wRight
    let inWeight := fun _ : Bool => wLeft
    (-dualMap α) ≫ dualMap d =
        -dualMap (portPotential (parallelSource negative) outWeight inWeight) ∧
      dualMap (shiftMap 2 d) ≫ (-dualMap α) =
        -dualMap (portPotential (parallelTarget negative) outWeight inWeight) := by
  obtain ⟨lower, upper⟩ := parallel_weightedSquare (P := P) negative wLeft wRight
  simp only [Preadditive.neg_comp, Preadditive.comp_neg, ← dualMap_comp, lower, upper, and_self]

end ExoticS4.Gl2.Tangle.FoamCat
