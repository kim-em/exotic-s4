/- The completed-cup calculation for the two curl differentials. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.R10Comparison

/-!
# Zip and unzip at a curl

In BHPW Figure 5 (`k7-bhpw.txt` 1260–1277), the parallel blue smoothing of a
positive crossing is the source of a zip. For a negative crossing it is the
target of an unzip. The curl closes the parallel smoothing to a strand and a
circle. With the mirror in F 1272–1282, the merging zip therefore compares with
`negCurl` and the splitting unzip with `posCurl`.

BHPW (5.18) and (5.21) (1563–1591) give the two signs in completed-cup
coordinates. The loop through the short red edge is treated differently from
the other surrounding loops. The datum below is a transverse slice of the
red completion at the saddle. Its realization by a framed placement is a
separate geometric condition.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.MovieMove.R1Bordered

open CategoryTheory FoamCat
set_option backward.isDefEq.respectTransparency false

/-- The winding and distance of a completed red loop surrounding the blue saddle.
Odd distance means odd blue intersection parity from its solid arc, or even
parity from its dashed arc, as in BHPW 1471–1475. -/
structure SurroundingLoop where
  /-- Whether the loop winds anticlockwise in the oriented projection plane. -/
  anticlockwise : Bool
  /-- The parity of the blue distance from the saddle to the loop. -/
  oddDistance : Bool

/-- BHPW counts clockwise loops at even distance and anticlockwise loops at odd distance. -/
def SurroundingLoop.contributes (loop : SurroundingLoop) : Bool :=
  loop.anticlockwise == loop.oddDistance

/-- The red loops in the completed cup near the saddle. For the zip the short
red edge is created in `edgeLoop`. For the unzip it is removed from `edgeLoop`.
A loop disjoint from the saddle and surrounding neither side is omitted. -/
structure Completion where
  /-- Surrounding red loops disjoint from the short red edge. -/
  surrounding : List SurroundingLoop
  /-- The loop that contains the short red edge. -/
  edgeLoop : SurroundingLoop

/-- The exponent in BHPW (5.18). The loop through the created edge enters the
surrounding-loop count only when it is anticlockwise. -/
def Completion.zipExponent (completion : Completion) : ℕ :=
  completion.surrounding.countP SurroundingLoop.contributes +
    if completion.edgeLoop.anticlockwise && completion.edgeLoop.contributes then 1 else 0

/-- The exponent in BHPW (5.21). The loop through the removed edge is excluded. -/
def Completion.unzipExponent (completion : Completion) : ℕ :=
  completion.surrounding.countP SurroundingLoop.contributes

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Erasing the short red facet of the merging zip in the bare-circle
presentation. The blue merge uses the dotted cap on the new circle plus
the cap followed by a dot on the strand, at `h = 0`. -/
def blueMerge : (curlCore (P := P) (k := k)).circleObject ⟶ curlCore.shiftBy 1 :=
  curlCore.circleDotCap + curlCore.circleCap ≫ curlCoreDot

/-- Erasing the short red facet of the splitting unzip gives the two terms
of blue neck cutting at `h = 0` (BHPW 713, 1587–1588). -/
def blueSplit : (curlCore (P := P) (k := k)).shiftBy (-1) ⟶ curlCore.circleObject :=
  curlCore.circleDotCup + curlCoreDot ≫ curlCore.circleCup

/-- The compared merging zip in the existing curl presentations. -/
def mergingZip (completion : Completion) :
    (negCurl (P := P) (k := k)).X.X false ⟶ negCurl.X.X true :=
  ((-1 : ℤ) ^ completion.zipExponent) •
    ((curlCircleIso 0).inv ≫ blueMerge ≫ (curlStrandIso 1).hom)

/-- The compared splitting unzip in the existing curl presentations. -/
def splittingUnzip (completion : Completion) :
    (posCurl (P := P) (k := k)).X.X false ⟶ posCurl.X.X true :=
  ((-1 : ℤ) ^ completion.unzipExponent) •
    ((curlStrandIso (-1)).inv ≫ blueSplit ≫ (curlCircleIso 0).hom ≫ eqToHom posCurl_last.symm)

/-- The blue neck cutting is exactly the positive shaded differential (F 1282). -/
theorem splittingUnzip_eq (completion : Completion) :
    splittingUnzip (P := P) (k := k) completion =
      ((-1 : ℤ) ^ completion.unzipExponent) • posCurl.d false true := by
  rw [splittingUnzip, positiveCurl_saddle, blueSplit]

/-- The merging blue saddle in the negative shaded curl (F 1282).
The cup and the decorated survivor span the two summands. -/
private theorem blueMerge_presented :
    (negCurl (P := P) (k := k)).d false true =
      (curlCircleIso 0).inv ≫ blueMerge ≫ (curlStrandIso 1).hom := by
  let m : (negCurl (P := P) (k := k)).X.X false ⟶ negCurl.X.X true :=
    (curlCircleIso 0).inv ≫ blueMerge ≫ (curlStrandIso 1).hom
  have hFirst : eqToHom (negCurl_first (P := P) (k := k)).symm = 𝟙 curlCircle :=
    eqToHom_refl _ _
  have hLast : eqToHom (negCurl_last (P := P) (k := k)) = 𝟙 (curlStrand.shiftBy 1) :=
    eqToHom_refl _ _
  have hCup : negativeCurlContractionFoam ≫ m = 𝟙 _ := by
    rw [negativeCurlContractionFoam, hFirst, hLast]
    let strand := curlStrandIso (P := P) (k := k) 1
    let circle := curlCircleIso (P := P) (k := k) 0
    change (𝟙 (curlStrand.shiftBy 1) ≫ strand.inv ≫ curlCore.circleCup ≫ circle.hom ≫
        𝟙 (curlCircle.shiftBy 0)) ≫ (circle.inv ≫ blueMerge ≫ strand.hom) =
      𝟙 (curlStrand.shiftBy 1)
    simp only [Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc]
    suffices h : curlCore.circleCup ≫ blueMerge (P := P) (k := k) = 𝟙 _ by
      rw [← Category.assoc curlCore.circleCup, h, Category.id_comp, strand.inv_hom_id]
    simp only [blueMerge, Preadditive.comp_add, ← Category.assoc, circleCup_dotCap,
      circleCup_cap, Limits.zero_comp, add_zero]
  have hSurvivor : negativeCurlInclusionFoam ≫ m = 0 := by
    rw [negativeCurlInclusionFoam, hFirst]
    let source := curlStrandIso (P := P) (k := k) (-1)
    let target := curlStrandIso (P := P) (k := k) 1
    let circle := curlCircleIso (P := P) (k := k) 0
    let cup := curlCore.circleDotCup - curlCoreDot ≫ (curlCore (P := P) (k := k)).circleCup
    change (source.inv ≫ cup ≫ circle.hom ≫ 𝟙 (curlCircle.shiftBy 0)) ≫
      (circle.inv ≫ blueMerge ≫ target.hom) = 0
    simp only [Category.comp_id, Category.assoc, Iso.hom_inv_id_assoc]
    suffices h : cup ≫ blueMerge = 0 by
      rw [← Category.assoc cup, h, Limits.zero_comp, Limits.comp_zero]
    simp only [cup, blueMerge, Preadditive.sub_comp, Preadditive.comp_add, Category.assoc]
    simp only [← Category.assoc (curlCore (P := P) (k := k)).circleDotCup,
      ← Category.assoc (curlCore (P := P) (k := k)).circleCup,
      circleDotCup_dotCap, circleDotCup_cap, circleCup_dotCap, circleCup_cap,
      Category.id_comp, Category.comp_id, Limits.zero_comp, Limits.comp_zero,
      zero_sub, sub_zero, neg_add_cancel]
  change negCurl.d false true = m
  calc
    _ = (negativeCurlProjectionFoam ≫ negativeCurlInclusionFoam +
        negCurl.d false true ≫ negativeCurlContractionFoam) ≫ m := by
      simp only [Preadditive.add_comp, Category.assoc, hSurvivor, hCup,
        Limits.comp_zero, Category.comp_id, zero_add]
    _ = _ := by rw [negativeCurl_resolution, Category.id_comp]

/-- The compared zip differs from the negative shaded differential by the
red detachment sign in BHPW (5.18). -/
theorem mergingZip_eq (completion : Completion) :
    mergingZip (P := P) (k := k) completion =
      ((-1 : ℤ) ^ completion.zipExponent) • negCurl.d false true := by
  rw [mergingZip, blueMerge_presented]

/-- Inserting an undotted disc before the merging zip detects its sign on the
strand cylinder, with the presentation cylinders retained. -/
theorem cup_mergingZip (completion : Completion) :
    negativeCurlContractionFoam ≫ mergingZip (P := P) (k := k) completion =
      ((-1 : ℤ) ^ completion.zipExponent) • 𝟙 (negCurl.X.X true) := by
  rw [mergingZip_eq, Preadditive.comp_zsmul, negativeCurl_contraction]

/-- Capping the splitting unzip detects its sign against the same blue
normalization, now with the opposite curl grading. -/
theorem splittingUnzip_cap (completion : Completion) :
    splittingUnzip (P := P) (k := k) completion ≫ positiveCurlContractionFoam =
      ((-1 : ℤ) ^ completion.unzipExponent) • 𝟙 (posCurl.X.X false) := by
  rw [splittingUnzip_eq, Preadditive.zsmul_comp, positiveCurl_contraction]

/-- In the left curl chart, the short red edge points up by the two-blue-to-red
rule. Its completing loop is on the circle side, east of the edge. The sign
of the tangent/inward determinant tests for anticlockwise winding. The right
collar is away from this saddle. The distance of the edge loop can be left
arbitrary since the clockwise edge loop is excluded in both formulas. -/
def leftCurlCompletion (edgeOddDistance : Bool) : Completion where
  surrounding := []
  edgeLoop := ⟨decide (0 < normalArea (0, 1) (1, 0)), edgeOddDistance⟩

/-- The left chart derives zero red detachments of negative sign in both
directions, using the same completion for the created and removed edge. -/
theorem leftCurl_exponents (edgeOddDistance : Bool) :
    (leftCurlCompletion edgeOddDistance).zipExponent = 0 ∧
      (leftCurlCompletion edgeOddDistance).unzipExponent = 0 := by
  norm_num [leftCurlCompletion, Completion.zipExponent, Completion.unzipExponent, normalArea]

/-- In the left completion the two actual shaded differentials have phase
`+1` for the zip and for the reflected unzip. -/
theorem leftCurl_differentials (edgeOddDistance : Bool) :
    mergingZip (P := P) (k := k) (leftCurlCompletion edgeOddDistance) = negCurl.d false true ∧
      splittingUnzip (P := P) (k := k) (leftCurlCompletion edgeOddDistance) =
        posCurl.d false true := by
  simp only [mergingZip_eq, splittingUnzip_eq, (leftCurl_exponents edgeOddDistance).1,
    (leftCurl_exponents edgeOddDistance).2, pow_zero, one_smul, and_self]

end ExoticS4.Gl2.Tangle.MovieMove.R1Bordered
