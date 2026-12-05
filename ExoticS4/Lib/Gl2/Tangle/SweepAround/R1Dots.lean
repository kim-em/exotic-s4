/-
The dot comparison of the actual R1 endpoint components, MWW Lemma 3.9.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.DotDictionary
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R1Clips
public import ExoticS4.Lib.Gl2.Tangle.Shift

/-!
# R1 dot comparison with presentation cylinders retained

MWW arXiv:1907.12194, §3.3 (`k7-mww.txt`, lines 505–533), compares the
surviving R1 components by a decorated identity. We use the named rmaps
foams, including their subdivision and relabelling cylinders. The decoration
is the shaded circle dot minus strand dot from `DotDictionary.lean`.

In F's framed convention (lines 1281–1282), the surviving positive and
negative strands have stored shifts `1` and `-1`. The comparison therefore
shifts the negative foams by `2`; it never identifies these two strands
without that correction. `r1DotComparison` extends the decoration to a chain
map, factors both named R1 maps exactly, and has an explicit homotopy inverse.
The actual saddle rejects the ordinary shaded dot sum, unlike a sphere-only
check. These are local endpoint comparisons, not a geometric realization of
the sweep clips or an oriented-foam comparison.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.SweepAround

open CategoryTheory FoamCat Web

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]

/-- The degree-two shaded decoration on the core's bare-circle presentation. -/
def coreDecoration : (curlCore (P := P) (k := k)).circleObject ⟶
    shiftObj curlCore.circleObject 2 :=
  homMk _ ((foamSub P k _ _ 2).sub_mem
    (IsFoam.dot _ none) (IsFoam.dot _ (some ())))

/-- The decoration on the actual degree-zero circle resolution, transported
through the existing R1 presentation cylinder. -/
def r1Decoration : (curlCircle (P := P) (k := k)) ⟶ shiftObj curlCircle 2 :=
  (curlCircleIso 0).inv ≫ coreDecoration ≫ shiftMap 2 (curlCircleIso 0).hom

private theorem relabel_dot {C E E' : Type} [Fintype E] [DecidableEq E]
    [Fintype E'] [DecidableEq E'] (W : Web C E) (e : E ≃ E') (a : E) :
    W.dotMat P a ⬝ W.relabelMat e =
      W.relabelMat e ⬝ (W.relabel e).dotMat P (e a) := by
  exact (supported_relabelMat W e).dotMat_of_eq P _ _ fun σ τ h =>
    (congrFun (of_chi_mul_ne_zero (R := R) (p := W.Adm σ ∧ τ ∘ e = σ) (x := 1)
      (by simpa only [mul_one, relabelMat] using h)).2 a).symm

/-- The shaded dot difference directly on the actual R1 circle resolution.
The strand is arc `false` and the added circle is arc `true`. -/
def circleDotDifference : (curlCircle (P := P) (k := k)) ⟶ shiftObj curlCircle 2 :=
  homMk _ ((foamSub P k _ _ 2).sub_mem
    (IsFoam.dot _ true) (IsFoam.dot _ false))

private theorem circleCylinder_decoration :
    coreDecoration (P := P) (k := k) ≫ shiftMap 2 (curlCircleIso 0).hom =
      (curlCircleIso 0).hom ≫ circleDotDifference := by
  apply hom_ext
  simp only [comp_val, coreDecoration, circleDotDifference, shiftMap,
    homMk_val, curlCircleIso_hom_val, circleObject]
  simp only [Matrix.sub_mul, relabel_dot, curlCircle_web (P := P) (k := k),
    show curlArcEquiv (some ()) = false from rfl, Matrix.mul_sub]
  rfl

/-- Transporting the core decoration gives the actual shaded circle-minus-strand
identity foam, with no extra sign contributed by the R1 presentation cylinders. -/
theorem r1Decoration_eq :
    r1Decoration (P := P) (k := k) = circleDotDifference := by
  simp only [r1Decoration, circleCylinder_decoration, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

/-- The explicit matrix of the decoration in the actual curl's arc coordinates. -/
theorem r1Decoration_val :
    (r1Decoration (P := P) (k := k)).val =
      curlCircle.web.dotMat P true - curlCircle.web.dotMat P false :=
  congrArg (fun f => f.val) (r1Decoration_eq (P := P) (k := k))

/-- The translated decoration annihilates the actual negative curl differential. -/
theorem r1Decoration_saddle :
    (r1Decoration (P := P) (k := k)).val ⬝ ((negCurl (P := P) (k := k)).d false true).val = 0 := by
  simpa only [r1Decoration_val, negCurl_d_val] using
    dotMat_sub_mul_saddleMat P (curlCircle (P := P) (k := k)).web
      curlCircle.web false true

/-- A sign-sensitive test on the actual curl differential: interpreting both
oriented dots as ordinary shaded dots fails, before closing off the circle.
A sphere coefficient alone cannot detect this failure (MWW lines 505–509). -/
theorem ordinaryDotSum_saddle_ne_zero [Nontrivial R] :
    ((curlCircle (P := P) (k := k)).web.dotMat P false + curlCircle.web.dotMat P true) ⬝
        ((negCurl (P := P) (k := k)).d false true).val ≠ 0 := by
  simpa only [negCurl_d_val] using
    dotMat_add_mul_saddleMat_ne_zero P (curlCircle (P := P) (k := k)).web false true

/-- The core cup followed by the decoration is exactly the existing corrected
negative cup, shifted to the positive strand's framing. -/
theorem coreCup_decoration :
    (curlCore (P := P) (k := k)).circleCup ≫ coreDecoration =
      shiftMap (X := (curlCore (P := P) (k := k)).shiftBy (-1))
        (Y := curlCore.circleObject) 2 (curlCore.circleDotCup -
        curlCoreDot ≫ curlCore.circleCup) := by
  apply hom_ext
  simpa only [comp_val, circleCup, circleDotCup, coreDecoration, shiftMap,
    curlCoreDot, homMk_val, r1DotDecoration_dual_ordinary, sub_eq_add_neg,
    add_val, neg_val, circleObject] using
      r1DotDecoration_cup_correction P (curlCore (P := P) (k := k)).web ()

/-- The corrected positive cap is the decoration followed by the existing
negative cap, with the same framing correction. -/
theorem coreDecoration_cap :
    coreDecoration (P := P) (k := k) ≫
        shiftMap (X := curlCore.circleObject) (Y := curlCore.shiftBy (-1)) 2
          curlCore.circleCap =
      curlCore.circleDotCap - curlCore.circleCap ≫ curlCoreDot := by
  apply hom_ext
  simpa only [comp_val, circleCap, circleDotCap, coreDecoration, shiftMap,
    curlCoreDot, homMk_val, r1DotDecoration_dual_ordinary, sub_eq_add_neg,
    add_val, neg_val, circleObject] using
      r1DotDecoration_cap_correction P (curlCore (P := P) (k := k)).web ()

/-- Lemma 3.9's insertion comparison for the actual named R1 foams, including
all presentation cylinders and the required two-unit quantum shift. -/
theorem positiveCup_decoration :
    positiveCurlInclusionFoam (P := P) (k := k) ≫ eqToHom posCurl_last ≫
        r1Decoration =
      shiftMap (X := curlStrand.shiftBy (-1)) (Y := negCurl.X.X false) 2
        negativeCurlInclusionFoam := by
  simp only [positiveCurlInclusionFoam, r1Decoration, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (curlCore (P := P) (k := k)).circleCup, coreCup_decoration]
  apply hom_ext
  simp only [negativeCurlInclusionFoam, shiftMap, comp_val, eqToHom_refl,
    Category.comp_id]
  simp only [curlStrandIso, Iso.trans_inv, eqToIso.inv, comp_val, webEqToHom_val,
    relabelIso, subdivisionIso, homMk_val, FoamCat.subdivide, shiftBy]

private theorem shifted_strandIso_hom :
    (shiftFunctor P k Unit 2).map (curlStrandIso (-1)).hom =
      (curlStrandIso 1).hom := by
  exact hom_ext (by simp only [FoamCat.shiftFunctor, shiftMap, curlStrandIso_hom_val])

/-- Lemma 3.9's removal comparison for the actual named R1 foams. -/
theorem decoration_negativeCap :
    eqToHom posCurl_last ≫ r1Decoration (P := P) (k := k) ≫
        shiftMap (X := negCurl.X.X false) (Y := curlStrand.shiftBy (-1)) 2
          negativeCurlProjectionFoam =
      positiveCurlProjectionFoam := by
  change eqToHom posCurl_last ≫ r1Decoration ≫
    (shiftFunctor P k Unit 2).map negativeCurlProjectionFoam = _
  simp only [negativeCurlProjectionFoam, negCurl_first, eqToHom_refl,
    Category.id_comp, Functor.map_comp, shifted_strandIso_hom, r1Decoration,
    positiveCurlProjectionFoam, Category.assoc]
  change eqToHom posCurl_last ≫ (curlCircleIso 0).inv ≫ coreDecoration ≫
    (shiftFunctor P k Unit 2).map (curlCircleIso 0).hom ≫
    (shiftFunctor P k Unit 2).map (curlCircleIso 0).inv ≫
    (shiftFunctor P k Unit 2).map curlCore.circleCap ≫ (curlStrandIso 1).hom = _
  simp only [Iso.hom_inv_id_map_assoc]
  simp only [FoamCat.shiftFunctor]
  rw [← Category.assoc (coreDecoration (P := P) (k := k)), coreDecoration_cap]

private theorem saddle_r1Decoration :
    (posCurl (P := P) (k := k)).d false true ≫ eqToHom posCurl_last ≫
      r1Decoration = 0 := by
  apply hom_ext
  simp only [comp_val, webEqToHom_val, r1Decoration_val, zero_val, ← Matrix.mul_assoc]
  erw [((posCurl (P := P) (k := k)).d false true).property.supported.mul_proj,
    posCurl_d_val, saddleMat_mul_dotMat_sub]

private theorem r1Decoration_saddle_foam :
    r1Decoration (P := P) (k := k) ≫
      shiftMap (X := negCurl.X.X false) (Y := negCurl.X.X true) 2
        (negCurl.d false true) = 0 :=
  hom_ext r1Decoration_saddle

private theorem shifted_zero {X Y : FoamCat P k Unit} :
    shiftMap 2 (0 : X ⟶ Y) = 0 := rfl

/-- The decorated identity between the actual positive and shifted negative
curl complexes. Its only component is in external degree zero (MWW Lemma 3.9).
The saddle identities prove that this is a chain map, not only a raw matrix. -/
def r1DotComparison : (posCurl (P := P) (k := k)) ⟶ (shiftCx 2).obj negCurl where
  f := fun a b => match a, b with
    | true, false => eqToHom posCurl_last ≫ r1Decoration
    | _, _ => 0
  deg := by rintro (_ | _) (_ | _) h <;> first | exact (h rfl).elim | rfl
  comm := by
    refine Mat_.hom_ext _ _ fun (a b : Bool) => ?_
    simp only [Mat_.comp_apply]
    change (∑ j : Bool, _) = (∑ j : Bool, _)
    cases a <;> cases b <;> simp only [Fintype.sum_bool, Limits.zero_comp,
      Limits.comp_zero, zero_add, add_zero, positiveCurl_last_d_zero,
      saddle_r1Decoration]
    all_goals change 0 = (eqToHom posCurl_last ≫ r1Decoration) ≫
      (shiftFunctor P k Unit 2).map _
    all_goals simp only [negativeCurl_d_first_zero, shifted_zero,
      Limits.comp_zero, Category.assoc, FoamCat.shiftFunctor, r1Decoration_saddle_foam]

/-- The entire actual negative R1 insertion is the positive insertion followed
by the dot comparison, after balancing the framed quantum shifts (MWW Lemma 3.9). -/
theorem positiveInclusion_dotComparison :
    positiveCurlInclusion (P := P) (k := k) ≫ r1DotComparison =
      (shiftCx 2).map negativeCurlInclusion := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun (u : Unit) (b : Bool) => ?_
  change (∑ j : Bool, positiveCurlInclusion.f u j ≫ r1DotComparison.f j b) =
    (shiftFunctor P k Unit 2).map (negativeCurlInclusion.f u b)
  cases b <;> simp only [Fintype.sum_bool, positiveCurlInclusion,
    negativeCurlInclusion, r1DotComparison, Limits.comp_zero,
    add_zero, positiveCup_decoration,
    FoamCat.shiftFunctor, shifted_zero]

/-- The entire actual positive R1 removal factors through the shifted negative
removal by the same dot comparison (MWW Lemma 3.9). -/
theorem dotComparison_negativeProjection :
    r1DotComparison (P := P) (k := k) ≫ (shiftCx 2).map negativeCurlProjection =
      positiveCurlProjection := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun (a : Bool) (u : Unit) => ?_
  change (∑ j : Bool, r1DotComparison.f a j ≫
    (shiftFunctor P k Unit 2).map (negativeCurlProjection.f j u)) =
      positiveCurlProjection.f a u
  cases a <;> simp only [Fintype.sum_bool, positiveCurlProjection,
    negativeCurlProjection, r1DotComparison, Limits.zero_comp, Limits.comp_zero,
    zero_add, add_zero, Category.assoc, decoration_negativeCap,
    FoamCat.shiftFunctor, shifted_zero]

/-- The explicit dot comparison is a homotopy equivalence. Its inverse uses
only the existing undotted negative cap and positive cup. This compares the
framing-balanced curl complexes; it is not the full spherical sweep. -/
def r1DotComparisonEquiv :
    Cx.HEquiv (posCurl (P := P) (k := k)) ((shiftCx 2).obj negCurl) where
  hom := r1DotComparison
  inv := (shiftCx 2).map negativeCurlProjection ≫ positiveCurlInclusion
  hom_inv := by
    rw [← Category.assoc, dotComparison_negativeProjection]
    exact positiveCurl_hom_inv
  inv_hom := by
    rw [Category.assoc, positiveInclusion_dotComparison]
    exact (Cx.HEquiv.map (shiftFunctor P k Unit 2)
      (reidemeisterOneNeg (P := P) (k := k))).hom_inv

end ExoticS4.Gl2.Tangle.SweepAround
