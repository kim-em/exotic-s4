/-
Reidemeister I for the gl₂ tangle complexes, in the framed normalization of paper F, l.1282.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Local
public import ExoticS4.Lib.Gl2.Tangle.Subdivision

/-!
# Reidemeister I

"A positive framing curl shifts by `q⁻¹` in the uncentered convention, with no shift in `h`"
(F l.1282). Shift `n` in `FoamCat` is `q⁻ⁿ` in the convention of F, so the positive curl is the
strand with shift `1` and the negative curl is the strand with shift `-1`, both in `h = 0`.

The four resolutions and both differential matrices are verified below. The core comparison
isomorphisms and the candidate inclusion, projection and contraction foams are explicit, and
their composites on the surviving strand are identities. The chain-map and contracting
homotopy equations are still open; the two final equivalence theorems remain scaffolding.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.FoamCat

open Equiv CategoryTheory Web

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The core strand of a curl, with its redundant internal arc removed. -/
def curlCore : FoamCat P k Unit := ⟨Unit, ⟨1, Function.Embedding.refl Unit⟩, 0⟩
/-- Identify the inserted internal arc with the `true` arc of the closed crossing. -/
def curlArcEquiv : Option Unit ≃ Bool where
  toFun | none => true | some _ => false
  invFun | false => some () | true => none
  left_inv := by rintro (_ | ⟨⟩) <;> rfl
  right_inv := by rintro (_ | _) <;> rfl
/-- The strand resolution of the skeleton is a subdivision of the core strand
(F lines 1281–1282). -/
theorem curlStrand_web :
    ((curlCore (P := P) (k := k)).web.subdivide ()).relabel curlArcEquiv = (curlStrand (P := P) (k := k)).web := by
  apply Web.ext
  · ext b
    cases b <;> rfl
  · ext b
    cases b; rfl
/-- Remove the redundant internal arc of the curl strand, with any quantum shift. -/
def curlStrandIso (n : ℤ) :
    (curlCore (P := P) (k := k)).shiftBy n ≅ curlStrand.shiftBy n :=
  (subdivisionIso (curlCore.shiftBy n) ()).trans
    ((relabelIso _ curlArcEquiv).trans
      (eqToIso (congrArg (fun W : Web Unit Bool =>
        (⟨Bool, W, (0 : ℤ) + n⟩ : FoamCat P k Unit)) (curlStrand_web (P := P) (k := k)))))
/-- The circle resolution of the closed crossing. -/
def curlCircle : FoamCat P k Unit := (reindex curlEmb).obj twoArcs
/-- The source of the positive curl is the strand in degree -1 (F lines 1281–1282). -/
theorem posCurl_first :
    (posCurl (P := P) (k := k)).X.X false = curlStrand.shiftBy (-1) := rfl
/-- The source of the negative curl is the circle resolution. -/
theorem negCurl_first : (negCurl (P := P) (k := k)).X.X false = curlCircle := rfl
/-- The target of the negative curl is the strand shifted by one. -/
theorem negCurl_last :
    (negCurl (P := P) (k := k)).X.X true = curlStrand.shiftBy 1 := rfl
/-- The remaining positive resolution is the circle resolution. -/
theorem posCurl_last : (posCurl (P := P) (k := k)).X.X true = curlCircle := by
  change (⟨Bool, _, _⟩ : FoamCat P k Unit) = _
  congr 1
  simp [posCrossing, Cx.twoTerm, Cx.twoTermX, shiftBy, surgery, swapArcs,
    twoArcs, Web.surgery, cond]
/-- The circle resolution is the core strand with one bare circle. -/
theorem curlCircle_web :
    (curlCore (P := P) (k := k)).web.addCircle.relabel curlArcEquiv =
      (curlCircle (P := P) (k := k)).web :=
  Web.ext (Equiv.ext fun b => by cases b <;> rfl)
    (Function.Embedding.ext fun b => by cases b; rfl)
/-- Identify the bare-circle presentation with the actual closed-crossing resolution. -/
def curlCircleIso (n : ℤ) :
    (curlCore (P := P) (k := k)).circleObject.shiftBy n ≅ curlCircle.shiftBy n :=
  (relabelIso (curlCore.circleObject.shiftBy n) curlArcEquiv).trans
    (eqToIso (congrArg (fun W : Web Unit Bool =>
      (⟨Bool, W, (0 : ℤ) + n⟩ : FoamCat P k Unit)) (curlCircle_web (P := P) (k := k))))
/-- The sole internal junction of the strand resolution identifies its two colours. -/
theorem curlStrand_adm (σ : Bool → Bool) :
    (curlStrand (P := P) (k := k)).web.Adm σ ↔ σ false = σ true := by
  change (∀ p : Bool, p ∉ Set.range (fun _ : Unit => false) →
    σ (swap false true p) = σ p) ↔ _
  simp
/-- Every colouring is a state of the circle resolution. -/
theorem curlCircle_adm (σ : Bool → Bool) :
    (curlCircle (P := P) (k := k)).web.Adm σ := fun _ _ => rfl
/-- The negative curl differential is the unsigned saddle matrix of the skeleton. -/
theorem negCurl_d_val :
    ((negCurl (P := P) (k := k)).d false true).val =
      (curlCircle (P := P) (k := k)).web.saddleMat P false true := by
  change (curlCircle.web.proj ⬝ (twoArcs.web.saddleMat P false true)) = _
  ext σ τ
  have hA : ∀ υ : Bool → Bool, (twoArcs (P := P) (k := k)).web.Adm υ := fun _ _ _ => rfl
  by_cases h : σ = τ <;>
    simp [Web.proj, Web.saddleMat, h, chi, hA, curlCircle_adm]
/-- The positive curl differential is the same unsigned saddle matrix. -/
theorem posCurl_d_val :
    ((posCurl (P := P) (k := k)).d false true).val =
      (curlCircle (P := P) (k := k)).web.saddleMat P false true := by
  change ((curlStrand (P := P) (k := k)).web.proj ⬝
    ((swapArcs (P := P) (k := k)).web.saddleMat P false true)) = _
  ext σ τ
  have hA : ∀ υ : Bool → Bool, (swapArcs (P := P) (k := k)).web.Adm υ :=
    fun _ p hp => (hp ⟨p, rfl⟩).elim
  by_cases h : σ = τ <;>
    simp [Web.proj, Web.saddleMat, h, chi, hA, curlStrand_adm, curlCircle_adm, ite_mul]
  exact fun hne heq => (hne heq).elim

/-- The dot on the core strand, with the two quantum shifts needed for R1. -/
def curlCoreDot : (curlCore (P := P) (k := k)).shiftBy (-1) ⟶ curlCore.shiftBy 1 :=
  homMk ((curlCore (P := P) (k := k)).web.dotMat P ())
    ((IsFoam.dot _ ()).of_eq rfl)
/-- The undotted cup giving the positive curl's surviving inclusion (F line 1282). -/
def positiveCurlInclusionFoam :
    (curlStrand (P := P) (k := k)).shiftBy 1 ⟶ posCurl.X.X true :=
  (curlStrandIso 1).inv ≫ curlCore.circleCup ≫ (curlCircleIso 0).hom ≫
    eqToHom posCurl_last.symm
/-- The complementary dotted cap minus the core-dot correction for the positive curl. -/
def positiveCurlProjectionFoam :
    (posCurl (P := P) (k := k)).X.X true ⟶ curlStrand.shiftBy 1 :=
  eqToHom posCurl_last ≫ (curlCircleIso 0).inv ≫
    (curlCore.circleDotCap - curlCore.circleCap ≫ curlCoreDot) ≫ (curlStrandIso 1).hom
/-- The undotted cap giving the negative curl's surviving projection. -/
def negativeCurlProjectionFoam :
    (negCurl (P := P) (k := k)).X.X false ⟶ curlStrand.shiftBy (-1) :=
  eqToHom negCurl_first ≫ (curlCircleIso 0).inv ≫ curlCore.circleCap ≫
    (curlStrandIso (-1)).hom
/-- The complementary dotted cup minus the core-dot correction for the negative curl. -/
def negativeCurlInclusionFoam :
    (curlStrand (P := P) (k := k)).shiftBy (-1) ⟶ negCurl.X.X false :=
  (curlStrandIso (-1)).inv ≫ (curlCore.circleDotCup - curlCoreDot ≫ curlCore.circleCup) ≫
    (curlCircleIso 0).hom ≫ eqToHom negCurl_first.symm
/-- The degree-minus-one foam used in the positive curl's proposed contraction. -/
def positiveCurlContractionFoam :
    (posCurl (P := P) (k := k)).X.X true ⟶ posCurl.X.X false :=
  eqToHom posCurl_last ≫ (curlCircleIso 0).inv ≫ curlCore.circleCap ≫
    (curlStrandIso (-1)).hom ≫ eqToHom posCurl_first.symm
/-- The degree-minus-one foam used in the negative curl's proposed contraction. -/
def negativeCurlContractionFoam :
    (negCurl (P := P) (k := k)).X.X true ⟶ negCurl.X.X false :=
  eqToHom negCurl_last ≫ (curlStrandIso 1).inv ≫ curlCore.circleCup ≫
    (curlCircleIso 0).hom ≫ eqToHom negCurl_first.symm
/-- The proposed positive inclusion and projection cancel on the surviving strand. -/
theorem positiveCurl_survivor :
    (positiveCurlInclusionFoam (P := P) (k := k)) ≫ positiveCurlProjectionFoam =
      𝟙 (curlStrand.shiftBy 1) := by
  simp [positiveCurlInclusionFoam, positiveCurlProjectionFoam, Category.assoc,
    Preadditive.comp_sub, Preadditive.sub_comp]
  rw [← Category.assoc (curlCore (P := P) (k := k)).circleCup, circleCup_dotCap,
    ← Category.assoc (curlCore (P := P) (k := k)).circleCup, circleCup_cap]
  simp
/-- The proposed negative inclusion and projection cancel on the surviving strand. -/
theorem negativeCurl_survivor :
    (negativeCurlInclusionFoam (P := P) (k := k)) ≫ negativeCurlProjectionFoam =
      𝟙 (curlStrand.shiftBy (-1)) := by
  simp [negativeCurlInclusionFoam, negativeCurlProjectionFoam, Category.assoc,
    Preadditive.comp_sub, Preadditive.sub_comp]
  rw [← Category.assoc (curlCore (P := P) (k := k)).circleDotCup, circleDotCup_cap,
    ← Category.assoc (curlCore (P := P) (k := k)).circleCup, circleCup_cap]
  simp

/-- Reidemeister I, positive curl (F l.1282). -/
theorem reidemeisterOne_pos :
    Nonempty (Cx.HEquiv (posCurl (P := P) (k := k)) (Cx.single (curlStrand.shiftBy 1) 0)) := by
  sorry

/-- Reidemeister I, negative curl (F l.1282). -/
theorem reidemeisterOne_neg :
    Nonempty (Cx.HEquiv (negCurl (P := P) (k := k)) (Cx.single (curlStrand.shiftBy (-1)) 0)) := by
  sorry

end ExoticS4.Gl2.Tangle.FoamCat
