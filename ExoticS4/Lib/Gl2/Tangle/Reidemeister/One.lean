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

/-- Equality transport between presentations with the same arc type acts by the projector. -/
private theorem mk_eqToHom_val {E : Type} [Fintype E] [DecidableEq E]
    {W W' : Web Unit E} {n n' : ℤ}
    (h : (⟨E, W, n⟩ : FoamCat P k Unit) = ⟨E, W', n'⟩) :
    (eqToHom h).val = W.proj := by
  cases h
  rfl
/-- The strand comparison matrix is the insertion cylinder followed by renaming (F l.1282). -/
theorem curlStrandIso_hom_val (n : ℤ) : ((curlStrandIso (P := P) (k := k) n).hom).val =
    (curlCore (P := P) (k := k)).web.insertMat () ⬝
      ((curlCore (P := P) (k := k)).web.subdivide ()).relabelMat curlArcEquiv := by
  simp only [curlStrandIso, Iso.trans_hom, subdivisionIso, relabelIso, eqToIso.hom,
    comp_val, homMk_val, mk_eqToHom_val]
  change (curlCore (P := P) (k := k)).web.insertMat () ⬝
    (((curlCore (P := P) (k := k)).web.subdivide ()).relabelMat curlArcEquiv ⬝
    (((curlCore (P := P) (k := k)).web.subdivide ()).relabel curlArcEquiv).proj) = _
  rw [(supported_relabelMat (R := R) ((curlCore (P := P) (k := k)).web.subdivide ()) curlArcEquiv).mul_proj]
/-- The circle comparison matrix is the arc renaming (F l.1282). -/
theorem curlCircleIso_hom_val (n : ℤ) : ((curlCircleIso (P := P) (k := k) n).hom).val =
    (curlCore (P := P) (k := k)).web.addCircle.relabelMat curlArcEquiv := by
  simp only [curlCircleIso, Iso.trans_hom, relabelIso, eqToIso.hom,
    comp_val, homMk_val, mk_eqToHom_val]
  change (curlCore (P := P) (k := k)).web.addCircle.relabelMat curlArcEquiv ⬝
    ((curlCore (P := P) (k := k)).web.addCircle.relabel curlArcEquiv).proj = _
  exact (supported_relabelMat (R := R) _ _).mul_proj
/-- The positive curl saddle is a dotted cup plus the core-dot correction (F l.1282). -/
theorem positiveCurl_saddle_fromCore :
    (curlStrandIso (P := P) (k := k) (-1)).hom ≫ eqToHom posCurl_first.symm ≫
      posCurl.d false true ≫ eqToHom posCurl_last =
    (curlCore.circleDotCup + curlCoreDot ≫ curlCore.circleCup) ≫ (curlCircleIso 0).hom := by
  apply hom_ext
  simp only [comp_val, mk_eqToHom_val]
  change (curlStrandIso (P := P) (k := k) (-1)).hom.val ⬝
    ((posCurl.X.X false).web.proj ⬝ ((posCurl.d false true).val ⬝ (posCurl.X.X true).web.proj)) = _
  rw [((posCurl (P := P) (k := k)).d false true).property.supported.mul_proj,
    ((posCurl (P := P) (k := k)).d false true).property.supported.proj_mul]
  simp only [curlStrandIso_hom_val, curlCircleIso_hom_val, posCurl_d_val,
    circleDotCup, circleCup, curlCoreDot, homMk_val, comp_val, add_val]
  ext σ τ
  simp only [saddleMat, Matrix.mul_diagonal, mul_relabelMat_apply, dotMat,
    Matrix.add_apply, Matrix.diagonal_mul]
  simp only [insertMat, birthMat, eq_extend_iff, subdivide_adm, addCircle_adm,
    curlCircle_adm]
  simp [funext_iff, Function.comp_def, curlArcEquiv, curlCore, Adm,
    addCircle_adm, circleObject, shiftBy, addCircle]
  simp only [Unique.forall_iff, chi_pos trivial]
  simp only [one_mul, mul_one]
  change chi (τ true = σ () ∧ τ false = σ ()) * chi (τ true = τ false) *
    (chi (τ false = τ true) * (P.r (τ false) : R)) =
    chi (τ false = σ ()) * (((P.r (τ true))⁻¹ : Rˣ) : R) * P.dot true τ +
      P.dot () σ * (chi (τ false = σ ()) * (((P.r (τ true))⁻¹ : Rˣ) : R))
  by_cases hs : τ false = σ ()
  · have hdot : P.dot () σ = P.dot false τ := by simp only [Pigments.dot, hs]
    simp only [hdot, ← hs, and_self]
    by_cases hc : τ false = τ true
    · simp only [hc, chi_pos trivial, one_mul, and_self]
      rw [mul_comm (P.dot false τ), ← mul_add, add_comm (P.dot true τ),
        P.dot_add_dot_apply_of_eq hc, pow_two, ← mul_assoc, Units.inv_mul, one_mul]
    · simp only [chi, hc, Ne.symm hc, and_true, if_false, if_true, zero_mul, one_mul]
      rw [mul_comm (P.dot false τ), ← mul_add, add_comm (P.dot true τ),
        P.dot_add_dot_apply_of_ne hc, mul_zero]
  · simp [chi, hs]
/-- The positive differential in bare-circle coordinates (F l.1282). -/
theorem positiveCurl_saddle :
    (posCurl (P := P) (k := k)).d false true =
      (curlStrandIso (-1)).inv ≫ (curlCore.circleDotCup + curlCoreDot ≫ curlCore.circleCup) ≫
        (curlCircleIso 0).hom ≫ eqToHom posCurl_last.symm := by
  simpa [Category.assoc] using congrArg
    (fun f => (curlStrandIso (P := P) (k := k) (-1)).inv ≫ f ≫ eqToHom posCurl_last.symm)
    (positiveCurl_saddle_fromCore (P := P) (k := k))
/-- The positive survivor projection is a chain map (F l.1282). -/
theorem positiveCurl_projection :
    (posCurl (P := P) (k := k)).d false true ≫ positiveCurlProjectionFoam = 0 := by
  simp [positiveCurl_saddle, positiveCurlProjectionFoam, Category.assoc,
    Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_sub, Preadditive.sub_comp]
  simp only [← Category.assoc (curlCore (P := P) (k := k)).circleDotCup,
    ← Category.assoc (curlCore (P := P) (k := k)).circleCup,
    circleDotCup_dotCap, circleDotCup_cap, circleCup_dotCap, circleCup_cap,
    Category.id_comp, Limits.zero_comp, Limits.comp_zero, add_zero, zero_add, sub_self]
/-- The cap contracts the first positive resolution (F l.1282). -/
theorem positiveCurl_contraction :
    (posCurl (P := P) (k := k)).d false true ≫ positiveCurlContractionFoam =
      𝟙 (posCurl.X.X false) := by
  simp [positiveCurl_saddle, positiveCurlContractionFoam, Category.assoc,
    Preadditive.add_comp, Preadditive.comp_add]
  simp [← Category.assoc (curlCore (P := P) (k := k)).circleDotCup,
    ← Category.assoc (curlCore (P := P) (k := k)).circleCup,
    circleDotCup_cap, circleCup_cap]
/-- The positive survivor and contractible summands resolve the identity (F l.1282). -/
theorem positiveCurl_resolution :
    (positiveCurlProjectionFoam (P := P) (k := k)) ≫ positiveCurlInclusionFoam +
      positiveCurlContractionFoam ≫ posCurl.d false true = 𝟙 (posCurl.X.X true) := by
  simp [positiveCurlProjectionFoam, positiveCurlInclusionFoam,
    positiveCurlContractionFoam, positiveCurl_saddle, Category.assoc,
    Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_sub, Preadditive.sub_comp]
  simpa [Category.assoc, Preadditive.comp_add, Preadditive.add_comp,
    shiftBy, circleObject, curlCore] using congrArg
    (fun f => eqToHom (posCurl_last (P := P) (k := k)) ≫ (curlCircleIso 0).inv ≫
      f ≫ (curlCircleIso 0).hom ≫ eqToHom posCurl_last.symm)
    (circle_resolution (curlCore (P := P) (k := k)))
/-- Only the false-to-true differential can be nonzero. -/
private theorem posCurl_d_off (a b : Bool) (h : a ≠ false ∨ b ≠ true) :
    (posCurl (P := P) (k := k)).d a b = 0 := by
  cases a <;> cases b <;> first
    | exact (reindex curlEmb).map_zero _ _
    | exact (h.elim (fun h => h rfl) (fun h => h rfl)).elim
/-- The explicit normalized positive R1 projection (F l.1282). -/
def positiveCurlProjection :
    posCurl (P := P) (k := k) ⟶ Cx.single (curlStrand.shiftBy 1) 0 where
  f := fun b _ => match b with | false => 0 | true => positiveCurlProjectionFoam
  deg := by
    rintro (_ | _) _ h
    · exact (h rfl).elim
    · rfl
  comm := by
    rw [show (Cx.single (curlStrand.shiftBy 1) 0).d = 0 from rfl, Limits.comp_zero]
    refine Mat_.hom_ext _ _ fun (b : Bool) (_ : Unit) => ?_
    change (∑ l : Bool, posCurl.d b l ≫ (match l with
      | false => 0 | true => positiveCurlProjectionFoam)) = 0
    rw [Fintype.sum_bool]
    cases b <;> simp [posCurl_d_off, positiveCurl_projection]
/-- The explicit normalized positive R1 inclusion (F l.1282). -/
def positiveCurlInclusion :
    Cx.single (curlStrand.shiftBy 1) 0 ⟶ posCurl (P := P) (k := k) where
  f := fun _ b => match b with | false => 0 | true => positiveCurlInclusionFoam
  deg := by
    rintro _ (_ | _) h
    · exact (h rfl).elim
    · rfl
  comm := by
    rw [show (Cx.single (curlStrand.shiftBy 1) 0).d = 0 from rfl, Limits.zero_comp]
    refine Mat_.hom_ext _ _ fun (_ : Unit) (b : Bool) => ?_
    change (0 : (curlStrand.shiftBy 1) ⟶ posCurl.X.X b) = ∑ l : Bool, (show (curlStrand.shiftBy 1) ⟶ posCurl.X.X l from
      match l with | false => 0 | true => positiveCurlInclusionFoam) ≫ posCurl.d l b
    rw [Fintype.sum_bool]
    cases b <;> simp [posCurl_d_off]
/-- The negative cap gives the positive curl contracting homotopy (F l.1282). -/
theorem positiveCurl_hom_inv :
    Cx.Homotopic ((positiveCurlProjection (P := P) (k := k)) ≫ positiveCurlInclusion)
      (𝟙 posCurl) := by
  refine ⟨⟨fun a b => match a, b with
    | true, false => -positiveCurlContractionFoam | _, _ => 0, ?_, ?_⟩⟩
  · rintro (_ | _) (_ | _) h <;> first | exact (h rfl).elim | rfl
  · refine Mat_.hom_ext _ _ fun (a b : Bool) => ?_
    simp only [Cx.comp_f, Cx.id_f, Mat_.comp_apply, Mat_.add_apply]
    change (∑ j : Unit, _) = (∑ j : Bool, _) + (∑ j : Bool, _) + _
    rw [Fintype.sum_bool, Fintype.sum_bool]
    cases a <;> cases b
    all_goals simp [positiveCurlProjection, positiveCurlInclusion, Cx.single,
      posCurl_d_off, Preadditive.comp_neg, Preadditive.neg_comp, positiveCurl_contraction]
    simpa only [Preadditive.neg_comp, sub_eq_add_neg, add_comm] using
      (eq_sub_iff_add_eq.mpr (positiveCurl_resolution (P := P) (k := k)))
/-- The positive normalized maps compose to the strand identity (F l.1282). -/
theorem positiveCurl_inv_hom :
    Cx.Homotopic ((positiveCurlInclusion (P := P) (k := k)) ≫ positiveCurlProjection)
      (𝟙 (Cx.single (curlStrand.shiftBy 1) 0)) := by
  refine Cx.Homotopic.of_eq (Cx.hom_ext ?_)
  refine Mat_.hom_ext _ _ fun (a b : Unit) => ?_
  cases a; cases b
  simp only [Cx.comp_f, Cx.id_f, Mat_.comp_apply]
  change (∑ j : Bool, _) = _
  rw [Fintype.sum_bool]
  simp [positiveCurlInclusion, positiveCurlProjection, Cx.single, positiveCurl_survivor]
/-- The positive R1 equivalence, with explicit normalized maps (F l.1282). -/
def reidemeisterOnePos :
    Cx.HEquiv (posCurl (P := P) (k := k)) (Cx.single (curlStrand.shiftBy 1) 0) where
  hom := positiveCurlProjection
  inv := positiveCurlInclusion
  hom_inv := positiveCurl_hom_inv
  inv_hom := positiveCurl_inv_hom

/-- Reidemeister I, positive curl (F l.1282). -/
theorem reidemeisterOne_pos :
    Nonempty (Cx.HEquiv (posCurl (P := P) (k := k)) (Cx.single (curlStrand.shiftBy 1) 0)) := by
  exact ⟨reidemeisterOnePos⟩

/-- Reidemeister I, negative curl (F l.1282). -/
theorem reidemeisterOne_neg :
    Nonempty (Cx.HEquiv (negCurl (P := P) (k := k)) (Cx.single (curlStrand.shiftBy (-1)) 0)) := by
  sorry

end ExoticS4.Gl2.Tangle.FoamCat
