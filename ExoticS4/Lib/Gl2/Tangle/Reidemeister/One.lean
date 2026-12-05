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

The four resolutions, both saddle matrices and both framed homotopy equivalences are proved
below. The equivalences use the named inclusion/projection maps introduced by PR #155 and
explicit negative cap/cup contracting homotopies. The shaded maps still require comparison
with the ETW simple-resolution normalization before the full movie functor can be claimed.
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
/-- No differential leaves the degree-zero term of a positive curl. -/
theorem positiveCurl_last_d_zero (b : Bool) : (posCurl (P := P) (k := k)).d true b = 0 :=
  match b with
  | false => Classical.byContradiction fun h =>
      (show (-1 : ℤ) ≠ 0 + 1 from by decide) (posCurl.d_deg true false h)
  | true => Classical.byContradiction fun h =>
      (show (0 : ℤ) ≠ 0 + 1 from by decide) (posCurl.d_deg true true h)

/-- The positive curl inclusion is supported at homological degree zero. -/
def positiveCurlInclusion : Cx.single ((curlStrand (P := P) (k := k)).shiftBy 1) 0 ⟶
    posCurl where
  f := fun _ b => match b with | false => 0 | true => positiveCurlInclusionFoam
  deg := by rintro _ (_ | _) h <;> first | exact (h rfl).elim | rfl
  comm := by
    rw [show (Cx.single ((curlStrand (P := P) (k := k)).shiftBy 1) 0).d = 0 from rfl,
      Limits.zero_comp]
    refine Mat_.hom_ext _ _ fun (_ : Unit) (b : Bool) => ?_
    change (0 : curlStrand.shiftBy 1 ⟶ posCurl.X.X b) =
      ∑ j : Bool, (show (curlStrand (P := P) (k := k)).shiftBy 1 ⟶ posCurl.X.X j from
        match j with | false => 0 | true => positiveCurlInclusionFoam) ≫ posCurl.d j b
    simp only [Fintype.sum_bool, positiveCurl_last_d_zero, Limits.comp_zero,
      Limits.zero_comp, add_zero]

/-- No differential enters the degree-zero term of a negative curl. -/
theorem negativeCurl_d_first_zero (b : Bool) : (negCurl (P := P) (k := k)).d b false = 0 :=
  match b with
  | false => Classical.byContradiction fun h =>
      (show (0 : ℤ) ≠ 0 + 1 from by decide) (negCurl.d_deg false false h)
  | true => Classical.byContradiction fun h =>
      (show (0 : ℤ) ≠ 1 + 1 from by decide) (negCurl.d_deg true false h)

/-- Negative curl removal, with the explicit undotted cap component. -/
def negativeCurlProjection : (negCurl (P := P) (k := k)) ⟶
    Cx.single (curlStrand.shiftBy (-1)) 0 where
  f := fun b _ => match b with | false => negativeCurlProjectionFoam | true => 0
  deg := by rintro (_ | _) _ h <;> first | rfl | exact (h rfl).elim
  comm := by
    rw [show (Cx.single ((curlStrand (P := P) (k := k)).shiftBy (-1)) 0).d = 0 from rfl,
      Limits.comp_zero]
    refine Mat_.hom_ext _ _ fun (b : Bool) (_ : Unit) => ?_
    change (∑ j : Bool, negCurl.d b j ≫
      (show negCurl.X.X j ⟶ curlStrand.shiftBy (-1) from
        match j with | false => negativeCurlProjectionFoam | true => 0)) = 0
    simp only [Fintype.sum_bool, negativeCurl_d_first_zero, Limits.comp_zero,
      Limits.zero_comp, zero_add]

/-- Transport between two presentations on the same arcs is the state cylinder. -/
theorem webEqToHom_val {E : Type} [Fintype E] [DecidableEq E]
    {W V : Web Unit E} {n : ℤ}
    (h : (⟨E, W, n⟩ : FoamCat P k Unit) = ⟨E, V, n⟩) :
    (eqToHom h).val = W.proj := by
  cases h
  rfl

omit [Invertible (2 : R)] in
/-- The inverse relabelling has a single possible nonzero entry in each row. -/
theorem transpose_relabel_mul_apply {E E' : Type} [Fintype E] [DecidableEq E]
    (W : Web Unit E) (e : E ≃ E') {J : Type} (M : Matrix (E → Bool) J R) (σ : E' → Bool) (j : J) :
    ((W.relabelMat e).transpose ⬝ M) σ j = chi (W.Adm (σ ∘ e)) * M (σ ∘ e) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ ∘ e)]
  · simp [Matrix.transpose_apply, relabelMat]
  · exact fun b _ hb => by simp [Matrix.transpose_apply, relabelMat, Ne.symm hb, chi]
  · simp

omit [CommRing k] [Algebra k R] in
/-- When the two curl arcs have equal colour, the dotted-cap correction vanishes. -/
theorem curlCore_correction_row (σ : Option Unit → Bool) (h : σ none = σ (some ()))
    (τ : Unit → Bool) :
    ((curlCore.web.addCircle.dotMat P none ⬝ curlCore.web.deathMat P -
      curlCore.web.deathMat P ⬝ (curlCore (P := P) (k := k)).web.dotMat P ()) :
      Matrix (Option Unit → Bool) (Unit → Bool) R) σ τ = 0 := by
  simp only [Matrix.sub_apply, dotMat, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hA : ∀ υ : Unit → Bool, (curlCore (P := P) (k := k)).web.Adm υ :=
    fun _ _ _ => rfl
  by_cases hc : σ ∘ some = τ
  · simp [← hc, deathMat, hA, addCircle_adm, Pigments.dot, h, chi, mul_comm]
  · simp [deathMat, hc, chi]

/-- The correction in the positive projection annihilates the saddle image. -/
theorem positiveCurl_d_projection :
    (posCurl (P := P) (k := k)).d false true ≫ positiveCurlProjectionFoam = 0 :=
  positiveCurl_projection

/-- Positive curl removal, with its dotted-cap correction and framed shift. -/
def positiveCurlProjection : (posCurl (P := P) (k := k)) ⟶
    Cx.single (curlStrand.shiftBy 1) 0 where
  f := fun b _ => match b with | false => 0 | true => positiveCurlProjectionFoam
  deg := by rintro (_ | _) _ h <;> first | exact (h rfl).elim | rfl
  comm := by
    rw [show (Cx.single ((curlStrand (P := P) (k := k)).shiftBy 1) 0).d = 0 from rfl,
      Limits.comp_zero]
    refine Mat_.hom_ext _ _ fun (b : Bool) (_ : Unit) => ?_
    change (∑ j : Bool, posCurl.d b j ≫
      (show posCurl.X.X j ⟶ curlStrand.shiftBy 1 from
        match j with | false => 0 | true => positiveCurlProjectionFoam)) = 0
    cases b <;> simp only [Fintype.sum_bool, positiveCurl_d_projection,
      positiveCurl_last_d_zero, Limits.comp_zero, Limits.zero_comp, add_zero]

/-- The two corrected curl foams are reflections of one another on colourings. -/
theorem negativeCurlInclusionFoam_val :
    (negativeCurlInclusionFoam (P := P) (k := k)).val =
      (positiveCurlProjectionFoam (P := P) (k := k)).val.transpose := by
  simp only [negativeCurlInclusionFoam, positiveCurlProjectionFoam, curlCircleIso,
    curlStrandIso, circleDotCup, circleDotCap, circleCap, circleCup, curlCoreDot,
    relabelIso, subdivisionIso, Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv,
    comp_val, webEqToHom_val, sub_eq_add_neg, add_val, neg_val, homMk,
    Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_neg,
    Matrix.transpose_transpose, dotMat, Matrix.diagonal_transpose]
  simp only [shiftBy, circleObject, subdivide, relabel, curlStrand_web, curlCircle_web,
    proj, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hpos : ∀ σ : Bool → Bool,
      ((((swapArcs (P := P) (k := k)).posCrossing Bool.false_ne_true).X.X true).web.reindex
        curlEmb).Adm σ := fun _ p _ => by cases p <;> rfl
  simp only [show (curlCore.web.deathMat P).transpose =
    (curlCore (P := P) (k := k)).web.birthMat P from rfl, hpos,
    curlCircle_adm (P := P) (k := k)]
  have hneg : ∀ σ : Bool → Bool,
      ((twoArcs (P := P) (k := k)).web.reindex curlEmb).Adm σ := fun _ _ _ => rfl
  simp only [hneg]
  rfl

/-- Reflection of the positive saddle calculation proves the negative chain condition. -/
theorem negativeCurl_inclusion_d :
    negativeCurlInclusionFoam (P := P) (k := k) ≫ negCurl.d false true = 0 := by
  apply hom_ext
  have hp := congrArg (fun f => f.val.transpose) (positiveCurl_d_projection (P := P) (k := k))
  simpa only [comp_val, zero_val, Matrix.transpose_mul, Matrix.transpose_zero,
    negativeCurlInclusionFoam_val, posCurl_d_val, negCurl_d_val, saddleMat,
    Matrix.diagonal_transpose] using hp

/-- Negative curl insertion, with the reflected dotted-cup correction. -/
def negativeCurlInclusion : Cx.single ((curlStrand (P := P) (k := k)).shiftBy (-1)) 0 ⟶
    negCurl where
  f := fun _ b => match b with | false => negativeCurlInclusionFoam | true => 0
  deg := by rintro _ (_ | _) h <;> first | rfl | exact (h rfl).elim
  comm := by
    rw [show (Cx.single ((curlStrand (P := P) (k := k)).shiftBy (-1)) 0).d = 0 from rfl,
      Limits.zero_comp]
    refine Mat_.hom_ext _ _ fun (_ : Unit) (b : Bool) => ?_
    change (0 : curlStrand.shiftBy (-1) ⟶ negCurl.X.X b) =
      ∑ j : Bool, (show curlStrand.shiftBy (-1) ⟶ negCurl.X.X j from
        match j with | false => negativeCurlInclusionFoam | true => 0) ≫ negCurl.d j b
    cases b <;> simp only [Fintype.sum_bool, negativeCurl_inclusion_d,
      negativeCurl_d_first_zero, Limits.comp_zero, Limits.zero_comp, add_zero]

/-- Inserting and then removing a positive curl is exactly the identity on the strand. -/
theorem positiveCurlInclusion_projection :
    positiveCurlInclusion (P := P) (k := k) ≫ positiveCurlProjection =
      𝟙 (Cx.single (curlStrand.shiftBy 1) 0) := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun (a b : Unit) => ?_
  cases a; cases b
  rw [Cx.id_f, Mat_.id_apply_self]
  change (∑ j : Bool,
    (show (curlStrand (P := P) (k := k)).shiftBy 1 ⟶ posCurl.X.X j from
      match j with | false => 0 | true => positiveCurlInclusionFoam) ≫
    (show posCurl.X.X j ⟶ curlStrand.shiftBy 1 from
      match j with | false => 0 | true => positiveCurlProjectionFoam)) = 𝟙 _
  simpa only [Fintype.sum_bool, Limits.zero_comp, add_zero] using
    (positiveCurl_survivor (P := P) (k := k))

/-- Inserting and then removing a negative curl is exactly the identity on the strand. -/
theorem negativeCurlInclusion_projection :
    negativeCurlInclusion (P := P) (k := k) ≫ negativeCurlProjection =
      𝟙 (Cx.single (curlStrand.shiftBy (-1)) 0) := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun (a b : Unit) => ?_
  cases a; cases b
  rw [Cx.id_f, Mat_.id_apply_self]
  change (∑ j : Bool,
    (show (curlStrand (P := P) (k := k)).shiftBy (-1) ⟶ negCurl.X.X j from
      match j with | false => negativeCurlInclusionFoam | true => 0) ≫
    (show negCurl.X.X j ⟶ curlStrand.shiftBy (-1) from
      match j with | false => negativeCurlProjectionFoam | true => 0)) = 𝟙 _
  simpa only [Fintype.sum_bool, Limits.zero_comp, zero_add] using
    (negativeCurl_survivor (P := P) (k := k))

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

/-- The negative contraction is the reflection of the positive contraction (F l.1282). -/
theorem negativeCurlContractionFoam_val :
    (negativeCurlContractionFoam (P := P) (k := k)).val =
      (positiveCurlContractionFoam (P := P) (k := k)).val.transpose := by
  simp only [negativeCurlContractionFoam, positiveCurlContractionFoam, curlCircleIso,
    curlStrandIso, circleCap, circleCup,
    relabelIso, subdivisionIso, Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv,
    comp_val, webEqToHom_val, homMk,
    Matrix.transpose_mul,
    Matrix.transpose_transpose]
  simp only [shiftBy, circleObject, subdivide, relabel, curlStrand_web, curlCircle_web,
    proj, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hpos : ∀ σ : Bool → Bool,
      ((((swapArcs (P := P) (k := k)).posCrossing Bool.false_ne_true).X.X true).web.reindex
        curlEmb).Adm σ := fun _ p _ => by cases p <;> rfl
  simp only [show (curlCore.web.deathMat P).transpose =
    (curlCore (P := P) (k := k)).web.birthMat P from rfl, hpos,
    curlCircle_adm (P := P) (k := k)]
  have hneg : ∀ σ : Bool → Bool,
      ((twoArcs (P := P) (k := k)).web.reindex curlEmb).Adm σ := fun _ _ _ => rfl
  simp only [hneg]
  rfl


/-- The negative projection is the reflection of the positive inclusion (F l.1282). -/
theorem negativeCurlProjectionFoam_val :
    (negativeCurlProjectionFoam (P := P) (k := k)).val =
      (positiveCurlInclusionFoam (P := P) (k := k)).val.transpose := by
  simp only [negativeCurlProjectionFoam, positiveCurlInclusionFoam, curlCircleIso,
    curlStrandIso, circleCap, circleCup,
    relabelIso, subdivisionIso, Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv,
    comp_val, webEqToHom_val, homMk,
    Matrix.transpose_mul,
    Matrix.transpose_transpose]
  simp only [shiftBy, circleObject, subdivide, relabel, curlStrand_web, curlCircle_web,
    proj, Matrix.diagonal_transpose, Matrix.mul_assoc]
  simp only [curlCircle_adm (P := P) (k := k)]
  have hneg : ∀ σ : Bool → Bool,
      ((twoArcs (P := P) (k := k)).web.reindex curlEmb).Adm σ := fun _ _ _ => rfl
  simp only [hneg]
  simp only [negCrossing, Cx.twoTerm, Cx.twoTermX, transpose_birthMat]
  change (Matrix.diagonal fun σ : Bool → Bool =>
    (chi (((twoArcs (P := P) (k := k)).web.reindex curlEmb).Adm σ) : R)) ⬝ _ = _
  simp only [hneg]
  rfl

/-- The negative cup contracts the last resolution (F l.1282). -/
theorem negativeCurl_contraction :
    (negativeCurlContractionFoam (P := P) (k := k)) ≫ negCurl.d false true =
      𝟙 (negCurl.X.X true) := by
  apply hom_ext
  have hp := congrArg (fun f => f.val.transpose) (positiveCurl_contraction (P := P) (k := k))
  simpa only [comp_val, negativeCurlContractionFoam_val, posCurl_d_val, negCurl_d_val,
    id_val, Matrix.transpose_mul, saddleMat, proj, Matrix.diagonal_transpose,
    posCurl_first, negCurl_last, shiftBy] using hp
/-- The negative survivor and contractible terms resolve the identity (F l.1282). -/
theorem negativeCurl_resolution :
    (negativeCurlProjectionFoam (P := P) (k := k)) ≫ negativeCurlInclusionFoam +
      negCurl.d false true ≫ negativeCurlContractionFoam = 𝟙 (negCurl.X.X false) := by
  apply hom_ext
  change (negativeCurlProjectionFoam (P := P) (k := k)).val ⬝ negativeCurlInclusionFoam.val +
    (negCurl.d false true).val ⬝ negativeCurlContractionFoam.val = curlCircle.web.proj
  have hp := congrArg (fun f => f.val.transpose) (positiveCurl_resolution (P := P) (k := k))
  change @Eq (Matrix (Bool → Bool) (Bool → Bool) R) _ _ at hp
  change @Eq (Matrix (Bool → Bool) (Bool → Bool) R) _ _
  have hpos : ∀ σ : Bool → Bool, ((posCurl (P := P) (k := k)).X.X true).web.Adm σ :=
    fun _ p _ => by cases p <;> rfl
  simp only [comp_val, add_val, negativeCurlProjectionFoam_val,
    negativeCurlInclusionFoam_val, negativeCurlContractionFoam_val, posCurl_d_val,
    negCurl_d_val, id_val, Matrix.transpose_mul, Matrix.transpose_add, saddleMat, proj,
    Matrix.diagonal_transpose, hpos, curlCircle_adm] at hp ⊢
  convert hp using 1
  ext σ τ
  by_cases h : σ = τ <;> simp [h]
/-- Only the false-to-true differential can be nonzero. -/
private theorem negCurl_d_off (a b : Bool) (h : a ≠ false ∨ b ≠ true) :
    (negCurl (P := P) (k := k)).d a b = 0 := by
  cases a <;> cases b <;> first
    | exact (reindex curlEmb).map_zero _ _
    | exact (h.elim (fun h => h rfl) (fun h => h rfl)).elim
/-- The negative cup gives the negative curl contracting homotopy (F l.1282). -/
theorem negativeCurl_hom_inv :
    Cx.Homotopic ((negativeCurlProjection (P := P) (k := k)) ≫ negativeCurlInclusion)
      (𝟙 negCurl) := by
  refine ⟨⟨fun a b => match a, b with
    | true, false => -negativeCurlContractionFoam | _, _ => 0, ?_, ?_⟩⟩
  · rintro (_ | _) (_ | _) h <;> first | exact (h rfl).elim | rfl
  · refine Mat_.hom_ext _ _ fun (a b : Bool) => ?_
    simp only [Cx.comp_f, Cx.id_f, Mat_.comp_apply, Mat_.add_apply]
    change (∑ j : Unit, _) = (∑ j : Bool, _) + (∑ j : Bool, _) + _
    rw [Fintype.sum_bool, Fintype.sum_bool]
    cases a <;> cases b
    all_goals simp [negativeCurlProjection, negativeCurlInclusion, Cx.single,
      negCurl_d_off, Preadditive.comp_neg, Preadditive.neg_comp, negativeCurl_contraction]
    simpa only [Preadditive.neg_comp, Preadditive.comp_neg, sub_eq_add_neg, add_comm] using
      (eq_sub_iff_add_eq.mpr (negativeCurl_resolution (P := P) (k := k)))
/-- The negative R1 equivalence, with the named maps from #155 (F l.1282). -/
def reidemeisterOneNeg :
    Cx.HEquiv (negCurl (P := P) (k := k)) (Cx.single (curlStrand.shiftBy (-1)) 0) where
  hom := negativeCurlProjection
  inv := negativeCurlInclusion
  hom_inv := negativeCurl_hom_inv
  inv_hom := Cx.Homotopic.of_eq negativeCurlInclusion_projection

/-- Reidemeister I, positive curl (F l.1282). -/
theorem reidemeisterOne_pos :
    Nonempty (Cx.HEquiv (posCurl (P := P) (k := k)) (Cx.single (curlStrand.shiftBy 1) 0)) := by
  exact ⟨reidemeisterOnePos⟩

/-- Reidemeister I, negative curl (F l.1282). -/
theorem reidemeisterOne_neg :
    Nonempty (Cx.HEquiv (negCurl (P := P) (k := k)) (Cx.single (curlStrand.shiftBy (-1)) 0)) := by
  exact ⟨reidemeisterOneNeg⟩

end ExoticS4.Gl2.Tangle.FoamCat
