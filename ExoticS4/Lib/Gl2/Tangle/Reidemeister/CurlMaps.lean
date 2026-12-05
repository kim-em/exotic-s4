/-
Explicit Reidemeister I chain maps (F l.1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.One

/-!
# Named curl chain maps

The component foams are the explicit cup/cap formulas in `Reidemeister.One`. No witness
is extracted from either admitted Reidemeister equivalence. The framed shifts are those of
F l.1281–1282. Comparing this shaded presentation with the ETW simple-resolution normalization
is a separate obligation; these definitions alone do not assert the movie moves.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open Equiv CategoryTheory Web

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

namespace FoamCat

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
    (posCurl (P := P) (k := k)).d false true ≫ positiveCurlProjectionFoam = 0 := by
  apply hom_ext
  simp only [positiveCurlProjectionFoam, curlCircleIso, curlStrandIso, comp_val, posCurl_d_val,
    Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv, webEqToHom_val, sub_eq_add_neg,
    add_val, neg_val, circleDotCap, circleCap, curlCoreDot, relabelIso, subdivisionIso,
    homMk]
  ext σ τ
  simp only [saddleMat, proj, Matrix.mul_assoc, Matrix.diagonal_mul,
    transpose_relabel_mul_apply]
  by_cases h : σ false = σ true
  · have hz := curlCore_correction_row (P := P) (k := k) (σ ∘ curlArcEquiv)
      (show (σ ∘ curlArcEquiv) none = (σ ∘ curlArcEquiv) (some ()) from h.symm)
    rw [← sub_eq_add_neg, Matrix.mul_apply]
    dsimp only [curlCore, shiftBy, circleObject] at hz ⊢
    simp only [hz, zero_mul, Finset.sum_const_zero, mul_zero, zero_val, Matrix.zero_apply]
  · simp [chi, h]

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

end FoamCat
end ExoticS4.Gl2.Tangle
