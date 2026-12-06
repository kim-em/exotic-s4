/- Actual curl entries used in the overlapping MM7 test (F l.1281–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM7Assembly
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.OneCoefficients

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace ExoticS4.Gl2.Tangle.MovieTool.MM7Recut
open CategoryTheory Equiv
open scoped Web
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The two circle arc colours in the actual curl presentation. -/
def curlState (s t : Bool) : Bool → Bool := fun b => if b then t else s

omit [Invertible (2 : R)] in
private theorem transpose_insert_mul_apply {C E J : Type} [Fintype E] [DecidableEq E]
    (W : Web C E) (a : E) (M : (E → Bool) → J → R)
    (τ : Option E → Bool) (j : J) :
    ((W.insertMat a).transpose ⬝ M) τ j =
      Web.chi ((W.subdivide a).Adm τ) * M (τ ∘ some) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ ∘ some)]
  · simp [Matrix.transpose_apply, Web.insertMat, Web.eq_extend_iff,
      Web.subdivide_adm, Web.chi]
    congr 1
    apply propext
    rw [Web.eq_extend_iff, Web.subdivide_adm]
    simp
  · intro b _ hb
    simp [Matrix.transpose_apply, Web.insertMat, Web.eq_extend_iff, Web.chi, Ne.symm hb]
  · simp

/-- The actual positive R1 cup has its undotted generic-fibre coefficient. -/
theorem positiveInsertion_entry (s t : Bool) :
    (FoamCat.positiveCurlInclusionFoam (P := P) (k := k)).val
      (fun _ => s) (curlState s t) = ((P.r t)⁻¹ : Rˣ) := by
  simp only [FoamCat.positiveCurlInclusionFoam, FoamCat.curlStrandIso,
    FoamCat.curlCircleIso, Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv,
    FoamCat.comp_val, FoamCat.webEqToHom_val, FoamCat.subdivisionIso,
    FoamCat.relabelIso, FoamCat.homMk_val, FoamCat.circleCup]
  simp only [Matrix.mul_assoc, Web.proj, Matrix.diagonal_mul]
  erw [Web.chi_pos (R := R) ((FoamCat.curlStrand_adm (P := P) (k := k) (fun _ => s)).mpr rfl),
    one_mul]
  erw [FoamCat.transpose_relabel_mul_apply, transpose_insert_mul_apply]
  simp only [← Matrix.mul_assoc, Matrix.mul_diagonal, Web.mul_relabelMat_apply]
  simp [FoamCat.curlCore, FoamCat.shiftBy, FoamCat.subdivide, FoamCat.circleObject,
    Web.Adm, Web.birthMat, Web.subdivide_adm, Web.addCircle_adm, Web.relabel_adm,
    FoamCat.twoArcs, Web.reindex, FoamCat.curlEmb, Function.comp_def, Web.chi,
    FoamCat.curlArcEquiv, curlState, funext_iff]
  simp [Web.addCircle, Option.forall]
  rfl

/-- The actual decorated negative cup retains the difference of the two dot roots. -/
theorem negativeInsertion_raw (s t : Bool) :
    (FoamCat.negativeCurlInclusionFoam (P := P) (k := k)).val
      (fun _ => s) (curlState s t) =
      (⅟2 * (P.r t : R) ^ 2 - ⅟2 * (P.r s : R) ^ 2) * ((P.r t)⁻¹ : Rˣ) := by
  simp only [FoamCat.negativeCurlInclusionFoam, FoamCat.curlStrandIso,
    FoamCat.curlCircleIso, Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv,
    FoamCat.comp_val, FoamCat.webEqToHom_val, FoamCat.subdivisionIso,
    FoamCat.relabelIso, FoamCat.homMk_val, FoamCat.circleCup, FoamCat.circleDotCup,
    FoamCat.curlCoreDot, sub_eq_add_neg, FoamCat.add_val, FoamCat.neg_val]
  simp only [Matrix.mul_assoc, Web.proj, Matrix.diagonal_mul]
  erw [Web.chi_pos (R := R) ((FoamCat.curlStrand_adm (P := P) (k := k) (fun _ => s)).mpr rfl),
    one_mul]
  erw [FoamCat.transpose_relabel_mul_apply, transpose_insert_mul_apply]
  simp only [← Matrix.mul_assoc, Matrix.mul_diagonal, Web.mul_relabelMat_apply]
  simp [FoamCat.curlCore, FoamCat.shiftBy, FoamCat.subdivide, FoamCat.circleObject,
    Web.Adm, Web.birthMat, Web.subdivide_adm, Web.addCircle_adm, Web.relabel_adm,
    FoamCat.twoArcs, Web.reindex, FoamCat.curlEmb, Function.comp_def, Web.chi,
    FoamCat.curlArcEquiv, curlState, funext_iff]
  simp [Web.addCircle, Option.forall]
  simp only [Web.dotMat, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp [Web.birthMat, Web.Adm, Web.chi, Function.comp_def, Pigments.dot, funext_iff]
  change (((P.r t)⁻¹ : Rˣ) : R) * (⅟2 * (P.r t : R) ^ 2) +
    -(⅟2 * (P.r s : R) ^ 2 * (((P.r t)⁻¹ : Rˣ) : R)) = _
  ring

/-- The actual negative insertion is zero on equal strand and circle pigments. -/
theorem negativeInsertion_equal_zero (s : Bool) :
    (FoamCat.negativeCurlInclusionFoam (P := P) (k := k)).val
      (fun _ => s) (curlState s s) = 0 := by
  simp only [negativeInsertion_raw, sub_self, zero_mul]

/-- On opposite pigments the actual negative insertion has coefficient `r_(not s)`. -/
theorem negativeInsertion_opposite (s : Bool) :
    (FoamCat.negativeCurlInclusionFoam (P := P) (k := k)).val
      (fun _ => s) (curlState s (!s)) = (P.r (!s) : R) :=
  (negativeInsertion_raw s (!s)).trans
    ((FoamCat.RI.positiveRemoval_raw (P := P) (k := k) s (!s)).symm.trans
      (FoamCat.RI.positiveRemoval_entry (P := P) (k := k) s))

/-- Boundary support kills negative-cup states with the wrong strand pigment. -/
theorem negativeInsertion_boundary_zero (s t u : Bool) (h : t ≠ s) :
    (FoamCat.negativeCurlInclusionFoam (P := P) (k := k)).val
      (fun _ => s) (curlState t u) = 0 := by
  by_contra hn
  have hb : s = t := congrFun
    ((FoamCat.negativeCurlInclusionFoam (P := P) (k := k)).property.supported
      (fun _ => s) (curlState t u) hn).2.2.1 ()
  exact h hb.symm

/-- The actual negative cup has one surviving target colouring for each strand pigment. -/
theorem negativeInsertion_val (s : Bool) (τ : Bool → Bool) :
    (FoamCat.negativeCurlInclusionFoam (P := P) (k := k)).val (fun _ => s) τ =
      Web.chi (τ = curlState s (!s)) * (P.r (!s) : R) := by
  let f : (Bool → Bool) → (Bool → Bool) → R :=
    (FoamCat.negativeCurlInclusionFoam (P := P) (k := k)).val
  have hequal (a : Bool) : f (fun _ => a) (curlState a a) = 0 :=
    negativeInsertion_equal_zero (P := P) (k := k) a
  have hopp (a : Bool) : f (fun _ => a) (curlState a (!a)) = (P.r (!a) : R) :=
    negativeInsertion_opposite (P := P) (k := k) a
  have hbd (a b c : Bool) (h : b ≠ a) : f (fun _ => a) (curlState b c) = 0 :=
    negativeInsertion_boundary_zero (P := P) (k := k) a b c h
  change f (fun _ => s) τ = _
  have hτ : τ = curlState (τ false) (τ true) :=
    funext (fun b => by cases b <;> rfl)
  rw [hτ]
  cases s <;> cases h0 : τ false <;> cases h1 : τ true
  all_goals simp [hequal, hopp, hbd, Web.chi, curlState, funext_iff]
  all_goals first | exact hopp false | exact hopp true

/-- The surviving four-arc state after inserting the second curl. -/
def nestedState (s t : Bool) : Bool ⊕ Bool → Bool
  | .inl true => s
  | .inr true => !t
  | _ => t

private theorem beta_mul_apply {J : Type} (M : (Bool ⊕ Bool → Bool) → J → R)
    (σ : Bool ⊕ Bool → Bool) (j : J) :
    ((FoamCat.RII.beta (P := P) (k := k)).val ⬝ M) σ j =
      Web.chi ((Web.bigonResolution true false).Adm σ) *
        (((P.r (σ (.inl false)))⁻¹ : Rˣ) : R) *
          M (FoamCat.RII.expandA (FoamCat.RII.boundary σ)) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single
    (FoamCat.RII.expandA (FoamCat.RII.boundary σ))]
  · simp [FoamCat.RII.beta_apply, Web.chi]
  · intro b _ hb
    simp [FoamCat.RII.beta_apply, Web.chi, hb]
  · simp

/-- Actual R2 correction entry at the overlapping circle vertex. -/
theorem r2Projection_entry (s t : Bool) :
    ((FoamCat.RII.antiparallelProjection (P := P) (k := k)).f (true, false) ()).val
      (nestedState s t) (fun _ => s) =
      Web.chi (s = !t) * (((P.r t)⁻¹ : Rˣ) : R) * (P.r s : R) := by
  dsimp [FoamCat.RII.antiparallelProjection]
  simp only [FoamCat.comp_val, FoamCat.neg_val, FoamCat.RII.edgeB_val,
    Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  erw [neg_neg]
  erw [beta_mul_apply, Matrix.diagonal_mul, FoamCat.RII.isoC_inv_apply]
  simp [Web.bigonResolution_adm, nestedState, FoamCat.RII.expandA,
    FoamCat.RII.expandC, FoamCat.RII.boundary, Web.chi, funext_iff, Sum.forall]
  cases s <;> cases t <;> simp

end ExoticS4.Gl2.Tangle.MovieTool.MM7Recut
