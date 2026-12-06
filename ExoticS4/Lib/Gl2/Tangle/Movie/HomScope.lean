/- Scope of the MM11 local Hom bound (Bar-Natan §8.3, Lemma 8.6; F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Cancellation

/-!
# The interval Hom bound cannot be imposed on arbitrary webs

MM11's exact cancellation theorem accepts any exterior web `X`. Its local rank-one
certificate must instead concern the interval in the support disc. A closed circle
has two degree-zero delooping projectors; the projector below cannot be a scalar
identity when `X` has an admissible state over a nontrivial coefficient ring.
This is a restriction on a proposed formal certificate, not a defect in Lemma 8.6,
which concerns crossingless pairings without closed circle components.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle.FoamCat
open CategoryTheory
variable {R : Type*} [CommRing R] {P : Pigments R}
  {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)] {C : Type}

/-- The degree-zero projector onto the lower-shift summand of an actual circle. -/
def lowerCircleProjector (X : FoamCat P k C) : X.circleObject ⟶ X.circleObject :=
  X.circleCap ≫ X.circleDotCup

/-- The other summand sees zero, using the actual undotted cup-cap relation. -/
theorem lowerCircleProjector_upper (X : FoamCat P k C) :
    X.circleCup ≫ lowerCircleProjector X ≫ X.circleDotCap = 0 := by
  simp only [lowerCircleProjector, ← Category.assoc, circleCup_cap, Limits.zero_comp]

/-- The lower summand sees the identity, using the dotted cup-cap relation. -/
theorem lowerCircleProjector_lower (X : FoamCat P k C) :
    X.circleDotCup ≫ lowerCircleProjector X ≫ X.circleCap = 𝟙 (X.shiftBy (-1)) := by
  simp only [lowerCircleProjector, ← Category.assoc, circleDotCup_cap, Category.id_comp]

/-- This is an idempotent in the actual generated foam category. -/
theorem lowerCircleProjector_idempotent (X : FoamCat P k C) :
    lowerCircleProjector X ≫ lowerCircleProjector X = lowerCircleProjector X := by
  simpa only [lowerCircleProjector, Category.assoc, Category.id_comp] using
    congrArg (fun f => X.circleCap ≫ f ≫ X.circleDotCup) (circleDotCup_cap X)

/-- A genuine degree-zero circle endomorphism is not a scalar identity, even over
all of R. Thus passing to the generic fibre does not fix the unrestricted Hom claim. -/
theorem lowerCircleProjector_ne_smul [Nontrivial R] (X : FoamCat P k C)
    (σ : X.E → Bool) (hσ : X.web.Adm σ) (c : k) :
    lowerCircleProjector X ≠ c • 𝟙 X.circleObject := by
  intro h
  have hu : c • 𝟙 (X.shiftBy 1) = 0 := by
    simpa only [h, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp,
      circleCup_dotCap] using lowerCircleProjector_upper X
  have hc : algebraMap k R c = 0 := by
    simpa only [smul_val, id_val, shiftBy, Matrix.smul_apply, Algebra.smul_def,
      X.web.proj_apply_self (R := R) σ, Web.chi_pos hσ, mul_one, zero_val,
      Matrix.zero_apply] using
      congrArg (fun f : X.shiftBy 1 ⟶ X.shiftBy 1 => f.val σ σ) hu
  have hp : lowerCircleProjector X = 0 :=
    hom_ext (Matrix.ext fun τ υ => by
      simp only [h, smul_val, Matrix.smul_apply, Algebra.smul_def, hc, zero_mul,
        zero_val, Matrix.zero_apply])
  have hl : (𝟙 (X.shiftBy (-1)) : X.shiftBy (-1) ⟶ X.shiftBy (-1)) = 0 := by
    simpa only [hp, Limits.comp_zero, Limits.zero_comp] using
      (lowerCircleProjector_lower X).symm
  exact one_ne_zero (by
    simpa only [id_val, shiftBy, X.web.proj_apply_self (R := R) σ, Web.chi_pos hσ,
      zero_val, Matrix.zero_apply] using
      congrArg (fun f : X.shiftBy (-1) ⟶ X.shiftBy (-1) => f.val σ σ) hl)

/-- In particular the identity-generator certificate target is false for a circle.
MM11's unrestricted exterior parameter cannot be used as the local simple model. -/
theorem circle_no_identityCertificate [Nontrivial R] (X : FoamCat P k C)
    (σ : X.E → Bool) (hσ : X.web.Adm σ) :
    ¬ CrossinglessCertificateTarget X.circleObject := by
  exact fun ⟨S, hS⟩ => (S.spans (Cx.singleMap (lowerCircleProjector X) 0)).elim fun c hc =>
    lowerCircleProjector_ne_smul X σ hσ c (by
      simpa only [hS, Cx.singleMap, Cx.smulMap, Cx.id_f, Cx.single,
        Mat_.id_apply_self] using congrArg (fun f => f.f () ()) (Cx.single_homotopic_eq hc))

/-- Every exterior admits the constant-false state, giving an unconditional obstruction
for its circle extension over any nontrivial generic-fibre ring. -/
theorem circle_no_identityCertificate_constant [Nontrivial R] (X : FoamCat P k C) :
    ¬ CrossinglessCertificateTarget X.circleObject :=
  circle_no_identityCertificate X (fun _ => false) (fun _ _ => rfl)

end ExoticS4.Gl2.Tangle.FoamCat
