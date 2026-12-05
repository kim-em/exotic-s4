/-
Coefficient tests for crossingless movie cancellations (F l.1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Certificate
public import ExoticS4.Lib.Gl2.Tangle.Movie.Reidemeister
public import ExoticS4.Lib.Gl2.Tangle.Movie.SingleHom

/-!
# Matrix coefficients of crossingless clips

A named admissible state tests the scalar of an exact cancellation. This is an
`R`-valued matrix entry, not a construction of `SimpleLocalHom` over `k`.
The missing graded foam normal form must still supply that Hom bound.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

namespace Cx
variable {A : Type*} [Category A] [Preadditive A]

/-- After cancellation, the round trip of an explicit equivalence is positive identity.
This is the bent map used for the curl-side and bigon-side Type I clips. -/
theorem reduced_roundTrip {K : Cx A} {X : A} (e : HEquiv K (single X 0)) :
    Homotopic (e.inv ≫ (e.hom ≫ e.inv) ≫ e.hom) (𝟙 (single X 0)) := by
  simpa only [Category.assoc] using
    (e.inv_hom.comp_left (e.inv ≫ e.hom)).trans
      ((Homotopic.of_eq (Category.id_comp (e.inv ≫ e.hom))).trans e.inv_hom)

end Cx

namespace FoamCat
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)] {C : Type}

/-- The diagonal entry on a specified colouring of the one-term diagram. -/
def singleCoefficient (X : FoamCat P k C) (σ : X.E → Bool)
    (φ : Cx.single X 0 ⟶ Cx.single X 0) : R := (φ.f () ()).val σ σ

/-- On an admissible state, the identity coefficient is exactly positive one. -/
theorem singleCoefficient_id (X : FoamCat P k C) (σ : X.E → Bool)
    (hσ : X.web.Adm σ) : singleCoefficient X σ (𝟙 _) = 1 := by
  simpa only [singleCoefficient, Cx.id_f, Cx.single, Mat_.id_apply_self, id_val] using
    (X.web.proj_apply_self (R := R) σ).trans (Web.chi_pos hσ)

/-- One admissible diagonal entry of the cancelled round trip is exactly `+1`. -/
theorem reduced_roundTrip_coefficient (X : FoamCat P k C) (σ : X.E → Bool)
    (hσ : X.web.Adm σ) {K : Cx (FoamCat P k C)} (e : Cx.HEquiv K (Cx.single X 0)) :
    singleCoefficient X σ (e.inv ≫ (e.hom ≫ e.inv) ≫ e.hom) = 1 :=
  (congrArg (singleCoefficient X σ) (Cx.single_homotopic_eq (Cx.reduced_roundTrip e))).trans
    (singleCoefficient_id X σ hσ)

/-- The stationary clip also has coefficient `+1` after the same endpoint cancellation. -/
theorem reduced_identity_coefficient (X : FoamCat P k C) (σ : X.E → Bool)
    (hσ : X.web.Adm σ) {K : Cx (FoamCat P k C)} (e : Cx.HEquiv K (Cx.single X 0)) :
    singleCoefficient X σ (e.inv ≫ (𝟙 K) ≫ e.hom) = 1 := by
  simpa only [Category.id_comp] using
    (congrArg (singleCoefficient X σ) (Cx.single_homotopic_eq e.inv_hom)).trans
      (singleCoefficient_id X σ hσ)

/-- The remaining local Hom certificate target, including its identity generator.
No inhabitant is supplied: this includes the unproved `SimpleLocalHom.spans` bound
and a `k`-valued homotopy-invariant functional, stronger than an `R`-valued entry. -/
def CrossinglessCertificateTarget (X : FoamCat P k C) : Prop :=
  ∃ S : Cx.SimpleLocalHom (k := k) (Cx.single X 0) (Cx.single X 0), S.generator = 𝟙 _

end FoamCat
end ExoticS4.Gl2.Tangle
