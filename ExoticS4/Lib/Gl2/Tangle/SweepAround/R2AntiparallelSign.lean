/- The sign between the insertion and removal of an antiparallel RII pair. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.TwoMaps
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R2Sign

/-!
# The sign of the antiparallel RII maps

The antiparallel RII maps are the identity at the two thick edges. The circle appears at the two
oriented smoothings, and there the insertion is minus the transposed removal.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle.FoamCat.RII
open CategoryTheory
open scoped Web
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The sign of a resolution of the antiparallel bigon: minus one at the two oriented smoothings. -/
def orientedSign (p : Bool × Bool) : R := if p = (true, false) then -1 else 1

/-- The components of the antiparallel RII insertion are the transposed components of the removal,
with the sign minus one at the two oriented smoothings. -/
theorem antiparallelInclusion_val (p : Bool × Bool) :
    ((antiparallelInclusion (P := P) (k := k)).f () p).val =
      (orientedSign p : R) • ((antiparallelProjection (P := P) (k := k)).f p ()).val.transpose := by
  rcases p with ⟨_ | _, _ | _⟩
  · rw [orientedSign, ite_eq_right (by decide), one_smul]
    exact Matrix.transpose_zero.symm
  · rw [orientedSign, ite_eq_right (by decide), one_smul]
    exact (congrArg Matrix.transpose (isoC_inv_val (P := P) (k := k))).symm
  · rw [orientedSign, ite_eq_left rfl, neg_one_smul]
    have e₁ : (antiparallelInclusion (P := P) (k := k)).f () (true, false) =
        isoC.hom ≫ (-(edgeD ≫ gamma)) := rfl
    have e₂ : (antiparallelProjection (P := P) (k := k)).f (true, false) () =
        -(beta ≫ edgeB) ≫ isoC.inv := rfl
    refine (congrArg Subtype.val e₁).trans (Eq.trans ?_
      (congrArg (fun f => -(Subtype.val f).transpose) e₂).symm)
    have h₁ : ((isoC (P := P) (k := k)).hom ≫ (-(edgeD ≫ gamma))).val =
        (isoC (P := P) (k := k)).hom.val ⬝ -((edgeD (P := P) (k := k)).val ⬝ gamma.val) := rfl
    have h₂ : (-(beta (P := P) (k := k) ≫ edgeB) ≫ isoC.inv).val =
        -(((beta (P := P) (k := k)).val ⬝ edgeB.val) ⬝ (isoC (P := P) (k := k)).inv.val) := rfl
    refine h₁.trans (Eq.trans ?_ (congrArg (fun M => -Matrix.transpose M) h₂).symm)
    rw [edgeD_gamma_val, isoC_inv_val]
    simp only [neg_neg, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [orientedSign, ite_eq_right (by decide), one_smul]
    exact Matrix.transpose_zero.symm

end ExoticS4.Gl2.Tangle.FoamCat.RII
