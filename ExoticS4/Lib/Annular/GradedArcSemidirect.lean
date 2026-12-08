module

public import ExoticS4.Lib.Annular.RadialBoundary
public import ExoticS4.Lib.Annular.RotationCycles
public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
public import TauCeti.Algebra.Coalgebra.Convolution
import Mathlib.RingTheory.Flat.Basic

/-!
# Right-translation coordinates on the graded arc group

Write the graded arc group as `G = N ⋊ T` where `N = PGL₂[[u]]` is the arc
group and `T = 𝔾ₘ` is loop rotation. In right-translation coordinates
`(t, n) ↦ inr t * inl n`, right multiplication by `a ∈ N` takes `(t, n)` to
`(t, n a)`. Over a field, Yoneda on commutative algebras produces an algebra
isomorphism `B.coordinate ≃ₐ[k] k[T] ⊗ k[N]` intertwining the restricted
comultiplication with `id ⊗ Δ_N`.

Two immediate consequences follow unconditionally for every presentation
`B : GradedArcCoordinates k` (X 4345–4353, 4923–4926):
1. Restriction `B.forgetGrading` sends cofree `B.coordinate`-comodules to
   cofree `PGL₂[[u]]`-comodules and therefore preserves all injectives.
2. In any rational `B.coordinate`-comodule `V`, the `N`-fixed vectors carry a
   rational `T`-comodule structure whose inflation embeds equivariantly into `V`.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti WithConv
open scoped TensorProduct

namespace ExoticS4.Annular

attribute [local instance 1100] Module.Free.of_divisionRing Module.Flat.of_free

variable {k : Type} [Field k]

/-- Every vector space over a field is injective in `ModuleCat k`. -/
private lemma moduleCat_injective_of_field (M : ModuleCat.{0} k) : Injective M where
  factors {X Y} g f hf := by
    obtain ⟨r, hr⟩ := f.hom.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp hf))
    exact ⟨ModuleCat.ofHom (g.hom.comp r), by
      ext x
      simpa using congrArg g.hom (LinearMap.congr_fun hr x)⟩

/-- The loop-rotation torus is naturally isomorphic as a group functor to the
points of the Laurent polynomial Hopf algebra (X 3868–3888). -/
def torusPointsIso (k : Type) [Field k] :
    gradingTorus k ≅ HopfAlgebra.pointsFunctor (R := k) (H := LaurentPolynomial k) where
  hom := torusPoints k
  inv :=
    { app A := GrpCat.ofHom (MultiplicativeGroup.pointsMulEquiv (R := k) (A := A)).toMonoidHom
      naturality _ _ f := GrpCat.ext fun p =>
        MultiplicativeGroup.pointsMulEquiv_mapValue f.hom p }
  hom_inv_id := NatTrans.ext (funext fun A => GrpCat.ext fun a =>
    (MultiplicativeGroup.pointsMulEquiv (R := k) (A := A)).apply_symm_apply a)
  inv_hom_id := NatTrans.ext (funext fun A => GrpCat.ext fun p =>
    (MultiplicativeGroup.pointsMulEquiv (R := k) (A := A)).symm_apply_apply p)

/-- Coordinate restriction from the graded arc group to the loop-rotation torus. -/
def GradedArcCoordinates.torusRestrict (B : GradedArcCoordinates k) :
    B.coordinate ⟶ CommHopfAlgCat.of k (LaurentPolynomial k) :=
  CommHopfAlgCat.homOfPointsMap ((torusPointsIso k).inv ≫ gradedRotationInclusion k ≫ B.points.inv)

/-- Restricting the pulled-back rotation coordinates to the torus is the identity. -/
theorem GradedArcCoordinates.torusRestrict_comp_rotationPullback (B : GradedArcCoordinates k) :
    B.rotationPullback ≫ B.torusRestrict = 𝟙 (CommHopfAlgCat.of k (LaurentPolynomial k)) := by
  let L := HopfAlgebra.positiveLoopGroup k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
  rw [GradedArcCoordinates.rotationPullback, GradedArcCoordinates.torusRestrict,
    ← CommHopfAlgCat.homOfPointsMap_comp]
  have hmid : gradedRotationInclusion k ≫ rotationProjection k = 𝟙 (gradingTorus k) := by
    refine NatTrans.ext (funext fun A => GrpCat.ext fun a => ?_)
    change (rotationProjection k).app A ((gradedRotationInclusion k).app A a) = a
    exact (GrpCat.semidirectProductRightHom_app_apply L (gradingTorus k) (gradingAction k)
      (fun {_ _} f t z => gradingAction_natural k f t z) A _).trans
      ((congrArg SemidirectProduct.right (GrpCat.semidirectProductInr_app_apply L (gradingTorus k)
        (gradingAction k) (fun {_ _} f t z => gradingAction_natural k f t z) A a)).trans
        (SemidirectProduct.right_inr a))
  have hcomp :
      ((torusPointsIso k).inv ≫ gradedRotationInclusion k ≫ B.points.inv) ≫
        B.points.hom ≫ rotationProjection k ≫ torusPoints k = 𝟙 _ := by
    change ((torusPointsIso k).inv ≫ gradedRotationInclusion k ≫ B.points.inv) ≫
        B.points.hom ≫ rotationProjection k ≫ (torusPointsIso k).hom = 𝟙 _
    calc
      ((torusPointsIso k).inv ≫ gradedRotationInclusion k ≫ B.points.inv) ≫
          B.points.hom ≫ rotationProjection k ≫ (torusPointsIso k).hom
        = (torusPointsIso k).inv ≫ (gradedRotationInclusion k ≫ rotationProjection k) ≫
            (torusPointsIso k).hom := by simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = (torusPointsIso k).inv ≫ 𝟙 _ ≫ (torusPointsIso k).hom := by rw [hmid]
      _ = 𝟙 _ := by simp
  rw [hcomp]
  exact CommHopfAlgCat.homOfPointsMap_id _

/-- Restricting the pulled-back rotation coordinates to the normal arc subgroup
factors through the counit of the Laurent Hopf algebra. -/
theorem GradedArcCoordinates.restrict_comp_rotationPullback_apply (B : GradedArcCoordinates k)
    (t : LaurentPolynomial k) :
    B.restrict.hom (B.rotationPullback.hom t) =
      Coalgebra.counit (R := k) t • (1 : ArcGroup.PGL2Arc k) := by
  let L := HopfAlgebra.positiveLoopGroup k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
  let A := CommAlgCat.of k (ArcGroup.PGL2Arc k)
  let a : HopfAlgebra.points (R := k) (H := ArcGroup.PGL2Arc k) A := toConv (AlgHom.id k _)
  have hmid : gradedArcInclusion k ≫ rotationProjection k ≫ torusPoints k =
      { app := fun R => GrpCat.ofHom (1 : L.obj R →* _)
        naturality := fun _ _ f => GrpCat.ext fun _ => by
          change (1 : _) = (HopfAlgebra.pointsFunctor.map f) 1
          exact (map_one _).symm } := by
    refine NatTrans.ext (funext fun R => GrpCat.ext fun x => ?_)
    have hp : (rotationProjection k).app R ((gradedArcInclusion k).app R x) = 1 :=
      (GrpCat.semidirectProductRightHom_app_apply L (gradingTorus k) (gradingAction k)
        (fun {_ _} f t z => gradingAction_natural k f t z) R _).trans
        ((congrArg SemidirectProduct.right (GrpCat.semidirectProductInl_app_apply L (gradingTorus k)
          (gradingAction k) (fun {_ _} f t z => gradingAction_natural k f t z) R x)).trans
          (SemidirectProduct.right_inl x))
    change (torusPoints k).app R ((rotationProjection k).app R ((gradedArcInclusion k).app R x)) = 1
    rw [hp, map_one]
  have hmap := CommHopfAlgCat.mapPointsFunctor_homOfPointsMap
    (H := _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k))
    (K := _root_.CommHopfAlgCat.of k (LaurentPolynomial k))
    ((arcPointsIso k).hom ≫ gradedArcInclusion k ≫ B.points.inv ≫
      B.points.hom ≫ rotationProjection k ≫ torusPoints k)
  have hcomp : B.rotationPullback ≫ B.restrict =
      CommHopfAlgCat.homOfPointsMap ((arcPointsIso k).hom ≫ gradedArcInclusion k ≫ B.points.inv ≫
        B.points.hom ≫ rotationProjection k ≫ torusPoints k) := by
    rw [GradedArcCoordinates.rotationPullback, GradedArcCoordinates.restrict,
      ← CommHopfAlgCat.homOfPointsMap_comp]
    simp only [Category.assoc]
  have heval := congrArg (fun f => (f.app A a).ofConv t) hmap
  rw [← hcomp] at heval
  have hlhs : ((_root_.CommHopfAlgCat.Hom.mapPointsFunctor (B.rotationPullback ≫ B.restrict)).app A
      a).ofConv t = B.restrict.hom (B.rotationPullback.hom t) := by
    rw [_root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply]
    rfl
  rw [hlhs] at heval
  have hrhs :
      (((arcPointsIso k).hom ≫ gradedArcInclusion k ≫ B.points.inv ≫
        B.points.hom ≫ rotationProjection k ≫ torusPoints k).app A a).ofConv t =
      (1 : WithConv (LaurentPolynomial k →ₐ[k] A)).ofConv t := by
    have hs :
        (arcPointsIso k).hom ≫ gradedArcInclusion k ≫ B.points.inv ≫
          B.points.hom ≫ rotationProjection k ≫ torusPoints k =
        (arcPointsIso k).hom ≫ (gradedArcInclusion k ≫ rotationProjection k ≫ torusPoints k) := by
      simp only [Iso.inv_hom_id_assoc]
    rw [hs, hmid]
    rfl
  rw [hrhs, AlgHom.convOne_def, ofConv_toConv, AlgHom.comp_apply,
    Bialgebra.counitAlgHom_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one] at heval
  exact heval

section RightCoordinates

variable (B : GradedArcCoordinates k)

/-- Points equivalence for `B.coordinate`. -/
def GradedArcCoordinates.pointsEquiv (A : CommAlgCat.{0} k) :
    (B.coordinate →ₐ[k] A) ≃ (gradedArcPoints k).obj A :=
  (WithConv.equiv _).symm.trans (B.points.app A).groupIsoToMulEquiv.toEquiv

private theorem pointsEquiv_comp {A A' : CommAlgCat.{0} k} (f : A ⟶ A')
    (g : B.coordinate →ₐ[k] A) :
    B.pointsEquiv A' (f.hom.comp g) = (gradedArcPoints k).map f (B.pointsEquiv A g) := by
  have hnat : B.points.hom.app A' (AlgHom.mapValue f.hom (toConv g)) =
      (gradedArcPoints k).map f (B.points.hom.app A (toConv g)) :=
    congrArg (fun h => h (toConv g)) (congrArg GrpCat.Hom.hom (B.points.hom.naturality f))
  exact (congrArg (B.points.hom.app A') (AlgHom.mapValue_apply f.hom (toConv g)).symm).trans hnat

/-- Points equivalence for `LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k`. -/
def gradedProdPointsEquiv (A : CommAlgCat.{0} k) :
    (LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k →ₐ[k] A) ≃
      (gradingTorus k).obj A ×
        (HopfAlgebra.positiveLoopGroup k
          (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).obj A where
  toFun f :=
    (MultiplicativeGroup.pointsMulEquiv (R := k) (A := A)
        (toConv (f.comp Algebra.TensorProduct.includeLeft)),
     (arcPointsIso k).hom.app A (toConv (f.comp Algebra.TensorProduct.includeRight)))
  invFun p :=
    Algebra.TensorProduct.lift
      ((MultiplicativeGroup.pointsMulEquiv (R := k) (A := A)).symm p.1).ofConv
      (((arcPointsIso k).inv.app A p.2).ofConv)
      (fun _ _ => Commute.all _ _)
  left_inv f := by
    apply Algebra.TensorProduct.ext'
    intro t n
    simp only [Algebra.TensorProduct.lift_tmul]
    have ht : ((MultiplicativeGroup.pointsMulEquiv (R := k) (A := A)).symm
        (MultiplicativeGroup.pointsMulEquiv (R := k) (A := A)
          (toConv (f.comp Algebra.TensorProduct.includeLeft)))).ofConv t = f (t ⊗ₜ[k] 1) := by
      rw [MulEquiv.symm_apply_apply]; rfl
    have hn : ((arcPointsIso k).inv.app A ((arcPointsIso k).hom.app A
        (toConv (f.comp Algebra.TensorProduct.includeRight)))).ofConv n =
        f (1 ⊗ₜ[k] n) := by
      have hinv := DFunLike.congr_fun (congrArg GrpCat.Hom.hom ((arcPointsIso k).hom_inv_id_app A))
        (toConv (f.comp Algebra.TensorProduct.includeRight))
      change ((arcPointsIso k).inv.app A ((arcPointsIso k).hom.app A _)) = _ at hinv
      rw [hinv]; rfl
    rw [ht, hn, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  right_inv p := by
    rcases p with ⟨t, n⟩
    apply Prod.ext
    · have hl : (Algebra.TensorProduct.lift
          ((MultiplicativeGroup.pointsMulEquiv (R := k) (A := A)).symm t).ofConv
          (((arcPointsIso k).inv.app A n).ofConv)
          (fun _ _ => Commute.all _ _)).comp Algebra.TensorProduct.includeLeft =
          ((MultiplicativeGroup.pointsMulEquiv (R := k) (A := A)).symm t).ofConv :=
        AlgHom.ext fun x => by simp
      change MultiplicativeGroup.pointsMulEquiv (R := k) (A := A) (toConv _) = t
      rw [hl, toConv_ofConv, MulEquiv.apply_symm_apply]
    · have hr : (Algebra.TensorProduct.lift
          ((MultiplicativeGroup.pointsMulEquiv (R := k) (A := A)).symm t).ofConv
          (((arcPointsIso k).inv.app A n).ofConv)
          (fun _ _ => Commute.all _ _)).comp Algebra.TensorProduct.includeRight =
          ((arcPointsIso k).inv.app A n).ofConv :=
        AlgHom.ext fun x => by simp
      change (arcPointsIso k).hom.app A (toConv _) = n
      have hconv : toConv ((Algebra.TensorProduct.lift
          ((MultiplicativeGroup.pointsMulEquiv (R := k) (A := A)).symm t).ofConv
          (((arcPointsIso k).inv.app A n).ofConv)
          (fun _ _ => Commute.all _ _)).comp Algebra.TensorProduct.includeRight) =
          (arcPointsIso k).inv.app A n :=
        (congrArg toConv hr).trans (toConv_ofConv _)
      rw [hconv]
      exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom ((arcPointsIso k).inv_hom_id_app A)) n

private theorem gradedProdPointsEquiv_comp {A A' : CommAlgCat.{0} k} (f : A ⟶ A')
    (g : LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k →ₐ[k] A) :
    gradedProdPointsEquiv A' (f.hom.comp g) =
      ((gradingTorus k).map f (gradedProdPointsEquiv A g).1,
       (HopfAlgebra.positiveLoopGroup k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).map f
         (gradedProdPointsEquiv A g).2) := by
  apply Prod.ext
  · change MultiplicativeGroup.pointsMulEquiv (R := k) (A := A')
        (toConv ((f.hom.comp g).comp Algebra.TensorProduct.includeLeft)) =
      Units.map (f.hom : A →* A') (MultiplicativeGroup.pointsMulEquiv (R := k) (A := A)
        (toConv (g.comp Algebra.TensorProduct.includeLeft)))
    have hcomp : (f.hom.comp g).comp Algebra.TensorProduct.includeLeft =
        f.hom.comp (g.comp Algebra.TensorProduct.includeLeft) := rfl
    rw [hcomp, ← AlgHom.mapValue_apply]
    exact MultiplicativeGroup.pointsMulEquiv_mapValue f.hom
      (toConv (g.comp Algebra.TensorProduct.includeLeft))
  · have hnat : (arcPointsIso k).hom.app A'
        (AlgHom.mapValue f.hom (toConv (g.comp Algebra.TensorProduct.includeRight))) =
      (HopfAlgebra.positiveLoopGroup k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).map f
        ((arcPointsIso k).hom.app A (toConv (g.comp Algebra.TensorProduct.includeRight))) :=
      congrArg (fun h => h (toConv (g.comp Algebra.TensorProduct.includeRight)))
        (congrArg GrpCat.Hom.hom ((arcPointsIso k).hom.naturality f))
    change (arcPointsIso k).hom.app A'
      (toConv ((f.hom.comp g).comp Algebra.TensorProduct.includeRight)) = _
    have hcomp : (f.hom.comp g).comp Algebra.TensorProduct.includeRight =
        f.hom.comp (g.comp Algebra.TensorProduct.includeRight) := rfl
    rw [hcomp, ← AlgHom.mapValue_apply]
    exact hnat

/-- Generic right-translation bijection `(t, n) ↦ inr t * inl n` on any semidirect product. -/
def semidirectRightMulEquiv {N G : Type*} [Group N] [Group G] (φ : G →* MulAut N) :
    G × N ≃ N ⋊[φ] G where
  toFun p := SemidirectProduct.inr p.1 * SemidirectProduct.inl p.2
  invFun g := (g.right, (φ g.right⁻¹) g.left)
  left_inv p := by
    rcases p with ⟨t, n⟩
    simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right]
  right_inv g := by
    apply SemidirectProduct.ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right]

/-- Right-translation bijection `(t, n) ↦ inr t * inl n` on `A`-points of the semidirect product. -/
def gradedRightMulEquiv (A : CommAlgCat.{0} k) :
    (gradingTorus k).obj A ×
      (HopfAlgebra.positiveLoopGroup k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).obj A ≃
      (gradedArcPoints k).obj A :=
  semidirectRightMulEquiv (gradingAction k A)

private theorem gradedRightMulEquiv_natural {A A' : CommAlgCat.{0} k} (f : A ⟶ A')
    (p : (gradingTorus k).obj A ×
      (HopfAlgebra.positiveLoopGroup k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).obj A) :
    gradedRightMulEquiv A' ((gradingTorus k).map f p.1,
      (HopfAlgebra.positiveLoopGroup k
        (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).map f p.2) =
      (gradedArcPoints k).map f (gradedRightMulEquiv A p) := by
  let L := HopfAlgebra.positiveLoopGroup k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
  apply SemidirectProduct.ext
  · change (SemidirectProduct.inr ((gradingTorus k).map f p.1) *
        SemidirectProduct.inl (L.map f p.2)).left =
      L.map f (SemidirectProduct.inr p.1 * SemidirectProduct.inl p.2).left
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      SemidirectProduct.left_inl, one_mul]
    exact (gradingAction_natural k f p.1 p.2).symm
  · change (SemidirectProduct.inr ((gradingTorus k).map f p.1) *
        SemidirectProduct.inl (L.map f p.2)).right =
      (gradingTorus k).map f (SemidirectProduct.inr p.1 * SemidirectProduct.inl p.2).right
    simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inr,
      SemidirectProduct.right_inl, mul_one]

/-- The right-translation algebra isomorphism `B.coordinate ≃ₐ[k] k[T] ⊗ k[N]`
dual to `(t, n) ↦ inr t * inl n` (X 4345–4353). -/
def GradedArcCoordinates.rightCoordEquiv :
    B.coordinate ≃ₐ[k] LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k :=
  let A_TN := CommAlgCat.of k (LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k)
  let A_H := CommAlgCat.of k B.coordinate
  let toF : B.coordinate →ₐ[k] LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k :=
    (B.pointsEquiv A_TN).symm
      (gradedRightMulEquiv A_TN (gradedProdPointsEquiv A_TN (AlgHom.id k _)))
  let invF : LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k →ₐ[k] B.coordinate :=
    (gradedProdPointsEquiv A_H).symm
      ((gradedRightMulEquiv A_H).symm (B.pointsEquiv A_H (AlgHom.id k _)))
  have htoF : B.pointsEquiv A_TN toF =
      gradedRightMulEquiv A_TN (gradedProdPointsEquiv A_TN (AlgHom.id k _)) :=
    (B.pointsEquiv A_TN).apply_symm_apply _
  have hinvF : gradedRightMulEquiv A_H (gradedProdPointsEquiv A_H invF) =
      B.pointsEquiv A_H (AlgHom.id k _) := by
    rw [(gradedProdPointsEquiv A_H).apply_symm_apply, (gradedRightMulEquiv A_H).apply_symm_apply]
  have hto : ∀ (A : CommAlgCat.{0} k) (f : LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k →ₐ[k] A),
      B.pointsEquiv A (f.comp toF) = gradedRightMulEquiv A (gradedProdPointsEquiv A f) := by
    intro A f
    let fC : A_TN ⟶ A := CommAlgCat.ofHom f
    calc
      B.pointsEquiv A (f.comp toF)
        = (gradedArcPoints k).map fC (B.pointsEquiv A_TN toF) := pointsEquiv_comp B fC toF
      _ = (gradedArcPoints k).map fC
            (gradedRightMulEquiv A_TN (gradedProdPointsEquiv A_TN (AlgHom.id k _))) := by
          rw [htoF]
      _ = gradedRightMulEquiv A
            ((gradingTorus k).map fC (gradedProdPointsEquiv A_TN (AlgHom.id k _)).1,
             (HopfAlgebra.positiveLoopGroup k
               (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).map fC
               (gradedProdPointsEquiv A_TN (AlgHom.id k _)).2) :=
          (gradedRightMulEquiv_natural fC _).symm
      _ = gradedRightMulEquiv A (gradedProdPointsEquiv A (f.comp (AlgHom.id k _))) :=
          congrArg (gradedRightMulEquiv A) (gradedProdPointsEquiv_comp fC (AlgHom.id k _)).symm
      _ = gradedRightMulEquiv A (gradedProdPointsEquiv A f) := by simp
  have hinv : ∀ (A : CommAlgCat.{0} k) (g : B.coordinate →ₐ[k] A),
      gradedProdPointsEquiv A (g.comp invF) = (gradedRightMulEquiv A).symm (B.pointsEquiv A g) := by
    intro A g
    let gC : A_H ⟶ A := CommAlgCat.ofHom g
    apply (gradedRightMulEquiv A).injective
    rw [Equiv.apply_symm_apply]
    calc
      gradedRightMulEquiv A (gradedProdPointsEquiv A (g.comp invF))
        = gradedRightMulEquiv A
            ((gradingTorus k).map gC (gradedProdPointsEquiv A_H invF).1,
             (HopfAlgebra.positiveLoopGroup k
               (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).map gC
               (gradedProdPointsEquiv A_H invF).2) :=
          congrArg (gradedRightMulEquiv A) (gradedProdPointsEquiv_comp gC invF)
      _ = (gradedArcPoints k).map gC (gradedRightMulEquiv A_H (gradedProdPointsEquiv A_H invF)) :=
          gradedRightMulEquiv_natural gC _
      _ = (gradedArcPoints k).map gC (B.pointsEquiv A_H (AlgHom.id k _)) := by
          rw [hinvF]
      _ = B.pointsEquiv A (g.comp (AlgHom.id k _)) := (pointsEquiv_comp B gC (AlgHom.id k _)).symm
      _ = B.pointsEquiv A g := by simp
  AlgEquiv.ofAlgHom toF invF
    (by
      apply (gradedProdPointsEquiv A_TN).injective
      rw [hinv A_TN toF, htoF, Equiv.symm_apply_apply])
    (by
      apply (B.pointsEquiv A_H).injective
      rw [hto A_H invF, hinvF])

private theorem pointsEquiv_comp_rightCoordEquiv (A : CommAlgCat.{0} k)
    (f : LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k →ₐ[k] A) :
    B.pointsEquiv A (f.comp B.rightCoordEquiv.toAlgHom) =
      gradedRightMulEquiv A (gradedProdPointsEquiv A f) := by
  let A_TN := CommAlgCat.of k (LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k)
  let fC : A_TN ⟶ A := CommAlgCat.ofHom f
  have htoF : B.pointsEquiv A_TN B.rightCoordEquiv.toAlgHom =
      gradedRightMulEquiv A_TN (gradedProdPointsEquiv A_TN (AlgHom.id k _)) :=
    (B.pointsEquiv A_TN).apply_symm_apply _
  calc
    B.pointsEquiv A (f.comp B.rightCoordEquiv.toAlgHom)
      = (gradedArcPoints k).map fC (B.pointsEquiv A_TN B.rightCoordEquiv.toAlgHom) :=
        pointsEquiv_comp B fC _
    _ = (gradedArcPoints k).map fC
          (gradedRightMulEquiv A_TN (gradedProdPointsEquiv A_TN (AlgHom.id k _))) := by
        rw [htoF]
    _ = gradedRightMulEquiv A
          ((gradingTorus k).map fC (gradedProdPointsEquiv A_TN (AlgHom.id k _)).1,
           (HopfAlgebra.positiveLoopGroup k
             (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).map fC
             (gradedProdPointsEquiv A_TN (AlgHom.id k _)).2) :=
        (gradedRightMulEquiv_natural fC _).symm
    _ = gradedRightMulEquiv A (gradedProdPointsEquiv A f) :=
        (congrArg (gradedRightMulEquiv A)
          (gradedProdPointsEquiv_comp fC (AlgHom.id k _)).symm).trans
          (congrArg (fun φ => gradedRightMulEquiv A (gradedProdPointsEquiv A φ))
            (AlgHom.comp_id f))

private theorem pointsEquiv_comp_restrict (A : CommAlgCat.{0} k) (f : ArcGroup.PGL2Arc k →ₐ[k] A) :
    B.pointsEquiv A (f.comp B.restrict.hom.toAlgHom) =
      SemidirectProduct.inl ((arcPointsIso k).hom.app A (toConv f)) := by
  have h := congrArg (fun φ => φ.app A (toConv f))
    (CommHopfAlgCat.mapPointsFunctor_homOfPointsMap
      (H := _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k)) (K := B.coordinate)
      ((arcPointsIso k).hom ≫ gradedArcInclusion k ≫ B.points.inv))
  have h1 : toConv (f.comp B.restrict.hom.toAlgHom) =
      B.points.inv.app A ((gradedArcInclusion k).app A ((arcPointsIso k).hom.app A (toConv f))) :=
    (_root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_apply B.restrict A (toConv f)).symm.trans h
  change B.points.hom.app A (toConv (f.comp B.restrict.hom.toAlgHom)) = _
  rw [h1]
  have hid := DFunLike.congr_fun (congrArg GrpCat.Hom.hom (B.points.inv_hom_id_app A))
    ((gradedArcInclusion k).app A ((arcPointsIso k).hom.app A (toConv f)))
  exact hid.trans (GrpCat.semidirectProductInl_app_apply _ (gradingTorus k) (gradingAction k)
    (fun {_ _} g t z => gradingAction_natural k g t z) A _)

private theorem assoc_symm_comp_id_comul_left {T N A : Type}
    [CommRing T] [Algebra k T] [CommRing N] [Bialgebra k N]
    [CommRing A] [Algebra k A] (p : (T ⊗[k] N) ⊗[k] N →ₐ[k] A) :
    (p.comp ((Algebra.TensorProduct.assoc k k k T N N).symm.toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k T) (Bialgebra.comulAlgHom k N)))).comp
      Algebra.TensorProduct.includeLeft =
    (p.comp Algebra.TensorProduct.includeLeft).comp Algebra.TensorProduct.includeLeft := by
  refine AlgHom.ext fun t => ?_
  change p ((Algebra.TensorProduct.assoc k k k T N N).symm
    ((Algebra.TensorProduct.map (AlgHom.id k T) (Bialgebra.comulAlgHom k N))
      (t ⊗ₜ[k] (1 : N)))) = p ((t ⊗ₜ[k] (1 : N)) ⊗ₜ[k] (1 : N))
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bialgebra.comulAlgHom_apply,
    Bialgebra.comul_one, Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_symm_tmul]

private theorem assoc_symm_comp_id_comul_right {T N A : Type}
    [CommRing T] [Algebra k T] [CommRing N] [Bialgebra k N]
    [CommRing A] [Algebra k A] (p : (T ⊗[k] N) ⊗[k] N →ₐ[k] A) :
    (p.comp ((Algebra.TensorProduct.assoc k k k T N N).symm.toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k T) (Bialgebra.comulAlgHom k N)))).comp
      Algebra.TensorProduct.includeRight =
    (p.comp (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight (R := k) (A := T) (B := N)) (AlgHom.id k N))).comp
      (Bialgebra.comulAlgHom k N) := by
  refine AlgHom.ext fun n => ?_
  change p ((Algebra.TensorProduct.assoc k k k T N N).symm
    ((Algebra.TensorProduct.map (AlgHom.id k T) (Bialgebra.comulAlgHom k N))
      ((1 : T) ⊗ₜ[k] n))) =
    p ((Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeRight (R := k) (A := T) (B := N)) (AlgHom.id k N))
      (Coalgebra.comul (R := k) n))
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bialgebra.comulAlgHom_apply]
  induction Coalgebra.comul (R := k) n using TensorProduct.inductionOn with
  | tmul a b =>
    rw [Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply]
  | add x y hx hy =>
    rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, hx, hy]

private theorem arcPointsIso_mul (A : CommAlgCat.{0} k) (f g : ArcGroup.PGL2Arc k →ₐ[k] A) :
    (arcPointsIso k).hom.app A (toConv f * toConv g) =
      (arcPointsIso k).hom.app A (toConv f) * (arcPointsIso k).hom.app A (toConv g) :=
  map_mul ((arcPointsIso k).hom.app A).hom (toConv f) (toConv g)

private theorem rightCoordEquiv_comul_restrict_second (A : CommAlgCat.{0} k)
    (p : (LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k) ⊗[k] ArcGroup.PGL2Arc k →ₐ[k] A) :
    let pL := p.comp Algebra.TensorProduct.includeLeft
    let pR := p.comp Algebra.TensorProduct.includeRight
    let rhsF : LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k →ₐ[k] A :=
      p.comp ((Algebra.TensorProduct.assoc k k k (LaurentPolynomial k) (ArcGroup.PGL2Arc k)
          (ArcGroup.PGL2Arc k)).symm.toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k (LaurentPolynomial k))
          (Bialgebra.comulAlgHom k (ArcGroup.PGL2Arc k))))
    (gradedProdPointsEquiv A rhsF).2 =
      (gradedProdPointsEquiv A pL).2 * (arcPointsIso k).hom.app A (toConv pR) := by
  intro pL pR rhsF
  change (arcPointsIso k).hom.app A (toConv (rhsF.comp Algebra.TensorProduct.includeRight)) = _
  let ψN : ArcGroup.PGL2Arc k ⊗[k] ArcGroup.PGL2Arc k →ₐ[k] A :=
    p.comp (Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeRight (R := k)
        (A := LaurentPolynomial k) (B := ArcGroup.PGL2Arc k))
      (AlgHom.id k (ArcGroup.PGL2Arc k)))
  have hcompN : rhsF.comp Algebra.TensorProduct.includeRight =
      ψN.comp (Bialgebra.comulAlgHom k (ArcGroup.PGL2Arc k)) :=
    assoc_symm_comp_id_comul_right p
  rw [hcompN, AlgHom.toConv_comp_comulAlgHom]
  refine (arcPointsIso_mul (k := k) A _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · have hl : ψN.comp Algebra.TensorProduct.includeLeft =
        pL.comp Algebra.TensorProduct.includeRight :=
      AlgHom.ext fun n => by
        simp only [ψN, pL, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
          Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply]
    exact congrArg (fun g => (arcPointsIso k).hom.app A (toConv g)) hl
  · have hr : ψN.comp Algebra.TensorProduct.includeRight = pR :=
      AlgHom.ext fun n => by
        simp only [ψN, pR, AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.one_def]
    exact congrArg (fun g => (arcPointsIso k).hom.app A (toConv g)) hr

private theorem rightCoordEquiv_comul_restrict_aux (A : CommAlgCat.{0} k)
    (p : (LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k) ⊗[k] ArcGroup.PGL2Arc k →ₐ[k] A) :
    B.pointsEquiv A (p.comp
      ((Algebra.TensorProduct.map B.rightCoordEquiv.toAlgHom
          (AlgHom.id k (ArcGroup.PGL2Arc k))).comp
        ((Algebra.TensorProduct.map (AlgHom.id k B.coordinate) B.restrict.hom.toAlgHom).comp
          (Bialgebra.comulAlgHom k B.coordinate)))) =
    B.pointsEquiv A (p.comp
      ((Algebra.TensorProduct.assoc k k k (LaurentPolynomial k) (ArcGroup.PGL2Arc k)
          (ArcGroup.PGL2Arc k)).symm.toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id k (LaurentPolynomial k))
          (Bialgebra.comulAlgHom k (ArcGroup.PGL2Arc k))).comp B.rightCoordEquiv.toAlgHom))) := by
  let pL : LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k →ₐ[k] A :=
    p.comp Algebra.TensorProduct.includeLeft
  let pR : ArcGroup.PGL2Arc k →ₐ[k] A := p.comp Algebra.TensorProduct.includeRight
  let φ : B.coordinate ⊗[k] B.coordinate →ₐ[k] A :=
    p.comp ((Algebra.TensorProduct.map B.rightCoordEquiv.toAlgHom
        (AlgHom.id k (ArcGroup.PGL2Arc k))).comp
      (Algebra.TensorProduct.map (AlgHom.id k B.coordinate) B.restrict.hom.toAlgHom))
  have hlhs_conv :
      toConv (φ.comp (Bialgebra.comulAlgHom k B.coordinate)) =
      toConv (pL.comp B.rightCoordEquiv.toAlgHom) * toConv (pR.comp B.restrict.hom.toAlgHom) := by
    rw [AlgHom.toConv_comp_comulAlgHom]
    congr 1
    · congr 1; exact AlgHom.ext fun h => by simp [φ, pL]
    · congr 1; exact AlgHom.ext fun h => by simp [φ, pR]
  have hlhs : B.pointsEquiv A (φ.comp (Bialgebra.comulAlgHom k B.coordinate)) =
      (SemidirectProduct.inr (gradedProdPointsEquiv A pL).1 *
        SemidirectProduct.inl (gradedProdPointsEquiv A pL).2) *
      SemidirectProduct.inl ((arcPointsIso k).hom.app A (toConv pR)) := by
    change B.points.hom.app A (toConv (φ.comp (Bialgebra.comulAlgHom k B.coordinate))) = _
    have hmul :
        (B.points.hom.app A) (toConv (pL.comp B.rightCoordEquiv.toAlgHom) *
            toConv (pR.comp B.restrict.hom.toAlgHom)) =
        (B.points.hom.app A) (toConv (pL.comp B.rightCoordEquiv.toAlgHom)) *
          (B.points.hom.app A) (toConv (pR.comp B.restrict.hom.toAlgHom)) :=
      map_mul (B.points.hom.app A).hom
        (toConv (pL.comp B.rightCoordEquiv.toAlgHom))
        (toConv (pR.comp B.restrict.hom.toAlgHom))
    rw [hlhs_conv]
    refine hmul.trans ?_
    congr 1
    · exact pointsEquiv_comp_rightCoordEquiv B A pL
    · exact pointsEquiv_comp_restrict B A pR
  let rhsF : LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k →ₐ[k] A :=
    p.comp ((Algebra.TensorProduct.assoc k k k (LaurentPolynomial k) (ArcGroup.PGL2Arc k)
        (ArcGroup.PGL2Arc k)).symm.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k (LaurentPolynomial k))
        (Bialgebra.comulAlgHom k (ArcGroup.PGL2Arc k))))
  have hrhs : B.pointsEquiv A (rhsF.comp B.rightCoordEquiv.toAlgHom) =
      gradedRightMulEquiv A (gradedProdPointsEquiv A rhsF) :=
    pointsEquiv_comp_rightCoordEquiv B A rhsF
  have hfirst : (gradedProdPointsEquiv A rhsF).1 = (gradedProdPointsEquiv A pL).1 :=
    congrArg (fun g => MultiplicativeGroup.pointsMulEquiv (R := k) (A := A) (toConv g))
      (assoc_symm_comp_id_comul_left p)
  have hsecond : (gradedProdPointsEquiv A rhsF).2 =
      (gradedProdPointsEquiv A pL).2 * (arcPointsIso k).hom.app A (toConv pR) :=
    rightCoordEquiv_comul_restrict_second A p
  change B.pointsEquiv A (φ.comp (Bialgebra.comulAlgHom k B.coordinate)) =
    B.pointsEquiv A (rhsF.comp B.rightCoordEquiv.toAlgHom)
  rw [hlhs, hrhs]
  change _ = SemidirectProduct.inr (gradedProdPointsEquiv A rhsF).1 *
    SemidirectProduct.inl (gradedProdPointsEquiv A rhsF).2
  rw [hfirst, hsecond, map_mul]
  exact mul_assoc (SemidirectProduct.inr (gradedProdPointsEquiv A pL).1)
    (SemidirectProduct.inl (gradedProdPointsEquiv A pL).2)
    (SemidirectProduct.inl ((arcPointsIso k).hom.app A (toConv pR)))

/-- Right-translation coordinates intertwine the restricted comultiplication of
`B.coordinate` with `id ⊗ Δ_N` on `k[T] ⊗ k[N]` (X 4345–4353). -/
theorem GradedArcCoordinates.rightCoordEquiv_comul_restrict :
    (Algebra.TensorProduct.map B.rightCoordEquiv.toAlgHom (AlgHom.id k (ArcGroup.PGL2Arc k))).comp
      ((Algebra.TensorProduct.map (AlgHom.id k B.coordinate) B.restrict.hom.toAlgHom).comp
        (Bialgebra.comulAlgHom k B.coordinate)) =
    (Algebra.TensorProduct.assoc k k k (LaurentPolynomial k) (ArcGroup.PGL2Arc k)
        (ArcGroup.PGL2Arc k)).symm.toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id k (LaurentPolynomial k))
        (Bialgebra.comulAlgHom k (ArcGroup.PGL2Arc k))).comp B.rightCoordEquiv.toAlgHom) := by
  let A := CommAlgCat.of k ((LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k) ⊗[k] ArcGroup.PGL2Arc k)
  exact (B.pointsEquiv A).injective (by
    simpa only [AlgHom.id_comp] using rightCoordEquiv_comul_restrict_aux B A (AlgHom.id k _))

/-- The inverse of `rightCoordEquiv` restricted to `k[T]` is `B.rotationPullback`. -/
theorem GradedArcCoordinates.rightCoordEquiv_symm_includeLeft :
    B.rightCoordEquiv.symm.toAlgHom.comp
      (Algebra.TensorProduct.includeLeft (R := k) (A := LaurentPolynomial k)
        (B := ArcGroup.PGL2Arc k)) =
    B.rotationPullback.hom.toAlgHom := by
  let A := CommAlgCat.of k B.coordinate
  apply WithConv.toConv_injective
  apply (MultiplicativeGroup.pointsMulEquiv (R := k) (A := A)).injective
  have h1 : MultiplicativeGroup.pointsMulEquiv (R := k) (A := A) (toConv
      (B.rightCoordEquiv.symm.toAlgHom.comp Algebra.TensorProduct.includeLeft)) =
      (gradedProdPointsEquiv A B.rightCoordEquiv.symm.toAlgHom).1 := rfl
  have h2 : (gradedProdPointsEquiv A B.rightCoordEquiv.symm.toAlgHom).1 =
      (B.pointsEquiv A (AlgHom.id k B.coordinate)).right := by
    have heq := pointsEquiv_comp_rightCoordEquiv B A B.rightCoordEquiv.symm.toAlgHom
    have hcomp : B.rightCoordEquiv.symm.toAlgHom.comp B.rightCoordEquiv.toAlgHom =
        AlgHom.id k B.coordinate := AlgHom.ext fun x => B.rightCoordEquiv.symm_apply_apply x
    rw [hcomp] at heq
    have hright := congrArg SemidirectProduct.right heq.symm
    change (SemidirectProduct.inr (gradedProdPointsEquiv A B.rightCoordEquiv.symm.toAlgHom).1 *
      SemidirectProduct.inl (gradedProdPointsEquiv A B.rightCoordEquiv.symm.toAlgHom).2).right = _
      at hright
    simpa only [SemidirectProduct.mul_right, SemidirectProduct.right_inr,
      SemidirectProduct.right_inl, mul_one] using hright
  have h3 : (B.pointsEquiv A (AlgHom.id k B.coordinate)).right =
      MultiplicativeGroup.pointsMulEquiv (R := k) (A := A)
        (toConv B.rotationPullback.hom.toAlgHom) := by
    have hm := congrArg (fun f => f.app A (toConv (AlgHom.id k B.coordinate)))
      (CommHopfAlgCat.mapPointsFunctor_homOfPointsMap
        (H := B.coordinate) (K := _root_.CommHopfAlgCat.of k (LaurentPolynomial k))
        (B.points.hom ≫ rotationProjection k ≫ torusPoints k))
    have hm' : toConv B.rotationPullback.hom.toAlgHom =
        (torusPoints k).app A ((rotationProjection k).app A
          (B.points.hom.app A (toConv (AlgHom.id k B.coordinate)))) :=
      (_root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_apply B.rotationPullback A
        (toConv (AlgHom.id k B.coordinate))).symm.trans hm
    have hval := congrArg (MultiplicativeGroup.pointsMulEquiv (R := k) (A := A)) hm'
    have hinv : MultiplicativeGroup.pointsMulEquiv (R := k) (A := A)
        ((torusPoints k).app A ((rotationProjection k).app A
          (B.points.hom.app A (toConv (AlgHom.id k B.coordinate))))) =
        (rotationProjection k).app A (B.points.hom.app A (toConv (AlgHom.id k B.coordinate))) :=
      (MultiplicativeGroup.pointsMulEquiv (R := k) (A := A)).apply_symm_apply _
    rw [hinv] at hval
    have hproj : (rotationProjection k).app A
        (B.points.hom.app A (toConv (AlgHom.id k B.coordinate))) =
        (B.pointsEquiv A (AlgHom.id k B.coordinate)).right :=
      GrpCat.semidirectProductRightHom_app_apply _ (gradingTorus k) (gradingAction k)
        (fun {_ _} f t z => gradingAction_natural k f t z) A _
    exact (hval.trans hproj).symm
  exact h1.trans (h2.trans h3)

/-- Applying the counit of `k[N]` to `rightCoordEquiv` recovers `B.torusRestrict`. -/
theorem GradedArcCoordinates.counit_comp_rightCoordEquiv :
    ((Algebra.TensorProduct.rid k k (LaurentPolynomial k)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k (LaurentPolynomial k))
        (Bialgebra.counitAlgHom k (ArcGroup.PGL2Arc k)))).comp
      B.rightCoordEquiv.toAlgHom = B.torusRestrict.hom.toAlgHom := by
  let A := CommAlgCat.of k (LaurentPolynomial k)
  apply (B.pointsEquiv A).injective
  let projT : LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k →ₐ[k] LaurentPolynomial k :=
    (Algebra.TensorProduct.rid k k (LaurentPolynomial k)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k (LaurentPolynomial k))
        (Bialgebra.counitAlgHom k (ArcGroup.PGL2Arc k)))
  rw [pointsEquiv_comp_rightCoordEquiv B A projT]
  have h1 : (gradedProdPointsEquiv A projT).1 =
      MultiplicativeGroup.pointsMulEquiv (R := k) (A := A)
        (toConv (AlgHom.id k (LaurentPolynomial k))) := by
    have hc : projT.comp Algebra.TensorProduct.includeLeft =
        AlgHom.id k (LaurentPolynomial k) := by
      refine AlgHom.ext fun t => ?_
      change (Algebra.TensorProduct.rid k k (LaurentPolynomial k))
        ((Algebra.TensorProduct.map (AlgHom.id k (LaurentPolynomial k))
          (Bialgebra.counitAlgHom k (ArcGroup.PGL2Arc k))) (t ⊗ₜ[k] (1 : ArcGroup.PGL2Arc k))) = t
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bialgebra.counitAlgHom_apply,
        Bialgebra.counit_one, Algebra.TensorProduct.rid_tmul, one_smul]
    exact congrArg (fun g => MultiplicativeGroup.pointsMulEquiv (R := k) (A := A) (toConv g)) hc
  have h2 : (gradedProdPointsEquiv A projT).2 = 1 := by
    have hc : projT.comp Algebra.TensorProduct.includeRight =
        (Algebra.ofId k (LaurentPolynomial k)).comp
          (Bialgebra.counitAlgHom k (ArcGroup.PGL2Arc k)) := by
      refine AlgHom.ext fun n => ?_
      change (Algebra.TensorProduct.rid k k (LaurentPolynomial k))
        ((Algebra.TensorProduct.map (AlgHom.id k (LaurentPolynomial k))
          (Bialgebra.counitAlgHom k (ArcGroup.PGL2Arc k))) ((1 : LaurentPolynomial k) ⊗ₜ[k] n)) =
        algebraMap k (LaurentPolynomial k) (Coalgebra.counit (R := k) n)
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bialgebra.counitAlgHom_apply,
        Algebra.TensorProduct.rid_tmul, Algebra.algebraMap_eq_smul_one]
    change (arcPointsIso k).hom.app A (toConv (projT.comp Algebra.TensorProduct.includeRight)) = 1
    rw [hc, ← AlgHom.convOne_def]
    exact map_one _
  change SemidirectProduct.inr (gradedProdPointsEquiv A projT).1 *
    SemidirectProduct.inl (gradedProdPointsEquiv A projT).2 = _
  rw [h1, h2, map_one, mul_one]
  have hm := congrArg (fun f => f.app A (toConv (AlgHom.id k (LaurentPolynomial k))))
    (CommHopfAlgCat.mapPointsFunctor_homOfPointsMap
      (H := _root_.CommHopfAlgCat.of k (LaurentPolynomial k)) (K := B.coordinate)
      ((torusPointsIso k).inv ≫ gradedRotationInclusion k ≫ B.points.inv))
  have hm' : toConv B.torusRestrict.hom.toAlgHom =
      B.points.inv.app A ((gradedRotationInclusion k).app A
        ((torusPointsIso k).inv.app A (toConv (AlgHom.id k (LaurentPolynomial k))))) :=
    (_root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_apply B.torusRestrict A
      (toConv (AlgHom.id k (LaurentPolynomial k)))).symm.trans hm
  change _ = B.points.hom.app A (toConv B.torusRestrict.hom.toAlgHom)
  rw [hm']
  have hid : ∀ z, B.points.hom.app A (B.points.inv.app A z) = z := fun z =>
    ConcreteCategory.congr_hom (B.points.inv_hom_id_app A) z
  rw [hid]
  exact (GrpCat.semidirectProductInr_app_apply _ (gradingTorus k) (gradingAction k)
    (fun {_ _} g t z => gradingAction_natural k g t z) A _).symm

theorem rightCoordEquiv_comul_restrict_apply (h : B.coordinate) :
    (Algebra.TensorProduct.map B.rightCoordEquiv.toAlgHom (AlgHom.id k (ArcGroup.PGL2Arc k)))
      ((Algebra.TensorProduct.map (AlgHom.id k B.coordinate) B.restrict.hom.toAlgHom)
        (Coalgebra.comul (R := k) h)) =
    (Algebra.TensorProduct.assoc k k k (LaurentPolynomial k) (ArcGroup.PGL2Arc k)
        (ArcGroup.PGL2Arc k)).symm
      ((Algebra.TensorProduct.map (AlgHom.id k (LaurentPolynomial k))
        (Bialgebra.comulAlgHom k (ArcGroup.PGL2Arc k))) (B.rightCoordEquiv h)) := by
  have h0 := congrArg (fun φ => φ h) B.rightCoordEquiv_comul_restrict
  simpa only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, AlgEquiv.coe_toAlgHom] using h0

theorem forgetGrading_cofree_coact_step_gen {U C T N : Type}
    [AddCommGroup U] [Module k U] [CommRing C] [Algebra k C]
    [CommRing T] [Algebra k T] [CommRing N] [Algebra k N]
    (eC : C ≃ₐ[k] T ⊗[k] N) (r : C →ₐ[k] N) (u : U) (z : C ⊗[k] C) :
    let e : U ⊗[k] C ≃ₗ[k] (U ⊗[k] T) ⊗[k] N :=
      (LinearEquiv.lTensor U eC.toLinearEquiv).trans (TensorProduct.assoc k U T N).symm
    (TensorProduct.map e.toLinearMap LinearMap.id)
      (TensorProduct.map LinearMap.id r.toLinearMap
        ((TensorProduct.assoc k U C C).symm (u ⊗ₜ[k] z))) =
    (TensorProduct.assoc k (U ⊗[k] T) N N).symm
      (((TensorProduct.assoc k U T (N ⊗[k] N)).symm.toLinearMap ∘ₗ
        LinearMap.lTensor U (TensorProduct.assoc k T N N).toLinearMap)
        (u ⊗ₜ[k] ((Algebra.TensorProduct.map eC.toAlgHom (AlgHom.id k N))
          ((Algebra.TensorProduct.map (AlgHom.id k C) r) z)))) := by
  intro e
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, LinearEquiv.coe_toLinearMap,
      AlgEquiv.coe_toAlgHom]
    change ((TensorProduct.assoc k U T N).symm (u ⊗ₜ[k] eC a)) ⊗ₜ[k] r b =
      (TensorProduct.assoc k (U ⊗[k] T) N N).symm
        (((TensorProduct.assoc k U T (N ⊗[k] N)).symm.toLinearMap ∘ₗ
          LinearMap.lTensor U (TensorProduct.assoc k T N N).toLinearMap)
          (u ⊗ₜ[k] ((eC a) ⊗ₜ[k] r b)))
    generalize eC a = w
    induction w using TensorProduct.inductionOn with
    | tmul t n =>
      simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul,
        LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul]
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, TensorProduct.add_tmul,
        TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, map_add, hx, hy]
  | add x y hx hy =>
    rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, map_add,
      TensorProduct.tmul_add, map_add, map_add, hx, hy]

theorem forgetGrading_cofree_coact_rhs_gen {U T N : Type}
    [AddCommGroup U] [Module k U] [CommRing T] [Algebra k T]
    [CommRing N] [Bialgebra k N] (u : U) (w : T ⊗[k] N) :
    (TensorProduct.assoc k (U ⊗[k] T) N N).symm
      (((TensorProduct.assoc k U T (N ⊗[k] N)).symm.toLinearMap ∘ₗ
        LinearMap.lTensor U (TensorProduct.assoc k T N N).toLinearMap)
        (u ⊗ₜ[k] ((Algebra.TensorProduct.assoc k k k T N N).symm
          ((Algebra.TensorProduct.map (AlgHom.id k T) (Bialgebra.comulAlgHom k N)) w)))) =
    Comodule.cofreeCoact k N (U ⊗[k] T) ((TensorProduct.assoc k U T N).symm (u ⊗ₜ[k] w)) := by
  induction w using TensorProduct.inductionOn with
  | tmul t n =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bialgebra.comulAlgHom_apply,
      TensorProduct.assoc_symm_tmul, Comodule.cofreeCoact_tmul]
    induction Coalgebra.comul (R := k) n using TensorProduct.inductionOn with
    | tmul n₁ n₂ =>
      rw [Algebra.TensorProduct.assoc_symm_tmul, LinearMap.comp_apply, LinearMap.lTensor_tmul,
        LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul,
        TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul]
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, TensorProduct.tmul_add, map_add, map_add,
        TensorProduct.tmul_add, map_add, hx, hy]
  | add x y hx hy =>
    rw [map_add, map_add, TensorProduct.tmul_add, map_add, map_add,
      TensorProduct.tmul_add, map_add, map_add, hx, hy]

/-- Polymorphic corestriction of a cofree comodule along a right-translation splitting. -/
def corestrict_cofree_iso {C T N : Type} [CommRing C] [Bialgebra k C]
    [CommRing T] [Algebra k T] [CommRing N] [Bialgebra k N]
    (r : C →ₐc[k] N) (eC : C ≃ₐ[k] T ⊗[k] N)
    (hcomul : ∀ h : C,
      (Algebra.TensorProduct.map eC.toAlgHom (AlgHom.id k N))
        ((Algebra.TensorProduct.map (AlgHom.id k C) r.toAlgHom) (Coalgebra.comul (R := k) h)) =
      (Algebra.TensorProduct.assoc k k k T N N).symm
        ((Algebra.TensorProduct.map (AlgHom.id k T) (Bialgebra.comulAlgHom k N)) (eC h)))
    (U : ModuleCat.{0} k) :
    (ComoduleCat.corestrict r.toCoalgHom).obj (ComoduleCat.cofree k C U) ≅
      ComoduleCat.cofree k N (ModuleCat.of k (U ⊗[k] T)) := by
  let e : U ⊗[k] C ≃ₗ[k] (U ⊗[k] T) ⊗[k] N :=
    (LinearEquiv.lTensor U eC.toLinearEquiv).trans (TensorProduct.assoc k U T N).symm
  refine ComoduleCat.isoOfLinearEquiv k N e ?_
  apply TensorProduct.ext'
  intro u h
  change (TensorProduct.map e.toLinearMap LinearMap.id)
      (TensorProduct.map LinearMap.id r.toAlgHom.toLinearMap
        ((TensorProduct.assoc k U C C).symm (u ⊗ₜ[k] Coalgebra.comul h))) =
    Comodule.cofreeCoact k N (U ⊗[k] T) (e (u ⊗ₜ[k] h))
  rw [forgetGrading_cofree_coact_step_gen (k := k) eC r.toAlgHom u (Coalgebra.comul h), hcomul h]
  exact forgetGrading_cofree_coact_rhs_gen (k := k) u (eC h)

private theorem injective_cofree_of_injective {N : Type} [AddCommMonoid N] [Module k N]
    [Coalgebra k N] [Module.Flat k N] (M : ModuleCat.{0} k) [Injective M] :
    Injective (ComoduleCat.cofree k N M) :=
  inferInstance

/-- Polymorphic injectivity of a corestricted cofree comodule under right-translation splitting. -/
theorem corestrict_injective_cofree {C T N : Type} [CommRing C] [Bialgebra k C]
    [CommRing T] [Algebra k T] [CommRing N] [Bialgebra k N] [Module.Flat k N]
    (r : C →ₐc[k] N) (eC : C ≃ₐ[k] T ⊗[k] N)
    (hcomul : ∀ h : C,
      (Algebra.TensorProduct.map eC.toAlgHom (AlgHom.id k N))
        ((Algebra.TensorProduct.map (AlgHom.id k C) r.toAlgHom) (Coalgebra.comul (R := k) h)) =
      (Algebra.TensorProduct.assoc k k k T N N).symm
        ((Algebra.TensorProduct.map (AlgHom.id k T) (Bialgebra.comulAlgHom k N)) (eC h)))
    (U : ModuleCat.{0} k) :
    Injective ((ComoduleCat.corestrict r.toCoalgHom).obj (ComoduleCat.cofree k C U)) :=
  Injective.of_iso (corestrict_cofree_iso r eC hcomul U).symm
    (@injective_cofree_of_injective k _ N _ _ _ _ (ModuleCat.of k (U ⊗[k] T))
      (moduleCat_injective_of_field _))

/-- Restricting a cofree `B.coordinate`-comodule to the normal arc subgroup yields
a cofree `PGL₂[[u]]`-comodule on `U ⊗ k[T]` (X 4345–4353). -/
def GradedArcCoordinates.forgetGrading_cofree_iso (U : ModuleCat.{0} k) :
    B.forgetGrading.obj (ComoduleCat.cofree k B.coordinate U) ≅
      ComoduleCat.cofree k (ArcGroup.PGL2Arc k) (ModuleCat.of k (U ⊗[k] LaurentPolynomial k)) :=
  corestrict_cofree_iso B.restrict.hom B.rightCoordEquiv
    (rightCoordEquiv_comul_restrict_apply B) U

/-- Every cofree `B.coordinate`-comodule remains injective after restricting to
the normal arc subgroup (X 4345–4353). -/
theorem GradedArcCoordinates.forgetGrading_injective_cofree (U : ModuleCat.{0} k) :
    Injective (B.forgetGrading.obj (ComoduleCat.cofree k B.coordinate U)) :=
  corestrict_injective_cofree B.restrict.hom B.rightCoordEquiv
    (rightCoordEquiv_comul_restrict_apply B) U

private def projMiddleCounitGen (V T N : Type)
    [AddCommGroup V] [Module k V] [AddCommGroup T] [Module k T]
    [AddCommGroup N] [Module k N] [Coalgebra k N] :
    (V ⊗[k] (T ⊗[k] N)) ⊗[k] N →ₗ[k] V ⊗[k] (T ⊗[k] N) :=
  (TensorProduct.assoc k V T N).toLinearMap ∘ₗ
  (TensorProduct.rid k (V ⊗[k] T)).toLinearMap.rTensor N ∘ₗ
  ((Coalgebra.counit (R := k) (A := N)).lTensor (V ⊗[k] T)).rTensor N ∘ₗ
  (TensorProduct.assoc k V T N).symm.toLinearMap.rTensor N

private theorem projMiddleCounitGen_tmul {V T N : Type}
    [AddCommGroup V] [Module k V] [AddCommGroup T] [Module k T]
    [AddCommGroup N] [Module k N] [Coalgebra k N]
    (v : V) (t : T) (n₁ n₂ : N) :
    projMiddleCounitGen (k := k) V T N ((v ⊗ₜ[k] (t ⊗ₜ[k] n₁)) ⊗ₜ[k] n₂) =
      Coalgebra.counit (R := k) n₁ • (v ⊗ₜ[k] (t ⊗ₜ[k] n₂)) := by
  simp only [projMiddleCounitGen, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    LinearEquiv.coe_toLinearMap, TensorProduct.assoc_symm_tmul, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul, TensorProduct.assoc_tmul, TensorProduct.smul_tmul']

private theorem projMiddleCounit_lhs_step (V : B.Rep) (z : V ⊗[k] B.coordinate) :
    projMiddleCounitGen (k := k) V (LaurentPolynomial k) (ArcGroup.PGL2Arc k)
      (TensorProduct.map (TensorProduct.map LinearMap.id B.rightCoordEquiv.toLinearMap)
        LinearMap.id (z ⊗ₜ[k] (1 : ArcGroup.PGL2Arc k))) =
    TensorProduct.map LinearMap.id
      ((Algebra.TensorProduct.includeLeft (R := k)
        (A := LaurentPolynomial k) (B := ArcGroup.PGL2Arc k)).toLinearMap.comp
        B.torusRestrict.hom.toLinearMap) z := by
  induction z using TensorProduct.inductionOn with
  | tmul v h =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
      AlgEquiv.toLinearMap_apply]
    have htor : ((Algebra.TensorProduct.rid k k (LaurentPolynomial k)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k (LaurentPolynomial k))
          (Bialgebra.counitAlgHom k (ArcGroup.PGL2Arc k)))) (B.rightCoordEquiv h) =
        B.torusRestrict.hom h :=
      congrArg (fun φ => φ h) B.counit_comp_rightCoordEquiv
    change projMiddleCounitGen (k := k) V (LaurentPolynomial k) (ArcGroup.PGL2Arc k)
        ((v ⊗ₜ[k] B.rightCoordEquiv h) ⊗ₜ[k] (1 : ArcGroup.PGL2Arc k)) =
      v ⊗ₜ[k] ((B.torusRestrict.hom h) ⊗ₜ[k] (1 : ArcGroup.PGL2Arc k))
    rw [← htor]
    change projMiddleCounitGen (k := k) V (LaurentPolynomial k) (ArcGroup.PGL2Arc k)
        ((v ⊗ₜ[k] B.rightCoordEquiv h) ⊗ₜ[k] (1 : ArcGroup.PGL2Arc k)) =
      v ⊗ₜ[k] (((Algebra.TensorProduct.rid k k (LaurentPolynomial k))
        ((Algebra.TensorProduct.map (AlgHom.id k (LaurentPolynomial k))
          (Bialgebra.counitAlgHom k (ArcGroup.PGL2Arc k))) (B.rightCoordEquiv h))) ⊗ₜ[k]
        (1 : ArcGroup.PGL2Arc k))
    clear htor
    generalize B.rightCoordEquiv h = w
    induction w using TensorProduct.inductionOn with
    | tmul t n =>
      rw [projMiddleCounitGen_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Bialgebra.counitAlgHom_apply, Algebra.TensorProduct.rid_tmul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul, TensorProduct.smul_tmul']
    | add a b ha hb =>
      rw [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, map_add, map_add,
        TensorProduct.add_tmul, TensorProduct.tmul_add, ha, hb]
  | add a b ha hb =>
    rw [TensorProduct.add_tmul, map_add, map_add, map_add, ha, hb]

private theorem projMiddleCounitGen_rhs_rew {V C T N : Type}
    [AddCommGroup V] [Module k V] [CommRing C] [Algebra k C]
    [CommRing T] [Algebra k T] [CommRing N] [Algebra k N]
    (eC : C ≃ₐ[k] T ⊗[k] N) (r : C →ₐ[k] N) (v : V) (z : C ⊗[k] C) :
    TensorProduct.map (TensorProduct.map LinearMap.id eC.toLinearMap)
      LinearMap.id (TensorProduct.map LinearMap.id r.toLinearMap
        ((TensorProduct.assoc k V C C).symm (v ⊗ₜ[k] z))) =
    (TensorProduct.assoc k V (T ⊗[k] N) N).symm
      (v ⊗ₜ[k] ((Algebra.TensorProduct.map eC.toAlgHom (AlgHom.id k N))
        ((Algebra.TensorProduct.map (AlgHom.id k C) r) z))) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rfl
  | add p q hp hq =>
    rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, map_add,
      TensorProduct.tmul_add, map_add, hp, hq]

private theorem projMiddleCounitGen_rhs_fold {V T N : Type}
    [AddCommGroup V] [Module k V] [CommRing T] [Algebra k T]
    [CommRing N] [Bialgebra k N] (v : V) (w : T ⊗[k] N) :
    projMiddleCounitGen (k := k) V T N
      ((TensorProduct.assoc k V (T ⊗[k] N) N).symm (v ⊗ₜ[k]
        ((Algebra.TensorProduct.assoc k k k T N N).symm
          ((Algebra.TensorProduct.map (AlgHom.id k T) (Bialgebra.comulAlgHom k N)) w)))) =
    v ⊗ₜ[k] w := by
  induction w using TensorProduct.inductionOn with
  | tmul t n =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bialgebra.comulAlgHom_apply]
    have hlc : (TensorProduct.lid k N).toLinearMap
        (LinearMap.rTensor N (Coalgebra.counit (R := k) (A := N))
          (Coalgebra.comul (R := k) n)) = n := by
      have := congrArg (TensorProduct.lid k N)
        (LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := k) (A := N)) n)
      simp only [LinearMap.comp_apply, TensorProduct.mk_apply, TensorProduct.lid_tmul,
        one_smul] at this
      exact this
    have hfold : ∀ z : N ⊗[k] N,
        projMiddleCounitGen (k := k) V T N
          ((TensorProduct.assoc k V (T ⊗[k] N) N).symm
            (v ⊗ₜ[k] ((Algebra.TensorProduct.assoc k k k T N N).symm (t ⊗ₜ[k] z)))) =
        v ⊗ₜ[k] (t ⊗ₜ[k] ((TensorProduct.lid k N).toLinearMap
          (LinearMap.rTensor N (Coalgebra.counit (R := k) (A := N)) z))) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul n₁ n₂ =>
        rw [Algebra.TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul,
          projMiddleCounitGen_tmul, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
          TensorProduct.lid_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
      | add p q hp hq =>
        rw [TensorProduct.tmul_add, map_add, TensorProduct.tmul_add, map_add, map_add,
          map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add, hp, hq]
    exact (hfold (Coalgebra.comul (R := k) n)).trans (by rw [hlc])
  | add p q hp hq =>
    rw [map_add, map_add, TensorProduct.tmul_add, map_add, map_add, TensorProduct.tmul_add,
      hp, hq]

private theorem projMiddleCounit_rhs_step (V : B.Rep) (z : V ⊗[k] B.coordinate) :
    projMiddleCounitGen (k := k) V (LaurentPolynomial k) (ArcGroup.PGL2Arc k)
      (TensorProduct.map (TensorProduct.map LinearMap.id B.rightCoordEquiv.toLinearMap)
        LinearMap.id (TensorProduct.map LinearMap.id B.restrict.hom.toCoalgHom.toLinearMap
          ((TensorProduct.assoc k V B.coordinate B.coordinate).symm
            ((Coalgebra.comul (R := k)).lTensor V z)))) =
    TensorProduct.map LinearMap.id B.rightCoordEquiv.toLinearMap z := by
  induction z using TensorProduct.inductionOn with
  | tmul v h =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
      AlgEquiv.toLinearMap_apply]
    change projMiddleCounitGen (k := k) V (LaurentPolynomial k) (ArcGroup.PGL2Arc k)
      (TensorProduct.map (TensorProduct.map LinearMap.id B.rightCoordEquiv.toLinearMap)
        LinearMap.id (TensorProduct.map LinearMap.id B.restrict.hom.toAlgHom.toLinearMap
          ((TensorProduct.assoc k V B.coordinate B.coordinate).symm
            (v ⊗ₜ[k] Coalgebra.comul (R := k) h)))) = v ⊗ₜ[k] B.rightCoordEquiv h
    rw [projMiddleCounitGen_rhs_rew (k := k) B.rightCoordEquiv B.restrict.hom.toAlgHom v
        (Coalgebra.comul (R := k) h),
      rightCoordEquiv_comul_restrict_apply B h]
    exact projMiddleCounitGen_rhs_fold (k := k) v (B.rightCoordEquiv h)
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, map_add, map_add, ha, hb]

/-- In any rational `B.coordinate`-comodule `V`, the `B.coordinate`-coaction on
an `N`-fixed vector factors through `B.rotationPullback ∘ B.torusRestrict`
(X 4345–4353). -/
theorem GradedArcCoordinates.coact_eq_rotationPullback_of_fixed (V : B.Rep) (x : V)
    (hx : (show B.forgetGrading.obj V from x) ∈
      Comodule.fixedSubcomodule k (ArcGroup.PGL2Arc k) (B.forgetGrading.obj V)) :
    Comodule.coact (R := k) (C := B.coordinate) x =
      TensorProduct.map LinearMap.id B.rotationPullback.hom.toLinearMap
        (TensorProduct.map LinearMap.id B.torusRestrict.hom.toLinearMap
          (Comodule.coact (R := k) (C := B.coordinate) x)) := by
  have hfix : TensorProduct.map LinearMap.id B.restrict.hom.toCoalgHom.toLinearMap
      (Comodule.coact (R := k) (C := B.coordinate) x) = x ⊗ₜ[k] (1 : ArcGroup.PGL2Arc k) :=
    Comodule.mem_fixedSubcomodule.mp hx
  have hcoassoc_raw := congrArg (TensorProduct.assoc k V B.coordinate B.coordinate).symm
    (Comodule.coassoc_apply (R := k) (C := B.coordinate) (M := V) x)
  rw [LinearEquiv.symm_apply_apply] at hcoassoc_raw
  have hcoassoc := congrArg
    (fun z => TensorProduct.map LinearMap.id B.restrict.hom.toCoalgHom.toLinearMap z) hcoassoc_raw
  have hlhs_coassoc :
      TensorProduct.map LinearMap.id B.restrict.hom.toCoalgHom.toLinearMap
        ((LinearMap.rTensor B.coordinate (Comodule.coact (R := k) (C := B.coordinate) (M := V)))
          (Comodule.coact (R := k) (C := B.coordinate) x)) =
      Comodule.coact (R := k) (C := B.coordinate) x ⊗ₜ[k] (1 : ArcGroup.PGL2Arc k) := by
    have hcomm : ∀ z : V ⊗[k] B.coordinate,
        TensorProduct.map LinearMap.id B.restrict.hom.toCoalgHom.toLinearMap
          ((LinearMap.rTensor B.coordinate
            (Comodule.coact (R := k) (C := B.coordinate) (M := V))) z) =
        (LinearMap.rTensor (ArcGroup.PGL2Arc k)
            (Comodule.coact (R := k) (C := B.coordinate) (M := V)))
          (TensorProduct.map LinearMap.id B.restrict.hom.toCoalgHom.toLinearMap z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul v h => simp [LinearMap.rTensor_tmul]
      | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    rw [hcomm, hfix, LinearMap.rTensor_tmul]
  rw [hlhs_coassoc] at hcoassoc
  have hstep := congrArg (fun z => projMiddleCounitGen (k := k) V (LaurentPolynomial k)
      (ArcGroup.PGL2Arc k)
    (TensorProduct.map (TensorProduct.map LinearMap.id B.rightCoordEquiv.toLinearMap)
      LinearMap.id z)) hcoassoc
  rw [projMiddleCounit_lhs_step B V (Comodule.coact (R := k) (C := B.coordinate) x),
    projMiddleCounit_rhs_step B V (Comodule.coact (R := k) (C := B.coordinate) x)] at hstep
  have hfin := congrArg
    (TensorProduct.map LinearMap.id B.rightCoordEquiv.symm.toLinearMap) hstep.symm
  rw [TensorProduct.map_map, TensorProduct.map_map, LinearMap.id_comp] at hfin
  have hid : B.rightCoordEquiv.symm.toLinearMap.comp B.rightCoordEquiv.toLinearMap = LinearMap.id :=
    LinearMap.ext fun z => B.rightCoordEquiv.symm_apply_apply z
  have hinc : B.rightCoordEquiv.symm.toLinearMap.comp
      ((Algebra.TensorProduct.includeLeft (R := k)
        (A := LaurentPolynomial k) (B := ArcGroup.PGL2Arc k)).toLinearMap.comp
        B.torusRestrict.hom.toLinearMap) =
      B.rotationPullback.hom.toLinearMap.comp B.torusRestrict.hom.toLinearMap := by
    ext z
    exact congrArg (fun φ => φ (B.torusRestrict.hom z)) B.rightCoordEquiv_symm_includeLeft
  rw [hid, TensorProduct.map_id, LinearMap.id_apply, hinc] at hfin
  rw [TensorProduct.map_map, LinearMap.id_comp]
  exact hfin

private def fixedDiff (V : B.Rep) : V →ₗ[k] V ⊗[k] ArcGroup.PGL2Arc k :=
  (TensorProduct.map LinearMap.id B.restrict.hom.toCoalgHom.toLinearMap).comp
    (Comodule.coact (R := k) (C := B.coordinate) (M := V)) -
  (TensorProduct.mk k V (ArcGroup.PGL2Arc k)).flip 1

private theorem mem_ker_fixedDiff_iff (V : B.Rep) (v : V) :
    v ∈ LinearMap.ker (fixedDiff B V) ↔
      (show B.forgetGrading.obj V from v) ∈
        Comodule.fixedSubcomodule k (ArcGroup.PGL2Arc k) (B.forgetGrading.obj V) := by
  rw [LinearMap.mem_ker, Comodule.mem_fixedSubcomodule]
  change TensorProduct.map LinearMap.id B.restrict.hom.toCoalgHom.toLinearMap
      (Comodule.coact (R := k) (C := B.coordinate) v) - v ⊗ₜ[k] (1 : ArcGroup.PGL2Arc k) = 0 ↔
    TensorProduct.map LinearMap.id B.restrict.hom.toCoalgHom.toLinearMap
      (Comodule.coact (R := k) (C := B.coordinate) v) = v ⊗ₜ[k] (1 : ArcGroup.PGL2Arc k)
  exact sub_eq_zero

private theorem fixedDiff_rTensor_torusRestrict (V : B.Rep) (x : LinearMap.ker (fixedDiff B V)) :
    (fixedDiff B V).rTensor (LaurentPolynomial k)
      (TensorProduct.map LinearMap.id B.torusRestrict.hom.toLinearMap
        (Comodule.coact (R := k) (C := B.coordinate) x.val)) = 0 := by
  let w := TensorProduct.map LinearMap.id B.torusRestrict.hom.toLinearMap
    (Comodule.coact (R := k) (C := B.coordinate) x.val)
  have hfact := B.coact_eq_rotationPullback_of_fixed V x.val
    ((mem_ker_fixedDiff_iff B V x.val).1 x.property)
  have hcoassoc := congrArg (TensorProduct.assoc k V B.coordinate B.coordinate).symm
    (Comodule.coassoc_apply (R := k) (C := B.coordinate) (M := V) x.val)
  rw [LinearEquiv.symm_apply_apply] at hcoassoc
  let eval : (V ⊗[k] B.coordinate) ⊗[k] B.coordinate →ₗ[k]
      (V ⊗[k] ArcGroup.PGL2Arc k) ⊗[k] LaurentPolynomial k :=
    TensorProduct.map
      (TensorProduct.map LinearMap.id B.restrict.hom.toCoalgHom.toLinearMap)
      B.torusRestrict.hom.toLinearMap
  have hstep := congrArg eval hcoassoc
  have hlhs : eval ((LinearMap.rTensor B.coordinate
        (Comodule.coact (R := k) (C := B.coordinate) (M := V)))
      (Comodule.coact (R := k) (C := B.coordinate) x.val)) =
    ((TensorProduct.map LinearMap.id B.restrict.hom.toCoalgHom.toLinearMap).comp
      (Comodule.coact (R := k) (C := B.coordinate) (M := V))).rTensor (LaurentPolynomial k) w := by
    rw [hfact]
    change eval ((LinearMap.rTensor B.coordinate
          (Comodule.coact (R := k) (C := B.coordinate) (M := V)))
        (TensorProduct.map LinearMap.id B.rotationPullback.hom.toLinearMap w)) = _
    induction w using TensorProduct.inductionOn with
    | tmul v t =>
      have htr : B.torusRestrict.hom (B.rotationPullback.hom t) = t :=
        congrArg (fun φ : CommHopfAlgCat.of k (LaurentPolynomial k) ⟶
          CommHopfAlgCat.of k (LaurentPolynomial k) => φ.hom t)
          B.torusRestrict_comp_rotationPullback
      change (TensorProduct.map LinearMap.id B.restrict.hom.toCoalgHom.toLinearMap
          (Comodule.coact (R := k) (C := B.coordinate) v)) ⊗ₜ[k]
          B.torusRestrict.hom (B.rotationPullback.hom t) =
        (TensorProduct.map LinearMap.id B.restrict.hom.toCoalgHom.toLinearMap
          (Comodule.coact (R := k) (C := B.coordinate) v)) ⊗ₜ[k] t
      rw [htr]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  have hrhs : eval ((TensorProduct.assoc k V B.coordinate B.coordinate).symm
      ((Coalgebra.comul (R := k)).lTensor V
        (Comodule.coact (R := k) (C := B.coordinate) x.val))) =
    ((TensorProduct.mk k V (ArcGroup.PGL2Arc k)).flip 1).rTensor (LaurentPolynomial k) w := by
    rw [hfact]
    change eval ((TensorProduct.assoc k V B.coordinate B.coordinate).symm
      ((Coalgebra.comul (R := k)).lTensor V
        (TensorProduct.map LinearMap.id B.rotationPullback.hom.toLinearMap w))) = _
    induction w using TensorProduct.inductionOn with
    | tmul v t =>
      have hcomul : Coalgebra.comul (R := k) (B.rotationPullback.hom t) =
          TensorProduct.map B.rotationPullback.hom.toLinearMap B.rotationPullback.hom.toLinearMap
            (Coalgebra.comul (R := k) t) := by
        have := LinearMap.congr_fun B.rotationPullback.hom.toCoalgHom.map_comp_comul t
        simp only [LinearMap.comp_apply, CoalgHom.toLinearMap_eq_ofClass] at this
        exact this.symm
      change eval ((TensorProduct.assoc k V B.coordinate B.coordinate).symm
          (v ⊗ₜ[k] Coalgebra.comul (R := k) (B.rotationPullback.hom t))) =
        (v ⊗ₜ[k] (1 : ArcGroup.PGL2Arc k)) ⊗ₜ[k] t
      rw [hcomul]
      have hlc : (TensorProduct.lid k (LaurentPolynomial k)).toLinearMap
          (LinearMap.rTensor (LaurentPolynomial k)
            (Coalgebra.counit (R := k) (A := LaurentPolynomial k))
            (Coalgebra.comul (R := k) t)) = t := by
        have := congrArg (TensorProduct.lid k (LaurentPolynomial k))
          (LinearMap.congr_fun
            (Coalgebra.rTensor_counit_comp_comul (R := k) (A := LaurentPolynomial k)) t)
        simp only [LinearMap.comp_apply, TensorProduct.mk_apply, TensorProduct.lid_tmul,
          one_smul] at this
        exact this
      have hfold : ∀ z : LaurentPolynomial k ⊗[k] LaurentPolynomial k,
          eval ((TensorProduct.assoc k V B.coordinate B.coordinate).symm
            (v ⊗ₜ[k] (TensorProduct.map B.rotationPullback.hom.toLinearMap
              B.rotationPullback.hom.toLinearMap z))) =
          (v ⊗ₜ[k] (1 : ArcGroup.PGL2Arc k)) ⊗ₜ[k]
            ((TensorProduct.lid k (LaurentPolynomial k)).toLinearMap
              (LinearMap.rTensor (LaurentPolynomial k)
                (Coalgebra.counit (R := k) (A := LaurentPolynomial k)) z)) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul t₁ t₂ =>
          have htr : B.torusRestrict.hom (B.rotationPullback.hom t₂) = t₂ :=
            congrArg (fun φ : CommHopfAlgCat.of k (LaurentPolynomial k) ⟶
              CommHopfAlgCat.of k (LaurentPolynomial k) => φ.hom t₂)
              B.torusRestrict_comp_rotationPullback
          change (v ⊗ₜ[k] B.restrict.hom (B.rotationPullback.hom t₁)) ⊗ₜ[k]
              B.torusRestrict.hom (B.rotationPullback.hom t₂) =
            (v ⊗ₜ[k] (1 : ArcGroup.PGL2Arc k)) ⊗ₜ[k] (Coalgebra.counit (R := k) t₁ • t₂)
          rw [B.restrict_comp_rotationPullback_apply, htr,
            TensorProduct.tmul_smul, TensorProduct.smul_tmul]
        | add p q hp hq =>
          rw [map_add, TensorProduct.tmul_add, map_add, map_add, map_add, map_add,
            TensorProduct.tmul_add, hp, hq]
      exact (hfold (Coalgebra.comul (R := k) t)).trans (by rw [hlc])
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb]
  rw [hlhs, hrhs] at hstep
  have hsub : (fixedDiff B V).rTensor (LaurentPolynomial k) w =
      ((TensorProduct.map LinearMap.id B.restrict.hom.toCoalgHom.toLinearMap).comp
        (Comodule.coact (R := k) (C := B.coordinate) (M := V))).rTensor (LaurentPolynomial k) w -
      ((TensorProduct.mk k V (ArcGroup.PGL2Arc k)).flip 1).rTensor (LaurentPolynomial k) w := by
    have hr := LinearMap.rTensor_sub (Q := LaurentPolynomial k)
      ((TensorProduct.map LinearMap.id B.restrict.hom.toCoalgHom.toLinearMap).comp
        (Comodule.coact (R := k) (C := B.coordinate) (M := V)))
      ((TensorProduct.mk k V (ArcGroup.PGL2Arc k)).flip 1)
    exact LinearMap.congr_fun hr w
  exact hsub.trans (sub_eq_zero.mpr hstep)

private def fixedCoactT (V : B.Rep) :
    LinearMap.ker (fixedDiff B V) →ₗ[k] LinearMap.ker (fixedDiff B V) ⊗[k] LaurentPolynomial k :=
  let W := LinearMap.ker (fixedDiff B V)
  let hinj : Function.Injective (W.subtype.rTensor (LaurentPolynomial k)) :=
    Module.Flat.rTensor_preserves_injective_linearMap W.subtype W.injective_subtype
  let hexact : Function.Exact (W.subtype.rTensor (LaurentPolynomial k))
      ((fixedDiff B V).rTensor (LaurentPolynomial k)) :=
    Module.Flat.rTensor_exact (LaurentPolynomial k)
      (LinearMap.exact_iff.mpr (Submodule.range_subtype W).symm)
  let hmem (x : W) :
      TensorProduct.map LinearMap.id B.torusRestrict.hom.toLinearMap
        (Comodule.coact (R := k) (C := B.coordinate) x.val) ∈
      LinearMap.range (W.subtype.rTensor (LaurentPolynomial k)) :=
    (LinearMap.exact_iff.mp hexact) ▸ fixedDiff_rTensor_torusRestrict B V x
  let rawT : W →ₗ[k] V ⊗[k] LaurentPolynomial k :=
    (TensorProduct.map LinearMap.id B.torusRestrict.hom.toLinearMap).comp
      ((Comodule.coact (R := k) (C := B.coordinate) (M := V)).comp W.subtype)
  (LinearEquiv.ofInjective (W.subtype.rTensor (LaurentPolynomial k)) hinj).symm.toLinearMap.comp
    (rawT.codRestrict _ hmem)

private theorem fixedCoactT_spec (V : B.Rep) (x : LinearMap.ker (fixedDiff B V)) :
    (LinearMap.ker (fixedDiff B V)).subtype.rTensor (LaurentPolynomial k) (fixedCoactT B V x) =
      TensorProduct.map LinearMap.id B.torusRestrict.hom.toLinearMap
        (Comodule.coact (R := k) (C := B.coordinate) x.val) := by
  let W := LinearMap.ker (fixedDiff B V)
  let hinj : Function.Injective (W.subtype.rTensor (LaurentPolynomial k)) :=
    Module.Flat.rTensor_preserves_injective_linearMap W.subtype W.injective_subtype
  exact congrArg Subtype.val ((LinearEquiv.ofInjective
    (W.subtype.rTensor (LaurentPolynomial k)) hinj).apply_symm_apply _)

@[instance_reducible]
private def fixedComoduleT (V : B.Rep) :
    Comodule k (LaurentPolynomial k) (LinearMap.ker (fixedDiff B V)) where
  coact := fixedCoactT B V
  coassoc := by
    let W := LinearMap.ker (fixedDiff B V)
    let coactT := fixedCoactT B V
    apply LinearMap.ext
    intro x
    have hinj : Function.Injective (W.subtype.rTensor (LaurentPolynomial k)) :=
      Module.Flat.rTensor_preserves_injective_linearMap W.subtype W.injective_subtype
    have hinjV : Function.Injective
        ((W.subtype.rTensor (LaurentPolynomial k)).rTensor (LaurentPolynomial k)) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ hinj
    apply (TensorProduct.assoc k W (LaurentPolynomial k) (LaurentPolynomial k)).symm.injective
    apply hinjV
    change ((W.subtype.rTensor (LaurentPolynomial k)).rTensor (LaurentPolynomial k))
        ((TensorProduct.assoc k W (LaurentPolynomial k) (LaurentPolynomial k)).symm
          ((TensorProduct.assoc k W (LaurentPolynomial k) (LaurentPolynomial k))
            (coactT.rTensor (LaurentPolynomial k) (coactT x)))) =
      ((W.subtype.rTensor (LaurentPolynomial k)).rTensor (LaurentPolynomial k))
        ((TensorProduct.assoc k W (LaurentPolynomial k) (LaurentPolynomial k)).symm
          ((Coalgebra.comul (R := k)).lTensor W (coactT x)))
    rw [LinearEquiv.symm_apply_apply]
    have hL : ((W.subtype.rTensor (LaurentPolynomial k)).rTensor (LaurentPolynomial k))
        (coactT.rTensor (LaurentPolynomial k) (coactT x)) =
      TensorProduct.map
        (TensorProduct.map LinearMap.id B.torusRestrict.hom.toLinearMap ∘ₗ
          Comodule.coact (R := k) (C := B.coordinate) (M := V))
        B.torusRestrict.hom.toLinearMap
        (Comodule.coact (R := k) (C := B.coordinate) x.val) := by
      have hL_step : ∀ z : W ⊗[k] LaurentPolynomial k,
          ((W.subtype.rTensor (LaurentPolynomial k)).rTensor (LaurentPolynomial k))
            (coactT.rTensor (LaurentPolynomial k) z) =
          ((TensorProduct.map LinearMap.id B.torusRestrict.hom.toLinearMap).comp
            (Comodule.coact (R := k) (C := B.coordinate) (M := V))).rTensor
              (LaurentPolynomial k)
            (W.subtype.rTensor (LaurentPolynomial k) z) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul y t =>
          simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, Submodule.coe_subtype]
          exact congrArg (· ⊗ₜ[k] t) (fixedCoactT_spec B V y)
        | add p q hp hq =>
          rw [map_add, map_add, map_add, map_add, hp, hq]
      rw [hL_step (coactT x), fixedCoactT_spec B V x]
      change ((TensorProduct.map LinearMap.id B.torusRestrict.hom.toLinearMap).comp
          (Comodule.coact (R := k) (C := B.coordinate) (M := V))).rTensor
            (LaurentPolynomial k)
          (TensorProduct.map LinearMap.id B.torusRestrict.hom.toLinearMap
            (Comodule.coact (R := k) (C := B.coordinate) x.val)) = _
      rw [LinearMap.rTensor_def, TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
    have hR : ((W.subtype.rTensor (LaurentPolynomial k)).rTensor (LaurentPolynomial k))
        ((TensorProduct.assoc k W (LaurentPolynomial k) (LaurentPolynomial k)).symm
          ((Coalgebra.comul (R := k)).lTensor W (coactT x))) =
      (TensorProduct.assoc k V (LaurentPolynomial k) (LaurentPolynomial k)).symm
        (TensorProduct.map LinearMap.id
          (TensorProduct.map B.torusRestrict.hom.toLinearMap B.torusRestrict.hom.toLinearMap ∘ₗ
            Coalgebra.comul (R := k))
          (Comodule.coact (R := k) (C := B.coordinate) x.val)) := by
      have hmove : ∀ z : W ⊗[k] LaurentPolynomial k,
          ((W.subtype.rTensor (LaurentPolynomial k)).rTensor (LaurentPolynomial k))
            ((TensorProduct.assoc k W (LaurentPolynomial k) (LaurentPolynomial k)).symm
              ((Coalgebra.comul (R := k)).lTensor W z)) =
          (TensorProduct.assoc k V (LaurentPolynomial k) (LaurentPolynomial k)).symm
            ((Coalgebra.comul (R := k)).lTensor V
              (W.subtype.rTensor (LaurentPolynomial k) z)) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul y t =>
          simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
          induction Coalgebra.comul (R := k) t using TensorProduct.inductionOn with
          | tmul t₁ t₂ => simp
          | add p q hp hq =>
            rw [TensorProduct.tmul_add, map_add, map_add, TensorProduct.tmul_add, map_add, hp, hq]
        | add p q hp hq => rw [map_add, map_add, map_add, map_add, map_add, map_add, hp, hq]
      rw [hmove (coactT x), fixedCoactT_spec B V x]
      congr 1
      induction Comodule.coact (R := k) (C := B.coordinate) x.val using
        TensorProduct.inductionOn with
      | tmul v h =>
        simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.id_apply,
          LinearMap.comp_apply]
        have hc := LinearMap.congr_fun B.torusRestrict.hom.toCoalgHom.map_comp_comul h
        simp only [LinearMap.comp_apply, CoalgHom.toLinearMap_eq_ofClass] at hc
        exact congrArg (v ⊗ₜ[k] ·) hc.symm
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    rw [hL, hR]
    have hca_raw := congrArg (TensorProduct.assoc k V B.coordinate B.coordinate).symm
      (Comodule.coassoc_apply (R := k) (C := B.coordinate) (M := V) x.val)
    rw [LinearEquiv.symm_apply_apply] at hca_raw
    have hca := congrArg
      (TensorProduct.map (TensorProduct.map LinearMap.id B.torusRestrict.hom.toLinearMap)
        B.torusRestrict.hom.toLinearMap) hca_raw
    refine Eq.trans ?_ (hca.trans ?_)
    · induction Comodule.coact (R := k) (C := B.coordinate) x.val using
        TensorProduct.inductionOn with
      | tmul v h => simp [LinearMap.rTensor_tmul]
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    · induction Comodule.coact (R := k) (C := B.coordinate) x.val using
        TensorProduct.inductionOn with
      | tmul v h =>
        simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearMap.comp_apply]
        induction Coalgebra.comul (R := k) h using TensorProduct.inductionOn with
        | tmul h₁ h₂ => rfl
        | add p q hp hq =>
          rw [TensorProduct.tmul_add, map_add, map_add, map_add, TensorProduct.tmul_add,
            map_add, hp, hq]
      | add p q hp hq =>
        rw [map_add, map_add, map_add, map_add, map_add, hp, hq]
  lTensor_counit_comp_coact := by
    let W := LinearMap.ker (fixedDiff B V)
    let coactT := fixedCoactT B V
    apply LinearMap.ext
    intro x
    apply (TensorProduct.rid k W).injective
    apply W.injective_subtype
    change W.subtype ((TensorProduct.rid k W).toLinearMap
      ((Coalgebra.counit (R := k) (A := LaurentPolynomial k)).lTensor W (coactT x))) =
      W.subtype ((TensorProduct.rid k W) ((TensorProduct.rid k W).symm x))
    rw [LinearEquiv.apply_symm_apply]
    have hmove : ∀ z : W ⊗[k] LaurentPolynomial k,
        W.subtype ((TensorProduct.rid k W).toLinearMap
          ((Coalgebra.counit (R := k) (A := LaurentPolynomial k)).lTensor W z)) =
        (TensorProduct.rid k V).toLinearMap
          ((Coalgebra.counit (R := k) (A := LaurentPolynomial k)).lTensor V
            (W.subtype.rTensor (LaurentPolynomial k) z)) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul y t => simp
      | add p q hp hq => rw [map_add, map_add, map_add, map_add, map_add, map_add, hp, hq]
    rw [hmove (coactT x), fixedCoactT_spec B V x]
    have hc := congrArg (TensorProduct.rid k V)
      (Comodule.lTensor_counit_coact (R := k) (C := B.coordinate) (M := V) x.val)
    simp only [TensorProduct.rid_tmul, one_smul] at hc
    refine Eq.trans ?_ hc
    induction Comodule.coact (R := k) (C := B.coordinate) x.val using
      TensorProduct.inductionOn with
    | tmul v h =>
      simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.id_apply,
        LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul]
      have hce := LinearMap.congr_fun B.torusRestrict.hom.toCoalgHom.counit_comp h
      simp only [LinearMap.comp_apply, CoalgHom.toLinearMap_eq_ofClass] at hce
      exact congrArg (· • v) hce
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, map_add, hp, hq]

/-- The `N`-fixed vectors in any rational `B.coordinate`-comodule carry a
rational `LaurentPolynomial k`-comodule structure whose inflation along
`B.rotationPullback` embeds equivariantly into `V` (X 4345–4353, 4923–4926). -/
theorem GradedArcCoordinates.fixedFactors_aux (V : B.Rep)
    (b : vacuumScalar k (ArcGroup.PGL2Arc k) ⟶ B.forgetGrading.obj V) :
    ∃ (Z : ComoduleCat.{0, 0, 0} k (rotationGroupRing k)) (u : B.inflateRotation.obj Z ⟶ V)
      (v : vacuumScalar k (ArcGroup.PGL2Arc k) ⟶ B.forgetGrading.obj (B.inflateRotation.obj Z)),
      b = v ≫ B.forgetGrading.map u := by
  let W := LinearMap.ker (fixedDiff B V)
  let eM := AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ
  let _instComodT : Comodule k (LaurentPolynomial k) W := fixedComoduleT B V
  let _instComodZ : Comodule k (rotationGroupRing k) W :=
    Comodule.Corestrict eM.toBialgHom.toCoalgHom
  let Z : ComoduleCat.{0, 0, 0} k (rotationGroupRing k) := ComoduleCat.of k (rotationGroupRing k) W
  let _instComodB : Comodule k B.coordinate W := Comodule.Corestrict B.inflateMap.toCoalgHom
  have hcomp : B.inflateMap.toCoalgHom.toLinearMap.comp eM.toBialgHom.toCoalgHom.toLinearMap =
      B.rotationPullback.hom.toLinearMap := by
    ext t
    simp [GradedArcCoordinates.inflateMap, eM]
  let u : B.inflateRotation.obj Z ⟶ V :=
    { toLinearMap := W.subtype
      map_coact := by
        apply LinearMap.ext
        intro x
        let x' : W := x
        change TensorProduct.map W.subtype LinearMap.id
            (TensorProduct.map LinearMap.id B.inflateMap.toCoalgHom.toLinearMap
              (TensorProduct.map LinearMap.id eM.toBialgHom.toCoalgHom.toLinearMap
                (fixedCoactT B V x'))) =
          Comodule.coact (R := k) (C := B.coordinate) x'.val
        have hinner :
            TensorProduct.map LinearMap.id B.inflateMap.toCoalgHom.toLinearMap
              (TensorProduct.map LinearMap.id eM.toBialgHom.toCoalgHom.toLinearMap
                (fixedCoactT B V x')) =
            TensorProduct.map LinearMap.id B.rotationPullback.hom.toLinearMap
              (fixedCoactT B V x') := by
          rw [TensorProduct.map_map, LinearMap.id_comp, hcomp]
        rw [hinner, TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp,
          ← LinearMap.id_comp W.subtype, ← LinearMap.comp_id B.rotationPullback.hom.toLinearMap,
          ← TensorProduct.map_map]
        change TensorProduct.map LinearMap.id B.rotationPullback.hom.toLinearMap
          (W.subtype.rTensor (LaurentPolynomial k) (fixedCoactT B V x')) = _
        rw [fixedCoactT_spec B V x']
        exact (B.coact_eq_rotationPullback_of_fixed V x'.val
          ((mem_ker_fixedDiff_iff B V x'.val).1 x'.property)).symm }
  let _instTriv : Comodule k (ArcGroup.PGL2Arc k) k := Comodule.trivial
  let b1 : V := b 1
  have hb1 : b1 ∈ W := by
    rw [mem_ker_fixedDiff_iff, Comodule.mem_fixedSubcomodule]
    have h := b.map_coact_apply (1 : k)
    change TensorProduct.map b.toLinearMap LinearMap.id ((1 : k) ⊗ₜ[k] (1 : ArcGroup.PGL2Arc k)) =
      TensorProduct.map LinearMap.id B.restrict.hom.toCoalgHom.toLinearMap
        (Comodule.coact (R := k) (C := B.coordinate) b1) at h
    rw [TensorProduct.map_tmul, LinearMap.id_apply] at h
    exact h.symm
  let v : vacuumScalar k (ArcGroup.PGL2Arc k) ⟶ B.forgetGrading.obj (B.inflateRotation.obj Z) :=
    { toLinearMap := LinearMap.toSpanSingleton k W ⟨b1, hb1⟩
      map_coact := by
        apply LinearMap.ext_ring
        change ((1 : k) • (⟨b1, hb1⟩ : W)) ⊗ₜ[k] (1 : ArcGroup.PGL2Arc k) =
          TensorProduct.map LinearMap.id B.restrict.hom.toCoalgHom.toLinearMap
            (TensorProduct.map LinearMap.id B.inflateMap.toCoalgHom.toLinearMap
              (TensorProduct.map LinearMap.id eM.toBialgHom.toCoalgHom.toLinearMap
                (fixedCoactT B V ((1 : k) • (⟨b1, hb1⟩ : W)))))
        rw [one_smul]
        have hinner :
            TensorProduct.map LinearMap.id B.inflateMap.toCoalgHom.toLinearMap
              (TensorProduct.map LinearMap.id eM.toBialgHom.toCoalgHom.toLinearMap
                (fixedCoactT B V ⟨b1, hb1⟩)) =
            TensorProduct.map LinearMap.id B.rotationPullback.hom.toLinearMap
              (fixedCoactT B V ⟨b1, hb1⟩) := by
          rw [TensorProduct.map_map, LinearMap.id_comp, hcomp]
        rw [hinner, TensorProduct.map_map, LinearMap.id_comp]
        have htriv :
            B.restrict.hom.toCoalgHom.toLinearMap.comp B.rotationPullback.hom.toLinearMap =
            (LinearMap.toSpanSingleton k (ArcGroup.PGL2Arc k) (1 : ArcGroup.PGL2Arc k)).comp
              (Coalgebra.counit (R := k) (A := LaurentPolynomial k)) := by
          apply LinearMap.ext
          intro t
          exact B.restrict_comp_rotationPullback_apply t
        rw [htriv]
        have hcu := congrArg (TensorProduct.rid k W)
          (Comodule.lTensor_counit_coact (R := k) (C := LaurentPolynomial k) (M := W)
            (⟨b1, hb1⟩ : W))
        simp only [TensorProduct.rid_tmul, one_smul] at hcu
        change _ = TensorProduct.map LinearMap.id
            ((LinearMap.toSpanSingleton k (ArcGroup.PGL2Arc k) (1 : ArcGroup.PGL2Arc k)).comp
              (Coalgebra.counit (R := k) (A := LaurentPolynomial k))) (fixedCoactT B V ⟨b1, hb1⟩)
        have hstep : ∀ z : W ⊗[k] LaurentPolynomial k,
            TensorProduct.map LinearMap.id
              ((LinearMap.toSpanSingleton k (ArcGroup.PGL2Arc k) (1 : ArcGroup.PGL2Arc k)).comp
                (Coalgebra.counit (R := k) (A := LaurentPolynomial k))) z =
            ((TensorProduct.rid k W).toLinearMap
              ((Coalgebra.counit (R := k) (A := LaurentPolynomial k)).lTensor W z)) ⊗ₜ[k]
                (1 : ArcGroup.PGL2Arc k) := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul y t =>
            rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
              LinearMap.toSpanSingleton_apply, LinearMap.lTensor_tmul,
              LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul,
              TensorProduct.tmul_smul, TensorProduct.smul_tmul']
          | add p q hp hq =>
            rw [map_add, map_add, map_add, TensorProduct.add_tmul, hp, hq]
        rw [hstep (fixedCoactT B V ⟨b1, hb1⟩)]
        exact congrArg (· ⊗ₜ[k] (1 : ArcGroup.PGL2Arc k)) hcu.symm }
  refine ⟨Z, u, v, ?_⟩
  apply Comodule.Hom.toLinearMap_injective (M := k) (N := B.forgetGrading.obj V)
  apply LinearMap.ext_ring
  change b1 = (1 : k) • b1
  exact (one_smul k _).symm

end RightCoordinates

end ExoticS4.Annular
