module

public import ExoticS4.Lib.Annular.RadialBoundary
public import Mathlib.CategoryTheory.Generator.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut

/-!
# Arc invariants in the radial adjoint

Restricting to constant arcs detects every nonzero vector in the rotation-weight-one
part of the radial unit cofiber (X 4721–4745, 4915–4926).
-/

public noncomputable section

open CategoryTheory TauCeti Matrix WithConv
open scoped TensorProduct

namespace ExoticS4.Annular

variable {k : Type} [Field k]

/-- A fixed vector of the ungraded arcs is fixed by evaluating the original
graded coaction at every constant projective arc (X 3868–3888). -/
theorem GradedArcCoordinates.constantArc_fixed (B : GradedArcCoordinates k) (M : B.Rep)
    (v : M) (hv : (show B.forgetGrading.obj M from v) ∈
      Comodule.fixedSubcomodule k (ArcGroup.PGL2Arc k) (B.forgetGrading.obj M))
    (g : HopfAlgebra.points (R := k) (H := ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
      (CommAlgCat.of k k)) :
    Comodule.coactComponent (B.constantArcCoordinate g).toLinearMap v = v := by
  let A := CommAlgCat.of k k
  let a := HopfAlgebra.constantPositiveLoop k
    (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) k g
  let q := (arcPointsIso k).inv.app A a
  have comp : q.ofConv.comp B.restrict.hom.toAlgHom = B.constantArcCoordinate g := by
    have e := congrArg (fun f => f.app A q) (CommHopfAlgCat.mapPointsFunctor_homOfPointsMap
      (H := _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k))
      (K := B.coordinate) ((arcPointsIso k).hom ≫ gradedArcInclusion k ≫ B.points.inv))
    change q.ofConv.comp B.restrict.hom.toAlgHom =
      (B.points.inv.app A ((gradedArcInclusion k).app A a)).ofConv
    have hq : (arcPointsIso k).hom.app A q = a :=
      DFunLike.congr_fun (congrArg GrpCat.Hom.hom ((arcPointsIso k).inv_hom_id_app A)) a
    have ep := _root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_apply B.restrict A q
    exact (congrArg ofConv (ep.symm.trans e)).trans (congrArg (fun t =>
      (B.points.inv.app A ((gradedArcInclusion k).app A t)).ofConv) hq)
  have h := Comodule.mem_fixedSubcomodule.mp hv
  change TensorProduct.map LinearMap.id B.restrict.hom.toCoalgHom.toLinearMap
    (Comodule.coact (R := k) (C := B.coordinate) v) = v ⊗ₜ[k] 1 at h
  rw [← comp, Comodule.coactComponent_apply]
  rw [show (q.ofConv.comp B.restrict.hom.toAlgHom).toLinearMap =
    q.ofConv.toLinearMap.comp B.restrict.hom.toCoalgHom.toLinearMap by ext; rfl]
  simpa only [LinearMap.tensorComponent_map, LinearMap.id_apply, LinearMap.tensorComponent_tmul,
    AlgHom.toLinearMap_apply, map_one, one_smul] using
      congrArg (LinearMap.tensorComponent (M := M) q.ofConv.toLinearMap) h

/-- The adjoint comparison excludes arc invariants in rotation weight one of the
chosen degree-two cofiber (X 4721–4745). -/
theorem RadialBoundaryGeometry.weightOne_fixed_eq_zero [CharZero k]
    {C : DGCat k} {one : C.Obj} {D : DefectRealization C one} (R : RadialBoundaryGeometry D)
    (x : D.coordinates.weightOne
      ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj R.Dplus))
    (hx : (show D.coordinates.forgetGrading.obj _ from x.val) ∈
      Comodule.fixedSubcomodule k (ArcGroup.PGL2Arc k) (D.coordinates.forgetGrading.obj
        ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj R.Dplus))) :
    x = 0 := by
  have hconj (u : GL (Fin 2) k) : GeneralLinearGroup.innerAut u (R.adjoint x).val =
      (R.adjoint x).val := by
    let e := ProjectiveGeneralLinear.pointsMulEquiv 2 k (CommAlgCat.of k k)
    let g := e.symm (GeneralLinearGroup.innerAut u)
    obtain ⟨y, hy, he⟩ := R.adjoint_equivariant g x
    have hyx : y = x := Subtype.ext (hy.trans (D.coordinates.constantArc_fixed _ _ hx g))
    rw [hyx] at he
    exact (congrArg (fun f => f (R.adjoint x).val)
      (e.apply_symm_apply (GeneralLinearGroup.innerAut u))).symm.trans he.symm
  obtain ⟨r, hr⟩ := Matrix.mem_range_scalar_of_commute_transvectionStruct
    (M := (R.adjoint x).val) fun t => by
      let u := SpecialLinearGroup.toGL (⟨t.toMatrix, by simp⟩ : SpecialLinearGroup (Fin 2) k)
      have h := congrArg (· * (u : Matrix (Fin 2) (Fin 2) k)) (hconj u)
      change (u : Matrix (Fin 2) (Fin 2) k) * _ = _ * u.val
      simpa only [GeneralLinearGroup.innerAut_apply, Matrix.mul_assoc, Units.inv_mul,
        Matrix.mul_one] using h
  have htr := (R.adjoint x).property
  change (R.adjoint x).val.trace = 0 at htr
  rw [← hr] at htr
  have hrr : r + r = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
  have hr0 : r = 0 := (mul_eq_zero.mp ((two_mul r).trans hrr)).resolve_left two_ne_zero
  apply R.adjoint.injective
  rw [map_zero]
  exact Subtype.ext (hr.symm.trans (by simp [hr0]))

/-- A detected adjoint inclusion exhausts a rational constant-group coefficient if
every balanced power satisfies the outer-mark multiplicity bound and those powers
separate morphisms (X 4454–4467, 4721–4745). Only the test spaces need be finite. -/
theorem isIso_of_power_multiplicity_bound
    {A M : ComoduleCat.{0, 0, 0} k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)}
    (i : A ⟶ M) [Mono i] (T : ℕ → ComoduleCat k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k))
    (separates : (ObjectProperty.ofObj T).IsSeparating)
    (finite : ∀ e, Module.Finite k (T e ⟶ M))
    (bound : ∀ e, Module.finrank k (T e ⟶ M) ≤ Module.finrank k (T e ⟶ A)) : IsIso i := by
  apply separates.isDetecting i
  rintro _ ⟨e⟩ f
  let post := Linear.rightComp k (T e) i
  have inj : Function.Injective post := fun _ _ h => (cancel_mono i).mp h
  have : Module.Finite k (T e ⟶ M) := finite e
  have onto : Function.Surjective post := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq ((Submodule.finrank_le _).antisymm
      ((bound e).trans_eq (LinearMap.finrank_range_of_inj inj).symm)))
  obtain ⟨g, hg⟩ := onto f
  exact ⟨g, hg, fun t ht => inj (ht.trans hg.symm)⟩

/-- The same vanishing on the actual realization defect, for vectors whose
image under the unit-triangle map has rotation weight one (X 4738–4745). -/
theorem RadialBoundary.fixed_eq_zero_of_weightOne [CharZero k]
    {C : DGCat k} {one : C.Obj} {D : DefectRealization C one} (R : RadialBoundary D)
    (v : (DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj D.defect)
    (hv : (show D.coordinates.forgetGrading.obj _ from v) ∈
      Comodule.fixedSubcomodule k (ArcGroup.PGL2Arc k) (D.coordinates.forgetGrading.obj
        ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj D.defect)))
    (hw : R.degreeTwoIso.hom v ∈ D.coordinates.weightOne _) : v = 0 := by
  let e := D.coordinates.forgetGrading.mapIso R.degreeTwoIso
  have hf := e.hom.mem_fixedSubcomodule hv
  have hz := R.weightOne_fixed_eq_zero ⟨_, hw⟩ hf
  have h : e.hom v = 0 := congrArg Subtype.val hz
  have hi := (ConcreteCategory.bijective_of_isIso e.hom).injective
  exact hi (h.trans (map_zero e.hom).symm)

end ExoticS4.Annular
