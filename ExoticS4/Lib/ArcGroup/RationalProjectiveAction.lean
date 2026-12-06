module

public import ExoticS4.Lib.ArcGroup.JetDensity
public import ExoticS4.Lib.ArcGroup.RationalJetAction
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Conjugation
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The constant torus in rational representations of the projective arc group

Conjugation identifies projective matrices over a local ring with points
of the group scheme `PGL₂`. This identification commutes with jet truncation.
Applied to a rational representation of the positive loop group, finite-jet
normal generation shows that the constant diagonal torus detects triviality
of the action on field-valued points (X §7, lines 4809–4826).
-/

@[expose] public section

noncomputable section

open Matrix TauCeti WithConv
open TauCeti.HopfAlgebra
open scoped MatrixGroups PowerSeries TensorProduct

namespace ExoticS4.ArcGroup

variable (k : Type*) [CommRing k]

/-- The point of the projective group scheme defined by conjugation by a
projective matrix. -/
def projectiveMatrixPoint (A : Type*) [CommRing A] [Algebra k A] :
    PGL(Fin 2, A) →* WithConv (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k →ₐ[k] A) :=
  (ProjectiveGeneralLinear.pointsMulEquiv 2 k (CommAlgCat.of k A)).symm.toMonoidHom.comp
    ProjGenLinGroup.innerAut

/-- Over a local ring every point of the projective group scheme is
represented by a projective matrix. -/
theorem projectiveMatrixPoint_bijective (A : Type*) [CommRing A] [Algebra k A] [IsLocalRing A] :
    Function.Bijective (projectiveMatrixPoint k A) :=
  (ProjectiveGeneralLinear.pointsMulEquiv 2 k (CommAlgCat.of k A)).symm.bijective.comp
    (ProjGenLinGroup.innerAut_bijective A)

private theorem projectiveMatrixPoint_mk {A : Type*} [CommRing A] [Algebra k A]
    (g : GL (Fin 2) A) :
    projectiveMatrixPoint k A (ProjGenLinGroup.mk g) =
      BialgHom.mapDomain (ProjectiveGeneralLinear.conjugationMap 2 k).hom
        ((GeneralLinear.pointsMulEquiv 2).symm g) := by
  apply (ProjectiveGeneralLinear.pointsMulEquiv 2 k (CommAlgCat.of k A)).injective
  simp only [projectiveMatrixPoint, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply, ProjGenLinGroup.innerAut_mk, BialgHom.mapDomain_apply]
  simpa only [MulEquiv.apply_symm_apply] using
    (ProjectiveGeneralLinear.pointsMulEquiv_conjugationMap 2 k (CommAlgCat.of k A)
      ((GeneralLinear.pointsMulEquiv 2).symm g)).symm

/-- Projective matrix points commute with extension of the coefficient algebra. -/
theorem mapValue_projectiveMatrixPoint {A B : Type*} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) (g : PGL(Fin 2, A)) :
    AlgHom.mapValue f (projectiveMatrixPoint k A g) =
      projectiveMatrixPoint k B (ProjGenLinGroup.map f.toRingHom g) := by
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective g
  rw [ProjGenLinGroup.map_mk, projectiveMatrixPoint_mk, projectiveMatrixPoint_mk,
    ← MonoidHom.comp_apply, ← BialgHom.mapValue_mapDomain, MonoidHom.comp_apply]
  congr 1
  apply (GeneralLinear.pointsMulEquiv 2).injective
  rw [GeneralLinear.pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply]
  rfl

variable {k}

/-- For a rational positive-loop comodule of `PGL₂` over an algebraically
closed field of characteristic different from two, triviality on the constant
diagonal torus implies triviality on every field-valued arc. -/
theorem rationalProjectiveLoopAction_eq_self_of_constant_torus {k V : Type*} [Field k]
    [IsAlgClosed k] [AddCommMonoid V] [Module k V]
    [Comodule k (positiveLoopHopfAlgebra k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) V]
    (h2 : (2 : k) ≠ 0)
    (htorus : ∀ (u : kˣ) (x : k ⊗[k] V),
      rationalLoopAction k _ V k (projectiveMatrixPoint k _ (constantArcDiagonal u)) x = x)
    (g : WithConv (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k →ₐ[k] k⟦X⟧))
    (x : k ⊗[k] V) : rationalLoopAction k _ V k g x = x := by
  let H := ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k
  let ρ := (rationalLoopAction k H V k).comp (projectiveMatrixPoint k k⟦X⟧)
  let action : MulAction PGL(Fin 2, k⟦X⟧) (k ⊗[k] V) :=
    { smul := fun d y ↦ ρ d y
      one_smul := fun y ↦ by change ρ 1 y = y; rw [map_one]; rfl
      mul_smul := fun d e y ↦ by change ρ (d * e) y = ρ d (ρ e y); rw [map_mul]; rfl }
  have : IsLocalRing k⟦X⟧ := inferInstanceAs (IsLocalRing (MvPowerSeries Unit k))
  obtain ⟨d, rfl⟩ := (projectiveMatrixPoint_bijective k k⟦X⟧).surjective g
  refine smul_eq_self_of_constant_torus h2 ?_ htorus d x
  intro y
  obtain ⟨N, hN⟩ := exists_congruenceKernel_fixing (H := H) y
  refine ⟨N, fun e he ↦ hN (projectiveMatrixPoint k _ e) ?_⟩
  apply MonoidHom.mem_ker.mpr
  apply (jetPointsMulEquiv k H k (N + 1)).injective
  rw [jetPointsMulEquiv_jetProjection, map_one, mapValue_projectiveMatrixPoint]
  change projectiveMatrixPoint k _ (projectiveJet k (N + 1) e) = 1
  rw [MonoidHom.mem_ker.mp he, map_one]

end ExoticS4.ArcGroup
