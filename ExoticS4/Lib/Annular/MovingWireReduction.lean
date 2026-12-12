module

public import ExoticS4.Lib.Annular.Heart
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Specializing a map out of the constant wire

At X l.4433–4436, specializing an arrow out of the free constant wire is computed
by postcomposition after restricting scalars. The marked two-column fiber gives
a test for identifying the adjoint residue arrow in the heart.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular

open CategoryTheory
open scoped TensorProduct

variable {k : Type} [Field k] {C : DGCat k} {one positive : C.Obj}
  {H : AugmentedHeart C one positive} (W : HeartReconstruction H)

namespace HeartReconstruction

/-- The residue quotient with the surviving column identified with the positive core
(X l.4355–4364, 4433–4436). -/
def toCore : W.wire 1 ⟶ H.core :=
  W.reduction 0 ≫ W.residueIso.hom

/-- The marked basis characterizes the residue quotient by faithfulness of the
augmented fiber (X l.4294–4298, 4358–4366). -/
theorem eq_toCore_of_basis (r : W.wire 1 ⟶ H.core)
    (read : ∀ (j : Fin 2) (n : Fin 2),
      H.fiber.map r (W.wireBasis 1 (j, n)) =
        if n = 0 then H.fiber.map W.residueIso.hom (W.wireBasis 0 (j, 0)) else 0) :
    r = W.toCore := by
  apply H.fiber.map_injective
  apply ModuleCat.hom_ext
  apply (W.wireBasis 1).ext
  rintro ⟨j, n⟩
  change H.fiber.map r (W.wireBasis 1 (j, n)) = H.fiber.map W.toCore (W.wireBasis 1 (j, n))
  rw [read, toCore, H.fiber.map_comp, ModuleCat.comp_apply, W.reduction_read]
  fin_cases n <;> simp

/-- The scalar residue on a free first-order core fiber is the constant
coefficient, with the underlying `k`-module identification
(X l.4358–4364, 4433–4436). -/
def freeFiberResidue :
    DualNumber k ⊗[k] H.fiber.obj H.core →ₗ[k] H.fiber.obj H.core :=
  (TensorProduct.lid k (H.fiber.obj H.core)).toLinearMap ∘ₗ
    TensorProduct.map (TrivSqZeroExt.fstHom k k k).toLinearMap LinearMap.id

/-- A marked placement that computes the free dual-number fiber evaluates the
heart's residue map. The scalar calculation checks both columns
(X l.4358–4366, 4433–4436). -/
theorem eq_toCore_of_freeFiber (r : W.wire 1 ⟶ H.core)
    (placed : H.fiber.obj (W.wire 1) →ₗ[k] DualNumber k ⊗[k] H.fiber.obj H.core)
    (marked : ∀ (j : Fin 2) (n : Fin 2),
      placed (W.wireBasis 1 (j, n)) =
        (if n = 0 then 1 else TrivSqZeroExt.inr (1 : k)) ⊗ₜ[k]
          H.fiber.map W.residueIso.hom (W.wireBasis 0 (j, 0)))
    (specialize : (H.fiber.map r).hom = freeFiberResidue ∘ₗ placed) :
    r = W.toCore := by
  apply W.eq_toCore_of_basis r
  intro j n
  change (H.fiber.map r).hom (W.wireBasis 1 (j, n)) = _
  rw [specialize, LinearMap.comp_apply, marked]
  fin_cases n <;> simp [freeFiberResidue]

variable {A : Type} [Category A]
  {extend : C.DerivedRightModules ⥤ A} {forget : A ⥤ C.DerivedRightModules}
  {reduce : A ⥤ C.DerivedRightModules} {inflate : C.DerivedRightModules ⥤ A}

/-- After identifying the residue of the free source, the specialized arrow is
postcomposition with the restricted residue unit. The source identification is
normalized by the mate of the source identification (X l.4433–4436). -/
theorem specialize_of_residueUnit
    (free : extend ⊣ forget) (residue : reduce ⊣ inflate)
    (constant : inflate ⋙ forget ≅ 𝟭 C.DerivedRightModules)
    {V : C.DerivedRightModules} {U : A}
    (source : reduce.obj (extend.obj V) ≅ V)
    (target : reduce.obj U ≅ C.derivedRepresentable positive)
    (source_mark : free.homEquiv V _ (residue.homEquiv _ V source.hom) = (constant.app V).inv)
    (f : extend.obj V ⟶ U) :
    source.inv ≫ reduce.map f ≫ target.hom =
      free.homEquiv V U f ≫ forget.map (residue.unit.app U ≫ inflate.map target.hom) ≫
        (constant.app _).hom := by
  apply (cancel_epi source.hom).mp
  rw [Iso.hom_inv_id_assoc]
  apply ((free.comp residue).homEquiv V (C.derivedRepresentable positive)).injective
  rw [(free.comp residue).homEquiv_naturality_right source.hom]
  simp only [Adjunction.comp_homEquiv, Equiv.trans_apply, source_mark]
  rw [residue.homEquiv_naturality_left, free.homEquiv_naturality_right, residue.homEquiv_unit]
  rw [Iso.app_inv, ← constant.inv.naturality]
  simp only [Functor.id_map, ← Iso.app_inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Lift the restricted geometric target map into the heart by full faithfulness
(X l.4325–4327, 4392–4398). -/
def readTarget {U : A} (moving : H.inclusion.obj (W.wire 1) ≅ forget.obj U)
    (r : forget.obj U ⟶ C.derivedRepresentable positive) : W.wire 1 ⟶ H.core :=
  H.inclusionFullyFaithful.preimage (moving.hom ≫ r ≫ H.coreIso.inv)

/-- The geometric scalar adjunction gives the named heart reduction on degree-zero
morphisms as soon as the restricted target unit has the specified fiber evaluations
(X l.4392–4398, 4433–4436). -/
theorem specialize_eq_postcompose
    (free : extend ⊣ forget) (residue : reduce ⊣ inflate)
    (constant : inflate ⋙ forget ≅ 𝟭 C.DerivedRightModules)
    {V : C.DerivedRightModules} {U : A}
    (source : reduce.obj (extend.obj V) ≅ V)
    (target : reduce.obj U ≅ C.derivedRepresentable positive)
    (moving : H.inclusion.obj (W.wire 1) ≅ forget.obj U)
    (source_mark : free.homEquiv V _ (residue.homEquiv _ V source.hom) = (constant.app V).inv)
    (read : ∀ (j : Fin 2) (n : Fin 2),
      H.fiber.map (W.readTarget moving (forget.map (residue.unit.app U ≫ inflate.map target.hom) ≫
        (constant.app _).hom)) (W.wireBasis 1 (j, n)) =
          if n = 0 then H.fiber.map W.residueIso.hom (W.wireBasis 0 (j, 0)) else 0)
    (f : extend.obj V ⟶ U) :
    source.inv ≫ reduce.map f ≫ target.hom =
      free.homEquiv V U f ≫ moving.inv ≫ H.inclusion.map W.toCore ≫ H.coreIso.hom := by
  rw [specialize_of_residueUnit free residue constant source target source_mark]
  rw [← W.eq_toCore_of_basis _ read, readTarget, H.inclusionFullyFaithful.map_preimage]
  simp

end HeartReconstruction

end ExoticS4.Annular
