module

public import ExoticS4.Lib.Annular.DerivedModules
public import ExoticS4.Lib.Annular.WirePoint
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Simple
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# The augmented annular heart and its moving wire

The heart is realized in the annular dg category and its coefficient-algebra points
are the tensor automorphisms of the extended augmentation that fix the shifts of
the unit. Evaluation on the order-(s) moving core computes the corresponding wire
coefficients (X lines 4202–4222, 4294–4314, 4355–4398, 4915–4922).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits PowerSeries
open scoped TensorProduct MonoidalCategory

namespace ExoticS4.Annular

variable {k : Type} [Field k]

/-- The realized perverse heart and its augmented fiber, in all windings. -/
structure AugmentedHeart (C : DGCat k) (one positive : C.Obj) where
  /-- The objects of the heart. -/
  Obj : Type
  [category : Category Obj]
  [abelian : Abelian Obj]
  [tensor : MonoidalCategory Obj]
  [symmetric : SymmetricCategory Obj]
  [rigid : RigidCategory Obj]
  /-- The inclusion in derived modules of the given annular category. -/
  inclusion : Obj ⥤ C.DerivedRightModules
  /-- Heart arrows are the degree-zero arrows between the realized objects. -/
  inclusionFullyFaithful : inclusion.FullyFaithful
  /-- All objects of the heart are represented by annular objects. -/
  representable : ∀ H : Obj, Σ a : C.Obj, inclusion.obj H ≅ C.derivedRepresentable a
  /-- The unit is represented by the empty core. -/
  unitIso : inclusion.obj (𝟙_ Obj) ≅ C.derivedRepresentable one
  /-- The positive core in the heart. -/
  core : Obj
  /-- The realization of the positive core is its annular representable. -/
  coreIso : inclusion.obj core ≅ C.derivedRepresentable positive
  /-- The shifts of the tensor unit in the even-quantum subsystem. -/
  unitShift : ℤ → Obj
  /-- Augmented fiber with the internal grading forgotten. -/
  fiber : Obj ⥤ ModuleCat k
  [fiberBraided : fiber.Braided]
  [fiberFaithful : fiber.Faithful]
  [fiberPreservesFiniteLimits : PreservesFiniteLimits fiber]
  [fiberPreservesFiniteColimits : PreservesFiniteColimits fiber]
  finiteFiber : ∀ H : Obj, Module.Finite k (fiber.obj H)

attribute [instance] AugmentedHeart.category AugmentedHeart.abelian AugmentedHeart.tensor
  AugmentedHeart.symmetric AugmentedHeart.rigid AugmentedHeart.fiberBraided
  AugmentedHeart.fiberFaithful AugmentedHeart.fiberPreservesFiniteLimits
  AugmentedHeart.fiberPreservesFiniteColimits

variable {C : DGCat k} {one positive : C.Obj}

/-- Scalar extension of the augmented fiber, with its induced tensor structure. -/
def AugmentedHeart.fiberAt (H : AugmentedHeart C one positive) (A : CommAlgCat k) :
    LaxMonoidalFunctor H.Obj (ModuleCat A) :=
  LaxMonoidalFunctor.of (H.fiber ⋙ ModuleCat.extendScalars (algebraMap k A))

/-- Evaluate a tensor automorphism on the usual tensor-product model of the fiber. -/
def AugmentedHeart.actOn (H : AugmentedHeart C one positive) (A : CommAlgCat k)
    (g : Aut (H.fiberAt A)) (a : H.Obj) (v : A ⊗[k] H.fiber.obj a) :
    A ⊗[k] H.fiber.obj a :=
  let e : (H.fiberAt A).obj a ≃ₗ[A] A ⊗[k] H.fiber.obj a :=
    (ModuleCat.extendScalarsAlgebraMapIso (H.fiber.obj a)).toLinearEquiv
  e (g.asIso.hom.hom.app a (e.symm v))

/-- A reconstructed group acts by tensor automorphisms, including over nonreduced coefficient
algebras. The moving-wire coefficients are extracted from those automorphisms on the finite-order
core objects. The indexing starts at the residue object, of order one. -/
structure HeartReconstruction (H : AugmentedHeart C one positive) where
  /-- The coefficient-algebra group functor of the reconstructed heart. -/
  Pi : CommAlgCat k ⥤ GrpCat
  /-- Its points act by tensor automorphisms of the augmented fiber. -/
  act : ∀ A, Pi.obj A →* Aut (H.fiberAt A)
  act_injective : ∀ A, Function.Injective (act A)
  act_range : ∀ A (g : Aut (H.fiberAt A)), g ∈ (act A).range ↔
    ∀ n, g.asIso.hom.hom.app (H.unitShift n) = 𝟙 _
  /-- These are scalar-extended actions, naturally in the coefficient algebra. -/
  act_baseChange : ∀ {A B} (f : A ⟶ B) (g : Pi.obj A) (a : H.Obj)
    (v : A ⊗[k] H.fiber.obj a),
    TensorProduct.map (CommAlgCat.Hom.hom f).toLinearMap LinearMap.id (H.actOn A (act A g) a v) =
      H.actOn B (act B (Pi.map f g)) a (TensorProduct.map f.hom.toLinearMap LinearMap.id v)
  /-- The moving core transported from colour (u\bmod u^{s+1}) to colour zero. -/
  wire : ℕ → H.Obj
  /-- At order one the transported wire is the ordinary positive core. -/
  residueIso : wire 0 ≅ H.core
  /-- Reduction from wire order `s + 2` to order `s + 1`. -/
  reduction : ∀ s, wire (s + 1) ⟶ wire s
  /-- The two homogeneous lifts and their translates by the wire parameter. -/
  wireBasis : ∀ s, Module.Basis (Fin 2 × Fin (s + 1)) k (H.fiber.obj (wire s))
  reduction_read : ∀ (s : ℕ) (j : Fin 2) (n : Fin (s + 2)),
    H.fiber.map (reduction s) (wireBasis (s + 1) (j, n)) =
      if h : n.val < s + 1 then wireBasis s (j, ⟨n.val, h⟩) else 0
  /-- Theorem 7.1 on all coefficient algebras (X lines 4915–4922). -/
  nu : Pi ≅ ArcGroup.Jg k
  /-- The representation at order (s+1) is multiplication by the truncation of the
  same arc, in the lifted basis. -/
  nu_eval : ∀ (A : CommAlgCat k) (g : Pi.obj A) (s : ℕ)
    (i j : Fin 2) (m n : Fin (s + 1)),
    (wireBasis s |>.baseChange A).repr
        (H.actOn A (act A g) (wire s) ((wireBasis s |>.baseChange A) (j, n))) (i, m) =
      if n.val ≤ m.val then coeff (m.val - n.val) ((nu.hom.app A g).val.val i j) else 0

namespace HeartReconstruction

variable {H : AugmentedHeart C one positive} (W : HeartReconstruction H)

/-- The uniquely selected weight-one tangent point on the reconstructed heart. -/
def upperJet : W.Pi.obj (wireDual k) :=
  W.nu.inv.app (wireDual k) (upperWireJet k)

/-- Its wire is exactly the first upper root jet. -/
theorem upperJet_read : W.nu.hom.app (wireDual k) W.upperJet = upperWireJet k :=
  DFunLike.congr_fun (congrArg GrpCat.Hom.hom (W.nu.inv_hom_id_app (wireDual k))) (upperWireJet k)

/-- The selected heart point specializes to the identity. -/
theorem upperJet_reduce : W.Pi.map (wireResidue k) W.upperJet = 1 :=
  calc
    _ = W.nu.inv.app (CommAlgCat.of k k) ((ArcGroup.Jg k).map (wireResidue k) (upperWireJet k)) :=
      DFunLike.congr_fun (congrArg GrpCat.Hom.hom (W.nu.inv.naturality (wireResidue k)).symm)
        (upperWireJet k)
    _ = 1 := by rw [upperWireJet_reduce, map_one]

/-- In the order-two augmented core, the upper jet sends the second basis lift to
itself plus `ε` times the first basis lift multiplied by the wire parameter. This is
the nonzero matrix entry of that actual fiber action (X lines 4355–4366). -/
theorem upperJet_eval :
    (W.wireBasis 1 |>.baseChange (wireDual k)).repr
      (H.actOn (wireDual k) (W.act (wireDual k) W.upperJet) (W.wire 1)
        ((W.wireBasis 1 |>.baseChange (wireDual k)) (1, 0))) (0, 1) =
      TrivSqZeroExt.inr (1 : k) :=
  (W.nu_eval (wireDual k) W.upperJet 1 0 1 1 0).trans
    (by rw [W.upperJet_read]; exact upperWireJet_coeff k)

/-- The repaired comparison forces a nonconstant, based coefficient-algebra point. -/
theorem detectsWireJet : DetectsWireJet W.nu.hom :=
  ⟨W.upperJet, W.upperJet_reduce, W.upperJet_read⟩

end HeartReconstruction

end ExoticS4.Annular
