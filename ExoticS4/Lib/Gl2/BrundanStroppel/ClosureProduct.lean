module

public import ExoticS4.Lib.Gl2.BrundanStroppel.ClosureCups
public import ExoticS4.Lib.Gl2.BrundanStroppel.CornerBasis
public import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# The projected closure product

In the bounded-block definition of Brundan–Stroppel I, (4.8), multiply in the
closed matching algebra and keep the coefficients with padded middle weights.
We implement that coefficient formula using the actual reduced arc Homs
(X 3984–3996). Associativity needs the ideal property of the discarded
coefficients, which is a separate triangular multiplication statement.
-/

public noncomputable section

namespace ExoticS4.Gl2.BrundanStroppel

open CategoryTheory

variable {m : ℕ}

/-- The index of a closed diagram in the reduced matching Hom basis. -/
def closureIndex {a b : Weight m} (d : ExtendedHomDiagram a b) :
    ExtendedHomDiagram (cupWeight a.closure) (cupWeight b.closure) :=
  matchingDiagramEquiv _ _ (closeDiagram d)

@[simp] theorem closureIndex_weight {a b : Weight m} (d : ExtendedHomDiagram a b) :
    (closureIndex d).val = d.val.pad := by
  unfold closureIndex
  rw [matchingDiagramEquiv_weight, closeDiagram_weight]

@[simp] theorem closureIndex_degree {a b : Weight m} (d : ExtendedHomDiagram a b) :
    (closureIndex d).degree = d.degree := by
  unfold closureIndex
  rw [matchingDiagramEquiv_degree, closeDiagram_degree]

theorem closureIndex_injective (a b : Weight m) :
    Function.Injective (closureIndex (a := a) (b := b)) := by
  intro d e h
  have he := (matchingDiagramEquiv a.closure b.closure).injective h
  apply Subtype.ext
  exact Weight.pad_injective (by simpa only [closeDiagram_weight] using congrArg Subtype.val he)

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal) (r : Matching (2 * m))

/-- The reduced arc object used to read a closed weight. -/
abbrev closureObj (w : Weight m) : Arc₀ P k (Matching.Evens (2 * m)) :=
  (Arc₀.reduce P k _).obj (Matching.toArc P k r w.closure)

/-- Send extended basis generators to the corresponding dotted basis in the actual
reduced matching Hom, using the padded middle labels. -/
def liftClosedHom (a b : Weight m) :
    ExtendedHom k a b →ₗ[k] ((closureObj r a : Arc₀ P k _) ⟶ closureObj r b) :=
  (cornerBasis r a.closure b.closure hT).repr.symm.toLinearMap ∘ₗ
    Finsupp.lmapDomain k k closureIndex

/-- Read the coefficients with padded middle labels in a reduced matching Hom. -/
def readClosedHom (a b : Weight m) :
    ((closureObj r a : Arc₀ P k _) ⟶ closureObj r b) →ₗ[k] ExtendedHom k a b :=
  Finsupp.lcomapDomain closureIndex (closureIndex_injective a b) ∘ₗ
    (cornerBasis r a.closure b.closure hT).repr.toLinearMap

@[simp] theorem readClosedHom_liftClosedHom (a b : Weight m) (x : ExtendedHom k a b) :
    readClosedHom hT r a b (liftClosedHom hT r a b x) = x := by
  unfold readClosedHom liftClosedHom
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    Finsupp.lmapDomain_apply]
  exact Finsupp.leftInverse_lcomapDomain_mapDomain closureIndex (closureIndex_injective a b) x

@[simp] theorem liftClosedHom_single {a b : Weight m} (d : ExtendedHomDiagram a b) :
    liftClosedHom hT r a b (Finsupp.single d 1) =
      cornerBasis r a.closure b.closure hT (closureIndex d) := by
  unfold liftClosedHom
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    LinearEquiv.coe_toLinearMap, Module.Basis.repr_symm_single_one]

/-- Compose in the actual reduced matching Hom and project onto the padded coordinates
(Brundan–Stroppel I, (4.8); X 3984–3996). -/
def projectedClosureComp {a b c : Weight m} (x : ExtendedHom k a b) (y : ExtendedHom k b c) :
    ExtendedHom k a c :=
  readClosedHom hT r a c (liftClosedHom hT r a b x ≫ liftClosedHom hT r b c y)

theorem readClosedHom_apply {a b : Weight m}
    (f : (closureObj r a : Arc₀ P k _) ⟶ closureObj r b) (d : ExtendedHomDiagram a b) :
    readClosedHom hT r a b f d =
      (cornerBasis r a.closure b.closure hT).repr f (closureIndex d) := by
  unfold readClosedHom
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply]

theorem projectedClosureComp_def {a b c : Weight m}
    (x : ExtendedHom k a b) (y : ExtendedHom k b c) :
    projectedClosureComp hT r x y =
      readClosedHom hT r a c (liftClosedHom hT r a b x ≫ liftClosedHom hT r b c y) := by
  unfold projectedClosureComp
  rfl

theorem projectedClosureComp_single {a b c : Weight m}
    (x : ExtendedHomDiagram a b) (y : ExtendedHomDiagram b c) (z : ExtendedHomDiagram a c) :
    projectedClosureComp hT r (Finsupp.single x 1) (Finsupp.single y 1) z =
      (cornerBasis r a.closure c.closure hT).repr
        (cornerBasis r a.closure b.closure hT (closureIndex x) ≫
          cornerBasis r b.closure c.closure hT (closureIndex y)) (closureIndex z) := by
  unfold projectedClosureComp
  simp only [liftClosedHom_single, readClosedHom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply]

end ExoticS4.Gl2.BrundanStroppel
