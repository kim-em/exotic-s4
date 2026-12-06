module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import ExoticS4.Lib.ArcGroup.Reduction.RankTwoArcCohomology
public import ExoticS4.Lib.ArcGroup.Reduction.Standard
public import TauCeti.CategoryTheory.Abelian.Injective.Ext

/-!
# The derived vacuum test of X 4923–4926

The cofree resolution computes maps from the trivial comodule by rational
cochains. Shifting gives the connecting term of the marked unit triangle.
-/

@[expose] public noncomputable section

open CategoryTheory Limits DerivedCategory TauCeti Pretriangulated
open scoped TensorProduct

namespace ExoticS4.Annular

variable {k H : Type} [Field k] [Ring H] [Bialgebra k H]

/-- The scalar comodule used to test rational sections (X 4923–4926). -/
abbrev vacuumScalar (k H : Type) [Field k] [Ring H] [Bialgebra k H] : ComoduleCat k H :=
  letI : Comodule k H k := Comodule.trivial
  ComoduleCat.of k H k

/-- Use the trivial coaction on scalars throughout the cofree resolution. -/
local instance scalarCoaction : Comodule k H k := Comodule.trivial

/-- Evaluation at one identifies maps from the trivial comodule with fixed vectors. -/
def vacuumFixedEquiv (M : ComoduleCat k H) :
    (vacuumScalar k H ⟶ M) ≃ₗ[k] Comodule.fixedSubcomodule k H M := by
  change Comodule.Hom k H k M ≃ₗ[k] _
  exact
    { toFun f := ⟨f 1, f.mem_fixedSubcomodule (Comodule.mem_fixedSubcomodule.mpr rfl)⟩
      invFun x :=
        { toLinearMap := LinearMap.toSpanSingleton k M x.val
          map_coact := by
            exact LinearMap.ext_ring (by simp [Comodule.mem_fixedSubcomodule.mp x.property]) }
      left_inv f := Comodule.Hom.toLinearMap_injective (LinearMap.ext_ring (one_smul k _))
      right_inv x := Subtype.ext (one_smul k _)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

open ArcGroup.Reduction

/-- On the cofree resolution of the trivial comodule, the complex of maps from the
vacuum is the rational cochain complex of X 4830–4913, including its differential. -/
def vacuumCochainsIso :
    (Standard.injectiveResolution k H k).linearCoyonedaComplex k (vacuumScalar k H) ≅
      Comodule.Cohomology.cochainComplex k H k :=
  HomologicalComplex.Hom.isoOfComponents (C₂ := fixedComplex k H (Standard.complex k H k))
    (fun n => (vacuumFixedEquiv ((Standard.complex k H k).X n)).toModuleIso)
    (fun _ _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext
      (Comodule.Hom.fixedMap_apply _ _))) ≪≫ Standard.fixedComplexIso k H k

/-- Derived self-extensions of the trivial comodule are computed by ordinary rational
cochains, as used at X 4923–4926. -/
def vacuumExtEquiv (n : ℕ) [HasExt.{0} (ComoduleCat k H)] :
    Abelian.Ext.{0} (vacuumScalar k H) (vacuumScalar k H) n ≃ₗ[k]
      ArcGroup.rationalCohomology k H n :=
  ((Standard.injectiveResolution k H k).homologyLinearCoyonedaEquiv
    (k := k) (X := vacuumScalar k H) n).symm ≪≫ₗ
    ((HomologicalComplex.homologyFunctor _ _ n).mapIso
      (vacuumCochainsIso (k := k) (H := H))).toLinearEquiv

/-- In nonnegative perverse degree the connecting term on derived vacuum sections
is the next rational cohomology group of the unit (X 4923–4926). -/
def vacuumConnectingEquiv [HasDerivedCategory.{1} (ComoduleCat k H)] (n : ℕ) :
    ((singleFunctor (ComoduleCat k H) n).obj (vacuumScalar k H) ⟶
      ((singleFunctor (ComoduleCat k H) 0).obj (vacuumScalar k H))⟦(1 : ℤ)⟧) ≃
        ArcGroup.rationalCohomology k H (n + 1) :=
  letI := hasExt_of_enoughInjectives.{0} (ComoduleCat k H)
  let U := (singleFunctor (ComoduleCat k H) 0).obj (vacuumScalar k H)
  let s := ((singleFunctors (ComoduleCat k H)).shiftIso (n : ℤ) 0 n (by simp)).app
    (vacuumScalar k H)
  let t := (shiftFunctorAdd' (DerivedCategory (ComoduleCat k H)) 1 (n : ℤ) (n + 1) (by omega)
    ).symm.app U
  (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ (n : ℤ))).homEquiv.trans
    (s.homFromEquiv.trans (t.homToEquiv.trans
      (Abelian.Ext.homEquiv.symm.trans (vacuumExtEquiv (n + 1)).toEquiv)))

end ExoticS4.Annular
