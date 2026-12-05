/- Single-term local Hom models (Bar-Natan Section 8.3, Lemmas 8.6–8.7). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Certificate
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Single-term local Hom reduction

A displayed linear equivalence from the base Hom module to the coefficient ring supplies
a concrete `SimpleLocalHom`. This is the last step after Gaussian elimination, not a proof
that an arbitrary foam Hom module has rank one. The example uses the rank-one free module.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle.Cx
open CategoryTheory
variable {A : Type*} [Category A] [Preadditive A] {k : Type*} [CommRing k] [Linear k A]

/-- In a single-term model there are no nonzero homotopy boundaries. -/
theorem single_homotopic_eq {X Y : A} {n m : ℤ}
    {φ ψ : single X n ⟶ single Y m} (h : Homotopic φ ψ) : φ = ψ :=
  hom_ext (by simpa only [single, Limits.zero_comp, Limits.comp_zero, zero_add] using h.some.eq)

/-- The unique matrix entry determines a single-term chain map. -/
theorem single_entry_ext {X Y : A} {n m : ℤ} {φ ψ : single X n ⟶ single Y m}
    (h : φ.f () () = ψ.f () ()) : φ = ψ :=
  hom_ext (funext fun ⟨⟩ => funext fun ⟨⟩ => h)

/-- A specified one-dimensional base Hom gives its scalar expansion. -/
theorem equiv_scalar_span {X Y : A} (e : (X ⟶ Y) ≃ₗ[k] k) (f : X ⟶ Y) :
    f = e f • e.symm 1 := e.injective (by simp)

/-- The last step of a concrete local calculation after cancellation to single terms.
The input is a *proved linear equivalence*, not a rank field asserted by this definition. -/
def singleSimpleLocalHom {X Y : A} (n : ℤ) (e : (X ⟶ Y) ≃ₗ[k] k) :
    SimpleLocalHom (k := k) (single X n) (single Y n) where
  generator := singleMap (e.symm 1) n
  spans φ := ⟨e (φ.f () ()), .of_eq (single_entry_ext (equiv_scalar_span e _))⟩
  coefficient φ := e (φ.f () ())
  coefficient_homotopic h := congrArg (fun φ => e (φ.f () ())) (single_homotopic_eq h)
  coefficient_smul c := by simp [smulMap, singleMap]

/-- A simplicity certificate determines the scalar uniquely, over any commutative ring. -/
theorem SimpleLocalHom.existsUnique_scalar {B D : Cx A}
    (S : SimpleLocalHom (k := k) B D) (φ : B ⟶ D) :
    ∃! c : k, Homotopic φ (smulMap c S.generator) :=
  ⟨S.coefficient φ, S.normalized φ,
    fun c h => ((S.coefficient_homotopic h).trans (S.coefficient_smul c)).symm⟩

/-- Use explicit cancellation maps and the computed base-Hom coordinate to compare
local maps. This leaves the geometric bending/cancellation and the base equivalence visible. -/
theorem compare_single_reductions {K L : Cx A} {X Y : A} {n : ℤ}
    (eK : HEquiv K (single X n)) (eL : HEquiv L (single Y n))
    (e : (X ⟶ Y) ≃ₗ[k] k) {φ ψ : K ⟶ L}
    (hφ : e ((eK.inv ≫ φ ≫ eL.hom).f () ()) = 1)
    (hψ : e ((eK.inv ≫ ψ ≫ eL.hom).f () ()) = 1) : Homotopic φ ψ :=
  (LocalHomReduction.ofHEquivs eK eL).compare_one (singleSimpleLocalHom n e) hφ hψ

/-- Concrete example: evaluation at 1 identifies endomorphisms of a free rank-one module
with the coefficient ring. This example has no foam-lattice or geometric hypothesis. -/
def freeRankOneHom : (ModuleCat.of k k ⟶ ModuleCat.of k k) ≃ₗ[k] k :=
  ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf k k k)

/-- A fully constructed local certificate on the one-term free rank-one module. -/
def freeRankOneSimple : SimpleLocalHom (k := k)
    (single (ModuleCat.of k k) 0) (single (ModuleCat.of k k) 0) :=
  singleSimpleLocalHom 0 freeRankOneHom

/-- The example's base Hom has dimension exactly one over a field. -/
theorem freeRankOne_finrank (F : Type*) [Field F] :
    Module.finrank F (ModuleCat.of F F ⟶ ModuleCat.of F F) = 1 :=
  (freeRankOneHom (k := F)).finrank_eq.trans (Module.finrank_self F)

end ExoticS4.Gl2.Tangle.Cx
