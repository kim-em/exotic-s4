module

public import ExoticS4.Lib.ArcGroup.Jg
public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Coefficient-algebra tests for the annular wire

The infinitesimal coefficient algebra is independent of the wire variable. The
positive test is (1+\varepsilon u E_{12}), and its reflected matrix is
(1+c\varepsilon u^2 E_{21}) (X lines 4355–4374, 4399–4405, 4755–4794).
-/

@[expose] public noncomputable section

open CategoryTheory Matrix PowerSeries

namespace ExoticS4.Annular

variable {k : Type} [Field k]

/-- The coefficient algebra of the test, with (\varepsilon^2=0). -/
abbrev wireDual (k : Type) [Field k] : CommAlgCat k := CommAlgCat.of k (DualNumber k)

/-- Reduction of the coefficient algebra. The wire variable is untouched. -/
def wireResidue (k : Type) [Field k] : wireDual k ⟶ CommAlgCat.of k k :=
  CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k)

/-- The elementary root arc (1+a u^n E_{ij}) has constant determinant one. -/
def wireRoot {A : Type} [CommRing A] {i j : Fin 2} (hij : i ≠ j) (n : ℕ) (a : A) :
    ArcGroup.constDetSubgroup A :=
  let M := Matrix.transvection i j (C a * X ^ n)
  let hM := Matrix.det_transvection_of_ne i j hij (C a * X ^ n)
  ⟨Matrix.GeneralLinearGroup.mk'' M (hM ▸ isUnit_one),
    ArcGroup.mem_constDetSubgroup.mpr ⟨1, by simp [M, hM]⟩⟩

/-- The two-port moving-wire test (1+\varepsilon u E_{12}). -/
def upperWireJet (k : Type) [Field k] : (ArcGroup.Jg k).obj (wireDual k) :=
  wireRoot (i := 0) (j := 1) (by decide) 1 (TrivSqZeroExt.inr (1 : k))

/-- The normalized based representative after reflection, (1+c\varepsilon u^2 E_{21}). -/
def lowerWireJet (k : Type) [Field k] (c : kˣ) : (ArcGroup.Jg k).obj (wireDual k) :=
  wireRoot (i := 1) (j := 0) (by decide) 2 (TrivSqZeroExt.inr (c : k))

/-- The first positive wire coefficient of the test is nonzero before coefficient reduction. -/
theorem upperWireJet_coeff (k : Type) [Field k] :
    coeff 1 ((upperWireJet k).val.val 0 1) = TrivSqZeroExt.inr (1 : k) := by
  simp [upperWireJet, wireRoot, Matrix.transvection]

/-- The upper jet is based at the identity over the residue coefficient field. -/
theorem upperWireJet_reduce (k : Type) [Field k] :
    (ArcGroup.Jg k).map (wireResidue k) (upperWireJet k) = 1 := by
  refine Subtype.ext (Units.ext ?_)
  change ((upperWireJet k).val.val.map (PowerSeries.map (wireResidue k).hom.toRingHom)) = 1
  simp [upperWireJet, wireRoot, wireResidue, Matrix.transvection, Matrix.map_add,
    Matrix.map_single, Matrix.map_one]

/-- The coefficient test forced by the moving-wire comparison (X lines 4355–4470). -/
def DetectsWireJet {P : CommAlgCat k ⥤ GrpCat} (ν : P ⟶ ArcGroup.Jg k) : Prop :=
  ∃ x : P.obj (wireDual k), P.map (wireResidue k) x = 1 ∧
    ν.app (wireDual k) x = upperWireJet k

end ExoticS4.Annular
