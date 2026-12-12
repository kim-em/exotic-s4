module

public import ExoticS4.Paper.AnnularComparisonAssembly
public import ExoticS4.Paper.PlanarHom.GradedTransfer
public import ExoticS4.Lib.Annular.CocenterPower
public import ExoticS4.Lib.Annular.RadialInvariants

/-!
# Balanced signed cuts and the adjoint multiplicity test

Transport the parent-flip estimate along the reduced foam cut and the specified
signed gluing. The remaining geometric identifications compare the signed disk
Hochschild complex with the foam matching complex and the placed object with
the rational coefficient of the unit triangle (X 4442–4467, 4721–4745).
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace ExoticS4.SignedPowerExcision

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Gl2.Pigments R} (hT : Transcendental k pig.teeVal)
  {T : Gl2DiskTheory k} {B : AnnularCoreGeometry k} {irrep : ℕ × ℤ → ModuleCat k}
  {op : SignedCutOperations T} {cut : Annular.GeometricLabelCut B.core B.pure irrep}
  (E : SignedPowerExcision op cut) {P Q : List Bool} (i : SignedCutIndex P Q)
  (r : Matching i.pairs)

open Gl2.Annular

include E hT

/-- Identify the degree-two cohomology on the signed annular powers with its
positive arc presentation, via the unreduced matching foam complex. -/
def weightTwoEquiv
    (foamEq : (Hochschild.Unreduced.complex (foamMatchingDisk (k := k) pig r)).QuasiIsomorphic
      (i.chains T)) :
    (complex hT r).Hdeg 0 2 ≃ₗ[k] (B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2 := by
  apply Classical.choice
  obtain ⟨Z, f, g, hf, hg⟩ := foamEq
  have pos := (normalizedInsert hT r).quasiIso_of_bijective
    (Hochschild.Unreduced.normalizationEquiv (matchingDisk hT r)).symm.bijective
  exact ⟨(pos.hdegEquiv 0 2) ≪≫ₗ ((foamCutMap_quasiIso hT r).hdegEquiv 0 2).symm ≪≫ₗ
    (hf.hdegEquiv 0 2).symm ≪≫ₗ (hg.hdegEquiv 0 2) ≪≫ₗ ((E.glue_quasiIso i).hdegEquiv 0 2)⟩

/-- The signed cut has finite-dimensional weight-two cohomology and satisfies
the outer-mark upper bound once the disk Hochschild complex is identified with
the foam matching complex (X 4454–4464). -/
theorem weightTwo_bound
    (foamEq : (Hochschild.Unreduced.complex (foamMatchingDisk (k := k) pig r)).QuasiIsomorphic
      (i.chains T)) :
    Module.Finite k ((B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2) ∧
      Module.finrank k ((B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2) ≤
        halfCount (2 * i.pairs) 2 := by
  let e := E.weightTwoEquiv hT i r foamEq
  have := finite_weightTwo hT r
  exact ⟨Module.Finite.equiv e, e.finrank_eq.symm.le.trans (finrank_weightTwo_le hT r)⟩

/-- Apply the signed-cut estimate to every rational test of the detected
inclusion. The two representations and their identification with the placed
powers retain the determinant correction (X 4459–4467, 4721–4745). -/
theorem adjoint_of_balanced_tests
    {Adj M : ComoduleCat.{0, 0, 0} k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)}
    (ι : Adj ⟶ M) [Mono ι]
    (power : ℕ → ComoduleCat k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k))
    (separates : (ObjectProperty.ofObj power).IsSeparating) (feet : ℕ → List Bool)
    (idx : ∀ e, SignedCutIndex (feet e) []) (arity : ∀ e, (idx e).pairs = e)
    (ref : ∀ e, Matching (idx e).pairs)
    (foamEq : ∀ e, (Hochschild.Unreduced.complex
      (foamMatchingDisk (k := k) pig (ref e))).QuasiIsomorphic ((idx e).chains T))
    (homIso : ∀ e, (power e ⟶ M) ≃ₗ[k] (B.Ann.Hom (B.core (feet e)) (B.core [])).Hdeg 0 2)
    (tensorRule : ∀ e, halfCount (2 * e) 2 ≤ Module.finrank k (power e ⟶ Adj)) : IsIso ι := by
  apply ExoticS4.Annular.isIso_of_power_multiplicity_bound ι power separates
  · intro e
    have := (E.weightTwo_bound hT (idx e) (ref e) (foamEq e)).1
    exact Module.Finite.equiv (homIso e).symm
  · intro e
    have h := (E.weightTwo_bound hT (idx e) (ref e) (foamEq e)).2
    rw [arity e] at h
    exact (homIso e).finrank_eq.le.trans (h.trans (tensorRule e))

end ExoticS4.SignedPowerExcision
