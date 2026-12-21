import ExoticS4.Paper.DetectionAssemblyWiring

/-!
# Meridional comparison after scalar extension

The comparison for X Claim 4.0 uses the scalar extension of the specified
rational arc theory of F Theorem 1.1.
-/

namespace ExoticS4.AnnularAssemblyInputs

open Gl2.Tangle Strict
open scoped TensorProduct

variable (G₀ : DerivedGluingTheory ℚ)
  (A : AnnularAssemblyInputs (G₀.baseChange ℂ))

local notation "Gℂ" => (DerivedGluingTheory.baseChange G₀ ℂ)

/-- The meridional comparison used in detection acts on the full Hochschild complex
of the scalar-extended disk, by the gluing map of the specified excision
(X 1752–1765, 3982–3993; F 263–266). -/
theorem glue_ofBaseChange {P Q : List Bool} (i : SignedCutIndex P Q) :
    (A.toAnnularComparison.glue P Q i.pairs i.length_eq i.winding_eq :
      GComplex.Hom (i.chains (G₀.gl2.baseChange ℂ))
        (A.toAnnularTheory.Ann.Hom (A.toAnnularTheory.core P) (A.toAnnularTheory.core Q))) =
      A.excision.glue i :=
  rfl

/-- The empty-core test for realization comes from the zero-foot cut of this
same scalar-extended disk. Its scalar cycle maps to the annular identity on
chains (X 4342–4343, 4923–4924). -/
theorem zeroFootScalar_ofBaseChange :
    ∃ u : GComplex.Hom (GComplex.unit ℂ) (emptyCut.chains (G₀.gl2.baseChange ℂ)),
      u.QuasiIso ∧
      (A.toAnnularComparison.glue [] [] 0 emptyCut.length_eq emptyCut.winding_eq).f
        (u.f (1 : ℂ)) = A.toAnnularTheory.Ann.id (A.toAnnularTheory.core []) := by
  obtain ⟨u, hu, _, hunit⟩ := A.excision.zeroFootScalar
  exact ⟨u, hu, (congrArg (fun f => f.f (u.f (1 : ℂ)))
    (glue_ofBaseChange G₀ A emptyCut)).trans hunit⟩

/-- On a rounded filling, the length-zero meridional closure uses the ordinary
multilinear extension of the rational ball evaluation (X 273–280, 1758–1765;
F 199–210, 1294–1302). -/
theorem closeBall_ofBaseChange {P Q : List Bool} (i : SignedCutIndex P Q)
    (a : Matching i.pairs)
    (B : BallFilling (Gℂ).lasagna.algebra.H (G₀.marking.evaluator.round a a)) :
    MarkedMeridionalCut.closeBall Gℂ A.toAnnularComparison i.length_eq i.winding_eq a (Skein.mk B) =
      (A.toAnnularComparison.closure P Q i.pairs i.length_eq i.winding_eq ((Gℂ).gl2.web a)).mapH
        (((Gℂ).marking.evaluator.bend a a).symm
          ((Gℂ).marking.label _ (G₀.lasagna.algebra.baseChangeEv ℂ B))) := by
  let glue := A.toAnnularComparison.glue P Q i.pairs i.length_eq i.winding_eq
  let insert := Trace.insertZeroHom (Bimodule.diagonal ((Gℂ).gl2.disk i.pairs)) ((Gℂ).gl2.web a)
  let unbend := ((Gℂ).marking.evaluator.bend a a).symm ∘ (Gℂ).marking.label _
  exact (congrArg (fun v => glue.mapH (insert.mapH (unbend v))) (Skein.ballEquiv_mk B)).trans
    (GComplex.Hom.mapH_comp glue insert _).symm

/-- A rational filling with labels extended by `1 ⊗ v` contributes the extension
of its rational evaluation, with the bend and the excision on the same disk.
The coefficient extension is the one used by `RationalFillingComparison.ofBaseChange`
(X 273–280, 1758–1765; F 199–210). -/
theorem closeBall_ofBaseChange_mapLabels {P Q : List Bool} (i : SignedCutIndex P Q)
    (a : Matching i.pairs)
    (B : BallFilling G₀.lasagna.algebra.H (G₀.marking.evaluator.round a a)) :
    MarkedMeridionalCut.closeBall Gℂ A.toAnnularComparison i.length_eq i.winding_eq a
        (Skein.mk (B.mapLabels fun _ v => (1 : ℂ) ⊗ₜ[ℚ] v)) =
      (A.toAnnularComparison.closure P Q i.pairs i.length_eq i.winding_eq ((Gℂ).gl2.web a)).mapH
        (((Gℂ).marking.evaluator.bend a a).symm
          ((Gℂ).marking.label _ ((1 : ℂ) ⊗ₜ[ℚ] G₀.lasagna.algebra.ev B))) := by
  refine (closeBall_ofBaseChange G₀ A i a (B.mapLabels fun _ v => (1 : ℂ) ⊗ₜ[ℚ] v)).trans ?_
  exact congrArg
    (fun v => (A.toAnnularComparison.closure P Q i.pairs i.length_eq i.winding_eq
      ((Gℂ).gl2.web a)).mapH
        (((Gℂ).marking.evaluator.bend a a).symm ((Gℂ).marking.label _ v)))
    (G₀.lasagna.algebra.baseChangeEv_one_tmul (L := ℂ) B)

end ExoticS4.AnnularAssemblyInputs
