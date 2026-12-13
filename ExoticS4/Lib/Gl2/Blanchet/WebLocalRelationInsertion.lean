module

public import ExoticS4.Lib.Gl2.Blanchet.WholeWebSymmetry
public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryClosureEvaluation
public import ExoticS4.Lib.Gl2.Blanchet.PartialSewingBoundaryCompatibility

/-!
# Inserting evaluation relations along closed common webs

Actual partial sewing defines a linear map on the original free prefoam
modules and preserves both evaluation radicals. The complementary test
is constructed independently of the varied filling
(BHPW l.597–627, 728–774). Proper marked intervals are separate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Blanchet.PartialComposition

variable {W V U : BicoloredWeb} (P : WebPrefoam V) (G : WebPrefoam U)
  (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible P G ι κ)

/-- Insert an arbitrary compatible filling into the same exterior.
The entire remaining ordered boundary is retained
(BHPW Figure 1, l.478–487, 597–627). -/
def insertedPrefoam (F : P.CompatiblePrefoam) :
    (webPrefoam P G ι κ h).CompatiblePrefoam :=
  ⟨webPrefoam F.val G ι κ (h.of_blueCornersCompatible_left F.property),
    webPrefoam_blueCornersCompatible_left h
      (h.of_blueCornersCompatible_left F.property) F.property⟩

variable (R : Type*) [CommRing R]

/-- Actual partial sewing, extended linearly on the free prefoam
module before taking any quotient (BHPW l.597–627, 728–774). -/
def insertLinear :
    P.WebCombinations R →ₗ[Coeff R] (webPrefoam P G ι κ h).WebCombinations R :=
  Finsupp.lift _ _ _ fun F => Finsupp.single (insertedPrefoam P G ι κ h F) 1

/-- Sewing on a generator gives precisely the actual sewn prefoam
(BHPW l.597–627, 728–774). -/
@[simp] theorem insertLinear_single (F : P.CompatiblePrefoam) (a : Coeff R) :
    insertLinear P G ι κ h R (Finsupp.single F a) =
      Finsupp.single (insertedPrefoam P G ι κ h F) a := by
  simp [insertLinear, Finsupp.lift_apply, Finsupp.smul_single]

/-- Closing after insertion is closing the input against its actual
complement, on the entire original free module. The complement does
not depend on the varied filling (BHPW l.597–627, 728–774). -/
theorem insertLinear_pairing
    (H : (webPrefoam P G ι κ h).CompatiblePrefoam) :
    (((webPrefoam P G ι κ h).webClosurePairing R).flip (Finsupp.single H 1)).comp
        (insertLinear P G ι κ h R) =
      ComplementaryPrefoam.functional P G ι κ h H.val H.property R := by
  refine Finsupp.lhom_ext' fun F => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, insertLinear_single,
    LinearMap.flip_apply, WebPrefoam.webClosurePairing_single,
    ComplementaryPrefoam.functional_single, one_mul]
  exact ComplementaryPrefoam.eval_eq F.val G ι κ
    (h.of_blueCornersCompatible_left F.property) H.val
    (fun v s => ((insertedPrefoam P G ι κ h F).property v s).symm.trans
      (H.property v s)) R

/-- Partial sewing along a closed common web preserves the evaluation
radical in its varied argument (BHPW l.597–627, 728–774). -/
theorem insertLinear_mem_webRadical (x : P.WebCombinations R) (hx : x ∈ P.webRadical R) :
    insertLinear P G ι κ h R x ∈ (webPrefoam P G ι κ h).webRadical R := by
  apply (Submodule.Quotient.mk_eq_zero _).mp
  refine ((webPrefoam P G ι κ h).webStateSpace_mk_eq_zero_iff R _).mpr fun H => ?_
  exact (LinearMap.congr_fun (insertLinear_pairing P G ι κ h R H) x).trans
    (ComplementaryPrefoam.functional_eq_zero P G ι κ h H.val H.property R x hx)

/-- The same inserted relation vanishes in both evaluation arguments,
using the proved symmetry of actual closure (BHPW l.728–774). -/
theorem insertLinear_mem_radicals (x : P.WebCombinations R)
    (hx : x ∈ P.webRadical R) :
    insertLinear P G ι κ h R x ∈
      (webPrefoam P G ι κ h).webRadical R ⊓ (webPrefoam P G ι κ h).webClosingRadical R := by
  simpa only [WebPrefoam.webClosingRadical_eq_webRadical, inf_idem] using
    insertLinear_mem_webRadical P G ι κ h R x hx

/-- Actual partial sewing descends to universal states along closed
common-web seams (BHPW l.597–627, 728–774). -/
def insertState :
    P.WebStateSpace R →ₗ[Coeff R] (webPrefoam P G ι κ h).WebStateSpace R :=
  (P.webRadical R).mapQ ((webPrefoam P G ι κ h).webRadical R)
    (insertLinear P G ι κ h R) (insertLinear_mem_webRadical P G ι κ h R)

/-- The descended insertion uses the original sewn combinations
(BHPW l.597–627, 728–774). -/
@[simp] theorem insertState_mk (x : P.WebCombinations R) :
    insertState P G ι κ h R (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (insertLinear P G ι κ h R x) := rfl

end ExoticS4.Gl2.Blanchet.PartialComposition
