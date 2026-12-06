module

public import ExoticS4.Paper.Handles.ThreeCuffTests
public import ExoticS4.Paper.Handles.RadialCuffSplitting

/-! # The tested cellular cone on the radial weight-one coefficient -/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped TensorProduct

namespace ExoticS4.Annular.RadialBoundary

variable {k : Type} [Field k] [Invertible (2 : k)] {C : DGCat k} {one : C.Obj}
  {D : DefectRealization C one} (B : RadialBoundary D)

/-- On the localized pants chart the oriented cellular cone of the two constant
projective cuffs starts in degree one on every tested radial weight-one
coefficient (X 4721–4742, 5591–5614, 5638–5644). -/
theorem threeCuff_tested_cohGE (a b : SpecialLinearGroup (Fin 2) k)
    (h : IsUnit ((Characters.SL2.tr a ^ 2 + Characters.SL2.tr b ^ 2 +
      Characters.SL2.tr (a * b) ^ 2 - 4) ^ 2 -
      Characters.SL2.tr a ^ 2 * Characters.SL2.tr b ^ 2 * Characters.SL2.tr (a * b) ^ 2))
    (T : Type) [AddCommGroup T] [Module k T] :
    (Handles.ThreeCuff.complex ((B.constantCuffTransport a).lTensor T)
      ((B.constantCuffTransport b).lTensor T)).CohGE 1 := by
  obtain ⟨r, hr⟩ := B.constantCuff_split_tested a b h T
  apply (Handles.ThreeCuff.cohGE_iff _ _).mpr
  intro z ha hb
  have eqn := hr z
  rw [ha, hb, sub_self] at eqn
  exact eqn.symm.trans (map_zero r)

end ExoticS4.Annular.RadialBoundary
