module

public import ExoticS4.Lib.Homological.DGCat.RelativeBarLayers
public import ExoticS4.Lib.Strict.BarUnitTriangle

/-!
# Evaluation of pasted product caps

A dg evaluation of the transverse category induces a map from a pasted product
cap to the pullback of the evaluated diagonal. A geometric use supplies the
marked evaluation functor and identifies the evaluated Hom with the tensor of
the two boundary values, dualizing the contravariant one (X l.3613–3620).
-/

@[expose] public section

namespace ExoticS4.DGCat.DGFunctor

open Strict TensorProduct

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- Contract the common diagonal of two product pieces and evaluate their
remaining two boundary arguments (X l.3613–3618). This is balanced over
the full product-collar category and is natural in both outer arguments. -/
noncomputable def productCapPaste (F : DGFunctor C D) :
    Bimodule.Hom ((Bimodule.diagonal C).tensor (Bimodule.diagonal C))
      ((Bimodule.ofFunctor F).restrictTarget F) :=
  F.relativeDiagonalMap.comp (Bimodule.leftUnitHom (Bimodule.diagonal C))

/-- Contracting from the other bank gives the same strict comparison on
all bar lengths (X l.3615–3619). -/
theorem productCapPaste_fromRight (F : DGFunctor C D) :
    F.productCapPaste =
      F.relativeDiagonalMap.comp (Bimodule.rightUnitHom (Bimodule.diagonal C)) := by
  exact congrArg F.relativeDiagonalMap.comp (Bimodule.diagonal_leftUnitHom_eq_rightUnitHom C)

/-- Evaluation of a marked length-zero word is composition of the evaluated
arrows at the shared boundary (X l.3613–3619). -/
theorem productCapPaste_pair (F : DGFunctor C D) (a b c : C.Obj)
    (f : (C.Hom a b).V) (g : (C.Hom b c).V) :
    (F.productCapPaste.app a c).f ((barPair (C.coyoneda c) (C.yoneda a) b).f (g ⊗ₜ[k] f)) =
      (D.comp (F.obj a) (F.obj b) (F.obj c)).f ((F.map b c).f g ⊗ₜ[k] (F.map a b).f f) := by
  rw [barPair_tmul]
  exact (congrArg (F.map a c).f ((yonedaAugV_incl (C.coyoneda c) a 0 _).trans
    (yonedaAug0_gen (C.coyoneda c) a b g f))).trans (F.map_comp a b c f g)

/-- Evaluating after two diagonal contractions is compatible with reassociation of
three product caps, including their outside actions (X l.3616–3619). -/
theorem productCapPaste_assoc (F : DGFunctor C D) :
    let I := Bimodule.diagonal C
    let μ := Bimodule.leftUnitHom I
    F.productCapPaste.comp ((Bimodule.Hom.id I).tensor μ) =
      (F.productCapPaste.comp (μ.tensor (Bimodule.Hom.id I))).comp
        (Bimodule.associatorInvHom I I I) := by
  simp only [productCapPaste, Bimodule.Hom.comp_assoc, Bimodule.leftUnitHom_natural]
  rw [Bimodule.leftUnitHom_tensor (Bimodule.diagonal C) (Bimodule.diagonal C)]

end ExoticS4.DGCat.DGFunctor
