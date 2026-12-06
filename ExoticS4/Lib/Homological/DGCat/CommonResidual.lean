module

public import ExoticS4.Lib.Homological.DGCat.CommonDiagonal
public import ExoticS4.Lib.Homological.Kunneth
public import ExoticS4.Lib.Strict.DGBicat

/-! # A disjoint residual factor in the common sewing

When a residual disk is kept as a separate tensor factor, both paths of (13.1)
act by the identity on its category. The common target comparison then works
on all residual Homs, including between different residual objects
(F l.245–247, l.254–266, X l.7997–8001).
-/

public section

namespace ExoticS4.DGCat.DGFunctor

open Strict

variable {k : Type} [Field k] {C D E : DGCat k}

private theorem tensorResidual_comp (T : DGCat k) (F : DGFunctor C D) (Q : DGFunctor D E) :
    (F.tensor (id T)).comp (Q.tensor (id T)) = (F.comp Q).tensor (id T) :=
  Eq.mpr (DGFunctor.mk.injEq _ _ _ _ _ _ _ _)
    ⟨rfl, heq_of_eq (funext fun _ => funext fun _ =>
      GComplex.Hom.ext (TensorProduct.ext' fun _ _ => rfl))⟩

/-- If the collar paths agree in a common target, a separate residual disk
factor needs no further quasi-isomorphism assumption on its Homs.
The new graph maps are the tensor products of the collar maps and the identity
on the residual Hom, with both source actions and the full target action. -/
noncomputable def CommonSewing.ofPostcompEq_tensorResidual {F G : DGFunctor C D}
    (T : DGCat k) (Q : DGFunctor D E) (hQ : Q.IsQuasiFullyFaithful)
    (h : F.comp Q = G.comp Q) :
    CommonSewing (F.tensor (id T)) (G.tensor (id T)) :=
  CommonSewing.ofPostcompEq (Q.tensor (id T))
    (fun a b => GComplex.Hom.tensorMap_quasiIso (hQ a.1 b.1)
      ((GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id))
    ((tensorResidual_comp T F Q).trans
      ((congrArg (fun H => H.tensor (id T)) h).trans (tensorResidual_comp T G Q).symm))

end ExoticS4.DGCat.DGFunctor
