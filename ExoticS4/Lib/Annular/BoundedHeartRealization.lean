module

public import ExoticS4.Lib.Annular.HeartRealizationDescent
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Localization

/-!
# Descent on the bounded derived category of the heart

X 4320–4327 uses bounded complexes of the abelian heart. Tau Ceti's
localization realizes their bounded derived category and identifies the
degree-zero stalks.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.HeartRealization

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

variable {H E : Type*} [Category* H] [Abelian H] [HasDerivedCategory H]
  [Category* E] [HasZeroObject E] [HasShift E ℤ] [Preadditive E]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]


local notation "Acyclic" => TauCeti.HomotopyCategory.Bounded.subcategoryAcyclic H

local notation "Q" => TauCeti.DerivedCategory.Bounded.Qh H

variable (G : TauCeti.HomotopyCategory.Bounded H ⥤ E) [G.CommShift ℤ] [G.IsTriangulated]

/-- Realization on the actual bounded derived category of the abelian heart,
assuming the finite realization kills its bounded acyclics (X 4320–4324). -/
def boundedDescend (kill : ∀ K, Acyclic K → IsZero (G.obj K)) : DerivedCategory.Bounded H ⥤ E :=
  descend Acyclic G Q kill

/-- The comparison with the original realization on the bounded homotopy
category (X 4319–4324). -/
def boundedDescendIso (kill : ∀ K, Acyclic K → IsZero (G.obj K)) : Q ⋙ boundedDescend G kill ≅ G :=
  descendIso Acyclic G Q kill

instance (kill : ∀ K, Acyclic K → IsZero (G.obj K)) : (boundedDescend G kill).CommShift ℤ :=
  Functor.commShiftOfLocalization Q (Acyclic).trW ℤ G (descend Acyclic G Q kill)

instance (kill : ∀ K, Acyclic K → IsZero (G.obj K)) : (boundedDescend G kill).IsTriangulated :=
  descend_triangulated Acyclic G Q kill

/-- The descended realization sends a derived heart object placed in one
degree to the original realization on its stalk in that same degree
(X 4323–4327). -/
def boundedDescendSingleIso (kill : ∀ K, Acyclic K → IsZero (G.obj K)) (n : ℤ) :
    TauCeti.DerivedCategory.Bounded.singleFunctor H n ⋙ boundedDescend G kill ≅
      TauCeti.HomotopyCategory.Bounded.singleFunctor H n ⋙ G :=
  Functor.isoWhiskerRight (TauCeti.DerivedCategory.Bounded.singleFunctorCompQhIso H n).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (boundedDescendIso G kill)

section Braided

variable [MonoidalCategory (TauCeti.HomotopyCategory.Bounded H)]
  [BraidedCategory (TauCeti.HomotopyCategory.Bounded H)]
  [MonoidalCategory (DerivedCategory.Bounded H)] [BraidedCategory (DerivedCategory.Bounded H)]
  [MonoidalCategory E] [BraidedCategory E]
  [Functor.Braided (TauCeti.DerivedCategory.Bounded.Qh H)] [Functor.Braided G]

/-- A braided finite realization induces a braided functor on the bounded
derived category when its localization is braided (X 4328–4329). -/
@[instance_reducible]
def boundedDescendBraided (kill : ∀ K, Acyclic K → IsZero (G.obj K)) :
    letI : (boundedDescend G kill).Monoidal :=
      Localization.Monoidal.functorMonoidalOfComp Q (Acyclic).trW
        (descend Acyclic G Q kill) G
    (boundedDescend G kill).Braided :=
  braidedOfLocalization Q (descend Acyclic G Q kill) (Acyclic).trW G

/-- The comparison with the original finite realization intertwines the
unit and tensorator of the descended functor (X 4328–4329). -/
theorem boundedDescendIso_monoidal (kill : ∀ K, Acyclic K → IsZero (G.obj K)) :
    letI : (boundedDescend G kill).Monoidal :=
      Localization.Monoidal.functorMonoidalOfComp Q (Acyclic).trW
        (descend Acyclic G Q kill) G
    (boundedDescendIso G kill).hom.IsMonoidal :=
  Localization.Monoidal.lifting_isMonoidal Q (Acyclic).trW (descend Acyclic G Q kill) G

end Braided

end ExoticS4.Annular.HeartRealization
