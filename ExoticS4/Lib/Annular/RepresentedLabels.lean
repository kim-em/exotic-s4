module

public import ExoticS4.Lib.Annular.EvenShift
public import ExoticS4.Lib.Annular.LabelGeneration
public import ExoticS4.Lib.Interfaces.Gl2Disk

/-!
# Representing a filtered geometric heart

The essential-image test for a shifted Yoneda module specifies the label.
Once the zero object and single-label extensions of represented objects
are represented, the same holds for every filtered object. Testing
quasi-isomorphisms on generators alone does not give this closure
(X 3931–3933, 4202–4204, 4214–4222).
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

variable {k : Type} [Field k] {C : DGCat k} {H : Type*} [Category* H] [Abelian H]
  (I : H ⥤ C.DerivedRightModules)

/-- The data required by the `representable` field of `AugmentedHeart`. -/
abbrev Representative (X : H) := Σ a : C.Obj, I.obj X ≅ C.derivedRepresentable a

/-- Extract a representative on a finite tower by realizing one label
extension at a time. The extension test sees the actual short exact sequence. -/
def representFiltered {ι : Type*} {L : ι → H}
    (zeroRep : Representative I 0)
    (extend : ∀ {X Q} (a : ι) (i : L a ⟶ X) (p : X ⟶ Q) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact → Representative I Q → Nonempty (Representative I X))
    {X : H} (h : LabelFiltration L X) : Representative I X :=
  Classical.choice (show Nonempty (Representative I X) from by
    induction h with
    | zero hz => exact ⟨zeroRep.1, I.mapIso hz.isoZero ≪≫ zeroRep.2⟩
    | step a i p w he _ ih => exact ih.elim (extend a i p w he))

/-- Independent coordinates of an irreducible representation and its grading
character. Winding is determined by the first two coordinates (X 3863–3878). -/
structure ShiftedPureLabel where
  /-- Dominant highest weight for the restriction to SL₂. -/
  highestWeight : ℕ
  /-- Exponent of the determinant character in the unshifted label. -/
  determinantTwist : ℤ
  /-- Character of the grading torus, measured in half quantum degrees. -/
  gradingCharacter : ℤ
  deriving DecidableEq

/-- The prescribed shifted Yoneda object before choosing a heart representative. -/
def ShiftedPureLabel.module (s : ShiftedPureLabel) (pure : ℕ × ℤ → C.Obj) :
    C.DerivedRightModules :=
  C.shiftedRepresentable (pure (s.highestWeight, s.determinantTwist)) s.gradingCharacter

variable (pure : ℕ × ℤ → C.Obj)
  (inHeart : ∀ s : ShiftedPureLabel, I.essImage (s.module pure))

/-- The geometric heart label selected by essential image of its specific shift. -/
def chosenHeartLabel (s : ShiftedPureLabel) : H := (inHeart s).choose

/-- The corresponding field `heartPureIso` for the selected label. -/
def chosenHeartLabelIso (s : ShiftedPureLabel) :
    I.obj (chosenHeartLabel I pure inHeart s) ≅ s.module pure := (inHeart s).choose_spec.some

/-- Geometric inputs for classifying the simples. The cover can be built
from cohomology of perfect towers by `filteredCovers_of_shiftedLabels`.
The Hom tests concern internally degree-preserving maps (X 4214–4220). -/
structure HeartLabelPresentation where
  membership : ∀ s : ShiftedPureLabel, I.essImage (s.module pure)
  covers : HasFilteredCovers (chosenHeartLabel I pure membership)
  nonzero : ∀ a, ¬IsZero (chosenHeartLabel I pure membership a)
  schur : ∀ a b (f : chosenHeartLabel I pure membership a ⟶ chosenHeartLabel I pure membership b),
    f ≠ 0 → IsIso f

/-- Fill the representability field for the whole abelian heart from zero
and geometric cones of single-label extensions (X 4214–4220). -/
def HeartLabelPresentation.representable (p : HeartLabelPresentation I pure)
    (zeroRep : Representative I 0)
    (extend : ∀ {X Q} (a : ShiftedPureLabel) (i : chosenHeartLabel I pure p.membership a ⟶ X)
      (q : X ⟶ Q) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact →
        Representative I Q → Nonempty (Representative I X)) (X : H) : Representative I X :=
  representFiltered I zeroRep extend (labelFiltration_of_covers p.covers p.nonzero p.schur X)

/-- The one-object scalar dg category detects all its module quasi-isomorphisms. -/
theorem scalar_generator : (DGCat.ofAlgebra (k := k) k).Generates {()} :=
  fun _ _ _ h c => h c (Subsingleton.elim (α := Unit) c ())

/-- On the raw scalar dg category a fully faithful realization of a heart
containing a nonzero object cannot represent both it and zero (X 4219). -/
theorem scalar_representability_obstruction
    (J : H ⥤ (DGCat.ofAlgebra (k := k) k).DerivedRightModules)
    (ff : J.FullyFaithful) (X : H) (hx : ¬IsZero X) :
    ¬ (Nonempty (Representative J X) ∧ Nonempty (Representative J 0)) :=
  fun ⟨⟨a, ea⟩, ⟨b, eb⟩⟩ => hx ((isZero_zero H).of_iso (ff.preimageIso
    (ea ≪≫ eqToIso (congrArg _ (Subsingleton.elim (α := Unit) a b)) ≪≫ eb.symm)))

end ExoticS4.Annular
