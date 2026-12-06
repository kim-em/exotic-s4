module

public import ExoticS4.Lib.Strict.LowerWidthQuotient
public import Mathlib.CategoryTheory.Idempotents.Karoubi

/-! # Morphisms between generators in a completed Verdier quotient

F 3151–3177 and X 2223–2228 use the same quotient construction with two
different families of objects. At the localization step, a fraction with a
geometric denominator can be computed by refining a Verdier roof.
-/

@[expose] public noncomputable section

namespace ExoticS4.Strict.LowerWidth

open CategoryTheory Limits Pretriangulated Idempotents
open scoped ZeroObject

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Split the idempotents after killing the thick closure of the specified
objects (F 3151–3153, X 2223–2228). -/
abbrev completedQuotient (P : ObjectProperty C) := Karoubi (thick P).trW.Localization

/-- The marked map to the completed quotient (F 3151–3153, X 2223–2228). -/
abbrev toCompletedQuotient (P : ObjectProperty C) : C ⥤ completedQuotient P :=
  (thick P).trW.Q ⋙ toKaroubi _

variable {B : C} (D : Submonoid (End B))

/-- Maps from an object to the fixed target are individually killed by a
target denominator (F 3161–3174). The denominator may depend on the map. -/
def targetTorsion : ObjectProperty C :=
  fun Z => ∀ x : Z ⟶ B, ∃ d : D, x ≫ d.val.asHom = 0

instance : (targetTorsion D).IsStableUnderRetracts where
  of_retract r h x :=
    let ⟨d, hd⟩ := h (r.r ≫ x)
    ⟨d, by simpa using congrArg (r.i ≫ ·) hd⟩

/-- Vanishing after target fractions in every shift (F 3161–3174). -/
def shiftedTargetTorsion : ObjectProperty C :=
  fun Z => ∀ n : ℤ, targetTorsion D (Z⟦n⟧)

instance : (shiftedTargetTorsion D).IsStableUnderRetracts where
  of_retract r h n := (targetTorsion D).prop_of_retract (r.map (shiftFunctor C n)) (h n)

instance : (shiftedTargetTorsion D).IsStableUnderShift ℤ where
  isStableUnderShiftBy m := ⟨fun Z h n =>
    (targetTorsion D).prop_of_iso ((shiftFunctorAdd C m n).app Z) (h (m + n))⟩

private theorem targetTorsion_middle (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : targetTorsion D T.obj₁) (h₃ : targetTorsion D T.obj₃) :
    targetTorsion D T.obj₂ := fun x =>
  let ⟨s, hs⟩ := h₁ (T.mor₁ ≫ x)
  let ⟨y, hy⟩ := T.yoneda_exact₂ hT (x ≫ s.val.asHom) (by simpa using hs)
  let ⟨t, ht⟩ := h₃ y
  ⟨t * s, by simpa [Category.assoc, ht] using congrArg (· ≫ t.val.asHom) hy⟩

instance : (shiftedTargetTorsion D).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, fun n _ =>
    ⟨1, ((shiftFunctor C n).map_isZero (isZero_zero C)).eq_of_src _ _⟩⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ n =>
    targetTorsion_middle D _ (T.shift_distinguished hT n) (h₁ n) (h₃ n)

variable [IsTriangulated C] (P : ObjectProperty C)

private theorem refineDenominator (h : P ≤ shiftedTargetTorsion D)
    {Z : C} (s : B ⟶ Z) (hs : (thick P).trW s) :
    ∃ (d : D) (t : Z ⟶ B), d.val.asHom = s ≫ t :=
  let ⟨U, i, p, hT, hU⟩ := ((thick P).trW_iff' s).mp hs
  have h₀ := (thick_le_iff P (shiftedTargetTorsion D)).2 h U hU 0
  have hU' := (targetTorsion D).prop_of_iso ((shiftFunctorZero C ℤ).app U) h₀
  let ⟨d, hd⟩ := hU' i
  let ⟨t, ht⟩ := (Triangle.mk i s p).yoneda_exact₂ hT d.val.asHom hd
  ⟨d, t, ht⟩

/-- Clear a morphism between original objects of the completed quotient by
an ordinary target denominator. It suffices to test the shifted generating
cones before taking the thick closure (F 3155–3177). -/
theorem completedQuotient_clear (h : P ≤ shiftedTargetTorsion D) {A : C}
    (f : (toCompletedQuotient P).obj A ⟶ (toCompletedQuotient P).obj B) :
    ∃ (d : D) (x : A ⟶ B), f ≫ (toCompletedQuotient P).map d.val.asHom =
      (toCompletedQuotient P).map x :=
  let L := (thick P).trW.Q
  let J := toKaroubi (thick P).trW.Localization
  let ⟨z, hz⟩ := Localization.exists_leftFraction L (thick P).trW (J.preimage f)
  let ⟨d, t, ht⟩ := refineDenominator D P h z.s z.hs
  have eqn : J.preimage f ≫ L.map d.val.asHom = L.map (z.f ≫ t) := by
    simp only [hz, ht, Functor.map_comp, ← Category.assoc,
      MorphismProperty.LeftFraction.map_comp_map_s]
  ⟨d, z.f ≫ t, show f ≫ J.map (L.map d.val.asHom) = J.map (L.map (z.f ≫ t)) from
    by simpa only [J.map_comp, J.map_preimage] using congrArg J.map eqn⟩

/-- Two ordinary numerators have the same image precisely when an ordinary
target denominator equalizes them. For the forward direction the Verdier
roof can again be refined at the original target (F 3155–3177). -/
theorem completedQuotient_map_eq_iff (h : P ≤ shiftedTargetTorsion D)
    (hinv : ∀ d : D, (thick P).trW d.val.asHom) {A : C} (x y : A ⟶ B) :
    (toCompletedQuotient P).map x = (toCompletedQuotient P).map y ↔
      ∃ d : D, x ≫ d.val.asHom = y ≫ d.val.asHom :=
  let L := (thick P).trW.Q
  let J := toKaroubi (thick P).trW.Localization
  ⟨fun eqn =>
    let ⟨Z, s, hs, he⟩ := (MorphismProperty.map_eq_iff_postcomp L (thick P).trW x y).mp
      (J.map_injective eqn)
    let ⟨d, t, ht⟩ := refineDenominator D P h s hs
    ⟨d, by simpa [ht] using congrArg (· ≫ t) he⟩,
   fun ⟨d, hd⟩ =>
    haveI := Localization.inverts L (thick P).trW _ (hinv d)
    congrArg J.map ((cancel_mono (L.map d.val.asHom)).mp (by
      simpa only [L.map_comp] using congrArg L.map hd))⟩

end ExoticS4.Strict.LowerWidth
