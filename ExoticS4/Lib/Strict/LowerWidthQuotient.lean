module

public import ExoticS4.Lib.Strict.LowerWidth
public import Mathlib.CategoryTheory.Localization.Triangulated

/-!
# Detecting a lower-width cone in the Verdier quotient

F 2925–2933 and 2954–2976 compute an inverse after passing to the quotient.
For the thick denominator used by the sweep, that computation detects
membership of the original cone. The kernel calculation uses fractions and
closure under retracts.
-/

@[expose] public noncomputable section

namespace ExoticS4.Strict.LowerWidth

open CategoryTheory Limits Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (P : ObjectProperty C) [P.IsTriangulated] [P.IsStableUnderRetracts]

/-- If the identity dies in the quotient, a zero left denominator exhibits
the suspension of the object as a retract of its cone (F 2960–2964). -/
theorem mem_of_quotient_zero (X : C) (h : IsZero (P.trW.Q.obj X)) : P X := by
  obtain ⟨Y, s, hs, eq⟩ := (MorphismProperty.map_eq_iff_postcomp P.trW.Q P.trW
    (𝟙 X) (0 : X ⟶ X)).mp (h.eq_of_src _ _)
  obtain ⟨Z, g, d, triangle, hZ⟩ := hs
  let : Epi d := Triangle.epi₃ _ triangle (show s = 0 by simpa using eq)
  let : IsSplitEpi d := isSplitEpi_of_epi d
  exact (P.prop_shift_iff_of_isStableUnderShift X (1 : ℤ)).mp
    (P.prop_of_retract ⟨section_ d, d, IsSplitEpi.id d⟩ hZ)

/-- A quotient inverse detects the original Verdier denominator, including
when that inverse is represented only by a roof (F 2925–2933, 2965–2974). -/
theorem trW_iff_quotient_isIso {X Y : C} (f : X ⟶ Y) :
    P.trW f ↔ IsIso (P.trW.Q.map f) := by
  refine ⟨Localization.inverts _ _ f, fun hf => ?_⟩
  obtain ⟨Z, g, d, hT⟩ := distinguished_cocone_triangle f
  exact ⟨Z, g, d, hT, mem_of_quotient_zero P Z
    (Triangle.isZero₃_of_isIso₁ _ (P.trW.Q.map_distinguished _ hT) hf)⟩

omit [P.IsStableUnderRetracts] in
/-- Objects in the lower-width class are zero in its quotient (F 2920–2927). -/
theorem quotient_zero_of_mem {X : C} (hX : P X) : IsZero (P.trW.Q.obj X) :=
  Triangle.isZero₃_of_isIso₁ _ (P.trW.Q.map_distinguished _ (contractible_distinguished₁ X))
    (Localization.inverts P.trW.Q _ _ (ObjectProperty.trW.mk P (contractible_distinguished₁ X) hX))

omit [P.IsStableUnderRetracts] in
/-- Replacing a composite by a term differing by a map through a smaller
mixed resolution preserves its quotient class (F 2919–2927). -/
theorem quotient_eq_of_factor {X Y Z : C} {f g : X ⟶ Y} (u : X ⟶ Z) (v : Z ⟶ Y)
    (hZ : P Z) (err : f - g = u ≫ v) : P.trW.Q.map f = P.trW.Q.map g := by
  rw [← sub_eq_zero, ← Functor.map_sub, err, Functor.map_comp,
    (quotient_zero_of_mem P hZ).eq_of_tgt (P.trW.Q.map u) 0, zero_comp]

/-- The two inverse errors may pass through different lower-width objects.
This gives a cone certificate before taking fractions (F 2925–2933, 2965–2974). -/
theorem trW_of_inverse_errors {X Y Z Z' : C} (f : X ⟶ Y) (g : Y ⟶ X)
    (u : X ⟶ Z) (v : Z ⟶ X) (u' : Y ⟶ Z') (v' : Z' ⟶ Y)
    (hZ : P Z) (hZ' : P Z') (err : f ≫ g - 𝟙 X = u ≫ v)
    (err' : g ≫ f - 𝟙 Y = u' ≫ v') : P.trW f :=
  (trW_iff_quotient_isIso P f).2
    ⟨P.trW.Q.map g,
      (P.trW.Q.map_comp f g).symm.trans ((quotient_eq_of_factor P u v hZ err).trans (P.trW.Q.map_id X)),
      (P.trW.Q.map_comp g f).symm.trans ((quotient_eq_of_factor P u' v' hZ' err').trans (P.trW.Q.map_id Y))⟩

end ExoticS4.Strict.LowerWidth
