module

public import ExoticS4.Lib.Annular.RadialBoundary

/-!
# The two pushforward tests on the flag comparison cone

X 4692–4708 computes the untwisted comparison by the two components of
the birth and the line-twisted comparison by the mate of the flag quotient.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Pretriangulated

namespace ExoticS4.Annular

variable {k : Type*} [Field k]
  {P R : Type*} [Category* P] [Category* R] [Preadditive P] [Preadditive R] [Linear k P]
  {i : P ⥤ R} {j : R ⥤ P} [j.PreservesZeroMorphisms]

/-- The two possible shifts of the closed winding arc, the negative-degree
vanishing and scalar endomorphisms determine the *map* induced by the marked
quotient (X 4696–4702). -/
theorem isIso_closed_quotient (adj : i ⊣ j) {V shifted : P} {L : R}
    (quotient : i.obj V ⟶ L) (nonzero : quotient ≠ 0)
    (shifts : Nonempty (j.obj L ≅ V) ∨ Nonempty (j.obj L ≅ shifted))
    (negative : Subsingleton (V ⟶ shifted))
    (scalar : ∀ f : V ⟶ V, ∃ r : k, f = r • 𝟙 V) :
    IsIso (adj.homEquiv _ _ quotient) := by
  let f := adj.homEquiv _ _ quotient
  have hf : f ≠ 0 := fun h => nonzero ((adj.homEquiv _ _).injective
    (h.trans (by simp [Adjunction.homEquiv_unit])))
  rcases shifts with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · obtain ⟨r, hr⟩ := scalar (f ≫ e.hom)
    have hne : r ≠ 0 := fun h => hf ((cancel_mono e.hom).mp (by simpa [h] using hr))
    have : IsIso (f ≫ e.hom) := by
      rw [hr]
      exact ⟨r⁻¹ • 𝟙 V, by simp [Linear.comp_smul, smul_smul, hne],
        by simp [Linear.comp_smul, smul_smul, hne]⟩
    exact IsIso.of_isIso_comp_right f e.hom
  · exact (hf ((cancel_mono e.hom).mp (by simpa using negative.elim (f ≫ e.hom) 0))).elim

section Tests

variable {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
  [HasZeroObject A] [HasZeroObject B] [HasShift A ℤ] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor A n).Additive] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated A] [Pretriangulated B]
  (T : Triangle A) (hT : T ∈ distTriang A)

include hT

/-- The untwisted test of (7.3). Evaluate the two projections of the *same* first
arrow of the pushed triangle as the identity and zero after delooping the birth
(X 4692–4695, 4703–4705). -/
def radialPushforwardCone (push : A ⥤ B) [push.CommShift ℤ] [push.IsTriangulated]
    (shifted : B) (split : push.obj T.obj₂ ≅ push.obj T.obj₁ ⊞ shifted)
    (first : push.map T.mor₁ ≫ split.hom ≫ biprod.fst = 𝟙 _)
    (second : push.map T.mor₁ ≫ split.hom ≫ biprod.snd = 0) :
    push.obj T.obj₃ ≅ shifted :=
  Triangle.π₃.mapIso (isoTriangleOfIso₁₂ (push.mapTriangle.obj T) _ (push.map_distinguished T hT)
    (binaryBiproductTriangle_distinguished _ shifted) (Iso.refl _) split
      (biprod.hom_ext _ _ (by simpa [Category.assoc] using first)
        (by simpa [Category.assoc] using second)))

omit [Preadditive P] in
/-- The line-twisted test of (7.3). An identification of the tested arrow with the
realized quotient mate identifies the pushforward of its cone with zero
(X 4705–4708). -/
theorem radialTwistedCone (twisted : A ⥤ B) [twisted.CommShift ℤ] [twisted.IsTriangulated]
    (realize : P ⥤ B) {V W : P} (mate : V ⟶ W) [IsIso mate]
    (compare : Arrow.mk (twisted.map T.mor₁) ≅ Arrow.mk (realize.map mate)) :
    IsZero (twisted.obj T.obj₃) :=
  (twisted.mapTriangle.obj T).isZero₃_of_isIso₁ (twisted.map_distinguished T hT)
    ((Arrow.isIso_iff_isIso_of_isIso compare.hom).mpr (inferInstanceAs (IsIso (realize.map mate))))

end Tests
end ExoticS4.Annular
