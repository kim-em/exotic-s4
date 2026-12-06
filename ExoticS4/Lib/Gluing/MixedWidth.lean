module

public import ExoticS4.Lib.Gluing.SweepWidth

/-!
# Stacking perfect mixed halves at a lower-width face

F l.2920–2923. It suffices to compare the geometric stacks of blue generators.
The two mixed halves may have independent projectors, shifts, and cone presentations.
-/

@[expose] public noncomputable section

namespace ExoticS4.SweepPerfectPage

open CategoryTheory Limits Pretriangulated Strict.LowerWidth

variable {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation}
  {cut : Cut X} {T : ThomModel} {F : FaceTheory k o cut T}
  (P : SweepPerfectPage (F := F)) (G : SweepFaceGeometry F)
  {A B : Type*} [Category* A] [HasZeroObject A] [HasShift A ℤ] [Preadditive A]
  [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
  [Category* B] [HasZeroObject B] [HasShift B ℤ] [Preadditive B]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  (stack : A ⥤ B ⥤ P.Cat)
  [∀ x, (stack.obj x).CommShift ℤ] [∀ x, (stack.obj x).IsTriangulated]
  [∀ y, (stack.flip.obj y).CommShift ℤ] [∀ y, (stack.flip.obj y).IsTriangulated]
  (below : ObjectProperty A) (above : ObjectProperty B)
  (p : G.geometry.AdaptedPresentation) (t : Fin G.geometry.numCuts) (i : Fin G.geometry.numColors)

/-- Two independent perfect envelopes at a common middle configuration.
The hypothesis on blue generators concerns actual lifted factorizations in #543,
including the spectator bounds (F l.2491–2496, 2920–2923). -/
theorem mixed_stack_mem_lower
    (blue : ∀ x, below x → ∀ y, above y →
      P.generators G p t i ((stack.obj x).obj y))
    {x : A} {y : B} (hx : thick below x) (hy : thick above y) :
    thick (P.generators G p t i) ((stack.obj x).obj y) := by
  apply map_thick (stack.flip.obj y) below (P.generators G p t i) _ x hx
  intro a ha
  exact map_thick (stack.obj a) above (P.generators G p t i)
    (fun b hb => le_thick _ _ (blue a ha b hb)) y hy

/-- If the third object of a passage triangle is identified with the stack of the
two mixed halves, the passage is inverted in the geometric Verdier quotient.
Only the cone object is compared with a red resolution (F l.2389–2392, 2920–2923). -/
theorem passage_of_mixed_cone
    (blue : ∀ x, below x → ∀ y, above y →
      P.generators G p t i ((stack.obj x).obj y))
    {x : A} {y : B} (hx : thick below x) (hy : thick above y)
    {K : Triangle P.Cat} (hK : K ∈ distTriang P.Cat) (e : (stack.obj x).obj y ≅ K.obj₃) :
    (thick (P.generators G p t i)).trW K.mor₁ :=
  ObjectProperty.trW.mk _ hK ((thick _).prop_of_iso e
    (P.mixed_stack_mem_lower G stack below above p t i blue hx hy))

end ExoticS4.SweepPerfectPage
