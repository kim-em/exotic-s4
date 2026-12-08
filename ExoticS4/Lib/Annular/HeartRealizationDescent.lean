module

public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
public import Mathlib.CategoryTheory.Localization.Triangulated
public import Mathlib.CategoryTheory.Triangulated.Generators

/-!
# Descent tests for finite heart realization

X 4316–4329. With a comparison of the specified cofiber triangles, the
totalization of a short exact sequence vanishes. If such complexes generate
the bounded acyclics, the triangulated realization descends. The localization
also carries the braiding of a supplied braided finite realization.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.HeartRealization

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open CategoryTheory.Functor CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Localization
open scoped ZeroObject

section Triangulated

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject E] [HasShift E ℤ] [Preadditive E]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]

/-- For heart objects, negative Hom vanishing removes the ambiguity in
evaluating the cofiber comparison. If the specified map agrees on the second
arrow, it is the canonical isomorphism of cofibers (X 4323–4327). -/
theorem cofiberComparison_isIso {X Y Z Z' : E} {f : X ⟶ Y} {g : Y ⟶ Z} {g' : Y ⟶ Z'}
    {h : Z ⟶ X⟦(1 : ℤ)⟧} {h' : Z' ⟶ X⟦(1 : ℤ)⟧}
    (source : Triangle.mk f g h ∈ distTriang E) (target : Triangle.mk f g' h' ∈ distTriang E)
    (v : Z ⟶ Z') (comm : g ≫ v = g') (negative : ∀ a : X⟦(1 : ℤ)⟧ ⟶ Z', a = 0) :
    IsIso v := by
  let e := isoTriangleOfIso₁₂ _ _ source target (Iso.refl X) (Iso.refl Y) (by simp)
  let w : Z ⟶ Z' := e.hom.hom₃
  have he : g ≫ w = g' := by
    have hc := e.hom.comm₂
    change g ≫ w = e.hom.hom₂ ≫ g' at hc
    exact hc.trans ((congrArg (· ≫ g') (isoTriangleOfIso₁₂_hom_hom₂ _ _ _ _ _ _ _)).trans
      (Category.id_comp g'))
  have hz : g ≫ (v - w) = 0 := by
    rw [Preadditive.comp_sub, comm, he, sub_self]
  obtain ⟨a, ha⟩ := Triangle.yoneda_exact₃ _ source (v - w) hz
  have hv : v = w := sub_eq_zero.mp (ha.trans
    ((congrArg (h ≫ ·) (negative a)).trans comp_zero))
  rw [hv]
  exact Functor.map_isIso (Triangle.π₃ (C := E)) e.hom

/-- Compare the cone triangle of the first map with the realized short exact
sequence. A specified triangle map whose first two components are invertible
has invertible third component, so its cone (the totalization) vanishes
(X 4321–4327). -/
theorem totalization_isZero {T U : Triangle E} (e : T ⟶ U)
    (hT : T ∈ distTriang E) (hU : U ∈ distTriang E)
    (h₁ : IsIso e.hom₁) (h₂ : IsIso e.hom₂)
    {K : E} {f : U.obj₃ ⟶ K} {g : K ⟶ T.obj₃⟦1⟧}
    (hV : Triangle.mk e.hom₃ f g ∈ distTriang E) : IsZero K :=
  ((Triangle.mk e.hom₃ f g).isZero₃_iff_isIso₁ hV).2 (isIso₃_of_isIso₁₂ e hT hU h₁ h₂)

/-- Killing the short exact totalizations kills the thick subcategory they generate. This
includes all shifts, finite extension towers and retracts (X 4321–4323). -/
theorem isZero_of_triangEnvelope (G : C ⥤ E) [G.CommShift ℤ] [G.IsTriangulated]
    (tests : ObjectProperty C) (kill : ∀ K, tests K → IsZero (G.obj K))
    {K : C} (generated : tests.triangEnvelope K) : IsZero (G.obj K) := by
  let Z : ObjectProperty C := fun U => IsZero (G.obj U)
  let : Z.IsClosedUnderIsomorphisms := ⟨fun e h => h.of_iso (G.mapIso e).symm⟩
  let : Z.IsStableUnderRetracts := ⟨fun r h =>
    let s := r.map G
    (IsZero.iff_id_eq_zero _).2 (s.retract.symm.trans
      ((congrArg (· ≫ s.r) (h.eq_of_tgt s.i 0)).trans zero_comp))⟩
  let : Z.IsTriangulated :=
    { exists_zero := ⟨0, isZero_zero C, G.map_isZero (isZero_zero C)⟩
      isStableUnderShiftBy := fun n => ⟨fun U h =>
        ((shiftFunctor E n).map_isZero h).of_iso ((G.commShiftIso n).app U)⟩
      toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk'
        (fun T hT h₁ h₃ => Triangle.isZero₂_of_isZero₁₃ _ (G.map_distinguished T hT) h₁ h₃) }
  exact (tests.triangEnvelope_le_iff (Q := Z)).2 kill K generated

variable (P : ObjectProperty C) (G : C ⥤ E) [G.CommShift ℤ] [G.IsTriangulated]

/-- Killing bounded acyclics inverts all arrows with bounded acyclic cone
(X 4320–4324). -/
theorem inverts_acyclic_cones (kill : ∀ K, P K → IsZero (G.obj K)) :
    P.trW.IsInvertedBy G := by
  rintro A B f ⟨K, g, h, triangle, hK⟩
  exact (Triangle.isZero₃_iff_isIso₁ _ (G.map_distinguished (Triangle.mk f g h) triangle)).1
    (kill K hK)

variable (L : C ⥤ D) [L.IsLocalization P.trW]
  (kill : ∀ K, P K → IsZero (G.obj K))

/-- The functor on the supplied bounded Verdier localization (X 4320–4324). -/
def descend : D ⥤ E :=
  Localization.lift G (inverts_acyclic_cones P G kill) L

/-- Precomposing with the bounded localization recovers the original
realization (X 4320–4324). -/
def descendIso : L ⋙ descend P G L kill ≅ G :=
  Localization.fac G (inverts_acyclic_cones P G kill) L

instance : Lifting L P.trW G (descend P G L kill) := ⟨descendIso P G L kill⟩

/-- The descended realization is still triangulated for the Verdier shift
and triangles (X 4318–4324). -/
theorem descend_triangulated [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [L.CommShift ℤ]
    [L.IsTriangulated] [L.mapArrow.EssSurj] :
    let := Functor.commShiftOfLocalization L P.trW ℤ G (descend P G L kill)
    (descend P G L kill).IsTriangulated := by
  let := Functor.commShiftOfLocalization L P.trW ℤ G (descend P G L kill)
  exact Functor.isTriangulated_of_precomp_iso (Lifting.iso L P.trW G (descend P G L kill))

end Triangulated

section Braided

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]
  (L : C ⥤ D) [L.Braided] (F : D ⥤ E) [F.Monoidal]

private theorem braided_on_image {x y : C}
    (h : μ (L ⋙ F) x y ≫ (L ⋙ F).map (β_ x y).hom =
      (β_ ((L ⋙ F).obj x) ((L ⋙ F).obj y)).hom ≫ μ (L ⋙ F) y x) :
    μ F (L.obj x) (L.obj y) ≫ F.map (β_ (L.obj x) (L.obj y)).hom =
      (β_ (F.obj (L.obj x)) (F.obj (L.obj y))).hom ≫ μ F (L.obj y) (L.obj x) := by
  apply (cancel_mono (F.map (μ L y x))).1
  have hL : μ L x y ≫ L.map (β_ x y).hom =
      (β_ (L.obj x) (L.obj y)).hom ≫ μ L y x := by
    apply Functor.Braided.braided
  simp only [Functor.comp_obj, Functor.comp_map, Functor.LaxMonoidal.comp_μ,
    Category.assoc, ← Functor.map_comp, hL] at h
  simpa only [Category.assoc, ← Functor.map_comp] using h

/-- Strong braided compatibility can be checked after a braided localization.
Naturality extends the equation from the original objects to every object
of the localization (X 4328–4329). -/
@[instance_reducible]
def braidedOfPrecomp [L.EssSurj]
    (h : ∀ x y : C, μ (L ⋙ F) x y ≫ (L ⋙ F).map (β_ x y).hom =
      (β_ ((L ⋙ F).obj x) ((L ⋙ F).obj y)).hom ≫ μ (L ⋙ F) y x) : F.Braided where
  braided x y := by
    let i := L.objObjPreimageIso x
    let j := L.objObjPreimageIso y
    apply (cancel_epi (F.map i.hom ⊗ₘ F.map j.hom)).1
    rw [μ_natural_assoc, ← Functor.map_comp, braiding_naturality, Functor.map_comp,
      ← Category.assoc, braided_on_image L F (h _ _), Category.assoc, braiding_naturality_assoc,
      μ_natural]

variable (W : MorphismProperty C) [W.ContainsIdentities] [L.IsLocalization W]
  (G : C ⥤ E) [G.Braided] [Lifting L W G F]

/-- The monoidal structure obtained by lifting the geometric tensor
comparison also preserves the braiding (X 4328–4329). -/
@[instance_reducible]
def braidedOfLocalization :
    letI := Localization.Monoidal.functorMonoidalOfComp L W F G
    F.Braided := by
  letI := Localization.Monoidal.functorMonoidalOfComp L W F G
  letI := Localization.essSurj L W
  let e := Lifting.iso L W G F
  haveI : NatTrans.IsMonoidal e.hom := Localization.Monoidal.lifting_isMonoidal L W F G
  haveI : NatTrans.IsMonoidal e.symm.hom := inferInstanceAs (NatTrans.IsMonoidal e.inv)
  let b := Functor.LaxBraided.ofNatIso e.symm
  exact braidedOfPrecomp L F b.braided

end Braided

end ExoticS4.Annular.HeartRealization
