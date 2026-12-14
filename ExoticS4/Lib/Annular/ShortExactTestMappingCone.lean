module

public import ExoticS4.Lib.Annular.BoundedAcyclicGeneration
public import ExoticS4.Lib.Annular.HeartRealizationDescent
public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.MappingCone
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

/-!
# The mapping cone of the comparison for a short exact sequence

The three-term complexes used in bounded realization (X, lines 4321–4328 and
4673–4717) are, after shifting, mapping cones of the canonical maps from the
cones of the first arrows to the third objects.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HomologicalComplex CochainComplex.mappingCone

namespace ExoticS4.Annular.HeartRealization

universe v u

variable {H : Type u} [Category.{v} H] [Abelian H]

/-- The differentials of the three-term test, viewed as maps of complexes concentrated
in degree zero (X, lines 4321–4328). -/
abbrev shortExactTestStalks (K : CochainComplex H ℤ) :=
  (ShortComplex.mk (K.d 0 1) (K.d 1 2) (K.d_comp_d 0 1 2)).map
    (HomologicalComplex.single H (.up ℤ) 0)

private def negIdIso (A : H) : A ≅ A where
  hom := -𝟙 A
  inv := -𝟙 A
  hom_inv_id := by simp
  inv_hom_id := by simp

private def coneInlIso {A B : CochainComplex H ℤ} (f : A ⟶ B) (i : ℤ)
    (hB : IsZero (B.X i)) : A.X (i + 1) ≅ (CochainComplex.mappingCone f).X i where
  hom := (inl f).v (i + 1) i (by omega)
  inv := (fst f).val.v i (i + 1) rfl
  hom_inv_id := inl_v_fst_v f (i + 1) i rfl
  inv_hom_id := by
    simpa only [hB.eq_of_tgt ((snd f).v i i (add_zero i)) 0, zero_comp, add_zero] using
      id_X f i (i + 1) rfl

private def coneInrIso {A B : CochainComplex H ℤ} (f : A ⟶ B) (i : ℤ)
    (hA : IsZero (A.X (i + 1))) : B.X i ≅ (CochainComplex.mappingCone f).X i where
  hom := (inr f).f i
  inv := (snd f).v i i (add_zero i)
  hom_inv_id := inr_f_snd_v f i
  inv_hom_id := by
    simpa only [hA.eq_of_tgt ((fst f).val.v i (i + 1) rfl) 0, zero_comp, zero_add] using
      id_X f i (i + 1) rfl

private theorem stalk_isZero (A : H) (i : ℤ) (hi : i ≠ 0) :
    IsZero (((CochainComplex.singleFunctor H 0).obj A).X i) := isZero_single_obj_X _ _ _ _ hi

private theorem doubleCone_isZero (K : CochainComplex H ℤ) (i : ℤ)
    (h₁ : i ≠ -2) (h₂ : i ≠ -1) (h₃ : i ≠ 0) :
    IsZero ((CochainComplex.mappingCone (descShortComplex (shortExactTestStalks K))).X i) := by
  refine (isZero_X_iff _ _).2 ⟨(isZero_X_iff _ _).2 ⟨?_, ?_⟩, ?_⟩
  · exact stalk_isZero (K.X 0) _ (by omega)
  · exact stalk_isZero (K.X 1) _ (by omega)
  · exact stalk_isZero (K.X 2) _ h₃

private theorem shiftedTest_isZero (K : CochainComplex H ℤ)
    [K.IsStrictlyGE 0] [K.IsStrictlyLE 2] (i : ℤ)
    (h₁ : i ≠ -2) (h₂ : i ≠ -1) (h₃ : i ≠ 0) : IsZero ((K⟦(2 : ℤ)⟧).X i) := by
  change IsZero (K.X (i + 2))
  by_cases h : i + 2 < 0
  · exact K.isZero_of_isStrictlyGE 0 _ h
  · exact K.isZero_of_isStrictlyLE 2 _ (by omega)

private def doubleConeXIso (K : CochainComplex H ℤ) [K.IsStrictlyGE 0]
    [K.IsStrictlyLE 2] (i : ℤ) : (K⟦(2 : ℤ)⟧).X i ≅
      (CochainComplex.mappingCone (descShortComplex (shortExactTestStalks K))).X i := by
  by_cases h₁ : i = -2
  · subst i
    exact (negIdIso (K.X 0)) ≪≫ (singleObjXSelf (.up ℤ) 0 (K.X 0)).symm ≪≫
      coneInlIso (shortExactTestStalks K).f (-1) (stalk_isZero (K.X 1) (-1) (by decide)) ≪≫
      coneInlIso (descShortComplex (shortExactTestStalks K)) (-2)
        (stalk_isZero (K.X 2) (-2) (by decide))
  by_cases h₂ : i = -1
  · subst i
    exact (singleObjXSelf (.up ℤ) 0 (K.X 1)).symm ≪≫
      coneInrIso (shortExactTestStalks K).f 0 (stalk_isZero (K.X 0) 1 (by decide)) ≪≫
      coneInlIso (descShortComplex (shortExactTestStalks K)) (-1)
        (stalk_isZero (K.X 2) (-1) (by decide))
  by_cases h₃ : i = 0
  · subst i
    exact (singleObjXSelf (.up ℤ) 0 (K.X 2)).symm ≪≫
      coneInrIso (descShortComplex (shortExactTestStalks K)) 0
        ((isZero_X_iff _ _).2 ⟨stalk_isZero (K.X 0) 2 (by decide),
          stalk_isZero (K.X 1) 1 (by decide)⟩)
  exact (shiftedTest_isZero K i h₁ h₂ h₃).iso (doubleCone_isZero K i h₁ h₂ h₃)

/-- The shifted three-term test is isomorphic as a cochain complex to the cone of
`Cone(f[0]) ⟶ C[0]`. The component in degree −2 has sign −1 and the other two
have sign +1 (X, lines 4321–4328). -/
def shortExactTestMappingConeIso (K : CochainComplex H ℤ) [K.IsStrictlyGE 0] [K.IsStrictlyLE 2] :
    K⟦(2 : ℤ)⟧ ≅ CochainComplex.mappingCone (descShortComplex (shortExactTestStalks K)) := by
  refine Hom.isoOfComponents (doubleConeXIso K) ?_
  intro i j hij
  change i + 1 = j at hij
  subst j
  by_cases h₁ : i = -2
  · subst i
    let S := shortExactTestStalks K
    let v := descShortComplex S
    let e₀ := singleObjXSelf (.up ℤ) 0 (K.X 0)
    let e₁ := singleObjXSelf (.up ℤ) 0 (K.X 1)
    rw [CochainComplex.shiftFunctor_obj_d', show Int.negOnePow 2 = 1 by rfl, one_smul]
    change ((-𝟙 (K.X 0)) ≫ e₀.inv ≫ (inl S.f).v 0 (-1) (by decide) ≫
        (inl v).v (-1) (-2) (by decide)) ≫ (CochainComplex.mappingCone v).d (-2) (-1) =
      K.d 0 1 ≫ e₁.inv ≫ (inr S.f).f 0 ≫ (inl v).v 0 (-1) (by decide)
    simp only [Category.assoc]
    rw [inl_v_d v (-1) (-2) 0 (by decide) (by decide)]
    rw [Preadditive.comp_sub, inl_v_descShortComplex_f_assoc, zero_comp, zero_sub,
      Preadditive.comp_neg, Preadditive.comp_neg, Preadditive.neg_comp, neg_neg, Category.id_comp,
      inl_v_d_assoc S.f 0 (-1) 1 (by decide) (by decide)]
    rw [show S.f.f 0 = e₀.hom ≫ K.d 0 1 ≫ e₁.inv from single_map_f_self _ _ _,
      show S.X₁.d 0 1 = 0 from single_obj_d _ _ _ _ _]
    simp
  by_cases h₂ : i = -1
  · subst i
    let S := shortExactTestStalks K
    let v := descShortComplex S
    let e₁ := singleObjXSelf (.up ℤ) 0 (K.X 1)
    let e₂ := singleObjXSelf (.up ℤ) 0 (K.X 2)
    rw [CochainComplex.shiftFunctor_obj_d', show Int.negOnePow 2 = 1 by rfl, one_smul]
    change (e₁.inv ≫ (inr S.f).f 0 ≫ (inl v).v 0 (-1) (by decide)) ≫
        (CochainComplex.mappingCone v).d (-1) 0 = K.d 1 2 ≫ e₂.inv ≫ (inr v).f 0
    simp only [Category.assoc]
    rw [inl_v_d v 0 (-1) 1 (by decide) (by decide), Preadditive.comp_sub,
      inr_f_descShortComplex_f_assoc, inr_f_d_assoc]
    rw [show S.g.f 0 = e₁.hom ≫ K.d 1 2 ≫ e₂.inv from single_map_f_self _ _ _,
      show S.X₂.d 0 1 = 0 from single_obj_d _ _ _ _ _]
    simp
  by_cases h₃ : i = 0
  · subst i
    exact (doubleCone_isZero K 1 (by decide) (by decide) (by decide)).eq_of_tgt _ _
  exact (shiftedTest_isZero K i h₁ h₂ h₃).eq_of_src _ _

open TauCeti.HomotopyCategory.Bounded

/-- The functor placing objects in degree zero as bounded complexes (X, lines 4321–4328). -/
abbrev boundedStalkFunctor (H : Type u) [Category.{v} H] [Abelian H] :
    H ⥤ CochainComplex.Bounded H :=
  (CochainComplex.bounded H).lift (HomologicalComplex.single H (.up ℤ) 0)
    (CochainComplex.bounded_single 0)

private def boundedStalkQuotientIso : boundedStalkFunctor H ⋙ quotient H ≅ singleFunctor H 0 := by
  let F := boundedStalkFunctor H
  let I := CochainComplex.Bounded.ι H
  let Q := _root_.HomotopyCategory.quotient H (.up ℤ)
  let e : F ⋙ I ≅ CochainComplex.singleFunctor H 0 := Iso.refl _
  exact ((fullyFaithfulι H).whiskeringRight H).preimageIso
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F (quotientCompιIso H) ≪≫
      (Functor.associator F I Q).symm ≪≫ Functor.isoWhiskerRight e Q ≪≫
      (_root_.HomotopyCategory.singleFunctorPostcompQuotientIso H 0).symm ≪≫
      (singleFunctorCompιIso H 0).symm)

/-- The canonical comparison from the cone of the first stalk map to the third stalk,
induced by the zero composite in `S` (X, lines 4321–4328). -/
abbrev boundedStalkComparison (S : ShortComplex H) :
    CochainComplex.Bounded.mappingCone (S.map (boundedStalkFunctor H)).f ⟶
      (S.map (boundedStalkFunctor H)).X₃ :=
  ObjectProperty.homMk (descShortComplex (S.map (HomologicalComplex.single H (.up ℤ) 0)))

/-- In the bounded homotopy category, the short exact test from the generation theorem,
shifted by two, is the cone of the stalk comparison (X, lines 4321–4328 and 4673–4717). -/
def shortExactTestBoundedMappingConeIso (K : CochainComplex H ℤ) (hK : CochainComplex.bounded H K)
    [K.IsStrictlyGE 0] [K.IsStrictlyLE 2] :
    (mk K hK)⟦(2 : ℤ)⟧ ≅ (quotient H).obj (CochainComplex.Bounded.mappingCone
      (boundedStalkComparison (ShortComplex.mk (K.d 0 1) (K.d 1 2) (K.d_comp_d 0 1 2)))) := by
  let B : CochainComplex.Bounded H := ⟨K, hK⟩
  have hB : mk K hK = (quotient H).obj B :=
    ObjectProperty.FullSubcategory.ext (quotient_obj_obj H B).symm
  let S := ShortComplex.mk (K.d 0 1) (K.d 1 2) (K.d_comp_d 0 1 2)
  let e : B⟦(2 : ℤ)⟧ ≅ CochainComplex.Bounded.mappingCone (boundedStalkComparison S) :=
    (CochainComplex.Bounded.fullyFaithfulι H).preimageIso
    ((((CochainComplex.Bounded.ι H).commShiftIso (2 : ℤ)).app B) ≪≫
      shortExactTestMappingConeIso K)
  exact (shiftFunctor _ (2 : ℤ)).mapIso (eqToIso hB) ≪≫
    (((quotient H).commShiftIso (2 : ℤ)).app B).symm ≪≫ (quotient H).mapIso e

section Realization

variable {E : Type*} [Category* E] [HasZeroObject E] [HasShift E ℤ] [Preadditive E]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
  (G : TauCeti.HomotopyCategory.Bounded H ⥤ E) [G.CommShift ℤ] [G.IsTriangulated]

private theorem isZero_obj_boundedStalkComparisonCone (S : ShortComplex H)
    {δ : (S.map (boundedStalkFunctor H ⋙ quotient H ⋙ G)).X₃ ⟶
      (S.map (boundedStalkFunctor H ⋙ quotient H ⋙ G)).X₁⟦(1 : ℤ)⟧}
    (heart : let R := S.map (boundedStalkFunctor H ⋙ quotient H ⋙ G)
      Triangle.mk R.f R.g δ ∈ distTriang E)
    (negative : let R := S.map (boundedStalkFunctor H ⋙ quotient H ⋙ G)
      ∀ a : R.X₁⟦(1 : ℤ)⟧ ⟶ R.X₃, a = 0) :
    IsZero ((quotient H ⋙ G).obj (CochainComplex.Bounded.mappingCone
      (boundedStalkComparison S))) := by
  let Q := quotient H ⋙ G
  let B := S.map (boundedStalkFunctor H)
  let T := Q.mapTriangle.obj (CochainComplex.Bounded.mappingConeTriangle B.f)
  let W := Q.mapTriangle.obj
    (CochainComplex.Bounded.mappingConeTriangle (boundedStalkComparison S))
  have mapConeDistinguished {A C : CochainComplex.Bounded H} (f : A ⟶ C) :
      Q.mapTriangle.obj (CochainComplex.Bounded.mappingConeTriangle f) ∈ distTriang E :=
    isomorphic_distinguished _
      (G.map_distinguished _ (quotient_mapTriangle_mappingConeTriangle_mem_distTriang f)) _
      ((Functor.mapTriangleCompIso (quotient H) G).app _)
  have hT : T ∈ distTriang E := mapConeDistinguished B.f
  have hW : W ∈ distTriang E := mapConeDistinguished (boundedStalkComparison S)
  have comm : T.mor₂ ≫ W.mor₁ = Q.map B.g := by
    change Q.map (ObjectProperty.homMk (inr B.f.hom)) ≫ Q.map (boundedStalkComparison S) = _
    rw [← Q.map_comp]
    congr 1
    apply (CochainComplex.Bounded.ι H).map_injective
    exact inr_descShortComplex (S.map (HomologicalComplex.single H (.up ℤ) 0))
  change Triangle.mk T.mor₁ (Q.map B.g) δ ∈ distTriang E at heart
  have : IsIso W.mor₁ := cofiberComparison_isIso hT heart W.mor₁ comm negative
  -- Transport this cone triangle to a cone triangle of the identity on the first cone.
  let V := Triangle.mk (𝟙 T.obj₃) (W.mor₁ ≫ W.mor₂) W.mor₃
  let e : V ≅ W := Triangle.isoMk _ _ (Iso.refl _) (asIso W.mor₁) (Iso.refl _)
    (by simp [V]) (by simp [V]) (by simp [V])
  have hV : V ∈ distTriang E := isomorphic_distinguished _ hW _ e
  exact totalization_isZero (𝟙 T) hT hT (by change IsIso (𝟙 T.obj₁); infer_instance)
    (by change IsIso (𝟙 T.obj₂); infer_instance) hV

/-- Given a triangulated realization `G`, it kills the three-term test when its two stalk maps
are the first two arrows of a distinguished triangle and the indicated negative Hom
vanishes (X, lines 4321–4328). -/
private theorem isZero_obj_shortExactTest (K : CochainComplex H ℤ) (hK : CochainComplex.bounded H K)
    [K.IsStrictlyGE 0] [K.IsStrictlyLE 2]
    (image : let S := ShortComplex.mk (K.d 0 1) (K.d 1 2) (K.d_comp_d 0 1 2)
      let R := S.map (boundedStalkFunctor H ⋙ quotient H ⋙ G)
      (∃ δ : R.X₃ ⟶ R.X₁⟦(1 : ℤ)⟧, Triangle.mk R.f R.g δ ∈ distTriang E) ∧
        (∀ a : R.X₁⟦(1 : ℤ)⟧ ⟶ R.X₃, a = 0)) : IsZero (G.obj (mk K hK)) := by
  obtain ⟨⟨δ, heart⟩, negative⟩ := image
  have hz := isZero_obj_boundedStalkComparisonCone G _ (δ := δ) heart negative
  have hShift := (G.mapIso (shortExactTestBoundedMappingConeIso K hK)).isZero_iff.2 hz
  exact IsZero.of_full_of_faithful_of_isZero (shiftFunctor E (2 : ℤ)) _
    (((G.commShiftIso (2 : ℤ)).app (mk K hK)).isZero_iff.1 hShift)

/-- Given a triangulated functor `G` whose image of each short exact sequence under
`singleFunctor H 0 ⋙ G` extends to a distinguished triangle with vanishing negative Hom
`Hom(R.X₁[1], R.X₃) = 0`, `G` kills the short exact test complexes from the generation
theorem (X, lines 4321–4328 and 4673–4717). -/
theorem isZero_obj_of_shortExactComplexes
    (image : ∀ S : ShortComplex H, S.ShortExact →
      let R := S.map (singleFunctor H 0 ⋙ G)
      (∃ δ : R.X₃ ⟶ R.X₁⟦(1 : ℤ)⟧, Triangle.mk R.f R.g δ ∈ distTriang E) ∧
        (∀ a : R.X₁⟦(1 : ℤ)⟧ ⟶ R.X₃, a = 0))
    {X : TauCeti.HomotopyCategory.Bounded H} (hX : shortExactComplexes H X) : IsZero (G.obj X) := by
  obtain ⟨K, hK, hGE, hLE, hExact, ⟨e⟩⟩ := hX
  let S := ShortComplex.mk (K.d 0 1) (K.d 1 2) (K.d_comp_d 0 1 2)
  obtain ⟨⟨δ, heart⟩, negative⟩ := image S hExact
  let F := boundedStalkFunctor H ⋙ quotient H ⋙ G
  let eF : F ≅ singleFunctor H 0 ⋙ G :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight boundedStalkQuotientIso G
  let e₁ := eF.app S.X₁
  let e₂ := eF.app S.X₂
  let e₃ := eF.app S.X₃
  let R := S.map F
  let δ' : R.X₃ ⟶ R.X₁⟦(1 : ℤ)⟧ := e₃.hom ≫ δ ≫ e₁.inv⟦(1 : ℤ)⟧'
  have he : Triangle.mk R.f R.g δ' ≅
      Triangle.mk (S.map (singleFunctor H 0 ⋙ G)).f (S.map (singleFunctor H 0 ⋙ G)).g δ :=
    Triangle.isoMk _ _ e₁ e₂ e₃ (eF.hom.naturality S.f) (eF.hom.naturality S.g) (by
      simp [δ', ← Functor.map_comp])
  have heart' : Triangle.mk R.f R.g δ' ∈ distTriang E :=
    isomorphic_distinguished _ heart _ he
  have negative' (a : R.X₁⟦(1 : ℤ)⟧ ⟶ R.X₃) : a = 0 := by
    apply (cancel_mono e₃.hom).1
    apply (cancel_epi (e₁.inv⟦(1 : ℤ)⟧')).1
    simpa using negative (e₁.inv⟦(1 : ℤ)⟧' ≫ a ≫ e₃.hom)
  exact (G.mapIso e).isZero_iff.1 (isZero_obj_shortExactTest G K hK ⟨⟨δ', heart'⟩, negative'⟩)

/-- Given a triangulated functor `G` whose image of each short exact sequence under
`singleFunctor H 0 ⋙ G` extends to a distinguished triangle with vanishing negative Hom
`Hom(R.X₁[1], R.X₃) = 0`, `G` vanishes on all bounded acyclic complexes
(X, lines 4321–4328 and 4673–4717). -/
theorem isZero_obj_of_boundedAcyclic
    (image : ∀ S : ShortComplex H, S.ShortExact →
      let R := S.map (singleFunctor H 0 ⋙ G)
      (∃ δ : R.X₃ ⟶ R.X₁⟦(1 : ℤ)⟧, Triangle.mk R.f R.g δ ∈ distTriang E) ∧
        (∀ a : R.X₁⟦(1 : ℤ)⟧ ⟶ R.X₃, a = 0))
    {X : TauCeti.HomotopyCategory.Bounded H} (hX : subcategoryAcyclic H X) : IsZero (G.obj X) :=
  isZero_of_triangEnvelope G (shortExactComplexes H)
    (fun _ ↦ isZero_obj_of_shortExactComplexes G image)
    (subcategoryAcyclic_le_triangEnvelope_shortExactComplexes H X hX)

end Realization

end ExoticS4.Annular.HeartRealization
