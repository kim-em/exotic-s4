module

public import ExoticS4.Paper.PageQuotientComparison
public import ExoticS4.Paper.PageSourceFractions
public import TauCeti.CategoryTheory.Triangulated.Karoubi.Triangulated
public import TauCeti.CategoryTheory.Triangulated.MapBijective

/-! # Faithfulness, fullness, and fraction criteria for the page quotient comparison

F 3151–3179, X 1998–2024. Under `PageEndComparison`, every morphism into a
translated tuple in the completed Verdier quotient clears by a single admitted
one-color polynomial. Using `geometricQuotientComparisonFac`, this yields exact
target-side and source-side characterizations of faithfulness, fullness,
bijectivity, universal target localization, triangulated structure, dévissage
to the thick triangulated envelope, and reflection of isomorphisms for
`geometricQuotientComparison`.
-/

@[expose] public noncomputable section

namespace ExoticS4.DetectionPageSewing

open CategoryTheory Pretriangulated Limits Preadditive Idempotents Strict.LowerWidth

section KaroubiTriangulatedHelpers

variable {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]

/-- Shift-commutation natural isomorphism for the Karoubi extension
`(functorExtension₂ C₁ C₂).obj H` of a functor `H` commuting with shifts. -/
def karoubiCommShiftIso [HasShift C₁ ℤ] [HasShift C₂ ℤ]
    (H : C₁ ⥤ C₂) [H.CommShift ℤ] (a : ℤ) :
    shiftFunctor (Karoubi C₁) a ⋙ (functorExtension₂ C₁ C₂).obj H ≅
      (functorExtension₂ C₁ C₂).obj H ⋙ shiftFunctor (Karoubi C₂) a :=
  NatIso.ofComponents
    (fun P =>
      { hom :=
          { f := H.map (P.p⟦a⟧') ≫ (H.commShiftIso a).hom.app P.X
            comm := by
              change H.map (P.p⟦a⟧') ≫
                  (H.map (P.p⟦a⟧') ≫ (H.commShiftIso a).hom.app P.X) ≫
                  (H.map P.p)⟦a⟧' = H.map (P.p⟦a⟧') ≫ (H.commShiftIso a).hom.app P.X
              have hnat := ((H.commShiftIso a).hom.naturality P.p).symm
              simp only [Functor.comp_map] at hnat
              rw [Category.assoc, hnat, ← H.map_comp_assoc,
                ← CategoryTheory.Functor.map_comp, P.idem, ← H.map_comp_assoc,
                ← CategoryTheory.Functor.map_comp, P.idem] }
        inv :=
          { f := (H.map P.p)⟦a⟧' ≫ (H.commShiftIso a).inv.app P.X
            comm := by
              change (H.map P.p)⟦a⟧' ≫
                  ((H.map P.p)⟦a⟧' ≫ (H.commShiftIso a).inv.app P.X) ≫
                  H.map (P.p⟦a⟧') = (H.map P.p)⟦a⟧' ≫ (H.commShiftIso a).inv.app P.X
              have hnat := ((H.commShiftIso a).inv.naturality P.p).symm
              simp only [Functor.comp_map] at hnat
              rw [Category.assoc, hnat,
                ← CategoryTheory.Functor.map_comp_assoc (shiftFunctor C₂ a), ← H.map_comp,
                P.idem, ← CategoryTheory.Functor.map_comp_assoc (shiftFunctor C₂ a),
                ← H.map_comp, P.idem] }
        hom_inv_id := by
          apply Karoubi.hom_ext
          have hnat := ((H.commShiftIso a).hom.naturality P.p).symm
          simp only [Functor.comp_map] at hnat
          simp only [Karoubi.comp_f, Karoubi.id_f, Category.assoc]
          rw [reassoc_of% hnat, Iso.hom_inv_id_app]
          dsimp only [Functor.comp_obj]
          rw [Category.comp_id, ← H.map_comp, ← CategoryTheory.Functor.map_comp, P.idem]
          rfl
        inv_hom_id := by
          apply Karoubi.hom_ext
          have hnat := ((H.commShiftIso a).inv.naturality P.p).symm
          simp only [Functor.comp_map] at hnat
          simp only [Karoubi.comp_f, Karoubi.id_f, Category.assoc]
          rw [reassoc_of% hnat, Iso.inv_hom_id_app]
          dsimp only [Functor.comp_obj]
          rw [Category.comp_id, ← CategoryTheory.Functor.map_comp, ← H.map_comp, P.idem]
          rfl })
    (fun {P Q} f => by
      apply Karoubi.hom_ext
      have hnat := (H.commShiftIso a).hom.naturality f.f
      simp only [Functor.comp_map] at hnat
      simp only [Functor.comp_map, Karoubi.comp_f, Karoubi.shiftFunctor_map_f,
        functorExtension₂_obj_map_f]
      rw [← H.map_comp_assoc, ← CategoryTheory.Functor.map_comp, Karoubi.comp_p, hnat,
        Category.assoc, ← hnat, ← H.map_comp_assoc, ← CategoryTheory.Functor.map_comp,
        Karoubi.p_comp, hnat])

private theorem karoubiCommShiftIso_hom_app_f [HasShift C₁ ℤ] [HasShift C₂ ℤ]
    (H : C₁ ⥤ C₂) [H.CommShift ℤ] (a : ℤ) (P : Karoubi C₁) :
    ((karoubiCommShiftIso H a).hom.app P).f =
      H.map (P.p⟦a⟧') ≫ (H.commShiftIso a).hom.app P.X :=
  rfl

/-- Shift compatibility for the Karoubi extension `(functorExtension₂ C₁ C₂).obj H`. -/
@[instance_reducible]
def karoubiCommShift [HasShift C₁ ℤ] [HasShift C₂ ℤ] (H : C₁ ⥤ C₂) [H.CommShift ℤ] :
    ((functorExtension₂ C₁ C₂).obj H).CommShift ℤ where
  commShiftIso := karoubiCommShiftIso H
  commShiftIso_zero := by
    ext P
    have h0 := congrArg (fun e => e.hom.app P.X) (H.commShiftIso_zero ℤ)
    simp only [Functor.CommShift.isoZero_hom_app, Functor.comp_obj] at h0
    simp only [Functor.CommShift.isoZero_hom_app, Functor.comp_obj, Karoubi.comp_f,
      functorExtension₂_obj_map_f, Karoubi.shiftFunctorZero_hom_app_f,
      Karoubi.shiftFunctorZero_inv_app_f, karoubiCommShiftIso_hom_app_f]
    rw [h0]
    have hnat1 : P.p⟦(0 : ℤ)⟧' ≫ (shiftFunctorZero C₁ ℤ).hom.app P.X =
        (shiftFunctorZero C₁ ℤ).hom.app P.X ≫ P.p :=
      (shiftFunctorZero C₁ ℤ).hom.naturality P.p
    change H.map (P.p⟦(0 : ℤ)⟧') ≫
        (H.map ((shiftFunctorZero C₁ ℤ).hom.app P.X) ≫
          (shiftFunctorZero C₂ ℤ).inv.app (H.obj P.X)) =
      H.map (P.p⟦(0 : ℤ)⟧' ≫ (shiftFunctorZero C₁ ℤ).hom.app P.X) ≫
        H.map P.p ≫ (shiftFunctorZero C₂ ℤ).inv.app (H.obj P.X)
    rw [← Category.assoc, ← H.map_comp, ← H.map_comp_assoc, Category.assoc, ← hnat1,
      ← Category.assoc, ← CategoryTheory.Functor.map_comp, P.idem]
  commShiftIso_add a b := by
    ext P
    have hab := congrArg (fun e => e.hom.app P.X) (H.commShiftIso_add a b)
    simp only [Functor.CommShift.isoAdd_hom_app, Functor.comp_obj] at hab
    simp only [Functor.CommShift.isoAdd_hom_app, Functor.comp_obj, Karoubi.comp_f,
      functorExtension₂_obj_map_f, Karoubi.shiftFunctorAdd_hom_app_f,
      Karoubi.shiftFunctorAdd_inv_app_f, karoubiCommShiftIso_hom_app_f,
      Karoubi.shiftFunctor_map_f, Karoubi.shiftFunctor_obj_p]
    rw [hab]
    have hnat1 : H.map (P.p⟦a⟧'⟦b⟧') ≫ (H.commShiftIso b).hom.app (P.X⟦a⟧) =
        (H.commShiftIso b).hom.app (P.X⟦a⟧) ≫ H.map (P.p⟦a⟧')⟦b⟧' :=
      (H.commShiftIso b).hom.naturality (P.p⟦a⟧')
    have hnat2 : P.p⟦a + b⟧' ≫ (shiftFunctorAdd C₁ a b).hom.app P.X =
        (shiftFunctorAdd C₁ a b).hom.app P.X ≫ P.p⟦a⟧'⟦b⟧' :=
      (shiftFunctorAdd C₁ a b).hom.naturality P.p
    have hnatAb : ((H.commShiftIso a).hom.app P.X)⟦b⟧' ≫ (H.map P.p)⟦a⟧'⟦b⟧' =
        (H.map (P.p⟦a⟧'))⟦b⟧' ≫ ((H.commShiftIso a).hom.app P.X)⟦b⟧' := by
      have hnatA : (H.commShiftIso a).hom.app P.X ≫ (H.map P.p)⟦a⟧' =
          H.map (P.p⟦a⟧') ≫ (H.commShiftIso a).hom.app P.X :=
        ((H.commShiftIso a).hom.naturality P.p).symm
      rw [← CategoryTheory.Functor.map_comp, hnatA, CategoryTheory.Functor.map_comp]
    have hidem : H.map (P.p⟦a⟧'⟦b⟧') ≫ H.map (P.p⟦a⟧'⟦b⟧') = H.map (P.p⟦a⟧'⟦b⟧') := by
      rw [← H.map_comp, ← CategoryTheory.Functor.map_comp,
        ← CategoryTheory.Functor.map_comp, P.idem]
    change H.map (P.p⟦a + b⟧') ≫
        (H.map ((shiftFunctorAdd C₁ a b).hom.app P.X) ≫
          (H.commShiftIso b).hom.app (P.X⟦a⟧) ≫
          ((H.commShiftIso a).hom.app P.X)⟦b⟧' ≫
          (shiftFunctorAdd C₂ a b).inv.app (H.obj P.X)) =
      H.map (P.p⟦a + b⟧' ≫ (shiftFunctorAdd C₁ a b).hom.app P.X) ≫
        (H.map (P.p⟦a⟧'⟦b⟧') ≫ (H.commShiftIso b).hom.app (P.X⟦a⟧)) ≫
        (H.map (P.p⟦a⟧') ≫ (H.commShiftIso a).hom.app P.X)⟦b⟧' ≫
        (H.map P.p)⟦a⟧'⟦b⟧' ≫ (shiftFunctorAdd C₂ a b).inv.app (H.obj P.X)
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [reassoc_of% hnatAb, ← CategoryTheory.Functor.map_comp_assoc (shiftFunctor C₂ b),
      ← H.map_comp, ← CategoryTheory.Functor.map_comp, P.idem,
      ← reassoc_of% hnat1, reassoc_of% hidem,
      ← H.map_comp_assoc ((shiftFunctorAdd C₁ a b).hom.app P.X), ← hnat2,
      ← H.map_comp_assoc (P.p⟦a + b⟧'), ← H.map_comp_assoc,
      ← CategoryTheory.Functor.map_comp_assoc (shiftFunctor C₁ (a + b)), P.idem]

private theorem karoubiNatTransCommShift [HasShift C₁ ℤ] [HasShift C₂ ℤ]
    (H : C₁ ⥤ C₂) [H.CommShift ℤ] :
    let := karoubiCommShift H
    let E := (functorExtension₂ C₁ C₂).obj H
    let α : toKaroubi C₁ ⋙ E ≅ H ⋙ toKaroubi C₂ :=
      (functorExtension₂CompWhiskeringLeftToKaroubiIso C₁ C₂).app H
    NatTrans.CommShift α.hom ℤ := by
  let := karoubiCommShift H
  refine ⟨fun a => ?_⟩
  ext X
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.commShiftIso_comp_hom_app, Karoubi.comp_f, Karoubi.shiftFunctor_map_f,
    functorExtension₂_obj_map_f, Karoubi.toKaroubi_commShiftIso_hom_app_f]
  have h1 : (((functorExtension₂CompWhiskeringLeftToKaroubiIso C₁ C₂).app H).hom.app X).f =
      𝟙 (H.obj X) := rfl
  have h2 : (((functorExtension₂CompWhiskeringLeftToKaroubiIso C₁ C₂).app H).hom.app (X⟦a⟧)).f =
      𝟙 (H.obj (X⟦a⟧)) := rfl
  have h3 : ((Functor.commShiftIso ((functorExtension₂ C₁ C₂).obj H) a).hom.app
      ((toKaroubi C₁).obj X)).f = H.map ((𝟙 X)⟦a⟧') ≫ (H.commShiftIso a).hom.app X :=
    karoubiCommShiftIso_hom_app_f H a ((toKaroubi C₁).obj X)
  have h4 : ((toKaroubi C₂).map ((H.commShiftIso a).hom.app X)).f =
      (H.commShiftIso a).hom.app X := rfl
  rw [h1, h2, h3, h4]
  change (H.map (𝟙 (X⟦a⟧)) ≫ (H.map ((𝟙 X)⟦a⟧') ≫ (H.commShiftIso a).hom.app X)) ≫
      (𝟙 (H.obj X))⟦a⟧' = 𝟙 (H.obj (X⟦a⟧)) ≫ (H.commShiftIso a).hom.app X ≫ 𝟙 ((H.obj X)⟦a⟧)
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]

private theorem karoubiIsTriangulated
    [HasZeroObject C₁] [HasZeroObject C₂] [Preadditive C₁] [Preadditive C₂]
    [HasShift C₁ ℤ] [HasShift C₂ ℤ]
    [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [∀ n : ℤ, (shiftFunctor C₂ n).Additive]
    [Pretriangulated C₁] [Pretriangulated C₂]
    (H : C₁ ⥤ C₂) [H.CommShift ℤ] [H.IsTriangulated] :
    let := karoubiCommShift H
    ((functorExtension₂ C₁ C₂).obj H).IsTriangulated := by
  let := karoubiCommShift H
  let E := (functorExtension₂ C₁ C₂).obj H
  let α : toKaroubi C₁ ⋙ E ≅ H ⋙ toKaroubi C₂ :=
    (functorExtension₂CompWhiskeringLeftToKaroubiIso C₁ C₂).app H
  have : NatTrans.CommShift α.hom ℤ := karoubiNatTransCommShift H
  refine ⟨fun T hT => ?_⟩
  obtain ⟨D, hD, ⟨r⟩⟩ := (Karoubi.mem_distTriang_iff T).1 hT
  let isoD : E.mapTriangle.obj ((toKaroubi C₁).mapTriangle.obj D) ≅
      (toKaroubi C₂).mapTriangle.obj (H.mapTriangle.obj D) :=
    ((Functor.mapTriangleCompIso (toKaroubi C₁) E).symm.app D) ≪≫
      ((Functor.mapTriangleIso α).app D) ≪≫
      ((Functor.mapTriangleCompIso H (toKaroubi C₂)).app D)
  exact (Karoubi.mem_distTriang_iff _).2
    ⟨H.mapTriangle.obj D, H.map_distinguished D hD,
      ⟨(r.map E.mapTriangle).trans (Retract.ofIso isoD)⟩⟩

end KaroubiTriangulatedHelpers

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
  {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j}
  (C : DetectionPageSewing S loops lifts)

local notation "Tests" => SweepAlgebra.oneColorDenominators loops.atPin

/-! ### Triangulated structure of `C.geometricQuotientComparison` -/

/-- The functor induced by `C.loc.perverseFiniteFunctor` on the Verdier
localization before splitting idempotents (F 3151–3158). -/
abbrev pageQuotientLift :=
  Localization.lift C.loc.perverseFiniteFunctor C.geometric_inverts
    (thick C.denominatorCones).trW.Q

instance : C.pageQuotientLift.Additive :=
  (Localization.functor_additive_iff (thick C.denominatorCones).trW.Q
    (thick C.denominatorCones).trW C.pageQuotientLift).2
    (Functor.additive_of_iso (Localization.fac C.loc.perverseFiniteFunctor
      C.geometric_inverts (thick C.denominatorCones).trW.Q).symm)

instance : C.pageQuotientLift.CommShift ℤ :=
  Functor.commShiftOfLocalization (thick C.denominatorCones).trW.Q
    (thick C.denominatorCones).trW ℤ C.loc.perverseFiniteFunctor C.pageQuotientLift

instance : C.pageQuotientLift.IsTriangulated := by
  let W := (thick C.denominatorCones).trW
  have : W.Q.mapArrow.EssSurj := Localization.essSurj_mapArrow W.Q W
  have : NatTrans.CommShift
      (Localization.Lifting.iso W.Q W C.loc.perverseFiniteFunctor C.pageQuotientLift).hom ℤ :=
    NatTrans.commShift_iso_hom_of_localization W.Q W ℤ C.loc.perverseFiniteFunctor
      C.pageQuotientLift
  exact Functor.isTriangulated_of_precomp_iso
    (Localization.Lifting.iso W.Q W C.loc.perverseFiniteFunctor C.pageQuotientLift)

instance : C.geometricQuotientComparison.Additive :=
  inferInstanceAs (((functorExtension₂ _ _).obj C.pageQuotientLift).Additive)

instance : C.geometricQuotientComparison.CommShift ℤ :=
  karoubiCommShift C.pageQuotientLift

instance : C.geometricQuotientComparison.IsTriangulated :=
  karoubiIsTriangulated C.pageQuotientLift

/-- `C.geometricQuotientComparison` preserves all distinguished triangles of
the completed Verdier quotient (F 3151–3158). -/
theorem geometricQuotientComparison_map_distinguished
    (T : Triangle (completedQuotient C.denominatorCones))
    (hT : T ∈ distTriang (completedQuotient C.denominatorCones)) :
    C.geometricQuotientComparison.mapTriangle.obj T ∈ distTriang _ :=
  C.geometricQuotientComparison.map_distinguished T hT

/-! ### Transporting Hom spaces along `C.geometricQuotientComparisonFac` -/

/-- Additive equivalence identifying morphisms between images of ordinary finite
twisted complexes under `C.geometricQuotientComparison` with morphisms in the
geometric finite hull (F 3151–3158). -/
def geometricComparisonHomEquiv (A B : C.tupleHull) :
    (C.geometricQuotientComparison.obj (C.pageQuotientFunctor.obj A) ⟶
      C.geometricQuotientComparison.obj (C.pageQuotientFunctor.obj B)) ≃+
      (C.loc.perverseFiniteFunctor.obj A ⟶ C.loc.perverseFiniteFunctor.obj B) where
  toFun h := (toKaroubi _).preimage
    ((C.geometricQuotientComparisonFac.app A).inv ≫ h ≫
      (C.geometricQuotientComparisonFac.app B).hom)
  invFun g := (C.geometricQuotientComparisonFac.app A).hom ≫
    (toKaroubi _).map g ≫ (C.geometricQuotientComparisonFac.app B).inv
  left_inv h := by
    simp only [Functor.map_preimage, Iso.hom_inv_id_assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  right_inv g := by
    apply (toKaroubi _).map_injective
    simp only [Functor.map_preimage, Iso.inv_hom_id_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  map_add' h₁ h₂ := by
    apply (toKaroubi _).map_injective
    simp only [Functor.map_add, Functor.map_preimage, Preadditive.add_comp, Preadditive.comp_add]

theorem geometricComparisonHomEquiv_map_quotient {A B : C.tupleHull} (x : A ⟶ B) :
    C.geometricComparisonHomEquiv A B
      (C.geometricQuotientComparison.map (C.pageQuotientFunctor.map x)) =
      C.loc.perverseFiniteFunctor.map x := by
  apply (toKaroubi _).map_injective
  change (toKaroubi _).map ((toKaroubi _).preimage _) = _
  rw [Functor.map_preimage]
  have hnat : C.geometricQuotientComparison.map (C.pageQuotientFunctor.map x) ≫
      (C.geometricQuotientComparisonFac.app B).hom =
      (C.geometricQuotientComparisonFac.app A).hom ≫
        (toKaroubi _).map (C.loc.perverseFiniteFunctor.map x) :=
    C.geometricQuotientComparisonFac.hom.naturality x
  rw [hnat, Iso.inv_hom_id_assoc]

theorem geometricComparisonHomEquiv_comp {A B D : C.tupleHull}
    (h₁ : C.geometricQuotientComparison.obj (C.pageQuotientFunctor.obj A) ⟶
      C.geometricQuotientComparison.obj (C.pageQuotientFunctor.obj B))
    (h₂ : C.geometricQuotientComparison.obj (C.pageQuotientFunctor.obj B) ⟶
      C.geometricQuotientComparison.obj (C.pageQuotientFunctor.obj D)) :
    C.geometricComparisonHomEquiv A D (h₁ ≫ h₂) =
      C.geometricComparisonHomEquiv A B h₁ ≫ C.geometricComparisonHomEquiv B D h₂ := by
  apply (toKaroubi _).map_injective
  simp only [geometricComparisonHomEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    CategoryTheory.Functor.map_comp, Functor.map_preimage, Category.assoc, Iso.hom_inv_id_assoc]

theorem geometricQuotientComparison_map_quotient_eq_iff {A B : C.tupleHull} (x y : A ⟶ B) :
    C.geometricQuotientComparison.map (C.pageQuotientFunctor.map x) =
      C.geometricQuotientComparison.map (C.pageQuotientFunctor.map y) ↔
      C.loc.perverseFiniteFunctor.map x = C.loc.perverseFiniteFunctor.map y := by
  rw [← (C.geometricComparisonHomEquiv A B).injective.eq_iff,
    C.geometricComparisonHomEquiv_map_quotient, C.geometricComparisonHomEquiv_map_quotient]

theorem geometricQuotientComparison_map_quotient_eq_zero_iff {A B : C.tupleHull} (x : A ⟶ B) :
    C.geometricQuotientComparison.map (C.pageQuotientFunctor.map x) = 0 ↔
      C.loc.perverseFiniteFunctor.map x = 0 := by
  simpa only [Functor.map_zero] using C.geometricQuotientComparison_map_quotient_eq_iff x 0

/-! ### Denominator invertibility and fraction clearing under comparison -/

private theorem targetDenominators_exists_iff (b : S.Tuple) (r : ℤ)
    (P : End (C.hullTuple b r) → Prop) :
    (∃ d : C.targetDenominators b r, P d.val) ↔ ∃ d : Tests, P (C.denominatorArrow b r d) := by
  refine ⟨fun ⟨⟨s, mem⟩, hs⟩ => ?_, fun ⟨d, hd⟩ =>
    ⟨⟨_, Submonoid.subset_closure (Set.mem_range_self d)⟩, hd⟩⟩
  rw [C.targetDenominators_eq_range] at mem
  obtain ⟨d, hd⟩ := mem
  exact ⟨d, (congrArg P hd).mpr hs⟩

/-- For any finite twisted complex `A`, morphisms into a translated tuple in the
completed page quotient clear by a single admitted polynomial and detect
equality by target denominator torsion (F 3155–3177, X 1998–2024). -/
theorem pageQuotient_targetPolynomialFractions (A : C.tupleHull) (b : S.Tuple) (r : ℤ)
    (h : C.PageEndComparison b r) :
    let Q := C.pageQuotientFunctor
    let B := C.hullTuple b r
    (∀ f : Q.obj A ⟶ Q.obj B, ∃ (d : Tests) (x : A ⟶ B),
      f ≫ Q.map (C.denominatorArrow b r d).asHom = Q.map x) ∧
    (∀ x y : A ⟶ B, Q.map x = Q.map y ↔
      ∃ d : Tests, x ≫ (C.denominatorArrow b r d).asHom =
        y ≫ (C.denominatorArrow b r d).asHom) :=
  let ht := C.pageQuotient_fractions A b r h
  ⟨fun f => (C.targetDenominators_exists_iff b r
      (fun u => ∃ x, f ≫ C.pageQuotientFunctor.map u.asHom =
        C.pageQuotientFunctor.map x)).mp (ht.1 f),
    fun x y => (ht.2 x y).trans (C.targetDenominators_exists_iff b r
      (fun u => x ≫ u.asHom = y ≫ u.asHom))⟩

/-- Every admitted one-color denominator arrow becomes invertible under
`C.geometricQuotientComparison` (F 3151–3164). -/
theorem geometricQuotientComparison_map_denominator_isIso (a : S.Tuple) (q : ℤ) (d : Tests) :
    IsIso (C.geometricQuotientComparison.map
      (C.pageQuotientFunctor.map (C.denominatorArrow a q d).asHom)) := by
  have := C.denominatorArrow_isIso a q d
  infer_instance

private theorem denominatorArrow_comp (b : S.Tuple) (r : ℤ) (d₁ d₂ : Tests) :
    (C.denominatorArrow b r d₁).asHom ≫ (C.denominatorArrow b r d₂).asHom =
      (C.denominatorArrow b r (d₁ * d₂)).asHom := by
  have hmul : C.denominatorAction b r (d₂ * d₁) =
      C.denominatorAction b r d₂ * C.denominatorAction b r d₁ := map_mul _ _ _
  rw [mul_comm d₂ d₁] at hmul
  exact (congrArg End.asHom hmul).symm

/-- Compatibility of `C.geometricQuotientComparison` with target fraction clearing
(F 3155–3177). -/
theorem geometricQuotientComparison_clear_target {A : C.tupleHull} {b : S.Tuple} {r : ℤ}
    {f : C.pageQuotientFunctor.obj A ⟶ C.pageQuotientFunctor.obj (C.hullTuple b r)}
    {d : Tests} {x : A ⟶ C.hullTuple b r}
    (hf : f ≫ C.pageQuotientFunctor.map (C.denominatorArrow b r d).asHom =
      C.pageQuotientFunctor.map x) :
    C.geometricComparisonHomEquiv A (C.hullTuple b r) (C.geometricQuotientComparison.map f) ≫
      C.loc.perverseFiniteFunctor.map (C.denominatorArrow b r d).asHom =
      C.loc.perverseFiniteFunctor.map x := by
  rw [← C.geometricComparisonHomEquiv_map_quotient, ← C.geometricComparisonHomEquiv_comp,
    ← CategoryTheory.Functor.map_comp, hf, C.geometricComparisonHomEquiv_map_quotient]

/-- Compatibility of `C.geometricQuotientComparison` with source fraction clearing
between translated tuples (F 3163–3177). -/
theorem geometricQuotientComparison_clear_source {a b : S.Tuple} {q r : ℤ}
    {f : C.pageQuotientFunctor.obj (C.hullTuple a q) ⟶
      C.pageQuotientFunctor.obj (C.hullTuple b r)}
    {d : Tests} {x : C.hullTuple a q ⟶ C.hullTuple b r}
    (hf : C.pageQuotientFunctor.map (C.denominatorArrow a q d).asHom ≫ f =
      C.pageQuotientFunctor.map x) :
    C.loc.perverseFiniteFunctor.map (C.denominatorArrow a q d).asHom ≫
      C.geometricComparisonHomEquiv (C.hullTuple a q) (C.hullTuple b r)
        (C.geometricQuotientComparison.map f) =
      C.loc.perverseFiniteFunctor.map x := by
  rw [← C.geometricComparisonHomEquiv_map_quotient, ← C.geometricComparisonHomEquiv_comp,
    ← CategoryTheory.Functor.map_comp, hf, C.geometricComparisonHomEquiv_map_quotient]

/-- Given a common target denominator clearing `f` and `g` to ordinary numerators
`x` and `y`, `C.geometricQuotientComparison` identifies `f` and `g` iff
`C.loc.perverseFiniteFunctor` identifies `x` and `y` (F 3151–3179). -/
theorem geometricQuotientComparison_map_eq_iff_of_clear {A : C.tupleHull} {b : S.Tuple} {r : ℤ}
    {f g : C.pageQuotientFunctor.obj A ⟶ C.pageQuotientFunctor.obj (C.hullTuple b r)}
    {d : Tests} {x y : A ⟶ C.hullTuple b r}
    (hf : f ≫ C.pageQuotientFunctor.map (C.denominatorArrow b r d).asHom =
      C.pageQuotientFunctor.map x)
    (hg : g ≫ C.pageQuotientFunctor.map (C.denominatorArrow b r d).asHom =
      C.pageQuotientFunctor.map y) :
    C.geometricQuotientComparison.map f = C.geometricQuotientComparison.map g ↔
      C.loc.perverseFiniteFunctor.map x = C.loc.perverseFiniteFunctor.map y := by
  have := C.geometricQuotientComparison_map_denominator_isIso b r d
  rw [← cancel_mono (C.geometricQuotientComparison.map
      (C.pageQuotientFunctor.map (C.denominatorArrow b r d).asHom)),
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hf, hg,
    C.geometricQuotientComparison_map_quotient_eq_iff]

/-- Exact equality criterion for `C.geometricQuotientComparison`: two quotient
morphisms into a translated tuple have the same image iff after clearing by a
common target polynomial, their ordinary numerators have the same image under
`C.loc.perverseFiniteFunctor` (F 3151–3179, X 1998–2024). -/
theorem geometricQuotientComparison_map_eq_iff (A : C.tupleHull) (b : S.Tuple) (r : ℤ)
    (h : C.PageEndComparison b r)
    (f g : C.pageQuotientFunctor.obj A ⟶ C.pageQuotientFunctor.obj (C.hullTuple b r)) :
    C.geometricQuotientComparison.map f = C.geometricQuotientComparison.map g ↔
      ∃ (d : Tests) (x y : A ⟶ C.hullTuple b r),
        f ≫ C.pageQuotientFunctor.map (C.denominatorArrow b r d).asHom =
          C.pageQuotientFunctor.map x ∧
        g ≫ C.pageQuotientFunctor.map (C.denominatorArrow b r d).asHom =
          C.pageQuotientFunctor.map y ∧
        C.loc.perverseFiniteFunctor.map x = C.loc.perverseFiniteFunctor.map y := by
  refine ⟨fun hfg => ?_, fun ⟨_, _, _, hf, hg, hxy⟩ =>
    (C.geometricQuotientComparison_map_eq_iff_of_clear hf hg).2 hxy⟩
  obtain ⟨d₁, x₁, hx₁⟩ := (C.pageQuotient_targetPolynomialFractions A b r h).1 f
  obtain ⟨d₂, x₂, hx₂⟩ := (C.pageQuotient_targetPolynomialFractions A b r h).1 g
  have hf : f ≫ C.pageQuotientFunctor.map (C.denominatorArrow b r (d₁ * d₂)).asHom =
      C.pageQuotientFunctor.map (x₁ ≫ (C.denominatorArrow b r d₂).asHom) := by
    rw [← C.denominatorArrow_comp b r d₁ d₂, CategoryTheory.Functor.map_comp,
      ← Category.assoc, hx₁, ← CategoryTheory.Functor.map_comp]
  have hg : g ≫ C.pageQuotientFunctor.map (C.denominatorArrow b r (d₁ * d₂)).asHom =
      C.pageQuotientFunctor.map (x₂ ≫ (C.denominatorArrow b r d₁).asHom) := by
    rw [mul_comm d₁ d₂, ← C.denominatorArrow_comp b r d₂ d₁, CategoryTheory.Functor.map_comp,
      ← Category.assoc, hx₂, ← CategoryTheory.Functor.map_comp]
  exact ⟨d₁ * d₂, _, _, hf, hg,
    (C.geometricQuotientComparison_map_eq_iff_of_clear hf hg).1 hfg⟩

/-- Dual source-side equality criterion between translated tuples
(F 3163–3179, X 1998–2024). -/
theorem geometricQuotientComparison_map_eq_iff_source (a b : S.Tuple) (q r : ℤ)
    (h : C.PageEndComparison b r)
    (f g : C.pageQuotientFunctor.obj (C.hullTuple a q) ⟶
      C.pageQuotientFunctor.obj (C.hullTuple b r)) :
    C.geometricQuotientComparison.map f = C.geometricQuotientComparison.map g ↔
      ∃ (d : Tests) (x y : C.hullTuple a q ⟶ C.hullTuple b r),
        C.pageQuotientFunctor.map (C.denominatorArrow a q d).asHom ≫ f =
          C.pageQuotientFunctor.map x ∧
        C.pageQuotientFunctor.map (C.denominatorArrow a q d).asHom ≫ g =
          C.pageQuotientFunctor.map y ∧
        C.loc.perverseFiniteFunctor.map x = C.loc.perverseFiniteFunctor.map y := by
  constructor
  · intro hfg
    obtain ⟨d₁, x₁, hx₁⟩ := ((C.pageQuotient_polynomialFractions a b q r h).1 f).2
    obtain ⟨d₂, x₂, hx₂⟩ := ((C.pageQuotient_polynomialFractions a b q r h).1 g).2
    have hf : C.pageQuotientFunctor.map (C.denominatorArrow a q (d₁ * d₂)).asHom ≫ f =
        C.pageQuotientFunctor.map ((C.denominatorArrow a q d₂).asHom ≫ x₁) := by
      rw [mul_comm d₁ d₂, ← C.denominatorArrow_comp a q d₂ d₁,
        CategoryTheory.Functor.map_comp, Category.assoc, hx₁, ← CategoryTheory.Functor.map_comp]
    have hg : C.pageQuotientFunctor.map (C.denominatorArrow a q (d₁ * d₂)).asHom ≫ g =
        C.pageQuotientFunctor.map ((C.denominatorArrow a q d₁).asHom ≫ x₂) := by
      rw [← C.denominatorArrow_comp a q d₁ d₂, CategoryTheory.Functor.map_comp,
        Category.assoc, hx₂, ← CategoryTheory.Functor.map_comp]
    refine ⟨d₁ * d₂, _, _, hf, hg, ?_⟩
    rw [← C.geometricQuotientComparison_map_quotient_eq_iff, ← hf, ← hg,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hfg]
  · rintro ⟨d, x, y, hf, hg, hxy⟩
    have := C.geometricQuotientComparison_map_denominator_isIso a q d
    apply (cancel_epi (C.geometricQuotientComparison.map
      (C.pageQuotientFunctor.map (C.denominatorArrow a q d).asHom))).1
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hf, hg,
      C.geometricQuotientComparison_map_quotient_eq_iff]
    exact hxy

/-! ### Exact faithfulness and fullness criteria -/

/-- Exact target-side faithfulness criterion for `C.geometricQuotientComparison`:
for any finite twisted complex `A`, the comparison map on
`Q.obj A ⟶ Q.obj (C.hullTuple b r)` is injective iff the kernel of
`C.loc.perverseFiniteFunctor` on ordinary morphisms `A ⟶ C.hullTuple b r`
consists of target denominator torsion (F 3151–3179, X 1998–2024). -/
theorem geometricQuotientComparison_faithful_iff (A : C.tupleHull) (b : S.Tuple) (r : ℤ)
    (h : C.PageEndComparison b r) :
    let Q := C.pageQuotientFunctor
    let G := C.geometricQuotientComparison
    let F := C.loc.perverseFiniteFunctor
    let B := C.hullTuple b r
    Function.Injective (G.map : (Q.obj A ⟶ Q.obj B) → (G.obj (Q.obj A) ⟶ G.obj (Q.obj B))) ↔
      ∀ x : A ⟶ B, F.map x = 0 → ∃ d : Tests, x ≫ (C.denominatorArrow b r d).asHom = 0 := by
  have ht := C.pageQuotient_targetPolynomialFractions A b r h
  refine ⟨fun hInj x hx => ?_, fun hKer f g hfg => sub_eq_zero.1 ?_⟩
  · have hq : C.pageQuotientFunctor.map x = C.pageQuotientFunctor.map (0 : A ⟶ C.hullTuple b r) :=
      hInj (by rw [Functor.map_zero, Functor.map_zero,
        C.geometricQuotientComparison_map_quotient_eq_zero_iff]; exact hx)
    obtain ⟨d, hd⟩ := (ht.2 x 0).1 hq
    exact ⟨d, by simpa only [zero_comp] using hd⟩
  · obtain ⟨d, x, hx⟩ := ht.1 (f - g)
    obtain ⟨t, ht0⟩ := hKer x (by
      rw [← C.geometricQuotientComparison_map_quotient_eq_zero_iff, ← hx,
        CategoryTheory.Functor.map_comp, Functor.map_sub, hfg, sub_self, zero_comp])
    have hqx : C.pageQuotientFunctor.map x = 0 := by
      rw [← C.pageQuotientFunctor.map_zero]
      exact (ht.2 x 0).2 ⟨t, by simpa only [zero_comp] using ht0⟩
    have := C.denominatorArrow_isIso b r d
    exact (cancel_mono (C.pageQuotientFunctor.map (C.denominatorArrow b r d).asHom)).1
      (by rw [hx, hqx, zero_comp])

/-- Exact source-side faithfulness criterion for `C.geometricQuotientComparison`
between translated tuples (F 3163–3179, X 1998–2024). -/
theorem geometricQuotientComparison_source_faithful_iff (a b : S.Tuple) (q r : ℤ)
    (h : C.PageEndComparison b r) :
    let Q := C.pageQuotientFunctor
    let G := C.geometricQuotientComparison
    let F := C.loc.perverseFiniteFunctor
    let A := C.hullTuple a q
    let B := C.hullTuple b r
    Function.Injective (G.map : (Q.obj A ⟶ Q.obj B) → (G.obj (Q.obj A) ⟶ G.obj (Q.obj B))) ↔
      ∀ x : A ⟶ B, F.map x = 0 → ∃ d : Tests, (C.denominatorArrow a q d).asHom ≫ x = 0 := by
  have hs := C.pageQuotient_polynomialFractions a b q r h
  refine ⟨fun hInj x hx => ?_, fun hKer f g hfg => sub_eq_zero.1 ?_⟩
  · have hq : C.pageQuotientFunctor.map x =
        C.pageQuotientFunctor.map (0 : C.hullTuple a q ⟶ C.hullTuple b r) :=
      hInj (by rw [Functor.map_zero, Functor.map_zero,
        C.geometricQuotientComparison_map_quotient_eq_zero_iff]; exact hx)
    obtain ⟨d, hd⟩ := (hs.2 x 0).2.1 hq
    exact ⟨d, by simpa only [comp_zero] using hd⟩
  · obtain ⟨d, x, hx⟩ := (hs.1 (f - g)).2
    obtain ⟨t, ht0⟩ := hKer x (by
      rw [← C.geometricQuotientComparison_map_quotient_eq_zero_iff, ← hx,
        CategoryTheory.Functor.map_comp, Functor.map_sub, hfg, sub_self, comp_zero])
    have hqx : C.pageQuotientFunctor.map x = 0 := by
      rw [← C.pageQuotientFunctor.map_zero]
      exact (hs.2 x 0).2.2 ⟨t, by simpa only [comp_zero] using ht0⟩
    have := C.denominatorArrow_isIso a q d
    exact (cancel_epi (C.pageQuotientFunctor.map (C.denominatorArrow a q d).asHom)).1
      (by rw [hx, hqx, comp_zero])

/-- Exact target-side fullness criterion for `C.geometricQuotientComparison`:
for any finite twisted complex `A`, the comparison map on
`Q.obj A ⟶ Q.obj (C.hullTuple b r)` is surjective iff every geometric morphism
`F.obj A ⟶ F.obj (C.hullTuple b r)` clears by a target denominator to an
ordinary numerator (F 3151–3179, X 1998–2024). -/
theorem geometricQuotientComparison_full_iff (A : C.tupleHull) (b : S.Tuple) (r : ℤ)
    (h : C.PageEndComparison b r) :
    let Q := C.pageQuotientFunctor
    let G := C.geometricQuotientComparison
    let F := C.loc.perverseFiniteFunctor
    let B := C.hullTuple b r
    Function.Surjective (G.map : (Q.obj A ⟶ Q.obj B) → (G.obj (Q.obj A) ⟶ G.obj (Q.obj B))) ↔
      ∀ g : F.obj A ⟶ F.obj B, ∃ (d : Tests) (x : A ⟶ B),
        g ≫ F.map (C.denominatorArrow b r d).asHom = F.map x := by
  have ht := C.pageQuotient_targetPolynomialFractions A b r h
  refine ⟨fun hSurj g => ?_, fun hClear φ => ?_⟩
  · obtain ⟨f, hf⟩ := hSurj ((C.geometricComparisonHomEquiv A (C.hullTuple b r)).symm g)
    obtain ⟨d, x, hx⟩ := ht.1 f
    have hc := C.geometricQuotientComparison_clear_target hx
    rw [hf, AddEquiv.apply_symm_apply] at hc
    exact ⟨d, x, hc⟩
  · obtain ⟨d, x, hx⟩ := hClear (C.geometricComparisonHomEquiv A (C.hullTuple b r) φ)
    have := C.denominatorArrow_isIso b r d
    have := C.geometricQuotientComparison_map_denominator_isIso b r d
    refine ⟨C.pageQuotientFunctor.map x ≫
      inv (C.pageQuotientFunctor.map (C.denominatorArrow b r d).asHom), ?_⟩
    apply (cancel_mono (C.geometricQuotientComparison.map
      (C.pageQuotientFunctor.map (C.denominatorArrow b r d).asHom))).1
    apply (C.geometricComparisonHomEquiv A (C.hullTuple b r)).injective
    rw [← CategoryTheory.Functor.map_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      C.geometricComparisonHomEquiv_map_quotient, C.geometricComparisonHomEquiv_comp,
      C.geometricComparisonHomEquiv_map_quotient, hx]

/-- Exact source-side fullness criterion for `C.geometricQuotientComparison`
between translated tuples (F 3163–3179, X 1998–2024). -/
theorem geometricQuotientComparison_source_full_iff (a b : S.Tuple) (q r : ℤ)
    (h : C.PageEndComparison b r) :
    let Q := C.pageQuotientFunctor
    let G := C.geometricQuotientComparison
    let F := C.loc.perverseFiniteFunctor
    let A := C.hullTuple a q
    let B := C.hullTuple b r
    Function.Surjective (G.map : (Q.obj A ⟶ Q.obj B) → (G.obj (Q.obj A) ⟶ G.obj (Q.obj B))) ↔
      ∀ g : F.obj A ⟶ F.obj B, ∃ (d : Tests) (x : A ⟶ B),
        F.map (C.denominatorArrow a q d).asHom ≫ g = F.map x := by
  have hs := C.pageQuotient_polynomialFractions a b q r h
  refine ⟨fun hSurj g => ?_, fun hClear φ => ?_⟩
  · obtain ⟨f, hf⟩ := hSurj
      ((C.geometricComparisonHomEquiv (C.hullTuple a q) (C.hullTuple b r)).symm g)
    obtain ⟨d, x, hx⟩ := (hs.1 f).2
    have hc := C.geometricQuotientComparison_clear_source hx
    rw [hf, AddEquiv.apply_symm_apply] at hc
    exact ⟨d, x, hc⟩
  · obtain ⟨d, x, hx⟩ := hClear
      (C.geometricComparisonHomEquiv (C.hullTuple a q) (C.hullTuple b r) φ)
    have := C.denominatorArrow_isIso a q d
    have := C.geometricQuotientComparison_map_denominator_isIso a q d
    refine ⟨inv (C.pageQuotientFunctor.map (C.denominatorArrow a q d).asHom) ≫
      C.pageQuotientFunctor.map x, ?_⟩
    apply (cancel_epi (C.geometricQuotientComparison.map
      (C.pageQuotientFunctor.map (C.denominatorArrow a q d).asHom))).1
    apply (C.geometricComparisonHomEquiv (C.hullTuple a q) (C.hullTuple b r)).injective
    rw [← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id_assoc,
      C.geometricComparisonHomEquiv_map_quotient, C.geometricComparisonHomEquiv_comp,
      C.geometricComparisonHomEquiv_map_quotient, hx]

/-! ### Bijectivity, universal target localization, and fraction-ring equivalence -/

/-- Exact target-side bijectivity criterion for `C.geometricQuotientComparison`
on `(Q.obj A, Q.obj (C.hullTuple b r))` (F 3151–3179, X 1998–2024). -/
theorem geometricQuotientComparison_bijective_iff (A : C.tupleHull) (b : S.Tuple) (r : ℤ)
    (h : C.PageEndComparison b r) :
    let Q := C.pageQuotientFunctor
    let G := C.geometricQuotientComparison
    let F := C.loc.perverseFiniteFunctor
    let B := C.hullTuple b r
    Function.Bijective (G.map : (Q.obj A ⟶ Q.obj B) → (G.obj (Q.obj A) ⟶ G.obj (Q.obj B))) ↔
      (∀ x : A ⟶ B, F.map x = 0 → ∃ d : Tests, x ≫ (C.denominatorArrow b r d).asHom = 0) ∧
      (∀ g : F.obj A ⟶ F.obj B, ∃ (d : Tests) (x : A ⟶ B),
        g ≫ F.map (C.denominatorArrow b r d).asHom = F.map x) :=
  Iff.and (C.geometricQuotientComparison_faithful_iff A b r h)
    (C.geometricQuotientComparison_full_iff A b r h)

/-- Exact source-side bijectivity criterion for `C.geometricQuotientComparison`
between translated tuples (F 3163–3179, X 1998–2024). -/
theorem geometricQuotientComparison_source_bijective_iff (a b : S.Tuple) (q r : ℤ)
    (h : C.PageEndComparison b r) :
    let Q := C.pageQuotientFunctor
    let G := C.geometricQuotientComparison
    let F := C.loc.perverseFiniteFunctor
    let A := C.hullTuple a q
    let B := C.hullTuple b r
    Function.Bijective (G.map : (Q.obj A ⟶ Q.obj B) → (G.obj (Q.obj A) ⟶ G.obj (Q.obj B))) ↔
      (∀ x : A ⟶ B, F.map x = 0 → ∃ d : Tests, (C.denominatorArrow a q d).asHom ≫ x = 0) ∧
      (∀ g : F.obj A ⟶ F.obj B, ∃ (d : Tests) (x : A ⟶ B),
        F.map (C.denominatorArrow a q d).asHom ≫ g = F.map x) :=
  Iff.and (C.geometricQuotientComparison_source_faithful_iff a b q r h)
    (C.geometricQuotientComparison_source_full_iff a b q r h)

/-- Universal property stating that `C.loc.perverseFiniteFunctor` exhibits
`F.obj A ⟶ F.obj (C.hullTuple b r)` as the target localization of
`A ⟶ C.hullTuple b r` at `C.denominatorAction b r` (F 3151–3179). -/
def isUniversalTargetLocalization (A : C.tupleHull) (b : S.Tuple) (r : ℤ) : Prop :=
  ∀ (P : Type 1) [AddCommGroup P] (α : Tests → P ≃+ P)
    (_ : ∀ d₁ d₂ p, α (d₁ * d₂) p = α d₂ (α d₁ p))
    (φ : (A ⟶ C.hullTuple b r) →+ P)
    (_ : ∀ (x : A ⟶ C.hullTuple b r) (d : Tests),
      φ (x ≫ (C.denominatorArrow b r d).asHom) = α d (φ x)),
    ∃! ψ : (C.loc.perverseFiniteFunctor.obj A ⟶
        C.loc.perverseFiniteFunctor.obj (C.hullTuple b r)) →+ P,
      (∀ x : A ⟶ C.hullTuple b r, ψ (C.loc.perverseFiniteFunctor.map x) = φ x) ∧
      (∀ (g : C.loc.perverseFiniteFunctor.obj A ⟶
          C.loc.perverseFiniteFunctor.obj (C.hullTuple b r)) (d : Tests),
        ψ (g ≫ C.loc.perverseFiniteFunctor.map (C.denominatorArrow b r d).asHom) = α d (ψ g))

/-- Under `C.PageEndComparison b r`, `C.geometricQuotientComparison` is bijective
on `Q.obj A ⟶ Q.obj (C.hullTuple b r)` iff `C.loc.perverseFiniteFunctor` is a
universal target localization of `A ⟶ C.hullTuple b r` at
`C.denominatorAction b r` (F 3151–3179, X 1998–2024). -/
theorem geometricQuotientComparison_bijective_iff_universal_target_localization
    (A : C.tupleHull) (b : S.Tuple) (r : ℤ) (h : C.PageEndComparison b r) :
    let Q := C.pageQuotientFunctor
    let G := C.geometricQuotientComparison
    let B := C.hullTuple b r
    Function.Bijective (G.map : (Q.obj A ⟶ Q.obj B) → (G.obj (Q.obj A) ⟶ G.obj (Q.obj B))) ↔
      C.isUniversalTargetLocalization A b r := by
  let Q := C.pageQuotientFunctor
  let G := C.geometricQuotientComparison
  let F := C.loc.perverseFiniteFunctor
  let B := C.hullTuple b r
  have ht := C.pageQuotient_targetPolynomialFractions A b r h
  constructor
  · intro hBij P _ α hα φ hφ
    obtain ⟨hKer, hClear⟩ := (C.geometricQuotientComparison_bijective_iff A b r h).1 hBij
    have hwell : ∀ (g : F.obj A ⟶ F.obj B) (d₁ d₂ : Tests) (x₁ x₂ : A ⟶ B),
        g ≫ F.map (C.denominatorArrow b r d₁).asHom = F.map x₁ →
        g ≫ F.map (C.denominatorArrow b r d₂).asHom = F.map x₂ →
        (α d₁).symm (φ x₁) = (α d₂).symm (φ x₂) := fun g d₁ d₂ x₁ x₂ h₁ h₂ => by
      obtain ⟨t, ht0⟩ := hKer (x₁ ≫ (C.denominatorArrow b r d₂).asHom -
          x₂ ≫ (C.denominatorArrow b r d₁).asHom) (by
        rw [Functor.map_sub, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
          ← h₁, ← h₂, Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp,
          ← CategoryTheory.Functor.map_comp, C.denominatorArrow_comp, C.denominatorArrow_comp,
          mul_comm d₁ d₂, sub_self])
      have heq : φ ((x₁ ≫ (C.denominatorArrow b r d₂).asHom -
          x₂ ≫ (C.denominatorArrow b r d₁).asHom) ≫ (C.denominatorArrow b r t).asHom) = 0 := by
        rw [ht0, map_zero]
      rw [hφ, map_sub, hφ, hφ] at heq
      have heq' := sub_eq_zero.1 ((α t).injective (heq.trans (map_zero (α t)).symm))
      apply (α (d₁ * d₂)).injective
      rw [hα d₁ d₂, AddEquiv.apply_symm_apply, mul_comm d₁ d₂, hα d₂ d₁,
        AddEquiv.apply_symm_apply, heq']
    let raw (g : F.obj A ⟶ F.obj B) : P :=
      (α (hClear g).choose).symm (φ (hClear g).choose_spec.choose)
    have hraw (g : F.obj A ⟶ F.obj B) (d : Tests) (x : A ⟶ B)
        (hx : g ≫ F.map (C.denominatorArrow b r d).asHom = F.map x) :
        raw g = (α d).symm (φ x) := hwell g _ d _ x (hClear g).choose_spec.choose_spec hx
    let ψ : (F.obj A ⟶ F.obj B) →+ P :=
      { toFun := raw
        map_zero' := by
          rw [hraw 0 1 0 (by rw [zero_comp, Functor.map_zero]), map_zero, map_zero]
        map_add' := fun g₁ g₂ => by
          obtain ⟨d₁, x₁, hx₁⟩ := hClear g₁
          obtain ⟨d₂, x₂, hx₂⟩ := hClear g₂
          have h12 : (g₁ + g₂) ≫ F.map (C.denominatorArrow b r (d₁ * d₂)).asHom =
              F.map (x₁ ≫ (C.denominatorArrow b r d₂).asHom +
                x₂ ≫ (C.denominatorArrow b r d₁).asHom) := by
            rw [Preadditive.add_comp, Functor.map_add, CategoryTheory.Functor.map_comp,
              CategoryTheory.Functor.map_comp, ← hx₁, ← hx₂, Category.assoc, Category.assoc,
              ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
              C.denominatorArrow_comp, C.denominatorArrow_comp, mul_comm d₂ d₁]
          rw [hraw _ _ _ h12, hraw _ _ _ hx₁, hraw _ _ _ hx₂]
          apply (α (d₁ * d₂)).injective
          rw [AddEquiv.apply_symm_apply, map_add, map_add, hφ, hφ, hα d₁ d₂,
            AddEquiv.apply_symm_apply, mul_comm d₁ d₂, hα d₂ d₁, AddEquiv.apply_symm_apply] }
    refine ⟨ψ, ⟨fun x => ?_, fun g d => ?_⟩, fun ψ' ⟨hψ'x, hψ'd⟩ => ?_⟩
    · change raw (F.map x) = φ x
      rw [hraw _ 1 _ (CategoryTheory.Functor.map_comp _ _ _).symm, hφ, AddEquiv.symm_apply_apply]
    · obtain ⟨d₁, x₁, hx₁⟩ := hClear g
      have hgd : (g ≫ F.map (C.denominatorArrow b r d).asHom) ≫
          F.map (C.denominatorArrow b r d₁).asHom =
          F.map (x₁ ≫ (C.denominatorArrow b r d).asHom) := by
        rw [Category.assoc, ← CategoryTheory.Functor.map_comp, C.denominatorArrow_comp,
          mul_comm d d₁, ← C.denominatorArrow_comp, CategoryTheory.Functor.map_comp,
          ← Category.assoc, hx₁, CategoryTheory.Functor.map_comp]
      change raw _ = α d (raw g)
      rw [hraw _ d₁ _ hgd, hraw g d₁ x₁ hx₁, hφ]
      apply (α d₁).injective
      rw [AddEquiv.apply_symm_apply, ← hα d d₁, mul_comm d d₁, hα d₁ d, AddEquiv.apply_symm_apply]
    · ext g
      obtain ⟨d, x, hx⟩ := hClear g
      apply (α d).injective
      rw [← hψ'd g d, hx, hψ'x x]
      symm
      change α d (raw g) = φ x
      rw [hraw g d x hx, AddEquiv.apply_symm_apply]
  · intro hUniv
    let αQ (d : Tests) : (Q.obj A ⟶ Q.obj B) ≃+ (Q.obj A ⟶ Q.obj B) :=
      have := C.denominatorArrow_isIso b r d
      { toFun := (· ≫ Q.map (C.denominatorArrow b r d).asHom)
        invFun := (· ≫ inv (Q.map (C.denominatorArrow b r d).asHom))
        left_inv := fun _ => by simp
        right_inv := fun _ => by simp
        map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _ }
    obtain ⟨ψ, ⟨hψx, hψd⟩, _⟩ := hUniv (Q.obj A ⟶ Q.obj B) αQ (fun d₁ d₂ f => by
      simp only [αQ, AddEquiv.coe_mk, Equiv.coe_fn_mk,
        ← C.denominatorArrow_comp b r d₁ d₂, CategoryTheory.Functor.map_comp, Category.assoc])
      Q.mapAddHom (fun x d => Q.map_comp x (C.denominatorArrow b r d).asHom)
    let eU : ULift.{1} (F.obj A ⟶ F.obj B) ≃+ (F.obj A ⟶ F.obj B) :=
      { toFun := ULift.down, invFun := ULift.up, left_inv := fun _ => rfl,
        right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
    let αF (d : Tests) : ULift.{1} (F.obj A ⟶ F.obj B) ≃+ ULift.{1} (F.obj A ⟶ F.obj B) :=
      have := C.finiteFunctor_denominator_isIso b r d
      { toFun := fun g => ULift.up (g.down ≫ F.map (C.denominatorArrow b r d).asHom)
        invFun := fun g => ULift.up (g.down ≫ inv (F.map (C.denominatorArrow b r d).asHom))
        left_inv := fun g => by cases g; simp
        right_inv := fun g => by cases g; simp
        map_add' := fun _ _ => congrArg ULift.up (Preadditive.add_comp _ _ _ _ _ _) }
    obtain ⟨_, _, hUniqF⟩ := hUniv (ULift.{1} (F.obj A ⟶ F.obj B)) αF (fun d₁ d₂ g => by
      simp only [αF, AddEquiv.coe_mk, Equiv.coe_fn_mk,
        ← C.denominatorArrow_comp b r d₁ d₂, CategoryTheory.Functor.map_comp, Category.assoc])
      (eU.symm.toAddMonoidHom.comp F.mapAddHom)
      (fun x d => congrArg ULift.up (F.map_comp x (C.denominatorArrow b r d).asHom))
    let θ : (Q.obj A ⟶ Q.obj B) →+ (F.obj A ⟶ F.obj B) :=
      (C.geometricComparisonHomEquiv A B).toAddMonoidHom.comp G.mapAddHom
    have hθ_comp_ψ : θ.comp ψ = AddMonoidHom.id _ := by
      have h1 := hUniqF (eU.symm.toAddMonoidHom.comp (θ.comp ψ)) ⟨fun x => by
        apply congrArg ULift.up
        change C.geometricComparisonHomEquiv A B (G.map (ψ (F.map x))) = F.map x
        rw [hψx x, Functor.coe_mapAddHom, C.geometricComparisonHomEquiv_map_quotient],
        fun g d => by
          apply congrArg ULift.up
          change C.geometricComparisonHomEquiv A B
              (G.map (ψ (g ≫ F.map (C.denominatorArrow b r d).asHom))) =
            C.geometricComparisonHomEquiv A B (G.map (ψ g)) ≫
              F.map (C.denominatorArrow b r d).asHom
          rw [hψd g d]
          change C.geometricComparisonHomEquiv A B
              (G.map (ψ g ≫ Q.map (C.denominatorArrow b r d).asHom)) = _
          rw [CategoryTheory.Functor.map_comp, C.geometricComparisonHomEquiv_comp,
            C.geometricComparisonHomEquiv_map_quotient]⟩
      have h2 := hUniqF eU.symm.toAddMonoidHom ⟨fun _ => rfl, fun _ _ => rfl⟩
      apply AddMonoidHom.ext
      intro g
      exact eU.symm.injective (DFunLike.congr_fun (h1.trans h2.symm) g)
    have hψ_comp_θ : ∀ f : Q.obj A ⟶ Q.obj B, ψ (θ f) = f := fun f => by
      obtain ⟨d, x, hx⟩ := ht.1 f
      have := C.denominatorArrow_isIso b r d
      apply (cancel_mono (Q.map (C.denominatorArrow b r d).asHom)).1
      change αQ d (ψ (θ f)) = f ≫ Q.map (C.denominatorArrow b r d).asHom
      rw [← hψd (θ f) d, hx]
      exact (congrArg ψ (C.geometricQuotientComparison_clear_target hx)).trans (hψx x)
    have hθBij : Function.Bijective θ :=
      ⟨Function.LeftInverse.injective hψ_comp_θ,
        Function.RightInverse.surjective (fun g => DFunLike.congr_fun hθ_comp_ψ g)⟩
    refine ⟨fun f₁ f₂ hfg => hθBij.1 (by dsimp [θ]; rw [Functor.coe_mapAddHom, hfg]),
      fun φ => let ⟨f, hf⟩ := hθBij.2 (C.geometricComparisonHomEquiv A B φ);
        ⟨f, (C.geometricComparisonHomEquiv A B).injective hf⟩⟩

/-- When `C.geometricQuotientComparison` is bijective on endomorphisms of a
translated tuple, it induces a ring isomorphism between the quotient
endomorphism ring and the geometric endomorphism ring (F 3151–3179). -/
def geometricComparisonEndEquiv (b : S.Tuple) (r : ℤ)
    (hBij : Function.Bijective (C.geometricQuotientComparison.map :
      (C.pageQuotientFunctor.obj (C.hullTuple b r) ⟶
        C.pageQuotientFunctor.obj (C.hullTuple b r)) → _)) :
    End (C.pageQuotientFunctor.obj (C.hullTuple b r)) ≃+*
      End (C.loc.perverseFiniteFunctor.obj (C.hullTuple b r)) :=
  let θ := (C.geometricComparisonHomEquiv (C.hullTuple b r) (C.hullTuple b r)).toAddMonoidHom.comp
    C.geometricQuotientComparison.mapAddHom
  have hθ : Function.Bijective θ :=
    (C.geometricComparisonHomEquiv (C.hullTuple b r) (C.hullTuple b r)).bijective.comp hBij
  let φ : End (C.pageQuotientFunctor.obj (C.hullTuple b r)) →+*
      End (C.loc.perverseFiniteFunctor.obj (C.hullTuple b r)) :=
    { toFun := fun f => End.of (θ f.asHom)
      map_one' := End.ext (by
        simpa only [θ, End.one_asHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
          Functor.coe_mapAddHom, CategoryTheory.Functor.map_id] using
          C.geometricComparisonHomEquiv_map_quotient (𝟙 (C.hullTuple b r)))
      map_mul' := fun f g => End.ext (by
        simp only [θ, End.mul_asHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
          Functor.coe_mapAddHom, CategoryTheory.Functor.map_comp,
          C.geometricComparisonHomEquiv_comp])
      map_zero' := End.ext (by simp only [θ, End.zero_asHom, map_zero])
      map_add' := fun f g => End.ext (by simp only [θ, End.add_asHom, map_add]) }
  RingEquiv.ofBijective φ
    ⟨fun _ _ h => End.ext (hθ.1 (congrArg End.asHom h)),
      fun g => let ⟨f, hf⟩ := hθ.2 g.asHom; ⟨End.of f, End.ext hf⟩⟩

theorem geometricComparisonEndEquiv_map_quotient (b : S.Tuple) (r : ℤ)
    (hBij : Function.Bijective (C.geometricQuotientComparison.map :
      (C.pageQuotientFunctor.obj (C.hullTuple b r) ⟶
        C.pageQuotientFunctor.obj (C.hullTuple b r)) → _))
    (x : End (C.hullTuple b r)) :
    C.geometricComparisonEndEquiv b r hBij (End.of (C.pageQuotientFunctor.map x.asHom)) =
      End.of (C.loc.perverseFiniteFunctor.map x.asHom) :=
  End.ext (C.geometricComparisonHomEquiv_map_quotient x.asHom)

/-! ### Shifted pairs, dévissage to the thick envelope, and reflection of isomorphisms -/

/-- Exact target-fraction characterization of bijectivity on any shifted pair
`(Q.obj (C.hullTuple a q), (Q.obj (C.hullTuple b r))⟦j⟧)` (F 3151–3179). -/
theorem geometricQuotientComparison_shifted_bijective_iff (a b : S.Tuple) (q r j : ℤ)
    (h : C.PageEndComparison b r) :
    let Q := C.pageQuotientFunctor
    let G := C.geometricQuotientComparison
    let F := C.loc.perverseFiniteFunctor
    let A := (C.hullTuple a q)⟦-j⟧
    let B := C.hullTuple b r
    Function.Bijective (G.map : (Q.obj (C.hullTuple a q) ⟶ (Q.obj B)⟦j⟧) →
        (G.obj (Q.obj (C.hullTuple a q)) ⟶ G.obj ((Q.obj B)⟦j⟧))) ↔
      (∀ x : A ⟶ B, F.map x = 0 → ∃ d : Tests, x ≫ (C.denominatorArrow b r d).asHom = 0) ∧
      (∀ g : F.obj A ⟶ F.obj B, ∃ (d : Tests) (x : A ⟶ B),
        g ≫ F.map (C.denominatorArrow b r d).asHom = F.map x) := by
  let Q := C.pageQuotientFunctor
  let G := C.geometricQuotientComparison
  let B := C.hullTuple b r
  have h1 := (G.map_bijective_shift_iff (Q.obj (C.hullTuple a q)) ((Q.obj B)⟦j⟧) (-j)).symm
  have h2 := G.map_bijective_iff_of_iso
    ((Q.commShiftIso (-j)).app (C.hullTuple a q))
    ((shiftFunctorCompIsoId (completedQuotient C.denominatorCones) j (-j)
      (add_neg_cancel j)).app (Q.obj B)).symm
  exact (h1.trans h2).trans
    (C.geometricQuotientComparison_bijective_iff ((C.hullTuple a q)⟦-j⟧) b r h)

/-- The generating family of internally translated ordinary tuples inside the
completed page quotient (F 3151–3153). -/
def hullTupleQuotientObjects : ObjectProperty (completedQuotient C.denominatorCones) :=
  fun X => ∃ (a : S.Tuple) (q : ℤ), X = C.pageQuotientFunctor.obj (C.hullTuple a q)

/-- Dévissage: if `C.geometricQuotientComparison` is bijective on all shifted
pairs of translated tuples, then it is bijective on all morphisms between objects
in the thick triangulated envelope of the translated tuples (F 3151–3179). -/
theorem geometricQuotientComparison_bijective_of_triangEnvelope
    (h : ∀ (a b : S.Tuple) (q r j : ℤ),
      Function.Bijective (C.geometricQuotientComparison.map :
        (C.pageQuotientFunctor.obj (C.hullTuple a q) ⟶
          (C.pageQuotientFunctor.obj (C.hullTuple b r))⟦j⟧) → _))
    {X Y : completedQuotient C.denominatorCones}
    (hX : C.hullTupleQuotientObjects.triangEnvelope X)
    (hY : C.hullTupleQuotientObjects.triangEnvelope Y) :
    Function.Bijective (C.geometricQuotientComparison.map : (X ⟶ Y) →
      (C.geometricQuotientComparison.obj X ⟶ C.geometricQuotientComparison.obj Y)) := by
  refine C.geometricQuotientComparison.map_bijective_of_triangEnvelope ?_ hX hY
  rintro _ _ ⟨a, q, rfl⟩ ⟨b, r, rfl⟩ j
  exact h a b q r j

/-- Full faithfulness on the thick triangulated subcategory, given `C : PageLocalization`,
`hEnd : ∀ b r, C.PageEndComparison b r`, and target-fraction kernel torsion and clearing on
shifted translated tuples (`hKer`, `hClear`; F 3151–3179). -/
theorem geometricQuotientComparison_bijective_of_target_fractions
    (hEnd : ∀ (b : S.Tuple) (r : ℤ), C.PageEndComparison b r)
    (hKer : ∀ (a b : S.Tuple) (q r j : ℤ) (x : (C.hullTuple a q)⟦-j⟧ ⟶ C.hullTuple b r),
      C.loc.perverseFiniteFunctor.map x = 0 →
        ∃ d : Tests, x ≫ (C.denominatorArrow b r d).asHom = 0)
    (hClear : ∀ (a b : S.Tuple) (q r j : ℤ)
      (g : C.loc.perverseFiniteFunctor.obj ((C.hullTuple a q)⟦-j⟧) ⟶
        C.loc.perverseFiniteFunctor.obj (C.hullTuple b r)),
      ∃ (d : Tests) (x : (C.hullTuple a q)⟦-j⟧ ⟶ C.hullTuple b r),
        g ≫ C.loc.perverseFiniteFunctor.map (C.denominatorArrow b r d).asHom =
          C.loc.perverseFiniteFunctor.map x)
    {X Y : completedQuotient C.denominatorCones}
    (hX : C.hullTupleQuotientObjects.triangEnvelope X)
    (hY : C.hullTupleQuotientObjects.triangEnvelope Y) :
    Function.Bijective (C.geometricQuotientComparison.map : (X ⟶ Y) →
      (C.geometricQuotientComparison.obj X ⟶ C.geometricQuotientComparison.obj Y)) :=
  C.geometricQuotientComparison_bijective_of_triangEnvelope
    (fun a b q r j =>
      (C.geometricQuotientComparison_shifted_bijective_iff a b q r j (hEnd b r)).2
        ⟨hKer a b q r j, hClear a b q r j⟩)
    hX hY

private theorem reflectsIso_of_map_bijective_aux
    {X Y : completedQuotient C.denominatorCones}
    (hYX : Function.Surjective (C.geometricQuotientComparison.map : (Y ⟶ X) → _))
    (hXX : Function.Injective (C.geometricQuotientComparison.map : (X ⟶ X) → _))
    (hYY : Function.Injective (C.geometricQuotientComparison.map : (Y ⟶ Y) → _))
    (f : X ⟶ Y) : IsIso (C.geometricQuotientComparison.map f) ↔ IsIso f := by
  refine ⟨fun hf => ?_, fun _ => inferInstance⟩
  obtain ⟨g, hg⟩ := hYX (inv (C.geometricQuotientComparison.map f))
  exact ⟨⟨g,
    hXX (by rw [CategoryTheory.Functor.map_comp, hg, IsIso.hom_inv_id,
      CategoryTheory.Functor.map_id]),
    hYY (by rw [CategoryTheory.Functor.map_comp, hg, IsIso.inv_hom_id,
      CategoryTheory.Functor.map_id])⟩⟩

/-- If `C.geometricQuotientComparison` is bijective on morphisms between two
translated tuples and their endomorphisms, then it reflects isomorphisms
between them (F 3151–3179). -/
theorem geometricQuotientComparison_reflectsIso_of_bijective (a b : S.Tuple) (q r : ℤ)
    (hba : Function.Surjective (C.geometricQuotientComparison.map :
      (C.pageQuotientFunctor.obj (C.hullTuple b r) ⟶
        C.pageQuotientFunctor.obj (C.hullTuple a q)) → _))
    (haa : Function.Injective (C.geometricQuotientComparison.map :
      (C.pageQuotientFunctor.obj (C.hullTuple a q) ⟶
        C.pageQuotientFunctor.obj (C.hullTuple a q)) → _))
    (hbb : Function.Injective (C.geometricQuotientComparison.map :
      (C.pageQuotientFunctor.obj (C.hullTuple b r) ⟶
        C.pageQuotientFunctor.obj (C.hullTuple b r)) → _))
    (f : C.pageQuotientFunctor.obj (C.hullTuple a q) ⟶
      C.pageQuotientFunctor.obj (C.hullTuple b r)) :
    IsIso (C.geometricQuotientComparison.map f) ↔ IsIso f :=
  C.reflectsIso_of_map_bijective_aux hba haa hbb f

/-- If `C.geometricQuotientComparison` is bijective on all shifted pairs of
translated tuples, then it reflects isomorphisms on the entire thick
triangulated envelope of the translated tuples (F 3151–3179). -/
theorem geometricQuotientComparison_reflectsIso_of_triangEnvelope
    (h : ∀ (a b : S.Tuple) (q r j : ℤ),
      Function.Bijective (C.geometricQuotientComparison.map :
        (C.pageQuotientFunctor.obj (C.hullTuple a q) ⟶
          (C.pageQuotientFunctor.obj (C.hullTuple b r))⟦j⟧) → _))
    {X Y : completedQuotient C.denominatorCones}
    (hX : C.hullTupleQuotientObjects.triangEnvelope X)
    (hY : C.hullTupleQuotientObjects.triangEnvelope Y) (f : X ⟶ Y) :
    IsIso (C.geometricQuotientComparison.map f) ↔ IsIso f :=
  C.reflectsIso_of_map_bijective_aux
    (C.geometricQuotientComparison_bijective_of_triangEnvelope h hY hX).2
    (C.geometricQuotientComparison_bijective_of_triangEnvelope h hX hX).1
    (C.geometricQuotientComparison_bijective_of_triangEnvelope h hY hY).1 f

end ExoticS4.DetectionPageSewing
