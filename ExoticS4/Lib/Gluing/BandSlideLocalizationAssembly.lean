module

public import ExoticS4.Lib.Gluing.BandLocalization
public import ExoticS4.Lib.Gluing.BandSlideLayer
public import ExoticS4.Lib.Gluing.BandSlideTuple
public import ExoticS4.Lib.Gluing.LocalizedBankMarks
public import ExoticS4.Lib.Gluing.OmittedBandLongitude
public import ExoticS4.Lib.Gluing.WidthLayerSupport
public import ExoticS4.Lib.Homological.DGCat.BankCrossingExtension
public import ExoticS4.Lib.Homological.DGCat.CentralBarHomotopy
public import ExoticS4.Lib.Homological.DGCat.CommonResidual
public import ExoticS4.Lib.Homological.DGCat.DualNumberStringPrime
public import ExoticS4.Lib.Homological.DGCat.WidthCompletedHom
public import ExoticS4.Lib.Homological.DGCat.WidthProductBarLast

/-!
# Band-slide localization, bar-layer nilpotence, and bank-mark assembly

This module assembles the pure-library localization, bar-homotopy, width-completed Hom,
and localized bank-mark bridges used across Paper F §3–4 (l.2748–2772, 3163–3169) and
Paper X §4–10 (l.2238–2242):

1. **Localized band-appending & Karoubi descent (`LocalizedBandAppending`,
   `BandTuplePlacement`)**: unifies Verdier inversion of denominator triangles,
   factorization through the product localization and its Karoubi completion, and
   joint tensor-Hom placement with local nilpotence transfer and central annihilation.
2. **Central bar homotopy & nilpotent bar-layer contraction
   (`BarLayerNilpotencePackage`)**: certifies local nilpotence on total bar cohomology
   from pure closed-string power bounds, contrasts it with explicit central bar-homotopy
   contraction, and chains bilateral cap torsion and signed first-layer support primes
   into width-cofiber support.
3. **Dual-number string primes, width-completed Hom & common residuals
   (`DualNumberStringWitness`, `WidthCompletedBarPackage`, `BankCrossingExtensionPackage`)**:
   packages the maximal dual-number string prime, enriched Yoneda detection of width
   cofiber classes in the perfect-module envelope, deformation-retract extension of
   length-two bank crossings, and residual-factor strictness transfer.
4. **Localized bank marks & Kan-extended cap comparison
   (`LocalizedBankMarkPackage`, `OmittedLongitudeSection`)**: combines representable
   cap tests, width-cofiber cap quasi-isomorphisms, Kan-extended cut-order pairing,
   torus-cap evaluation, and longitudinal wire survival in the retained exterior.
-/

@[expose] public noncomputable section

namespace ExoticS4.BandSlideLocalizationAssembly

/-! ## 1. Localized band-appending, Karoubi descent, and tuple placement -/

section LocalizedAppending

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Pretriangulated
open Strict.LowerWidth
open scoped CategoryTheory.Prod

universe u₁ u₂ u₃ v₁ v₂ v₃

/-- Bundled Verdier-localized band-appending bifunctor together with its denominator
triangles, source and target localization functors, and product-inversion certificate
(F l.3151–3154, 3185–3193). -/
structure LocalizedBandAppending
    {A : Type u₁} [Category.{v₁} A] [HasZeroObject A] [HasShift A ℤ]
    [Preadditive A] [∀ i : ℤ, (shiftFunctor A i).Additive] [Pretriangulated A] [IsTriangulated A]
    {B : Type u₂} [Category.{v₂} B] [HasZeroObject B] [HasShift B ℤ]
    [Preadditive B] [∀ i : ℤ, (shiftFunctor B i).Additive] [Pretriangulated B] [IsTriangulated B]
    {C : Type u₃} [Category.{v₃} C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ i : ℤ, (shiftFunctor C i).Additive] [Pretriangulated C] [IsTriangulated C]
    {ι κ : Type*} (T : ι → Triangle A) (U : κ → Triangle B) (Q : ObjectProperty C)
    {A' B' D : Type*} [Category* A'] [Category* B'] [Category* D]
    (LA : A ⥤ A') [LA.IsLocalization (BandLocalization.denominatorArrows T)]
    (LB : B ⥤ B') [LB.IsLocalization (BandLocalization.denominatorArrows U)]
    (LC : C ⥤ D) [LC.IsLocalization (thick Q).trW] where
  /-- The underlying band-appending bifunctor before localization. -/
  append : A × B ⥤ C
  /-- Product of the two denominator arrow classes is inverted after target
  localization. -/
  invertsProd :
    ((BandLocalization.denominatorArrows T).prod
      (BandLocalization.denominatorArrows U)).IsInvertedBy (append ⋙ LC)

namespace LocalizedBandAppending

variable {A : Type u₁} [Category.{v₁} A] [HasZeroObject A] [HasShift A ℤ]
  [Preadditive A] [∀ i : ℤ, (shiftFunctor A i).Additive] [Pretriangulated A] [IsTriangulated A]
  {B : Type u₂} [Category.{v₂} B] [HasZeroObject B] [HasShift B ℤ]
  [Preadditive B] [∀ i : ℤ, (shiftFunctor B i).Additive] [Pretriangulated B] [IsTriangulated B]
  {C : Type u₃} [Category.{v₃} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ i : ℤ, (shiftFunctor C i).Additive] [Pretriangulated C] [IsTriangulated C]
  {ι κ : Type*} {T : ι → Triangle A} {U : κ → Triangle B} {Q : ObjectProperty C}
  {A' B' D : Type*} [Category* A'] [Category* B'] [Category* D]
  {LA : A ⥤ A'} [LA.IsLocalization (BandLocalization.denominatorArrows T)]
  {LB : B ⥤ B'} [LB.IsLocalization (BandLocalization.denominatorArrows U)]
  {LC : C ⥤ D} [LC.IsLocalization (thick Q).trW]

/-- Construct a `LocalizedBandAppending` package from slot-wise denominator checks on
arbitrary fixed objects in the opposite slot (F l.3151–3154, 3185–3193). -/
def ofSlotChecks (F : A × B ⥤ C)
    [∀ b : B, (Prod.sectL A b ⋙ F).CommShift ℤ]
    [∀ b : B, (Prod.sectL A b ⋙ F).IsTriangulated]
    [∀ a : A, (Prod.sectR a B ⋙ F).CommShift ℤ]
    [∀ a : A, (Prod.sectR a B ⋙ F).IsTriangulated]
    (hT : ∀ i, T i ∈ distTriang A) (hU : ∀ j, U j ∈ distTriang B)
    (hleft : ∀ (b : B) i, (thick Q).trW (F.map ((T i).mor₁ ×ₘ 𝟙 b)))
    (hright : ∀ (a : A) j, (thick Q).trW (F.map (𝟙 a ×ₘ (U j).mor₁))) :
    LocalizedBandAppending T U Q LA LB LC where
  append := F
  invertsProd := BandLocalization.inverts LC F hT hU hleft hright

/-- Construct a `LocalizedBandAppending` package by checking named denominators only
against thick generators in the opposite slot (F l.3151–3154, 3185–3193). -/
def ofGenerators {ι₀ κ₀ : Type*} {a : ι₀ → A} {b : κ₀ → B} (F : A × B ⥤ C)
    [∀ y : B, (Prod.sectL A y ⋙ F).CommShift ℤ]
    [∀ y : B, (Prod.sectL A y ⋙ F).IsTriangulated]
    [∀ x : A, (Prod.sectR x B ⋙ F).CommShift ℤ]
    [∀ x : A, (Prod.sectR x B ⋙ F).IsTriangulated]
    (hT : ∀ i, T i ∈ distTriang A) (hU : ∀ j, U j ∈ distTriang B)
    (ha : ∀ x, thick (ObjectProperty.ofObj a) x)
    (hb : ∀ y, thick (ObjectProperty.ofObj b) y)
    (hleft : ∀ j i, (thick Q).trW (F.map ((T i).mor₁ ×ₘ 𝟙 (b j))))
    (hright : ∀ i j, (thick Q).trW (F.map (𝟙 (a i) ×ₘ (U j).mor₁))) :
    LocalizedBandAppending T U Q LA LB LC where
  append := F
  invertsProd := BandLocalization.inverts_of_generators LC F hT hU ha hb hleft hright

/-- Construct a `LocalizedBandAppending` package when sweep placement identifies each
generator-slot denominator image with a named target denominator (F l.3185–3188). -/
def ofPlacement {ι₀ κ₀ η : Type*} {a : ι₀ → A} {b : κ₀ → B} {V : η → Triangle C}
    (L' : C ⥤ D) [L'.IsLocalization (BandLocalization.denominatorArrows V)]
    (F : A × B ⥤ C)
    [∀ y : B, (Prod.sectL A y ⋙ F).CommShift ℤ]
    [∀ y : B, (Prod.sectL A y ⋙ F).IsTriangulated]
    [∀ x : A, (Prod.sectR x B ⋙ F).CommShift ℤ]
    [∀ x : A, (Prod.sectR x B ⋙ F).IsTriangulated]
    (hT : ∀ i, T i ∈ distTriang A) (hU : ∀ j, U j ∈ distTriang B)
    (hV : ∀ k, V k ∈ distTriang C)
    (ha : ∀ x, thick (ObjectProperty.ofObj a) x)
    (hb : ∀ y, thick (ObjectProperty.ofObj b) y)
    (hleft : ∀ j i,
      ∃ k, Nonempty (Arrow.mk (F.map ((T i).mor₁ ×ₘ 𝟙 (b j))) ≅ Arrow.mk (V k).mor₁))
    (hright : ∀ i j,
      ∃ k, Nonempty (Arrow.mk (F.map (𝟙 (a i) ×ₘ (U j).mor₁)) ≅ Arrow.mk (V k).mor₁)) :
    LocalizedBandAppending T U (ObjectProperty.ofObj fun k => (V k).obj₃) LA LB L' where
  append := F
  invertsProd := BandLocalization.inverts_of_placement F L' hT hU hV ha hb hleft hright

variable (P : LocalizedBandAppending T U Q LA LB LC)

/-- The descended band-appending functor on the product of Verdier quotients
(F l.3185–3193). -/
def descendedFunctor : A' × B' ⥤ D :=
  BandLocalization.descend LA LB P.invertsProd

/-- Factorization isomorphism identifying the descended functor on original objects
(F l.3185–3193). -/
def descendedFac : LA.prod LB ⋙ P.descendedFunctor ≅ P.append ⋙ LC :=
  BandLocalization.descendFac LA LB P.invertsProd

/-- Extension of the descended band-appending functor to the Karoubi completions
(F l.3151–3153). -/
def karoubiFunctor : Karoubi A' × Karoubi B' ⥤ Karoubi D :=
  (BandLocalization.completion A' B' D).obj P.descendedFunctor

/-- Compatibility of the Karoubi-completed appending functor with the canonical
inclusions `toKaroubi` (F l.3151–3153, 3185–3188). -/
def karoubiFac :
    (toKaroubi A').prod (toKaroubi B') ⋙ P.karoubiFunctor ≅
      P.descendedFunctor ⋙ toKaroubi D :=
  BandLocalization.completionFac A' B' D P.descendedFunctor

/-- Canonical isomorphism identifying the product of two functor composites with the
composite of the product functors. -/
def prodCompIso {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Type*}
    [Category* X₁] [Category* X₂] [Category* Y₁] [Category* Y₂] [Category* Z₁] [Category* Z₂]
    (F₁ : X₁ ⥤ Y₁) (F₂ : X₂ ⥤ Y₂) (G₁ : Y₁ ⥤ Z₁) (G₂ : Y₂ ⥤ Z₂) :
    (F₁ ⋙ G₁).prod (F₂ ⋙ G₂) ≅ F₁.prod F₂ ⋙ G₁.prod G₂ :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by simp)

/-- Full factorization isomorphism comparing raw band appending directly with its
Karoubi-completed Verdier localization (F l.3151–3153, 3185–3193). -/
def totalKaroubiFac :
    (LA ⋙ toKaroubi A').prod (LB ⋙ toKaroubi B') ⋙ P.karoubiFunctor ≅
      P.append ⋙ LC ⋙ toKaroubi D :=
  Functor.isoWhiskerRight (prodCompIso LA LB (toKaroubi A') (toKaroubi B')) P.karoubiFunctor ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (LA.prod LB) P.karoubiFac ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight P.descendedFac (toKaroubi D) ≪≫
    Functor.associator _ _ _

/-- Descend a natural comparison between two localized band-appending operations all
the way to their Karoubi completions (F l.3188–3193). -/
def descendComparisonKaroubi {P₁ P₂ : LocalizedBandAppending T U Q LA LB LC}
    (τ : P₁.append ⋙ LC ⟶ P₂.append ⋙ LC) :
    P₁.karoubiFunctor ⟶ P₂.karoubiFunctor :=
  (BandLocalization.completion A' B' D).map
    (BandLocalization.descendNatTrans LA LB P₁.invertsProd P₂.invertsProd τ)

/-- Descending the identity comparison to Karoubi completions gives the identity
(F l.3188–3193). -/
theorem descendComparisonKaroubi_id :
    descendComparisonKaroubi (P₁ := P) (P₂ := P) (𝟙 (P.append ⋙ LC)) = 𝟙 P.karoubiFunctor := by
  unfold descendComparisonKaroubi
  rw [BandLocalization.descendNatTrans_id]
  exact (BandLocalization.completion A' B' D).map_id P.descendedFunctor

/-- Descending composite comparisons to Karoubi completions respects composition
(F l.3188–3193). -/
theorem descendComparisonKaroubi_comp {P₁ P₂ P₃ : LocalizedBandAppending T U Q LA LB LC}
    (τ : P₁.append ⋙ LC ⟶ P₂.append ⋙ LC) (σ : P₂.append ⋙ LC ⟶ P₃.append ⋙ LC) :
    descendComparisonKaroubi τ ≫ descendComparisonKaroubi σ =
      descendComparisonKaroubi (τ ≫ σ) :=
  ((BandLocalization.completion A' B' D).map_comp
    (BandLocalization.descendNatTrans LA LB P₁.invertsProd P₂.invertsProd τ)
    (BandLocalization.descendNatTrans LA LB P₂.invertsProd P₃.invertsProd σ)).symm.trans
    (congrArg (BandLocalization.completion A' B' D).map
      (BandLocalization.descendNatTrans_comp LA LB P₁.invertsProd P₂.invertsProd P₃.invertsProd
        τ σ))

/-- A natural isomorphism between two localized band-appending operations descends to
a natural isomorphism between their Karoubi-completed functors (F l.3188–3192). -/
def descendIsoKaroubi {P₁ P₂ : LocalizedBandAppending T U Q LA LB LC}
    (e : P₁.append ⋙ LC ≅ P₂.append ⋙ LC) :
    P₁.karoubiFunctor ≅ P₂.karoubiFunctor :=
  (BandLocalization.completion A' B' D).mapIso
    (BandLocalization.descendNatIso LA LB P₁.invertsProd P₂.invertsProd e)

end LocalizedBandAppending

end LocalizedAppending

section TuplePlacement

open DGCat GComplex TensorProduct

variable {k : Type} [Field k] {C D E : DGCat k}

/-- A joint tensor dg functor full on the cohomology Hom between two specified
endpoint pairs (F l.2748–2755, 3163–3169). -/
structure BandTuplePlacement (J : DGFunctor (C.tensor D) E) (p q : C.Obj × D.Obj) where
  /-- Fullness of the joint placement on the cohomology Hom between `p` and `q`. -/
  covers : Function.Surjective (J.map p q).mapH

namespace BandTuplePlacement

variable {J : DGFunctor (C.tensor D) E} {p q : C.Obj × D.Obj}

/-- Fullness of `J` on cohomology implies surjectivity of the Künneth-composed tensor
placement `placeTensorHom` (F l.3163–3169). -/
theorem placeTensorHom_surjective (B : BandTuplePlacement J p q) :
    Function.Surjective (J.placeTensorHom p q) :=
  (J.placeTensorHom_surjective_iff p q).mpr B.covers

/-- For an even source class `u`, arbitrary target class `v`, and fixed spectator class
`z`, tensoring with `z` followed by `placeTensorHom` intertwines the active and
jointly placed end differences (F l.2750–2756, 3163–3169). -/
theorem endDifference_intertwine (J : DGFunctor (C.tensor D) E) (p q : C.Obj × D.Obj)
    {u : (C.Hom p.1 p.1).H} {h j : ℤ}
    (hu : u ∈ (C.Hom p.1 p.1).Hdeg h j) (even : Even h)
    (v : (C.Hom q.1 q.1).H) (z : (D.Hom p.2 q.2).H) :
    let f : Module.End k (C.Hom p.1 q.1).H :=
      (C.comp p.1 q.1 q.1).mapH₂ v - (C.comp p.1 p.1 q.1).mapH₂.flip u
    let U := (J.map p p).mapH ((inrIdHom C D _ _ p.2).mapH u)
    let V := (J.map q q).mapH ((inrIdHom C D _ _ q.2).mapH v)
    let g : Module.End k (E.Hom (J.obj p) (J.obj q)).H :=
      (E.comp (J.obj p) (J.obj q) (J.obj q)).mapH₂ V -
        (E.comp (J.obj p) (J.obj p) (J.obj q)).mapH₂.flip U
    Function.Semiconj (fun y => J.placeTensorHom p q (y ⊗ₜ[k] z)) f g := by
  intro f U V g y
  simp only [f, g, U, V, LinearMap.sub_apply, LinearMap.flip_apply, TensorProduct.sub_tmul,
    map_sub, J.placeTensorHom_target, J.placeTensorHom_source p q hu even]

/-- Local nilpotence of an active end difference transfers across a full joint
placement (F l.2753–2756, 2779–2786, 3163–3169). -/
theorem placedEnd_locallyNilpotent (B : BandTuplePlacement J p q)
    {u : (C.Hom p.1 p.1).H} {h j : ℤ}
    (hu : u ∈ (C.Hom p.1 p.1).Hdeg h j) (even : Even h) (v : (C.Hom q.1 q.1).H)
    (nilp : ∀ y, ∃ n : ℕ, (((C.comp p.1 q.1 q.1).mapH₂ v -
      (C.comp p.1 p.1 q.1).mapH₂.flip u) ^ n) y = 0) :
    let U := (J.map p p).mapH ((inrIdHom C D _ _ p.2).mapH u)
    let V := (J.map q q).mapH ((inrIdHom C D _ _ q.2).mapH v)
    ∀ x, ∃ n : ℕ, (((E.comp (J.obj p) (J.obj q) (J.obj q)).mapH₂ V -
      (E.comp (J.obj p) (J.obj p) (J.obj q)).mapH₂.flip U) ^ n) x = 0 :=
  J.placed_end_nilpotent p q hu even v B.covers nilp

/-- Bridging `CentralBarHomotopy` and `BandSlideTuple`: placing a central element of
`C` at the two endpoints of a full joint placement yields strictly commuting end
actions on the entire placed Hom cohomology (F l.2750–2756, 3163–3169, 3781–3787). -/
theorem placedEnd_central_eq (B : BandTuplePlacement J p q)
    (c : C.CentralElement) (x : (E.Hom (J.obj p) (J.obj q)).H) :
    let u := (C.Hom p.1 p.1).cls (c.z p.1) (c.d_z p.1)
    let v := (C.Hom q.1 q.1).cls (c.z q.1) (c.d_z q.1)
    let U := (J.map p p).mapH ((inrIdHom C D _ _ p.2).mapH u)
    let V := (J.map q q).mapH ((inrIdHom C D _ _ q.2).mapH v)
    (E.comp (J.obj p) (J.obj q) (J.obj q)).mapH₂ V x =
      (E.comp (J.obj p) (J.obj p) (J.obj q)).mapH₂ x U := by
  intro u v U V
  have hu : u ∈ (C.Hom p.1 p.1).Hdeg 0 0 := (C.Hom p.1 p.1).cls_mem_Hdeg (c.d_z p.1) (c.z_mem p.1)
  have hact : ∀ y : (C.Hom p.1 q.1).H,
      ((C.comp p.1 q.1 q.1).mapH₂ v - (C.comp p.1 p.1 q.1).mapH₂.flip u) y = 0 := by
    intro y
    obtain ⟨y', hy', rfl⟩ := GComplex.exists_cls y
    simp only [LinearMap.sub_apply, LinearMap.flip_apply, u, v, Hom.mapH₂_cls, sub_eq_zero]
    exact GComplex.cls_congr _ _ _ (c.comm p.1 q.1 y')
  obtain ⟨w, rfl⟩ := B.placeTensorHom_surjective x
  refine sub_eq_zero.mp ?_
  change ((E.comp (J.obj p) (J.obj q) (J.obj q)).mapH₂ V -
    (E.comp (J.obj p) (J.obj p) (J.obj q)).mapH₂.flip U) (J.placeTensorHom p q w) = 0
  refine TensorProduct.inductionOn w ?_ ?_
  · intro y z
    have hsemi := endDifference_intertwine J p q hu ⟨0, rfl⟩ v z y
    exact (hsemi.symm.trans
      (congrArg (fun a => J.placeTensorHom p q (a ⊗ₜ[k] z)) (hact y))).trans
      (by rw [TensorProduct.zero_tmul, map_zero])
  · intro a b ha hb
    simp only [map_add, ha, hb, add_zero]

end BandTuplePlacement

end TuplePlacement

/-! ## 2. Central bar homotopy and nilpotent bar-layer contraction -/

section BarLayerNilpotence

open DGCat GComplex Strict

variable {k : Type} [Field k] {C : DGCat k}

/-- Length-preserving bar endomorphism certified on every internal length layer by
pure closed-string power bounds (F l.2748–2756, 2770–2786). -/
structure BarLayerNilpotencePackage (M : C.RightModule) (L : C.LeftModule)
    (f : Module.End k (barTensor M L).V) where
  /-- The operator preserves the bar length filtration. -/
  preservesLength : PreservesLengthLinear M L f
  /-- The operator commutes with the total bar differential. -/
  comm : ∀ x, f ((barTensor M L).d x) = (barTensor M L).d (f x)
  /-- On every length layer, every pure closed string bounds after some power. -/
  stringBounds : ∀ n, ClosedStringPowerBounds M L n (barTopLinear M L f n)

namespace BarLayerNilpotencePackage

variable {M : C.RightModule} {L : C.LeftModule} {f : Module.End k (barTensor M L).V}

/-- Every internal cycle in length layer `n` bounds after a cycle-dependent power of the
induced top-layer operator (F l.2770–2786). -/
theorem layer_primitives (P : BarLayerNilpotencePackage M L f)
    (n : ℕ) (v : (barLayer M L n).V) (hv : (barLayer M L n).d v = 0) :
    ∃ j : ℕ, ∃ h, (barLayer M L n).d h = (barTopLinear M L f n ^ j) v :=
  barLayer_primitive_of_closed_string_powers M L n _
    (barTopLinear_d M L f P.preservesLength P.comm n) (P.stringBounds n) v hv

/-- Pure closed-string power bounds on every internal layer force local nilpotence on
the full bar total cohomology (F l.2748–2756, 2770–2786). -/
theorem totalH_locallyNilpotent (P : BarLayerNilpotencePackage M L f)
    (ξ : (barTensor M L).H) :
    ∃ j : ℕ, (mapTotalH f P.comm ^ j) ξ = 0 :=
  barEnd_of_layer_primitives M L f P.preservesLength P.comm P.layer_primitives ξ

end BarLayerNilpotencePackage

/-- On a marked excision face, a `BarLayerNilpotencePackage` for the cut end difference
certifies local nilpotence of the face end difference on all face cohomology classes
(F l.2748–2756, 2770–2786). -/
theorem faceEnd_locallyNilpotent_of_package {X : ClosedSmooth4} {cut : Cut X}
    {o : X.Orientation} {T : ThomModel} {F : FaceTheory k o cut T}
    {S : cut.Seam} {Col : S.ProductCollar} {E : MarkedExcision F Col}
    {s t : F.Link} (a : MarkedExcision.PageReading E s) (b : MarkedExcision.PageReading E t)
    (u : (a.hom a).cocycles) (v : (b.hom b).cocycles)
    (hv : (b.hom b).sgn v.val = v.val)
    (P : BarLayerNilpotencePackage
      (E.negative.homModule (E.negObj a.profile a.negative) (E.negObj b.profile b.negative))
      (E.positive.homModule (E.posObj a.profile a.positive) (E.posObj b.profile b.positive))
      (a.cutEndDifference b u v))
    (x : (F.C.Hom (F.obj s) (F.obj t)).H) :
    let U := a.toFaceH a ((a.hom a).cls u.val u.property)
    let V := b.toFaceH b ((b.hom b).cls v.val v.property)
    let δ : Module.End k (F.C.Hom (F.obj s) (F.obj t)).H :=
      (F.C.comp _ _ _).mapH₂ V - (F.C.comp _ _ _).mapH₂.flip U
    ∃ j : ℕ, (δ ^ j) x = 0 :=
  a.faceEnd_of_closed_string_powers b u v hv P.preservesLength P.stringBounds x

/-- The explicit central-element bar homotopy contracts the difference between the left
and right bar actions to zero already at exponent `1` on total cohomology, providing a
chain-level primitive for every total bar cycle (F l.3781–3787). -/
theorem centralElement_barDifference_contract (z : C.CentralElement)
    (M : C.RightModule) (L : C.LeftModule) :
    (∀ x : (barTensor M L).V, (barTensor M L).d x = 0 →
      (barTensor M L).d (z.barHomotopy M L x) =
        (barMap M (z.leftHom L)).f x - (barMapRight (z.rightHom M) L).f x) ∧
    (barMap M (z.leftHom L)).mapH - (barMapRight (z.rightHom M) L).mapH = 0 := by
  refine ⟨fun x hx => ?_, sub_eq_zero.mpr (z.barMap_mapH_eq M L)⟩
  have h := LinearMap.congr_fun (z.barHomotopy_comm M L) x
  simpa only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, hx, map_zero,
    add_zero] using h

/-- Bilateral cap torsion for an exterior closed action: objectwise local nilpotence
on the incident right-cap or left-cap Hom transfers to the full derived bar through
old objects at every bar length (X l.2238–2242). -/
theorem bilateral_cap_bar_torsion {D : DGCat k}
    (M : C.RightModule) (L : C.LeftModule)
    (P : Bimodule D C) (Q : Bimodule C D) (x : D.Obj)
    (gR : (D.Hom x x).V) (closedR : (D.Hom x x).d gR = 0)
    (killR : ∀ c z, ∃ r : ℕ, (mapTotalH (((P.right c).actR x x).flip gR)
      ((P.right c).closedAction_comm x gR closedR) ^ r) z = 0)
    (gL : (D.Hom x x).V) (closedL : (D.Hom x x).d gL = 0) (evenL : (D.Hom x x).sgn gL = gL)
    (killL : ∀ c μ, ∃ r : ℕ, (mapTotalH ((Q.left c).actL x x gL)
      (LeftModule.evenAction_comm (Q.left c) x gL closedL evenL) ^ r) μ = 0) :
    (∀ ξ : (barTensor M (P.left x)).H,
      ∃ r : ℕ, (mapTotalH ((P.barActR M x x).flip gR) (fun z => by
        simpa only [LinearMap.flip_apply, closedR, map_zero, add_zero] using
          (P.d_barActR M x x z gR).symm) ^ r) ξ = 0) ∧
    (∀ η : ((Q.tensorLeft L).obj x).H,
      ∃ r : ℕ, (mapTotalH ((Q.tensorLeft L).actL x x gL)
        (LeftModule.evenAction_comm (Q.tensorLeft L) x gL closedL evenL) ^ r) η = 0) :=
  ⟨fun ξ => barActR_torsion M P x gR closedR killR ξ,
   fun η => tensorLeft_even_torsion L Q x gL closedL evenL killL η⟩

/-- Chaining `WidthLayerSupport` into `WidthCofiberSupport`: if the exterior scalar
algebra is generated by signed cap coefficients, the relation `u - v` lies in every
first-layer support prime of the smaller bar, and the end difference is locally
nilpotent on `P`, then the scalar reading on the width cofiber lies in every support
prime of the width cofiber (X l.2238–2242). -/
theorem mem_prime_widthCofiber_of_signed_layers {D E : DGCat k} (J : DGFunctor C D)
    (P : Bimodule E D) {a : E.Obj} {b : D.Obj}
    (s : SignedSweepReading (E.Hom a a)) (t : SignedSweepReading (D.Hom b b)) (n : ℤ)
    {R : Type} [CommRing R] [Algebra k R]
    [Module R ((J.widthCofiber P).obj a b).H]
    [Module R (barTensor ((Bimodule.ofFunctor J).right b) ((P.restrictTarget J).left a)).H]
    [IsScalarTower k R
      (barTensor ((Bimodule.ofFunctor J).right b) ((P.restrictTarget J).left a)).H]
    [∀ m, Module R
      (barLayer ((Bimodule.ofFunctor J).right b) ((P.restrictTarget J).left a) m).H]
    [∀ m, IsScalarTower k R
      (barLayer ((Bimodule.ofFunctor J).right b) ((P.restrictTarget J).left a) m).H]
    (gens : Set R) (generate : Algebra.adjoin k gens = ⊤)
    (read : ∀ r ∈ gens,
      SignedSweepReading.IsSignedScalar (P.restrictTarget J) (Bimodule.ofFunctor J) a b r)
    (u v r : R)
    (hu : t.IsLeftScalar (P.restrictTarget J) (Bimodule.ofFunctor J) a b n u)
    (hv : s.IsRightScalar (P.restrictTarget J) (Bimodule.ofFunctor J) a b n v)
    (layers : ∀ m (p : PrimeSpectrum R),
      p ∈ Module.support R
        (barLayer ((Bimodule.ofFunctor J).right b) ((P.restrictTarget J).left a) m).H →
      u - v ∈ p.asIdeal)
    (hP : ∀ x, ∃ i : ℕ, (SignedSweepReading.endDifferenceH s t P n)^[i] x = 0)
    (hr : ∀ z, SignedSweepReading.endDifferenceH s t (J.widthCofiber P) n z = r • z)
    {p : PrimeSpectrum R} (hp : p ∈ Module.support R ((J.widthCofiber P).obj a b).H) :
    r ∈ p.asIdeal :=
  SignedSweepReading.mem_prime_widthCofiber_of_endDifference s t J P n r hr
    (SignedSweepReading.endDifferenceH_tensor_locallyNilpotent_of_layers
      (P.restrictTarget J) (Bimodule.ofFunctor J) s t n gens generate read u v hu hv layers)
    hP hp

end BarLayerNilpotence

/-! ## 3. Dual-number string primes, width-completed Hom, and common residuals -/

section WidthCompletedAndResiduals

set_option maxSynthPendingDepth 12

open CategoryTheory DGCat GComplex GroundBarBalancing Strict TauCeti TensorProduct
open scoped DualNumber

/-- Complete algebraic-support certificate for the canonical dual-number single-vertex
string prime `charPrime stringChar` (F l.3027–3033). -/
structure DualNumberStringWitness (k : Type) [Field k] : Prop where
  /-- The string evaluation prime is maximal in `StringSymbols k`. -/
  isMaximal : (charPrime (stringChar (k := k)).toRingHom).asIdeal.IsMaximal
  /-- The string prime supports the degree-one ground bar homology `VertexH₁ k`. -/
  memVertexSupport :
    letI := Module.compHom (VertexH₁ k) (stringChar (k := k)).toRingHom
    charPrime (stringChar (k := k)).toRingHom ∈ Module.support (StringSymbols k) (VertexH₁ k)
  /-- The string prime supports the derived diagonal vertex term `DiagonalTor₁ k`. -/
  memDiagonalTorSupport :
    letI := Module.compHom (DiagonalTor₁ k) (stringActionMap (k := k)).toRingHom
    charPrime (stringChar (k := k)).toRingHom ∈ Module.support (StringSymbols k) (DiagonalTor₁ k)
  /-- Contraction to the exterior symbol ring recovers `charPrime exteriorChar`. -/
  comapExterior :
    (charPrime (stringChar (k := k)).toRingHom).comap
      (asTensorLeft : ExteriorSymbols k →ₐ[k] StringSymbols k).toRingHom =
      charPrime (exteriorChar (k := k)).toRingHom
  /-- Contraction to the left incident ring supports the left residue cap. -/
  memLeftCapSupport :
    let χ := join (capChar (0 : k)) vertexChar
    letI := Module.compHom k χ.toRingHom
    (charPrime (stringChar (k := k)).toRingHom).comap (leftIncident (k := k)).toRingHom ∈
      Module.support (CapSymbols k ⊗[k] DualNumber k) k
  /-- Contraction to the right incident ring supports the right residue cap. -/
  memRightCapSupport :
    let χ := join vertexChar (capChar (1 : k))
    letI := Module.compHom k χ.toRingHom
    (charPrime (stringChar (k := k)).toRingHom).comap (rightIncident (k := k)).toRingHom ∈
      Module.support (DualNumber k ⊗[k] CapSymbols k) k
  /-- Transporting the length-one class `[ε]` lands on the unit in the residue module. -/
  epsImage :
    (derivedDiagonalH₁ k).toLinearEquiv
      (groundToDiagonalTor ((LinearMap.range (groundD₂ (k := k))).mkQ ε)) = (1 : k)

/-- The canonical dual-number string prime satisfies all support, maximality,
contraction, and diagonal-transport properties over any field (F l.3027–3033). -/
theorem dualNumberStringWitness (k : Type) [Field k] : DualNumberStringWitness k where
  isMaximal := stringPrime_isMaximal
  memVertexSupport := groundStringPrime_support
  memDiagonalTorSupport := stringPrime_support
  comapExterior := stringPrime_comap_exterior
  memLeftCapSupport := stringPrime_comap_left_support
  memRightCapSupport := stringPrime_comap_right_support
  epsImage := groundToDiagonalTor_eps

/-- The transported length-one dual-number generator is nonzero in `DiagonalTor₁ k`
(F l.3027–3033). -/
theorem groundToDiagonalTor_eps_ne_zero (k : Type) [Field k] :
    groundToDiagonalTor ((LinearMap.range (groundD₂ (k := k))).mkQ (ε : DualNumber k)) ≠ 0 := by
  intro h
  have h1 : (1 : k) = 0 :=
    (groundToDiagonalTor_eps (k := k)).symm.trans
      ((congrArg (derivedDiagonalH₁ k).toLinearEquiv h).trans (map_zero _))
  exact one_ne_zero h1

variable {k : Type} [Field k]

/-- Quotient-envelope detection package for width-completed generator Homs
(X l.2224–2228). -/
structure WidthCompletedBarPackage {C D Q : DGCat k} (J : DGFunctor C D) (π : DGFunctor D Q) where
  /-- The old-object inclusion is quasi-fully-faithful. -/
  hJ : J.IsQuasiFullyFaithful
  /-- The quotient functor kills Homs into old objects. -/
  kills : ∀ a c, (Q.Hom (π.obj a) (π.obj (J.obj c))).Acyclic
  /-- The relative augmentation is a quasi-isomorphism on every left quotient cofiber. -/
  induced : ∀ a d, (J.relativeAugApp (π.leftCofiber a) d).QuasiIso

namespace WidthCompletedBarPackage

variable {C D Q : DGCat k} {J : DGFunctor C D} {π : DGFunctor D Q}

/-- Enriched Yoneda isomorphism computing the full Hom complex between perfect
generator modules at quantum shift `q` (X l.2224–2228). -/
def generatorHomIso (a b : D.Obj) (q : ℤ) :
    dgHomComplex k (⟨π.obj a, q⟩ : InternalTranslate Q) ⟨π.obj b, 0⟩ ≅
      dgHomComplex k (widthPerfectGenerator Q ⟨π.obj a, q⟩)
        (widthPerfectGenerator Q ⟨π.obj b, 0⟩) :=
  widthCompletedGeneratorHom Q ⟨π.obj a, q⟩ ⟨π.obj b, 0⟩

/-- Any nonzero homogeneous width-cofiber class prevents exactness at degree `h + q`
in the completed perfect-module generator Hom complex (X l.2224–2228). -/
theorem detectsCofiberClass (W : WidthCompletedBarPackage J π)
    (a b : D.Obj) (h q : ℤ)
    (ξ : ((J.widthCofiber (Bimodule.diagonal D)).obj a b).Hdeg h q) (hξ : ξ ≠ 0) :
    ¬ (dgHomComplex k (widthPerfectGenerator Q ⟨π.obj a, q⟩)
      (widthPerfectGenerator Q ⟨π.obj b, 0⟩)).ExactAt (h + q) :=
  widthCompletedHom_not_exact Q J π W.hJ W.kills W.induced a b h q ξ hξ

/-- The three-object zero-composite word complex has a one-dimensional homology class
at degree `0` (Hom degree `-1`) and is exact in every lower degree (X l.2227). -/
theorem zeroComposite_homology_and_exact (n : ℕ) :
    Nonempty ((ZeroComposite.words k).homology 0 ≅ ModuleCat.of k k) ∧
      (ZeroComposite.words k).ExactAt (n + 1) :=
  ⟨⟨ZeroComposite.oneContractionHomology k⟩, ZeroComposite.exact_below_one_contraction k n⟩

end WidthCompletedBarPackage

/-- Packaged length-two bank-crossing extension obtained from a target deformation
retract that kills the projected length-two face sum (F l.561–576). -/
structure BankCrossingExtensionPackage {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)
    (D E : GComplex k) where
  /-- Prescribed length-zero pair and length-one crossing reading. -/
  reading : FirstBankReading M L D
  /-- Target deformation retract supplying the length-two filler homotopy. -/
  retract : GComplex.DeformationRetract D E
  /-- The projected length-two face sum vanishes in the retract. -/
  projected : ∀ x, retract.project.f (reading.faces x) = 0

namespace BankCrossingExtensionPackage

variable {C : DGCat k} {M : C.RightModule} {L : C.LeftModule} {D E : GComplex k}
  (B : BankCrossingExtensionPackage M L D E)

/-- The extended chain map on the full two-sided bar complex (F l.569–576). -/
def chainMap : GComplex.Hom (barTensor M L) D :=
  (B.reading.placement B.retract).chainMap (B.reading.compatible B.retract B.projected)

/-- The extended chain map agrees with the prescribed readings in lengths `0`, `1`,
uses the retract homotopy in length `2`, and vanishes in lengths `≥ 3` (F l.569–576). -/
theorem chainMap_layers :
    (∀ x, B.chainMap.f (barLayerIncl M L 0 x) = B.reading.pair.f x) ∧
    (∀ x, B.chainMap.f (barLayerIncl M L 1 x) = B.reading.crossing x) ∧
    (∀ x, B.chainMap.f (barLayerIncl M L 2 x) = B.retract.homotopy (B.reading.faces x)) ∧
    (∀ n x, B.chainMap.f (barLayerIncl M L (n + 3) x) = 0) :=
  ⟨fun x => B.reading.total_incl B.retract 0 x,
   fun x => B.reading.total_incl B.retract 1 x,
   fun x => B.reading.total_incl B.retract 2 x,
   fun n x => B.reading.total_incl B.retract (n + 3) x⟩

/-- On a represented collar `L = C.yoneda a`, the extended bar chain map is a
quasi-isomorphism if and only if its restriction to the stationary identity band is a
quasi-isomorphism (F l.567–576). -/
theorem collar_quasiIso_iff {a : C.Obj}
    (B : BankCrossingExtensionPackage M (C.yoneda a) D E) :
    B.chainMap.QuasiIso ↔
      ((B.reading.placement B.retract).atIdentity
        (B.reading.compatible B.retract B.projected)).QuasiIso :=
  (B.reading.placement B.retract).collar_quasiIso_iff (B.reading.compatible B.retract B.projected)

end BankCrossingExtensionPackage

/-- Bridging `CommonResidual` and `CommonDiagonal`: two collar paths that agree after a
quasi-fully-faithful postcomposition admit a common sewing with any separate residual
factor `T`, and therefore share strictness on `C ⊗ T` (F l.245–266, X l.7997–8001). -/
theorem commonResidual_strict_iff {C D E : DGCat k} {F G : DGFunctor C D}
    (T : DGCat k) (Q : DGFunctor D E) (hQ : Q.IsQuasiFullyFaithful)
    (h : F.comp Q = G.comp Q) :
    Nonempty (DGFunctor.CommonSewing (F.tensor (DGFunctor.id T)) (G.tensor (DGFunctor.id T))) ∧
      ((F.tensor (DGFunctor.id T)).IsStrict ↔ (G.tensor (DGFunctor.id T)).IsStrict) :=
  let S := DGFunctor.CommonSewing.ofPostcompEqTensorResidual T Q hQ h
  ⟨⟨S⟩, S.toCommonDiagonal.strict_iff⟩

end WidthCompletedAndResiduals

/-! ## 4. Localized bank marks, Kan-extended cap comparison, and omitted longitude -/

section LocalizedBankMarksAndLongitude

open DGCat GComplex Strict

variable {k : Type} [Field k]

/-- Bundled Kan-extended bank-mark comparison along a localization dg functor `F`:
independent positive and negative target cap maps certified by representable
base-change quasi-isomorphisms (F l.3148–3158, X l.2023–2024, 2241–2242). -/
structure LocalizedBankMarkPackage {C D : DGCat k} (F : DGFunctor C D)
    (M : C.RightModule) (L : C.LeftModule) (N : D.RightModule) (K : D.LeftModule) where
  /-- Comparison from the source positive cap to the restricted target positive cap. -/
  pos : M.Hom (F.restrictRight N)
  /-- Comparison from the source negative cap to the restricted target negative cap. -/
  neg : L.Hom (F.restrictLeft K)
  /-- Base-change quasi-isomorphism for the positive cap against all target left modules. -/
  posBaseChange : ∀ T : D.LeftModule,
    (F.pushBarTensor pos (L₂ := T) (F.restrictLeftIdentity T)).QuasiIso
  /-- Base-change quasi-isomorphism for the negative cap against all target right modules. -/
  negBaseChange : ∀ T : D.RightModule,
    (F.pushBarTensor (M₂ := T) (F.restrictRightIdentity T) neg).QuasiIso

namespace LocalizedBankMarkPackage

variable {C D : DGCat k} {F : DGFunctor C D}
  {M : C.RightModule} {L : C.LeftModule} {N : D.RightModule} {K : D.LeftModule}
  (P : LocalizedBankMarkPackage F M L N K)

/-- Both representable bank tests are quasi-isomorphisms at every localized object
(F l.3148–3158, X l.2023–2024). -/
theorem bankTests_quasiIso (d : D.Obj) :
    (F.posBankTest P.pos d).QuasiIso ∧ (F.negBankTest P.neg d).QuasiIso :=
  F.bankTests_quasiIso P.pos P.neg P.posBaseChange P.negBaseChange d

/-- The representable bank tests coincide componentwise with the canonical strict
positive and negative cap augmentations (F l.3148–3158, X l.2241–2242). -/
theorem bankTests_eq_canonical (d : D.Obj) :
    F.posBankTest P.pos d = (CutBaseChange.residueAug F P.pos).app d ∧
      F.negBankTest P.neg d = (F.inducedAug L K P.neg).app d :=
  ⟨F.posBankTest_eq P.pos d, F.negBankTest_eq P.neg d⟩

/-- The certified bank-mark package induces a quasi-isomorphism on the paired width
cofiber for any old-object inclusion `J : Old ⥤ D` (X l.2225–2228, 2241–2242). -/
theorem widthCofiber_mapCaps_quasiIso {Old : DGCat k} (J : DGFunctor Old D) :
    ((J.widthCofiber (Bimodule.diagonal D)).mapCaps
      (CutBaseChange.residueAug F P.pos) (F.inducedAug L K P.neg)).QuasiIso :=
  F.widthCofiber_bankTests J P.pos P.neg
    (fun d => (P.bankTests_quasiIso d).1) (fun d => (P.bankTests_quasiIso d).2)

/-- Evaluating the pushforward bar tensor on a length-zero pair agrees with pairing the
two representable bank tests on the localized bank classes (F l.275–280, X l.2023–2024). -/
theorem pushBarTensor_eq_testedPair (a : C.Obj) (x : (M.obj a).H) (y : (L.obj a).H) :
    (F.pushBarTensor P.pos P.neg).mapH ((barPair M L a).mapH₂ x y) =
      (barPair N K (F.obj a)).mapH₂ ((F.posBankTest P.pos _).mapH (F.posBankClass a x))
        ((F.negBankTest P.neg _).mapH (F.negBankClass a y)) :=
  F.pushBarTensor_bankTests P.pos P.neg a x y

/-- Kan reassociation along `derivedChangeOfRings` transports a localized length-zero
bank pair back to the original negative bank paired with the induced positive bank
(F l.275–280, X l.2241–2242). -/
theorem kanReassociate_bankClasses (a : C.Obj) (x : (M.obj a).H) (y : (L.obj a).H) :
    (F.derivedChangeOfRings (F.induceRight M) L).mapH
      ((barPair (F.induceRight M) (F.induceLeft L) (F.obj a)).mapH₂
        (F.posBankClass a x) (F.negBankClass a y)) =
      (barPair (F.restrictRight (F.induceRight M)) L a).mapH₂ (F.posBankClass a x) y :=
  F.derivedChangeOfRings_bankClasses M L a x y

end LocalizedBankMarkPackage

/-- Direct cut-order cap-testing bridge for a marked cut and transverse filling:
combines Kan reassociation of the cut-order localized pair with the representable bank
tests of a `LocalizedBankMarkPackage` (F l.275–280, 692–698, X l.2023–2024, 2241–2242). -/
theorem cutOrder_bankMark_bridge {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
    {T : ThomModel} {face : FaceTheory k o cut T} {L : LasagnaTheory k}
    (caps : MarkedCutCaps k L face) {D : DGCat k} (loc : DGFunctor face.C D)
    {N : D.RightModule} {K : D.LeftModule}
    (P : LocalizedBankMarkPackage loc caps.pos caps.neg N K)
    (f : Filling L.algebra.H X o (SurfaceData.empty X))
    (h : f.TransverseAt cut)
    (lift : FramedLift T (f.surface.pullback (Subtype.val : f.Exterior → X))) :
    let t := CutTangle.ofFilling h lift
    let pos := caps.markPos t (f.restrictBank h .pos) (f.restrictBankLift h T lift .pos)
      (Filling.BankRestriction.restrict_matches h lift .pos)
    let neg := caps.markNeg t (f.restrictBank h .neg) (f.restrictBankLift h T lift .neg)
      (Filling.BankRestriction.restrict_matches h lift .neg)
    (loc.derivedChangeOfRings (loc.induceRight caps.pos) caps.neg).mapH
      (caps.localizedPairInCutOrder loc f h lift) =
        (barPair _ caps.neg (face.obj t)).mapH₂ (loc.posBankClass _ pos) neg ∧
    (loc.pushBarTensor P.pos P.neg).mapH ((barPair caps.pos caps.neg (face.obj t)).mapH₂ pos neg) =
      (barPair N K (loc.obj (face.obj t))).mapH₂
        ((loc.posBankTest P.pos _).mapH (loc.posBankClass _ pos))
        ((loc.negBankTest P.neg _).mapH (loc.negBankClass _ neg)) :=
  ⟨caps.localizedPairInCutOrder_test loc f h lift,
   P.pushBarTensor_eq_testedPair (face.obj (CutTangle.ofFilling h lift)) _ _⟩

/-- Combined torus-cap and width-cofiber bridge for a `ClosedEvaluation`: certifies
both the width-cofiber cap quasi-isomorphism and exact evaluation of every positive
torus-pair filling through the localized bank tests (X l.269–272, 2225–2228, 8162–8171). -/
theorem closedEvaluation_torus_and_widthCofiber_bridge {L : LasagnaTheory k}
    {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
    (E : ClosedEvaluation k L X o cut) {D Old : DGCat k}
    (loc : DGFunctor E.face.C D) (J : DGFunctor Old D)
    {M : D.RightModule} {N : D.LeftModule}
    (P : LocalizedBankMarkPackage loc E.capPos E.capNeg M N)
    (cap : TorusCap X) (side : ∀ p, 0 < cut.f (cap.ι p)) (j : ℕ) :
    let a := E.face.vacObj
    let x := (E.capPos.obj a).cls (E.torusPos cap side j) (E.torusPos_closed cap side j)
    let y := (E.capNeg.obj a).cls E.emptyNeg E.emptyNeg_closed
    ((J.widthCofiber (Bimodule.diagonal D)).mapCaps
      (CutBaseChange.residueAug loc P.pos) (loc.inducedAug E.capNeg N P.neg)).QuasiIso ∧
    (loc.pushBarTensor P.pos P.neg).mapH (E.fromLasagna (L.torusPairs X o cap j)) =
      (barPair M N (loc.obj a)).mapH₂ ((loc.posBankTest P.pos _).mapH (loc.posBankClass a x))
        ((loc.negBankTest P.neg _).mapH (loc.negBankClass a y)) :=
  ⟨P.widthCofiber_mapCaps_quasiIso J, E.torusPairs_bankTests loc P.pos P.neg cap side j⟩

open Set Annular.MeridionalCut
open scoped unitInterval

/-- A longitudinal wire section into a topological space `W` projecting with degree one
to the circle along the omitted page-disk longitude (F l.2712–2717, 2770–2772). -/
structure OmittedLongitudeSection (W : Type) [TopologicalSpace W] where
  /-- Longitudinal projection to the circle. -/
  longitude : C(W, Circle)
  /-- Longitudinal wire embedding. -/
  wire : C(Circle, W)
  /-- Section identity ensuring degree one along the wire. -/
  sectionEq : ∀ z, longitude (wire z) = z

namespace OmittedLongitudeSection

variable {W : Type} [TopologicalSpace W] (S : OmittedLongitudeSection W)

/-- A longitudinal wire section cannot be absorbed into a single simply-connected
input region (F l.2712–2717, 2770–2772). -/
theorem not_in_simplyConnected (U : Set W) [SimplyConnectedSpace U] :
    ¬ range S.wire ⊆ U :=
  PageDisk.longitude_not_in_aperture S.longitude S.wire S.sectionEq U

/-- For any finite disjoint collection of closed simply-connected ball inputs, the
longitudinal wire retains a point in the exterior (F l.354–368, 2770–2772). -/
theorem meets_exterior {J : Type} [Finite J] (U : J → Set W)
    [∀ j, SimplyConnectedSpace (U j)] (closed : ∀ j, IsClosed (U j))
    (disj : Pairwise (fun i j => Disjoint (U i) (U j))) :
    ∃ z, ∀ j, S.wire z ∉ U j :=
  PageDisk.longitude_meets_exterior S.longitude S.wire S.sectionEq U closed disj

/-- The canonical longitudinal wire section of a fixed disk point `a` at movie time `t`
in `I × SolidTorus` (F l.2704–2714, 2770–2772). -/
def coreWire (t : I) (a : Disk) : OmittedLongitudeSection (I × SolidTorus) where
  longitude := ⟨fun w => w.2.1, continuous_fst.comp continuous_snd⟩
  wire := ⟨fun z => (t, z, a), continuous_const.prodMk (continuous_id.prodMk continuous_const)⟩
  sectionEq _ := rfl

/-- Both longitudinal wires of the oppositely oriented two-foot core cylinder survive
in the retained exterior at every movie time (F l.2704–2714, 2770–2772, X l.1748–1760). -/
theorem coreCylinder_both_wires_meet_exterior (p q : Disk) (t : I) {J : Type} [Finite J]
    (U : J → Set (I × SolidTorus)) [∀ j, SimplyConnectedSpace (U j)]
    (closed : ∀ j, IsClosed (U j)) (disj : Pairwise (fun i j => Disjoint (U i) (U j))) :
    ∀ a ∈ ({p, q} : Set Disk), ∃ z : Circle,
      (t, z, a) ∈ (coreCylinder p q).carrier ∧ ∀ j, (t, z, a) ∉ U j :=
  PageDisk.coreCylinder_meets_exterior p q t U closed disj

end OmittedLongitudeSection

end LocalizedBankMarksAndLongitude

end ExoticS4.BandSlideLocalizationAssembly
