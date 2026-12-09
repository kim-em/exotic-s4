/- Exchanging distant crossings in the front and back diagrams of the sweep. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalDistant
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SiteState

/-!
# Exchanging distant diagrams

Between two RIII moves of the sweep, an internal crossing passes external crossings on other
strands. This change of cuts has the same entries at matched resolutions of the front and back
diagrams, and it keeps the resolution of each crossing.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv MovieTool Vertical
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C C' : Type}

private theorem tensorIso_hom {D D' : Diagram P k C} {E E' : Diagram P k C'}
    (u : D.complex ≅ D'.complex) (v : E.complex ≅ E'.complex) : (tensorIso u v).hom =
      (DiagramContext.left .hole E).map u.hom ≫ (DiagramContext.right D' .hole).map v.hom := by
  refine Eq.trans ?_ (Pairing.tensorMap_comp FoamCat.tensor u.hom (𝟙 _) (𝟙 _) v.hom)
  rw [Category.comp_id, Category.id_comp]
  rfl

/-- Isomorphisms side by side have the same entries at matched resolutions if both do. -/
theorem tensorIso_sameEntries {D D' D₁ D₁' : Diagram P k C} {E E' E₁ E₁' : Diagram P k C'}
    {m : D.Match D₁} {m' : D'.Match D₁'} {l : E.Match E₁} {l' : E'.Match E₁'}
    {u : D.complex ≅ D'.complex} {u₁ : D₁.complex ≅ D₁'.complex} {v : E.complex ≅ E'.complex}
    {v₁ : E₁.complex ≅ E₁'.complex} (hu : SameEntries m m' u.hom.f u₁.hom.f)
    (hv : SameEntries l l' v.hom.f v₁.hom.f) :
    SameEntries (m.tensor l) (m'.tensor l') (tensorIso u v).hom.f (tensorIso u₁ v₁).hom.f := by
  rw [tensorIso_hom, tensorIso_hom]
  exact (hu.map (.left .hole l)).comp (hv.map (.right m' .hole))

/-- Isomorphisms side by side keep labels of both resolutions. -/
theorem tensorIso_preserves {D D' : Diagram P k C} {E E' : Diagram P k C'}
    {u : D.complex ≅ D'.complex} {v : E.complex ≅ E'.complex} {T U : Type*}
    {s : D.complex.X.ι → T} {s' : D'.complex.X.ι → T} {t : E.complex.X.ι → U}
    {t' : E'.complex.X.ι → U} (hu : Preserves s s' u.hom.f) (hv : Preserves t t' v.hom.f) :
    Preserves (fun i : D.complex.X.ι × E.complex.X.ι => (s i.1, t i.2))
      (fun i : D'.complex.X.ι × E'.complex.X.ι => (s' i.1, t' i.2)) (tensorIso u v).hom.f :=
  Preserves.tensor FoamCat.tensor hu hv

/-- The interchange keeps the resolutions of the four diagrams. -/
theorem interchange_preserves_all (s : C → Bool) (t : C' → Bool) (A A' : Diagram P k C)
    (B B' : Diagram P k C') {T : Type*}
    (g : (A.complex.X.ι × A'.complex.X.ι) × (B.complex.X.ι × B'.complex.X.ι) → T) :
    Preserves (fun i : (A.complex.X.ι × B.complex.X.ι) × (A'.complex.X.ι × B'.complex.X.ι) =>
      g ((i.1.1, i.2.1), (i.1.2, i.2.2))) g (interchange s t A B A' B').hom.f :=
  (preserves_recut (interchangeRecut s t A B A' B') (fun _ => rfl)).comp
    (preserves_signs ((stack s A A').tensor (stack t B B')).complex.X (koszul s t A B A' B') g)

/-- The inverse of an isomorphism which keeps labels keeps them. -/
theorem iso_inv_preserves {X Y : Cx (FoamCat P k C)} {T : Type*} {x : X.X.ι → T}
    {y : Y.X.ι → T} {u : X ≅ Y} (h : Preserves x y u.hom.f) : Preserves y x u.inv.f :=
  h.inverse (congrArg Cx.Hom.f u.hom_inv_id) (congrArg Cx.Hom.f u.inv_hom_id)

variable [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] (s : C → Bool) (t : C' → Bool)

theorem leftAbove_sameEntries {A A' : Diagram P k C} {B B' : Diagram P k C'} (a : A.Match A')
    (b : B.Match B') :
    SameEntries (stackMatch (Sum.elim s t) (a.tensor (.refl strandsDiagram))
        (Diagram.Match.tensor (.refl strandsDiagram) b)) (a.tensor b)
      (leftAbove s t A B).hom.f (leftAbove s t A' B').hom.f := by
  have h₁ : SameEntries _ _ (interchange s t A strandsDiagram strandsDiagram B).hom.f
      (interchange s t A' strandsDiagram strandsDiagram B').hom.f :=
    pullback_interchange s t a (.refl _) (.refl _) b (.refl _) (.refl _)
  have h₂ : SameEntries _ _ (unitBelow s A).iso.hom.f (unitBelow s A').iso.hom.f :=
    pullback_unitBelow s a
  have h₃ : SameEntries _ _ (unitAbove t B).iso.hom.f (unitAbove t B').iso.hom.f :=
    pullback_unitAbove t b
  exact h₁.comp (tensorIso_sameEntries h₂ h₃).inv

theorem leftBelow_sameEntries {A A' : Diagram P k C} {B B' : Diagram P k C'} (a : A.Match A')
    (b : B.Match B') (ha : a.SameParity) (hb : b.SameParity) :
    SameEntries (stackMatch (Sum.elim s t) (Diagram.Match.tensor (.refl strandsDiagram) b)
        (a.tensor (.refl strandsDiagram))) (a.tensor b)
      (leftBelow s t A B).hom.f (leftBelow s t A' B').hom.f := by
  have h₁ : SameEntries _ _ (interchange s t strandsDiagram B A strandsDiagram).hom.f
      (interchange s t strandsDiagram B' A' strandsDiagram).hom.f :=
    pullback_interchange s t (.refl _) b a (.refl _) hb ha
  have h₂ : SameEntries _ _ (unitAbove s A).iso.hom.f (unitAbove s A').iso.hom.f :=
    pullback_unitAbove s a
  have h₃ : SameEntries _ _ (unitBelow t B).iso.hom.f (unitBelow t B').iso.hom.f :=
    pullback_unitBelow t b
  exact h₁.comp (tensorIso_sameEntries h₂ h₃).inv

/-- Exchanging distant diagrams has the same entries at matched resolutions. -/
theorem distant_sameEntries {A A' : Diagram P k C} {B B' : Diagram P k C'} (a : A.Match A')
    (b : B.Match B') (ha : a.SameParity) (hb : b.SameParity) :
    SameEntries (stackMatch (Sum.elim s t) (a.tensor (.refl strandsDiagram))
        (Diagram.Match.tensor (.refl strandsDiagram) b))
      (stackMatch (Sum.elim s t) (Diagram.Match.tensor (.refl strandsDiagram) b)
        (a.tensor (.refl strandsDiagram)))
      (distant s t A B).hom.f (distant s t A' B').hom.f :=
  (leftAbove_sameEntries s t a b).comp (leftBelow_sameEntries s t a b ha hb).inv

/-- Exchanging distant diagrams keeps both resolutions. -/
theorem distant_preserves (A : Diagram P k C) (B : Diagram P k C') :
    Preserves (fun i : (A.complex.X.ι × Unit) × (Unit × B.complex.X.ι) => (i.1.1, i.2.2))
      (fun i : (Unit × B.complex.X.ι) × (A.complex.X.ι × Unit) => (i.2.1, i.1.2))
      (distant s t A B).hom.f := by
  have a₁ : Preserves id (fun i : A.complex.X.ι × Unit => i.1) (unitBelow s A).iso.hom.f :=
    preserves_recut (unitBelow s A) fun _ => rfl
  have a₂ : Preserves id (fun i : Unit × A.complex.X.ι => i.2) (unitAbove s A).iso.hom.f :=
    preserves_recut (unitAbove s A) fun _ => rfl
  have b₁ : Preserves id (fun i : Unit × B.complex.X.ι => i.2) (unitAbove t B).iso.hom.f :=
    preserves_recut (unitAbove t B) fun _ => rfl
  have b₂ : Preserves id (fun i : B.complex.X.ι × Unit => i.1) (unitBelow t B).iso.hom.f :=
    preserves_recut (unitBelow t B) fun _ => rfl
  have h₁ : Preserves (fun i : (A.complex.X.ι × Unit) × (Unit × B.complex.X.ι) => (i.1.1, i.2.2))
      id (leftAbove s t A B).hom.f :=
    (interchange_preserves_all s t A strandsDiagram strandsDiagram B
      fun i => (i.1.1, i.2.2)).comp (iso_inv_preserves (tensorIso_preserves a₁ b₁))
  have h₂ : Preserves (fun i : (Unit × B.complex.X.ι) × (A.complex.X.ι × Unit) => (i.2.1, i.1.2))
      id (leftBelow s t A B).hom.f :=
    (interchange_preserves_all s t strandsDiagram A B strandsDiagram
      fun i => (i.1.2, i.2.1)).comp (iso_inv_preserves (tensorIso_preserves a₂ b₂))
  exact h₁.comp (iso_inv_preserves h₂)

end ExoticS4.Gl2.Tangle.SweepAround
