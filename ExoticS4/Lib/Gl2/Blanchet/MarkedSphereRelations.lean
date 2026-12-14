module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedSurfaceReplacement
public import ExoticS4.Lib.Gl2.Blanchet.WebSphereRelations
public import ExoticS4.Lib.Gl2.Blanchet.ClosedEvalCongr

/-!
# Sphere removal in marked sewings

An added closed facet remains an isolated component in the marked
sewing graph. The old facets keep their ordered attachments and genera
while the sphere contributes its independent trace in any closure
(BHPW (2.6), l.489–494, l.616–627, l.730–747).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace FacetGraph

variable {A B E : Type} {f : E → A} (g : E → B)
  {f' : E → Option A} (hf : ∀ e, f' e = some (f e))

/-- With one additional isolated first-side facet, the sewn components
are the original ones and the isolated facet (BHPW l.489–494, l.597–613). -/
def isolatedLeft : Component f' g ≃ Option (Component f g) where
  toFun := Quot.lift
    (Sum.elim (fun a => a.map (fun a => component f g (.inl a)))
      (fun b => some (component f g (.inr b))))
    (by
      rintro _ _ ⟨e, rfl, rfl⟩
      rw [hf]
      exact congrArg some (component_circle f g e))
  invFun x := Option.elim x (component f' g (.inl none))
    (Quot.lift (component f' g ∘ Sum.map some id) (by
      rintro _ _ ⟨e, rfl, rfl⟩
      simpa only [Function.comp_apply, Sum.map_inl, Sum.map_inr, id_eq, hf] using
        component_circle f' g e))
  left_inv K := by
    induction K using Quot.ind with
    | mk v => rcases v with (a | b) | b <;> rfl
  right_inv K := by
    cases K with
    | none => rfl
    | some K =>
      induction K using Quot.ind with
      | mk v => cases v <;> rfl

/-- Adding the isolated facet preserves all the old facet representatives
(BHPW l.489–494, l.597–613). -/
theorem isolatedLeft_component (v : A ⊕ B) :
    isolatedLeft g hf (component f' g (Sum.map some id v)) = some (component f g v) := by
  cases v <;> rfl

/-- The old facets in a glued component are exactly the facets in the
corresponding non-isolated component after adding a sphere
(BHPW l.489–494, l.597–613). -/
def isolatedLeftVertex (K : Component f g) :
    Vertex f g K ≃ Vertex f' g ((isolatedLeft g hf).symm (some K)) where
  toFun v := ⟨Sum.map some id v.val, (isolatedLeft g hf).injective (by
    rw [isolatedLeft_component, Equiv.apply_symm_apply, v.property])⟩
  invFun v := by
    have hv := congrArg (isolatedLeft g hf) v.property
    rw [Equiv.apply_symm_apply] at hv
    rcases v with ⟨(a | a) | b, _⟩
    · change none = some K at hv
      cases hv
    · exact ⟨.inl a, Option.some.inj (show some (component f g (.inl a)) = some K from hv)⟩
    · exact ⟨.inr b, Option.some.inj (show some (component f g (.inr b)) = some K from hv)⟩
  left_inv v := by rcases v with ⟨a | b, _⟩ <;> rfl
  right_inv v := by
    have hv := congrArg (isolatedLeft g hf) v.property
    rw [Equiv.apply_symm_apply] at hv
    rcases v with ⟨(a | a) | b, _⟩
    · change none = some K at hv
      cases hv
    · rfl
    · rfl

/-- The isolated facet has just one original facet in its fiber
(BHPW l.489–494, l.597–613). -/
def isolatedLeftVertexNone :
    Unit ≃ Vertex f' g ((isolatedLeft g hf).symm none) where
  toFun _ := ⟨.inl none, rfl⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv v := by
    have hv := congrArg (isolatedLeft g hf) v.property
    rw [Equiv.apply_symm_apply] at hv
    rcases v with ⟨(a | a) | b, _⟩
    · rfl
    · change some (component f g (.inl a)) = none at hv
      cases hv
    · change some (component f g (.inr b)) = none at hv
      cases hv

end FacetGraph

namespace FacetSurface

variable {B : Type} [Fintype B] (S : FacetSurface B) (g : ℕ)

/-- A closed component contributes its own Euler characteristic and
keeps the original componentwise Euler characteristics
(BHPW l.489–498, l.598–613). -/
theorem withClosedComponent_eulerChar (K : Option S.Component) :
    (S.withClosedComponent g).toNilPreFoam.eulerChar K =
      K.elim (2 - 2 * (g : ℤ)) S.toNilPreFoam.eulerChar := by
  rw [toNilPreFoam_eulerChar]
  cases K with
  | none =>
    let : IsEmpty {b : B // (S.withClosedComponent g).boundary b = none} :=
      ⟨fun ⟨b, hb⟩ => by cases hb⟩
    change 2 - 2 * (g : ℤ) - (Nat.card
      {b : B // (S.withClosedComponent g).boundary b = none} : ℤ) = _
    rw [Nat.card_of_isEmpty]
    simp
  | some K =>
    rw [show (some K : Option S.Component).elim (2 - 2 * (g : ℤ)) S.toNilPreFoam.eulerChar =
      S.toNilPreFoam.eulerChar K from rfl, toNilPreFoam_eulerChar]
    have he : (S.withClosedComponent g).boundaryCount (some K) = S.boundaryCount K :=
      Nat.card_congr (Equiv.subtypeEquivRight (fun b : B => ⟨Option.some.inj, congrArg some⟩))
    rw [he]
    rfl

end FacetSurface

namespace PartialSewing

variable {X Y E C B D : Type} [Fintype X] [Fintype Y] [Fintype E]
  [Fintype C] [Fintype B] [Fintype D]
  {p : Equiv.Perm X} {q : Equiv.Perm Y} (i : E ↪ X) (j : E ↪ Y)
  (S : FacetSurface (B ⊕ (C ⊕ BoundaryCycles p)))
  (T : FacetSurface (D ⊕ (C ⊕ BoundaryCycles q))) (g : ℕ)

omit [Fintype E] in
theorem leftFacet_withClosedComponent (e : E ⊕ C) :
    leftFacet i (S.withClosedComponent g) e = some (leftFacet i S e) := by
  cases e <;> rfl

/-- All existing sewn facets correspond, and the additional closed facet
remains isolated (BHPW l.489–494, l.597–613). -/
def isolatedLeft :
    Component i j (S.withClosedComponent g) T ≃ Option (Component i j S T) :=
  FacetGraph.isolatedLeft (rightFacet j T) (leftFacet_withClosedComponent i S g)

/-- Every old boundary circle of the sewn surface attaches to its
original facet (BHPW l.489–494, l.597–613, l.730–747). -/
theorem isolatedLeft_attachment (b : Boundary (p := p) (q := q) i j (B := B) (D := D)) :
    isolatedLeft i j S T g (boundary i j (S.withClosedComponent g) T b) =
      some (boundary i j S T b) := by
  rcases b with (b | d) | c
  · rfl
  · rfl
  · induction c using Quotient.inductionOn with
    | h x => cases x <;> rfl

omit [Fintype E] in
open Classical in
/-- The sums of original facet contributions are unchanged on old
components and equal the new contribution on the isolated component
(BHPW l.489–494, l.597–613). -/
theorem isolatedLeft_facetSum {M : Type*} [AddCommMonoid M]
    (f : S.Component → M) (f₀ : M) (t : T.Component → M)
    (K : Component i j (S.withClosedComponent g) T) :
    facetSum i j (S.withClosedComponent g) T (fun x => x.elim f₀ f) t K =
      (isolatedLeft i j S T g K).elim f₀ (facetSum i j S T f t) := by
  let e := isolatedLeft i j S T g
  obtain ⟨K, rfl⟩ := e.symm.surjective K
  rw [show isolatedLeft i j S T g (e.symm K) = K from e.apply_symm_apply K]
  cases K with
  | none =>
    let u := FacetGraph.isolatedLeftVertexNone (rightFacet j T)
      (leftFacet_withClosedComponent i S g)
    exact (Fintype.sum_equiv u _ _ (fun _ => rfl)).symm.trans (by simp; rfl)
  | some K =>
    let u := FacetGraph.isolatedLeftVertex (rightFacet j T) (leftFacet_withClosedComponent i S g) K
    exact (Fintype.sum_equiv u _ _ (by rintro ⟨a | b, _⟩ <;> rfl)).symm

omit [Fintype E] in
/-- Only old facets receive a correction for the selected intervals
(BHPW l.489–498, l.597–613). -/
theorem isolatedLeft_intervalCount (K : Component i j (S.withClosedComponent g) T) :
    intervalCount i j (S.withClosedComponent g) T K =
      (isolatedLeft i j S T g K).elim 0 (intervalCount i j S T) := by
  let e := isolatedLeft i j S T g
  obtain ⟨K, rfl⟩ := e.symm.surjective K
  rw [show isolatedLeft i j S T g (e.symm K) = K from e.apply_symm_apply K]
  have hh (a : E) : e (component i j (S.withClosedComponent g) T
      (.inl (leftFacet i (S.withClosedComponent g) (.inl a)))) =
      some (component i j S T (.inl (leftFacet i S (.inl a)))) := rfl
  cases K with
  | none =>
    let : IsEmpty {a : E // component i j (S.withClosedComponent g) T
        (.inl (leftFacet i (S.withClosedComponent g) (.inl a))) = e.symm none} :=
      ⟨fun a => by
        have he := congrArg e a.property
        rw [hh, Equiv.apply_symm_apply] at he
        cases he⟩
    exact Nat.card_of_isEmpty
  | some K =>
    apply Nat.card_congr (Equiv.subtypeEquivRight _)
    intro a
    refine (e.injective.eq_iff.symm).trans ?_
    rw [hh, Equiv.apply_symm_apply]
    exact ⟨Option.some.inj, congrArg some⟩

/-- Partial sewing retains the Euler characteristic of the added
closed component and all the sewn Euler characteristics of the
original components (BHPW (2.6), l.489–494, l.597–613). -/
theorem isolatedLeft_eulerChar (K : Component i j (S.withClosedComponent g) T) :
    (sew i j (S.withClosedComponent g) T).toNilPreFoam.eulerChar K =
      ((sew i j S T).withClosedComponent g).toNilPreFoam.eulerChar
        (isolatedLeft i j S T g K) := by
  rw [sew_eulerChar]
  erw [FacetSurface.withClosedComponent_eulerChar]
  unfold eulerChar
  simp only [funext (S.withClosedComponent_eulerChar g), isolatedLeft_facetSum,
    isolatedLeft_intervalCount]
  cases isolatedLeft i j S T g K <;> simp [sew_eulerChar, eulerChar]

/-- Reindex the actual output boundary without changing the Euler
comparison for sphere insertion (BHPW l.489–494, l.616–627). -/
theorem isolatedLeft_reindex_eulerChar {A : Type} [Fintype A]
    (b : A ≃ Boundary (p := p) (q := q) i j (B := B) (D := D))
    (K : Component i j (S.withClosedComponent g) T) :
    ((sew i j (S.withClosedComponent g) T).reindexBoundary b).toNilPreFoam.eulerChar K =
      (((sew i j S T).reindexBoundary b).withClosedComponent g).toNilPreFoam.eulerChar
        (isolatedLeft i j S T g K) := by
  rw [FacetSurface.reindexBoundary_eulerChar, isolatedLeft_eulerChar]
  erw [FacetSurface.withClosedComponent_eulerChar, FacetSurface.withClosedComponent_eulerChar]
  cases isolatedLeft i j S T g K with
  | none => rfl
  | some K => exact (FacetSurface.reindexBoundary_eulerChar (sew i j S T) b K).symm

end PartialSewing

namespace WebPrefoam

variable {W : BicoloredWeb} (F : WebPrefoam W)

/-- Add one sphere in the indicated color to the actual input surface
(BHPW (2.6), l.489–494). -/
abbrev sphereSurfaces (color red : Bool) :
    FacetSurface ((F.corners red).Boundary F.BindingCircle) :=
  match red with
  | false => if color then F.surface false else (F.surface false).withClosedComponent 0
  | true => if color then (F.surface true).withClosedComponent 0 else F.surface true

/-- The new blue sphere has the prescribed dots. A red sphere leaves
the blue dots on their original facets (BHPW (2.6), l.489–494). -/
def sphereDots (color : Bool) (d : ℕ) : (F.sphereSurfaces color false).Component → ℕ :=
  match color with
  | false => fun K => K.elim d F.dots
  | true => F.dots

/-- Adjoin a sphere without changing the ordered boundary data
(BHPW (2.6), l.489–494). -/
abbrev withSphere (color : Bool) (d : ℕ) : WebPrefoam W :=
  { F with surface := F.sphereSurfaces color, dots := F.sphereDots color d }

end WebPrefoam

namespace MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)

/-- The ordered binding sides are finite (BHPW l.478–487). -/
local instance (priority := high) (red : Bool) : Fintype (FacetSide red) := Fintype.ofFinite _
/-- There are finitely many marked boundary pieces in the input (BHPW l.616–627). -/
local instance (red : Bool) : Fintype
    (Segment F red (D.sewing red).circleLeft (D.sewing red).marksLeft) :=
  Fintype.ofFinite _
/-- There are finitely many marked boundary pieces in the exterior (BHPW l.616–627). -/
local instance (red : Bool) : Fintype
    (Segment G red (D.sewing red).circleRight (D.sewing red).marksRight) :=
  Fintype.ofFinite _
/-- The output cut-boundary circles are finite (BHPW l.616–627). -/
local instance (red : Bool) :
    Fintype ((D.outputCorners red).Boundary D.CompositeBindingCircle) :=
  (D.outputCorners red).instFintypeBoundaryOfFinite _
/-- The original sewn cut-boundary circles are finite (BHPW l.616–627). -/
local instance (red : Bool) :
    Fintype ((((D.webPrefoam h).corners red).Boundary (D.webPrefoam h).BindingCircle)) :=
  ((D.webPrefoam h).corners red).instFintypeBoundaryOfFinite _

/-- Sew the input with an additional sphere to the original exterior.
The sphere occupies no selected interval or circle (BHPW l.489–494, l.616–627). -/
def sewWithLeftSphere (color : Bool) (d : ℕ) : WebPrefoam D.outputWeb :=
  D.webPrefoamWithLeft h (F.sphereSurfaces color) (F.sphereDots color d)

/-- The sewn cut-boundary circles after adjoining a sphere are finite (BHPW l.489–494). -/
local instance (color : Bool) (d : ℕ) (red : Bool) :
    Fintype (((D.sewWithLeftSphere h color d).corners red).Boundary
      (D.sewWithLeftSphere h color d).BindingCircle) :=
  ((D.sewWithLeftSphere h color d).corners red).instFintypeBoundaryOfFinite _

/-- A sphere in the first input remains an isolated component of
the actual marked composite. All original sewn facets retain their
original component (BHPW l.489–494, l.597–627). -/
def sphereSewnComponent (color red : Bool) (d : ℕ) :
    ((D.sewWithLeftSphere h color d).surface red).Component ≃
      ((D.webPrefoam h).sphereSurfaces color red).Component := by
  cases color <;> cases red
  · exact PartialSewing.isolatedLeft _ _ (D.sewing false).leftSurface
      (D.sewing false).rightSurface 0
  · exact Equiv.refl _
  · exact Equiv.refl _
  · exact PartialSewing.isolatedLeft _ _ (D.sewing true).leftSurface
      (D.sewing true).rightSurface 0

/-- Every original ordered binding side and regular boundary circle keeps
its attachment in the sewn composite with a sphere
(BHPW l.478–494, l.597–627). -/
theorem sphereSewn_attachment (color red : Bool) (d : ℕ)
    (b : ((D.webPrefoam h).corners red).Boundary (D.webPrefoam h).BindingCircle) :
    D.sphereSewnComponent h color red d (((D.sewWithLeftSphere h color d).surface red).boundary b) =
      ((D.webPrefoam h).sphereSurfaces color red).boundary b := by
  cases color <;> cases red
  · exact PartialSewing.isolatedLeft_attachment _ _ (D.sewing false).leftSurface
      (D.sewing false).rightSurface 0 (D.outputSewnBoundaryEquiv h false b)
  · rfl
  · rfl
  · exact PartialSewing.isolatedLeft_attachment _ _ (D.sewing true).leftSurface
      (D.sewing true).rightSurface 0 (D.outputSewnBoundaryEquiv h true b)

/-- The original sewn Euler sums are unchanged and the isolated facet
has Euler characteristic two (BHPW l.489–494, l.597–627). -/
theorem sphereSewn_eulerChar (color red : Bool) (d : ℕ)
    (K : ((D.sewWithLeftSphere h color d).surface red).Component) :
    ((D.sewWithLeftSphere h color d).surface red).toNilPreFoam.eulerChar K =
      ((D.webPrefoam h).sphereSurfaces color red).toNilPreFoam.eulerChar
        (D.sphereSewnComponent h color red d K) := by
  cases color <;> cases red
  · exact PartialSewing.isolatedLeft_reindex_eulerChar _ _ (D.sewing false).leftSurface
      (D.sewing false).rightSurface 0 (D.outputSewnBoundaryEquiv h false) K
  · rfl
  · rfl
  · exact PartialSewing.isolatedLeft_reindex_eulerChar _ _ (D.sewing true).leftSurface
      (D.sewing true).rightSurface 0 (D.outputSewnBoundaryEquiv h true) K

/-- The marked sewing leaves the sphere genus zero and preserves
all the old genera, including those of facets meeting regular ports
(BHPW l.489–494, l.597–627). -/
theorem sphereSewn_genus (color red : Bool) (d : ℕ)
    (K : ((D.sewWithLeftSphere h color d).surface red).Component) :
    ((D.sewWithLeftSphere h color d).surface red).genus K =
      ((D.webPrefoam h).sphereSurfaces color red).genus
        (D.sphereSewnComponent h color red d K) := by
  have he := D.sphereSewn_eulerChar h color red d K
  have hb := FacetSurface.boundaryCount_congr (Equiv.refl _)
    (D.sphereSewnComponent h color red d) (D.sphereSewn_attachment h color red d) K
  rw [FacetSurface.toNilPreFoam_eulerChar, FacetSurface.toNilPreFoam_eulerChar, hb] at he
  omega

/-- The sphere dots stay on the isolated blue facet and all the original
blue dot sums agree componentwise (BHPW l.489–494, l.597–627). -/
theorem sphereSewn_dots (color : Bool) (d : ℕ)
    (K : ((D.sewWithLeftSphere h color d).surface false).Component) :
    (D.sewWithLeftSphere h color d).dots K =
      ((D.webPrefoam h).withSphere color d).dots (D.sphereSewnComponent h color false d K) := by
  cases color with
  | true => rfl
  | false =>
    exact PartialSewing.isolatedLeft_facetSum _ _ (D.sewing false).leftSurface
      (D.sewing false).rightSurface 0 F.dots d G.dots K

variable (R : Type*) [CommRing R]

/-- The comparison of the actual cut surfaces gives the same cut state
as adjoining the sphere after sewing the original input
(BHPW l.489–494, l.616–627, l.728–747). -/
theorem sphereSewn_cutState (color : Bool) (d : ℕ) :
    WebPrefoam.cutState R (D.sewWithLeftSphere h color d) =
      WebPrefoam.cutState R ((D.webPrefoam h).withSphere color d) := by
  ext1 i
  erw [WebPrefoam.cutState_apply, WebPrefoam.cutState_apply]
  exact congrArg₂ (· * ·)
    (FacetSurface.redState_congr R (Equiv.refl _) (D.sphereSewnComponent h color true d)
      (D.sphereSewn_attachment h color true d) (D.sphereSewn_genus h color true d))
    (FacetSurface.blueState_congr R (Equiv.refl _) (D.sphereSewnComponent h color false d)
      (D.sphereSewn_attachment h color false d) (D.sphereSewn_genus h color false d)
      (D.sphereSewn_dots h color d) i)

private abbrev sewnSelf : (D.webPrefoam h).CompatiblePrefoam :=
  ⟨D.webPrefoam h, fun _ _ => rfl⟩

/-- The original ordered boundary is the same in either sphere insertion
order, so their full disk expansions agree (BHPW l.489–494, l.728–747,
l.775–779). -/
theorem sphereSewn_diskExpansion (color : Bool) (d : ℕ) :
    (D.webPrefoam h).boundaryDiskExpansion R
        ⟨D.sewWithLeftSphere h color d, fun _ _ => rfl⟩ =
      (D.webPrefoam h).boundaryDiskExpansion R
        ⟨(D.webPrefoam h).withSphere color d, fun _ _ => rfl⟩ := by
  exact congrArg (fun x => (D.webPrefoam h).boundaryDiskMap R (sewnSelf D h)
    ((WebCutBoundary.ofPrefoam (D.webPrefoam h)).contractCircularBindings R x))
    (D.sphereSewn_cutState h R color d)

/-- The explicit sphere removal relation inside the marked exterior.
An undotted blue sphere contributes zero, a once-dotted blue sphere
contributes one, and a red sphere contributes minus one
(BHPW (2.6), l.489–494). -/
def contextualSphereRelation (color : Bool) (d : Fin 2) :
    (D.webPrefoam h).WebCombinations R :=
  Finsupp.single ⟨D.sewWithLeftSphere h color d.val, fun _ _ => rfl⟩ 1 -
    (if color then (-1 : Coeff R) else (d.val : Coeff R)) •
      Finsupp.single ⟨D.webPrefoam h, fun _ _ => rfl⟩ 1

/-- Sphere removal in any marked exterior vanishes against every
compatible closure in either pairing argument (BHPW (2.6), l.489–494,
l.616–627, l.728–747). -/
theorem contextualSphereRelation_mem_radicals (color : Bool) (d : Fin 2) :
    D.contextualSphereRelation h R color d ∈
      (D.webPrefoam h).webRadical R ⊓ (D.webPrefoam h).webClosingRadical R := by
  have hz : (D.webPrefoam h).diskExpansion R (D.contextualSphereRelation h R color d) = 0 := by
    simp only [contextualSphereRelation, map_sub, map_smul, WebPrefoam.diskExpansion_single,
      one_smul, D.sphereSewn_diskExpansion h R color d.val]
    cases color with
    | false =>
      exact sub_eq_zero.mpr ((D.webPrefoam h).boundaryDiskExpansion_blueSphere
        R (sewnSelf D h) d)
    | true =>
      simp only [ite_true, neg_one_smul, sub_eq_zero]
      with_unfolding_all exact
        (D.webPrefoam h).boundaryDiskExpansion_redSphere R (sewnSelf D h)
  exact ⟨(D.webPrefoam h).mem_webRadical_of_diskExpansion_eq_zero R _ hz,
    (D.webPrefoam h).mem_webClosingRadical_of_diskExpansion_eq_zero R _ hz⟩

end MarkedWebSewing

end ExoticS4.Gl2.Blanchet
