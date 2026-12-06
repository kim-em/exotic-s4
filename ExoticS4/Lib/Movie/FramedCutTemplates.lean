module

public import ExoticS4.Lib.Movie.TraceSubdivision

/-!
# Decorated templates for stationary cut insertion

F l.582–586, 601–605 and 692–700. Reparenthesizing at existing cuts and
inserting an identity strip are independent diagram rules. A stationary
product band gives an instance of geometric subdivision. At a moving cut
one still needs submovies that realize both sides with the same decorated
middle diagram and an actual seam germ.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open CategoryTheory Set

variable {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
  {T : LocalTemplates P k Label}

namespace FramedMovie

/-- The structural cut templates on frozen oriented/framed movies
(F l.582–586, 601–605). Each inserted identity uses the exact decorated
diagram at that end. The two context rules preserve the other clips and
the specified exterior. -/
inductive CutTemplate : {C : Type} → {B : DiagramBoundary C} →
    {D E : FramedDiagram P k B} → FramedMovie T D E → FramedMovie T D E → Prop
  | insertLower {C : Type} {B : DiagramBoundary C} {D E : FramedDiagram P k B}
      (u : FramedMovie T D E) : CutTemplate u (.then (.identity D) u)
  | insertUpper {C : Type} {B : DiagramBoundary C} {D E : FramedDiagram P k B}
      (u : FramedMovie T D E) : CutTemplate u (.then u (.identity E))
  | reassociate {C : Type} {B : DiagramBoundary C} {D E F G : FramedDiagram P k B}
      (u : FramedMovie T D E) (v : FramedMovie T E F) (w : FramedMovie T F G) :
      CutTemplate (.then (.then u v) w) (.then u (.then v w))
  | thenLeft {C : Type} {B : DiagramBoundary C} {D E F : FramedDiagram P k B}
      {u v : FramedMovie T D E} (h : CutTemplate u v) (w : FramedMovie T E F) :
      CutTemplate (.then u w) (.then v w)
  | thenRight {C : Type} {B : DiagramBoundary C} {D E F : FramedDiagram P k B}
      (u : FramedMovie T D E) {v w : FramedMovie T E F} (h : CutTemplate v w) :
      CutTemplate (.then u v) (.then u w)
  | inContext {C C' : Type} {B : DiagramBoundary C} {B' : DiagramBoundary C'}
      (H : FramedContext P k B B') (ext : T.exterior H)
      {D E : FramedDiagram P k B} {u v : FramedMovie T D E} (h : CutTemplate u v) :
      CutTemplate (.inContext H ext u) (.inContext H ext v)

namespace CutTemplate

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- These templates preserve the actual evaluated chain map, with its
sign and all exterior placements (F l.601–605). -/
theorem rawMap_eq
    (eventMap : ∀ {C : Type} {D E : Gl2.Tangle.Diagram P k C},
      TemplateEvent T D E → (D.complex ⟶ E.complex))
    {C : Type} {B : DiagramBoundary C} {D E : FramedDiagram P k B}
    {u v : FramedMovie T D E} (h : CutTemplate u v) : u.rawMap eventMap = v.rawMap eventMap := by
  induction h with
  | insertLower u =>
    exact (Category.id_comp (u.rawMap eventMap)).symm
  | insertUpper u =>
    exact (Category.comp_id (u.rawMap eventMap)).symm
  | reassociate u v w =>
    exact Category.assoc (u.rawMap eventMap) (v.rawMap eventMap) (w.rawMap eventMap)
  | thenLeft _ w ih =>
    exact congrArg (· ≫ w.rawMap eventMap) ih
  | thenRight u _ ih =>
    exact congrArg (u.rawMap eventMap ≫ ·) ih
  | inContext H _ _ ih =>
    exact congrArg H.algebra.map ih

/-- Any finite comparison using these cut templates preserves the chain
map. In particular, deletion of a cut is allowed by symmetry
(F l.601–605). -/
theorem rawMap_eq_of_moves
    (eventMap : ∀ {C : Type} {D E : Gl2.Tangle.Diagram P k C},
      TemplateEvent T D E → (D.complex ⟶ E.complex))
    {C : Type} {B : DiagramBoundary C} {D E : FramedDiagram P k B}
    {u v : FramedMovie T D E} (h : Relation.EqvGen CutTemplate u v) :
    u.rawMap eventMap = v.rawMap eventMap :=
  Relation.EqvGen.rec
    (fun _ _ h => rawMap_eq eventMap h)
    (fun _ => rfl)
    (fun _ _ _ h => h.symm)
    (fun _ _ _ _ _ huv hvw => huv.trans hvw) h

end CutTemplate

/-- A subdivision of a stationary strip at finitely many ordered heights.
The typing keeps the order and coverage at every join; the identity of the
decorated still will be fixed throughout its reading (F l.589–598). -/
inductive ProductCuts : (a b : ℝ) → Type
  | single {a b : ℝ} (ordered : a ≤ b) : ProductCuts a b
  | split {a m b : ℝ} (left : ProductCuts a m) (right : ProductCuts m b) : ProductCuts a b

namespace ProductCuts

variable {a b : ℝ}

/-- The outer heights of a subdivided band remain ordered (F l.692–700). -/
theorem ordered : {a b : ℝ} → ProductCuts a b → a ≤ b
  | _, _, .single h => h
  | _, _, .split l r => l.ordered.trans r.ordered

/-- Read a stationary product at the exact same decorated still at every
cut, without choosing new crossings or reassigning components
(F l.589–598). -/
def movie {C : Type} {B : DiagramBoundary C} (D : FramedDiagram P k B) :
    {a b : ℝ} → ProductCuts a b → FramedMovie T D D
  | _, _, .single _ => .identity D
  | _, _, .split l r => .then (l.movie D) (r.movie D)

/-- Paste the actual placed product pieces, using their common height
coordinate and full spatial defining function at every cut (F l.692–700). -/
def trace {V : Type} [NormedAddCommGroup V] (S : SurfaceData V) :
    {a b : ℝ} → ProductCuts a b → SurfaceData (SlabSpace V)
  | a, b, .single _ => productTrace S (Icc a b)
  | _, _, .split (m := m) l r => pasteAt m (l.trace S) (r.trace S)

/-- In the stationary model even the total ambient defining function and
the closed carrier are unchanged by arbitrary finite subdivision
(F l.589–598, 692–700). -/
theorem trace_eq {V : Type} [NormedAddCommGroup V] (S : SurfaceData V) (cuts : ProductCuts a b) :
    cuts.trace S = productTrace S (Icc a b) := by
  induction cuts with
  | single => rfl
  | split l r ihl ihr =>
    simp only [trace, ihl, ihr, pasteAt, productTrace, ite_self,
      ← Set.union_prod, Icc_union_Icc_eq_Icc l.ordered r.ordered]

/-- Every finite stationary subdivision is connected to the single
identity strip by the independent diagram templates (F l.582–586).
This is a comparison in the frozen diagram syntax. -/
theorem compare {C : Type} {B : DiagramBoundary C} (D : FramedDiagram P k B)
    (cuts : ProductCuts a b) :
    Relation.EqvGen CutTemplate (.identity D) (cuts.movie (T := T) D) := by
  induction cuts with
  | single => exact .refl _
  | split l r ihl ihr =>
    exact .trans _ _ _ (.rel _ _ (.insertLower (.identity D)))
      (.trans _ _ _
        (Quot.eqvGen_exact (congrArg
          (Quot.map (ra := CutTemplate) (rb := CutTemplate)
            (fun (x : FramedMovie T D D) => x.then (.identity D))
            (fun _ _ h => CutTemplate.thenLeft h (.identity D)))
          (Quot.eqvGen_sound ihl)))
        (Quot.eqvGen_exact (congrArg
          (Quot.map (ra := CutTemplate) (rb := CutTemplate)
            (fun (x : FramedMovie T D D) => (l.movie D).then x)
            (fun _ _ h => CutTemplate.thenRight (l.movie D) h))
          (Quot.eqvGen_sound ihr))))

/-- Two finite stationary partitions of the same product band have equal
geometric traces and are joined by the structural diagram moves
(F l.582–586, 692–700). -/
theorem compare_partitions {V : Type} [NormedAddCommGroup V] (S : SurfaceData V)
    {C : Type} {B : DiagramBoundary C} (D : FramedDiagram P k B) (p q : ProductCuts a b) :
    p.trace S = q.trace S ∧
      Relation.EqvGen CutTemplate (p.movie (T := T) D) (q.movie (T := T) D) :=
  ⟨(p.trace_eq S).trans (q.trace_eq S).symm,
    .trans _ _ _ (.symm _ _ (p.compare D)) (q.compare D)⟩

end ProductCuts
end FramedMovie

end ExoticS4.Movie
