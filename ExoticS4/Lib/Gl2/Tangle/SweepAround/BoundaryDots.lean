/-
Natural boundary-dot chain maps for the sweep-around calculation of MWW Lemma 3.9.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.DotTransport
public import ExoticS4.Lib.Gl2.Tangle.CxNatural
public import ExoticS4.Lib.Gl2.Tangle.Shift
public import ExoticS4.Lib.Gl2.Tangle.Movie.Basic

/-!
# Boundary dots slide through movie chain maps

MWW arXiv:1907.12194, Lemma 3.9 (`k7-mww.txt`, lines 524–533), moves a dot
decoration past the RII and RIII clips of the sweep. Here a marked incoming or outgoing
boundary supplies an actual degree-two foam, natural for every generated foam. Its
diagonal action is an actual chain map of quantum degree two on every finite foam
complex, and commutes exactly with every chain map, hence with all presented movies.

This uses the shaded boundary dots and the actual quantum shift, before specialization.
It neither chooses new Reidemeister representatives nor assumes filtration or movie
moves. Applying this to MWW's closed sweeps still requires cutting at the marked strands
and identifying the geometric marks with the retained boundary labels. The geometric
oriented-to-shaded dictionary is separate, as in `DotTransport.lean`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.FoamCat

open CategoryTheory

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {P : Pigments R} {k : Type} [CommRing k] [Algebra k R] {C : Type}

/-- A boundary mark: `inl c` marks the outgoing arc, `inr c` the incoming arc. -/
abbrev BoundaryMark (C : Type) := C ⊕ C

/-- The arc incident to the specified boundary mark. -/
def boundaryArc (b : BoundaryMark C) (X : FoamCat P k C) : X.E :=
  b.elim X.web.out (fun c => X.web.next (X.web.out c))

/-- An actual boundary dot has quantum degree two, stored in its target shift. -/
def boundaryDot (b : BoundaryMark C) (X : FoamCat P k C) : X ⟶ shiftObj X 2 :=
  ⟨X.web.dotMat P (boundaryArc b X),
    (IsFoam.dot X.web (boundaryArc b X)).of_eq (by simp [shiftObj])⟩

/-- Boundary dots commute with every actual foam, with the quantum shift retained. -/
theorem boundaryDot_naturality (b : BoundaryMark C) {X Y : FoamCat P k C} (f : X ⟶ Y) :
    f ≫ boundaryDot b Y = boundaryDot b X ≫ shiftMap 2 f :=
  match b with
  | .inl c => Subtype.ext (dotMat_bdOut X Y f c).symm
  | .inr c => Subtype.ext (dotMat_bdIn X Y f c).symm

/-- The degree-two boundary dot is natural on the generated foam category. -/
def boundaryDotNatTrans (b : BoundaryMark C) :
    𝟭 (FoamCat P k C) ⟶ shiftFunctor P k C 2 where
  app := boundaryDot b
  naturality := fun {_X _Y} f => boundaryDot_naturality b f

/-- The diagonal boundary dot on a finite foam complex, of quantum degree two. -/
def boundaryDotCx (b : BoundaryMark C) (K : Cx (FoamCat P k C)) :
    K ⟶ (shiftCx 2).obj K :=
  (Cx.mapNatTrans (boundaryDotNatTrans b)).app K

/-- Exact chain-map naturality: a marked boundary dot slides through every chain map. -/
theorem boundaryDotCx_naturality (b : BoundaryMark C) {K L : Cx (FoamCat P k C)}
    (φ : K ⟶ L) :
    φ ≫ boundaryDotCx b L = boundaryDotCx b K ≫ (shiftCx 2).map φ :=
  (Cx.mapNatTrans (boundaryDotNatTrans b)).naturality φ

/-- Homogeneous linear decorations include the sum of oriented dots and the difference
of shaded dots in MWW §3.3; identifying those conventions remains geometric. -/
def boundaryDecorationNatTrans (a b : k) (x y : BoundaryMark C) :
    𝟭 (FoamCat P k C) ⟶ shiftFunctor P k C 2 where
  app X := a • boundaryDot x X + b • boundaryDot y X
  naturality := fun {_X _Y} f => by
    simp only [Functor.id_map, Preadditive.comp_add, Preadditive.add_comp,
      Linear.comp_smul, Linear.smul_comp]
    rw [boundaryDot_naturality x f, boundaryDot_naturality y f]
    rfl

/-- A homogeneous two-dot decoration on the actual shifted foam complex. -/
def boundaryDecorationCx (a b : k) (x y : BoundaryMark C) (K : Cx (FoamCat P k C)) :
    K ⟶ (shiftCx 2).obj K :=
  (Cx.mapNatTrans (boundaryDecorationNatTrans a b x y)).app K

/-- Both relative signs of a two-dot decoration transport through every chain map. -/
theorem boundaryDecorationCx_naturality (a b : k) (x y : BoundaryMark C)
    {K L : Cx (FoamCat P k C)} (φ : K ⟶ L) :
    φ ≫ boundaryDecorationCx a b x y L =
      boundaryDecorationCx a b x y K ≫ (shiftCx 2).map φ :=
  (Cx.mapNatTrans (boundaryDecorationNatTrans a b x y)).naturality φ

/-- Transport survives any additive functor. In particular it survives closing the
marked boundary, even though the dots then lie on interior arcs, and reduction modulo T. -/
theorem boundaryDecorationCx_map_naturality
    {B : Type*} [Category B] [Preadditive B] (F : FoamCat P k C ⥤ B) [F.Additive]
    (a b : k) (x y : BoundaryMark C) {K L : Cx (FoamCat P k C)} (φ : K ⟶ L) :
    (Cx.map F).map φ ≫ (Cx.map F).map (boundaryDecorationCx a b x y L) =
      (Cx.map F).map (boundaryDecorationCx a b x y K) ≫
        (Cx.map F).map ((shiftCx 2).map φ) :=
  ((Cx.map F).map_comp φ (boundaryDecorationCx a b x y L)).symm.trans
    ((congrArg (Cx.map F).map (boundaryDecorationCx_naturality a b x y φ)).trans
      ((Cx.map F).map_comp (boundaryDecorationCx a b x y K) ((shiftCx 2).map φ)))

end ExoticS4.Gl2.Tangle.FoamCat

namespace ExoticS4.Gl2.Tangle.Movie

open CategoryTheory FoamCat

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {P : Pigments R} {k : Type} [CommRing k] [Algebra k R] {C : Type}
  {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}

/-- MWW Lemma 3.9's timewise dot slide, for any movie retaining the marked boundary.
The event evaluator is arbitrary; normalized RII/RIII maps require no new dot check. -/
theorem boundaryDecoration_naturality
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    (a b : k) (x y : BoundaryMark C) {D E : Diagram P k C} (m : Movie Event D E) :
    m.map eventMap ≫ boundaryDecorationCx a b x y E.complex =
      boundaryDecorationCx a b x y D.complex ≫ (shiftCx 2).map (m.map eventMap) :=
  boundaryDecorationCx_naturality a b x y (m.map eventMap)

/-- Closing an open movie preserves the dot slide at its former boundary marks.
This is an exact chain-map equation for the actual closure functor, not a claim
that arbitrary closed movies preserve arbitrary interior dots. -/
theorem close_boundaryDecoration_naturality
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    {C' : Type} (f : C' ↪ C) (a b : k) (x y : BoundaryMark C)
    {D E : Diagram P k C} (m : Movie Event D E) :
    (Cx.map (FoamCat.reindex f)).map (m.map eventMap) ≫
        (Cx.map (FoamCat.reindex f)).map (boundaryDecorationCx a b x y E.complex) =
      (Cx.map (FoamCat.reindex f)).map (boundaryDecorationCx a b x y D.complex) ≫
        (Cx.map (FoamCat.reindex f)).map ((shiftCx 2).map (m.map eventMap)) :=
  boundaryDecorationCx_map_naturality (FoamCat.reindex f) a b x y (m.map eventMap)

/-- The same exact transport equation after homogeneous reduction modulo T. -/
theorem reduce_boundaryDecoration_naturality
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    (a b : k) (x y : BoundaryMark C) {D E : Diagram P k C} (m : Movie Event D E) :
    FoamCat₀.reduceCx.map (m.map eventMap) ≫
        FoamCat₀.reduceCx.map (boundaryDecorationCx a b x y E.complex) =
      FoamCat₀.reduceCx.map (boundaryDecorationCx a b x y D.complex) ≫
        FoamCat₀.reduceCx.map ((shiftCx 2).map (m.map eventMap)) :=
  boundaryDecorationCx_map_naturality (FoamCat₀.reduce P k C) a b x y (m.map eventMap)

end ExoticS4.Gl2.Tangle.Movie
