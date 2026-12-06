/- Scalar-preserving symmetry transport (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Dual
public import ExoticS4.Lib.Gl2.Tangle.CxDual
public import ExoticS4.Lib.Gl2.Tangle.Movie.Placement
public import ExoticS4.Lib.Gl2.Tangle.Movie.Coefficient

/-!
# Algebraic symmetry orbits of movie comparisons

Duality reverses both endpoint order and homological/quantum degrees. Every
matrix coefficient is retained, with indices exchanged. This is an unsigned
opposite-complex convention, not an assertion about geometrically mirrored
movies with their time direction unchanged.

The orbit consists of *constructed* dualities, additive functors, endpoint
isomorphisms, and the actual placements of PR #222. Its induction theorem keeps
scalar +1. To use it for a geometric variant, identify the variant's actual
maps with an orbit member; an orientation/reflection tag is insufficient.
The required geometry is specified in blueprint-movies §6 (F l.1272–1283).
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle
open CategoryTheory
variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

namespace FoamCat
variable {C : Type}

/-- The algebraic dual complex, retaining its generated foam lattice. -/
def dualCx (K : Cx (FoamCat P k C)) : Cx (FoamCat P k C) :=
  Cx.dual dualFunctor K

/-- Transpose the actual chain map and exchange its endpoints. -/
def dualChain {K L : Cx (FoamCat P k C)} (φ : K ⟶ L) : dualCx L ⟶ dualCx K :=
  Cx.dualHom dualFunctor φ

/-- Duality preserves the coefficient-ring scalar, including its sign. -/
theorem dualChain_smul {K L : Cx (FoamCat P k C)} (a : k) (φ : K ⟶ L) :
    dualChain (Cx.smulMap a φ) = Cx.smulMap a (dualChain φ) :=
  Cx.Hom.ext (funext fun _ => funext fun _ => Subtype.ext rfl)

/-- Every raw coefficient is unchanged; both the cube and pigment indices swap. -/
theorem dualChain_coefficient {K L : Cx (FoamCat P k C)} (φ : K ⟶ L)
    (i : K.X.ι) (j : L.X.ι) (σ : (K.X.X i).E → Bool) (τ : (L.X.X j).E → Bool) :
    movieCoefficient (K := dualCx L) (L := dualCx K) j i τ σ (dualChain φ) =
      movieCoefficient i j σ τ φ := rfl

/-- In particular, any tested coefficient +1 remains +1 after dualizing. -/
theorem dualChain_coefficient_one {K L : Cx (FoamCat P k C)} (φ : K ⟶ L)
    (i : K.X.ι) (j : L.X.ι) (σ : (K.X.X i).E → Bool) (τ : (L.X.X j).E → Bool)
    (h : movieCoefficient i j σ τ φ = 1) :
    movieCoefficient (K := dualCx L) (L := dualCx K) j i τ σ (dualChain φ) = 1 := h

/-- A proved comparison, with exactly its scalar, survives duality. -/
theorem dualChain_homotopic {K L : Cx (FoamCat P k C)} {φ ψ : K ⟶ L}
    (h : Cx.Homotopic φ ψ) : Cx.Homotopic (dualChain φ) (dualChain ψ) :=
  h.dual dualFunctor

end FoamCat

namespace DiagramContext

/-- A constructed planar presentation isomorphism extends through every placement.
This supplies no geometric isotopy: the input isomorphism must be constructed first. -/
def mapIso {C D : Type} (H : DiagramContext P k C D) {X Y : Diagram P k C}
    (e : X.complex ≅ Y.complex) : (H.plug X).complex ≅ (H.plug Y).complex where
  hom := H.map e.hom
  inv := H.map e.inv
  hom_inv_id := (H.map_comp e.hom e.inv).symm.trans
    ((congrArg (fun φ => H.map φ) e.hom_inv_id).trans (H.map_id X))
  inv_hom_id := (H.map_comp e.inv e.hom).symm.trans
    ((congrArg (fun φ => H.map φ) e.inv_hom_id).trans (H.map_id Y))

/-- Naturality of a supplied planar transport square survives placement (PR #222). -/
theorem mapIso_naturality {C D : Type} (H : DiagramContext P k C D)
    {X X' Y Y' : Diagram P k C} (s : X.complex ≅ X'.complex)
    (t : Y.complex ≅ Y'.complex) (φ : X.complex ⟶ Y.complex)
    (ψ : X'.complex ⟶ Y'.complex) (h : s.hom ≫ ψ = φ ≫ t.hom) :
    (H.mapIso s).hom ≫ H.map ψ = H.map φ ≫ (H.mapIso t).hom :=
  (H.map_comp s.hom ψ).symm.trans
    ((congrArg (fun f => H.map f) h).trans (H.map_comp φ t.hom))

end DiagramContext

namespace Movie

/-- Evaluated endpoints and both actual maps of a comparison. No comparison is assumed. -/
structure ComparisonData where
  /-- The retained cut-label type of both evaluated diagrams. -/
  boundary : Type
  /-- The exact common source complex. -/
  source : Cx (FoamCat P k boundary)
  /-- The exact common target complex. -/
  target : Cx (FoamCat P k boundary)
  /-- The evaluated first clip, with its specified normalization. -/
  left : source ⟶ target
  /-- The evaluated second clip on the same endpoints. -/
  right : source ⟶ target

namespace ComparisonData

/-- Package the specified maps with their exact endpoints. -/
def ofMaps {C : Type} {K L : Cx (FoamCat P k C)} (φ ψ : K ⟶ L) :
    ComparisonData (P := P) (k := k) := ⟨C, K, L, φ, ψ⟩

/-- Honest homotopy of these maps: the comparison scalar is +1. -/
def Holds (d : ComparisonData (P := P) (k := k)) : Prop := Cx.Homotopic d.left d.right

/-- Contravariant symmetry; source and target are exchanged. -/
def dual (d : ComparisonData (P := P) (k := k)) : ComparisonData (P := P) (k := k) :=
  ofMaps (FoamCat.dualChain d.left) (FoamCat.dualChain d.right)

/-- Covariant transport, including the existing quantum shift and planar functors. -/
def map (d : ComparisonData (P := P) (k := k)) {C : Type}
    (F : FoamCat P k d.boundary ⥤ FoamCat P k C) [F.Additive] :
    ComparisonData (P := P) (k := k) :=
  ofMaps ((Cx.map F).map d.left) ((Cx.map F).map d.right)

/-- Change endpoint presentations by supplied, explicit chain isomorphisms. -/
def between (d : ComparisonData (P := P) (k := k))
    {K L : Cx (FoamCat P k d.boundary)} (s : K ≅ d.source) (t : L ≅ d.target) :
    ComparisonData (P := P) (k := k) :=
  ofMaps (s.hom ≫ d.left ≫ t.inv) (s.hom ≫ d.right ≫ t.inv)

/-- Dualizing preserves honest homotopy, without an unspecified sign. -/
theorem Holds.dual {d : ComparisonData (P := P) (k := k)} (h : d.Holds) : d.dual.Holds :=
  FoamCat.dualChain_homotopic h

/-- The same comparison survives every supplied additive functor. -/
theorem Holds.map {d : ComparisonData (P := P) (k := k)} (h : d.Holds) {C : Type}
    (F : FoamCat P k d.boundary ⥤ FoamCat P k C) [F.Additive] : (d.map F).Holds :=
  Cx.Homotopic.map F h

/-- Endpoint presentation changes retain the comparison scalar +1. -/
theorem Holds.between {d : ComparisonData (P := P) (k := k)} (h : d.Holds)
    {K L : Cx (FoamCat P k d.boundary)} (s : K ≅ d.source) (t : L ≅ d.target) :
    (d.between s t).Holds := by
  simpa only [ComparisonData.between, Holds, ofMaps, Category.assoc] using
    (h.comp_right s.hom).comp_left t.inv

end ComparisonData

/-- A finite algebraic symmetry orbit. Each step contains actual map data;
there is deliberately no constructor accepting an unproved geometric symmetry. -/
inductive SymmetryOrbit (base : ComparisonData (P := P) (k := k)) :
    ComparisonData (P := P) (k := k) → Type _
  | refl : SymmetryOrbit base base
  | dual {d} : SymmetryOrbit base d → SymmetryOrbit base d.dual
  | map {d} {C : Type} (F : FoamCat P k d.boundary ⥤ FoamCat P k C) [F.Additive] :
      SymmetryOrbit base d → SymmetryOrbit base (d.map F)
  | between {d} {K L : Cx (FoamCat P k d.boundary)}
      (s : K ≅ d.source) (t : L ≅ d.target) :
      SymmetryOrbit base d → SymmetryOrbit base (d.between s t)
  | place {C D : Type} {X Y : Diagram P k C} (H : DiagramContext P k C D)
      {φ ψ : X.complex ⟶ Y.complex} :
      SymmetryOrbit base (.ofMaps φ ψ) →
      SymmetryOrbit base (.ofMaps (H.map φ) (H.map ψ))

/-- A movie comparison with scalar +1 holds throughout its constructed symmetry
orbit, including any alternation of duality, placements and endpoint changes. -/
theorem SymmetryOrbit.holds {base d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit base d) (h : base.Holds) : d.Holds := by
  induction o with
  | refl => exact h
  | dual _ ih => exact ih.dual
  | map F _ ih => exact ih.map F
  | between s t _ ih => exact ih.between s t
  | place H _ ih => exact H.map_homotopic ih

end Movie
end ExoticS4.Gl2.Tangle
