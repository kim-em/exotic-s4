/-
Small representatives for webs and the matrix dg enhancement (F l.1191-1200).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Shift

/-!
# Small foam categories

`FoamCat` stores an arbitrary finite arc type and hence lives in `Type 1`.
`DGCat` has a small object type. `FinWeb` fixes the arc type to `Fin size`,
and `FoamCat₀.finCategory` has the actual reduced foam morphisms between
these representatives. Its quantum-preserving dg enhancement is
`FoamCat₀.finDGCat₀`, using finite representatives for the complex summands too.

This module supplies the object codes for the full dg categories in
`Quantum.lean` and `QuantumFibre.lean`. The full bigraded Hom complexes and
reduction map are in `Shift.lean`; the matching lattice comparison remains open.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open CategoryTheory

/-- A web with a quantum shift and a fixed finite arc type. -/
structure FinWeb (C : Type) where
  /-- Number of arcs. -/
  size : ℕ
  /-- The actual cut-permutation web. -/
  web : Web C (Fin size)
  /-- Quantum shift, in the convention `shift n = q^(-n)`. -/
  shift : ℤ

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R} {C : Type}

/-- A finite web code gives an actual foam object. -/
def FinWeb.toFoam (P : Pigments R) (k : Type) (W : FinWeb C) : FoamCat P k C where
  E := Fin W.size
  web := W.web
  shift := W.shift

/-- Choose a finite arc representative of any existing foam object. -/
def FinWeb.ofFoam (X : FoamCat P k C) : FinWeb C where
  size := Fintype.card X.E
  web := X.web.relabel (Fintype.equivFin X.E)
  shift := X.shift

namespace FoamCat₀

/-- The small linear category on webs with arcs indexed by `Fin n`, with the
morphism spaces inherited from the actual reduction. -/
abbrev finCategory (P : Pigments R) (k : Type) [CommRing k] [Algebra k R] (C : Type) :=
  InducedCategory (FoamCat₀ P k C) fun W : FinWeb C => (reduce P k C).obj (W.toFoam P k)

/-- The inclusion of the small linear category into the foam reduction. -/
abbrev finInclusion : finCategory P k C ⥤ FoamCat₀ P k C := inducedFunctor _

/-- Realize complexes of small foam representatives as the existing foam complexes. -/
def realizeFinCx : Cx (finCategory P k C) ⥤ Cx (FoamCat₀ P k C) := Cx.map finInclusion

/-- A real small dg category of finite reduced foam complexes and all homological
degrees of quantum-preserving morphisms. The subscript zero records that quantum
restriction; this is not yet the full bigraded enhancement required by K.1d. -/
def finDGCat₀ (P : Pigments R) (k : Type) [CommRing k] [Algebra k R] (C : Type) : DGCat k :=
  Cx.dgCat₀ (A := finCategory P k C)

/-- Reduction induces the actual entrywise chain map on commutator Hom complexes. -/
def reduceHomComplex₀ (K L : Cx (FoamCat P k C)) :
    GComplex.Hom (Cx.homComplex₀ (k := k) K L)
      (Cx.homComplex₀ (k := k) (reduceCx.obj K) (reduceCx.obj L)) :=
  Cx.homComplexMap₀ (reduce P k C) K L

end FoamCat₀

end ExoticS4.Gl2.Tangle
