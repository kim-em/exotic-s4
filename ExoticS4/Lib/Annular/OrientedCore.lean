module

public import ExoticS4.Lib.Annular.PlanarStack
public import ExoticS4.Lib.Annular.MeridionalCut
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Basic

/-!
# Seam-marked, oriented core presentations

X l.3980–3993 uses oriented parallel cores before bending and transverse braiding.
`SeamedWeb` retains both the cut and a tangle direction on each component. The
checkerboard orientation of `Web.next` alone does not record that direction.
`core P` consists of the straight cut intervals with directions specified by `P`.
Closing the cut makes each interval a circle, but the seam is retained in the
source data: it must not be discarded when defining an annular category.

`cutDGCat` is the actual all-quantum-degree FoamCat enhancement of these cut
presentations. It is a disk dg category, not the category-valued annular trace.
No geometric Hom quasi-isomorphism is inferred from disk closure.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular

open CategoryTheory Gl2.Tangle

/-- A finite cut web with a chosen direction on every closed component after sewing.
The direction is additional to the checkerboard orientation of the permutation. -/
structure SeamedWeb (C : Type) extends FinWeb C where
  /-- `true` follows the permutation orientation, `false` reverses it. -/
  direction : Fin size → Bool
  /-- Sewing at the marked seam preserves the tangle orientation. -/
  direction_next : ∀ p, direction (web.next p) = direction p

namespace SeamedWeb

variable {C : Type}

/-- The signed contribution of one oriented crossing of the marked seam. -/
def seamSign (W : SeamedWeb C) (c : C) : ℤ :=
  if W.direction (W.web.out c) then 1 else -1

/-- The total signed seam crossing number of the cut presentation. -/
def winding [Fintype C] (W : SeamedWeb C) : ℤ := ∑ c, W.seamSign c

/-- The disk shadow obtained by sewing every cut. This functor forgets the annular seam. -/
def closeEmbedding (C : Type) : Empty ↪ C := ⟨Empty.elim, fun x => x.elim⟩

variable {R : Type} [CommRing R] {P : Gl2.Pigments R}
  {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The actual planar sewing functor on foam morphisms. -/
def closeDisk (C : Type) : FoamCat P k C ⥤ FoamCat P k Empty :=
  FoamCat.reindex (closeEmbedding C)

/-- The fully sewn planar foam object; the seam remains available in `W`. -/
def diskShadow (W : SeamedWeb C) : FoamCat P k Empty :=
  (closeDisk C).obj (W.toFinWeb.toFoam P k)

/-- Sewing does not change the successor permutation of the arcs. -/
@[simp] theorem diskShadow_next (W : SeamedWeb C) :
    (W.diskShadow (P := P) (k := k)).web.next = W.web.next := rfl

/-- All quantum and homological degrees of the actual cut-foam Hom complexes. -/
def cutDGCat (P : Gl2.Pigments R) (k : Type) [CommRing k] [Algebra k R] (C : Type) : DGCat k :=
  FoamCat.dgCatOn fun W : SeamedWeb C => Cx.single (W.toFinWeb.toFoam P k) 0

end SeamedWeb

/-- Parallel oriented cores, presented by one straight interval per letter at the cut.
This stores the word itself through the seam directions, before bending (X l.3982–3984). -/
def core (P : List Bool) : SeamedWeb (Fin P.length) where
  size := P.length
  web := ⟨Equiv.refl _, Function.Embedding.refl _⟩
  shift := 0
  direction := P.get
  direction_next _ := rfl

/-- The `i`th core retains exactly its requested tangle orientation. -/
@[simp] theorem core_direction (P : List Bool) (i : Fin P.length) :
    (core P).direction i = P.get i := rfl

/-- Every core crosses the retained seam once, with its specified sign. -/
@[simp] theorem core_seamSign (P : List Bool) (i : Fin P.length) :
    (core P).seamSign i = if P.get i then 1 else -1 := rfl

/-- On sewing, each straight interval becomes one circle, rather than being joined to another. -/
@[simp] theorem core_next (P : List Bool) (i : Fin P.length) :
    (core P).web.next i = i := rfl

/-- The winding number of oriented parallel cores is the sum of their orientations. -/
theorem core_winding (P : List Bool) :
    (core P).winding = ∑ i : Fin P.length, (if P.get i then 1 else -1 : ℤ) := rfl

/-- The signed count of a cut core presentation is the sum of the genuine
longitudinal degrees of its transverse realization in the solid torus
(X l.1742–1748, 3863–3866). The points give the positions of the parallel
cores in the disk and can be chosen distinct. -/
theorem core_winding_eq_longitude (P : List Bool)
    (point : Fin P.length → MeridionalCut.Disk) :
    (core P).winding = ∑ i : Fin P.length,
      Circle.degree (MeridionalCut.longitude (MeridionalCut.coreInterval (point i) (P.get i))) := by
  simp only [core_winding, MeridionalCut.coreInterval_degree]

end ExoticS4.Annular
