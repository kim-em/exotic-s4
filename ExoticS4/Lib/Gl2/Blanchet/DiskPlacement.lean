module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Cylinder
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Planar disk placements and their product extensions

These are actual smooth maps of the plane, restricted to the unit disk,
and their product extensions to the thickened disk. The statements retain
the spatial coordinate and every height, including the two product ends
(BHPW l.597–627). No foam quotient or cylinder expansion is defined here.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Blanchet

open Set Function Topology
open scoped Manifold ContDiff

/-- The ambient plane of a disk web (BHPW l.597–600). -/
abbrev DiskPlane := EuclideanSpace ℝ (Fin 2)

/-- The fixed closed disk in which the boundary web is placed
(BHPW l.597–600). -/
def webDisk : Set DiskPlane := Metric.closedBall 0 1

/-- A smooth planar placement defined on a neighbourhood of the entire
disk. Its extension to the plane is part of the specified placement
(BHPW l.597–620). -/
structure DiskPlacement where
  /-- The actual smooth planar embedding. -/
  embedding : TauCeti.SmoothEmbedding 𝓘(ℝ, DiskPlane) 𝓘(ℝ, DiskPlane) ∞ DiskPlane DiskPlane
  /-- The placed closed disk lies in the output disk. -/
  mapsTo_disk : MapsTo embedding webDisk webDisk

namespace DiskPlacement

instance : CoeFun DiskPlacement (fun _ => DiskPlane → DiskPlane) := ⟨fun p => p.embedding⟩

/-- The stationary planar placement (BHPW l.597–606). -/
def identity : DiskPlacement where
  embedding := TauCeti.SmoothEmbedding.id
  mapsTo_disk := fun _ hx => by simpa only [TauCeti.SmoothEmbedding.id_apply] using hx

/-- The product extension preserves height, so it also preserves both
prescribed product collars (BHPW l.597–627). -/
def product (p : DiskPlacement) :
    TauCeti.SmoothEmbedding (𝓘(ℝ, DiskPlane).prod 𝓘(ℝ))
      (𝓘(ℝ, DiskPlane).prod 𝓘(ℝ)) ∞ (DiskPlane × ℝ) (DiskPlane × ℝ) :=
  p.embedding.prodMap TauCeti.SmoothEmbedding.id

/-- The spatial and height coordinates of the product extension
(BHPW l.597–627). -/
@[simp] theorem product_apply (p : DiskPlacement) (z : DiskPlane × ℝ) :
    p.product z = (p z.1, z.2) := by
  simp only [product, TauCeti.SmoothEmbedding.prodMap_apply, TauCeti.SmoothEmbedding.id_apply]

/-- Nested placements compose as their actual planar embeddings
(BHPW l.597–620). -/
def comp (p q : DiskPlacement) : DiskPlacement where
  embedding := q.embedding.transLocalDiffeomorph p
    (s := univ) (fun _ _ => p.embedding.isLocalDiffeomorph rfl (by simp) _)
    (p.embedding.isEmbedding.comp IsEmbedding.subtypeVal) (subset_univ _)
  mapsTo_disk := by
    simpa only [TauCeti.SmoothEmbedding.coe_transLocalDiffeomorph] using
      p.mapsTo_disk.comp q.mapsTo_disk

/-- Nesting retains the actual planar map (BHPW l.597–620). -/
@[simp] theorem comp_apply (p q : DiskPlacement) (x : DiskPlane) :
    p.comp q x = p (q x) := by
  simp only [comp, TauCeti.SmoothEmbedding.transLocalDiffeomorph_apply]

/-- The subset occupied by a placed filling, with every facet retained
(BHPW l.597–620). -/
def place (p : DiskPlacement) (S : Set (DiskPlane × ℝ)) : Set (DiskPlane × ℝ) :=
  p.product '' S

/-- The actual product cylinder on a spatial subset, in a specified height
interval (BHPW l.597–620). -/
def cylinder (K : Set DiskPlane) (a b : ℝ) : Set (DiskPlane × ℝ) := K ×ˢ Icc a b

/-- A product extension commutes with taking the product cylinder
(BHPW l.597–620). -/
theorem place_cylinder (p : DiskPlacement) (K : Set DiskPlane) (a b : ℝ) :
    p.place (cylinder K a b) = cylinder (p '' K) a b := by
  ext z; simp [place, cylinder, Set.mem_image, Prod.ext_iff, and_assoc, and_left_comm, and_comm]

/-- Nested placements act by their composed embedding on the whole
filling, rather than only on its boundary (BHPW l.597–620). -/
theorem place_comp (p q : DiskPlacement) (S : Set (DiskPlane × ℝ)) :
    (p.comp q).place S = p.place (q.place S) := by
  simp only [place, image_image, product_apply, comp_apply]

/-- A time change acts on the height coordinate only. This includes the
affine changes used to stack collared foams (BHPW l.603–606). -/
def changeHeight (f : ℝ → ℝ) (z : DiskPlane × ℝ) : DiskPlane × ℝ := (z.1, f z.2)

/-- Placement commutes with each actual time change, including at the
corners of the thickened disk (BHPW l.597–627). -/
theorem product_changeHeight (p : DiskPlacement) (f : ℝ → ℝ) (z : DiskPlane × ℝ) :
    p.product (changeHeight f z) = changeHeight f (p.product z) := by
  simp only [changeHeight, product_apply]

/-- Reflection in the middle disk (BHPW (2.20), l.621–627). -/
def reflect (z : DiskPlane × ℝ) : DiskPlane × ℝ := changeHeight (1 - ·) z

/-- Reflection commutes with placement on entire filling subsets
(BHPW (2.20), l.621–627). -/
theorem place_reflect (p : DiskPlacement) (S : Set (DiskPlane × ℝ)) :
    p.place (reflect '' S) = reflect '' p.place S := by
  simp only [place, image_image, reflect, product_changeHeight]

/-- The spatial section of an actual filling at a specified height
(BHPW l.597–606). -/
def sectionAt (S : Set (DiskPlane × ℝ)) (t : ℝ) : Set DiskPlane := {x | (x, t) ∈ S}

/-- Placement retains the section at every height, including collar
endpoints (BHPW l.597–620). -/
theorem sectionAt_place (p : DiskPlacement) (S : Set (DiskPlane × ℝ)) (t : ℝ) :
    sectionAt (p.place S) t = p '' sectionAt S t := by
  ext x; simp [sectionAt, place, Set.mem_image, Prod.ext_iff]

/-- Specified product neighbourhoods of both boundary webs. This is a
property of the actual subset in the thickened disk (BHPW l.597–620). -/
def HasProductEnds (S : Set (DiskPlane × ℝ)) (K L : Set DiskPlane) (ε : ℝ) : Prop :=
  0 < ε ∧ (∀ t ∈ Icc 0 ε, sectionAt S t = K) ∧
    ∀ t ∈ Icc (1 - ε) 1, sectionAt S t = L

/-- Product collars are preserved with the same width under the actual
planar placement (BHPW l.597–620). -/
theorem HasProductEnds.place {S : Set (DiskPlane × ℝ)} {K L : Set DiskPlane} {ε : ℝ}
    (h : HasProductEnds S K L ε) (p : DiskPlacement) :
    HasProductEnds (p.place S) (p '' K) (p '' L) ε := by
  simpa only [HasProductEnds, sectionAt_place] using
    And.intro h.1 (And.intro (fun t ht => congrArg (Set.image p) (h.2.1 t ht))
      (fun t ht => congrArg (Set.image p) (h.2.2 t ht)))

/-- The actual product cylinder has the specified web on both product
ends for every positive collar width at most one (BHPW l.597–620). -/
theorem cylinder_hasProductEnds (K : Set DiskPlane) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1) :
    HasProductEnds (cylinder K 0 1) K K ε := by
  exact ⟨hε0, fun t ht => Set.ext (fun _ => and_iff_left ⟨ht.1, ht.2.trans hε⟩),
    fun t ht => Set.ext (fun _ => and_iff_left
      ⟨(sub_nonneg.mpr hε).trans ht.1, ht.2⟩)⟩

/-- Stacking uses the two affine height rescalings on the whole fillings
(BHPW l.603–606). This defines subsets, without asserting descent to any
foam quotient. -/
def stack (S T : Set (DiskPlane × ℝ)) : Set (DiskPlane × ℝ) :=
  changeHeight (· / 2) '' S ∪ changeHeight (fun t => (t + 1) / 2) '' T

/-- Planar placement commutes with geometric stacking before taking any
local-relation quotient (BHPW l.603–620). -/
theorem place_stack (p : DiskPlacement) (S T : Set (DiskPlane × ℝ)) :
    p.place (stack S T) = stack (p.place S) (p.place T) := by
  simp only [place, stack, image_union, image_image, product_changeHeight]

/-- Disjoint spatial placements have disjoint product cylinders. The
height intervals may overlap completely (BHPW l.597–620). -/
theorem disjoint_cylinders {K L : Set DiskPlane} (h : Disjoint K L) (a b c d : ℝ) :
    Disjoint (cylinder K a b) (cylinder L c d) := by
  exact Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp h hx.1 hy.1)

/-- Each placed cylinder stays in the actual output thickened disk
(BHPW l.597–620). -/
theorem place_cylinder_subset (p : DiskPlacement) {K : Set DiskPlane} (hK : K ⊆ webDisk)
    (a b : ℝ) : p.place (cylinder K a b) ⊆ cylinder webDisk a b := by
  exact (place_cylinder p K a b).symm ▸
    (show cylinder (p '' K) a b ⊆ cylinder webDisk a b from
      Set.prod_mono (show p '' K ⊆ webDisk from
        Set.image_subset_iff.mpr (fun _ hx => p.mapsTo_disk (hK hx))) (Subset.refl _))

/-- Placement acts on an entire family of components by taking their
union (BHPW l.597–620). -/
theorem place_iUnion {ι : Sort*} (p : DiskPlacement) (S : ι → Set (DiskPlane × ℝ)) :
    p.place (⋃ i, S i) = ⋃ i, p.place (S i) :=
  image_iUnion

/-- Stacking and placing a family side by side give the same actual
subset. This is the geometric subset equality; no equality of decorated
foam classes is asserted (BHPW l.603–620). -/
theorem stack_placed_iUnion {ι : Sort*} (p : ι → DiskPlacement)
    (S T : ι → Set (DiskPlane × ℝ)) :
    stack (⋃ i, (p i).place (S i)) (⋃ i, (p i).place (T i)) =
      ⋃ i, (p i).place (stack (S i) (T i)) := by
  simpa only [place_stack] using
    (show stack (⋃ i, (p i).place (S i)) (⋃ i, (p i).place (T i)) =
      ⋃ i, stack ((p i).place (S i)) ((p i).place (T i)) from by
        simp only [stack, image_iUnion, iUnion_union_distrib])

/-- Disjoint closed input disks keep arbitrary fillings disjoint, even
when all of their height intervals overlap (BHPW l.597–620). -/
theorem disjoint_placed {p q : DiskPlacement} {S T : Set (DiskPlane × ℝ)}
    (hpq : Disjoint (p '' webDisk) (q '' webDisk))
    (hS : ∀ z ∈ S, z.1 ∈ webDisk) (hT : ∀ z ∈ T, z.1 ∈ webDisk) :
    Disjoint (p.place S) (q.place T) := by
  refine Set.disjoint_left.mpr ?_
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  exact Set.disjoint_left.mp hpq ⟨x.1, hS x hx, rfl⟩
    ⟨y.1, hT y hy, by simpa only [product_apply] using congrArg Prod.fst hxy⟩

end DiskPlacement
end ExoticS4.Gl2.Blanchet
