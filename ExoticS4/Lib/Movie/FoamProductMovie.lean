module

public import ExoticS4.Lib.Movie.FoamPresentation
public import ExoticS4.Lib.Gl2.Blanchet.RadialProductCollar

/-!
# Geometric facets of a blue product presentation

The blue facet labels of `FoamElementary.product` index exactly the
embedded arc rectangles and circle annuli of the given tangle. Their
sources, embeddings and disjointness are fixed by construction, rather
than attached as independent genus labels. All facets together give the
entire product trace (BHPW (2.18)–(2.20), l.597–627).

This realizes the product pieces of `FoamPresentation`. Birth, death,
saddle and interval-binding pieces still need compatible planar markings
and embedded realizations before this yields general embedded movies.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.FoamProductMovie

open ExoticS4.Gl2.Blanchet Set Function

variable {m n : ℕ} (W : EmbeddedBlueTangle m n)

/-- The abstract product presentation of this embedded blue tangle.
Its facet labels will index the actual embedded rectangles and annuli
(BHPW l.597–620). -/
def presentation (m n : ℕ) : PresentedFoam (FoamElementary.blueWeb
    (FoamElementary.ProductBoundary m n)) := PresentedFoam.product m n

/-- The actual planar component underlying the indicated abstract blue
facet (BHPW l.597–620). -/
def component (K : ((presentation m n).forget.surface false).Component) : Set DiskPlane :=
  match K with
  | .inl i => range (W.arc i)
  | .inr i => range (W.circles i)

/-- The geometric blue facet with the corresponding abstract facet
label. Arc components have rectangle sources; circle components have
annulus sources (BHPW l.597–620). -/
def facet (K : ((presentation m n).forget.surface false).Component) : Set (DiskPlane × ℝ) :=
  match K with
  | .inl i => range (W.arcProduct i)
  | .inr i => range (W.circleProduct i)

/-- Each indicated actual facet is precisely the product of its planar
component and the full closed height interval (BHPW l.597–620). -/
theorem facet_eq_cylinder (K : ((presentation m n).forget.surface false).Component) :
    facet W K = DiskPlacement.cylinder (component W K) 0 1 := by
  cases K <;> ext z <;>
    simp [facet, component, EmbeddedBlueTangle.arcProduct, EmbeddedBlueTangle.circleProduct,
      DiskPlacement.cylinder, mem_range, Prod.ext_iff, and_assoc]

/-- Every planar component belongs to the original whole tangle
(BHPW l.597–620). -/
theorem component_subset (K : ((presentation m n).forget.surface false).Component) :
    component W K ⊆ W.carrier := by
  cases K <;> rintro _ ⟨t, rfl⟩
  · exact W.arc_mem_carrier _ t
  · exact W.circle_mem_carrier _ t

/-- The abstract facet labels account for every planar component
(BHPW l.597–620). -/
theorem iUnion_component : ⋃ K, component W K = W.carrier := by
  refine Set.Subset.antisymm (iUnion_subset (component_subset W)) ?_
  rintro _ ⟨x | x, rfl⟩
  · exact mem_iUnion.mpr ⟨.inl x.1, mem_range_self x.2⟩
  · exact mem_iUnion.mpr ⟨.inr x.1, mem_range_self x.2⟩

/-- Distinct abstract blue facets have disjoint entire embedded planar
components (BHPW l.597–620). -/
theorem component_disjoint : Pairwise (fun K L => Disjoint (component W K) (component W L)) := by
  rintro (i | i) (j | j) h
  · exact W.arc_disjoint (fun e => h (congrArg Sum.inl e))
  · exact W.arc_circle_disjoint i j
  · exact (W.arc_circle_disjoint j i).symm
  · exact W.circles.pairwiseDisjoint_range (fun e => h (congrArg Sum.inr e))

/-- Distinct abstract blue facets have disjoint entire embedded product
surfaces, including all corners and product ends (BHPW l.597–620). -/
theorem facet_disjoint : Pairwise (fun K L => Disjoint (facet W K) (facet W L)) := by
  intro K L h
  rw [facet_eq_cylinder, facet_eq_cylinder]
  exact Set.disjoint_left.mpr (fun _ hK hL =>
    Set.disjoint_left.mp (component_disjoint W h) hK.1 hL.1)

/-- No product facet is omitted from the constructional forgetful map:
the union is the full embedded trace (BHPW l.597–620). -/
theorem iUnion_facet : ⋃ K, facet W K = range W.productParametrization := by
  simp only [facet_eq_cylinder, DiskPlacement.cylinder, ← iUnion_prod_const,
    iUnion_component, W.range_productParametrization]

/-- Each actual product facet has the same prescribed product ends
at every width up to one (BHPW l.597–620). -/
theorem facet_hasProductEnds (K : ((presentation m n).forget.surface false).Component)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    DiskPlacement.HasProductEnds (facet W K) (component W K) (component W K) ε := by
  rw [facet_eq_cylinder]
  exact DiskPlacement.cylinder_hasProductEnds _ hε0 hε1

/-- Placement acts on each full embedded facet by its actual product
extension (BHPW l.597–620). -/
theorem place_facet (p : DiskPlacement)
    (K : ((presentation m n).forget.surface false).Component) :
    p.place (facet W K) = DiskPlacement.cylinder (p '' component W K) 0 1 := by
  rw [facet_eq_cylinder, p.place_cylinder]

/-- Piecewise placement of the constructed facets is exactly placement
of the entire product trace (BHPW l.597–620). -/
theorem iUnion_place_facet (p : DiskPlacement) :
    ⋃ K, p.place (facet W K) = p.place (range W.productParametrization) := by
  rw [← p.place_iUnion, iUnion_facet]

/-- Reflection preserves each underlying product facet as a subset.
The abstract operation separately reverses all boundary orientations
(BHPW (2.20), l.621–627). -/
theorem reflect_facet (K : ((presentation m n).forget.surface false).Component) :
    DiskPlacement.reflect '' facet W K = facet W K := by
  rw [facet_eq_cylinder, DiskPlacement.reflect_cylinder]

/-- The whole realized product presentation has exactly the supplied
radial side collar, so it can be stacked using the existing collar laws
(BHPW l.597–620). -/
theorem hasRadialSide {ε : ℝ} (h : W.HasRadialEnds ε) :
    W.HasRadialSide (⋃ K, facet W K) ε := by
  rw [iUnion_facet]
  exact h.productTrace W

end ExoticS4.Movie.FoamProductMovie
