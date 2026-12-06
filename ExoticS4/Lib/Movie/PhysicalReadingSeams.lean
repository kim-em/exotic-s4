/-
Exteriors and seams cut from the original continued sheet (F l.582–598,
698–713).
-/
module

public import ExoticS4.Lib.Movie.TraceAssembly

/-!
# Original exteriors and physical seams

A placed core can be attached to the original exterior. A common continued
germ on an open height interval supplies padding through the cut.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter
open scoped Manifold Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace TraceExterior

/-- F l.583–586. An already placed core is attached in the original reading
coordinates. Its exterior is the actual continued sheet on the chosen open
exterior domain. -/
def ofPlacedCore (original : SurfaceData (SlabSpace V))
    (core exterior : TopologicalSpace.Opens (SlabSpace V)) : TraceExterior V where
  placement := Diffeomorph.refl _ _ _
  height_eq := fun _ => rfl
  innerDomain := core
  outerDomain := exterior
  exterior := original

/-- F l.583–586. If the core reads the original sheet on its full open domain,
the attachment reads it on the union. The equality includes values of the
normal equation at off-sheet points of the overlap. -/
theorem attach_ofPlacedCore_agrees {S L : SurfaceData (SlabSpace V)}
    {U W : TopologicalSpace.Opens (SlabSpace V)} (h : AgreeOn L S U) :
    AgreeOn ((ofPlacedCore S U W).attach L) S (U ∪ W) := by
  have hp : AgreeOn L S (U ∩ W) := fun x hx => h x hx.1
  have hmap : L.map (ofPlacedCore S U W).placement.toHomeomorph.toEquiv = L :=
    congrArg₂ SurfaceData.mk (show id '' L.carrier = L.carrier from image_id _) rfl
  rw [TraceExterior.attach, hmap]
  exact fun x hx => hx.elim
    (fun hu =>
      let hl := pasteSurface_agree_left hp x hu
      ⟨hl.1.trans (h x hu).1, hl.2.trans (h x hu).2⟩)
    (pasteSurface_agree_right hp x)

end TraceExterior

namespace PaddedMovieSeam

variable {L R S : SurfaceData (SlabSpace V)} {a m b : ℝ}

/-- F l.596–598, 698–713. Construct the physical padding of two placements by
restricting both to the same open height band about the cut. Equality of the
restricted carriers and their defining germs provides the open padding. -/
def ofPaddedGerm (ham : a < m) (hmb : m < b)
    (h : (traceOn L (Ioo a b)).SameGerm (traceOn R (Ioo a b))) :
    PaddedMovieSeam L R m :=
  let U := (Prod.fst ⁻¹' Ioo a b) ∩ interior {p | L.f p = R.f p}
  have hU : IsOpen U := (isOpen_Ioo.preimage continuous_fst).inter isOpen_interior
  have hnear : (traceOn L (Ioo a b)).carrier ⊆ interior {p | L.f p = R.f p} :=
    subset_interior_iff_mem_nhdsSet.mpr h.2
  { padding := ⟨U, hU⟩
    covers := fun p hp =>
      let ht : p.1 ∈ Ioo a b := hp.2.symm ▸ ⟨ham, hmb⟩
      ⟨ht, hnear (hp.1.elim (fun hl => ⟨hl, ht⟩)
        (fun hr => h.1.symm ▸ (show p ∈ (traceOn R (Ioo a b)).carrier from ⟨hr, ht⟩)))⟩
    agrees := fun p hp =>
      ⟨⟨fun hl =>
          (show p ∈ (traceOn R (Ioo a b)).carrier from h.1 ▸
            (show p ∈ (traceOn L (Ioo a b)).carrier from ⟨hl, hp.1⟩)).1,
        fun hr =>
          (show p ∈ (traceOn L (Ioo a b)).carrier from h.1.symm ▸
            (show p ∈ (traceOn R (Ioo a b)).carrier from ⟨hr, hp.1⟩)).1⟩,
        interior_subset hp.2⟩ }

/-- F l.596–598, 698–713. Independently read continuations through the same
physical cut can each be compared with the original germ. Their comparison
constructs the seam required by the trace interpreter. -/
def ofCommonPaddedGerm (ham : a < m) (hmb : m < b)
    (hL : (traceOn L (Ioo a b)).SameGerm (traceOn S (Ioo a b)))
    (hR : (traceOn R (Ioo a b)).SameGerm (traceOn S (Ioo a b))) :
    PaddedMovieSeam L R m :=
  ofPaddedGerm ham hmb (hL.trans hR.symm)

end PaddedMovieSeam

universe v

/-- F l.589–598 and PR #523. An admitted product collar has no projected
triple among its actual protected carrier points, even when the contacts
lie in distinct patches. Projection includes the physical seam height. -/
theorem BallReadingContext.no_protected_projected_triple
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}
    {S : Syntax.{0, v} (Filling H X o c)} (B : BallReadingContext S)
    {F : Filling H X o c} (hF : B.HasProductCollars F)
    {x y z : E4}
    (hx : x ∈ Metric.closedBall 0 1 ∧ B.chart.val x ∈ closure (B.collars : Set X) ∧
      B.chart.val x ∈ F.surface.carrier)
    (hy : y ∈ Metric.closedBall 0 1 ∧ B.chart.val y ∈ closure (B.collars : Set X) ∧
      B.chart.val y ∈ F.surface.carrier)
    (hz : z ∈ Metric.closedBall 0 1 ∧ B.chart.val z ∈ closure (B.collars : Set X) ∧
      B.chart.val z ∈ F.surface.carrier)
    (hxy : (ballFlagCoordinates x).1 = (ballFlagCoordinates y).1)
    (hxz : (ballFlagCoordinates x).1 = (ballFlagCoordinates z).1)
    (hne : x ≠ y) (hne' : x ≠ z) : y = z :=
  let ⟨P, _, _, hp⟩ := B.exists_ordinary_profile_at hF hx.1 hx.2.1 hx.2.2
  let ⟨Q, _, _, hq⟩ := B.exists_ordinary_profile_at hF hy.1 hy.2.1 hy.2.2
  let ⟨R, _, _, hr⟩ := B.exists_ordinary_profile_at hF hz.1 hz.2.1 hz.2.2
  B.ordinaryProfiles.noTriple ⟨x, P.profile⟩ hp ⟨y, Q.profile⟩ hq ⟨z, R.profile⟩ hr
    hxy hxz hne hne'

namespace MovieTrace

variable {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
  {T : LocalTemplates P k Label}

open Gl2.Tangle

/-- F l.596–598, 698–713. A common actual continuation through a padded cut
supplies the geometric subdivision law for independently placed clips with
exact decorated endpoints. -/
theorem ofTemplates_subdivision_ofCommonPaddedGerm (G : Templates T V)
    {C : Type} {B : DiagramBoundary C} {D E F : FramedDiagram P k B}
    (l : FramedMovie T D E) (r : FramedMovie T E F)
    {a m b u v : ℝ} (hc : G.cut a b l r = m) (ham : a ≤ m) (hmb : m ≤ b)
    (hu : u < m) (hv : m < v) {S : SurfaceData (SlabSpace V)}
    (hL : (traceOn (G.extend a m l) (Ioo u v)).SameGerm (traceOn S (Ioo u v)))
    (hR : (traceOn (G.extend m b r) (Ioo u v)).SameGerm (traceOn S (Ioo u v))) :
    (ofTemplates G).Subdivision a m b (.then l r) l r :=
  ofTemplates_subdivision G l r hc ham hmb (PaddedMovieSeam.ofCommonPaddedGerm hu hv hL hR)

end MovieTrace

end ExoticS4.Movie
