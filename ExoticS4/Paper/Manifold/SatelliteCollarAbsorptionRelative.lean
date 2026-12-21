import ExoticS4.Paper.Manifold.SatelliteCollarAbsorption
import ExoticS4.Paper.Manifold.RelativeHeegaardAttachmentDisks
import ExoticS4.Paper.Manifold.SatelliteGluedExterior

/-! # Collar absorption relative to the exterior Heegaard splitting

Choose the physical collar scale after fixing the exterior splitting.
The absorption then retains the positive handlebody, hence the original
surface `Sigma_K`, and all old negative co-core neighborhoods pointwise
(X l.1445–1451, 3421–3425, 3532–3541).
-/

open Set Topology Filter TauCeti
open scoped NNReal Manifold ContDiff unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption

open private interior_subset_exteriorSection from
  ExoticS4.Paper.Manifold.SatelliteCollarAbsorption

variable (p : ℕ) (hp : Odd p) {g : ℕ}
  (S : RelativeHeegaardSplitting (Exterior p hp) 1 g)

/-- A sufficiently small physical collar rectangle avoids the whole
positive handlebody and every old negative co-core neighborhood
(X l.1445–1451, 3532–3541). -/
theorem exists_absorptionScale :
    ∃ δ : ℝ≥0ˣ, Disjoint (range (exteriorSection p hp δ))
      (S.positive ∪ S.negativeDisks.neighborhoods) := by
  have hb : range (knotBoundary p hp) ⊆
      (S.positive ∪ S.negativeDisks.neighborhoods)ᶜ := fun x hx h ↦ h.elim
    (fun hpos ↦ disjoint_left.mp S.positive_disjoint_boundary hpos
      ((ExteriorAtlas.boundary_eq_knotBoundary p hp).symm ▸ hx))
    (fun hneg ↦ disjoint_left.mp S.negativeDisks.neighborhoods_disjoint_boundary hneg
      ((ExteriorAtlas.boundary_eq_knotBoundary p hp).symm ▸ hx))
  obtain ⟨δ, hδ⟩ := exists_scaledKnotBoundaryCollar_subset p hp
    (S.positive_closed.union S.negativeDisks.isCompact_neighborhoods.isClosed).isOpen_compl hb
  refine ⟨δ, disjoint_left.mpr ?_⟩
  rintro x ⟨q, rfl⟩ hx
  exact hδ (q.1, Circle.exp q.2.val.re) _
    (by change q.2.val.im + 1 ≤ 2; linarith [(abs_le.mp q.2.property.2).2]) hx

/-- A positive normal scale chosen relative to this exterior splitting,
without changing the splitting (X l.1445–1451, 3421–3425). -/
def absorptionScale : ℝ≥0ˣ := (exists_absorptionScale p hp S).choose

/-- The chosen closed absorption rectangle avoids all the protected old
data, including their boundary points (X l.1445–1451, 3532–3541). -/
theorem absorptionScale_disjoint :
    Disjoint (range (exteriorSection p hp (absorptionScale p hp S)))
      (S.positive ∪ S.negativeDisks.neighborhoods) :=
  (exists_absorptionScale p hp S).choose_spec

/-- Absorption of the actual retained collar into the original exterior,
with the scale chosen after its Heegaard splitting (X l.1445–1451). -/
def relativeCutComplementHomeomorph : cutComplement p hp ≃ₜ Exterior p hp :=
  cutComplementHomeomorph p hp (absorptionScale p hp S)

/-- Absorption is the identity on an open neighborhood of the entire old
positive handlebody and all negative co-core neighborhoods. This retains
the smooth surface and co-core coordinates locally (X l.1445–1451). -/
theorem relativeCutComplementHomeomorph_fixed_neighborhood :
    ∃ U : Set (Exterior p hp), IsOpen U ∧
      S.positive ∪ S.negativeDisks.neighborhoods ⊆ U ∧
      EqOn (relativeCutComplementHomeomorph p hp S ∘ exteriorInComplement p hp) id U := by
  refine ⟨(range (exteriorSection p hp (absorptionScale p hp S)))ᶜ,
    (exteriorSection_closed p hp _).isClosed_range.isOpen_compl,
    fun x hx h ↦ disjoint_left.mp (absorptionScale_disjoint p hp S) h hx, ?_⟩
  exact fun x hx ↦ cutComplementHomeomorph_exterior_of_notMem p hp _ x
    (fun h ↦ hx (interior_subset_exteriorSection p hp _ h))

/-- Every point of the old positive handlebody or an old negative
co-core neighborhood is retained pointwise (X l.1445–1451). -/
theorem relativeCutComplementHomeomorph_fixed {x : Exterior p hp}
    (hx : x ∈ S.positive ∪ S.negativeDisks.neighborhoods) :
    relativeCutComplementHomeomorph p hp S (exteriorInComplement p hp x) = x :=
  (relativeCutComplementHomeomorph_fixed_neighborhood p hp S).elim
    fun _ hU ↦ hU.2.2 (hU.2.1 hx)

/-- The original exterior splitting surface `Sigma_K` is retained with
its original parametrization, before adding the boundary handle
(X l.3421–3425). -/
@[simp] theorem relativeCutComplementHomeomorph_surface (x : S.surface.carrier) :
    relativeCutComplementHomeomorph p hp S
      (exteriorInComplement p hp (S.surface.incl x)) = S.surface.incl x :=
  relativeCutComplementHomeomorph_fixed p hp S (Or.inl
    (show S.surface.incl x ∈ S.positive ∩ S.negative from
      S.meets.symm ▸ mem_range_self x).1)

/-- Each original positive co-core thickening is retained with exactly
its old coordinates (X l.1445–1451, 3421–3425). -/
theorem relativeCutComplementHomeomorph_positiveDisk (i : Fin g)
    (q : ℂ × ℝ) (hq : q ∈ Metric.closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    relativeCutComplementHomeomorph p hp S
      (exteriorInComplement p hp (S.positiveDisks.disk i q)) = S.positiveDisks.disk i q :=
  relativeCutComplementHomeomorph_fixed p hp S
    (Or.inl (S.positiveDisks.disk_subset i ⟨q, hq, rfl⟩))

/-- Each original negative co-core thickening is retained with exactly
its old coordinates, including the two end disks (X l.3532–3541). -/
theorem relativeCutComplementHomeomorph_negativeDisk (i : Fin (g - 1))
    (q : ℂ × ℝ) (hq : q ∈ Metric.closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    relativeCutComplementHomeomorph p hp S
      (exteriorInComplement p hp (S.negativeDisks.disk i q)) = S.negativeDisks.disk i q :=
  relativeCutComplementHomeomorph_fixed p hp S
    (Or.inr (mem_iUnion.mpr ⟨i, q, hq, rfl⟩))

/-- Both selected upper disks of #2148 stay pointwise on the original
smooth exterior surface (X l.1445–1451, 3421–3425). -/
theorem relativeCutComplementHomeomorph_surfaceDisk (i : Fin 2)
    (z : Metric.closedBall (0 : ℂ) 1) :
    relativeCutComplementHomeomorph p hp S
      (exteriorInComplement p hp (S.surfaceDiskProduct i (z, 1))) =
        S.surface.incl (S.surfaceDiskCoordinates i z.val) := by
  simpa only [S.surfaceDiskProduct_one] using
    relativeCutComplementHomeomorph_surface p hp S (S.surfaceDiskCoordinates i z.val)

/-- Choosing the collar relative to the splitting does not change the
exact original-boundary rectangles occupied by the actual feet. Their
matching to the selected lower disks remains a separate construction
(X l.1445–1451). -/
@[simp] theorem relativeCutComplementHomeomorph_foot (i : Fin 2) (q : I × I) :
    relativeCutComplementHomeomorph p hp S (feetInComplement p hp (i, q)) =
      knotBoundary p hp (absorbedFootBoundary i q) :=
  cutComplementHomeomorph_foot p hp (absorptionScale p hp S) i q

/-- The two selected negative disk products in the actual cut complement.
The upper disks remain the original smooth disks on `Sigma_K`; the lower
disks still require matching to the actual handle feet (X l.1445–1451). -/
def relativeSurfaceDiskProduct (i : Fin 2) :
    C(Metric.closedBall (0 : ℂ) 1 × I, cutComplement p hp) :=
  (relativeCutComplementHomeomorph p hp S).symm.toContinuousMap.comp
    (S.surfaceDiskProduct i)

/-- Each entire selected disk product is closed embedded in the actual
cut complement (X l.1445–1451, 3421–3425). -/
theorem relativeSurfaceDiskProduct_closed (i : Fin 2) :
    IsClosedEmbedding (relativeSurfaceDiskProduct p hp S i) :=
  (relativeCutComplementHomeomorph p hp S).symm.isClosedEmbedding.comp
    (S.surfaceDiskProduct_closed i)

/-- The two entire selected products remain disjoint in the actual cut
complement, including both ends (X l.1445–1451, 3532–3541). -/
theorem relativeSurfaceDiskProduct_disjoint : Pairwise fun i j ↦
    Disjoint (range (relativeSurfaceDiskProduct p hp S i))
      (range (relativeSurfaceDiskProduct p hp S j)) := by
  exact fun i j hij ↦ disjoint_range_iff.mpr fun x y h ↦
    disjoint_range_iff.mp (S.surfaceDiskProduct_disjoint hij) x y
      ((relativeCutComplementHomeomorph p hp S).symm.injective h)

/-- The selected products in the actual complement end at the original
surface disks with their parametrizations unchanged (X l.3421–3425). -/
@[simp] theorem relativeSurfaceDiskProduct_one (i : Fin 2)
    (z : Metric.closedBall (0 : ℂ) 1) :
    relativeSurfaceDiskProduct p hp S i (z, 1) =
      exteriorInComplement p hp (S.surface.incl (S.surfaceDiskCoordinates i z.val)) := by
  exact (relativeCutComplementHomeomorph p hp S).symm_apply_eq.mpr
    ((S.surfaceDiskProduct_one i z).trans
      (relativeCutComplementHomeomorph_surface p hp S (S.surfaceDiskCoordinates i z.val)).symm)

/-- The lower ends of the selected products are the inverse images of
the selected original boundary disks. This formula does not identify them
with the actual handle feet (X l.1445–1451). -/
@[simp] theorem relativeSurfaceDiskProduct_zero (i : Fin 2)
    (z : Metric.closedBall (0 : ℂ) 1) :
    relativeSurfaceDiskProduct p hp S i (z, 0) =
      (relativeCutComplementHomeomorph p hp S).symm (S.surfaceDiskBoundary i z).val := by
  exact congrArg (relativeCutComplementHomeomorph p hp S).symm
    (S.surfaceDiskProduct_zero i z)

/-- The complete selected products avoid every original negative co-core
neighborhood in the actual complement (X l.3532–3541). -/
theorem relativeSurfaceDiskProduct_notMem_neighborhoods (i : Fin 2)
    (q : Metric.closedBall (0 : ℂ) 1 × I) :
    relativeSurfaceDiskProduct p hp S i q ∉
      exteriorInComplement p hp '' S.negativeDisks.neighborhoods := by
  rintro ⟨x, hx, he⟩
  have he' : x = S.surfaceDiskProduct i q :=
    (relativeCutComplementHomeomorph_fixed p hp S (Or.inr hx)).symm.trans
      ((congrArg (relativeCutComplementHomeomorph p hp S) he).trans
        ((relativeCutComplementHomeomorph p hp S).apply_symm_apply _))
  exact S.surfaceDiskProduct_notMem_neighborhoods i q (he' ▸ hx)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption
