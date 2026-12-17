import ExoticS4.Paper.Manifold.SatelliteBoundaryIsotopyExtension
import ExoticS4.Paper.Manifold.SatelliteCollarAbsorptionRelative

/-! # Boundary isotopies relative to the fixed exterior splitting

Extend any topological boundary isotopy while retaining `Sigma_K` and
both old co-core systems in open neighborhoods. This allows the actual
feet to be matched to #2148's selected lower disks without demanding
smoothness of their topological parametrizations (X l.1445–1451,
3421–3425, 3532–3541). The matching isotopy itself is not constructed here.
-/

open Set Topology TauCeti
open scoped Manifold ContDiff NNReal unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption

variable (p : ℕ) (hp : Odd p) {g : ℕ}
  (S : RelativeHeegaardSplitting (Exterior p hp) 1 g)

/-- A boundary isotopy extends over the exterior while fixing an open
neighborhood of its entire old positive handlebody and every old negative
co-core neighborhood. No smoothness of the isotopy is used or asserted
(X l.1445–1451, 3421–3425, 3532–3541). -/
theorem exists_relativeBoundaryAmbientIsotopy
    (Φ : AmbientIsotopy (Circle × Circle)) :
    ∃ Ψ : AmbientIsotopy (Exterior p hp),
      (∀ s q, Ψ.toContinuousMap (s, knotBoundary p hp q) =
        knotBoundary p hp (Φ.toContinuousMap (s, q))) ∧
      ∃ U : Set (Exterior p hp), IsOpen U ∧
        S.positive ∪ S.negativeDisks.neighborhoods ⊆ U ∧
        ∀ s, EqOn (fun x ↦ Ψ.toContinuousMap (s, x)) id U := by
  have hb : range (knotBoundary p hp) ⊆
      (S.positive ∪ S.negativeDisks.neighborhoods)ᶜ := fun x hx h ↦ h.elim
    (fun hpos ↦ disjoint_left.mp S.positive_disjoint_boundary hpos
      ((ExteriorAtlas.boundary_eq_knotBoundary p hp).symm ▸ hx))
    (fun hneg ↦ disjoint_left.mp S.negativeDisks.neighborhoods_disjoint_boundary hneg
      ((ExteriorAtlas.boundary_eq_knotBoundary p hp).symm ▸ hx))
  obtain ⟨δ, hδ⟩ := exists_scaledKnotBoundaryCollar_subset p hp
    (S.positive_closed.union S.negativeDisks.isCompact_neighborhoods.isClosed).isOpen_compl hb
  obtain ⟨Ψ, hΨ, hfix⟩ := exists_boundaryAmbientIsotopyExtension p hp δ Φ
  exact ⟨Ψ, fun s q ↦ by simpa only [scaledKnotBoundaryCollar_zero,
      boundaryIsotopyTime_zero, mul_one] using hΨ s q 0,
    (closedBoundaryIsotopyCollar p hp δ)ᶜ,
    (closedBoundaryIsotopyCollar_compact p hp δ).isClosed.isOpen_compl,
    fun x hx ⟨q, hq, he⟩ ↦ hδ q.1 q.2 (hq.2.trans (by norm_num)) (he.symm ▸ hx),
    hfix⟩

/-- The final homeomorphism of the relative ambient isotopy has the
prescribed boundary action and fixes a neighborhood of the old smooth
data (X l.1445–1451, 3421–3425, 3532–3541). -/
theorem exists_relativeBoundaryIsotopyHomeomorph
    (Φ : AmbientIsotopy (Circle × Circle)) :
    ∃ F : Exterior p hp ≃ₜ Exterior p hp,
      (∀ q, F (knotBoundary p hp q) = knotBoundary p hp (Φ.final q)) ∧
      ∃ U : Set (Exterior p hp), IsOpen U ∧
        S.positive ∪ S.negativeDisks.neighborhoods ⊆ U ∧ EqOn F id U := by
  obtain ⟨Ψ, hΨ, U, hU, hsub, hfix⟩ := exists_relativeBoundaryAmbientIsotopy p hp S Φ
  exact ⟨Ψ.finalHomeomorph, fun q ↦ by
    simpa only [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
      using hΨ 1 q, U, hU, hsub, fun x hx ↦ by
    simpa only [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
      using hfix 1 hx⟩

/-- The extension chosen for the fixed exterior splitting. Its smooth
data are protected by an open set, without a global smoothness claim
(X l.1445–1451, 3421–3425). -/
def relativeBoundaryIsotopyHomeomorph (Φ : AmbientIsotopy (Circle × Circle)) :
    Exterior p hp ≃ₜ Exterior p hp :=
  (exists_relativeBoundaryIsotopyHomeomorph p hp S Φ).choose

/-- The chosen extension has exactly the prescribed action on the
original boundary torus (X l.1445–1451). -/
@[simp] theorem relativeBoundaryIsotopyHomeomorph_boundary
    (Φ : AmbientIsotopy (Circle × Circle)) (q : Circle × Circle) :
    relativeBoundaryIsotopyHomeomorph p hp S Φ (knotBoundary p hp q) =
      knotBoundary p hp (Φ.final q) :=
  (exists_relativeBoundaryIsotopyHomeomorph p hp S Φ).choose_spec.1 q

/-- An open neighborhood of the old positive handlebody and negative
co-core neighborhoods is fixed pointwise (X l.1445–1451, 3532–3541). -/
theorem relativeBoundaryIsotopyHomeomorph_fixed_neighborhood
    (Φ : AmbientIsotopy (Circle × Circle)) :
    ∃ U : Set (Exterior p hp), IsOpen U ∧
      S.positive ∪ S.negativeDisks.neighborhoods ⊆ U ∧
      EqOn (relativeBoundaryIsotopyHomeomorph p hp S Φ) id U :=
  (exists_relativeBoundaryIsotopyHomeomorph p hp S Φ).choose_spec.2

/-- Pointwise retention of all old positive points and negative co-core
neighborhoods (X l.1445–1451, 3532–3541). -/
theorem relativeBoundaryIsotopyHomeomorph_fixed
    (Φ : AmbientIsotopy (Circle × Circle)) {x : Exterior p hp}
    (hx : x ∈ S.positive ∪ S.negativeDisks.neighborhoods) :
    relativeBoundaryIsotopyHomeomorph p hp S Φ x = x :=
  (relativeBoundaryIsotopyHomeomorph_fixed_neighborhood p hp S Φ).elim
    fun _ hU ↦ hU.2.2 (hU.2.1 hx)

/-- Collar absorption followed by the supported boundary-isotopy
extension (X l.1445–1451). The matching isotopy must still be constructed. -/
def cutComplementHomeomorphAfterBoundaryIsotopy
    (Φ : AmbientIsotopy (Circle × Circle)) : cutComplement p hp ≃ₜ Exterior p hp :=
  (relativeCutComplementHomeomorph p hp S).trans
    (relativeBoundaryIsotopyHomeomorph p hp S Φ)

/-- The actual feet have the explicit new boundary parametrizations
after the two homeomorphisms (X l.1445–1451). -/
@[simp] theorem cutComplementHomeomorphAfterBoundaryIsotopy_foot
    (Φ : AmbientIsotopy (Circle × Circle)) (i : Fin 2) (q : I × I) :
    cutComplementHomeomorphAfterBoundaryIsotopy p hp S Φ (feetInComplement p hp (i, q)) =
      knotBoundary p hp (Φ.final (absorbedFootBoundary i q)) := by
  exact (congrArg (relativeBoundaryIsotopyHomeomorph p hp S Φ)
    (relativeCutComplementHomeomorph_foot p hp S i q)).trans
      (relativeBoundaryIsotopyHomeomorph_boundary p hp S Φ _)

/-- The composed comparison fixes every old positive point and every
old negative co-core point (X l.1445–1451, 3532–3541). -/
theorem cutComplementHomeomorphAfterBoundaryIsotopy_fixed
    (Φ : AmbientIsotopy (Circle × Circle)) {x : Exterior p hp}
    (hx : x ∈ S.positive ∪ S.negativeDisks.neighborhoods) :
    cutComplementHomeomorphAfterBoundaryIsotopy p hp S Φ
      (exteriorInComplement p hp x) = x :=
  (congrArg (relativeBoundaryIsotopyHomeomorph p hp S Φ)
    (relativeCutComplementHomeomorph_fixed p hp S hx)).trans
      (relativeBoundaryIsotopyHomeomorph_fixed p hp S Φ hx)

/-- The original surface `Sigma_K` is fixed with its parametrization
unchanged (X l.3421–3425). -/
@[simp] theorem cutComplementHomeomorphAfterBoundaryIsotopy_surface
    (Φ : AmbientIsotopy (Circle × Circle)) (x : S.surface.carrier) :
    cutComplementHomeomorphAfterBoundaryIsotopy p hp S Φ
      (exteriorInComplement p hp (S.surface.incl x)) = S.surface.incl x :=
  cutComplementHomeomorphAfterBoundaryIsotopy_fixed p hp S Φ (Or.inl
    (show S.surface.incl x ∈ S.positive ∩ S.negative from
      S.meets.symm ▸ mem_range_self x).1)

/-- The composed comparison remains the identity on an open neighborhood
of both old disk systems and the entire positive handlebody. The two
homeomorphisms need no smoothness outside this neighborhood
(X l.1445–1451, 3421–3425, 3532–3541). -/
theorem cutComplementHomeomorphAfterBoundaryIsotopy_fixed_neighborhood
    (Φ : AmbientIsotopy (Circle × Circle)) :
    ∃ U : Set (Exterior p hp), IsOpen U ∧
      S.positive ∪ S.negativeDisks.neighborhoods ⊆ U ∧
      EqOn (cutComplementHomeomorphAfterBoundaryIsotopy p hp S Φ ∘
        exteriorInComplement p hp) id U := by
  obtain ⟨U, hU, hsubU, hfixU⟩ := relativeCutComplementHomeomorph_fixed_neighborhood p hp S
  obtain ⟨V, hV, hsubV, hfixV⟩ := relativeBoundaryIsotopyHomeomorph_fixed_neighborhood p hp S Φ
  exact ⟨U ∩ V, hU.inter hV, subset_inter hsubU hsubV, fun x hx ↦
    (congrArg (relativeBoundaryIsotopyHomeomorph p hp S Φ) (hfixU hx.1)).trans
      (hfixV hx.2)⟩

/-- Transport the same selected negative disk product through absorption
and the boundary-isotopy extension. Its upper disk is still the selected
smooth disk on the original `Sigma_K` (X l.1445–1451, 3421–3425). -/
def surfaceDiskProductAfterBoundaryIsotopy (Φ : AmbientIsotopy (Circle × Circle))
    (i : Fin 2) : C(Metric.closedBall (0 : ℂ) 1 × I, cutComplement p hp) :=
  (cutComplementHomeomorphAfterBoundaryIsotopy p hp S Φ).symm.toContinuousMap.comp
    (S.surfaceDiskProduct i)

/-- Each entire transported selected product is closed embedded
(X l.1445–1451, 3421–3425). -/
theorem surfaceDiskProductAfterBoundaryIsotopy_closed
    (Φ : AmbientIsotopy (Circle × Circle)) (i : Fin 2) :
    IsClosedEmbedding (surfaceDiskProductAfterBoundaryIsotopy p hp S Φ i) :=
  (cutComplementHomeomorphAfterBoundaryIsotopy p hp S Φ).symm.isClosedEmbedding.comp
    (S.surfaceDiskProduct_closed i)

/-- The upper product face is the original selected smooth disk,
pointwise with its original parametrization (X l.3421–3425). -/
@[simp] theorem surfaceDiskProductAfterBoundaryIsotopy_one
    (Φ : AmbientIsotopy (Circle × Circle)) (i : Fin 2)
    (z : Metric.closedBall (0 : ℂ) 1) :
    surfaceDiskProductAfterBoundaryIsotopy p hp S Φ i (z, 1) =
      exteriorInComplement p hp (S.surface.incl (S.surfaceDiskCoordinates i z.val)) :=
  (cutComplementHomeomorphAfterBoundaryIsotopy p hp S Φ).symm_apply_eq.mpr
    ((S.surfaceDiskProduct_one i z).trans
      (cutComplementHomeomorphAfterBoundaryIsotopy_surface p hp S Φ
        (S.surfaceDiskCoordinates i z.val)).symm)

/-- The lower product face is the inverse image of the same selected
boundary disk, after both homeomorphisms (X l.1445–1451). -/
@[simp] theorem surfaceDiskProductAfterBoundaryIsotopy_zero
    (Φ : AmbientIsotopy (Circle × Circle)) (i : Fin 2)
    (z : Metric.closedBall (0 : ℂ) 1) :
    surfaceDiskProductAfterBoundaryIsotopy p hp S Φ i (z, 0) =
      (cutComplementHomeomorphAfterBoundaryIsotopy p hp S Φ).symm
        (S.surfaceDiskBoundary i z).val :=
  congrArg (cutComplementHomeomorphAfterBoundaryIsotopy p hp S Φ).symm
    (S.surfaceDiskProduct_zero i z)

/-- The two complete selected products stay disjoint after the boundary
isotopy extension (X l.1445–1451, 3532–3541). -/
theorem surfaceDiskProductAfterBoundaryIsotopy_disjoint
    (Φ : AmbientIsotopy (Circle × Circle)) : Pairwise fun i j ↦
    Disjoint (range (surfaceDiskProductAfterBoundaryIsotopy p hp S Φ i))
      (range (surfaceDiskProductAfterBoundaryIsotopy p hp S Φ j)) :=
  fun _ _ hij ↦ disjoint_range_iff.mpr fun x y h ↦
    disjoint_range_iff.mp (S.surfaceDiskProduct_disjoint hij) x y
      ((cutComplementHomeomorphAfterBoundaryIsotopy p hp S Φ).symm.injective h)

/-- The entire selected products avoid every old closed negative co-core
neighborhood after both changes of coordinates (X l.3532–3541). -/
theorem surfaceDiskProductAfterBoundaryIsotopy_notMem_neighborhoods
    (Φ : AmbientIsotopy (Circle × Circle)) (i : Fin 2)
    (q : Metric.closedBall (0 : ℂ) 1 × I) :
    surfaceDiskProductAfterBoundaryIsotopy p hp S Φ i q ∉
      exteriorInComplement p hp '' S.negativeDisks.neighborhoods := by
  rintro ⟨x, hx, he⟩
  have he' : x = S.surfaceDiskProduct i q :=
    (cutComplementHomeomorphAfterBoundaryIsotopy_fixed p hp S Φ (Or.inr hx)).symm.trans
      ((congrArg (cutComplementHomeomorphAfterBoundaryIsotopy p hp S Φ) he).trans
        ((cutComplementHomeomorphAfterBoundaryIsotopy p hp S Φ).apply_symm_apply _))
  exact S.surfaceDiskProduct_notMem_neighborhoods i q (he' ▸ hx)

/-- Matching a lower product point to an actual foot is exactly the
displayed boundary equation. This does not assert existence of an isotopy
satisfying it (X l.1445–1451). -/
theorem surfaceDiskProductAfterBoundaryIsotopy_zero_eq_foot_iff
    (Φ : AmbientIsotopy (Circle × Circle)) (i : Fin 2)
    (z : Metric.closedBall (0 : ℂ) 1) (q : I × I) :
    surfaceDiskProductAfterBoundaryIsotopy p hp S Φ i (z, 0) =
      feetInComplement p hp (i, q) ↔
    (S.surfaceDiskBoundary i z).val =
      knotBoundary p hp (Φ.final (absorbedFootBoundary i q)) := by
  rw [surfaceDiskProductAfterBoundaryIsotopy_zero, Homeomorph.symm_apply_eq,
    cutComplementHomeomorphAfterBoundaryIsotopy_foot]

/-- The lower-end matching problem is exactly a pointwise equation on
the original torus. Thus a parametrized boundary matching suffices, with
no smoothness requirement on the selected lower disks (X l.1445–1451). -/
theorem surfaceDiskProductAfterBoundaryIsotopy_zero_eq_foot_torus_iff
    (Φ : AmbientIsotopy (Circle × Circle)) (i : Fin 2)
    (z : Metric.closedBall (0 : ℂ) 1) (q : I × I) :
    surfaceDiskProductAfterBoundaryIsotopy p hp S Φ i (z, 0) =
      feetInComplement p hp (i, q) ↔
    Φ.final (absorbedFootBoundary i q) =
      (ExteriorAtlas.boundaryTorus p hp).symm (S.surfaceDiskBoundary i z) := by
  rw [surfaceDiskProductAfterBoundaryIsotopy_zero_eq_foot_iff]
  exact Subtype.ext_iff.symm.trans
    ((ExteriorAtlas.boundaryTorus p hp).symm_apply_eq.symm.trans eq_comm)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption
