module

public import ExoticS4.Lib.Gl2.Blanchet.DiskPlacement
public import TauCeti.KnotTheory.SmoothLink.Basic

/-!
# Embedded blue tangles in a disk

This is the blue matching subcase of the disk-web objects in BHPW
l.597–600. Arcs are actual smooth embeddings of the compact interval,
circles are actual smooth circle embeddings, and the entire components
are disjoint. Their product traces retain the interval endpoints. No
claim about bicolored fillings or the cup basis is made by this object
definition (BHPW l.584–595, 1007–1067).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open Set Function Topology
open scoped Manifold ContDiff

/-- A smooth embedded blue tangle with labelled arc and circle components,
whose interior lies in the open disk and whose arc ends lie on its boundary.
Each arc is parametrized from its incoming to its outgoing end. A radial
collar at an arc end is additional data (BHPW l.597–600; F l.1213–1219). -/
structure EmbeddedBlueTangle (m n : ℕ) where
  /-- Smooth compact arcs, including both boundary endpoints. -/
  arc : Fin m → TauCeti.SmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, DiskPlane) ∞ unitInterval DiskPlane
  /-- The smooth vertex-free circle components. -/
  circles : TauCeti.SmoothLinkEmbedding 𝓘(ℝ, DiskPlane) DiskPlane n
  /-- Whole distinct arcs are disjoint, including at their endpoints. -/
  arc_disjoint : Pairwise (fun i j => Disjoint (range (arc i)) (range (arc j)))
  /-- No arc meets any circle. -/
  arc_circle_disjoint : ∀ i j, Disjoint (range (arc i)) (range (circles j))
  /-- The interior of an arc lies in the open disk. -/
  arc_interior : ∀ i (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < 1 → ‖arc i t‖ < 1
  /-- Both ends of every arc lie on the actual boundary circle. -/
  arc_boundary : ∀ i, ‖arc i 0‖ = 1 ∧ ‖arc i 1‖ = 1
  /-- Circle components lie in the open disk. -/
  circle_interior : ∀ i z, ‖circles i z‖ < 1

namespace EmbeddedBlueTangle

variable {m n : ℕ} (W : EmbeddedBlueTangle m n)

/-- The disjoint union of the compact component parameter spaces
(BHPW l.597–600). -/
abbrev Source (m n : ℕ) := (Σ _ : Fin m, unitInterval) ⊕ (Σ _ : Fin n, Circle)

/-- The actual planar map on all components (BHPW l.597–600). -/
def parametrization : Source m n → DiskPlane :=
  Sum.elim (fun z => W.arc z.1 z.2) (fun z => W.circles z.1 z.2)

/-- The occupied subset remembers all arc and circle components
(BHPW l.597–600). -/
def carrier : Set DiskPlane := range W.parametrization

/-- Continuity on the entire compact source, including endpoints
(BHPW l.597–600). -/
theorem continuous_parametrization : Continuous W.parametrization := by
  exact continuous_sum_dom.mpr
    ⟨continuous_sigma_iff.mpr (fun i => (W.arc i).isEmbedding.continuous),
      continuous_sigma_iff.mpr (fun i => (W.circles i).isEmbedding.continuous)⟩

/-- Distinct source points give distinct planar points, across all
components and including arc endpoints (BHPW l.597–600). -/
theorem injective_parametrization : Injective W.parametrization := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      by_cases hxy : x.1 = y.1
      · refine congrArg Sum.inl (Sigma.ext hxy ?_)
        exact heq_of_eq ((W.arc x.1).isEmbedding.injective
          (h.trans (congrArg (fun i => W.arc i y.2) hxy).symm))
      · exact (Set.disjoint_left.mp (W.arc_disjoint hxy)
          (mem_range_self x.2) ⟨y.2, h.symm⟩).elim
    | inr y =>
      exact (Set.disjoint_left.mp (W.arc_circle_disjoint x.1 y.1)
        (mem_range_self x.2) ⟨y.2, h.symm⟩).elim
  | inr x =>
    cases y with
    | inl y =>
      exact (Set.disjoint_left.mp (W.arc_circle_disjoint y.1 x.1)
        (mem_range_self y.2) ⟨x.2, h⟩).elim
    | inr y =>
      by_cases hxy : x.1 = y.1
      · refine congrArg Sum.inr (Sigma.ext hxy ?_)
        exact heq_of_eq ((W.circles x.1).isEmbedding.injective
          (h.trans (congrArg (fun i => W.circles i y.2) hxy).symm))
      · exact (Set.disjoint_left.mp (W.circles.pairwiseDisjoint_range hxy)
          (mem_range_self x.2) ⟨y.2, h.symm⟩).elim

/-- The complete tangle is a closed topological embedding, rather than
merely a family of immersed curves (BHPW l.597–600). -/
theorem isClosedEmbedding_parametrization : IsClosedEmbedding W.parametrization :=
  W.continuous_parametrization.isClosedEmbedding W.injective_parametrization

/-- The embedded tangle is compact (BHPW l.597–600). -/
theorem isCompact_carrier : IsCompact W.carrier :=
  isCompact_range W.continuous_parametrization

/-- Every point on a specified arc belongs to the whole tangle
(BHPW l.597–600). -/
theorem arc_mem_carrier (i : Fin m) (t : unitInterval) : W.arc i t ∈ W.carrier :=
  ⟨Sum.inl ⟨i, t⟩, rfl⟩

/-- Every point on a specified circle belongs to the whole tangle
(BHPW l.597–600). -/
theorem circle_mem_carrier (i : Fin n) (z : Circle) : W.circles i z ∈ W.carrier :=
  ⟨Sum.inr ⟨i, z⟩, rfl⟩

/-- An arc, including its two ends, lies in the closed disk
(BHPW l.597–600). -/
theorem norm_arc_le (i : Fin m) (t : unitInterval) : ‖W.arc i t‖ ≤ 1 := by
  by_cases hzero : t = 0
  · simpa only [hzero, (W.arc_boundary i).1] using (le_refl (1 : ℝ))
  · by_cases hone : t = 1
    · simpa only [hone, (W.arc_boundary i).2] using (le_refl (1 : ℝ))
    · exact (W.arc_interior i t (unitInterval.pos_iff_ne_zero.mpr hzero)
        (unitInterval.lt_one_iff_ne_one.mpr hone)).le

/-- All of the tangle, with no components omitted, lies in the fixed
closed disk (BHPW l.597–600). -/
theorem carrier_subset_disk : W.carrier ⊆ webDisk := by
  rintro _ ⟨x | x, rfl⟩ <;> simp only [webDisk, Metric.mem_closedBall, dist_zero_right]
  · exact W.norm_arc_le x.1 x.2
  · exact (W.circle_interior x.1 x.2).le

/-- Each blue arc gives an embedded rectangle in the thickened disk,
with the product manifold with corners on its source (BHPW l.597–620). -/
def arcProduct (i : Fin m) :
    TauCeti.SmoothEmbedding ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓘(ℝ, DiskPlane).prod 𝓘(ℝ)) ∞
      (unitInterval × unitInterval) (DiskPlane × ℝ) :=
  (W.arc i).prodMap (TauCeti.SmoothEmbedding.ofIsSmoothEmbedding
    (fun t : unitInterval => (t : ℝ)) isSmoothEmbedding_subtypeVal_Icc)

/-- Each circle gives an embedded annulus, including both product ends
(BHPW l.597–620). -/
def circleProduct (i : Fin n) :
    TauCeti.SmoothEmbedding ((𝓡 1).prod (𝓡∂ 1)) (𝓘(ℝ, DiskPlane).prod 𝓘(ℝ)) ∞
      (Circle × unitInterval) (DiskPlane × ℝ) :=
  (W.circles i).prodMap (TauCeti.SmoothEmbedding.ofIsSmoothEmbedding
    (fun t : unitInterval => (t : ℝ)) isSmoothEmbedding_subtypeVal_Icc)

/-- The parametrization of the whole product trace (BHPW l.597–620). -/
def productParametrization (z : Source m n × unitInterval) : DiskPlane × ℝ :=
  (W.parametrization z.1, z.2)

/-- The product trace has no identifications beyond those in the
original embedded tangle (BHPW l.597–620). -/
theorem isClosedEmbedding_productParametrization :
    IsClosedEmbedding W.productParametrization := by
  exact W.isClosedEmbedding_parametrization.prodMap (IsClosedEmbedding.subtypeVal isClosed_Icc)

/-- The image of the embedded product trace is the literal product of
the entire web with the height interval (BHPW l.597–620). -/
theorem range_productParametrization : range W.productParametrization =
    DiskPlacement.cylinder W.carrier 0 1 := by
  ext z; simp [productParametrization, DiskPlacement.cylinder, carrier,
    Prod.ext_iff, Set.mem_range]

/-- The oriented endpoints of the actual arcs (BHPW l.597–600). -/
def endpoint (z : Fin m × Bool) : DiskPlane := W.arc z.1 (if z.2 then 1 else 0)

/-- Every recorded endpoint lies on the actual boundary circle
(BHPW l.597–600). -/
theorem norm_endpoint (i : Fin m) (b : Bool) : ‖W.endpoint (i, b)‖ = 1 := by
  cases b <;> simp only [endpoint, Bool.false_eq_true, ↓reduceIte, W.arc_boundary]

/-- An arc meets the boundary circle precisely at its two endpoints
(BHPW l.597–600). -/
theorem norm_arc_eq_one_iff (i : Fin m) (t : unitInterval) :
    ‖W.arc i t‖ = 1 ↔ t = 0 ∨ t = 1 := by
  by_cases hzero : t = 0
  · simp only [hzero, (W.arc_boundary i).1, true_or]
  · by_cases hone : t = 1
    · simp only [hone, (W.arc_boundary i).2, or_true]
    · exact iff_of_false ((W.arc_interior i t (unitInterval.pos_iff_ne_zero.mpr hzero)
        (unitInterval.lt_one_iff_ne_one.mpr hone)).ne) (not_or.mpr ⟨hzero, hone⟩)

/-- The disk boundary meets the complete tangle at exactly the recorded
arc ends. No circle component or interior point is added to this boundary
(BHPW l.597–600). -/
theorem carrier_inter_sphere : W.carrier ∩ Metric.sphere 0 1 = range W.endpoint := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨z, rfl⟩, hx⟩
    cases z with
    | inl z =>
      rcases (W.norm_arc_eq_one_iff z.1 z.2).mp
        (by simpa only [Metric.mem_sphere, dist_zero_right, parametrization,
          Sum.elim_inl] using hx) with ht | ht
      · exact ⟨(z.1, false), by simp [endpoint, parametrization, ht]⟩
      · exact ⟨(z.1, true), by simp [endpoint, parametrization, ht]⟩
    | inr z =>
      exact ((W.circle_interior z.1 z.2).ne
        (by simpa only [Metric.mem_sphere, dist_zero_right, parametrization,
          Sum.elim_inr] using hx)).elim
  · rintro _ ⟨⟨i, b⟩, rfl⟩
    exact ⟨W.arc_mem_carrier i _,
      by simpa only [Metric.mem_sphere, dist_zero_right] using W.norm_endpoint i b⟩

/-- The side boundary of the actual product filling consists exactly of
the vertical intervals on the prescribed arc ends (BHPW l.597–600).
This retains the proper interval seams of a disk Hom. -/
theorem productTrace_inter_side :
    range W.productParametrization ∩ (Metric.sphere 0 1 ×ˢ Icc 0 1) =
      range W.endpoint ×ˢ Icc 0 1 := by
  simp only [range_productParametrization, DiskPlacement.cylinder,
    prod_inter_prod, carrier_inter_sphere, inter_self]

/-- Both product end collars of the entire embedded trace have the
original web as their spatial section (BHPW l.597–620). -/
theorem productTrace_hasProductEnds {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1) :
    DiskPlacement.HasProductEnds (range W.productParametrization) W.carrier W.carrier ε := by
  simpa only [range_productParametrization] using
    DiskPlacement.cylinder_hasProductEnds W.carrier hε0 hε

/-- An arbitrary smooth planar placement acts on the actual entire
tangle, including endpoints (BHPW l.597–620). -/
def placedParametrization (p : DiskPlacement) : Source m n → DiskPlane :=
  p ∘ W.parametrization

/-- A planar placement preserves the embedded whole tangle, rather than
only the number of its components (BHPW l.597–620). -/
theorem isEmbedding_placedParametrization (p : DiskPlacement) :
    IsEmbedding (W.placedParametrization p) :=
  p.embedding.isEmbedding.comp W.isClosedEmbedding_parametrization.isEmbedding

/-- The entire placed tangle remains compact (BHPW l.597–620). -/
theorem isCompact_placedCarrier (p : DiskPlacement) : IsCompact (p '' W.carrier) :=
  W.isCompact_carrier.image p.embedding.isEmbedding.continuous

/-- Placing the product trace places every surface point and retains
its height (BHPW l.597–620). -/
theorem place_productTrace (p : DiskPlacement) :
    p.place (range W.productParametrization) =
      DiskPlacement.cylinder (p '' W.carrier) 0 1 := by
  rw [range_productParametrization, DiskPlacement.place_cylinder]

end EmbeddedBlueTangle
end ExoticS4.Gl2.Blanchet
