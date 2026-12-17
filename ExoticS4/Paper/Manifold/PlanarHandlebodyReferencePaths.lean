import ExoticS4.Paper.Manifold.PlanarHandlebodyFreeGroup
import ExoticS4.Lib.HomotopySphere.VanKampen.ClosedHandlePaths

/-!
# Reference paths and the disk-dual basis of the planar solid

For the basing comparison at X 1493–1496, choose a second point in the
actual compact core and a nonconstant reference path to it. Independent
central tails and the original straight handle arcs give paths between
these two points. Their classes relative to the reference path are the
actual disk-dual free generators. Identifying them with faces of a
triangulated sphere remains a separate geometric construction.
-/

open TauCeti Set Topology
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen

noncomputable section
namespace ExoticS4.KnotBar.PlanarHandlebody

local instance : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩

local instance (g : ℕ) : ContractibleSpace (cutClosedHandles g).core :=
  contractible_solidCore g

/-- A second point in the actual core, on the same vertical fiber as the
basepoint and at interval height `3/4` (X 1493–1496). -/
def cutReferenceCoreEnd (g : ℕ) : SolidCore g :=
  solidCoreHomeomorph g
    (((solidCoreHomeomorph g).symm (cutCorePoint g)).1, ⟨3 / 4, by norm_num⟩)

/-- The actual straight vertical reference path, with interval height
`(2+t)/4`, entirely in the compact core (X 1493–1496). -/
def cutReferenceCorePath (g : ℕ) : Path (cutCorePoint g) (cutReferenceCoreEnd g) where
  toFun t := solidCoreHomeomorph g
    (((solidCoreHomeomorph g).symm (cutCorePoint g)).1,
      ⟨(2 + (t : ℝ)) / 4, ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩)
  continuous_toFun := (solidCoreHomeomorph g).continuous.comp (by fun_prop)
  source' := by
    apply (solidCoreHomeomorph g).symm.injective
    norm_num [cutCorePoint]
  target' := by
    norm_num [cutReferenceCoreEnd]

/-- The second endpoint in the actual central open region (X 1493–1496). -/
def cutReferenceEnd (g : ℕ) : (cutHandleStarCover g).U :=
  ⟨(cutReferenceCoreEnd g).val,
    (cutClosedHandles g).core_subset_center (cutReferenceCoreEnd g).property⟩

/-- The reference path as a path in the central open region
(X 1493–1496). -/
def cutReferenceCentralPath (g : ℕ) :
    Path (cutHandleStarCover g).center (cutReferenceEnd g) :=
  (cutReferenceCorePath g).map
    (ContinuousMap.inclusion (cutClosedHandles g).core_subset_center).continuous

/-- The nonconstant reference path in the actual solid (X 1493–1496). -/
def cutReferencePath (g : ℕ) : Path (cutBasepoint g) (cutReferenceEnd g).val :=
  (cutReferenceCentralPath g).map (into (cutHandleStarCover g).U).continuous

/-- The reference has distinct endpoints; the trivial reference generator
comes from path cancellation, not from a constant path (X 1494–1495). -/
theorem cutReferenceEnd_ne_basepoint (g : ℕ) :
    (cutReferenceEnd g).val ≠ cutBasepoint g := by
  intro h
  have ht := congrArg (fun x : Solid g => (((productHomeomorph g).symm x).2 : ℝ)) h
  norm_num [cutReferenceEnd, cutReferenceCoreEnd, cutBasepoint, cutCorePoint,
    solidCoreHomeomorph] at ht

/-- Central paths to the two ends of the original straight handle crossing
(X 1493–1496). -/
def cutCentralTail {g : ℕ} (x : (cutHandleStarCover g).U) (i : Fin g) (b : Bool) :
    Path x ((cutClosedHandles g).crossingEnd (cutCorePoint g) cutDiskCenter i b) :=
  PathConnectedSpace.somePath _ _

/-- A path between the reference endpoints, with independently chosen central
tails and the original disk-crossing arc (X 1493–1496). -/
def cutGeneratorPath {g : ℕ} (i : Fin g) :
    Path (cutBasepoint g) (cutReferenceEnd g).val :=
  ((cutCentralTail (cutHandleStarCover g).center i false).map
      (into (cutHandleStarCover g).U).continuous).trans
    (((cutClosedHandles g).crossingPath cutDiskCenter i).map
      (into ((cutHandleStarCover g).V i)).continuous |>.trans
        ((cutCentralTail (cutReferenceEnd g) i true).map
          (into (cutHandleStarCover g).U).continuous).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Returning from each actual crossing along the reference path gives exactly
its disk-dual free generator (X 1493–1496). -/
theorem cutGeneratorPath_reference {g : ℕ} (i : Fin g) :
    toLoop (Path.Homotopic.Quotient.mk (cutGeneratorPath i) ▷
      (Path.Homotopic.Quotient.mk (cutReferencePath g)).symm) = cutDualLoop i := by
  have h := (cutClosedHandles g).crossingWithTails_reference (cutCorePoint g)
    cutDiskCenter (cutReferenceEnd g) i
    (Path.Homotopic.Quotient.mk (cutCentralTail (cutHandleStarCover g).center i false))
    (Path.Homotopic.Quotient.mk (cutCentralTail (cutReferenceEnd g) i true))
    (Path.Homotopic.Quotient.mk ((cutClosedHandles g).crossingPath cutDiskCenter i))
    (Path.Homotopic.Quotient.mk (cutReferenceCentralPath g))
  simpa only [cutGeneratorPath, cutReferencePath, cutDualLoop,
    ClosedHandles.crossingWithTails, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.mk_symm, cutHandleStarCover] using h

/-- The whole reference path avoids every original cutting disk
(X 1493–1496). -/
theorem cutReferencePath_avoids_disk {g : ℕ} (j : Fin g) (q : I × I) (t : I) :
    cutReferencePath g t ≠ cutDisk j q :=
  cut_center_avoids_disk (cutReferenceCentralPath g t).property j q

set_option backward.isDefEq.respectTransparency false in
/-- The entire crossing path, including both central tails, meets exactly its
own disk at its central point and at the unique time `5/8`. The parameter
comes from the two path concatenations (X 1493–1496). -/
theorem cutGeneratorPath_disk_iff {g : ℕ} (i j : Fin g) (q : I × I) (t : I) :
    cutGeneratorPath i t = cutDisk j q ↔
      i = j ∧ cutDiskCenter = q ∧ (t : ℝ) = 5 / 8 := by
  simp only [cutGeneratorPath, Path.trans_apply]
  split_ifs with h₀ h₁
  all_goals simp only [Path.map_coe, Path.symm_apply, Function.comp_apply, into,
    ContinuousMap.coe_mk]
  · have ht : (t : ℝ) ≠ 5 / 8 := by linarith
    simpa only [ht, and_false, iff_false] using
      cut_center_avoids_disk
        (cutCentralTail (cutHandleStarCover g).center i false ⟨2 * (t : ℝ), by
          constructor <;> linarith [t.property.1]⟩).property j q
  · rw [cutCrossing_disk_iff]
    simp only [Subtype.ext_iff]
    grind
  · have ht : (t : ℝ) ≠ 5 / 8 := by linarith
    simpa only [ht, and_false, iff_false] using
      cut_center_avoids_disk
        (cutCentralTail (cutReferenceEnd g) i true
          (σ ⟨2 * (2 * (t : ℝ) - 1) - 1, by
            constructor <;> linarith [t.property.2]⟩)).property j q

end ExoticS4.KnotBar.PlanarHandlebody
