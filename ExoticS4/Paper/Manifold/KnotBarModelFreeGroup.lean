import ExoticS4.Paper.Manifold.KnotBarModelCuts
import ExoticS4.Paper.Manifold.PlanarHandlebodyFreeGroup

/-!
# The disk-dual free basis on the chosen C7 model

For every genus `27+n`, the actual chosen solid now has a free basis on the
existing `BasisLabel n`, dual to the actual disks of #2086 (X 1493–1496).
The labels use the same nonreference vertices as the prescribed words.
Identifying these based classes with face-zero crossings in a realized
triangulated sphere remains a geometric comparison, not a relabeling theorem.
-/

open TauCeti Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Pants

open PlanarHandlebody

/-- The actual basepoint of the C7 model handlebody (X 1493–1496). -/
def modelCutBasepoint (n : ℕ) : ModelHandlebody n := cutBasepoint (genus n)

/-- The based class dual to the disk with the existing C7 basis label
(X 1493–1496). -/
def modelCutDualLoop {n : ℕ} (j : BasisLabel n) :
    PathGroup (ModelHandlebody n) (modelCutBasepoint n) :=
  cutDualLoop (basisHoleEquiv n j)

/-- The actual model has a free basis with the specified disk-dual generators
and the existing nonreference-vertex labels (X 1493–1496). -/
theorem exists_modelCutFreeBasis_dual (n : ℕ) :
    ∃ e : FreeGroup (BasisLabel n) ≃*
        PathGroup (ModelHandlebody n) (modelCutBasepoint n),
      ∀ j, e (FreeGroup.of j) = modelCutDualLoop j := by
  obtain ⟨e, he⟩ := exists_cutFreeBasis_dual (genus n)
  refine ⟨(FreeGroup.freeGroupCongr (basisHoleEquiv n)).trans e, fun j => ?_⟩
  change e (FreeGroup.map (basisHoleEquiv n) (FreeGroup.of j)) = _
  rw [FreeGroup.map.of]
  exact he (basisHoleEquiv n j)

/-- A chosen free basis of the actual model, with the previously fixed C7
indexing (X 1493–1496). No handlebody automorphism is involved. -/
def modelCutFreeBasis (n : ℕ) : FreeGroup (BasisLabel n) ≃*
    PathGroup (ModelHandlebody n) (modelCutBasepoint n) :=
  (exists_modelCutFreeBasis_dual n).choose

/-- The chosen isomorphism retains every actual disk-dual class
(X 1493–1496). -/
theorem modelCutFreeBasis_of {n : ℕ} (j : BasisLabel n) :
    modelCutFreeBasis n (FreeGroup.of j) = modelCutDualLoop j :=
  (exists_modelCutFreeBasis_dual n).choose_spec j

/-- Central tails avoid every actual C7 disk, with its original unit-disk
parameter (X 1493–1496). -/
theorem modelCut_center_avoids_disk {n : ℕ} {x : ModelHandlebody n}
    (hx : x ∈ (cutHandleStarCover (genus n)).U) (j : BasisLabel n)
    (z : Metric.closedBall (0 : ℂ) 1) : x ≠ modelCutDisk j z :=
  cut_center_avoids_disk hx (basisHoleEquiv n j)
    ((squareHomeomorphClosedBall (F := ℂ) (by simp)).symm z)

/-- The model crossing arc meets precisely the disk with its own C7 label,
at its specified central point and at time `1/2` (X 1493–1496). -/
theorem modelCutCrossing_disk_iff {n : ℕ} (j k : BasisLabel n)
    (z : Metric.closedBall (0 : ℂ) 1) (t : I) :
    ((cutClosedHandles (genus n)).crossingPath cutDiskCenter (basisHoleEquiv n j) t).val =
        modelCutDisk k z ↔
      j = k ∧ cutDiskCenter = (squareHomeomorphClosedBall (F := ℂ) (by simp)).symm z ∧
        t = (⟨1 / 2, by norm_num⟩ : I) := by
  simpa only [modelCutDisk, (basisHoleEquiv n).injective.eq_iff] using
    cutCrossing_unitDisk_iff z (basisHoleEquiv n j) (basisHoleEquiv n k) t

end ExoticS4.KnotBar.Pants
