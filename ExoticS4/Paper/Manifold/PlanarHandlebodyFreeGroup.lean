import ExoticS4.Paper.Manifold.PlanarHandlebodyCore

/-!
# A free basis dual to the actual planar product disks

The closed decomposition and its contractible core allow #2064's proved
van Kampen theorem to be applied to the chosen smooth solid itself. The
basis loops have central tails and a straight crossing of exactly their own
original disk (X 1489–1496). This does not identify those loops with the
face-zero crossings of the triangulated sphere or with the smooth circular
representatives of `PlanarHandlebodyCutCircles`.
-/

open TauCeti Set Topology
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen

noncomputable section
namespace ExoticS4.KnotBar.PlanarHandlebody

private theorem contractible_interval : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩

private theorem contractible_square : ContractibleSpace (I × I) := by
  let := contractible_interval
  infer_instance

/-- Fix the point at the bottom of the outer circle and at the middle of its
vertical fiber as basepoint in the compact core (X 1493–1496). -/
def cutCorePoint (g : ℕ) : SolidCore g :=
  solidCoreHomeomorph g
    (coreSection g ⟨0, by
      constructor <;> dsimp only [outerRadius] <;> linarith [Nat.cast_nonneg (α := ℝ) g]⟩,
      ⟨1 / 2, by norm_num⟩)

/-- The actual basepoint of the chosen planar solid (X 1493–1496). -/
def cutBasepoint (g : ℕ) : Solid g := (cutCorePoint g).val

/-- The transverse point used by the disk-dual loops (X 1493–1496). -/
def cutDiskCenter : I × I := (⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩)

/-- The star cover of the actual solid by its central region and closed-handle
interiors, using the proved core contraction (X 1493–1496). -/
def cutHandleStarCover (g : ℕ) : StarCover (Fin g) Bool (Solid g) := by
  let := contractible_square
  let : ContractibleSpace (cutClosedHandles g).core := contractible_solidCore g
  exact (cutClosedHandles g).starCover (cutCorePoint g) cutDiskCenter

/-- The based class dual to an actual product cutting disk (X 1493–1496). -/
def cutDualLoop {g : ℕ} (i : Fin g) : Loops (Solid g) (cutBasepoint g) :=
  (cutHandleStarCover g).stableLetter i false

/-- The chosen planar solid has a free basis indexed by its actual cutting
disks, with the specified disk-dual classes as generators (X 1493–1496). -/
theorem exists_cutFreeBasis_dual (g : ℕ) :
    ∃ e : FreeGroup (Fin g) ≃* Loops (Solid g) (cutBasepoint g),
      ∀ i, e (FreeGroup.of i) = cutDualLoop i := by
  let := contractible_square
  let : ContractibleSpace (cutClosedHandles g).core := contractible_solidCore g
  exact (cutClosedHandles g).exists_freeGroup_mulEquiv (cutCorePoint g) cutDiskCenter

/-- The disk-dual class has central tails and an actual straight crossing arc
inside its product neighborhood (X 1493–1496). -/
theorem cutDualLoop_eq_crossing {g : ℕ} (i : Fin g) :
    let P := cutHandleStarCover g
    cutDualLoop i = toLoop
      ((P.leftPath i false).map (into P.U) ▷
        (Path.Homotopic.Quotient.mk ((cutClosedHandles g).crossingPath
          cutDiskCenter i)).map (into (P.V i)) ▷
        ((P.leftPath i true).map (into P.U)).symm) := by
  let := contractible_square
  let : ContractibleSpace (cutClosedHandles g).core := contractible_solidCore g
  exact (cutClosedHandles g).stableLetter_eq_crossing (cutCorePoint g) cutDiskCenter i

/-- Every central tail of these based loops avoids every point of every
original cutting disk (X 1493–1496). -/
theorem cut_center_avoids_disk {g : ℕ} {x : Solid g}
    (hx : x ∈ (cutHandleStarCover g).U) (i : Fin g) (q : I × I) :
    x ≠ cutDisk i q := by
  intro he
  have hm : x = (cutClosedHandles g).handle i (q, ⟨1 / 2, by norm_num⟩) :=
    he.trans (closedCutHandle_middle i q).symm
  exact (cutClosedHandles g).middle_not_mem_center q i (hm ▸ hx)

/-- The crossing arc meets precisely its own original disk, at its chosen
central point and at the unique time `1/2` (X 1493–1496). -/
theorem cutCrossing_disk_iff {g : ℕ} (q : I × I) (i j : Fin g) (t : I) :
    ((cutClosedHandles g).crossingPath cutDiskCenter i t).val = cutDisk j q ↔
      i = j ∧ cutDiskCenter = q ∧ t = (⟨1 / 2, by norm_num⟩ : I) := by
  rw [← closedCutHandle_middle j q]
  exact (cutClosedHandles g).crossingPath_middle_iff cutDiskCenter q i j t

/-- The same crossing criterion for the original unit-disk parametrization
(X 1493–1496). -/
theorem cutCrossing_unitDisk_iff {g : ℕ}
    (z : Metric.closedBall (0 : ℂ) 1) (i j : Fin g) (t : I) :
    ((cutClosedHandles g).crossingPath cutDiskCenter i t).val = cutUnitDisk j z ↔
      i = j ∧ cutDiskCenter = (squareHomeomorphClosedBall (F := ℂ) (by simp)).symm z ∧
        t = (⟨1 / 2, by norm_num⟩ : I) :=
  cutCrossing_disk_iff _ i j t

end ExoticS4.KnotBar.PlanarHandlebody
