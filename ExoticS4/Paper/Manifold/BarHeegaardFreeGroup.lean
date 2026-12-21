import ExoticS4.Paper.Manifold.KnotBarInitialSplitting
import ExoticS4.Lib.HomotopySphere.VanKampen.ClosedHandles

/-! # Free fundamental groups from complete positive disk systems

The complete disk system at X 1477–1480 gives a closed ball with product
handles reattached along their two end disks. The open star-cover van Kampen
proof retains the loops dual to these actual disks, as needed at X 1489–1496.
-/

open Set Topology Metric
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen

namespace ExoticS4.KnotBar

namespace BarDiskSystem

variable {H : CollaredGenusTwoEnd} {g n : ℕ} {S : BarHeegaardSurface H g}
  {side : Set H.carrier} (D : BarDiskSystem S side n)

/-- A closed disk neighborhood meets the cut-open side exactly at its ends
(X 1477–1480). -/
theorem disk_mem_cutSide_iff (i : Fin n) {p : ℂ × ℝ}
    (hp : p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    D.disk i p ∈ D.cutSide ↔ p.2 = -1 ∨ p.2 = 1 := by
  constructor
  · exact fun hx => (eq_or_lt_of_le hp.2.1).elim (fun he => Or.inl he.symm)
      (fun hl => Or.inr (hp.2.2.antisymm (le_of_not_gt fun hu =>
        hx.2 (mem_iUnion.mpr ⟨i, p, ⟨hp.1, hl, hu⟩, rfl⟩))))
  · intro ht
    refine ⟨D.disk_subset i ⟨p, hp, rfl⟩, ?_⟩
    rintro hrem
    rcases mem_iUnion.mp hrem with ⟨j, q, hq, he⟩
    by_cases hij : i = j
    · subst j
      have hqp : q = p := (D.disk i).injOn
        (D.source_contains i ⟨hq.1, hq.2.1.le, hq.2.2.le⟩) (D.source_contains i hp) he
      exact ht.elim (fun ht => hq.2.1.ne ((congrArg Prod.snd hqp).trans ht).symm)
        (fun ht => hq.2.2.ne ((congrArg Prod.snd hqp).trans ht))
    · exact disjoint_left.mp (D.disk_disjoint hij) ⟨p, hp, rfl⟩
        ⟨q, ⟨hq.1, hq.2.1.le, hq.2.2.le⟩, he⟩

/-- Normalize the longitudinal interval of the given disk charts to `[0,1]`. -/
noncomputable def handleCoordinates : C(closedBall (0 : ℂ) 1 × I, ℂ × ℝ) :=
  ⟨fun p => (p.1.val, 2 * (p.2 : ℝ) - 1), by fun_prop⟩

/-- Normalized handle coordinates lie in the original closed thickening. -/
theorem handleCoordinates_mem (p : closedBall (0 : ℂ) 1 × I) :
    handleCoordinates p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  exact ⟨p.1.property, ⟨by dsimp [handleCoordinates]; linarith [p.2.property.1],
    by dsimp [handleCoordinates]; linarith [p.2.property.2]⟩⟩

/-- Normalizing the interval preserves the product coordinates injectively. -/
theorem injective_handleCoordinates : Function.Injective handleCoordinates := by
  intro p q he
  refine Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext ?_)
  have ht := congrArg Prod.snd he
  dsimp [handleCoordinates] at ht
  linarith

/-- The given closed disk neighborhood as a product handle in its assigned side. -/
noncomputable def closedHandle (i : Fin n) : C(closedBall (0 : ℂ) 1 × I, side) :=
  ⟨fun p => ⟨D.disk i (handleCoordinates p),
    D.disk_subset i ⟨handleCoordinates p, handleCoordinates_mem p, rfl⟩⟩,
    ((D.disk i).continuousOn.comp_continuous handleCoordinates.continuous
      (fun p => D.source_contains i (handleCoordinates_mem p))).subtype_mk _⟩

/-- The actual closed product handle is embedded. -/
theorem closedHandle_isEmbedding (i : Fin n) : IsEmbedding (D.closedHandle i) := by
  exact ((D.closedHandle i).continuous.isClosedEmbedding fun p q he =>
    injective_handleCoordinates ((D.disk i).injOn
      (D.source_contains i (handleCoordinates_mem p))
      (D.source_contains i (handleCoordinates_mem q)) (congrArg Subtype.val he))).isEmbedding

/-- The normalized product has exactly the original thickening as its image. -/
theorem mem_range_closedHandle (i : Fin n) (x : side) :
    x ∈ range (D.closedHandle i) ↔
      x.val ∈ D.disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  constructor
  · exact fun ⟨p, he⟩ => ⟨handleCoordinates p, handleCoordinates_mem p, congrArg Subtype.val he⟩
  · rintro ⟨p, hp, he⟩
    let q : closedBall (0 : ℂ) 1 × I :=
      (⟨p.1, hp.1⟩, ⟨(p.2 + 1) / 2, by constructor <;> linarith [hp.2.1, hp.2.2]⟩)
    refine ⟨q, Subtype.ext ?_⟩
    exact (congrArg (D.disk i) (show handleCoordinates q = p from Prod.ext rfl
      (show 2 * ((p.2 + 1) / 2) - 1 = p.2 from by ring))).trans he

/-- The cut-open side regarded as a subset of its original side. -/
noncomputable def cutCore : Set side := Subtype.val ⁻¹' D.cutSide

/-- Subtyping the cut-open side twice preserves its topology. -/
def cutCoreHomeomorph : D.cutCore ≃ₜ D.cutSide where
  toFun := fun p => ⟨p.val.val, p.property⟩
  invFun := fun p => ⟨⟨p.val, p.property.1⟩, p.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The closed handle attaches precisely at longitudinal coordinates zero and one. -/
theorem closedHandle_mem_cutCore_iff (i : Fin n) (p : closedBall (0 : ℂ) 1 × I) :
    D.closedHandle i p ∈ D.cutCore ↔ p.2 = 0 ∨ p.2 = 1 := by
  change D.disk i (handleCoordinates p) ∈ D.cutSide ↔ p.2 = 0 ∨ p.2 = 1
  rw [D.disk_mem_cutSide_iff i (handleCoordinates_mem p)]
  simp only [handleCoordinates, ContinuousMap.coe_mk, Subtype.ext_iff,
    show ((0 : I) : ℝ) = 0 from rfl, show ((1 : I) : ℝ) = 1 from rfl]
  exact ⟨Or.imp (fun h => by linarith) (fun h => by linarith),
    Or.imp (fun h => by linarith) (fun h => by linarith)⟩

/-- The actual complete disk system supplies the closed handle decomposition
used by van Kampen (X 1477–1480). No fundamental-group hypothesis is supplied. -/
noncomputable def closedHandles (hc : IsCompact D.cutSide) :
    OAI.AlgebraicTopology.VanKampen.ClosedHandles (Fin n) (closedBall (0 : ℂ) 1) side := by
  let : CompactSpace D.cutSide := isCompact_iff_compactSpace.mp hc
  let : CompactSpace D.cutCore := D.cutCoreHomeomorph.symm.compactSpace
  refine
    { core := D.cutCore
      isCompact_core := isCompact_iff_compactSpace.mpr inferInstance
      handle := D.closedHandle
      embedding := D.closedHandle_isEmbedding
      disjoint := ?_
      covers := ?_
      attaches := D.closedHandle_mem_cutCore_iff }
  · exact fun i j hij => disjoint_left.mpr fun x hx hy =>
      disjoint_left.mp (D.disk_disjoint hij)
        ((D.mem_range_closedHandle i x).mp hx) ((D.mem_range_closedHandle j x).mp hy)
  · intro x
    have hx : x.val ∈ D.cutSide ∪ D.thickenings := D.cutSide_union_thickenings.symm ▸ x.property
    rcases hx with hx | hx
    · exact Or.inl hx
    · rcases mem_iUnion.mp hx with ⟨i, hi⟩
      exact Or.inr ⟨i, (D.mem_range_closedHandle i x).mpr hi⟩

/-- The midpoint of the normalized handle is the original compressing disk. -/
theorem closedHandle_middle_val (i : Fin n) (q : closedBall (0 : ℂ) 1) :
    (D.closedHandle i (q, ⟨1 / 2, by norm_num⟩)).val = D.disk i (q.val, 0) := by
  exact congrArg (D.disk i) (show handleCoordinates (q, ⟨1 / 2, by norm_num⟩) = (q.val, 0)
    from Prod.ext rfl (by norm_num [handleCoordinates]))

end BarDiskSystem
namespace BarHeegaardSplitting

variable {H : CollaredGenusTwoEnd} {g : ℕ} (S : BarHeegaardSplitting H g)

/-- An actual point of the positive handlebody, obtained from its complete
compression to a ball (X 1477–1480). -/
noncomputable def positivePoint : S.positive :=
  let p := S.positiveComplete.symm ⟨0, mem_closedBall_self zero_le_one⟩
  ⟨p.val, p.property.1⟩

/-- The specified positive point belongs to the cut-open core (X 1477–1480). -/
noncomputable def positiveCorePoint : S.positiveDisks.cutCore :=
  S.positiveDisks.cutCoreHomeomorph.symm
    (S.positiveComplete.symm ⟨0, mem_closedBall_self zero_le_one⟩)

/-- The complete positive disk system gives an actual closed handle decomposition. -/
noncomputable def positiveClosedHandles :
    OAI.AlgebraicTopology.VanKampen.ClosedHandles (Fin g) (closedBall (0 : ℂ) 1) S.positive := by
  let : CompactSpace S.positiveDisks.cutSide := S.positiveComplete.symm.compactSpace
  exact S.positiveDisks.closedHandles (isCompact_iff_compactSpace.mpr inferInstance)

/-- The cut-open positive core is contractible, by its given homeomorphism to a ball. -/
theorem contractible_positiveCore : ContractibleSpace S.positiveDisks.cutCore := by
  let : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace
      ⟨0, mem_closedBall_self zero_le_one⟩
  exact (S.positiveDisks.cutCoreHomeomorph.trans S.positiveComplete).contractibleSpace

/-- The transverse closed disk is contractible. -/
private theorem contractible_disk : ContractibleSpace (closedBall (0 : ℂ) 1) := by
  exact (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩

/-- The star cover by the cut-open ball with outer handle thirds and the actual
handle interiors (X 1477–1480, 1489–1496). -/
noncomputable def positiveHandleStarCover :
    OAI.AlgebraicTopology.VanKampen.StarCover (Fin g) Bool S.positive := by
  let := contractible_disk
  let : ContractibleSpace S.positiveClosedHandles.core := S.contractible_positiveCore
  exact S.positiveClosedHandles.starCover S.positiveCorePoint ⟨0, mem_closedBall_self zero_le_one⟩

/-- The based dual class to disk `i`: travel from the central region through
the lower overlap of handle `i` and return through its upper overlap.
The central paths avoid every middle disk (X 1489–1496). -/
noncomputable def positiveDualLoop (i : Fin g) : PathGroup S.positive S.positivePoint :=
  S.positiveHandleStarCover.stableLetter i false

/-- Each positive dual class has central tails and one straight handle arc. -/
theorem positiveDualLoop_eq_crossing (i : Fin g) :
    let P := S.positiveHandleStarCover
    S.positiveDualLoop i = toLoop
      ((P.leftPath i false).map (into P.U) ▷
        (Path.Homotopic.Quotient.mk (S.positiveClosedHandles.crossingPath
          ⟨0, mem_closedBall_self zero_le_one⟩ i)).map (into (P.V i)) ▷
        ((P.leftPath i true).map (into P.U)).symm) := by
  let := contractible_disk
  let : ContractibleSpace S.positiveClosedHandles.core := S.contractible_positiveCore
  exact S.positiveClosedHandles.stableLetter_eq_crossing S.positiveCorePoint
    ⟨0, mem_closedBall_self zero_le_one⟩ i

/-- The straight arc of dual generator `i` crosses original disk `j` only
when `i=j`, at transverse coordinate zero and the unique time `1/2`. -/
theorem positiveCrossing_middle_iff (q : closedBall (0 : ℂ) 1) (i j : Fin g) (t : I) :
    ((S.positiveClosedHandles.crossingPath ⟨0, mem_closedBall_self zero_le_one⟩ i t).val).val =
      S.positiveDisks.disk j (q.val, 0) ↔
        i = j ∧ (0 : ℂ) = q.val ∧ t = (⟨1 / 2, by norm_num⟩ : I) := by
  rw [← S.positiveDisks.closedHandle_middle_val j q, Subtype.val_inj]
  exact (S.positiveClosedHandles.crossingPath_middle_iff
    ⟨0, mem_closedBall_self zero_le_one⟩ q i j t).trans
      (and_congr_right fun _ => and_congr Subtype.ext_iff Iff.rfl)

/-- Every central tail avoids every original middle disk. -/
theorem positive_center_avoids_disk {x : S.positive}
    (hx : x ∈ S.positiveHandleStarCover.U) (i : Fin g) (q : closedBall (0 : ℂ) 1) :
    x.val ≠ S.positiveDisks.disk i (q.val, 0) := by
  intro he
  have hmid : x = S.positiveDisks.closedHandle i (q, ⟨1 / 2, by norm_num⟩) :=
    Subtype.ext (he.trans (S.positiveDisks.closedHandle_middle_val i q).symm)
  exact S.positiveClosedHandles.middle_not_mem_center q i (hmid ▸ hx)

/-- Van Kampen identifies the actual positive handlebody group with the free
group on its complete disk system, retaining its based dual classes
(X 1477–1480, 1489–1496). No Heegaard admission is used by this implication. -/
theorem exists_positiveFreeBasis_dual :
    ∃ e : FreeGroup (Fin g) ≃* PathGroup S.positive S.positivePoint,
      ∀ i, e (FreeGroup.of i) = S.positiveDualLoop i := by
  let := contractible_disk
  let : ContractibleSpace S.positiveClosedHandles.core := S.contractible_positiveCore
  exact S.positiveClosedHandles.exists_freeGroup_mulEquiv S.positiveCorePoint
    ⟨0, mem_closedBall_self zero_le_one⟩

/-- The positive handlebody of any given splitting has free fundamental
group of rank its genus (X 1477–1480, 1489–1496). -/
theorem exists_positiveFreeBasis :
    Nonempty (FreeGroup (Fin g) ≃* PathGroup S.positive S.positivePoint) := by
  exact ⟨S.exists_positiveFreeBasis_dual.choose⟩

end BarHeegaardSplitting

end ExoticS4.KnotBar
