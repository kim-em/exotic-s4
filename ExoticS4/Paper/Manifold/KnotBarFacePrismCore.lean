import ExoticS4.Paper.Manifold.KnotBarFacePrisms
import ExoticS4.Lib.HomotopySphere.VanKampen.SuspensionFamilies
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Order.ProjIcc

/-!
# The two-cap face-zero core of the C7 exterior

For X 1489–1496, the core consists of the two actual polar caps and the
actual closed prism through face zero. An explicit interval deformation
collapses the caps to the suspension poles. The remaining suspended closed
disk is contractible. This proves contractibility, without claiming a smooth
ball parametrization or smooth rounding.
-/

open TauCeti Set Topology
open scoped unitInterval ContinuousMap
open ExoticS4.SuspensionComplement

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- The closed transverse two-disk used by each face prism (X 1489–1496). -/
abbrev FacePrismDisk := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The full suspension of one closed face disk, in the actual ambient
three-sphere (X 1489–1496). -/
def suspendedFaceDiskMap {n : ℕ} (v : Vertex n) :
    C(UnreducedSuspension FacePrismDisk, C7AmbientSphere) :=
  UnreducedSuspension.lift
    ⟨fun p => sphereBand (closedFaceDiskParam v p.1, p.2),
      continuous_sphereBand.comp
        (((isClosedEmbedding_closedFaceDiskParam v).continuous.comp continuous_fst).prodMk
          continuous_snd)⟩
    (fun _ _ => congrArg (euclideanSphereUnreducedSuspensionHomeomorph 2)
      (UnreducedSuspension.mk_zero_eq _ _))
    (fun _ _ => congrArg (euclideanSphereUnreducedSuspensionHomeomorph 2)
      (UnreducedSuspension.mk_one_eq _ _))

/-- The suspended disk retains its original point formula (X 1489–1496). -/
theorem suspendedFaceDiskMap_mk {n : ℕ} (v : Vertex n) (z : FacePrismDisk) (t : I) :
    suspendedFaceDiskMap v (UnreducedSuspension.mk _ (z, t)) =
      sphereBand (closedFaceDiskParam v z, t) := rfl

/-- Suspending the closed disk gives an embedded compact subspace of the
specified ambient sphere (X 1489–1496). -/
theorem suspendedFaceDiskMap_injective {n : ℕ} (v : Vertex n) :
    Function.Injective (suspendedFaceDiskMap v) := by
  exact UnreducedSuspension.induction fun p => UnreducedSuspension.induction fun q h =>
    UnreducedSuspension.mk_eq_mk_iff.mpr
      ⟨((sphereBand_eq_iff _ _).mp h).1, fun hz ho =>
        (isClosedEmbedding_closedFaceDiskParam v).injective
          (((sphereBand_eq_iff _ _).mp h).2 hz ho)⟩

/-- The entire suspended face disk is contractible in its actual subspace
of the ambient sphere (X 1489–1496). -/
theorem contractible_suspendedFaceDisk {n : ℕ} (v : Vertex n) :
    ContractibleSpace (range (suspendedFaceDiskMap v)) := by
  let : ContractibleSpace FacePrismDisk := (convex_closedBall _ _).contractibleSpace
    ⟨0, by simp⟩
  let : ContractibleSpace (UnreducedSuspension FacePrismDisk) := contractible_unreducedSuspension
  exact ((suspendedFaceDiskMap v).continuous.isClosedEmbedding
    (suspendedFaceDiskMap_injective v)).isEmbedding.toHomeomorph.symm.contractibleSpace

/-- The two closed polar caps joined through one complete face prism
(X 1489–1496). Face zero will be used as the reference. -/
def facePrismCore {n : ℕ} (v : Vertex n) : Set C7AmbientSphere :=
  facePrismNorthCap ∪ facePrismSouthCap ∪ facePrism v

/-- The reference core is compact (X 1489–1496). -/
theorem isCompact_facePrismCore {n : ℕ} (v : Vertex n) : IsCompact (facePrismCore v) :=
  (isCompact_facePrismNorthCap.union isCompact_facePrismSouthCap).union (isCompact_facePrism v)

/-- Exact suspension coordinates of the core (X 1489–1496). -/
theorem sphereBand_mem_facePrismCore_iff {n : ℕ} (v : Vertex n) (x : C7Sphere) (t : I) :
    sphereBand (x, t) ∈ facePrismCore v ↔
      t.val ≤ 1 / 4 ∨ 3 / 4 ≤ t.val ∨ x ∈ sphereClosedFaceDisk v := by
  constructor
  · rintro ((hn | hs) | ⟨p, hp⟩)
    · exact Or.inl (by linarith [sphereBand_last (x, t),
        show (1 / 2 : ℝ) ≤ (sphereBand (x, t)).val (Fin.last 3) from hn])
    · exact Or.inr (Or.inl (by linarith [sphereBand_last (x, t),
        show (sphereBand (x, t)).val (Fin.last 3) ≤ -(1 / 2 : ℝ) from hs]))
    · exact Or.inr (Or.inr (Eq.mp (congrArg (fun y : C7Sphere => y ∈ sphereClosedFaceDisk v)
        (((sphereBand_eq_iff _ _).mp hp).2
          (facePrismTime_ne_zero p.2) (facePrismTime_ne_one p.2)))
            (closedFaceDiskHomeomorph v p.1).property))
  · rintro (hn | hs | hx)
    · exact Or.inl (Or.inl (show (1 / 2 : ℝ) ≤ (sphereBand (x, t)).val (Fin.last 3) from
        by linarith [sphereBand_last (x, t)]))
    · exact Or.inl (Or.inr (show (sphereBand (x, t)).val (Fin.last 3) ≤ -(1 / 2 : ℝ) from
        by linarith [sphereBand_last (x, t)]))
    · by_cases hn : t.val ≤ (1 / 4 : ℝ)
      · exact Or.inl (Or.inl (show (1 / 2 : ℝ) ≤ (sphereBand (x, t)).val (Fin.last 3) from
          by linarith [sphereBand_last (x, t)]))
      · by_cases hs : (3 / 4 : ℝ) ≤ t.val
        · exact Or.inl (Or.inr (show (sphereBand (x, t)).val (Fin.last 3) ≤ -(1 / 2 : ℝ) from
            by linarith [sphereBand_last (x, t)]))
        · let s : I := ⟨2 * t.val - 1 / 2, ⟨by linarith, by linarith⟩⟩
          exact Or.inr ⟨((closedFaceDiskHomeomorph v).symm ⟨x, hx⟩, s),
            congrArg sphereBand (Prod.ext
              (congrArg (fun y : sphereClosedFaceDisk v => y.val)
                ((closedFaceDiskHomeomorph v).apply_symm_apply ⟨x, hx⟩))
              (Subtype.ext (show (1 + 2 * (2 * t.val - 1 / 2)) / 4 = t.val from by ring)))⟩

/-- Collapse the two cap intervals to their respective poles (X 1489–1496). -/
def collapseCapTime : C(I, I) :=
  ⟨fun t => projIcc 0 1 zero_le_one (2 * t.val - 1 / 2),
    continuous_projIcc.comp (by fun_prop)⟩

/-- The northern cap collapses to parameter zero (X 1489–1496). -/
theorem collapseCapTime_lower {t : I} (ht : t.val ≤ 1 / 4) : collapseCapTime t = 0 := by
  exact projIcc_of_le_left zero_le_one (by linarith)

/-- The southern cap collapses to parameter one (X 1489–1496). -/
theorem collapseCapTime_upper {t : I} (ht : 3 / 4 ≤ t.val) : collapseCapTime t = 1 := by
  exact projIcc_of_right_le zero_le_one (by linarith)

/-- Straight interpolation from time to its cap collapse (X 1489–1496). -/
def capTimeDeformation : C(I × I, I) :=
  ⟨fun p => Icc.convexComb p.2 (collapseCapTime p.2) p.1,
    Icc.continuous_convexComb_prod.comp
      (continuous_snd.prodMk ((collapseCapTime.continuous.comp continuous_snd).prodMk
        continuous_fst))⟩

/-- The cap deformation fixes the northern pole (X 1489–1496). -/
theorem capTimeDeformation_zero (s : I) : capTimeDeformation (s, 0) = 0 := by
  simpa only [capTimeDeformation, ContinuousMap.coe_mk,
    collapseCapTime_lower (t := 0) (by norm_num)] using Icc.convexComb_eq (0 : I) s

/-- The cap deformation fixes the southern pole (X 1489–1496). -/
theorem capTimeDeformation_one (s : I) : capTimeDeformation (s, 1) = 1 := by
  simpa only [capTimeDeformation, ContinuousMap.coe_mk,
    collapseCapTime_upper (t := 1) (by norm_num)] using Icc.convexComb_eq (1 : I) s

/-- The deformation begins at the original time (X 1489–1496). -/
theorem capTimeDeformation_start (t : I) : capTimeDeformation (0, t) = t :=
  Icc.convexComb_zero _ _

/-- The deformation ends at the cap collapse (X 1489–1496). -/
theorem capTimeDeformation_end (t : I) : capTimeDeformation (1, t) = collapseCapTime t :=
  Icc.convexComb_one _ _

/-- The deformation stays within the northern cap (X 1489–1496). -/
theorem capTimeDeformation_lower (s : I) {t : I} (ht : t.val ≤ 1 / 4) :
    (capTimeDeformation (s, t)).val ≤ 1 / 4 := by
  simp only [capTimeDeformation, ContinuousMap.coe_mk, Icc.coe_convexComb,
    collapseCapTime_lower ht, show ((0 : I) : ℝ) = 0 from rfl, mul_zero, add_zero]
  nlinarith [s.property.1, t.property.1]

/-- The deformation stays within the southern cap (X 1489–1496). -/
theorem capTimeDeformation_upper (s : I) {t : I} (ht : 3 / 4 ≤ t.val) :
    3 / 4 ≤ (capTimeDeformation (s, t)).val := by
  simp only [capTimeDeformation, ContinuousMap.coe_mk, Icc.coe_convexComb,
    collapseCapTime_upper ht, show ((1 : I) : ℝ) = 1 from rfl, mul_one]
  nlinarith [s.property.1, t.property.2]

/-- The cap collapse as an actual continuous deformation of the ambient
three-sphere (X 1489–1496). -/
def ambientCapDeformation : C(I × C7AmbientSphere, C7AmbientSphere) :=
  ⟨fun p => euclideanSphereUnreducedSuspensionHomeomorph 2
    (suspensionTimeFamily capTimeDeformation capTimeDeformation_zero capTimeDeformation_one
      (p.1, (euclideanSphereUnreducedSuspensionHomeomorph 2).symm p.2)), by fun_prop⟩

/-- Exact ambient formula, including the poles (X 1489–1496). -/
theorem ambientCapDeformation_band (s t : I) (x : C7Sphere) :
    ambientCapDeformation (s, sphereBand (x, t)) =
      sphereBand (x, capTimeDeformation (s, t)) := by
  simp only [ambientCapDeformation, ContinuousMap.coe_mk, sphereBand,
    Homeomorph.symm_apply_apply, suspensionTimeFamily_mk]

/-- Every point of the actual sphere has suspension coordinates
(X 1489–1496). -/
theorem sphereBand_surjective : Function.Surjective sphereBand :=
  (euclideanSphereUnreducedSuspensionHomeomorph 2).surjective.comp
    UnreducedSuspension.mk_surjective

/-- The cap deformation preserves each actual two-cap core (X 1489–1496). -/
theorem ambientCapDeformation_mem_core {n : ℕ} (v : Vertex n) (s : I)
    {x : C7AmbientSphere} (hx : x ∈ facePrismCore v) :
    ambientCapDeformation (s, x) ∈ facePrismCore v := by
  obtain ⟨⟨y, t⟩, rfl⟩ := sphereBand_surjective x
  exact (ambientCapDeformation_band s t y).symm ▸
    (sphereBand_mem_facePrismCore_iff v y _).mpr
      (((sphereBand_mem_facePrismCore_iff v y t).mp hx).elim
        (fun hn => Or.inl (capTimeDeformation_lower s hn))
        (fun h => h.elim (fun hs => Or.inr (Or.inl (capTimeDeformation_upper s hs)))
          (fun hd => Or.inr (Or.inr hd))))

/-- The deformation begins with the actual identity point map
(X 1489–1496). -/
theorem ambientCapDeformation_start (x : C7AmbientSphere) :
    ambientCapDeformation (0, x) = x := by
  obtain ⟨⟨y, t⟩, rfl⟩ := sphereBand_surjective x
  exact (ambientCapDeformation_band 0 t y).trans
    (congrArg (fun u => sphereBand (y, u)) (capTimeDeformation_start t))

/-- The endpoint of the core deformation lies in the full suspended face
disk (X 1489–1496). -/
theorem ambientCapDeformation_end_mem {n : ℕ} (v : Vertex n)
    {x : C7AmbientSphere} (hx : x ∈ facePrismCore v) :
    ambientCapDeformation (1, x) ∈ range (suspendedFaceDiskMap v) := by
  obtain ⟨⟨y, t⟩, rfl⟩ := sphereBand_surjective x
  rcases (sphereBand_mem_facePrismCore_iff v y t).mp hx with hn | hs | hd
  · refine ⟨UnreducedSuspension.mk _ (⟨0, by simp⟩, 0), ?_⟩
    rw [ambientCapDeformation_band, capTimeDeformation_end, collapseCapTime_lower hn]
    exact congrArg (euclideanSphereUnreducedSuspensionHomeomorph 2)
      (UnreducedSuspension.mk_zero_eq _ _)
  · refine ⟨UnreducedSuspension.mk _ (⟨0, by simp⟩, 1), ?_⟩
    rw [ambientCapDeformation_band, capTimeDeformation_end, collapseCapTime_upper hs]
    exact congrArg (euclideanSphereUnreducedSuspensionHomeomorph 2)
      (UnreducedSuspension.mk_one_eq _ _)
  · exact ⟨UnreducedSuspension.mk _ ((closedFaceDiskHomeomorph v).symm ⟨y, hd⟩,
        capTimeDeformation (1, t)),
      (congrArg (fun z => sphereBand (z, capTimeDeformation (1, t)))
        (congrArg (fun z : sphereClosedFaceDisk v => z.val)
          ((closedFaceDiskHomeomorph v).apply_symm_apply ⟨y, hd⟩))).trans
            (ambientCapDeformation_band 1 t y).symm⟩

/-- The whole suspended disk is contained in its two-cap core
(X 1489–1496). -/
theorem suspendedFaceDisk_subset_core {n : ℕ} (v : Vertex n) :
    range (suspendedFaceDiskMap v) ⊆ facePrismCore v := by
  exact fun _ ⟨a, ha⟩ => ha ▸ (UnreducedSuspension.induction
    (fun p => (sphereBand_mem_facePrismCore_iff v _ _).mpr
      (Or.inr (Or.inr (closedFaceDiskHomeomorph v p.1).property))) a)

/-- Restrict the explicit ambient deformation to the actual core
(X 1489–1496). -/
def coreCapDeformation {n : ℕ} (v : Vertex n) : C(I × facePrismCore v, facePrismCore v) :=
  ⟨fun p => ⟨ambientCapDeformation (p.1, p.2.val),
      ambientCapDeformation_mem_core v p.1 p.2.property⟩,
    (ambientCapDeformation.continuous.comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _⟩

/-- The endpoint deformation, with codomain the contractible suspended
disk (X 1489–1496). -/
def coreCapEndMap {n : ℕ} (v : Vertex n) :
    C(facePrismCore v, range (suspendedFaceDiskMap v)) :=
  ⟨fun x => ⟨ambientCapDeformation (1, x.val), ambientCapDeformation_end_mem v x.property⟩,
    (ambientCapDeformation.continuous.comp
      (continuous_const.prodMk continuous_subtypeVal)).subtype_mk _⟩

/-- The core identity deforms to a map factoring through the suspended
disk (X 1489–1496). -/
def coreCapHomotopy {n : ℕ} (v : Vertex n) :
    (ContinuousMap.id (facePrismCore v)).Homotopy
      ((ContinuousMap.inclusion (suspendedFaceDisk_subset_core v)).comp (coreCapEndMap v)) where
  toContinuousMap := coreCapDeformation v
  map_zero_left x := Subtype.ext (ambientCapDeformation_start x.val)
  map_one_left _ := rfl

/-- The two actual closed caps joined through face zero, or through any
single specified face, form a contractible core (X 1489–1496). -/
theorem contractible_facePrismCore {n : ℕ} (v : Vertex n) :
    ContractibleSpace (facePrismCore v) := by
  let : ContractibleSpace (range (suspendedFaceDiskMap v)) := contractible_suspendedFaceDisk v
  obtain ⟨p, hp⟩ := ((id_nullhomotopic (range (suspendedFaceDiskMap v))).comp_left
    (coreCapEndMap v)).comp_right (ContinuousMap.inclusion (suspendedFaceDisk_subset_core v))
  exact (contractible_iff_id_nullhomotopic _).mpr
    ⟨p, (show (ContinuousMap.id (facePrismCore v)).Homotopic _ from
      ⟨coreCapHomotopy v⟩).trans hp⟩

end ExoticS4.KnotBar.Pants
