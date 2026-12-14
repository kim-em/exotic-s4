import ExoticS4.Paper.Manifold.PlanarHandlebodyWallComplement
import TauCeti.Topology.Path.Basic

/-! # Embedded connections between opposite planar faces

Explicit arcs at X 1489–1496 use the lower half of the planar region and
the retained outer wall. They lie in the original contractible solid core.
These topological arcs do not yet give smooth bands or edge cuffs.
-/

open TauCeti Set Topology Function
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.PlanarHandlebody

/-- The leftmost point of an inner wall lies in the planar core
(X 1489–1496). -/
def leftPlanarCorePoint {g : ℕ} (i : Fin g) : PlanarCore g :=
  ⟨⟨wallPoint (some i) (-1), (planar_nonneg g _).mp (wallPoint_zero _ _).ge⟩,
    fun _ => Or.inr (by simp [wallPoint, wallCenter, wallRadius, holeCenter])⟩

/-- Descend vertically from a hole to the lower outer semicircle,
within the original planar core (X 1489–1496). -/
def lowerVerticalArc {g : ℕ} (i : Fin g) :
    Path (leftPlanarCorePoint i)
      (coreSection g (coreProjection g (leftPlanarCorePoint i))) where
  toFun t := coreVerticalDeformation g (t, leftPlanarCorePoint i)
  continuous_toFun := (coreVerticalDeformation g).continuous.comp
    (continuous_id.prodMk continuous_const)
  source' := (coreVerticalDeformation g).map_zero_left _
  target' := (coreVerticalDeformation g).map_one_left _

private theorem left_abscissa_bounds {g : ℕ} (i : Fin g) :
    -outerRadius g < (leftPlanarCorePoint i).val.val.re ∧
      (leftPlanarCorePoint i).val.val.re < outerRadius g := by
  simp only [leftPlanarCorePoint, wallPoint, wallCenter, wallRadius, one_smul,
    Circle.coe_neg, Circle.coe_one, Complex.add_re, Complex.neg_re, Complex.one_re,
    holeCenter, Complex.ofReal_re]
  constructor <;> linarith
    [show 0 < 3 * (i.val : ℝ) + 3 from cutAbscissa_pos i,
      show 3 * (i.val : ℝ) + 3 + 3 ≤ outerRadius g from cutAbscissa_bound i]

private theorem lower_outer_im_neg {g : ℕ} (i : Fin g) :
    (coreBottom g (coreProjection g (leftPlanarCorePoint i))).im < 0 := by
  change -Real.sqrt (outerRadius g ^ 2 -
    (leftPlanarCorePoint i).val.val.re ^ 2) < 0
  rw [neg_lt_zero, Real.sqrt_pos]
  nlinarith [(left_abscissa_bounds i).1, (left_abscissa_bounds i).2,
    mul_pos (sub_pos.mpr (left_abscissa_bounds i).2)
      (show 0 < outerRadius g + (leftPlanarCorePoint i).val.val.re from by
        linarith [(left_abscissa_bounds i).1])]

/-- Each vertical arc is embedded, with both endpoints retained
(X 1489–1496). -/
theorem lowerVerticalArc_injective {g : ℕ} (i : Fin g) :
    Injective (lowerVerticalArc i) := by
  intro s t h
  have hi := congrArg (fun z : PlanarCore g => z.val.val.im) h
  change ((1 - (s : ℝ)) • (leftPlanarCorePoint i).val.val +
      (s : ℝ) • coreBottom g (coreProjection g (leftPlanarCorePoint i))).im =
    ((1 - (t : ℝ)) • (leftPlanarCorePoint i).val.val +
      (t : ℝ) • coreBottom g (coreProjection g (leftPlanarCorePoint i))).im at hi
  simp only [Complex.add_im, Complex.smul_im, smul_eq_mul] at hi
  have hzero : (leftPlanarCorePoint i).val.val.im = 0 := by
    simp [leftPlanarCorePoint, wallPoint, wallCenter, wallRadius, holeCenter]
  exact Subtype.ext (mul_right_cancel₀ (lower_outer_im_neg i).ne
    (by simpa only [hzero, mul_zero, zero_add] using hi))

/-- Straight interpolation of the two abscissae on the lower outer
semicircle (X 1489–1496). -/
def outerAbscissaArc {g : ℕ} (i j : Fin g) :
    Path (coreProjection g (leftPlanarCorePoint i))
      (coreProjection g (leftPlanarCorePoint j)) where
  toFun t := ⟨AffineMap.lineMap
    (coreProjection g (leftPlanarCorePoint i) : ℝ)
    (coreProjection g (leftPlanarCorePoint j) : ℝ) (t : ℝ),
      (convex_Icc (-outerRadius g) (outerRadius g)).lineMap_mem
        (coreProjection g (leftPlanarCorePoint i)).property
        (coreProjection g (leftPlanarCorePoint j)).property t.property⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

private def upperCoreMap (g : ℕ) : C(PlanarCore g, SharpBoundary g) :=
  (sharpUpperFace g).comp ⟨Subtype.val, continuous_subtypeVal⟩

private def lowerCoreMap (g : ℕ) : C(PlanarCore g, SharpBoundary g) :=
  (sharpLowerFace g).comp ⟨Subtype.val, continuous_subtypeVal⟩

/-- The first part of the connection follows the upper planar face
(X 1489–1496). -/
def sharpUpperConnection {g : ℕ} (i : Fin g) :=
  (lowerVerticalArc i).map (upperCoreMap g).continuous

/-- The last part follows the lower planar face in reverse
(X 1489–1496). -/
def sharpLowerConnection {g : ℕ} (i : Fin g) :=
  ((lowerVerticalArc i).map (lowerCoreMap g).continuous).symm

/-- The middle part crosses the outer wall with strictly decreasing
height, allowing the two planar arcs to have different abscissae
(X 1489–1496). -/
def sharpOuterConnection {g : ℕ} (i j : Fin g) :
    Path (upperCoreMap g (coreSection g (coreProjection g (leftPlanarCorePoint i))))
      (lowerCoreMap g (coreSection g (coreProjection g (leftPlanarCorePoint j)))) where
  toFun t := ⟨((coreSection g (outerAbscissaArc i j t)).val, unitInterval.symm t),
    Or.inr ((planar_zero_iff g _).mpr (Or.inl (coreBottom_norm g _)))⟩
  continuous_toFun := by fun_prop
  source' := by simp [upperCoreMap, sharpUpperFace]
  target' := by simp [lowerCoreMap, sharpLowerFace]

private theorem sharpUpperConnection_injective {g : ℕ} (i : Fin g) :
    Injective (sharpUpperConnection i) :=
  fun _ _ h => lowerVerticalArc_injective i
    (Subtype.ext (congrArg (fun q : SharpBoundary g => q.val.1) h))

private theorem sharpLowerConnection_injective {g : ℕ} (i : Fin g) :
    Injective (sharpLowerConnection i) :=
  Path.injective_symm_iff.mpr (fun _ _ h => lowerVerticalArc_injective i
    (Subtype.ext (congrArg (fun q : SharpBoundary g => q.val.1) h)))

private theorem sharpOuterConnection_injective {g : ℕ} (i j : Fin g) :
    Injective (sharpOuterConnection i j) :=
  fun _ _ h => unitInterval.symm_bijective.injective
    (congrArg (fun q : SharpBoundary g => q.val.2) h)

private theorem sharpUpperOuter_inter {g : ℕ} (i j : Fin g) :
    range (sharpUpperConnection i) ∩ range (sharpOuterConnection i j) =
      {upperCoreMap g (coreSection g (coreProjection g (leftPlanarCorePoint i)))} := by
  apply Subset.antisymm
  · rintro q ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    have ht0 : t = 0 := unitInterval.symm_eq_one.mp
      (congrArg (fun q : SharpBoundary g => q.val.2) (ht.trans hs.symm))
    simpa only [ht0, Path.source, mem_singleton_iff] using ht.symm
  · exact singleton_subset_iff.mpr
      ⟨⟨1, (sharpUpperConnection i).target⟩, ⟨0, (sharpOuterConnection i j).source⟩⟩

private theorem sharpOuterLower_inter {g : ℕ} (i j : Fin g) :
    range (sharpOuterConnection i j) ∩ range (sharpLowerConnection j) =
      {lowerCoreMap g (coreSection g (coreProjection g (leftPlanarCorePoint j)))} := by
  apply Subset.antisymm
  · rintro q ⟨⟨t, ht⟩, ⟨s, hs⟩⟩
    have ht1 : t = 1 := unitInterval.symm_eq_zero.mp
      (congrArg (fun q : SharpBoundary g => q.val.2) (ht.trans hs.symm))
    simpa only [ht1, Path.target, mem_singleton_iff] using ht.symm
  · exact singleton_subset_iff.mpr
      ⟨⟨1, (sharpOuterConnection i j).target⟩, ⟨0, (sharpLowerConnection j).source⟩⟩

private theorem sharpUpperLower_disjoint {g : ℕ} (i j : Fin g) :
    Disjoint (range (sharpUpperConnection i)) (range (sharpLowerConnection j)) :=
  disjoint_left.mpr (fun _ ⟨_, hs⟩ ⟨_, ht⟩ =>
    zero_ne_one (congrArg (fun q : SharpBoundary g => (q.val.2 : ℝ))
      (ht.trans hs.symm)))

/-- An explicit topological arc between opposite faces over two holes,
using the retained outer wall (X 1489–1496). -/
def sharpOppositeArc {g : ℕ} (i j : Fin g) :=
  ((sharpUpperConnection i).trans (sharpOuterConnection i j)).trans
    (sharpLowerConnection j)

/-- No point of the full three-piece connection is repeated
(X 1489–1496). No inequality between the hole labels is needed. -/
theorem sharpOppositeArc_injective {g : ℕ} (i j : Fin g) :
    Injective (sharpOppositeArc i j) :=
  Path.injective_trans_trans (sharpUpperConnection_injective i)
    (sharpOuterConnection_injective i j) (sharpLowerConnection_injective j)
    (sharpUpperOuter_inter i j) (sharpOuterLower_inter i j)
    (sharpUpperLower_disjoint i j)

/-- The entire connection remains over the original planar core
(X 1489–1496). -/
theorem sharpOppositeArc_mem_planarCore {g : ℕ} (i j : Fin g) (t : I) :
    (sharpOppositeArc i j t).val.1 ∈ PlanarCore g := by
  have h : sharpOppositeArc i j t ∈ range (sharpOppositeArc i j) := ⟨t, rfl⟩
  rw [sharpOppositeArc, Path.trans_range, Path.trans_range] at h
  rcases h with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
  · exact hs ▸ (lowerVerticalArc i s).property
  · exact hs ▸ (coreSection g (outerAbscissaArc i j s)).property
  · exact hs ▸ (lowerVerticalArc j (unitInterval.symm s)).property

/-- The sharp arc, transported by the explicit product homeomorphism
into the actual intrinsic boundary (X 1489–1496). -/
def oppositeArc {g : ℕ} (i j : Fin g) :=
  (sharpOppositeArc i j).map (sharpBoundaryHomeomorph g).continuous

/-- The transported arc is a closed embedding in the actual boundary
(X 1489–1496). -/
theorem oppositeArc_isClosedEmbedding {g : ℕ} (i j : Fin g) :
    IsClosedEmbedding (oppositeArc i j) :=
  (oppositeArc i j).continuous.isClosedEmbedding
    ((sharpBoundaryHomeomorph g).injective.comp (sharpOppositeArc_injective i j))

/-- Every point of the actual arc is in the original compact solid core
(X 1489–1496). -/
theorem oppositeArc_mem_solidCore {g : ℕ} (i j : Fin g) (t : I) :
    (oppositeArc i j t).val ∈ SolidCore g := by
  change ((productHomeomorph g).symm
    (productHomeomorph g (sharpOppositeArc i j t).val)).1 ∈ PlanarCore g
  simpa only [Homeomorph.symm_apply_apply] using sharpOppositeArc_mem_planarCore i j t

private theorem sharpUpperConnection_mem_complement {g : ℕ} (i : Fin g) (t : I) :
    sharpBoundaryHomeomorph g (sharpUpperConnection i t) ∈ innerWallComplement g := by
  rw [innerWallComplement_eq]
  refine Or.inl (Or.inl ?_)
  change 0 < (2 * (1 : ℝ) - 1) * height g (lowerVerticalArc i t).val
  simpa using zero_lt_one.trans_le (one_le_height g (lowerVerticalArc i t).val)

private theorem sharpLowerConnection_mem_complement {g : ℕ} (i : Fin g) (t : I) :
    sharpBoundaryHomeomorph g (sharpLowerConnection i t) ∈ innerWallComplement g := by
  rw [innerWallComplement_eq]
  refine Or.inr ?_
  change (2 * (0 : ℝ) - 1) * height g (lowerVerticalArc i (unitInterval.symm t)).val < 0
  simpa using zero_lt_one.trans_le
    (one_le_height g (lowerVerticalArc i (unitInterval.symm t)).val)

private theorem sharpOuterConnection_mem_complement {g : ℕ} (i j : Fin g) (t : I) :
    sharpBoundaryHomeomorph g (sharpOuterConnection i j t) ∈ innerWallComplement g := by
  simp only [innerWallComplement, mem_compl_iff, mem_iUnion]
  rintro ⟨k, u, hu⟩
  exact (holeCircle_inside k _ (wallPoint_norm (some k) u)).ne
    ((congrArg (fun q : Boundary g => ‖q.val.val.1‖) hu).trans (coreBottom_norm g _))

/-- The embedded arc avoids every removed inner core at every parameter
(X 1489–1496). -/
theorem oppositeArc_mem_innerWallComplement {g : ℕ} (i j : Fin g) (t : I) :
    oppositeArc i j t ∈ innerWallComplement g := by
  have h : sharpOppositeArc i j t ∈ range (sharpOppositeArc i j) := ⟨t, rfl⟩
  rw [sharpOppositeArc, Path.trans_range, Path.trans_range] at h
  rcases h with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
  · exact (congrArg (sharpBoundaryHomeomorph g) hs) ▸
      sharpUpperConnection_mem_complement i s
  · exact (congrArg (sharpBoundaryHomeomorph g) hs) ▸
      sharpOuterConnection_mem_complement i j s
  · exact (congrArg (sharpBoundaryHomeomorph g) hs) ▸
      sharpLowerConnection_mem_complement j s

/-- The upper endpoint has the original wall angle and height `1`
(X 1489–1496). -/
theorem oppositeArc_source {g : ℕ} (i j : Fin g) :
    oppositeArc i j 0 = closedWall (some i) (-1, ⟨1, by norm_num⟩) := by
  change sharpBoundaryHomeomorph g (sharpOppositeArc i j 0) = _
  rw [Path.source]
  apply Subtype.ext ∘ Subtype.ext
  change ((productHomeomorph g) ((leftPlanarCorePoint i).val, 1)).val =
    ((leftPlanarCorePoint i).val.val, 1)
  simpa only [Icc.coe_one, mul_one, show (2 : ℝ) - 1 = 1 from by norm_num] using
    productHomeomorph_wall g (leftPlanarCorePoint i).val
    1 (wallPoint_zero (some i) (-1))

/-- The lower endpoint has the original wall angle and height `-1`
(X 1489–1496). -/
theorem oppositeArc_target {g : ℕ} (i j : Fin g) :
    oppositeArc i j 1 = closedWall (some j) (-1, ⟨-1, by norm_num⟩) := by
  change sharpBoundaryHomeomorph g (sharpOppositeArc i j 1) = _
  rw [Path.target]
  apply Subtype.ext ∘ Subtype.ext
  change ((productHomeomorph g) ((leftPlanarCorePoint j).val, 0)).val =
    ((leftPlanarCorePoint j).val.val, -1)
  simpa using productHomeomorph_wall g (leftPlanarCorePoint j).val
    0 (wallPoint_zero (some j) (-1))

/-- Retain the full embedded connection as a path in the compact solid
core, with the same endpoints (X 1489–1496). -/
def oppositeCoreArc {g : ℕ} (i j : Fin g) :
    Path (⟨(oppositeArc i j 0).val, oppositeArc_mem_solidCore i j 0⟩ : SolidCore g)
      ⟨(oppositeArc i j 1).val, oppositeArc_mem_solidCore i j 1⟩ where
  toFun t := ⟨(oppositeArc i j t).val, oppositeArc_mem_solidCore i j t⟩
  continuous_toFun :=
    (continuous_subtypeVal.comp (oppositeArc i j).continuous).subtype_mk _
  source' := rfl
  target' := rfl

/-- The connection has the unique relative homotopy class in the original
compact core. In particular its inclusion into the solid introduces no
additional winding through a handle (X 1493–1496). -/
theorem oppositeCoreArc_homotopic {g : ℕ} (i j : Fin g)
    (p : Path
      (⟨(oppositeArc i j 0).val, oppositeArc_mem_solidCore i j 0⟩ : SolidCore g)
      ⟨(oppositeArc i j 1).val, oppositeArc_mem_solidCore i j 1⟩) :
    (oppositeCoreArc i j).Homotopic p := by
  let : ContractibleSpace (SolidCore g) := contractible_solidCore g
  exact SimplyConnectedSpace.paths_homotopic _ _

end ExoticS4.KnotBar.PlanarHandlebody
