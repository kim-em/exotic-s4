import ExoticS4.Paper.Manifold.PlanarHandlebodyUpperCuffWords
import ExoticS4.Paper.Manifold.PlanarHandlebodyCapArcs

/-! # Comparing the two central basings of the planar walls

For the proposed implementation of X 1493–1496, the upper and lower
central regions give different basing paths. Real gaps between adjacent
holes compare them while retaining the complete intervening wall turns.
-/

open TauCeti Set Topology Function
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.KnotBar.PlanarHandlebody

local instance (g : ℕ) : ContractibleSpace (cutClosedHandles g).core :=
  contractible_solidCore g

local instance (g : ℕ) : ContractibleSpace (cutHandleStarCover g).U :=
  (cutClosedHandles g).contractible_center

local instance (g : ℕ) : ContractibleSpace (upperCentralRegion g) :=
  contractible_upperCentralRegion g

/-- The real gap between adjacent holes at height zero in the actual
solid (X 1493–1496). -/
def middleGapPath {g : ℕ} (i : Fin (g - 1)) :
    Path (wallCoreCircle (some (gapHole i false)) 1).val
      (wallCoreCircle (some (gapHole i true)) (-1)).val :=
  ((gapPath i).map ((productHomeomorph g).continuous.comp
    (continuous_id.prodMk (continuous_const (y := (⟨1 / 2, by norm_num⟩ : I)))))).cast
      (by
        apply Subtype.ext
        exact Prod.ext (gapPoint_end i false).symm
          (by norm_num [wallCoreCircle, closedWall, productHomeomorph_apply]))
      (by
        apply Subtype.ext
        exact Prod.ext (gapPoint_end i true).symm
          (by norm_num [wallCoreCircle, closedWall, productHomeomorph_apply]))

/-- The whole real gap lies in the original central region
(X 1493–1496). -/
theorem middleGapPath_mem_center {g : ℕ} (i : Fin (g - 1)) (t : I) :
    middleGapPath i t ∈ (cutHandleStarCover g).U :=
  (cutClosedHandles g).core_subset_center
    (solid_mem_core_of_im_nonpos _ (by rfl))

/-- The same whole real gap lies in the reflected central region
(X 1493–1496). -/
theorem middleGapPath_mem_upperCentral {g : ℕ} (i : Fin (g - 1)) (t : I) :
    middleGapPath i t ∈ upperCentralRegion g :=
  solid_mem_upperCentral_of_im_nonneg _ (by rfl)

/-- The whole upper semicircle lies in the reflected central region
(X 1493–1496). -/
theorem wallUpperPath_mem_upperCentral {g : ℕ} (i : Fin g) (t : I) :
    (wallUpperPath i t).val ∈ upperCentralRegion g := by
  apply solid_mem_upperCentral_of_im_nonneg
  change 0 ≤ (wallPoint (some i) (wallUpperAngle t)).im
  simp [wallPoint, wallCenter, wallRadius, holeCenter, ← upperWallAngle_longitude,
    upperWallAngle, Circle.coe_upperSemicircle]

/-- Consecutive lower central tails differ by the whole lower wall
semicircle and the entire real gap (X 1493–1496). -/
theorem wallLeftTail_next {g : ℕ} (i : Fin (g - 1)) :
    Path.Homotopic.Quotient.mk (wallLeftTail (gapHole i true)) =
      Path.Homotopic.Quotient.mk (wallLeftTail (gapHole i false)) ▷
        (Path.Homotopic.Quotient.mk
          ((wallLowerPath (gapHole i false)).map continuous_subtypeVal)).symm ▷
        Path.Homotopic.Quotient.mk (middleGapPath i) := by
  apply RunsIn.eq (U := (cutHandleStarCover g).U)
  · exact RunsIn.mk (fun t => (wallCentralTail (gapHole i true) t).property)
  · exact (RunsIn.mk (fun t => (wallCentralTail (gapHole i false) t).property)).comp
      ((RunsIn.mk (wallLowerPath_mem_center (gapHole i false))).rev.comp
        (RunsIn.mk (middleGapPath_mem_center i)))

/-- Consecutive upper tails instead use the whole upper semicircle;
the real gap is retained unchanged (X 1493–1496). -/
theorem upperWallLeftTail_next {g : ℕ} (i : Fin (g - 1)) :
    Path.Homotopic.Quotient.mk (upperWallLeftTail (gapHole i true)) =
      Path.Homotopic.Quotient.mk (upperWallLeftTail (gapHole i false)) ▷
        Path.Homotopic.Quotient.mk
          ((wallUpperPath (gapHole i false)).map continuous_subtypeVal) ▷
        Path.Homotopic.Quotient.mk (middleGapPath i) := by
  apply RunsIn.eq (U := upperCentralRegion g)
  · exact RunsIn.mk (fun t => (upperWallCentralTail (gapHole i true) t).property)
  · exact (RunsIn.mk (fun t => (upperWallCentralTail (gapHole i false) t).property)).comp
      ((RunsIn.mk (wallUpperPath_mem_upperCentral (gapHole i false))).comp
        (RunsIn.mk (middleGapPath_mem_upperCentral i)))

/-- The actual path comparing upper and lower central basing at one
left wall point (X 1493–1496). -/
def pageBasingPath {g : ℕ} (i : Fin g) : Path (cutBasepoint g) (upperBasepoint g) :=
  (wallLeftTail i).trans (upperWallLeftTail i).symm

/-- Moving the basing comparison past one hole contributes its whole
positive disk-dual generator (X 1493–1496). -/
theorem pageBasingPath_next_class {g : ℕ} (i : Fin (g - 1)) :
    pathClass ((pageBasingPath (gapHole i false)).trans
      (pageBasingPath (gapHole i true)).symm) = cutDualLoop (gapHole i false) := by
  rw [← wallClockwiseLoop_class (gapHole i false)]
  apply toPathClass_injective
  simp only [pathClass, toPathClass_toLoop, pageBasingPath, wallClockwiseLoop,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    upperWallLeftTail_next, wallLeftTail_next, rev_trans,
    Path.Homotopic.Quotient.symm_symm, Path.Homotopic.Quotient.trans_assoc,
    left_cancelled, right_cancelled]

/-- Compare both actual solid basepoints through the left wall
point, retaining the chosen upper and lower tails (X 1493–1496). -/
def pageBasingComparison {g : ℕ} (i : Fin g) :
    Loops (Solid g) (upperBasepoint g) ≃* Loops (Solid g) (cutBasepoint g) :=
  changeBasepoint (Path.Homotopic.Quotient.mk (pageBasingPath i))

/-- At the wall used to compare basepoints, the whole upper class
has exactly its original disk-dual value (X 1493–1496). -/
theorem pageBasingComparison_self {g : ℕ} (i : Fin g) :
    pageBasingComparison i (upperWallClass i) = cutDualLoop i := by
  rw [← wallLeftCircle_based_class i]
  apply toPathClass_injective
  simp only [pageBasingComparison, toPathClass_changeBasepoint, pageBasingPath,
    upperWallClass, pathClass, toPathClass_toLoop, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, rev_trans, Path.Homotopic.Quotient.symm_symm,
    Path.Homotopic.Quotient.trans_assoc, left_cancelled]

/-- Adjacent choices of comparison path differ by conjugation by
the intervening original generator, rather than an omitted access
loop (X 1493–1496). -/
theorem pageBasingComparison_next_apply {g : ℕ} (i : Fin (g - 1))
    (z : Loops (Solid g) (upperBasepoint g)) :
    pageBasingComparison (gapHole i false) z =
      cutDualLoop (gapHole i false) * pageBasingComparison (gapHole i true) z *
        (cutDualLoop (gapHole i false))⁻¹ := by
  rw [← pageBasingPath_next_class i]
  apply toPathClass_injective
  simp only [pageBasingComparison, toPathClass_changeBasepoint, pathClass,
    toPathClass_toLoop, toPathClass_mul, toPathClass_inv,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    rev_trans, Path.Homotopic.Quotient.symm_symm,
    Path.Homotopic.Quotient.trans_assoc, left_cancelled]

/-- The next upper wall has a nontrivial conjugating generator in
the original basis when both pages use the same comparison path
(X 1493–1496). -/
theorem pageBasingComparison_next_wall {g : ℕ} (i : Fin (g - 1)) :
    pageBasingComparison (gapHole i false) (upperWallClass (gapHole i true)) =
      cutDualLoop (gapHole i false) * cutDualLoop (gapHole i true) *
        (cutDualLoop (gapHole i false))⁻¹ := by
  rw [pageBasingComparison_next_apply i, pageBasingComparison_self]

/-- Each original disk-dual generator is nontrivial, by the proved
free basis of the actual solid (X 1493–1496). -/
theorem cutDualLoop_ne_one {g : ℕ} (i : Fin g) : cutDualLoop i ≠ 1 := by
  obtain ⟨β, hβ⟩ := exists_cutFreeBasis_dual g
  exact fun h => FreeGroup.of_ne_one i (β.injective ((hβ i).trans (h.trans β.map_one.symm)))

/-- Consecutive page-basing comparisons have a nontrivial difference
in the actual solid group (X 1493–1496). -/
theorem pageBasingPath_next_ne_one {g : ℕ} (i : Fin (g - 1)) :
    pathClass ((pageBasingPath (gapHole i false)).trans
      (pageBasingPath (gapHole i true)).symm) ≠ 1 := by
  rw [pageBasingPath_next_class]
  exact cutDualLoop_ne_one _

/-- The comparison with a wall two positions to the right retains
both intervening generators (X 1493–1496). -/
theorem pageBasingComparison_two_steps {g : ℕ} (i j : Fin (g - 1))
    (h : gapHole i true = gapHole j false) :
    pageBasingComparison (gapHole i false) (upperWallClass (gapHole j true)) =
      cutDualLoop (gapHole i false) *
        (cutDualLoop (gapHole j false) * cutDualLoop (gapHole j true) *
          (cutDualLoop (gapHole j false))⁻¹) * (cutDualLoop (gapHole i false))⁻¹ := by
  rw [pageBasingComparison_next_apply i, h, pageBasingComparison_next_wall j]

private def upperSeedGap (n : ℕ) (k : Fin 2) : Fin (Pants.genus n - 1) :=
  ⟨2 + k.val, by simp only [Pants.genus]; omega⟩

private theorem upperSeedEdge_walls (n : ℕ) :
    Pants.edgePage (Sum.inl 16 : Pants.Edge n) = true ∧
      drawingLeftWall (Sum.inl 16 : Pants.Edge n) =
        some (gapHole (upperSeedGap n 0) false) ∧
      drawingRightHole (Sum.inl 16 : Pants.Edge n) = gapHole (upperSeedGap n 1) true := by
  norm_num [drawingLeftWall, drawingLeftRank, drawingLeftHole, drawingRightHole,
    drawingRightRank, Pants.edgePage, Pants.Seed.edgePage, Pants.hamiltonianRank,
    Pants.insertPositions, Pants.Seed.hamiltonianPosition, Pants.edge, Pants.Seed.edge,
    upperSeedGap, gapHole]

/-- The actual upper seed cuff has both intervening generator
conjugations when expressed in the original basis (X 1493–1496).
This is a calculation of the proposed helical implementation. -/
private theorem drawingUpperSeedCuff_original_class (n : ℕ) :
    pageBasingComparison (gapHole (upperSeedGap n 0) false)
      (pathClass (drawingUpperCuffCircleBasedLoop (Sum.inl 16 : Pants.Edge n)
        (upperSeedEdge_walls n).1)) =
      cutDualLoop (gapHole (upperSeedGap n 0) false) *
        (cutDualLoop (gapHole (upperSeedGap n 0) false) *
          (cutDualLoop (gapHole (upperSeedGap n 1) false) *
            cutDualLoop (gapHole (upperSeedGap n 1) true) *
              (cutDualLoop (gapHole (upperSeedGap n 1) false))⁻¹) *
          (cutDualLoop (gapHole (upperSeedGap n 0) false))⁻¹)⁻¹ := by
  rw [drawingUpperCuffCircleBasedLoop_eq,
    drawingUpperCuffBasedLoop_eq _ _ (upperSeedEdge_walls n).2.1,
    drawingUpperHelicalBasedLoop_class, (upperSeedEdge_walls n).2.2,
    map_mul, map_inv, pageBasingComparison_self,
    pageBasingComparison_two_steps _ _ (by rfl)]

private def upperSeedPermutationHom (g : ℕ) :
    Loops (Solid g) (cutBasepoint g) →* Equiv.Perm (Fin 3) :=
  (FreeGroup.lift (fun i : Fin g =>
    if i.val = 3 then Equiv.swap 1 2 else Equiv.swap 0 1)).comp
      (exists_cutFreeBasis_dual g).choose.symm.toMonoidHom

private theorem upperSeedPermutationHom_dual {g : ℕ} (i : Fin g) :
    upperSeedPermutationHom g (cutDualLoop i) =
      if i.val = 3 then Equiv.swap 1 2 else Equiv.swap 0 1 := by
  change FreeGroup.lift _ ((exists_cutFreeBasis_dual g).choose.symm (cutDualLoop i)) = _
  rw [← (exists_cutFreeBasis_dual g).choose_spec i, MulEquiv.symm_apply_apply,
    FreeGroup.lift_apply_of]

private theorem upperSeedCuff_permutation_ne_one (n : ℕ) :
    upperSeedPermutationHom (Pants.genus n)
      (pageBasingComparison (gapHole (upperSeedGap n 0) false)
        (pathClass (drawingUpperCuffCircleBasedLoop (Sum.inl 16 : Pants.Edge n)
          (upperSeedEdge_walls n).1))) ≠ 1 := by
  rw [drawingUpperSeedCuff_original_class]
  simp only [map_mul, map_inv, upperSeedPermutationHom_dual]
  norm_num [upperSeedGap, gapHole]
  decide

private theorem upperSeedCuff_prescribed_permutation (n : ℕ) :
    upperSeedPermutationHom (Pants.genus n)
      (Pants.hamiltonianFreeBasis n (Pants.cuffWord (Sum.inl 16 : Pants.Edge n))) = 1 := by
  have ho : upperSeedPermutationHom (Pants.genus n)
      (Pants.hamiltonianFreeBasis n (drawingOrderedCuffWord (Sum.inl 16 : Pants.Edge n))) = 1 := by
    simp [drawingOrderedCuffWord, (upperSeedEdge_walls n).2.1, (upperSeedEdge_walls n).2.2,
      drawingWallWord_some, upperSeedPermutationHom_dual, upperSeedGap, gapHole]
  rcases drawingOrderedCuffWord_eq_or_inv (Sum.inl 16 : Pants.Edge n) with hw | hw
  all_goals simpa only [hw, map_inv, inv_eq_one] using ho

/-- Comparing the actual upper and original solid basing paths
conjugates the class of the same whole circle (X 1493–1496). -/
theorem drawingUpperCuffCircle_isConj {n : ℕ} (e : Pants.Edge n)
    (hp : Pants.edgePage e = true) (i : Fin (Pants.genus n)) :
    IsConj (pathClass (drawingHelicalCircleBasedLoop e))
      (pageBasingComparison i (pathClass (drawingUpperCuffCircleBasedLoop e hp))) := by
  have h := drawingHelicalCircle_isConj_of_tail e
    ((pageBasingPath i).trans (drawingUpperCuffCircleTail e hp))
  have he : pathClass
      (((((pageBasingPath i).trans (drawingUpperCuffCircleTail e hp)).trans
        ((Circle.expLoop.map (drawingHelicalCircle e).continuous).map continuous_subtypeVal)).trans
          ((pageBasingPath i).trans (drawingUpperCuffCircleTail e hp)).symm)) =
      pageBasingComparison i (pathClass (drawingUpperCuffCircleBasedLoop e hp)) := by
    apply toPathClass_injective
    simp only [pathClass, toPathClass_toLoop, drawingUpperCuffCircleBasedLoop,
      pageBasingComparison, toPathClass_changeBasepoint,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, rev_trans,
      Path.Homotopic.Quotient.trans_assoc]
  simpa only [he] using h

/-- The proposed whole upper-page helical cuff for seed edge 16
does not have the prescribed class in the original Hamiltonian
disk-dual basis, even up to conjugation and inversion. This holds
for every refinement; it is an obstruction to this implementation,
not a contradiction to X's exterior construction (X 1493–1496). -/
theorem drawingUpperSeedCuff_not_original_cuffWord (n : ℕ) :
    ¬ (IsConj (pathClass (drawingHelicalCircleBasedLoop (Sum.inl 16 : Pants.Edge n)))
          (Pants.hamiltonianFreeBasis n (Pants.cuffWord (Sum.inl 16 : Pants.Edge n))) ∨
        IsConj (pathClass (drawingHelicalCircleBasedLoop (Sum.inl 16 : Pants.Edge n)))
          (Pants.hamiltonianFreeBasis n (Pants.cuffWord (Sum.inl 16 : Pants.Edge n)))⁻¹) := by
  intro h
  have hz : IsConj (upperSeedPermutationHom (Pants.genus n)
      (pathClass (drawingHelicalCircleBasedLoop (Sum.inl 16 : Pants.Edge n)))) 1 := by
    rcases h with h | h
    all_goals simpa only [map_inv, upperSeedCuff_prescribed_permutation, inv_one] using
      (upperSeedPermutationHom (Pants.genus n)).map_isConj h
  have hu := (upperSeedPermutationHom (Pants.genus n)).map_isConj
    (drawingUpperCuffCircle_isConj (Sum.inl 16 : Pants.Edge n) (upperSeedEdge_walls n).1
      (gapHole (upperSeedGap n 0) false))
  exact upperSeedCuff_permutation_ne_one n (isConj_one_left.mp (hu.symm.trans hz))

end ExoticS4.KnotBar.PlanarHandlebody
