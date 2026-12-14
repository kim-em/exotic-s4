import ExoticS4.Paper.Manifold.FourPlatCrossingInsideAccess
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import TauCeti.AlgebraicTopology.FundamentalGroup.PuncturedStarConvex
import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic

/-!
# The two positive generators at the inside crossing marking

The oblique strip between the two negative strand punctures contains the inside marking.
The two open subsets of the disk on either side each have one puncture. The
Seifert–van Kampen isomorphism joins the positive cyclic generators of these two subsets.
See X, lines 947–955 and 1034–1039.
-/

open TauCeti Set Metric Topology Complex Multiplicative
open OAI.AlgebraicTopology.VanKampen
open scoped unitInterval Monoid.Coprod

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- The original crossing disk with the strand punctures removed at height `h`
(X, lines 947–955 and 1034–1039). -/
abbrev InsideDisk (h : Height) := ↥(ball (-1 : ℂ) 1 \ strandSlice h.val)

/-- The original inside marking in the punctured horizontal disk
(X, lines 947–955 and 1034–1039). -/
def insideDiskMark (h : Height) : InsideDisk h :=
  ⟨(insideSliceMark h).val, insideSliceMark_mem h, (insideSliceMark h).property⟩

private abbrev insideIndex (i : Fin 2) : Fin 4 := i.castLE (by decide)

private abbrev puncture (h : Height) (i : Fin 2) : ℂ := slicePuncture h (insideIndex i)

private def obliqueCoord : ℂ →ₗ[ℝ] ℝ := Complex.reLm + (3 / 10 : ℝ) • Complex.imLm

private theorem obliqueCoord_apply (w : ℂ) :
    obliqueCoord w = w.re + (3 / 10 : ℝ) * w.im := rfl

private theorem continuous_obliqueCoord : Continuous obliqueCoord := by
  change Continuous (fun w : ℂ ↦ w.re + (3 / 10 : ℝ) * w.im)
  exact Complex.continuous_re.add (continuous_const.mul Complex.continuous_im)

private def splitHalf (i : Fin 2) : Set ℂ :=
  ball (-1 : ℂ) 1 ∩ (if i = 0 then {w | obliqueCoord w < -7 / 10}
    else {w | -3 / 4 < obliqueCoord w})

private theorem splitHalf_open (i : Fin 2) : IsOpen (splitHalf i) := by
  fin_cases i
  · exact isOpen_ball.inter (isOpen_lt continuous_obliqueCoord continuous_const)
  · exact isOpen_ball.inter (isOpen_lt continuous_const continuous_obliqueCoord)

private theorem splitHalf_convex (i : Fin 2) : Convex ℝ (splitHalf i) := by
  fin_cases i
  · exact (convex_ball _ _).inter (convex_halfSpace_lt obliqueCoord.isLinear _)
  · exact (convex_ball _ _).inter (convex_halfSpace_gt obliqueCoord.isLinear _)

private theorem splitHalf_mark (h : Height) (i : Fin 2) :
    (insideDiskMark h).val ∈ splitHalf i := by
  refine ⟨(insideDiskMark h).property.1, ?_⟩
  have he : obliqueCoord (insideDiskMark h).val = -29 / 40 := by
    change obliqueCoord ((11 / 12 : ℝ) • Complex.I - 1) = _
    norm_num [obliqueCoord_apply, Complex.real_smul]
  fin_cases i <;> norm_num [he]

private theorem splitHalf_punctures (h : Height) (i : Fin 2) :
    splitHalf i ∩ strandSlice h.val = {puncture h i} := by
  obtain ⟨_, hi, ho, _⟩ := strand_windows h
  have hp₀ : puncture h 0 = ((-outer h : ℝ) : ℂ) := rfl
  have hp₁ : puncture h 1 = ((-inner h : ℝ) : ℂ) := rfl
  have he (w : ℂ) (hw : w ∈ ball (-1 : ℂ) 1) :
      w ∈ strandSlice h.val ↔ w = puncture h 0 ∨ w = puncture h 1 := by
    calc
      w ∈ strandSlice h.val ↔ w ∈ ball (-1 : ℂ) 1 ∩ strandSlice h.val :=
        ⟨fun hs ↦ ⟨hw, hs⟩, fun hs ↦ hs.2⟩
      _ ↔ _ := by rw [inside_punctures, hp₀, hp₁]; simp
  have hp (j : Fin 2) : puncture h j ∈ ball (-1 : ℂ) 1 := by
    have hj : (insideIndex j).val < 2 := j.isLt
    simpa only [originalPunctureSide, ite_eq_left hj] using
      slicePuncture_mem_side h (insideIndex j)
  ext w
  constructor
  · rintro ⟨⟨hw, hs⟩, hz⟩
    rcases (he w hw).mp hz with rfl | rfl
    · fin_cases i
      · rfl
      · norm_num [hp₀, obliqueCoord_apply] at hs
        linarith
    · fin_cases i
      · norm_num [hp₁, obliqueCoord_apply] at hs
        linarith
      · rfl
  · rintro rfl
    refine ⟨⟨hp i, ?_⟩, slicePuncture_mem h (insideIndex i)⟩
    fin_cases i
    · norm_num [hp₀, obliqueCoord_apply]
      linarith
    · norm_num [hp₁, obliqueCoord_apply]
      linarith

private theorem puncture_splitHalf (h : Height) (i : Fin 2) : puncture h i ∈ splitHalf i :=
  (show puncture h i ∈ splitHalf i ∩ strandSlice h.val by
    rw [splitHalf_punctures]
    exact mem_singleton _).1

private def diskOpen (h : Height) (i : Fin 2) : Set (InsideDisk h) :=
  Subtype.val ⁻¹' splitHalf i

private theorem diskOpen_open (h : Height) (i : Fin 2) : IsOpen (diskOpen h i) :=
  (splitHalf_open i).preimage continuous_subtypeVal

private theorem diskOpen_mark (h : Height) (i : Fin 2) : insideDiskMark h ∈ diskOpen h i :=
  splitHalf_mark h i

private theorem diskOpen_cover (h : Height) : diskOpen h 0 ∪ diskOpen h 1 = univ := by
  refine eq_univ_of_forall fun w ↦ ?_
  have hw := w.property.1
  change (w.val ∈ splitHalf 0 ∨ w.val ∈ splitHalf 1)
  change (w.val ∈ ball (-1 : ℂ) 1 ∧ obliqueCoord w.val < -7 / 10) ∨
    (w.val ∈ ball (-1 : ℂ) 1 ∧ -3 / 4 < obliqueCoord w.val)
  by_cases hw' : obliqueCoord w.val < -7 / 10
  · exact Or.inl ⟨hw, hw'⟩
  · exact Or.inr ⟨hw, by linarith [le_of_not_gt hw']⟩

private def diskOpenHomeomorph (h : Height) (i : Fin 2) :
    diskOpen h i ≃ₜ ↥(splitHalf i \ {puncture h i}) where
  toFun w := ⟨w.val.val, w.property,
    fun he ↦ w.val.property.2 ((mem_singleton_iff.mp he).symm ▸
      slicePuncture_mem h (insideIndex i))⟩
  invFun w := ⟨⟨w.val, w.property.1.1, fun he ↦ w.property.2
    ((congrArg (fun s : Set ℂ ↦ w.val ∈ s) (splitHalf_punctures h i)).mp
      ⟨w.property.1, he⟩)⟩, w.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

private def diskInterHomeomorph (h : Height) :
    ↥(diskOpen h 0 ∩ diskOpen h 1) ≃ₜ ↥(splitHalf 0 ∩ splitHalf 1) where
  toFun w := ⟨w.val.val, w.property⟩
  invFun w := ⟨⟨w.val, w.property.1.1, by
    intro hp
    have h0 : w.val ∈ ({puncture h 0} : Set ℂ) := by
      rw [← splitHalf_punctures h 0]
      exact ⟨w.property.1, hp⟩
    have h1 : w.val ∈ ({puncture h 1} : Set ℂ) := by
      rw [← splitHalf_punctures h 1]
      exact ⟨w.property.2, hp⟩
    have hp := (mem_singleton_iff.mp h0).symm.trans (mem_singleton_iff.mp h1)
    have hre := congrArg Complex.re hp
    have hlt := (inner_outer_bounds h).2.1
    change ((-outer h : ℝ) : ℂ).re = ((-inner h : ℝ) : ℂ).re at hre
    simp only [Complex.ofReal_re] at hre
    linarith⟩, w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

private theorem diskInter_simplyConnected (h : Height) :
    IsSimplyConnected (diskOpen h 0 ∩ diskOpen h 1) := by
  let := ((splitHalf_convex 0).inter (splitHalf_convex 1)).contractibleSpace
    ⟨(insideDiskMark h).val, splitHalf_mark h 0, splitHalf_mark h 1⟩
  exact (diskInterHomeomorph h).toHomotopyEquiv.simplyConnectedSpace_iff.mpr
    (SimplyConnectedSpace.ofContractible _)

private theorem meridian_disk {h : Height} {i : Fin 4} (hi : i.val < 2)
    (B : StrandMeridianBall h i) (z : Circle) : (B.meridian z).val ∈ ball (-1 : ℂ) 1 := by
  simpa only [originalPunctureSide, ite_eq_left hi] using B.meridian_in_side z

private def diskMeridianEnd {h : Height} {i : Fin 4} (hi : i.val < 2)
    (B : StrandMeridianBall h i) : InsideDisk h :=
  ⟨(B.meridian 1).val, meridian_disk hi B 1, (B.meridian 1).property⟩

private def diskWhisker {h : Height} {i : Fin 4} (hi : i.val < 2)
    (W : InsideMeridianWhisker h i) (hW : ∀ t, (W.whisker t).val ∈ ball (-1 : ℂ) 1) :
    Path (insideDiskMark h) (diskMeridianEnd hi W.meridianBall) :=
  restrictPath (W.whisker.map continuous_subtypeVal) (ball (-1 : ℂ) 1 \ strandSlice h.val)
    fun t ↦ ⟨hW t, (W.whisker t).property⟩

private def diskLocalMeridian {h : Height} {i : Fin 4} (hi : i.val < 2)
    (B : StrandMeridianBall h i) :
    Path (diskMeridianEnd hi B) (diskMeridianEnd hi B) :=
  restrictPath (B.meridianLoop.map continuous_subtypeVal) (ball (-1 : ℂ) 1 \ strandSlice h.val)
    fun t ↦ ⟨meridian_disk hi B (Circle.expLoop t), (B.meridianLoop t).property⟩

private def basedCircuit {X : Type*} [TopologicalSpace X] {x y : X}
    (a : Path x y) (m : Path y y) : FundamentalGroup X x :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((a.trans m).trans a.symm))

/-- The positive circuit of a negative puncture with its upper-half-disk whisker, as a path
in the physical crossing disk (X, lines 947–955 and 1034–1039). -/
def InsideMeridianWhisker.diskMeridianLoop {h : Height} {i : Fin 4}
    (W : InsideMeridianWhisker h i) (hi : i.val < 2)
    (hW : ∀ t, (W.whisker t).val ∈ ball (-1 : ℂ) 1) :
    Path (insideDiskMark h) (insideDiskMark h) :=
  let a := diskWhisker hi W hW
  (a.trans (diskLocalMeridian hi W.meridianBall)).trans a.symm

/-- The fundamental group class of the positive based meridian
(X, lines 947–955 and 1034–1039). -/
def InsideMeridianWhisker.diskMeridianClass {h : Height} {i : Fin 4}
    (W : InsideMeridianWhisker h i) (hi : i.val < 2)
    (hW : ∀ t, (W.whisker t).val ∈ ball (-1 : ℂ) 1) :
    FundamentalGroup (InsideDisk h) (insideDiskMark h) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (W.diskMeridianLoop hi hW))

private theorem meridianEnd_re {h : Height} {i : Fin 4} (B : StrandMeridianBall h i) :
    (B.meridian 1).val.re = (slicePuncture h i).re + B.radius / 2 := by
  simp [StrandMeridianBall.meridian, StrandMeridianBall.meridianCoord]

private theorem meridianEnd_bounds {h : Height} (i : Fin 2)
    (B : StrandMeridianBall h (insideIndex i)) (hB : B.radius < min (inner h) (outer h - inner h)) :
    -1 < (B.meridian 1).val.re ∧ (B.meridian 1).val.re < 0 := by
  have ⟨hi, hio, ho⟩ := inner_outer_bounds h
  have hpos := B.radius_pos
  have hr := hB.trans_le (min_le_left _ _)
  fin_cases i <;>
    simp [meridianEnd_re, slicePuncture, insideIndex] <;> constructor <;> linarith

private def meridianWhisker {h : Height} (i : Fin 2)
    (B : StrandMeridianBall h (insideIndex i)) (hr : B.radius < min (inner h) (outer h - inner h)) :
    InsideMeridianWhisker h (insideIndex i) :=
  insideMeridianWhisker B (meridianEnd_bounds i B hr).1 (meridianEnd_bounds i B hr).2

private theorem meridianWhisker_isSmallAndInUpperDisk {h : Height} (i : Fin 2)
    (B : StrandMeridianBall h (insideIndex i)) (hr : B.radius < min (inner h) (outer h - inner h)) :
    (meridianWhisker i B hr).IsSmallAndInUpperDisk :=
  insideMeridianWhisker_isSmallAndInUpperDisk B hr i.isLt
    (meridianEnd_bounds i B hr).1 (meridianEnd_bounds i B hr).2

private theorem whisker_splitHalf {h : Height} (i : Fin 2)
    (B : StrandMeridianBall h (insideIndex i)) (hr : B.radius < min (inner h) (outer h - inner h))
    (hB : ball (puncture h i) B.radius ⊆ splitHalf i) (t : I) :
    ((meridianWhisker i B hr).whisker t).val ∈ splitHalf i := by
  rw [meridianWhisker, insideMeridianWhisker_coord]
  exact (splitHalf_convex i) (splitHalf_mark h i) (hB (B.meridianCoord_ball 1))
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

private def sideMark (h : Height) (i : Fin 2) : diskOpen h i :=
  ⟨insideDiskMark h, diskOpen_mark h i⟩

private def sideMeridianEnd {h : Height} (i : Fin 2)
    (B : StrandMeridianBall h (insideIndex i)) (hB : ball (puncture h i) B.radius ⊆ splitHalf i) :
    diskOpen h i :=
  ⟨diskMeridianEnd i.isLt B, hB (B.meridianCoord_ball 1)⟩

private def sideWhisker {h : Height} (i : Fin 2)
    (B : StrandMeridianBall h (insideIndex i)) (hr : B.radius < min (inner h) (outer h - inner h))
    (hB : ball (puncture h i) B.radius ⊆ splitHalf i) :
    Path (sideMark h i) (sideMeridianEnd i B hB) :=
  restrictPath (diskWhisker i.isLt (meridianWhisker i B hr)
    (meridianWhisker_isSmallAndInUpperDisk i B hr).2.1) _
      (whisker_splitHalf i B hr hB)

private def sideCircle {h : Height} (i : Fin 2)
    (B : StrandMeridianBall h (insideIndex i)) (hB : ball (puncture h i) B.radius ⊆ splitHalf i) :
    Path (sideMeridianEnd i B hB) (sideMeridianEnd i B hB) :=
  restrictPath (diskLocalMeridian i.isLt B) _ fun t ↦ hB (B.meridianCoord_ball (Circle.expLoop t))

private theorem sideCircuit_map {h : Height} (i : Fin 2)
    (B : StrandMeridianBall h (insideIndex i)) (hr : B.radius < min (inner h) (outer h - inner h))
    (hB : ball (puncture h i) B.radius ⊆ splitHalf i) :
    FundamentalGroup.map (ContinuousMap.subtypeVal (diskOpen h i)) (sideMark h i)
        (basedCircuit (sideWhisker i B hr hB) (sideCircle i B hB)) =
      (meridianWhisker i B hr).diskMeridianClass i.isLt
        (meridianWhisker_isSmallAndInUpperDisk i B hr).2.1 := by
  apply congrArg (fun q ↦ FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
  simp only [Path.map_trans, ← Path.map_symm]
  rfl

private theorem splitHalf_starConvex (h : Height) (i : Fin 2) :
    StarConvex ℝ (puncture h i) (splitHalf i) :=
  (splitHalf_convex i).starConvex (puncture_splitHalf h i)

private theorem splitHalf_sphere {h : Height} (i : Fin 2)
    (B : StrandMeridianBall h (insideIndex i)) (hB : ball (puncture h i) B.radius ⊆ splitHalf i) :
    sphere (puncture h i) (B.radius / 2) ⊆ splitHalf i :=
  (sphere_subset_ball (half_lt_self B.radius_pos)).trans hB

private theorem diskOpen_pathConnected {h : Height} (i : Fin 2)
    (B : StrandMeridianBall h (insideIndex i)) (hB : ball (puncture h i) B.radius ⊆ splitHalf i) :
    IsPathConnected (diskOpen h i) := by
  let : PathConnectedSpace (sphere (puncture h i) (B.radius / 2)) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) _ (half_pos B.radius_pos).le)
  let := ((splitHalf_starConvex h i).sphereHomotopyEquiv (half_pos B.radius_pos)
    (splitHalf_sphere i B hB)).pathConnectedSpace
  exact isPathConnected_iff_pathConnectedSpace.mpr (diskOpenHomeomorph h i).symm.pathConnectedSpace

private theorem sideMeridianEnd_homeomorph {h : Height} (i : Fin 2)
    (B : StrandMeridianBall h (insideIndex i)) (hB : ball (puncture h i) B.radius ⊆ splitHalf i) :
    diskOpenHomeomorph h i (sideMeridianEnd i B hB) =
      (splitHalf_starConvex h i).sphereHomotopyEquiv (half_pos B.radius_pos)
        (splitHalf_sphere i B hB) ((sphereCircleHomeomorph _ (half_pos B.radius_pos)).symm 1) := by
  apply Subtype.ext
  change B.meridianCoord 1 =
    ↑((sphereCircleHomeomorph (puncture h i) (half_pos B.radius_pos)).symm 1)
  simp [StrandMeridianBall.meridianCoord]

private def sideCyclic {h : Height} (i : Fin 2)
    (B : StrandMeridianBall h (insideIndex i)) (hr : B.radius < min (inner h) (outer h - inner h))
    (hB : ball (puncture h i) B.radius ⊆ splitHalf i) :
    FundamentalGroup (diskOpen h i) (sideMark h i) ≃* Multiplicative ℤ :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath (sideWhisker i B hr hB)).trans
    ((FundamentalGroup.homeomorphMulEquivOfEq (diskOpenHomeomorph h i)
      (sideMeridianEnd_homeomorph i B hB)).trans
      ((splitHalf_starConvex h i).fundamentalGroupMulEquivInt (half_pos B.radius_pos)
        (splitHalf_sphere i B hB) _))

private theorem basedCircuit_transport {X : Type*} [TopologicalSpace X] {x y : X}
    (a : Path x y) (m : Path y y) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath a (basedCircuit a m) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m) := by
  rw [← MulEquiv.eq_symm_apply, FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
  simp only [basedCircuit, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem sideCyclic_circuit {h : Height} (i : Fin 2)
    (B : StrandMeridianBall h (insideIndex i)) (hr : B.radius < min (inner h) (outer h - inner h))
    (hB : ball (puncture h i) B.radius ⊆ splitHalf i) :
    sideCyclic i B hr hB (basedCircuit (sideWhisker i B hr hB) (sideCircle i B hB)) = ofAdd 1 := by
  rw [sideCyclic, MulEquiv.trans_apply, basedCircuit_transport, MulEquiv.trans_apply,
    ← (splitHalf_starConvex h i).fundamentalGroupMulEquivInt_sphereLoop _ (splitHalf_sphere i B hB)]
  · congr 1
    rw [FundamentalGroup.homeomorphMulEquivOfEq_apply, FundamentalGroup.mapOfEq_apply]
    change FundamentalGroup.fromPath _ = FundamentalGroup.fromPath _
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    congr 2
    apply Path.ext
    funext t
    apply Subtype.ext
    change B.meridianCoord (Circle.expLoop t) =
      ↑((puncture h i).sphereLoop (half_pos B.radius_pos) t)
    simp [StrandMeridianBall.meridianCoord, Complex.coe_sphereLoop_apply, Circle.expLoop_apply,
      Circle.coe_exp, circleMap, mul_comm]

private def cyclicFreeProduct : (Multiplicative ℤ ∗ Multiplicative ℤ) ≃* FreeGroup (Fin 2) := by
  let f : (Multiplicative ℤ ∗ Multiplicative ℤ) →* FreeGroup (Fin 2) :=
    Monoid.Coprod.lift (zpowersHom _ (FreeGroup.of 0)) (zpowersHom _ (FreeGroup.of 1))
  let g : FreeGroup (Fin 2) →* (Multiplicative ℤ ∗ Multiplicative ℤ) :=
    FreeGroup.lift ![Monoid.Coprod.inl (ofAdd 1), Monoid.Coprod.inr (ofAdd 1)]
  refine MonoidHom.toMulEquiv f g ?_ ?_
  · apply Monoid.Coprod.hom_ext <;> apply MonoidHom.ext <;> intro n
    · change g ((FreeGroup.of (0 : Fin 2)) ^ n.toAdd) = Monoid.Coprod.inl n
      rw [map_zpow, show g (FreeGroup.of 0) = Monoid.Coprod.inl (ofAdd 1) by simp [g], ← map_zpow]
      congr 1
      apply toAdd.injective
      simp [toAdd_zpow]
    · change g ((FreeGroup.of (1 : Fin 2)) ^ n.toAdd) = Monoid.Coprod.inr n
      rw [map_zpow, show g (FreeGroup.of 1) = Monoid.Coprod.inr (ofAdd 1) by simp [g], ← map_zpow]
      congr 1
      apply toAdd.injective
      simp [toAdd_zpow]
  · apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [f, g]

private theorem cyclicFreeProduct_inl :
    cyclicFreeProduct (Monoid.Coprod.inl (ofAdd 1)) = FreeGroup.of 0 := by
  simp [cyclicFreeProduct]

private theorem cyclicFreeProduct_inr :
    cyclicFreeProduct (Monoid.Coprod.inr (ofAdd 1)) = FreeGroup.of 1 := by
  simp [cyclicFreeProduct]

private theorem exists_smallBall_splitHalf (h : Height) (i : Fin 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : StrandMeridianBall h (insideIndex i),
      B.radius < ε ∧ B.radius < min (inner h) (outer h - inner h) ∧
        ball (puncture h i) B.radius ⊆ splitHalf i := by
  obtain ⟨r, hr, hR⟩ :=
    Metric.isOpen_iff.mp (splitHalf_open i) (puncture h i) (puncture_splitHalf h i)
  let d := min (inner h) (outer h - inner h)
  have hd : 0 < d := lt_min (inner_outer_bounds h).1 (sub_pos.mpr (inner_outer_bounds h).2.1)
  obtain ⟨B, hB⟩ := exists_strandMeridianBall h (insideIndex i) (min ε (min d r))
    (lt_min hε (lt_min hd hr))
  rw [lt_min_iff, lt_min_iff] at hB
  exact ⟨B, hB.1, hB.2.1, (ball_subset_ball hB.2.2.le).trans hR⟩

private def diskCoverGroup {h : Height}
    (B : ∀ i : Fin 2, StrandMeridianBall h (insideIndex i))
    (hB : ∀ i, ball (puncture h i) (B i).radius ⊆ splitHalf i) :
    (FundamentalGroup (diskOpen h 0) (sideMark h 0) ∗
      FundamentalGroup (diskOpen h 1) (sideMark h 1)) ≃*
      FundamentalGroup (InsideDisk h) (insideDiskMark h) :=
  vanKampenEquiv
    (by rw [(diskOpen_open h 0).interior_eq, (diskOpen_open h 1).interior_eq, diskOpen_cover])
    (diskOpen_pathConnected 0 (B 0) (hB 0))
    (diskOpen_pathConnected 1 (B 1) (hB 1))
    (diskInter_simplyConnected h) (diskOpen_mark h 0) (diskOpen_mark h 1)

private def sideCyclicProduct {h : Height}
    (B : ∀ i : Fin 2, StrandMeridianBall h (insideIndex i))
    (hr : ∀ i, (B i).radius < min (inner h) (outer h - inner h))
    (hB : ∀ i, ball (puncture h i) (B i).radius ⊆ splitHalf i) :
    (FundamentalGroup (diskOpen h 0) (sideMark h 0) ∗
      FundamentalGroup (diskOpen h 1) (sideMark h 1)) ≃* (Multiplicative ℤ ∗ Multiplicative ℤ) := by
  let f := sideCyclic 0 (B 0) (hr 0) (hB 0)
  let g := sideCyclic 1 (B 1) (hr 1) (hB 1)
  exact MonoidHom.toMulEquiv (Monoid.Coprod.map f.toMonoidHom g.toMonoidHom)
    (Monoid.Coprod.map f.symm.toMonoidHom g.symm.toMonoidHom)
    (by ext <;> simp) (by ext <;> simp)

set_option backward.isDefEq.respectTransparency false in
/-- Arbitrarily small positive meridians with the actual straight whiskers from the inside
mark freely generate the twice-punctured crossing disk. The equivalence sends them to the
left and right free generators, respectively. In particular this holds on the original
zero-height slice (X, lines 947–955 and 1034–1039). -/
theorem exists_insideDiskMeridianBasis (h : Height) (ε : ℝ) (hε : 0 < ε) :
    ∃ (W : ∀ i : Fin 2, InsideMeridianWhisker h (i.castLE (by decide)))
      (e : FundamentalGroup (InsideDisk h) (insideDiskMark h) ≃* FreeGroup (Fin 2))
      (hW : ∀ i, (W i).IsSmallAndInUpperDisk),
      (∀ i, (W i).meridianBall.radius < ε) ∧
        ∀ i, e ((W i).diskMeridianClass i.isLt (hW i).2.1) = FreeGroup.of i := by
  choose B hεB using fun i : Fin 2 ↦ exists_smallBall_splitHalf h i ε hε
  let hr (i : Fin 2) := (hεB i).2.1
  let hB (i : Fin 2) := (hεB i).2.2
  let W (i : Fin 2) := meridianWhisker i (B i) (hr i)
  let hW (i : Fin 2) := meridianWhisker_isSmallAndInUpperDisk i (B i) (hr i)
  let E := diskCoverGroup B hB
  let C := sideCyclicProduct B hr hB
  let m (i : Fin 2) := basedCircuit (sideWhisker i (B i) (hr i) (hB i))
    (sideCircle i (B i) (hB i))
  refine ⟨W, E.symm.trans (C.trans cyclicFreeProduct), hW, fun i ↦ (hεB i).1, ?_⟩
  intro i
  have he₀ : E.symm ((W 0).diskMeridianClass (by decide) (hW 0).2.1) =
      Monoid.Coprod.inl (m 0) := by
    rw [MulEquiv.symm_apply_eq]
    exact (sideCircuit_map 0 (B 0) (hr 0) (hB 0)).symm
  have he₁ : E.symm ((W 1).diskMeridianClass (by decide) (hW 1).2.1) =
      Monoid.Coprod.inr (m 1) := by
    rw [MulEquiv.symm_apply_eq]
    exact (sideCircuit_map 1 (B 1) (hr 1) (hB 1)).symm
  fin_cases i
  · change cyclicFreeProduct (C (E.symm ((W 0).diskMeridianClass (by decide) (hW 0).2.1))) =
      FreeGroup.of 0
    rw [he₀]
    change cyclicFreeProduct (Monoid.Coprod.inl (sideCyclic 0 (B 0) (hr 0) (hB 0) (m 0))) = _
    rw [sideCyclic_circuit, cyclicFreeProduct_inl]
  · change cyclicFreeProduct (C (E.symm ((W 1).diskMeridianClass (by decide) (hW 1).2.1))) =
      FreeGroup.of 1
    rw [he₁]
    change cyclicFreeProduct (Monoid.Coprod.inr (sideCyclic 1 (B 1) (hr 1) (hB 1) (m 1))) = _
    rw [sideCyclic_circuit, cyclicFreeProduct_inr]

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
