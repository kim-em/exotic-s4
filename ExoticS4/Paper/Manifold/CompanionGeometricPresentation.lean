import ExoticS4.Paper.Manifold.CompanionGroupPushout
import ExoticS4.Paper.Manifold.CompanionHeegaardSides
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Topology.Circle.Punctured

/-!
# The based group of the actual companion complement

In the Clifford splitting the marked common fiber winds twice on the first
axis and p times on the second. Based van Kampen identifies the group of the
actual embedded companion complement with the presentation of X (3.1).
-/

open CategoryTheory Limits Multiplicative Set Topology TauCeti

noncomputable section

namespace ExoticS4.KnotBar.Satellite

namespace CompanionGeometricPresentation

private abbrev Punctured := {z : Circle | z ≠ 1}

private theorem punctured_contractible : ContractibleSpace Punctured := by
  let e : Punctured ≃ₜ {z : Circle | z ≠ -1} :=
    (Homeomorph.mulRight (-1 : Circle)).subtype fun z ↦ by
      change z ≠ 1 ↔ z * (-1 : Circle) ≠ -1
      exact not_congr ⟨fun h ↦ by simp [h], fun h ↦ mul_right_cancel (h.trans (one_mul _).symm)⟩
  let _ : ContractibleSpace {z : Circle | z ≠ -1} :=
    (contractible_iff_id_nullhomotopic _).2 ⟨_, ⟨circleChordHomotopy.toHomotopy⟩⟩
  exact e.contractibleSpace

private instance radius_contractible : ContractibleSpace (Ioo (0 : ℝ) 1) :=
  (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨cliffordRadius.val, cliffordRadius.property⟩

private abbrev fiberPhase : Punctured := ⟨-1, Circle.neg_ne_self 1⟩

private def fiberToAnnulus : ContinuousMap.HomotopyEquiv Circle CompanionAnnulus := by
  let _ : ContractibleSpace Punctured := punctured_contractible
  exact ContinuousMap.HomotopyEquiv.prodContractibleAt Circle (Y := Punctured) fiberPhase

variable (p : ℕ) (hp : Odd p)

private abbrev A := ClosedPatches.neighborhood (companionSecondSide p hp) (companionOverlapPatch p hp)
private abbrev B := ClosedPatches.neighborhood (companionFirstSide p hp) (companionOverlapPatch p hp)

private def fiber : ContinuousMap.HomotopyEquiv Circle ↥(A p hp ∩ B p hp) :=
  fiberToAnnulus.trans ((ContinuousMap.HomotopyEquiv.prodContractibleAt CompanionAnnulus
    cliffordRadius).trans (((companionOverlapChart p hp).trans
      (Homeomorph.setCongr (companionOpenSides_inter p hp).symm)).toHomotopyEquiv))

private abbrev inclA : C(↥(A p hp ∩ B p hp), ↥(A p hp)) :=
  ContinuousMap.inclusion inter_subset_left

private abbrev inclB : C(↥(A p hp ∩ B p hp), ↥(B p hp)) :=
  ContinuousMap.inclusion inter_subset_right

private abbrev overlapBase := fiber p hp 1
private abbrev firstBase := inclA p hp (overlapBase p hp)
private abbrev secondBase := inclB p hp (overlapBase p hp)

/-- The physical basepoint on the marked central parallel of the companion knot. -/
abbrev base : CompanionComplement p hp := (overlapBase p hp).val

/-- The marked parallel to the companion on the central Clifford torus. -/
def markedFiber : C(Circle, CompanionComplement p hp) :=
  (ContinuousMap.subtypeVal (A p hp ∩ B p hp)).comp (fiber p hp).toFun

theorem markedFiber_apply (z : Circle) :
    (markedFiber p hp z : CompanionSphere) =
      (companionAnnulusChart p hp (z, fiberPhase) : CompanionSphere) :=
  companionOverlapChart_val_cliffordRadius p hp (z, fiberPhase)

/-- Retraction to the first axis with its basepoint rotated to 1. -/
def firstAxisNormalized : ContinuousMap.HomotopyEquiv ↥(A p hp) Circle :=
  (companionFirstOpenSideAxis p hp).trans (Homeomorph.mulRight fiberPhase.val).toHomotopyEquiv

/-- Retraction to the second axis with its basepoint rotated to 1. -/
def secondAxisNormalized : ContinuousMap.HomotopyEquiv ↥(B p hp) Circle :=
  (companionSecondOpenSideAxis p hp).trans
    (Homeomorph.mulRight (fiberPhase.val ^ (-(p / 2 : ℕ) : ℤ))⁻¹).toHomotopyEquiv

theorem firstAxisNormalized_on_closed (x : companionFirstSide p hp) :
    firstAxisNormalized p hp (companionFirstOpenSideEquiv p hp x) =
      companionFirstSideAxis p hp x * (-1 : Circle) := by
  change companionFirstSideAxis p hp ((companionFirstOpenSideEquiv p hp).invFun
    (companionFirstOpenSideEquiv p hp x)) * (-1 : Circle) = _
  rw [show (companionFirstOpenSideEquiv p hp).invFun (companionFirstOpenSideEquiv p hp x) = x from
    ClosedPatches.inclusionHomotopyEquiv_invFun_inclusion _ _ _ _ _ _ _ _ _]

theorem secondAxisNormalized_on_closed (x : companionSecondSide p hp) :
    secondAxisNormalized p hp (companionSecondOpenSideEquiv p hp x) =
      companionSecondSideAxis p hp x * (((-1 : Circle) ^ (-(p / 2 : ℕ) : ℤ))⁻¹) := by
  change companionSecondSideAxis p hp ((companionSecondOpenSideEquiv p hp).invFun
    (companionSecondOpenSideEquiv p hp x)) *
      (fiberPhase.val ^ (-(p / 2 : ℕ) : ℤ))⁻¹ = _
  rw [show (companionSecondOpenSideEquiv p hp).invFun (companionSecondOpenSideEquiv p hp x) = x from
    ClosedPatches.inclusionHomotopyEquiv_invFun_inclusion _ _ _ _ _ _ _ _ _]

private theorem firstAxisNormalized_fiber (z : Circle) :
    firstAxisNormalized p hp (inclA p hp (fiber p hp z)) = z ^ (2 : ℕ) := by
  have h : inclA p hp (fiber p hp z) =
      companionFirstOpenSideEquiv p hp (companionFirstAnnulusIn p hp (z, fiberPhase)) := by
    apply Subtype.ext
    rfl
  change companionFirstOpenSideAxis p hp (inclA p hp (fiber p hp z)) * fiberPhase.val = _
  rw [h, companionFirstOpenSideAxis_annulus]
  group

private theorem secondAxisNormalized_fiber (z : Circle) :
    secondAxisNormalized p hp (inclB p hp (fiber p hp z)) = z ^ p := by
  have h : inclB p hp (fiber p hp z) =
      companionSecondOpenSideEquiv p hp (companionSecondAnnulusIn p hp (z, fiberPhase)) := by
    apply Subtype.ext
    rfl
  change companionSecondOpenSideAxis p hp (inclB p hp (fiber p hp z)) *
    (fiberPhase.val ^ (-(p / 2 : ℕ) : ℤ))⁻¹ = _
  rw [h, companionSecondOpenSideAxis_annulus]
  group

private def basedEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) {x : X} {y : Y} (h : e x = y) :
    FundamentalGroup X x ≃* FundamentalGroup Y y :=
  MulEquiv.ofBijective (FundamentalGroup.mapOfEq e.toFun h) (by
    subst y
    simpa only [FundamentalGroup.mapOfEq_rfl] using e.fundamentalGroup_map_bijective x)

private abbrev circleZ := Circle.fundamentalGroupMulEquiv 1

private def fiberGroup : FundamentalGroup _ (overlapBase p hp) ≃* Multiplicative ℤ :=
  (basedEquiv (fiber p hp) (x := 1) rfl).symm.trans circleZ

private def firstGroup : FundamentalGroup _ (firstBase p hp) ≃* Multiplicative ℤ :=
  (basedEquiv (firstAxisNormalized p hp) ((firstAxisNormalized_fiber p hp 1).trans (one_pow _))).trans
    circleZ

private def secondGroup : FundamentalGroup _ (secondBase p hp) ≃* Multiplicative ℤ :=
  (basedEquiv (secondAxisNormalized p hp) ((secondAxisNormalized_fiber p hp 1).trans (one_pow _))).trans
    circleZ

private theorem compareDegree {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : ContinuousMap.HomotopyEquiv Circle X) (i : C(X,Y))
    (a : ContinuousMap.HomotopyEquiv Y Circle) (n : ℕ)
    (h : ∀ z, a (i (f z)) = z ^ n) :
    ((basedEquiv a ((h 1).trans (one_pow _))).trans circleZ).toMonoidHom.comp
      (FundamentalGroup.map i (f 1)) =
      (CompanionPushout.degree n).comp
        ((basedEquiv f (x := 1) rfl).symm.trans circleZ).toMonoidHom := by
  apply MonoidHom.ext
  intro γ
  obtain ⟨δ, rfl⟩ := (basedEquiv f (x := 1) rfl).surjective γ
  change circleZ (FundamentalGroup.mapOfEq a.toFun ((h 1).trans (one_pow _))
    (FundamentalGroup.map i (f 1) (FundamentalGroup.mapOfEq f.toFun rfl δ))) =
      CompanionPushout.degree n (circleZ ((basedEquiv f rfl).symm (basedEquiv f rfl δ)))
  rw [MulEquiv.symm_apply_apply, ← FundamentalGroup.mapOfEq_rfl (x := f 1) i,
    FundamentalGroup.mapOfEq_comp, FundamentalGroup.mapOfEq_comp]
  have hmaps : (a.toFun.comp i).comp f.toFun = ⟨(· ^ n), continuous_pow n⟩ :=
    ContinuousMap.ext h
  have hpow : FundamentalGroup.mapOfEq ((a.toFun.comp i).comp f.toFun)
      ((h 1).trans (one_pow _)) δ =
      FundamentalGroup.mapOfEq ⟨(· ^ n), continuous_pow n⟩ (one_pow _) δ :=
    FundamentalGroup.mapOfEq_congr hmaps _ _ δ
  rw [hpow, Circle.mapOfEq_pow, map_pow]
  change circleZ δ ^ n = (ofAdd (n : ℤ) : Multiplicative ℤ) ^ (circleZ δ).toAdd
  apply toAdd.injective
  simp [toAdd_pow, toAdd_zpow, mul_comm]

private theorem isOpen_first : IsOpen (A p hp) :=
  (isClosed_companionSecondSide p hp).isOpen_compl.union (isOpen_companionOverlapPatch p hp)

private theorem isOpen_second : IsOpen (B p hp) :=
  (isClosed_companionFirstSide p hp).isOpen_compl.union (isOpen_companionOverlapPatch p hp)

private abbrev includeA := ContinuousMap.subtypeVal (A p hp)
private abbrev includeB := ContinuousMap.subtypeVal (B p hp)

private theorem geometricSquare :
    IsPushout
      (GrpCat.ofHom (FundamentalGroup.map (inclA p hp) (overlapBase p hp)))
      (GrpCat.ofHom (FundamentalGroup.map (inclB p hp) (overlapBase p hp)))
      (GrpCat.ofHom (FundamentalGroup.map (includeA p hp) (firstBase p hp)))
      (GrpCat.ofHom (FundamentalGroup.map (includeB p hp) (secondBase p hp))) :=
  isPushout_fundamentalGroup
    (by rw [(isOpen_first p hp).interior_eq, (isOpen_second p hp).interior_eq, companionOpenSides_cover])
    (isPathConnected_iff_pathConnectedSpace.mpr (firstAxisNormalized p hp).symm.pathConnectedSpace)
    (isPathConnected_iff_pathConnectedSpace.mpr (secondAxisNormalized p hp).symm.pathConnectedSpace)
    (isPathConnected_iff_pathConnectedSpace.mpr (fiber p hp).pathConnectedSpace)
    (overlapBase p hp).property.1 (overlapBase p hp).property.2

private abbrev group := FundamentalGroup (CompanionComplement p hp) (base p hp)

private def fromFirst : Multiplicative ℤ →* group p hp :=
  (FundamentalGroup.map (includeA p hp) (firstBase p hp)).comp (firstGroup p hp).symm.toMonoidHom

private def fromSecond : Multiplicative ℤ →* group p hp :=
  (FundamentalGroup.map (includeB p hp) (secondBase p hp)).comp (secondGroup p hp).symm.toMonoidHom

private theorem geometricCyclicSquare :
    IsPushout (GrpCat.ofHom (CompanionPushout.degree 2)) (GrpCat.ofHom (CompanionPushout.degree p))
      (GrpCat.ofHom (fromFirst p hp)) (GrpCat.ofHom (fromSecond p hp)) := by
  refine (geometricSquare p hp).of_iso (fiberGroup p hp).toGrpIso
    (firstGroup p hp).toGrpIso (secondGroup p hp).toGrpIso (Iso.refl _) ?_ ?_ ?_ ?_
  · exact GrpCat.hom_ext (compareDegree (fiber p hp) (inclA p hp) (firstAxisNormalized p hp)
      2 (firstAxisNormalized_fiber p hp))
  · exact GrpCat.hom_ext (compareDegree (fiber p hp) (inclB p hp) (secondAxisNormalized p hp)
      p (secondAxisNormalized_fiber p hp))
  · apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    change FundamentalGroup.map (includeA p hp) (firstBase p hp) x =
      FundamentalGroup.map (includeA p hp) (firstBase p hp) ((firstGroup p hp).symm (firstGroup p hp x))
    rw [MulEquiv.symm_apply_apply]
  · apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    change FundamentalGroup.map (includeB p hp) (secondBase p hp) x =
      FundamentalGroup.map (includeB p hp) (secondBase p hp) ((secondGroup p hp).symm (secondGroup p hp x))
    rw [MulEquiv.symm_apply_apply]

private def groupIso : GrpCat.of (group p hp) ≅ GrpCat.of (TorusKnotGroup p) :=
  (geometricCyclicSquare p hp).isColimit.coconePointUniqueUpToIso (CompanionPushout.isPushout p).isColimit

/-- The actual companion knot complement has the torus-knot presentation (3.1). -/
def groupEquiv : FundamentalGroup (CompanionComplement p hp) (base p hp) ≃* TorusKnotGroup p :=
  (groupIso p hp).groupIsoToMulEquiv

/-- The oriented first axis is the named first generator in the geometric comparison. -/
def firstAxisClass : FundamentalGroup (CompanionComplement p hp) (base p hp) :=
  fromFirst p hp (ofAdd 1)

/-- The oriented second axis is the named second generator in the geometric comparison. -/
def secondAxisClass : FundamentalGroup (CompanionComplement p hp) (base p hp) :=
  fromSecond p hp (ofAdd 1)

theorem groupEquiv_firstAxisClass : groupEquiv p hp (firstAxisClass p hp) = companionB p := by
  have h : GrpCat.ofHom (fromFirst p hp) ≫ (groupIso p hp).hom = GrpCat.ofHom (CompanionPushout.firstAxis p) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (geometricCyclicSquare p hp).isColimit
    (CompanionPushout.isPushout p).isColimit WalkingSpan.left
  exact (DFunLike.congr_fun (congrArg GrpCat.Hom.hom h) (ofAdd (1 : ℤ))).trans (zpow_one _)

theorem groupEquiv_secondAxisClass : groupEquiv p hp (secondAxisClass p hp) = companionAxis p := by
  have h : GrpCat.ofHom (fromSecond p hp) ≫ (groupIso p hp).hom = GrpCat.ofHom (CompanionPushout.secondAxis p) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (geometricCyclicSquare p hp).isColimit
    (CompanionPushout.isPushout p).isColimit WalkingSpan.right
  exact (DFunLike.congr_fun (congrArg GrpCat.Hom.hom h) (ofAdd (1 : ℤ))).trans (zpow_one _)

/-- The positive loop along the original marked Clifford fiber. -/
def markedFiberClass : FundamentalGroup (CompanionComplement p hp) (base p hp) :=
  FundamentalGroup.map (markedFiber p hp) 1 (circleZ.symm (ofAdd 1))

/-- The marked geometric fiber is the common positive power in (3.1). -/
theorem groupEquiv_markedFiberClass :
    groupEquiv p hp (markedFiberClass p hp) = companionFiber p := by
  let γ : FundamentalGroup Circle 1 := circleZ.symm (ofAdd 1)
  let e := basedEquiv (fiber p hp) (x := 1) rfl
  have hl : firstGroup p hp (FundamentalGroup.map (inclA p hp) (overlapBase p hp) (e γ)) =
      ofAdd (2 : ℤ) := by
    have h := DFunLike.congr_fun (compareDegree (fiber p hp) (inclA p hp)
      (firstAxisNormalized p hp) 2 (firstAxisNormalized_fiber p hp)) (e γ)
    change firstGroup p hp (FundamentalGroup.map (inclA p hp) (overlapBase p hp) (e γ)) =
      CompanionPushout.degree 2 (circleZ (e.symm (e γ))) at h
    rw [MulEquiv.symm_apply_apply] at h
    simpa [γ, CompanionPushout.degree] using h
  have hf : markedFiberClass p hp = fromFirst p hp (ofAdd (2 : ℤ)) := by
    change FundamentalGroup.map (markedFiber p hp) 1 γ =
      FundamentalGroup.map (includeA p hp) (firstBase p hp)
        ((firstGroup p hp).symm (ofAdd (2 : ℤ)))
    rw [← hl, MulEquiv.symm_apply_apply]
    change FundamentalGroup.map (markedFiber p hp) 1 γ =
      FundamentalGroup.map (includeA p hp) (firstBase p hp)
        (FundamentalGroup.map (inclA p hp) (overlapBase p hp)
          (FundamentalGroup.mapOfEq (fiber p hp).toFun rfl γ))
    rw [FundamentalGroup.mapOfEq_rfl]
    obtain ⟨q⟩ := γ
    induction q using Path.Homotopic.Quotient.ind
    rfl
  have h : GrpCat.ofHom (fromFirst p hp) ≫ (groupIso p hp).hom = GrpCat.ofHom (CompanionPushout.firstAxis p) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (geometricCyclicSquare p hp).isColimit
      (CompanionPushout.isPushout p).isColimit WalkingSpan.left
  rw [hf]
  exact (DFunLike.congr_fun (congrArg GrpCat.Hom.hom h) (ofAdd (2 : ℤ))).trans (zpow_natCast _ _)


/-- The first open-region basepoint above the same central point in the complement. -/
abbrev firstOpenBase : ↥(A p hp) := firstBase p hp

/-- The second open-region basepoint above the same central point in the complement. -/
abbrev secondOpenBase : ↥(B p hp) := secondBase p hp

/-- The oriented degree coordinate on the first open region. -/
def firstOpenGroup : FundamentalGroup ↥(A p hp) (firstOpenBase p hp) ≃* Multiplicative ℤ :=
  firstGroup p hp

/-- The oriented degree coordinate on the second open region. -/
def secondOpenGroup : FundamentalGroup ↥(B p hp) (secondOpenBase p hp) ≃* Multiplicative ℤ :=
  secondGroup p hp

theorem firstOpenGroup_apply (γ : FundamentalGroup ↥(A p hp) (firstOpenBase p hp)) :
    firstOpenGroup p hp γ =
      circleZ (FundamentalGroup.mapOfEq (firstAxisNormalized p hp).toFun
        ((firstAxisNormalized_fiber p hp 1).trans (one_pow _)) γ) := rfl

theorem secondOpenGroup_apply (γ : FundamentalGroup ↥(B p hp) (secondOpenBase p hp)) :
    secondOpenGroup p hp γ =
      circleZ (FundamentalGroup.mapOfEq (secondAxisNormalized p hp).toFun
        ((secondAxisNormalized_fiber p hp 1).trans (one_pow _)) γ) := rfl

theorem groupEquiv_firstOpen_map (γ : FundamentalGroup ↥(A p hp) (firstOpenBase p hp)) :
    groupEquiv p hp (FundamentalGroup.map (ContinuousMap.subtypeVal (A p hp))
      (firstOpenBase p hp) γ) = CompanionPushout.firstAxis p (firstOpenGroup p hp γ) := by
  have h : GrpCat.ofHom (fromFirst p hp) ≫ (groupIso p hp).hom = GrpCat.ofHom (CompanionPushout.firstAxis p) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (geometricCyclicSquare p hp).isColimit
      (CompanionPushout.isPushout p).isColimit WalkingSpan.left
  have he := DFunLike.congr_fun (congrArg GrpCat.Hom.hom h) (firstOpenGroup p hp γ)
  change groupEquiv p hp (FundamentalGroup.map (includeA p hp) (firstBase p hp)
    ((firstGroup p hp).symm (firstGroup p hp γ))) = _ at he
  rwa [MulEquiv.symm_apply_apply] at he

theorem groupEquiv_secondOpen_map (γ : FundamentalGroup ↥(B p hp) (secondOpenBase p hp)) :
    groupEquiv p hp (FundamentalGroup.map (ContinuousMap.subtypeVal (B p hp))
      (secondOpenBase p hp) γ) = CompanionPushout.secondAxis p (secondOpenGroup p hp γ) := by
  have h : GrpCat.ofHom (fromSecond p hp) ≫ (groupIso p hp).hom = GrpCat.ofHom (CompanionPushout.secondAxis p) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (geometricCyclicSquare p hp).isColimit
      (CompanionPushout.isPushout p).isColimit WalkingSpan.right
  have he := DFunLike.congr_fun (congrArg GrpCat.Hom.hom h) (secondOpenGroup p hp γ)
  change groupEquiv p hp (FundamentalGroup.map (includeB p hp) (secondBase p hp)
    ((secondGroup p hp).symm (secondGroup p hp γ))) = _ at he
  rwa [MulEquiv.symm_apply_apply] at he

end CompanionGeometricPresentation

end ExoticS4.KnotBar.Satellite
