import ExoticS4.Paper.Manifold.CompanionCliffordCollar
import ExoticS4.Paper.Manifold.ClosedPatchRetraction

/-!
# The two solid-torus axes of the geometric companion complement

The deleted curve is in the common frontier of the Clifford splitting. Each
closed side of the complement retracts radially to its original solid-torus
axis, and the marking on the shared annulus reads the powers associated with
the two angular coordinates of X l.980–1006.
-/

noncomputable section

open TauCeti Metric Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.Satellite

/-- The round companion sphere with the actual smooth companion curve removed. -/
abbrev CompanionComplement (p : ℕ) (hp : Odd p) :=
  ↥((range (companionKnot p hp))ᶜ : Set CompanionSphere)

private def firstSolidTorus : Set CompanionSphere :=
  {x | ‖(companionComplexCoordinates x).2‖ ≤ ‖(companionComplexCoordinates x).1‖}

private def secondSolidTorus : Set CompanionSphere :=
  {x | ‖(companionComplexCoordinates x).1‖ ≤ ‖(companionComplexCoordinates x).2‖}

/-- The closed side with the first complex circle as its axis. -/
def companionFirstSide (p : ℕ) (hp : Odd p) : Set (CompanionComplement p hp) :=
  Subtype.val ⁻¹' firstSolidTorus

/-- The closed side with the second complex circle as its axis. -/
def companionSecondSide (p : ℕ) (hp : Odd p) : Set (CompanionComplement p hp) :=
  Subtype.val ⁻¹' secondSolidTorus

theorem isClosed_companionFirstSide (p : ℕ) (hp : Odd p) : IsClosed (companionFirstSide p hp) := by
  apply IsClosed.preimage continuous_subtypeVal
  exact isClosed_le companionComplexCoordinates.continuous.snd.norm
    companionComplexCoordinates.continuous.fst.norm

theorem isClosed_companionSecondSide (p : ℕ) (hp : Odd p) : IsClosed (companionSecondSide p hp) := by
  apply IsClosed.preimage continuous_subtypeVal
  exact isClosed_le companionComplexCoordinates.continuous.fst.norm
    companionComplexCoordinates.continuous.snd.norm

theorem companionSides_cover (p : ℕ) (hp : Odd p) :
    companionFirstSide p hp ∪ companionSecondSide p hp = univ :=
  eq_univ_of_forall fun x ↦ le_total ‖(companionComplexCoordinates x).2‖
    ‖(companionComplexCoordinates x).1‖

theorem companionSide_inter_iff (p : ℕ) (hp : Odd p) (x : CompanionComplement p hp) :
    x ∈ companionFirstSide p hp ∩ companionSecondSide p hp ↔ (x : CompanionSphere) ∈
      range cliffordPoint := by
  rw [mem_range_cliffordPoint_iff]
  change (‖(companionComplexCoordinates x).2‖ ≤ ‖(companionComplexCoordinates x).1‖ ∧
    ‖(companionComplexCoordinates x).1‖ ≤ ‖(companionComplexCoordinates x).2‖) ↔ _
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

private def productSphereCoordinates :
    CompanionSphere ≃ₜ ↥(sphere (0 : WithLp 2 (ℂ × ℂ)) 1) :=
  complexProdToEuclideanFour.symm.toHomeomorph.subtype fun x ↦ by
    change x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔
      complexProdToEuclideanFour.symm x ∈ sphere (0 : WithLp 2 (ℂ × ℂ)) 1
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm,
      complexProdToEuclideanFour.symm.norm_map]

private abbrev Disc := ↥(closedBall (0 : ℂ) 1)

private def firstSolidTorusChart : firstSolidTorus ≃ₜ Disc × Circle :=
  (productSphereCoordinates.subtype fun _ ↦ Iff.rfl).trans
    ((sphereProdSndLeHomeomorph ℂ ℂ).trans (Homeomorph.prodComm Circle Disc))

private def secondSolidTorusChart : secondSolidTorus ≃ₜ Disc × Circle :=
  (productSphereCoordinates.subtype fun _ ↦ Iff.rfl).trans (sphereProdFstLeHomeomorph ℂ ℂ)

private theorem firstSolidTorusChart_disc_boundary (x : firstSolidTorus) :
    ‖(firstSolidTorusChart x).1.val‖ = 1 ↔ (x : CompanionSphere) ∈ range cliffordPoint := by
  rw [mem_range_cliffordPoint_iff]
  exact norm_sphereProdSndLeHomeomorph_snd_eq_one_iff _

private theorem secondSolidTorusChart_disc_boundary (x : secondSolidTorus) :
    ‖(secondSolidTorusChart x).1.val‖ = 1 ↔ (x : CompanionSphere) ∈ range cliffordPoint := by
  rw [mem_range_cliffordPoint_iff]
  exact norm_sphereProdFstLeHomeomorph_fst_eq_one_iff _

private def swapSubtypes (A B : Set CompanionSphere) :
    ↥(Subtype.val ⁻¹' A : Set B) ≃ₜ ↥(Subtype.val ⁻¹' B : Set A) where
  toFun x := ⟨⟨x.val.val, x.property⟩, x.val.property⟩
  invFun x := ⟨⟨x.val.val, x.property⟩, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _ |>.subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _ |>.subtype_mk _

private def deletedOnBoundary {A : Set CompanionSphere} (e : A ≃ₜ Disc × Circle)
    (p : ℕ) (hp : Odd p) : Set (Disc × Circle) :=
  {q | ((e.symm q).val : CompanionSphere) ∈ range (companionKnot p hp)}

private theorem deletedOnBoundary_norm {A : Set CompanionSphere} (e : A ≃ₜ Disc × Circle)
    (he : ∀ x : A, ‖(e x).1.val‖ = 1 ↔ (x : CompanionSphere) ∈ range cliffordPoint)
    (p : ℕ) (hp : Odd p) (q : Disc × Circle) (hq : q ∈ deletedOnBoundary e p hp) :
    ‖q.1.val‖ = 1 := by
  rw [← e.apply_symm_apply q, he]
  obtain ⟨z, hz⟩ := hq
  exact ⟨(z ^ (2 : ℕ), z ^ p), (cliffordPoint_knot p hp z).trans hz⟩

private def cutSolidTorusChart {A : Set CompanionSphere} (e : A ≃ₜ Disc × Circle)
    (p : ℕ) (hp : Odd p) :
    ↥(Subtype.val ⁻¹' A : Set (CompanionComplement p hp)) ≃ₜ
      ↥((deletedOnBoundary e p hp)ᶜ : Set (Disc × Circle)) :=
  (swapSubtypes A ((range (companionKnot p hp))ᶜ)).trans
    (e.subtype fun x ↦ by
      change x.val ∉ range (companionKnot p hp) ↔ (e.symm (e x)).val ∉ range (companionKnot p hp)
      rw [e.symm_apply_apply])

private def discShrink (t : I) (x : Disc) : Disc :=
  ⟨(1 - (t : ℝ)) • x.val, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by unit_interval)]
    have hx := mem_closedBall_zero_iff.mp x.property
    nlinarith [mul_nonneg t.property.1 (norm_nonneg x.val)]⟩

private theorem discShrink_norm_lt (t : I) (ht : t ≠ 0) (x : Disc) :
    ‖(discShrink t x).val‖ < 1 := by
  change ‖(1 - (t : ℝ)) • x.val‖ < 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by unit_interval)]
  have hx := mem_closedBall_zero_iff.mp x.property
  have htpos : 0 < (t : ℝ) := t.property.1.lt_of_ne' (fun h ↦ ht (Subtype.ext h))
  exact (mul_le_of_le_one_right (by unit_interval) hx).trans_lt (by linarith)

private abbrev discZero : Disc := ⟨0, by simp⟩

private def puncturedSolidTorusAxis (K : Set (Disc × Circle))
    (hK : ∀ x ∈ K, ‖x.1.val‖ = 1) : ContinuousMap.HomotopyEquiv ↥Kᶜ Circle where
  toFun := ⟨fun x ↦ x.val.2, continuous_snd.comp continuous_subtypeVal⟩
  invFun := ⟨fun z ↦ ⟨(discZero, z), fun h ↦ by simpa using hK _ h⟩, by
    exact (continuous_const.prodMk continuous_id).subtype_mk _⟩
  left_inv := by
    apply ContinuousMap.Homotopic.symm
    let H (q : I × ↥Kᶜ) : ↥Kᶜ :=
      ⟨(discShrink q.1 q.2.val.1, q.2.val.2), by
        by_cases ht : q.1 = 0
        · have hz : discShrink q.1 q.2.val.1 = q.2.val.1 := by
            apply Subtype.ext
            simp [discShrink, ht]
          rw [hz]
          exact q.2.property
        · exact fun h ↦ (discShrink_norm_lt q.1 ht q.2.val.1).ne (hK _ h)⟩
    refine ⟨{ toContinuousMap := ⟨H, ?_⟩, map_zero_left := ?_, map_one_left := ?_ }⟩
    · have hcont : Continuous fun q : I × ↥Kᶜ ↦ (1 - (q.1 : ℝ)) • q.2.val.1.val := by
        fun_prop
      exact ((hcont.subtype_mk _).prodMk (by fun_prop : Continuous fun q : I × ↥Kᶜ ↦ q.2.val.2)).subtype_mk _
    · intro x
      apply Subtype.ext
      exact Prod.ext (Subtype.ext (by simp [H, discShrink])) rfl
    · intro x
      apply Subtype.ext
      exact Prod.ext (Subtype.ext (by simp [H, discShrink])) rfl
  right_inv := by
    rw [show (ContinuousMap.mk (fun (x : ↥Kᶜ) ↦ x.val.2)
      (continuous_snd.comp continuous_subtypeVal)).comp _ = ContinuousMap.id Circle by rfl]

/-- Homotopy equivalence of the first closed side with its original first complex axis. -/
def companionFirstSideAxis (p : ℕ) (hp : Odd p) :
    ContinuousMap.HomotopyEquiv (companionFirstSide p hp) Circle :=
  (cutSolidTorusChart firstSolidTorusChart p hp).toHomotopyEquiv.trans
    (puncturedSolidTorusAxis _ (deletedOnBoundary_norm _
      firstSolidTorusChart_disc_boundary p hp))

/-- Homotopy equivalence of the second closed side with its original second complex axis. -/
def companionSecondSideAxis (p : ℕ) (hp : Odd p) :
    ContinuousMap.HomotopyEquiv (companionSecondSide p hp) Circle :=
  (cutSolidTorusChart secondSolidTorusChart p hp).toHomotopyEquiv.trans
    (puncturedSolidTorusAxis _ (deletedOnBoundary_norm _
      secondSolidTorusChart_disc_boundary p hp))


/-- The open overlap patch, now regarded as a subset of the actual complement. -/
def companionOverlapPatch (p : ℕ) (hp : Odd p) : Set (CompanionComplement p hp) :=
  Subtype.val ⁻¹' companionAnnulusPatch p hp

theorem isOpen_companionOverlapPatch (p : ℕ) (hp : Odd p) :
    IsOpen (companionOverlapPatch p hp) :=
  (isOpen_companionAnnulusPatch p hp).preimage continuous_subtypeVal

theorem companionSide_inter_subset_patch (p : ℕ) (hp : Odd p) :
    companionFirstSide p hp ∩ companionSecondSide p hp ⊆ companionOverlapPatch p hp :=
  fun ⦃x⦄ hx ↦ companionAnnulus_subset_patch p hp ⟨(companionSide_inter_iff p hp x).mp hx, x.property⟩

private abbrev Radius := Ioo (0 : ℝ) 1

private def patchSubtypeEquiv (p : ℕ) (hp : Odd p) :
    companionAnnulusPatch p hp ≃ₜ companionOverlapPatch p hp where
  toFun x := ⟨⟨x.val, companionAnnulusPatch_subset_complement p hp x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

/-- The open overlap has the marked annulus as its central slice. -/
def companionOverlapChart (p : ℕ) (hp : Odd p) :
    CompanionAnnulus × Radius ≃ₜ companionOverlapPatch p hp :=
  (companionAnnulusCollar p hp).trans (patchSubtypeEquiv p hp)

theorem companionOverlapChart_val_cliffordRadius (p : ℕ) (hp : Odd p) (a : CompanionAnnulus) :
    ((companionOverlapChart p hp (a, cliffordRadius)).val : CompanionSphere) =
      (companionAnnulusChart p hp a : CompanionSphere) :=
  companionAnnulusCollar_cliffordRadius p hp a

private theorem patchCoordinate_norm_fst (p : ℕ) (hp : Odd p) (a : CompanionAnnulus) (r : Radius) :
    ‖(companionComplexCoordinates
      ((companionOverlapChart p hp (a, r)).val : CompanionSphere)).1‖ = (r : ℝ) := by
  change ‖(companionComplexCoordinates (companionRadialChart (_, r) : CompanionSphere)).1‖ = _
  rw [companionRadialChart_coordinates]
  simp [abs_of_pos r.property.1]

theorem companionOverlapChart_mem_inter_iff (p : ℕ) (hp : Odd p) (a : CompanionAnnulus)
    (r : Radius) : (companionOverlapChart p hp (a, r)).val ∈
      companionFirstSide p hp ∩ companionSecondSide p hp ↔ r = cliffordRadius := by
  constructor
  · intro hx
    let x := (companionOverlapChart p hp (a, r)).val
    obtain ⟨q, hq⟩ := (companionSide_inter_iff p hp x).mp hx
    have hh := congrArg (fun y : CompanionSphere ↦ ‖(companionComplexCoordinates y).1‖) hq
    change ‖(companionComplexCoordinates (cliffordPoint q)).1‖ =
      ‖(companionComplexCoordinates (x : CompanionSphere)).1‖ at hh
    rw [companionComplexCoordinates_cliffordPoint, patchCoordinate_norm_fst] at hh
    apply Subtype.ext
    simpa [abs_of_pos cliffordRadius.property.1] using hh.symm
  · rintro rfl
    apply (companionSide_inter_iff p hp _).mpr
    rw [companionOverlapChart_val_cliffordRadius]
    exact (companionAnnulusChart p hp a).property.1

private def interpolateRadius (t : I) (r : Radius) : Radius :=
  ⟨(1 - (t : ℝ)) * r.val + t.val * cliffordRadius.val, by
    have h := r.property
    have hc := cliffordRadius.property
    have ht := t.property
    constructor
    · nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr (min_le_right r.val cliffordRadius.val)),
        mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr (min_le_left r.val cliffordRadius.val)),
        lt_min h.1 hc.1]
    · nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr (le_max_right r.val cliffordRadius.val)),
        mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr (le_max_left r.val cliffordRadius.val)),
        max_lt h.2 hc.2]⟩

private def overlapProductTrack :
    C(I × (CompanionAnnulus × Radius), CompanionAnnulus × Radius) :=
  ⟨fun q ↦ (q.2.1, interpolateRadius q.1 q.2.2), by
    apply Continuous.prodMk (by fun_prop)
    apply Continuous.subtype_mk
    change Continuous fun q : I × (CompanionAnnulus × Radius) ↦
      (1 - (q.1 : ℝ)) * q.2.2.val + q.1.val * cliffordRadius.val
    fun_prop⟩

private def overlapTrack (p : ℕ) (hp : Odd p) :
    C(I × ↥(companionOverlapPatch p hp), ↥(companionOverlapPatch p hp)) :=
  (companionOverlapChart p hp).toContinuousMap.comp
    (overlapProductTrack.comp (ContinuousMap.id I |>.prodMap
      (companionOverlapChart p hp).symm.toContinuousMap))

private theorem overlapTrack_map (p : ℕ) (hp : Odd p) (t : I) (a : CompanionAnnulus)
    (r : Radius) : overlapTrack p hp (t, companionOverlapChart p hp (a, r)) =
      companionOverlapChart p hp (a, interpolateRadius t r) := by
  change companionOverlapChart p hp (overlapProductTrack
    (t, (companionOverlapChart p hp).symm (companionOverlapChart p hp (a, r)))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

private theorem overlapTrack_zero (p : ℕ) (hp : Odd p) (x : companionOverlapPatch p hp) :
    overlapTrack p hp (0, x) = x := by
  obtain ⟨⟨a, r⟩, rfl⟩ := (companionOverlapChart p hp).surjective x
  rw [overlapTrack_map, show interpolateRadius 0 r = r by apply Subtype.ext; simp [interpolateRadius]]

private theorem overlapTrack_one (p : ℕ) (hp : Odd p) (x : companionOverlapPatch p hp) :
    (overlapTrack p hp (1, x)).val ∈ companionFirstSide p hp ∩ companionSecondSide p hp := by
  obtain ⟨⟨a, r⟩, rfl⟩ := (companionOverlapChart p hp).surjective x
  rw [overlapTrack_map, companionOverlapChart_mem_inter_iff]
  apply Subtype.ext
  simp [interpolateRadius]

private theorem overlapTrack_fix (p : ℕ) (hp : Odd p) (t : I) (x : companionOverlapPatch p hp)
    (hx : x.val ∈ companionFirstSide p hp ∩ companionSecondSide p hp) :
    overlapTrack p hp (t, x) = x := by
  obtain ⟨⟨a, r⟩, rfl⟩ := (companionOverlapChart p hp).surjective x
  rw [companionOverlapChart_mem_inter_iff] at hx
  subst r
  rw [overlapTrack_map]
  congr 2
  apply Subtype.ext
  change (1 - (t : ℝ)) * cliffordRadius.val + t.val * cliffordRadius.val = cliffordRadius.val
  ring

/-- The first open Heegaard piece retracts onto the first punctured solid torus. -/
def companionFirstOpenSideEquiv (p : ℕ) (hp : Odd p) :
    ContinuousMap.HomotopyEquiv (companionFirstSide p hp)
      (ClosedPatches.neighborhood (companionSecondSide p hp) (companionOverlapPatch p hp)) :=
  ClosedPatches.inclusionHomotopyEquiv (isClosed_companionFirstSide p hp)
    (isClosed_companionSecondSide p hp) (companionSides_cover p hp)
    (companionSide_inter_subset_patch p hp) (overlapTrack p hp)
    (overlapTrack_zero p hp) (overlapTrack_one p hp) (overlapTrack_fix p hp)

/-- The second open Heegaard piece retracts onto the second punctured solid torus. -/
def companionSecondOpenSideEquiv (p : ℕ) (hp : Odd p) :
    ContinuousMap.HomotopyEquiv (companionSecondSide p hp)
      (ClosedPatches.neighborhood (companionFirstSide p hp) (companionOverlapPatch p hp)) :=
  ClosedPatches.inclusionHomotopyEquiv (isClosed_companionSecondSide p hp)
    (isClosed_companionFirstSide p hp) (by rw [union_comm, companionSides_cover])
    (by rw [inter_comm]; exact companionSide_inter_subset_patch p hp) (overlapTrack p hp)
    (overlapTrack_zero p hp) (by simpa only [inter_comm] using overlapTrack_one p hp)
    (fun t x hx ↦ overlapTrack_fix p hp t x ⟨hx.2, hx.1⟩)


/-- The two open pieces of the companion's Clifford splitting cover its complement. -/
theorem companionOpenSides_cover (p : ℕ) (hp : Odd p) :
    ClosedPatches.neighborhood (companionSecondSide p hp) (companionOverlapPatch p hp) ∪
      ClosedPatches.neighborhood (companionFirstSide p hp) (companionOverlapPatch p hp) = univ :=
  ClosedPatches.neighborhoods_cover (companionSide_inter_subset_patch p hp)

/-- Their common open region is the actual marked radial annulus patch. -/
theorem companionOpenSides_inter (p : ℕ) (hp : Odd p) :
    ClosedPatches.neighborhood (companionSecondSide p hp) (companionOverlapPatch p hp) ∩
      ClosedPatches.neighborhood (companionFirstSide p hp) (companionOverlapPatch p hp) =
      companionOverlapPatch p hp :=
  ClosedPatches.neighborhoods_intersection (companionSides_cover p hp)

/-- The marked central annulus considered as a subspace of the first closed side. -/
def companionFirstAnnulusIn (p : ℕ) (hp : Odd p) : C(CompanionAnnulus, companionFirstSide p hp) :=
  ⟨fun a ↦ ⟨(companionOverlapChart p hp (a, cliffordRadius)).val,
    ((companionOverlapChart_mem_inter_iff p hp a cliffordRadius).2 rfl).1⟩,
    (continuous_subtypeVal.comp ((companionOverlapChart p hp).continuous.comp
      (continuous_id.prodMk continuous_const))).subtype_mk _⟩

/-- The marked central annulus considered as a subspace of the second closed side. -/
def companionSecondAnnulusIn (p : ℕ) (hp : Odd p) : C(CompanionAnnulus, companionSecondSide p hp) :=
  ⟨fun a ↦ ⟨(companionOverlapChart p hp (a, cliffordRadius)).val,
    ((companionOverlapChart_mem_inter_iff p hp a cliffordRadius).2 rfl).2⟩,
    (continuous_subtypeVal.comp ((companionOverlapChart p hp).continuous.comp
      (continuous_id.prodMk continuous_const))).subtype_mk _⟩

/-- On the marked central annulus, retracting to the first axis reads the physical degree two. -/
theorem companionFirstSideAxis_annulus (p : ℕ) (hp : Odd p) (a : CompanionAnnulus) :
    companionFirstSideAxis p hp (companionFirstAnnulusIn p hp a) = a.1 ^ (2 : ℕ) * a.2.val⁻¹ := by
  apply Circle.ext
  let z : Circle := a.1 ^ (2 : ℕ) * a.2.val⁻¹
  let w : Circle := a.1 ^ p * a.2.val ^ (-(p / 2 : ℕ) : ℤ)
  let x := ((companionFirstAnnulusIn p hp a).val : CompanionSphere)
  have h : companionComplexCoordinates x =
      ((cliffordRadius : ℝ) • (z : ℂ), (cliffordRadius : ℝ) • (w : ℂ)) := by
    change companionComplexCoordinates ((companionOverlapChart p hp (a, cliffordRadius)).val :
      CompanionSphere) = _
    rw [companionOverlapChart_val_cliffordRadius, companionAnnulusChart_fiber,
      companionComplexCoordinates_cliffordPoint]
  have hc : ‖(companionComplexCoordinates x).1‖ = cliffordRadius.val := by
    rw [h]
    simp [abs_of_pos cliffordRadius.property.1]
  change ‖(companionComplexCoordinates x).1‖⁻¹ • (companionComplexCoordinates x).1 = (z : ℂ)
  rw [hc, h]
  exact inv_smul_smul₀ cliffordRadius.property.1.ne' _

/-- On the marked central annulus, retracting to the second axis reads the physical degree p. -/
theorem companionSecondSideAxis_annulus (p : ℕ) (hp : Odd p) (a : CompanionAnnulus) :
    companionSecondSideAxis p hp (companionSecondAnnulusIn p hp a) =
      a.1 ^ p * a.2.val ^ (-(p / 2 : ℕ) : ℤ) := by
  apply Circle.ext
  let z : Circle := a.1 ^ (2 : ℕ) * a.2.val⁻¹
  let w : Circle := a.1 ^ p * a.2.val ^ (-(p / 2 : ℕ) : ℤ)
  let x := ((companionSecondAnnulusIn p hp a).val : CompanionSphere)
  have h : companionComplexCoordinates x =
      ((cliffordRadius : ℝ) • (z : ℂ), (cliffordRadius : ℝ) • (w : ℂ)) := by
    change companionComplexCoordinates ((companionOverlapChart p hp (a, cliffordRadius)).val :
      CompanionSphere) = _
    rw [companionOverlapChart_val_cliffordRadius, companionAnnulusChart_fiber,
      companionComplexCoordinates_cliffordPoint]
  have hc : ‖(companionComplexCoordinates x).2‖ = cliffordRadius.val := by
    rw [h]
    simp [abs_of_pos cliffordRadius.property.1]
  change ‖(companionComplexCoordinates x).2‖⁻¹ • (companionComplexCoordinates x).2 = (w : ℂ)
  rw [hc, h]
  exact inv_smul_smul₀ cliffordRadius.property.1.ne' _

/-- The homotopy equivalence of the first open piece with the first complex circle. -/
def companionFirstOpenSideAxis (p : ℕ) (hp : Odd p) :
    ContinuousMap.HomotopyEquiv
      (ClosedPatches.neighborhood (companionSecondSide p hp) (companionOverlapPatch p hp)) Circle :=
  (companionFirstOpenSideEquiv p hp).symm.trans (companionFirstSideAxis p hp)

/-- The homotopy equivalence of the second open piece with the second complex circle. -/
def companionSecondOpenSideAxis (p : ℕ) (hp : Odd p) :
    ContinuousMap.HomotopyEquiv
      (ClosedPatches.neighborhood (companionFirstSide p hp) (companionOverlapPatch p hp)) Circle :=
  (companionSecondOpenSideEquiv p hp).symm.trans (companionSecondSideAxis p hp)

theorem companionFirstOpenSideAxis_annulus (p : ℕ) (hp : Odd p) (a : CompanionAnnulus) :
    companionFirstOpenSideAxis p hp
      (companionFirstOpenSideEquiv p hp (companionFirstAnnulusIn p hp a)) =
        a.1 ^ (2 : ℕ) * a.2.val⁻¹ := by
  change companionFirstSideAxis p hp ((companionFirstOpenSideEquiv p hp).invFun
    (companionFirstOpenSideEquiv p hp (companionFirstAnnulusIn p hp a))) = _
  rw [show (companionFirstOpenSideEquiv p hp).invFun
    (companionFirstOpenSideEquiv p hp (companionFirstAnnulusIn p hp a)) =
      companionFirstAnnulusIn p hp a from ClosedPatches.inclusionHomotopyEquiv_invFun_inclusion
        _ _ _ _ _ _ _ _ _]
  exact companionFirstSideAxis_annulus p hp a

theorem companionSecondOpenSideAxis_annulus (p : ℕ) (hp : Odd p) (a : CompanionAnnulus) :
    companionSecondOpenSideAxis p hp
      (companionSecondOpenSideEquiv p hp (companionSecondAnnulusIn p hp a)) =
        a.1 ^ p * a.2.val ^ (-(p / 2 : ℕ) : ℤ) := by
  change companionSecondSideAxis p hp ((companionSecondOpenSideEquiv p hp).invFun
    (companionSecondOpenSideEquiv p hp (companionSecondAnnulusIn p hp a))) = _
  rw [show (companionSecondOpenSideEquiv p hp).invFun
    (companionSecondOpenSideEquiv p hp (companionSecondAnnulusIn p hp a)) =
      companionSecondAnnulusIn p hp a from ClosedPatches.inclusionHomotopyEquiv_invFun_inclusion
        _ _ _ _ _ _ _ _ _]
  exact companionSecondSideAxis_annulus p hp a

end ExoticS4.KnotBar.Satellite
