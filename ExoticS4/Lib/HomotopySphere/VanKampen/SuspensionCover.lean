import TauCeti.Topology.Constructions.UnreducedSuspension
import ExoticS4.Lib.HomotopySphere.VanKampen.StableLetterBasis
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.CompactOpen

/-!
# Open regions in an equatorial graph complement

The two polar regions used at X 1493–1496 extend through the complementary
faces, but not through the cones on the graph. Their intersection retains
one component per face. The definitions use the actual suspension quotient.
-/

open Set Topology TauCeti
open scoped unitInterval

noncomputable section
namespace ExoticS4.SuspensionComplement

variable {X : Type*} [TopologicalSpace X]

/-- Cylinder parameters in the northern region (X 1493–1496). -/
def northParameters (F : Set X) : Set (X × I) :=
  {p | (p.2 : ℝ) < 1 ∧ ((p.2 : ℝ) < 1 / 2 ∨ p.1 ∈ F)}

/-- The northern region includes the north pole and extends through the
open faces, omitting the south pole (X 1493–1496). -/
def northRegion (F : Set X) : Set (UnreducedSuspension X) :=
  UnreducedSuspension.mk X '' northParameters F

/-- Exact membership in the northern region, before taking the quotient
(X 1493–1496). -/
theorem mk_mem_northRegion_iff (F : Set X) (x : X) (t : I) :
    UnreducedSuspension.mk X (x, t) ∈ northRegion F ↔ (x, t) ∈ northParameters F := by
  simp only [northRegion, mem_image, Prod.exists, UnreducedSuspension.mk_eq_mk_iff]
  simp only [northParameters, mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, hp, rfl, he⟩
    by_cases hz : b = 0
    · norm_num [hz]
    · simpa only [he hz (fun h => hp.1.ne (congrArg Subtype.val h))] using hp
  · exact fun h => ⟨x, t, h, rfl, fun _ _ => rfl⟩

/-- The quotient preimage is exactly the specified cylinder region
(X 1493–1496). -/
theorem preimage_northRegion (F : Set X) :
    UnreducedSuspension.mk X ⁻¹' northRegion F = northParameters F :=
  Set.ext fun p => mk_mem_northRegion_iff F p.1 p.2

/-- The cylinder region is open when the faces are open (X 1493–1496). -/
theorem isOpen_northParameters {F : Set X} (hF : IsOpen F) :
    IsOpen (northParameters F) :=
  (isOpen_lt (continuous_subtypeVal.comp continuous_snd) continuous_const).inter
    ((isOpen_lt (continuous_subtypeVal.comp continuous_snd) continuous_const).union
      (hF.preimage continuous_fst))

/-- The actual northern region is open in the suspension (X 1493–1496). -/
theorem isOpen_northRegion {F : Set X} (hF : IsOpen F) : IsOpen (northRegion F) :=
  UnreducedSuspension.isQuotientMap_mk.isCoinducing.isOpen_preimage.mp
    (preimage_northRegion F ▸ isOpen_northParameters hF)

/-- The linear contraction of the suspension parameter towards the north
pole (X 1493–1496). -/
def northTime : C(I × I, I) where
  toFun p := ⟨(p.1 : ℝ) * (1 - p.2),
    unitInterval.mul_mem p.1.property (unitInterval.symm p.2).property⟩
  continuous_toFun := by fun_prop

/-- The northern contraction never increases the suspension parameter
(X 1493–1496). -/
theorem northTime_le (t s : I) : (northTime (t, s) : ℝ) ≤ t :=
  mul_le_of_le_one_right (unitInterval.nonneg t) (sub_le_self _ (unitInterval.nonneg s))

omit [TopologicalSpace X] in
/-- Contraction preserves the actual northern cylinder region
(X 1493–1496). -/
theorem northTime_mem {F : Set X} {x : X} {t : I}
    (h : (x, t) ∈ northParameters F) (s : I) :
    (x, northTime (t, s)) ∈ northParameters F :=
  ⟨lt_of_le_of_lt (northTime_le t s) h.1,
    h.2.imp (lt_of_le_of_lt (northTime_le t s)) id⟩

/-- The contraction on the cylinder, with values in the actual northern
region (X 1493–1496). -/
def northCylinderDeformation (F : Set X) :
    C((UnreducedSuspension.mk X ⁻¹' northRegion F) × I, northRegion F) where
  toFun p := ⟨UnreducedSuspension.mk X (p.1.val.1, northTime (p.1.val.2, p.2)),
    (mk_mem_northRegion_iff F _ _).mpr
      (northTime_mem ((mk_mem_northRegion_iff F _ _).mp p.1.property) p.2)⟩
  continuous_toFun := by fun_prop

/-- The cylinder contraction is constant on each quotient fibre
(X 1493–1496). -/
theorem northCylinderDeformation_factors (F : Set X) :
    Function.FactorsThrough (ContinuousMap.curry (northCylinderDeformation F))
      ((northRegion F).restrictPreimage (UnreducedSuspension.mk X)) := by
  intro p q he
  have h := UnreducedSuspension.mk_eq_mk_iff.mp (congrArg Subtype.val he)
  refine ContinuousMap.ext fun s => Subtype.ext ?_
  refine UnreducedSuspension.mk_eq_mk_iff.mpr
    ⟨congrArg (fun t => northTime (t, s)) h.1, ?_⟩
  exact fun hz _ => h.2
    (fun hp => hz (Subtype.ext (by simp [northTime, hp])))
    (fun hp => ((mk_mem_northRegion_iff F _ _).mp p.property).1.ne
      (congrArg Subtype.val hp))

/-- The restricted quotient presentation of the northern region
(X 1493–1496). -/
def northQuotient (F : Set X) :
    C(UnreducedSuspension.mk X ⁻¹' northRegion F, northRegion F) :=
  ⟨(northRegion F).restrictPreimage (UnreducedSuspension.mk X),
    (UnreducedSuspension.mk X).continuous.restrictPreimage⟩

/-- The cylinder contraction descends continuously to the actual northern
region (X 1493–1496). -/
def northDeformation {F : Set X} (hF : IsOpen F) :
    C(I × northRegion F, northRegion F) :=
  ((UnreducedSuspension.isQuotientMap_mk.restrictPreimage_isOpen
    (isOpen_northRegion hF)).lift (f := northQuotient F)
    (ContinuousMap.curry (northCylinderDeformation F))
      (northCylinderDeformation_factors F)).uncurry.comp ⟨Prod.swap, continuous_swap⟩

/-- The descended contraction retains its exact formula on representatives
(X 1493–1496). -/
theorem northDeformation_mk {F : Set X} (hF : IsOpen F)
    (p : UnreducedSuspension.mk X ⁻¹' northRegion F) (s : I) :
    northDeformation hF (s, (northRegion F).restrictPreimage (UnreducedSuspension.mk X) p) =
      northCylinderDeformation F (p, s) :=
  congrArg (fun f => f p s)
    ((UnreducedSuspension.isQuotientMap_mk.restrictPreimage_isOpen
      (isOpen_northRegion hF)).lift_comp (f := northQuotient F)
      (ContinuousMap.curry (northCylinderDeformation F))
        (northCylinderDeformation_factors F))

/-- The contraction starts at the identity (X 1493–1496). -/
theorem northDeformation_zero {F : Set X} (hF : IsOpen F) (z : northRegion F) :
    northDeformation hF (0, z) = z := by
  obtain ⟨p, rfl⟩ := (UnreducedSuspension.isQuotientMap_mk.restrictPreimage_isOpen
    (isOpen_northRegion hF)).surjective z
  rw [northDeformation_mk]
  apply Subtype.ext
  simp [northCylinderDeformation, northTime]

/-- A specified north pole in the open northern region (X 1493–1496). -/
def northPole (F : Set X) (x : X) : northRegion F :=
  ⟨UnreducedSuspension.mk X (x, 0),
    (mk_mem_northRegion_iff F x 0).mpr (by norm_num [northParameters])⟩

/-- The contraction ends at the north pole (X 1493–1496). -/
theorem northDeformation_one {F : Set X} (hF : IsOpen F) (x : X) (z : northRegion F) :
    northDeformation hF (1, z) = northPole F x := by
  obtain ⟨p, rfl⟩ := (UnreducedSuspension.isQuotientMap_mk.restrictPreimage_isOpen
    (isOpen_northRegion hF)).surjective z
  rw [northDeformation_mk]
  apply Subtype.ext
  simp [northCylinderDeformation, northTime, northPole]

/-- The northern region is contractible, by the actual suspension
contraction (X 1493–1496). -/
theorem contractibleSpace_northRegion {F : Set X} (hF : IsOpen F) (x : X) :
    ContractibleSpace (northRegion F) :=
  (contractible_iff_id_nullhomotopic _).mpr
    ⟨northPole F x, ⟨{
      toContinuousMap := northDeformation hF
      map_zero_left := northDeformation_zero hF
      map_one_left := northDeformation_one hF x }⟩⟩

/-- Reflection exchanging the poles of the suspension (X 1493–1496). -/
def reflection : C(UnreducedSuspension X, UnreducedSuspension X) :=
  UnreducedSuspension.lift
    ⟨fun p => UnreducedSuspension.mk X (p.1, unitInterval.symm p.2), by fun_prop⟩
    (fun _ _ => by simp) (fun _ _ => by simp)

@[simp] theorem reflection_mk (x : X) (t : I) :
    reflection (UnreducedSuspension.mk X (x, t)) =
      UnreducedSuspension.mk X (x, unitInterval.symm t) := rfl

/-- Reflection is an involution (X 1493–1496). -/
theorem reflection_involutive : Function.Involutive (reflection (X := X)) :=
  UnreducedSuspension.induction fun ⟨x, t⟩ => by simp only [reflection_mk, unitInterval.symm_symm]

/-- Pole reflection is a homeomorphism of the actual suspension
(X 1493–1496). -/
def reflectionHomeomorph : UnreducedSuspension X ≃ₜ UnreducedSuspension X where
  toFun := reflection
  invFun := reflection
  left_inv := reflection_involutive
  right_inv := reflection_involutive
  continuous_toFun := reflection.continuous
  continuous_invFun := reflection.continuous

/-- The southern open region is the reflection of the northern one
(X 1493–1496). -/
def southRegion (F : Set X) : Set (UnreducedSuspension X) :=
  reflection ⁻¹' northRegion F

/-- The southern region is open (X 1493–1496). -/
theorem isOpen_southRegion {F : Set X} (hF : IsOpen F) : IsOpen (southRegion F) :=
  (isOpen_northRegion hF).preimage reflection.continuous

/-- Reflection identifies the southern and northern regions
(X 1493–1496). -/
def southNorthHomeomorph (F : Set X) : southRegion F ≃ₜ northRegion F :=
  reflectionHomeomorph.subtype fun _ => Iff.rfl

/-- The southern region is contractible as well (X 1493–1496). -/
theorem contractibleSpace_southRegion {F : Set X} (hF : IsOpen F) (x : X) :
    ContractibleSpace (southRegion F) :=
  let := contractibleSpace_northRegion hF x
  (southNorthHomeomorph F).contractibleSpace

/-- Exact membership in the southern region (X 1493–1496). -/
theorem mk_mem_southRegion_iff (F : Set X) (x : X) (t : I) :
    UnreducedSuspension.mk X (x, t) ∈ southRegion F ↔
      0 < (t : ℝ) ∧ (1 / 2 < (t : ℝ) ∨ x ∈ F) := by
  simp only [southRegion, mem_preimage, reflection_mk, mk_mem_northRegion_iff,
    northParameters, mem_ofPred_eq, unitInterval.coe_symm_eq]
  grind

/-- The open cylinder through one face, omitting both poles
(X 1493–1496). -/
def faceRegion (A : Set X) : Set (UnreducedSuspension X) :=
  UnreducedSuspension.mk X '' {p | p.1 ∈ A ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}

/-- The cylinder through a face has unique interior coordinates
(X 1493–1496). -/
theorem mk_mem_faceRegion_iff (A : Set X) (x : X) (t : I) :
    UnreducedSuspension.mk X (x, t) ∈ faceRegion A ↔
      x ∈ A ∧ 0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
  simp only [faceRegion, mem_image, Prod.exists, mem_ofPred_eq,
    UnreducedSuspension.mk_eq_mk_iff]
  constructor
  · rintro ⟨a, b, hp, rfl, he⟩
    exact ⟨he (fun h => hp.2.1.ne' (congrArg Subtype.val h))
      (fun h => hp.2.2.ne (congrArg Subtype.val h)) ▸ hp.1, hp.2⟩
  · exact fun h => ⟨x, t, h, rfl, fun _ _ => rfl⟩

/-- The preimage of the face cylinder is its interior parameter domain
(X 1493–1496). -/
theorem preimage_faceRegion (A : Set X) :
    UnreducedSuspension.mk X ⁻¹' faceRegion A =
      {p | p.1 ∈ A ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} :=
  Set.ext fun p => mk_mem_faceRegion_iff A p.1 p.2

/-- Every face cylinder is open when the face is open (X 1493–1496). -/
theorem isOpen_faceRegion {A : Set X} (hA : IsOpen A) : IsOpen (faceRegion A) := by
  apply UnreducedSuspension.isQuotientMap_mk.isCoinducing.isOpen_preimage.mp
  rw [preimage_faceRegion]
  have ht : Continuous (fun p : X × I => (p.2 : ℝ)) := by fun_prop
  exact (hA.preimage continuous_fst).inter
    ((isOpen_lt (continuous_const (y := (0 : ℝ))) ht).inter
      (isOpen_lt ht (continuous_const (y := (1 : ℝ)))))

/-- The two polar regions intersect exactly in the open face cylinders
(X 1493–1496). -/
theorem northRegion_inter_southRegion (F : Set X) :
    northRegion F ∩ southRegion F = faceRegion F := by
  apply Set.ext
  intro z
  induction z using UnreducedSuspension.induction with
  | h p =>
    rcases p with ⟨x, t⟩
    simp only [mem_inter_iff, mk_mem_northRegion_iff, mk_mem_southRegion_iff,
      mk_mem_faceRegion_iff, northParameters, mem_ofPred_eq]
    grind

/-- Union membership omits exactly the excluded equatorial points
(X 1493–1496). -/
theorem mk_mem_union_iff (F : Set X) (x : X) (t : I) :
    UnreducedSuspension.mk X (x, t) ∈ northRegion F ∪ southRegion F ↔
      (t : ℝ) ≠ 1 / 2 ∨ x ∈ F := by
  simp only [mem_union, mk_mem_northRegion_iff, mk_mem_southRegion_iff,
    northParameters, mem_ofPred_eq]
  grind [unitInterval.nonneg t, unitInterval.le_one t]

end ExoticS4.SuspensionComplement
