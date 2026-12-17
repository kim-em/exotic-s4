import ExoticS4.Lib.HomotopySphere.VanKampen.SuspensionCover
import Mathlib.Analysis.Convex.Contractible

/-!
# Product coordinates on suspension face cylinders

The overlap components of the polar cover at X 1493–1496 are actual
products of the open faces with an open interval.
-/

open Set Topology TauCeti
open scoped unitInterval

noncomputable section
namespace ExoticS4.SuspensionComplement

variable {X : Type*} [TopologicalSpace X]

/-- Interior cylinder coordinates before the suspension quotient
(X 1493–1496). -/
def faceParameterHomeomorph (A : Set X) :
    (UnreducedSuspension.mk X ⁻¹' faceRegion A) ≃ₜ A × Ioo (0 : ℝ) 1 where
  toFun p :=
    (⟨p.val.1, ((mk_mem_faceRegion_iff A _ _).mp p.property).1⟩,
      ⟨p.val.2, ((mk_mem_faceRegion_iff A _ _).mp p.property).2⟩)
  invFun p :=
    ⟨(p.1.val, ⟨p.2.val, p.2.property.1.le, p.2.property.2.le⟩),
      (mk_mem_faceRegion_iff A _ _).mpr ⟨p.1.property, p.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The quotient map restricted to a face cylinder (X 1493–1496). -/
def faceQuotient (A : Set X) :
    C(UnreducedSuspension.mk X ⁻¹' faceRegion A, faceRegion A) :=
  ⟨(faceRegion A).restrictPreimage (UnreducedSuspension.mk X),
    (UnreducedSuspension.mk X).continuous.restrictPreimage⟩

/-- No identifications remain inside a face cylinder (X 1493–1496). -/
theorem faceQuotient_injective (A : Set X) : Function.Injective (faceQuotient A) := by
  intro p q he
  have h := UnreducedSuspension.mk_eq_mk_iff.mp (congrArg Subtype.val he)
  have hp := ((mk_mem_faceRegion_iff A _ _).mp p.property).2
  exact Subtype.ext (Prod.ext
    (h.2 (fun he => hp.1.ne' (congrArg Subtype.val he))
      (fun he => hp.2.ne (congrArg Subtype.val he))) h.1)

/-- The restricted quotient is a homeomorphism onto the face cylinder
(X 1493–1496). -/
def faceQuotientHomeomorph {A : Set X} (hA : IsOpen A) :
    (UnreducedSuspension.mk X ⁻¹' faceRegion A) ≃ₜ faceRegion A :=
  IsHomeomorph.homeomorph (faceQuotient A) {
    continuous := (faceQuotient A).continuous
    isOpenMap := (UnreducedSuspension.isQuotientMap_mk.restrictPreimage_isOpen
      (isOpen_faceRegion hA)).isCoinducing.isOpenMap_of_injective (faceQuotient_injective A)
    bijective := ⟨faceQuotient_injective A,
      (UnreducedSuspension.isQuotientMap_mk.restrictPreimage_isOpen
        (isOpen_faceRegion hA)).surjective⟩ }

/-- Actual face cylinders have the expected product coordinates
(X 1493–1496). -/
def faceRegionHomeomorph {A : Set X} (hA : IsOpen A) :
    faceRegion A ≃ₜ A × Ioo (0 : ℝ) 1 :=
  (faceQuotientHomeomorph hA).symm.trans (faceParameterHomeomorph A)

/-- A contractible open face gives a contractible overlap component
(X 1493–1496). -/
theorem contractibleSpace_faceRegion {A : Set X} (hA : IsOpen A)
    [ContractibleSpace A] : ContractibleSpace (faceRegion A) :=
  let : ContractibleSpace (Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace (nonempty_Ioo.mpr zero_lt_one)
  (faceRegionHomeomorph hA).contractibleSpace

end ExoticS4.SuspensionComplement
