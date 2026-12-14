import ExoticS4.Paper.Manifold.PlanarHandlebodyLowerCuffWords

/-! # Reflection exchanging the planar pages

For the proposed smooth-solid implementation of X 1489–1496, complex
conjugation exchanges the planar pages while retaining the vertical
coordinate. The central region and basepoint are reflected as well.
-/

open TauCeti Set Topology Function
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.KnotBar.PlanarHandlebody

local instance (g : ℕ) : ContractibleSpace (cutClosedHandles g).core :=
  contractible_solidCore g

/-- The planar defining function is invariant under reflection
(X 1489–1496). -/
theorem planar_conj (g : ℕ) (z : ℂ) : planar g (starRingEnd ℂ z) = planar g z := by
  have hn (i : Fin g) : ‖starRingEnd ℂ z - holeCenter i‖ = ‖z - holeCenter i‖ := by
    rw [show starRingEnd ℂ z - holeCenter i = starRingEnd ℂ (z - holeCenter i) from by
      rw [map_sub, show starRingEnd ℂ (holeCenter i) = holeCenter i from
        RCLike.conj_ofReal _], Complex.norm_conj]
  simp only [planar, polynomial, outerFactor, holeFactor, Complex.norm_conj, hn]

/-- Reflection of the entire smooth solid, retaining height
(X 1489–1496). -/
def pageReflection (g : ℕ) : Solid g ≃ₜ Solid g where
  toFun x := ⟨(starRingEnd ℂ x.val.1, x.val.2), by
    simpa only [Solid, mem_ofPred_eq, equation, planar_conj] using x.property⟩
  invFun x := ⟨(starRingEnd ℂ x.val.1, x.val.2), by
    simpa only [Solid, mem_ofPred_eq, equation, planar_conj] using x.property⟩
  left_inv x := Subtype.ext (Prod.ext (Complex.conj_conj _) rfl)
  right_inv x := Subtype.ext (Prod.ext (Complex.conj_conj _) rfl)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Reflection retains exactly the displayed ambient coordinates
(X 1489–1496). -/
theorem pageReflection_val {g : ℕ} (x : Solid g) :
    (pageReflection g x).val = (starRingEnd ℂ x.val.1, x.val.2) := rfl

/-- The upper-page central region uses the reflected cutting disks
(X 1489–1496). -/
def upperCentralRegion (g : ℕ) : Set (Solid g) :=
  pageReflection g ⁻¹' (cutHandleStarCover g).U

/-- Identify the entire reflected central region with the original
contractible central region (X 1489–1496). -/
def upperCentralHomeomorph (g : ℕ) : upperCentralRegion g ≃ₜ (cutHandleStarCover g).U where
  toFun x := ⟨pageReflection g x.val, x.property⟩
  invFun x := ⟨pageReflection g x.val, by
    change pageReflection g (pageReflection g x.val) ∈ (cutHandleStarCover g).U
    simpa only [show pageReflection g (pageReflection g x.val) = x.val from
      Subtype.ext (Prod.ext (Complex.conj_conj _) rfl)] using x.property⟩
  left_inv x := Subtype.ext ((pageReflection g).left_inv x.val)
  right_inv x := Subtype.ext ((pageReflection g).right_inv x.val)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The upper central region is contractible; the original central
region is reflected in its entirety (X 1489–1496). -/
theorem contractible_upperCentralRegion (g : ℕ) : ContractibleSpace (upperCentralRegion g) :=
  let : ContractibleSpace (cutHandleStarCover g).U :=
    (cutClosedHandles g).contractible_center
  (upperCentralHomeomorph g).contractibleSpace

/-- The reflected solid basepoint (X 1489–1496). -/
def upperBasepoint (g : ℕ) : Solid g := pageReflection g (cutBasepoint g)

/-- The basepoint retained inside the reflected central region
(X 1489–1496). -/
def upperCentralBasepoint (g : ℕ) : upperCentralRegion g :=
  (upperCentralHomeomorph g).symm (cutHandleStarCover g).center

/-- Every point above the upper half-plane lies in the reflected
central region (X 1489–1496). -/
theorem solid_mem_upperCentral_of_im_nonneg {g : ℕ} (x : Solid g)
    (hx : 0 ≤ x.val.1.im) : x ∈ upperCentralRegion g :=
  (cutClosedHandles g).core_subset_center
    (solid_mem_core_of_im_nonpos (pageReflection g x) (by simpa [pageReflection] using hx))

end ExoticS4.KnotBar.PlanarHandlebody
