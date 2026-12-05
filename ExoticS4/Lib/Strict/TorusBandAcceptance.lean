module

public import ExoticS4.Lib.Strict.TorusBandObstruction
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Marked cap/two-wire acceptance over a planar crossing input

K.5c.3, X l.1988–1990, 2026–2030, 2711–2713; F l.1346–1383, 2591–2595.
The abstract input is a braided category of the selected planar operations, with its
specified crossing and a named cap. A plain monoidal category is insufficient, as
`TorusBandObstruction` proves. We construct the slide from the specified crossing,
retain all exterior inputs, and check both pastings, units and cap naturality.

This is conditional acceptance, not a construction of the gl₂ marked crossing system.
Its braiding/naturality/hexagons must be realized by the actual tangle/movie layer.
No global braiding of the torus-band hierarchy or geometric K.5b instance is asserted.
-/

@[expose] public section

universe v u

namespace ExoticS4.Strict.TorusBand

open CategoryTheory MonoidalCategory

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]

/-- The marked slide is the chosen crossing of the two retained band blocks, tensored
with the exterior argument. Its direction is back/front to front/back throughout. -/
def markedSlide (front back exterior : D) :
    (back ⊗ front) ⊗ exterior ≅ (front ⊗ back) ⊗ exterior :=
  tensorIso (β_ back front) (Iso.refl exterior)

/-- Front stacking: the actual two-crossing paste, including every reassociation. -/
def frontPaste (a₂ a₁ b : D) : b ⊗ (a₂ ⊗ a₁) ⟶ (a₂ ⊗ a₁) ⊗ b :=
  (α_ b a₂ a₁).inv ≫ (β_ b a₂).hom ▷ a₁ ≫ (α_ a₂ b a₁).hom ≫
    a₂ ◁ (β_ b a₁).hom ≫ (α_ a₂ a₁ b).inv

/-- Back stacking: the other two-crossing paste, with its distinct reassociations. -/
def backPaste (a b₂ b₁ : D) : (b₂ ⊗ b₁) ⊗ a ⟶ a ⊗ (b₂ ⊗ b₁) :=
  (α_ b₂ b₁ a).hom ≫ b₂ ◁ (β_ b₁ a).hom ≫ (α_ b₂ a b₁).inv ≫
    (β_ b₂ a).hom ▷ b₁ ≫ (α_ a b₂ b₁).hom

/-- Both front variables and the exterior argument are retained in the first stacking law. -/
theorem markedSlide_front_stack (a₂ a₁ b exterior : D) :
    (markedSlide (a₂ ⊗ a₁) b exterior).hom = frontPaste a₂ a₁ b ⊗ₘ 𝟙 exterior :=
  congrArg (fun f => f ⊗ₘ 𝟙 exterior) (BraidedCategory.braiding_tensor_right_hom b a₂ a₁)

/-- Both back variables and the exterior argument are retained in the second stacking law. -/
theorem markedSlide_back_stack (a b₂ b₁ exterior : D) :
    (markedSlide a (b₂ ⊗ b₁) exterior).hom = backPaste a b₂ b₁ ⊗ₘ 𝟙 exterior :=
  congrArg (fun f => f ⊗ₘ 𝟙 exterior) (BraidedCategory.braiding_tensor_left_hom b₂ b₁ a)

/-- Naturality in both band variables and the argument, not merely equality of object images. -/
theorem markedSlide_natural {a a' b b' x x' : D} (f : a ⟶ a') (g : b ⟶ b') (h : x ⟶ x') :
    ((g ⊗ₘ f) ⊗ₘ h) ≫ (markedSlide a' b' x').hom =
      (markedSlide a b x).hom ≫ ((f ⊗ₘ g) ⊗ₘ h) := by
  simp only [markedSlide, tensorIso_hom, Iso.refl_hom, tensorHom_comp_tensorHom,
    Category.comp_id, Category.id_comp, BraidedCategory.braiding_naturality]

/-- The front unit slide is the canonical unit comparison. -/
theorem markedSlide_front_unit (b exterior : D) :
    (markedSlide (𝟙_ D) b exterior).hom = ((ρ_ b).hom ≫ (λ_ b).inv) ⊗ₘ 𝟙 exterior :=
  congrArg (fun f => f ⊗ₘ 𝟙 exterior) (braiding_tensorUnit_right b)

/-- The back unit slide is the canonical unit comparison. -/
theorem markedSlide_back_unit (a exterior : D) :
    (markedSlide a (𝟙_ D) exterior).hom = ((λ_ a).hom ≫ (ρ_ a).inv) ⊗ₘ 𝟙 exterior :=
  congrArg (fun f => f ⊗ₘ 𝟙 exterior) (braiding_tensorUnit_left a)

/-- A named oriented cap in the abstract planar crossing input. Its two boundary signs
are opposite; the two retained through-wires use the same signed boundary word.
No duality theorem or nonzero gl₂ evaluation is inferred from this structure. -/
structure MarkedCap (D : Type u) [Category.{v} D] [MonoidalCategory D] where
  /-- Object assigned to a positive endpoint. -/
  positive : D
  /-- Object assigned to a negative endpoint. -/
  negative : D
  /-- The chosen ordinary cap, whose marking must be preserved by realization. -/
  cap : positive ⊗ negative ⟶ 𝟙_ D

namespace MarkedCap

variable (P : MarkedCap D)

/-- Objects at the six boundary positions of the PR #108 routing test. -/
def endpointObject (i : Fin 6) : D :=
  if balancedSigns i = 1 then P.positive else P.negative

/-- The two retained input positions are exactly `1,3` in the obstruction test. -/
def twoWires : D := P.endpointObject 1 ⊗ P.endpointObject 3

/-- The named cap occupies exactly the pair `0,2` in the obstruction test. -/
def capBlock : D := P.endpointObject 0 ⊗ P.endpointObject 2

omit [BraidedCategory D] in
theorem twoWires_eq : P.twoWires = P.positive ⊗ P.negative := rfl

omit [BraidedCategory D] in
theorem capBlock_eq : P.capBlock = P.positive ⊗ P.negative := rfl

/-- The cap/two-wire slide in the prescribed crossing direction, with arbitrary exterior input. -/
def twoWireSlide (exterior : D) :
    (P.twoWires ⊗ P.capBlock) ⊗ exterior ≅ (P.capBlock ⊗ P.twoWires) ⊗ exterior :=
  markedSlide P.capBlock P.twoWires exterior

/-- The two retained wire endpoints are precisely the balanced nonempty input of PR #108. -/
theorem input_balanced : balancedSigns 1 + balancedSigns 3 = 0 := balancedSigns_input

/-- Naturality for the named cap: sliding then capping equals capping then the unit slide.
This checks the marking in a morphism variable, as required for F l.2591–2595. -/
theorem cap_slide (exterior : D) :
    ((𝟙 P.twoWires ⊗ₘ P.cap) ⊗ₘ 𝟙 exterior) ≫
      (markedSlide (𝟙_ D) P.twoWires exterior).hom =
    (P.twoWireSlide exterior).hom ≫ ((P.cap ⊗ₘ 𝟙 P.twoWires) ⊗ₘ 𝟙 exterior) :=
  markedSlide_natural P.cap (𝟙 P.twoWires) (𝟙 exterior)

/-- Front stacking in the marked cap/two-wire case, retaining two arbitrary front factors. -/
theorem front_stack (a₂ a₁ exterior : D) :
    (markedSlide (a₂ ⊗ a₁) P.twoWires exterior).hom =
      frontPaste a₂ a₁ P.twoWires ⊗ₘ 𝟙 exterior :=
  markedSlide_front_stack a₂ a₁ P.twoWires exterior

/-- Back stacking in the same case, retaining two arbitrary back factors. -/
theorem back_stack (b₂ b₁ exterior : D) :
    (markedSlide P.capBlock (b₂ ⊗ b₁) exterior).hom =
      backPaste P.capBlock b₂ b₁ ⊗ₘ 𝟙 exterior :=
  markedSlide_back_stack P.capBlock b₂ b₁ exterior

end MarkedCap

end ExoticS4.Strict.TorusBand
