import ExoticS4.Paper.Manifold.FourBarGeometricPassages

/-!
# The oriented straight crossings of the tapered cable cylinder

At fixed section parameter, linear interpolation in the native height joins
the negative and positive collars of bar 67. Its two directions are carried
by the cylinder image and meet the overlaps in the order of the two exposed
cable passages (X l.618–623, 658–669, 844–855).
-/

set_option autoImplicit false

noncomputable section

open Set Topology OAI.AlgebraicTopology.VanKampen
open scoped unitInterval OAI.AlgebraicTopology.VanKampen

namespace ExoticS4.KnotBar

/-- The segment from negative to positive height at a fixed section point. -/
def CableBar.straightAcross (p : CableBar.Section × CableBar.Band) :
    Path (CableBar.leftEnd p) (CableBar.rightEnd p) where
  toFun t := (p.1, ⟨(2 * (t : ℝ) - 1) * (p.2 : ℝ), by
    have hr : 0 < (p.2 : ℝ) := lt_trans (by norm_num) p.2.property.1
    constructor <;> nlinarith [p.2.property.2, mul_nonneg t.property.1 hr.le,
      mul_nonneg (sub_nonneg.mpr t.property.2) hr.le]⟩)
  continuous_toFun := continuous_const.prodMk (Continuous.subtype_mk (by fun_prop) _)
  source' := Prod.ext rfl (Subtype.ext (by change (2 * 0 - 1) * (p.2 : ℝ) = -p.2; ring))
  target' := Prod.ext rfl (Subtype.ext (by change (2 * 1 - 1) * (p.2 : ℝ) = p.2; ring))

/-- The two passes have fixed section and the asserted linear signed height. -/
theorem CableBar.straightAcross_coordinates (p : CableBar.Section × CableBar.Band) (t : I) :
    (straightAcross p t).1 = p.1 ∧ ((straightAcross p t).2 : ℝ) = (2 * (t : ℝ) - 1) * p.2 :=
  ⟨rfl, rfl⟩

/-- The straight segment meets the middle slice exactly at time one half. -/
theorem CableBar.straightAcross_height_eq_zero (p : CableBar.Section × CableBar.Band) (t : I) :
    ((straightAcross p t).2 : ℝ) = 0 ↔ (t : ℝ) = 1 / 2 := by
  rw [(straightAcross_coordinates p t).2, mul_eq_zero,
    or_iff_left (ne_of_gt (lt_trans (by norm_num) p.2.property.1))]
  constructor <;> intro h <;> linarith

namespace FourBarAttachment

open BarAttachment ProductBar

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)
    (p : CableBar.Section × CableBar.Band)
local notation "Y" => Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "j" => coreMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "C" => cableBasedCover H₁₂ a₁₂ b₁₂ a₄₅ b₄₅ p
local notation "cyl" => cylinderMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "overlap" => barOverlapImage H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p
local notation "placed" => PassagePlacement H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p
/-- The actual straight cylinder path included in the four-bar space. -/
def straightCablePassage : Path (cyl (CableBar.leftEnd p)) (cyl (CableBar.rightEnd p)) :=
  (CableBar.straightAcross p).map (cyl).continuous

local notation "nativePath" => straightCablePassage H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p

private theorem cableEnd_mem_overlap :
    cyl (CableBar.leftEnd p) ∈ overlap .b67 0 ∧ cyl (CableBar.rightEnd p) ∈ overlap .b67 1 := by
  let core := twoHandleCoreMap H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  let e := CableHandleAttachment.attachment H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅ CableBar.taperedEndCollars
  have h₀ : e (core ((C).point 0)) = CableBar.leftEnd p := ((C).rightPath 0).target.symm
  have h₁ : e (core ((C).point 1)) = CableBar.rightEnd p :=
    ((C).rightPath 1).target.symm.trans (CableBar.across p.1 (CableBar.leftEnd p).2 (CableBar.rightEnd p).2).target
  exact ⟨⟨⟨_, (C).point_mem 0⟩, congrArg cyl h₀⟩, ⟨⟨_, (C).point_mem 1⟩, congrArg cyl h₁⟩⟩

/-- The explicit cylinder segment realizes the overlap conditions of the forward
cable passage in polygon 0 and, reversed, of the reverse passage in polygon 2. -/
theorem straightAcross_passagePlacement :
    placed nativePath (.strip 9 true) ∧ placed (nativePath).symm (.strip 10 false) := by
  obtain ⟨h₀, h₁⟩ := cableEnd_mem_overlap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p
  exact ⟨⟨h₀, h₁, fun t ↦ mem_range_self (CableBar.straightAcross p t)⟩,
    ⟨h₁, h₀, fun t ↦ mem_range_self ((CableBar.straightAcross p).symm t)⟩⟩

/-- With basing paths in the core, the two physical cylinder traversals read
the cable generator in polygon 0 and its inverse in polygon 2. -/
theorem straightAcross_readings
    (h₁₂ : a₁₂ 1 + b₁₂ 1 = 0) (h₄₅ : a₄₅ 1 + b₄₅ 1 = 1) (h₀₃ : a₀₃ 1 + b₀₃ 1 = 0)
    (α : Path (j oBase) (cyl (CableBar.leftEnd p))) (β : Path (j oBase) (cyl (CableBar.rightEnd p)))
    (hα : ∀ t, α t ∈ range j) (hβ : ∀ t, β t ∈ range j) :
    let letter := paperStableLetter H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p .b67
    let a := Path.Homotopic.Quotient.mk α
    let b := Path.Homotopic.Quotient.mk β
    let g := Path.Homotopic.Quotient.mk nativePath
    toLoop (a ▷ g ▷ b.symm) = letter ∧ toLoop (b ▷ g.symm ▷ a.symm) = letter⁻¹ := by
  obtain ⟨hl, hr⟩ := straightAcross_passagePlacement H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p
  have hforward := stripPassage_of_mem _ _ _ _ _ _ _ _ p h₁₂ h₄₅ h₀₃ 9 true
    hl.1 hl.2.1 α nativePath β hα hl.2.2 hβ
  have hreverse := stripPassage_of_mem _ _ _ _ _ _ _ _ p h₁₂ h₄₅ h₀₃ 10 false
    hr.1 hr.2.1 β (nativePath).symm α hβ hr.2.2 hα
  have hf : (PolygonPassage.strip 9 true).word = FreeGroup.of Pi1.Bar.b67 := rfl
  have hr' : (PolygonPassage.strip 10 false).word = (FreeGroup.of Pi1.Bar.b67)⁻¹ := rfl
  dsimp only
  constructor
  · simpa only [polygonPassageValue, hf, FreeGroup.lift_apply_of] using hforward
  · simpa only [polygonPassageValue, hr', map_inv, FreeGroup.lift_apply_of,
      Path.Homotopic.Quotient.mk_symm] using hreverse

end FourBarAttachment
end ExoticS4.KnotBar
