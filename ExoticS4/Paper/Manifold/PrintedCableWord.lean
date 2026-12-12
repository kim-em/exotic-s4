import ExoticS4.Paper.Manifold.StripTwoPositiveWord
import ExoticS4.Paper.Manifold.StripZeroNineJunction

/-!
# The oriented straight cable passage in the printed four-bar space

The negative-to-positive cylinder segment reads the positive bar-67
letter after the printed final attachment. The formula allows arbitrary
core basing paths and independent marked and traversed cable sections.
The self passages on pants zero and at seam five have trivial reading
(X l.618–623 and 844–855).
-/

set_option autoImplicit false

noncomputable section

open Set Topology OAI.AlgebraicTopology.VanKampen
open scoped unitInterval OAI.AlgebraicTopology.VanKampen

namespace ExoticS4.KnotBar.PrintedFourBar

open BarPantsCollar BarAttachment CableBar ProductBar FourBarAttachment

variable (H J : KnotBarPiece) (a b c d i j : Fin 2 → ℤ)
local notation "K" => roundedProductBarPiece
local notation "L" => taperedEndCollars
local notation "S" => SeamPair.withPrintedSeamZero (FourBarAttachment.seamPair H a b c d)
local notation "V" => BarAttachment.coreMap S J i j
local notation "Y" => PrintedFourBar.Space H J a b c d i j
local notation "k" => PrintedFourBar.coreMap H J a b c d i j
local notation "A" => CableHandleAttachment.attachment H K a b c d L
local notation "B" => CableHandleAttachment.cableMap H K a b c d L
local notation "cyl" => PrintedFourBar.cylinderMap H J a b c d i j
local notation "cl" => Path.Homotopic.Quotient.mk
local notation "C₃" => FourBarAttachment.cableBasedCover H a b c d

private theorem cylinder_eq : cyl = (V).comp (⟨OpenGlue.inr A,OpenGlue.continuous_inr⟩ : C(Cylinder,_)) := by
  apply ContinuousMap.ext
  intro x
  apply congrArg V
  simp only [CableHandleAttachment.cableMap,CableBar.cylinderMap,ContinuousMap.comp_apply,ContinuousMap.coe_mk,OpenGlue.lift_inr]

/-- The cable cylinder vertex group vanishes in the printed four-bar model. -/
theorem map_cylinder_eq_one (h₁₂ : a 1 + b 1 = 0) (h₄₅ : c 1 + d 1 = 1) (h₀₃ : i 1 + j 1 = 0)
    (v : Cylinder) : PathGroup.map cyl v = 1 := by
  change PathGroup.map (((V).comp B).comp (CableBar.cylinderMap L)) v = 1
  apply FourBarAttachment.cable_image_of_core_trivial
  rw [ContinuousMap.comp_assoc,CableHandleAttachment.cableMap_comp_core]
  exact PrintedFourBar.map_core_eq_one H J a b c d i j h₁₂ h₄₅ h₀₃

/-- The positive bar-67 letter, transported through the printed final attachment. -/
def positiveBar67 (p : Section × Band) : Loops Y (k oBase) :=
  (mapLoops V ((C₃ p).nextCore oBase) (C₃ p).stableLetter)⁻¹

/-- Every actual negative-to-positive straight cable traversal reads the
same positive bar-67 letter, including the section selected by strip zero. -/
theorem straightAcross_reading (p q : Section × Band)
    (h₁₂ : a 1 + b 1 = 0) (h₄₅ : c 1 + d 1 = 1) (h₀₃ : i 1 + j 1 = 0)
    (α : Path (k oBase) (cyl (leftEnd q))) (β : Path (k oBase) (cyl (rightEnd q)))
    (hα : ∀ t, α t ∈ range k) (hβ : ∀ t, β t ∈ range k) :
    toLoop (cl α ▷ cl ((straightAcross q).map (cyl).continuous) ▷ (cl β).symm) =
      positiveBar67 H J a b c d i j p := by
  let C := C₃ p
  let D := C₃ q
  let core := twoHandleCoreMap H K a b c d
  have h₀ : A (core (D.point 0)) = leftEnd q := (D.rightPath 0).target.symm
  have h₁ : A (core (D.point 1)) = rightEnd q :=
    (D.rightPath 1).target.symm.trans (across q.1 (leftEnd q).2 (rightEnd q).2).target
  have hc := cylinder_eq H J a b c d i j
  have hx : cyl (leftEnd q) ∈ C.overlapImage V 0 := by
    refine ⟨⟨_,D.point_mem 0⟩,?_⟩
    rw [hc]
    exact congrArg (fun x ↦ V (OpenGlue.inr A x)) h₀
  have hy : cyl (rightEnd q) ∈ C.overlapImage V 1 := by
    refine ⟨⟨_,D.point_mem 1⟩,?_⟩
    rw [hc]
    exact congrArg (fun x ↦ V (OpenGlue.inr A x)) h₁
  obtain ⟨w,hw⟩ := C.exists_crossing_of_mem V (BarAttachment.isOpenEmbedding_core S J i j) hx hy
    α ((straightAcross q).map (cyl).continuous) β hα (fun t ↦ ⟨straightAcross q t, by rw [hc]; rfl⟩) hβ
  refine hw.symm.trans (w.map_read_zero_one V (PrintedFourBar.map_core_eq_one H J a b c d i j h₁₂ h₄₅ h₀₃) ?_)
  rw [← hc]
  exact map_cylinder_eq_one H J a b c d i j h₁₂ h₄₅ h₀₃ _

/-- The first strip crosses the two halves of the self cuff in the
same pants and contributes the identity for any original core tails. -/
theorem stripZero_reading (p : Section × Band) (e : SelfCuffTraversal.Entry)
    (h₁₂ : a 1 + b 1 = 0) (h₄₅ : c 1 + d 1 = 1) (h₀₃ : i 1 + j 1 = 0)
    (α : Path (k oBase) (k (seamZeroPrintedCollar e.val)))
    (β : Path (k oBase) (cyl (leftEnd (stripZeroExitCable J i j e))))
    (hα : ∀ t, α t ∈ range k) (hβ : ∀ t, β t ∈ range k) :
    toLoop (cl α ▷ cl (stripZero H J a b c d i j e) ▷ (cl β).symm) = 1 := by
  let C := PrintedFourBar.basedCover H J a b c d i j p
  let f := ContinuousMap.id Y
  let prev := CableHandleAttachment.coreMap H K a b c d L
  have hn (r : Domain) : k (seamZeroPrintedCollar r) ∈ C.overlapImage f 0 := by
    let x := prev (seamZeroPrintedCollar r)
    have hx : x ∈ C.overlaps.regions 0 := ⟨r,rfl⟩
    exact ⟨⟨x,hx⟩,(OpenGlue.inl_eq_inr (C.overlaps.region_subset_source 0 hx)).symm⟩
  obtain ⟨hbar,_,he⟩ := stripZeroThroughNine_placements H J a b c d i j e
  have hy : cyl (leftEnd (stripZeroExitCable J i j e)) ∈ C.overlapImage f 0 := he ▸ hn _
  obtain ⟨w,hw⟩ := C.exists_crossing_of_mem f IsOpenEmbedding.id (hn e.val) hy α
    (stripZero H J a b c d i j e) β hα hbar hβ
  exact hw.symm.trans (w.map_read_same f (PrintedFourBar.map_core_eq_one H J a b c d i j h₁₂ h₄₅ h₀₃)
    (PrintedFourBar.map_finalBar_eq_one H J a b c d i j h₁₂ h₄₅ h₀₃ _))

/-- The first self passage followed by the actual straight cylinder
reads the positive cable letter, independent of both original core tails. -/
theorem stripZeroThroughNine_reading (p : Section × Band) (e : SelfCuffTraversal.Entry)
    (h₁₂ : a 1 + b 1 = 0) (h₄₅ : c 1 + d 1 = 1) (h₀₃ : i 1 + j 1 = 0)
    (α : Path (k oBase) (k (seamZeroPrintedCollar e.val)))
    (β : Path (k oBase) (cyl (rightEnd (stripZeroExitCable J i j e))))
    (hα : ∀ t, α t ∈ range k) (hβ : ∀ t, β t ∈ range k) :
    toLoop (cl α ▷ cl (stripZeroThroughNine H J a b c d i j e) ▷ (cl β).symm) =
      positiveBar67 H J a b c d i j p := by
  let q := stripZeroExitCable J i j e
  obtain ⟨_,_,he⟩ := stripZeroThroughNine_placements H J a b c d i j e
  let middle := ((PathConnectedSpace.somePath oBase _).map (k).continuous).cast rfl he.symm
  have hm (t : I) : middle t ∈ range k := ⟨_,rfl⟩
  have h₀ := stripZero_reading H J a b c d i j p e h₁₂ h₄₅ h₀₃ α middle hα hm
  have h₉ := straightAcross_reading H J a b c d i j p q h₁₂ h₄₅ h₀₃ middle β hm hβ
  calc
    _ = toLoop (cl α ▷ cl (stripZero H J a b c d i j e) ▷ (cl middle).symm) *
        toLoop (cl middle ▷ cl ((straightAcross q).map (cyl).continuous) ▷ (cl β).symm) := by
      apply toPathClass_injective _
      simp only [stripZeroThroughNine,toPathClass_mul,toPathClass_toLoop,Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.trans_assoc,left_cancelled,q]
    _ = _ := by rw [h₀,h₉,one_mul]


local notation "A₄₅" => CableHandleAttachment.handlesMap H K a b c d L
local notation "S₄₅" => barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H a b
local notation "bar₄₅" => ContinuousMap.comp (ContinuousMap.comp V A₄₅) (BarAttachment.barMap S₄₅ K c d)

/-- The rounded bar-45 vertex group vanishes in the printed final attachment. -/
theorem map_roundedBar_eq_one (h₁₂ : a 1 + b 1 = 0) (h₄₅ : c 1 + d 1 = 1) (h₀₃ : i 1 + j 1 = 0)
    (y : (K).Bar) : PathGroup.map bar₄₅ y = 1 := by
  let F := barFortyFiveToTwoHandleBars H K a b c d
  have hb : (((V).comp A₄₅).comp F).comp (barMap barFortyFiveSeamPair K c d) = bar₄₅ := by
    rw [ContinuousMap.comp_assoc,barFortyFiveToTwoHandleBars_comp_bar]
  rw [← hb]
  apply FourBarAttachment.bar_image_of_core_trivial
  rw [ContinuousMap.comp_assoc,barFortyFiveToTwoHandleBars_comp_core,ContinuousMap.comp_assoc]
  exact PrintedFourBar.map_core_eq_one H J a b c d i j h₁₂ h₄₅ h₀₃

/-- A physical rounded-bar path entering and leaving through seam five
has trivial based reading, including the marked strip-seven reflection. -/
theorem seamFiveSelf_reading (x y : Domain)
    (γ : Path (k (seamFiveCollar x)) (k (seamFiveCollar y))) (hγ : ∀ t, γ t ∈ range bar₄₅)
    (h₁₂ : a 1 + b 1 = 0) (h₄₅ : c 1 + d 1 = 1) (h₀₃ : i 1 + j 1 = 0)
    (α : Path (k oBase) (k (seamFiveCollar x))) (β : Path (k oBase) (k (seamFiveCollar y)))
    (hα : ∀ t, α t ∈ range k) (hβ : ∀ t, β t ∈ range k) :
    toLoop (cl α ▷ cl γ ▷ (cl β).symm) = 1 := by
  let C := FourBarAttachment.barFortyFiveBasedCover H a b c d
  let F := (V).comp A₄₅
  have hn (r : Domain) : k (seamFiveCollar r) ∈ C.overlapImage F 1 := by
    let m := BarAttachment.coreMap barTwelveSeamPair H a b (seamFiveCollar r)
    have hm : m ∈ C.overlaps.regions 1 := ⟨r,rfl⟩
    exact ⟨⟨m,hm⟩,congrArg F (OpenGlue.inl_eq_inr (C.overlaps.region_subset_source 1 hm)).symm⟩
  have hopen : IsOpenEmbedding F := (BarAttachment.isOpenEmbedding_core S J i j).comp OpenGlue.isOpenEmbedding_inl
  obtain ⟨w,hw⟩ := C.exists_crossing_of_mem F hopen (hn x) (hn y) α γ β hα hγ hβ
  exact hw.symm.trans (w.map_read_same F (PrintedFourBar.map_core_eq_one H J a b c d i j h₁₂ h₄₅ h₀₃)
    (map_roundedBar_eq_one H J a b c d i j h₁₂ h₄₅ h₀₃ _))

end ExoticS4.KnotBar.PrintedFourBar
