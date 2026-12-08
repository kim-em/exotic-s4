import ExoticS4.Paper.Manifold.CableSeamZeroOverlap
import ExoticS4.Paper.Manifold.StripTwoPrintedAttachment

/-!
# Polygon zero passes from its first strip into the cable

At the outgoing end of strip zero the printed pants parameter lies near
one. The seam-zero cycle places its native square over B, where the actual
tapered left cable collar contains the entire seam-zero slice. This gives
a unique common cable parameter and adjoining physical paths for strips
zero and nine (X l.589–605 and 640–648).
-/

set_option autoImplicit false

noncomputable section

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar

open BarPantsCollar CableBar

/-- All of the outgoing half of the printed self cuff has native square
in the B annulus. -/
theorem printedZero_pants_near_one_B (z : PantsShear.pants) (hz : ‖(z : ℂ)-1‖ < 1 / 4) :
    (seamZeroPantsCycle z : ℂ)^2 ∈ baseEndAnnulus 0 := by
  have hlo := norm_sub_norm_le (1 : ℂ) z.val
  rw [norm_one,norm_sub_rev] at hlo
  have hpos : 0 < ‖z.val‖ := norm_pos_iff.mpr z.property.1
  have hbound : ‖(seamZeroPantsCycle z : ℂ)‖ < 1 / 3 := by
    erw [seamZeroPantsCycle_apply,norm_div,div_lt_iff₀ hpos]
    linarith
  change 0 < ‖(seamZeroPantsCycle z : ℂ)^2-0‖ ∧ ‖(seamZeroPantsCycle z : ℂ)^2-0‖ < 1 / 4
  rw [sub_zero,norm_pow]
  exact ⟨sq_pos_of_pos (norm_pos_iff.mpr (seamZeroPantsCycle z).property.1),
    (pow_lt_pow_left₀ hbound (norm_nonneg _) (by decide : 2 ≠ 0)).trans (by norm_num : (1 / 3 : ℝ)^2 < 1 / 4)⟩

/-- The outgoing half of the printed strip-zero collar lies in the actual
B foot, including every circle phase and every outward height. -/
theorem printedZero_mem_left (p : Domain) (hp : ‖(p.2.1 : ℂ)-1‖ < 1 / 4) :
    seamZeroPrintedCollar p ∈ range taperedEndCollars.left := by
  rw [seamZeroPrintedCollar,OpenPartialHomeomorph.trans_apply]
  apply seamZeroBarCollar_mem_taperedLeft
  exact printedZero_pants_near_one_B p.2.1 hp

/-- Common coordinates in the tapered cable on the full outgoing half of
the printed self cuff. -/
def printedZeroCableParameter (q : {p : Domain // ‖(p.2.1 : ℂ)-1‖ < 1 / 4}) : Section × Band :=
  taperedEndCollars.left_open.isEmbedding.toHomeomorph.symm
    ⟨seamZeroPrintedCollar q.val,printedZero_mem_left q.val q.property⟩

theorem printedZeroCableParameter_left (q : {p : Domain // ‖(p.2.1 : ℂ)-1‖ < 1 / 4}) :
    taperedEndCollars.left (printedZeroCableParameter q) = seamZeroPrintedCollar q.val :=
  congrArg Subtype.val (taperedEndCollars.left_open.isEmbedding.toHomeomorph.apply_symm_apply _)

@[fun_prop] theorem continuous_printedZeroCableParameter : Continuous printedZeroCableParameter := by
  apply taperedEndCollars.left_open.isEmbedding.toHomeomorph.symm.continuous.comp
  apply Continuous.subtype_mk
  exact (seamZeroPrintedCollar.isOpenEmbedding seamZeroPrintedCollar_source).continuous.comp continuous_subtypeVal

/-- The common cable band's physical height is determined by the square of
the lifted B coordinate. Along the printed puncture it approaches the
lower cable edge independently of the outgoing normal height and phase. -/
theorem printedZeroCableParameter_band (q : {p : Domain // ‖(p.2.1 : ℂ)-1‖ < 1 / 4}) :
    (printedZeroCableParameter q).2.val = 1 / 2 + 6 * ‖(seamZeroPantsCycle q.val.2.1 : ℂ)‖^2 := by
  let u := printedZeroCableParameter q
  let v := seamSixProduct.symm (reparametrizeB u)
  have hr := congrArg (fun x : LeftSection × LeftBand ↦ x.2.val)
    (seamSixProduct.apply_symm_apply (reparametrizeB u))
  change ‖v.val.2‖ = (reparametrizeB u).2.val at hr
  have hb : filledBase (taperedEndCollars.left u) = v.val.2 :=
    (filledBase_bundle _).trans (seamSixBundleChart_symm_proj v.property)
  rw [printedZeroCableParameter_left] at hb
  rw [seamZeroPrintedCollar,OpenPartialHomeomorph.trans_apply] at hb
  rw [seamZeroBarCollar_filledBase] at hb
  rw [← hb,norm_pow,matchedEndCollars_left_radius] at hr
  change ‖(seamZeroPantsCycle q.val.2.1 : ℂ)‖^2 = u.2.val / 6 - 1 / 12 at hr
  change u.2.val = _
  linarith

namespace PrintedFourBar

open BarAttachment ProductBar

variable (H J : KnotBarPiece) (a b c d i j : Fin 2 → ℤ)
local notation "S" => SeamPair.withPrintedSeamZero (FourBarAttachment.seamPair H a b c d)
local notation "k" => PrintedFourBar.coreMap H J a b c d i j
local notation "bar" => BarAttachment.barMap S J i j
local notation "V" => BarAttachment.coreMap S J i j
local notation "B" => CableHandleAttachment.cableMap H roundedProductBarPiece a b c d taperedEndCollars
/-- The cable cylinder included into the printed final four-bar space. -/
def cylinderMap := (V).comp ((B).comp (CableBar.cylinderMap taperedEndCollars))

local notation "cyl" => cylinderMap H J a b c d i j
local notation "exit" => SelfCuffTraversal.exit J 0 (i 0) (j 0)
/-- The common cable parameter selected by the exit of the actual first strip. -/
def stripZeroExitCable (e : SelfCuffTraversal.Entry) : Section × Band :=
  printedZeroCableParameter ⟨exit e,SelfCuffTraversal.exit_pants J 0 (i 0) (j 0) e⟩

local notation "out" => stripZeroExitCable J i j

private theorem first_eq_bar (p : Domain) :
    k (seamZeroPrintedCollar p) = bar (collar J 0 (i 0) (j 0) p) :=
  (core_eq_bar_iff S J i j _ _).mpr ⟨.inl p,rfl,rfl⟩

private theorem cable_end_eq (e : SelfCuffTraversal.Entry) :
    k (seamZeroPrintedCollar (exit e)) = cyl (leftEnd (out e)) := by
  let q := out e
  have he : taperedEndCollars.left q = seamZeroPrintedCollar (exit e) := printedZeroCableParameter_left _
  have hx := DFunLike.congr_fun (CableHandleAttachment.cableMap_comp_core H roundedProductBarPiece
    a b c d taperedEndCollars) (taperedEndCollars.left q)
  calc
    _ = V (B (CableBar.coreMap taperedEndCollars (taperedEndCollars.left q))) := by
      rw [← he]; exact congrArg V hx.symm
    _ = _ := congrArg (fun y ↦ V (B y)) (core_left_eq_cylinder taperedEndCollars q)

/-- Strip zero crosses the native self cuff of pants zero in the printed
final bar and lands at the left cylinder endpoint with its unique parameter. -/
def stripZero (e : SelfCuffTraversal.Entry) :
    Path (k (seamZeroPrintedCollar e.val)) (cyl (leftEnd (out e))) :=
  ((SelfCuffTraversal.path J 0 (i 0) (j 0) e).map (bar).continuous).cast
    (first_eq_bar H J a b c d i j e.val) ((cable_end_eq H J a b c d i j e).symm.trans
      (first_eq_bar H J a b c d i j (exit e)))

/-- The two adjoining physical paths through strip zero and across the
straight cable cylinder to its C end. -/
def stripZeroThroughNine (e : SelfCuffTraversal.Entry) :
    Path (k (seamZeroPrintedCollar e.val)) (cyl (rightEnd (out e))) :=
  (stripZero H J a b c d i j e).trans ((straightAcross (out e)).map (cyl).continuous)

/-- For every time the two pieces lie in their prescribed bar and
cylinder. Their common endpoint is the same point in the original core. -/
theorem stripZeroThroughNine_placements (e : SelfCuffTraversal.Entry) :
    (∀ t, stripZero H J a b c d i j e t ∈ range bar) ∧
    (∀ t, cyl (straightAcross (out e) t) ∈ range cyl) ∧
    k (seamZeroPrintedCollar (exit e)) = cyl (leftEnd (out e)) :=
  ⟨fun t ↦ mem_range_self (SelfCuffTraversal.path J 0 (i 0) (j 0) e t),
    fun t ↦ mem_range_self (straightAcross (out e) t),cable_end_eq H J a b c d i j e⟩

end PrintedFourBar
end ExoticS4.KnotBar
