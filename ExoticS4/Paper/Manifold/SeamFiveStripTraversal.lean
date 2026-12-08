import ExoticS4.Paper.Manifold.MarkedPantsSelfCusp
import ExoticS4.Paper.Manifold.SeamFiveStripEntry

/-!
# Polygon zero traverses strip 7 through the actual self cuff

Reflect the transverse boundary collar parameter of the geometric rounded bar
from the small pants end about zero to the one about one. The native circle
and the outward collar height stay fixed (X l.618–623, 640–648, 658–669).
-/

set_option autoImplicit false

noncomputable section

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.SelfCuffTraversal

open BarPantsCollar

/-- All incoming native attaching parameters on the negative half-annulus. -/
abbrev Entry := {p : Domain // ‖(p.2.1 : ℂ)‖ < 1 / 4}

variable (H : KnotBarPiece) (i : Fin 2)

local notation "M" => H.space.boundary
local notation "P" => H.space.boundary.pantsChart i
local notation "C" => H.space.boundary.cuffCollar i.castSucc

private def coord (p : Entry) : Circle × ℝ := (C).symm ((P).symm (p.val.2.1 : ℂ))

private theorem coord_spec (p : Entry) :
    (coord H i p).2 ∈ Ioo (-1 : ℝ) 0 ∧ C (coord H i p) = (P).symm (p.val.2.1 : ℂ) := by
  have hm : (P).symm (p.val.2.1 : ℂ) ∈ C '' (univ ×ˢ Ioo (-1) 0) := by
    rw [← (M).pants_zero_end_eq_self_half i]
    exact ⟨_, ⟨p.val.2.1.property, p.property⟩, rfl⟩
  obtain ⟨q, hq, he⟩ := hm
  have hq' : coord H i p = q := by
    change (C).symm ((P).symm (p.val.2.1 : ℂ)) = _
    rw [← he, (C).left_inv ((M).cuffCollar_source i.castSucc ▸ mem_univ q)]
  exact hq' ▸ ⟨hq.2, he⟩

private def otherSide (p : Entry) : (M).carrier := C ((coord H i p).1, -(coord H i p).2)

private theorem other_spec (p : Entry) : otherSide H i p ∈ (P).source ∧
    P (otherSide H i p) ∈ PantsShear.pants ∧ ‖P (otherSide H i p) - 1‖ < 1 / 4 := by
  have hr := (coord_spec H i p).1
  have hm : otherSide H i p ∈ C '' (univ ×ˢ Ioo 0 1) :=
    ⟨_, ⟨trivial, neg_pos.mpr hr.2, by change -(coord H i p).2 < 1; linarith [hr.1]⟩, rfl⟩
  rw [← (M).pants_one_end_eq_self_half i] at hm
  obtain ⟨z, hz, he⟩ := hm
  have ht : z ∈ (P).target := (M).pants_target i ▸ hz.1
  rw [← he, (P).right_inv ht]
  exact ⟨(P).map_target ht, hz⟩

private def otherPants (p : Entry) : ↥PantsShear.pants :=
  ⟨P (otherSide H i p), (other_spec H i p).2.1⟩

/-- The exit attaching parameter after crossing the actual self cuff.
Undoing the target shear keeps the physical four-dimensional circle fixed. -/
def exit (a b : ℤ) (p : Entry) : Domain :=
  ((p.val.1 * multiplier a b p.val.2.1) / multiplier a b (otherPants H i p), otherPants H i p, p.val.2.2)

theorem exit_pants (a b : ℤ) (p : Entry) : ‖((exit H i a b p).2.1 : ℂ) - 1‖ < 1 / 4 :=
  (other_spec H i p).2.2

private def move (p : Entry) (t : I) : (M).carrier :=
  C ((coord H i p).1, (1 - 2 * (t : ℝ)) * (coord H i p).2)

private theorem move_continuous (p : Entry) : Continuous (move H i p) :=
  ((C).isOpenEmbedding ((M).cuffCollar_source i.castSucc)).continuous.comp
    (continuous_const.prodMk ((continuous_const.sub (continuous_const.mul continuous_subtypeVal)).mul continuous_const))

private theorem move_zero (p : Entry) : move H i p 0 = (P).symm (p.val.2.1 : ℂ) := by
  change C ((coord H i p).1, (1 - 2 * (0 : ℝ)) * (coord H i p).2) = _
  simpa only [mul_zero, sub_zero, one_mul] using (coord_spec H i p).2

private theorem move_one (a b : ℤ) (p : Entry) : move H i p 1 = (P).symm ((exit H i a b p).2.1 : ℂ) := by
  change move H i p 1 = (P).symm (P (otherSide H i p))
  rw [(P).left_inv (other_spec H i p).1]
  change C ((coord H i p).1, (1 - 2 * (1 : ℝ)) * (coord H i p).2) = _
  rw [show (1 - 2 * (1 : ℝ)) = -1 by norm_num, neg_one_mul]
  rfl

private def native (a b : ℤ) (p : Entry) (t : I) : H.Bar :=
  (p.val.1 * multiplier a b p.val.2.1, H.space.collar (move H i p t, p.val.2.2))

/-- The self-strip crossing in the actual four-dimensional bar, retaining
the physical circle coordinate and the original outward height. -/
def path (a b : ℤ) (p : Entry) : Path (collar H i a b p.val) (collar H i a b (exit H i a b p)) where
  toFun := native H i a b p
  continuous_toFun := continuous_const.prodMk (H.space.continuous_collar.comp
    ((move_continuous H i p).prodMk continuous_const))
  source' := by
    change (p.val.1 * multiplier a b p.val.2.1, H.space.collar (move H i p 0, p.val.2.2)) =
      (p.val.1 * multiplier a b p.val.2.1, H.space.collar ((P).symm (p.val.2.1 : ℂ), p.val.2.2))
    rw [move_zero]
  target' := by
    change (p.val.1 * multiplier a b p.val.2.1, H.space.collar (move H i p 1, p.val.2.2)) =
      ((exit H i a b p).1 * multiplier a b (exit H i a b p).2.1,
        H.space.collar ((P).symm ((exit H i a b p).2.1 : ℂ), p.val.2.2))
    rw [move_one H i a b p]
    exact Prod.ext (div_mul_cancel _ _).symm rfl

/-- Physical angular phase and transverse depth for all times along the
native passage. The transverse coordinate starts negative and changes sign. -/
theorem exists_path_cuff_coordinates (a b : ℤ) (p : Entry) :
    ∃ (u : Circle) (v : ℝ), v ∈ Ioo (-1 : ℝ) 0 ∧ C (u,v) = (P).symm (p.val.2.1 : ℂ) ∧
      ∀ t : I, path H i a b p t = (p.val.1 * multiplier a b p.val.2.1,
        H.space.collar (C (u, (1 - 2 * (t : ℝ)) * v), p.val.2.2)) :=
  ⟨_, _, (coord_spec H i p).1, (coord_spec H i p).2, fun _ ↦ rfl⟩

/-- At time one half the path reaches the central marked self circle. -/
theorem path_midpoint (a b : ℤ) (p : Entry) :
    ∃ u : Circle, path H i a b p ⟨1 / 2, by norm_num, by norm_num⟩ =
      (p.val.1 * multiplier a b p.val.2.1, H.space.collar ((M).cuff i.castSucc u, p.val.2.2)) := by
  refine ⟨(coord H i p).1, ?_⟩
  change (_, H.space.collar (C (_, (1 - 2 * (1 / 2 : ℝ)) * _), _)) = _
  rw [show (1 - 2 * (1 / 2 : ℝ)) = 0 by norm_num, zero_mul, (M).cuffCollar_zero]

private theorem coord_continuous : Continuous (coord H i) := by
  have hc : Continuous (fun p : Entry ↦ (p.val.2.1 : ℂ)) :=
    continuous_subtypeVal.comp (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal))
  have hc' : Continuous (fun p : Entry ↦ (P).symm (p.val.2.1 : ℂ)) :=
    (P).continuousOn_symm.comp_continuous hc (fun p ↦ (M).pants_target i ▸ p.val.2.1.property)
  exact (C).continuousOn_symm.comp_continuous hc' (fun p ↦ (coord_spec H i p).2 ▸
    (C).map_source ((M).cuffCollar_source i.castSucc ▸ mem_univ (coord H i p)))

/-- The native paths vary jointly continuously with the incoming pants
and circle parameters, the outward height, and the crossing time. -/
theorem continuous_path (a b : ℤ) : Continuous (fun q : Entry × I ↦ path H i a b q.1 q.2) := by
  have hp : Continuous (fun q : Entry × I ↦ q.1.val) := continuous_subtypeVal.comp continuous_fst
  have hc : Continuous (fun q : Entry × I ↦ coord H i q.1) := (coord_continuous H i).comp continuous_fst
  have hcuff := ((C).isOpenEmbedding ((M).cuffCollar_source i.castSucc)).continuous
  have hline : Continuous (fun q : Entry × I ↦ (1 - 2 * (q.2 : ℝ)) * (coord H i q.1).2) :=
    (continuous_const.sub (continuous_const.mul (continuous_subtypeVal.comp continuous_snd))).mul hc.snd
  exact (hp.fst.mul ((multiplier_smooth a b).continuous.comp hp.snd.fst)).prodMk
    (H.space.continuous_collar.comp ((hcuff.comp (hc.fst.prodMk hline)).prodMk hp.snd.snd))

end ExoticS4.KnotBar.SelfCuffTraversal

namespace ExoticS4.KnotBar.FourBarAttachment

open CableBar ProductBar BarAttachment BarPantsCollar
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen

private abbrev K := roundedProductBarPiece

/-- Incoming native parameter of the actual 9→7 connector, in the complete
negative half-annulus of the rounded bar's seam-five self cuff. -/
def polygonZeroStripSevenEntry (s : cuffRegion fixedCuffBase) (h : Band) : SelfCuffTraversal.Entry :=
  ⟨outerCableSeamFiveParameter s h, by
    rw [outerCableSeamFiveParameter_norm]
    exact (cuffDepth_bounds s).2⟩

/-- The exit in seam five, on the positive half of the same self cuff. -/
def polygonZeroStripSevenExit (a b : ℤ) (s : cuffRegion fixedCuffBase) (h : Band) : Domain :=
  SelfCuffTraversal.exit K 1 a b (polygonZeroStripSevenEntry s h)

theorem polygonZeroStripSevenExit_pants (a b : ℤ) (s : cuffRegion fixedCuffBase) (h : Band) :
    ‖((polygonZeroStripSevenExit a b s h).2.1 : ℂ) - 1‖ < 1 / 4 :=
  SelfCuffTraversal.exit_pants K 1 a b _

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)

local notation "j" => coreMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "bar" => barFortyFiveMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "T" => threeBarMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "A" => CableHandleAttachment.handlesMap H₁₂ K a₁₂ b₁₂ a₄₅ b₄₅ taperedEndCollars
local notation "C₂" => barFortyFiveBasedCover H₁₂ a₁₂ b₁₂ a₄₅ b₄₅
local notation "ov" => barOverlapImage H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "incoming" => polygonZeroCableToSeamFive H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "outgoing" => polygonZeroStripSevenExit (a₄₅ 1) (b₄₅ 1)

/-- The two native images of seam five agree in the final four-bar space. -/
theorem seamFive_core_bar (d : Domain) :
    j (seamFiveCollar d) = bar (collar K 1 (a₄₅ 1) (b₄₅ 1) d) := by
  let S := barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂
  apply congrArg ((T).comp A)
  exact (core_eq_bar_iff S K a₄₅ b₄₅ _ _).mpr ⟨.inr d, rfl, rfl⟩

/-- The whole strip-7 self passage, starting at the preceding connector's
endpoint and ending in the native pants disk about one. -/
def polygonZeroStripSeven (s : cuffRegion fixedCuffBase) (h : Band) :
    Path (j (seamFiveCollar (outerCableSeamFiveParameter s h))) (j (seamFiveCollar (outgoing s h))) :=
  ((SelfCuffTraversal.path K 1 (a₄₅ 1) (b₄₅ 1) (polygonZeroStripSevenEntry s h)).map (bar).continuous).cast
    (seamFive_core_bar H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ _) (seamFive_core_bar H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ _)

local notation "strip" => polygonZeroStripSeven H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃

/-- The self passage has the actual bar-45 placement for the reversed
strip 7 of the polygon circuit. -/
theorem polygonZeroStripSeven_placement (s : cuffRegion fixedCuffBase) (h : Band) :
    PassagePlacement H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ (s.val, h) (strip s h) (.strip 7 false) := by
  have side (d : Domain) : j (seamFiveCollar d) ∈ ov (s.val, h) .b45 1 := by
    let x := BarAttachment.coreMap barTwelveSeamPair H₁₂ a₁₂ b₁₂ (seamFiveCollar d)
    have hm : x ∈ (C₂).overlaps.regions 1 := ⟨d,rfl⟩
    exact ⟨⟨x,hm⟩, congrArg ((T).comp A) (OpenGlue.inl_eq_inr ((C₂).overlaps.region_subset_source 1 hm)).symm⟩
  exact ⟨side _, side _, fun t ↦ ⟨SelfCuffTraversal.path K 1 (a₄₅ 1) (b₄₅ 1) (polygonZeroStripSevenEntry s h) t, rfl⟩⟩

/-- The explicit path through the self cuff reads the identity for any
core basing tails, with the marked polygon exponent hypotheses. -/
theorem polygonZeroStripSeven_reading (s : cuffRegion fixedCuffBase) (h : Band)
    (h₁₂ : a₁₂ 1 + b₁₂ 1 = 0) (h₄₅ : a₄₅ 1 + b₄₅ 1 = 1) (h₀₃ : a₀₃ 1 + b₀₃ 1 = 0)
    (α : Path (j oBase) (j (seamFiveCollar (outerCableSeamFiveParameter s h))))
    (β : Path (j oBase) (j (seamFiveCollar (outgoing s h))))
    (hα : ∀ t, α t ∈ range j) (hβ : ∀ t, β t ∈ range j) :
    toLoop (Path.Homotopic.Quotient.mk α ▷ Path.Homotopic.Quotient.mk (strip s h) ▷
      (Path.Homotopic.Quotient.mk β).symm) = 1 := by
  have hp := polygonZeroStripSeven_placement H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ s h
  have hread := PassagePlacement.read _ _ _ _ _ _ _ _ (s.val,h) h₁₂ h₄₅ h₀₃ hp α β hα hβ
  exact hread.trans (map_one _)

/-- The strip traversals form a continuous family in the physical four-bar
space over the full incoming cable section and band. -/
theorem continuous_polygonZeroStripSeven :
    Continuous (fun q : (cuffRegion fixedCuffBase × Band) × I ↦ strip q.1.1 q.1.2 q.2) := by
  have he : Continuous (fun q : cuffRegion fixedCuffBase × Band ↦ polygonZeroStripSevenEntry q.1 q.2) := by
    have hc : Continuous (fun q : cuffRegion fixedCuffBase × Band ↦ seamFiveStripEntryParam (q.1, 0)) :=
      seamFiveStripEntryParam_open.continuous.comp (continuous_fst.prodMk continuous_const)
    apply Continuous.subtype_mk _ _
    exact hc.congr (fun q ↦ seamFiveStripEntryParam_zero q.1 q.2)
  have hq : Continuous (fun q : (cuffRegion fixedCuffBase × Band) × I ↦
      (polygonZeroStripSevenEntry q.1.1 q.1.2, q.2)) := (he.comp continuous_fst).prodMk continuous_snd
  change Continuous (fun q : (cuffRegion fixedCuffBase × Band) × I ↦
    bar (SelfCuffTraversal.path K 1 (a₄₅ 1) (b₄₅ 1) (polygonZeroStripSevenEntry q.1.1 q.1.2) q.2))
  have hn : Continuous (fun q : (cuffRegion fixedCuffBase × Band) × I ↦
      SelfCuffTraversal.path K 1 (a₄₅ 1) (b₄₅ 1) (polygonZeroStripSevenEntry q.1.1 q.1.2) q.2) :=
    Continuous.comp (g := fun w : SelfCuffTraversal.Entry × I ↦ SelfCuffTraversal.path K 1 (a₄₅ 1) (b₄₅ 1) w.1 w.2)
      (f := fun q : (cuffRegion fixedCuffBase × Band) × I ↦ (polygonZeroStripSevenEntry q.1.1 q.1.2, q.2))
      (SelfCuffTraversal.continuous_path K 1 (a₄₅ 1) (b₄₅ 1)) hq
  exact Continuous.comp (g := fun z : K.Bar ↦ bar z)
    (f := fun q : (cuffRegion fixedCuffBase × Band) × I ↦
      SelfCuffTraversal.path K 1 (a₄₅ 1) (b₄₅ 1) (polygonZeroStripSevenEntry q.1.1 q.1.2) q.2)
    (bar).continuous hn

/-- The actual outer cable traversal, its core connector, and the entire
self-strip passage have exactly matching endpoints. -/
def polygonZeroCableThroughStripSeven (s : cuffRegion fixedCuffBase) (h : Band) :=
  (incoming s h).trans (strip s h)

/-- The joined physical passages retain the positive cable letter for
arbitrary basing paths in the core. -/
theorem polygonZeroCableThroughStripSeven_reading (s : cuffRegion fixedCuffBase) (h : Band)
    (h₁₂ : a₁₂ 1 + b₁₂ 1 = 0) (h₄₅ : a₄₅ 1 + b₄₅ 1 = 1) (h₀₃ : a₀₃ 1 + b₀₃ 1 = 0)
    (α : Path (j oBase) (cylinderMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ (leftEnd (s.val, h))))
    (β : Path (j oBase) (j (seamFiveCollar (outgoing s h))))
    (hα : ∀ t, α t ∈ range j) (hβ : ∀ t, β t ∈ range j) :
    let γ := polygonZeroCableThroughStripSeven H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ s h
    toLoop (Path.Homotopic.Quotient.mk α ▷ Path.Homotopic.Quotient.mk γ ▷ (Path.Homotopic.Quotient.mk β).symm) =
      paperStableLetter H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ (s.val,h) .b67 := by
  let d := seamFiveCollar (outerCableSeamFiveParameter s h)
  let m := (PathConnectedSpace.somePath oBase d).map (j).continuous
  have hm (t : I) : m t ∈ range j := ⟨_,rfl⟩
  have hj : toLoop (Path.Homotopic.Quotient.mk α ▷ Path.Homotopic.Quotient.mk (incoming s h) ▷ (Path.Homotopic.Quotient.mk m).symm) *
      toLoop (Path.Homotopic.Quotient.mk m ▷ Path.Homotopic.Quotient.mk (strip s h) ▷ (Path.Homotopic.Quotient.mk β).symm) =
      toLoop (Path.Homotopic.Quotient.mk α ▷ Path.Homotopic.Quotient.mk ((incoming s h).trans (strip s h)) ▷ (Path.Homotopic.Quotient.mk β).symm) := by
    apply toPathClass_injective _
    simp only [toPathClass_mul, toPathClass_toLoop, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc, left_cancelled]
  rw [polygonZeroCableToSeamFive_reading _ _ _ _ _ _ _ _ s h h₁₂ h₄₅ h₀₃ α m hα hm,
    polygonZeroStripSeven_reading _ _ _ _ _ _ _ _ s h h₁₂ h₄₅ h₀₃ m β hm hβ, mul_one] at hj
  exact hj.symm

end ExoticS4.KnotBar.FourBarAttachment
