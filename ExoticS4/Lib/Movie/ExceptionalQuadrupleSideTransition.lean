module

public import ExoticS4.Lib.Movie.ExceptionalQuadrupleBoundary
public import ExoticS4.Lib.Movie.ExceptionalQuadrupleWord
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Padded transitions for the quadratic MM10 chamber path

F l.596–601, 692–700 and Bar-Natan Fig. 12, l.1285–1291 and 1313–1319.
The exact height rescaling of the quadratic chamber path is a smooth
chart on a whole open band. Its inverse also transports regular cuts.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalQuadruple

open Set
open scoped ContDiff unitInterval

/-- The inverse branch of the normalized boundary height, continued
through the affine case `h = 0` (F l.596–601). -/
def inverseBoundaryHeight (h w : ℝ) : ℝ :=
  2 * w / (1 + Real.sqrt (1 - 4 * h * w ^ 2))

/-- The bound on the chamber parameter keeps both signs of the
denominators fixed on the closed band (F l.596–601). -/
theorem one_sub_mul_sq_pos {h v : ℝ} (hh : |h| < 1 / 16) (hv : v ∈ Icc (-2 : ℝ) 2) :
    0 < 1 - h * v ^ 2 := by
  have hsq : v ^ 2 ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hv.1)]
  have hm := mul_le_mul_of_nonneg_left hsq (abs_nonneg h)
  have ha := mul_le_mul_of_nonneg_right (le_abs_self h) (sq_nonneg v)
  linarith

/-- The radicand is the square of a strictly positive ratio. The
positive square root chooses the same inverse throughout the chamber
(F l.596–601). -/
theorem boundaryDiscriminant_eq {h v : ℝ} (hh : |h| < 1 / 16)
    (hv : v ∈ Icc (-2 : ℝ) 2) :
    1 - 4 * h * boundaryHeight h v ^ 2 = ((1 - h * v ^ 2) / boundaryFactor h v) ^ 2 := by
  unfold boundaryHeight
  field_simp [(boundaryFactor_pos hh hv).ne']
  unfold boundaryFactor
  ring

/-- The inverse is exact at every point of the padded band
(F l.596–601, 692–700). -/
theorem inverseBoundaryHeight_apply {h v : ℝ} (hh : |h| < 1 / 16)
    (hv : v ∈ Icc (-2 : ℝ) 2) : inverseBoundaryHeight h (boundaryHeight h v) = v := by
  have hpos := boundaryFactor_pos hh hv
  rw [inverseBoundaryHeight, boundaryDiscriminant_eq hh hv,
    Real.sqrt_sq (div_nonneg (one_sub_mul_sq_pos hh hv).le hpos.le)]
  have hdenom : 1 + (1 - h * v ^ 2) / boundaryFactor h v = 2 / boundaryFactor h v := by
    field_simp [hpos.ne']
    norm_num [boundaryFactor]
  rw [hdenom, boundaryHeight]
  field_simp [hpos.ne']

/-- The open target height band contains the closed interval around all
reference event heights (F l.596–601, 692–700). -/
theorem boundaryHeight_open_covers {h : ℝ} (hh : |h| < 1 / 16) :
    Icc (-(3 / 2) : ℝ) (3 / 2) ⊆ boundaryHeight h '' Ioo (-2 : ℝ) 2 := by
  intro w hw
  obtain ⟨v, hv, he⟩ := boundaryHeight_covers hh hw
  have hleft : boundaryHeight h (-2) < -(3 / 2) := by
    apply (div_lt_iff₀ (boundaryFactor_pos hh (by norm_num : (-2 : ℝ) ∈ Icc (-2 : ℝ) 2))).mpr
    have := (abs_lt.mp hh).2
    norm_num [boundaryFactor]
    linarith
  have hright : (3 / 2 : ℝ) < boundaryHeight h 2 := by
    apply (lt_div_iff₀ (boundaryFactor_pos hh (by norm_num : (2 : ℝ) ∈ Icc (-2 : ℝ) 2))).mpr
    have := (abs_lt.mp hh).2
    norm_num [boundaryFactor]
    linarith
  refine ⟨v, ⟨lt_of_le_of_ne hv.1 ?_, lt_of_le_of_ne hv.2 ?_⟩, he⟩
  · intro heq
    subst v
    exact (not_lt_of_ge hw.1) (he ▸ hleft)
  · intro heq
    subst v
    exact (not_lt_of_ge hw.2) (he ▸ hright)

/-- Exact open image of the normalized height chart (F l.596–601). -/
theorem boundaryHeight_image_Ioo {h : ℝ} (hh : |h| < 1 / 16) :
    boundaryHeight h '' Ioo (-2 : ℝ) 2 =
      Ioo (boundaryHeight h (-2)) (boundaryHeight h 2) := by
  apply ContinuousOn.image_Ioo_of_strictMonoOn (by norm_num)
  · exact continuousOn_id.div (by fun_prop [boundaryFactor])
      (fun _ hv => (boundaryFactor_pos hh hv).ne')
  · exact strictMonoOn_boundaryHeight hh

/-- The explicit inverse is smooth on the entire open target,
including at the affine end of the chamber (F l.596–601). -/
theorem contDiffOn_inverseBoundaryHeight {h : ℝ} (hh : |h| < 1 / 16) :
    ContDiffOn ℝ ∞ (inverseBoundaryHeight h)
      (Ioo (boundaryHeight h (-2)) (boundaryHeight h 2)) := by
  have hrad : ∀ w ∈ Ioo (boundaryHeight h (-2)) (boundaryHeight h 2), 1 - 4 * h * w ^ 2 ≠ 0 := by
    rw [← boundaryHeight_image_Ioo hh]
    rintro _ ⟨v, hv, rfl⟩
    rw [boundaryDiscriminant_eq hh (Ioo_subset_Icc_self hv)]
    exact pow_ne_zero _ (div_pos (one_sub_mul_sq_pos hh (Ioo_subset_Icc_self hv))
      (boundaryFactor_pos hh (Ioo_subset_Icc_self hv))).ne'
  exact (contDiffOn_const.mul contDiffOn_id).div
    (contDiffOn_const.add ((show ContDiffOn ℝ ∞ (fun w : ℝ => 1 - 4 * h * w ^ 2) _
      from by fun_prop).sqrt hrad)) (fun w _ => by positivity)

/-- Inverse ambient formula for the MM10 transition. Recover the physical
height and undo the planar scaling, leaving depth fixed (F l.596–601). -/
def restoreBoundary (h s : ℝ) (p : Ambient) : Ambient :=
  let v := inverseBoundaryHeight h (p.1.2 / s)
  let d := boundaryFactor h v
  (((d * p.1.1.1, d * p.1.1.2), s * v), p.2)

/-- The curved side in actual height coordinates, including open padding
beyond the regular end cuts (F l.596–601, 692–700). -/
def boundarySource (s : ℝ) : Set Ambient :=
  (fun p : Ambient => p.1.2 / s) ⁻¹' Ioo (-2 : ℝ) 2

/-- The corresponding open affine side in actual height coordinates
(F l.596–601, 692–700). -/
def boundaryTarget (h s : ℝ) : Set Ambient :=
  (fun p : Ambient => p.1.2 / s) ⁻¹' Ioo (boundaryHeight h (-2)) (boundaryHeight h 2)

/-- The forward ambient formula rescales the plane and movie height,
using the scale at the actual height of each point (F l.596–601). -/
def straightenBoundary (h s : ℝ) (p : Ambient) : Ambient :=
  resizeBoundary (boundaryFactor h (p.1.2 / s)) p

/-- At any height the relative rescaling uses the identical normalized
height formula for the whole spatial still (F l.596–601, 692–700). -/
theorem straightenBoundary_height (h : ℝ) {s : ℝ} (hs : s ≠ 0) (p : Ambient) :
    (straightenBoundary h s p).1.2 = s * boundaryHeight h (p.1.2 / s) := by
  change p.1.2 / boundaryFactor h (p.1.2 / s) = s * ((p.1.2 / s) / _)
  rw [← mul_div_assoc, mul_div_cancel₀ _ hs]

/-- The padded ambient transition is smooth in both directions, transports
the whole spatial still at each height, and leaves depth fixed
(F l.596–601 and 692–700). -/
theorem exists_smoothBoundaryTransition {h s : ℝ} (hh : |h| < 1 / 16) (hs : s ≠ 0) :
    ∃ e : OpenPartialHomeomorph Ambient Ambient,
      e.source = boundarySource s ∧ e.target = boundaryTarget h s ∧
      (e : Ambient → Ambient) = straightenBoundary h s ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hheight (p : Ambient) :
      (straightenBoundary h s p).1.2 / s = boundaryHeight h (p.1.2 / s) := by
    rw [straightenBoundary_height h hs, mul_div_cancel_left₀ _ hs]
  have hrecover (p : Ambient) : (restoreBoundary h s p).1.2 / s =
      inverseBoundaryHeight h (p.1.2 / s) := by
    change s * inverseBoundaryHeight h (p.1.2 / s) / s = _
    exact mul_div_cancel_left₀ _ hs
  have htarget {p : Ambient} (hp : p ∈ boundaryTarget h s) :
      ∃ v ∈ Ioo (-2 : ℝ) 2, boundaryHeight h v = p.1.2 / s := by
    change p.1.2 / s ∈ Ioo _ _ at hp
    rw [← boundaryHeight_image_Ioo hh] at hp
    exact hp
  have hopenS : IsOpen (boundarySource s) := isOpen_Ioo.preimage (by fun_prop)
  have hopenT : IsOpen (boundaryTarget h s) := isOpen_Ioo.preimage (by fun_prop)
  have hF : ContDiffOn ℝ ∞ (straightenBoundary h s) (boundarySource s) := by
    have hd : ContDiff ℝ ∞ (fun p : Ambient => boundaryFactor h (p.1.2 / s)) := by
      fun_prop [boundaryFactor]
    have hne : ∀ p ∈ boundarySource s, boundaryFactor h (p.1.2 / s) ≠ 0 :=
      fun _ hp => (boundaryFactor_pos hh (Ioo_subset_Icc_self hp)).ne'
    exact ((contDiffOn_fst.fst.fst.div hd.contDiffOn hne).prodMk
      (contDiffOn_fst.fst.snd.div hd.contDiffOn hne)).prodMk
      (contDiffOn_fst.snd.div hd.contDiffOn hne) |>.prodMk contDiffOn_snd
  have hG : ContDiffOn ℝ ∞ (restoreBoundary h s) (boundaryTarget h s) := by
    have hv := (contDiffOn_inverseBoundaryHeight hh).comp
      (show ContDiffOn ℝ ∞ (fun p : Ambient => p.1.2 / s) (boundaryTarget h s)
        from by fun_prop) (fun _ hp => hp)
    have hd : ContDiffOn ℝ ∞ (fun p : Ambient =>
        boundaryFactor h (inverseBoundaryHeight h (p.1.2 / s))) (boundaryTarget h s) :=
      (show ContDiff ℝ ∞ (boundaryFactor h) from by fun_prop [boundaryFactor]).comp_contDiffOn hv
    exact ((hd.mul contDiffOn_fst.fst.fst).prodMk (hd.mul contDiffOn_fst.fst.snd)).prodMk
      (contDiffOn_const.mul hv) |>.prodMk contDiffOn_snd
  let e : PartialEquiv Ambient Ambient :=
    { toFun := straightenBoundary h s
      invFun := restoreBoundary h s
      source := boundarySource s
      target := boundaryTarget h s
      map_source' := fun p hp => by
        change (straightenBoundary h s p).1.2 / s ∈ Ioo _ _
        rw [hheight, ← boundaryHeight_image_Ioo hh]
        exact ⟨_, hp, rfl⟩
      map_target' := fun p hp => by
        obtain ⟨v, hv, he⟩ := htarget hp
        change (restoreBoundary h s p).1.2 / s ∈ Ioo _ _
        rw [hrecover, ← he, inverseBoundaryHeight_apply hh (Ioo_subset_Icc_self hv)]
        exact hv
      left_inv' := fun p hp => by
        have hi := (congrArg (inverseBoundaryHeight h) (hheight p)).trans
          (inverseBoundaryHeight_apply hh (Ioo_subset_Icc_self hp))
        have hd := boundaryFactor_pos hh (Ioo_subset_Icc_self hp)
        simp only [restoreBoundary, hi]
        simp only [straightenBoundary, resizeBoundary, mul_div_cancel₀ _ hd.ne',
          mul_div_cancel₀ _ hs, Prod.mk.eta]
      right_inv' := fun p hp => by
        obtain ⟨v, hv, he⟩ := htarget hp
        have hi := inverseBoundaryHeight_apply hh (Ioo_subset_Icc_self hv)
        have hd := boundaryFactor_pos hh (Ioo_subset_Icc_self hv)
        have ht : s * v / boundaryFactor h v = p.1.2 := by
          rw [mul_div_assoc, ← show boundaryHeight h v = v / boundaryFactor h v from rfl,
            he, mul_div_cancel₀ _ hs]
        have hnew := (hrecover p).trans ((congrArg (inverseBoundaryHeight h) he.symm).trans hi)
        simp only [straightenBoundary, hnew]
        simp only [restoreBoundary, ← he, hi, resizeBoundary, mul_div_cancel_left₀ _ hd.ne',
          ht, Prod.mk.eta] }
  let chart : OpenPartialHomeomorph Ambient Ambient :=
    ⟨⟨e, hF.continuousOn, hG.continuousOn⟩, hopenS, hopenT⟩
  exact ⟨chart, rfl, rfl, rfl, hF, hG⟩

/-- Reading from lower to upper physical height gives the same order on
either side of the exceptional time, including when that time is negative
(F l.596–601). -/
theorem strictMonoOn_physicalBoundaryHeight {h s : ℝ} (hh : |h| < 1 / 16) (hs : s ≠ 0) :
    StrictMonoOn (fun t : ℝ => s * boundaryHeight h (t / s))
      ((fun t : ℝ => t / s) ⁻¹' Icc (-2 : ℝ) 2) := by
  intro t ht w hw htw
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · exact mul_lt_mul_of_neg_left
      (strictMonoOn_boundaryHeight hh hw ht ((div_lt_div_right_of_neg hneg).mpr htw)) hneg
  · exact mul_lt_mul_of_pos_left
      (strictMonoOn_boundaryHeight hh ht hw ((div_lt_div_iff_of_pos_right hpos).mpr htw)) hpos

/-- The smooth ambient transition in the quadratic chamber, with the
exact formulas on all four sheets and the full ordered normal equations
at every ambient point of the band (F l.596–601 and Fig. 12). -/
theorem exists_quadraticBoundaryTransition {s : ℝ} (hs : s ≠ 0) (hsmall : |s| < 1 / 16) (u : I) :
    let h := (1 - (u : ℝ)) * s
    ∃ e : OpenPartialHomeomorph Ambient Ambient,
      e.source = boundarySource s ∧ e.target = boundaryTarget h s ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ p ∈ e.source, (e p).1.2 = s * boundaryHeight h (p.1.2 / s) ∧ (e p).2 = p.2) ∧
      (∀ v ∈ Ioo (-2 : ℝ) 2, ∀ x i, e (quadraticSheet u s i (x, s * v)) =
        sheet 2 s i (x / boundaryFactor h v, s * boundaryHeight h v)) ∧
      ∀ p ∈ e.source, ∀ i,
        (sheetEquation 2 s (e p).1.2 i (e p).1.1, (e p).2 - (i.val : ℝ)) =
          quadraticBoundaryNormal u s i p := by
  let h := (1 - (u : ℝ)) * s
  have hh : |h| < 1 / 16 := abs_boundaryParameter hsmall u
  obtain ⟨e, hS, hT, heq, hF, hG⟩ := exists_smoothBoundaryTransition hh hs
  refine ⟨e, hS, hT, hF, hG, fun p _ => ?_, ?_, ?_⟩
  · rw [show e p = straightenBoundary h s p from congrFun heq p]
    exact ⟨straightenBoundary_height h hs p, rfl⟩
  · intro v hv x i
    have he : (quadraticSheet u s i (x, s * v)).1.2 / s = v := by
      fin_cases i <;> exact mul_div_cancel_left₀ _ hs
    simp only [heq, straightenBoundary, he]
    exact resizeBoundary_sheet u s x v i (boundaryFactor_pos hh (Ioo_subset_Icc_self hv)).ne'
  · intro p hp i
    have hv : p.1.2 / s ∈ Ioo (-2 : ℝ) 2 := show p ∈ boundarySource s from hS ▸ hp
    rw [show e p = straightenBoundary h s p from congrFun heq p]
    exact resizeBoundary_normal u s (p.1.2 / s) hs i p (mul_div_cancel₀ _ hs).symm
      (boundaryFactor_pos hh (Ioo_subset_Icc_self hv)).ne'

/-- The open portion of any regular reference cut in the normalized
height window has a unique preimage on the quadratic boundary band.
This supplies room at both ends of the MM10 decorated word
(F l.596–601 and 692–700). -/
theorem existsUnique_quadraticCut {h s w : ℝ} (hh : |h| < 1 / 16) (hs : s ≠ 0)
    (hw : w ∈ Icc (-(3 / 2) : ℝ) (3 / 2)) :
    ∃! t : ℝ, t / s ∈ Ioo (-2 : ℝ) 2 ∧ s * boundaryHeight h (t / s) = s * w := by
  obtain ⟨v, hv, he⟩ := boundaryHeight_open_covers hh hw
  refine ⟨s * v, ?_, ?_⟩
  · simp only [mul_div_cancel_left₀ _ hs, hv, he, and_self]
  · intro t ht
    have hte := (strictMonoOn_boundaryHeight hh).injOn (Ioo_subset_Icc_self ht.1)
      (Ioo_subset_Icc_self hv) ((mul_left_cancel₀ hs ht.2).trans he.symm)
    exact (mul_div_cancel₀ _ hs).symm.trans (congrArg (s * ·) hte)

/-- For a fixed nonzero outer time, transport a normalized reference
cut back along the quadratic chamber path (F l.596–601 and 692–700). -/
def quadraticCut (s u w : ℝ) : ℝ :=
  s * inverseBoundaryHeight ((1 - u) * s) w

/-- The explicit moving cut is the unique cut in the open comparison
band at the prescribed affine reference height (F l.596–601 and 692–700). -/
theorem quadraticCut_spec {s w : ℝ} (hs : s ≠ 0) (hsmall : |s| < 1 / 16) (u : I)
    (hw : w ∈ Icc (-(3 / 2) : ℝ) (3 / 2)) :
    quadraticCut s u w / s ∈ Ioo (-2 : ℝ) 2 ∧
      s * boundaryHeight ((1 - (u : ℝ)) * s) (quadraticCut s u w / s) = s * w := by
  have hh := abs_boundaryParameter hsmall u
  obtain ⟨v, hv, he⟩ := boundaryHeight_open_covers hh hw
  have hinv := (congrArg (inverseBoundaryHeight ((1 - (u : ℝ)) * s)) he.symm).trans
    (inverseBoundaryHeight_apply hh (Ioo_subset_Icc_self hv))
  simp only [quadraticCut, mul_div_cancel_left₀ _ hs, hinv, hv, he, and_self]

/-- The cut-height function is smooth jointly in the deformation parameter
and the reference level, including both ends of either closed interval
(F l.596–601 and 692–700). -/
theorem contDiffOn_quadraticCut {s : ℝ} (hsmall : |s| < 1 / 16) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => quadraticCut s p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-(3 / 2) : ℝ) (3 / 2)) := by
  let A := Icc (0 : ℝ) 1 ×ˢ Icc (-(3 / 2) : ℝ) (3 / 2)
  have hrad : ∀ p ∈ A, 1 - 4 * ((1 - p.1) * s) * p.2 ^ 2 ≠ 0 := by
    intro p hp
    have hh := abs_boundaryParameter hsmall ⟨p.1, hp.1⟩
    obtain ⟨v, hv, he⟩ := boundaryHeight_open_covers hh hp.2
    rw [← he, boundaryDiscriminant_eq hh (Ioo_subset_Icc_self hv)]
    exact pow_ne_zero _ (div_pos (one_sub_mul_sq_pos hh (Ioo_subset_Icc_self hv))
      (boundaryFactor_pos hh (Ioo_subset_Icc_self hv))).ne'
  change ContDiffOn ℝ ∞ (fun p : ℝ × ℝ =>
    s * (2 * p.2 / (1 + Real.sqrt (1 - 4 * ((1 - p.1) * s) * p.2 ^ 2)))) A
  exact contDiffOn_const.mul ((contDiffOn_const.mul contDiffOn_snd).div
    (contDiffOn_const.add ((show ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => 1 - 4 * ((1 - p.1) * s) * p.2 ^ 2) A from by fun_prop).sqrt hrad))
    (fun _ _ => by positivity))

/-- With a smaller outer-time bound, extend the same transition to
include all reference levels through normalized height two, with open
padding beyond that level (F l.596–601, 692–700). -/
theorem exists_expandedBoundaryTransition {h s : ℝ} (hh : |h| < 1 / 36) (hs : s ≠ 0) :
    ∃ e : OpenPartialHomeomorph Ambient Ambient,
      (e : Ambient → Ambient) = straightenBoundary h s ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ p : Ambient, p.1.2 / s ∈ Icc (-2 : ℝ) 2 → p ∈ e.target := by
  let c : ℝ := 3 / 2
  have hc : 0 < c := by norm_num [c]
  have hsmall : |h * c ^ 2| < 1 / 16 := by
    rw [abs_mul, abs_of_pos (pow_pos hc 2)]
    dsimp [c]
    nlinarith
  obtain ⟨e, _, hT, heq, hF, hG⟩ := exists_smoothBoundaryTransition hsmall (mul_ne_zero hs hc.ne')
  refine ⟨e, heq.trans (funext fun p => ?_), hF, hG, fun p hp => ?_⟩
  · change resizeBoundary (boundaryFactor (h * c ^ 2) (p.1.2 / (s * c))) p =
      resizeBoundary (boundaryFactor h (p.1.2 / s)) p
    congr 1
    rw [← div_div]
    unfold boundaryFactor
    field_simp [hc.ne']
  · have hw : p.1.2 / (s * c) ∈ Icc (-(3 / 2) : ℝ) (3 / 2) := by
      rw [← div_div]
      change p.1.2 / s / (3 / 2) ∈ Icc (-(3 / 2) : ℝ) (3 / 2)
      constructor <;> linarith [hp.1, hp.2]
    rw [hT]
    change p.1.2 / (s * c) ∈ Ioo _ _
    rw [← boundaryHeight_image_Ioo hsmall]
    exact boundaryHeight_open_covers hsmall hw

/-- The exact ten stills used in the signed crossing-word computation
lift into the padded chart after scaling the reference outer time to
the small nonzero outer time of the chamber path
(F l.596–601 and Bar-Natan Fig. 12 l.1285–1291). -/
theorem exists_referenceWordBoundaryTransition {s : ℝ} (hs : s ≠ 0)
    (hsmall : |s| < 1 / 36) (u : I) :
    let h := (1 - (u : ℝ)) * s
    ∃ e : OpenPartialHomeomorph Ambient Ambient,
      (e : Ambient → Ambient) = straightenBoundary h s ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ (positive : Bool) (stage : Fin 5) (p : Ambient),
        p.1.2 / s = gapHeight 2 1 (ReferenceWord.time positive) stage /
          ReferenceWord.time positive → p ∈ e.target := by
  have hh : |(1 - (u : ℝ)) * s| < 1 / 36 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr u.prop.2)]
    exact (mul_le_of_le_one_left (abs_nonneg s) (by linarith [u.prop.1])).trans_lt hsmall
  obtain ⟨e, he, hF, hG, covers⟩ := exists_expandedBoundaryTransition hh hs
  refine ⟨e, he, hF, hG, fun positive stage p hp => covers p ?_⟩
  rw [hp]
  cases positive <;> fin_cases stage <;>
    norm_num [ReferenceWord.time, gapHeight, positiveGapHeight, heightSlopeTriple]

end ExoticS4.Movie.ExceptionalQuadruple
