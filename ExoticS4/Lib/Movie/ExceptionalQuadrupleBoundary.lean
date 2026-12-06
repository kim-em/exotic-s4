module

public import ExoticS4.Lib.Movie.ExceptionalQuadrupleCurvature
public import ExoticS4.Lib.Movie.ExceptionalQuadrupleStills
import Mathlib.Topology.Order.IntermediateValue

/-!
# Boundary movies of the quadratic MM10 deformation

F l.599–601 and Bar-Natan Fig. 12, l.1285–1291 and 1313–1319.
At each nonzero outer time the quadratic example has an order-preserving
rescaling to the affine boundary movie. The two rescalings are defined on
separate boundary bands. They need no common extension at the singular time.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalQuadruple

open Set
open scoped ContDiff unitInterval

/-- Remove the quadratic correction continuously, from the curved charts
at parameter `0` to the affine reference at parameter `1`. -/
def quadraticSheet (u s : ℝ) (i : Fin 4) (q : Plane) : Ambient :=
  sheet 2 (s + (1 - u) * q.2 ^ 2) i q

/-- The positive planar rescaling in the still at normalized height `v`.
Its coefficient uses `h = (1 - u) * s`, so its denominators remain bounded
away from zero even as the physical movie-height band shrinks. -/
def boundaryFactor (h v : ℝ) : ℝ := 1 + h * v ^ 2

/-- Height in units of outer time, after straightening the boundary band. -/
def boundaryHeight (h v : ℝ) : ℝ := v / boundaryFactor h v

/-- On each fixed side, rescale the planar source coordinate and movie
height by the same factor, leaving the over/under coordinate unchanged. -/
def resizeBoundary (factor : ℝ) (p : Ambient) : Ambient :=
  (((p.1.1.1 / factor, p.1.1.2 / factor), p.1.2 / factor), p.2)

private theorem abs_mul_mul_lt_quarter {h v w : ℝ} (hh : |h| < 1 / 16)
    (hv : v ∈ Icc (-2 : ℝ) 2) (hw : w ∈ Icc (-2 : ℝ) 2) : |h * v * w| < 1 / 4 := by
  have hv' : |v| ≤ 2 := abs_le.mpr hv
  have hw' : |w| ≤ 2 := abs_le.mpr hw
  calc
    |h * v * w| = |h| * |v| * |w| := by rw [abs_mul, abs_mul]
    _ ≤ |h| * 2 * 2 := by gcongr
    _ < 1 / 4 := by linarith

private theorem abs_sub_boundaryFactor {h v : ℝ} (hh : |h| < 1 / 16)
    (hv : v ∈ Icc (-2 : ℝ) 2) : |boundaryFactor h v - 1| < 1 / 4 := by
  convert abs_mul_mul_lt_quarter hh hv hv using 2
  unfold boundaryFactor
  ring

/-- The planar rescaling is positive on the entire comparison band. -/
theorem boundaryFactor_pos {h v : ℝ} (hh : |h| < 1 / 16)
    (hv : v ∈ Icc (-2 : ℝ) 2) : 0 < boundaryFactor h v := by
  linarith [(abs_lt.mp (abs_sub_boundaryFactor hh hv)).1]

/-- The straightening preserves the order of movie heights throughout
the band, including at the R3 levels. -/
theorem strictMonoOn_boundaryHeight {h : ℝ} (hh : |h| < 1 / 16) :
    StrictMonoOn (boundaryHeight h) (Icc (-2 : ℝ) 2) := by
  intro v hv w hw hvw
  apply (div_lt_div_iff₀ (boundaryFactor_pos hh hv) (boundaryFactor_pos hh hw)).mpr
  have hp : 0 < 1 - h * v * w := by
    linarith [(abs_lt.mp (abs_mul_mul_lt_quarter hh hv hw)).2]
  have hd : w * boundaryFactor h v - v * boundaryFactor h w = (w - v) * (1 - h * v * w) := by
    unfold boundaryFactor
    ring
  exact sub_pos.mp (hd.symm ▸ mul_pos (sub_pos.mpr hvw) hp)

/-- The order-preserving rescaling covers a band containing all the affine
R3 events and room for end cuts. -/
theorem boundaryHeight_covers {h : ℝ} (hh : |h| < 1 / 16) :
    Icc (-(3 / 2) : ℝ) (3 / 2) ⊆ boundaryHeight h '' Icc (-2 : ℝ) 2 := by
  have hcont : ContinuousOn (boundaryHeight h) (Icc (-2 : ℝ) 2) :=
    continuousOn_id.div (by fun_prop [boundaryFactor]) fun _ hv => (boundaryFactor_pos hh hv).ne'
  apply (Icc_subset_Icc ?_ ?_).trans (intermediate_value_Icc (by norm_num) hcont)
  · have hv : (-2 : ℝ) ∈ Icc (-2 : ℝ) 2 := by norm_num
    apply (div_le_iff₀ (boundaryFactor_pos hh hv)).mpr
    linarith [(abs_lt.mp (abs_sub_boundaryFactor hh hv)).2]
  · have hv : (2 : ℝ) ∈ Icc (-2 : ℝ) 2 := by norm_num
    apply (le_div_iff₀ (boundaryFactor_pos hh hv)).mpr
    linarith [(abs_lt.mp (abs_sub_boundaryFactor hh hv)).2]

/-- On a fixed side the boundary rescaling carries all four lifted sheets
to the same affine movie, including the exact over/under depths. -/
theorem resizeBoundary_sheet (u s x v : ℝ) (i : Fin 4)
    (hF : boundaryFactor ((1 - u) * s) v ≠ 0) :
    let h := (1 - u) * s
    resizeBoundary (boundaryFactor h v) (quadraticSheet u s i (x, s * v)) =
      sheet 2 s i (x / boundaryFactor h v, s * boundaryHeight h v) := by
  have hs : s + (1 - u) * (s * v) ^ 2 = s * boundaryFactor ((1 - u) * s) v := by
    unfold boundaryFactor
    ring
  fin_cases i <;>
    simp only [resizeBoundary, quadraticSheet, boundaryHeight, sheet, hs, Prod.ext_iff,
      zero_div, eq_self, true_and, and_true]
  all_goals generalize hd : boundaryFactor ((1 - u) * s) v = d at *
  all_goals (try constructor) <;> field_simp [hF]

/-- The rescalings apply uniformly on the whole deformation interval for
sufficiently small outer times. -/
theorem abs_boundaryParameter {s : ℝ} (hs : |s| < 1 / 16) (u : I) :
    |(1 - (u : ℝ)) * s| < 1 / 16 := by
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr u.prop.2)]
  exact (mul_le_of_le_one_left (abs_nonneg s) (by linarith [u.prop.1])).trans_lt hs

/-- The ordered normal coordinates on the curved side in the rescaled
frame. The first equation is divided by a positive factor on the band.
The second coordinate is the original depth offset. -/
def quadraticBoundaryNormal (u s : ℝ) (i : Fin 4) (p : Ambient) : Plane :=
  let t := p.1.2
  (sheetEquation 2 (s + (1 - u) * t ^ 2) t i p.1.1 / (1 + (1 - u) * t ^ 2 / s),
    p.2 - (i.val : ℝ))

/-- The rescaling pulls back both ordered normal coordinates as functions
on the ambient boundary band, including off the four sheets. -/
theorem resizeBoundary_normal (u s v : ℝ) (hs : s ≠ 0) (i : Fin 4) (p : Ambient)
    (ht : p.1.2 = s * v) (hF : boundaryFactor ((1 - u) * s) v ≠ 0) :
    let z := resizeBoundary (boundaryFactor ((1 - u) * s) v) p
    (sheetEquation 2 s z.1.2 i z.1.1, z.2 - (i.val : ℝ)) =
      quadraticBoundaryNormal u s i p := by
  have hFactor : 1 + (1 - u) * (s * v) ^ 2 / s = boundaryFactor ((1 - u) * s) v := by
    have h : (1 - u) * (s * v) ^ 2 / s = ((1 - u) * s) * v ^ 2 :=
      (div_eq_iff hs).mpr (by ring)
    rw [h, boundaryFactor]
  have hTime : s + (1 - u) * (s * v) ^ 2 = s * boundaryFactor ((1 - u) * s) v := by
    unfold boundaryFactor
    ring
  fin_cases i <;> simp only [quadraticBoundaryNormal, resizeBoundary, sheetEquation, ht,
    hFactor, hTime, Prod.mk.injEq, and_true]
  all_goals generalize hd : boundaryFactor ((1 - u) * s) v = d at *
  all_goals field_simp [hF]

/-- The actual triple-height incidence is exactly the normalized affine
event equation on the band. The omitted-sheet labels are preserved. -/
theorem quadraticTriple_iff (u s v : ℝ) (hs : s ≠ 0) (i : Fin 4)
    (hF : boundaryFactor ((1 - u) * s) v ≠ 0) :
    (∃ p : Plane, ∀ j, j ≠ i → ∃ x, (quadraticSheet u s j (x, s * v)).1.1 = p) ↔
      boundaryHeight ((1 - u) * s) v = tripleHeight 2 1 i := by
  have hTime : s + (1 - u) * (s * v) ^ 2 = s * boundaryFactor ((1 - u) * s) v := by
    unfold boundaryFactor
    ring
  simp only [quadraticSheet, mem_projected_sheet_iff, hTime]
  simp only [triple_iff 2 _ _ _ (by norm_num), exists_and_left]
  have hpoint : ∃ p, p = triplePoint 2 (s * boundaryFactor ((1 - u) * s) v) i := ⟨_, rfl⟩
  rw [and_iff_left hpoint]
  have hSlope (a : ℝ) : tripleHeight 2 a i = a * tripleHeight 2 1 i := by
    fin_cases i <;> simp [tripleHeight, div_eq_mul_inv]
  rw [hSlope, mul_assoc, boundaryHeight, div_eq_iff hF, mul_comm _ (tripleHeight 2 1 i)]
  exact ⟨mul_left_cancel₀ hs, congrArg (s * ·)⟩

/-- All four labelled R3 heights exist uniquely in each quadratic boundary
band. Their order in normalized height is the reference order, and physical
height multiplies by the outer time. -/
theorem quadraticTriple_existsUnique {s : ℝ} (hs : s ≠ 0) (hsmall : |s| < 1 / 16)
    (u : I) (i : Fin 4) : ∃! v : ℝ, v ∈ Icc (-2 : ℝ) 2 ∧
      ∃ p : Plane, ∀ j, j ≠ i → ∃ x, (quadraticSheet u s j (x, s * v)).1.1 = p := by
  let h := (1 - (u : ℝ)) * s
  have hh : |h| < 1 / 16 := abs_boundaryParameter hsmall u
  have hi : tripleHeight 2 1 i ∈ Icc (-(3 / 2) : ℝ) (3 / 2) := by
    fin_cases i <;> norm_num [tripleHeight]
  obtain ⟨v, hv, heq⟩ := boundaryHeight_covers hh hi
  refine ⟨v, ⟨hv, (quadraticTriple_iff u s v hs i (boundaryFactor_pos hh hv).ne').mpr heq⟩,
    fun w hw => ?_⟩
  exact (strictMonoOn_boundaryHeight hh).injOn hw.1 hv
    (((quadraticTriple_iff u s w hs i (boundaryFactor_pos hh hw.1).ne').mp hw.2).trans heq.symm)

/-- A chamber of MM10 charts whose two boundary bands admit order-preserving
rescaling to the reference sheets, with positive planar scales and exact
lifted depths. The reference window contains all four R3 heights, in units
of outer time. This is a sufficient geometric chamber for the quadratic
path, within the chamber of germs with the reference event combinatorics. -/
def BoundaryRescalingChamber (C : ExceptionalModel.Charts) : Prop :=
  ∃ sheets : ℝ → Fin 4 → Plane → Ambient, C = ExceptionalModel.Charts.ofPlanar sheets ∧
    ∀ s : ℝ, s ≠ 0 → |s| < 1 / 16 →
      ∃ factor height : ℝ → ℝ,
        StrictMonoOn height (Icc (-2 : ℝ) 2) ∧
        Icc (-(3 / 2) : ℝ) (3 / 2) ⊆ height '' Icc (-2 : ℝ) 2 ∧
        ∀ v ∈ Icc (-2 : ℝ) 2, 0 < factor v ∧
          ∀ x i, resizeBoundary (factor v) (sheets s i (x, s * v)) =
            sheet 2 s i (x / factor v, s * height v)

/-- The curved obstruction of #433 has a chamber path to the affine model.
At every intermediate germ both boundary bands satisfy the rescaling
comparison. At zero outer time this definition is simply the smooth
quadratic sheet formula and requires no division by the outer time. -/
def quadraticChamberPath : ExceptionalModel.ChamberPath BoundaryRescalingChamber
    (ExceptionalModel.Charts.ofPlanar (sheet 2)) where
  sheet u s i q := ExceptionalModel.pack (quadraticSheet u s i q)
  smooth u i := by
    fin_cases i <;> simp only [ExceptionalModel.pack, quadraticSheet, sheet] <;> fun_prop
  continuous i := by
    fin_cases i <;> simp only [ExceptionalModel.pack, quadraticSheet, sheet] <;> fun_prop
  stays u := by
    refine ⟨quadraticSheet u, rfl, fun s _ hs => ?_⟩
    let h := (1 - (u : ℝ)) * s
    have hh : |h| < 1 / 16 := abs_boundaryParameter hs u
    exact ⟨boundaryFactor h, boundaryHeight h, strictMonoOn_boundaryHeight hh,
      boundaryHeight_covers hh, fun v hv =>
        ⟨boundaryFactor_pos hh hv, fun x i => resizeBoundary_sheet u s x v i
          (boundaryFactor_pos hh hv).ne'⟩⟩
  at_model := by
    funext s i q
    simp [quadraticSheet, ExceptionalModel.Charts.ofPlanar]

/-- The deformation starts with the actual curved sheets, including the
quadratic term used in the second-order obstruction. -/
@[simp] theorem quadraticChamberPath_initial : quadraticChamberPath.charts 0 =
    ExceptionalModel.Charts.ofPlanar curvedSheet := by
  change (⟨4, fun s i q => ExceptionalModel.pack (quadraticSheet 0 s i q)⟩ :
    ExceptionalModel.Charts) = ExceptionalModel.Charts.ofPlanar curvedSheet
  simp [ExceptionalModel.Charts.ofPlanar, curvedSheet, quadraticSheet]

end ExoticS4.Movie.ExceptionalQuadruple
