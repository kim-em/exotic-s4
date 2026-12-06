/-
The positive pole meridian and its signed comparison (F l.590–598, 1756–1762).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Reversal
public import ExoticS4.Lib.Movie.CollarTurn
public import ExoticS4.Lib.Movie.PolePath
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The fixed-link cylinder for a meridional pole loop

Use a disk meeting the link once with positive normal determinant. The pole
runs around its boundary. The moving chart has exactly the original axes
at both endpoints. In those coordinates the trace carries the pullback of
the fixed spherical normal equation. If the chart path also fixes the
underlying link pointwise, its coordinate trace has stationary carrier and
the original normal equation at both ends (F l.1756–1762). This is the
geometric input for a reader using an unframed movie and endpoint shifts.
-/

public noncomputable section

namespace ExoticS4.Movie

open Set Metric Function TauCeti
open scoped Manifold ContDiff

local notation "Sphere" => sphere (0 : E4) 1
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "AllTimes" => (⊤ : TopologicalSpace.Opens ℝ)

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

/-- F l.590–598, MWW Lemma 4.11. A positive meridional disk in the
normal orientation specified by the two defining equations of the link.
The map is smooth on a larger domain so its boundary gives a padded path. -/
structure PositiveMeridianDisk (L : FramedLink) where
  /-- Parameterization of a unit disk and an extension beyond its boundary. -/
  disk : E2 → Sphere
  /-- The padded disk is smooth in the sphere. -/
  smooth : ContMDiff 𝓘(ℝ, E2) (𝓡 3) ∞ disk
  /-- The closed disk has no self-identifications. -/
  injective : InjOn disk (closedBall 0 1)
  /-- Its unique link intersection is the disk center. -/
  meets : ∀ z ∈ closedBall (0 : E2) 1, (disk z : E4) ∈ linkSupport L ↔ z = 0
  /-- The differential at the intersection agrees with the ordered normal orientation. -/
  positive : 0 < LinearMap.det (fderiv ℝ (fun z => L.f (disk z)) 0).toLinearMap

namespace PositiveMeridianDisk

/-- A small positively oriented meridional disk exists through every
point of the actual framed link (F l.590–598, MWW Lemma 4.11).
The transverse plane is chosen using a right inverse of the supplied
normal differential, so its orientation is prescribed. -/
theorem exists_at {L : FramedLink} (p : LinkPole L) (x : p.support) :
    ∃ M : PositiveMeridianDisk L, M.disk 0 = PolePlacement.spherePoint p x := by
  obtain ⟨x, hx⟩ := x
  let D := fderiv ℝ p.equation x
  obtain ⟨T, hT⟩ := D.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (p.surjective_fderiv_equation hx))
  let φ (w : E2) := p.equation (x + T w)
  have hParamZero : x + T (0 : E2) = x := by simp
  have hφ : ContDiffAt ℝ ∞ φ 0 := by
    have hParamSmooth : ContDiffAt ℝ ∞ (fun w : E2 => x + T w) 0 := by fun_prop
    have hEquation : ContDiffAt ℝ ∞ p.equation (x + T (0 : E2)) :=
      hParamZero.symm ▸ p.contDiffAt_equation hx
    exact ContDiffAt.comp (f := fun w : E2 => x + T w) (g := p.equation) 0
      hEquation hParamSmooth
  have hParam : HasFDerivAt (fun w : E2 => x + T w) T 0 := by
    change HasFDerivAt ((fun _ : E2 => x) + (T : E2 → E3)) T 0
    simpa only [zero_add] using (hasFDerivAt_const x (0 : E2)).add T.hasFDerivAt
  have hDeriv : HasFDerivAt φ ((ContinuousLinearEquiv.refl ℝ E2).toContinuousLinearMap) 0 := by
    have hD : HasFDerivAt p.equation D (x + T (0 : E2)) :=
      hParamZero.symm ▸ ((p.contDiffAt_equation hx).differentiableAt (by simp)).hasFDerivAt
    change HasFDerivAt φ (ContinuousLinearMap.id ℝ E2) 0
    rw [← hT]
    exact hD.comp 0 hParam
  let E := hφ.toOpenPartialHomeomorph φ hDeriv (by simp)
  have hSource : (0 : E2) ∈ E.source := hφ.mem_toOpenPartialHomeomorph_source hDeriv (by simp)
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp E.open_source 0 hSource
  let ε := r / 2
  have hε : 0 < ε := half_pos hr
  have hSmall (w : E2) (hw : w ∈ closedBall 0 1) : ε • w ∈ E.source :=
    hBall (mem_ball_zero_iff.mpr (calc
      ‖ε • w‖ = ε * ‖w‖ := by simp [norm_smul, abs_of_pos hε]
      _ ≤ ε := mul_le_of_le_one_right hε.le (mem_closedBall_zero_iff.mp hw)
      _ < r := half_lt_self hr))
  let disk (w : E2) : Sphere := (stereographic' 3 p.point).symm (x + T (ε • w))
  have hSmooth : ContMDiff 𝓘(ℝ, E2) (𝓡 3) ∞ disk :=
    (isSmoothEmbedding_stereographic'_symm p.point).contMDiff.comp
      ((contDiff_const.add (T.contDiff.comp (contDiff_id.const_smul ε))).contMDiff)
  have hInjective : InjOn disk (closedBall 0 1) := by
    intro w hw v hv he
    have hφeq : φ (ε • w) = φ (ε • v) := congrArg (fun u : Sphere => L.f u) he
    exact (smul_right_injective E2 hε.ne') (E.injOn (hSmall w hw) (hSmall v hv) hφeq)
  have hMeets (w : E2) (hw : w ∈ closedBall 0 1) :
      (disk w : E4) ∈ linkSupport L ↔ w = 0 := by
    constructor
    · intro h
      have hZero : φ 0 = 0 := by
        change p.equation (x + T (0 : E2)) = 0
        rw [hParamZero]
        exact L.f_eq_zero _ hx.1
      have hφeq : φ (ε • w) = φ 0 := (L.f_eq_zero _ h.1).trans hZero.symm
      exact (smul_eq_zero.mp (E.injOn (hSmall w hw) hSource hφeq)).resolve_left hε.ne'
    · rintro rfl
      change p.lift (x + T (ε • (0 : E2))) ∈ linkSupport L
      simpa only [smul_zero, hParamZero] using (show p.lift x ∈ linkSupport L from hx)
  have hScale : HasFDerivAt (fun w : E2 => ε • w)
      (ε • ContinuousLinearMap.id ℝ E2) 0 :=
    (ContinuousLinearMap.id ℝ E2).hasFDerivAt.const_smul ε
  have hNormal : fderiv ℝ (fun w : E2 => L.f (disk w)) 0 =
      ε • ContinuousLinearMap.id ℝ E2 := by
    have hAtScale : HasFDerivAt φ (ContinuousLinearMap.id ℝ E2) (ε • (0 : E2)) := by
      simpa only [smul_zero, ContinuousLinearEquiv.coe_refl] using hDeriv
    change fderiv ℝ (φ ∘ fun w : E2 => ε • w) 0 = ε • ContinuousLinearMap.id ℝ E2
    simpa only [ContinuousLinearMap.id_comp] using (hAtScale.comp 0 hScale).fderiv
  have hPositive : 0 < LinearMap.det (fderiv ℝ (fun w => L.f (disk w)) 0).toLinearMap := by
    rw [hNormal]
    change 0 < LinearMap.det (ε • LinearMap.id)
    simpa using pow_pos hε (Module.finrank ℝ E2)
  exact ⟨⟨disk, hSmooth, hInjective, hMeets, hPositive⟩, by
    simp [disk, PolePlacement.spherePoint]⟩

private def circlePoint (t : ℝ) : E2 :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]

private theorem circlePoint_one : circlePoint 1 = circlePoint 0 := by
  simp [circlePoint, Real.cos_two_pi, Real.sin_two_pi]

private theorem norm_circlePoint (t : ℝ) : ‖circlePoint t‖ = 1 := by
  have hs : ‖circlePoint t‖ ^ 2 = 1 := by
    simp [circlePoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hs)

private theorem smooth_circlePoint : ContDiff ℝ ∞ circlePoint := by
  apply contDiff_piLp' 2
  intro j
  fin_cases j
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

variable {L : FramedLink} (M : PositiveMeridianDisk L)

/-- A full positive pole loop, parametrized by turns (MWW Lemma 4.11). -/
def track (t : ℝ) : Sphere := M.disk (circlePoint t)

/-- The actual parametrization of the positive boundary of the meridian disk. -/
theorem track_eq_disk (t : ℝ) :
    M.track t = M.disk (WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]) :=
  congrArg M.disk (show circlePoint t = _ from rfl)

@[simp] theorem track_one : M.track 1 = M.track 0 :=
  congrArg M.disk circlePoint_one

theorem avoids_track (t : ℝ) : (M.track t : E4) ∉ linkSupport L := by
  have hmem : circlePoint t ∈ closedBall 0 1 := by
    simp [norm_circlePoint]
  exact fun h => by
    have hzero := (M.meets _ hmem).mp h
    simpa [hzero] using norm_circlePoint t

/-- The reference pole of the meridional path (F l.590–591). -/
def base : LinkPole L := ⟨M.track 0, M.avoids_track 0⟩

private theorem smooth_track :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (M.track ∘ (Subtype.val : AllTimes → ℝ)) :=
  M.smooth.comp (smooth_circlePoint.contMDiff.comp contMDiff_subtypeVal)

/-- A specified lift of the positive meridional path to whole oriented
charts, using the quaternionic choice from GM.4 (F l.590–598). -/
def placement : PolePlacement AllTimes :=
  PolePlacement.ofSpherePath M.base.point _ (smooth_track M)

@[simp] theorem pole_placement (t : AllTimes) :
    M.placement.pole M.base.point t = M.track t :=
  PolePlacement.ofSpherePath_pole _ _ _ _

/-- At both ends the whole chosen chart returns, so the two readings have
the same directly pulled back defining equation (F l.1756–1762). -/
theorem placement_returns (t : AllTimes) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) (u : Sphere) :
    M.placement.motion (t, u) = (t, u) :=
  PolePlacement.ofSpherePath_returns _ _ _ _ (by rcases ht with h | h <;> simp [base, h]) u

/-- Contract the pole towards its base point across the meridional disk.
The building block in MWW Lemma 4.11 is the single passage through the
fixed link during this contraction (F l.590–598). -/
def contractingTrack (s t : ℝ) : Sphere :=
  M.disk ((1 - s) • circlePoint 0 + s • circlePoint t)

/-- This contraction is based at the same admissible pole on the two
vertical edges and has the prescribed meridian as its last path (MWW Lemma 4.11). -/
theorem contractingTrack_boundary :
    (∀ t, M.contractingTrack 0 t = M.base.point) ∧
    (∀ t, M.contractingTrack 1 t = M.track t) ∧
    (∀ s, M.contractingTrack s 0 = M.base.point) ∧
    (∀ s, M.contractingTrack s 1 = M.base.point) := by
  simp [contractingTrack, track, base, circlePoint_one, ← add_smul]

private theorem circlePoint_zero_collision {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - s) • circlePoint 0 + s • circlePoint t = 0 ↔ s = 1 / 2 ∧ t = 1 / 2 := by
  constructor
  · intro h
    have hsEq : s = 1 - s := by
      have hEq := congrArg norm (eq_neg_of_add_eq_zero_right h)
      simpa [norm_smul, norm_circlePoint, abs_of_nonneg hs.1,
        abs_of_nonneg (sub_nonneg.mpr hs.2)] using hEq
    have hsHalf : s = 1 / 2 := by linarith
    have hRe := congrArg (fun z : E2 => z 0) h
    have hCos : Real.cos (2 * Real.pi * t) = -1 := by
      have hh : 1 - 1 / 2 + 1 / 2 * Real.cos (2 * Real.pi * t) = 0 := by
        simpa [hsHalf, circlePoint] using hRe
      linarith
    obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.mp hCos
    have hk' : (1 + (k : ℝ) * 2) = 2 * t := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      linear_combination hk
    have hkLower : (-1 : ℤ) < k := by
      exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith [ht.1])
    have hkUpper : k < (1 : ℤ) := by
      exact_mod_cast (show (k : ℝ) < (1 : ℝ) by linarith [ht.2])
    have hkZero : k = 0 := by omega
    exact ⟨hsHalf, by simp [hkZero] at hk'; linarith⟩
  · rintro ⟨rfl, rfl⟩
    have hAngle : 2 * Real.pi * (1 / 2) = Real.pi := by ring
    exact PiLp.ext fun j => by fin_cases j <;> norm_num [circlePoint, hAngle]

/-- The straight contraction in the positive meridian disk meets the link
at exactly one point of the parameter square (MWW Lemma 4.11). -/
theorem contractingTrack_meets_iff {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (M.contractingTrack s t : E4) ∈ linkSupport L ↔ s = 1 / 2 ∧ t = 1 / 2 := by
  apply (M.meets _ ?_).trans (circlePoint_zero_collision hs ht)
  rw [mem_closedBall_zero_iff]
  calc
    _ ≤ ‖(1 - s) • circlePoint 0‖ + ‖s • circlePoint t‖ := norm_add_le _ _
    _ = 1 := by simp [norm_smul, norm_circlePoint, abs_of_nonneg hs.1,
      abs_of_nonneg (sub_nonneg.mpr hs.2)]

private def halfTurn : E2 := WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2]

private def diskContraction (z : E2) : E2 :=
  (1 - z 0) • circlePoint 0 + z 0 • circlePoint (z 1)

private theorem smooth_diskContraction : ContDiff ℝ ∞ diskContraction :=
  show ContDiff ℝ ∞ (fun z : E2 => (1 - z 0) • circlePoint 0 + z 0 • circlePoint (z 1)) from
    ((contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).smul
      contDiff_const).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.smul
        (smooth_circlePoint.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))

private theorem fderiv_diskContraction (v : E2) :
    fderiv ℝ diskContraction halfTurn v = WithLp.toLp 2 ![-2 * v 0, -Real.pi * v 1] := by
  have hproj (j : Fin 2) : HasFDerivAt (fun z : E2 => z j)
      (EuclideanSpace.proj (𝕜 := ℝ) j) halfTurn :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have hArg := (hproj 1).const_mul (2 * Real.pi)
  have hcos := (Real.hasDerivAt_cos (2 * Real.pi * halfTurn 1)).comp_hasFDerivAt halfTurn hArg
  have hsin := (Real.hasDerivAt_sin (2 * Real.pi * halfTurn 1)).comp_hasFDerivAt halfTurn hArg
  have hx := ((hasFDerivAt_const (1 : ℝ) halfTurn).sub (hproj 0)).add ((hproj 0).mul hcos)
  have hy := (hproj 0).mul hsin
  have hDiff : DifferentiableAt ℝ diskContraction halfTurn :=
    smooth_diskContraction.differentiable (by simp) _
  have angle : 2 * Real.pi * halfTurn 1 = Real.pi := by
    simp [halfTurn]
    ring
  apply PiLp.ext
  intro j
  have hj := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp _ hDiff.hasFDerivAt).fderiv
  fin_cases j
  · have hf : (fun z : E2 => diskContraction z 0) =
        fun z : E2 => (1 - z 0) + z 0 * Real.cos (2 * Real.pi * z 1) := by
      funext z
      simp [diskContraction, circlePoint]
    have hDx := hx.fderiv
    change fderiv ℝ (fun z : E2 => (1 - z 0) + z 0 * Real.cos (2 * Real.pi * z 1))
      halfTurn = _ at hDx
    rw [← hf] at hDx
    have he := congrArg (fun T : E2 →L[ℝ] ℝ => T v) (hj.symm.trans hDx)
    simp only [Function.comp_apply, angle] at he
    simpa [halfTurn, two_mul] using he
  · have hf : (fun z : E2 => diskContraction z 1) =
        fun z : E2 => z 0 * Real.sin (2 * Real.pi * z 1) := by
      funext z
      simp [diskContraction, circlePoint]
    have hDy := hy.fderiv
    change fderiv ℝ (fun z : E2 => z 0 * Real.sin (2 * Real.pi * z 1)) halfTurn = _ at hDy
    rw [← hf] at hDy
    have he := congrArg (fun T : E2 →L[ℝ] ℝ => T v) (hj.symm.trans hDy)
    simp only [Function.comp_apply, angle] at he
    simpa [halfTurn, mul_assoc] using he

private theorem det_diskContraction :
    LinearMap.det (fderiv ℝ diskContraction halfTurn).toLinearMap = 2 * Real.pi := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (fderiv ℝ _ _).toLinearMap]
  simp only [Matrix.det_fin_two, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    OrthonormalBasis.coe_toBasis, fderiv_diskContraction,
    EuclideanSpace.basisFun_apply, PiLp.single_apply]
  norm_num

/-- Using contraction parameter first and movie time second, the unique
pole collision is positively transverse in the link's ordered normal plane
(F l.590–598, MWW Lemma 4.11). -/
theorem contractingTrack_positive :
    0 < LinearMap.det
      (fderiv ℝ (fun z : E2 => L.f (M.contractingTrack (z 0) (z 1)))
        (WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2])).toLinearMap := by
  have hZero : diskContraction halfTurn = 0 :=
    (circlePoint_zero_collision (by norm_num [halfTurn]) (by norm_num [halfTurn])).mpr
      (by norm_num [halfTurn])
  have hLink : (M.disk 0 : E4) ∈ linkSupport L := (M.meets _ (by simp)).mpr rfl
  have hDisk : ContDiff ℝ ∞ (fun w : E2 => (M.disk w : E4)) :=
    ((contMDiff_coe_sphere (n := 3)).comp M.smooth).contDiff
  have hOuter : DifferentiableAt ℝ (fun w : E2 => L.f (M.disk w)) 0 :=
    (((subset_of_mem_nhdsSet L.smooth) hLink.1).differentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)).comp 0 (hDisk.differentiable (by simp) 0)
  change 0 < LinearMap.det
    (fderiv ℝ ((fun w : E2 => L.f (M.disk w)) ∘ diskContraction) halfTurn).toLinearMap
  rw [fderiv_comp _ (hZero.symm ▸ hOuter) (smooth_diskContraction.differentiable (by simp) _)]
  change 0 < LinearMap.det
    ((fderiv ℝ (fun w : E2 => L.f (M.disk w)) (diskContraction halfTurn)).toLinearMap.comp
      (fderiv ℝ diskContraction halfTurn).toLinearMap)
  rw [LinearMap.det_comp, hZero, det_diskContraction]
  exact mul_pos M.positive (mul_pos two_pos Real.pi_pos)

end PositiveMeridianDisk

namespace PolePlacement

variable {S : TopologicalSpace.Opens ℝ} {L : FramedLink}

/-- The actual MWW Def. 4.10 trace in the complement of the moving pole
after applying the chosen spacetime chart (F l.590–598). -/
def fixedLinkTrace (A : PolePlacement S) (p : LinkPole L) : SurfaceData (S × E3) where
  carrier := {z | (A.lift p.point z : E4) ∈ linkSupport L}
  f := A.equation L p.point

/-- Membership in the fixed trace is membership at the actual lifted sphere point. -/
theorem mem_fixedLinkTrace (A : PolePlacement S) (p : LinkPole L) (z : S × E3) :
    z ∈ (A.fixedLinkTrace p).carrier ↔ (A.lift p.point z : E4) ∈ linkSupport L :=
  Iff.rfl

/-- At every reading point the defining values come from the original sphere equation. -/
theorem fixedLinkTrace_equation (A : PolePlacement S) (p : LinkPole L) (z : S × E3) :
    (A.fixedLinkTrace p).f z = L.f (A.lift p.point z) := by
  rfl

/-- A point in any source chart away from the moving pole reads with the
original carrier test and normal values (MWW Definition 4.10). -/
theorem fixedLinkTrace_at_project (A : PolePlacement S) (p : LinkPole L)
    (t : S) (u : Sphere) (hu : u ≠ A.pole p.point t) :
    let y := (t, A.project p.point (t, u))
    (y ∈ (A.fixedLinkTrace p).carrier ↔ (u : E4) ∈ linkSupport L) ∧
      (A.fixedLinkTrace p).f y = L.f u := by
  have h := A.lift_project p.point (t, u) hu
  simp [fixedLinkTrace, equation, h]

/-- The punctured-coordinate carrier is exactly the image of the whole
fixed link cylinder, with every time coordinate retained (MWW Def. 4.10). -/
theorem fixedLinkTrace_eq_projectedCylinder (A : PolePlacement S) (p : LinkPole L)
    (ha : ∀ t, (A.pole p.point t : E4) ∉ linkSupport L) :
    (A.fixedLinkTrace p).carrier =
      range (fun z : S × {u : Sphere | (u : E4) ∈ linkSupport L} =>
        (z.1, A.project p.point (z.1, z.2.val))) := by
  ext z
  constructor
  · intro hz
    exact ⟨(z.1, ⟨A.lift p.point z, hz⟩), Prod.ext rfl (A.project_lift p.point z)⟩
  · rintro ⟨⟨t, u⟩, rfl⟩
    have hne : u.val ≠ A.pole p.point t := fun h => ha t (h ▸ u.property)
    change (A.lift p.point (t, A.project p.point (t, u.val)) : E4) ∈ linkSupport L
    exact (A.lift_project p.point (t, u.val) hne).symm ▸ u.property

/-- For pointwise-fixed spherical carrier, the fixed-frame cylinder read
along the moving pole has the same underlying product carrier in moving
coordinates. Its normal equation can still vary in time (F l.1756–1762). -/
theorem fixedLinkTrace_carrier_eq_product (A : PolePlacement S) (p : LinkPole L)
    (hfix : ∀ (t : S) (u : Sphere), (u : E4) ∈ linkSupport L → A.motion (t, u) = (t, u)) :
    (A.fixedLinkTrace p).carrier = univ ×ˢ p.support := by
  ext z
  let u := (stereographic' 3 p.point).symm z.2
  change (A.lift p.point z : E4) ∈ linkSupport L ↔ z ∈ univ ×ˢ p.support
  have hA : A.motion (z.1, u) = (z.1, A.lift p.point z) :=
    Prod.ext (A.fst_motion _) rfl
  constructor
  · intro hz
    have hu : u = A.lift p.point z :=
      congrArg Prod.snd (A.motion.injective (hA.trans (hfix _ _ hz).symm))
    refine ⟨mem_univ _, ?_⟩
    change (u : E4) ∈ linkSupport L
    exact hu.symm ▸ hz
  · intro hz
    have hu : A.lift p.point z = u := congrArg Prod.snd (hA.symm.trans (hfix _ u hz.2))
    have hmem : (u : E4) ∈ linkSupport L := hz.2
    exact hu.symm ▸ hmem

/-- The full endpoint equation of the fixed-frame reading is the
unchanged equation in the original chart (F l.1756–1762). -/
theorem fixedLinkTrace_frame_at_return (A : PolePlacement S) (p : LinkPole L) (t : S)
    (h : ∀ u : Sphere, A.motion (t, u) = (t, u)) (x : E3) :
    (A.fixedLinkTrace p).f (t, x) = p.equation x := by
  change L.f ((A.motion (t, (stereographic' 3 p.point).symm x)).2 : E4) = p.equation x
  rw [h]
  rfl

private theorem lift_avoids_samePole {A B : PolePlacement S} {p : Sphere}
    (h : ∀ t, A.pole p t = B.pole p t) (z : S × E3) :
    A.lift p z ≠ B.pole p z.1 := by
  rw [← h z.1]
  exact A.lift_mem_poleComplement p z

private theorem smooth_samePoleAxes {A B : PolePlacement S} {p : Sphere}
    (h : ∀ t, A.pole p t = B.pole p t) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ∞
      (fun z : S × E3 => (z.1, B.project p (z.1, A.lift p z))) :=
  contMDiff_fst.prodMk fun z =>
    ContMDiffAt.comp (f := fun w : S × E3 => (w.1, A.lift p w)) (g := B.project p) z
      (B.contMDiffAt_project p (z.1, A.lift p z)
        (lift_avoids_samePole (A := A) (B := B) (p := p) h z))
      ((contMDiff_fst.prodMk (A.contMDiff_lift p)).contMDiffAt)

private theorem lift_samePole_project {A B : PolePlacement S} {p : Sphere}
    (h : ∀ t, A.pole p t = B.pole p t) (z : S × E3) :
    B.lift p (z.1, B.project p (z.1, A.lift p z)) = A.lift p z :=
  B.lift_project p (z.1, A.lift p z) (lift_avoids_samePole (A := A) (B := B) h z)

/-- Different axes along the same pole path have an exact
time-preserving change of coordinates of the punctured cylinder
(F l.596–598, MWW Def. 4.10). -/
def samePoleAxes (A B : PolePlacement S) (p : Sphere)
    (h : ∀ t, A.pole p t = B.pole p t) :
    (S × E3) ≃ₘ⟮((𝓘(ℝ, ℝ)).prod (𝓡 3)), ((𝓘(ℝ, ℝ)).prod (𝓡 3))⟯ (S × E3) where
  toFun z := (z.1, B.project p (z.1, A.lift p z))
  invFun z := (z.1, A.project p (z.1, B.lift p z))
  left_inv z := by
    change (z.1, A.project p (z.1, B.lift p (z.1, B.project p (z.1, A.lift p z)))) = z
    rw [lift_samePole_project (A := A) (B := B) h z, A.project_lift]
  right_inv z := by
    change (z.1, B.project p (z.1, A.lift p (z.1, A.project p (z.1, B.lift p z)))) = z
    rw [lift_samePole_project (A := B) (B := A) (fun t => (h t).symm) z, B.project_lift]
  contMDiff_toFun := smooth_samePoleAxes (A := A) (B := B) (p := p) h
  contMDiff_invFun := smooth_samePoleAxes (A := B) (B := A) (p := p) (fun t => (h t).symm)

/-- This coordinate change identifies every point of the fixed cylinder's
carrier and its original normal equation (F l.596–598, MWW Def. 4.10). -/
theorem samePoleAxes_fixedLinkTrace (A B : PolePlacement S) (p : LinkPole L)
    (h : ∀ t, A.pole p.point t = B.pole p.point t) (z : S × E3) :
    let w := A.samePoleAxes B p.point h z
    (w ∈ (B.fixedLinkTrace p).carrier ↔ z ∈ (A.fixedLinkTrace p).carrier) ∧
      (B.fixedLinkTrace p).f w = (A.fixedLinkTrace p).f z := by
  have hlift : B.lift p.point (A.samePoleAxes B p.point h z) = A.lift p.point z :=
    lift_samePole_project (A := A) (B := B) h z
  change ((B.lift p.point (A.samePoleAxes B p.point h z) : E4) ∈ linkSupport L ↔
      (A.lift p.point z : E4) ∈ linkSupport L) ∧
    L.f (B.lift p.point (A.samePoleAxes B p.point h z)) = L.f (A.lift p.point z)
  exact ⟨by rw [hlift], by rw [hlift]⟩

/-- When the original axes coincide at a time, the change of coordinates
fixes that entire still (F l.596–598). -/
theorem samePoleAxes_at_common_axes (A B : PolePlacement S) (p : Sphere)
    (h : ∀ t, A.pole p t = B.pole p t) (t : S)
    (haxis : ∀ u : Sphere, A.motion (t, u) = B.motion (t, u)) (x : E3) :
    A.samePoleAxes B p h (t, x) = (t, x) := by
  have hlift : A.lift p (t, x) = B.lift p (t, x) :=
    congrArg Prod.snd (haxis ((stereographic' 3 p).symm x))
  change (t, B.project p (t, A.lift p (t, x))) = (t, x)
  rw [hlift]
  exact Prod.ext rfl (B.project_lift p (t, x))

end PolePlacement

section Signed

open CategoryTheory ExoticS4.Gl2.Tangle

variable {R : Type*} [CommRing R] {P : ExoticS4.Gl2.Pigments R}
  {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
  (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))

/-- Reversing a pole meridian with a signed identity comparison gives the
same identity, using signed cancellation for the actual forward and reverse
readings (F l.596–598, MWW Lemma 4.11). -/
theorem collarTurn_reverse_eval_eq_id {D : Diagram P k Empty}
    (turn reverse : Gl2.Tangle.Movie Event D D)
    (forward : Cx.Homotopic (turn.map eventMap) (𝟙 D.complex))
    (cancel : Cx.Homotopic ((turn.then reverse).map eventMap) (𝟙 D.complex)) :
    Cx.Homotopic (reverse.map eventMap) (𝟙 D.complex) := by
  simpa only [Gl2.Tangle.Movie.map_then, Category.id_comp] using
    (forward.comp_left (reverse.map eventMap)).symm.trans cancel

/-- The independently evaluated reversible movie syntax supplies the
cancellation witness for the reversed pole reading (F l.596–598). -/
theorem reversibleCollarTurn_reverse_eval_eq_id {R₀ k₀ : Type}
    [CommRing R₀] [Invertible (2 : R₀)] [CommRing k₀] [Algebra k₀ R₀]
    {P₀ : ExoticS4.Gl2.Pigments R₀} {D : Diagram P₀ k₀ Empty}
    (turn : ReversibleClip (P := P₀) (k := k₀) D D)
    (forward : Cx.Homotopic (turn.toMovie.map ReidemeisterEvent.map) (𝟙 D.complex)) :
    Cx.Homotopic (turn.reverse.toMovie.map ReidemeisterEvent.map) (𝟙 D.complex) :=
  collarTurn_reverse_eval_eq_id ReidemeisterEvent.map _ _ forward turn.map_reverse_homotopic

end Signed

end ExoticS4.Movie
