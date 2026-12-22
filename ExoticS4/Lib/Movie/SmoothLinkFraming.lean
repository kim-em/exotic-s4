/- Integral comparison with the blackboard normal framing (F l.1276–1282). -/
module

public import ExoticS4.Lib.Movie.SmoothCrossingSigns
public import ExoticS4.Lib.Movie.NormalGauge
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import TauCeti.Topology.Circle.FreeLoop
public import TauCeti.Topology.Circle.Normalize

/-!
# Blackboard framing of the actual regular projection

The vertical vector is transverse to every tangent of the selected smooth link.
Its image under the transported original normal differential is therefore a
nowhere-zero complex function on each original component circle. Its negative
degree compares the original vector framing with the vertical transverse field.
A nonvanishing interpolation identifies this degree with the actual in-plane
blackboard normal; the interpolation is proved on the entire original component.
This integer does not by itself construct a global checkerboard diagram, identify
its crossing leaves, or prove the push-off intersection formula of F l.1278–1280.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti SmoothLinkProjectionGenericity
open scoped ContDiff Manifold Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable (L : FramedLink) (p : LinkPole L)

/-- The positive reparametrizations in the already constructed simultaneous
ambient comparison (F l.1189–1195, 1276–1282). -/
def parameterChange (i : Fin (SphericalLinkCircles.count L)) : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
  (exists_positive_ambient_comparison L p).choose i

/-- The same ambient motion that constructs the actual regular projection,
retaining the original normal equation (F l.1276–1282). -/
def ambientComparison : Diffeotopy (𝓡 3) ∞ E3 :=
  (exists_positive_ambient_comparison L p).choose_spec.choose

/-- The selected motion reaches the actual smooth component pointwise, in its
positive circle parameter (F l.1189–1195, 1276–1282). -/
theorem ambientComparison_apply (i : Fin (SphericalLinkCircles.count L)) (z : Circle) :
    ambientComparison L p (1, SphericalLinkCircles.projected L p i (parameterChange L p i z)) =
      point L p ⟨i, z⟩ := by
  simpa only [parameterChange, ambientComparison, Diffeomorph.symm_apply_apply] using
    (exists_positive_ambient_comparison L p).choose_spec.choose_spec.choose_spec.2.2.2.1
      i (parameterChange L p i z)

/-- The full original normal equation transported to the chosen regular
projection (F l.1276–1282). -/
def normalEquation : E3 → E2 :=
  SphericalLinkCircles.transportedEquation L p (ambientComparison L p) 1

/-- The transported equation vanishes on every actual smooth component
(F l.1276–1282). -/
theorem normalEquation_zero (i : Fin (SphericalLinkCircles.count L)) (z : Circle) :
    normalEquation L p (point L p ⟨i, z⟩) = 0 := by
  rw [← ambientComparison_apply L p i z]
  exact SphericalLinkCircles.transportedEquation_zero L p _ i 1 _

/-- Smoothness of the original normal equation near every actual point of
the regular projection (F l.1276–1282). -/
theorem contDiffAt_normalEquation (i : Fin (SphericalLinkCircles.count L)) (z : Circle) :
    ContDiffAt ℝ ∞ (normalEquation L p) (point L p ⟨i, z⟩) := by
  rw [← ambientComparison_apply L p i z]
  exact contMDiffAt_iff_contDiffAt.mp
    (SphericalLinkCircles.smooth_transportedEquation L p _ i 1 _)

/-- Both ordered normal covectors remain independent after the same
ambient motion (F l.1276–1282). -/
theorem surjective_normalEquation (i : Fin (SphericalLinkCircles.count L)) (z : Circle) :
    Surjective (fderiv ℝ (normalEquation L p) (point L p ⟨i, z⟩)) := by
  rw [← ambientComparison_apply L p i z]
  exact isRegularPoint_iff_surjective_fderiv.mp
    (SphericalLinkCircles.regular_transportedEquation L p _ i 1 _)

/-- Actual positively parametrized spatial tangent, before applying the
planar projection (F l.1276–1282). -/
def spatialVelocity (x : Parameter L) : E3 :=
  deriv (fun t => point L p ⟨x.1, Circle.exp t⟩) (Complex.arg x.2)

/-- Planar projection of the actual tangent is the previously constructed
nonzero blue velocity (F l.582–586, 1276–1282). -/
theorem plane_spatialVelocity (x : Parameter L) :
    plane (spatialVelocity L p x) = blueVelocity L p x := by
  have hd : DifferentiableAt ℝ (fun t => point L p ⟨x.1, Circle.exp t⟩)
      (Complex.arg x.2) :=
    (contMDiff_iff_contDiff.mp ((isSmoothEmbedding_component L p x.1).contMDiff.comp
      contMDiff_circleExp)).differentiable (by simp) _
  exact (plane.hasFDerivAt.comp_hasDerivAt _ hd.hasDerivAt).deriv.symm

/-- The retained normal differential annihilates the actual oriented
tangent (F l.1276–1282). -/
theorem normalEquation_spatialVelocity (x : Parameter L) :
    fderiv ℝ (normalEquation L p) (point L p x) (spatialVelocity L p x) = 0 := by
  have hd : DifferentiableAt ℝ (fun t => point L p ⟨x.1, Circle.exp t⟩)
      (Complex.arg x.2) :=
    (contMDiff_iff_contDiff.mp ((isSmoothEmbedding_component L p x.1).contMDiff.comp
      contMDiff_circleExp)).differentiable (by simp) _
  have hn := ((contDiffAt_normalEquation L p x.1 (Circle.exp (Complex.arg x.2))).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt (Complex.arg x.2) hd.hasDerivAt
  have heq : (normalEquation L p ∘ fun t => point L p ⟨x.1, Circle.exp t⟩) =
      fun _ => 0 :=
    funext fun t => normalEquation_zero L p x.1 (Circle.exp t)
  simpa only [heq, deriv_const, Circle.exp_arg, Sigma.eta, spatialVelocity] using hn.deriv.symm

/-- The vertical transverse vector never lies in the tangent line of a
regular projection. Its normal coordinate is nonzero on every component;
no framing hypothesis is added (F l.1276–1282). -/
theorem normalEquation_vertical_ne_zero (x : Parameter L) :
    fderiv ℝ (normalEquation L p) (point L p x) (EuclideanSpace.single 2 1) ≠ 0 := by
  let A := (fderiv ℝ (normalEquation L p) (point L p x)).toLinearMap
  have hr : Module.finrank ℝ (LinearMap.ker A) = 1 := by
    have h := A.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (surjective_normalEquation L p x.1 x.2),
      finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h
    omega
  intro hz
  have hv : (EuclideanSpace.single 2 1 : E3) ≠ 0 := by
    intro h
    have := congrArg (fun v : E3 => v 2) h
    simp [EuclideanSpace.single] at this
  have hk := eq_span_singleton_of_mem_of_finrank_eq_one hr
    (show EuclideanSpace.single 2 1 ∈ LinearMap.ker A from hz) hv
  have ht : spatialVelocity L p x ∈ LinearMap.ker A := normalEquation_spatialVelocity L p x
  rw [hk] at ht
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ht
  have hplane := congrArg plane hc
  have hvertical : plane (EuclideanSpace.single 2 1) = 0 := by
    simp [plane, EuclideanSpace.proj, EuclideanSpace.single]
  exact blueVelocity_ne_zero L p x (by
    rw [← plane_spatialVelocity]
    simpa only [map_smul, hvertical, smul_zero] using hplane.symm)

/-- The vertical transverse vector in the original ordered normal
coordinates, with first coordinate real and second imaginary (F l.1276–1282). -/
def verticalCoordinate (i : Fin (SphericalLinkCircles.count L)) (z : Circle) : ℂ :=
  normalComplex (fderiv ℝ (normalEquation L p) (point L p ⟨i, z⟩)
    (EuclideanSpace.single 2 1))

/-- The vertical normal coordinate never vanishes (F l.1276–1282). -/
theorem verticalCoordinate_ne_zero (i : Fin (SphericalLinkCircles.count L)) (z : Circle) :
    verticalCoordinate L p i z ≠ 0 :=
  fun h => normalEquation_vertical_ne_zero L p ⟨i, z⟩
    (normalComplex.injective (h.trans (map_zero normalComplex).symm))

/-- The coordinate varies continuously around the actual component;
local smoothness of the defining germ suffices (F l.1276–1282). -/
theorem continuous_verticalCoordinate (i : Fin (SphericalLinkCircles.count L)) :
    Continuous (verticalCoordinate L p i) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact normalComplex.continuous.continuousAt.comp
    ((((contDiffAt_normalEquation L p i z).continuousAt_fderiv (by simp)).comp
      (f := fun w : Circle => point L p ⟨i, w⟩)
      (isSmoothEmbedding_component L p i).contMDiff.continuous.continuousAt).clm_apply
        continuousAt_const)

/-- The direction of the actual vertical vector in the transported
normal coordinates (F l.1276–1282). -/
def verticalPhase (i : Fin (SphericalLinkCircles.count L)) : C(Circle, Circle) :=
  (⟨verticalCoordinate L p i, continuous_verticalCoordinate L p i⟩ :
    C(Circle, ℂ)).normalizeToCircle
    (verticalCoordinate_ne_zero L p i)

/-- Integral vector-framing correction to the blackboard framing. The minus
sign changes from the coordinates of the blackboard vector in the original
frame to the original frame relative to that vector (F l.1276–1282). -/
def framingCorrection (i : Fin (SphericalLinkCircles.count L)) : ℤ :=
  -(verticalPhase L p i).circleDegree

/-- The actual normal coordinate is its positive length times the
constructed direction. Thus the integer comes from the retained differential,
not from an arbitrarily assigned decoration (F l.1276–1282). -/
theorem verticalCoordinate_eq_norm_mul_phase
    (i : Fin (SphericalLinkCircles.count L)) (z : Circle) :
    verticalCoordinate L p i z =
      (‖verticalCoordinate L p i z‖ : ℂ) * (verticalPhase L p i z : ℂ) :=
  (ContinuousMap.norm_mul_normalizeToCircle_apply
    (⟨verticalCoordinate L p i, continuous_verticalCoordinate L p i⟩ : C(Circle, ℂ))
      (verticalCoordinate_ne_zero L p i) z).symm

/-- The monomial with exactly the integral normal-framing correction,
retaining the actual initial direction (F l.1276–1282). -/
def standardFramingPhase (i : Fin (SphericalLinkCircles.count L)) : C(Circle, Circle) :=
  Circle.freeLoopHomotopyEquiv.symm
    (-(framingCorrection L p i), verticalPhase L p i 1)

/-- The monomial exponent is the opposite of the vector-framing correction
(F l.1276–1282). -/
theorem standardFramingPhase_apply (i : Fin (SphericalLinkCircles.count L)) (z : Circle) :
    standardFramingPhase L p i z =
      verticalPhase L p i 1 * z ^ (-(framingCorrection L p i)) :=
  Circle.freeLoopHomotopyEquiv_symm_apply _ z

/-- The actual loop of normal directions is homotopic to the monomial
with its computed integer exponent. This classifies this vector-coordinate
loop, without asserting an ambient isotopy of full defining germs
(F l.1276–1282). -/
theorem verticalPhase_homotopic_standard (i : Fin (SphericalLinkCircles.count L)) :
    (verticalPhase L p i).Homotopic (standardFramingPhase L p i) := by
  obtain ⟨H⟩ := Circle.freeLoopHomotopyEquiv.left_inv
  have h : (standardFramingPhase L p i).Homotopic (verticalPhase L p i) := by
    refine ⟨{ toFun := fun q => H (q.1, verticalPhase L p i) q.2
              continuous_toFun := ?_
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · exact continuous_eval.comp
        ((H.continuous.comp (continuous_fst.prodMk continuous_const)).prodMk continuous_snd)
    · intro z
      have h := congrArg (fun f : C(Circle, Circle) => f z) (H.apply_zero (verticalPhase L p i))
      simp only [ContinuousMap.comp_apply, ContinuousMap.HomotopyEquiv.coe_invFun] at h
      simpa only [Circle.freeLoopHomotopyEquiv_apply,
        standardFramingPhase, framingCorrection, neg_neg] using h
    · intro z
      exact congrArg (fun f : C(Circle, Circle) => f z) (H.apply_one (verticalPhase L p i))
  exact h.symm

/-- A positive integer rotation of the dual normal vector frame multiplies
its covector coordinates by the inverse monomial. The computed correction
therefore increases by exactly that integer (F l.1276–1282). -/
theorem framingCorrection_mul_inverse_rotation (i : Fin (SphericalLinkCircles.count L)) (n : ℤ) :
    -((verticalPhase L p i) * Circle.freeLoopHomotopyEquiv.symm (-n, 1)).circleDegree =
      framingCorrection L p i + n := by
  simp [framingCorrection, add_comm]

/-- Angular derivatives agree at any two lifts of the same circle point.
This removes the discontinuity of the principal argument from the tangent
field (F l.1276–1282). -/
theorem deriv_comp_exp_eq_of_exp_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Circle → V) {a b : ℝ} (h : Circle.exp a = Circle.exp b) :
    deriv (f ∘ Circle.exp) a = deriv (f ∘ Circle.exp) b := by
  have heq : (fun t => (f ∘ Circle.exp) (t + a)) =
      (fun t => (f ∘ Circle.exp) (t + b)) := by
    ext t
    simp only [Function.comp_apply, Circle.exp_add, h]
  simpa only [deriv_comp_add_const, zero_add] using
    congrArg (fun g : ℝ → V => deriv g 0) heq

/-- The positive blue velocity is continuous on the original component
circle, including across the principal-argument cut (F l.1276–1282). -/
theorem continuous_blueVelocity (i : Fin (SphericalLinkCircles.count L)) :
    Continuous (fun z : Circle => blueVelocity L p ⟨i, z⟩) := by
  apply Circle.isAddQuotientCoveringMap_exp.isOpenQuotientMap.isQuotientMap.continuous_iff.mpr
  have heq : (fun t => blueVelocity L p ⟨i, Circle.exp t⟩) =
      deriv ((fun z => projectedPoint L p ⟨i, z⟩) ∘ Circle.exp) := by
    funext t
    exact deriv_comp_exp_eq_of_exp_eq (fun z => projectedPoint L p ⟨i, z⟩)
      (Circle.exp_arg (Circle.exp t))
  change Continuous (fun t => blueVelocity L p ⟨i, Circle.exp t⟩)
  rw [heq]
  exact (contMDiff_iff_contDiff.mp
    ((contMDiff_projectedPoint L p i).comp contMDiff_circleExp)).continuous_deriv (by simp)

/-- The actual in-plane blackboard normal is the positive quarter-turn
of the projected blue tangent, lifted with height zero (F l.1276–1282). -/
def blackboardVector (x : Parameter L) : E3 :=
  planeLift (-(blueVelocity L p x).2, (blueVelocity L p x).1)

/-- The retained normal differential is nonzero throughout the straight
interpolation from the vertical transverse vector to the actual in-plane
blackboard normal. Consequently these two references define the same
framing class (F l.1276–1282). -/
theorem normalEquation_interpolation_ne_zero (x : Parameter L) (s : ℝ) :
    fderiv ℝ (normalEquation L p) (point L p x)
      ((1 - s) • EuclideanSpace.single 2 1 + s • blackboardVector L p x) ≠ 0 := by
  let A := (fderiv ℝ (normalEquation L p) (point L p x)).toLinearMap
  have hr : Module.finrank ℝ (LinearMap.ker A) = 1 := by
    have h := A.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (surjective_normalEquation L p x.1 x.2),
      finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h
    omega
  have ht : spatialVelocity L p x ≠ 0 := fun h => blueVelocity_ne_zero L p x (by
    rw [← plane_spatialVelocity, h, map_zero])
  have hk := eq_span_singleton_of_mem_of_finrank_eq_one hr
    (show spatialVelocity L p x ∈ LinearMap.ker A from normalEquation_spatialVelocity L p x) ht
  intro hz
  have hmem : (1 - s) • EuclideanSpace.single 2 1 + s • blackboardVector L p x ∈
      LinearMap.ker A := hz
  rw [hk] at hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hp : c • blueVelocity L p x =
      s • (-(blueVelocity L p x).2, (blueVelocity L p x).1) := by
    simpa only [map_smul, map_add, plane_spatialVelocity, blackboardVector,
      show plane (planeLift (-(blueVelocity L p x).2, (blueVelocity L p x).1)) =
        (-(blueVelocity L p x).2, (blueVelocity L p x).1) from rightInverse_plane _,
      show plane (EuclideanSpace.single 2 1) = 0 by
        simp [plane, EuclideanSpace.proj, EuclideanSpace.single], smul_zero, zero_add] using
      congrArg plane hc
  have h₁ := congrArg Prod.fst hp
  have h₂ := congrArg Prod.snd hp
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_neg] at h₁ h₂
  have he : s * ((blueVelocity L p x).1 ^ 2 + (blueVelocity L p x).2 ^ 2) = 0 := by
    linear_combination (blueVelocity L p x).2 * h₁ - (blueVelocity L p x).1 * h₂
  have hv : (blueVelocity L p x).1 ^ 2 + (blueVelocity L p x).2 ^ 2 ≠ 0 := by
    intro h
    apply blueVelocity_ne_zero L p x
    apply Prod.ext <;> dsimp <;> nlinarith [sq_nonneg (blueVelocity L p x).1,
      sq_nonneg (blueVelocity L p x).2]
  have hs := (mul_eq_zero.mp he).resolve_right hv
  subst s
  exact normalEquation_vertical_ne_zero L p x (by simpa only [sub_zero, one_smul,
    zero_smul, add_zero] using hz)

/-- Actual normal coordinates along the interpolation to the in-plane
blackboard normal (F l.1276–1282). -/
def framingInterpolation (i : Fin (SphericalLinkCircles.count L)) :
    C(unitInterval × Circle, ℂ) where
  toFun q := normalComplex (fderiv ℝ (normalEquation L p) (point L p ⟨i, q.2⟩)
    ((1 - (q.1 : ℝ)) • EuclideanSpace.single 2 1 + (q.1 : ℝ) • blackboardVector L p ⟨i, q.2⟩))
  continuous_toFun := by
    have hc : Continuous (fun z : Circle => fderiv ℝ (normalEquation L p) (point L p ⟨i, z⟩)) :=
      continuous_iff_continuousAt.mpr fun z =>
        ((contDiffAt_normalEquation L p i z).continuousAt_fderiv (by simp)).comp
          (f := fun w : Circle => point L p ⟨i, w⟩)
          (isSmoothEmbedding_component L p i).contMDiff.continuous.continuousAt
    have hb : Continuous (fun z : Circle => blackboardVector L p ⟨i, z⟩) := by
      unfold blackboardVector
      exact planeLift.continuous.comp
        ((continuous_blueVelocity L p i).snd.neg.prodMk (continuous_blueVelocity L p i).fst)
    exact normalComplex.continuous.comp ((hc.comp continuous_snd).clm_apply
      (((continuous_const.sub continuous_fst.subtypeVal).smul continuous_const).add
        (continuous_fst.subtypeVal.smul (hb.comp continuous_snd))))

/-- The interpolation never passes through a zero normal coordinate
(F l.1276–1282). -/
theorem framingInterpolation_ne_zero (i : Fin (SphericalLinkCircles.count L))
    (q : unitInterval × Circle) : framingInterpolation L p i q ≠ 0 :=
  fun h => normalEquation_interpolation_ne_zero L p ⟨i, q.2⟩ q.1
    (normalComplex.injective (h.trans (map_zero normalComplex).symm))

/-- The actual direction of the in-plane blackboard normal in the original
ordered normal coordinates (F l.1276–1282). -/
def blackboardPhase (i : Fin (SphericalLinkCircles.count L)) : C(Circle, Circle) :=
  ((framingInterpolation L p i).normalizeToCircle
    (framingInterpolation_ne_zero L p i)).curry 1

/-- The vertical and in-plane reference vectors give homotopic loops of
normal coordinates on every actual component (F l.1276–1282). -/
theorem verticalPhase_homotopic_blackboard (i : Fin (SphericalLinkCircles.count L)) :
    (verticalPhase L p i).Homotopic (blackboardPhase L p i) := by
  refine ⟨{ toContinuousMap := (framingInterpolation L p i).normalizeToCircle
              (framingInterpolation_ne_zero L p i)
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro z
    apply Circle.ext
    change (((framingInterpolation L p i).normalizeToCircle
      (framingInterpolation_ne_zero L p i)) (0, z) : ℂ) = _
    simp only [ContinuousMap.coe_normalizeToCircle_apply, verticalPhase]
    simp only [framingInterpolation, ContinuousMap.coe_mk, Set.Icc.coe_zero,
      sub_zero, one_smul, zero_smul, add_zero, verticalCoordinate]
  · intro z
    exact ((framingInterpolation L p i).normalizeToCircle
      (framingInterpolation_ne_zero L p i)).curry_apply 1 z

/-- The constructed integral correction is the negative degree of the
actual in-plane blackboard normal in the original vector framing. This is
the componentwise framing comparison before the self-writhe and push-off
intersection calculation (F l.1276–1282). -/
theorem framingCorrection_eq_blackboardDegree (i : Fin (SphericalLinkCircles.count L)) :
    framingCorrection L p i = -(blackboardPhase L p i).circleDegree :=
  congrArg Neg.neg (verticalPhase_homotopic_blackboard L p i).circleDegree_eq

end ExoticS4.Movie.SmoothSphericalCrossings
