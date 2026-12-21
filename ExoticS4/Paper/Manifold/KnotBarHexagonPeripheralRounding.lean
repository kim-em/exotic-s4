import ExoticS4.Paper.Manifold.KnotBarHexagonRounding

/-!
# Regular peripheral curves in the rounded C7 central region

The three affine peripheral planes retain the original leg labels. The
restriction of the local rounding equation to each plane is the same
regular scalar equation in two variables (X 1493–1496). In particular,
the original four rectangular corners do not become singular points of
the retained peripheral curves. No standard positive pants parameters or
global exterior identification are inferred from this local calculation.
-/

open TauCeti Set Topology Function
open scoped Manifold ContDiff

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- The affine plane sections in the original leg order `2,0,1`
(X 1493–1496). -/
def centralHexagonPeripheralPlane (j : Fin 3) (s : ℝ) : ℝ × ℝ :=
  (![(s, 15 / 16 - s), (1 / 16, s), (s, 1 / 16)] : Fin 3 → ℝ × ℝ) j

/-- Every peripheral section has the same two distinct face-disk
endpoints (X 1493–1496). -/
def centralHexagonPeripheralPlanar (s : ℝ) : ℝ :=
  (11 / 16) * (3 / 4 - s) * (s - 3 / 16)

/-- The common equation of the three retained smooth peripheral curves
(X 1493–1496). -/
def centralHexagonPeripheralEquation (p : ℝ × ℝ) : ℝ :=
  expNegInvGlue (p.2 ^ 2 - 1) - centralHexagonPeripheralPlanar p.1

/-- Restriction to every labelled plane gives exactly the same equation
(X 1493–1496). -/
theorem centralHexagonPlanar_peripheralPlane (j : Fin 3) (s : ℝ) :
    centralHexagonPlanar (centralHexagonPeripheralPlane j s) =
      centralHexagonPeripheralPlanar s := by
  fin_cases j
  all_goals dsimp [centralHexagonPlanar, centralHexagonPeripheralPlane,
    centralHexagonPeripheralPlanar]
  all_goals ring

/-- The restriction agrees pointwise, including at the original rectangular
corners (X 1493–1496). -/
theorem centralHexagonEquation_peripheralPlane (j : Fin 3) (p : ℝ × ℝ) :
    centralHexagonEquation (centralHexagonPeripheralPlane j p.1, p.2) =
      centralHexagonPeripheralEquation p := by
  exact congrArg (fun r : ℝ => expNegInvGlue (p.2 ^ 2 - 1) - r)
    (centralHexagonPlanar_peripheralPlane j p.1)

/-- Smoothness of the common peripheral equation (X 1493–1496). -/
theorem centralHexagonPeripheralEquation_smooth :
    ContDiff ℝ ∞ centralHexagonPeripheralEquation := by
  fun_prop [centralHexagonPeripheralEquation, centralHexagonPeripheralPlanar]

private theorem peripheralPlanar_hasDerivAt (s : ℝ) :
    HasDerivAt centralHexagonPeripheralPlanar ((11 / 16) * (15 / 16 - 2 * s)) s := by
  convert ((((hasDerivAt_id s).const_sub (3 / 4)).const_mul (11 / 16)).mul
    ((hasDerivAt_id s).sub_const (3 / 16))) using 1
  · rfl
  · simp only [id]
    ring

/-- The retained peripheral curve is a regular level in its actual affine
plane, also where it meets a flat vertical sector (X 1493–1496). -/
theorem centralHexagonPeripheralEquation_regular :
    IsRegularValue 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) centralHexagonPeripheralEquation 0 := by
  rw [isRegularValue_iff]
  rintro ⟨s, t⟩ he
  by_cases ht : t ^ 2 - 1 ≤ 0
  · have hs : centralHexagonPeripheralPlanar s = 0 := by
      simpa only [centralHexagonPeripheralEquation, expNegInvGlue.zero_of_nonpos ht,
        zero_sub, neg_eq_zero] using he
    have hne : -((11 / 16 : ℝ) * (15 / 16 - 2 * s)) ≠ 0 := by
      dsimp only [centralHexagonPeripheralPlanar] at hs
      nlinarith
    have hd : HasDerivAt (centralHexagonPeripheralEquation ∘ fun u : ℝ => (u, t))
        (-((11 / 16) * (15 / 16 - 2 * s))) s :=
      (peripheralPlanar_hasDerivAt s).const_sub (expNegInvGlue (t ^ 2 - 1))
    exact (isRegularPoint_iff.mpr ((hd.isInvertible_mfderiv hne).surjective)).of_comp
      (centralHexagonPeripheralEquation_smooth.contMDiff.mdifferentiableAt
        (n := ∞) (by simp))
      ((contDiff_id.prodMk contDiff_const).contMDiff.mdifferentiableAt (n := ∞) (by simp))
  · have hdg (v : ℝ) : HasDerivAt expNegInvGlue (v⁻¹ ^ 2 * expNegInvGlue v) v := by
      simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) v
    have hd : HasDerivAt (centralHexagonPeripheralEquation ∘ fun u : ℝ => (s, u))
        (((t ^ 2 - 1)⁻¹ ^ 2 * expNegInvGlue (t ^ 2 - 1)) * (2 * t)) t := by
      simpa [centralHexagonPeripheralEquation, Function.comp_def] using
        (((hdg _).comp t (((hasDerivAt_id t).pow 2).sub_const 1)).sub_const
          (centralHexagonPeripheralPlanar s))
    exact (isRegularPoint_iff.mpr ((hd.isInvertible_mfderiv (mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (lt_of_not_ge ht).ne'))
        (expNegInvGlue.pos_of_pos (lt_of_not_ge ht)).ne')
      (mul_ne_zero (by norm_num) (by nlinarith)))).surjective)).of_comp
        (centralHexagonPeripheralEquation_smooth.contMDiff.mdifferentiableAt
          (n := ∞) (by simp))
        ((contDiff_const.prodMk contDiff_id).contMDiff.mdifferentiableAt
          (n := ∞) (by simp))

/-- The common profile in the original longitudinal interval parameter
of every annulus (X 1493–1496). -/
def centralHexagonAnnulusProfile (s : ℝ) : ℝ :=
  (11 / 16) * (9 / 16) ^ 2 * s * (1 - s)

/-- A fixed peripheral point with the native longitudinal coordinate
(X 1493–1496). -/
def centralHexagonAnnulusPoint (s : unitInterval) : centralHexagon :=
  ⟨(3 / 4 - (9 / 16) * s.val, 1 / 16), by
    constructor
    · exact ⟨by linarith [s.property.2], by linarith [s.property.1]⟩
    · exact ⟨by norm_num, ⟨by linarith [s.property.1], by linarith [s.property.2]⟩⟩⟩

/-- The rounding factor at a native peripheral point is independent of
the chosen triangle and side label (X 1493–1496). -/
theorem centralHexagonPlanar_annulusPoint (s : unitInterval) :
    centralHexagonPlanar (centralHexagonAnnulusPoint s).val =
      centralHexagonAnnulusProfile s.val := by
  dsimp [centralHexagonPlanar, centralHexagonAnnulusPoint, centralHexagonAnnulusProfile]
  ring

/-- The common height on every meridian-annulus endpoint
(X 1493–1496). -/
def centralHexagonAnnulusHeight (s : unitInterval) : ℝ :=
  centralHexagonHeight (centralHexagonAnnulusPoint s)

/-- The height profile is continuous on the whole original closed
longitudinal interval (X 1493–1496). -/
theorem continuous_centralHexagonAnnulusHeight : Continuous centralHexagonAnnulusHeight :=
  continuous_centralHexagonHeight.comp
    ((show Continuous centralHexagonAnnulusPoint from by
      fun_prop [centralHexagonAnnulusPoint]))

/-- The local factor depends on the original vertex coordinates
symmetrically, so it is unaffected by face ordering (X 1493–1496). -/
theorem centralHexagonPlanar_trimmedTriangle {n : ℕ} (P : Face n) (x : trimmedTriangle P) :
    centralHexagonPlanar (trimmedTriangleCoordinates P x).val =
      ∏ v ∈ faceVertices P, (3 / 4 - x.val.val v) := by
  simp only [faceVertices, Fin.isValue, Finset.mem_insert, (face_incidence P).1,
    Finset.mem_singleton, (face_incidence P).2.2.1, or_self, not_false_eq_true,
    Finset.prod_insert, (face_incidence P).2.1, Finset.prod_singleton]
  dsimp only [centralHexagonPlanar, trimmedTriangleCoordinates]
  have hc : x.val.val (face P 0) + x.val.val (face P 1) - 1 / 4 =
      3 / 4 - x.val.val (face P 2) := by
    linarith [trimmedTriangle_coordinate_sum P x]
  rw [hc, mul_assoc]

/-- Each actual annulus endpoint regarded as a point of its original
closed central hexagon (X 1493–1496). -/
def meridianAnnulusTrianglePoint {n : ℕ} (e : Edge n) (s : unitInterval) (b : Bool) :
    trimmedTriangle (edgeLinkFace e b) :=
  ⟨meridianAnnulusPoint e s (meridianAnnulusEnd b),
    ⟨meridianAnnulusPoint_end_support e s b, meridianAnnulusPoint_le e s _⟩,
    meridianAnnulusPoint_end_lower e s b⟩

/-- The actual endpoint coordinates give the same profile on both sides
of every annulus, with the original longitudinal parameter (X 1493–1496). -/
theorem centralHexagonPlanar_meridianAnnulusTrianglePoint {n : ℕ}
    (e : Edge n) (s : unitInterval) (b : Bool) :
    centralHexagonPlanar (trimmedTriangleCoordinates (edgeLinkFace e b)
      (meridianAnnulusTrianglePoint e s b)).val = centralHexagonAnnulusProfile s.val := by
  rw [centralHexagonPlanar_trimmedTriangle]
  simp [edgeLinkFace_vertices, edgeVertices, edgeLinkVertex_ne_fst,
    edgeLinkVertex_ne_snd, edge_endpoints_ne, meridianAnnulusTrianglePoint,
    meridianAnnulusPoint_fst, meridianAnnulusPoint_snd, meridianAnnulusPoint_end_transverse]
  cases b
  all_goals norm_num [meridianFirstWeight, meridianSecondWeight, meridianNormalRadius,
    meridianAnnulusEnd, centralHexagonAnnulusProfile]
  all_goals ring

/-- Both original annulus endpoints have the same rounded height at every
native longitudinal parameter, without a change of parametrization
(X 1493–1496). This is equality of heights, not a smooth gluing theorem. -/
theorem centralHexagonHeight_meridianAnnulusTrianglePoint {n : ℕ}
    (e : Edge n) (s : unitInterval) (b : Bool) :
    centralHexagonHeight (trimmedTriangleCoordinates (edgeLinkFace e b)
      (meridianAnnulusTrianglePoint e s b)) = centralHexagonAnnulusHeight s :=
  centralHexagonHeight_eq_of_planar_eq _ _
    ((centralHexagonPlanar_meridianAnnulusTrianglePoint e s b).trans
      (centralHexagonPlanar_annulusPoint s).symm)

/-- The two incident central regions therefore prescribe exactly the same
height along each actual annulus, including its longitudinal endpoints
(X 1493–1496). -/
theorem centralHexagonHeight_annulus_ends_eq {n : ℕ} (e : Edge n) (s : unitInterval) :
    centralHexagonHeight (trimmedTriangleCoordinates (edgeLinkFace e false)
      (meridianAnnulusTrianglePoint e s false)) =
    centralHexagonHeight (trimmedTriangleCoordinates (edgeLinkFace e true)
      (meridianAnnulusTrianglePoint e s true)) :=
  (centralHexagonHeight_meridianAnnulusTrianglePoint e s false).trans
    (centralHexagonHeight_meridianAnnulusTrianglePoint e s true).symm

end ExoticS4.KnotBar.Pants
