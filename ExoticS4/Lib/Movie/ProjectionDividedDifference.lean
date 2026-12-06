/-
Smooth branch incidence across the source diagonal (GM.3, F l.599-601; S8 §3).
-/
module

public import ExoticS4.Lib.Movie.ProjectionDiagonal
public import TauCeti.Analysis.Calculus.Hadamard.Basic

/-!
# A smooth divided difference for actual branch projections

In adapted source coordinates the first projected coordinate is the first source
coordinate. The remaining projection is a map `f(p,y)`, where `p` retains isotopy
time and that first source coordinate. Opposite source points are `(p,m±u)`.
The averaged derivative gives a smooth even divisor of their actual difference,
including at `u=0`. No transversality or derivative surjectivity is assumed.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie.ProjectionDividedDifference

open Set Function Filter TauCeti
open scoped ContDiff Topology

variable {P W : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- The actual difference of two points with a common first source coordinate. -/
def centeredDifference (f : P × ℝ → W) (z : (P × ℝ) × ℝ) : W :=
  f (z.1.1, z.1.2 + z.2) - f (z.1.1, z.1.2 - z.2)

omit [CompleteSpace W] in
/-- A canonical smooth half-secant divisor, defined even at the source diagonal.
The averaged derivative is evaluated in the second source-coordinate direction. -/
def dividedDifference (f : P × ℝ → W) (z : (P × ℝ) × ℝ) : W :=
  hadamardFactor f (z.1.1, z.1.2 - z.2) (z.1.1, z.1.2 + z.2) (0, 1)

omit [CompleteSpace W] in
/-- Smoothness holds jointly in isotopy/source parameters, midpoint and half-secant. -/
theorem smooth_dividedDifference {f : P × ℝ → W} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dividedDifference f) := by
  exact (ContinuousLinearMap.apply ℝ W ((0, 1) : P × ℝ)).contDiff.comp
    ((ContDiff.contDiff_hadamardFactor_uncurry f hf).comp
      ((contDiff_fst.fst.prodMk (contDiff_fst.snd.sub contDiff_snd)).prodMk
        (contDiff_fst.fst.prodMk (contDiff_fst.snd.add contDiff_snd))))

/-- Opposite endpoints have exactly the prescribed half-secant difference. -/
theorem endpoint_sub (p : P) (m u : ℝ) :
    (p, m + u) - (p, m - u) = (2 * u) • ((0, 1) : P × ℝ) := by
  ext <;> simp [two_mul]

/-- The actual projected difference is the half-secant times its smooth divisor,
including at zero. This is Hadamard division without a supplied factor. -/
theorem centeredDifference_eq {f : P × ℝ → W} (hf : ContDiff ℝ ∞ f)
    (p : P) (m u : ℝ) :
    centeredDifference f ((p, m), u) = (2 * u) • dividedDifference f ((p, m), u) := by
  simpa only [centeredDifference, dividedDifference, endpoint_sub, map_smul] using
    ContDiff.sub_eq_hadamardFactor_apply f (hf.of_le (by simp)) (p, m - u) (p, m + u)

/-- On the source diagonal the constructed divisor is the actual projected
kernel-direction differential; it is not an independently supplied equation. -/
theorem dividedDifference_diagonal (f : P × ℝ → W) (p : P) (m : ℝ) :
    dividedDifference f ((p, m), 0) = fderiv ℝ f (p, m) (0, 1) := by
  simp [dividedDifference]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℝ W] [CompleteSpace W] in
/-- Swapping source points negates the actual projected difference. -/
theorem centeredDifference_neg (f : P × ℝ → W) (p : P) (m u : ℝ) :
    centeredDifference f ((p, m), -u) = -centeredDifference f ((p, m), u) := by
  simp [centeredDifference, sub_eq_add_neg, add_comm]

/-- The constructed divisor is invariant under sheet interchange, including
on the diagonal. Thus the smooth resolution carries the required involution. -/
theorem dividedDifference_even {f : P × ℝ → W} (hf : ContDiff ℝ ∞ f)
    (p : P) (m u : ℝ) :
    dividedDifference f ((p, m), -u) = dividedDifference f ((p, m), u) := by
  by_cases hu : u = 0
  · simp [hu]
  · apply smul_right_injective W (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hu)
    simpa only [centeredDifference_neg, neg_neg, mul_neg, neg_smul,
      centeredDifference_eq hf p m u] using
        (congrArg Neg.neg (centeredDifference_eq hf p m (-u))).symm

/-- On distinct-source configurations, the actual incidence equation is exactly
the zero equation of the smooth divisor; division has no singularity at zero. -/
theorem centeredDifference_eq_zero_iff {f : P × ℝ → W} (hf : ContDiff ℝ ∞ f)
    (p : P) (m u : ℝ) (hu : u ≠ 0) :
    centeredDifference f ((p, m), u) = 0 ↔ dividedDifference f ((p, m), u) = 0 := by
  simp [centeredDifference_eq hf, hu]

/-- At an incidence point, differentiation introduces no extra term: the
vanishing divisor kills the derivative of the half-secant coefficient. -/
theorem fderiv_centeredDifference_of_divisor_eq_zero
    {f : P × ℝ → W} (hf : ContDiff ℝ ∞ f) (z : (P × ℝ) × ℝ)
    (hz : dividedDifference f z = 0) :
    fderiv ℝ (centeredDifference f) z = (2 * z.2) • fderiv ℝ (dividedDifference f) z := by
  have heq : centeredDifference f = (fun q => (2 * q.2) • dividedDifference f q) :=
    funext fun q => centeredDifference_eq hf q.1.1 q.1.2 q.2
  rw [heq]
  change fderiv ℝ ((fun q : (P × ℝ) × ℝ => 2 * q.2) • dividedDifference f) z = _
  rw [fderiv_smul (by fun_prop) ((smooth_dividedDifference hf).differentiable (by simp) z)]
  simp [hz]

omit [CompleteSpace W] in
/-- The normalized branch projection, retaining the first source coordinate. -/
def normalizedProjection (f : (P × ℝ) × ℝ → W) (s : P) (q : ℝ × ℝ) : ℝ × W :=
  (q.1, f ((s, q.1), q.2))

omit [CompleteSpace W] in
/-- An actual ambient lift in dimension four when `W=ℝ²`, retaining depth `y`. -/
def normalizedLift (f : (P × ℝ) × ℝ → W) (s : P) (q : ℝ × ℝ) : (ℝ × W) × ℝ :=
  (normalizedProjection f s q, q.2)

omit [CompleteSpace W] in
/-- Joint smoothness of the actual ambient model, including isotopy time. -/
theorem smooth_normalizedLift {f : (P × ℝ) × ℝ → W} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : P × (ℝ × ℝ) => normalizedLift f z.1 z.2) :=
  (contDiff_snd.fst.prodMk
    (hf.comp ((contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd))).prodMk
      contDiff_snd.snd

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [CompleteSpace W] in
/-- The ambient model retains both source coordinates, even at a projected rank drop. -/
theorem injective_normalizedLift (f : (P × ℝ) × ℝ → W) (s : P) :
    Injective (normalizedLift f s) :=
  fun _q _r h => Prod.ext (congrArg (fun z => z.1.1) h)
    (congrArg (fun z : (ℝ × W) × ℝ => z.2) h)

/-- Opposite distinct source points in the actual normalized branch projection
have equal images exactly when the constructed smooth divided difference vanishes. -/
theorem normalizedProjection_eq_iff {f : (P × ℝ) × ℝ → W}
    (hf : ContDiff ℝ ∞ f) (s : P) (x m u : ℝ) (hu : u ≠ 0) :
    normalizedProjection f s (x, m + u) = normalizedProjection f s (x, m - u) ↔
      dividedDifference f (((s, x), m), u) = 0 := by
  simpa [normalizedProjection, centeredDifference, sub_eq_zero] using
    centeredDifference_eq_zero_iff hf (s, x) m u hu

omit [CompleteSpace W] in
/-- Linear reading of the retained source coordinates in the actual ambient model. -/
def normalizedLiftCoordinates (z : (ℝ × W) × ℝ) : ℝ × ℝ := (z.1.1, z.2)

omit [CompleteSpace W] in
/-- The coordinate reader is smooth on the full ambient space. -/
theorem smooth_normalizedLiftCoordinates : ContDiff ℝ ∞ (normalizedLiftCoordinates (W := W)) :=
  contDiff_fst.fst.prodMk contDiff_snd

omit [CompleteSpace W] in
/-- The actual normalized lift is topologically embedded. -/
theorem isEmbedding_normalizedLift {f : (P × ℝ) × ℝ → W}
    (hf : ContDiff ℝ ∞ f) (s : P) : Topology.IsEmbedding (normalizedLift f s) :=
  (show LeftInverse normalizedLiftCoordinates (normalizedLift f s) from fun _ => rfl).isEmbedding
    smooth_normalizedLiftCoordinates.continuous
    ((smooth_normalizedLift hf).comp (contDiff_const.prodMk contDiff_id)).continuous

omit [CompleteSpace W] in
/-- Slice smoothness of the actual ambient lift. -/
theorem smooth_normalizedLift_slice {f : (P × ℝ) × ℝ → W}
    (hf : ContDiff ℝ ∞ f) (s : P) : ContDiff ℝ ∞ (normalizedLift f s) :=
  (smooth_normalizedLift hf).comp (contDiff_const.prodMk contDiff_id)

omit [CompleteSpace W] in
/-- The lift differential is injective by differentiating its constructed
smooth ambient left inverse. No immersion or derivative rank is supplied. -/
theorem injective_fderiv_normalizedLift {f : (P × ℝ) × ℝ → W}
    (hf : ContDiff ℝ ∞ f) (s : P) (q : ℝ × ℝ) :
    Injective (fderiv ℝ (normalizedLift f s) q) := by
  have hc := ((smooth_normalizedLiftCoordinates.differentiable (by simp)
    (normalizedLift f s q)).hasFDerivAt.comp q
      ((smooth_normalizedLift_slice hf s).differentiable (by simp) q).hasFDerivAt).unique
        (hasFDerivAt_id q)
  exact (show LeftInverse (fderiv ℝ normalizedLiftCoordinates (normalizedLift f s q))
    (fderiv ℝ (normalizedLift f s) q) from fun v => congrArg (fun L => L v) hc).injective

omit [CompleteSpace W] in
/-- The normalized projection derivative is injective exactly when its
kernel-direction component is nonzero. This is the rank-drop equation. -/
theorem injective_fst_prod_iff (L : (ℝ × ℝ) →L[ℝ] W) :
    Injective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod L) ↔ L (0, 1) ≠ 0 := by
  constructor
  · intro hi hL
    have hv : ((0, 1) : ℝ × ℝ) = 0 := hi (by simp [hL])
    norm_num at hv
  · intro hL
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv₀ : v.1 = 0 := congrArg Prod.fst hv
    have hvL : L v = 0 := congrArg Prod.snd hv
    have heq : v = v.2 • ((0, 1) : ℝ × ℝ) := by simp [Prod.ext_iff, hv₀]
    rw [heq, map_smul] at hvL
    exact Prod.ext hv₀ ((smul_eq_zero.mp hvL).resolve_right hL)

/-- In adapted source coordinates, the divisor's diagonal zero set is exactly
the projected rank-drop equation. This is computed from the actual projection. -/
theorem injective_fderiv_projection_iff {g : ℝ × ℝ → W} (hg : ContDiff ℝ ∞ g)
    (q : ℝ × ℝ) :
    Injective (fderiv ℝ (fun r : ℝ × ℝ => (r.1, g r)) q) ↔
      dividedDifference g (q, 0) ≠ 0 := by
  rw [differentiableAt_fst.fderiv_prodMk (hg.differentiable (by simp) q),
    fderiv_fst, injective_fst_prod_iff, dividedDifference_diagonal]

end ExoticS4.Movie.ProjectionDividedDifference
