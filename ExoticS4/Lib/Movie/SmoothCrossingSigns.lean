/- Oriented crossing signs of actual smooth projections (F l.1272–1283). -/
module

public import ExoticS4.Lib.Movie.SmoothLinkCrossings
public import ExoticS4.Lib.Movie.FramedDiagram

/-!
# Oriented physical crossing signs

Positive angular parameters on the original component circles determine the blue
arrows. The determinant uses the over tangent followed by the under tangent in
the oriented first two pole coordinates. Mirroring exchanges the physical sheets.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti SmoothLinkProjectionGenericity
open scoped ContDiff Manifold Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Differentiate the actual double-point equation, with both positive angular
parameters retained (F l.582–586, 1272–1283). -/
theorem fderiv_doubleEquation_apply {ι : Type*} (g : ι → Circle → ℝ × ℝ)
    (hg : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ × ℝ) ∞ (g i))
    (c : Fin 2 → ι) (u v : Fin 2 → ℝ) :
    fderiv ℝ (doubleEquation g c) u v =
      fun _ => v 1 • deriv (g (c 1) ∘ Circle.exp) (u 1) -
        v 0 • deriv (g (c 0) ∘ Circle.exp) (u 0) := by
  have hd (j : Fin 2) : DifferentiableAt ℝ (g (c j) ∘ Circle.exp) (u j) :=
    (contMDiff_iff_contDiff.mp ((hg (c j)).comp contMDiff_circleExp)).differentiable
      (by simp) (u j)
  have hj (j : Fin 2) := (hd j).hasDerivAt.hasFDerivAt.comp u
    (hasFDerivAt_apply (𝕜 := ℝ) j u)
  exact congrArg (fun A : (Fin 2 → ℝ) →L[ℝ] (Fin 1 → ℝ × ℝ) => A v)
    ((hasFDerivAt_pi.mpr fun _ : Fin 1 => (hj 1).sub (hj 0)).fderiv)

/-- Oriented area in the actual first two pole coordinates, with the over
tangent first (F l.1272–1283). -/
def crossingDet (v w : ℝ × ℝ) : ℝ := v.1 * w.2 - v.2 * w.1

/-- The transverse double derivative has determinant equal to the tangent
area times the parameter determinant (F l.582–586). -/
theorem crossingDet_sub_smul (v w : ℝ × ℝ) (a b : Fin 2 → ℝ) :
    crossingDet (a 1 • w - a 0 • v) (b 1 • w - b 0 • v) =
      (a 1 * b 0 - a 0 * b 1) * crossingDet v w := by
  dsimp [crossingDet]
  ring

/-- Transversality forces a nonzero oriented crossing area; neither sheet
can be tangent to the other (F l.582–586, 1272–1283). -/
theorem crossingDet_ne_zero_of_surjective (v w : ℝ × ℝ)
    (hs : Surjective (fun a : Fin 2 → ℝ => a 1 • w - a 0 • v)) :
    crossingDet v w ≠ 0 := by
  obtain ⟨a, ha⟩ := hs (1, 0)
  obtain ⟨b, hb⟩ := hs (0, 1)
  have he := crossingDet_sub_smul v w a b
  simp only [ha, hb, crossingDet, mul_one, zero_mul, sub_zero] at he
  exact fun h => one_ne_zero (he.trans (mul_eq_zero_of_right _ h))

/-- The actual projected component is smooth, with the original positive
circle parameter (F l.582–586, 1272–1283). -/
theorem contMDiff_projectedPoint (L : FramedLink) (p : LinkPole L)
    (i : Fin (SphericalLinkCircles.count L)) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z => projectedPoint L p ⟨i, z⟩) :=
  contMDiff_planarPerturbation plane planeLift
    (SphericalLinkCircles.contMDiff_projected L p) (coefficient L p) i

/-- The positively parametrized tangent to the projected blue component,
at its canonical angular lift (F l.1272–1283). -/
def blueVelocity (L : FramedLink) (p : LinkPole L) (x : Parameter L) : ℝ × ℝ :=
  deriv (fun t => projectedPoint L p ⟨x.1, Circle.exp t⟩) (Complex.arg x.2)

/-- The actual blue velocity never vanishes (F l.582–586, 1272–1283). -/
theorem blueVelocity_ne_zero (L : FramedLink) (p : LinkPole L) (x : Parameter L) :
    blueVelocity L p x ≠ 0 :=
  (deriv_comp_circleExp_ne_zero_and_range_mfderiv
    (((regular L p).1 x.1).mfderiv_injective (by simp) _)).1

/-- Oriented area at the physical crossing, before mirroring
(F l.1272–1283). -/
def physicalCrossingDet {L : FramedLink} {p : LinkPole L} (c : Crossing L p) : ℝ :=
  crossingDet (blueVelocity L p (overSheet c)) (blueVelocity L p (underSheet c))

/-- The determinant at every enumerated physical crossing is nonzero
(F l.582–586, 1272–1283). -/
theorem physicalCrossingDet_ne_zero {L : FramedLink} {p : LinkPole L}
    (c : Crossing L p) : physicalCrossingDet c ≠ 0 := by
  apply crossingDet_ne_zero_of_surjective
  have hs := (regular L p).2.1
    ![(overSheet c).1, (underSheet c).1]
    ![Complex.arg (overSheet c).2, Complex.arg (underSheet c).2]
    (by simpa [pairParameter, componentParameter, Circle.exp_arg] using over_ne_under c)
    (funext fun _ => sub_eq_zero.mpr (by
      simpa only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Circle.exp_arg, Sigma.eta,
        planarPerturbation, projectedPoint, point] using
        (projected_over_eq_under c).symm))
  intro y
  obtain ⟨a, ha⟩ := hs (fun _ => y)
  exact ⟨a, by simpa only [(fderiv_doubleEquation_apply _
    (contMDiff_planarPerturbation plane planeLift
      (SphericalLinkCircles.contMDiff_projected L p) (coefficient L p))),
    blueVelocity, Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, planarPerturbation, projectedPoint, point] using congrFun ha 0⟩

/-- Reflection in the actual projection plane: planar coordinates are
fixed and physical height is negated (F l.1272–1275). -/
def mirror : E3 →L[ℝ] E3 :=
  planeLift.comp plane - height.smulRight (EuclideanSpace.single 2 1)

/-- Mirroring fixes the entire actual planar projection (F l.1272–1275). -/
theorem plane_mirror (x : E3) : plane (mirror x) = plane x := by
  simp [mirror, plane, planeLift, height, EuclideanSpace.proj, EuclideanSpace.single]

/-- Mirroring negates the actual physical sheet height (F l.1272–1275). -/
theorem height_mirror (x : E3) : height (mirror x) = -height x := by
  simp [mirror, plane, planeLift, height, EuclideanSpace.proj, EuclideanSpace.single]

/-- Thus the old over sheet is the new under sheet at this same physical
crossing point. Neither blue circle parameter is reversed (F l.1272–1275). -/
theorem height_mirror_over_lt_under {L : FramedLink} {p : LinkPole L}
    (c : Crossing L p) :
    height (mirror (point L p (overSheet c))) <
      height (mirror (point L p (underSheet c))) := by
  simpa only [height_mirror, neg_lt_neg_iff] using height_under_lt_over c

/-- Positive oriented area gives the positive crossing sign. Its use for a
crossing requires the nonzero-area theorem above (F l.1272–1283). -/
def signOfArea (a : ℝ) : CrossingSign := if 0 < a then .positive else .negative

/-- Reflection of the ambient height reverses an oriented crossing sign
(F l.1272–1275). -/
theorem signOfArea_neg {a : ℝ} (ha : a ≠ 0) :
    signOfArea (-a) = (signOfArea a).mirror := by
  rcases lt_or_gt_of_ne ha with h | h
  all_goals simp [signOfArea, CrossingSign.mirror, h, not_lt_of_gt h]

/-- The geometric crossing sign before mirroring (F l.1272–1283). -/
def physicalSign {L : FramedLink} {p : LinkPole L} (c : Crossing L p) : CrossingSign :=
  signOfArea (physicalCrossingDet c)

/-- The sign used on F's mirrored projection. The old under sheet becomes
the over sheet, with both original blue orientations retained (F l.1272–1283). -/
def mirroredSign {L : FramedLink} {p : LinkPole L} (c : Crossing L p) : CrossingSign :=
  signOfArea (crossingDet (blueVelocity L p (underSheet c))
    (blueVelocity L p (overSheet c)))

/-- Exchanging the physical sheets changes the sign of the oriented area
(F l.1272–1275). -/
theorem crossingDet_swap (v w : ℝ × ℝ) : crossingDet w v = -crossingDet v w := by
  simp [crossingDet, neg_sub, mul_comm]

/-- The sign computed from the mirrored physical sheets is exactly the
opposite crossing sign (F l.1272–1275). -/
theorem mirroredSign_eq_mirror {L : FramedLink} {p : LinkPole L} (c : Crossing L p) :
    mirroredSign c = (physicalSign c).mirror :=
  (congrArg signOfArea (crossingDet_swap
    (blueVelocity L p (overSheet c)) (blueVelocity L p (underSheet c)))).trans
      (signOfArea_neg (physicalCrossingDet_ne_zero c))

/-- Reversing both blue arrows preserves their oriented crossing area
(F l.1189–1195, 1272–1283). -/
theorem crossingDet_neg_neg (v w : ℝ × ℝ) : crossingDet (-v) (-w) = crossingDet v w := by
  simp [crossingDet]

end ExoticS4.Movie.SmoothSphericalCrossings
