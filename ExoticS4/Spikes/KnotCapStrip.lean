module

public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic

/-! # Moving the two meridional cores in a product strip

The product chart has the core circle, the meridional circle, the annular radius, and
compression height, in that order. The same angular shear slides both cores at distinct
radii, with the core circle fixed (X l.3421–3425, 3534–3540, 3621–3627).
-/

@[expose] public section

namespace ExoticS4.Sewing.KnotCapCocone

open TauCeti
open scoped Manifold ContDiff unitInterval

/-- The open extension of the four-dimensional product strip chart (X l.3534–3540). -/
abbrev StripChart := Circle × (Circle × (ℝ × ℝ))

/-- The product smooth structure of `StripChart` (X l.3534–3540). -/
noncomputable abbrev stripModel := (𝓡 1).prod ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ))

/-- The time-preserving map of the product strip (X l.3534–3540). -/
noncomputable def stripShear (angle : ℝ × ℝ → ℝ) (q : I × StripChart) : I × StripChart :=
  (q.1, q.2.1, q.2.2.1 * Circle.exp ((q.1 : ℝ) * angle q.2.2.2), q.2.2.2)

/-- The strip shear is smooth jointly in time and position (X l.3534–3540). -/
theorem contMDiff_stripShear {angle : ℝ × ℝ → ℝ} (hangle : ContDiff ℝ ∞ angle) :
    ContMDiff ((𝓡∂ 1).prod stripModel) ((𝓡∂ 1).prod stripModel) ∞ (stripShear angle) :=
  contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
    (((contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)).mul
      (contMDiff_circleExp.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).mul
        (hangle.contMDiff.comp (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd)))))).prodMk
      (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd))))

/-- Rotate the meridional circle by the prescribed angle at radius and height. For angle
zero near the strip faces the motion is supported away from those faces (X l.3534–3540). -/
noncomputable def stripSlide (angle : ℝ × ℝ → ℝ) (hangle : ContDiff ℝ ∞ angle) :
    Diffeotopy stripModel ∞ StripChart where
  toDiffeomorph :=
    { toEquiv :=
        { toFun := stripShear angle
          invFun := stripShear (-angle)
          left_inv := fun q => by simp [stripShear, mul_neg, mul_assoc]
          right_inv := fun q => by simp [stripShear, mul_neg, mul_assoc] }
      contMDiff_toFun := contMDiff_stripShear hangle
      contMDiff_invFun := contMDiff_stripShear hangle.neg }
  fst_apply _ := rfl
  snd_apply_zero' p := by
    change (stripShear angle (0, p)).2 = p
    simp [stripShear]

/-- The shear fixes every point at which the cutoff angle vanishes (X l.3421–3425). -/
theorem stripSlide_fixed {angle : ℝ × ℝ → ℝ} (hangle : ContDiff ℝ ∞ angle) (s : I)
    (p : StripChart) (h : angle p.2.2 = 0) : stripSlide angle hangle (s, p) = p := by
  change (stripShear angle (s, p)).2 = p
  simp [stripShear, h]

/-- At a radius where the angle equals the difference of the two motion profiles, the
terminal shear carries the lower graph to the upper graph. Radius and height stay fixed,
so one shear handles both opposite cores at distinct radii (X l.3599–3605, 3621–3627). -/
theorem stripSlide_one {angle : ℝ × ℝ → ℝ} (hangle : ContDiff ℝ ∞ angle)
    (u : Circle) (r t lower upper : ℝ) (h : angle (r, t) = upper - lower) :
    stripSlide angle hangle (1, u, Circle.exp lower, r, t) =
      (u, Circle.exp upper, r, t) := by
  change (stripShear angle (1, u, Circle.exp lower, r, t)).2 = _
  simp [stripShear, h]

end ExoticS4.Sewing.KnotCapCocone
