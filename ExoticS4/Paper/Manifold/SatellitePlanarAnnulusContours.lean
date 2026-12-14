import ExoticS4.Lib.Analysis.PlanarAnnulusContourOrientation
import ExoticS4.Paper.Manifold.SatellitePlanarAnnulusCollarDerivative

/-!
# Smooth angular parametrization of the planar collar contours

The angular parameter gives simple closed curves on the parallel levels
and continuous transverse velocities for the comparison of the windings
in X, §2.2, lines 652–656, and §2.4, lines 864–883.
-/

open Function Set TauCeti Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite

/-- The first coordinate is the inward depth and the second traverses the
circle counterclockwise (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
def planarBicollarContourMap (b : PlanarBicollar) (p : ℝ × ℝ) : ℂ :=
  b (Circle.exp (2 * Real.pi * p.2), p.1)

/-- Given a global planar bicollar `b` (`b.source = univ`), its angular-and-transverse
parametrization is smooth (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem contDiff_planarBicollarContourMap
    (b : PlanarBicollar) (hs : b.source = univ) :
    ContDiff ℝ ∞ (planarBicollarContourMap b) := by
  have hb : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ b :=
    contMDiffOn_univ.mp (hs ▸ b.contMDiffOn)
  have hθ : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ 2 * Real.pi * p.2) :=
    contDiff_const.mul contDiff_snd
  have hd : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ) := contDiff_fst
  exact (hb.comp ((contMDiff_circleExp.comp hθ.contMDiff).prodMk hd.contMDiff)).contDiff

/-- Given a global planar bicollar `b`, the derivative of `planarBicollarContourMap b` with
respect to its first real coordinate is given by its Fréchet derivative along `(1, 0)`
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem hasDerivAt_planarBicollarContourMap
    (b : PlanarBicollar) (hs : b.source = univ) (s t : ℝ) :
    HasDerivAt (fun x ↦ planarBicollarContourMap b (x, t))
      (fderiv ℝ (planarBicollarContourMap b) (s, t) (1, 0)) s := by
  have h := (contDiff_planarBicollarContourMap b hs).differentiable (by simp) (s, t)
  have hline : HasDerivAt (fun x : ℝ ↦ (x, t)) ((1, 0) : ℝ × ℝ) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  exact h.hasFDerivAt.comp_hasDerivAt s hline

/-- Given a global planar bicollar `b`, on a fixed angular ray the transverse derivative is
the inward velocity of `b` (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem planarBicollarContourMap_transverse
    (b : PlanarBicollar) (hs : b.source = univ) (s : ℝ) (t : I) :
    fderiv ℝ (planarBicollarContourMap b) (s, (t : ℝ)) (1, 0) =
      deriv (fun x : ℝ ↦ b (unitToCircle t, x)) s := by
  simpa only [planarBicollarContourMap, unitToCircle_apply] using
    (hasDerivAt_planarBicollarContourMap b hs s t).deriv.symm

/-- Given a global planar bicollar `b`, the contour at any fixed real collar depth `s` is
piecewise `C¹` on `[0, 1]` and injective on `[0, 1)`
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem planarBicollarContourMap_isPiecewiseC1On_injOn
    (b : PlanarBicollar) (hs : b.source = univ) (s : ℝ) :
    IsPiecewiseC1On (fun t ↦ planarBicollarContourMap b (s, t)) 0 1 ∧
      InjOn (fun t ↦ planarBicollarContourMap b (s, t)) (Ico 0 1) := by
  have h1 : ContDiff ℝ 1 (fun t ↦ planarBicollarContourMap b (s, t)) :=
    ((contDiff_planarBicollarContourMap b hs).of_le (by simp)).comp
      (contDiff_const.prodMk contDiff_id)
  refine ⟨IsPiecewiseC1On.of_contDiffOn h1.contDiffOn, fun t ht u hu he ↦ ?_⟩
  let t' : I := ⟨t, ht.1, ht.2.le⟩
  let u' : I := ⟨u, hu.1, hu.2.le⟩
  have htu : unitToCircle t' = unitToCircle u' := by
    have hb : Injective (fun p ↦ b p) := fun _ _ h ↦
      b.injOn (hs ▸ mem_univ _) (hs ▸ mem_univ _) h
    exact congrArg Prod.fst (hb (by
      simpa only [unitToCircle_apply, planarBicollarContourMap] using he))
  rcases eq_or_of_unitToCircle_eq htu with h | h | h
  · exact congrArg Subtype.val h
  · exact (hu.2.ne (congrArg Subtype.val h.2)).elim
  · exact (ht.2.ne (congrArg Subtype.val h.1)).elim

end ExoticS4.KnotBar.Satellite
