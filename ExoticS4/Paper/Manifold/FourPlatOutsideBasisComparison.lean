import ExoticS4.Paper.Manifold.FourPlatCrossingOutsideCircleGenerator
import ExoticS4.Paper.Manifold.FourPlatOutsideStrandChartWinding

/-!
# Physical positive-strand meridians in the marked exterior basis

At height zero, every sufficiently small positive physical meridian on
the outside belongs to the corresponding right-factor generator, with
any whisker above the real axis from the original outside mark
(X, lines 947–955 and 1034–1039).
-/

open TauCeti Set Topology Metric
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- Given a local meridian ball `B` around a positive strand (`2 ≤ j.val`) and a basing path `p`
from `outsideMark` to `outsideStrandMeridian B hj 1`, the based positive strand meridian loop in
the original outside overlap (X, lines 947–955 and 1034–1039). -/
def outsideBasedStrandMeridianLoop {h : Height} {j : Fin 4} (B : StrandMeridianBall h j)
    (hj : 2 ≤ j.val) (p : Path outsideMark (outsideStrandMeridian B hj 1)) :
    Path outsideMark outsideMark :=
  p.trans ((Circle.expLoop.map (outsideStrandMeridian B hj).continuous).trans p.symm)

/-- Given height zero (`h.val = 0`) and a positive-strand index `i : Fin 2`, there exists `δ > 0`
such that for every local meridian ball `B` with `B.radius < δ` around strand `i.succ.succ`,
there exists a basing path from `outsideMark` in the closed upper half-plane, and for every such
path the based physical meridian maps to `FreeGroup.of i.succ` under `outsideMarkGeometricGroup`
(X, lines 947–955 and 1034–1039). -/
theorem exists_outsideMarkStrandMeridian_basis_radius (h : Height) (hh : h.val = 0)
    (i : Fin 2) :
    let j := i.succ.succ
    let hj : 2 ≤ j.val := by simp [j]
    ∃ δ > 0, ∀ (B : StrandMeridianBall h j), B.radius < δ →
      (∃ p : Path outsideMark (outsideStrandMeridian B hj 1),
        ∀ t, 0 ≤ (p t).val.val.1.im) ∧
      ∀ p : Path outsideMark (outsideStrandMeridian B hj 1),
        (∀ t, 0 ≤ (p t).val.val.1.im) →
        outsideMarkGeometricGroup (FundamentalGroup.fromPath
          (.mk (outsideBasedStrandMeridianLoop B hj p))) = FreeGroup.of i.succ := by
  let j := i.succ.succ
  let hj : 2 ≤ j.val := by simp [j]
  have hc : outsideStrandRightPuncture j = rightPuncture i := by
    fin_cases i <;> rfl
  obtain ⟨δ, hδ, hB⟩ := exists_outsideStrandMeridian_winding_radius h j hj
  refine ⟨δ, hδ, fun B hsmall ↦ ?_⟩
  let y := outsideStrandMeridian B hj 1
  let m := Circle.expLoop.map (outsideStrandMeridian B hj).continuous
  obtain ⟨_, _, z, q, hdata, _, hwinding⟩ := hB B hsmall
  have hy : 0 ≤ (outsidePlaneCoordinate y).im := by
    apply (outsidePlaneCoordinate_im_nonneg_iff y).2
    change 0 ≤ (B.meridianCoord 1).im
    simp [StrandMeridianBall.meridianCoord, slicePuncture]
  obtain ⟨a, ha⟩ := exists_outsideMarkAccess_im_nonneg (y := y) hh hy
  refine ⟨⟨a, fun t ↦ (outsidePlaneCoordinate_im_nonneg_iff _).1 (ha t)⟩, fun p hp ↦ ?_⟩
  have hRe (t : I) : 0 < (outsidePlaneCoordinate (m t)).re := (hdata t).2.1
  have hcoords (t : I) : (q t).val = outsideRightPlaneCoordinate (m t) := (hdata t).2.2.2.1
  have hdist (t : I) :
      dist (outsideRightPlaneCoordinate (m t)) (outsideStrandRightPuncture j) < 1 := by
    rw [← hcoords t, dist_eq_norm]
    exact ((hdata t).2.2.2.2).trans (by norm_num)
  have evaluate (c : ℂ) (he : c = rightPuncture i)
      {z' : ↥((univ : Set ℂ) \ {c})} (q' : Path z' z')
      (hq' : ∀ t, (q' t).val = outsideRightPlaneCoordinate (m t))
      (hdist' : ∀ t, dist (outsideRightPlaneCoordinate (m t)) c < 1)
      (hw : Circle.degree (q'.map (c.directionFrom univ).continuous) = 1) :
      outsideMarkGeometricGroup (FundamentalGroup.fromPath (.mk (p.trans (m.trans p.symm)))) =
        FreeGroup.of i.succ := by
    subst c
    exact outsideMarkGeometricGroup_apply_of_winding i p m
      (fun t ↦ (outsidePlaneCoordinate_im_nonneg_iff _).2 (hp t)) hRe hdist' q' hq' hw
  exact evaluate _ hc q hcoords hdist hwinding

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
