import ExoticS4.Paper.Manifold.SatellitePreferredCollarRimCoreCover
import ExoticS4.Paper.Manifold.SatelliteRegularRimPatchesProtectPunctureWalls

/-!
# Protected patches for compact rim angular intervals

The two compact intervals of lifted angles have a common strict
separation from the native separating line. Their full thin strips
therefore fit inside the four compact regular supports, away from all
three marked cuffs and both closed puncture walls.
-/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CornerRounding CutPants DrilledTube
open private rimAngleSign from ExoticS4.Paper.Manifold.SatelliteNestedRimAngularCutoffs

/-- The compact bar atlas used in the protected rim patches (X, lines 861–867). -/
local instance protectedRimBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

local instance protectedRimBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

local instance protectedRimBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private theorem continuous_rimAngleSide (b : Bool) : Continuous (rimAngleSide b) :=
  continuous_const.mul (Complex.continuous_re.comp continuous_subtypeVal |>.sub continuous_const)

private theorem exists_uniform_margin_on_angular_interval {b : Bool} {ε : ℝ}
    (P : RegularRimAngularIntervals b ε) :
    ∃ m : ℝ, 0 < m ∧ ∀ θ ∈ Icc P.lower P.upper, m ≤ rimAngleSide b (Circle.exp θ) := by
  have hc : Continuous (fun θ ↦ rimAngleSide b (Circle.exp θ)) :=
    (continuous_rimAngleSide b).comp Circle.exp.continuous
  have hne : (Icc P.lower P.upper).Nonempty :=
    nonempty_Icc.mpr (P.nested.1.trans (P.nested.2.1.trans P.nested.2.2)).le
  obtain ⟨θ, hθ, hmin⟩ := isCompact_Icc.exists_isMinOn hne hc.continuousOn
  exact ⟨rimAngleSide b (Circle.exp θ), P.regular θ hθ, fun _ h ↦ hmin h⟩

private theorem mem_separatedOuterRimPhases_of_margin (b : Bool) {ε : ℝ}
    (hε : 0 ≤ ε) {w : Circle} (hw : ε ≤ rimAngleSide b w) :
    w ∈ separatedOuterRimPhases b ε := by
  have he : (2 * (w : ℂ)).re = 2 * (w : ℂ).re := by norm_num [Complex.mul_re]
  cases b
  · change (2 * (w : ℂ)).re ≤ 1 / 2 - ε
    rw [he]
    simp only [rimAngleSide, rimAngleSign, Bool.false_eq_true, ite_false, neg_one_mul] at hw
    linarith
  · change 1 / 2 + ε ≤ (2 * (w : ℂ)).re
    rw [he]
    simp only [rimAngleSide, rimAngleSign, ite_true, one_mul] at hw
    linarith

/-- Given odd `p`, winding `n`, rounding time `s`, and nested angular intervals
`P b` for each strict rim side at the same margin `ε`, there are common
positive phase and signed-depth bounds `m` and `r`, with `2 * r < 1 / 8`.
At each end the points with lifted phase in the closed outer angular interval and
absolute signed depth at most `r` lie in the corresponding compact regular
support. The four open patch closures are pairwise disjoint and lie in the
respective native outer seam images. Each closure is disjoint from both
complete closed puncture walls in the intrinsic boundary. Its image under
the physical boundary comparison contains no values of the three marked cuffs
(X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_protectedRegularRimPatches_for_angular_intervals
    (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) {ε : ℝ}
    (P : ∀ b : Bool, RegularRimAngularIntervals b ε) :
    ∃ m r : ℝ, 0 < m ∧ 0 < r ∧ 2 * r < 1 / 8 ∧
      Pairwise (fun i j ↦ Disjoint (closure (regularOuterRimPatch p hp i m r))
        (closure (regularOuterRimPatch p hp j m r))) ∧
      (∀ i : Bool × Bool, IsOpen (regularOuterRimPatch p hp i m r) ∧
        IsCompact (regularOuterRimSupport p hp i m r) ∧
        regularOuterRimSupport p hp i m r ⊆ regularOuterRimPatch p hp i m r ∧
        closure (regularOuterRimPatch p hp i m r) ⊆ fullOuterSeamImage p hp i.1 ∧
        (∀ b, Disjoint (closure (regularOuterRimPatch p hp i m r))
          (range (closedPunctureWall p hp n b))) ∧
        ∀ j : Fin 3, ∀ w : Circle, ∀ z ∈ closure (regularOuterRimPatch p hp i m r),
          physicalBar p hp z.val ≠ (threeCuffs p hp n s j w).val) ∧
      ∀ (e b : Bool) (θ : ℝ) (q : fullOuterSeamDomain),
        θ ∈ Icc (P b).lower (P b).upper → q.val.1 = Circle.exp θ → |q.val.2| ≤ r →
        fullOuterSeamMap p hp e q ∈ regularOuterRimSupport p hp (e, b) m r := by
  obtain ⟨m₀, hm₀, hmargin₀⟩ := exists_uniform_margin_on_angular_interval (P false)
  obtain ⟨m₁, hm₁, hmargin₁⟩ := exists_uniform_margin_on_angular_interval (P true)
  let m := min m₀ m₁
  have hm : 0 < m := lt_min hm₀ hm₁
  have hmargin (b : Bool) (θ : ℝ) (hθ : θ ∈ Icc (P b).lower (P b).upper) :
      m ≤ rimAngleSide b (Circle.exp θ) := by
    cases b
    · exact (min_le_left _ _).trans (hmargin₀ θ hθ)
    · exact (min_le_right _ _).trans (hmargin₁ θ hθ)
  obtain ⟨r, hr, hdepth, hpair, hs⟩ :=
    exists_disjoint_regularOuterRimPatches_protect_walls p hp n s hm
  refine ⟨m, r, hm, hr, hdepth, hpair, hs, fun e b θ q hθ hq hd ↦ ⟨q, ⟨?_, hd⟩, rfl⟩⟩
  rw [hq]
  exact mem_separatedOuterRimPhases_of_margin b hm.le (hmargin b θ hθ)

end ExoticS4.KnotBar.Satellite
