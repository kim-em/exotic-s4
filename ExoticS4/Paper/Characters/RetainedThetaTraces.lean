import ExoticS4.Paper.Characters.MatchedFreeDensity
import ExoticS4.Paper.Manifold.ProductBarThetaRoundingWord
import ExoticS4.Paper.DetectionComparison

/-! # Matched traces on the three based loops of the rounded theta marking
(X l.1624–1629). -/

open Matrix
open scoped unitInterval
namespace ExoticS4.Characters

open KnotBar KnotBar.ProductBar KnotBar.ProductBar.ThetaBand

/-- Read the actual three rounded cuff loops at any negative height through
one marked bar representation and a common tail. The matching equations give
algebraic independence of these very traces in either field fiber
(X l.1624–1629). -/
theorem retained_theta_traces {p q : ℕ} {S : KnotBarSphere p q} (M : SphereGroupMarking S)
    {K F : Type} [Field K] [Field F] [Algebra F K]
    (ρ : ∀ i, S.bars.H i →* SpecialLinearGroup (Fin 2) K) {x y X Y Z : K}
    (m : PolygonMatched S.bars (fun i g => SL2.tr (ρ i g)) ![x, y, X, Y])
    (hZ : Z = 2 * SL2.tr (ρ 2 (S.bars.selfA 2 * S.bars.selfB 2)) - X * x)
    (he : Z ^ 2 = (X ^ 2 - 4) * (x ^ 2 - 4) + 4 * (Y - 2))
    (hgen : AlgebraicIndependent F ![x,y,X,Y]) (h2 : (2 : K) ≠ 0)
    {d : C(Circle, RoundedBoundary)} (H : outerCuff.Homotopy d) {h : ℝ} (hh : h < 0) :
    let E := roundedCollaredGenusTwoEnd
    let j := (E.boundaryParallelSurface hh).incl
    ∃ (tail : Path E.basepoint (j (selfCuff true 1))) (a : Path (selfCuff true 1) (d 1)),
      let traceLoop (l : Path (selfCuff true 1) (selfCuff true 1)) :=
        SL2.tr (ρ 2 (M.bars.group 2 (roundedEndGroupEquiv
          (pathClass ((tail.trans (l.map j.continuous)).trans tail.symm)))))
      AlgebraicIndependent F ![traceLoop (basedSelf true), traceLoop (basedSelf false),
        traceLoop ((a.trans (Circle.expLoop.map d.continuous)).trans a.symm)] := by
  obtain ⟨t, a, ht, hf, hd⟩ := roundedCuffs_commonTail H hh
  refine ⟨t, a, ?_⟩
  dsimp only
  dsimp only at ht hf hd
  rw [ht, hf, hd, map_mul, map_inv, roundedEnd_cuffWords.1, roundedEnd_cuffWords.2.1]
  have hA : M.bars.group 2 (FreeGroup.of (0 : Fin 2)) = S.bars.selfA 2 := M.bars.selfA_eq 2
  have hB : M.bars.group 2 (FreeGroup.of (1 : Fin 2)) = S.bars.selfB 2 := M.bars.selfB_eq 2
  let B := Satellite.satelliteBarGroups p q M.odd₁ M.odd₂
  have pair : M.bars.group 2 (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) =
      S.bars.selfA 2 * (S.bars.selfB 2)⁻¹ := by
    change M.bars.group 2 (B.selfA 2 * (B.selfB 2)⁻¹) = _
    rw [map_mul, map_inv, M.bars.selfA_eq, M.bars.selfB_eq]
  convert matchedFree_thetaTraces ρ m hZ he hgen h2 using 1
  funext i
  fin_cases i
  · exact congrArg (fun g => SL2.tr (ρ 2 g)) hA
  · exact congrArg (fun g => SL2.tr (ρ 2 g)) hB
  · apply congrArg SL2.tr
    exact (congrArg (ρ 2) pair).trans (by rw [map_mul, map_inv])

end ExoticS4.Characters
