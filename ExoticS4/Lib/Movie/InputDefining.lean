/-
Smooth defining functions for the specified input balls (F l.590-598).
-/
module

public import ExoticS4.Lib.Movie.InputBoundary
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.DefiningFunction
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
public import TauCeti.Geometry.Manifold.RegularValue.NormSq

/-! Smooth coordinates retain the actual input balls and their radial germs. -/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Metric Filter TauCeti
open scoped Manifold ContDiff Topology

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}

/-- The supplied ball chart, restricted to its controlled open neighbourhood,
is an actual partial diffeomorphism (F l.590-598). -/
theorem exists_inputPartialDiffeomorph {β : E4 → W} (hβ : IsBallChart o β) :
    ∃ Φ : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 W ∞,
      closedBall (0 : E4) 1 ⊆ Φ.source ∧ Set.EqOn Φ β Φ.source := by
  obtain ⟨U, hU, hBU, hinj, hlocal⟩ := hβ
  let pe := hinj.toPartialEquiv β U
  have hsm : ContMDiffOn (𝓡 4) (𝓡 4) ∞ β U :=
    fun y hy => (hlocal y hy).1.contMDiffAt.contMDiffWithinAt
  have hl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞
      (fun y : (⟨U, hU⟩ : TopologicalSpace.Opens E4) => β y) :=
    fun y => IsLocalDiffeomorphAt.comp (hg := (hlocal y y.property).1)
      (hf := isLocalDiffeomorph_subtype_val y)
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict pe hsm.continuousOn hl.isOpenMap hU
  have hinv : ContMDiffOn (𝓡 4) (𝓡 4) ∞ pe.symm pe.target := by
    intro y hy
    exact ((hlocal (pe.symm y) (pe.map_target hy)).1.comp_contMDiffWithinAt_iff
      (e.continuousOn_invFun y hy)).mp (contMDiffWithinAt_id.congr
        (fun z hz => pe.right_inv hz) (pe.right_inv hy))
  exact ⟨{ toPartialEquiv := pe
           open_source := hU
           open_target := e.open_target
           contMDiffOn_toFun := hsm
           contMDiffOn_invFun := hinv }, hBU, fun _ _ => rfl⟩

/-- The standard radial ball equation. -/
def inputBallEquation (y : E4) : ℝ := ‖y‖ ^ 2 - 1

/-- Its sign distinguishes the closed input ball. -/
theorem inputBallEquation_le (y : E4) : inputBallEquation y ≤ 0 ↔ y ∈ closedBall (0 : E4) 1 := by
  simpa only [inputBallEquation, sub_nonpos, mem_closedBall_zero_iff] using
    (sq_le_one_iff₀ (norm_nonneg y))

/-- Its strict sign distinguishes the original open hole. -/
theorem inputBallEquation_lt (y : E4) : inputBallEquation y < 0 ↔ y ∈ ball (0 : E4) 1 := by
  simpa only [inputBallEquation, sub_neg, mem_ball_zero_iff] using
    (sq_lt_one_iff₀ (norm_nonneg y))

/-- Its zero locus is the input sphere. -/
theorem inputBallEquation_eq (y : E4) : inputBallEquation y = 0 ↔ y ∈ sphere (0 : E4) 1 := by
  simp only [inputBallEquation, sub_eq_zero, mem_sphere_zero_iff_norm]
  exact ⟨fun h => by nlinarith [norm_nonneg y], fun h => by simp [h]⟩

/-- The radial ball equation is smooth. -/
theorem smooth_inputBallEquation : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ inputBallEquation :=
  (contDiff_norm_sq ℝ).contMDiff.sub contMDiff_const

/-- The radial ball equation is regular on its sphere. -/
theorem regular_inputBallEquation (y : E4) (hy : inputBallEquation y = 0) :
    IsRegularPoint (𝓡 4) 𝓘(ℝ) inputBallEquation y := by
  change IsRegularPoint (𝓡 4) 𝓘(ℝ) (fun z : E4 => ‖z‖ ^ 2 - 1) y
  simpa only [isRegularPoint_iff_surjective_fderiv, fderiv_sub_const] using
    (isRegularValue_iff.mp (isRegularValue_norm_sq (E := E4) one_ne_zero) y
      (sub_eq_zero.mp hy))

/-- A smooth global equation for exactly the supplied ball; its germ retains the
original squared-radius coordinate, including the full input sphere (F l.590-598). -/
structure InputBallFunction (β : E4 → W) where
  /-- The global smooth ball equation, agreeing with squared radius minus one near the ball. -/
  function : C^∞⟮𝓡 4, W; 𝓘(ℝ), ℝ⟯
  nonpos : {x | function x ≤ 0} = β '' closedBall (0 : E4) 1
  negative : {x | function x < 0} = β '' ball (0 : E4) 1
  zero : {x | function x = 0} = β '' sphere (0 : E4) 1
  radial : ∀ y ∈ closedBall (0 : E4) 1,
    (fun z => function (β z)) =ᶠ[𝓝 y] inputBallEquation

variable [T2Space W] [SecondCountableTopology W]

/-- Construct the global equation without changing the ball chart near its closed
ball. Only the chart's controlled neighbourhood is used (F l.590-598). -/
theorem exists_inputBallFunction {β : E4 → W} (hβ : IsBallChart o β) :
    Nonempty (InputBallFunction β) := by
  obtain ⟨Φ, hBΦ, hΦβ⟩ := exists_inputPartialDiffeomorph hβ
  have hle : {y | inputBallEquation y ≤ 0} = closedBall (0 : E4) 1 :=
    Set.ext inputBallEquation_le
  have hlt : {y | inputBallEquation y < 0} = ball (0 : E4) 1 :=
    Set.ext inputBallEquation_lt
  have heq : {y | inputBallEquation y = 0} = sphere (0 : E4) 1 :=
    Set.ext inputBallEquation_eq
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡 4) (M := W)
  obtain ⟨g, -, hgerm, hgle, hglt, hgeq⟩ :=
    Φ.exists_contMDiffMap_regular_definingFunction smooth_inputBallEquation.contMDiffOn
      (hle.symm ▸ hBΦ)
      (hle.symm ▸ ((isCompact_closedBall (0 : E4) 1).image_of_continuousOn
        (Φ.contMDiffOn.continuousOn.mono hBΦ)).isClosed)
      regular_inputBallEquation
  refine ⟨{ function := g
            nonpos := hgle.trans ((congrArg (fun A => Φ '' A) hle).trans
              (image_congr fun y hy => hΦβ (hBΦ hy)))
            negative := hglt.trans ((congrArg (fun A => Φ '' A) hlt).trans
              (image_congr fun y hy => hΦβ (hBΦ (ball_subset_closedBall hy))))
            zero := hgeq.trans ((congrArg (fun A => Φ '' A) heq).trans
              (image_congr fun y hy => hΦβ (hBΦ (sphere_subset_closedBall hy))))
            radial := ?_ }⟩
  intro y hy
  have ht := (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds (hBΦ hy))).continuousAt.tendsto
  have hg := (hgerm y ((inputBallEquation_le y).mpr hy)).comp_tendsto ht
  filter_upwards [hg, Φ.open_source.mem_nhds (hBΦ hy)] with z hz hzΦ
  simpa only [Function.comp_apply, ← hΦβ hzΦ, PartialDiffeomorph.symm_toPartialEquiv,
    Φ.toPartialEquiv.left_inv hzΦ] using hz

end ExoticS4.Movie
