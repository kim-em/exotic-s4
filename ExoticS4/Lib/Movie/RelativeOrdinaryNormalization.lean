module

public import ExoticS4.Lib.Movie.BallEndpointAdmission
public import ExoticS4.Lib.Movie.BallProductRecut
public import ExoticS4.Lib.Movie.ReadingFlagSource
public import ExoticS4.Lib.Movie.SmallDisplacement

/-! # Ordinary normalization of a continued reading source

F l.587–601. A spatial perturbation selected by the ordinary flag tests
acts on the exact compact core of a raw framed filling. Interpolate the
displacement and realize it in the original chart, fixing the protected
product tubes throughout.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Set TauCeti
open scoped ContDiff Manifold NNReal Topology

namespace FlagFamily

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- Apply one spatial coordinate diffeomorphism to a flag family. Its
source and compact core stay fixed (F l.587–598). -/
def transportReading (A : FlagFamily M) (φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4) :
    FlagFamily M :=
  let e := ballFlagEquiv.toDiffeomorph
  let ψ := e.symm.trans (φ.trans e)
  { embed := fun s => ψ ∘ A.embed s
    smooth := ψ.contMDiff.comp A.smooth
    embedding := fun s => ψ.toHomeomorph.isEmbedding.comp (A.embedding s)
    immersion := fun s p =>
      (ψ.mfderiv_diffeomorph_comp_injective_iff (by simp)).mpr (A.immersion s p)
    core := A.core
    compact_core := A.compact_core }

/-- The transported source sees precisely the image of the old closed-ball
carrier, including its punctures and boundary (F l.587–598). -/
theorem transportReading_carrier (A : FlagFamily M) (φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4)
    {s : ℝ} {K : Set E4} (hK : A.embed s '' A.core = ballFlagCoordinates '' K) :
    (A.transportReading φ).embed s '' (A.transportReading φ).core =
      ballFlagCoordinates '' (φ '' K) := by
  let e := ballFlagEquiv.toDiffeomorph
  let ψ := e.symm.trans (φ.trans e)
  change (ψ ∘ A.embed s) '' A.core = e '' (φ '' K)
  calc
    _ = ψ '' (A.embed s '' A.core) := (Set.image_image ψ (A.embed s) A.core).symm
    _ = ψ '' (e '' K) := congrArg (ψ '' ·) hK
    _ = (ψ ∘ e) '' K := Set.image_image ψ e K
    _ = (e ∘ φ) '' K := Set.image_congr (fun z _ => by
      simp only [Function.comp_apply, ψ, Diffeomorph.coe_trans, Diffeomorph.symm_apply_apply])
    _ = e '' (φ '' K) := (Set.image_image e φ K).symm

end FlagFamily

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, v} (Filling H X o c)}

namespace BallReadingContext

/-- F l.587–598. A Lipschitz-small smooth perturbation of the actual continued
source gives a relative ordinary normalization if its fixed-parameter flag
tests pass. Its support misses the protected collar and every chosen product
tube, so the resulting representative keeps their entire defining germs. -/
theorem admissible_of_ordinary_displacement (b : BallReadingContext S)
    {F : Filling H X o c} (compatible : b.compatible F) (products : b.HasProductCollars F)
    {U : Set E4} (hU : U ⊆ Metric.ball 0 1)
    (protect : Disjoint (closure (b.collars : Set X)) (b.chart.val '' U))
    (tubes : ∀ P ∈ b.productPatches, Disjoint (b.chart.val '' P.tube) (b.chart.val '' U))
    {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] (A : FlagFamily M)
    (carrier : A.embed 0 '' A.core = ballFlagCoordinates '' (readingSurface b.chart.val F).carrier)
    {u : E4 → E4} {k : ℝ≥0} (smooth : ContDiff ℝ ∞ u) (lip : LipschitzWith k u) (small : k < 1)
    (compact : HasCompactSupport u) (support : tsupport u ⊆ U)
    (ordinary : RegularFlagSlice
      (A.transportReading (smallDisplacementMotion smooth lip small).final) 0) :
    b.admissible F :=
  b.admissible_of_coordinate_normalization compatible products
    (smallDisplacementMotion smooth lip small) compact (support.trans hU)
    (fun t _ hx =>
      smallDisplacementMotion_fix smooth lip small (image_eq_zero_of_notMem_tsupport hx) t)
    (protect.mono_right (image_mono support))
    (fun P hP => (tubes P hP).mono_right (image_mono support))
    _ (A.transportReading_carrier _ carrier) ordinary

/-- F l.587–601. Starting with a raw framed filling and its protected
products, an ordinary spatial perturbation supported off the closed
protected collar gives admission in a refined context. Shrink the product
tubes only where necessary to miss the perturbation; keep their profiles. -/
theorem exists_refined_admission_of_relative_ordinary_existence (b : BallReadingContext S)
    {F : Filling H X o c} (compatible : b.compatible F) (products : b.HasProductCollars F)
    {U : Set E4} (hU : U ⊆ Metric.ball 0 1)
    (protect : Disjoint (closure (b.collars : Set X)) (b.chart.val '' U))
    (existsOrdinary : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
      [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] (A : FlagFamily M),
      (∀ s, A.embed s = A.embed 0) →
      A.embed 0 '' A.core = ballFlagCoordinates '' (readingSurface b.chart.val F).carrier →
      ∃ (u : E4 → E4) (k : ℝ≥0) (smooth : ContDiff ℝ ∞ u)
        (lip : LipschitzWith k u) (small : k < 1),
        HasCompactSupport u ∧ tsupport u ⊆ U ∧
        RegularFlagSlice (A.transportReading (smallDisplacementMotion smooth lip small).final) 0) :
    ∃ (patches : Set BallProductPatch) (href : ∀ Q ∈ patches, ∃ P ∈ b.productPatches,
      Q.profile = P.profile ∧ (Q.tube : Set E4) ⊆ P.tube),
      (b.refinePatches patches href).admissible F := by
  obtain ⟨M, _, _, _, A, stationary, carrier⟩ := exists_stationary_readingFlag b.chart.property F
  obtain ⟨u, k, smooth, lip, small, compact, support, ordinary⟩ :=
    existsOrdinary A stationary carrier
  let K := tsupport u
  let W := (b.chart.val '' K)ᶜ
  have hK : K ⊆ Metric.ball 0 1 := support.trans hU
  have fixed : Disjoint (closure (b.collars : Set X)) (b.chart.val '' K) :=
    protect.mono_right (image_mono support)
  obtain ⟨V, _, hBV, _, hLoc⟩ := b.chart.property
  have continuousAtChart (z : E4) (hz : z ∈ Metric.closedBall 0 1) :
      ContinuousAt b.chart.val z := (hLoc z (hBV hz)).1.contMDiffAt.continuousAt
  have hChartK : ContinuousOn b.chart.val K := fun z hz =>
    (continuousAtChart z (Metric.ball_subset_closedBall (hK hz))).continuousWithinAt
  have hW : IsOpen W := (compact.image_of_continuousOn hChartK).isClosed.isOpen_compl
  let patches : Set BallProductPatch := {Q |
    (∃ P ∈ b.productPatches, Q.profile = P.profile ∧ (Q.tube : Set E4) ⊆ P.tube) ∧
      Disjoint (b.chart.val '' Q.tube) (b.chart.val '' K)}
  let href : ∀ Q ∈ patches, ∃ P ∈ b.productPatches,
      Q.profile = P.profile ∧ (Q.tube : Set E4) ⊆ P.tube := fun _ hQ => hQ.1
  let B := b.refinePatches patches href
  have hProducts : B.HasProductCollars F := by
    refine ⟨?_, ?_⟩
    · intro z hz hC hF
      obtain ⟨P, hP, hzP⟩ := products.1 z hz hC hF
      have hNear : b.chart.val ⁻¹' W ∈ 𝓝 z :=
        (continuousAtChart z hz).preimage_mem_nhds
          (hW.mem_nhds (Set.disjoint_left.mp fixed hC))
      obtain ⟨Q, hProfile, hzQ, hSub⟩ := P.exists_subpatch hzP hNear
      exact ⟨Q, ⟨⟨P, hP, hProfile, hSub.trans inter_subset_right⟩,
        Set.disjoint_left.mpr (fun _ ⟨y, hy, heq⟩ => heq ▸ (hSub hy).1)⟩, hzQ⟩
    · intro Q hQ y hy
      obtain ⟨P, hP, hProfile, hSub⟩ := href Q hQ
      exact hProfile.symm ▸ products.2 P hP y (hSub hy)
  exact ⟨patches, href, B.admissible_of_ordinary_displacement compatible hProducts hK fixed
    (fun _ hQ => hQ.2) A carrier smooth lip small compact Subset.rfl ordinary⟩

end BallReadingContext

end ExoticS4.Movie
