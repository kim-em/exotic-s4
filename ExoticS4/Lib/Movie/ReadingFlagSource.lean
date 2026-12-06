module

public import ExoticS4.Lib.Movie.BallMovieAtlas
public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph

/-! # The continued source of a reading flag

F l.587–601. The reading ball sees the zero sheet of the original ordered
defining map, continued through the input boundaries. The compact piece
removes the open input holes and retains the boundary of the reading ball.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Metric Function TauCeti
open scoped Manifold ContDiff Topology

/-- Read the ball coordinates as two still coordinates, height and omitted
depth, in the linear coordinates of the projection flag (F l.587–598). -/
def ballFlagEquiv : E4 ≃L[ℝ] FlagAmbientSpace :=
  (show E4 ≃ₗ[ℝ] FlagAmbientSpace from
    { toFun := ballFlagCoordinates
      invFun := fun p => WithLp.toLp 2 ![p.1.1, p.1.2.1, p.1.2.2, p.2]
      left_inv := fun z => by ext i; fin_cases i <;> rfl
      right_inv := fun p => by rcases p with ⟨⟨x, y, h⟩, d⟩; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

@[simp] theorem ballFlagEquiv_apply (z : E4) : ballFlagEquiv z = ballFlagCoordinates z := rfl

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}

/-- The actual framed carrier in the closed reading ball, with the original
ordered normal map pulled back in the given coordinates (F l.587–598). -/
def readingSurface (β : E4 → X) (F : Filling H X o c) : SurfaceData E4 :=
  ⟨closedBall 0 1 ∩ β ⁻¹' F.surface.carrier, F.surface.f ∘ β⟩

/-- The raw coordinate carrier has a smooth regular continuation through both the
input boundaries and the closed reading boundary (F l.587–598). -/
theorem exists_readingContinuation {β : E4 → X} (hβ : IsBallChart o β)
    (F : Filling H X o c) :
    Nonempty (RegularContinuation (readingSurface β F)
      ((closedBall 0 1)ᶜ ∪ β ⁻¹' (⋃ i, F.chart i '' ball 0 1))) := by
  obtain ⟨U, hU, hBU, _, hloc⟩ := hβ
  obtain ⟨C⟩ := exists_regularContinuation F.isFramedSurface
  have hβU : ContinuousOn β U :=
    fun z hz => (hloc z hz).1.contMDiffAt.continuousAt.continuousWithinAt
  exact ⟨{
    domain := ⟨U ∩ β ⁻¹' C.domain, hβU.isOpen_inter_preimage hU C.domain.isOpen⟩
    cover := fun z ⟨hz, hF⟩ => ⟨hBU hz, C.cover hF⟩
    smooth := fun z =>
      (C.smooth ⟨β z.val, z.property.2⟩).comp z.val
        (hloc z.val z.property.1).1.contMDiffAt
    regular := fun z =>
      ((hloc z z.property.1).1.isRegularPoint_comp_iff (by simp)).mpr
        (C.regular ⟨β z, z.property.2⟩)
    carrier_iff := fun z =>
      ⟨fun ⟨hz, hF⟩ =>
        let ⟨hdom, hzero, hhole⟩ := (C.carrier_iff (β z)).mp hF
        ⟨⟨hBU hz, hdom⟩, hzero, fun h => h.elim (fun hb => hb hz) hhole⟩,
        fun ⟨hdom, hzero, hhole⟩ =>
          ⟨not_not.mp (fun hb => hhole (.inl hb)),
            (C.carrier_iff (β z)).mpr ⟨hdom.2, hzero, fun hb => hhole (.inr hb)⟩⟩⟩
  }⟩

/-- Compactness of the actual closed-ball carrier uses continuity only on the
controlled closed ball (F l.587–598). -/
theorem isCompact_readingSurface {β : E4 → X} (hβ : IsBallChart o β)
    (F : Filling H X o c) : IsCompact (readingSurface β F).carrier :=
  let B := closedBall (0 : E4) 1
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let ⟨_, _, hBU, _, hloc⟩ := hβ
  have hβB : ContinuousOn β B := fun z hz =>
    (hloc z (hBU hz)).1.contMDiffAt.continuousAt.continuousWithinAt
  let T := (fun z : B => β z.val) ⁻¹' F.surface.carrier
  have hT : IsClosed T := F.isFramedSurface.isClosed.preimage
    (continuousOn_iff_continuous_domRestrict.mp hβB)
  have heq : (Subtype.val : B → E4) '' T = (readingSurface β F).carrier :=
    Set.Subset.antisymm (fun _ ⟨z, hz, he⟩ => he ▸ ⟨z.property, hz⟩)
      (fun z ⟨hz, hF⟩ => ⟨⟨z, hz⟩, hF, rfl⟩)
  heq ▸ hT.isCompact.image continuous_subtypeVal

/-- Construct the unperturbed reading family and its exact compact source core
from the original framed filling in any chosen reading chart (F l.587–601).
The source remains a smooth surface across the input and reading boundaries. The original normal equation vanishes on
the entire continuation. -/
theorem exists_stationary_readingFlag_zero {β : E4 → X} (hβ : IsBallChart o β)
    (F : Filling H X o c) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace FlagSourcePlane M)
      (_ : IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M) (A : FlagFamily M),
      (∀ s, A.embed s = A.embed 0) ∧
      (∀ p, F.surface.f (β (ballFlagEquiv.symm (A.embed 0 p))) = 0) ∧
      A.embed 0 '' A.core = ballFlagCoordinates '' (readingSurface β F).carrier := by
  obtain ⟨C⟩ := exists_readingContinuation hβ F
  let M : Type := C.sheet.carrier
  let : ChartedSpace (Fin 2 → ℝ) M := C.chartedSpace
  let e := (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv.toDiffeomorph
  have hM : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M := C.isManifold
  let atlas : ChartedSpace FlagSourcePlane M := e.toHomeomorph.chartedSpaceComp M
  let v : M ≃ₘ^∞⟮𝓘(ℝ, FlagSourcePlane), 𝓘(ℝ, Fin 2 → ℝ)⟯ M :=
    e.chartedSpaceCompDiffeomorph M
  have hnew : IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M := e.isManifold_chartedSpaceComp M
  let i : M → E4 := Subtype.val
  have hi : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ i := C.isSmoothEmbedding
  have hiv : ∀ p : M, Injective (mfderiv 𝓘(ℝ, FlagSourcePlane) (𝓡 4) (i ∘ v) p) :=
    fun p => by
      rw [mfderiv_comp p (hi.contMDiff.mdifferentiableAt (by simp))
        (v.contMDiff.mdifferentiableAt (by simp))]
      exact (hi.isImmersion.mfderiv_injective (by simp) (v p)).comp
        (v.isInvertible_mfderiv (x := p) (by simp)).injective
  let K := i ⁻¹' (readingSurface β F).carrier
  have hcover : (readingSurface β F).carrier ⊆ range i := fun z hz =>
    let ⟨hdom, hzero, _⟩ := (C.carrier_iff z).mp hz
    ⟨⟨z, hdom, hzero⟩, rfl⟩
  let A : FlagFamily M :=
    { embed := fun _ => ballFlagEquiv.toDiffeomorph ∘ (i ∘ v)
      smooth := (ballFlagEquiv.toDiffeomorph.contMDiff.comp
        (hi.contMDiff.comp v.contMDiff)).comp contMDiff_snd
      embedding := fun _ => ballFlagEquiv.toHomeomorph.isEmbedding.comp
        (hi.isEmbedding.comp v.toHomeomorph.isEmbedding)
      immersion := fun _ p =>
        (ballFlagEquiv.toDiffeomorph.mfderiv_diffeomorph_comp_injective_iff (by simp)).mpr
          (hiv p)
      core := K
      compact_core := hi.isEmbedding.isInducing.isCompact_preimage'
        (isCompact_readingSurface hβ F) hcover }
  have hemb : A.embed 0 = ballFlagCoordinates ∘ i := by
    simp only [A, v, Diffeomorph.coe_chartedSpaceCompDiffeomorph, Function.comp_id,
      ContinuousLinearEquiv.coe_toDiffeomorph, funext ballFlagEquiv_apply]
  exact ⟨M, inferInstance, atlas, hnew, A, fun _ => rfl, fun p => by
    rw [hemb]
    change F.surface.f (β (ballFlagEquiv.symm (ballFlagEquiv (i p)))) = 0
    rw [ballFlagEquiv.symm_apply_apply]
    exact p.property.2,
    (congrArg (· '' A.core) hemb).trans
      ((image_image ballFlagCoordinates i K).symm.trans
        (congrArg (ballFlagCoordinates '' ·) (image_preimage_eq_of_subset hcover)))⟩

/-- Construct the unperturbed reading family and its exact compact source core
from the original framed filling in any chosen reading chart (F l.587–601).
The source remains a smooth surface across the input and reading boundaries. -/
theorem exists_stationary_readingFlag {β : E4 → X} (hβ : IsBallChart o β)
    (F : Filling H X o c) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace FlagSourcePlane M)
      (_ : IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M) (A : FlagFamily M),
      (∀ s, A.embed s = A.embed 0) ∧
      A.embed 0 '' A.core = ballFlagCoordinates '' (readingSurface β F).carrier := by
  obtain ⟨M, top, charts, sm, A, stationary, _, carrier⟩ := exists_stationary_readingFlag_zero hβ F
  exact ⟨M, top, charts, sm, A, stationary, carrier⟩

end ExoticS4.Movie
