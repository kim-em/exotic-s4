/-
Supported perturbations in a chosen reading chart (F l.587–601, T4b).
-/
module

public import ExoticS4.Lib.Movie.BallMovieAtlas
public import ExoticS4.Lib.Movie.ProjectionRelativeMultisheet

/-! # Relative perturbations of the actual reading family -/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Function Set
open scoped ContDiff Manifold Topology

namespace FlagFamily

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- The jointly smooth displacements used for relative transversality act on the
actual family in the chosen reading chart. The slice diffeomorphisms preserve
immersiveness and embeddedness, and the compact source core is retained
(F l.587–601). -/
def displace (A : FlagFamily M) (u : ℝ × FlagAmbientSpace → FlagAmbientSpace)
    (hu : ContDiff ℝ ∞ u)
    (hφ : ∀ s, ∃ φ : FlagAmbientSpace ≃ₘ^∞⟮𝓘(ℝ, FlagAmbientSpace), 𝓘(ℝ, FlagAmbientSpace)⟯
      FlagAmbientSpace, ⇑φ = fun y => y + u (s, y)) : FlagFamily M where
  embed s p := A.embed s p + u (s, A.embed s p)
  smooth := by
    have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, FlagAmbientSpace)) 𝓘(ℝ, FlagAmbientSpace) ∞
        (fun z : ℝ × FlagAmbientSpace => z.2 + u z) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (contDiff_snd.add hu).contMDiff
    exact h.comp (contMDiff_fst.prodMk A.smooth)
  embedding s := by
    obtain ⟨φ, hEq⟩ := hφ s
    have he : Topology.IsEmbedding (φ ∘ A.embed s) :=
      φ.toHomeomorph.isEmbedding.comp (A.embedding s)
    simpa only [Function.comp_def, hEq] using he
  immersion s p := by
    obtain ⟨φ, hEq⟩ := hφ s
    have hi := (φ.mfderiv_diffeomorph_comp_injective_iff
      (K := 𝓘(ℝ, FlagSourcePlane)) (by simp)).mpr (A.immersion s p)
    have he : φ ∘ A.embed s = fun p => A.embed s p + u (s, A.embed s p) := by
      rw [hEq]
      rfl
    exact he ▸ hi
  core := A.core
  compact_core := A.compact_core

/-- The genuine projection difference in the perturbed family is the
multisheet equation used by the relative transversality theorem
(F l.599–601). -/
theorem displace_multipleDifference (A : FlagFamily M)
    {u : ℝ × FlagAmbientSpace → FlagAmbientSpace} (hu : ContDiff ℝ ∞ u)
    (hφ : ∀ s, ∃ φ : FlagAmbientSpace ≃ₘ^∞⟮𝓘(ℝ, FlagAmbientSpace), 𝓘(ℝ, FlagAmbientSpace)⟯
      FlagAmbientSpace, ⇑φ = fun y => y + u (s, y))
    {k : ℕ} (x : Fin (k + 1) → M) :
    (A.displace u hu hφ).multipleDifference x =
      multisheetDifference (ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ)
        (fun j z => A.embed z.1 ((chartAt FlagSourcePlane (x j)).symm z.2)) u := rfl

/-- The relative family fixes every sheet point outside the closed support of
the displacement, including protected collars and parameter ends (F l.587–601). -/
theorem displace_embed_eq_of_notMem_tsupport (A : FlagFamily M)
    {u : ℝ × FlagAmbientSpace → FlagAmbientSpace} (hu : ContDiff ℝ ∞ u)
    (hφ : ∀ s, ∃ φ : FlagAmbientSpace ≃ₘ^∞⟮𝓘(ℝ, FlagAmbientSpace), 𝓘(ℝ, FlagAmbientSpace)⟯
      FlagAmbientSpace, ⇑φ = fun y => y + u (s, y))
    {s : ℝ} {p : M} (hp : (s, A.embed s p) ∉ tsupport u) :
    (A.displace u hu hφ).embed s p = A.embed s p := by
  simp [displace, image_eq_zero_of_notMem_tsupport hp]

/-- A compact displacement supported in the open parameter interval fixes
whole neighbourhoods of both ends of the actual family (F l.587–601). -/
theorem displace_exists_end_bands (A : FlagFamily M)
    {u : ℝ × FlagAmbientSpace → FlagAmbientSpace} (hu : ContDiff ℝ ∞ u)
    (hφ : ∀ s, ∃ φ : FlagAmbientSpace ≃ₘ^∞⟮𝓘(ℝ, FlagAmbientSpace), 𝓘(ℝ, FlagAmbientSpace)⟯
      FlagAmbientSpace, ⇑φ = fun y => y + u (s, y))
    (hcompact : HasCompactSupport u) (hU : tsupport u ⊆ Ioo 0 1 ×ˢ (univ : Set FlagAmbientSpace)) :
    ∃ T : Set ℝ, IsOpen T ∧ 0 ∈ T ∧ 1 ∈ T ∧
      ∀ s ∈ T, (A.displace u hu hφ).embed s = A.embed s := by
  refine ⟨(Prod.fst '' tsupport u)ᶜ,
    (hcompact.isCompact.image continuous_fst).isClosed.isOpen_compl,
    fun ⟨_, hz, heq⟩ => (ne_of_gt (hU hz).1.1) heq,
    fun ⟨_, hz, heq⟩ => (ne_of_lt (hU hz).1.2) heq, ?_⟩
  exact fun s hs => funext fun p =>
    A.displace_embed_eq_of_notMem_tsupport hu hφ (fun hz => hs ⟨(s, A.embed s p), hz, rfl⟩)

end FlagFamily

namespace OrdinaryBallSlice

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {β : E4 → X} {F : Filling H X o c}

/-- On a stationary part of the original family, a displacement fixing the
actual core retains the exact carrier of the ordinary reading supplied by T4b
(F l.587–601). -/
theorem displace_carrier (p : OrdinaryBallSlice β F)
    {u : ℝ × FlagAmbientSpace → FlagAmbientSpace} (hu : ContDiff ℝ ∞ u)
    (hφ : ∀ s, ∃ φ : FlagAmbientSpace ≃ₘ^∞⟮𝓘(ℝ, FlagAmbientSpace), 𝓘(ℝ, FlagAmbientSpace)⟯
      FlagAmbientSpace, ⇑φ = fun y => y + u (s, y))
    {s : ℝ} :
    letI : TopologicalSpace p.Source := p.topology
    letI : ChartedSpace FlagSourcePlane p.Source := p.charts
    p.family.embed s = p.family.embed p.time →
    (∀ x ∈ p.family.core, (s, p.family.embed s x) ∉ tsupport u) →
    (p.family.displace u hu hφ).embed s '' p.family.core =
      ballFlagCoordinates '' (Metric.closedBall 0 1 ∩ β ⁻¹' F.surface.carrier) := by
  let : TopologicalSpace p.Source := p.topology
  let : ChartedSpace FlagSourcePlane p.Source := p.charts
  intro hstationary hfix
  rw [← p.carrier, ← hstationary]
  exact Set.image_congr (fun x hx =>
    p.family.displace_embed_eq_of_notMem_tsupport hu hφ (hfix x hx))

end OrdinaryBallSlice

end ExoticS4.Movie
