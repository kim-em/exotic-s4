/-
Normal framing of the actual surface manifold (F l.596-598).
-/
module

public import ExoticS4.Lib.Movie.ClosedSurface
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.LevelTrivialization

/-!
# Intrinsic normal framing of a regular defining germ

A covering regular patch supplies the actual embedded surface and its original
normal map. TauCeti identifies the intrinsic normal quotient with `E2` and upgrades
this identification to a smooth bundle trivialization. The ambient orientation is
not yet assembled into a global orientation of a surface with input boundaries.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie.RegularPatch

open Set Filter TauCeti
open scoped Manifold ContDiff Topology

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {S : SurfaceData W} (P : RegularPatch S) (hcover : S.carrier ⊆ P.domain)

/-- The existing carrier inclusion, bundled for TauCeti's intrinsic normal bundle. -/
def embeddingOfCover : letI := P.chartedSpaceOfCover hcover
    SmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ S.carrier W :=
  letI := P.chartedSpaceOfCover hcover
  SmoothEmbedding.ofIsSmoothEmbedding Subtype.val (P.isSmoothEmbeddingOfCover hcover)

/-- The bundled embedding is the original inclusion on points. -/
@[simp] theorem coe_embeddingOfCover : letI := P.chartedSpaceOfCover hcover
    (P.embeddingOfCover hcover : S.carrier → W) = Subtype.val :=
  letI := P.chartedSpaceOfCover hcover
  SmoothEmbedding.coe_ofIsSmoothEmbedding _ (P.isSmoothEmbeddingOfCover hcover)

/-- F l.596-598: the defining differential gives the intrinsic normal framing of the
actual surface, rather than just a chosen complement of its tangent plane. -/
def normalFramingOfCover (x : S.carrier) :
    letI := P.chartedSpaceOfCover hcover
    haveI := P.isManifoldOfCover hcover
    (P.embeddingOfCover hcover).isImmersion.NormalSpace x (by simp) ≃L[ℝ] E2 :=
  letI := P.chartedSpaceOfCover hcover
  haveI := P.isManifoldOfCover hcover
  (P.embeddingOfCover hcover).normalSpaceEquivOfLevel (g := S.f)
    (c := S.f ((P.embeddingOfCover hcover) x)) x (by simp)
    (by simpa only [coe_embeddingOfCover] using
      (Filter.Eventually.of_forall fun y : S.carrier =>
        ((P.carrier_iff hcover y).mp y.property).2.trans
          ((P.carrier_iff hcover x).mp x.property).2.symm))
    (by simpa only [coe_embeddingOfCover] using P.regularOfCover hcover x x.property)
    (by simp)

/-- F l.596-598: an ambient tangent vector is read in the intrinsic normal framing
by the original defining differential. This fixes the entire ordered normal coordinate map. -/
@[simp] theorem normalFramingOfCover_normalClass :
    letI := P.chartedSpaceOfCover hcover
    haveI := P.isManifoldOfCover hcover
    ∀ (x : S.carrier) (v : TangentSpace (𝓡 4) ((P.embeddingOfCover hcover) x)),
      P.normalFramingOfCover hcover x
        ((P.embeddingOfCover hcover).isImmersion.normalClass x (by simp) v) =
          mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f ((P.embeddingOfCover hcover) x) v :=
  letI := P.chartedSpaceOfCover hcover
  haveI := P.isManifoldOfCover hcover
  fun x v => (P.embeddingOfCover hcover).normalSpaceEquivOfLevel_normalClass (g := S.f)
    (c := S.f ((P.embeddingOfCover hcover) x)) x (by simp)
    (by simpa only [coe_embeddingOfCover] using
      (Filter.Eventually.of_forall fun y : S.carrier =>
        ((P.carrier_iff hcover y).mp y.property).2.trans
          ((P.carrier_iff hcover x).mp x.property).2.symm))
    (by simpa only [coe_embeddingOfCover] using P.regularOfCover hcover x x.property)
    (by simp) v

/-- F l.596-598: the defining differential trivializes the entire smooth intrinsic
normal bundle. This uses TauCeti's level-set trivialization, including its quotient topology. -/
def normalBundleFramingOfCover :
    letI := P.chartedSpaceOfCover hcover
    haveI := P.isManifoldOfCover hcover
    let f := P.embeddingOfCover hcover
    letI := f.instTopologicalSpaceNormalBundle (K := E2) (by simp)
    letI := f.normalSpaceFiberBundle (by simp) (P := E2) (by simp)
    Bundle.TotalSpace E2 (fun x => f.isImmersion.NormalSpace x (by simp)) ≃ₘ⟮
      (𝓘(ℝ, Fin 2 → ℝ)).prod 𝓘(ℝ, E2),
      (𝓘(ℝ, Fin 2 → ℝ)).prod 𝓘(ℝ, E2)⟯ (S.carrier × E2) :=
  letI := P.chartedSpaceOfCover hcover
  haveI := P.isManifoldOfCover hcover
  letI := (P.embeddingOfCover hcover).instTopologicalSpaceNormalBundle (K := E2) (by simp)
  (P.embeddingOfCover hcover).normalBundleDiffeomorphOfLevel (g := S.f) (m := ∞)
    (by simp)
    (fun x => by simpa [coe_embeddingOfCover] using P.smoothOfCover hcover x x.property)
    (fun x => by simpa only [coe_embeddingOfCover] using
      (Filter.Eventually.of_forall fun y : S.carrier =>
        ((P.carrier_iff hcover y).mp y.property).2.trans
          ((P.carrier_iff hcover x).mp x.property).2.symm))
    (fun x => by simpa only [coe_embeddingOfCover] using P.regularOfCover hcover x x.property)
    (by simp)

end ExoticS4.Movie.RegularPatch
