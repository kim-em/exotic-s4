/-
The global regular-level dictionary for closed surface germs (F l.582-598, 692-700).
-/
module

public import ExoticS4.Lib.Movie.SurfaceCharts
public import TauCeti.Geometry.Manifold.RegularValue.Level.Open

/-!
# The manifold carried by a closed framed germ

A framed germ without input holes has a regular presentation on one open ambient
neighbourhood of its whole carrier. Thus TauCeti's regular-level atlas applies to
the actual carrier, with its subspace topology. No global regularity of the defining
map is required. This is an adapter for Sard and Morse theory, not a movie theorem.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Filter TauCeti
open scoped Manifold ContDiff Topology

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] {S : SurfaceData W}

/-- One regular presentation contains the entire surface when there are no holes. -/
theorem exists_covering_regularPatch (hS : IsFramedSurface S ∅) :
    ∃ P : RegularPatch S, S.carrier ⊆ P.domain := by
  obtain ⟨U, hU, hSU, hgood⟩ := hS.exists_open_germ
  exact ⟨{ domain := ⟨U, hU⟩
           zero_iff := fun y => ⟨fun hy => ((hgood y y.property).2 hy).resolve_right
             (notMem_empty _), hS.f_eq_zero _⟩
           smooth := fun y => (hgood y y.property).1
           regular := fun y hy => isRegularPoint_iff.mpr (hS.submersion y
             (((hgood y y.property).2 hy).resolve_right (notMem_empty _))) }, hSU⟩

/-- A closed carrier with one covering regular presentation recovers the original
framed-germ conditions. Thus the regular-level adapter does not weaken that notion. -/
theorem isFramedSurface_of_covering_regularPatch (P : RegularPatch S)
    (hcover : S.carrier ⊆ P.domain) (hclosed : IsClosed S.carrier) :
    IsFramedSurface S ∅ where
  isClosed := hclosed
  disjoint := disjoint_empty _
  f_eq_zero x hx := (P.zero_iff ⟨x, hcover hx⟩).mpr hx
  smooth := (show ∀ᶠ x in 𝓝ˢ S.carrier, x ∈ P.domain from
    P.domain.isOpen.mem_nhdsSet.mpr hcover).mono fun x hx => P.smooth ⟨x, hx⟩
  zeros := (show ∀ᶠ x in 𝓝ˢ S.carrier, x ∈ P.domain from
    P.domain.isOpen.mem_nhdsSet.mpr hcover).mono fun x hx hz =>
    Or.inl ((P.zero_iff ⟨x, hx⟩).mp hz)
  submersion x hx := isRegularPoint_iff.mp
    (P.regular ⟨x, hcover hx⟩ ((P.zero_iff ⟨x, hcover hx⟩).mpr hx))

/-- The closed-germ conditions are equivalent to a covering regular presentation,
with the same global defining function and the same carrier (F l.582-598). -/
theorem isFramedSurface_iff_coveringRegularPatch : IsFramedSurface S ∅ ↔
    IsClosed S.carrier ∧ ∃ P : RegularPatch S, S.carrier ⊆ P.domain :=
  ⟨fun h => ⟨h.isClosed, exists_covering_regularPatch h⟩,
    fun h => h.2.elim fun P hcover => isFramedSurface_of_covering_regularPatch P hcover h.1⟩

namespace RegularPatch

variable (P : RegularPatch S) (hcover : S.carrier ⊆ P.domain)
include P hcover

/-- A covering regular presentation describes exactly the original carrier. -/
theorem carrier_iff (x : W) : x ∈ S.carrier ↔ x ∈ P.domain ∧ S.f x = 0 :=
  ⟨fun hx => ⟨hcover hx, (P.zero_iff ⟨x, hcover hx⟩).mpr hx⟩,
    fun hx => (P.zero_iff ⟨x, hx.1⟩).mp hx.2⟩

/-- Smoothness of the original germ at points of the global carrier. -/
theorem smoothOfCover (x : W) (hx : x ∈ S.carrier) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞ S.f x :=
  P.smooth ⟨x, hcover hx⟩

/-- The defining differential retains rank two on the global carrier. -/
theorem regularOfCover (x : W) (hx : x ∈ S.carrier) :
    IsRegularPoint (𝓡 4) 𝓘(ℝ, E2) S.f x :=
  P.regular ⟨x, hcover hx⟩ ((P.carrier_iff hcover x).mp hx).2

/-- TauCeti's native atlas for the actual global carrier as a regular level in an
open neighbourhood. This needs no smoothness of the germ outside that neighbourhood. -/
@[instance_reducible]
def chartedSpaceOfCover : ChartedSpace (Fin 2 → ℝ) S.carrier :=
  regularLevelOnChartedSpace (fun x hx => (P.smoothOfCover hcover x hx).of_le (by simp))
    (P.carrier_iff hcover) (P.regularOfCover hcover)
    (show Module.finrank ℝ E4 - Module.finrank ℝ E2 = 2 by simp)

variable [IsManifold (𝓡 4) ∞ W]

/-- F l.582-598: the actual carrier is a smooth two-manifold. -/
theorem isManifoldOfCover : letI := P.chartedSpaceOfCover hcover
    IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ S.carrier := by
  exact isManifold_regularLevelOn (m := ∞) (by simp) (P.smoothOfCover hcover)
    (P.carrier_iff hcover) (P.regularOfCover hcover) (by simp)

/-- F l.582-598: the actual carrier includes smoothly in the original four-manifold. -/
theorem isSmoothEmbeddingOfCover : letI := P.chartedSpaceOfCover hcover
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞
      (Subtype.val : S.carrier → W) := by
  exact isSmoothEmbedding_coe_regularLevelOn (m := ∞) (by simp) (P.smoothOfCover hcover)
    (P.carrier_iff hcover) (P.regularOfCover hcover) (by simp)

/-- F l.596-598: the tangent plane is the kernel of the unchanged defining differential. -/
theorem range_mfderivOfCover : letI := P.chartedSpaceOfCover hcover
    ∀ x : S.carrier,
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) (Subtype.val : S.carrier → W) x).range =
        (mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f (x : W)).ker := by
  exact range_mfderiv_coe_regularLevelOn
    (fun x hx => (P.smoothOfCover hcover x hx).of_le (by simp))
    (P.carrier_iff hcover) (P.regularOfCover hcover) (by simp)

end RegularPatch

variable [IsManifold (𝓡 4) ∞ W]

/-- F l.582-598, 692-700: a framed germ without holes has a smooth embedded carrier
with its original topology and tangent planes. Empty carriers are allowed. -/
theorem exists_closedSurfaceAtlas (hS : IsFramedSurface S ∅) :
    ∃ a : ChartedSpace (Fin 2 → ℝ) S.carrier, letI := a
      IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ S.carrier ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞
        (Subtype.val : S.carrier → W) ∧
      ∀ x : S.carrier,
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) (Subtype.val : S.carrier → W) x).range =
          (mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f (x : W)).ker := by
  obtain ⟨P, hcover⟩ := exists_covering_regularPatch hS
  exact ⟨P.chartedSpaceOfCover hcover, P.isManifoldOfCover hcover,
    P.isSmoothEmbeddingOfCover hcover, P.range_mfderivOfCover hcover⟩

end ExoticS4.Movie
