module

public import ExoticS4.Lib.Movie.AdaptedMovie
public import ExoticS4.Lib.Movie.BallContracts

/-!
# Ball fillings from movie and pasting data

For a movie band, every read uses the same ambient normal map. For cap
pasting, the continued sheets agree on an open overlap. These two sources
of agreement give the Euclidean relative converse its exact collar data
(F l.587–601, 698–713).
-/

@[expose] public section

namespace ExoticS4.Movie

open Set Filter Metric TauCeti Gl2.Tangle
open scoped Manifold ContDiff Topology

variable {B : Type} [TopologicalSpace B] [ChartedSpace (Fin 2 → ℝ) B]
  [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ B] {q : B → E4}
  {H : FramedLink → Type} {L : FramedLink} {n : ℕ}
  (balls : Fin n → PastingBall H (W := E4) stdOrientation)

section Movie

variable {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
  {T : LocalTemplates P k Label} {C₀ : Type} {D : DiagramBoundary C₀}
  {D₀ D₁ : FramedDiagram P k D}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E C M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace C]
  [TopologicalSpace M] [ChartedSpace C M] {I : ModelWithCorners ℝ E C}
  {G : MovieTrace T V} {a b : ℝ}

/-- The actual normal map of an adapted band gives the framing in Euclidean
ball coordinates. A continuation from the embedded interior and labelled
radial collars retains that map on the protected germ. Every compact part of
the reading that must keep its full germ can be included in the closed set
`K` (F l.582–601). -/
theorem AdaptedSurfaceMovie.exists_ballFilling
    (reading : AdaptedSurfaceMovie (I := I) (M := M) G a b D D₀ D₁)
    (φ : E4 ≃ₘ^∞⟮𝓡 4, slabModel V⟯ SlabSpace V)
    (hq : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ q)
    (hband : ∀ z, φ (q z) ∈ reading.embedding '' (reading.height ⁻¹' Icc a b))
    (hdisjoint : Pairwise (Function.onFun Disjoint fun i => (balls i).closedBall))
    {K carrier : Set E4} (hK : IsClosed K) (hclosed : IsClosed carrier)
    (hmiss : Disjoint carrier (⋃ i, (balls i).openBall))
    (hinner : range q \ ⋃ i, (balls i).openBall ⊆ carrier)
    (hboundary : carrier \ range q ⊆ ⋃ i, (balls i).chart '' sphere 0 1)
    (hKchart : ∀ i, (balls i).chart '' sphere 0 1 ⊆ K)
    (hcollar : ∀ i, (balls i).CollaredBy ⟨carrier, reading.normal ∘ φ⟩)
    (hend : ∀ᶠ x in cocompact E4, x ∈ K ∧ reading.normal (φ x) = L.f x ∧
      (x ∈ carrier ↔ x ∈ L.cone)) :
    ∃ F : BallFilling H L, F.surface.carrier = carrier ∧
      (∀ z, fderiv ℝ F.surface.f (q z) = fderiv ℝ (reading.normal ∘ φ) (q z)) ∧
      (F.surface.f =ᶠ[𝓝ˢ K] (reading.normal ∘ φ)) ∧
      Nonempty (RegularContinuation F.surface (⋃ i, F.chart i '' ball 0 1)) ∧
      ∃ e : Fin n ≃ Fin F.n, ∀ i,
        F.chart (e i) = (balls i).chart ∧ F.tag (e i) = ⟨(balls i).link, (balls i).label⟩ := by
  obtain ⟨U, hU, hbandU, hsmooth⟩ := eventually_nhdsSet_iff_exists.mp reading.normal_smooth
  have hN : ContDiffOn ℝ ∞ (reading.normal ∘ φ) (φ ⁻¹' U) :=
    fun x hx => ((hsmooth (φ x) hx).comp x φ.contMDiff.contMDiffAt).contDiffAt.contDiffWithinAt
  have hzero (z : B) : (reading.normal ∘ φ) (q z) = 0 := by
    obtain ⟨p, hp, heq⟩ := hband z
    exact (congrArg reading.normal heq).symm.trans (reading.normal_zero p hp)
  have hrank (z : B) : Function.Surjective (fderiv ℝ (reading.normal ∘ φ) (q z)) := by
    obtain ⟨p, hp, heq⟩ := hband z
    exact isRegularPoint_iff_surjective_fderiv.mp <|
      (φ.isRegularPoint_comp_iff (by simp)).mpr (heq ▸ reading.normal_regular p hp)
  exact exists_ballFilling_of_normalMap hq (hU.preimage φ.continuous)
    (range_subset_iff.mpr fun z => hbandU (hband z)) hN hzero hrank isOpen_univ hK
    (subset_univ _) (fun _ _ => rfl) balls hdisjoint hclosed hmiss hinner hboundary hKchart
    hcollar hend

end Movie

/-- Compatible cap extensions in ball coordinates give a labelled filling
from the embedded interior of one extension and the protected equation of
the other. The compatibility used by cap pasting supplies the overlap
identity for the relative normal equation (F l.698–713). -/
theorem CollaredSheet.exists_ballFilling
    (interior collar : CollaredSheet E4 (⋃ i, (balls i).openBall))
    (hcompat : interior.Compatible collar)
    (hq : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ q)
    (hqI : ∀ b, q b ∈ interior.surface.carrier ∩ interior.domain)
    (hdisjoint : Pairwise (Function.onFun Disjoint fun i => (balls i).closedBall))
    {K carrier : Set E4} (hK : IsClosed K) (hKV : K ⊆ collar.domain) (hclosed : IsClosed carrier)
    (hmiss : Disjoint carrier (⋃ i, (balls i).openBall))
    (hinner : range q \ ⋃ i, (balls i).openBall ⊆ carrier)
    (hboundary : carrier \ range q ⊆ ⋃ i, (balls i).chart '' sphere 0 1)
    (hKchart : ∀ i, (balls i).chart '' sphere 0 1 ⊆ K)
    (hcollar : ∀ i, (balls i).CollaredBy ⟨carrier, collar.surface.f⟩)
    (hend : ∀ᶠ x in cocompact E4, x ∈ K ∧ collar.surface.f x = L.f x ∧
      (x ∈ carrier ↔ x ∈ L.cone)) :
    ∃ F : BallFilling H L, F.surface.carrier = carrier ∧
      (∀ b, fderiv ℝ F.surface.f (q b) = fderiv ℝ interior.surface.f (q b)) ∧
      (F.surface.f =ᶠ[𝓝ˢ K] collar.surface.f) ∧
      Nonempty (RegularContinuation F.surface (⋃ i, F.chart i '' ball 0 1)) ∧
      ∃ e : Fin n ≃ Fin F.n, ∀ i,
        F.chart (e i) = (balls i).chart ∧ F.tag (e i) = ⟨(balls i).link, (balls i).label⟩ := by
  have hframed (b : B) := (interior.framed (q b) (hqI b).2).valid (hqI b).1
  have hsmooth : ∀ᶠ x in 𝓝ˢ (range q), ContDiffAt ℝ ∞ interior.surface.f x :=
    eventually_nhdsSet_iff_forall.mpr fun _ ⟨b, hb⟩ =>
      hb ▸ (hframed b).2.2.2.mono fun _ hx => hx.1.contDiffAt
  obtain ⟨U, hU, hqU, hUsmooth⟩ := eventually_nhdsSet_iff_exists.mp hsmooth
  exact exists_ballFilling_of_normalMap hq (hU.inter interior.open_domain)
    (range_subset_iff.mpr fun b => ⟨hqU (mem_range_self b), (hqI b).2⟩)
    (fun x hx => (hUsmooth x hx.1).contDiffWithinAt)
    (fun b => (hframed b).2.1)
    (fun b => isRegularPoint_iff_surjective_fderiv.mp (isRegularPoint_iff.mpr (hframed b).2.2.1))
    collar.open_domain hK hKV (fun x hx => (hcompat x ⟨hx.1.2, hx.2⟩).2) balls
    hdisjoint hclosed hmiss hinner hboundary hKchart hcollar hend

end ExoticS4.Movie
