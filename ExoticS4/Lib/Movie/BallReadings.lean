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
radial collars retains the read carrier and its entire defining germ, as
well as the protected set `K`. The part of the interior beyond the read
band, including an unbounded radial end, uses its supplied framed extension
(F l.582–601). -/
theorem AdaptedSurfaceMovie.exists_ballFilling
    (reading : AdaptedSurfaceMovie (I := I) (M := M) G a b D D₀ D₁)
    (φ : E4 ≃ₘ^∞⟮𝓡 4, slabModel V⟯ SlabSpace V)
    (hq : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ q)
    (hdisjoint : Pairwise (Function.onFun Disjoint fun i => (balls i).closedBall))
    {K carrier : Set E4} (hK : IsClosed K) (hclosed : IsClosed carrier)
    (hband : carrier ∩ φ ⁻¹' (Prod.fst ⁻¹' Icc a b) =
      φ ⁻¹' (reading.embedding '' (reading.height ⁻¹' Icc a b)))
    (hext : ∀ z, φ (q z) ∉ reading.embedding '' (reading.height ⁻¹' Icc a b) →
      q z ∈ carrier ∧ FramedAt (⟨carrier, reading.normal ∘ φ⟩ : SurfaceData E4)
        (⋃ i, (balls i).openBall) (q z))
    (hmiss : Disjoint carrier (⋃ i, (balls i).openBall))
    (hinner : range q \ ⋃ i, (balls i).openBall ⊆ carrier)
    (hboundary : carrier \ range q ⊆ ⋃ i, (balls i).chart '' sphere 0 1)
    (hKchart : ∀ i, (balls i).chart '' sphere 0 1 ⊆ K)
    (hcollar : ∀ i, (balls i).CollaredBy ⟨carrier, reading.normal ∘ φ⟩)
    (hend : ∀ᶠ x in cocompact E4, x ∈ K ∧ reading.normal (φ x) = L.f x ∧
      (x ∈ carrier ↔ x ∈ L.cone)) :
    ∃ F : BallFilling H L, F.surface.carrier = carrier ∧
      F.surface.carrier ∩ φ ⁻¹' (Prod.fst ⁻¹' Icc a b) =
        φ ⁻¹' (reading.embedding '' (reading.height ⁻¹' Icc a b)) ∧
      (∀ z, fderiv ℝ F.surface.f (q z) = fderiv ℝ (reading.normal ∘ φ) (q z)) ∧
      (F.surface.f =ᶠ[𝓝ˢ (K ∪ φ ⁻¹' (reading.embedding '' (reading.height ⁻¹' Icc a b)))]
        (reading.normal ∘ φ)) ∧
      Nonempty (RegularContinuation F.surface (⋃ i, F.chart i '' ball 0 1)) ∧
      ∃ e : Fin n ≃ Fin F.n, ∀ i,
        F.chart (e i) = (balls i).chart ∧ F.tag (e i) = ⟨(balls i).link, (balls i).label⟩ := by
  obtain ⟨U, hU, hbandU, hsmooth⟩ := eventually_nhdsSet_iff_exists.mp reading.normal_smooth
  have hN (z : B) :
      (∀ᶠ x in 𝓝 (q z), ContDiffAt ℝ ∞ (reading.normal ∘ φ) x) ∧
      (reading.normal ∘ φ) (q z) = 0 ∧
      Function.Surjective (fderiv ℝ (reading.normal ∘ φ) (q z)) := by
    by_cases hz : φ (q z) ∈ reading.embedding '' (reading.height ⁻¹' Icc a b)
    · have hnear : ∀ᶠ x in 𝓝 (q z), φ x ∈ U :=
        (hU.preimage φ.continuous).mem_nhds (hbandU hz)
      obtain ⟨p, hp, heq⟩ := hz
      exact ⟨hnear.mono fun x hx => ((hsmooth (φ x) hx).comp x φ.contMDiff.contMDiffAt).contDiffAt,
        (congrArg reading.normal heq).symm.trans (reading.normal_zero p hp),
        isRegularPoint_iff_surjective_fderiv.mp
          ((φ.isRegularPoint_comp_iff (by simp)).mpr (heq ▸ reading.normal_regular p hp))⟩
    · obtain ⟨hmem, hframed⟩ := hext z hz
      obtain ⟨_, hzero, hrank, hnear⟩ := hframed.valid hmem
      exact ⟨hnear.mono fun _ hx => hx.1.contDiffAt, hzero,
        isRegularPoint_iff_surjective_fderiv.mp (isRegularPoint_iff.mpr hrank)⟩
  have hs : ∀ᶠ x in 𝓝ˢ (range q), ContDiffAt ℝ ∞ (reading.normal ∘ φ) x :=
    eventually_nhdsSet_iff_forall.mpr fun _ ⟨z, hz⟩ => hz ▸ (hN z).1
  obtain ⟨O, hO, hqO, hOsmooth⟩ := eventually_nhdsSet_iff_exists.mp hs
  let readCarrier := φ ⁻¹' (reading.embedding '' (reading.height ⁻¹' Icc a b))
  have hreadClosed : IsClosed readCarrier :=
    (reading.compact.image reading.embedding.contMDiff.continuous).isClosed.preimage φ.continuous
  obtain ⟨F, hcarrier, hframe, hgerm, hcont, htags⟩ := exists_ballFilling_of_normalMap hq hO hqO
    (fun x hx => (hOsmooth x hx).contDiffWithinAt) (fun z => (hN z).2.1) (fun z => (hN z).2.2)
    isOpen_univ (hK.union hreadClosed) (subset_univ _) (fun _ _ => rfl) balls
    hdisjoint hclosed hmiss hinner hboundary
    (fun i => (hKchart i).trans subset_union_left) hcollar
    (hend.mono fun _ hx => ⟨Or.inl hx.1, hx.2⟩)
  exact ⟨F, hcarrier, hcarrier.symm ▸ hband, hframe, hgerm, hcont, htags⟩

end Movie

/-- Compatible cap extensions in ball coordinates give a labelled filling
from their pasted embedded interior and the protected equation of the collar.
The same compatibility used by cap pasting supplies the overlap identity
for the relative normal equation (F l.698–713). -/
theorem CollaredSheet.exists_ballFilling
    (interior collar : CollaredSheet E4 (⋃ i, (balls i).openBall))
    (hcompat : interior.Compatible collar)
    (hq : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ q)
    (hqI : range q ⊆ (interior.paste collar hcompat).surface.carrier)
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
      (∀ b, fderiv ℝ F.surface.f (q b) =
        fderiv ℝ (interior.paste collar hcompat).surface.f (q b)) ∧
      (F.surface.f =ᶠ[𝓝ˢ K] collar.surface.f) ∧
      Nonempty (RegularContinuation F.surface (⋃ i, F.chart i '' ball 0 1)) ∧
      ∃ e : Fin n ≃ Fin F.n, ∀ i,
        F.chart (e i) = (balls i).chart ∧ F.tag (e i) = ⟨(balls i).link, (balls i).label⟩ := by
  let sheet := interior.paste collar hcompat
  have hdom : sheet.surface.carrier ⊆ sheet.domain := by
    exact fun _ hx => hx.elim (fun hl => Or.inl hl.2) (fun hr => Or.inr hr.2)
  have hframed (b : B) :=
    (sheet.framed (q b) (hdom (hqI (mem_range_self b)))).valid (hqI (mem_range_self b))
  have hsmooth : ∀ᶠ x in 𝓝ˢ (range q), ContDiffAt ℝ ∞ sheet.surface.f x :=
    eventually_nhdsSet_iff_forall.mpr fun _ ⟨b, hb⟩ =>
      hb ▸ (hframed b).2.2.2.mono fun _ hx => hx.1.contDiffAt
  obtain ⟨U, hU, hqU, hUsmooth⟩ := eventually_nhdsSet_iff_exists.mp hsmooth
  exact exists_ballFilling_of_normalMap hq hU hqU
    (fun x hx => (hUsmooth x hx).contDiffWithinAt)
    (fun b => (hframed b).2.1)
    (fun b => isRegularPoint_iff_surjective_fderiv.mp (isRegularPoint_iff.mpr (hframed b).2.2.1))
    collar.open_domain hK hKV (fun x hx => (pasteSurface_agree_right hcompat x hx.2).2) balls
    hdisjoint hclosed hmiss hinner hboundary hKchart hcollar hend

end ExoticS4.Movie
