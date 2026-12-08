import ExoticS4.Paper.Manifold.MarkedAnnulusAttachment
import TauCeti.Geometry.Manifold.Boundary.Collar.Pushout
import TauCeti.Geometry.Manifold.Algebra.LieGroup

/-!
# Signed radial coordinates at the companion torus

The two actual half-radius tube collars in the gluing of X l.947–961 give a
signed product neighborhood. It is disjoint from the surviving knot torus,
so its coordinates persist in the compact bar of X (2.6).
-/

open TauCeti Topology Set CategoryTheory Limits
open scoped Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CompanionSeam

private def half {S X : Type*} {A : Set X} (b : S × ℝ → X)
    (side : ∀ q, b q ∈ A ↔ 0 ≤ q.2) (q : S × Ico (0 : ℝ) 1) : A :=
  ⟨b (q.1,q.2), (side _).2 q.2.property.1⟩

private theorem isCollar_half {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    {A : Set X} {f : S → A} {b : S × ℝ → X}
    (hb : IsBicollar (Subtype.val ∘ f) b) (side : ∀ q, b q ∈ A ↔ 0 ≤ q.2) :
    IsCollar f (half b side) := by
  refine ⟨?_, fun q ↦ Subtype.ext (hb.apply_zero q)⟩
  have he : IsEmbedding (fun q : S × Ico (0 : ℝ) 1 ↦ b (q.1, (q.2 : ℝ))) :=
    hb.isOpenEmbedding.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  refine ⟨he.codRestrict _ _, ?_⟩
  have hr : range (half b side) = Subtype.val ⁻¹' (b '' {q | q.2 < 1}) := by
    ext x
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨(q.1,q.2),q.2.property.2,rfl⟩
    · rintro ⟨⟨u,s⟩,hs,h⟩
      exact ⟨(u,⟨s,(side _).mp (h.symm ▸ x.property),hs⟩),Subtype.ext h⟩
  rw [hr]
  exact (hb.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_snd continuous_const)).preimage
    continuous_subtypeVal

private abbrev linkRadial (q : (Circle × Circle) × ℝ) :=
  halveBicollar (FourPlat.tubes 1) (FourPlat.crossingCoordinates q.1,q.2)

private theorem link_mem (q : (Circle × Circle) × ℝ) :
    linkRadial q ∈ linkExterior (fun i ↦ FourPlat.tubes i ∘ SolidTorus.halve) ↔ 0 ≤ q.2 := by
  let u := (FourPlat.crossingCoordinates q.1,q.2)
  have he := congrArg (u ∈ ·)
    (FourPlat.tubes_isNeighborhood.neighborhood 1).preimage_halveBicollar_knotExterior
  change (linkRadial q ∈ knotExterior (Φ := FourPlat.tubes 1 ∘ SolidTorus.halve)) =
    (True ∧ 0 ≤ q.2) at he
  simp only [true_and, eq_iff_iff] at he
  simp only [linkExterior, mem_iInter]
  refine ⟨fun h ↦ he.mp (h 1), ?_⟩
  intro hs i
  by_cases h : i = 1
  · simpa [h] using he.mpr hs
  · rw [mem_knotExterior]
    rintro ⟨x, -, hx⟩
    exact (FourPlat.tubes_isNeighborhood.pairwiseDisjoint_range h).ne_of_mem
      (mem_range_self (SolidTorus.halve x)) (range_halveBicollar_subset _ (mem_range_self u)) hx

/-- The nonnegative half in the native link exterior, in preferred crossing coordinates. -/
def linkHalf := half linkRadial link_mem

theorem isCollar_linkHalf : IsCollar FourPlat.crossingBoundary linkHalf := by
  apply isCollar_half
  exact ⟨(FourPlat.tubes_isNeighborhood.neighborhood 1).isBicollar_halveBicollar.isOpenEmbedding.comp
    (FourPlat.crossingCoordinates.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding,
    fun q ↦ (FourPlat.tubes_isNeighborhood.neighborhood 1).isBicollar_halveBicollar.apply_zero
      (FourPlat.crossingCoordinates q)⟩

variable (p : ℕ) (hp : Odd p)

private abbrev tube := companionTube (companionKnot p hp)

/-- The nonnegative radial depth in the native companion exterior, in the same seam marking. -/
def companionHalf := half (tube p hp).satelliteBicollar (tube p hp).satelliteBicollar_mem_exterior_iff

theorem isCollar_companionHalf : IsCollar (companionBoundary p hp) (companionHalf p hp) :=
  isCollar_half (f := companionBoundary p hp) (tube p hp).isBicollar_satelliteBicollar _

private abbrev seamSquare := IsPushout.of_hasPushout (TopCat.ofHom FourPlat.crossingBoundary)
  (TopCat.ofHom (companionBoundary p hp))

/-- The signed torus coordinates in the actual pushout of the link and companion exteriors. -/
def exteriorChart : C((Circle × Circle) × Ioo (-1 : ℝ) 1, Exterior p hp) :=
  IsCollar.glue (seamSquare p hp) isCollar_linkHalf (isCollar_companionHalf p hp)

theorem exteriorChart_isOpenEmbedding : IsOpenEmbedding (exteriorChart p hp) :=
  IsCollar.isOpenEmbedding_glue (seamSquare p hp) _ _

theorem exteriorChart_link (q : (Circle × Circle) × Ico (0 : ℝ) 1) :
    exteriorChart p hp (IsCollar.signedInl q) = fromLink p hp (linkHalf q) :=
  IsCollar.glue_signedInl ..

theorem exteriorChart_companion (q : (Circle × Circle) × Ico (0 : ℝ) 1) :
    exteriorChart p hp (IsCollar.signedInr q) = fromCompanion p hp (companionHalf p hp q) :=
  IsCollar.glue_signedInr ..

/-- The entire crossing torus neighborhood misses the surviving knot torus. -/
theorem exteriorChart_disjoint :
    Disjoint (range (knotBoundary p hp)) (range (exteriorChart p hp)) := by
  apply disjoint_left.mpr
  rintro _ ⟨v,rfl⟩ ⟨u,hu⟩
  obtain ⟨q,rfl⟩ | ⟨q,rfl⟩ := IsCollar.range_signedInl_union_range_signedInr.symm ▸ mem_univ u
  · rw [exteriorChart_link] at hu
    have h := (fromLink_closed p hp).injective hu
    exact (FourPlat.tubes_isNeighborhood.pairwiseDisjoint_range (by decide : (1 : Fin 2) ≠ 0)).ne_of_mem
      (range_halveBicollar_subset _ (mem_range_self (FourPlat.crossingCoordinates q.1,(q.2 : ℝ))))
      (mem_range_self (SolidTorus.halve (SolidTorus.boundaryInclusion v))) (congrArg Subtype.val h)
  · rw [exteriorChart_companion] at hu
    exact disjoint_left.mp (knotBoundary_disjoint p hp) (mem_range_self v) ⟨_,hu⟩

/-- The signed radial chart, now in the compact satellite bar itself. -/
def barChart := (fromExterior p hp).hom.comp (exteriorChart p hp)

theorem barChart_isOpenEmbedding : IsOpenEmbedding (barChart p hp) := by
  let A := (range (meridionalAnnulus p hp))ᶜ
  have ha (u) : exteriorChart p hp u ∈ A := by
    rintro ⟨q,hq⟩
    exact disjoint_left.mp (exteriorChart_disjoint p hp) ⟨(q.1,longitudeArc q.2),hq⟩
      (mem_range_self u)
  have he := exteriorChart_isOpenEmbedding p hp
  have h : IsOpenEmbedding (A.codRestrict (exteriorChart p hp) ha) := by
    refine ⟨he.isEmbedding.codRestrict _ _, ?_⟩
    rw [Set.range_codRestrict]
    exact he.isOpen_range.preimage continuous_subtypeVal
  have hA : IsOpenEmbedding (A.domRestrict (fromExterior p hp)) :=
    TauCeti.TopCat.isOpenEmbedding_domRestrict_compl_range_of_isPushout
      (IsPushout.of_hasPushout (TopCat.ofHom pantsAnnulus) (TopCat.ofHom (meridionalAnnulus p hp)))
      (isCompact_range (meridionalAnnulus p hp).continuous).isClosed
  exact hA.comp h

/-- Positive signed depth is the physical crossing tube with its preferred longitude correction. -/
theorem barChart_link (q : (Circle × Circle) × Ico (0 : ℝ) 1) :
    barChart p hp (IsCollar.signedInl q) = fromExterior p hp (fromLink p hp
      ⟨halveBicollar (FourPlat.tubes 1) (FourPlat.crossingCoordinates q.1,(q.2 : ℝ)),
        (link_mem (q.1,(q.2 : ℝ))).mpr q.2.property.1⟩) :=
  congrArg (fromExterior p hp) (exteriorChart_link p hp q)

/-- Negative signed depth is the peripheral tube of the companion, in exchanged slopes. -/
theorem barChart_companion (q : (Circle × Circle) × Ico (0 : ℝ) 1) :
    barChart p hp (IsCollar.signedInr q) = fromExterior p hp (fromCompanion p hp
      ⟨halveBicollar (tube p hp).peripheralTube ((tube p hp).gluingCoordinates q.1,(q.2 : ℝ)),
        ((tube p hp).satelliteBicollar_mem_exterior_iff (q.1,(q.2 : ℝ))).mpr q.2.property.1⟩) :=
  congrArg (fromExterior p hp) (exteriorChart_companion p hp q)

private theorem pow_smooth (k : ℤ) :
    ContMDiff (𝓡 1) (𝓡 1) ∞ (fun z : Circle ↦ z ^ k) := TauCeti.contMDiff_zpow k

/-- The change from seam angles to raw crossing-tube angles is smooth in both directions. -/
theorem crossingCoordinates_smooth :
    ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ FourPlat.crossingCoordinates ∧
    ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ FourPlat.crossingCoordinates.symm :=
  ⟨(contMDiff_fst.mul ((pow_smooth _).comp contMDiff_snd)).prodMk contMDiff_snd,
   (contMDiff_fst.mul ((pow_smooth _).comp contMDiff_snd)).prodMk contMDiff_snd⟩

/-- The companion slope exchange and its inverse are smooth in the peripheral torus angles. -/
theorem companionCoordinates_smooth :
    ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ (tube p hp).gluingCoordinates ∧
    ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ (tube p hp).gluingCoordinates.symm :=
  ⟨(contMDiff_snd.mul ((pow_smooth _).comp contMDiff_fst)).prodMk contMDiff_fst,
   contMDiff_snd.prodMk (contMDiff_fst.mul ((pow_smooth _).comp contMDiff_snd))⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CompanionSeam
