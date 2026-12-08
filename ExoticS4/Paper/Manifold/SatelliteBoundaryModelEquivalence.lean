import ExoticS4.Paper.Manifold.SatelliteExteriorPolarTransition
import ExoticS4.Paper.Manifold.SatelliteStandardSelfBands

/-!
# Coordinates for comparing the compact standard and physical satellite boundaries

The two planar pants and three parametrized central circles are disjoint strata
of each surface. A planar normalization on each strand gives the comparison
on these strata before extending across the three central circles.
-/

open Set Topology
open scoped unitInterval ContDiff Manifold

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open DrilledTube SeparatingSlit CornerRounding StandardMarking

private abbrev Pieces := (Fin 2 × planarPants) ⊕ (Fin 3 × Circle)

private def partition {X : Type*} (P : Fin 2 → planarPants → X) (C : Fin 3 → Circle → X)
    (hP : Function.Injective (Function.uncurry P)) (hC : Function.Injective (Function.uncurry C))
    (hc : (⋃ i, range (P i)) = (⋃ r, range (C r))ᶜ) : Pieces ≃ X :=
  Equiv.ofBijective (Sum.elim (Function.uncurry P) (Function.uncurry C)) (by
    have hn (a : Fin 2 × planarPants) (b : Fin 3 × Circle) : P a.1 a.2 ≠ C b.1 b.2 := by
      intro h
      have h' : P a.1 a.2 ∈ ⋃ i,range (P i) := mem_iUnion_of_mem a.1 (mem_range_self a.2)
      rw [hc,h] at h'
      exact h' (mem_iUnion_of_mem b.1 (mem_range_self b.2))
    constructor
    · rintro (a|a) (b|b) h
      · exact congrArg Sum.inl (hP h)
      · exact (hn a b h).elim
      · exact (hn b a h.symm).elim
      · exact congrArg Sum.inr (hC h)
    · intro x
      by_cases h : x ∈ ⋃ r,range (C r)
      · obtain ⟨r,w,rfl⟩ := mem_iUnion.mp h
        exact ⟨Sum.inr (r,w),rfl⟩
      · have hx : x ∈ (⋃ r,range (C r))ᶜ := h
        rw [← hc] at hx
        obtain ⟨i,z,rfl⟩ := mem_iUnion.mp hx
        exact ⟨Sum.inl (i,z),rfl⟩)

private def standardPartition : Pieces ≃ MarkedSurface :=
  partition pantsInclusion (fun r ↦ markedCuff r) (by
    intro a b h
    exact congrArg (fun y : PantsPieces ↦ (y.1,y.2)) (OpenGlue.inr_injective h))
    (by
      intro a b h
      exact congrArg (fun y : CuffPieces ↦ (y.1,y.2.1)) (OpenGlue.inl_injective h))
    pants_complement_cuffs

variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- The native angular coordinate used by the unnormalized standard collar comparison.
The exterior phase takes the ordinary reciprocal angle to the preferred perimeter. -/
def modelCuffPhase (r : Fin 3) : Circle ≃ₜ Circle :=
  if r=2 then (perimeterPhase p hp n).symm else Homeomorph.inv Circle

private abbrev Plane := ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ

private theorem indexed_injective {ι A X : Type*} (f : ι → A → X)
    (hinj : ∀ i, Function.Injective (f i)) (hd : Pairwise fun i j ↦ Disjoint (range (f i)) (range (f j))) :
    Function.Injective (Function.uncurry f) := by
  intro ⟨i,x⟩ ⟨j,y⟩ h
  by_cases hi : i=j
  · subst j
    exact Prod.ext rfl (hinj i h)
  · exact (disjoint_left.mp (hd hi) (mem_range_self x) ⟨y,h.symm⟩).elim

variable (s : I) (E : Bool → ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ)
variable (h₀ : ∀ b, E b 0=0) (h₁ : ∀ b, E b 1=1)

private abbrev P (i : Fin 2) := normalizedChart p hp n s (decide (i=1)) (E (decide (i=1)))
private abbrev C (r : Fin 3) (w : Circle) := threeCuffs p hp n s r (modelCuffPhase p hp n r w)

include h₀ h₁ in
private theorem physicalP_range (i : Fin 2) :
    range (fun z : planarPants ↦ (P p hp n s E i).symm z.val) = (roundedChart p hp n s (decide (i=1))).source := by
  let Q := P p hp n s E i
  have ht : Q.target = PantsShear.pants := normalizedChart_target p hp n s _ _ (h₀ _) (h₁ _)
  have hs : Q.source = (roundedChart p hp n s (decide (i=1))).source := by
    rw [roundedChart_source]; exact normalizedChart_source ..
  rw [← hs]
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact Q.map_target (ht ▸ z.property)
  · intro hx
    have hqx : Q x ∈ PantsShear.pants := ht ▸ Q.map_source hx
    exact ⟨⟨Q x,hqx⟩,Q.left_inv hx⟩

private theorem physicalC_range (r : Fin 3) :
    range (C p hp n s r) = range (threeCuffs p hp n s r) :=
  (modelCuffPhase p hp n r).surjective.range_comp (threeCuffs p hp n s r)

private def physicalPartition : Pieces ≃ boundaryFaces p hp :=
  partition (fun i (z : planarPants) ↦ (P p hp n s E i).symm z.val) (C p hp n s)
    (indexed_injective _ (by
      intro i x y h
      have ht : (P p hp n s E i).target = PantsShear.pants := normalizedChart_target p hp n s _ _ (h₀ _) (h₁ _)
      have hx : x.val ∈ (P p hp n s E i).target := ht ▸ x.property
      have hy : y.val ∈ (P p hp n s E i).target := ht ▸ y.property
      exact Subtype.ext ((P p hp n s E i).symm.injOn hx hy h))
      (by
        intro i j h
        rw [physicalP_range p hp n s E h₀ h₁,physicalP_range p hp n s E h₀ h₁]
        fin_cases i <;> fin_cases j
        · exact (h rfl).elim
        · exact roundedCharts_disjoint p hp n s
        · exact (roundedCharts_disjoint p hp n s).symm
        · exact (h rfl).elim))
    (indexed_injective _ (fun r ↦ (threeCuffs_embedding p hp n s r).injective.comp (modelCuffPhase p hp n r).injective)
      (by simpa only [physicalC_range] using threeCuffs_disjoint p hp n s))
    (by
      simp only [physicalP_range p hp n s E h₀ h₁,physicalC_range]
      rw [← roundedCharts_complement_threeCuffs]
      ext x
      simp only [mem_iUnion,mem_union]
      constructor
      · rintro ⟨i,hi⟩
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr hi
      · rintro (h|h)
        · exact ⟨0,h⟩
        · exact ⟨1,h⟩)

private theorem partition_inl {X : Type*} (P : Fin 2 → planarPants → X) (C : Fin 3 → Circle → X)
    (hP hC hc) (i : Fin 2) (z : planarPants) :
    partition P C hP hC hc (.inl (i,z)) = P i z := rfl

/-- The bijection specified on the actual two open pants and their three missing central circles. -/
def boundaryModelEquiv : MarkedSurface ≃ boundaryFaces p hp :=
  standardPartition.symm.trans (physicalPartition p hp n s E h₀ h₁)

theorem boundaryModelEquiv_pants (i : Fin 2) (z : planarPants) :
    boundaryModelEquiv p hp n s E h₀ h₁ (pantsInclusion i z) =
      (normalizedChart p hp n s (decide (i=1)) (E (decide (i=1)))).symm z.val := by
  change physicalPartition p hp n s E h₀ h₁ (standardPartition.symm (standardPartition (.inl (i,z)))) = _
  rw [standardPartition.symm_apply_apply]
  unfold physicalPartition
  exact partition_inl _ _ _ _ _ i z

theorem boundaryModelEquiv_cuff (r : Fin 3) (w : Circle) :
    boundaryModelEquiv p hp n s E h₀ h₁ (markedCuff r w) =
      threeCuffs p hp n s r (modelCuffPhase p hp n r w) := by
  change physicalPartition p hp n s E h₀ h₁ (standardPartition.symm (standardPartition (.inr (r,w)))) = _
  rw [standardPartition.symm_apply_apply]
  rfl

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
