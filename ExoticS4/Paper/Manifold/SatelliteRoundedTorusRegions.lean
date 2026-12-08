import ExoticS4.Paper.Manifold.SatelliteThreeCollarTargets

/-!
# The two physical punctured-torus regions of the rounded satellite boundary

The ambient cuff rounding transports both connected strand regions. Each consists
of its normalized open pants and its original self meridian. Together they exhaust
the complement of the marked exterior circle (X l.652–656, 864–883).
-/

open Set Topology TopologicalSpace
open scoped unitInterval ContDiff Manifold

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open DrilledTube SeparatingSlit CornerRounding

variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- The rounded image of the physical strand region on side `i`. -/
def roundedTorusRegion (s : I) (i : Fin 2) : Opens (boundaryFaces p hp) :=
  ⟨(physicalAmbient p hp n s).symm ⁻¹' (strandRegion p hp n (decide (i = 1)) : Set (boundaryFaces p hp)),
    (strandRegion p hp n _).isOpen.preimage (physicalAmbient p hp n s).symm.continuous⟩

/-- Reinstating its own original meridian in the normalized pants recovers the whole side. -/
theorem roundedTorusRegion_eq (s : I) (i : Fin 2) (e : ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ) :
    (roundedTorusRegion p hp n s i : Set (boundaryFaces p hp)) =
      (normalizedChart p hp n s (decide (i=1)) e).source ∪ range (threeCuffs p hp n s i.castSucc) := by
  have hself : threeCuffs p hp n s i.castSucc = strandMeridian p hp n (decide (i=1)) := by
    fin_cases i <;> rfl
  rw [hself,normalizedChart_source]
  ext q
  change _ ↔ ((_ ∧ _) ∨ _)
  constructor
  · intro h
    by_cases hm : q ∈ range (strandMeridian p hp n (decide (i=1)))
    · exact Or.inr hm
    · exact Or.inl ⟨h,hm⟩
  · rintro (⟨h,_⟩|⟨w,rfl⟩)
    · exact h
    · change (physicalAmbient p hp n s).symm (strandMeridian p hp n _ w) ∈ strandRegion p hp n _
      rw [show (physicalAmbient p hp n s).symm (strandMeridian p hp n (decide (i=1)) w) = _ from
        (physicalAmbient p hp n s).symm_apply_eq.mpr (ambient_strandMeridian p hp n s _ w).symm]
      exact strandMeridian_mem_region p hp n _ w

theorem roundedTorusRegion_disjoint (s : I) : Disjoint (roundedTorusRegion p hp n s 0 : Set (boundaryFaces p hp))
    (roundedTorusRegion p hp n s 1 : Set (boundaryFaces p hp)) :=
  (strandRegion_disjoint p hp n).preimage _

theorem roundedTorusRegion_pathConnected (s : I) (i : Fin 2) :
    IsPathConnected (roundedTorusRegion p hp n s i : Set (boundaryFaces p hp)) := by
  change IsPathConnected ((physicalAmbient p hp n s).symm ⁻¹' (strandRegion p hp n _ : Set (boundaryFaces p hp)))
  rw [← Homeomorph.image_eq_preimage_symm]
  exact (physicalAmbient p hp n s).isPathConnected_image.mpr (strandRegion_pathConnected p hp n _)

/-- The exterior marked circle separates precisely the two physical punctured tori,
at every winding and every stage of ambient rounding. -/
theorem roundedTorusRegion_external_complement (s : I) :
    (range (threeCuffs p hp n s 2))ᶜ =
      (roundedTorusRegion p hp n s 0 : Set (boundaryFaces p hp)) ∪ (roundedTorusRegion p hp n s 1 : Set (boundaryFaces p hp)) := by
  ext q
  obtain ⟨x,rfl⟩ := (physicalAmbient p hp n s).surjective q
  have hx : physicalAmbient p hp n s x ∈ range (threeCuffs p hp n s 2) ↔
      (physicalAmbient p hp n s x).val ∈ range (roundedCuff p hp n s) := by
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, congrArg Subtype.val hw⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, Subtype.ext hw⟩
  change _ ∉ _ ↔ (physicalAmbient p hp n s).symm (physicalAmbient p hp n s x) ∈ strandRegion p hp n false ∨
    (physicalAmbient p hp n s).symm (physicalAmbient p hp n s x) ∈ strandRegion p hp n true
  rw [hx,mem_roundedCuff_iff,Homeomorph.symm_apply_apply]
  exact Set.ext_iff.mp (strandRegion_complement p hp n) x

private theorem cuff_subset_closure (s : I) (i : Fin 2) :
    range (threeCuffs p hp n s 2) ⊆ closure (roundedTorusRegion p hp n s i : Set (boundaryFaces p hp)) := by
  rintro _ ⟨w,rfl⟩
  have hw : orientedCuff p hp n w ∈ range (cuff p hp n) := orientedCuff_range p hp n ▸ mem_range_self w
  obtain ⟨u,hu⟩ := hw
  let f (t : ℝ) := physicalAmbient p hp n s (slitCollar p hp n (u,t))
  have hh : Continuous (slitCollar p hp n) := continuousOn_univ.mp (by simpa using (slitCollar p hp n).continuousOn)
  have hf : Continuous f := (physicalAmbient p hp n s).continuous.comp (hh.comp (continuous_const.prodMk continuous_id))
  have hz : f 0 = threeCuffs p hp n s 2 w := congrArg (physicalAmbient p hp n s)
    (Subtype.ext ((slitCollar_zero p hp n u).trans hu))
  rw [← hz]
  fin_cases i
  · have hm : MapsTo f (Iio 0) (roundedTorusRegion p hp n s 0 : Set (boundaryFaces p hp)) := by
      intro t ht
      change (physicalAmbient p hp n s).symm (physicalAmbient p hp n s _) ∈ strandRegion p hp n false
      rw [Homeomorph.symm_apply_apply,slitCollar_zeroRegion]
      exact ht
    exact hm.closure hf (by simp [closure_Iio])
  · have hm : MapsTo f (Ioi 0) (roundedTorusRegion p hp n s 1 : Set (boundaryFaces p hp)) := by
      intro t ht
      change (physicalAmbient p hp n s).symm (physicalAmbient p hp n s _) ∈ strandRegion p hp n true
      rw [Homeomorph.symm_apply_apply,slitCollar_oneRegion]
      exact ht
    exact hm.closure hf (by simp [closure_Ioi])

private theorem frontier_of_two_sides {X : Type*} [TopologicalSpace X] {A B C : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (hd : Disjoint A B) (hc : Cᶜ = A ∪ B) (ha : C ⊆ closure A) :
    frontier A = C := by
  rw [frontier, hA.interior_eq]
  have hclosed : closure A ⊆ Bᶜ := closure_minimal (fun x hx hb ↦ disjoint_left.mp hd hx hb) hB.isClosed_compl
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    by_contra h
    have h' : x ∈ Cᶜ := h
    rw [hc] at h'
    exact h'.elim hn (hclosed hx)
  · intro hx
    refine ⟨ha hx, fun ha ↦ ?_⟩
    have h : x ∈ Cᶜ := hc ▸ Or.inl ha
    exact h hx

/-- Every point of the exterior circle, including the rounded corners, belongs to the
frontier of each strand region. These are all the frontier points on both sides. -/
theorem roundedTorusRegion_frontier (s : I) (i : Fin 2) :
    frontier (roundedTorusRegion p hp n s i : Set (boundaryFaces p hp)) = range (threeCuffs p hp n s 2) := by
  have h := roundedTorusRegion_external_complement p hp n s
  have hd := roundedTorusRegion_disjoint p hp n s
  fin_cases i
  · exact frontier_of_two_sides (roundedTorusRegion p hp n s 0).isOpen (roundedTorusRegion p hp n s 1).isOpen
      hd h (cuff_subset_closure p hp n s 0)
  · exact frontier_of_two_sides (roundedTorusRegion p hp n s 1).isOpen (roundedTorusRegion p hp n s 0).isOpen
      hd.symm (h.trans (union_comm _ _)) (cuff_subset_closure p hp n s 1)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
