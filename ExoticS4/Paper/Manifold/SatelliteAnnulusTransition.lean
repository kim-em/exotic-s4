import ExoticS4.Paper.Manifold.SatelliteAnnulusEndpoint
import TauCeti.Topology.Category.TopCat.OpenEmbedding

/-!
# Smooth transitions on the joined satellite annulus

On the open strip of X (2.6), l.861–867, the two physical collar maps give signed
product coordinates. Their changes to either compact-bar endpoint chart extend in
both directions to smooth maps in the ordinary transverse plane.
-/

open TauCeti Set Topology CategoryTheory Limits
open scoped unitInterval NNReal Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusEndpoint

/-- Include the boundary chart's closed half-plane in its ambient coordinate plane. -/
def includeModel (q : Model) : Circle × ℝ × ℝ := (q.1,q.2.1,(q.2.2 : ℝ))

/-- The extension of the two physical chart changes to the common ambient coordinate space. -/
def changeCoordinates (upper : Bool) : (Circle × ℝ × ℝ) ≃ₜ (Circle × ℝ × ℝ) :=
  (Homeomorph.refl Circle).prodCongr (plane upper)

variable (p : ℕ) (hp : Odd p) (upper : Bool)

/-- Change from the interior chart to the chosen endpoint chart on their overlap. -/
abbrev changeChart := (interiorChart p hp).symm.trans (chart p hp upper)

/-- The formula for the transition of the actual charts on their exact overlap. -/
theorem transition_apply (q : Circle × ℝ × ℝ) (hq : q ∈ (changeChart p hp upper).source) :
    includeModel (changeChart p hp upper q) = changeCoordinates upper q := by
  have hr : q ∈ interiorRegion := interiorChart_target p hp ▸ hq.1
  obtain ⟨x,hx⟩ := interiorRegion_subset_range hr
  have hi := interiorChart_toBar p hp x (hx.symm ▸ hr)
  have he : (interiorChart p hp).symm q = toBar p hp x := by
    rw [← hx, ← hi.2]
    exact (interiorChart p hp).left_inv hi.1
  have hchart : (interiorChart p hp).symm q ∈ (chart p hp upper).source := hq.2
  rw [he] at hchart
  change includeModel (chart p hp upper ((interiorChart p hp).symm q)) = _
  rw [he, ← hx]
  exact chart_coordinates p hp upper x hchart

/-- The overlap stays in the strictly positive half-plane, including along the
zero-normal line of the interior chart. -/
theorem transition_height_pos (q : Circle × ℝ × ℝ) (hq : q ∈ (changeChart p hp upper).source) :
    0 < ((changeChart p hp upper q).2.2 : ℝ) := by
  have he := congrArg (fun z : Circle × ℝ × ℝ ↦ z.2.2) (transition_apply p hp upper q hq)
  change ((changeChart p hp upper q).2.2 : ℝ) = (plane upper q.2).2 at he
  rw [he]
  exact plane_height_pos_on_open_strip upper q.2 (show q ∈ interiorRegion from interiorChart_target p hp ▸ hq.1).2

/-- On the reverse overlap, the inverse ambient formula gives the actual interior chart. -/
theorem transition_symm_apply (q : Model) (hq : q ∈ (changeChart p hp upper).target) :
    (changeChart p hp upper).symm q = (changeCoordinates upper).symm (includeModel q) := by
  have he := transition_apply p hp upper _ ((changeChart p hp upper).map_target hq)
  rw [(changeChart p hp upper).right_inv hq] at he
  exact ((changeCoordinates upper).symm_apply_eq.mpr he).symm

/-- Model for the common meridian and the two real normal coordinates. -/
abbrev ambientModel := (𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)

/-- The chart change is smooth into the ambient model of the endpoint chart on the
entire physical overlap. In particular crossing the annulus at normal zero is smooth. -/
theorem transition_smooth :
    ContMDiffOn ambientModel ambientModel ∞ (includeModel ∘ changeChart p hp upper)
      (changeChart p hp upper).source := by
  apply ContMDiffOn.congr _ (transition_apply p hp upper)
  apply contMDiffOn_fst.prodMk
  apply ((plane_smooth_on_open_strip upper).1.contMDiffOn).comp contMDiff_snd.contMDiffOn
  intro q hq
  exact (show q ∈ interiorRegion from interiorChart_target p hp ▸ hq.1).2

/-- The inverse chart change extends smoothly across the ambient half-plane on the
image of the reverse overlap. Its restriction is `transition_symm_apply`. -/
theorem transition_symm_smooth :
    ContMDiffOn ambientModel ambientModel ∞ (changeCoordinates upper).symm
      (includeModel '' (changeChart p hp upper).target) := by
  apply contMDiffOn_fst.prodMk
  apply ((plane_smooth_on_open_strip upper).2.contMDiffOn).comp contMDiff_snd.contMDiffOn
  rintro _ ⟨q,hq,rfl⟩
  let z := (changeChart p hp upper).symm q
  have hz : z ∈ (changeChart p hp upper).source := (changeChart p hp upper).map_target hq
  have hi : z ∈ interiorRegion := interiorChart_target p hp ▸ hz.1
  have he := transition_apply p hp upper z hz
  change includeModel (changeChart p hp upper ((changeChart p hp upper).symm q)) = _ at he
  rw [(changeChart p hp upper).right_inv hq] at he
  change (includeModel q).2 ≠ (0,0)
  rw [he]
  intro heq
  exact (ne_of_gt (plane_height_pos_on_open_strip upper z.2 hi.2)) (congrArg Prod.snd heq)

private abbrev barSquare := IsPushout.of_hasPushout (TopCat.ofHom pantsAnnulus)
  (TopCat.ofHom (meridionalAnnulus p hp))

/-- The native pants charts away from the closed outer annulus embed openly in the bar. -/
theorem pantsOffAnnulus_isOpenEmbedding :
    IsOpenEmbedding ((range pantsAnnulus)ᶜ.domRestrict (fromPants p hp)) :=
  TauCeti.TopCat.isOpenEmbedding_domRestrict_compl_range_of_isPushout (barSquare p hp).flip
    (isCompact_range pantsAnnulus.continuous).isClosed

/-- The native charts of the compact satellite exterior away from the glued annulus
also embed openly in the bar. -/
theorem exteriorOffAnnulus_isOpenEmbedding :
    IsOpenEmbedding ((range (meridionalAnnulus p hp))ᶜ.domRestrict (fromExterior p hp)) :=
  TauCeti.TopCat.isOpenEmbedding_domRestrict_compl_range_of_isPushout (barSquare p hp)
    (isCompact_range (meridionalAnnulus p hp).continuous).isClosed

/-- The native open regions together with the three charts at the contact annulus
cover the entire compact satellite bar. -/
theorem native_and_annulus_cover (y : Bar p hp) :
    y ∈ range ((range pantsAnnulus)ᶜ.domRestrict (fromPants p hp)) ∨
    y ∈ range ((range (meridionalAnnulus p hp))ᶜ.domRestrict (fromExterior p hp)) ∨
    y ∈ (interiorChart p hp).source ∨
    y ∈ (chart p hp false).source ∨ y ∈ (chart p hp true).source := by
  by_cases hE : y ∈ range (fromExterior p hp)
  · by_cases hP : y ∈ range (fromPants p hp)
    · obtain ⟨x,hx⟩ := hP
      obtain ⟨z,hz⟩ := hE
      obtain ⟨u,rfl,-⟩ := (bar_identify_iff p hp x z).mp (hx.trans hz.symm)
      rw [← hx]
      right; right
      rcases eq_or_lt_of_le u.2.property.1 with h0 | h0
      · have ht : u.2 = 0 := Subtype.ext h0.symm
        right; left
        simpa [pantsAnnulus, ht, endpointHeight] using (mem_chart_source p hp false u.1)
      · rcases eq_or_lt_of_le u.2.property.2 with h1 | h1
        · have ht : u.2 = 1 := Subtype.ext h1
          right; right
          simpa [pantsAnnulus, ht, endpointHeight] using (mem_chart_source p hp true u.1)
        · exact Or.inl (interiorChart_annulus p hp u.1 u.2 ⟨h0,h1⟩).1
    · right; left
      obtain ⟨x,rfl⟩ := hE
      refine ⟨⟨x,?_⟩,rfl⟩
      rintro ⟨u,rfl⟩
      exact hP ⟨_,(bar_identify_iff p hp _ _).mpr ⟨u,rfl,rfl⟩⟩
  · left
    have hc := TauCeti.TopCat.range_union_range_of_isPushout (barSquare p hp)
    obtain ⟨x,rfl⟩ := (show y ∈ range (fromPants p hp) ∪ range (fromExterior p hp) from hc.symm ▸ mem_univ y).resolve_right hE
    refine ⟨⟨x,?_⟩,rfl⟩
    rintro ⟨u,rfl⟩
    exact hE ⟨_,((bar_identify_iff p hp _ _).mpr ⟨u,rfl,rfl⟩).symm⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusEndpoint
