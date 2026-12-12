import ExoticS4.Paper.Manifold.SatelliteBoundaryModelEquivalence

/-!
# The actual compact satellite boundary is the standard marked genus-two surface

The planar comparison extends over the two finite circles by the continuous
native wall parametrizations and over the exterior circle by the ordinary polar
annulus. Compactness makes the resulting continuous bijection a homeomorphism
(X l.652–656, 864–883).
-/

open Set Metric Topology Filter
open scoped unitInterval ContDiff Manifold

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open DrilledTube SeparatingSlit CornerRounding StandardMarking

variable (p : ℕ) (hp : Odd p) (n : ℤ)
variable (s : I) (E : Bool → ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ)
variable (h₀ : ∀ b, E b 0=0) (h₁ : ∀ b, E b 1=1)

private abbrev F := boundaryModelEquiv p hp n s E h₀ h₁

private theorem fixes_outer (hf : ∀ b, EqOn (E b) id (ball 0 (1/3) ∪ ball 1 (1/3))ᶜ)
    (b : Bool) {z : ℂ} (hz : 3/2<‖z‖) : (E b).symm z=z := by
  apply (E b).toHomeomorph.symm_apply_eq.mpr
  apply Eq.symm
  apply hf b
  rintro (h|h)
  · rw [mem_ball,dist_zero_right] at h
    linarith
  · rw [mem_ball,dist_eq_norm] at h
    have h' := norm_add_le (z-1) (1:ℂ)
    simp only [sub_add_cancel,norm_one] at h'
    linarith

private theorem outer_norm {i : Fin 2} {x : Circle × ℝ} (hx : x ∈ (cuffToPants i 2).source) :
    3/2 < ‖(cuffToPants i 2 x : planarPants).val‖ := by
  let z := cuffToPants i 2 x
  have h := (cuffToPants i 2).map_source hx
  rw [cuffToPants_target] at h
  have hu : ‖(2*z.val)⁻¹‖ < 1/3 := h.2
  rw [norm_inv,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,← one_div] at hu
  have hz : 0<‖z.val‖ := norm_pos_iff.mpr z.property.1
  exact (div_lt_iff₀ (by positivity)).mp hu |> fun hh ↦ by change 3/2 < ‖z.val‖; linarith

private theorem external_agrees (hf : ∀ b, EqOn (E b) id (ball 0 (1/3) ∪ ball 1 (1/3))ᶜ) (x : Circle × ℝ) :
    F p hp n s E h₀ h₁ (cuffInclusion 2 x) = polarCollar p hp n s x := by
  rcases x with ⟨w,t⟩
  by_cases ht : t=0
  · subst t
    change F p hp n s E h₀ h₁ (markedCuff 2 w) = _
    rw [boundaryModelEquiv_cuff,polarCollar_zero]
    exact Subtype.ext (roundedSectorCollar_zero p hp n s _).symm
  obtain ⟨i,r,z,hj,he,hd⟩ := exists_pants_of_cuff 2 (w,t) ht
  have hr : r=2 := by
    by_contra hn
    rw [pantsLegCuff,ite_eq_right hn] at hj
    exact Fin.castSucc_ne_last i hj.symm
  subst r
  obtain ⟨hs,hz⟩ := (cuffToPants_eq_iff i 2 (w,t) z).mpr hd
  rw [he,boundaryModelEquiv_pants,←hz,polarCollar_standard p hp n s i _ hs]
  simp only [normalizedChart,OpenPartialHomeomorph.coe_trans_symm,Function.comp_apply]
  apply congrArg (roundedChart p hp n s (decide (i=1))).symm
  exact fixes_outer E hf _ (outer_norm hs)

private theorem finite_agrees (i : Fin 2) {R : ℝ} (hR : R ∈ Ioo (0:ℝ) (1/15))
    (hf : ∀ r : Fin 3, r ≠ 2 → ∀ (w : Circle) (v : UnitBandHeight), (w,v.val) ∈ (cuffToPants i r).source →
      (normalizedChart p hp n s (decide (i=1)) (E (decide (i=1)))).symm (cuffToPants i r (w,v.val) : planarPants).val =
        standardSelfBand p hp n (decide (i=1)) hR (w,v)) (w : Circle) (v : UnitBandHeight) :
    F p hp n s E h₀ h₁ (cuffInclusion i.castSucc (w,v.val)) = standardSelfBand p hp n (decide (i=1)) hR (w,v) := by
  by_cases hv : v.val=0
  · obtain rfl : v = ⟨0,by norm_num⟩ := Subtype.ext hv
    change F p hp n s E h₀ h₁ (markedCuff i.castSucc w) = _
    rw [boundaryModelEquiv_cuff,standardSelfBand_zero]
    fin_cases i <;> rfl
  obtain ⟨j,r,z,hj,he,hd⟩ := exists_pants_of_cuff i.castSucc (w,v.val) hv
  have hr : r ≠ 2 := by rintro rfl; exact Fin.castSucc_ne_last i hj
  rw [pantsLegCuff,ite_eq_right hr] at hj
  obtain rfl : i=j := Fin.castSucc_inj.mp hj
  obtain ⟨hs,hz⟩ := (cuffToPants_eq_iff i r (w,v.val) z).mpr hd
  rw [he,boundaryModelEquiv_pants,←hz]
  exact hf r hr w v hs

private theorem on_pants (i : Fin 2) (z : planarPants) :
    ContinuousAt (F p hp n s E h₀ h₁) (pantsInclusion i z) := by
  apply (isOpenEmbedding_pantsInclusion i).continuousAt_iff.mp
  let P := normalizedChart p hp n s (decide (i=1)) (E (decide (i=1)))
  have ht : P.target = PantsShear.pants := normalizedChart_target p hp n s _ _ (h₀ _) (h₁ _)
  have hc : Continuous (fun q : planarPants ↦ P.symm q.val) :=
    P.continuousOn_symm.comp_continuous continuous_subtypeVal (fun q ↦ ht ▸ q.property)
  exact hc.continuousAt.congr (Filter.Eventually.of_forall (fun q ↦ (boundaryModelEquiv_pants p hp n s E h₀ h₁ i q).symm))

private theorem on_self (i : Fin 2) {R : ℝ} (hR : R ∈ Ioo (0:ℝ) (1/15))
    (hband : ∀ (w : Circle) (v : UnitBandHeight), F p hp n s E h₀ h₁ (cuffInclusion i.castSucc (w,v.val)) =
      standardSelfBand p hp n (decide (i=1)) hR (w,v)) (w : Circle) :
    ContinuousAt (F p hp n s E h₀ h₁) (markedCuff i.castSucc w) := by
  apply (isOpenEmbedding_cuffInclusion i.castSucc).continuousAt_iff.mp
  let clip := projIcc (-1:ℝ) 1 (by norm_num)
  let g (q : Circle × ℝ) := standardSelfBand p hp n (decide (i=1)) hR (q.1,clip q.2)
  have hg : Continuous g := (standardSelfBand p hp n _ hR).continuous.comp
    (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
  apply hg.continuousAt.congr
  have hh : ∀ᶠ q : Circle × ℝ in 𝓝 (w,0), q.2 ∈ Ioo (-1:ℝ) 1 :=
    continuous_snd.continuousAt (isOpen_Ioo.mem_nhds (by norm_num))
  filter_upwards [hh] with q hq
  dsimp only [g,clip,Function.comp_apply]
  rw [projIcc_of_mem _ (Ioo_subset_Icc_self hq)]
  exact (hband q.1 _).symm

/-- The compact standard marked genus-two surface is homeomorphic to the actual
satellite boundary. Both complete open pants and all three central parametrizations
have the indicated images under a single comparison. -/
theorem exists_standardBoundaryHomeomorph :
    ∃ (E : Bool → (ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ)), (∀ b, E b 0=0 ∧ E b 1=1) ∧
      ∀ s : I, ∃ H : MarkedSurface ≃ₜ boundaryFaces p hp,
        (∀ (i : Fin 2) (z : planarPants), H (pantsInclusion i z) =
          (normalizedChart p hp n s (decide (i=1)) (E (decide (i=1)))).symm z.val) ∧
        (∀ (r : Fin 3) (w : Circle), H (markedCuff r w) = threeCuffs p hp n s r (modelCuffPhase p hp n r w)) ∧
        ∀ x : Circle × ℝ, H (cuffInclusion 2 x) = polarCollar p hp n s x := by
  choose R hR e h0 h1 hfix hband using exists_standardSelfBands p hp n
  refine ⟨e,fun b ↦ ⟨h0 b,h1 b⟩,?_⟩
  intro u
  let f := F p hp n u e h0 h1
  have hx := external_agrees p hp n u e h0 h1 hfix
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun x ↦ by
    by_cases hz : x ∈ ⋃ i, range (pantsInclusion i)
    · obtain ⟨i,z,rfl⟩ := mem_iUnion.mp hz
      exact on_pants p hp n u e h0 h1 i z
    · rw [pants_complement_cuffs,mem_compl_iff,not_not] at hz
      obtain ⟨r,w,rfl⟩ := mem_iUnion.mp hz
      have hself (i : Fin 2) : ContinuousAt f (markedCuff i.castSucc w) :=
        on_self p hp n u e h0 h1 i (hR _) (finite_agrees p hp n u e h0 h1 i (hR _) (hband _ u i)) w
      fin_cases r
      · exact hself 0
      · exact hself 1
      · apply (isOpenEmbedding_cuffInclusion 2).continuousAt_iff.mp
        have h : Continuous (polarCollar p hp n u) := continuousOn_univ.mp (by simpa using (polarCollar p hp n u).continuousOn)
        exact h.continuousAt.congr (Filter.Eventually.of_forall fun q ↦ (hx q).symm))
  have hh := isHomeomorph_iff_continuous_bijective.mpr ⟨hc,f.bijective⟩
  exact ⟨f.toHomeomorphOfContinuousOpen hc hh.isOpenMap,boundaryModelEquiv_pants p hp n u e h0 h1,
    boundaryModelEquiv_cuff p hp n u e h0 h1,hx⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
