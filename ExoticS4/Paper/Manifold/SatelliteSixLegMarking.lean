import ExoticS4.Paper.Manifold.SatellitePolarCollarMarking

/-!
# All six satellite pants legs on their actual signed cuff collars

The two normalized planar charts agree on their finite leg circles with the middle
strand collars. Their ordinary outer circles meet the two signed unit levels of the
based external polar collar (X l.652–656, 864–883).
-/

open Set Metric Topology
open scoped unitInterval ContDiff Manifold

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open DrilledTube SeparatingSlit CornerRounding PantsShear

variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- The two indexed strand collars and the based polar collar for the exterior cuff. -/
def polarCuffCollar (s : I) (k : Bool → ℝ) (hk : ∀ b, 0 < k b) (e : Fin 3) :
    OpenPartialHomeomorph (Circle × ℝ) (boundaryFaces p hp) :=
  if e=2 then basedPolarCollar p hp n s else markingCollars p hp n s k hk e

@[simp] theorem polarCuffCollar_source (s : I) (k : Bool → ℝ) (hk : ∀ b, 0 < k b) (e : Fin 3) :
    (polarCuffCollar p hp n s k hk e).source = univ := by
  by_cases h : e=2 <;> simp [polarCuffCollar,h]

/-- The three marked central circles for the polar collar system. -/
def polarCuffs (s : I) (e : Fin 3) : C(Circle,boundaryFaces p hp) :=
  if e=2 then (threeCuffs p hp n s 2).comp (centralPolarPhase p hp n).toContinuousMap else threeCuffs p hp n s e

theorem polarCuffCollar_zero (s : I) (k : Bool → ℝ) (hk : ∀ b, 0 < k b) (e : Fin 3) (w : Circle) :
    polarCuffCollar p hp n s k hk e (w,0) = polarCuffs p hp n s e w := by
  by_cases h : e=2
  · subst e
    change basedPolarCollar p hp n s (w,0) = _
    rw [basedPolarCollar_zero]
    exact Subtype.ext (roundedSectorCollar_zero p hp n s _)
  · simpa only [polarCuffCollar,polarCuffs,ite_eq_right h] using markingCollars_zero p hp n s k hk e w

/-- The polar reparametrization retains every original central circle as a subset. -/
theorem polarCuffs_range (s : I) (e : Fin 3) : range (polarCuffs p hp n s e) = range (threeCuffs p hp n s e) := by
  by_cases h : e=2
  · subst e
    rw [polarCuffs,ite_eq_left rfl,ContinuousMap.coe_comp]
    exact (centralPolarPhase p hp n).surjective.range_comp (threeCuffs p hp n s 2)
  · simp [polarCuffs,h]

theorem polarCuffs_embedding (s : I) (e : Fin 3) : IsClosedEmbedding (polarCuffs p hp n s e) := by
  by_cases h : e=2
  · subst e
    rw [polarCuffs,ite_eq_left rfl,ContinuousMap.coe_comp]
    exact (threeCuffs_embedding p hp n s 2).comp (centralPolarPhase p hp n).isClosedEmbedding
  · simpa [polarCuffs,h] using threeCuffs_embedding p hp n s e

theorem polarCuffs_disjoint (s : I) :
    Pairwise fun i j ↦ Disjoint (range (polarCuffs p hp n s i)) (range (polarCuffs p hp n s j)) := by
  simpa only [polarCuffs_range] using threeCuffs_disjoint p hp n s

/-- The two normalized chart sources fill exactly the complement of the polar central circles. -/
theorem normalizedCharts_complement_polarCuffs (s : I) (E : Bool → ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ) :
    (normalizedChart p hp n s false (E false)).source ∪ (normalizedChart p hp n s true (E true)).source =
      (⋃ e, range (polarCuffs p hp n s e))ᶜ := by
  simpa only [normalizedChart_source,roundedChart_source,polarCuffs_range] using
    roundedCharts_complement_threeCuffs p hp n s

theorem polarCuffCollar_disjoint (s : I) (k : Bool → ℝ) (hk : ∀ b, 0 < k b) :
    Pairwise fun i j ↦ Disjoint (polarCuffCollar p hp n s k hk i).target (polarCuffCollar p hp n s k hk j).target := by
  have h (b : Bool) : Disjoint (basedPolarCollar p hp n s).target (selfBand p hp n b) := by
    rw [← selfCollar_target]
    exact basedPolarCollar_disjoint_selfCollar p hp n s b
  intro i j hij
  by_cases hi : i=2 <;> by_cases hj : j=2
  · exact (hij (hi.trans hj.symm)).elim
  · subst i
    rw [polarCuffCollar,ite_eq_left rfl,polarCuffCollar,ite_eq_right hj,markingCollars_target]
    fin_cases j
    · exact (realSelfCollar_target p hp n false _ (hk false)).symm ▸ (h false)
    · exact (realSelfCollar_target p hp n true _ (hk true)).symm ▸ (h true)
    · exact (hj rfl).elim
  · subst j
    rw [polarCuffCollar,ite_eq_right hi,markingCollars_target,polarCuffCollar,ite_eq_left rfl]
    fin_cases i
    · exact (realSelfCollar_target p hp n false _ (hk false)).symm ▸ (h false).symm
    · exact (realSelfCollar_target p hp n true _ (hk true)).symm ▸ (h true).symm
    · exact (hi rfl).elim
  · simpa only [polarCuffCollar,ite_eq_right hi,ite_eq_right hj] using markingCollars_disjoint p hp n s k hk hij

private theorem normalized_outer (s : I) (b : Bool) (e : ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ)
    (hfix : EqOn e (star : ℂ → ℂ) (ball 0 (1/3) ∪ ball 1 (1/3))ᶜ) (t : I) :
    (normalizedChart p hp n s b e).symm (legLoop 2 t) =
      (roundedChart p hp n s b).symm (2*(Circle.expLoop t:ℂ)) := by
  let z : ℂ := 2*(Circle.expLoop t:ℂ)
  have hn : ‖z‖ = 2 := by change ‖(2:ℂ)*(Circle.expLoop t:ℂ)‖=2; rw [norm_mul,Circle.norm_coe,mul_one]; norm_num
  have hfar : z ∈ (ball 0 (1/3) ∪ ball 1 (1/3))ᶜ := by
    rintro (h|h)
    · rw [mem_ball,dist_zero_right,hn] at h
      norm_num at h
    · rw [mem_ball,dist_eq_norm] at h
      have hh := norm_add_le (z-1) (1:ℂ)
      simp only [sub_add_cancel,norm_one,hn] at hh
      linarith
  have he : e z = legLoop 2 t := by
    rw [hfix hfar]
    change star (2*(Circle.expLoop t:ℂ)) = 0+((2:ℝ):ℂ)*(Circle.expLoop.symm t:ℂ)
    rw [StandardMarking.expLoop_reverse,Circle.coe_inv_eq_conj]
    simp
  simp only [normalizedChart,OpenPartialHomeomorph.coe_trans_symm,Function.comp_apply]
  apply congrArg (roundedChart p hp n s b).symm
  change e.symm (legLoop 2 t) = z
  rw [← he,e.symm_apply_apply]

/-- All six indexed leg equations of the genus-two marking hold pointwise on the actual
rounded satellite pants, with a single choice of smooth planar changes and self-collar
speeds at all rounding times. The chosen based central phase of the exterior collar is
`centralPolarPhase`. -/
theorem exists_sixLegEquations :
    ∃ (k : Bool → ℝ) (hk : ∀ b, 0 < k b) (E : Bool → (ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ)),
      (∀ b, E b 0 = 0 ∧ E b 1 = 1 ∧ EqOn (E b) (star : ℂ → ℂ) (ball 0 (1/3) ∪ ball 1 (1/3))ᶜ) ∧
      ∀ (s : I) (i : Fin 2) (r : Fin 3) (t : I),
        (normalizedChart p hp n s (decide (i = 1)) (E (decide (i = 1)))).symm (legLoop r t) =
          polarCuffCollar p hp n s k hk (pantsLegCuff i r)
            ((if pantsLegReversed i r then Circle.expLoop.symm t else Circle.expLoop t),pantsLegHeight i r) := by
  obtain ⟨k,hk,E,hE,hfin⟩ := exists_canonicalSelfLegs p hp n
  refine ⟨k,hk,E,hE,?_⟩
  intro s i r t
  by_cases hr : r=2
  · subst r
    rw [normalized_outer p hp n s _ _ (hE _).2.2]
    fin_cases i
    · exact (basedPolarCollar_unit p hp n s false (Circle.expLoop t)).symm
    · have h := basedPolarCollar_unit p hp n s true (Circle.expLoop.symm t)
      rw [StandardMarking.expLoop_reverse,inv_inv] at h
      change (roundedChart p hp n s true).symm (2*(Circle.expLoop t:ℂ)) =
        basedPolarCollar p hp n s (Circle.expLoop.symm t,1)
      rw [StandardMarking.expLoop_reverse]
      exact h.symm
  · have hc : pantsLegCuff i r ≠ 2 := by rw [pantsLegCuff,ite_eq_right hr]; exact Fin.castSucc_ne_last i
    rw [polarCuffCollar,ite_eq_right hc]
    exact hfin s i r hr t

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
