import ExoticS4.Paper.Manifold.SatellitePreferredTransitionGerms
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionTransportedCylinder

/-!
# The preferred central collar and the rim-corrected outer levels

After the compact physical rim support is fixed, the comparison in the
transported cylinder agrees with the exact preferred collar on a smaller
closed strip. At both outer levels the combined comparison has the germ of
the rim-corrected reference (X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open TauCeti Set Topology TopologicalSpace Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CornerRounding CutPants DrilledTube

variable {p : ℕ} {hp : Odd p}

/-- The compact bar atlas used in the preferred transition comparison
(Paper X, §2.4, lines 861–867). -/
local instance narrowCenterBarCharts :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- The smooth structure of the compact bar (Paper X, §2.4, lines 861–867). -/
local instance narrowCenterBarManifold : IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) :=
  barIsManifold p hp

/-- The induced smooth structure on the boundary of the compact bar
(Paper X, §2.4, lines 861–867). -/
local instance narrowCenterBoundaryManifold :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev Boundary := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev Comparison := MarkedSurface ≃ₜ Boundary (p := p) (hp := hp)

variable {T T' : Comparison (p := p) (hp := hp)} {R : ℝ}

set_option maxRecDepth 4096 in
/-- Given the coordinates of the rim-corrected preferred comparison in the
chosen cylinder, a compact physical rim support disjoint from the exact
preferred cuff leaves a smaller closed strip fixed. On that strip the
comparison has the exact signed collar formula, and its cylinder coordinates
are smooth local diffeomorphisms, including at the strip endpoints
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem combinedPreferredTransition_exists_exactCenter_of_compact_rimSupport
    (C : PreferredTransitionReferenceCylinder p hp T)
    (c : (Circle × ℝ) ≃ₘ⟮cuffModel, 𝓡 2⟯ C.W)
    (K : ActualPreferredBicollarComparison p hp T R) (hRL : R ≤ C.L)
    (Q : PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp))
    (hQ : Q.homeomorph = K.comparison.homeomorph.trans (T.symm.trans T'))
    {F : Set (physicalExterior p hp)} (hF : IsCompact F)
    (hFc : Disjoint F (range (roundedCuff p hp longitudeWinding 1)))
    (hfix : EqOn T' T (((fun y : Boundary ↦ physicalBar p hp y.val) ∘ T) ⁻¹' F)ᶜ)
    (E : preferredTransitionCuffBuffer C.L → Circle × ℝ) (hE : IsOpenEmbedding E)
    (hEeq : ∀ q : preferredTransitionCuffBuffer C.L,
      (c (E q)).val = Q.homeomorph (cuffInclusion 2 q.val)) :
    ∃ r : ℝ, 0 < r ∧ r < K.radius ∧ r < C.L ∧
      (∀ (w : Circle) (t : ℝ), |t| ≤ r → physicalBar p hp (K.collar (w, t)).val.val ∉ F) ∧
      (∀ (w : Circle) (t : ℝ), |t| ≤ r →
        Q.homeomorph (positiveSatelliteBoundaryMarking.cuffCollar 2 (w, t)) =
          (K.collar (w, -t)).val) ∧
      ∀ q : preferredTransitionCuffBuffer C.L, |q.val.2| ≤ r →
        (c (E q)).val = (K.collar (q.val.1⁻¹, q.val.2)).val ∧
        IsLocalDiffeomorphAt cuffModel cuffModel ∞ E q := by
  let f : Circle × ℝ → physicalExterior p hp := fun q ↦ physicalBar p hp (K.collar q).val.val
  have hf : Continuous f :=
    (physicalBar p hp).continuous.comp
      (continuous_subtypeVal.comp (continuous_subtypeVal.comp K.collar.continuous))
  have hzero (w : Circle) : (K.collar (w, 0)).val ∈ smoothCuffSet p hp longitudeWinding := by
    have he := K.external_collar w 0 (by simpa using K.radius_pos.le)
    rw [positiveSatelliteBoundaryMarking.cuffCollar_zero, neg_zero, K.comparison.external] at he
    rw [← he, ← (preferredSmoothCuff p hp).range_toContinuousMap]
    exact mem_range_self w⁻¹
  have hzeroAvoids : (univ : Set Circle) ×ˢ ({0} : Set ℝ) ⊆ f ⁻¹' Fᶜ := by
    rintro ⟨w, t⟩ ⟨_, ht⟩
    obtain rfl : t = 0 := mem_singleton_iff.mp ht
    exact disjoint_left.mp hFc.symm (hzero w)
  obtain ⟨V, J, _, hJ, hV, h0, hVJ⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton
      (hF.isClosed.isOpen_compl.preimage hf) hzeroAvoids
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ 0 (h0 (mem_singleton 0))
  let η := min δ K.radius
  let r := η / 2
  have hη : 0 < η := lt_min hδ K.radius_pos
  have hrη : r < η := half_lt_self hη
  have hηK : η ≤ K.radius := min_le_right _ _
  have hKL : K.radius < C.L := by linarith [K.radius_pos, K.radius_lt]
  have hmiss (w : Circle) (t : ℝ) (ht : |t| < η) : f (w, t) ∉ F := by
    apply hVJ
    refine ⟨hV (mem_univ w), hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact ht.trans_le (min_le_left _ _)
  have hfixCollar (w : Circle) (t : ℝ) (ht : |t| < η) :
      (T.symm.trans T') (K.collar (w, t)).val = (K.collar (w, t)).val := by
    let y := (K.collar (w, t)).val
    have hy : T.symm y ∈ (((fun z : Boundary ↦ physicalBar p hp z.val) ∘ T) ⁻¹' F)ᶜ := by
      change physicalBar p hp (T (T.symm y)).val ∉ F
      rw [T.apply_symm_apply]
      exact hmiss w t ht
    exact (hfix hy).trans (T.apply_symm_apply y)
  have hpreferred (w : Circle) (t : ℝ) (ht : |t| < η) :
      Q.homeomorph (positiveSatelliteBoundaryMarking.cuffCollar 2 (w, t)) =
        (K.collar (w, -t)).val := by
    rw [hQ, Homeomorph.trans_apply, K.external_collar w t (ht.le.trans hηK)]
    exact hfixCollar w (-t) (by rwa [abs_neg])
  have hcoord (q : preferredTransitionCuffBuffer C.L) (hq : |q.val.2| < η) :
      (c (E q)).val = (K.collar (q.val.1⁻¹, q.val.2)).val := by
    have he := hpreferred q.val.1⁻¹ (-q.val.2) (by rwa [abs_neg])
    rw [GenusTwoMarking.reverseSelfCuffPhases_externalCollar,
      GenusTwoMarking.swapSelfCuffs_cuffCollar_two, inv_inv, neg_neg] at he
    exact (hEeq q).trans he
  refine ⟨r, half_pos hη, hrη.trans_le hηK, (hrη.trans_le hηK).trans hKL,
    fun w t ht ↦ hmiss w t (ht.trans_lt hrη), fun w t ht ↦ hpreferred w t (ht.trans_lt hrη), ?_⟩
  intro q hq
  have hqη := hq.trans_lt hrη
  refine ⟨hcoord q hqη, ?_⟩
  let inv : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle :=
    { toEquiv := Equiv.inv Circle
      contMDiff_toFun := contMDiff_inv (𝓡 1) ∞
      contMDiff_invFun := contMDiff_inv (𝓡 1) ∞ }
  let j := inv.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)
  let g : preferredTransitionCuffBuffer C.L → Boundary := fun z ↦ (K.collar (j z.val)).val
  let d : Circle × ℝ → Boundary := Subtype.val ∘ c
  have hj : IsLocalDiffeomorphAt cuffModel cuffModel ∞ (j ∘ Subtype.val) q :=
    (isLocalDiffeomorph_subtype_val q).comp (hg := j.isLocalDiffeomorph q.val)
  have hg : IsLocalDiffeomorphAt cuffModel (𝓡 2) ∞ g q := hj.comp
    (hg := (K.collar.isLocalDiffeomorph (j q.val)).comp
      (hg := isLocalDiffeomorph_subtype_val _))
  have hd : IsLocalDiffeomorphAt cuffModel (𝓡 2) ∞ d (E q) :=
    (c.isLocalDiffeomorph (E q)).comp (hg := isLocalDiffeomorph_subtype_val _)
  have hU : IsOpen {z : preferredTransitionCuffBuffer C.L | |z.val.2| < η} :=
    isOpen_lt (continuous_snd.comp continuous_subtypeVal).abs continuous_const
  have he : d ∘ E =ᶠ[𝓝 q] g := by
    filter_upwards [hU.mem_nhds hqη] with z hz
    exact hcoord z hz
  exact IsLocalDiffeomorphAt.of_comp_left (f := d)
    (hg.congr_of_eventuallyEq he) hd hE.continuous.continuousAt

/-- Given an actual preferred bicollar comparison `K` relative to `T` of half-width `R`
and a rim-corrected comparison `Q` satisfying
`Q.homeomorph = K.comparison.homeomorph.trans (T.symm.trans T')`, the complement of the
transported compact transition support is an open neighborhood of both rim-corrected outer
levels `|q.2| = R`, and `Q` and `T'` have the same germ over each point there
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem combinedPreferredTransition_exists_correctedOuterGerms
    (K : ActualPreferredBicollarComparison p hp T R)
    (Q : PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp))
    (hQ : Q.homeomorph = K.comparison.homeomorph.trans (T.symm.trans T')) :
    ∃ U : Opens (Boundary (p := p) (hp := hp)),
      (∀ q : Circle × ℝ, |q.2| = R → T' (cuffInclusion 2 q) ∈ U) ∧
      ∀ y ∈ U, BoundaryComparisonGermEq Q.homeomorph T' y := by
  let A := T.symm.trans T'
  let U : Opens (Boundary (p := p) (hp := hp)) :=
    ⟨(A '' K.transitionSupport)ᶜ,
      (K.transitionSupport_properties.1.image A.continuous).isClosed.isOpen_compl⟩
  have hT : T.trans A = T' := by
    apply Homeomorph.ext
    intro x
    change T' (T.symm (T x)) = T' x
    rw [T.symm_apply_apply]
  refine ⟨U, ?_, ?_⟩
  · intro q hq
    change T' (cuffInclusion 2 q) ∉ A '' K.transitionSupport
    rintro ⟨y, hy, he⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := K.transitionSupport_properties.2 hy
    rw [← hT, Homeomorph.trans_apply] at he
    have hvq := (isOpenEmbedding_cuffInclusion 2).injective (T.injective (A.injective he))
    subst v
    exact (ne_of_lt hv) hq
  · intro y hy
    have hy' : A.symm y ∉ K.transitionSupport :=
      fun h ↦ hy ⟨A.symm y, h, A.apply_symm_apply y⟩
    obtain ⟨hpre, hEq⟩ := K.germ_of_not_mem_transitionSupport hy'
    have hgerm : BoundaryComparisonGermEq (K.comparison.homeomorph.trans A) (T.trans A) y := by
      refine ⟨hpre, ?_⟩
      filter_upwards [hEq] with x hx
      exact congrArg A hx
    rw [hT] at hgerm
    rw [hQ]
    exact hgerm

end ExoticS4.KnotBar.Satellite
