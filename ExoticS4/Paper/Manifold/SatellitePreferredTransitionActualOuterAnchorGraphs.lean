import ExoticS4.Paper.Manifold.SatellitePreferredTransitionNarrowCenterGerms
import ExoticS4.Paper.Manifold.SatelliteCylinderLevelAngularDegree
import ExoticS4.Paper.Manifold.SatelliteSmoothAnnulusFromTransverseCollars

/-!
# Exact outer anchor graphs in the common preferred cylinder

The transported cylinder gives exact signed-depth graph collars at the two
rim-corrected outer levels. The construction uses the corrected comparison
germs and the supplied local smooth inverses of the reference comparison and
the angular maps (X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open TauCeti Set Filter Topology TopologicalSpace Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CornerRounding CutPants DrilledTube

variable {p : ℕ} {hp : Odd p}

/-- The compact bar atlas used in the outer anchor comparison
(X, lines 861–867). -/
local instance outerAnchorGraphsBarCharts :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

local instance outerAnchorGraphsBarManifold : IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) :=
  barIsManifold p hp

local instance outerAnchorGraphsBoundaryManifold :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev OuterGraphBoundary := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev OuterGraphComparison := MarkedSurface ≃ₜ OuterGraphBoundary (p := p) (hp := hp)

open private cuffInclusion_local
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialRescaledSelfBandsLocal
open private transverseCenterDepth_smooth
  from ExoticS4.Paper.Manifold.SatelliteSmoothAnnulusFromTransverseCollars

private def shiftOuterAnchor (t R : ℝ) (hR : 0 < R) :
    (Circle × ℝ) ≃ₘ⟮cuffModel, cuffModel⟯ (Circle × ℝ) :=
  (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr
    (show ℝ ≃ₘ[ℝ] ℝ from
      { toFun := fun s ↦ t + (2 * R) * s
        invFun := fun u ↦ (u - t) / (2 * R)
        left_inv := fun s ↦ by
          have h : 2 * R ≠ 0 := by positivity
          field_simp
          ring
        right_inv := fun u ↦ by
          have h : 2 * R ≠ 0 := by positivity
          field_simp
          ring
        contMDiff_toFun := (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
        contMDiff_invFun := ((contDiff_id.sub contDiff_const).div_const _).contMDiff })

private theorem preferredTransitionCuffCoordinates_local
    {L : ℝ} {W : Opens (OuterGraphBoundary (p := p) (hp := hp))}
    (c : (Circle × ℝ) ≃ₘ⟮cuffModel, 𝓡 2⟯ W)
    (Q : OuterGraphComparison (p := p) (hp := hp))
    (E : preferredTransitionCuffBuffer L → Circle × ℝ)
    (hE : IsOpenEmbedding E)
    (hEeq : ∀ q : preferredTransitionCuffBuffer L, (c (E q)).val = Q (cuffInclusion 2 q.val))
    (q : preferredTransitionCuffBuffer L)
    (hQ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ Q (cuffInclusion 2 q.val)) :
    IsLocalDiffeomorphAt cuffModel cuffModel ∞ (preferredTransitionCuffCoordinates E) q.val := by
  let f : Circle × ℝ → OuterGraphBoundary (p := p) (hp := hp) := Subtype.val ∘ c
  have hf : IsLocalDiffeomorphAt cuffModel (𝓡 2) ∞ f (E q) :=
    (c.isLocalDiffeomorph (E q)).comp (hg := isLocalDiffeomorph_subtype_val _)
  have he : f ∘ E = (Q : MarkedSurface → OuterGraphBoundary) ∘
      cuffInclusion 2 ∘ Subtype.val := funext hEeq
  have hcomp : IsLocalDiffeomorphAt cuffModel (𝓡 2) ∞ (f ∘ E) q := he.symm ▸
    (isLocalDiffeomorph_subtype_val q).comp
      (hg := (cuffInclusion_local 2 q.val).comp (hg := hQ))
  have hlocal : IsLocalDiffeomorphAt cuffModel cuffModel ∞ E q :=
    IsLocalDiffeomorphAt.of_comp_left (f := f) hcomp hf hE.continuous.continuousAt
  have hrestrict : preferredTransitionCuffCoordinates E ∘ Subtype.val = E :=
    funext (preferredTransitionCuffCoordinates_val E)
  exact IsLocalDiffeomorphAt.of_comp_right (e := Subtype.val)
    (hrestrict.symm ▸ hlocal) (isLocalDiffeomorph_subtype_val q)

set_option maxRecDepth 4096 in
/-- Given the transported cylinder coordinates for `Q`, the germs of `Q` and
`T'` near the two outer levels, and local smooth invertibility of `T'` and
the angular maps there, each outer level has an exact smooth signed-depth
graph collar in the cylinder. The angular diffeomorphism has degree one, and
the shifted coordinates preserve the comparison germs throughout the collar
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_preferredTransition_actualOuterAnchorGraphsAtCorrectedAnchors
    (T' : OuterGraphComparison (p := p) (hp := hp))
    {R L : ℝ} (hR : 0 < R) (hRL : R < L)
    {W Uo : Opens (OuterGraphBoundary (p := p) (hp := hp))}
    (c : (Circle × ℝ) ≃ₘ⟮cuffModel, 𝓡 2⟯ W)
    (Q : PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp))
    (E : preferredTransitionCuffBuffer L → Circle × ℝ)
    (hE : IsOpenEmbedding E)
    (hEeq : ∀ q : preferredTransitionCuffBuffer L,
      (c (E q)).val = Q.homeomorph (cuffInclusion 2 q.val))
    (hE₀ : ∀ (w : Circle) (h₀ : |(0 : ℝ)| < L), E ⟨(w, 0), h₀⟩ = (w, 0))
    (houter : ∀ q : Circle × ℝ, |q.2| = R → T' (cuffInclusion 2 q) ∈ Uo)
    (hgerm : ∀ y ∈ Uo, BoundaryComparisonGermEq Q.homeomorph T' y)
    (hLocal : ∀ q : Circle × ℝ, |q.2| = R →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T' (cuffInclusion 2 q))
    (hang : ∀ (t : ℝ) (ht : |t| = R),
      IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞
        (fun w : Circle ↦ (E ⟨(w, t), ht.trans_lt hRL⟩).1))
    {a : ℝ} (ha : 0 < a) :
    ∀ t : ℝ, |t| = R →
      ∃ (δ : ℝ) (e : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) (A : Circle → ℝ)
        (C : Circle × ℝ → Circle × ℝ),
        δ ∈ Ioo (0 : ℝ) a ∧ e.toHomeomorph.toContinuousMap.circleDegree = 1 ∧
        A = SignedDepth.transverseCenterDepth C e ∧
        ContMDiff (𝓡 1) 𝓘(ℝ) ∞ A ∧
        (∀ w, C (w, 0) = (e w, A (e w))) ∧
        (∀ q : Circle × ℝ, C q = preferredTransitionCuffCoordinates E (q.1, t + (2 * R) * q.2)) ∧
        (∀ w u, t = -R → C (w, u) = preferredTransitionCuffCoordinates E (w, -R + (2 * R) * u)) ∧
        (∀ w u, t = R → C (w, u - 1) =
          preferredTransitionCuffCoordinates E (w, -R + (2 * R) * u)) ∧
        (∀ q : Circle × ℝ, |q.2| ≤ δ →
          |t + (2 * R) * q.2| < L ∧ IsLocalDiffeomorphAt cuffModel cuffModel ∞ C q ∧
          (c (C q)).val = Q.homeomorph (cuffInclusion 2 (q.1, t + (2 * R) * q.2)) ∧
          (c (C q)).val = T' (cuffInclusion 2 (q.1, t + (2 * R) * q.2)) ∧
          BoundaryComparisonGermEq Q.homeomorph T' (c (C q)).val) ∧
        (∀ q : Circle × ℝ, |q.2| < δ →
          (fun z : Circle × ℝ ↦ Q.homeomorph
            (cuffInclusion 2 (z.1, t + (2 * R) * z.2))) =ᶠ[𝓝 q]
          fun z : Circle × ℝ ↦ T' (cuffInclusion 2 (z.1, t + (2 * R) * z.2))) ∧
        range (fun w : Circle ↦ Q.homeomorph (cuffInclusion 2 (w, t))) =
          range (fun z : Circle ↦ (c (z, A z)).val) := by
  intro t ht
  classical
  let O := preferredTransitionCuffCoordinates E
  let j := shiftOuterAnchor t R hR
  let C := O ∘ j
  let f : Circle × ℝ → OuterGraphBoundary :=
    (Q.homeomorph : MarkedSurface → OuterGraphBoundary) ∘ cuffInclusion 2 ∘ j
  have hf : Continuous f :=
    (Q.homeomorph.continuous.comp (isOpenEmbedding_cuffInclusion 2).continuous).comp j.continuous
  let U := preferredTransitionCuffBuffer L
  let V : Set (Circle × ℝ) := j ⁻¹' (U : Set _) ∩
    f ⁻¹' ((Uo : Set _) ∩ (positiveBoundaryNonsmoothLocus p hp T')ᶜ)
  have hV : IsOpen V := (U.isOpen.preimage j.continuous).inter
    ((Uo.isOpen.inter (isClosed_positiveBoundaryNonsmoothLocus p hp T').isOpen_compl).preimage hf)
  have hj₀ (w : Circle) : j (w, 0) = (w, t) := by
    change (w, t + (2 * R) * 0) = (w, t)
    simp
  have hY₀ (w : Circle) : f (w, 0) = T' (cuffInclusion 2 (w, t)) := by
    let x := cuffInclusion 2 (w, t)
    let y := T' x
    have hy : y ∈ Uo := houter (w, t) ht
    have hpre : Q.homeomorph.symm y = x :=
      (hgerm y hy).1.trans (T'.symm_apply_apply x)
    change Q.homeomorph (cuffInclusion 2 (j (w, 0))) = y
    rw [hj₀]
    exact (Q.homeomorph.symm_apply_eq.mp hpre).symm
  have hV₀ : (univ : Set Circle) ×ˢ ({0} : Set ℝ) ⊆ V := by
    rintro ⟨w, s⟩ ⟨_, hs⟩
    obtain rfl : s = 0 := mem_singleton_iff.mp hs
    refine ⟨?_, ?_⟩
    · change j (w, 0) ∈ U
      rw [hj₀]
      exact ht.trans_lt hRL
    · change f (w, 0) ∈ (Uo : Set _) ∩ (positiveBoundaryNonsmoothLocus p hp T')ᶜ
      rw [hY₀]
      refine ⟨houter (w, t) ht, fun h ↦ h ?_⟩
      simpa only [T'.symm_apply_apply] using hLocal (w, t) ht
  obtain ⟨D, J, _, hJ, hD, hJ₀, hDJ⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hV hV₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ 0 (hJ₀ (by simp))
  let δ := min (ε / 2) (a / 2)
  have hδ : δ ∈ Ioo (0 : ℝ) a :=
    ⟨lt_min (half_pos hε) (half_pos ha), (min_le_right _ _).trans_lt (half_lt_self ha)⟩
  have hstrip (q : Circle × ℝ) (hq : |q.2| ≤ δ) : q ∈ V := by
    refine hDJ ⟨hD (mem_univ _), hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hq.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
  have hcollar (q : Circle × ℝ) (hq : |q.2| ≤ δ) :
      |t + (2 * R) * q.2| < L ∧ IsLocalDiffeomorphAt cuffModel cuffModel ∞ C q ∧
      (c (C q)).val = Q.homeomorph (cuffInclusion 2 (q.1, t + (2 * R) * q.2)) ∧
      (c (C q)).val = T' (cuffInclusion 2 (q.1, t + (2 * R) * q.2)) ∧
      BoundaryComparisonGermEq Q.homeomorph T' (c (C q)).val := by
    have hqV := hstrip q hq
    let v : U := ⟨j q, hqV.1⟩
    let y := f q
    have hy : BoundaryComparisonGermEq Q.homeomorph T' y := hgerm y hqV.2.1
    have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ Q.homeomorph
        (Q.homeomorph.symm y) :=
      hy.isLocalDiffeomorphAt_iff.mpr (not_not.mp hqV.2.2)
    have hx : Q.homeomorph.symm y = cuffInclusion 2 (j q) :=
      Q.homeomorph.symm_apply_apply _
    have hqLocal := preferredTransitionCuffCoordinates_local c Q.homeomorph E hE hEeq v
      (hx ▸ hloc)
    have heq : (c (C q)).val = y :=
      (congrArg (fun z : Circle × ℝ ↦ (c z).val) (preferredTransitionCuffCoordinates_val E v)).trans
        (hEeq v)
    have hT' : T' (cuffInclusion 2 (j q)) = y :=
      (T'.symm_apply_eq.mp (hy.1.symm.trans hx)).symm
    exact ⟨v.property, (j.isLocalDiffeomorph q).comp (hg := hqLocal),
      heq, heq.trans hT'.symm, heq.symm ▸ hy⟩
  have hOU : ContinuousOn O (U : Set (Circle × ℝ)) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun q : U ↦ O q.val)
    have he : (fun q : U ↦ O q.val) = E := funext (preferredTransitionCuffCoordinates_val E)
    rw [he]
    exact hE.continuous
  have hband : Prod.snd ⁻¹' Ioo (-L) L = (U : Set (Circle × ℝ)) :=
    ext fun _ ↦ abs_lt.symm
  have h0L := hR.trans hRL
  have hc₀ (w : Circle) : O (w, 0) = (w, 0) := by
    have h₀ : |(0 : ℝ)| < L := by simpa using h0L
    exact (preferredTransitionCuffCoordinates_val E ⟨(w, 0), h₀⟩).trans (hE₀ w h₀)
  have haEq : (fun w : Circle ↦ (O (w, t)).1) =
      fun w ↦ (E ⟨(w, t), ht.trans_lt hRL⟩).1 :=
    funext fun w ↦ congrArg Prod.fst (preferredTransitionCuffCoordinates_val E
      ⟨(w, t), ht.trans_lt hRL⟩)
  obtain ⟨e, hdeg, he⟩ := SignedDepth.exists_cylinderLevelAngularDiffeomorph
    (convex_Ioo (-L) L) ⟨neg_lt_zero.mpr h0L, h0L⟩ (hband.symm ▸ hOU)
    hc₀ (abs_lt.mp (ht.trans_lt hRL)) (haEq.symm ▸ hang t ht)
  let A := SignedDepth.transverseCenterDepth C e
  have hA : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ A :=
    transverseCenterDepth_smooth e (fun w ↦ (hcollar (w, 0) (by simpa using hδ.1.le)).2.1)
  have hgraph (w : Circle) : C (w, 0) = (e w, A (e w)) := by
    apply Prod.ext
    · change (O (j (w, 0))).1 = e w
      rw [hj₀]
      exact (he w).symm
    · change (C (w, 0)).2 = (C (e.symm (e w), 0)).2
      rw [e.symm_apply_apply]
  have hgermSource (q : Circle × ℝ) (hq : |q.2| < δ) :
      (fun z : Circle × ℝ ↦ Q.homeomorph
        (cuffInclusion 2 (z.1, t + (2 * R) * z.2))) =ᶠ[𝓝 q]
      fun z : Circle × ℝ ↦ T' (cuffInclusion 2 (z.1, t + (2 * R) * z.2)) := by
    have hopen : IsOpen {z : Circle × ℝ | |z.2| < δ} :=
      isOpen_lt continuous_snd.abs continuous_const
    filter_upwards [hopen.mem_nhds hq] with z hz
    obtain ⟨_, _, hQ, hT, _⟩ := hcollar z (show |z.2| < δ from hz).le
    exact hQ.symm.trans hT
  refine ⟨δ, e, A, C, hδ, hdeg, rfl, hA, hgraph, fun _ ↦ rfl, ?_, ?_, hcollar, hgermSource, ?_⟩
  · intro w u ht
    change O (w, t + (2 * R) * u) = O (w, -R + (2 * R) * u)
    rw [ht]
  · intro w u ht
    change O (w, t + (2 * R) * (u - 1)) = O (w, -R + (2 * R) * u)
    rw [ht]
    congr 2
    ring
  · have hgraphImage (w : Circle) : (c (e w, A (e w))).val =
        Q.homeomorph (cuffInclusion 2 (w, t)) := by
      have h := (hcollar (w, 0) (by simpa using hδ.1.le)).2.2.1
      simpa only [hgraph, mul_zero, add_zero] using h
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      exact ⟨e w, hgraphImage w⟩
    · rintro _ ⟨z, rfl⟩
      obtain ⟨w, rfl⟩ := e.surjective z
      exact ⟨w, (hgraphImage w).symm⟩

end ExoticS4.KnotBar.Satellite
