/- Normal graphs of smooth circle deformations (F l.596–598, 1272–1283). -/
module

public import ExoticS4.Lib.Movie.SphericalNormalGraphs
public import TauCeti.Geometry.Manifold.Orientation.Family
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Normal sections constructed from a smooth deformation

The inverse function theorem near the entire compact parameter circle supplies
reparametrizations. A normal-graph assertion is not an input. This applies to
finite-dimensional smooth perturbations before imposing projection genericity.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothFamilyNormalGraphs

open Set Function TauCeti Manifold
open scoped Manifold ContDiff Topology

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

local notation "I" => 𝓘(ℝ, A)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ, A) (𝓡 1)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "N" => ModelWithCorners.prod (𝓡 1) 𝓘(ℝ, E2)

/-- A smooth circle family equal to the identity at parameter zero has one
smooth inverse on a neighbourhood of the entire zero-parameter circle
(F l.596–598). -/
theorem exists_projectionCoordinates {f : A × Circle → Circle} {O : Set (A × Circle)}
    (hf : ContMDiffOn J (𝓡 1) ∞ f O) (hO : IsOpen O)
    (hzeroO : ∀ z, (0, z) ∈ O) (hzero : ∀ z, f (0, z) = z) :
    ∃ Φ : PartialDiffeomorph J J (A × Circle) (A × Circle) ∞,
      (∀ z, (0, z) ∈ Φ.source) ∧ Φ.source ⊆ O ∧
      (∀ z, (0, z) ∈ Φ.target) ∧
      (∀ x, Φ x = (x.1, f x)) ∧
      (∀ x ∈ Φ.target, (Φ.symm x).1 = x.1) ∧
      ∀ z, Φ.symm (0, z) = (0, z) := by
  have hlocal (z : Circle) : IsLocalDiffeomorphAt J J ∞
      (fun x : A × Circle => (x.1, f x)) (0, z) := by
    apply isLocalDiffeomorphAt_fst_prodMk hf hO (hzeroO z)
      BoundarylessManifold.isInteriorPoint (by simp)
    rw [show (fun x => f ((0, z).1, x)) = id from funext hzero, mfderiv_id]
    exact ContinuousLinearMap.isInvertible_id
  obtain ⟨Φ, hs, hsub, -, -, hΦ⟩ :=
    exists_partialDiffeomorph_near_section_of_isLocalDiffeomorphAt hlocal hO
      (range_subset_iff.mpr hzeroO) isOpen_univ (subset_univ _)
      (continuous_const.prodMk continuous_id) Prod.snd continuous_snd (fun _ => rfl)
      ((show (fun x : A × Circle => (x.1, f x)) ∘ (fun z => (0, z)) =
        (fun z => ((0 : A), z)) from funext fun z => Prod.ext rfl (hzero z)).symm ▸
          isInducing_prodMkRight (0 : A))
  have hcore (z : Circle) : Φ (0, z) = (0, z) :=
    (congrFun hΦ (0, z)).trans (Prod.ext rfl (hzero z))
  refine ⟨Φ, fun z => hs (mem_range_self z), hsub,
    fun z => hcore z ▸ Φ.map_source (hs (mem_range_self z)), congrFun hΦ,
    fun x hx => ?_, fun z => ?_⟩
  · simpa only [PartialDiffeomorph.coe_toPartialEquiv_symm, hΦ] using
      congrArg Prod.fst (Φ.right_inv hx)
  · simpa only [hcore z, PartialDiffeomorph.coe_toPartialEquiv_symm] using
      Φ.left_inv (hs (mem_range_self z))

omit [NormedSpace ℝ A] [CompleteSpace A] in
/-- A compact circle fits uniformly inside an open parameter neighbourhood
(F l.596–598). -/
theorem exists_uniformParameterBall {O : Set (A × Circle)} (hO : IsOpen O)
    (hzero : ∀ z, (0, z) ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a, ‖a‖ ≤ ε → ∀ z, (a, z) ∈ O := by
  obtain ⟨ε, hε, hsub⟩ := exists_uniformNormalDisc (X := Circle) isCompact_univ
    (hO.preimage continuous_swap) (fun z _ => hzero z)
  exact ⟨ε, hε, fun a ha z => hsub (a := (z, a)) ⟨mem_univ z,
    Metric.mem_closedBall.mpr ((dist_zero_right a).trans_le ha)⟩⟩

/-- Restrict parameter-preserving smooth coordinates to an entire circle fibre
(F l.596–598). -/
def fibreDiffeomorph (Φ : PartialDiffeomorph J J (A × Circle) (A × Circle) ∞)
    (hp : ∀ x, (Φ x).1 = x.1) (a : A)
    (hs : ∀ z, (a, z) ∈ Φ.source) (ht : ∀ z, (a, z) ∈ Φ.target) :
    Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle where
  toEquiv :=
    { toFun := fun z => (Φ (a, z)).2
      invFun := fun z => (Φ.symm (a, z)).2
      left_inv := fun z => congrArg Prod.snd
        ((congrArg (fun x => Φ.symm x) (show (a, (Φ (a, z)).2) = Φ (a, z) from
          Prod.ext (hp (a, z)).symm rfl)).trans
          (Φ.left_inv (hs z)))
      right_inv := fun z => by
        have hi : (Φ.symm (a, z)).1 = a :=
          (hp _).symm.trans (congrArg Prod.fst (Φ.right_inv (ht z)))
        exact congrArg Prod.snd ((congrArg (fun x => Φ x)
          (show (a, (Φ.symm (a, z)).2) = Φ.symm (a, z) from Prod.ext hi.symm rfl)).trans
            (Φ.right_inv (ht z))) }
  contMDiff_toFun := contMDiff_snd.comp
    (Φ.contMDiffOn.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) hs)
  contMDiff_invFun := contMDiff_snd.comp
    (Φ.symm.contMDiffOn.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) ht)

omit [CompleteSpace A] in
/-- The circle diffeomorphisms obtained from coordinates fixing the parameter
are positive when they start at the identity. Their inverses therefore retain
the original circle direction (F l.596–598, 1272–1283). -/
theorem fibreDiffeomorph_positive
    (Φ : PartialDiffeomorph J J (A × Circle) (A × Circle) ∞)
    (hp : ∀ x, (Φ x).1 = x.1) {ε : ℝ} (hε : 0 < ε)
    (hs : ∀ a, ‖a‖ < ε → ∀ z, (a, z) ∈ Φ.source)
    (ht : ∀ a, ‖a‖ < ε → ∀ z, (a, z) ∈ Φ.target)
    (hzero : ∀ z, Φ (0, z) = (0, z))
    (a : A) (ha : ‖a‖ < ε) (z : Circle) :
    Manifold.Orientation.IsOrientationPreservingAt circleOrientation circleOrientation
      (fibreDiffeomorph Φ hp a (hs a ha) (ht a ha)) z := by
  let U : TopologicalSpace.Opens A := ⟨Metric.ball 0 ε, Metric.isOpen_ball⟩
  let : PreconnectedSpace U := Subtype.preconnectedSpace (convex_ball (0 : A) ε).isPreconnected
  have hU (u : U) : ‖u.val‖ < ε := by
    simpa only [U, TopologicalSpace.Opens.mem_mk, Metric.mem_ball, dist_zero_right] using u.property
  have hF : ContMDiff (ModelWithCorners.prod I (𝓡 1)) (𝓡 1) ∞
      (fun x : U × Circle => (Φ (x.1.val, x.2)).2) :=
    contMDiff_snd.comp (Φ.contMDiffOn.comp_contMDiff
      ((contMDiff_subtypeVal.comp contMDiff_fst).prodMk contMDiff_snd)
      (fun x => hs x.1.val (hU x.1) x.2))
  exact Manifold.Orientation.isOrientationPreservingAt_of_family_eq_id circleOrientation
    (hF.of_le (by simp)) z
    (fun u => (fibreDiffeomorph Φ hp u.val (hs _ (hU u)) (ht _ (hU u))).isInvertible_mfderiv
      (x := z) (by simp))
    (p₀ := (⟨0, Metric.mem_ball_self hε⟩ : U))
    (funext fun w => congrArg Prod.snd (hzero w))
    (⟨a, by simpa only [U, TopologicalSpace.Opens.mem_mk, Metric.mem_ball, dist_zero_right]
      using ha⟩ : U)

/-- Every sufficiently small member of a jointly smooth deformation of a
zero-section circle has a small smooth normal section. Its tube projection is
an orientation-preserving circle diffeomorphism, constructed here rather than
assumed (F l.596–598, 1272–1283). No regularity of a planar projection is asserted. -/
theorem exists_normalGraphs
    (τ : PartialDiffeomorph N (𝓡 3) (Circle × E2) E3 ∞)
    (hτ : ∀ z, (z, (0 : E2)) ∈ τ.source)
    {q : A × Circle → E3} (hq : ContMDiff J (𝓡 3) ∞ q)
    (hqzero : ∀ z, q (0, z) = τ (z, 0)) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : A, ‖a‖ < ε →
      ∃ e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      ∃ s : C^∞⟮𝓡 1, Circle; 𝓘(ℝ, E2), E2⟯,
        (∀ z, e z = (τ.symm (q (a, z))).1) ∧
        (∀ z, Manifold.Orientation.IsOrientationPreservingAt
          circleOrientation circleOrientation e z) ∧
        (∀ z, ‖s z‖ < r) ∧
        (∀ z, (z, s z) ∈ τ.source) ∧
        ∀ z, τ (z, s z) = q (a, e.symm z) := by
  let V : Set E3 := τ.target ∩ τ.symm ⁻¹' (univ ×ˢ Metric.ball (0 : E2) r)
  have hV : IsOpen V := τ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage
    τ.open_target (isOpen_univ.prod Metric.isOpen_ball)
  have hinv (z : Circle) : τ.symm (q (0, z)) = (z, 0) :=
    (congrArg (fun y => τ.symm y) (hqzero z)).trans (τ.left_inv (hτ z))
  have hzeroV (z : Circle) : q (0, z) ∈ V :=
    ⟨(hqzero z).symm ▸ τ.map_source (hτ z),
      (show τ.symm (q (0, z)) ∈ univ ×ˢ Metric.ball (0 : E2) r from
        (hinv z).symm ▸ ⟨mem_univ z, Metric.mem_ball_self hr⟩)⟩
  have hc : ContMDiffOn J N ∞ (fun x => τ.symm (q x)) (q ⁻¹' V) :=
    τ.symm.contMDiffOn.comp hq.contMDiffOn (fun _ hx => hx.1)
  obtain ⟨Φ, hsource, hsub, htarget, hΦ, -, -⟩ :=
    exists_projectionCoordinates (contMDiff_fst.comp_contMDiffOn hc)
      (hV.preimage hq.continuous) hzeroV
      (fun z => congrArg Prod.fst (hinv z))
  obtain ⟨ε, hε, hεmem⟩ := exists_uniformParameterBall
    (Φ.open_source.inter Φ.open_target) (fun z => ⟨hsource z, htarget z⟩)
  refine ⟨ε, hε, fun a ha => ?_⟩
  have hp (x : A × Circle) : (Φ x).1 = x.1 := by rw [hΦ]
  let e := fibreDiffeomorph Φ hp a
    (fun z => (hεmem a ha.le z).1) (fun z => (hεmem a ha.le z).2)
  have he (z : Circle) : e z = (τ.symm (q (a, z))).1 :=
    congrArg Prod.snd (hΦ (a, z))
  let s : C^∞⟮𝓡 1, Circle; 𝓘(ℝ, E2), E2⟯ :=
    ⟨fun z => (τ.symm (q (a, e.symm z))).2,
      contMDiff_snd.comp (hc.comp_contMDiff
        (contMDiff_const.prodMk e.symm.contMDiff)
        (fun z => hsub (hεmem a ha.le (e.symm z)).1))⟩
  have hcoords (z : Circle) : τ.symm (q (a, e.symm z)) = (z, s z) :=
    Prod.ext ((he (e.symm z)).symm.trans (e.apply_symm_apply z)) rfl
  refine ⟨e, s, he, fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · exact fibreDiffeomorph_positive Φ hp hε
      (fun b hb z => (hεmem b hb.le z).1) (fun b hb z => (hεmem b hb.le z).2)
      (fun w => (hΦ (0, w)).trans (Prod.ext rfl (congrArg Prod.fst (hinv w)))) a ha z
  · exact (dist_zero_right (s z)).symm ▸
      (hsub (hεmem a ha.le (e.symm z)).1).2.2
  · exact hcoords z ▸ τ.map_target (hsub (hεmem a ha.le (e.symm z)).1).1
  · exact (congrArg (fun x => τ x) (hcoords z).symm).trans
      (τ.right_inv (hsub (hεmem a ha.le (e.symm z)).1).1)

/-- Small smooth deformations of the entire original spherical link admit one
compactly supported framed ambient comparison, after positive component
reparametrizations. The sections and their bounds are constructed from the
deformation; the full ordered normal germ agrees on uniform positive discs
(F l.596–598, 1189–1195, 1272–1283). -/
theorem exists_framedSmoothDeformations (L : FramedLink) (p : LinkPole L) :
    ∃ τ : Fin (SphericalLinkCircles.count L) →
      PartialDiffeomorph N (𝓡 3) (Circle × E2) E3 ∞,
    ∃ R : Fin (SphericalLinkCircles.count L) → ℝ,
      (∀ i, 0 < R i ∧ ∀ z, τ i (z, 0) = SphericalLinkCircles.projected L p i z) ∧
      ∀ q : Fin (SphericalLinkCircles.count L) → A × Circle → E3,
        (∀ i, ContMDiff J (𝓡 3) ∞ (q i)) →
        (∀ i z, q i (0, z) = SphericalLinkCircles.projected L p i z) →
        ∃ ε : ℝ, 0 < ε ∧ ∀ a : A, ‖a‖ < ε →
          ∃ e : Fin (SphericalLinkCircles.count L) → Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
          ∃ s : Fin (SphericalLinkCircles.count L) → C^∞⟮𝓡 1, Circle; 𝓘(ℝ, E2), E2⟯,
          ∃ Φ : Diffeotopy (𝓡 3) ∞ E3, ∃ K : Set E3,
            (∀ i z, Manifold.Orientation.IsOrientationPreservingAt
              circleOrientation circleOrientation (e i) z) ∧
            (∀ i z, ‖s i z‖ < R i / 4) ∧
            (∀ i z, τ i (z, s i z) = q i (a, (e i).symm z)) ∧
            IsCompact K ∧ (∀ t y, y ∉ K → Φ (t, y) = y) ∧
            (∀ t y, (∀ i, y ∉ (τ i).target) → Φ (t, y) = y) ∧
            (∀ i t z v, ‖v‖ ≤ R i / 4 → Φ (t, τ i (z, v)) =
              τ i (z, v + (unitInterval.smoothTransition t : ℝ) • s i z)) ∧
            (∀ i t z v, ‖v‖ ≤ R i / 4 →
              SphericalLinkCircles.transportedEquation L p Φ t
                (τ i (z, v + (unitInterval.smoothTransition t : ℝ) • s i z)) = v) ∧
            ∀ i z, Φ (1, SphericalLinkCircles.projected L p i z) =
              q i (a, (e i).symm z) := by
  obtain ⟨τ, R, hτ, -, htranslate⟩ := SphericalLinkCircles.exists_framedNormalTranslations L p
  refine ⟨τ, R, fun i => ⟨(hτ i).1, (hτ i).2.2.1⟩, fun q hq hqzero => ?_⟩
  choose ε hε hgraph using fun i => exists_normalGraphs (τ i)
    (fun z => (hτ i).2.1 ⟨mem_univ z, Metric.mem_closedBall_self (hτ i).1.le⟩)
    (hq i) (fun z => (hqzero i z).trans ((hτ i).2.2.1 z).symm)
    (div_pos (hτ i).1 (by norm_num : (0 : ℝ) < 4))
  have hball : (⋂ i, Metric.ball (0 : A) (ε i)) ∈ 𝓝 (0 : A) :=
    Filter.iInter_mem.mpr (fun i => Metric.ball_mem_nhds _ (hε i))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hball
  refine ⟨δ, hδ, fun a ha => ?_⟩
  have hsmall (i : Fin (SphericalLinkCircles.count L)) : ‖a‖ < ε i :=
    (dist_zero_right a).symm.trans_lt
      (mem_iInter.mp (hδsub (Metric.mem_ball.mpr ((dist_zero_right a).trans_lt ha))) i)
  choose e s he hpositive hnorm hmem hform using fun i => hgraph i a (hsmall i)
  obtain ⟨Φ, K, hK, hout, hfix, hdisc, hnormal⟩ :=
    htranslate s (fun i z => (hnorm i z).le)
  refine ⟨e, s, Φ, K, hpositive, hnorm, hform, hK, hout, hfix, hdisc, hnormal,
    fun i z => ?_⟩
  simpa only [Set.Icc.coe_one, unitInterval.smoothTransition_one, one_smul, zero_add,
    (hτ i).2.2.1 z, hform i z] using
      hdisc i 1 z 0 (by simpa only [norm_zero] using
        (div_pos (hτ i).1 (by norm_num : (0 : ℝ) < 4)).le)

end ExoticS4.Movie.SmoothFamilyNormalGraphs
