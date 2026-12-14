import ExoticS4.Paper.Manifold.SatelliteRelativeExteriorBicollarExtension
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Topological annuli on a side of the preferred transition buffer

Exponential polar coordinates identify the region between a horizontal latitude
and the image of an outer level with the annulus between two nested Jordan
curves (X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open Function Metric Set Topology TauCeti
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open private cylPolar norm_cylPolar cylPolarEquiv capEdge capParam
  positiveCap cap_eq_filledHull phaseBoundary capEdge_avoids_zero capEdge_degree
  expPhase expPhase_cylPolar rephaseAnnulus rephaseAnnulus_zero rephaseAnnulus_one
  from ExoticS4.Paper.Manifold.SatelliteRelativeExteriorBicollarExtension

/-- Given an open embedding `J : Circle × ℝ → Circle × ℝ` fixing the depth-zero circle pointwise
and preserving positive depth, positive constants `a` and `d`, and `d < (J (w, a)).2` for all
`w`, the horizontal latitude at depth `d` cobounds a compact topological annulus with the outer
level `w ↦ J (w, a)`. The annulus lies in the image of the positive source collar truncated at
`a`, has depth at least `d`, and realizes both prescribed boundary parametrizations
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_preferredTransition_actualSideAnnulus
    (J : Circle × ℝ → Circle × ℝ) (hJ : IsOpenEmbedding J)
    (h0 : ∀ w, J (w, 0) = (w, 0))
    (hpos : ∀ q, 0 < (J q).2 ↔ 0 < q.2) {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hdout : ∀ w : Circle, d < (J (w, a)).2) :
    ∃ K : Set (Circle × ℝ), IsCompact K ∧ K ⊆ J '' (univ ×ˢ Ioc 0 a) ∧
      (∀ q ∈ K, d ≤ q.2) ∧
      ∃ F : (Circle × I) ≃ₜ K,
        (∀ w, (F (w, 0)).val = J (w, a)) ∧ (∀ w, (F (w, 1)).val = (w, d)) := by
  let C := capEdge J a
  let r := Real.exp d
  have hr : 0 < r := Real.exp_pos _
  have hr₁ : 1 < r := Real.one_lt_exp_iff.mpr hd
  have hC : filledHull C = positiveCap J a := cap_eq_filledHull J hJ h0 hpos ha
  have hz : (0 : ℂ) ∈ filledHull C := hC.symm ▸ Or.inl (mem_closedBall_self zero_le_one)
  have hdis : Disjoint (closedBall (0 : ℂ) r) C := by
    refine disjoint_left.mpr ?_
    rintro _ hw ⟨w, rfl⟩
    rw [mem_closedBall_zero_iff, norm_cylPolar, Real.exp_le_exp] at hw
    exact (hdout w).not_ge hw
  have hsub : sphere (0 : ℂ) r ⊆ filledHull C \ C := by
    intro z hz'
    have hball : z ∈ closedBall (0 : ℂ) r := sphere_subset_closedBall hz'
    exact ⟨(convex_closedBall (0 : ℂ) r).isPreconnected.subset_filledHull hdis
      ⟨0, mem_closedBall_self hr.le, hz⟩ hball, fun hc ↦ disjoint_left.mp hdis hball hc⟩
  let φ := Circle.homeomorphSphere.symm.trans (capParam J hJ a)
  obtain ⟨G, hG0, hG1⟩ := exists_homeomorph_sphere_prod_unitInterval_of_homeomorph
    (isJordanCurve_sphere (0 : ℂ) hr) hsub φ
  let A := filledHull C \ (filledHull (sphere (0 : ℂ) r) \ sphere 0 r)
  have hA : A = filledHull C \ ball 0 r := by
    dsimp [A]
    rw [filledHull_sphere _ hr.le, closedBall_sdiff_sphere]
  have hAdepth (z : A) : r ≤ ‖z.val‖ := by
    have hz' : z.val ∈ filledHull C \ ball 0 r := by
      rw [← hA]
      exact z.property
    exact le_of_not_gt (fun hl ↦ hz'.2 (mem_ball_zero_iff.mpr hl))
  let P (z : A) : {z : ℂ // z ≠ 0} :=
    ⟨z.val, norm_pos_iff.mp (hr.trans_le (hAdepth z))⟩
  have hP : Continuous P := continuous_subtypeVal.subtype_mk _
  let B := (Circle.homeomorphSphere.prodCongr (Homeomorph.refl I)).trans G
  let f (x : Circle × I) := cylPolarEquiv.symm (P (B x))
  have hf : Continuous f := cylPolarEquiv.symm.continuous.comp (hP.comp B.continuous)
  have hfP (x : Circle × I) : cylPolar (f x) = (B x).val :=
    congrArg Subtype.val (cylPolarEquiv.apply_symm_apply (P (B x)))
  have hfI : Injective f := by
    intro x y he
    apply B.injective
    apply Subtype.ext
    rw [← hfP, he, hfP]
  let F : (Circle × I) ≃ₜ range f :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective f hfI) (hf.subtype_mk _)
  have hf0 (w : Circle) : f (w, 0) = J (w, a) := by
    apply cylPolarEquiv.injective
    apply Subtype.ext
    change cylPolar (f (w, 0)) = cylPolar (J (w, a))
    rw [hfP]
    change (G (Circle.homeomorphSphere w, 0)).val = _
    rw [hG0]
    change cylPolar (J (Circle.homeomorphSphere.symm (Circle.homeomorphSphere w), a)) = _
    rw [Homeomorph.symm_apply_apply]
  have hf1 : range (fun w : Circle ↦ cylPolar (f (w, 1))) = sphere (0 : ℂ) r := by
    have he : (fun w : Circle ↦ cylPolar (f (w, 1))) =
        (fun u : sphere (0 : ℂ) 1 ↦ (G (u, 1)).val) ∘ Circle.homeomorphSphere := by
      funext w
      exact hfP (w, 1)
    rw [he, Circle.homeomorphSphere.surjective.range_comp]
    calc
      _ = (fun p ↦ (G p).val) '' (univ ×ˢ {1}) := by
        rw [prod_singleton, ← image_comp, image_univ]
        rfl
      _ = sphere (0 : ℂ) r := hG1
  have hfdepth (x : Circle × I) : d ≤ (f x).2 := by
    apply Real.exp_le_exp.mp
    rw [← norm_cylPolar, hfP]
    exact hAdepth (B x)
  have hf1depth (w : Circle) : (f (w, 1)).2 = d := by
    have hs : cylPolar (f (w, 1)) ∈ sphere (0 : ℂ) r := hf1 ▸ mem_range_self w
    rw [mem_sphere_zero_iff_norm, norm_cylPolar] at hs
    exact Real.exp_injective hs
  let k₁ (w : Circle) := (f (w, 1)).1
  have hk₁ : Continuous k₁ := continuous_fst.comp (hf.comp (continuous_id.prodMk continuous_const))
  have hk₁bij : Bijective k₁ := by
    constructor
    · intro u v huv
      exact congrArg Prod.fst (hfI (Prod.ext huv ((hf1depth u).trans (hf1depth v).symm)))
    · intro w
      have hs : cylPolar (w, d) ∈ sphere (0 : ℂ) r := by
        rw [mem_sphere_zero_iff_norm, norm_cylPolar]
      obtain ⟨v, hv⟩ := hf1.symm ▸ hs
      exact ⟨v, congrArg Prod.fst (cylPolarEquiv.injective (Subtype.ext hv))⟩
  let k : Circle ≃ₜ Circle :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k₁ hk₁bij) hk₁
  let e (w : Circle) := (J (w, a)).1
  let E : C(Circle, Circle) :=
    ⟨e, continuous_fst.comp (hJ.continuous.comp (continuous_id.prodMk continuous_const))⟩
  have hE : E = phaseBoundary (capParam J hJ a) (capEdge_avoids_zero J a) := by
    apply ContinuousMap.ext
    intro w
    change (J (w, a)).1 = expPhase ⟨cylPolar (J (w, a)), _⟩
    rw [expPhase_cylPolar]
  let H : E.Homotopy k.toContinuousMap :=
    { toFun := fun x ↦ (f (x.2, x.1)).1
      continuous_toFun := continuous_fst.comp (hf.comp continuous_swap)
      map_zero_left := fun w ↦ congrArg Prod.fst (hf0 w)
      map_one_left := fun _ ↦ rfl }
  have hk : k.toContinuousMap.circleDegree = 1 :=
    (ContinuousMap.Homotopic.circleDegree_eq ⟨H⟩).symm.trans
      (hE.symm ▸ capEdge_degree J hJ h0 a)
  have hkinv : k.symm.toContinuousMap.circleDegree = 1 :=
    (Circle.mem_ambientIsotopicToIdSubgroup_iff k.symm).mp
      ((ambientIsotopicToIdSubgroup Circle).inv_mem
        ((Circle.mem_ambientIsotopicToIdSubgroup_iff k).mpr hk))
  refine ⟨range f, isCompact_range hf, ?_, ?_, (rephaseAnnulus k.symm hkinv).trans F, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    have hcap : cylPolar (f x) ∈ positiveCap J a := by
      rw [hfP, ← hC]
      exact (B x).property.1
    rcases hcap with hb | ⟨q, hq, he⟩
    · rw [mem_closedBall_zero_iff, norm_cylPolar] at hb
      exact False.elim ((hr₁.trans_le (Real.exp_le_exp.mpr (hfdepth x))).not_ge hb)
    · have hqf : J q = f x := cylPolarEquiv.injective (Subtype.ext he)
      have hqpos : 0 < q.2 := (hpos q).mp (hqf ▸ hd.trans_le (hfdepth x))
      exact ⟨q, ⟨mem_univ _, hqpos, hq.2.2⟩, hqf⟩
  · rintro _ ⟨x, rfl⟩
    exact hfdepth x
  · intro w
    rw [Homeomorph.trans_apply, rephaseAnnulus_zero]
    exact hf0 w
  · intro w
    rw [Homeomorph.trans_apply, rephaseAnnulus_one]
    exact Prod.ext (k.apply_symm_apply w) (hf1depth (k.symm w))

end ExoticS4.KnotBar.Satellite
