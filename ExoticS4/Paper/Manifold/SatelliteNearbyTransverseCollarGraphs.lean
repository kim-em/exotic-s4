import ExoticS4.Paper.Manifold.SatelliteRimRectangleHorizontalStraightening
import ExoticS4.Paper.Manifold.SatelliteSmoothAngularLift
import ExoticS4.Paper.Manifold.SatelliteTransverseCollarGraphs

/-!
# Ordered graphs at nearby transverse collar levels

For a degree-one real lift, positivity of the central angular partial and
Jacobian persists uniformly on a short strip. Inverting the angular
coordinate at fixed depth gives exact periodic graphs. Their derivative in
signed depth at fixed output angle is the Jacobian divided by the positive
angular partial (X, lines 652–656 and 864–883).
-/

open TauCeti Function Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev Plane := ℝ × ℝ
private abbrev Flat := 𝓘(ℝ, Plane)
private abbrev Line := 𝓘(ℝ)
private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev CircleDiff := Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle

open private angleDepth angleDepth_jacobian local_of_jacobian inverse_height_deriv from
  ExoticS4.Paper.Manifold.SatelliteNontriangularRectangleEmbedding
open private lift_add_int cylinderProjection_eq cylinderProjection_translate from
  ExoticS4.Paper.Manifold.SatellitePeriodicSmoothingCylinderDescent

private theorem lift_fderiv_add_int {S : Set ℝ} (hS : IsOpen S) {T : Plane → Plane}
    (hT : ContDiffOn ℝ ∞ T (Prod.snd ⁻¹' S))
    (hdeck : ∀ x t, t ∈ S → T (x + 1, t) = T (x, t) + (1, 0))
    {p : Plane} (hp : p.2 ∈ S) (n : ℤ) :
    fderiv ℝ T (p + ((n : ℝ), 0)) = fderiv ℝ T p := by
  let k : Plane := ((n : ℝ), 0)
  have hopen := hS.preimage (continuous_snd : Continuous (Prod.snd : Plane → ℝ))
  have hk : (p + k).2 ∈ S := by simpa only [k, Prod.snd_add, add_zero] using hp
  have hd := (hT.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp)
  have hdk := (hT.contDiffAt (hopen.mem_nhds hk)).differentiableAt (by simp)
  have hshift := hdk.hasFDerivAt.comp p ((hasFDerivAt_id p).add_const k)
  have he : (fun q ↦ T (q + k)) =ᶠ[𝓝 p] fun q ↦ T q + k := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact lift_add_int hdeck q hq n
  exact (by simpa only [ContinuousLinearMap.comp_id] using
    hshift.unique ((hd.hasFDerivAt.add_const k).congr_of_eventuallyEq he))

/-- Given a smooth unit-equivariant collar lift with positive angular partial
and Jacobian along the central circle, both remain positive on a uniform
open strip about that circle.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_uniform_positive_collarLift_strip {S : Set ℝ} (hS : IsOpen S) (h0 : 0 ∈ S)
    {T : Plane → Plane} (hT : ContDiffOn ℝ ∞ T (Prod.snd ⁻¹' S))
    (hdeck : ∀ x t, t ∈ S → T (x + 1, t) = T (x, t) + (1, 0))
    (hX : ∀ x, 0 < angularPartial T (x, 0))
    (hJ : ∀ x, 0 < jacobian (fderiv ℝ T (x, 0))) :
    ∃ r : ℝ, 0 < r ∧ Ioo (-r) r ⊆ S ∧
      ∀ p : Plane, p.2 ∈ Ioo (-r) r →
        0 < angularPartial T p ∧ 0 < jacobian (fderiv ℝ T p) := by
  let V := {p : Plane | p.2 ∈ S ∧ 0 < angularPartial T p ∧ 0 < jacobian (fderiv ℝ T p)}
  have hopen := hS.preimage (continuous_snd : Continuous (Prod.snd : Plane → ℝ))
  have hV : IsOpen V := by
    refine isOpen_iff_mem_nhds.mpr fun p hp ↦ ?_
    have hpS : ∀ᶠ q : Plane in 𝓝 p, q.2 ∈ S := hopen.mem_nhds hp.1
    have hc := (hT.continuousOn_fderiv_of_isOpen hopen (by simp)).continuousAt hpS
    have hXc := (hc.clm_apply (continuousAt_const (y := ((1, 0) : Plane)))).fst
    have hYc := hc.clm_apply (continuousAt_const (y := ((0, 1) : Plane)))
    have hJc := (hXc.mul hYc.snd).sub
      ((hc.clm_apply (continuousAt_const (y := ((1, 0) : Plane)))).snd.mul hYc.fst)
    have hx : ∀ᶠ q in 𝓝 p, 0 < angularPartial T q :=
      hXc.preimage_mem_nhds (Ioi_mem_nhds hp.2.1)
    have hj : ∀ᶠ q in 𝓝 p, 0 < jacobian (fderiv ℝ T q) :=
      hJc.preimage_mem_nhds (Ioi_mem_nhds hp.2.2)
    exact hpS.and (hx.and hj)
  have hcenter : Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆ V := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    have he : t = 0 := mem_singleton_iff.mp ht
    subst t
    exact ⟨h0, hX x, hJ x⟩
  obtain ⟨U, J, _, hJopen, hU, h0J, hUJ⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hV hcenter
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hJopen 0 (h0J (by simp))
  have hmem {t : ℝ} (ht : t ∈ Ioo (-r) r) : t ∈ J := hball (by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt])
  refine ⟨r, hr, fun t ht ↦ ?_, ?_⟩
  · have hq : (0, t) ∈ U ×ˢ J := ⟨hU (left_mem_Icc.mpr zero_le_one), hmem ht⟩
    exact (hUJ hq).1
  · rintro ⟨x, t⟩ ht
    have hx : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hg : (Int.fract x, t) ∈ V := hUJ ⟨hU hx, hmem ht⟩
    have he : (Int.fract x, t) + ((⌊x⌋ : ℝ), (0 : ℝ)) = (x, t) := by
      ext
      · exact Int.fract_add_floor x
      · exact add_zero t
    have hd := lift_fderiv_add_int hS hT hdeck hg.1 ⌊x⌋
    rw [he] at hd
    exact ⟨by simpa only [angularPartial, hd] using hg.2.1, hd.symm ▸ hg.2.2⟩

private theorem lift_angle_hasDerivAt {T : Plane → Plane} {x t : ℝ}
    (hT : DifferentiableAt ℝ T (x, t)) :
    HasDerivAt (fun y ↦ (T (y, t)).1) (angularPartial T (x, t)) x := by
  have hline : HasDerivAt (fun y ↦ (y, t)) ((1, 0) : Plane) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  have h := hT.hasFDerivAt.comp_hasDerivAt x hline
  exact h.fst

/-- Given a differentiable collar lift whose center curve lies on a
differentiable depth graph, positive angular and transverse derivatives
give a positive central Jacobian.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem collarLift_centerJacobian_pos {T : Plane → Plane} {G : ℝ → ℝ}
    (hT : ∀ x, DifferentiableAt ℝ T (x, 0)) (hG : Differentiable ℝ G)
    (hcenter : ∀ x, (T (x, 0)).2 = G (T (x, 0)).1)
    (hX : ∀ x, 0 < angularPartial T (x, 0))
    (hN : ∀ x, 0 < deriv (fun t ↦ (T (x, t)).2 - G (T (x, t)).1) 0) :
    ∀ x, 0 < jacobian (fderiv ℝ T (x, 0)) := by
  intro x
  let L := fderiv ℝ T (x, 0)
  have hline₀ : HasDerivAt (fun y : ℝ ↦ (y, (0 : ℝ))) ((1, 0) : Plane) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x 0)
  have hF := (hT x).hasFDerivAt.comp_hasDerivAt x hline₀
  have hFx : HasDerivAt (fun y ↦ (T (y, 0)).1) (L (1, 0)).1 x := hF.fst
  have hFy : HasDerivAt (fun y ↦ (T (y, 0)).2) (L (1, 0)).2 x := hF.snd
  have hrel := (hG (T (x, 0)).1).hasDerivAt.comp x hFx
  have htang : (L (1, 0)).2 = deriv G (T (x, 0)).1 * (L (1, 0)).1 :=
    hFy.unique (hrel.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ hcenter y))
  have hline₁ : HasDerivAt (fun t : ℝ ↦ (x, t)) ((0, 1) : Plane) 0 :=
    (hasDerivAt_const 0 x).prodMk (hasDerivAt_id 0)
  have hV := (hT x).hasFDerivAt.comp_hasDerivAt 0 hline₁
  have hVx : HasDerivAt (fun t ↦ (T (x, t)).1) (L (0, 1)).1 0 := hV.fst
  have hVy : HasDerivAt (fun t ↦ (T (x, t)).2) (L (0, 1)).2 0 := hV.snd
  have hrelV : HasDerivAt (fun t ↦ (T (x, t)).2 - G (T (x, t)).1)
      ((L (0, 1)).2 - deriv G (T (x, 0)).1 * (L (0, 1)).1) 0 :=
    hVy.sub ((hG (T (x, 0)).1).hasDerivAt.comp 0 hVx)
  have hpos := hN x
  rw [hrelV.deriv] at hpos
  change 0 < (L (0, 1)).2 - deriv G (T (x, 0)).1 * (L (0, 1)).1 at hpos
  have hk : 0 < (L (1, 0)).1 := hX x
  change 0 < (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1
  rw [htang]
  convert mul_pos hk hpos using 1
  ring

private theorem exists_lift_horizontalInverse {D : Set ℝ} (hD : IsOpen D)
    {T : Plane → Plane} (hT : ContDiffOn ℝ ∞ T (Prod.snd ⁻¹' D))
    (hE : ∀ t ∈ D, ∃ E : ℝ ≃ₘ⟮Line, Line⟯ ℝ, ∀ x, E x = (T (x, t)).1)
    (hX : ∀ p : Plane, p.2 ∈ D → 0 < angularPartial T p) :
    ∃ P : Plane → Plane,
      ContDiffOn ℝ ∞ P (Prod.snd ⁻¹' D) ∧
      MapsTo P (Prod.snd ⁻¹' D) (Prod.snd ⁻¹' D) ∧
      (∀ q : Plane, q.2 ∈ D → angleDepth T (P q) = q) ∧
      ∀ p : Plane, p.2 ∈ D → P (angleDepth T p) = p := by
  classical
  let U : Opens Plane := ⟨Prod.snd ⁻¹' D, hD.preimage continuous_snd⟩
  let f (p : U) := angleDepth T p.val
  have hloc (p : Plane) (hp : p.2 ∈ D) : IsLocalDiffeomorphAt Flat Flat ∞ (angleDepth T) p := by
    have hd := (hT.contDiffAt (U.isOpen.mem_nhds hp)).differentiableAt (by simp)
    exact local_of_jacobian U.isOpen (hT.fst.prodMk contDiff_snd.contDiffOn) hp
      ((angleDepth_jacobian hd).symm ▸ hX p hp)
  have hf : IsLocalDiffeomorph Flat Flat ∞ f := fun p ↦
    (isLocalDiffeomorph_subtype_val («I» := Flat) (n := ∞) p).comp (hg := hloc p.val p.property)
  have hfi : Injective f := by
    rintro ⟨⟨x, t⟩, ht⟩ ⟨⟨z, u⟩, hu⟩ h
    have he : angleDepth T (x, t) = angleDepth T (z, u) := h
    have htu : t = u := congrArg Prod.snd he
    subst u
    obtain ⟨E, hE⟩ := hE t ht
    exact Subtype.ext (Prod.ext (E.injective ((hE x).trans
      ((congrArg Prod.fst he).trans (hE z).symm))) rfl)
  let F (p : U) : U := ⟨f p, p.property⟩
  have hF : IsLocalDiffeomorph Flat Flat ∞ F := fun p ↦
    IsLocalDiffeomorphAt.of_comp_left (f := Subtype.val) (hf p)
      (isLocalDiffeomorph_subtype_val (F p)) ((hf.contMDiff.continuous.subtype_mk _).continuousAt)
  have hsurj : Surjective F := by
    rintro ⟨⟨y, t⟩, ht⟩
    obtain ⟨E, he⟩ := hE t ht
    obtain ⟨x, hx⟩ := E.surjective y
    exact ⟨⟨(x, t), ht⟩, Subtype.ext (Prod.ext ((he x).symm.trans hx) rfl)⟩
  let e := hF.diffeomorphOfBijective ⟨fun _ _ h ↦ hfi (congrArg Subtype.val h), hsurj⟩
  let P (q : Plane) := if h : q ∈ U then (e.symm ⟨q, h⟩).val else q
  have hP (q) (hq : q ∈ U) : P q = (e.symm ⟨q, hq⟩).val := dite_eq_left hq
  have hInv (q : Plane) (hq : q ∈ U) : P q ∈ U := by
    rw [hP q hq]
    exact (e.symm ⟨q, hq⟩).property
  refine ⟨P, ?_, fun _ hq ↦ hInv _ hq, ?_, ?_⟩
  · intro q hq
    let z : U := ⟨q, hq⟩
    have heq : P ∘ (Subtype.val : U → Plane) = fun v : U ↦ (e.symm v).val :=
      funext fun v ↦ hP v.val v.property
    have hcomp : IsLocalDiffeomorphAt Flat Flat ∞ (P ∘ (Subtype.val : U → Plane)) z := by
      rw [heq]
      exact (e.symm.isLocalDiffeomorph z).comp
        (hg := isLocalDiffeomorph_subtype_val (e.symm z))
    exact (hcomp.of_comp_right (isLocalDiffeomorph_subtype_val z)).contMDiffAt.contDiffAt
      |>.contDiffWithinAt
  · intro q hq
    rw [hP q hq]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)
  · intro p hp
    rw [hP (angleDepth T p) hp]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨p, hp⟩)

/-- Given a smooth unit-equivariant collar lift with positive central angular
partial and Jacobian, one short open strip has exact smooth periodic graphs
at each signed level. At fixed output angle the depth derivative is the
Jacobian divided by the angular partial, so the graphs are strictly ordered.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_nearby_transverseCollarLift_graphs {S : Set ℝ} (hS : IsOpen S) (h0 : 0 ∈ S)
    {T : Plane → Plane} (hT : ContDiffOn ℝ ∞ T (Prod.snd ⁻¹' S))
    (hdeck : ∀ x t, t ∈ S → T (x + 1, t) = T (x, t) + (1, 0))
    (hX0 : ∀ x, 0 < angularPartial T (x, 0))
    (hJ0 : ∀ x, 0 < jacobian (fderiv ℝ T (x, 0))) :
    ∃ r : ℝ, 0 < r ∧ Ioo (-r) r ⊆ S ∧ ∃ H : Plane → ℝ,
      ContDiffOn ℝ ∞ H (Prod.snd ⁻¹' Ioo (-r) r) ∧
      (∀ t ∈ Ioo (-r) r, ∃ E : ℝ ≃ₘ⟮Line, Line⟯ ℝ,
        (∀ x, E x = (T (x, t)).1) ∧ (∀ x, E (x + 1) = E x + 1) ∧
        Periodic (fun y ↦ H (y, t)) 1 ∧ (∀ x, H (E x, t) = (T (x, t)).2) ∧
        ∀ y, HasDerivAt (fun u ↦ H (y, u))
          (jacobian (fderiv ℝ T (E.symm y, t)) / angularPartial T (E.symm y, t)) t) ∧
      ∀ y, StrictMonoOn (fun u ↦ H (y, u)) (Ioo (-r) r) := by
  obtain ⟨r, hr, hsub, hpos⟩ := exists_uniform_positive_collarLift_strip hS h0 hT hdeck hX0 hJ0
  let D := Ioo (-r) r
  have hD : IsOpen D := isOpen_Ioo
  have hTD : ContDiffOn ℝ ∞ T (Prod.snd ⁻¹' D) := hT.mono (preimage_mono hsub)
  have hd (p : Plane) (hp : p.2 ∈ D) : DifferentiableAt ℝ T p :=
    (hTD.contDiffAt ((hD.preimage continuous_snd).mem_nhds hp)).differentiableAt (by simp)
  have hE (t : ℝ) (ht : t ∈ D) : ∃ E : ℝ ≃ₘ⟮Line, Line⟯ ℝ, ∀ x, E x = (T (x, t)).1 := by
    have hs : ContDiff ℝ ∞ (fun x ↦ (T (x, t)).1) := by
      exact contDiffOn_univ.mp (hTD.fst.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ _ ↦ ht))
    have hm (x : ℝ) : 0 < deriv (fun z ↦ (T (z, t)).1) x :=
      (lift_angle_hasDerivAt (hd (x, t) ht)).deriv.symm ▸ (hpos (x, t) ht).1
    have hstep (x : ℝ) : (T (x + 1, t)).1 = (T (x, t)).1 + 1 :=
      congrArg Prod.fst (hdeck x t (hsub ht))
    exact ⟨transverseCollarPhaseDiffeomorph hs hm hstep, fun _ ↦ rfl⟩
  obtain ⟨P, hP, hmap, hright, hleft⟩ := exists_lift_horizontalInverse hD hTD hE
    (fun p hp ↦ (hpos p hp).1)
  let H (q : Plane) := (T (P q)).2
  have hH : ContDiffOn ℝ ∞ H (Prod.snd ⁻¹' D) := (hTD.comp hP hmap).snd
  have hder (y t : ℝ) (ht : t ∈ D) : HasDerivAt (fun u ↦ H (y, u))
      (jacobian (fderiv ℝ T (P (y, t))) / angularPartial T (P (y, t))) t := by
    apply inverse_height_deriv
    · exact (hP.contDiffAt ((hD.preimage continuous_snd).mem_nhds ht)).differentiableAt (by simp)
    · exact hd _ (hmap ht)
    · have hnear : ∀ᶠ u in 𝓝 t, u ∈ D := hD.mem_nhds ht
      exact hnear.mono fun u hu ↦ hright (y, u) hu
    · exact (hpos _ (hmap ht)).1
  refine ⟨r, hr, hsub, H, hH, ?_, ?_⟩
  · intro t ht
    obtain ⟨E, hE⟩ := hE t ht
    have hstep (x : ℝ) : E (x + 1) = E x + 1 :=
      (hE (x + 1)).trans ((congrArg Prod.fst (hdeck x t (hsub ht))).trans
        (congrArg (· + 1) (hE x).symm))
    have hInv (x : ℝ) : P (E x, t) = (x, t) := by
      rw [hE]
      exact hleft (x, t) ht
    have hValue (x : ℝ) : H (E x, t) = (T (x, t)).2 := by
      change (T (P (E x, t))).2 = _
      rw [hInv]
    refine ⟨E, hE, hstep, ?_, hValue, fun y ↦ ?_⟩
    · intro y
      obtain ⟨x, rfl⟩ := E.surjective y
      change H (E x + 1, t) = H (E x, t)
      rw [← hstep, hValue, hValue]
      simpa only [Prod.snd_add, add_zero] using congrArg Prod.snd (hdeck x t (hsub ht))
    · have hp := hInv (E.symm y)
      rw [E.apply_symm_apply] at hp
      simpa only [hp] using hder y t ht
  · intro y
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · exact hH.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht ↦ ht)
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hder y t ht).deriv]
      exact div_pos (hpos _ (hmap ht)).2 (hpos _ (hmap ht)).1

private theorem unitAngle_isSurjective : Surjective unitAngle := by
  intro w
  obtain ⟨p, hp⟩ := cylinderProjection_surjective (w, 0)
  exact ⟨p.1, congrArg Prod.fst hp⟩

/-- Given a smooth real angular diffeomorphism with unit deck translation,
construct its degree-one smooth circle diffeomorphism with the exact
forward phase.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_degreeOneCircleDiffeomorph_of_angularLift (E : ℝ ≃ₘ⟮Line, Line⟯ ℝ)
    (hstep : ∀ x, E (x + 1) = E x + 1) :
    ∃ e : CircleDiff, e.toHomeomorph.toContinuousMap.circleDegree = 1 ∧
      ∀ x, e (unitAngle x) = unitAngle (E x) := by
  let L (p : Plane) : Plane := (E p.1, p.2)
  have hL (x t : ℝ) (_ : t ∈ (univ : Set ℝ)) : L (x + 1, t) = L (x, t) + (1, 0) :=
    Prod.ext (hstep x) (add_zero t).symm
  let f (w : Circle) := (cylinderDescent L (w, 0)).1
  have he (x : ℝ) : f (unitAngle x) = unitAngle (E x) :=
    congrArg Prod.fst (cylinderDescent_projection hL (x, 0) (mem_univ _))
  have hf : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ f := by
    intro w
    obtain ⟨x, rfl⟩ := unitAngle_isSurjective w
    have hh : IsLocalDiffeomorphAt Line (𝓡 1) ∞ (f ∘ unitAngle) x := by
      rw [show f ∘ unitAngle = unitAngle ∘ E from funext he]
      exact (E.isLocalDiffeomorph x).comp (hg := unitAngle_local (E x))
    exact hh.of_comp_right (unitAngle_local x)
  have hinj : Injective f := by
    intro w v hwv
    obtain ⟨x, rfl⟩ := unitAngle_isSurjective w
    obtain ⟨z, rfl⟩ := unitAngle_isSurjective v
    rw [he, he] at hwv
    have hproj : cylinderProjection (E x, 0) = cylinderProjection (E z, 0) :=
      Prod.ext hwv rfl
    obtain ⟨n, hn⟩ := cylinderProjection_eq hproj
    have hn' : E x = E z + (n : ℝ) := congrArg Prod.fst hn
    have hEn : E (z + (n : ℝ)) = E z + (n : ℝ) :=
      congrArg Prod.fst (lift_add_int hL (z, 0) (mem_univ _) n)
    rw [E.injective (hn'.trans hEn.symm)]
    exact congrArg Prod.fst (cylinderProjection_translate (z, 0) n)
  have hsurj : Surjective f := by
    intro w
    obtain ⟨y, rfl⟩ := unitAngle_isSurjective w
    obtain ⟨x, rfl⟩ := E.surjective y
    exact ⟨unitAngle x, he x⟩
  let e := hf.diffeomorphOfBijective ⟨hinj, hsurj⟩
  let c : ℝ := 2 * Real.pi
  have hc : c ≠ 0 := by dsimp [c]; positivity
  let F (x : ℝ) : ℝ := c * E (x / c)
  have hF : Continuous F :=
    continuous_const.mul (E.continuous.comp (continuous_id.div_const c))
  have hFe (x : ℝ) : Circle.exp (F x) = e (Circle.exp x) := by
    change unitAngle (E (x / c)) = f (Circle.exp x)
    rw [← he, unitAngle]
    change f (Circle.exp (c * (x / c))) = f (Circle.exp x)
    rw [mul_comm c, div_mul_cancel₀ _ hc]
  have h := Circle.lift_add_two_pi (f := e.toHomeomorph.toContinuousMap) hF hFe 0
  have hFc : F (0 + c) = F 0 + c := by
    have hE := hstep 0
    simp only [zero_add] at hE
    change c * E ((0 + c) / c) = c * E (0 / c) + c
    rw [zero_add, div_self hc, zero_div, hE, mul_add, mul_one]
  have hmul : (e.toHomeomorph.toContinuousMap.circleDegree : ℝ) * c = 1 * c := by
    change F (0 + c) = F 0 + (e.toHomeomorph.toContinuousMap.circleDegree : ℝ) * c at h
    linarith only [h, hFc]
  exact ⟨e, by exact_mod_cast mul_right_cancel₀ hc hmul, he⟩

/-- Given a smooth unit-equivariant collar lift with positive angular derivative
and positive transverse derivative relative to a differentiable central
graph, construct exact smooth depth graphs on one open interval of signed
levels. Each angular map is a degree-one diffeomorphism, and the graphs are
strictly ordered at every output angle.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_nearby_transverseCollarLevel_graphs {S : Set ℝ} (hS : IsOpen S) (h0 : 0 ∈ S)
    {T : Plane → Plane} (hT : ContDiffOn ℝ ∞ T (Prod.snd ⁻¹' S))
    (hdeck : ∀ x t, t ∈ S → T (x + 1, t) = T (x, t) + (1, 0))
    {G : ℝ → ℝ} (hG : Differentiable ℝ G)
    (hcenter : ∀ x, (T (x, 0)).2 = G (T (x, 0)).1)
    (hX : ∀ x, 0 < angularPartial T (x, 0))
    (hN : ∀ x, 0 < deriv (fun t ↦ (T (x, t)).2 - G (T (x, t)).1) 0) :
    ∃ r : ℝ, 0 < r ∧ Ioo (-r) r ⊆ S ∧ ∃ A : Cylinder → ℝ,
      ContMDiffOn CylinderModel Line ∞ A (Prod.snd ⁻¹' Ioo (-r) r) ∧
      (∀ t ∈ Ioo (-r) r, ∃ e : CircleDiff, e.toHomeomorph.toContinuousMap.circleDegree = 1 ∧
        ∀ w, cylinderDescent T (w, t) = (e w, A (e w, t))) ∧
      ∀ w : Circle, StrictMonoOn (fun t ↦ A (w, t)) (Ioo (-r) r) := by
  have hd (x : ℝ) : DifferentiableAt ℝ T (x, 0) :=
    (hT.contDiffAt ((hS.preimage continuous_snd).mem_nhds h0)).differentiableAt (by simp)
  have hJ := collarLift_centerJacobian_pos hd hG hcenter hX hN
  obtain ⟨r, hr, hsub, H, hH, hlevels, hmono⟩ :=
    exists_nearby_transverseCollarLift_graphs hS h0 hT hdeck hX hJ
  let L (p : Plane) : Plane := (p.1, H p)
  have hL (x t : ℝ) (ht : t ∈ Ioo (-r) r) : L (x + 1, t) = L (x, t) + (1, 0) := by
    obtain ⟨_, _, _, hperiod, _, _⟩ := hlevels t ht
    exact Prod.ext rfl ((hperiod x).trans (add_zero _).symm)
  let A (q : Cylinder) := (cylinderDescent L q).2
  have hA (y t : ℝ) (ht : t ∈ Ioo (-r) r) : A (unitAngle y, t) = H (y, t) :=
    congrArg Prod.snd (cylinderDescent_projection hL (y, t) ht)
  have hAc : ContMDiffOn CylinderModel Line ∞ A (Prod.snd ⁻¹' Ioo (-r) r) :=
    contMDiff_snd.comp_contMDiffOn
      (cylinderDescent_smoothOn isOpen_Ioo hL (contDiff_fst.contDiffOn.prodMk hH))
  refine ⟨r, hr, hsub, A, hAc, ?_, ?_⟩
  · intro t ht
    obtain ⟨E, hE, hstep, _, hval, _⟩ := hlevels t ht
    obtain ⟨e, he, hphase⟩ := exists_degreeOneCircleDiffeomorph_of_angularLift E hstep
    refine ⟨e, he, fun w ↦ ?_⟩
    obtain ⟨x, rfl⟩ := unitAngle_isSurjective w
    change cylinderDescent T (cylinderProjection (x, t)) =
      (e (unitAngle x), A (e (unitAngle x), t))
    rw [cylinderDescent_projection hdeck _ (hsub ht), hphase, hA _ _ ht, hval, hE]
    rfl
  · intro w s hs t ht hst
    obtain ⟨y, rfl⟩ := unitAngle_isSurjective w
    change A (unitAngle y, s) < A (unitAngle y, t)
    rw [hA _ _ hs, hA _ _ ht]
    exact hmono y hs ht hst

end ExoticS4.KnotBar.SignedDepth
