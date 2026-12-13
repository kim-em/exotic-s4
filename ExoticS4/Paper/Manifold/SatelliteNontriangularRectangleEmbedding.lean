import ExoticS4.Paper.Manifold.SatelliteNontriangularLiftSmoothing

/-!
# Embedding a rectangle by a positive angle-depth Jacobian

A positive angular partial derivative and fixed angular endpoints let us use
the output angle as a horizontal coordinate. In that coordinate the vertical
derivative is the original Jacobian divided by the angular partial derivative.
This gives a rectangle embedding for signed-depth smoothing
(X, lines 652–656 and 864–883).
-/

open TauCeti Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev Plane := ℝ × ℝ
private abbrev Flat := 𝓘(ℝ, Plane)

open private inj_of_jac from ExoticS4.Paper.Manifold.SatelliteNontriangularLiftSmoothing

private theorem local_of_jacobian {T : Plane → Plane} {S : Set Plane} (hS : IsOpen S)
    (hT : ContDiffOn ℝ ∞ T S) {p : Plane} (hp : p ∈ S)
    (hJ : 0 < jacobian (fderiv ℝ T p)) : IsLocalDiffeomorphAt Flat Flat ∞ T p := by
  refine isLocalDiffeomorphAt_of_injective_mfderiv hT.contMDiffOn hS hp
    BoundarylessManifold.isInteriorPoint (by simp) ?_ rfl
  rw [mfderiv_eq_fderiv]
  exact inj_of_jac hJ

private def angleDepth (T : Plane → Plane) (p : Plane) : Plane := ((T p).1, p.2)

private theorem angleDepth_jacobian {T : Plane → Plane} {p : Plane}
    (hT : DifferentiableAt ℝ T p) :
    jacobian (fderiv ℝ (angleDepth T) p) = ((fderiv ℝ T p) (1, 0)).1 := by
  unfold angleDepth
  rw [(hT.hasFDerivAt.fst.prodMk hasFDerivAt_snd).fderiv]
  change ((fderiv ℝ T p) (1, 0)).1 * 1 - 0 * ((fderiv ℝ T p) (0, 1)).1 = _
  ring

private theorem horizontal_strictMono {T : Plane → Plane} {S : Set Plane} (hS : IsOpen S)
    (hT : ContDiffOn ℝ ∞ T S) {a b t : ℝ} (hbox : ∀ x ∈ Icc a b, (x, t) ∈ S)
    (hX : ∀ x ∈ Icc a b, 0 < ((fderiv ℝ T (x, t)) (1, 0)).1) :
    StrictMonoOn (fun x ↦ (T (x, t)).1) (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b)
  · exact hT.continuousOn.fst.comp (continuous_id.prodMk continuous_const).continuousOn hbox
  intro x hx
  rw [interior_Icc] at hx
  have hx' := Ioo_subset_Icc_self hx
  have hd := (hT.contDiffAt (hS.mem_nhds (hbox x hx'))).differentiableAt (by simp)
  have hl : HasDerivAt (fun u : ℝ ↦ (u, t)) ((1, 0) : Plane) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  have hline : HasDerivAt (fun u ↦ T (u, t)) ((fderiv ℝ T (x, t)) (1, 0)) x :=
    hd.hasFDerivAt.comp_hasDerivAt x hl
  have hh : HasDerivAt (fun u ↦ (T (u, t)).1) ((fderiv ℝ T (x, t)) (1, 0)).1 x := hline.fst
  rw [hh.deriv]
  exact hX x hx'

private theorem inverse_height_deriv {T P : Plane → Plane} {y t : ℝ}
    (hP : DifferentiableAt ℝ P (y, t)) (hT : DifferentiableAt ℝ T (P (y, t)))
    (hInv : ∀ᶠ u in 𝓝 t, angleDepth T (P (y, u)) = (y, u))
    (hX : 0 < ((fderiv ℝ T (P (y, t))) (1, 0)).1) :
    HasDerivAt (fun u ↦ (T (P (y, u))).2)
      (jacobian (fderiv ℝ T (P (y, t))) / ((fderiv ℝ T (P (y, t))) (1, 0)).1) t := by
  let A := fderiv ℝ T (P (y, t))
  let v := (fderiv ℝ P (y, t)) (0, 1)
  have hl : HasDerivAt (fun u : ℝ ↦ (y, u)) ((0, 1) : Plane) t :=
    (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
  have hp : HasDerivAt (fun u ↦ P (y, u)) v t := hP.hasFDerivAt.comp_hasDerivAt t hl
  have hd : HasDerivAt (fun u ↦ T (P (y, u))) (A v) t := hT.hasFDerivAt.comp_hasDerivAt t hp
  have hconst : HasDerivAt (fun _ : ℝ ↦ y) 0 t := hasDerivAt_const t y
  have hfirst : HasDerivAt (fun u ↦ (T (P (y, u))).1) (A v).1 t := hd.fst
  have hsecond : HasDerivAt (fun u ↦ (P (y, u)).2) v.2 t := hp.snd
  have hzero : (A v).1 = 0 := hfirst.unique
    (hconst.congr_of_eventuallyEq (hInv.mono fun u hu ↦ congrArg Prod.fst hu))
  have hone : v.2 = 1 := hsecond.unique
    ((hasDerivAt_id t).congr_of_eventuallyEq (hInv.mono fun u hu ↦ congrArg Prod.snd hu))
  have he : v = v.1 • ((1, 0) : Plane) + ((0, 1) : Plane) := by
    ext <;> simp [hone]
  have hAv := congrArg A he
  rw [map_add, map_smul] at hAv
  have h1 := congrArg Prod.fst hAv
  have h2 := congrArg Prod.snd hAv
  change (A v).1 = v.1 * (A (1, 0)).1 + (A (0, 1)).1 at h1
  change (A v).2 = v.1 * (A (1, 0)).2 + (A (0, 1)).2 at h2
  rw [hzero] at h1
  have hm : (A v).2 = jacobian A / (A (1, 0)).1 := by
    apply (eq_div_iff hX.ne').mpr
    change (A v).2 * (A (1, 0)).1 =
      (A (1, 0)).1 * (A (0, 1)).2 - (A (1, 0)).2 * (A (0, 1)).1
    linear_combination (A (1, 0)).1 * h2 - (A (1, 0)).2 * h1
  exact hm ▸ hd.snd

/-- Given a smooth angle-depth map near a closed rectangle, constant angular
endpoints, positive angular partial derivative and positive Jacobian, the
map embeds the closed rectangle and openly embeds its interior.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem rectangle_embedding_of_pos_jacobian {T : Plane → Plane} {S : Set Plane} (hS : IsOpen S)
    (hT : ContDiffOn ℝ ∞ T S) {a b c d A B : ℝ} (hab : a < b) (hcd : c < d)
    (hR : Icc a b ×ˢ Icc c d ⊆ S)
    (hleft : ∀ t ∈ Icc c d, (T (a, t)).1 = A)
    (hright : ∀ t ∈ Icc c d, (T (b, t)).1 = B)
    (hX : ∀ p ∈ Icc a b ×ˢ Icc c d, 0 < ((fderiv ℝ T p) (1, 0)).1)
    (hJ : ∀ p ∈ Icc a b ×ˢ Icc c d, 0 < jacobian (fderiv ℝ T p)) :
    InjOn T (Icc a b ×ˢ Icc c d) ∧
      IsClosedEmbedding (fun p : (Icc a b ×ˢ Icc c d : Set Plane) ↦ T p.val) ∧
      IsOpenEmbedding
        (fun p : (⟨Ioo a b ×ˢ Ioo c d, isOpen_Ioo.prod isOpen_Ioo⟩ : Opens Plane) ↦ T p.val) := by
  let R : Set Plane := Icc a b ×ˢ Icc c d
  let Q : Set Plane := Icc A B ×ˢ Icc c d
  let H := angleDepth T
  have hs (t : ℝ) (ht : t ∈ Icc c d) : StrictMonoOn (fun x ↦ (T (x, t)).1) (Icc a b) :=
    horizontal_strictMono hS hT (fun x hx ↦ hR ⟨hx, ht⟩) (fun x hx ↦ hX (x, t) ⟨hx, ht⟩)
  have hH : MapsTo H R Q := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    refine ⟨⟨?_, ?_⟩, ht⟩
    · exact (hleft t ht) ▸ (hs t ht).monotoneOn (left_mem_Icc.mpr hab.le) hx hx.1
    · exact (hright t ht) ▸ (hs t ht).monotoneOn hx (right_mem_Icc.mpr hab.le) hx.2
  have hHi : InjOn H R := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩ ⟨x', t'⟩ ⟨hx', ht'⟩ he
    have h : t = t' := congrArg Prod.snd he
    subst t'
    have he' := congrArg Prod.fst he
    change (T (x, t)).1 = (T (x', t)).1 at he'
    exact Prod.ext ((hs t ht).injOn hx hx' he') rfl
  have hHs : SurjOn H R Q := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    have hc : ContinuousOn (fun x ↦ (T (x, t)).1) (Icc a b) :=
      hT.continuousOn.fst.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx ↦ hR ⟨hx, ht⟩)
    have hy' : y ∈ Icc (T (a, t)).1 (T (b, t)).1 := by rwa [hleft t ht, hright t ht]
    obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hab.le hc hy'
    exact ⟨(x, t), ⟨hx, ht⟩, Prod.ext hxy rfl⟩
  let toQ (p : R) : Q := ⟨H p, hH p.property⟩
  have htoQ : Continuous toQ :=
    (continuousOn_iff_continuous_domRestrict.mp
      ((hT.continuousOn.fst.prodMk continuous_snd.continuousOn).mono hR)).subtype_mk _
  have hbQ : Function.Bijective toQ := by
    refine ⟨fun p q h ↦ Subtype.ext (hHi p.property q.property (congrArg Subtype.val h)), ?_⟩
    intro q
    obtain ⟨p, hp, he⟩ := hHs q.property
    exact ⟨⟨p, hp⟩, Subtype.ext he⟩
  have : CompactSpace R := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let E := (Equiv.ofBijective toQ hbQ).toHomeomorphOfContinuousClosed htoQ htoQ.isClosedMap
  have hE (q : Q) : H (E.symm q).val = q.val := congrArg Subtype.val (E.apply_symm_apply q)
  have hvmono (y : ℝ) (hy : y ∈ Icc A B) :
      ∃ V : ℝ → Plane, (∀ t (ht : t ∈ Icc c d), V t = (E.symm ⟨(y, t), hy, ht⟩).val) ∧
        StrictMonoOn (fun t ↦ (T (V t)).2) (Icc c d) := by
    let clip (t : ℝ) := max c (min d t)
    have hclip (t : ℝ) : clip t ∈ Icc c d := ⟨le_max_left .., max_le hcd.le (min_le_left ..)⟩
    have hclipid (t : ℝ) (ht : t ∈ Icc c d) : clip t = t := by
      dsimp [clip]
      rw [min_eq_right ht.2, max_eq_right ht.1]
    let line (t : ℝ) : Q := ⟨(y, clip t), hy, hclip t⟩
    let V (t : ℝ) := (E.symm (line t)).val
    have hV (t : ℝ) (ht : t ∈ Icc c d) : V t = (E.symm ⟨(y, t), hy, ht⟩).val := by
      have he : line t = (⟨(y, t), hy, ht⟩ : Q) := Subtype.ext (Prod.ext rfl (hclipid t ht))
      exact congrArg (fun q : Q ↦ (E.symm q).val) he
    have hVc : Continuous V :=
      continuous_subtypeVal.comp (E.symm.continuous.comp
        ((continuous_const.prodMk
          (continuous_const.max (continuous_const.min continuous_id))).subtype_mk _))
    have hVR (t : ℝ) : V t ∈ R := (E.symm (line t)).property
    have hHV (t : ℝ) (ht : t ∈ Icc c d) : H (V t) = (y, t) :=
      (congrArg H (hV t ht)).trans (hE ⟨(y, t), hy, ht⟩)
    refine ⟨V, hV, ?_⟩
    apply strictMonoOn_of_deriv_pos (convex_Icc c d)
    · exact hT.continuousOn.snd.comp hVc.continuousOn (fun t _ ↦ hR (hVR t))
    intro t ht
    rw [interior_Icc] at ht
    have hp := hR (hVR t)
    have hd := (hT.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
    have hHloc := local_of_jacobian hS
      (hT.fst.prodMk contDiff_snd.contDiffOn) hp ((angleDepth_jacobian hd).symm ▸ hX _ (hVR t))
    let P := hHloc.localInverse
    have hp' : H (V t) = (y, t) := hHV t (Ioo_subset_Icc_self ht)
    have hPs : IsLocalDiffeomorphAt Flat Flat ∞ P (y, t) :=
      hp' ▸ hHloc.localInverse_isLocalDiffeomorphAt
    have hPv : ∀ᶠ u in 𝓝 t, P (y, u) = V u := by
      have hh := hVc.continuousAt.eventually hHloc.localInverse_eventuallyEq_left
      filter_upwards [hh, isOpen_Ioo.mem_nhds ht] with u hu hu'
      change P (H (V u)) = V u at hu
      rwa [hHV u (Ioo_subset_Icc_self hu')] at hu
    have htP : P (y, t) = V t := hPv.self_of_nhds
    have hi : ∀ᶠ u in 𝓝 t, angleDepth T (P (y, u)) = (y, u) := by
      filter_upwards [hPv, isOpen_Ioo.mem_nhds ht] with u hu hu'
      rw [hu]
      exact hHV u (Ioo_subset_Icc_self hu')
    have hder := inverse_height_deriv (hPs.contMDiffAt.contDiffAt.differentiableAt (by simp))
      (htP.symm ▸ hd) hi (htP.symm ▸ hX _ (hVR t))
    have hnew := hder.congr_of_eventuallyEq (hPv.mono fun u hu ↦ congrArg (fun z ↦ (T z).2) hu.symm)
    rw [hnew.deriv, htP]
    exact div_pos (hJ _ (hVR t)) (hX _ (hVR t))
  have hTi : InjOn T R := by
    intro p hp q hq he
    let y := (T p).1
    have hy : y ∈ Icc A B := (hH hp).1
    obtain ⟨V, hV, hv⟩ := hvmono y hy
    have hg (z : Plane) (hz : z ∈ R) (hyz : (T z).1 = y) : V z.2 = z := by
      have hs : (⟨(y, z.2), hy, hz.2⟩ : Q) = E ⟨z, hz⟩ := Subtype.ext (Prod.ext hyz.symm rfl)
      rw [hV z.2 hz.2, hs]
      exact congrArg Subtype.val (E.symm_apply_apply ⟨z, hz⟩)
    have hvp : V p.2 = p := hg p hp rfl
    have hvq : V q.2 = q := hg q hq (congrArg Prod.fst he).symm
    have hdepth := hv.injOn hp.2 hq.2 (show (T (V p.2)).2 = (T (V q.2)).2 by
      rw [hvp, hvq, he])
    have he' := congrArg Prod.fst he
    change (H p).1 = (H q).1 at he'
    exact hHi hp hq (Prod.ext he' hdepth)
  refine ⟨hTi, ?_, ?_⟩
  · exact (continuousOn_iff_continuous_domRestrict.mp (hT.continuousOn.mono hR)).isClosedEmbedding
      (fun p q he ↦ Subtype.ext (hTi p.property q.property he))
  · let U : Opens Plane := ⟨Ioo a b ×ˢ Ioo c d, isOpen_Ioo.prod isOpen_Ioo⟩
    have hUR : (U : Set Plane) ⊆ R := fun _ hz ↦
      ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    have hl : IsLocalDiffeomorph Flat Flat ∞ (fun z : U ↦ T z.val) := by
      intro z
      exact (isLocalDiffeomorph_subtype_val («I» := Flat) (n := ∞) z).comp
        (hg := local_of_jacobian hS hT (hR (hUR z.property)) (hJ _ (hUR z.property)))
    exact IsOpenEmbedding.of_continuous_injective_isOpenMap hl.contMDiff.continuous
      (fun p q he ↦ Subtype.ext (hTi (hUR p.property) (hUR q.property) he)) hl.isOpenMap

end ExoticS4.KnotBar.SignedDepth
