import ExoticS4.Paper.Manifold.CableSeamZeroOverlap

/-!
# The B inner edge at slot 0–6

Along the intersection of seam zero and the B end, the distance of the
normalized B orbit to its deleted point is bounded by the base modulus.
This excludes the inner cylinder edge from the closure, uniformly in the
normal and angular parameters of seam zero (X l.500–519, 619–623).
-/

open Set Topology

namespace ExoticS4.KnotBar

noncomputable section

open BarPantsCollar CableBar

/-- On the overlapping collars the normalized B orbit approaches its deleted value uniformly
in both the pants-circle and normal coordinates of seam zero. -/
theorem seamZero_taperedLeft_orbit_bound (p : Domain) (u : Section × Band)
    (hu : taperedEndCollars.left u = seamZeroBarCollar p) :
    ‖sectionOrbit (sectionEndExchange.symm u.1).val - 1‖ ≤ u.2.val / 6 - 1 / 12 := by
  let q := seamSixProduct.symm (reparametrizeB u)
  let x := seamZeroBarCollar p
  let w := (p.2.1 : ℂ) ^ 2
  have hcx : seamSixChart x = q.val := by
    change seamSixChart (seamZeroBarCollar p) = _
    rw [← hu]
    exact seamSixChart.right_inv (seamSixChart_target_eq.symm ▸ q.property)
  have hw : q.val.2 = w := by
    rw [show w = filledBase (seamZeroBarCollar p) from (seamZeroBarCollar_filledBase p).symm, ← hu]
    change _ = filledBase (bundleInclusion (seamSixBundleChart.symm q.val))
    rw [filledBase_bundle, seamSixBundleChart_symm_proj q.property]
  have hband : w ∈ baseEndAnnulus 0 := hw ▸ q.property.1
  have hz : ‖(p.2.1 : ℂ)‖ < 1 / 2 := by
    have hh := hband.2
    change ‖(p.2.1 : ℂ) ^ 2 - 0‖ < 1 / 4 at hh
    rw [sub_zero, norm_pow] at hh
    nlinarith [sq_nonneg (‖(p.2.1 : ℂ)‖ - 1 / 2)]
  have hn : w ≠ 1 := by
    intro he
    have hh := baseEndAnnulus_zero_re hband
    norm_num [he] at hh
  obtain ⟨f, hf, hb, hbound, hp⟩ := seamZeroBarCollar_inner_sheet_orbit p hn
  have her : seamSixOrbit q.val = f ^ 2 := by
    have readOrbit (r : ℂ) (hr : r ^ 2 = w) (hc : q.val = (f * r, w)) :
        seamSixOrbit q.val = f ^ 2 := by
      rw [hc, seamSixOrbit, mul_pow, hr, mul_div_cancel_right₀ _ (pow_ne_zero _ p.2.1.property.1)]
    rcases hp with ⟨ha, he⟩ | ⟨ha, he⟩
    · let v : blockA := ⟨(f,w), hf, ha⟩
      apply readOrbit _ (halfTurnRoot_sq w)
      rw [← hcx]
      change seamSixBundleChart (bundleOpenInclusion.symm (seamZeroBarCollar p)) = _
      rw [he, ptA_of_mem ⟨hf,ha⟩, show bundleOpenInclusion.symm (bundleInclusion (OpenGlue.inl bundleGlue v)) =
        OpenGlue.inl bundleGlue v from bundleOpenInclusion.left_inv (mem_univ _)]
      exact OpenGlue.partialHomeomorph_inl _ _ _ _ ((seamSixBlockAChart_source v).mpr ⟨hb,hband⟩)
    · let v : blockB := ⟨(f,w), hf, ha⟩
      apply readOrbit _ (halfTurnRootB_sq w)
      rw [← hcx]
      change seamSixBundleChart (bundleOpenInclusion.symm (seamZeroBarCollar p)) = _
      rw [he, ptB_of_mem ⟨hf,ha⟩, show bundleOpenInclusion.symm (bundleInclusion (OpenGlue.inr bundleGlue v)) =
        OpenGlue.inr bundleGlue v from bundleOpenInclusion.left_inv (mem_univ _)]
      exact OpenGlue.partialHomeomorph_inr _ _ _ _ ((seamSixBlockBChart_source v).mpr ⟨hb,hband⟩)
  have h := seamSixProduct_orbit q
  rw [her, seamSixProduct.apply_symm_apply] at h
  have hr := congrArg (fun v : LeftSection × LeftBand ↦ v.2.val)
    (seamSixProduct.apply_symm_apply (reparametrizeB u))
  change ‖q.val.2‖ = (reparametrizeB u).2.val at hr
  rw [hw, matchedEndCollars_left_radius] at hr
  change ‖sectionOrbit (reparametrizeB u).1.val - 1‖ ≤ _
  rw [h, ← hr]
  simpa only [w, norm_pow] using hbound hz

/-- No limit in the actual cable cylinder of seam-zero points entering at B can lie on
the inner B edge. The hidden angular coordinate and normal height may vary arbitrarily. -/
theorem seamZero_taperedLeft_closure_height {x : Cylinder}
    (hx : x ∈ closure (leftEnd '' {u : Section × Band | taperedEndCollars.left u ∈ range seamZeroBarCollar})) :
    (x.2 : ℝ) < -(1 / 2) := by
  let F : Cylinder → ℝ := fun v ↦ ‖sectionOrbit (sectionEndExchange.symm v.1).val - 1‖
  let G : Cylinder → ℝ := fun v ↦ -(v.2 : ℝ) / 6 - 1 / 12
  have hF : Continuous F := ((continuous_sectionOrbit.comp
    (continuous_subtypeVal.comp (sectionEndExchange.symm.continuous.comp continuous_fst))).sub continuous_const).norm
  have hG : Continuous G := ((continuous_subtypeVal.comp continuous_snd).neg.div_const 6).sub continuous_const
  have hb : F x ≤ G x := (isClosed_le hF hG).closure_subset ((closure_mono ?_) hx)
  · have hpos : 0 < F x := norm_pos_iff.mpr (sub_ne_zero.mpr (sectionEndExchange.symm x.1).property.2)
    change _ ≤ -(x.2 : ℝ) / 6 - 1 / 12 at hb
    linarith
  · rintro _ ⟨u, ⟨p,hp⟩, rfl⟩
    change ‖sectionOrbit (sectionEndExchange.symm u.1).val - 1‖ ≤ -(-(u.2 : ℝ)) / 6 - 1 / 12
    rw [neg_neg]
    exact seamZero_taperedLeft_orbit_bound p u hp.symm

end

end ExoticS4.KnotBar
