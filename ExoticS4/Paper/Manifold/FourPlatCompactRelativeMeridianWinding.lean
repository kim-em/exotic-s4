import ExoticS4.Paper.Manifold.FourPlatCrossingNormalDerivative
import ExoticS4.Paper.Manifold.FourPlatNormalDeterminants
import ExoticS4.Paper.Manifold.FourPlatSurvivingNormalDerivative
import ExoticS4.Paper.Manifold.FourPlatTubeOrientation

/-!
# Relative winding of the two compact four-plat meridians

Compare the two normal determinants through the positively oriented tube frames
in the same plotted coordinates (X, lines 947–961 and 1034–1039).
-/

open TauCeti Set Topology Complex Manifold Metric
open scoped unitInterval ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat

private abbrev V := ℂ × ℝ

private def xyz (p : V) : Fin 3 → ℝ := ![p.1.re, p.1.im, p.2]

private def xyzEquiv : V ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun := xyz
  invFun u := ((u 0 : ℂ) + (u 1 : ℂ) * Complex.I, u 2)
  left_inv p := by
    refine Prod.ext ?_ rfl
    exact Complex.re_add_im p.1
  right_inv u := by
    funext j
    fin_cases j <;> simp [xyz, Complex.mul_re, Complex.mul_im]
  map_add' v w := by
    funext j
    fin_cases j <;> simp [xyz]
  map_smul' t v := by
    funext j
    fin_cases j <;> simp [xyz, Complex.real_smul, Complex.mul_re, Complex.mul_im]

private theorem xyz_smul (t : ℝ) (v : V) : xyz (t • v) = t • xyz v :=
  xyzEquiv.map_smul t v

private theorem plottedDet_matrix (A : V →ₗ[ℝ] V) :
    A.det =
      (Matrix.of ![xyz (A (1, 0)), xyz (A (Complex.I, 0)), xyz (A (0, 1))]).transpose.det := by
  let e := Module.Basis.ofEquivFun xyzEquiv
  rw [← LinearMap.det_toMatrix e]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply, Matrix.transpose_apply]
  have hv : e j = (![(1, 0), (Complex.I, 0), (0, 1)] : Fin 3 → V) j := by
    rw [Module.Basis.coe_ofEquivFun]
    fin_cases j <;> simp [xyzEquiv]
  rw [hv]
  fin_cases j <;> rfl

private def xy (z : ℂ) : Fin 2 → ℝ := ![z.re, z.im]

private theorem normalDet_matrix (A : ℂ →ₗ[ℝ] ℂ) :
    A.det = (Matrix.of ![xy (A 1), xy (A Complex.I)]).transpose.det := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, xy]

private theorem crossing_normal_coords (v : V) :
    xy (crossingPlottedNormalDerivative v) = crossingCircleNormal (xyz v) := by
  rw [crossingPlottedNormalDerivative_apply]
  funext j
  fin_cases j <;> simp [xy, xyz, crossingCircleNormal, Complex.mul_re, Complex.mul_im]

private theorem surviving_normal_coords (D : ℝ →L[ℝ] ℂ) (v : V) :
    xy (leftInnerRelativeDifferential D v) =
      survivingStrandNormal (D 1).re (D 1).im (xyz v) := by
  have hD : D v.2 = v.2 • D 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  funext j
  fin_cases j <;> simp [xy, xyz, survivingStrandNormal, leftInnerRelativeDifferential, hD,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, mul_comm]

private theorem crossing_normal_det_sign (L : V ≃L[ℝ] V)
    (htangent : L (0, 1) = (Complex.I, 0)) :
    SignType.sign (crossingTubeNormalDerivative L).toLinearMap.det =
      SignType.sign L.toLinearEquiv.toLinearMap.det := by
  let N := (crossingPlottedNormalDerivative.comp L.toContinuousLinearMap).comp
    (ContinuousLinearMap.inl ℝ ℂ ℝ)
  have he : (crossingTubeNormalDerivative L).toLinearMap = (1 / 2 : ℝ) • N.toLinearMap := by
    ext z
    change crossingTubeNormalDerivative L z = _
    rw [crossingTubeNormalDerivative_apply]
    change crossingPlottedNormalDerivative (L ((1 / 2 : ℝ) • z, 0)) =
      (1 / 2 : ℝ) • crossingPlottedNormalDerivative (L (z, 0))
    rw [← map_smul, ← map_smul, Prod.smul_mk, smul_zero]
  rw [he, LinearMap.det_smul, sign_mul, sign_pos (by positivity), one_mul]
  rw [normalDet_matrix, plottedDet_matrix]
  change SignType.sign (Matrix.of ![xy (crossingPlottedNormalDerivative (L (1, 0))),
    xy (crossingPlottedNormalDerivative (L (Complex.I, 0)))]).transpose.det =
      SignType.sign (Matrix.of ![xyz (L (1, 0)), xyz (L (Complex.I, 0)),
        xyz (L (0, 1))]).transpose.det
  rw [crossing_normal_coords, crossing_normal_coords, htangent]
  have haxis : xyz (Complex.I, 0) = (1 : ℝ) • ![0, 1, 0] := by simp [xyz]
  rw [haxis]
  exact (crossingCircleNormal_det_sign _ _ (zero_lt_one : (0 : ℝ) < 1)).symm

private theorem surviving_normal_det_sign (A : V →L[ℝ] V) (D : ℝ →L[ℝ] ℂ)
    {t : ℝ} (ht : 0 < t) (hax : A (0, 1) = t • (D 1, (1 : ℝ))) :
    let N := ((leftInnerRelativeDifferential D).comp A).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)
    SignType.sign N.toLinearMap.det = SignType.sign A.toLinearMap.det := by
  dsimp only
  rw [normalDet_matrix, plottedDet_matrix]
  change SignType.sign (Matrix.of ![xy (leftInnerRelativeDifferential D (A (1, 0))),
    xy (leftInnerRelativeDifferential D (A (Complex.I, 0)))]).transpose.det =
      SignType.sign (Matrix.of ![xyz (A (1, 0)), xyz (A (Complex.I, 0)),
        xyz (A (0, 1))]).transpose.det
  rw [surviving_normal_coords, surviving_normal_coords, hax, xyz_smul]
  exact (survivingStrandNormal_det_sign _ _ _ _ ht).symm

private theorem crossing_plotted_germ (F : V → V)
    (hcore : SolidTorus.coreReading (fun q ↦ (tubes 1 q : EuclideanSpace ℝ (Fin 4))) =ᶠ[𝓝 0]
      fun v ↦ (chart (F v) : EuclideanSpace ℝ (Fin 4))) :
    ∀ᶠ v : V in 𝓝 0, ∃ hv : v.1 ∈ closedBall (0 : ℂ) 1,
      chart (F v) = tubes 1 (⟨v.1, hv⟩, (1 : Circle) * Circle.exp v.2) := by
  filter_upwards [hcore,
    SolidTorus.eventually_coreReading_eq (fun q ↦ (tubes 1 q : EuclideanSpace ℝ (Fin 4)))]
    with v he ⟨hv, hv'⟩
  refine ⟨mem_closedBall_zero_iff.mpr hv, Subtype.ext ?_⟩
  simpa only [one_mul] using he.symm.trans hv'

/-- Given the selected oriented tube in the original stereographic placement, the
compact crossing meridian sign equals the sign of the oriented volume at the origin
(X Figure 4, lines 947–961, and §3.2, lines 1034–1039). -/
theorem crossingCompactMeridianSign_eq_chart_sign :
    crossingCompactMeridianSign = (↑(SignType.sign (plottedVolume 0)) : ℤ) := by
  obtain ⟨F, L, N, hF, h₀, hcore, hax, hN, _, _, hJ⟩ :=
    exists_crossingCompactMeridian_normalDerivative
  have hp := tubeGerm_det_mul_volume_pos 1 1 F hF.differentiableAt (crossing_plotted_germ F hcore)
  rw [h₀, hF.fderiv] at hp
  have hn : SignType.sign N.toLinearEquiv.toLinearMap.det =
      SignType.sign L.toLinearEquiv.toLinearMap.det := by
    change SignType.sign N.toContinuousLinearMap.toLinearMap.det = _
    rw [hN]
    exact crossing_normal_det_sign L hax
  rw [hJ, hn]
  apply congrArg (fun s : SignType ↦ (s : ℤ))
  rcases mul_pos_iff.mp hp with ⟨hv, hd⟩ | ⟨hv, hd⟩
  · exact (sign_pos hd).trans (sign_pos hv).symm
  · exact (sign_neg hd).trans (sign_neg hv).symm

/-- Given a surviving tube longitude whose core is at an interior point of the left
inner strand, its meridian degree equals the compact crossing meridian sign at every
sufficiently small positive radius (X Figure 4, lines 947–961, and §3.2, lines 1034–1039). -/
theorem crossingCompactMeridianSign_eq_leftInnerKnotTubeMeridianDegree
    (a : unitInterval) (ha : (a : ℝ) ∈ Ioo (0 : ℝ) 1) (z : Circle)
    (hz : link 0 z = twistInteriorPlacement ⟨(boxModelPuncture 1, (a : ℝ)), ha⟩) :
    ∃ (ρ : ℝ) (hρ₁ : ρ ≤ 1) (_ : 0 < ρ) (h : KnotTubeMeridiansInTwist z ρ hρ₁),
      ∀ r : Ioo (0 : ℝ) ρ,
        crossingCompactMeridianSign =
          knotTubeMeridianDegree z r.val r.property.1 (r.property.2.le.trans hρ₁)
            (fun t ↦ h r (Circle.expLoop t)) := by
  obtain ⟨F, L, N, hF, _, hcore, haxJ, hN, _, _, hJ⟩ :=
    exists_crossingCompactMeridian_normalDerivative
  obtain ⟨G, M, r₀, hr₁, hr₀, hrange, hG, hG0, hGerm, hM, _, hD⟩ :=
    leftInnerKnotTubeMeridianDegree_eq_sign_det a ha z hz
  have hdG : DifferentiableAt ℝ G 0 :=
    hG.contMDiffAt.contDiffAt.differentiableAt (by simp)
  obtain ⟨t, ht, haxD⟩ := leftInnerSurvivingTube_axialDerivative a ha z hz hdG hG0 hGerm
  have hprod := tubeGerm_det_same_sign 1 0 1 z F G hF.differentiableAt hdG
    (crossing_plotted_germ F hcore) hGerm
  rw [hF.fderiv] at hprod
  have hsign : SignType.sign L.toLinearEquiv.toLinearMap.det =
      SignType.sign (fderiv ℝ G 0).toLinearMap.det := by
    rcases mul_pos_iff.mp hprod with ⟨hpos, hpos'⟩ | ⟨hneg, hneg'⟩
    · exact (sign_pos hpos).trans (sign_pos hpos').symm
    · exact (sign_neg hneg).trans (sign_neg hneg').symm
  have hN' : SignType.sign N.toLinearEquiv.toLinearMap.det =
      SignType.sign L.toLinearEquiv.toLinearMap.det := by
    change SignType.sign N.toContinuousLinearMap.toLinearMap.det = _
    rw [hN]
    exact crossing_normal_det_sign L haxJ
  have hM' : SignType.sign M.toLinearEquiv.toLinearMap.det =
      SignType.sign (fderiv ℝ G 0).toLinearMap.det := by
    change SignType.sign M.toContinuousLinearMap.toLinearMap.det = _
    rw [hM]
    exact surviving_normal_det_sign _ _ ht haxD
  refine ⟨r₀, hr₁, hr₀, hrange, fun r ↦ ?_⟩
  rw [hJ, hD r, hN', hM', hsign]

end ExoticS4.KnotBar.Satellite.FourPlat
