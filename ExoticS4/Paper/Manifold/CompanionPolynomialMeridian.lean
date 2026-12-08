import ExoticS4.Paper.Manifold.CompanionPolynomial
import ExoticS4.Paper.Manifold.CompanionTubeLocalGroup
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Winding
import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue
import TauCeti.Analysis.InnerProductSpace.Orientation
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# The polynomial winds positively around the selected companion meridian

At the marked core point the outward normal and the parametrized core
tangent are explicit. The positive volume of the original tube frame
therefore forces the real determinant of the transverse polynomial
derivative to be positive.
-/

open TauCeti Set Topology Metric Complex Function
open scoped unitInterval Real RealInnerProductSpace

noncomputable section

namespace ExoticS4.KnotBar.Satellite.CompanionPolynomial

open Module NormalCompanionTube

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev R : ℝ := cliffordRadius

private theorem radius_pos : 0 < R := cliffordRadius.property.1

private def vector (u₀ u₁ u₂ u₃ : ℝ) : E := WithLp.toLp 2 ![u₀,u₁,u₂,u₃]

private abbrev outward : E := vector R 0 R 0
private abbrev coreTangent (p : ℕ) : E := vector 0 (2 * R) 0 (p * R)

private def coordinates : E ≃L[ℝ] (ℂ × ℂ) :=
  complexProdToEuclideanFour.symm.toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ)

private theorem coordinates_apply (x : E) :
    coordinates x = (⟨x 0,x 1⟩, ⟨x 2,x 3⟩) := by
  simp [coordinates, complexProdToEuclideanFour_symm_apply]

private def ambientPolynomial (p : ℕ) (x : E) : ℂ := polynomial p (coordinates x)

private theorem ambientPolynomial_on_sphere (p : ℕ) (x : CompanionSphere) :
    ambientPolynomial p x.val = spherePolynomial p x := rfl

private def scaledCoordinates : E →L[ℝ] (ℂ × ℂ) :=
  R⁻¹ • coordinates.toContinuousLinearMap

private theorem scaledCoordinates_apply (x : E) :
    scaledCoordinates x = ((coordinates x).1 / (R : ℂ), (coordinates x).2 / (R : ℂ)) := by
  change R⁻¹ • coordinates x = _
  rw [Prod.smul_mk]
  simp [Complex.real_smul, div_eq_mul_inv, mul_comm]

private theorem scaledCoordinates_outward : scaledCoordinates outward = (1,1) := by
  rw [scaledCoordinates_apply, coordinates_apply]
  have h : (Complex.mk R 0 : ℂ) = (R : ℂ) := rfl
  change (Complex.mk R 0 / (R : ℂ), Complex.mk R 0 / (R : ℂ)) = _
  simp [h, Complex.ofReal_ne_zero.mpr radius_pos.ne']

private def readingDerivative (p : ℕ) : E →L[ℝ] ℂ :=
  p • ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp scaledCoordinates) -
    2 • ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp scaledCoordinates)

private theorem ambientPolynomial_hasFDerivAt (p : ℕ) :
    HasFDerivAt (ambientPolynomial p) (readingDerivative p) outward := by
  let f := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp scaledCoordinates
  let g := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp scaledCoordinates
  have hf : f outward = 1 := congrArg Prod.fst scaledCoordinates_outward
  have hg : g outward = 1 := congrArg Prod.snd scaledCoordinates_outward
  have h := (f.hasFDerivAt (x := outward)).pow p |>.sub ((g.hasFDerivAt (x := outward)).pow 2)
  convert h using 1
  · funext x
    change polynomial p (coordinates x) = (scaledCoordinates x).1 ^ p - (scaledCoordinates x).2 ^ 2
    rw [scaledCoordinates_apply]
    rfl
  · ext x
    simp [readingDerivative, f, g, hf, hg, nsmul_eq_mul]

private theorem coordinates_knot (p : ℕ) (hp : Odd p) (z : Circle) :
    (companionKnot p hp z : E) =
      coordinates.symm (R • ((z : ℂ) ^ (2 : ℕ)), R • ((z : ℂ) ^ p)) := by
  apply coordinates.injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change companionComplexCoordinates (companionKnot p hp z) = _
  rw [← cliffordPoint_knot, companionComplexCoordinates_cliffordPoint, Circle.coe_pow, Circle.coe_pow]

private theorem core_at_one (p : ℕ) (hp : Odd p) : (companionKnot p hp 1 : E) = outward := by
  apply coordinates.injective
  rw [coordinates_knot, ContinuousLinearEquiv.apply_symm_apply, coordinates_apply]
  simp [outward, vector, Complex.real_smul]
  rfl

private theorem tangent_at_one (p : ℕ) (hp : Odd p) :
    HasDerivAt (fun t : ℝ ↦ (companionKnot p hp (Circle.exp t) : E)) (coreTangent p) 0 := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp
  have h' := (h.pow 2).const_smul R |>.prodMk ((h.pow p).const_smul R)
  have hc := coordinates.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h'
  convert hc using 1
  · funext t
    rw [coordinates_knot, Circle.coe_exp]
    rfl
  · apply coordinates.injective
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    rw [coordinates_apply]
    apply Prod.ext <;> apply Complex.ext <;>
      simp [coreTangent, vector, Complex.mul_re, Complex.mul_im, Complex.real_smul] <;> ring

private theorem frame_determinant (p : ℕ) (u v : E)
    (hu : u 2 = -u 0) (hv : v 2 = -v 0) :
    ambientOrientation.volumeForm ![outward,u,v,coreTangent p] =
      (2 * R ^ 2) * (u 0 * (p * v 1 - 2 * v 3) - v 0 * (p * u 1 - 2 * u 3)) := by
  rw [Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 4) ℝ) rfl]
  simp [Basis.det_apply, Basis.toMatrix_apply, Matrix.det_fin_four, vector, hu, hv]
  ring

private abbrev tube (p : ℕ) (hp : Odd p) :=
  (companionTube (companionKnot p hp)).peripheralTube

private def tubeReading (p : ℕ) (hp : Odd p) : ℂ × ℝ → E :=
  SolidTorus.coreReading (fun q ↦ (tube p hp q : E))

private theorem reading_zero (p : ℕ) (hp : Odd p) : tubeReading p hp 0 = outward := by
  rw [tubeReading, SolidTorus.coreReading_zero]
  exact (congrArg Subtype.val
    ((companionTube (companionKnot p hp)).peripheralTube_isNeighborhood.apply_zero 1)).trans
      (core_at_one p hp)

private theorem reading_tangent (p : ℕ) (hp : Odd p) {L : ℂ × ℝ →L[ℝ] E}
    (hL : HasFDerivAt (tubeReading p hp) L 0) : L (0,1) = coreTangent p := by
  let j := ContinuousLinearMap.inr ℝ ℂ ℝ
  have hj : HasDerivAt j (0,1) 0 := by
    simpa [j] using j.hasFDerivAt.hasDerivAt (x := (0 : ℝ))
  have hd := hL.comp_hasDerivAt 0 hj
  have he (t : ℝ) : tubeReading p hp (j t) = (companionKnot p hp (Circle.exp t) : E) := by
    have hz : ‖(j t).1‖ ≤ 1 := by simp [j]
    rw [tubeReading, SolidTorus.coreReading_of_norm_le _ hz]
    exact congrArg Subtype.val
      ((companionTube (companionKnot p hp)).peripheralTube_isNeighborhood.apply_zero (Circle.exp t))
  exact (hd.congr_of_eventuallyEq (.of_forall fun x ↦ (he x).symm)).unique (tangent_at_one p hp)

private theorem reading_normal_coord (p : ℕ) (hp : Odd p) {L : ℂ × ℝ →L[ℝ] E}
    (hL : HasFDerivAt (tubeReading p hp) L 0) (v : ℂ × ℝ) : L v 2 = -L v 0 := by
  have he : (fun _ : ℂ × ℝ ↦ (1 : ℝ)) =ᶠ[𝓝 0] fun x ↦ ‖tubeReading p hp x‖ ^ 2 := by
    filter_upwards [SolidTorus.eventually_coreReading_eq (fun q ↦ (tube p hp q : E))]
      with x ⟨_, hx⟩
    rw [tubeReading, hx, norm_eq_of_mem_sphere _, one_pow]
  have h := hL.norm_sq.unique ((hasFDerivAt_const (0 : ℂ × ℝ) (c := (1 : ℝ))).congr_of_eventuallyEq he.symm)
  have hv := congrArg (fun f : (ℂ × ℝ) →L[ℝ] ℝ ↦ f v) h
  simp only [smul_apply, ContinuousLinearMap.comp_apply, zero_apply,
    innerSL_apply_apply, reading_zero] at hv
  simp only [PiLp.inner_apply, Fin.sum_univ_four, Real.inner_apply, nsmul_eq_mul] at hv
  change 2 * (R * L v 0 + 0 * L v 1 + R * L v 2 + 0 * L v 3) = 0 at hv
  have hsum : R * (L v 0 + L v 2) = 0 := by linarith
  linarith [(mul_eq_zero.mp hsum).resolve_left radius_pos.ne']

private theorem readingDerivative_re (p : ℕ) (v : E) :
    (readingDerivative p v).re = ((p : ℝ) * v 0 - 2 * v 2) / R := by
  simp [readingDerivative, scaledCoordinates_apply, coordinates_apply, div_eq_mul_inv,
    Complex.mul_re, nsmul_eq_mul]
  field_simp [radius_pos.ne']

private theorem readingDerivative_im (p : ℕ) (v : E) :
    (readingDerivative p v).im = ((p : ℝ) * v 1 - 2 * v 3) / R := by
  simp [readingDerivative, scaledCoordinates_apply, coordinates_apply, div_eq_mul_inv,
    Complex.mul_im, nsmul_eq_mul]
  field_simp [radius_pos.ne']

set_option maxHeartbeats 600000 in
private theorem reading_derivative_det_pos (p : ℕ) (hp : Odd p)
    {L : ℂ × ℝ →L[ℝ] E} (hL : HasFDerivAt (tubeReading p hp) L 0)
    (ho : 0 < ambientOrientation.volumeForm
      ![(tube p hp (0,1) : E), L (1,0), L (Complex.I,0), L (0,1)]) :
    0 < ((readingDerivative p).comp (L.comp (ContinuousLinearMap.inl ℝ ℂ ℝ))).det := by
  let u := L (1,0)
  let v := L (Complex.I,0)
  have hu : u 2 = -u 0 := reading_normal_coord p hp hL _
  have hv : v 2 = -v 0 := reading_normal_coord p hp hL _
  have hk : (tube p hp (0,1) : E) = outward := by
    rw [← reading_zero p hp, tubeReading, SolidTorus.coreReading_zero]
  rw [hk, reading_tangent p hp hL, frame_determinant p u v hu hv] at ho
  have harea : 0 < u 0 * (p * v 1 - 2 * v 3) - v 0 * (p * u 1 - 2 * u 3) :=
    pos_of_mul_pos_right ho (by positivity)
  change 0 < LinearMap.det _
  let A := (readingDerivative p).comp (L.comp (ContinuousLinearMap.inl ℝ ℂ ℝ))
  have hM : A.toLinearMap.toMatrix Complex.orthonormalBasisOneI.toBasis
      Complex.orthonormalBasisOneI.toBasis =
      !![(readingDerivative p u).re, (readingDerivative p v).re;
         (readingDerivative p u).im, (readingDerivative p v).im] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Complex.toBasis_orthonormalBasisOneI,
        Complex.coe_basisOneI_repr, Complex.coe_basisOneI, A, u, v]
  change 0 < A.toLinearMap.det
  rw [← LinearMap.det_toMatrix Complex.orthonormalBasisOneI.toBasis, hM, Matrix.det_fin_two_of]
  change 0 < (readingDerivative p u).re * (readingDerivative p v).im -
    (readingDerivative p v).re * (readingDerivative p u).im
  rw [readingDerivative_re, readingDerivative_re, readingDerivative_im, readingDerivative_im, hu, hv]
  have he : (((p : ℝ) * u 0 - 2 * (-u 0)) / R) * (((p : ℝ) * v 1 - 2 * v 3) / R) -
      (((p : ℝ) * v 0 - 2 * (-v 0)) / R) * (((p : ℝ) * u 1 - 2 * u 3) / R) =
      ((p : ℝ) + 2) / R ^ 2 * (u 0 * (p * v 1 - 2 * v 3) - v 0 * (p * u 1 - 2 * u 3)) := by ring
  rw [he]
  exact mul_pos (div_pos (by positivity) (pow_pos radius_pos _)) harea

private def clippedDisc : C(ℂ, closedBall (0 : ℂ) 1) :=
  ⟨fun z ↦ ⟨(max 1 ‖z‖)⁻¹ • z, mem_closedBall_zero_iff.mpr (by
    have hm : 0 < max (1 : ℝ) ‖z‖ := zero_lt_one.trans_le (le_max_left _ _)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le), inv_mul_eq_div]
    exact (div_le_one hm).2 (le_max_right _ _))⟩,
    (show Continuous (fun z : ℂ ↦ (max (1 : ℝ) ‖z‖)⁻¹ • z) by
      exact ((continuous_const.max continuous_norm).inv₀ (fun z ↦
        (zero_lt_one.trans_le (le_max_left 1 ‖z‖)).ne')).smul continuous_id).subtype_mk _⟩

private theorem clippedDisc_val {z : ℂ} (hz : ‖z‖ ≤ 1) : (clippedDisc z : ℂ) = z := by
  change (max (1 : ℝ) ‖z‖)⁻¹ • z = z
  simp [max_eq_left hz]

private theorem clippedDisc_eq_zero {z : ℂ} : (clippedDisc z : ℂ) = 0 ↔ z = 0 := by
  change (max (1 : ℝ) ‖z‖)⁻¹ • z = 0 ↔ z = 0
  have hm : 0 < max (1 : ℝ) ‖z‖ := zero_lt_one.trans_le (le_max_left _ _)
  simp [hm.ne']

private def clippedTubeDisc (p : ℕ) (hp : Odd p) : C(ℂ, CompanionSphere) :=
  ⟨fun z ↦ tube p hp (clippedDisc z,1),
    (companionTube (companionKnot p hp)).peripheralTube_isNeighborhood.isEmbedding.continuous.comp
      (clippedDisc.continuous.prodMk continuous_const)⟩

private def discPolynomial (p : ℕ) (hp : Odd p) : C(ℂ,ℂ) :=
  (spherePolynomial p).comp (clippedTubeDisc p hp)

private theorem clippedTubeDisc_mem_knot_iff (p : ℕ) (hp : Odd p) (z : ℂ) :
    clippedTubeDisc p hp z ∈ range (companionKnot p hp) ↔ z = 0 := by
  let h := (companionTube (companionKnot p hp)).peripheralTube_isNeighborhood
  constructor
  · rintro ⟨w, hw⟩
    have he : tube p hp (0,w) = tube p hp (clippedDisc z,1) := (h.apply_zero w).trans hw
    exact clippedDisc_eq_zero.mp (congrArg (fun q : SolidTorus ↦ q.1.val) (h.isEmbedding.injective he)).symm
  · rintro rfl
    exact ⟨1, (h.apply_zero 1).symm.trans (congrArg (tube p hp) (Prod.ext
      (Subtype.ext (clippedDisc_val (by simp : ‖(0 : ℂ)‖ ≤ 1)).symm) rfl))⟩

private theorem discPolynomial_preimage_zero (p : ℕ) (hp : Odd p) :
    discPolynomial p hp ⁻¹' ({0} : Set ℂ) = {0} := by
  ext z
  change spherePolynomial p (clippedTubeDisc p hp z) = 0 ↔ z = 0
  rw [spherePolynomial_eq_zero_iff p hp, clippedTubeDisc_mem_knot_iff]

private theorem discPolynomial_derivative (p : ℕ) (hp : Odd p) :
    ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt (discPolynomial p hp) D 0 ∧ 0 < D.det := by
  obtain ⟨L, hL, ho⟩ := (companionTube (companionKnot p hp)).peripheralTube_oriented
  let j := ContinuousLinearMap.inl ℝ ℂ ℝ
  have hL' := hL.comp (0 : ℂ) j.hasFDerivAt
  have h0 : tubeReading p hp (j 0) = outward := by rw [map_zero, reading_zero p hp]
  have hf : HasFDerivAt (ambientPolynomial p) (readingDerivative p) ((tubeReading p hp ∘ j) 0) := by
    change HasFDerivAt (ambientPolynomial p) (readingDerivative p) (tubeReading p hp (j 0))
    rw [h0]
    exact ambientPolynomial_hasFDerivAt p
  have hP := hf.comp 0 hL'
  refine ⟨_, hP.congr_of_eventuallyEq ?_, reading_derivative_det_pos p hp hL ho⟩
  have hmem : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < 1 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
  filter_upwards [hmem] with z hz
  symm
  change ambientPolynomial p (tubeReading p hp (j z)) = ambientPolynomial p (tube p hp (clippedDisc z,1) : E)
  rw [tubeReading, SolidTorus.coreReading_of_norm_le _ (show ‖(j z).1‖ ≤ 1 from hz.le)]
  apply congrArg (ambientPolynomial p)
  apply congrArg (fun x ↦ (tube p hp x : E))
  apply Prod.ext
  · exact Subtype.ext (clippedDisc_val hz.le).symm
  · simp [j]

private def meridianDirection (p : ℕ) (hp : Odd p) : C(Circle,Circle) :=
  (direction p hp).comp ((companionTube (companionKnot p hp)).torusInComplement.comp
    ((ContinuousMap.id Circle).prodMk (ContinuousMap.const Circle 1)))

private theorem meridianDirection_apply (p : ℕ) (hp : Odd p) (z : Circle) :
    (meridianDirection p hp z : ℂ) =
      discPolynomial p hp ((1 / 2 : ℝ) * (z : ℂ)) /
        ‖discPolynomial p hp ((1 / 2 : ℝ) * (z : ℂ))‖ := by
  let T := companionTube (companionKnot p hp)
  change (direction p hp (T.torusInComplement (z,1)) : ℂ) = _
  rw [direction_apply]
  have h : (T.torusInComplement (z,1) : CompanionSphere) =
      clippedTubeDisc p hp ((1 / 2 : ℝ) * (z : ℂ)) := by
    change (T.collaredTube_isNeighborhood.exteriorFrontierHomeomorph (z,1) : CompanionSphere) = _
    rw [IsSolidTorusNeighborhood.coe_exteriorFrontierHomeomorph_apply]
    apply congrArg T.peripheralTube
    apply Prod.ext
    · apply Subtype.ext
      rw [SolidTorus.coe_halve_fst]
      change (2⁻¹ : ℝ) • (z : ℂ) = (clippedDisc ((1 / 2 : ℝ) * (z : ℂ)) : ℂ)
      rw [clippedDisc_val (by rw [norm_mul, Circle.norm_coe, mul_one]; norm_num)]
      simp [Complex.real_smul, one_div, Complex.ofReal_inv]
    · rfl
  change spherePolynomial p (T.torusInComplement (z,1)) / ‖spherePolynomial p (T.torusInComplement (z,1))‖ =
    spherePolynomial p (clippedTubeDisc p hp _) / ‖spherePolynomial p (clippedTubeDisc p hp _)‖
  rw [h]

private theorem meridianDirection_degree (p : ℕ) (hp : Odd p) :
    Circle.degree (meridianDirection p hp).toBasedLoop = 1 := by
  let o : HomologicalOrientation ℂ ℂ 2 :=
    HomologicalOrientation.ofSimplyConnectedSpace 0
      (localOrientationOfChart (OpenPartialHomeomorph.refl ℂ) (by simp) finrank_real_complex)
  let f := discPolynomial p hp
  have hfib : f ⁻¹' ({0} : Set ℂ) = {0} := discPolynomial_preimage_zero p hp
  have hne (z : ℂ) (hz : 1 / 2 ≤ ‖z‖) : f z ≠ 0 := by
    intro he
    have hz' : z ∈ f ⁻¹' ({0} : Set ℂ) := he
    rw [hfib] at hz'
    have hz₀ : z = 0 := hz'
    norm_num [hz₀] at hz
  obtain ⟨D,hD,hpos⟩ := discPolynomial_derivative p hp
  have h := o.localDegree_eq_degree_toBasedLoop (r := 1 / 2) (by norm_num) hne
    (meridianDirection_apply p hp)
  rw [o.localDegree_eq_localIndex o finrank_real_complex finrank_real_complex _ hfib,
    o.localIndex_eq_sign_det finrank_real_complex hD hpos.ne'] at h
  simpa [hpos] using h.symm

/-- The selected positive half-radius meridian has polynomial winding one. -/
theorem degree_direction_localMeridian (p : ℕ) (hp : Odd p) :
    Circle.degree (((CompanionTubeLocal.localMeridian p hp).map
      (CompanionTubeLocal.includeLocal p hp).continuous).map (direction p hp).continuous) = 1 := by
  rw [← meridianDirection_degree p hp]
  apply Circle.degree_congr
  intro t
  rw [ContinuousMap.toBasedLoop_apply]
  apply congrArg (direction p hp)
  apply Subtype.ext
  change (CompanionTubeLocal.localMeridian p hp t : CompanionSphere) =
    ((companionTube (companionKnot p hp)).torusInComplement (unitToCircle t,1) : CompanionSphere)
  rw [CompanionTubeLocal.localMeridian_coe, Circle.expLoop_apply, unitToCircle_apply]

end ExoticS4.KnotBar.Satellite.CompanionPolynomial
