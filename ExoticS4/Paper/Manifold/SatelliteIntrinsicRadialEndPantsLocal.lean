import ExoticS4.Paper.Manifold.SatelliteBoundaryRadialReparametrization
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Deriv

/-!
# Strict end charts of the radial standard marking

On either horizontal end the unrolled height is affine in the annulus
parameter. This identifies the standard normalized pants coordinate on the
strict radial region. The end coordinates model the two ends of the pants product
and the attaching pairs of pants (X, lines 648–655 and 856–874).
-/

open TauCeti Set Filter Topology Manifold
open scoped unitInterval Manifold ContDiff

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open EndPantsAnnuli SeparatingSlit DrilledTube CornerRounding StandardMarking AnnulusEndpoint

attribute [local instance] finrank_real_complex_fact'

private abbrev PlaneDiff := ℂ ≃ₘ⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ ℂ
private abbrev cylinderModel := (𝓡 1).prod 𝓘(ℝ,ℝ)
private def axial (e : Bool) (t : ℝ) := if e then 3/2-t else t-3/2

private def endStrip (e b : Bool) (x : strictParameters) : stripSide b := by
  have ht := x.property
  change 0 < x.val.2 ∧ x.val.2 < 1 at ht
  refine ⟨(x.val.1, ⟨axial e x.val.2,?_⟩),?_⟩
  · cases e <;> simp only [axial, Bool.false_eq_true,ite_true,ite_false,mem_Ioo] <;>
      constructor <;> linarith
  · rintro ⟨_,h⟩
    change |axial e x.val.2| ≤ 1/2 at h
    obtain ⟨ha,hb⟩ := abs_le.mp h
    cases e <;> simp only [axial,Bool.false_eq_true,ite_true,ite_false] at ha hb <;> linarith

open private trace trace_on_end from ExoticS4.Paper.Manifold.SatelliteCutPantsStrips

private theorem stripEnd_polar (p : ℕ) (hp : Odd p) (n : ℤ) (e b : Bool) (x : strictParameters) :
    stripHomeomorph p hp n b (endStrip e b x) =
      polarHomeomorph p hp n b (polarEndParameter e b x) := by
  apply congrArg (polarHomeomorph p hp n b)
  apply Subtype.ext
  have h := trace_on_end e x.val.2 ⟨x.property.1.le,x.property.2.le⟩
  cases e <;>
    exact Prod.ext (Prod.ext rfl (Subtype.ext (congrArg Prod.fst h)))
      (Subtype.ext (congrArg Prod.snd h))

open private stripPlane from ExoticS4.Paper.Manifold.SatelliteCutPantsPlane

private def sourcePants (e b : Bool) (x : strictParameters) : planarPants :=
  ProductBar.pantsMobius (sectorPantsDiffeomorph (stripPlane b (endStrip e b x)))

/-- Given a planar diffeomorphism fixing zero and one, the normalized point in the
punctured-plane model for the strict end parameters of the marked pants decomposition (X, lines
648–655 and 856–874). -/
def normalizedEndPoint (E : PlaneDiff) (h₀ : E 0 = 0) (h₁ : E 1 = 1)
    (e b : Bool) (x : strictParameters) : planarPants :=
  ⟨E (sourcePants e b x).val,fun h ↦ (sourcePants e b x).property.1 (E.injective (h.trans h₀.symm)),
    fun h ↦ (sourcePants e b x).property.2 (E.injective (h.trans h₁.symm))⟩

/-- Given a planar diffeomorphism fixing zero and one, the inverse normalized chart sends this
point to the rounded physical end with the original polar parameters in the satellite boundary
model (X, lines 648–655 and 856–874). -/
theorem normalizedChart_end_symm (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (E : PlaneDiff)
    (h₀ : E 0 = 0) (h₁ : E 1 = 1) (e b : Bool) (x : strictParameters) :
    (normalizedChart p hp n s b E).symm (normalizedEndPoint E h₀ h₁ e b x).val =
      physicalAmbient p hp n s (polarHomeomorph p hp n b (polarEndParameter e b x)).val := by
  change physicalAmbient p hp n s ((planarChart p hp n b).symm (E.symm (E _))) = _
  rw [E.symm_apply_apply,planarChart_symm_apply]
  apply congrArg (physicalAmbient p hp n s)
  apply congrArg Subtype.val
  rw [← stripEnd_polar]
  apply (planarEquiv p hp n b).injective
  simp [planarEquiv,sourcePants]

private def logTime (t : ℝ) := 1 + Real.log ((2+t)/(2-t))

private theorem logTime_local {t : ℝ} (ht : t ∈ Ioo (-(2 : ℝ)) 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ logTime t := by
  have hp : 0 < 2+t := by linarith [ht.1]
  have hm : 0 < 2-t := by linarith [ht.2]
  have hd : HasDerivAt (fun v : ℝ ↦ (2+v)/(2-v)) (4/(2-t)^2) t := by
    convert (((hasDerivAt_id t).const_add 2).div ((hasDerivAt_id t).const_sub 2) hm.ne') using 1
    · rfl
    · simp [id]
      ring
  have hD := (hd.log (div_pos hp hm).ne').const_add 1
  refine isLocalDiffeomorphAt_of_injective_mfderiv (s := Ioo (-(2 : ℝ)) 2) (fun u hu ↦ ?_)
    isOpen_Ioo ht BoundarylessManifold.isInteriorPoint (by simp) ?_ rfl
  · have hpos : 0 < (2+u)/(2-u) := div_pos (by linarith [hu.1]) (by linarith [hu.2])
    apply ContMDiffAt.contMDiffWithinAt
    apply ContDiffAt.contMDiffAt
    unfold logTime
    fun_prop (disch := first | exact hpos.ne' | linarith [hu.2])
  · rw [mfderiv_eq_fderiv]
    change Function.Injective (fderiv ℝ (fun t : ℝ ↦ 1 + Real.log ((2+t)/(2-t))) t)
    rw [hD.hasFDerivAt.fderiv]
    intro a b hab
    change a * _ = b * _ at hab
    exact mul_right_cancel₀ (show 4/(2-t)^2 / ((2+t)/(2-t)) ≠ 0 by positivity) hab

private def axialDiff (e : Bool) : ℝ ≃ₘ[ℝ] ℝ where
  toFun := axial e
  invFun v := if e then 3/2-v else v+3/2
  left_inv v := by cases e <;> simp [axial]
  right_inv v := by cases e <;> simp [axial]
  contMDiff_toFun := by
    cases e
    · exact (contDiff_id.sub contDiff_const).contMDiff
    · exact (contDiff_const.sub contDiff_id).contMDiff
  contMDiff_invFun := by
    cases e
    · exact (contDiff_id.add contDiff_const).contMDiff
    · exact (contDiff_const.sub contDiff_id).contMDiff

private theorem radialPlane_local (e b : Bool) (x : strictParameters) :
    IsLocalDiffeomorphAt cylinderModel 𝓘(ℝ,ℂ) ∞
      (fun y : strictParameters ↦ (stripPlane b (endStrip e b y)).val) x := by
  have h := ((axialDiff e).isLocalDiffeomorph x.val.2).comp
    (hg := logTime_local (endStrip e b x).val.2.property)
  have hc := (isLocalDiffeomorph_subtype_val («I» := cylinderModel) x).comp
    (hg := ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph x.val.1).prodMap h)
  have hp := hc.comp (hg := isLocalDiffeomorph_polar (V := ℂ) _)
  let d : ℂ ≃ₘ[ℝ] ℂ :=
    if b then (ContinuousLinearEquiv.neg ℝ : ℂ ≃L[ℝ] ℂ).toDiffeomorph
    else Diffeomorph.refl _ _ _
  have he : (fun y : strictParameters ↦ (stripPlane b (endStrip e b y)).val) =
      d ∘ TauCeti.polar ∘ Prod.map (id : Circle → Circle) (logTime ∘ axial e) ∘ Subtype.val := by
    funext y
    let t := (endStrip e b y).val.2
    have hr : 0 < (2+t.val)/(2-t.val) :=
      div_pos (by linarith [t.property.1]) (by linarith [t.property.2])
    change ((endRadius t : ℝ) : ℂ) * (markedAngle b y.val.1 : ℂ) =
      d (Real.exp ((1+Real.log ((2+t.val)/(2-t.val)))-1) • (y.val.1 : ℂ))
    rw [add_sub_cancel_left,Real.exp_log hr,Complex.real_smul]
    cases b <;> simp [d,markedAngle,endRadius,t]
  rw [he]
  exact hp.comp (hg := d.isLocalDiffeomorph _)

/-- Given a planar diffeomorphism fixing zero and one, the normalized coordinate in the model of
the marked pants decomposition is a local diffeomorphism on the entire strict end cylinder (X,
lines 648–655 and 856–874). -/
theorem normalizedEndPoint_local (E : PlaneDiff) (h₀ : E 0 = 0) (h₁ : E 1 = 1) (e b : Bool) :
    IsLocalDiffeomorph cylinderModel 𝓘(ℝ,ℂ) ∞ (normalizedEndPoint E h₀ h₁ e b) := by
  intro x
  have h := radialPlane_local e b x
  have hS : IsLocalDiffeomorphAt cylinderModel 𝓘(ℝ,ℂ) ∞
      (fun y ↦ stripPlane b (endStrip e b y)) x :=
    IsLocalDiffeomorphAt.of_comp_left (f := Subtype.val) h (isLocalDiffeomorph_subtype_val _)
      (IsInducing.subtypeVal.continuousAt_iff.mpr h.contMDiffAt.continuousAt)
  have hP := (hS.comp (hg := sectorPantsDiffeomorph.isLocalDiffeomorph _)).comp
    (hg := ProductBar.pantsMobius.isLocalDiffeomorph _)
  have hE := (hP.comp (hg := isLocalDiffeomorph_subtype_val _)).comp (hg := E.isLocalDiffeomorph _)
  exact IsLocalDiffeomorphAt.of_comp_left (f := Subtype.val) hE (isLocalDiffeomorph_subtype_val _)
    (IsInducing.subtypeVal.continuousAt_iff.mpr hE.contMDiffAt.continuousAt)

open private aspect clip length aspect_inner aspect_agrees aspect_pos length_pos
  angular stretch stretch_ne angular_norm angular_one angular_back
  from ExoticS4.Paper.Manifold.SatelliteRoundedCuff

private theorem aspect_local (s : I) {r : ℝ} (hr : r < 2) : ContDiffAt ℝ ∞ (aspect s) r := by
  by_cases h : r < 61/32
  · apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    apply aspect_agrees
    have hc : clip t ≤ -(1/16) := by
      unfold clip
      exact min_le_of_right_le (max_le (by norm_num) (by linarith))
    rw [(profile_far s (by rw [abs_of_nonpos (by linarith : clip t ≤ 0)]; linarith)).1,
      min_eq_left (by linarith)]
  · have hl : 15/8 < r := by linarith
    let N (t : ℝ) := (1-s.val)*(t-2) + s.val*((t-2)*Real.smoothTransition (-32*(t-2)-1))
    have hN : ContDiff ℝ ∞ N := by unfold N; fun_prop
    have hEq {t : ℝ} (ht : 15/8 < t) (ht' : t < 2) : negative s (clip t) = N t := by
      simp only [clip,max_eq_right (by linarith : -(1/8) ≤ t-2),
        min_eq_right (by linarith : t-2 ≤ 0)]
      simp [negative,N,min_eq_left (by linarith : t-2 ≤ 0)]
    have hn : -(1/4) < N r := by rw [← hEq hl hr]; exact negative_bound s (by
      unfold clip; apply lt_min (by norm_num); exact lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    have hL {v : ℝ} (hv : -(1/4) < v) : ContDiffAt ℝ ∞ length v := by
      unfold length
      fun_prop (disch := nlinarith [sq_nonneg (v+1/4)])
    have hF := ((hL (v := r-2) (by linarith)).comp r (contDiffAt_id.sub contDiffAt_const)).div
      ((hL hn).comp r hN.contDiffAt) (length_pos hn).ne'
    apply hF.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hl,gt_mem_nhds hr] with t ht ht'
    change length (clip t) / length (negative s (clip t)) = length (t-2) / length (N t)
    rw [hEq ht ht']
    simp only [clip,max_eq_right (by linarith : -(1/8) ≤ t-2), min_eq_right (by linarith : t-2 ≤ 0)]

private def angularEnd (s : I) (rev : Bool) (z : ℂ) :=
  angular (if rev then (aspect s ‖z‖)⁻¹ else aspect s ‖z‖) z

private theorem angularEnd_smooth (s : I) (rev : Bool) (z : BarAtlas.endFace) :
    ContDiffAt ℝ ∞ (angularEnd s rev) z.val := by
  have hz : z.val ≠ 0 := norm_pos_iff.mp (by linarith [z.property.1] : 0 < ‖z.val‖)
  let k (v : ℂ) := if rev then (aspect s ‖v‖)⁻¹ else aspect s ‖v‖
  have hk : ContDiffAt ℝ ∞ k z.val := by
    have h := (aspect_local s z.property.2.2).comp z.val (contDiffAt_id.norm ℝ hz)
    cases rev
    · exact h
    · exact h.inv (aspect_pos s _).ne'
  have hK : 0 < k z.val := by cases rev <;> simp [k,aspect_pos]
  have hst : ContDiffAt ℝ ∞ (fun v ↦ stretch (k v) v) z.val := by
    simp only [stretch,Complex.mk_eq_add_mul_I]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (hk.mul Complex.reCLM.contDiff.contDiffAt)).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
        Complex.imCLM.contDiff.contDiffAt).mul contDiffAt_const)
  have hne := stretch_ne hK.ne' hz
  change ContDiffAt ℝ ∞ (fun v : ℂ ↦ ((‖v‖ / ‖stretch (k v) v‖ : ℝ) : ℂ) * stretch (k v) v) _
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ ((contDiffAt_id.norm ℝ hz).div
    (hst.norm ℝ hne) (norm_ne_zero_iff.mpr hne))).mul hst

private theorem angularEnd_mem (s : I) (rev : Bool) (z : BarAtlas.endFace) :
    angularEnd s rev z.val ∈ BarAtlas.endFace := by
  have hk : 0 < (if rev then (aspect s ‖z.val‖)⁻¹ else aspect s ‖z.val‖) := by
    cases rev <;> simp [aspect_pos]
  have hn := angular_norm hk z.val
  by_cases hi : ‖z.val‖ ≤ 15/8
  · simp [angularEnd,aspect_inner s hi,angular_one]
  · change 1/4 < ‖angularEnd s rev z.val‖ ∧
      1/4 < ‖angularEnd s rev z.val-1‖ ∧ ‖angularEnd s rev z.val‖ < 2
    change ‖angularEnd s rev z.val‖ = _ at hn
    rw [hn]
    have h := norm_sub_norm_le (angularEnd s rev z.val) (1:ℂ)
    rw [hn,norm_one] at h
    exact ⟨z.property.1,by linarith,z.property.2.2⟩

/-- At fixed rounding time the angular adjustment in the model of the satellite boundary
is a diffeomorphism of each open planar end (X, lines 856–874). -/
def roundedEndDiff (s : I) : BarAtlas.endFace ≃ₘ⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ BarAtlas.endFace where
  toFun z := ⟨angularEnd s false z.val,angularEnd_mem s false z⟩
  invFun z := ⟨angularEnd s true z.val,angularEnd_mem s true z⟩
  left_inv z := Subtype.ext (by
    simp only [angularEnd,Bool.false_eq_true,ite_true,ite_false,angular_norm (aspect_pos s _)]
    exact angular_back (aspect_pos s _) _)
  right_inv z := Subtype.ext (by
    simp only [angularEnd,Bool.false_eq_true,ite_true,ite_false,
      angular_norm (inv_pos.mpr (aspect_pos s _))]
    simpa using angular_back (inv_pos.mpr (aspect_pos s ‖z.val‖)) z.val)
  contMDiff_toFun z := (ContMDiffAt.subtypeVal_comp_iff _ _ _).mp
    ((angularEnd_smooth s false z).contMDiffAt.comp z contMDiff_subtypeVal.contMDiffAt)
  contMDiff_invFun z := (ContMDiffAt.subtypeVal_comp_iff _ _ _).mp
    ((angularEnd_smooth s true z).contMDiffAt.comp z contMDiff_subtypeVal.contMDiffAt)

open private planarEnd planarEnd_local from ExoticS4.Paper.Manifold.SatelliteSmoothPolarCutSide
open private turn_end turn fade aspect_initial from ExoticS4.Paper.Manifold.SatelliteRoundedCuff

/-- The charted-space structure for the compact satellite bar model (X, lines 856–866). -/
local instance radialStrictEndBarCharts (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2+1)) (Bar p hp) :=
  BarAtlas.barChartedSpace p hp

/-- The smooth structure on the compact satellite bar model (X, lines 856–866). -/
local instance radialStrictEndBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2+1)) ∞ (Bar p hp) :=
  BarAtlas.barIsManifold p hp

/-- The induced smooth structure on the boundary of the compact satellite bar model
(X, lines 856–866). -/
local instance radialStrictEndBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

/-- The end-face parametrization in the satellite boundary model after rounding at time `s`
(X, lines 856–874). -/
def roundedPolarEnd (p : ℕ) (hp : Odd p) (s : I) (e b : Bool) (x : strictParameters) :=
  (BarAtlas.endFaceDiffeomorph p hp e (roundedEndDiff s (planarEnd b x))).val

/-- In the satellite boundary model, the rounded end has the complex coordinate given by
the angular adjustment (X, lines 856–874). -/
theorem roundedPolarEnd_coe (p : ℕ) (hp : Odd p) (s : I) (e b : Bool) (x : strictParameters) :
    (roundedPolarEnd p hp s e b x).val = fromPants p hp
      (⟨(roundedEndDiff s (planarEnd b x)).val,(roundedEndDiff s (planarEnd b x)).property.1.le,
        (roundedEndDiff s (planarEnd b x)).property.2.1.le,
        (roundedEndDiff s (planarEnd b x)).property.2.2.le⟩,
        endpointHeight e) := rfl

/-- At time zero the rounded coordinate of the satellite boundary model agrees with
the original strict smooth end parametrization (X, lines 856–874). -/
theorem roundedPolarEnd_zero (p : ℕ) (hp : Odd p) (e b : Bool) (x : strictParameters) :
    roundedPolarEnd p hp 0 e b x = smoothPolarEnd p hp e b x := by
  apply congrArg Subtype.val
  apply congrArg (BarAtlas.endFaceDiffeomorph p hp e)
  apply Subtype.ext
  change angular (aspect 0 _) _ = _
  rw [aspect_initial,angular_one]

/-- At each strict radial parameter the rounded end parametrization of the satellite boundary
model is a local diffeomorphism (X, lines 856–874). -/
theorem roundedPolarEnd_local (p : ℕ) (hp : Odd p) (s : I) (e b : Bool) (x : strictParameters) :
    IsLocalDiffeomorphAt cylinderModel (𝓡 2) ∞ (roundedPolarEnd p hp s e b) x :=
  (((planarEnd_local b x).comp (hg := (roundedEndDiff s).isLocalDiffeomorph _)).comp
    (hg := (BarAtlas.endFaceDiffeomorph p hp e).isLocalDiffeomorph _)).comp
    (hg := isLocalDiffeomorph_subtype_val _)

private theorem roundedPolarEnd_place (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (e b : Bool)
    (x : strictParameters) :
    (physicalAmbient p hp n s (smoothPolarHomeomorph p hp n b (polarEndParameter e b x)).val).val =
      physicalBar p hp (roundedPolarEnd p hp s e b x).val := by
  let z := (placementHomeomorph p hp n).symm
    (smoothPolarHomeomorph p hp n b (polarEndParameter e b x)).val
  have he : z.val = ((smoothHalfAnnulus b (polarEndParameter e b x).val.1).val,endpointHeight e) :=
    smoothPolarHomeomorph_placement p hp n b _
  let m := modelAmbient n s z
  have ht : endpointHeight e = 0 ∨ endpointHeight e = 1 := by cases e <;> simp [endpointHeight]
  have hm : m.val.2 = endpointHeight e := congrArg Prod.snd he
  let r : retainedFaces :=
    ⟨m.val, (ht.imp_left (hm.trans ·)).imp_right (fun h ↦ Or.inl (hm.trans h))⟩
  change physicalBar p hp (boundarySurface p hp (boundaryTwist n ⟨r.val,Or.inl r.property⟩)) = _
  rw [boundaryTwist_retained,boundarySurface_retained]
  apply congrArg (physicalBar p hp)
  apply congrArg (fromPants p hp)
  refine Prod.ext (Subtype.ext ?_) hm
  change (Circle.exp (fade ‖z.val.1.val‖ * turn n s z.val.2) : ℂ) *
      angular (aspect s ‖z.val.1.val‖) z.val.1.val =
    angular (aspect s ‖(planarEnd b x).val‖) (planarEnd b x).val
  rw [turn_end n s z.val.2 (by
    rw [show z.val.2 = endpointHeight e from congrArg Prod.snd he]
    exact ht)]
  simp only [mul_zero,Circle.exp_zero,Circle.coe_one,one_mul,he]
  rfl

attribute [local irreducible] radialPhysicalBoundary smoothPolarHomeomorph roundedPolarEnd
  normalizedEndPoint

/-- The marked boundary comparison restricts to local diffeomorphisms on the images of both
strict horizontal end cylinders at every rounding time in the model of the satellite marking
(X, lines 648–655 and 856–874). -/
theorem exists_intrinsicRadialStandardBoundary_end_local (p : ℕ) (hp : Odd p) (n : ℤ) :
    ∃ (E : Bool → PlaneDiff) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1), ∀ s : I,
      ∃ H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp),
        (∀ (i : Fin 2) (z : planarPants), physicalBar p hp (H (pantsInclusion i z)).val =
          (radialPhysicalBoundary p hp n s
            ((normalizedChart p hp n s (decide (i=1)) (E (decide (i=1)))).symm z.val)).val) ∧
        (∀ (r : Fin 3) (w : Circle), physicalBar p hp (H (markedCuff r w)).val =
          (threeCuffs p hp n s r (modelCuffPhase p hp n r w)).val) ∧
        (∀ x : Circle × ℝ, physicalBar p hp (H (cuffInclusion 2 x)).val =
          (radialPhysicalBoundary p hp n s (polarCollar p hp n s x)).val) ∧
        ∀ (i : Fin 2) (e : Bool) (x : strictParameters), let b := decide (i=1)
          let z := normalizedEndPoint (E b) (hE b).1 (hE b).2 e b x
          H (pantsInclusion i z) = roundedPolarEnd p hp s e b x ∧
            IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) (𝓡 2) ∞ (fun v ↦ H (pantsInclusion i v)) z := by
  obtain ⟨E,hE,h⟩ := exists_intrinsicRadialStandardBoundary p hp n
  refine ⟨E,hE,fun s ↦ ?_⟩
  obtain ⟨H,hp',hc,he⟩ := h s
  refine ⟨H,hp',hc,he,fun i e x ↦ ?_⟩
  let b := decide (i=1)
  let Z := normalizedEndPoint (E b) (hE b).1 (hE b).2 e b
  have hZ (y) : H (pantsInclusion i (Z y)) = roundedPolarEnd p hp s e b y := by
    apply Subtype.ext
    apply (physicalBar p hp).injective
    rw [hp']
    change (radialPhysicalBoundary p hp n s
      ((normalizedChart p hp n s b (E b)).symm (Z y).val)).val = _
    rw [normalizedChart_end_symm,radialPhysicalBoundary_polar]
    exact roundedPolarEnd_place p hp n s e b y
  refine ⟨hZ x,?_⟩
  have hcomp : (fun v ↦ H (pantsInclusion i v)) ∘ Z = roundedPolarEnd p hp s e b := funext hZ
  exact IsLocalDiffeomorphAt.of_comp_right (hcomp.symm ▸ roundedPolarEnd_local p hp s e b x)
    (normalizedEndPoint_local (E b) (hE b).1 (hE b).2 e b x)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
