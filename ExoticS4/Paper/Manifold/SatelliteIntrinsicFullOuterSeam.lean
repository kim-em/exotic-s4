import ExoticS4.Paper.Manifold.SatelliteIntrinsicOuterStrips

/-!
# The full native seam of each outer rim of the satellite bar

Paper X, §2.2, lines 652–656 and §2.4, lines 864–883 describe the boundary
marking and the pants product of the knot bar. In the compact bar model, the
endpoint chart restricts to boundary coordinates near the entire outer rim.
The meridian phase parametrizes the rim and the sign of the transverse
coordinate distinguishes the end pants from the exterior annulus.
-/

open TauCeti Set Topology TopologicalSpace Manifold
open scoped unitInterval Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas

open AnnulusEndpoint CornerRounding DrilledTube SeparatingSlit

/-- All meridian phases and the open signed depth interval on a native outer
seam (X l.652–656, 864–883). -/
def fullOuterSeamDomain : Opens (Circle × ℝ) :=
  ⟨{q | q.2 ∈ Ioo (-(1/8)) (1/8)},isOpen_Ioo.preimage continuous_snd⟩

private abbrev cyl := (𝓡 1).prod 𝓘(ℝ)

private def depth (q : fullOuterSeamDomain) : Band :=
  ⟨q.val.2,q.property.1.le,q.property.2.le⟩

private def nativeSeam (p : ℕ) (hp : Odd p) (e : Bool) (q : fullOuterSeamDomain) :
    Bar p hp :=
  AnnulusEndpoint.toBar p hp (boundaryBlock e q.val.1 (depth q))

open private boundaryBlock_chart nativeHeight native_inward
  from ExoticS4.Paper.Manifold.SatelliteCornerRounding
open private corner_zero annulus_end_boundary
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicBoundary

private theorem native_source (p : ℕ) (hp : Odd p) (e : Bool) (q : fullOuterSeamDomain) :
    nativeSeam p hp e q ∈ (typedChart p hp (some e)).source := by
  rw [typedChart_endpoint_source]
  apply mem_chart_of_bounds
  · change |min q.val.2 0| < 1 / 4
    rw [abs_lt]
    exact ⟨lt_min (by linarith [q.property.1]) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩
  · change |if e then 1 - nativeHeight e q.val.2 else nativeHeight e q.val.2| < 1 / 4
    rw [native_inward,abs_neg,abs_of_nonneg (le_max_right _ _)]
    exact max_lt (by linarith [q.property.2]) (by norm_num)

private def cornerValue (q : fullOuterSeamDomain) : CornerSpace := (q.val,0)

private theorem native_value (p : ℕ) (hp : Odd p) (e : Bool) (q : fullOuterSeamDomain) :
    typedChart p hp (some e) (nativeSeam p hp e q) = cornerValue q := by
  change smoothCornerCoordinates
    (chart p hp e (AnnulusEndpoint.toBar p hp (boundaryBlock e q.val.1 (depth q)))) = _
  rw [boundaryBlock_chart]
  rfl

/-- The full native outer seam as an actual point of the intrinsic boundary
(X l.652–656, 864–883). -/
def fullOuterSeamMap (p : ℕ) (hp : Odd p) (e : Bool) (q : fullOuterSeamDomain) :
    (𝓡∂ 3).boundary (Bar p hp) :=
  ⟨nativeSeam p hp e q,by
    change (𝓡∂ 3).IsBoundaryPoint (nativeSeam p hp e q)
    rw [(outer_local p hp (some e) (native_source p hp e q)).isBoundaryPoint_iff (by simp),
      corner_zero,native_value]
    rfl⟩

/-- The endpoint chart sends the seam parametrization to the given meridian
phase and signed depth, at zero boundary-normal coordinate
(X l.652–656, 864–883). -/
theorem fullOuterSeamMap_typedChart (p : ℕ) (hp : Odd p) (e : Bool)
    (q : fullOuterSeamDomain) :
    typedChart p hp (some e) (fullOuterSeamMap p hp e q).val = (q.val,0) :=
  native_value p hp e q

/-- Compact bar charts used for the full outer seam. -/
local instance fullOuterSeamBarCharts (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2+1)) (Bar p hp) := barChartedSpace p hp

/-- Smoothness of the compact bar atlas used in the full outer seam. -/
local instance fullOuterSeamBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2+1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced boundary manifold used in the full outer seam. -/
local instance fullOuterSeamBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private theorem native_smooth (p : ℕ) (hp : Odd p) (e : Bool) :
    ContMDiff cyl (𝓡∂ 3) ∞ (nativeSeam p hp e) := by
  let c := typedChart p hp (some e)
  have hc : ContMDiff cyl CornerModel ∞ cornerValue :=
    contMDiff_subtypeVal.prodMk contMDiff_const
  have he (q : fullOuterSeamDomain) : c.symm (cornerValue q) = nativeSeam p hp e q := by
    rw [← native_value p hp e q]
    exact c.left_inv (native_source p hp e q)
  have hcont : Continuous (nativeSeam p hp e) :=
    (c.continuousOn_symm.comp_continuous hc.continuous fun q ↦
      (native_value p hp e q) ▸ c.map_source (native_source p hp e q)).congr he
  intro q
  exact ((outer_local p hp (some e) (native_source p hp e q)).comp_contMDiffAt_iff
    hcont.continuousAt).mp ((hc.congr (native_value p hp e)).contMDiffAt)

private theorem coordProj_smooth (p : ℕ) (hp : Odd p) (e : Bool) (q : fullOuterSeamDomain) :
    ContMDiffAt (𝓡 2) cyl ∞
      (fun z : (𝓡∂ 3).boundary (Bar p hp) ↦ (typedChart p hp (some e) z.val).1)
      (fullOuterSeamMap p hp e q) := by
  let z := fullOuterSeamMap p hp e q
  have h := (outer_local p hp (some e) (native_source p hp e q)).contMDiffAt.comp z
    ((isImmersion_subtypeVal_boundary (n := 2) (k := ∞) (Bar p hp)).contMDiff.contMDiffAt)
  exact contMDiffAt_fst.comp z h

/-- The full signed seam is locally diffeomorphic to the intrinsic boundary at
every meridian phase, including zero depth (X l.652–656, 864–883). -/
theorem fullOuterSeamMap_local (p : ℕ) (hp : Odd p) (e : Bool) :
    IsLocalDiffeomorph cyl (𝓡 2) ∞ (fullOuterSeamMap p hp e) := by
  let f := fullOuterSeamMap p hp e
  let g (z : (𝓡∂ 3).boundary (Bar p hp)) := (typedChart p hp (some e) z.val).1
  have hf : ContMDiff cyl (𝓡 2) ∞ f :=
    contMDiff_iff_comp_subtypeVal_boundary.mpr (native_smooth p hp e)
  have hc : g ∘ f = (Subtype.val : fullOuterSeamDomain → Circle × ℝ) :=
    funext fun q ↦ congrArg Prod.fst (fullOuterSeamMap_typedChart p hp e q)
  intro q
  apply isLocalDiffeomorphAt_of_injective_mfderiv hf.contMDiffOn isOpen_univ
    (mem_univ q) BoundarylessManifold.isInteriorPoint (by simp) _ (by simp)
  have hd := mfderiv_comp q ((coordProj_smooth p hp e q).mdifferentiableAt (by simp))
    ((hf q).mdifferentiableAt (by simp))
  change mfderiv cyl cyl (g ∘ f) q = _ at hd
  rw [hc] at hd
  intro v w h
  have hv := isLocalDiffeomorph_subtype_val («I» := cyl) (n := ∞) q
  apply (hv.mfderivToContinuousLinearEquiv (by simp)).injective
  change mfderiv cyl cyl (Subtype.val : fullOuterSeamDomain → Circle × ℝ) q v =
    mfderiv cyl cyl (Subtype.val : fullOuterSeamDomain → Circle × ℝ) q w
  rw [hd]
  exact congrArg (mfderiv (𝓡 2) cyl g (f q)) h

/-- The actual open intrinsic region traced by the full outer seam chart
(X l.652–656, 864–883). -/
def fullOuterSeamImage (p : ℕ) (hp : Odd p) (e : Bool) :
    Opens ((𝓡∂ 3).boundary (Bar p hp)) := (fullOuterSeamMap_local p hp e).image

/-- The full signed seam is a diffeomorphism onto its open image
(X l.652–656, 864–883). -/
def fullOuterSeamDiffeomorph (p : ℕ) (hp : Odd p) (e : Bool) :
    fullOuterSeamDomain ≃ₘ⟮cyl,𝓡 2⟯ fullOuterSeamImage p hp e :=
  (fullOuterSeamMap_local p hp e).diffeomorphOfInjective fun a b h ↦
    Subtype.ext ((congrArg Prod.fst (fullOuterSeamMap_typedChart p hp e a)).symm.trans <|
      (congrArg (fun z : (𝓡∂ 3).boundary (Bar p hp) ↦
        (typedChart p hp (some e) z.val).1) h).trans
        (congrArg Prod.fst (fullOuterSeamMap_typedChart p hp e b)))

/-- The inverse of the full seam chart is the native angular and signed
depth projection of the existing endpoint chart (X l.652–656, 864–883). -/
theorem fullOuterSeamDiffeomorph_symm_val (p : ℕ) (hp : Odd p) (e : Bool)
    (z : fullOuterSeamImage p hp e) :
    ((fullOuterSeamDiffeomorph p hp e).symm z).val =
      (typedChart p hp (some e) z.val.val).1 := by
  let c := fullOuterSeamDiffeomorph p hp e
  have he : fullOuterSeamMap p hp e (c.symm z) = z.val :=
    congrArg Subtype.val (c.apply_symm_apply z)
  have h := fullOuterSeamMap_typedChart p hp e (c.symm z)
  rw [he] at h
  exact (congrArg Prod.fst h).symm

/-- The open image contains exactly the indicated boundary points in the existing
endpoint chart with signed depth in the prescribed interval
(X l.652–656, 864–883). -/
theorem mem_fullOuterSeamImage_iff (p : ℕ) (hp : Odd p) (e : Bool)
    (z : (𝓡∂ 3).boundary (Bar p hp)) :
    z ∈ fullOuterSeamImage p hp e ↔
      z.val ∈ (typedChart p hp (some e)).source ∧
        (typedChart p hp (some e) z.val).1 ∈ fullOuterSeamDomain ∧
        (typedChart p hp (some e) z.val).2 = 0 := by
  let c := typedChart p hp (some e)
  constructor
  · rintro ⟨q,rfl⟩
    refine ⟨native_source p hp e q,?_⟩
    rw [fullOuterSeamMap_typedChart]
    exact ⟨q.property,rfl⟩
  · rintro ⟨hs,hq,hz⟩
    let q : fullOuterSeamDomain := ⟨(c z.val).1,hq⟩
    refine ⟨q,Subtype.ext (c.injOn (native_source p hp e q) hs ?_)⟩
    change typedChart p hp (some e) (fullOuterSeamMap p hp e q).val = c z.val
    rw [fullOuterSeamMap_typedChart]
    exact Prod.ext rfl hz.symm

/-- The native planar point on the end side of a full outer seam
(X l.652–656, 864–883). -/
def fullOuterSeamPantsPoint (e : Bool) (q : fullOuterSeamDomain) : Pants :=
  pantsPoint (boundaryBlock e q.val.1 (depth q))

/-- Given a full outer seam point of nonpositive signed depth, its native end-plane radius is
two plus the signed depth at every meridian angle (X l.652–656, 864–883). -/
theorem fullOuterSeamPantsPoint_coe (e : Bool) (q : fullOuterSeamDomain)
    (hd : q.val.2 ≤ 0) :
    (fullOuterSeamPantsPoint e q : ℂ) = ((2 + q.val.2 : ℝ) : ℂ) * (q.val.1 : ℂ) := by
  let b := boundaryBlock e q.val.1 (depth q)
  have he : normal b = q.val.2 := min_eq_left hd
  change (pantsPoint b : ℂ) = _
  rw [pantsPoint_eq_of_nonpos b (he.symm ▸ hd),he]
  rfl

/-- Given a full outer seam point of nonpositive signed depth, `fullOuterSeamMap` agrees with the
original horizontal end in its native planar and height coordinates (X l.652–656, 864–883). -/
theorem fullOuterSeamMap_end (p : ℕ) (hp : Odd p) (e : Bool)
    (q : fullOuterSeamDomain) (hd : q.val.2 ≤ 0) :
    (fullOuterSeamMap p hp e q).val =
      fromPants p hp (fullOuterSeamPantsPoint e q,endpointHeight e) :=
  pants_end p hp e q.val.1 (depth q) hd

/-- Given a full outer seam point of nonnegative signed depth, define its native complementary
longitude height (X l.652–656, 864–883). -/
def fullOuterSeamWallHeight (e : Bool) (q : fullOuterSeamDomain) (hd : 0 ≤ q.val.2) : I :=
  CornerRounding.wallParam e (depth q) hd

/-- Given a full outer seam point of nonnegative signed depth, the signed native depth determines
the wall height measured from the chosen endpoint (X l.652–656, 864–883). -/
theorem fullOuterSeamWallHeight_val (e : Bool) (q : fullOuterSeamDomain) (hd : 0 ≤ q.val.2) :
    (fullOuterSeamWallHeight e q hd).val =
      if e then 1 - q.val.2 / (2 * Real.pi - 1) else q.val.2 / (2 * Real.pi - 1) := by
  cases e <;> rfl

/-- Given a full outer seam point of nonnegative signed depth, `fullOuterSeamMap` agrees with the
original exterior annulus at its native meridian phase and longitude height
(X l.652–656, 864–883). -/
theorem fullOuterSeamMap_wall (p : ℕ) (hp : Odd p) (e : Bool)
    (q : fullOuterSeamDomain) (hd : 0 ≤ q.val.2) :
    (fullOuterSeamMap p hp e q).val =
      outsideAnnulus p hp (q.val.1,fullOuterSeamWallHeight e q hd) :=
  outer_end p hp e q.val.1 (depth q) hd

/-- The intrinsic outer rim where the chosen native end joins the exterior
annulus (X l.652–656, 864–883). -/
def fullOuterSeamRim (p : ℕ) (hp : Odd p) (e : Bool) (w : Circle) :
    (𝓡∂ 3).boundary (Bar p hp) :=
  ⟨fromPants p hp (pantsAnnulus (w,endpointHeight e)),annulus_end_boundary p hp e w⟩

/-- Every phase of the actual joining rim is the corresponding point of
the full chart at zero depth (X l.652–656, 864–883). -/
theorem fullOuterSeamMap_zero (p : ℕ) (hp : Odd p) (e : Bool) (w : Circle) :
    fullOuterSeamMap p hp e ⟨(w,0),by norm_num [fullOuterSeamDomain]⟩ =
      fullOuterSeamRim p hp e w := by
  let q : fullOuterSeamDomain := ⟨(w,0),by norm_num [fullOuterSeamDomain]⟩
  apply Subtype.ext
  rw [fullOuterSeamMap_end p hp e q (le_refl 0)]
  apply congrArg (fromPants p hp)
  refine Prod.ext (Subtype.ext ?_) rfl
  change (fullOuterSeamPantsPoint e q : ℂ) = 2 * (w : ℂ)
  rw [fullOuterSeamPantsPoint_coe e q (le_refl 0)]
  norm_num [q]

/-- The chart's open image covers the entire native outer rim at the chosen
end (X l.652–656, 864–883). -/
theorem range_fullOuterSeamRim_subset (p : ℕ) (hp : Odd p) (e : Bool) :
    range (fullOuterSeamRim p hp e) ⊆ fullOuterSeamImage p hp e := by
  rintro _ ⟨w,rfl⟩
  exact ⟨⟨(w,0),by norm_num [fullOuterSeamDomain]⟩,fullOuterSeamMap_zero p hp e w⟩

/-- The rounded chord strip uses the prescribed meridian graph as the
angular coordinate of the full seam chart (X l.652–656, 864–883). -/
def outerStripInFullSeam (e b : Bool) (n : ℤ) (q : outerStrip) : fullOuterSeamDomain :=
  ⟨(Circle.exp (polar 1 e b n q.val.1 q.val.2),q.val.2),q.property.2⟩

/-- The rounded chord strip is the restriction of the full
seam chart to its native meridian graph (X l.652–656, 864–883). -/
theorem fullOuterSeamMap_outerStrip (p : ℕ) (hp : Odd p) (e b : Bool) (n : ℤ)
    (q : outerStrip) :
    fullOuterSeamMap p hp e (outerStripInFullSeam e b n q) = outerStripMap p hp e b n q :=
  Subtype.ext rfl

open private angular angular_norm stretch_real_mul aspect aspect_pos fade move turn turn_end
  ambient_placed placed_end wallQ wall_moved wall_placed
  from ExoticS4.Paper.Manifold.SatelliteRoundedCuff

/-- The native meridian phase obtained by rounding the original planar end
at the prescribed radius and angle (X l.652–656, 864–883). -/
def fullOuterSeamEndPhase (s : I) (q : fullOuterSeamDomain) : Circle :=
  ⟨angular (aspect s (2 + q.val.2)) (q.val.1 : ℂ),
    mem_sphere_zero_iff_norm.mpr
      ((angular_norm (aspect_pos s _) _).trans (Circle.norm_coe _))⟩

private theorem angular_scale (k : ℝ) (w : ℂ) {r : ℝ} (hr : 0 < r) :
    angular k ((r : ℂ) * w) = (r : ℂ) * angular k w := by
  unfold angular
  simp only [stretch_real_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
  rw [mul_div_mul_left _ _ hr.ne']
  ring

private theorem endpoint_zero_or_one (e : Bool) :
    endpointHeight e = 0 ∨ endpointHeight e = 1 := by cases e <;> simp [endpointHeight]

/-- Given a full outer seam point of nonpositive signed depth, the unrounded end-plane placement
after physical rounding uses the adjusted native meridian phase in the full chart
(X l.652–656, 864–883). -/
theorem fullOuterSeamMap_end_rounded (p : ℕ) (hp : Odd p) (e : Bool) (n : ℤ) (s : I)
    (q : fullOuterSeamDomain) (hd : q.val.2 ≤ 0) :
    let q' : fullOuterSeamDomain := ⟨(fullOuterSeamEndPhase s q,q.val.2),q.property⟩
    physicalBar p hp (fullOuterSeamMap p hp e q').val =
      (physicalAmbient p hp n s
        (endPantsOnBoundary p hp (endpointHeight e) (endpoint_zero_or_one e)
          (fullOuterSeamPantsPoint e q))).val := by
  let q' : fullOuterSeamDomain := ⟨(fullOuterSeamEndPhase s q,q.val.2),q.property⟩
  let t := endpointHeight e
  have ht := endpoint_zero_or_one e
  let a (v : fullOuterSeamDomain) : pantsProductBoundary :=
    ⟨(fullOuterSeamPantsPoint e v,t),Or.inl (ht.imp_right Or.inl)⟩
  have he : modelAmbient n s (a q) = a q' := by
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
    change move n s t (fullOuterSeamPantsPoint e q : ℂ) = (fullOuterSeamPantsPoint e q' : ℂ)
    rw [fullOuterSeamPantsPoint_coe e q hd,fullOuterSeamPantsPoint_coe e q' hd]
    have hr : 0 < 2 + q.val.2 := by linarith [q.property.1]
    unfold move
    rw [turn_end n s t ht,mul_zero,Circle.exp_zero,Circle.coe_one,one_mul,
      norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,Circle.norm_coe,mul_one,
      angular_scale _ _ hr]
    rfl
  change physicalBar p hp (fullOuterSeamMap p hp e q').val =
    (physicalAmbient p hp n s (endPantsOnBoundary p hp t ht (fullOuterSeamPantsPoint e q))).val
  rw [← placed_end p hp n _ t ht,ambient_placed]
  change physicalBar p hp (fullOuterSeamMap p hp e q').val =
    (placementHomeomorph p hp n (modelAmbient n s (a q))).val
  rw [he,fullOuterSeamMap_end p hp e q' hd]
  exact (congrArg Subtype.val (placed_end p hp n (fullOuterSeamPantsPoint e q') t ht)).symm

/-- The exact native wall phase includes the physical corner turn and the
original winding along the complementary annulus (X l.652–656, 864–883). -/
def fullOuterSeamWallPhase (n : ℤ) (s : I) (w : Circle) (t : I) : Circle :=
  Circle.exp (n * (2 * Real.pi) * (1 - t.val)) * (Circle.exp (turn n s t) * w)

/-- Given a full outer seam point of nonnegative signed depth, the rounded, wound exterior
placement at arbitrary original meridian phase equals the full chart at its adjusted native phase
and signed depth (X l.652–656, 864–883). -/
theorem fullOuterSeamMap_wall_rounded (p : ℕ) (hp : Odd p) (e : Bool) (n : ℤ) (s : I)
    (q : fullOuterSeamDomain) (hd : 0 ≤ q.val.2) :
    let t := fullOuterSeamWallHeight e q hd
    let q' : fullOuterSeamDomain := ⟨(fullOuterSeamWallPhase n s q.val.1 t,q.val.2),q.property⟩
    physicalBar p hp (fullOuterSeamMap p hp e q').val =
      (physicalAmbient p hp n s
        (placementHomeomorph p hp n ⟨pantsAnnulus (q.val.1,t),Or.inr ⟨_,rfl⟩⟩)).val := by
  let t := fullOuterSeamWallHeight e q hd
  let q' : fullOuterSeamDomain := ⟨(fullOuterSeamWallPhase n s q.val.1 t,q.val.2),q.property⟩
  change physicalBar p hp (fullOuterSeamMap p hp e q').val =
    (physicalAmbient p hp n s (placementHomeomorph p hp n (wallQ q.val.1 t))).val
  rw [ambient_placed,wall_moved,wall_placed,fullOuterSeamMap_wall p hp e q' hd]
  rfl

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
