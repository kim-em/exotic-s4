import ExoticS4.Paper.Manifold.BarZeroThreeMarking
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.Orientation.Sign
import TauCeti.Geometry.Manifold.Orientation.Sphere

/-!
# The printed-order pants coordinate at seam zero

The holomorphic cycle on the punctured plane sends the three normalized
punctures to infinity, zero and one in the native coordinate. These are
the physical labels 0:3, 0:6 and 0:5 of the first pants of bar 03. We
compute its action on both winding numbers and use its inverse to
parametrize the original seam-zero collar (X l.589–605, 640–648).
-/

set_option autoImplicit false

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

open BarPantsCollar

attribute [local instance] finrank_real_complex_fact'

private def flipPoint (z : pants) : pants :=
  ⟨1 - z.val,sub_ne_zero.mpr z.property.2.symm,fun h ↦ z.property.1 (by linear_combination -h)⟩

private def flip : pants ≃ₜ pants where
  toFun := flipPoint
  invFun := flipPoint
  left_inv z := Subtype.ext (by change 1-(1-z.val) = _; ring)
  right_inv z := Subtype.ext (by change 1-(1-z.val) = _; ring)
  continuous_toFun := (continuous_const.sub continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_const.sub continuous_subtypeVal).subtype_mk _

private theorem flip_smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ flip := by
  have hc : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (fun z : pants ↦ 1 - (z : ℂ)) :=
    contMDiff_const.sub contMDiff_subtypeVal
  have hm (z : pants) : (flip z : ℂ) ∈ pantsInclusion.target := by
    rw [pantsInclusion, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact (flip z).property
  refine (pantsInclusion_symm_smooth.comp_contMDiff hc hm).congr (fun z ↦ ?_)
  exact (pantsInclusion.left_inv (by simp [pantsInclusion] : flip z ∈ pantsInclusion.source)).symm

/-- Smooth printed-order change from normalized bar-03 pants to the native
seam-zero pants. It is the cycle `z ↦ (z−1)/z`. -/
def seamZeroPantsCycle : pants ≃ₜ pants := flip.trans barZeroThreePantsSwap

theorem seamZeroPantsCycle_apply (z : pants) : (seamZeroPantsCycle z : ℂ) = (z.val-1)/z.val := by
  change (1-z.val)/(1-z.val-1) = _
  rw [show 1-z.val-1 = -z.val by ring,div_neg]
  ring

theorem seamZeroPantsCycle_symm_apply (z : pants) : (seamZeroPantsCycle.symm z : ℂ) = 1/(1-z.val) := by
  change 1-z.val/(z.val-1) = _
  field_simp [sub_ne_zero.mpr z.property.2, sub_ne_zero.mpr z.property.2.symm]
  ring

theorem seamZeroPantsCycle_smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ seamZeroPantsCycle :=
  barZeroThreePantsSwap_smooth.comp flip_smooth

theorem seamZeroPantsCycle_symm_smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ seamZeroPantsCycle.symm :=
  flip_smooth.comp barZeroThreePantsSwap_smooth

private theorem cycle_sub_one (z : pants) : (seamZeroPantsCycle z : ℂ)-1 = -1/z.val := by
  rw [seamZeroPantsCycle_apply]
  field_simp [z.property.1]
  ring

private theorem cycle_phases (z : pants) :
    let B := basePuncturePhase 0 (.inl rfl)
    let C := basePuncturePhase 1 (.inr rfl)
    B (seamZeroPantsCycle z) = C z / B z ∧ C (seamZeroPantsCycle z) = (-1 : Circle) / B z := by
  constructor
  · apply Circle.ext
    change PantsShear.phase ((seamZeroPantsCycle z : ℂ)-0) = PantsShear.phase (z.val-1) / PantsShear.phase (z.val-0)
    rw [sub_zero,sub_zero,seamZeroPantsCycle_apply,PantsShear.phase_div]
  · apply Circle.ext
    change PantsShear.phase ((seamZeroPantsCycle z : ℂ)-1) = -1 / PantsShear.phase (z.val-0)
    rw [sub_zero,cycle_sub_one,PantsShear.phase_div]
    simp [PantsShear.phase]

/-- Winding numbers about zero and one transform as `(m,n) ↦ (n−m,−m)`.
The positive normalized exterior leg therefore maps to the native leg at one. -/
theorem seamZeroPantsCycle_degrees {z : pants} (γ : Path z z) :
    let δ := γ.map seamZeroPantsCycle.continuous
    let B := basePuncturePhase 0 (.inl rfl)
    let C := basePuncturePhase 1 (.inr rfl)
    Circle.degree (δ.map B.continuous) = Circle.degree (γ.map C.continuous) - Circle.degree (γ.map B.continuous) ∧
    Circle.degree (δ.map C.continuous) = -Circle.degree (γ.map B.continuous) := by
  intro δ B C
  have hb : Circle.degree (δ.map B.continuous) =
      Circle.degree ((γ.map C.continuous).mul (γ.map B.continuous).inv) := by
    apply Circle.degree_congr
    intro t
    exact (cycle_phases (γ t)).1.trans (div_eq_mul_inv _ _)
  have hc : Circle.degree (δ.map C.continuous) =
      Circle.degree ((Path.refl (-1 : Circle)).mul (γ.map B.continuous).inv) := by
    apply Circle.degree_congr
    intro t
    exact (cycle_phases (γ t)).2.trans (div_eq_mul_inv _ _)
  rw [hb,hc,Circle.degree_mul,Circle.degree_mul,Circle.degree_inv,Circle.degree_refl,zero_add]
  exact ⟨(sub_eq_add_neg _ _).symm,rfl⟩

private theorem multiplier_eq_phases (a b : ℤ) (z : pants) :
    multiplier a b z = (basePuncturePhase 0 (.inl rfl) z)^a * (basePuncturePhase 1 (.inr rfl) z)^b := by
  apply Circle.ext
  change PantsShear.phase z.val ^ a * PantsShear.phase (z.val - 1) ^ b =
    PantsShear.phase (z.val-0) ^ a * PantsShear.phase (z.val-1) ^ b
  rw [sub_zero]

/-- Pulling a native fiber shear through the cycle changes the two exponents
to `(−a−b,a)` and contributes the constant fiber rotation `(-1)^b`. -/
theorem seamZeroPantsCycle_multiplier (a b : ℤ) (z : pants) :
    multiplier a b (seamZeroPantsCycle z) = (-1 : Circle)^b * multiplier (-a-b) a z := by
  rw [multiplier_eq_phases,multiplier_eq_phases,(cycle_phases z).1,(cycle_phases z).2]
  simp only [zpow_sub, zpow_neg, div_eq_mul_inv, mul_zpow, inv_zpow]
  ac_rfl

/-- The old attachment's multiplier, evaluated along a printed leg, has
the degrees of the pulled-back shear. The pointwise constant rotation has
degree zero (X l.597–605, 633–648). -/
theorem degree_cycledLegMultiplier (a b : ℤ) (r : Fin 3) :
    Circle.degree (((legLoop r).map seamZeroPantsCycle.continuous).map
      (multiplier_smooth a b).continuous) = PantsShear.boundaryExponent (-a - b) a r :=
  (Circle.degree_congr _ ((Path.refl ((-1 : Circle) ^ b)).mul (legMultiplierLoop (-a - b) a r))
    (fun t ↦ seamZeroPantsCycle_multiplier a b (legLoop r t))).trans
    (by rw [Circle.degree_mul, Circle.degree_refl, zero_add, degree_legMultiplierLoop])

/-- The three positive printed legs have native winding pairs
`(-1,-1), (1,0), (0,1)`. The two multipliers here are the phases about
the two finite punctures (X l.597–605, 633–648). -/
theorem seamZeroPantsCycle_leg_degrees (r : Fin 3) :
    let γ := (legLoop r).map seamZeroPantsCycle.continuous
    (Circle.degree (γ.map (multiplier_smooth 1 0).continuous),
     Circle.degree (γ.map (multiplier_smooth 0 1).continuous)) =
      (![(-1, -1), (1, 0), (0, 1)] : Fin 3 → ℤ × ℤ) r := by
  simp only [degree_cycledLegMultiplier]
  fin_cases r <;> norm_num [PantsShear.boundaryExponent]

/-- The same seam-zero geometric collar with only its pants parameter
changed to the printed order. The circle and height parameters are fixed. -/
def seamZeroPrintedDomain : Domain ≃ₜ Domain :=
  (Homeomorph.refl Circle).prodCongr (seamZeroPantsCycle.prodCongr (Homeomorph.refl ℝ))

/-- On an arbitrary fiber winding above a positive printed leg, the old
attachment adds the pulled-back shear degree. The printed attachment adds
`boundaryExponent a b r` by `degree_shear_section`
(X l.597–605, 633–648). -/
theorem degree_shear_cycled_section {u : Circle} (α : Path u u) (a b : ℤ)
    (r : Fin 3) (s : ℝ) :
    Circle.degree ((((sectionLoop α r s).map seamZeroPrintedDomain.continuous).map
        (shear_smooth a b).continuous).map continuous_fst) =
      Circle.degree α + PantsShear.boundaryExponent (-a - b) a r :=
  (Circle.degree_congr _ (α.mul (((legLoop r).map seamZeroPantsCycle.continuous).map
    (multiplier_smooth a b).continuous)) (fun _ ↦ rfl)).trans
    (by rw [Circle.degree_mul, degree_cycledLegMultiplier])

/-- Both directions of the parameter change are smooth, including the fixed normal circle and height. -/
theorem seamZeroPrintedDomain_smooth :
    ContMDiff model model ∞ seamZeroPrintedDomain ∧ ContMDiff model model ∞ seamZeroPrintedDomain.symm := by
  have hf : ContMDiff model model ∞ seamZeroPrintedDomain :=
    contMDiff_fst.prodMk ((seamZeroPantsCycle_smooth.comp (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd))
  have hi : ContMDiff model model ∞ seamZeroPrintedDomain.symm :=
    contMDiff_fst.prodMk ((seamZeroPantsCycle_symm_smooth.comp (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd))
  exact ⟨hf,hi⟩

private def seamZeroPantsCycleBiholomorph : pants ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ pants where
  toEquiv := seamZeroPantsCycle.toEquiv
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff pants _).mp
    (ContMDiff.congr ((contMDiff_subtypeVal.sub contMDiff_const).div₀ contMDiff_subtypeVal
      (fun z : pants ↦ z.property.1)) seamZeroPantsCycle_apply)
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff pants _).mp
    (ContMDiff.congr (contMDiff_const.div₀ (contMDiff_const.sub contMDiff_subtypeVal)
      (fun z : pants ↦ sub_ne_zero.mpr z.property.2.symm)) seamZeroPantsCycle_symm_apply)

open TauCeti.Manifold.Orientation in
/-- The printed collar change preserves the product orientation. The pants
change is biholomorphic, and the fiber and normal height directions are
fixed (X l.633–648). -/
theorem seamZeroPrintedDomain_preserving (p : Domain) :
    let o := Complex.orientation.sphereOrientation.prod
      ((TauCeti.complexManifoldOrientation ℂ pants).prod real)
    IsOrientationPreservingAt o o seamZeroPrintedDomain p := by
  let o := TauCeti.complexManifoldOrientation ℂ pants
  have h : IsOrientationPreservingAt o o seamZeroPantsCycle p.2.1 :=
    seamZeroPantsCycleBiholomorph.isOrientationPreservingAt_complexManifoldOrientation ∞ p.2.1
  exact (isOrientationPreservingAt_id Complex.orientation.sphereOrientation p.1).prodMap
    (h.prodMap (isOrientationPreservingAt_id real p.2.2))

/-- The receiving collar in the new coordinates. -/
def seamZeroPrintedCollar : OpenPartialHomeomorph Domain OSpace :=
  seamZeroPrintedDomain.toOpenPartialHomeomorph.trans seamZeroBarCollar

@[simp] theorem seamZeroPrintedCollar_source : seamZeroPrintedCollar.source = univ := by
  rw [seamZeroPrintedCollar,OpenPartialHomeomorph.trans_source,seamZeroBarCollar_source]
  simp

/-- The printed-order receiving collar and its inverse are smooth in the
original core atlas. -/
theorem seamZeroPrintedCollar_smooth :
    ContMDiff model 𝓘(ℝ,ℂ × ℂ) ∞ seamZeroPrintedCollar ∧
      ContMDiffOn 𝓘(ℝ,ℂ × ℂ) model ∞ seamZeroPrintedCollar.symm seamZeroPrintedCollar.target := by
  obtain ⟨hf,hi⟩ := seamZeroPrintedDomain_smooth
  have hsub : seamZeroPrintedCollar.target ⊆ seamZeroBarCollar.target := by
    intro x hx
    rw [seamZeroPrintedCollar,OpenPartialHomeomorph.trans_target] at hx
    exact hx.1
  simp only [seamZeroPrintedCollar, OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.coe_trans_symm]
  exact ⟨seamZeroBarCollar_smooth.1.comp hf,hi.comp_contMDiffOn (seamZeroBarCollar_smooth.2.mono hsub)⟩

/-- Returning a native parameter to normalized coordinates gives exactly
the same physical point in the filled corner. -/
theorem seamZeroPrintedCollar_symmDomain (p : Domain) :
    seamZeroPrintedCollar (seamZeroPrintedDomain.symm p) = seamZeroBarCollar p := by
  rw [seamZeroPrintedCollar,OpenPartialHomeomorph.trans_apply]
  exact congrArg seamZeroBarCollar (seamZeroPrintedDomain.apply_symm_apply p)

open TauCeti.Manifold.Orientation in
/-- In raw bar coordinates the printed seam-zero inverse attachment has
the orientation sign of the native collar at the corresponding physical
point, multiplied by the sign of the bar shear. The printed cycle contributes
no sign and fixes the normal coordinate (X l.633–648). -/
theorem seamZeroInverseAttachment_orientationSign
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ × ℂ) OSpace (Fin (1 + (2 * Module.finrank ℂ ℂ + 1))))
    (a b : ℤ) (p : Domain) :
    let q := Complex.orientation.sphereOrientation.prod
      ((TauCeti.complexManifoldOrientation ℂ pants).prod real)
    orientationSign q o (seamZeroPrintedCollar ∘ shear (-a) (-b)) p =
      orientationSign q o seamZeroBarCollar (seamZeroPrintedDomain (shear (-a) (-b) p)) *
        orientationSign q q (shear (-a) (-b)) p := by
  let _ : IsManifold model 1 Domain :=
    (show IsManifold model ∞ Domain from inferInstance).of_le (by simp)
  let _ : IsManifold 𝓘(ℝ, ℂ × ℂ) 1 OSpace :=
    (show IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ OSpace from inferInstance).of_le (by simp)
  let q := Complex.orientation.sphereOrientation.prod
    ((TauCeti.complexManifoldOrientation ℂ pants).prod real)
  let x := shear (-a) (-b) p
  have hs : MDifferentiableAt model model (shear (-a) (-b)) p :=
    (shear_smooth (-a) (-b)).mdifferentiableAt (by simp)
  have h₁ : MDifferentiableAt model 𝓘(ℝ, ℂ × ℂ) seamZeroPrintedCollar x :=
    seamZeroPrintedCollar_smooth.1.mdifferentiableAt (by simp)
  have h₂ (y : Domain) : MDifferentiableAt model 𝓘(ℝ, ℂ × ℂ) seamZeroBarCollar y :=
    seamZeroBarCollar_smooth.1.mdifferentiableAt (by simp)
  have hc : MDifferentiableAt model model seamZeroPrintedDomain x :=
    seamZeroPrintedDomain_smooth.1.mdifferentiableAt (by simp)
  have h : orientationSign q o seamZeroPrintedCollar x =
      orientationSign q o seamZeroBarCollar (seamZeroPrintedDomain x) :=
    calc
      _ = orientationSign q o seamZeroBarCollar (seamZeroPrintedDomain x) *
          orientationSign q q seamZeroPrintedDomain x :=
        orientationSign_comp (I := model) (J := model) (o' := q)
          (f := seamZeroPrintedDomain) (x := x) (h₂ _) hc
      _ = _ := by
        have hp : orientationSign q q seamZeroPrintedDomain x = 1 :=
          orientationSign_of_isOrientationPreservingAt (seamZeroPrintedDomain_preserving x)
        exact (congrArg (_ * ·) hp).trans (mul_one _)
  calc
    _ = orientationSign q o seamZeroPrintedCollar x * orientationSign q q (shear (-a) (-b)) p :=
      orientationSign_comp (I := model) (J := model) (o' := q) (f := shear (-a) (-b)) (x := p) h₁ hs
    _ = _ := congrArg (· * orientationSign q q (shear (-a) (-b)) p) h

end ExoticS4.KnotBar
