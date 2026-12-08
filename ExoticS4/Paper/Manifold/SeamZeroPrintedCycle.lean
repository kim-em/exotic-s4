import ExoticS4.Paper.Manifold.BarZeroThreeMarking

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

/-- The same seam-zero geometric collar with only its pants parameter
changed to the printed order. The circle and height parameters are fixed. -/
def seamZeroPrintedDomain : Domain ≃ₜ Domain :=
  (Homeomorph.refl Circle).prodCongr (seamZeroPantsCycle.prodCongr (Homeomorph.refl ℝ))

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

end ExoticS4.KnotBar
