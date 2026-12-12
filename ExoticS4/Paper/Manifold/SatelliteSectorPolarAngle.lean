import ExoticS4.Paper.Manifold.SatelliteSectorSignedBand
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# The external angle of an ordinary planar polar ray

The divided difference of the complex logarithm at one computes the limiting
direction in the logarithmic square. Complex conjugation of the reciprocal phase
is exactly the change of bank along the physical slit (X l.652–656, 864–883).
-/

open Filter Metric Set Topology NormedSpace
open scoped ComplexConjugate

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

private def angularLinear : ℂ ≃L[ℝ] (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z : ℂ ↦ (-z.im/aperture,-z.re/reach)
    invFun := fun x ↦ ⟨-reach*x.2,-aperture*x.1⟩
    left_inv := fun z ↦ by apply Complex.ext <;> dsimp <;> field_simp [aperture_pos.ne',reach_pos.ne']
    right_inv := fun x ↦ by apply Prod.ext <;> dsimp <;> field_simp [aperture_pos.ne',reach_pos.ne']
    map_add' := fun x y ↦ by apply Prod.ext <;> dsimp <;> ring
    map_smul' := fun r x ↦ by apply Prod.ext <;> dsimp <;> simp [Complex.mul_re,Complex.mul_im] <;> ring }

private theorem normalize_cont {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : V} (hx : x ≠ 0) : ContinuousAt (NormedSpace.normalize : V → V) x :=
  (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id

private theorem rim_ne (v : SectorRim) : v.val ≠ 0 := by
  intro h
  have hr := mem_sphere_zero_iff_norm.mp v.property
  simp [h] at hr

private theorem forward_ne (w : Circle) : angularLinear (w:ℂ) ≠ 0 :=
  angularLinear.map_ne_zero_iff.mpr (Circle.coe_ne_zero w)

private theorem back_ne (v : SectorRim) : angularLinear.symm v.val ≠ 0 :=
  angularLinear.symm.map_ne_zero_iff.mpr (rim_ne v)

/-- Ordinary reciprocal phases parametrize the entire limiting logarithmic perimeter. -/
def polarRim : Circle ≃ₜ SectorRim where
  toFun w := ⟨NormedSpace.normalize (angularLinear (w:ℂ)),mem_sphere_zero_iff_norm.mpr (norm_normalize (forward_ne w))⟩
  invFun v := ⟨NormedSpace.normalize (angularLinear.symm v.val),mem_sphere_zero_iff_norm.mpr (norm_normalize (back_ne v))⟩
  left_inv w := by
    apply Subtype.ext
    change NormedSpace.normalize (angularLinear.symm (‖angularLinear (w:ℂ)‖⁻¹ • angularLinear (w:ℂ))) = _
    rw [map_smul,angularLinear.symm_apply_apply,normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr (forward_ne w)))]
    exact normalize_eq_self_of_norm_eq_one (Circle.norm_coe w)
  right_inv v := by
    apply Subtype.ext
    change NormedSpace.normalize (angularLinear (‖angularLinear.symm v.val‖⁻¹ • angularLinear.symm v.val)) = _
    rw [map_smul,angularLinear.apply_symm_apply,normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr (back_ne v)))]
    exact normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp v.property)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro w
    have hc : ContinuousAt (fun z : Circle ↦ angularLinear (z:ℂ)) w := by fun_prop
    exact (normalize_cont (forward_ne w)).tendsto.comp hc.tendsto
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro v
    have hc : ContinuousAt (fun z : SectorRim ↦ angularLinear.symm z.val) v := by fun_prop
    exact (normalize_cont (back_ne v)).tendsto.comp hc.tendsto

theorem polarRim_apply (w : Circle) :
    (polarRim w).val = NormedSpace.normalize (-(w:ℂ).im/aperture, -(w:ℂ).re/reach) := rfl

theorem polarRim_symm_apply (v : SectorRim) :
    (polarRim.symm v : ℂ) = NormedSpace.normalize (⟨-reach*v.val.2,-aperture*v.val.1⟩ : ℂ) := rfl

/-- Reversing reciprocal phase gives precisely the reflected physical direction on the opposite bank. -/
theorem polarRim_inv (w : Circle) : polarRim w⁻¹ = reflectSector (polarRim w) := by
  apply Subtype.ext
  rw [polarRim_apply]
  change _ = (-((polarRim w).val).1,((polarRim w).val).2)
  rw [polarRim_apply,Circle.coe_inv_eq_conj]
  apply Prod.ext <;> simp [NormedSpace.normalize,Prod.norm_def,Complex.conj_im]
  ring

private def logFactor (r : ℝ) (w : Circle) : ℂ := (w:ℂ)*dslope Complex.log 1 (1-(r:ℂ)*(w:ℂ))

private theorem read_factor (r : ℝ) (w : Circle) :
    sectorRead (1-(r:ℂ)*(w:ℂ)) = r • angularLinear (logFactor r w) := by
  have h := sub_smul_dslope Complex.log 1 (1-(r:ℂ)*(w:ℂ))
  simp only [smul_eq_mul,Complex.log_one,sub_zero] at h
  have hh : Complex.log (1-(r:ℂ)*(w:ℂ)) = -((r:ℂ)*logFactor r w) := by
    rw [← h,logFactor]
    ring
  change ((Complex.log _).im/aperture,(Complex.log _).re/reach) = _
  rw [hh]
  apply Prod.ext <;> simp [logFactor,angularLinear] <;> ring

private theorem factor_tendsto {ι : Type*} {l : Filter ι} {r : ι → ℝ} {w : ι → Circle} {u : Circle}
    (hr : Tendsto r l (𝓝 0)) (hw : Tendsto w l (𝓝 u)) :
    Tendsto (fun i ↦ logFactor (r i) (w i)) l (𝓝 (u:ℂ)) := by
  have hcoe : Continuous (fun w : Circle ↦ (w:ℂ)) := by fun_prop
  have hc : Tendsto (fun i ↦ (w i:ℂ)) l (𝓝 (u:ℂ)) := hcoe.continuousAt.tendsto.comp hw
  have ht : Tendsto (fun i ↦ 1-(r i:ℂ)*(w i:ℂ)) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℂ))).sub ((Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul hc)
  have hd := (continuousAt_dslope_same.mpr (Complex.differentiableAt_log Complex.one_mem_slitPlane)).tendsto.comp ht
  simpa [logFactor,dslope_same,Complex.deriv_log Complex.one_mem_slitPlane] using hc.mul hd

/-- The collapsed logarithmic radius tends to zero as the planar point escapes to infinity. -/
theorem tendsto_sectorRead_polar {ι : Type*} {l : Filter ι} {r : ι → ℝ} {w : ι → Circle} {u : Circle}
    (hr : Tendsto r l (𝓝 0)) (hw : Tendsto w l (𝓝 u)) :
    Tendsto (fun i ↦ sectorRead (1-(r i:ℂ)*(w i:ℂ))) l (𝓝 0) := by
  have ht := hr.smul (angularLinear.continuous.continuousAt.tendsto.comp (factor_tendsto hr hw))
  simpa only [Function.comp_apply,read_factor,zero_smul] using ht

/-- The logarithmic coordinate determines every nonzero input to the principal logarithm. -/
theorem sectorRead_injOn : InjOn sectorRead ({0}ᶜ : Set ℂ) := by
  intro z hz z' hz' he
  have hi := congrArg Prod.fst he
  have hr := congrArg Prod.snd he
  change (Complex.log z).im/aperture = (Complex.log z').im/aperture at hi
  change (Complex.log z).re/reach = (Complex.log z').re/reach at hr
  have h := Complex.ext ((div_left_inj₀ reach_pos.ne').mp hr) ((div_left_inj₀ aperture_pos.ne').mp hi)
  simpa only [Complex.exp_log (show z ≠ 0 from hz), Complex.exp_log (show z' ≠ 0 from hz')] using congrArg Complex.exp h

/-- Along positive reciprocal radii tending to zero, the logarithmic angular direction of the
ordinary planar point tends jointly to the specified physical square-perimeter phase. -/
theorem tendsto_polarRim {ι : Type*} {l : Filter ι} {r : ι → ℝ} {w : ι → Circle} {u : Circle}
    (hr : Tendsto r l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < r i) (hw : Tendsto w l (𝓝 u)) :
    Tendsto (fun i ↦ NormedSpace.normalize (sectorRead (1-(r i:ℂ)*(w i:ℂ)))) l (𝓝 (polarRim u).val) := by
  have ht := (normalize_cont (forward_ne u)).tendsto.comp
    (angularLinear.continuous.continuousAt.tendsto.comp (factor_tendsto hr hw))
  apply ht.congr'
  filter_upwards [hpos] with i hi
  rw [read_factor,normalize_smul_of_pos hi]
  rfl

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
