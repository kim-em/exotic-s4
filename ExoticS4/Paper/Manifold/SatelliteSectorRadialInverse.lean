import ExoticS4.Paper.Manifold.SatelliteSectorSlitLimit

/-!
# Radial inverse of the external satellite sector

Remembering its logarithmic direction turns the explicit collapse into a homeomorphism
of closed annuli. Collapsed radius zero corresponds exactly to the physical slit.
-/

open Metric Set Topology

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open SectorCollapse

/-- Radial interval after blowing down the inner edge of the logarithmic bank. -/
abbrev CollapsedDepth := Icc (0:ℝ) (6/5)

private def magnitude (v : SectorRim) (r : ℝ) : ℝ := r * weight (r • v.val)

private theorem magnitude_cont : Continuous (fun q : SectorRim × ℝ ↦ magnitude q.1 q.2) :=
  continuous_snd.mul (weight_smooth.continuous.comp (continuous_snd.smul (continuous_subtypeVal.comp continuous_fst)))

private theorem magnitude_lo (v : SectorRim) : magnitude v 1 = 0 := by
  have h := (collapse_eq_zero v.val).2 (by simp)
  have hv : v.val ≠ 0 := by intro he; have ht := mem_sphere_zero_iff_norm.mp v.property; simp [he] at ht
  simp [magnitude, (smul_eq_zero.mp h).resolve_right hv]

private theorem magnitude_hi (v : SectorRim) : magnitude v (6/5) = 6/5 := by
  let x := (6/5:ℝ) • v.val
  have hn : ‖x‖ = 6/5 := by simp [x,norm_smul]
  have hc := congrArg norm (collapse_fixed x hn.ge)
  rw [collapse,norm_smul,Real.norm_of_nonneg (weight_nonneg x),hn,mul_comm] at hc
  exact hc

private theorem magnitude_strict (v : SectorRim) : StrictMonoOn (magnitude v) (Icc 1 (6/5)) := by
  intro a ha b _ hab
  have hnorm (t : ℝ) (ht : 0 ≤ t) : ‖t • v.val‖ = t := by simp [norm_smul,Real.norm_of_nonneg ht]
  rcases ha.1.eq_or_lt with he|hl
  · subst a
    rw [magnitude_lo]
    exact mul_pos (by linarith) ((weight_pos_iff _).2 (by rwa [hnorm b (by linarith)]))
  · exact ray_strict v.val (by linarith) hab (by rwa [hnorm a (by linarith)])

private def radial (v : SectorRim) (r : SectorDepth) : CollapsedDepth :=
  ⟨magnitude v r.val,by
    have h₀ := (magnitude_strict v).monotoneOn (a:=1) ⟨le_rfl,by norm_num⟩ r.property r.property.1
    have h₁ := (magnitude_strict v).monotoneOn r.property (b:=(6/5)) ⟨by norm_num,le_rfl⟩ r.property.2
    exact ⟨magnitude_lo v ▸ h₀,magnitude_hi v ▸ h₁⟩⟩

private theorem radial_surj (v : SectorRim) : Function.Surjective (radial v) := by
  intro y
  have hc : Continuous (magnitude v) :=
    continuous_id.mul (weight_smooth.continuous.comp (continuous_id.smul continuous_const))
  have hy : y.val ∈ Icc (magnitude v 1) (magnitude v (6/5)) := by
    rw [magnitude_lo,magnitude_hi]
    exact y.property
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 6/5) hc.continuousOn hy
  exact ⟨⟨r,hr⟩,Subtype.ext he⟩

/-- Read the collapsed logarithmic radius while retaining the complete physical direction.
The continuous inverse extends jointly all the way to the slit at radius zero. -/
def sectorRadialHomeomorph : SectorRim × SectorDepth ≃ₜ SectorRim × CollapsedDepth :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun q : SectorRim × SectorDepth ↦ (q.1,radial q.1 q.2)) ⟨by
      rintro ⟨v,r⟩ ⟨w,u⟩ he
      obtain rfl : v = w := congrArg Prod.fst he
      exact Prod.ext rfl (Subtype.ext ((magnitude_strict v).injOn r.property u.property
        (congrArg (fun z : SectorRim × CollapsedDepth ↦ z.2.val) he))),by
      rintro ⟨v,y⟩
      obtain ⟨r,hr⟩ := radial_surj v y
      exact ⟨(v,r),Prod.ext rfl hr⟩⟩)
    (continuous_fst.prodMk ((magnitude_cont.comp (continuous_fst.prodMk
      (continuous_subtypeVal.comp continuous_snd))).subtype_mk _))

theorem sectorRadialHomeomorph_apply (v : SectorRim) (r : SectorDepth) :
    (sectorRadialHomeomorph (v,r)).2.val = r.val * weight (r.val • v.val) := rfl

theorem sectorRadialHomeomorph_symm_fst (v : SectorRim) (r : CollapsedDepth) :
    (sectorRadialHomeomorph.symm (v,r)).1 = v := congrArg Prod.fst (sectorRadialHomeomorph.apply_symm_apply (v,r))

theorem sectorRadialHomeomorph_symm_zero (v : SectorRim) :
    sectorRadialHomeomorph.symm (v,⟨0,by norm_num⟩) = (v,⟨1,by norm_num⟩) := by
  apply sectorRadialHomeomorph.injective
  rw [sectorRadialHomeomorph.apply_symm_apply]
  exact Prod.ext rfl (Subtype.ext (magnitude_lo v).symm)

/-- Every strictly positive collapsed radius has a unique positive physical level with that
direction. Its coefficient in the logarithmic chart is the given collapsed radius. -/
theorem sectorRadialHomeomorph_symm_pos (v : SectorRim) (r : CollapsedDepth) (hr : 0 < r.val) :
    ∃ d : Ioc (1:ℝ) (6/5),
      sectorRadialHomeomorph.symm (v,r) = (v,⟨d.val,d.property.1.le,d.property.2⟩) ∧
      d.val * weight (d.val • v.val) = r.val := by
  rcases he : sectorRadialHomeomorph.symm (v,r) with ⟨w,d⟩
  have hw := sectorRadialHomeomorph_symm_fst v r
  rw [he] at hw
  change w = v at hw
  subst w
  have he' := sectorRadialHomeomorph.apply_symm_apply (v,r)
  rw [he] at he'
  have hrad := congrArg (fun z : SectorRim × CollapsedDepth ↦ z.2.val) he'
  change magnitude v d.val = r.val at hrad
  have hd : 1 < d.val := lt_of_le_of_ne d.property.1 (fun h ↦ by
    rw [← h,magnitude_lo] at hrad
    linarith)
  exact ⟨⟨d.val,hd,d.property.2⟩,rfl,hrad⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
