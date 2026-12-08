import ExoticS4.Paper.Manifold.CompanionCliffordCollar

/-!
# A transverse product for the actual companion curve

The marked slope coordinates extend radially off the whole Clifford torus.
The actual knot is the fiber over a single point of the transverse cylinder
in these coordinates. This supplies one exact ambient product for comparing
meridians near the companion and on either side of the splitting surface.
-/

open Set Topology
open scoped Real

noncomputable section

namespace ExoticS4.KnotBar.Satellite

/-- The phase and radius transverse to the marked companion fiber. -/
abbrev CompanionTransverse := Circle × Ioo (0 : ℝ) 1

/-- The single transverse point over which the actual curve lies. -/
abbrev companionCoreParameter : CompanionTransverse := (1, cliffordRadius)

/-- Full radial chart in marked fiber and transverse cylinder coordinates. -/
def companionTransverseChart (p : ℕ) (hp : Odd p) :
    (Circle × CompanionTransverse) ≃ₜ companionOffAxes :=
  (Homeomorph.prodAssoc Circle Circle (Ioo (0 : ℝ) 1)).symm.trans
    (((companionSlopeChange p hp).prodCongr (Homeomorph.refl _)).trans companionRadialChart)

theorem companionTransverseChart_coordinates (p : ℕ) (hp : Odd p) (z : Circle)
    (q : CompanionTransverse) :
    companionComplexCoordinates (companionTransverseChart p hp (z, q) : CompanionSphere) =
      ((q.2 : ℝ) • ((z ^ (2 : ℕ) * q.1⁻¹ : Circle) : ℂ),
        √(1 - (q.2 : ℝ) ^ 2) • ((z ^ p * q.1 ^ (-(p / 2 : ℕ) : ℤ) : Circle) : ℂ)) := by
  change companionComplexCoordinates
    (companionRadialChart (companionSlopeChange p hp (z, q.1), q.2) : CompanionSphere) = _
  rw [companionRadialChart_coordinates, companionSlopeChange_apply]

/-- The central transverse fiber is the original embedded companion, pointwise. -/
theorem companionTransverseChart_core (p : ℕ) (hp : Odd p) (z : Circle) :
    (companionTransverseChart p hp (z, companionCoreParameter) : CompanionSphere) =
      companionKnot p hp z := by
  change (companionRadialChart (companionSlopeChange p hp (z, 1), cliffordRadius) :
    CompanionSphere) = _
  rw [companionRadialChart_cliffordRadius, companionSlopeChange_one, cliffordPoint_knot]

theorem companionTransverseChart_mem_knot_iff (p : ℕ) (hp : Odd p) (z : Circle)
    (q : CompanionTransverse) :
    (companionTransverseChart p hp (z, q) : CompanionSphere) ∈ range (companionKnot p hp) ↔
      q = companionCoreParameter := by
  constructor
  · rintro ⟨w, hw⟩
    rw [← companionTransverseChart_core] at hw
    exact (congrArg Prod.snd ((companionTransverseChart p hp).injective (Subtype.ext hw))).symm
  · rintro rfl
    exact ⟨z, (companionTransverseChart_core p hp z).symm⟩

/-- The original parallel circles occur at the central radius in the very same chart. -/
theorem companionTransverseChart_annulus (p : ℕ) (hp : Odd p) (a : CompanionAnnulus) :
    (companionTransverseChart p hp (a.1, a.2.val, cliffordRadius) : CompanionSphere) =
      (companionAnnulusChart p hp a : CompanionSphere) := by
  change (companionRadialChart (companionSlopeChange p hp (a.1, a.2.val), cliffordRadius) :
    CompanionSphere) = _
  rw [companionRadialChart_cliffordRadius, companionSlopeChange_apply,
    companionAnnulusChart_fiber]

/-- The off-axis part of the actual knot complement is a circle times the punctured
transverse cylinder. -/
def companionPuncturedTransverseChart (p : ℕ) (hp : Odd p) :
    (Circle × {q : CompanionTransverse // q ≠ companionCoreParameter}) ≃ₜ
      {x : companionOffAxes // (x : CompanionSphere) ∉ range (companionKnot p hp)} := by
  let e :
      (Circle × {q : CompanionTransverse // q ≠ companionCoreParameter}) ≃ₜ
        {a : Circle × CompanionTransverse // a.2 ≠ companionCoreParameter} :=
    { toFun := fun a ↦ ⟨(a.1, a.2.val), a.2.property⟩
      invFun := fun a ↦ (a.val.1, ⟨a.val.2, a.property⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
      continuous_invFun := (continuous_fst.comp continuous_subtypeVal).prodMk
        ((continuous_snd.comp continuous_subtypeVal).subtype_mk _) }
  exact e.trans ((companionTransverseChart p hp).subtype fun a ↦
    (not_congr (companionTransverseChart_mem_knot_iff p hp a.1 a.2)).symm)

end ExoticS4.KnotBar.Satellite
