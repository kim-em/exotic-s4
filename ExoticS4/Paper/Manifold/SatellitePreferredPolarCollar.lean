import ExoticS4.Paper.Manifold.SatelliteSixLegMarking
import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Circle.Degree

/-!
# A polar collar centered pointwise on the preferred satellite perimeter

The two ambient mapping classes of the circle suffice to interpolate from the
complete four-edge parameter at the central level to a linear angular parameter
on the standard outer legs (X l.652–656, 864–883).
-/

open Set Topology TauCeti
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open DrilledTube SeparatingSlit CornerRounding

private def clock : C(ℝ, I) :=
  ⟨fun t ↦ ⟨1-min |t| 1, by constructor <;> grind [abs_nonneg t]⟩, by fun_prop⟩

private def angularSign (b : Bool) : Circle ≃ₜ Circle :=
  if b then Homeomorph.inv Circle else Homeomorph.refl Circle

private theorem linearize (e : Circle ≃ₜ Circle) :
    ∃ (b : Bool) (R : (Circle × ℝ) ≃ₜ (Circle × ℝ)), (∀ w, R (w,0) = (e w,0)) ∧
      ∀ (w : Circle) (t : ℝ), 1 ≤ |t| → R (w,t) = ((angularSign b) w,t) := by
  have h (b : Bool) (he : (QuotientGroup.mk e : AmbientMappingClassGroup Circle) = QuotientGroup.mk (angularSign b)) :
      ∃ (R : (Circle × ℝ) ≃ₜ (Circle × ℝ)), (∀ w, R (w,0) = (e w,0)) ∧
        ∀ (w : Circle) (t : ℝ), 1 ≤ |t| → R (w,t) = ((angularSign b) w,t) := by
    let g := angularSign b
    have h' : (QuotientGroup.mk (e / g) : AmbientMappingClassGroup Circle) = 1 := by
      change QuotientGroup.mk' _ (e / g) = 1
      rw [map_div]
      exact div_eq_one.mpr he
    obtain ⟨H,hH⟩ := mem_ambientIsotopicToIdSubgroup.mp ((QuotientGroup.eq_one_iff (e / g)).mp h')
    refine ⟨(g.prodCongr (Homeomorph.refl ℝ)).trans (H.reparamHomeomorph clock),?_,?_⟩
    · intro w
      change (H.toContinuousMap (clock 0,g w), (0:ℝ)) = _
      rw [show clock 0 = 1 from Subtype.ext (by norm_num [clock])]
      change (H.finalHomeomorph (g w), (0:ℝ)) = _
      rw [hH]
      change (e (g.symm (g w)), (0:ℝ)) = _
      rw [g.symm_apply_apply]
    · intro w t ht
      change (H.toContinuousMap (clock t,g w),t) = _
      rw [show clock t = 0 from Subtype.ext (by simp [clock,min_eq_right ht]),H.map_zero_left]
  obtain h₀|h₁ := Circle.eq_one_or_eq_mk_inv (QuotientGroup.mk e)
  · exact ⟨false,h false h₀⟩
  · exact ⟨true,h true h₁⟩

variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- The whole polar annulus has the original marked central parameter exactly and one
of the two ordinary angular directions at the signed standard circles. The choice of
direction works for all rounding times. -/
theorem exists_preferredPolarCollar :
    ∃ (flip : Bool) (C : I → OpenPartialHomeomorph (Circle × ℝ) (boundaryFaces p hp)),
      (∀ s, (C s).source = univ ∧ (C s).target = (polarCollar p hp n s).target) ∧
      (∀ s w, C s (w,0) = threeCuffs p hp n s 2 w) ∧
      ∀ (s : I) (b : Bool) (w : Circle),
        C s (w,if b then 1 else -1) =
          (roundedChart p hp n s b).symm (2*((if b == flip then w⁻¹ else w : Circle):ℂ)) := by
  obtain ⟨flip,R,h₀,h₁⟩ := linearize (perimeterPhase p hp n)
  refine ⟨flip,fun s ↦ R.toOpenPartialHomeomorph.trans (polarCollar p hp n s),?_,?_,?_⟩
  · intro s
    simp
  · intro s w
    change polarCollar p hp n s (R (w,0)) = _
    rw [h₀,polarCollar_zero,Homeomorph.symm_apply_apply]
    exact Subtype.ext (roundedSectorCollar_zero p hp n s w)
  · intro s b w
    let t : ℝ := if b then 1 else -1
    change polarCollar p hp n s (R (w,t)) = _
    rw [h₁ w t (by cases b <;> norm_num [t]),polarCollar_unit]
    cases b <;> cases flip <;> simp [angularSign]

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
