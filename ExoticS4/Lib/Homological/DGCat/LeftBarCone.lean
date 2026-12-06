/-
The chain-level cone comparison for testing left modules (X l.253–258, 3808–3811).
-/
module

public import ExoticS4.Lib.Homological.DGCat.RightBarCone

/-!
# Left-module cones and the bar

The cone of the tested map is isomorphic to the test of the module cone.
The inclusion of the suspended summand is the odd coefficient map already
used to prove exactness of the bar.
-/

@[expose] public section

namespace ExoticS4.DGCat

open GComplex

variable {k : Type} [CommRing k] {C : DGCat k} {L L' : C.LeftModule}
variable (M : C.RightModule) (φ : L.Hom L')

/-- The chain isomorphism from the cone of the tested map to the bar of the
left-module cone (X l.253–258). -/
noncomputable def leftBarCone :
    GComplex.Hom (cone (barMap M φ)) (barTensor M (LeftModule.cone φ)) where
  f := LinearMap.coprod (barConeJ M φ) (barConeI M φ)
  comm := by
    refine LinearMap.ext fun ⟨x, y⟩ => ?_
    change (barConeJ M φ).coprod (barConeI M φ) ((cone (barMap M φ)).d (x, y)) =
      (barTensor M (LeftModule.cone φ)).d ((barConeJ M φ).coprod (barConeI M φ) (x, y))
    rw [cone_d_apply]
    change barConeJ M φ (-(barTensor M L).d x) +
        barConeI M φ ((barMap M φ).f x + (barTensor M L').d y) =
      (barTensor M (LeftModule.cone φ)).d (barConeJ M φ x + barConeI M φ y)
    simp only [map_add, map_neg, barConeI_d, eq_sub_of_add_eq (barConeJ_d M φ x)]
    abel
  deg_le h q p hp := by
    obtain ⟨x, y⟩ := p
    obtain ⟨hx, hy⟩ := (mem_cone_deg (barMap M φ)).1 hp
    change barConeJ M φ x + barConeI M φ y ∈ (barTensor M (LeftModule.cone φ)).deg h q
    exact add_mem (by simpa only [add_sub_cancel_right] using barConeJ_mem M φ hx)
      (barConeI_mem M φ hy)

/-- Testing a left-module cone gives exactly the cone of the tested map on
underlying chains (X l.253–258). -/
theorem leftBarCone_bijective : Function.Bijective (leftBarCone M φ).f := by
  constructor
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    change barConeJ M φ x₁ + barConeI M φ y₁ = barConeJ M φ x₂ + barConeI M φ y₂ at h
    have hx := congrArg (barConeP M φ) h
    simp only [map_add, barConeP_J, barConeP_I, add_zero] at hx
    subst x₂
    exact Prod.ext rfl
      ((Function.LeftInverse.injective (barConeQ_I M φ)) (add_left_cancel h))
  · intro z
    exact ⟨(barConeP M φ z, barConeQ M φ z), barCone_decomp M φ z⟩

/-- Testing preserves left-module cones up to a quasi-isomorphism (X l.253–258). -/
theorem leftBarCone_quasiIso : (leftBarCone M φ).QuasiIso :=
  (leftBarCone M φ).quasiIso_of_bijective (leftBarCone_bijective M φ)

end ExoticS4.DGCat
