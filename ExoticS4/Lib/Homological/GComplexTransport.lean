module

public import ExoticS4.Lib.Homological.GComplex

/-!
# Changing the presentation of a bigraded complex

A linear equivalence transports the differential, parity, and internal grading.
This is used to put the actual cyclic differential on a relative tensor quotient,
rather than changing its chain module by a definitional abbreviation (X:3980–3984).
-/

@[expose] public section

noncomputable section

namespace ExoticS4.GComplex

variable {k : Type} [CommRing k] (A : GComplex k)
  {M : Type} [AddCommGroup M] [Module k M] (e : A.V ≃ₗ[k] M)

/-- A linear equivalence preserves an internal bigrading. -/
theorem isInternal_map :
    DirectSum.IsInternal (fun p : ℤ × ℤ => (A.deg p.1 p.2).map e.toLinearMap) := by
  exact DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _ |>.2
    ⟨e.toLinearMap.iSupIndep_map e.injective A.isInternal.submodule_iSupIndep,
      by rw [← Submodule.map_iSup, A.isInternal.submodule_iSup_eq_top,
        Submodule.map_top, LinearMap.range_eq_top.2 e.surjective]⟩

/-- Transport a complex along an actual linear equivalence of chain modules. -/
def transport : GComplex k where
  V := M
  deg h q := (A.deg h q).map e.toLinearMap
  d := e.toLinearMap ∘ₗ A.d ∘ₗ e.symm.toLinearMap
  sgn := e.toLinearMap ∘ₗ A.sgn ∘ₗ e.symm.toLinearMap
  isInternal := isInternal_map A e
  d_sq := by
    exact LinearMap.ext fun x => by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply, LinearMap.zero_apply, map_zero] using
        congrArg e (LinearMap.congr_fun A.d_sq (e.symm x))
  d_deg h q x hx := by
    rcases hx with ⟨y, hy, rfl⟩;
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] using
      Submodule.mem_map_of_mem (f := e.toLinearMap) (A.d_deg h q y hy)
  sgn_deg h q x hx := by
    rcases hx with ⟨y, hy, rfl⟩;
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, map_zsmul] using congrArg e (A.sgn_deg h q y hy)

/-- The equivalence is a degree-preserving chain map to the transported complex. -/
def transportMap : Hom A (A.transport e) where
  f := e.toLinearMap
  comm := LinearMap.ext fun x =>
    congrArg (fun y => e (A.d y)) (e.symm_apply_apply x).symm
  deg_le _ _ _ hx := Submodule.mem_map_of_mem hx

/-- Its inverse is also a degree-preserving chain map. -/
def transportInv : Hom (A.transport e) A where
  f := e.symm.toLinearMap
  comm := LinearMap.ext fun x => e.symm_apply_apply (A.d (e.symm x))
  deg_le h q x hx := by
    rcases hx with ⟨y, hy, rfl⟩;
    change e.symm (e y) ∈ A.deg h q
    rw [e.symm_apply_apply]
    exact hy

end ExoticS4.GComplex
