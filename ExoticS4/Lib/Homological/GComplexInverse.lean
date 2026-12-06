/-
Inverses of bijective bigraded chain maps.
Used for Route S K.0 bar reassociation (F l.214-216, 662-690).
-/
module

public import ExoticS4.Lib.Homological.Cohomology

/-!
# Inverses of bijective bigraded chain maps

A bijective degree-preserving chain map has a degree-preserving chain inverse.
The grading assertion follows by commuting the map with the canonical
homogeneous projections; no boundedness or coefficient-field assumption is used.
-/

@[expose] public section
namespace ExoticS4.GComplex
variable {k : Type} [CommRing k] {A B : GComplex k}

/-- A homogeneous chain map commutes with each homogeneous projection. -/
theorem Hom.proj_natural (φ : Hom A B) (p : ℤ × ℤ) :
    φ.f ∘ₗ A.proj p = B.proj p ∘ₗ φ.f := by
  refine A.hom_ext fun h q x hx => ?_
  by_cases hp : (h, q) = p
  · subst p
    exact (congrArg φ.f (A.proj_of_mem (h, q) hx)).trans
      (B.proj_of_mem (h, q) (φ.deg_le h q hx)).symm
  · exact (congrArg φ.f (A.proj_of_mem_ne hp hx)).trans
      ((map_zero φ.f).trans (B.proj_of_mem_ne hp (φ.deg_le h q hx)).symm)

/-- The inverse of a bijective bigraded chain map. -/
noncomputable def Hom.inverse (φ : Hom A B) (hφ : Function.Bijective φ.f) : Hom B A where
  f := (LinearEquiv.ofBijective φ.f hφ).symm.toLinearMap
  comm := by
    refine LinearMap.ext fun x => hφ.injective ?_
    let e := LinearEquiv.ofBijective φ.f hφ
    change φ.f (e.symm (B.d x)) = φ.f (A.d (e.symm x))
    exact (e.apply_symm_apply (B.d x)).trans
      ((congrArg B.d (e.apply_symm_apply x)).symm.trans (φ.comm_apply (e.symm x)).symm)
  deg_le h q x hx := by
    let e := LinearEquiv.ofBijective φ.f hφ
    have hproj : A.proj (h, q) (e.symm x) = e.symm x := by
      apply hφ.injective
      exact (LinearMap.congr_fun (φ.proj_natural (h, q)) (e.symm x)).trans
        ((congrArg (B.proj (h, q)) (e.apply_symm_apply x)).trans
          ((B.proj_of_mem (h, q) hx).trans (e.apply_symm_apply x).symm))
    exact (show e.symm x ∈ A.deg h q from hproj ▸ A.proj_mem (h, q) (e.symm x))

/-- The chain inverse is a left inverse on elements. -/
@[simp] theorem Hom.inverse_apply (φ : Hom A B) (hφ : Function.Bijective φ.f) (x : A.V) :
    (φ.inverse hφ).f (φ.f x) = x :=
  (LinearEquiv.ofBijective φ.f hφ).symm_apply_apply x

/-- The chain inverse is a right inverse on elements. -/
@[simp] theorem Hom.apply_inverse (φ : Hom A B) (hφ : Function.Bijective φ.f) (x : B.V) :
    φ.f ((φ.inverse hφ).f x) = x :=
  (LinearEquiv.ofBijective φ.f hφ).apply_symm_apply x

/-- The inverse chain map is a left inverse on cohomology. -/
theorem Hom.inverse_mapH_left (φ : Hom A B) (hφ : Function.Bijective φ.f) (ξ : A.H) :
    (φ.inverse hφ).mapH (φ.mapH ξ) = ξ := by
  rw [← Hom.mapH_comp,
    Hom.mapH_congr (ψ := Hom.id A) (φ.inverse_apply hφ), Hom.mapH_id]

/-- The inverse chain map is a right inverse on cohomology. -/
theorem Hom.inverse_mapH_right (φ : Hom A B) (hφ : Function.Bijective φ.f) (ξ : B.H) :
    φ.mapH ((φ.inverse hφ).mapH ξ) = ξ := by
  rw [← Hom.mapH_comp,
    Hom.mapH_congr (ψ := Hom.id B) (φ.apply_inverse hφ), Hom.mapH_id]

/-- A bijective bigraded chain map is a quasi-isomorphism over any commutative ring. -/
theorem Hom.quasiIso_of_bijective (φ : Hom A B) (hφ : Function.Bijective φ.f) : φ.QuasiIso :=
  ⟨Function.LeftInverse.injective (φ.inverse_mapH_left hφ),
    Function.RightInverse.surjective (φ.inverse_mapH_right hφ)⟩

end ExoticS4.GComplex
