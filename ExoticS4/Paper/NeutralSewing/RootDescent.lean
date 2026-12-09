module

public import ExoticS4.Lib.Homological.RootExtension
public import ExoticS4.Lib.Homological.GComplexInverse
public import ExoticS4.Paper.NeutralSewing.Projection

/-!
# Sign-invariant descent of the unrooted sewing

The rooted sewing adjoins one square root for each page cut and each polygon,
and the unrooted sewing is the part fixed by all of their sign changes
(X l.3052–3070; F l.3398–3416, 3469–3486). Here we prove the chain-level
descent. Let a complex `X` with sign chain maps be identified, compatibly with
the signs, with the root extension `S ⊗[k] C` of a complex `C`
(`MultiRootExt.complex`). If `2` is a unit, then `x ↦ 1 ⊗ x` is a bigraded
chain isomorphism from `C` onto the common sign invariants of `X`.

For a `RootedModel`, a `RootPresentation` records such an identification of the
full rooted direct sum, with one root for each page cut and each of the four
polygons. The unrooted chain model is then isomorphic to `C`
(`RootPresentation.descent_bijective`). Constructing the presentation from the
actual rooted coends is a geometric input and is not done here.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.NeutralSewing

open GComplex TensorProduct

variable {k S : Type} [CommRing k] [CommRing S] [Algebra k S] {ι : Type} [DecidableEq ι]
  {D : ι → k} (R : MultiRootExt k S D) (C : GComplex k)

section Presented

variable {X : GComplex k} (σ : ι → Hom X X) (φ : Hom X (R.complex C))
  (hφ : Function.Bijective φ.f) (hσ : ∀ j x, φ.f ((σ j).f x) = R.sign j (φ.f x))

/-- The original chains, placed in the sign invariants of a presented rooted
complex by `x ↦ φ⁻¹ (1 ⊗ x)` (X l.3052–3070). -/
def descentHom : Hom C (fixedSubcomplex σ).complex where
  f := ((φ.inverse hφ).f ∘ₗ (R.unitHom C).f).codRestrict (fixedSubcomplex σ).carrier
    fun x => (Submodule.mem_iInf _).mpr fun j => hφ.injective <| by
      change φ.f ((σ j).f ((φ.inverse hφ).f ((R.unitHom C).f x))) =
        φ.f ((φ.inverse hφ).f ((R.unitHom C).f x))
      rw [hσ, Hom.apply_inverse]
      exact R.sign_unitHom C j x
  comm := LinearMap.ext fun x => Subtype.ext <| by
    change (φ.inverse hφ).f ((R.unitHom C).f (C.d x)) =
      X.d ((φ.inverse hφ).f ((R.unitHom C).f x))
    rw [(R.unitHom C).comm_apply, (φ.inverse hφ).comm_apply]
  deg_le h q _ hx := (φ.inverse hφ).deg_le h q ((R.unitHom C).deg_le h q hx)

theorem descentHom_apply (x : C.V) :
    (fixedSubcomplex σ).incl.f ((descentHom R C σ φ hφ hσ).f x) =
      (φ.inverse hφ).f ((1 : S) ⊗ₜ[k] x) := rfl

theorem descentHom_apply_map (x : C.V) :
    φ.f ((fixedSubcomplex σ).incl.f ((descentHom R C σ φ hφ hσ).f x)) = (1 : S) ⊗ₜ[k] x := by
  rw [descentHom_apply, Hom.apply_inverse]

/-- **Sign-invariant descent** (X l.3052–3070; F l.3398–3416). With `2` a unit,
the original chains are exactly the common sign invariants. -/
theorem descentHom_bijective (h2 : IsUnit (2 : k)) :
    Function.Bijective (descentHom R C σ φ hφ hσ).f := by
  refine ⟨fun x y hxy => R.unitHom_injective C ?_, fun y => ?_⟩
  · have := congrArg (fun z => φ.f ((fixedSubcomplex σ).incl.f z)) hxy
    rwa [descentHom_apply_map, descentHom_apply_map] at this
  · have hy : (fixedSubcomplex σ).incl.f y ∈ (fixedSubcomplex σ).carrier := y.property
    have hfix : ∀ j, (R.signHom C j).f (φ.f ((fixedSubcomplex σ).incl.f y)) =
        φ.f ((fixedSubcomplex σ).incl.f y) := fun j => by
      rw [MultiRootExt.signHom_apply, ← hσ]
      exact congrArg φ.f ((Submodule.mem_iInf _).mp hy j)
    obtain ⟨x, hx⟩ := (R.forall_signHom_iff C h2 _).mp hfix
    refine ⟨x, Subtype.ext ?_⟩
    change (fixedSubcomplex σ).incl.f ((descentHom R C σ φ hφ hσ).f x) =
      (fixedSubcomplex σ).incl.f y
    rw [descentHom_apply, ← MultiRootExt.unitHom_apply, hx, Hom.inverse_apply]

/-- The descent is a quasi-isomorphism. -/
theorem descentHom_quasiIso (h2 : IsUnit (2 : k)) : (descentHom R C σ φ hφ hσ).QuasiIso :=
  Hom.quasiIso_of_bijective _ (descentHom_bijective R C σ φ hφ hσ h2)

/-- The inverse descent, from the sign invariants back to the original chains. -/
def ascentHom (h2 : IsUnit (2 : k)) : Hom (fixedSubcomplex σ).complex C :=
  (descentHom R C σ φ hφ hσ).inverse (descentHom_bijective R C σ φ hφ hσ h2)

/-- On a sign invariant `y`, the inverse descent reads the coefficient of the
empty monomial of `φ y`. -/
theorem ascentHom_apply (h2 : IsUnit (2 : k)) (y : (fixedSubcomplex σ).complex.V) :
    (ascentHom R C σ φ hφ hσ h2).f y = R.coeff ∅ (φ.f ((fixedSubcomplex σ).incl.f y)) := by
  unfold ascentHom
  have := descentHom_apply_map R C σ φ hφ hσ
    (((descentHom R C σ φ hφ hσ).inverse (descentHom_bijective R C σ φ hφ hσ h2)).f y)
  rw [Hom.apply_inverse] at this
  rw [this, MultiRootExt.coeff_one_tmul]
  simp

end Presented

namespace RootedModel

variable (M : RootedModel k) [DecidableEq M.PageCut] {D : M.PageCut ⊕ Fin 4 → k}
  (R : MultiRootExt k S D) (C : GComplex k)

/-- A presentation of the rooted sewing as the extension of `C` by one square
root for each page cut and each polygon, with the sign changes of the model
corresponding to the root sign changes (X l.3052–3070; F l.3469–3486). -/
structure RootPresentation where
  /-- The identification of the rooted direct sum with `S ⊗[k] C`. -/
  equiv : Hom M.rooted (R.complex C)
  bijective : Function.Bijective equiv.f
  sign_comm : ∀ s x, equiv.f ((M.sign s).f x) = R.sign s (equiv.f x)

namespace RootPresentation

variable {M R C} (P : RootPresentation M R C)

/-- The original chains in the unrooted chain model (X l.3070). -/
def descent : Hom C M.unrooted :=
  descentHom R C M.sign P.equiv P.bijective P.sign_comm

/-- **Descent of the unrooted sewing** (X l.3052–3070). With `2` a unit, the
unrooted chain model is isomorphic to `C`. -/
theorem descent_bijective (h2 : IsUnit (2 : k)) : Function.Bijective P.descent.f :=
  descentHom_bijective R C M.sign P.equiv P.bijective P.sign_comm h2

theorem descent_quasiIso (h2 : IsUnit (2 : k)) : P.descent.QuasiIso :=
  Hom.quasiIso_of_bijective _ (P.descent_bijective h2)

include P in
theorem quasiIsomorphic (h2 : IsUnit (2 : k)) : QuasiIsomorphic C M.unrooted :=
  ⟨C, Hom.id C, P.descent, Hom.quasiIso_of_bijective _ Function.bijective_id,
    P.descent_quasiIso h2⟩

end RootPresentation

end RootedModel

end ExoticS4.NeutralSewing
