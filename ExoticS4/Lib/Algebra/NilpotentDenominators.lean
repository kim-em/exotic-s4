/-
Paper X, Section 14, comparison on the overlap: denominators that agree modulo a nil ideal.
-/
module

public import Mathlib.RingTheory.Localization.Saturation
public import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Denominators congruent modulo a nil ideal (X l.8414-8415, 8422-8423)

In the comparison on the overlap at the end of Section 14 of paper X, the differences of weights
within a group of merging colors are "nilpotent modulo `(τ)^a`" (X l.8414-8415), and the two
lists of denominators are compared modulo `(τ)^a`: "The denominators agree modulo `(τ)`, so
inverting either set makes the other invertible too" (X l.8422-8423).

This file formalizes the first half of that sentence for a commutative ring `R`, an ideal `I`
contained in the nilradical (at finite Taylor order `a` the ideal `(τ)` of the base is nilpotent),
and submonoids `S`, `S'` of `R` whose elements are congruent modulo `I` to elements of the other
submonoid. An element congruent to a unit modulo the nilradical is a unit (a unit plus a nilpotent
is a unit), so the image of `S'` in `S⁻¹R` consists of units and conversely; hence `S` and `S'`
have the same saturation and the localizations at `S` and at `S'` agree.

* `isUnit_algebraMap_of_sub_mem_nilradical`: in any `R`-algebra, if `s` maps to a unit and
  `x - s` is nilpotent, then `x` maps to a unit.
* `isUnit_algebraMap_of_forall_exists_sub_mem`: the elements of `S'` become units in any
  localization of `R` at `S`.
* `saturation_eq_of_forall_exists_sub_mem`: `S` and `S'` have the same saturation.
* `isLocalization_iff_of_forall_exists_sub_mem`: an `R`-algebra is a localization at `S` if and
  only if it is a localization at `S'`.
* `localizationAlgEquiv`: the induced `R`-algebra isomorphism `S⁻¹R ≃ₐ[R] S'⁻¹R`.

The second half of the same passage ("A comparison that is an equivalence on reduction remains
one at order `a`, by the finite filtration of the base by powers of `(τ)`", X l.8423-8425) is
`ExoticS4.SweepAlgebra.collision_pow_isIso` and its relatives in
`ExoticS4/Lib/Gluing/SweepAlgebra/CollisionReduction.lean`. Together they say that a comparison
over the base at order `a`, localized at either list of denominators, may be checked after
reduction modulo `(τ)`.
-/

@[expose] public section

namespace ExoticS4.NilpotentDenominators

variable {R : Type*} [CommRing R]

/-- In an `R`-algebra `A`, an element `x` congruent modulo the nilradical to an element `s` whose
image is a unit has a unit image: a unit plus a nilpotent element is a unit (X l.8422-8423). -/
theorem isUnit_algebraMap_of_sub_mem_nilradical {A : Type*} [CommRing A] [Algebra R A]
    {x s : R} (hs : IsUnit (algebraMap R A s)) (hxs : x - s ∈ nilradical R) :
    IsUnit (algebraMap R A x) := by
  have hnil : IsNilpotent (algebraMap R A (x - s)) :=
    ((mem_nilradical).mp hxs).map (algebraMap R A)
  have h := hnil.isUnit_add_left_of_commute hs (Commute.all _ _)
  rwa [← map_add, add_sub_cancel] at h

variable {I : Ideal R} {S S' : Submonoid R}

/-- If every element of `S'` is congruent modulo a nil ideal `I` to an element of `S`, the
elements of `S'` become units in any localization of `R` at `S`: "inverting either set makes the
other invertible too" (X l.8422-8423). -/
theorem isUnit_algebraMap_of_forall_exists_sub_mem (A : Type*) [CommRing A] [Algebra R A]
    [IsLocalization S A] (hI : I ≤ nilradical R) (h : ∀ x ∈ S', ∃ s ∈ S, x - s ∈ I) {x : R}
    (hx : x ∈ S') : IsUnit (algebraMap R A x) := by
  obtain ⟨s, hs, hxs⟩ := h x hx
  exact isUnit_algebraMap_of_sub_mem_nilradical (IsLocalization.map_units A ⟨s, hs⟩) (hI hxs)

/-- If every element of `S'` is congruent modulo a nil ideal to an element of `S`, then `S'` is
contained in the saturation of `S`. -/
theorem le_saturation_of_forall_exists_sub_mem (hI : I ≤ nilradical R)
    (h : ∀ x ∈ S', ∃ s ∈ S, x - s ∈ I) : S' ≤ S.saturation.toSubmonoid := fun _ hx =>
  (IsLocalization.mem_saturation_iff_isUnit_algebraMap S (Localization S)).mpr
    (isUnit_algebraMap_of_forall_exists_sub_mem (Localization S) hI h hx)

/-- Two submonoids whose elements are congruent modulo a nil ideal to elements of the other have
the same saturation (X l.8422-8423). -/
theorem saturation_eq_of_forall_exists_sub_mem (hI : I ≤ nilradical R)
    (h : ∀ x ∈ S, ∃ s ∈ S', x - s ∈ I) (h' : ∀ x ∈ S', ∃ s ∈ S, x - s ∈ I) :
    S.saturation = S'.saturation :=
  le_antisymm
    (Submonoid.saturation_le_iff_le.mpr
      (le_saturation_of_forall_exists_sub_mem (S := S') hI h))
    (Submonoid.saturation_le_iff_le.mpr (le_saturation_of_forall_exists_sub_mem hI h'))

/-- If the denominators `S` and `S'` agree modulo a nil ideal, in the sense that each element of
either submonoid is congruent to an element of the other, then an `R`-algebra is a localization of
`R` at `S` if and only if it is a localization at `S'` (X l.8414-8415, 8422-8423). -/
theorem isLocalization_iff_of_forall_exists_sub_mem (A : Type*) [CommRing A] [Algebra R A]
    (hI : I ≤ nilradical R) (h : ∀ x ∈ S, ∃ s ∈ S', x - s ∈ I)
    (h' : ∀ x ∈ S', ∃ s ∈ S, x - s ∈ I) : IsLocalization S A ↔ IsLocalization S' A :=
  IsLocalization.isLocalization_iff_of_saturation_eq S S'
    (saturation_eq_of_forall_exists_sub_mem hI h h')

/-- The localization at `S` is a localization at `S'` when the two sets of denominators agree
modulo a nil ideal. -/
theorem isLocalization_of_forall_exists_sub_mem (hI : I ≤ nilradical R)
    (h : ∀ x ∈ S, ∃ s ∈ S', x - s ∈ I) (h' : ∀ x ∈ S', ∃ s ∈ S, x - s ∈ I) :
    IsLocalization S' (Localization S) :=
  (isLocalization_iff_of_forall_exists_sub_mem (Localization S) hI h h').mp inferInstance

/-- The `R`-algebra isomorphism `S⁻¹R ≃ₐ[R] S'⁻¹R` between the localizations at two sets of
denominators that agree modulo a nil ideal (X l.8422-8423). -/
noncomputable def localizationAlgEquiv (hI : I ≤ nilradical R)
    (h : ∀ x ∈ S, ∃ s ∈ S', x - s ∈ I) (h' : ∀ x ∈ S', ∃ s ∈ S, x - s ∈ I) :
    Localization S ≃ₐ[R] Localization S' :=
  haveI := isLocalization_of_forall_exists_sub_mem hI h h'
  IsLocalization.algEquiv S' (Localization S) (Localization S')

/-- The isomorphism `localizationAlgEquiv` is compatible with the structure maps from `R`. -/
theorem localizationAlgEquiv_algebraMap (hI : I ≤ nilradical R)
    (h : ∀ x ∈ S, ∃ s ∈ S', x - s ∈ I) (h' : ∀ x ∈ S', ∃ s ∈ S, x - s ∈ I) (r : R) :
    localizationAlgEquiv hI h h' (algebraMap R (Localization S) r) =
      algebraMap R (Localization S') r :=
  (localizationAlgEquiv hI h h').commutes r

end ExoticS4.NilpotentDenominators
