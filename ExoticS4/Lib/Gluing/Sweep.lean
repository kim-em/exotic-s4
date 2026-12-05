/-
Colours, sweep operators, supports and localization from paper F, Sections 3-5
(l.1614-3513), as an interface on a face category.
-/
module

public import ExoticS4.Lib.Gluing.Theory

/-!
# Sweep operators and skein width (paper F, Sections 3-5)

Blueprint nodes F.13-F.25. A second colour with formal weight `u` is swept along a framed curve
`g`; the result is a Laurent series `T_g(u)` of operators, and `P_g = T_g T_{g⁻¹}` is the
paired sweep (Theorem F:4.4, F l.2456-2499).

**Interface warning.** The clause "leading coefficient invertible modulo smaller width" of
Theorem F:4.4 needs the Verdier quotient by objects of smaller width (X l.2224-2227); it is
recorded through `RightModule.InLocalizing`. The curved two-colour disk categories of
Proposition F:3.1 (F.13), the passage of wires (F.14), the weighted integration (F.15, F.16)
and the mixed-diagram substitution (F.17, F.18) are inputs to the construction of `SweepTheory`
and have no separate statement here.
-/

@[expose] public section

namespace ExoticS4

open TensorProduct

variable {k : Type} [Field k]

/-- **Sweep operators on a face category** (nodes F.13-F.20, F.22-F.25).

* `Word`: the framed curves along which the second colour is swept.
* `width g l`: the number of strands of the link `l` through the cutting torus of `g`
  (X l.2025-2028).
* `coeff g l n`: the coefficient of `uⁿ` of the paired sweep `P_g(u)` on the object `l`, a
  class in `H End(l)`.
* `pole_bound`: **Theorem F:4.4**, "pole order at most the width `m`" (F l.2480-2486).
* `leading`: **Theorem F:4.4**, "leading coefficient invertible modulo smaller width"
  (F l.2487-2499): a closed representative `a` of the leading coefficient exists whose cone, as
  a right module, lies in the localizing subcategory of links of smaller width.
* `vacValue`: Section F:5.2 (F l.3088-3112; node F.23): at a support point the values of the
  paired sweeps on the vacuum are `tr² / det` of a projective representation; recorded as the
  statement that the coefficient of `u⁰` on the vacuum is the class of `vacValue g`. -/
structure SweepTheory (k : Type) [Field k] (F : FaceTheory k) where
  /-- External words. -/
  Word : Type
  /-- The width of a link at the cutting torus of a word. -/
  width : Word → F.Link → ℕ
  /-- Coefficients of the paired sweep. -/
  coeff : Word → (l : F.Link) → ℤ → (F.C.Hom (F.obj l) (F.obj l)).H
  pole_bound : ∀ g l (n : ℤ), n < -(width g l : ℤ) → coeff g l n = 0
  /-- A closed representative of the leading coefficient. -/
  leadingRep : Word → (l : F.Link) → (F.C.Hom (F.obj l) (F.obj l)).V
  leadingRep_closed : ∀ g l, (F.C.Hom (F.obj l) (F.obj l)).d (leadingRep g l) = 0
  leadingRep_class : ∀ g l,
    (F.C.Hom (F.obj l) (F.obj l)).cls (leadingRep g l) (leadingRep_closed g l) =
      coeff g l (-(width g l : ℤ))
  /-- The right module `cone(a ∘ - : Hom(-, l) → Hom(-, l))` of the leading coefficient. -/
  leadingCone : Word → F.Link → F.C.RightModule
  leading : ∀ g l, 0 < width g l →
    (leadingCone g l).InLocalizing {c | ∃ l', c = F.obj l' ∧ width g l' < width g l}
  /-- The scalar value of the paired sweep of a word on the vacuum. -/
  vacValue : Word → (F.C.Hom F.vacObj F.vacObj).V
  vacValue_closed : ∀ g, (F.C.Hom F.vacObj F.vacObj).d (vacValue g) = 0
  vacValue_class : ∀ g, width g F.vac = 0 →
    (F.C.Hom F.vacObj F.vacObj).cls (vacValue g) (vacValue_closed g) = coeff g F.vac 0

/-- **Construct node C4** (paper F, Sections 3-4; Theorem F:4.4): sweep operators exist on the
face category of every cut. -/
theorem exists_sweepTheory (G : DerivedGluingTheory k) (X : ClosedSmooth4) (o : X.Orientation)
    (cut : Cut X) : Nonempty (SweepTheory k (G.eval X o cut).face) := by
  sorry

/-- **Lemma F:5.1, simplest case** (node F.21; F l.3001-3008): a prime in the support of a
tensor product lies in the support of both factors. The lemma of the paper is the derived
statement along a bar string, with separate symbol rings on the factors. -/
theorem support_tensorProduct_subset {R M L : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup L] [Module R L] :
    Module.support R (M ⊗[R] L) ⊆ Module.support R M ∩ Module.support R L := by
  intro p hp
  rw [Module.mem_support_iff] at hp
  simp only [Set.mem_inter_iff, Module.mem_support_iff]
  -- `(M ⊗ L)_p` is `(R_p ⊗ M) ⊗ L` and also `(R_p ⊗ L) ⊗ M`
  have e := (LocalizedModule.equivTensorProduct p.asIdeal.primeCompl (M ⊗[R] L)).restrictScalars R
  have eM := e ≪≫ₗ (TensorProduct.assoc R _ M L).symm
  have eL := e ≪≫ₗ TensorProduct.congr (LinearEquiv.refl R _) (TensorProduct.comm R M L) ≪≫ₗ
    (TensorProduct.assoc R _ L M).symm
  refine ⟨?_, ?_⟩ <;> by_contra h <;> rw [not_nontrivial_iff_subsingleton] at h
  · have := (LocalizedModule.equivTensorProduct p.asIdeal.primeCompl M).symm.subsingleton
    exact not_subsingleton _ eM.subsingleton
  · have := (LocalizedModule.equivTensorProduct p.asIdeal.primeCompl L).symm.subsingleton
    exact not_subsingleton _ eL.subsingleton

end ExoticS4
