module

public import ExoticS4.Paper.Characters.ExternalIntegrality
public import ExoticS4.Paper.SewingWidthProduct

/-!
# Reading the pin's regularity at the string prime

X 2166–2219 rules out a pole on finitely many generators, after reduction to
one centre. An arbitrary external word then has integral power series. Apply
this at the residue field of the *same* vertex prime used to invert the
positive leading factor (X 2221–2243).
-/

@[expose] public section

noncomputable section

namespace ExoticS4.MarkedInitialSewing

open Characters.MatchedCoordinateRing
open scoped PowerSeries LaurentSeries

variable {k : Type} [Field k] [CharZero k] {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
    {T : ThomModel} {F : FaceTheory k K.o K.cutY T} {pin : MatchedPin k K.bars}
    {Y : SweepFaceGeometry F} {P : InitialPageMarking K pin T} {S : MarkedInitialSewing Y P}
    {E : SweepTheory k F Y} {B : ∀ j, SweepTheory k (P.face j) (P.geometry j)}
    {A U V : Type} [CommRing A] [CommRing U] [Algebra A U] [Field V]

/-- Transfer integral external-word regularity to any matched signed collar
at the chosen prime, by its coefficient identification in an extension of
that prime's residue field (X 2216–2222). -/
theorem SignedFourFaces.collar_mem_of_integral {x : S.localized.Obj}
    (Z : SignedFourFaces E B x A) (s : S.WidthSite) (q : PrimeSpectrum U)
    (ι : q.asIdeal.ResidueField →+* V) (O : ValuationSubring V) (series : V⸨X⸩)
    (integral : series ∈ (integralSeries O).range)
    (reading : ∀ n, ι (algebraMap U q.asIdeal.ResidueField
      (algebraMap A U (Z.collar s n))) = series.coeff n) (n : ℤ) (hn : n < 0) :
    Z.collar s n ∈ (q.comap (algebraMap A U)).asIdeal :=
  let ⟨_v, hv⟩ := integral
  have neg : series.coeff n = 0 := hv ▸ (PowerSeries.coeff_coe _ n).trans (ite_eq_left hn)
  show algebraMap A U (Z.collar s n) ∈ q.asIdeal from
    Ideal.algebraMap_residueField_eq_zero.mp (ι.injective ((reading n).trans
      (neg.trans ι.map_zero.symm)))


/-- An integral signed reading of a positive collar cannot occur at any
prime on the product open. Both computations use this prime's residue
field and the same shifted coefficient (X 2216–2243). -/
theorem SignedFourFaces.no_integral_point_on_product {x : S.localized.Obj}
    (Z : SignedFourFaces E B x A) [IsLocalization.Away (∏ t, Z.leadingFactor t) U]
    (s : S.WidthSite) (pos : 0 < S.widthTuple x s) (q : PrimeSpectrum U)
    (ι : q.asIdeal.ResidueField →+* V) (O : ValuationSubring V) (series : V⸨X⸩)
    (integral : series ∈ (integralSeries O).range)
    (reading : ∀ n, ι (algebraMap U q.asIdeal.ResidueField
      (algebraMap A U (Z.collar s n))) = series.coeff n) : False :=
  Ideal.notMem_of_isUnit q.asIdeal (Z.leading_isUnit U s pos)
    (Z.collar_mem_of_integral s q ι O series integral reading _ (by omega))

/-- A module obtained by product localization has empty support if its four signed
faces impose the original cap equations and every common point gives an integral
reading at the selected positive site. Regularity is required only at the
contracted supporting prime of this very module (X 2238–2243). -/
theorem SignedFourFaces.subsingleton_of_integral_support {x : S.localized.Obj}
    (Z : SignedFourFaces E B x A) [IsLocalization.Away (∏ t, Z.leadingFactor t) U]
    {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module U N] [IsScalarTower A U N] (f : M →ₗ[A] N)
    [IsLocalizedModule (Submonoid.powers (∏ t, Z.leadingFactor t)) f]
    (s : S.WidthSite) (pos : 0 < S.widthTuple x s)
    (ext : ∀ r ∈ Z.exterior.ideal, ∀ m : M, ∃ d : ℕ, r ^ d • m = 0)
    (page : ∀ j, ∀ r ∈ (Z.page j).ideal, ∀ m : M, ∃ d : ℕ, r ^ d • m = 0)
    (Ω : PrimeSpectrum U → Type) [∀ q, Field (Ω q)]
    (ι : ∀ q : PrimeSpectrum U, q.asIdeal.ResidueField →+* Ω q)
    (point : ∀ q ∈ Module.support U N,
      Z.exterior.ideal ≤ (q.comap (algebraMap A U)).asIdeal →
      (∀ j, (Z.page j).ideal ≤ (q.comap (algebraMap A U)).asIdeal) →
      ∃ (O : ValuationSubring (Ω q)) (v : O⟦X⟧), ∀ e, ι q (algebraMap U q.asIdeal.ResidueField
        (algebraMap A U (Z.collar s e))) = (integralSeries O v).coeff e) : Subsingleton N := by
  apply (Module.support_eq_empty_iff (R := U)).mp
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have support := (Z.product_support f q hq).1
  obtain ⟨O, v, reading⟩ := point q hq
    (fun r hr => mem_of_mem_support_of_locallyNilpotent (ext r hr) support)
    (fun j r hr => mem_of_mem_support_of_locallyNilpotent (page j r hr) support)
  exact Z.no_integral_point_on_product s pos q (ι q) O _ ⟨v, rfl⟩ reading

end ExoticS4.MarkedInitialSewing
