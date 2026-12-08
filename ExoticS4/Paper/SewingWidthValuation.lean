import ExoticS4.Paper.Characters.ExternalPoles
import ExoticS4.Paper.SewingWidthProduct

/-!
# Reading the pin's regularity at the string prime

X 2166–2219 rules out a pole on finitely many generators, after reduction to
one centre. An arbitrary external word then has integral power series. Apply
this at the residue field of the *same* vertex prime used to invert the
positive leading factor (X 2221–2243).
-/

noncomputable section

namespace ExoticS4.Characters.MatchedCoordinateRing

open SL2 MatchedPoint PoleRescaling
open scoped PowerSeries LaurentSeries

variable {B : BarGroups} {R K k L : Type} [CommRing R] [Field K] [IsAlgClosed K]
    [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]

/-- Once the final single-centre valuation test applies, all elements of the
external algebra have integral series under this point (X 2208–2219).
There is no need for the selected cuff to occur on the finite test list.
The hypothesis is rigidity on the affine line (X 2206–2207). -/
theorem external_integral_series (pin : MatchedPinData k B) (rigid : pin.AffineRigid)
    (P : ∀ i : Fin 2, KnotBarPresentation B i) {ι : Type} [Finite ι]
    (w : ι → Σ i, ExternalWord B i)
    (hgen : Algebra.adjoin R (Set.range fun j =>
      squareSymbol (universal B R) R (w j).1 (w j).2) = ⊤)
    (O : ValuationSubring K) (base : R →+* O) (incl : IsLocalRing.ResidueField O →+* L)
    (d : ℕ) (A : ι → O⟦X⟧) (φ : ExternalAlgebra B R →+* K⸨X⸩)
    (hC : ∀ a, φ (algebraMap R _ a) = integralSeries O (PowerSeries.C (base a)))
    (hX : ∀ j, φ (squareSymbol (universal B R) R (w j).1 (w j).2) =
      integralSeries O (A j) / integralSeries O (PowerSeries.X ^ d))
    (hres : ∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0)
    (htop : ∀ j, incl (IsLocalRing.residue O ((A j).coeff d)) =
      algebraMap k L (tr (pin.ρ (w j).1 (w j).2.eval) ^ 2)) (z : ExternalAlgebra B R) :
    φ z ∈ (integralSeries O).range :=
  let f := integralSeries O
  have low := external_low_coeff_zero pin rigid P w hgen O base incl d A φ hC hX hres htop
  have den : f (PowerSeries.X ^ d) ≠ 0 := fun h =>
    (pow_ne_zero d PowerSeries.X_ne_zero) (integralSeries_injective O (h.trans f.map_zero.symm))
  have generators j : φ (squareSymbol (universal B R) R (w j).1 (w j).2) ∈ f.range :=
    let ⟨v, hv⟩ := PowerSeries.X_pow_dvd_iff.2 (low j)
    ⟨v, (hX j).symm ▸ (by rw [hv, f.map_mul, mul_div_cancel_left₀ _ den])⟩
  have hz : z ∈ Algebra.adjoin R (Set.range fun j =>
      squareSymbol (universal B R) R (w j).1 (w j).2) := hgen ▸ Algebra.mem_top
  by
    induction hz using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact generators j
    | algebraMap a => exact ⟨_, (hC a).symm⟩
    | add a b _ _ ha hb => exact φ.map_add a b ▸ f.range.add_mem ha hb
    | mul a b _ _ ha hb => exact φ.map_mul a b ▸ f.range.mul_mem ha hb

end ExoticS4.Characters.MatchedCoordinateRing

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
