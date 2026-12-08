module

public import ExoticS4.Paper.Characters.ExternalPoles

/-!
# Integral external series and pin readings of a coefficient family

X 2166–2219 rules out a pole on finitely many generators of the external algebra, after
reduction to one centre. An arbitrary external word then has an integral power series
(`external_integral_series`). The hypothesis is rigidity on the affine line (X 2206–2207).

A family of elements `c n` of a commutative ring, indexed by the Laurent order, is *read at
the pin* below a prime `q` when it is the coefficient family of an external series at a
point whose kernel lies in `q` (`PinSeriesReading`). This is the output of the first test
in the proof of Theorem 5.A, X 2044–2204: the support of a bar term gives compatible
Laurent series of squared traces (X 2044–2084), their external coordinates satisfy the
equations of the affine model over the Laurent-series field (X 2086–2118, 2181–2182), a
valuation makes the numerators integral with the pin values in top degree (X 2143–2180),
and every slot and cuff series is an external series (X 2221–2222). The point lives at
the largest homogeneous prime inside `q` (X 2145–2148), so only its kernel is compared
with `q`. Rigidity on the affine line then puts the coefficients of the principal part in
`q` (`PinSeriesReading.mem_of_neg`, X 2217–2219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Characters.MatchedCoordinateRing

open SL2 MatchedPoint PoleRescaling
open scoped PowerSeries LaurentSeries

variable {B : BarGroups} {R K k L : Type} [CommRing R] [Field K] [IsAlgClosed K]
    [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]

/-- Once the final single-centre valuation test applies, all elements of the
external algebra have integral series under this point (X 2208–2219).
There is no need for the selected cuff to occur on the finite test list.
The hypotheses are rigidity on the affine line (X 2206–2207) and the realization property
(X 2130–2138). -/
theorem external_integral_series (pin : MatchedPinData k B) (rigid : pin.AffineRigid)
    (hreal : pin.Realizable) {ι : Type} [Finite ι]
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
  have low := external_low_coeff_zero pin rigid hreal w hgen O base incl d A φ hC hX hres htop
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

/-- A pin reading of a coefficient family `c`, indexed by the Laurent order, below an ideal
`q` of its ring (X 2143–2182, 2221–2222).

The data are a Laurent-series point `φ` of the external algebra over an algebraically
closed valued field, with integral numerators over the common denominator `Xᵈ` on a finite
generating family, reducing in degree `d` to the squared traces of the pin and in lower
degrees to zero; an element `z` of the external algebra; and a point `θ` of the
coefficient ring whose kernel lies in `q` and which reads `c n` as the coefficient of `Xⁿ`
in `φ z`. No regularity of `φ z` is part of the data. -/
structure PinSeriesReading (pin : MatchedPinData k B) {A : Type} [CommRing A] (c : ℤ → A)
    (q : Ideal A) where
  /-- The coefficient ring of the tests (`ℤ[1/2]` or `ℤ_(ℓ)` in X 2119–2121, 2156–2157). -/
  base : Type
  [baseRing : CommRing base]
  /-- The algebraically closed valued field of X 2158–2160. -/
  field : Type
  [isField : Field field]
  [closed : IsAlgClosed field]
  /-- The common algebraically closed extension of the residue field and the pin field
  (X 2162–2164). -/
  pinField : Type
  [isPinField : Field pinField]
  [pinClosed : IsAlgClosed pinField]
  [pinAlgebra : Algebra k pinField]
  /-- The realization property of X 2130–2138: from the marked presentations of the two
  knot bars (`MatchedPinData.realizable_of_presentation`), or for free when every bar has
  one vertex group (`MatchedPinData.realizable_of_surjective`). -/
  realizable : pin.Realizable
  /-- Index of the finitely many external generators (X 2128–2129). -/
  index : Type
  [finite : Finite index]
  /-- The external words of the generators. -/
  word : index → Σ i, ExternalWord B i
  generates : Algebra.adjoin base (Set.range fun j =>
    squareSymbol (universal B base) base (word j).1 (word j).2) = ⊤
  /-- The valuation ring of X 2158–2161. -/
  integers : ValuationSubring field
  /-- The coefficient ring is integral. -/
  scalars : base →+* integers
  /-- The residue field embeds in the common extension. -/
  residue : IsLocalRing.ResidueField integers →+* pinField
  /-- The common pole bound `m` of X 2166–2168. -/
  bound : ℕ
  /-- The integral numerators `A(s) = sᵐ P(zᵢ + s)` of X 2172–2173. -/
  numerator : index → integers⟦X⟧
  /-- The Laurent-series point of the external algebra (X 2180–2182). -/
  point : ExternalAlgebra B base →+* field⸨X⸩
  point_scalar : ∀ a, point (algebraMap base _ a) =
    integralSeries integers (PowerSeries.C (scalars a))
  point_generator : ∀ j, point (squareSymbol (universal B base) base (word j).1 (word j).2) =
    integralSeries integers (numerator j) / integralSeries integers (PowerSeries.X ^ bound)
  /-- The numerators reduce to a multiple of `sᵐ` (X 2172–2173). -/
  low : ∀ j n, n < bound → IsLocalRing.residue integers ((numerator j).coeff n) = 0
  /-- The coefficient of `sᵐ` reduces to the pin value (X 2172–2174). -/
  top : ∀ j, residue (IsLocalRing.residue integers ((numerator j).coeff bound)) =
    algebraMap k pinField (tr (pin.ρ (word j).1 (word j).2.eval) ^ 2)
  /-- The point of the coefficient ring at the homogeneous prime (X 2145–2160). -/
  eval : A →+* field
  /-- The homogeneous prime lies in the original one (X 2145–2146, 2218–2219). -/
  ker_le : RingHom.ker eval ≤ q
  /-- The external element whose series the family reads (X 2221–2222). -/
  element : ExternalAlgebra B base
  reads : ∀ n : ℤ, eval (c n) = (point element).coeff n

attribute [instance] PinSeriesReading.baseRing PinSeriesReading.isField
  PinSeriesReading.closed PinSeriesReading.isPinField PinSeriesReading.pinClosed
  PinSeriesReading.pinAlgebra PinSeriesReading.finite

/-- **Regularity at the original point** (X 2217–2219): under rigidity on the affine line,
the coefficients of the principal part of a family read at the pin lie in the prime. -/
theorem PinSeriesReading.mem_of_neg {pin : MatchedPinData k B} (rigid : pin.AffineRigid)
    {A : Type} [CommRing A] {c : ℤ → A} {q : Ideal A} (D : PinSeriesReading pin c q)
    {n : ℤ} (hn : n < 0) : c n ∈ q := by
  obtain ⟨v, hv⟩ := external_integral_series pin rigid D.realizable D.word D.generates
    D.integers D.scalars D.residue D.bound D.numerator D.point D.point_scalar
    D.point_generator D.low D.top D.element
  apply D.ker_le
  rw [RingHom.mem_ker, D.reads, ← hv]
  exact (PowerSeries.coeff_coe _ n).trans (ite_eq_left hn)


end ExoticS4.Characters.MatchedCoordinateRing
