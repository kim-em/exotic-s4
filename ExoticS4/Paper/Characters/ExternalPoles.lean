module

public import ExoticS4.Lib.Algebra.ValuationScale
public import ExoticS4.Paper.Characters.ReducedPoint

/-!
# Exclusion of poles of the external Laurent-series point

In the pole argument of X l.2166–2196 a finite generating family of external
squared traces has a common denominator `s^d`. Its integral numerators reduce
in degree `d` to the matched pin, and their lower coefficients have positive
valuation. Any nonzero lower coefficient would yield a scale and a nonconstant
polynomial family through the pin. This rules out every lower coefficient.
The family is polynomial in the reciprocal parameter, so the argument consumes
rigidity on the affine line only (`MatchedPinData.AffineRigid`).
-/

@[expose] public section

namespace ExoticS4.Characters.MatchedCoordinateRing

open SL2 MatchedPoint PoleRescaling
open scoped PowerSeries LaurentSeries

variable {B : BarGroups} {R K k L : Type} [CommRing R] [Field K]
  [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]

/-- Inclusion of the valuation ring's power series into the Laurent-series field. -/
noncomputable def integralSeries (O : ValuationSubring K) : O⟦X⟧ →+* K⸨X⸩ :=
  (HahnSeries.ofPowerSeries ℤ K).comp (PowerSeries.map O.subtype)

/-- The valuation-ring power series embed faithfully into the Laurent-series field. -/
theorem integralSeries_injective (O : ValuationSubring K) :
    Function.Injective (integralSeries O) := by
  intro u v h
  apply PowerSeries.map_injective O.subtype fun _ _ he => Subtype.ext he
  exact HahnSeries.ofPowerSeries_injective (Γ := ℤ) h

/-- Every low coefficient of a finite generating family of external squared traces
vanishes under the pin and valuation hypotheses of blueprint §§3.2–3.3. -/
theorem external_low_coeff_zero [IsAlgClosed K] (pin : MatchedPinData k B)
    (rigid : pin.AffineRigid)
    (P : ∀ i : Fin 2, KnotBarPresentation B i)
    {ι : Type} [Finite ι] (w : ι → Σ i, ExternalWord B i)
    (hgen : Algebra.adjoin R
      (Set.range fun j => squareSymbol (universal B R) R (w j).1 (w j).2) = ⊤)
    (O : ValuationSubring K) (base : R →+* O) (incl : IsLocalRing.ResidueField O →+* L)
    (d : ℕ) (A : ι → O⟦X⟧) (φ : ExternalAlgebra B R →+* K⸨X⸩)
    (hC : ∀ a, φ (algebraMap R _ a) = integralSeries O (PowerSeries.C (base a)))
    (hX : ∀ j, φ (squareSymbol (universal B R) R (w j).1 (w j).2) =
      integralSeries O (A j) / integralSeries O (PowerSeries.X ^ d))
    (hres : ∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0)
    (htop : ∀ j, incl (IsLocalRing.residue O ((A j).coeff d)) =
      algebraMap k L (tr (pin.ρ (w j).1 (w j).2.eval) ^ 2)) :
    ∀ j n, n < d → (A j).coeff n = 0 := by
  intro j n hn
  by_contra hne
  let a (p : ι × Fin d) : O := (A p.1).coeff p.2
  let m (p : ι × Fin d) := d - p.2.val
  obtain ⟨b, hb, hbr, hdiv, ⟨p, hp⟩⟩ := exists_valuation_scale O a m
    (fun p => Nat.sub_pos_of_lt p.2.isLt) (fun p => hres _ _ p.2.isLt) ⟨(j, ⟨n, hn⟩), hne⟩
  let res := incl.comp (IsLocalRing.residue O)
  have hr : res b = 0 := by simp [res, hbr]
  have hD : integralSeries O (PowerSeries.X ^ d) ≠ 0 :=
    fun h => pow_ne_zero d PowerSeries.X_ne_zero
      (integralSeries_injective O (h.trans (map_zero _).symm))
  apply no_unit_low_coefficient pin rigid P w hgen (integralSeries O) (integralSeries_injective O)
    base res b hb hr d A (fun j n hn => hdiv (j, ⟨n, hn⟩)) φ hC
    (fun j => by rw [hX, mul_div_cancel₀ _ hD]) htop p.1 p.2.isLt (c := 1) _ isUnit_one
  simpa only [mul_one] using hp

end ExoticS4.Characters.MatchedCoordinateRing
