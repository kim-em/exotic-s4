import ExoticS4.Spikes.ProductBarAffine
import ExoticS4.Paper.Characters.ExternalIntegrality

/-!
# The exclusion of poles runs on the product-bar sphere

The proof of Theorem X:5.A in one colour excludes poles of the external series at the pin
(X 2166–2219). In Lean this is `external_integral_series` and
`PinSeriesReading.mem_of_neg`, with two hypotheses on the pin: rigidity on the affine line
(X 2206–2207) and the realization property of X 2130–2138
(`MatchedPinData.Realizable`). For the knot bars the second comes from the marked
presentations, by gluing constituent representations. A product bar has one vertex group, so
it holds with no hypothesis (`realizable`), and the first holds at a very general pin
(`ProductBar.affineRigid`). So the exclusion of poles applies to the product-bar sphere
`X_prod` with no knot input (`external_integral_series_productBar`,
`pinSeriesReading_mem_of_neg`). See `blueprint/spikes/X-product-bar.md`, Section 3.
-/

noncomputable section

namespace ExoticS4.Spikes.ProductBar

open Characters Characters.SL2 Characters.MatchedPoint Characters.MatchedCoordinateRing
open scoped PowerSeries LaurentSeries

variable {k : Type} [Field k] [CharZero k]

/-- The realization lemma of X 2130–2138 for three product bars: every pin has the
realization property, since each bar group is its own first constituent. -/
theorem realizable (pin : MatchedPinData k barGroups) : pin.Realizable :=
  pin.realizable_of_surjective fun _ => Function.surjective_id

variable {R K L : Type} [CommRing R] [Field K] [IsAlgClosed K] [Field L] [IsAlgClosed L]
  [Algebra k L]

/-- **Exclusion of poles on the product-bar sphere** (X 2166–2219). At a very general pin
on three product bars, every element of the external algebra has an integral series under
a Laurent-series point whose generators have integral numerators reducing to the pin. No
knot bar presentation enters. -/
theorem external_integral_series_productBar (pin : MatchedPinData k barGroups)
    (hgen : AffineGeneric pin.ρ) {ι : Type} [Finite ι]
    (w : ι → Σ i, ExternalWord barGroups i)
    (hgenerate : Algebra.adjoin R (Set.range fun j =>
      squareSymbol (universal barGroups R) R (w j).1 (w j).2) = ⊤)
    (O : ValuationSubring K) (base : R →+* O) (incl : IsLocalRing.ResidueField O →+* L)
    (d : ℕ) (A : ι → O⟦X⟧) (φ : ExternalAlgebra barGroups R →+* K⸨X⸩)
    (hC : ∀ a, φ (algebraMap R _ a) = integralSeries O (PowerSeries.C (base a)))
    (hX : ∀ j, φ (squareSymbol (universal barGroups R) R (w j).1 (w j).2) =
      integralSeries O (A j) / integralSeries O (PowerSeries.X ^ d))
    (hres : ∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0)
    (htop : ∀ j, incl (IsLocalRing.residue O ((A j).coeff d)) =
      algebraMap k L (tr (pin.ρ (w j).1 (w j).2.eval) ^ 2))
    (z : ExternalAlgebra barGroups R) : φ z ∈ (integralSeries O).range :=
  external_integral_series pin (affineRigid pin hgen) (realizable pin) w hgenerate O base incl
    d A φ hC hX hres htop z

/-- A family read at a very general pin on the product bars has its principal part in the
prime (X 2217–2219). -/
theorem pinSeriesReading_mem_of_neg (pin : MatchedPinData k barGroups)
    (hgen : AffineGeneric pin.ρ) {A : Type} [CommRing A] {c : ℤ → A} {q : Ideal A}
    (D : PinSeriesReading pin c q) {n : ℤ} (hn : n < 0) : c n ∈ q :=
  D.mem_of_neg (affineRigid pin hgen) hn

end ExoticS4.Spikes.ProductBar
