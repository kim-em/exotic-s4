module

public import ExoticS4.Paper.Characters.MatchingPlace
public import ExoticS4.Paper.Characters.MatchingFamily

/-!
# Constancy of rational families on the matching surface

The degree-36 condition gives the pole tests for the covariant coefficient. The
algebraic spreading argument then detects every nonconstant family (X 1253–1265,
1308–1309).
-/

@[expose] public section

open TauCeti Polynomial

namespace ExoticS4.Characters.External

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] [CharZero k]

/-- The rational-family conclusion on the degree-36 locus, using the two explicit
Weierstrass charts (X 1253–1265 and 1308–1309). -/
theorem matching_family_constant_of_degree {q Q h H' : k} {t u z : RatFunc L}
    (hdeg : max (jInvariant q Q h H').num.natDegree (jInvariant q Q h H').denom.natDegree = 36)
    (htu : ∀ P : MvPolynomial (Fin 2) k, P ≠ 0 →
      MvPolynomial.eval₂ ((RatFunc.C (K := L)).comp (algebraMap k L)) ![t, u] P ≠ 0)
    (hsurf : (u * z) ^ 2 =
      (quarticAt (algebraMap k (RatFunc L) q) (algebraMap k (RatFunc L) Q)
        (algebraMap k (RatFunc L) h) (algebraMap k (RatFunc L) H') t).dehomogenize.eval u) :
    ∃ t₀ u₀ z₀ : L, t = RatFunc.C t₀ ∧ u = RatFunc.C u₀ ∧ z = RatFunc.C z₀ := by
  let : CharZero L := Algebra.charZero_of_charZero k L
  let : CharZero (RatFunc L) := Algebra.charZero_of_charZero L (RatFunc L)
  have hi := algebraicIndependent_of_polynomial_test htu
  obtain ⟨hw, hI, hJ, hΔ, x, y, hy, heq, hcov⟩ := matching_covariant_coordinates hdeg hi hsurf
  let g : RatFunc L := 2 / 3 / (u * z)
  have hg : g ≠ 0 := div_ne_zero (div_ne_zero (by norm_num) (by norm_num)) hw
  refine matching_family_constant_of_mixed_pole_test htu hsurf hg (fun δ ↦ ?_)
  let d := (parameterDerivation L).restrictScalars k
  let c := coefficientDerivation δ
  let dInv := -(RatFunc.X : RatFunc L) ^ 2 • d
  have hcoeff (d₀ : Derivation k (RatFunc L) (RatFunc L)) :
      mixedDerivation d₀ c t x / y = g * mixedDerivation d₀ c t u :=
    hcov (mixedDerivation d₀ c t) (mixedDerivation_self d₀ c t)
  have hpoles (P : Place L (RatFunc L)) (d₀ : Derivation k (RatFunc L) (RatFunc L))
      (hd₀ : ∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (d₀ f))
      (hc : ∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (c f)) :
      0 ≤ P.ord (g * mixedDerivation d₀ c t u) := by
    rw [← hcoeff]
    exact matching_covariant_mixed_ord_nonneg P d₀ c hdeg (hi.transcendental 0)
      hd₀ hc hI hJ hΔ hy heq rfl rfl
  constructor
  · intro p hp
    have hr := hpoles (Place.adicOfIrreducible hp) d (parameterDerivation_ord_nonneg_finite hp)
      (coefficientDerivation_ord_nonneg_finite δ hp)
    simpa only [mixedDerivation_apply, d, c, Derivation.restrictScalars_apply,
      mul_comm (coefficientDerivation δ t)] using hr
  · have hr := hpoles (Place.infty L) dInv inverseParameterDerivation_ord_nonneg
      (coefficientDerivation_ord_nonneg_infty δ)
    have hchange : g * mixedDerivation dInv c t u =
        -((RatFunc.X : RatFunc L) ^ 2 * (g * (parameterDerivation L t * c u -
          parameterDerivation L u * c t))) := by
      simp only [mixedDerivation_apply, dInv, d, smul_apply, smul_eq_mul,
        Derivation.restrictScalars_apply]
      ring
    rwa [hchange, Place.ord_neg] at hr

end ExoticS4.Characters.External
