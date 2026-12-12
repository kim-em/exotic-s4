/-
The total-residue pairing on `R[u]/(D^a)` of Lemma F:4.3 (F l.2418–2441).
-/
module

public import Mathlib
public import TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot.PerfectPairing
public import ExoticS4.Lib.Algebra.Toolkit

/-!
# The total-residue pairing on `R[X]/(D^a)` (Lemma F:4.3, F l.2418-2441, node F.19)

For a monic `D : R[X]` over a commutative ring `R` and `a : ℕ`, the total residue
`Res_D(F/D^a du) = [u^{n-1}] (F mod D^a)` with `n = a·deg D` of `Lib/Algebra/Toolkit.lean`
is the last-coefficient functional on `AdjoinRoot (D ^ a)` attached to the power basis
`1, u, …, u^{n-1}`. This file identifies the two and extracts the consequence the paper
uses: the bilinear pairing
`(A, B) ↦ Res_D(AB du / D^a)` on `R[X]/(D^a)` is perfect — it is a perfect pairing in the
sense of `LinearMap.IsPerfPair`, with neither a field nor a separability hypothesis, so the
conclusion holds integrally (over `Z`, including zero divisors).

* `totalResidue_eq_lastCoeff`: `totalResidue D a F` is `AdjoinRoot.lastCoeff` of the class of `F`.
* `residuePairing`: the pairing `(A, B) ↦ lastCoeff (A * B)` on `AdjoinRoot (D ^ a)`.
* `residuePairing_mk`: on classes of polynomials it is `totalResidue D a (F * G)`.
* `residuePairing_isSymm`: the pairing is symmetric (F l.2418-2441).
* `residuePairing_isPerfPair`: the pairing is perfect (F l.2418-2426, 2436-2441).
* `residuePairing_nondegenerate`: in particular it is nondegenerate (F l.2418-2441).
-/

@[expose] public section

namespace ExoticS4

open Polynomial

variable {R : Type*} [CommRing R]

/-- **Lemma F:4.3** (F l.2418-2421): the total residue against `D^a` is the last-coefficient
functional on `R[X]/(D^a)`. -/
theorem totalResidue_eq_lastCoeff (D : R[X]) (hD : D.Monic) (a : ℕ) (F : R[X]) :
    totalResidue D a F = AdjoinRoot.lastCoeff (hD.pow a) (AdjoinRoot.mk (D ^ a) F) := by
  rw [totalResidue, AdjoinRoot.lastCoeff_mk, hD.natDegree_pow a]

/-- **Lemma F:4.3** (F l.2418–2441), the residue pairing: for a monic `D` and `a : ℕ`, the
bilinear form on `R[X]/(D^a)` sending `(x, y)` to the coefficient of `u^{a·deg D - 1}` in
`(p * q) mod D^a`, where `p` and `q` are representatives of `x` and `y`. -/
noncomputable def residuePairing (D : R[X]) (hD : D.Monic) (a : ℕ) :
    LinearMap.BilinForm R (AdjoinRoot (D ^ a)) :=
  (LinearMap.mul R (AdjoinRoot (D ^ a))).compr₂ (AdjoinRoot.lastCoeff (hD.pow a))

/-- **Lemma F:4.3** (F l.2418-2421, 2419-2422: "Res_D(f du) = [u^{a|I|-1}] rem(F, D^a)"):
the residue pairing on classes of polynomials is the total residue of the product. -/
theorem residuePairing_mk (D : R[X]) (hD : D.Monic) (a : ℕ) (F G : R[X]) :
    residuePairing D hD a (AdjoinRoot.mk (D ^ a) F) (AdjoinRoot.mk (D ^ a) G) =
      totalResidue D a (F * G) := by
  rw [residuePairing, LinearMap.compr₂_apply, LinearMap.mul_apply', ← map_mul,
    AdjoinRoot.lastCoeff_mk, totalResidue, hD.natDegree_pow a]

/-- **Lemma F:4.3** (F l.2418-2441), symmetry of the pairing: on `R[X]/(D^a)`,
`Res_D(AB du) = Res_D(BA du)` because the underlying multiplication is commutative. -/
theorem residuePairing_isSymm (D : R[X]) (hD : D.Monic) (a : ℕ) :
    (residuePairing D hD a).IsSymm :=
  ⟨fun x y => by
    simp only [residuePairing, LinearMap.compr₂_apply, LinearMap.mul_apply', mul_comm x y]⟩

/-- **Lemma F:4.3**, perfectness (F l.2418-2426, 2436-2441): the residue pairing on
`R[X]/(D^a)` is a perfect pairing over any commutative ring — no field or separability
hypothesis. This is the statement that the moments `Res_D(u^j f du)`, `0 ≤ j < a·deg D`,
determine `f` modulo `D^a`. -/
theorem residuePairing_isPerfPair (D : R[X]) (hD : D.Monic) (a : ℕ) :
    (residuePairing D hD a).IsPerfPair :=
  AdjoinRoot.isPerfPair_lastCoeff (hD.pow a)

/-- **Lemma F:4.3**, nondegeneracy (F l.2418-2441): the residue pairing on `R[X]/(D^a)` is
nondegenerate, as a consequence of perfectness. -/
theorem residuePairing_nondegenerate (D : R[X]) (hD : D.Monic) (a : ℕ) :
    (residuePairing D hD a).Nondegenerate :=
  (residuePairing_isPerfPair D hD a).nondegenerate

end ExoticS4
