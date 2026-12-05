/-
Exact monomial coordinate circuits for the four polygon boundaries.
-/
module

public import ExoticS4.Paper.Manifold.Monomial

/-!
# Exact polygon return maps

X l.658–700 trivializes the four boundary torus bundles by making the end identifications
integral linear maps. `polygon_monodromy` checks their lattice products. Here the corresponding
composites of actual monomial maps are proved to be the identity on the complex torus.

The signed match lists use the paper's order up to cyclic permutation; the unique central
minus sign is placed on the first matrix. These are coordinate circuits. No assertion that
they are already the transition maps of a constructed exterior `W` is made, and no cap is
attached by this file.
-/

@[expose] public section

open Set Topology
open scoped Matrix ContDiff

namespace ExoticS4.KnotBar

/-- Compose monomial maps in matrix-product order: the rightmost matrix acts first. -/
noncomputable def monomialCircuit : List (Matrix (Fin 2) (Fin 2) ℤ) → (ℂ × ℂ) → (ℂ × ℂ)
  | [], p => p
  | A :: As, p => monomial A (monomialCircuit As p)

/-- A circuit is exactly the monomial map of the product of its exponent matrices. -/
theorem monomialCircuit_eq_monomial (As : List (Matrix (Fin 2) (Fin 2) ℤ))
    {p : ℂ × ℂ} (hp : p ∈ torusSet) : monomialCircuit As p = monomial As.prod p :=
  List.rec (motive := fun Bs ↦ monomialCircuit Bs p = monomial Bs.prod p)
    (monomial_one p).symm
    (fun A Bs ih ↦ (congrArg (monomial A) ih).trans (monomial_mul A Bs.prod hp).symm) As

/-- The four signed lists of (2.3), with the central minus sign on the first matrix. -/
def polygonMatches : Fin 4 → List (Matrix (Fin 2) (Fin 2) ℤ) :=
  ![[-matchT 2, matchT 1, matchT 2, matchT 1],
    [-matchT 1, matchT 2, matchT 1, matchT 2],
    [-matchT 1, matchT 1, matchT 1],
    [-matchT 0, matchT 0]]

/-- The signed exponent product of every polygon is the identity, by (2.3). -/
theorem polygonMatches_prod (j : Fin 4) : (polygonMatches j).prod = 1 := by
  fin_cases j
  case «0» => simpa [polygonMatches, mul_assoc] using polygon_monodromy.1
  case «1» => simpa [polygonMatches, mul_assoc] using polygon_monodromy.2.1
  case «2» => simpa [polygonMatches, mul_assoc] using polygon_monodromy.2.2.1
  case «3» => simpa [polygonMatches, mul_assoc] using polygon_monodromy.2.2.2

/-- Monomial coordinate circuits are smooth on the complex torus. -/
theorem contDiffOn_monomialCircuit (As : List (Matrix (Fin 2) (Fin 2) ℤ)) :
    ContDiffOn ℝ ∞ (monomialCircuit As) torusSet :=
  (contDiffOn_monomial As.prod).congr fun _p hp ↦ monomialCircuit_eq_monomial As hp

/-- Each of the four polygon return maps is the identity as a pointwise equality of maps. -/
theorem polygon_return_map (j : Fin 4) {p : ℂ × ℂ} (hp : p ∈ torusSet) :
    monomialCircuit (polygonMatches j) p = p :=
  (monomialCircuit_eq_monomial (polygonMatches j) hp).trans
    (by rw [polygonMatches_prod, monomial_one])

end ExoticS4.KnotBar
