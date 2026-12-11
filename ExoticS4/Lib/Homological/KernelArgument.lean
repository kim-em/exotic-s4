module

public import ExoticS4.Lib.Homological.RayReduction
public import ExoticS4.Lib.Homological.DGCat.Bishift

/-!
The "kernel argument" of Paper X, Section 11.5 (notes-D §C.4 item 4, l.7266–7277), packaged.

Paper statement (notes-D): `f : M → M'` of bidegree `(2, -2)` (same `δ`), a family indexed by
lifts, `H` bounded above in `h` uniformly; if the shifted cone has cohomology in `δ ≥ 0`
then `M` has cohomology in `δ ≥ 0`.

Homological core: if `(cone f).CohGE N` and `M` is bounded above in homological degree, then
`M'.CohGE (N + 1)` — a long exact sequence chase, proved in `RayReduction.lean` as
`CohGE_of_cone_CohGE_of_CohHLE_injective` (via `CohGE_of_cone_two_negTwo_of_CohHLE`).
This file records the §11.5 conclusion `C.CohGE 0` explicitly, plus the `bishift` transport of
the `CohHLE` bound, and nothing else. No new homological algebra.
-/

@[expose] public section

namespace ExoticS4.GComplex.RayReduction

variable {k : Type} [CommRing k]

/-- `CohHLE` is preserved by a bishift, with the bound shifted by the homological degree. -/
theorem CohHLE_bishift {A : GComplex k} {a b M : ℤ} (h : A.CohHLE M) :
    (A.bishift a b).CohHLE (M + a) := by
  intro h' q hqh
  have hh : h' - a > M := by omega
  rw [bishift_Hdeg]
  exact h (h' - a) (q - b) hh

/-- **The kernel argument (single map), §11.5.** Let `r : Hom (bidegShift C (-2) 2) C` be a
map of bidegree `(2, -2)`, i.e. same `δ`. If `(cone r).CohGE (-1)` and `C` is bounded above in
homological degree, then `C.CohGE 0`.

This is the conclusion used in the paper's second-pass argument: the shifted cone has
`δ ≥ 0` cohomology, the uniform upper bound on `h` turns it into vanishing below `δ = 0`. -/
theorem CohGE_zero_of_cone_of_CohHLE {C : GComplex k}
    (r : Hom (bidegShift C (-2 : ℤ) 2) C) {M : ℤ}
    (hcone : (cone r).CohGE (-1)) (hM : C.CohHLE M) : C.CohGE 0 := by
  have h := CohGE_of_cone_CohGE_of_CohHLE_injective (a := 2) (b := 2) (by omega) (by omega)
    r hcone hM
  rwa [show (-1 : ℤ) + 1 + (2 - 2 : ℤ) = 0 by norm_num] at h

/-- The same statement with the bound `(cone r).CohGE N` general. -/
theorem CohGE_of_cone_of_CohHLE {C : GComplex k}
    (r : Hom (bidegShift C (-2 : ℤ) 2) C) {M N : ℤ}
    (hcone : (cone r).CohGE N) (hM : C.CohHLE M) : C.CohGE (N + 1) := by
  have h := CohGE_of_cone_CohGE_of_CohHLE_injective (a := 2) (b := 2) (by omega) (by omega)
    r hcone hM
  rwa [show N + 1 + (2 - 2 : ℤ) = N + 1 by omega] at h

end ExoticS4.GComplex.RayReduction
