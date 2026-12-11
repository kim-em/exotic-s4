module

public import ExoticS4.Lib.Homological.RayReduction
public import ExoticS4.Lib.Homological.DGCat.Bishift

/-!
The "kernel argument" of Paper X, Section 11.5 (X l.7266–7277; shifted-cone setup X l.7236–7279;
notes-D §C.4 item 4), packaged.

Paper statement (X l.7266–7277): `f : M → M'` of bidegree `(2, -2)` (same `δ`), a family indexed
by lifts, `H` bounded above in `h` uniformly; if the shifted cone has cohomology in `δ ≥ 0`
then `M` has cohomology in `δ ≥ 0`.

Homological core: for `r : Hom (bidegShift C (-2) 2) C`, if `(cone r).CohGE N` and `C` is
bounded above in homological degree, then `C.CohGE (N + 1)`; a long exact sequence chase,
proved in `RayReduction.lean` as `CohGE_of_cone_CohGE_of_CohHLE_injective`.
`bidegShift C (-2) 2` is the paper's `C⟨2, -2⟩` (`(C⟨2, -2⟩)^{h,q} = C^{h+2, q-2}`); in the
`bishift` convention (`A⟨a, b⟩^{h,q} = A^{h-a, q-b}`) it is `C⟨-2, 2⟩`. The Lean statement
is phrased with `bidegShift` and the source is not an arbitrary bounded complex.
This file records the §11.5 conclusion `C.CohGE 0` explicitly, plus the `bishift` transport of
the `CohHLE` bound, and nothing else. No new homological algebra.
-/

@[expose] public section

namespace ExoticS4.GComplex.RayReduction

variable {k : Type} [CommRing k]

/-- `CohHLE` is preserved by a bishift, with the bound shifted by the homological degree.

Uses the shift convention `A⟨a, b⟩^{h,q} = A^{h-a, q-b}` (X l.211-217, X l.6966-6968): a class of
bidegree `(h, q)` in `A` has bidegree `(h + a, q + b)` in `A⟨a, b⟩`, so a homological bound `M`
for `A` becomes the bound `M + a` for `A⟨a, b⟩`. -/
theorem CohHLE_bishift {A : GComplex k} {a b M : ℤ} (h : A.CohHLE M) :
    (A.bishift a b).CohHLE (M + a) := by
  intro h' q hqh
  have hh : h' - a > M := by omega
  rw [bishift_Hdeg]
  exact h (h' - a) (q - b) hh

/-- **The kernel argument (single map), §11.5.** Let `r : Hom (bidegShift C (-2) 2) C` be a
map of bidegree `(2, -2)`, i.e. same `δ` (X l.7266-7277; shifted-cone setup X l.7236-7279;
shifted cone `⟨-1, 2⟩` raises `δ` by `1`, X l.7276-7278). If `(cone r).CohGE (-1)` and `C` is
bounded above in homological degree, then `C.CohGE 0`.

This is the conclusion used in the paper's second-pass argument: the shifted cone has
`δ ≥ 0` cohomology, the uniform upper bound on `h` turns it into vanishing below `δ = 0`. -/
theorem CohGE_zero_of_cone_of_CohHLE {C : GComplex k}
    (r : Hom (bidegShift C (-2 : ℤ) 2) C) {M : ℤ}
    (hcone : (cone r).CohGE (-1)) (hM : C.CohHLE M) : C.CohGE 0 := by
  have h := CohGE_of_cone_CohGE_of_CohHLE_injective (a := 2) (b := 2) (by omega) (by omega)
    r hcone hM
  rwa [show (-1 : ℤ) + 1 + (2 - 2 : ℤ) = 0 by norm_num] at h

/-- The same statement with the bound `(cone r).CohGE N` general (X l.7266-7277; shifted-cone
setup X l.7236-7279, `⟨-1, 2⟩` raises `δ` by `1`, X l.7276-7278). -/
theorem CohGE_of_cone_of_CohHLE {C : GComplex k}
    (r : Hom (bidegShift C (-2 : ℤ) 2) C) {M N : ℤ}
    (hcone : (cone r).CohGE N) (hM : C.CohHLE M) : C.CohGE (N + 1) := by
  have h := CohGE_of_cone_CohGE_of_CohHLE_injective (a := 2) (b := 2) (by omega) (by omega)
    r hcone hM
  rwa [show N + 1 + (2 - 2 : ℤ) = N + 1 by omega] at h

end ExoticS4.GComplex.RayReduction
