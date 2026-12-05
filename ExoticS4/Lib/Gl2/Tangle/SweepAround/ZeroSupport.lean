/-
External-degree-zero endpoint reduction for MWW Section 3.6.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.Filtration

/-!
# R1 end clips see only the grade-preserving middle matrix

MWW arXiv:1907.12194, §3.6 (`k7-mww.txt`, lines 713–722), uses the
external-degree-zero support of the R1 clips to restrict the middle
comparison. The elementary endpoint reduction below needs no filtration
assumption. Filtration is needed separately to replace the grade-preserving
part of a composite with the composite of grade-preserving parts.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.SweepAround

open CategoryTheory

variable {A : Type*} [Category A] [Preadditive A]
  {V M N W : Mat_ A} {dM : M.ι → ℤ} {dN : N.ι → ℤ}
  {f : V ⟶ M} {g : N ⟶ W}

/-- A single nonzero path through degree-zero end supports sees the same middle
entry after restricting to its grade-preserving part (MWW §3.6). -/
theorem zeroSupported_sandwich_entry (m : M ⟶ N)
    (hf : ∀ i j, f i j ≠ 0 → dM j = 0)
    (hg : ∀ j l, g j l ≠ 0 → dN j = 0)
    (i : V.ι) (j : M.ι) (k : N.ι) (l : W.ι) :
    (f i j ≫ m j k) ≫ g k l = (f i j ≫ gradePart dM dN m j k) ≫ g k l := by
  by_cases hf0 : f i j = 0 <;> by_cases hg0 : g k l = 0 <;>
    simp_all only [gradePart, Limits.zero_comp, Limits.comp_zero]
  simp only [hf i j hf0, hg k l hg0, ite_true]

/-- Degree-zero-supported end maps discard all degree-changing middle entries.
This compares actual matrices; the restricted middle matrix need not be a chain map. -/
theorem zeroSupported_sandwich (m : M ⟶ N)
    (hf : ∀ i j, f i j ≠ 0 → dM j = 0)
    (hg : ∀ j l, g j l ≠ 0 → dN j = 0) :
    (f ≫ m) ≫ g = (f ≫ gradePart dM dN m) ≫ g := by
  funext i l
  simp only [Mat_.comp_apply, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
    zeroSupported_sandwich_entry m hf hg i j k l

end ExoticS4.Gl2.Tangle.SweepAround
