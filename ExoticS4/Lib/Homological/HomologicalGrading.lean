/- The grading used for Koszul symmetry (F l.203–207, 1281–1283). -/
module

public import ExoticS4.Lib.Homological.Cohomology
public import Mathlib.Algebra.DirectSum.Module

/-! # The homological grading of total cohomology -/

@[expose] public section

namespace ExoticS4.GComplex

variable {k : Type} [CommRing k] (A : GComplex k)

/-- The sum of all quantum summands at one homological degree (F l.203–207). -/
def homologicalPiece (h : ℤ) : Submodule k A.H := ⨆ q, A.Hdeg h q

/-- A projection at the wrong homological degree kills a homogeneous label. -/
theorem HProj_eq_zero_of_mem_homologicalPiece {h : ℤ} {p : ℤ × ℤ}
    (hh : h ≠ p.1) {x : A.H} (hx : x ∈ A.homologicalPiece h) : A.HProj p x = 0 :=
  (iSup_le (fun q _ hy =>
    A.HProj_of_mem_ne (r := (h, q)) (fun e => hh (congrArg Prod.fst e)) hy) :
    A.homologicalPiece h ≤ LinearMap.ker (A.HProj p)) hx

/-- Every label has an internal direct-sum decomposition by homological degree,
as required for the Koszul signs of F l.203–207. -/
theorem homologicalPiece_internal : DirectSum.IsInternal A.homologicalPiece := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · intro h
    rw [Submodule.disjoint_def]
    intro x hx hy
    obtain ⟨s, hs⟩ := A.exists_sum_HProj x
    rw [hs]
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : p.1 = h
    · have hk : (⨆ j, ⨆ _ : j ≠ h, A.homologicalPiece j) ≤ LinearMap.ker (A.HProj p) :=
        iSup₂_le fun j hj y hy' =>
          A.HProj_eq_zero_of_mem_homologicalPiece (hp ▸ hj) hy'
      exact hk hy
    · exact A.HProj_eq_zero_of_mem_homologicalPiece (Ne.symm hp) hx
  · apply top_unique
    intro x _
    obtain ⟨s, hs⟩ := A.exists_sum_HProj x
    rw [hs]
    exact Submodule.sum_mem _ fun p _ => le_iSup A.homologicalPiece p.1
      (le_iSup (A.Hdeg p.1) p.2 (A.HProj_mem p x))

end ExoticS4.GComplex
