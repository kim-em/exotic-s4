/-
Composition of the external-filtration comparison used in MWW Corollary 3.14 and §3.6.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Cx

/-!
# Filtered sweep components

MWW arXiv:1907.12194, Lemma 3.12, Proposition 3.13 and Corollary 3.14
(`k7-mww.txt`, lines 674–701), compare the filtration-preserving parts of the
front/back RIII passages. Section 3.6, lines 713–722, uses that strictly increasing
parts cannot contribute between endpoints of external degree zero.

These results are proved here for matrices in any preadditive category, including
actual foam-valued chain-map matrices. The filtration and agreement of the local
mixed-sign RIII maps are separate inputs; neither is inferred from an arbitrary
homotopy representative. Both sides use MWW homological degree. Their crossing
signs can give different degrees to corresponding webs.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.SweepAround

open CategoryTheory

variable {A : Type*} [Category A] [Preadditive A]
  {M N K : Mat_ A} {dM : M.ι → ℤ} {dN : N.ι → ℤ} {dK : K.ι → ℤ}

/-- A matrix does not decrease the specified external degree on its support. -/
def Filtered (dM : M.ι → ℤ) (dN : N.ι → ℤ) (f : M ⟶ N) : Prop :=
  ∀ i j, f i j ≠ 0 → dM i ≤ dN j

namespace Filtered

/-- Nonzero composites have a nonzero intermediate path, so remain filtered. -/
theorem comp {f : M ⟶ N} {g : N ⟶ K} (hf : Filtered dM dN f)
    (hg : Filtered dN dK g) : Filtered dM dK (f ≫ g) :=
  fun i k h =>
    let ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (fun hz => h ((Mat_.comp_apply f g i k).trans hz))
    (hf i j (fun hz => hj ((congrArg (fun x => x ≫ g j k) hz).trans
      Limits.zero_comp))).trans
      (hg j k (fun hz => hj ((congrArg (fun x => f i j ≫ x) hz).trans
        Limits.comp_zero)))

/-- At equal-degree endpoints every nonzero two-step path has the same middle degree.
This is the reason increasing components disappear in MWW §3.6, lines 713–722. -/
theorem middle_degree {f : M ⟶ N} {g : N ⟶ K} (hf : Filtered dM dN f)
    (hg : Filtered dN dK g) {i : M.ι} {j : N.ι} {k : K.ι}
    (hik : dM i = dK k) (h : f i j ≫ g j k ≠ 0) : dN j = dM i :=
  le_antisymm
    ((hg j k (fun hz => h ((congrArg (fun x => f i j ≫ x) hz).trans
      Limits.comp_zero))).trans_eq hik.symm)
    (hf i j (fun hz => h ((congrArg (fun x => x ≫ g j k) hz).trans
      Limits.zero_comp)))

/-- If the middle grade differs, the two-step contribution is zero. -/
theorem entry_comp_eq_zero {f : M ⟶ N} {g : N ⟶ K} (hf : Filtered dM dN f)
    (hg : Filtered dN dK g) {i : M.ι} {j : N.ι} {k : K.ι}
    (hik : dM i = dK k) (hij : dN j ≠ dM i) : f i j ≫ g j k = 0 :=
  Classical.byContradiction fun h => hij (hf.middle_degree hg hik h)

end Filtered

/-- The grade-preserving part of a matrix. This need not itself be a chain map. -/
def gradePart (dM : M.ι → ℤ) (dN : N.ι → ℤ) (f : M ⟶ N) : M ⟶ N :=
  fun i j => if dM i = dN j then f i j else 0

/-- Reversing all external degrees leaves the grade-preserving part unchanged.
This gives the same equal-grade part when translating from cohomological degree. -/
theorem gradePart_neg (f : M ⟶ N) :
    gradePart (fun i => -dM i) (fun j => -dN j) f = gradePart dM dN f := by
  funext i j
  simp only [gradePart, neg_inj]

/-- Two-step path calculation behind the multiplicativity of the grade-preserving part. -/
theorem gradePart_comp_entry {f : M ⟶ N} {g : N ⟶ K} (hf : Filtered dM dN f)
    (hg : Filtered dN dK g) (i : M.ι) (j : N.ι) (k : K.ι) :
    (if dM i = dK k then f i j ≫ g j k else 0) =
      gradePart dM dN f i j ≫ gradePart dN dK g j k := by
  unfold gradePart
  split_ifs with hik hij hjk hjk hij hjk hjk <;>
    simp_all [Limits.zero_comp, Limits.comp_zero, hf.entry_comp_eq_zero hg]

/-- Grade-preserving parts multiply for filtered matrices. Strictly increasing
components never return to the starting grade, even if their summands cancel. -/
theorem gradePart_comp {f : M ⟶ N} {g : N ⟶ K} (hf : Filtered dM dN f)
    (hg : Filtered dN dK g) :
    gradePart dM dK (f ≫ g) = gradePart dM dN f ≫ gradePart dN dK g := by
  funext i k
  simpa only [gradePart, Mat_.comp_apply, Finset.sum_ite_irrel, Finset.sum_const_zero]
    using (Finset.sum_congr rfl fun j _ => gradePart_comp_entry hf hg i j k)

/-- A local front/back comparison in MWW homological degree. The front and back
crossing signs can give opposite degrees to corresponding webs. The agreement
field concerns the grade-preserving components of MWW Proposition 3.13. -/
structure FilteredComparison (pM mM : M.ι → ℤ) (pN mN : N.ι → ℤ) where
  /-- The specified front passage matrix, in MWW Proposition 3.13. -/
  front : M ⟶ N
  /-- The specified back passage matrix, in MWW Proposition 3.13. -/
  back : M ⟶ N
  front_filtered : Filtered pM pN front
  back_filtered : Filtered mM mN back
  agree : gradePart pM pN front = gradePart mM mN back

namespace FilteredComparison

variable {pM mM : M.ι → ℤ} {pN mN : N.ι → ℤ} {pK mK : K.ι → ℤ}

/-- MWW Corollary 3.14: comparison is closed under composition, and therefore under
any finite sequence of RIII passages. This includes changing cube index types. -/
def comp (f : FilteredComparison pM mM pN mN)
    (g : FilteredComparison pN mN pK mK) : FilteredComparison pM mM pK mK where
  front := f.front ≫ g.front
  back := f.back ≫ g.back
  front_filtered := f.front_filtered.comp g.front_filtered
  back_filtered := f.back_filtered.comp g.back_filtered
  agree := (gradePart_comp f.front_filtered g.front_filtered).trans
    ((congrArg₂ (fun (a : M ⟶ N) (b : N ⟶ K) => a ≫ b) f.agree g.agree).trans
      (gradePart_comp f.back_filtered g.back_filtered).symm)

/-- At endpoints of equal degree on both sides, the full components agree. The
common degree may be zero as in MWW §3.6, or any other fixed degree. -/
theorem entry_eq (f : FilteredComparison pM mM pN mN) (i : M.ι) (j : N.ι)
    (hp : pM i = pN j) (hm : mM i = mN j) : f.front i j = f.back i j := by
  simpa only [gradePart, ite_eq_left hp, ite_eq_left hm] using congrArg (fun a => a i j) f.agree

end FilteredComparison

end ExoticS4.Gl2.Tangle.SweepAround
