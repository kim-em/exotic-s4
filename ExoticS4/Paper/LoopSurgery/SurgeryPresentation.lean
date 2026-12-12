/-
The first homology of a surgery presentation of a 4-manifold.
-/
module

public import Mathlib
public import ExoticS4.Paper.LoopSurgery.LaurentFactor

/-!
# Surgery presentations and `H₁`

Paper F, at the start of Section 6 (l.3564-3568): for framed surgery on `r` disjoint circles in
`J_r = #^r (S¹ × S³)` along the surgery matrix `A ∈ M_r(ℤ)`, where `A j i` is the coefficient of
the `i`-th generator of `H₁(J_r; ℤ)` in the class of the `j`-th surgery circle,

  `H₁(W; ℤ) = coker A`.

This file proves the algebraic content of that sentence. The surgery presentation of `π₁(W)` has
one generator per surgery circle and one relator per circle, the relator being the class of that
circle in `H₁(J_r)`; abelianizing a presentation abelianizes its relators. Concretely, the
exponent vector of the `j`-th relator is the `j`-th row of `A`, so the abelianization of the
presented group is `(Fin r →₀ ℤ) ⧸ closure (range (fun j ↦ (A j)))`, which is
`(Fin r → ℤ) ⧸ Aᵀ ℤ^r` = `coker A` transported across `Finsupp.equivFunOnFinite`, i.e.
`CokerTranspose A`.

The topological input (the surgery description of `π₁`, excision, Mayer–Vietoris) is *not*
formalized here; as in `SurfaceClasses.lean`, the presentation is taken as the definition of the
group whose abelianization is `H₁(W; ℤ)`.

## Main declarations

* `surgeryRelator A j`: the `j`-th surgery relator in the free additive group on the generators.
* `surgeryExponentVector A j`: the exponent vector of the `j`-th relator (the `j`-th row of `A`).
* `abelianizationPresentedAddGroup`: the abelianization of a presented additive group, as the
  quotient of the free abelian group on the generators by the image of the normal closure of the
  relators.
* `abelianizationPresentedAddGroupQuotient`: the same, with the normal closure replaced by the
  closure of the images (the target is commutative).
* `abelianizationSurgeryPresentation`: the abelianization of the surgery presentation is
  `CokerTranspose A`.
* `natCard_abelianization_surgeryPresentation`: its cardinality is `|det A|` when `det A ≠ 0`.
-/

@[expose] public noncomputable section

namespace ExoticS4.LoopSurgery

open Finsupp Matrix

variable {M : Type*} [AddCommGroup M] {ι : Type*} {r : ℕ} (rels : Set (FreeAddGroup ι))

/-- The `j`-th surgery relator: the word `∏ᵢ xᵢ ^ (A j i)` in the free additive group on the
generators, read in increasing order of `i`. -/
def surgeryRelator (A : Matrix (Fin r) (Fin r) ℤ) (j : Fin r) : FreeAddGroup (Fin r) :=
  ((List.finRange r).map fun i => (A j i) • FreeAddGroup.of i).sum

/-- The abelianized `j`-th surgery relator, as an element of the free abelian group on the
generators: the class of the relator in `AddGroup.Abelianization (FreeAddGroup (Fin r))`,
identified with `FreeAddCommGroup (Fin r)`. -/
def surgeryRelAbelianized (A : Matrix (Fin r) (Fin r) ℤ) (j : Fin r) :
    FreeAddCommGroup (Fin r) :=
  @Finset.sum (Fin r) (FreeAddCommGroup (Fin r)) _ Finset.univ
    (fun i => (A j i) • FreeAddCommGroup.of i)

/-- The set of surgery relators: one per surgery circle. -/
def surgeryRelators (A : Matrix (Fin r) (Fin r) ℤ) : Set (FreeAddGroup (Fin r)) :=
  Set.range (surgeryRelator A)

/-- The exponent vector of the `j`-th surgery relator: the `j`-th row of `A`, as a finsupp. -/
def surgeryExponentVector (A : Matrix (Fin r) (Fin r) ℤ) (j : Fin r) : Fin r →₀ ℤ :=
  ∑ i, (A j i) • Finsupp.single i (1 : ℤ)

/-- The set of exponent vectors of the surgery relators: the rows of `A`. -/
def surgeryRelExponentSet (A : Matrix (Fin r) (Fin r) ℤ) : Set (Fin r →₀ ℤ) :=
  Set.range (surgeryExponentVector A)

/-- The abelianization of a presented additive group, as the quotient of the free abelian group
on the generators by the image of the normal closure of the relators. -/
def abelianizationPresentedAddGroup :
    AddGroup.Abelianization (PresentedAddGroup rels) ≃+
      AddGroup.Abelianization (FreeAddGroup ι) ⧸
        AddSubgroup.map (AddGroup.Abelianization.of (G := FreeAddGroup ι))
          (AddSubgroup.normalClosure rels) :=
  AddGroup.Abelianization.quotientAddEquiv (AddSubgroup.normalClosure rels)

/-- The image of the normal closure of the relators in the abelianization of the free group is
the normal closure of the images of the relators. -/
theorem map_normalClosure_of :
    AddSubgroup.map (AddGroup.Abelianization.of (G := FreeAddGroup ι))
        (AddSubgroup.normalClosure rels) =
      AddSubgroup.normalClosure
        ((AddGroup.Abelianization.of (G := FreeAddGroup ι)) '' rels) :=
  AddSubgroup.map_normalClosure rels _ (AddGroup.Abelianization.surjective_of _)

/-- The abelianization of a presented additive group is the free abelian group on the generators
modulo the normal closure of the images of the relators. -/
def abelianizationPresentedAddGroupQuotient :
    AddGroup.Abelianization (PresentedAddGroup rels) ≃+
      AddGroup.Abelianization (FreeAddGroup ι) ⧸
        AddSubgroup.normalClosure
          ((AddGroup.Abelianization.of (G := FreeAddGroup ι)) '' rels) :=
  (abelianizationPresentedAddGroup rels).trans <|
    QuotientAddGroup.congr _ _ (AddEquiv.refl _) (by
      rw [map_normalClosure_of rels]
      ext x; simp)

/-- `AddGroup.Abelianization.of` of the `j`-th surgery relator is the sum of the generators
with coefficients the `j`-th row of `A`. -/
theorem of_surgeryRelator (A : Matrix (Fin r) (Fin r) ℤ) (j : Fin r) :
    AddGroup.Abelianization.of (G := FreeAddGroup (Fin r)) (surgeryRelator A j) =
      ∑ i, (A j i) • (FreeAddCommGroup.of i : FreeAddCommGroup (Fin r)) := by
  unfold surgeryRelator
  rw [AddMonoidHom.map_list_sum, List.map_map]
  rw [← Fin.sum_univ_def]
  apply Finset.sum_congr rfl
  intro i _
  rfl

/-- The surgery presentation: one generator per surgery circle and the surgery matrix relator
per circle. -/
abbrev surgeryPresentation (A : Matrix (Fin r) (Fin r) ℤ) : Type :=
  PresentedAddGroup (surgeryRelators A)

/-- The exponents of the surgery relators are the rows of `A`, read through
`Finsupp.toFreeAddCommGroup`. -/
theorem surgeryRelAbelianized_eq_toFreeAddCommGroup (A : Matrix (Fin r) (Fin r) ℤ) (j : Fin r) :
    surgeryRelAbelianized A j = Finsupp.toFreeAddCommGroup (surgeryExponentVector A j) := by
  simp [surgeryRelAbelianized, surgeryExponentVector, Finsupp.toFreeAddCommGroup]

/-- In the commutative target, the normal closure of the abelianized relators is the closure. -/
theorem normalClosure_abelianized_eq_closure (A : Matrix (Fin r) (Fin r) ℤ) :
    AddSubgroup.normalClosure
        ((AddGroup.Abelianization.of (G := FreeAddGroup (Fin r))) '' surgeryRelators A) =
      AddSubgroup.closure
        ((AddGroup.Abelianization.of (G := FreeAddGroup (Fin r))) '' surgeryRelators A) :=
  AddSubgroup.normalClosure_eq_closure _

/-- The image of the relators under abelianization, written as a set of finsupp
vectors: it is the image of the rows of `A`. -/
theorem image_surgeryRelators_eq (A : Matrix (Fin r) (Fin r) ℤ) :
    (AddGroup.Abelianization.of (G := FreeAddGroup (Fin r))) '' surgeryRelators A =
      Finsupp.toFreeAddCommGroup '' surgeryRelExponentSet A := by
  ext y
  constructor
  · rintro ⟨w, ⟨j, rfl⟩, rfl⟩
    refine ⟨surgeryExponentVector A j, ⟨j, rfl⟩, ?_⟩
    exact (surgeryRelAbelianized_eq_toFreeAddCommGroup A j).symm.trans
      (of_surgeryRelator A j).symm
  · rintro ⟨v, ⟨j, rfl⟩, rfl⟩
    refine ⟨surgeryRelator A j, ⟨j, rfl⟩, ?_⟩
    refine ((surgeryRelAbelianized_eq_toFreeAddCommGroup A j).symm.trans
      (of_surgeryRelator A j).symm).symm

/-- The rows of `A` generate the relation lattice. -/
theorem relationLattice_eq_span_rows (A : Matrix (Fin r) (Fin r) ℤ) :
    relationLattice A = Submodule.span ℤ (Set.range fun j => A j) := by
  rw [relationLattice, exponentMap, Matrix.range_mulVecLin, Matrix.col_transpose]
  rfl

/-- The additive subgroup underlying the `ℤ`-span of a set is the closure of that set. -/
theorem span_toAddSubgroup_eq_closure (s : Set M) :
    (Submodule.span ℤ s).toAddSubgroup = AddSubgroup.closure s := by
  apply le_antisymm
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem x h => exact AddSubgroup.subset_closure h
    | zero => exact zero_mem _
    | add x y hx hy ihx ihy => exact add_mem ihx ihy
    | smul n x hx ih => exact zsmul_mem ih n
  · intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y hx hy ihx ihy => exact add_mem ihx ihy
    | neg x hx ih => exact neg_mem ih

/-- The rows of `A` are the images of the exponent vectors under the canonical linear
equivalence `Fin r →₀ ℤ ≃ₗ[ℤ] (Fin r → ℤ)`. -/
theorem range_eq_image_exponentVectors (A : Matrix (Fin r) (Fin r) ℤ) :
    Set.range A =
      (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)) '' surgeryRelExponentSet A := by
  ext v
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨surgeryExponentVector A j, ⟨j, rfl⟩, ?_⟩
    ext i
    change (surgeryExponentVector A j) i = A j i
    rw [surgeryExponentVector, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  · rintro ⟨w, ⟨j, rfl⟩, rfl⟩
    refine ⟨j, funext fun i => ?_⟩
    change A j i = (surgeryExponentVector A j) i
    rw [surgeryExponentVector, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]

/-- The image of the image of the exponent vectors is the set of exponent vectors, for the
`Finsupp ↔ FreeAddCommGroup` round trip. -/
theorem toFinsupp_image_toFreeAddCommGroup (s : Set (Fin r →₀ ℤ)) :
    (⇑FreeAddCommGroup.toFinsupp) '' (⇑Finsupp.toFreeAddCommGroup '' s) = s := by
  ext v
  constructor
  · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
    rwa [FreeAddCommGroup.toFinsupp_toFreeAddCommGroup]
  · intro hv
    exact ⟨Finsupp.toFreeAddCommGroup v, ⟨v, hv, rfl⟩,
      FreeAddCommGroup.toFinsupp_toFreeAddCommGroup v⟩

/-- The image of the surgery relators under `toFinsupp ∘ Abelianization.of` is the set of
exponent vectors, written via `surgeryRelExponentSet`. -/
theorem toFinsupp_image_surgeryRelators (A : Matrix (Fin r) (Fin r) ℤ) :
    (⇑FreeAddCommGroup.toFinsupp) ''
        ((AddGroup.Abelianization.of (G := FreeAddGroup (Fin r))) '' surgeryRelators A) =
      surgeryRelExponentSet A := by
  have h₂ : (⇑FreeAddCommGroup.toFinsupp) ''
        ((AddGroup.Abelianization.of (G := FreeAddGroup (Fin r))) '' surgeryRelators A) =
      (⇑FreeAddCommGroup.toFinsupp) ''
        (Finsupp.toFreeAddCommGroup '' surgeryRelExponentSet A) :=
    congrArg (Set.image (⇑FreeAddCommGroup.toFinsupp)) (image_surgeryRelators_eq A)
  rw [h₂]
  exact toFinsupp_image_toFreeAddCommGroup _

/-- The abelianization of the surgery presentation is `CokerTranspose A`:
`ℤ^r ⧸ Aᵀ ℤ^r`. This is the algebraic content of F l.3564-3568 (`H₁(W; ℤ) = coker A`). -/
noncomputable def abelianizationSurgeryPresentation (A : Matrix (Fin r) (Fin r) ℤ) :
    AddGroup.Abelianization (surgeryPresentation A) ≃+ CokerTranspose A := by
  let e₁ : AddGroup.Abelianization (FreeAddGroup (Fin r)) ≃+ (Fin r →₀ ℤ) :=
    FreeAddCommGroup.equivFinsupp (Fin r)
  let e₂ : (Fin r →₀ ℤ) ≃+ (Fin r → ℤ) :=
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).toAddEquiv
  have h₁ := abelianizationPresentedAddGroupQuotient (surgeryRelators A)
  rw [normalClosure_abelianized_eq_closure A] at h₁
  have h₂ : (AddSubgroup.closure
        ((AddGroup.Abelianization.of (G := FreeAddGroup (Fin r))) '' surgeryRelators A)).map
        (e₁ : AddGroup.Abelianization (FreeAddGroup (Fin r)) →+ (Fin r →₀ ℤ)) =
      AddSubgroup.closure (surgeryRelExponentSet A) := by
    rw [AddMonoidHom.map_closure]
    congr 1
    exact toFinsupp_image_surgeryRelators A
  have h₃ : (AddSubgroup.closure (surgeryRelExponentSet A)).map
        (e₂ : (Fin r →₀ ℤ) →+ (Fin r → ℤ)) =
      (relationLattice A).toAddSubgroup := by
    have h4 : (e₂ : (Fin r →₀ ℤ) →+ (Fin r → ℤ)) '' surgeryRelExponentSet A =
        Set.range A := (range_eq_image_exponentVectors A).symm
    rw [AddMonoidHom.map_closure, h4, ← span_toAddSubgroup_eq_closure,
      relationLattice_eq_span_rows]
  exact (h₁.trans (QuotientAddGroup.congr _ _ e₁ h₂)).trans
    (QuotientAddGroup.congr _ _ e₂ h₃)

/-- If `det A ≠ 0`, the abelianization of the surgery presentation has `|det A|` elements. -/
theorem natCard_abelianization_surgeryPresentation (A : Matrix (Fin r) (Fin r) ℤ) (hA : A.det ≠ 0) :
    Nat.card (AddGroup.Abelianization (surgeryPresentation A)) = A.det.natAbs := by
  rw [Nat.card_congr (abelianizationSurgeryPresentation A).toEquiv, natCard_cokerTranspose hA]

end ExoticS4.LoopSurgery
