module

public import ExoticS4.Paper.Characters.PinResidueTraces
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.FiniteType

/-!
# The generated algebra of the mod-41 residue pin

At X l.1523–1536 the residue model must retain the whole finite generating set
of matrices and the eigenvalues on both common meridians of each bar. The
chosen product of regularity and face-open factors is inverted in the model.
The inputs are coordinates of the selected generic residue realization.
-/

@[expose] public section

namespace ExoticS4.Characters.Marking

open Matrix

variable {K : Type*} [Field K] [Algebra (ZMod 41) K] {r n : ℕ}

/-- The opened residue algebra of X l.1523–1536 and l.1567–1590. It is generated
by the scalar coordinates, entries of all the supplied generator matrices,
all four common-meridian eigenvalues and their inverses, and the open factor
and its inverse. -/
noncomputable def pinResidueAlgebra (scalar : Fin r → K)
    (matrix : Fin n → SpecialLinearGroup (Fin 2) K)
    (eigenvalue : Fin 4 → Kˣ) (openFactor : Kˣ) : Subalgebra (ZMod 41) K :=
  Algebra.adjoin (ZMod 41) (Set.range scalar ∪
    Set.range (fun q : Fin n × Fin 2 × Fin 2 ↦ (matrix q.1).val q.2.1 q.2.2) ∪
    Set.range (fun i ↦ (eigenvalue i : K)) ∪
    Set.range (fun i ↦ ((eigenvalue i)⁻¹ : Kˣ).val) ∪
    ({(openFactor : K), (openFactor⁻¹ : Kˣ).val} : Set K))

instance (scalar : Fin r → K) (matrix : Fin n → SpecialLinearGroup (Fin 2) K)
    (eigenvalue : Fin 4 → Kˣ) (openFactor : Kˣ) :
    Algebra.FiniteType (ZMod 41) (pinResidueAlgebra scalar matrix eigenvalue openFactor) := by
  apply Algebra.FiniteType.adjoin_of_finite
  exact ((((Set.finite_range _).union (Set.finite_range _)).union
    (Set.finite_range _)).union (Set.finite_range _)).union ((Set.finite_singleton _).insert _)

variable (scalar : Fin r → K) (matrix : Fin n → SpecialLinearGroup (Fin 2) K)
    (eigenvalue : Fin 4 → Kˣ) (openFactor : Kˣ)

local notation "A" => pinResidueAlgebra scalar matrix eigenvalue openFactor

/-- Each selected trace or auxiliary scalar can be read on the residue model
of X l.1523–1536. -/
noncomputable def pinResidueScalar (i : Fin r) : A :=
  ⟨scalar i, Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))⟩

/-- The supplied determinant-one matrices are defined over the generated
residue algebra in X l.1523–1529. -/
noncomputable def pinResidueMatrix (i : Fin n) : SpecialLinearGroup (Fin 2) A := by
  let M : Matrix (Fin 2) (Fin 2) A := fun a b ↦
    ⟨(matrix i).val a b, Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨i, a, b⟩, rfl⟩))))⟩
  let S := pinResidueAlgebra scalar matrix eigenvalue openFactor
  refine ⟨M, Subtype.val_injective ?_⟩
  change S.val.toRingHom M.det = S.val.toRingHom 1
  rw [RingHom.map_det, map_one]
  exact (matrix i).property

/-- The four common-meridian eigenvalues remain units in the model of
X l.1525–1526 and l.1535–1536. -/
noncomputable def pinResidueEigenvalue (i : Fin 4) : Aˣ where
  val := ⟨eigenvalue i, Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))⟩
  inv := ⟨↑((eigenvalue i)⁻¹), Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))⟩
  val_inv := Subtype.ext (eigenvalue i).val_inv
  inv_val := Subtype.ext (eigenvalue i).inv_val

/-- The product defining the principal open (X l.1529–1536, 1567–1590) is a
unit, so it remains nonzero under any specialization to a field. -/
noncomputable def pinResidueOpenFactor : Aˣ where
  val := ⟨openFactor, Algebra.subset_adjoin (Or.inr (Or.inl rfl))⟩
  inv := ⟨↑(openFactor⁻¹), Algebra.subset_adjoin (Or.inr (Or.inr rfl))⟩
  val_inv := Subtype.ext openFactor.val_inv
  inv_val := Subtype.ext openFactor.inv_val

/-- The specified trace functions of the actual residue algebra are transcendental
as soon as the corresponding traces of its supplied generic representation are
transcendental (X l.1507–1511, 1529–1536). -/
theorem transcendental_pinResidueAlgebra_traces {ι : Type*}
    (free common : Fin 2 → Fin r) (meridian : Fin 4 → Fin n)
    (cycle : ι → Fin 4) (power : ι → ℤ)
    (hfree : ∀ i, Transcendental (ZMod 41) (scalar (free i)))
    (hcommon : ∀ i, Transcendental (ZMod 41) (scalar (common i)))
    (hmeridian : ∀ i, Transcendental (ZMod 41) (SL2.tr (matrix (meridian i))))
    (hpower : ∀ i, power i ≠ 0) :
    ∀ i, Transcendental (ZMod 41) (pinResidueTraceSq
      (fun j ↦ pinResidueScalar scalar matrix eigenvalue openFactor (free j))
      (fun j ↦ pinResidueScalar scalar matrix eigenvalue openFactor (common j))
      (fun j ↦ pinResidueMatrix scalar matrix eigenvalue openFactor (meridian j))
      cycle power i) := by
  let : Fact (Nat.Prime 41) := ⟨by decide⟩
  let : NeZero (2 : ZMod 41) := ⟨by decide⟩
  let S := pinResidueAlgebra scalar matrix eigenvalue openFactor
  apply transcendental_pinResidueTraceSq
  · exact fun i h ↦ hfree i (h.algHom S.val)
  · exact fun i h ↦ hcommon i (h.algHom S.val)
  · intro i h
    apply hmeridian i
    have ht := h.algHom S.val
    have heq : S.val (SL2.tr (pinResidueMatrix scalar matrix eigenvalue openFactor (meridian i))) =
        SL2.tr (matrix (meridian i)) := by
      simp only [SL2.tr, Matrix.trace, Fin.sum_univ_two]
      rfl
    exact heq ▸ ht
  · exact hpower

end ExoticS4.Characters.Marking
