module

public import ExoticS4.Lib.ArcGroup.ConstantDeterminant
public import ExoticS4.Lib.ArcGroup.JetFaithfulFlatness
import TauCeti.RingTheory.PowerSeries.Hensel

/-!
# From constant-determinant matrix jets to the projective quotient

The moving-wire map on points in the annular interface takes values in
`Jᵍ(k)`, the constant-determinant arc matrices. X §7, lines 4796–4808, uses
the induced morphism `P → J = L⁺PGL₂` on the central quotient. Over an
algebraically closed field with two invertible, every projective arc admits
a determinant-one representative because each unit of the power series ring
has a square root. Thus entrywise coverage for `Jᵍ(k)` gives projective jet
coverage. To deduce faithful flatness we retain the coordinate morphism of
the quotient and its compatibility with the matrix representation on points.
-/

@[expose] public section

noncomputable section

open CategoryTheory Matrix TauCeti WithConv
open TauCeti.HopfAlgebra
open scoped MatrixGroups PowerSeries

namespace ExoticS4.ArcGroup

universe u

variable {k : Type u} [Field k]

/-- Projectivization of constant-determinant arc matrices. -/
def projectivizeConstDet : constDetSubgroup k →* PGL(Fin 2, k⟦X⟧) :=
  ProjGenLinGroup.mk.comp (constDetSubgroup k).subtype

/-- Every projective arc is represented by a constant-determinant matrix
over an algebraically closed field of characteristic different from two. -/
theorem projectivizeConstDet_surjective [IsAlgClosed k] (h2 : (2 : k) ≠ 0) :
    Function.Surjective (projectivizeConstDet (k := k)) := by
  have hsq (r : k⟦X⟧ˣ) : ∃ s : k⟦X⟧ˣ, s ^ 2 = r := by
    obtain ⟨v, hv⟩ := PowerSeries.exists_pow_eq_of_isUnit (n := 2) (by simpa using h2) r.isUnit
    have hu : IsUnit v := isUnit_of_mul_isUnit_left (by rw [← pow_two, hv]; exact r.isUnit)
    exact ⟨hu.unit, Units.ext (by simpa using hv)⟩
  intro g
  obtain ⟨s, hs⟩ := ProjectiveSpecialLinearGroup.toPGL_surj_of_roots
    (n := Fin 2) (by simpa using hsq) g
  induction s using QuotientGroup.induction_on with
  | H s =>
    refine ⟨⟨SpecialLinearGroup.toGL s, mem_constDetSubgroup.mpr ⟨1, ?_⟩⟩, hs⟩
    simp

/-- Entrywise agreement at every order with all constant-determinant arcs
implies coverage of every positive projective jet. -/
theorem projectiveJet_surjective_of_constDet_trunc [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {Γ : Type*} (νg : Γ → constDetSubgroup k)
    (htrunc : ∀ (N : ℕ) (g : constDetSubgroup k), ∃ z, ∀ i j,
      PowerSeries.trunc N ((νg z).val.val i j) = PowerSeries.trunc N (g.val.val i j))
    (N : ℕ) [NeZero N] :
    Function.Surjective (fun z ↦ projectiveJet k N (projectivizeConstDet (νg z))) := by
  intro y
  obtain ⟨g, rfl⟩ := projectiveJet_surjective k N y
  obtain ⟨b, rfl⟩ := projectivizeConstDet_surjective h2 g
  obtain ⟨z, hz⟩ := htrunc N b
  refine ⟨z, ?_⟩
  change ProjGenLinGroup.map _ (ProjGenLinGroup.mk (νg z).val) =
    ProjGenLinGroup.map _ (ProjGenLinGroup.mk b.val)
  rw [ProjGenLinGroup.map_mk, ProjGenLinGroup.map_mk]
  apply congrArg ProjGenLinGroup.mk
  apply GeneralLinearGroup.ext
  intro i j
  change PowerSeries.jet k N ((νg z).val.val i j) = PowerSeries.jet k N (b.val.val i j)
  rw [PowerSeries.jet_apply, PowerSeries.jet_apply, hz]

/-- Entrywise finite-jet surjectivity of `νᵍ : Π(k) → Jᵍ(k)` proves faithful
flatness of `ν : P → J` once the latter morphism and the comparison of the
two maps on points have been supplied. -/
theorem faithfullyFlat_of_constDet_trunc [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {P : _root_.CommHopfAlgCat.{u} k} {Γ : Type*}
    (f : _root_.CommHopfAlgCat.of k (positiveLoopHopfAlgebra k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) ⟶ P)
    (points : Γ → WithConv (P →ₐ[k] k)) (νg : Γ → constDetSubgroup k)
    (hquot : ∀ z, loopOfSourcePoint f (points z) =
      projectiveMatrixPoint k _ (projectivizeConstDet (νg z)))
    (htrunc : ∀ (N : ℕ) (g : constDetSubgroup k), ∃ z, ∀ i j,
      PowerSeries.trunc N ((νg z).val.val i j) = PowerSeries.trunc N (g.val.val i j)) :
    f.hom.toAlgHom.toRingHom.FaithfullyFlat :=
  faithfullyFlat_of_projective_matrix_jets f points (fun z ↦ projectivizeConstDet (νg z))
    hquot fun N ↦ projectiveJet_surjective_of_constDet_trunc h2 νg htrunc (N + 1)

end ExoticS4.ArcGroup
