/-
The exceptional full-boundary layer, X l.5587–5644.
-/
module

public import ExoticS4.Paper.Handles.Relative
public import ExoticS4.Spikes.FullBoundaryPants
public import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! # The tested three-cuff cone -/

@[expose] public section

namespace ExoticS4.Handles

open Spikes.FullBoundaryPants

variable {k : Type} [Field k]

/-- The coordinates of the exceptional cofiber in the three degrees occupied by a
single mark. In the reflected reading the directed edges and cuff coordinates
are read in reflected order (X l.5591–5605, 5714–5715). The coordinate
comparison and the local splitting after testing are geometric inputs. -/
structure TestedCuffCone (E : GComplex k) where
  /-- The coefficient space after the local module test. -/
  coefficient : Type
  [add : AddCommGroup coefficient]
  [module : Module k coefficient]
  /-- Transport along the first oriented edge of the framed pants. -/
  A : coefficient ≃ₗ[k] coefficient
  /-- Transport along the second oriented edge of the framed pants. -/
  B : coefficient ≃ₗ[k] coefficient
  /-- Read the three suspended cuff edges in total degree zero. -/
  shiftedEdges : E.V →ₗ[k] coefficient × coefficient × coefficient
  /-- Read the pants edges and suspended cuff vertices in degree one. -/
  edgesAndShiftedVertices : E.V →ₗ[k] (coefficient × coefficient) ×
    (coefficient × coefficient × coefficient)
  /-- Read the pants vertex in total degree two. -/
  vertex : E.V →ₗ[k] coefficient
  below : ∀ h q, h + q < 0 → E.deg h q = ⊥
  zero_detect : ∀ h q, h + q = 0 → ∀ x ∈ E.deg h q, shiftedEdges x = 0 → x = 0
  zero_face : ∀ h q, h + q = 0 → ∀ x ∈ E.deg h q,
    let (u, v, w) := shiftedEdges x
    edgesAndShiftedVertices (E.d x) =
      (cuffToPants A.toLinearMap u v w, -cuffBoundary A.toLinearMap B.toLinearMap u v w)
  one_face : ∀ h q, h + q = 1 → ∀ x ∈ E.deg h q,
    let ((g, h'), (p, q', r)) := edgesAndShiftedVertices x
    vertex (E.d x) = (A g - g) + (B h' - h') + (p + q' + r)
  /-- A splitting of the simultaneous holonomy difference on this test. -/
  leftInverse : coefficient × coefficient →ₗ[k] coefficient
  split : ∀ x, leftInverse (A x - x, B x - x) = x

attribute [instance] TestedCuffCone.add TestedCuffCone.module

/-- The exceptional cofiber starts in degree one even after a nonflat test.
The splitting is used on the already tested coefficients (X l.5606–5644). -/
theorem TestedCuffCone.cohGE {E : GComplex k} (P : TestedCuffCone E) : E.CohGE 1 := by
  intro d hd
  rw [GComplex.Hδ, iSup_eq_bot]
  intro h
  rw [eq_bot_iff]
  rintro ξ ⟨⟨x, hx⟩, hxdeg, rfl⟩
  change E.d x = 0 at hx
  change x ∈ E.deg h (d - h) at hxdeg
  have hz : x = 0 := by
    by_cases hn : d < 0
    · simpa only [P.below h (d - h) (by omega), Submodule.mem_bot] using hxdeg
    · have h0 : h + (d - h) = 0 := by omega
      apply P.zero_detect h (d - h) h0 x hxdeg
      have hf := P.zero_face h (d - h) h0 x hxdeg
      rw [hx, map_zero] at hf
      let e := P.shiftedEdges x
      have hc : cuffBoundary P.A.toLinearMap P.B.toLinearMap e.1 e.2.1 e.2.2 = 0 :=
        neg_eq_zero.mp (congrArg Prod.snd hf.symm)
      have he : cuffToPants P.A.toLinearMap e.1 e.2.1 e.2.2 = 0 :=
        congrArg Prod.fst hf.symm
      obtain ⟨hu, hv, hA, hB⟩ := (cuffKernel _ _ _ _ _).1 ⟨hc, he⟩
      change P.A e.2.2 = e.2.2 at hA
      change P.B e.2.2 = e.2.2 at hB
      have hs := P.split e.2.2
      simp only [hA, hB, sub_self] at hs
      have hw : e.2.2 = 0 := hs.symm.trans (map_zero P.leftInverse)
      exact Prod.ext (hu.trans hw) (Prod.ext (hv.trans hw) hw)
  change E.cls x hx ∈ (⊥ : Submodule k E.H)
  rw [Submodule.mem_bot, GComplex.cls_eq_zero_iff_exists]
  exact ⟨0, by rw [hz, map_zero]⟩

section BaseChange

open TensorProduct

variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]

/-- A local left inverse of the simultaneous difference map survives an
arbitrary module test, including a nonflat one (X l.5638–5644). -/
theorem cuff_split_after_tensor (A B : W →ₗ[R] W) (r : W × W →ₗ[R] W)
    (hr : ∀ x, r (A x - x, B x - x) = x)
    (T : Type) [AddCommGroup T] [Module R T] :
    ∃ s : (T ⊗[R] W) × (T ⊗[R] W) →ₗ[R] (T ⊗[R] W), ∀ x,
      s (A.lTensor T x - x, B.lTensor T x - x) = x := by
  let s := (r.lTensor T).comp (TensorProduct.prodRight R R T W W).symm.toLinearMap
  refine ⟨s, ?_⟩
  let d := ((A.lTensor T) - LinearMap.id).prod ((B.lTensor T) - LinearMap.id)
  suffices hs : s.comp d = LinearMap.id from LinearMap.congr_fun hs
  refine TensorProduct.ext' fun t x => ?_
  simp [s, d, LinearMap.lTensor_tmul, ← TensorProduct.tmul_sub, hr]

end BaseChange

variable {C D : DGCat k}

/-- The filtration of the two local full cofibers after restriction of the
tests. Indices `(p,n)` stand for `(p+1, 2*(p+1)+n)`. The sole exceptional
layer is the three-cuff cone, with the other layers estimated by the graph
bound (X l.5587–5595, 5714–5715). -/
structure FullBoundaryFiltration (f : C.DGFunctor D) where
  /-- The associated layers tested by right modules. -/
  leftLayer : C.Obj → C.RightModule → ℕ → ℕ → GComplex k
  /-- The reflected layers tested by left modules. -/
  rightLayer : C.Obj → C.LeftModule → ℕ → ℕ → GComplex k
  leftFiltration : ∀ a T, T.CohGE 0 →
    GComplex.DoubleFiltered (DGCat.barTensor T (f.leftCofiber a)) (leftLayer a T)
  rightFiltration : ∀ a T, T.CohGE 0 →
    GComplex.DoubleFiltered (DGCat.barTensor (f.rightCofiber a) T) (rightLayer a T)
  /-- The three-cuff coordinate model on the left-module cofiber. -/
  leftCuff : ∀ a T, T.CohGE 0 → TestedCuffCone (leftLayer a T 0 0)
  /-- The reflected three-cuff coordinate model on the right-module cofiber. -/
  rightCuff : ∀ a T, T.CohGE 0 → TestedCuffCone (rightLayer a T 0 0)
  leftOrdinary : ∀ a T, T.CohGE 0 → ∀ p n, (p, n) ≠ (0, 0) →
    (leftLayer a T p n).CohGE ((p : ℤ) + n)
  rightOrdinary : ∀ a T, T.CohGE 0 → ∀ p n, (p, n) ≠ (0, 0) →
    (rightLayer a T p n).CohGE ((p : ℤ) + n)

/-- The characteristic-zero full-boundary estimate from the local filtrations.
The statement retains every connective test (X l.5573–5586, 5714–5715). -/
theorem FullBoundaryFiltration.strict {f : C.DGFunctor D} (P : FullBoundaryFiltration f) :
    f.IsStrict := by
  intro a
  constructor
  · intro T hT
    apply (P.leftFiltration a T hT).cohGE
    intro p n
    by_cases h : (p, n) = (0, 0)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact (P.leftCuff a T hT).cohGE
    · exact (P.leftOrdinary a T hT p n h).mono (by simp only [Prod.mk.injEq] at h; omega)
  · intro T hT
    apply (P.rightFiltration a T hT).cohGE
    intro p n
    by_cases h : (p, n) = (0, 0)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact (P.rightCuff a T hT).cohGE
    · exact (P.rightOrdinary a T hT p n h).mono (by simp only [Prod.mk.injEq] at h; omega)

end ExoticS4.Handles
