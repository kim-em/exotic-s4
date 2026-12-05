/-
Path-order fundamental groups for paper X, Section 2.3.
-/
module

public import ExoticS4.Paper.Manifold.PathSquare

/-!
# From path homotopies to the bundle relations

Paper X l.736–745 writes products in path order. Mathlib's `FundamentalGroup` is the
endomorphism group of the fundamental groupoid and uses composition order. We therefore use
its opposite group. In particular `pathClass (a.trans b) = pathClass a * pathClass b`.

These conventions are used when checking the six fields of `Pi1.BundleRel` from geometric
path identities.
-/

@[expose] public section

namespace ExoticS4.KnotBar

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- The fundamental group with multiplication in the paper's path order (X l.736). -/
abbrev PathGroup (X : Type*) [TopologicalSpace X] (x : X) :=
  (FundamentalGroup X x)ᵐᵒᵖ

/-- The path-order class of a based loop. -/
noncomputable def pathClass (a : Path x x) : PathGroup X x :=
  MulOpposite.op (FundamentalGroup.fromPath (.mk a))

@[simp] theorem pathClass_refl : pathClass (Path.refl x) = 1 := rfl

@[simp] theorem pathClass_trans (a b : Path x x) :
    pathClass (a.trans b) = pathClass a * pathClass b := rfl

@[simp] theorem pathClass_symm (a : Path x x) : pathClass a.symm = (pathClass a)⁻¹ := rfl

/-- A path homotopy gives equality in the opposite fundamental group. -/
theorem pathClass_eq {a b : Path x x} (h : a.Homotopic b) : pathClass a = pathClass b :=
  congrArg (fun q ↦ MulOpposite.op (FundamentalGroup.fromPath q))
    (Path.Homotopic.Quotient.eq.2 h)

/-- The square relation `q · b ≃ b · p` becomes the first relation in (2.4), with the
conjugation direction fixed explicitly. -/
theorem pathClass_conj {a b c : Path x x} (h : (a.trans b).Homotopic (b.trans c)) :
    (pathClass b)⁻¹ * pathClass a * pathClass b = pathClass c := by
  have e := pathClass_eq h
  simpa only [pathClass_trans, mul_assoc, inv_mul_cancel_left] using
    congrArg (fun g ↦ (pathClass b)⁻¹ * g) e

/-- Returning to Mathlib's group amounts to reversing every marked loop. This is a group
isomorphism, so the path-order presentation can be used with the standard fundamental group. -/
noncomputable def pathGroupEquiv : PathGroup X x ≃* FundamentalGroup X x :=
  (MulEquiv.inv' (FundamentalGroup X x)).symm

@[simp] theorem pathGroupEquiv_pathClass (a : Path x x) :
    pathGroupEquiv (pathClass a) = FundamentalGroup.fromPath (.mk a.symm) := rfl

end ExoticS4.KnotBar
