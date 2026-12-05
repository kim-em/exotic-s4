module

public import ExoticS4.Lib.Homological.Hochschild.UnreducedDescent
public import ExoticS4.Lib.Homological.Hochschild.Normalization

/-!
# Positive cyclic tensors form a subcomplex of unreduced tensors

The inclusion from relative normalization is compatible with the independently
constructed unreduced differential, in all bar lengths (X l.3980–3984). This is a
chain embedding, not the unproved quasi-isomorphism of cyclic normalization.
-/

@[expose] public noncomputable section

namespace ExoticS4.Hochschild.Unreduced

variable {k : Type} [CommRing k] {C : DGCat k}

/-- Including positive paths preserves each actual internal/last contraction. -/
theorem headTensor_forget {a b c e : C.Obj} (g : Arrow C e a)
    (p : Hochschild.Path C a b) (f : Arrow C b c) (hf : 0 < f.weight)
    (s : Hochschild.Path C c e) :
    headTensor g (Path.forget p) f (Path.forget s) =
      insert C (Hochschild.headTensor g p f hf s) := by
  cases s <;> simp [headTensor, Hochschild.headTensor, OpenWord.contract,
    Hochschild.OpenWord.contract, Path.forget, forget, Hochschild.cyclic,
    cyclic, Path.forget_append]

/-- The full internal/last-face boundary commutes with positive inclusion. -/
theorem tailEval_forget {a b e : C.Obj} (g : Arrow C e a)
    (p : Hochschild.Path C a b) (s : Hochschild.Path C b e) :
    tailEval g (Path.forget p) (Path.forget s) = insert C (Hochschild.tailEval g p s) := by
  induction s with
  | nil => simp [Path.forget]
  | cons f hf s ih =>
    simpa only [Path.forget, tailEval_cons, Hochschild.tailEval_cons, map_sub,
      Path.forget_append] using
      congrArg₂ (· - ·) (headTensor_forget g p f hf s)
        (ih g (p.append (.cons f hf (.nil _))))

/-- The face which moves the cyclic base also commutes with inclusion. -/
theorem firstEval_forget (w : Hochschild.Word C) :
    firstEval (forget w) = insert C (Hochschild.firstEval w) := by
  rcases w with ⟨a, e, g, p⟩
  cases p with
  | nil => simp [firstEval, Hochschild.firstEval, firstFace, Hochschild.firstFace,
      forget, Path.forget]
  | cons f hf p => exact (insert_tensor C (⟨_, _, g.comp f, p⟩ : Hochschild.Word C)).symm

/-- All cyclic faces agree before and after retaining positive words. -/
theorem boundaryEval_forget (w : Hochschild.Word C) :
    boundaryEval (forget w) = insert C (Hochschild.boundaryEval w) := by
  rcases w with ⟨a, e, g, p⟩
  change boundaryEval (cyclic C g (Path.forget p)) =
    insert C (Hochschild.boundaryEval (Hochschild.cyclic C g p))
  rw [boundaryEval_eq, Hochschild.boundaryEval_eq, map_sub]
  exact congrArg₂ (· - ·) (firstEval_forget (Hochschild.cyclic C g p))
    (tailEval_forget g (.nil a) p)

/-- The existing positive inclusion is a chain map for the actual unreduced boundary. -/
theorem boundary_insert : boundary C ∘ₗ insert C = insert C ∘ₗ Hochschild.boundary C := by
  apply (Hochschild.relations C).linearMap_qext
  refine Finsupp.lhom_ext fun w r => ?_
  simpa only [LinearMap.comp_apply, insert_mkQ, Hochschild.boundary_mkQ,
    insertRaw_single, map_smul, boundary_tensor, Hochschild.rawBoundary_single,
    Hochschild.boundaryEval] using
    congrArg (r • ·) (boundaryEval_forget w)

end ExoticS4.Hochschild.Unreduced
