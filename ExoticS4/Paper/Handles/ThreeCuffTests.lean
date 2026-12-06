module

public import ExoticS4.Paper.Handles.ThreeCuffComplex
public import ExoticS4.Paper.Handles.CuffFiberDescent

/-!
# The three-cuff complex after coefficient tests

The cellular complex uses the transports after the module test. A simultaneous
retraction over the chart, including the retraction obtained from marked
geometric fibers, gives its lower cohomological bound (X 5638–5644).
-/

@[expose] public noncomputable section

namespace ExoticS4.Handles.ThreeCuff

open scoped TensorProduct

variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]
  (A B : W →ₗ[R] W) (T : Type) [AddCommGroup T] [Module R T]

/-- A chart splitting implies the degree-one estimate of the cellular cone after
every module test, including nonflat tests. -/
theorem tested_cohGE (s : W × W →ₗ[R] W) (hs : ∀ x, s (A x - x, B x - x) = x) :
    (complex (A.lTensor T) (B.lTensor T)).CohGE 1 := by
  obtain ⟨r, hr⟩ := cuff_split_after_tensor A B s hs T
  apply (cohGE_iff _ _).mpr
  intro z ha hb
  have eqn := hr z
  rw [ha, hb, sub_self] at eqn
  exact eqn.symm.trans (map_zero r)

/-- On a finite projective chart stage, the marked dense defect comparisons
on the maximal geometric fibers imply the tested cellular estimate. -/
theorem tested_cohGE_of_markedFibers [Module.Finite R W] [Module.Projective R W]
    (F : ∀ (I : Ideal R) [I.IsMaximal], HasDenseCuffFiber A B (AlgebraicClosure I.ResidueField)) :
    (complex (A.lTensor T) (B.lTensor T)).CohGE 1 := by
  obtain ⟨r, hr⟩ := cuff_split_of_geometricFibers A B fun I _ => (F I).fixed_eq_zero
  exact tested_cohGE A B T r hr

end ExoticS4.Handles.ThreeCuff
