module

public import ExoticS4.Lib.Annular.Normalization
public import ExoticS4.Lib.Homological.Hochschild.RelativeComplex

/-!
# Relative normalized matching chains

For the matching category, the zero-weight diagonal morphisms are precisely scalar
identities (`matching_hom_self_zero`), and off-diagonal zero-weight morphisms vanish
(`matching_hom_zero_of_ne`). Consequently the relative zero-weight quotient of cyclic
tensors is normalization at the matching idempotents (paper X, lines 3980–3984).

This file puts the actual cyclic differential and internal bigrading on that quotient,
with inverse chain maps to the positive presentation and proved chain support. It does
not identify either presentation with geometric annular Homs or construct an
unnormalized-bar contraction.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Gl2.Annular

open Hochschild.Unreduced

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}
  (hT : Transcendental k P.teeVal)

/-- Normalized matching tensors, as an actual quotient by degenerate bar tensors. -/
def normalizedComplex {m : ℕ} (r : Matching m) : GComplex k :=
  relativeComplex (matchingDisk hT r)

/-- The positive presentation maps into the relative matching-idempotent quotient. -/
def normalizedInsert {m : ℕ} (r : Matching m) :
    GComplex.Hom (complex hT r) (normalizedComplex hT r) :=
  relativeInsert (matchingDisk hT r)

/-- The inverse map projects onto the surviving positive bar letters. -/
def normalizedProject {m : ℕ} (r : Matching m) :
    GComplex.Hom (normalizedComplex hT r) (complex hT r) :=
  relativeProject (matchingDisk hT r)

/-- Every matching identity in a suspended bar position is degenerate. -/
theorem matching_identity_degenerate {m : ℕ} (r : Matching m)
    {a b e : (matchingDisk hT r).Obj} (g : Hochschild.Arrow (matchingDisk hT r) e a)
    (p : Path (matchingDisk hT r) a b) (s : Path (matchingDisk hT r) b e) :
    tensor (matchingDisk hT r)
      (barSlot (matchingDisk hT r) g p
        ⟨0, (matchingDisk hT r).id b, (matchingDisk hT r).id_deg b⟩ s) ∈
      degenerates (matchingDisk hT r) := by
  exact Submodule.subset_span ⟨_, by simp [barSlot, cyclic, Path.positive_append,
    Path.Positive], rfl⟩

/-- The actual relative normalized complex has homological support `h ≤ 0`. -/
theorem normalizedComplex_degree_h {m : ℕ} (r : Matching m) {h q : ℤ} (hh : 0 < h) :
    (normalizedComplex hT r).deg h q = ⊥ := relativeComplex_degree_h _ hh

/-- The actual relative normalized complex has combined-degree support `h + q ≥ 0`. -/
theorem normalizedComplex_degree_delta {m : ℕ} (r : Matching m)
    {h q : ℤ} (hq : h + q < 0) :
    (normalizedComplex hT r).deg h q = ⊥ := relativeComplex_degree_delta _ hq

end ExoticS4.Gl2.Annular
