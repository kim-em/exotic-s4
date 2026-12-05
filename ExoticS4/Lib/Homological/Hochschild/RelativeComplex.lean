module

public import ExoticS4.Lib.Homological.Hochschild.Normalization
public import ExoticS4.Lib.Homological.Hochschild.Complex
public import ExoticS4.Lib.Homological.GComplexTransport

/-!
# The relative normalized cyclic complex

The quotient of unreduced multilinear cyclic tensors by zero-weight bar tensors
carries the actual positive cyclic differential (X:3980–3984). The proved linear
normalization equivalence transports the bigrading and differential, giving a
`GComplex` on that quotient itself. Its surviving-word faces are the categorical
products in `Hochschild.boundary`, whose square-zero was proved before quotients.

This does not construct a differential or contraction on the unreduced complex.
For the matching category, degree-zero arrows are exactly scalar object identities,
as proved in `Lib/Annular/Normalization.lean`; there the quotient is relative to
matching idempotents. No geometric annular Hom comparison is asserted.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Hochschild.Unreduced

variable {k : Type} [CommRing k] (C : DGCat k)

/-- The normalized quotient itself, with the proved positive cyclic differential. -/
def relativeComplex : GComplex k :=
  (Hochschild.complex C).transport (normalizationEquiv C).symm

/-- A degree-preserving chain map includes the positive presentation into the quotient. -/
def relativeInsert : GComplex.Hom (Hochschild.complex C) (relativeComplex C) :=
  GComplex.transportMap _ _

/-- The inverse degree-preserving chain map recovers the positive presentation. -/
def relativeProject : GComplex.Hom (relativeComplex C) (Hochschild.complex C) :=
  GComplex.transportInv _ _

/-- The chain maps are inverse on the relative quotient. -/
theorem relativeInsert_project :
    (relativeInsert C).f ∘ₗ (relativeProject C).f = LinearMap.id :=
  normalizedInsert_project C

/-- The chain maps are inverse on positive chains. -/
theorem relativeProject_insert :
    (relativeProject C).f ∘ₗ (relativeInsert C).f = LinearMap.id :=
  normalizedProject_insert C

/-- The differential on any unreduced class is computed by its surviving positive words. -/
theorem relativeComplex_d_mkQ (x : Chains C) :
    (relativeComplex C).d ((degenerates C).mkQ x) =
      normalizedInsert C (Hochschild.boundary C (project C x)) := rfl

/-- On a surviving word the differential is the actual cyclic categorical boundary. -/
theorem relativeComplex_d_forget (w : Hochschild.Word C) :
    (relativeComplex C).d (normalizedTensor C (forget w)) =
      normalizedInsert C (Hochschild.boundary C (Hochschild.tensor C w)) := by
  rcases w with ⟨a, b, g, p⟩;
    simp only [normalizedTensor, relativeComplex_d_mkQ, project_tensor, forget,
    evaluate_forget, Hochschild.cyclic]
  rfl

/-- Relative normalized chains have no positive homological degrees. -/
theorem relativeComplex_degree_h {h q : ℤ} (hh : 0 < h) :
    (relativeComplex C).deg h q = ⊥ := by
  change (Hochschild.degree C h q).map _ = ⊥
  rw [Hochschild.degree_h C hh, Submodule.map_bot]

/-- Relative normalized chains have no negative combined degrees. -/
theorem relativeComplex_degree_delta {h q : ℤ} (hq : h + q < 0) :
    (relativeComplex C).deg h q = ⊥ := by
  change (Hochschild.degree C h q).map _ = ⊥
  rw [Hochschild.degree_delta C hq, Submodule.map_bot]

end ExoticS4.Hochschild.Unreduced
