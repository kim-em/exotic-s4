module

public import ExoticS4.Lib.Annular.RelativeChains
public import ExoticS4.Lib.Homological.Hochschild.CyclicContraction

/-!
# Unreduced cyclic matching chains and their degenerate contraction

By `matching_hom_self_zero` and `matching_hom_zero_of_ne`, the matching disk category
`matchingDisk hT r` (and `Arc₀.dgCat hT` itself) satisfies `ScalarWeightZero`: every
weight-zero morphism vanishes off the diagonal and is a scalar object identity on the
diagonal (paper X, lines 3980–3984).

Specializing `Hochschild.Unreduced.CyclicContraction` gives:
- `unreducedComplex hT r : GComplex k`, the full unreduced cyclic Hochschild complex;
- preservation and explicit chain contraction of `degenerates (matchingDisk hT r)`;
- chain homotopy equivalences (`QuasiIso` over any commutative ring `k`) between
  `unreducedComplex hT r`, `complex hT r`, and `normalizedComplex hT r`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Gl2.Annular

open Hochschild Hochschild.Unreduced

variable {O : Type} [Fintype O] {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}
  (hT : Transcendental k P.teeVal)

/-- `Arc₀.dgCat hT` satisfies the scalar-identity weight-zero property. -/
instance arc_scalarWeightZero : ScalarWeightZero (Arc₀.dgCat (O := O) hT) where
  zero_of_ne hab f hf := by
    have hmem : f.val ∈ Arc₀.homDeg hT _ _ 0 := by
      simpa [Arc₀.dgCat, Arc₀.homComplex, hf] using f.homogeneous
    exact (Submodule.mem_bot k).1 (homDeg_zero_of_ne hT _ _ hab ▸ hmem)
  exists_smul_id f hf := by
    have hmem : f.val ∈ Arc₀.homDeg hT _ _ 0 := by
      simpa [Arc₀.dgCat, Arc₀.homComplex, hf] using f.homogeneous
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (homDeg_self_zero (O := O) hT _ ▸ hmem)
    exact ⟨t, ht.symm⟩

/-- `matchingDisk hT r` satisfies `ScalarWeightZero` over any commutative ring `k`. -/
instance matching_scalarWeightZero {m : ℕ} (r : Matching m) :
    ScalarWeightZero (matchingDisk hT r) where
  zero_of_ne hab f hf := by
    have hmem : f.val ∈ ((matchingDisk hT r).Hom _ _).deg 0 0 := by
      simpa [hf] using f.homogeneous
    exact (Submodule.mem_bot k).1 (matching_hom_zero_of_ne hT r _ _ hab ▸ hmem)
  exists_smul_id f hf := by
    have hmem : f.val ∈ ((matchingDisk hT r).Hom _ _).deg 0 0 := by
      simpa [hf] using f.homogeneous
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (matching_hom_self_zero hT r _ ▸ hmem)
    exact ⟨t, ht.symm⟩

/-- The full unreduced cyclic Hochschild `GComplex` of the matching disk category. -/
def unreducedComplex {m : ℕ} (r : Matching m) : GComplex k :=
  Hochschild.Unreduced.complex (matchingDisk hT r)

/-- Degree-preserving chain inclusion of positive matching chains into unreduced chains. -/
def unreducedInsert {m : ℕ} (r : Matching m) :
    GComplex.Hom (complex hT r) (unreducedComplex hT r) :=
  insertHom (matchingDisk hT r)

/-- Degree-preserving chain projection from unreduced matching chains to positive chains. -/
def unreducedProject {m : ℕ} (r : Matching m) :
    GComplex.Hom (unreducedComplex hT r) (complex hT r) :=
  projectHom (matchingDisk hT r)

/-- Degree-preserving quotient chain map from unreduced matching chains to normalized chains. -/
def unreducedMkQ {m : ℕ} (r : Matching m) :
    GComplex.Hom (unreducedComplex hT r) (normalizedComplex hT r) :=
  mkQHom (matchingDisk hT r)

/-- The cyclic degenerate contracting homotopy on `unreducedComplex hT r`. -/
def unreducedHomotopy {m : ℕ} (r : Matching m) :
    (unreducedComplex hT r).V →ₗ[k] (unreducedComplex hT r).V :=
  homotopy (matchingDisk hT r)

/-- Strong deformation retraction of unreduced matching chains onto positive chains. -/
theorem unreduced_contraction {m : ℕ} (r : Matching m) :
    (unreducedComplex hT r).d ∘ₗ unreducedHomotopy hT r +
      unreducedHomotopy hT r ∘ₗ (unreducedComplex hT r).d =
      LinearMap.id - (unreducedInsert hT r).f ∘ₗ (unreducedProject hT r).f :=
  boundary_comp_homotopy_add (matchingDisk hT r)

/-- `unreducedInsert` is a quasi-isomorphism over any commutative ring `k`. -/
theorem unreducedInsert_quasiIso {m : ℕ} (r : Matching m) :
    (unreducedInsert hT r).QuasiIso :=
  insertHom_quasiIso (matchingDisk hT r)

/-- `unreducedProject` is a quasi-isomorphism over any commutative ring `k`. -/
theorem unreducedProject_quasiIso {m : ℕ} (r : Matching m) :
    (unreducedProject hT r).QuasiIso :=
  projectHom_quasiIso (matchingDisk hT r)

/-- Quotienting unreduced matching chains by degenerate tensors is a quasi-isomorphism. -/
theorem unreducedMkQ_quasiIso {m : ℕ} (r : Matching m) :
    (unreducedMkQ hT r).QuasiIso :=
  mkQHom_quasiIso (matchingDisk hT r)

end ExoticS4.Gl2.Annular
