import ExoticS4.Lib.Annular.IdentitySector
import ExoticS4.Paper.PlanarHom.AnnularBound
import ExoticS4.Paper.PlanarHom.Catalan

/-!
# Catalan rank of the matching identity sector

The actual matching cyclic complex and its relative normalized presentation have
`catalan m` chains and cohomology classes in bidegree `(0,0)` (X lines 3980–3984;
the endomorphism count in Proposition 7.2). Only the previously proved support and
scalar-identity results are used. This does not supply the geometric annular Hom
comparison, and hence does not construct `AnnularTheory.end_rank` or `AnnularCutModel`.
-/

noncomputable section

namespace ExoticS4.Gl2.Annular

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [Field k] [Algebra k R] {P : Pigments R}
  (hT : Transcendental k P.teeVal)

private noncomputable instance matchingFintype (m : ℕ) : Fintype (Matching m) :=
  letI := Fintype.ofFinite (PlanarHom.Matching (2 * m))
  Fintype.ofEquiv (PlanarHom.Matching (2 * m)) (Matching.equivPlanarHom m).symm

/-- The actual identity chain sector has Catalan rank (X lines 3980–3984). -/
theorem finrank_degree_zero {m : ℕ} (r : Matching m) :
    Module.finrank k ((complex hT r).deg 0 0) = catalan m := by
  rw [← (identitySectorEquiv hT r).finrank_eq, Module.finrank_finsupp_self,
    ← Nat.card_eq_fintype_card, Matching.card_eq_catalan]

/-- Relative normalization preserves the Catalan identity chain sector. -/
theorem finrank_normalized_degree_zero {m : ℕ} (r : Matching m) :
    Module.finrank k ((normalizedComplex hT r).deg 0 0) = catalan m := by
  rw [← (normalizedIdentitySectorEquiv hT r).finrank_eq, Module.finrank_finsupp_self,
    ← Nat.card_eq_fintype_card, Matching.card_eq_catalan]

/-- Bidegree-zero identity classes have Catalan rank, with no external concentration input. -/
theorem finrank_Hdeg_zero {m : ℕ} (r : Matching m) :
    Module.finrank k ((complex hT r).Hdeg 0 0) = catalan m :=
  ((complex hT r).finrank_Hdeg_zero_of_adjacent
    (complex_degree_h hT r (by omega))
    (complex_degree_delta hT r (by omega))).trans (finrank_degree_zero hT r)

/-- The actual relative quotient also has Catalan rank in `H^{0,0}`. -/
theorem finrank_normalized_Hdeg_zero {m : ℕ} (r : Matching m) :
    Module.finrank k ((normalizedComplex hT r).Hdeg 0 0) = catalan m :=
  ((normalizedComplex hT r).finrank_Hdeg_zero_of_adjacent
    (normalizedComplex_degree_h hT r (by omega))
    (normalizedComplex_degree_delta hT r (by omega))).trans
      (finrank_normalized_degree_zero hT r)

end ExoticS4.Gl2.Annular
