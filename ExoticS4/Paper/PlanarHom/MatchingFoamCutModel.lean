import ExoticS4.Lib.Annular.MatchingFoamCut
import ExoticS4.Paper.PlanarHom.AnnularBound

/-!
# The cut model of the matching foam cyclic complex

The algebraic source is the unreduced cyclic complex on the actual matching
foam generators. Normalization and the foam-to-arc cut comparison supply the
quasi-isomorphism needed by the bounds of X l.3982–3984.
-/

noncomputable section

namespace ExoticS4.Gl2.Annular

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal) {m : ℕ} (r : Matching m)

/-- The `AnnularCutModel` of the algebraic unreduced matching foam cut. Its source
is the cyclic complex of the actual reduced disk foam Homs (X l.3982–3993). -/
def matchingFoamCutModel : AnnularCutModel
    (Hochschild.Unreduced.complex (foamMatchingDisk (k := k) P r)) where
  C := normalizedComplex hT r
  quasiIso := by
    refine ⟨_, GComplex.Hom.id _, foamCutMap hT r, ?_, foamCutMap_quasiIso hT r⟩
    constructor
    · intro x y hxy
      simpa only [GComplex.Hom.mapH_id] using hxy
    · exact fun x => ⟨x, GComplex.Hom.mapH_id _ x⟩
  deg_h _ _ := normalizedComplex_degree_h _ _
  deg_delta _ _ := normalizedComplex_degree_delta _ _

end ExoticS4.Gl2.Annular
