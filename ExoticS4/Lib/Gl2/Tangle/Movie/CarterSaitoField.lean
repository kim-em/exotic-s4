/- Ground-field coefficients in the signed movie comparisons (F l.238–239, 1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.CarterSaitoMovieAssembly

/-!
# Signed reference comparisons over a field

The MM6 and MM10 Hom-line proofs use injectivity of `algebraMap k R`: a ground
coefficient detected in the pigment ring must determine the original coefficient.
For a field `k` and a nonzero ring `R` this is automatic. If `R` is the zero ring,
all colouring matrices, and hence all foam chain maps with fixed endpoints, agree.
Thus the signed reference comparisons need no coefficient-injectivity hypothesis
over a field. This does not construct the signed identifications of geometric
movie events with the reference maps (F l.1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open CategoryTheory

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [Field k] [Algebra k R] [Invertible (2 : R)]

namespace FoamCat

/-- Over the zero pigment ring every foam chain map with fixed endpoints is the
same map. This handles the degenerate coefficient case of F l.1272–1283. -/
theorem cxHom_eq_of_subsingleton [Subsingleton R] {C : Type}
    {K L : Cx (FoamCat P k C)} (f g : K ⟶ L) : f = g :=
  Cx.hom_ext (funext fun _i => funext fun _j =>
    FoamCat.hom_ext (Subsingleton.elim _ _))

end FoamCat

namespace Movie.CarterSaito.CarterSaitoMove

/-- Every listed signed reference comparison holds over a field, without any
assumption on the coefficient embedding (F l.238–239, 1272–1283).
Geometric template identification remains a separate requirement. -/
theorem holds_of_field (m : CarterSaitoMove P k) : m.data.Holds :=
  (subsingleton_or_nontrivial R).elim
    (fun h => letI := h; Cx.Homotopic.of_eq (FoamCat.cxHom_eq_of_subsingleton _ _))
    (fun h => letI := h; m.holds (algebraMap k R).injective)

end Movie.CarterSaito.CarterSaitoMove

end ExoticS4.Gl2.Tangle

namespace ExoticS4.Movie.CarterSaitoChartComparison

open CategoryTheory Gl2.Tangle

variable {R k : Type} [CommRing R] [Field k] [Algebra k R] [Invertible (2 : R)]
  {P : Gl2.Pigments R}

/-- A constructed signed identification with a reference comparison gives a
chain homotopy over any field. Coefficient injectivity adds no further input
to this identification (F l.1272–1283). -/
theorem homotopic_of_field {Port : Type} {K L : Cx (FoamCat P k Port)}
    {readLeft readRight : K ⟶ L} (c : CarterSaitoChartComparison readLeft readRight) :
    Cx.Homotopic readLeft readRight :=
  c.comparison.homotopic (c.orbit.holds c.move.holds_of_field)

end ExoticS4.Movie.CarterSaitoChartComparison
