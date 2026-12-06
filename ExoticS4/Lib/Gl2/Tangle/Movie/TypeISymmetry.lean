/- Symmetry transport for the eight actual MM1–MM4 presentations (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Symmetry
public import ExoticS4.Lib.Gl2.Tangle.Movie.Reversal
public import ExoticS4.Lib.Gl2.Tangle.Movie.TypeICertificates

/-!
# Type I symmetry applications

All eight existing clips extend through the constructed algebraic symmetry orbit.
Their actual reduced coefficients stay +1 under quantum-negating duality.
Their R1/R2-only syntax also admits genuine time reversal with the named maps.
This closes algebraic transport, not the geometric blue-oriented/mirrored
realization gate in blueprint-movies §6. No local Hom bound is inferred here.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle.Movie.TypeI
open CategoryTheory
variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- Package each actual MM1–MM4 clip and its stationary comparison. -/
def comparisonData (c : Case) : ComparisonData (P := P) (k := k) :=
  .ofMaps ((moving c).map ReidemeisterEvent.map) ((stationary c).map ReidemeisterEvent.map)

/-- The scalar +1 comparison holds for every constructed algebraic variant.
To apply this to a geometric picture, supply its actual orbit identification. -/
theorem orbit_comparison (c : Case) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (comparisonData c) d) : d.Holds := o.holds (comparison c)

/-- Dualizing all eight actual clips preserves their comparison with positive identity. -/
theorem dual_comparison (c : Case) :
    Cx.Homotopic (FoamCat.dualChain ((moving (P := P) (k := k) c).map ReidemeisterEvent.map))
      (𝟙 (FoamCat.dualCx (endpoint c).complex)) := by
  simpa only [stationary, Movie.map, FoamCat.dualChain, FoamCat.dualCx, Cx.dualHom_id] using
    FoamCat.dualChain_homotopic (comparison (P := P) (k := k) c)

/-- Duality, common framing offset, and arbitrary exterior can be used together.
No separate sign choice is made for any of these transformations. -/
theorem framed_placed_dual_comparison (c : Case) {D : Type}
    (H : DiagramContext P k c.boundary D) (n : ℤ) :
    Cx.Homotopic (FoamCat.dualChain
      ((FoamCat.shiftCx n).map ((Movie.inContext H (moving c)).map ReidemeisterEvent.map)))
      (FoamCat.dualChain
        ((FoamCat.shiftCx n).map ((Movie.inContext H (stationary c)).map ReidemeisterEvent.map))) :=
  FoamCat.dualChain_homotopic (framed_inContext c H n)

/-- The dual reduced map uses precisely the duals of the specified cancellation
maps, in the forced opposite order. No replacement equivalence is selected. -/
theorem dual_reduced_map (c : Case)
    (φ : (endpoint (P := P) (k := k) c).complex ⟶ (endpoint c).complex) :
    FoamCat.dualChain ((reduction c).bend φ) =
      FoamCat.dualChain (cancellation c).hom ≫ FoamCat.dualChain φ ≫
        FoamCat.dualChain (cancellation c).inv := by
  simp only [reduction, Cx.LocalHomReduction.ofHEquivs, FoamCat.dualChain,
    Cx.dualHom_comp, Category.assoc]

/-- Every admissible reduced state still tests to +1 in the dual calculation. -/
theorem dual_reduced_coefficient (c : Case)
    (σ : (reducedObject (P := P) (k := k) c).E → Bool)
    (hσ : (reducedObject (P := P) (k := k) c).web.Adm σ) :
    FoamCat.movieCoefficient
      (K := FoamCat.dualCx (Cx.single (reducedObject c) 0))
      (L := FoamCat.dualCx (Cx.single (reducedObject c) 0)) () () σ σ
      (FoamCat.dualChain ((reduction c).bend ((moving c).map ReidemeisterEvent.map))) = 1 :=
  moving_coefficient c σ hσ

/-- The same test works after every common quantum offset and then duality. -/
theorem framed_dual_reduced_coefficient (c : Case) (n : ℤ)
    (σ : (reducedObject (P := P) (k := k) c).E → Bool)
    (hσ : (reducedObject (P := P) (k := k) c).web.Adm σ) :
    FoamCat.movieCoefficient
      (K := FoamCat.dualCx (Cx.single (FoamCat.shiftObj (reducedObject c) n) 0))
      (L := FoamCat.dualCx (Cx.single (FoamCat.shiftObj (reducedObject c) n) 0)) () () σ σ
      (FoamCat.dualChain (FoamCat.shiftSingle n
        ((reduction c).bend ((moving c).map ReidemeisterEvent.map)))) = 1 :=
  framed_coefficient c n σ hσ

/-- Each Type I clip lies in the actual invertible-event fragment. -/
def reversible : (c : Case) → ReversibleClip (endpoint (P := P) (k := k) c) (endpoint c)
  | .mm1Positive => .then (.event .r1PositiveInsert) (.event .r1PositiveRemove)
  | .mm1Negative => .then (.event .r1NegativeInsert) (.event .r1NegativeRemove)
  | .mm2Positive => .then (.event .r1PositiveRemove) (.event .r1PositiveInsert)
  | .mm2Negative => .then (.event .r1NegativeRemove) (.event .r1NegativeInsert)
  | .mm3Antiparallel => .then (.event .r2AntiparallelInsert) (.event .r2AntiparallelRemove)
  | .mm3Parallel => .then (.event .r2ParallelInsert) (.event .r2ParallelRemove)
  | .mm4Antiparallel => .then (.event .r2AntiparallelRemove) (.event .r2AntiparallelInsert)
  | .mm4Parallel => .then (.event .r2ParallelRemove) (.event .r2ParallelInsert)

/-- This is the original movie, not a new arbitrary inverse pair. -/
theorem reversible_toMovie (c : Case) :
    (reversible (P := P) (k := k) c).toMovie = moving c := by cases c <;> rfl

/-- The displayed cancellation clips are syntactically fixed under time reversal. -/
theorem reverse_reversible (c : Case) :
    (reversible (P := P) (k := k) c).reverse = reversible c := by cases c <;> rfl

/-- Time reversal of each actual Type I clip has the same scalar +1. -/
theorem reversed_comparison (c : Case) :
    Cx.Homotopic ((reversible (P := P) (k := k) c).reverse.toMovie.map ReidemeisterEvent.map)
      ((stationary c).map ReidemeisterEvent.map) := by
  simpa only [reverse_reversible, reversible_toMovie] using comparison (P := P) (k := k) c

end ExoticS4.Gl2.Tangle.Movie.TypeI
