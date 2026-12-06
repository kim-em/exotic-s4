/- Algebraic symmetry transport for MM11/MM12 (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Symmetry
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM11
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM12Decorated

/-!
# MM11/MM12 in the constructed algebraic symmetry orbit

Apply the shared symmetry engine of #274 to the actual proved movie maps. Every
step uses its supplied functor, endpoint cylinders or exterior. In the decorated
case the base comparison includes the explicit minus-one correction; duality keeps
that correction. This does not construct geometric orientation/mirror/rotation
maps or an instance of the frozen geometric `LocalTemplates`.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.MovieMove.MM11MM12Symmetry
open CategoryTheory
variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- The actual downward birth-saddle MM11 comparison. -/
def mm11 {C : Type} (X : FoamCat P k C) (a : X.E) :
    Movie.ComparisonData (P := P) (k := k) :=
  .ofMaps ((MM11.left X a).map MM11.Event.map) ((MM11.right X a).map MM11.Event.map)

/-- The actual upward saddle-death MM11 comparison. -/
def mm11Reverse {C : Type} (X : FoamCat P k C) (a : X.E) :
    Movie.ComparisonData (P := P) (k := k) :=
  .ofMaps ((MM11.reverseLeft X a).map MM11.Event.map)
    ((MM11.reverseRight X a).map MM11.Event.map)

/-- Downward undotted positive MM12, on its exact two-term crossing complex. -/
def mm12 : Movie.ComparisonData (P := P) (k := k) :=
  .ofMaps ((MM12.left (P := P) (k := k)).map MM12.Event.map)
    (MM12.right.map MM12.Event.map)

/-- Upward undotted negative MM12, with the empty target's shift minus two. -/
def mm12Reverse : Movie.ComparisonData (P := P) (k := k) :=
  .ofMaps ((MM12.reverseLeft (P := P) (k := k)).map MM12.Event.map)
    (MM12.reverseRight.map MM12.Event.map)

/-- Decorated negative MM12, with its displayed algebraic sign correction. -/
def mm12Decorated : Movie.ComparisonData (P := P) (k := k) :=
  .ofMaps ((MM12Decorated.left (P := P) (k := k)).map MM12Decorated.Event.map)
    (Cx.smulMap (-1 : k) (MM12Decorated.right.map MM12Decorated.Event.map))

/-- Every constructed algebraic orbit member retains the exact MM11 scalar +1. -/
theorem mm11_orbit {C : Type} (X : FoamCat P k C) (a : X.E)
    {d : Movie.ComparisonData (P := P) (k := k)}
    (o : Movie.SymmetryOrbit (mm11 X a) d) : d.Holds :=
  o.holds (MM11.homotopic X a)

/-- Upward MM11 survives the same actual symmetry operations. -/
theorem mm11Reverse_orbit {C : Type} (X : FoamCat P k C) (a : X.E)
    {d : Movie.ComparisonData (P := P) (k := k)}
    (o : Movie.SymmetryOrbit (mm11Reverse X a) d) : d.Holds :=
  o.holds (MM11.reverseHomotopic X a)

/-- The two undotted positive MM12 clips compare with +1 throughout the orbit. -/
theorem mm12_orbit {d : Movie.ComparisonData (P := P) (k := k)}
    (o : Movie.SymmetryOrbit (mm12 (P := P) (k := k)) d) : d.Holds :=
  o.holds MM12.homotopic

/-- The two undotted negative MM12 clips compare with +1 throughout the orbit. -/
theorem mm12Reverse_orbit {d : Movie.ComparisonData (P := P) (k := k)}
    (o : Movie.SymmetryOrbit (mm12Reverse (P := P) (k := k)) d) : d.Holds :=
  o.holds MM12.reverseHomotopic

/-- The explicitly corrected decorated comparison retains +1 throughout its orbit. -/
theorem mm12Decorated_orbit {d : Movie.ComparisonData (P := P) (k := k)}
    (o : Movie.SymmetryOrbit (mm12Decorated (P := P) (k := k)) d) : d.Holds :=
  o.holds (.of_eq MM12Decorated.map_left_eq_corrected_right)

/-- The raw decorated relative minus sign survives duality, rather than disappearing
when the endpoint order reverses. -/
theorem decorated_dual_raw :
    FoamCat.dualChain ((MM12Decorated.right (P := P) (k := k)).map
      MM12Decorated.Event.map) =
    Cx.smulMap (-1 : k) (FoamCat.dualChain
      (MM12Decorated.left.map MM12Decorated.Event.map)) :=
  (congrArg FoamCat.dualChain MM12Decorated.map_right_eq_neg_left).trans
    (FoamCat.dualChain_smul _ _)

end ExoticS4.Gl2.Tangle.MovieMove.MM11MM12Symmetry
