/- Concrete bent R2 Type I clips, reusing mmtools #256 (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.TypeICertificates
public import ExoticS4.Lib.Gl2.Tangle.Movie.Bent

/-!
# Both retained-cut variants of the bigon-side Type I move

For both R2 alignments and both turnback exteriors, the actual removal/insertion
clip is compared with the stationary clip at the exact bent endpoint of mmtools
#256. Its explicit contraction to the common strand computes the reduced map;
every admissible coefficient is +1, including after any common quantum offset.
This is a presented bent variant of MM4 (Bar-Natan Figure 11, §8.3; F l.1272–1283).
It is not a blue-oriented template or an identification of geometric mirrors.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.Movie.TypeIBent
open CategoryTheory MovieTool
variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- The actual named R2 removal/insertion movie in either retained-cut exterior. -/
def moving : (parallel b : Bool) → Movie (ReidemeisterEvent (P := P) (k := k))
    (Bent.bigon parallel b) (Bent.bigon parallel b)
  | false, b => .inContext (Bent.exterior b) MM4.antiparallel
  | true, b => .inContext (Bent.exterior b) MM4.parallel

/-- The exact same bent two-crossing endpoint remains stationary. -/
def stationary (parallel b : Bool) : Movie (ReidemeisterEvent (P := P) (k := k))
    (Bent.bigon parallel b) (Bent.bigon parallel b) := .identity (Bent.bigon parallel b)

/-- Both alignments and both retained-cut variants compare to positive identity. -/
theorem comparison : (parallel b : Bool) →
    Cx.Homotopic ((moving (P := P) (k := k) parallel b).map ReidemeisterEvent.map)
      ((stationary parallel b).map ReidemeisterEvent.map)
  | false, b => ((Bent.exterior b).map_homotopic MM4.antiparallel_comparison).trans
      (.of_eq ((Bent.exterior b).map_id ReidemeisterDiagram.antiparallelBigon))
  | true, b => ((Bent.exterior b).map_homotopic MM4.parallel_comparison).trans
      (.of_eq ((Bent.exterior b).map_id ReidemeisterDiagram.parallelBigon))

/-- Reuse the actual #256 maps, including their endpoint relabelling cylinders. -/
def reduction (parallel b : Bool) : Cx.LocalHomReduction
    (Bent.bigon (P := P) (k := k) parallel b).complex (Bent.bigon parallel b).complex
    (Cx.single FoamCat.curlStrand 0) (Cx.single FoamCat.curlStrand 0) :=
  Bent.homReduction parallel b parallel b

/-- The two reduced bent maps agree exactly on the one-term common strand. -/
theorem reduced_comparison (parallel b : Bool) :
    (reduction (P := P) (k := k) parallel b).bend
        ((moving parallel b).map ReidemeisterEvent.map) =
      (reduction parallel b).bend ((stationary parallel b).map ReidemeisterEvent.map) := by
  simpa only [reduction, Bent.homReduction, Cx.LocalHomReduction.ofHEquivs,
    Category.assoc] using Cx.single_homotopic_eq
      (((comparison (P := P) (k := k) parallel b).comp_right
        (Bent.toCommonStrand parallel b).inv).comp_left (Bent.toCommonStrand parallel b).hom)

/-- The stationary bent clip tests to +1 after the same specified common-strand
contraction, independently of alignment and retained-cut choice. -/
theorem stationary_coefficient (parallel b : Bool)
    (σ : (FoamCat.curlStrand (P := P) (k := k)).E → Bool)
    (hσ : (FoamCat.curlStrand (P := P) (k := k)).web.Adm σ) :
    FoamCat.singleCoefficient FoamCat.curlStrand σ
      ((reduction parallel b).bend ((stationary parallel b).map ReidemeisterEvent.map)) = 1 :=
  FoamCat.reduced_identity_coefficient _ _ hσ (Bent.toCommonStrand parallel b)

/-- Every admissible common-strand coefficient of each actual bent clip is +1. -/
theorem moving_coefficient (parallel b : Bool)
    (σ : (FoamCat.curlStrand (P := P) (k := k)).E → Bool)
    (hσ : (FoamCat.curlStrand (P := P) (k := k)).web.Adm σ) :
    FoamCat.singleCoefficient FoamCat.curlStrand σ
      ((reduction parallel b).bend ((moving parallel b).map ReidemeisterEvent.map)) = 1 :=
  (congrArg (FoamCat.singleCoefficient FoamCat.curlStrand σ)
    (reduced_comparison parallel b)).trans (stationary_coefficient parallel b σ hσ)

/-- All four concrete bent variants retain coefficient +1 after every common
quantum offset. No unspecified endpoint isomorphism is an input. -/
theorem framed_coefficient (parallel b : Bool) (n : ℤ)
    (σ : (FoamCat.curlStrand (P := P) (k := k)).E → Bool)
    (hσ : (FoamCat.curlStrand (P := P) (k := k)).web.Adm σ) :
    FoamCat.singleCoefficient
      (FoamCat.shiftObj (FoamCat.curlStrand (P := P) (k := k)) n) σ
      (FoamCat.shiftSingle n ((reduction parallel b).bend
        ((moving parallel b).map ReidemeisterEvent.map))) = 1 :=
  (FoamCat.singleCoefficient_shift FoamCat.curlStrand n σ
    ((reduction parallel b).bend ((moving parallel b).map ReidemeisterEvent.map))).trans
      (moving_coefficient parallel b σ hσ)

/-- The actual bent comparisons also survive any further exterior and common
quantum offset; the inner retained cut remains the specified one. -/
theorem framed_inContext (parallel b : Bool) {D : Type}
    (H : DiagramContext P k Unit D) (n : ℤ) :
    Cx.Homotopic
      ((FoamCat.shiftCx n).map
        ((Movie.inContext H (moving parallel b)).map ReidemeisterEvent.map))
      ((FoamCat.shiftCx n).map
        ((Movie.inContext H (stationary parallel b)).map ReidemeisterEvent.map)) :=
  (H.map_homotopic (comparison parallel b)).map (FoamCat.shiftFunctor P k D n)

end ExoticS4.Gl2.Tangle.Movie.TypeIBent
