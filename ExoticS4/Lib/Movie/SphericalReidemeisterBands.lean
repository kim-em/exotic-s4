/- Critical Reidemeister bands in the spherical movie construction (F l.1272–1283). -/
module

public import ExoticS4.Lib.Movie.PlacedNegativeCurl
public import ExoticS4.Lib.Movie.PlacedAntiparallelBigon
public import ExoticS4.Lib.Movie.PlacedParallelBigon
public import ExoticS4.Lib.Movie.PlacedBraidReidemeisterThree

/-! # Placed Reidemeister bands in spherical movie assembly -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SphericalCobordism

open Set Gl2.Tangle SmoothSphericalCrossings

section NegativeCurlBand

variable {L : FramedLink} {p : LinkPole L} {K : projectionVertices L p → Set (ℝ × ℝ)}
  (hK : ∀ v, IsVertexSquare L p v (K v))
  (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
  {R k : Type} [CommRing R] (P : Gl2.Pigments R)

local notation "D" => globalFramedDiagram hK hdisj P k
local notation "I" => Icc (PositiveCurl.endpointHeight false) (PositiveCurl.endpointHeight true)

/-- The reflected band uses the same placement bound and port labels as
the positive curl in the given projection (F l.1272–1279). -/
def negativeCurlBandExterior : PositiveCurl.Exterior (PositiveCurl.framedContext D) :=
  .split hK hdisj (Classical.choose (SplitBirth.exists_exterior_bound L p hK))
    (SplitBirth.exists_exterior_bound L p hK).choose_spec.1

/-- The physical negative curl and the signed template use the same
fixed pole, exterior and return arc (F l.1272–1279). -/
theorem negativeCurlBandTrace_eq :
    negativeCurlBandTrace hK = traceOn
      (NegativeCurl.Exterior.continued (negativeCurlBandExterior (k := k) hK hdisj P)) I :=
  rfl

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Evaluate the reflected insertion in its actual stationary exterior
(F l.1272–1283). -/
def evalNegativeCurlBand :=
  FoamCat.Reduced.mapFrom Diagram.vacuum
    (NegativeCurl.normalizedMap D (negativeCurlBandExterior hK hdisj P))

/-- Evaluate the reflected removal in the same exterior (F l.1272–1283). -/
def evalNegativeCurlReverseBand :=
  FoamCat.Reduced.mapFrom Diagram.vacuum
    (NegativeCurl.normalizedReverseMap D (negativeCurlBandExterior hK hdisj P))

/-- Both reflected maps preserve the two framed gradings (F l.1276–1283). -/
theorem evalNegativeCurlBand_mem {h q : ℤ} :
    (∀ {x}, x ∈ (FoamCat.Reduced.homComplex Diagram.vacuum
      (NegativeCurl.normalizedComplex (D).diagram false)).Hdeg h q →
      evalNegativeCurlBand hK hdisj P x ∈ (FoamCat.Reduced.homComplex Diagram.vacuum
        (NegativeCurl.normalizedComplex (D).diagram true)).Hdeg h q) ∧
    (∀ {x}, x ∈ (FoamCat.Reduced.homComplex Diagram.vacuum
      (NegativeCurl.normalizedComplex (D).diagram true)).Hdeg h q →
      evalNegativeCurlReverseBand hK hdisj P x ∈ (FoamCat.Reduced.homComplex Diagram.vacuum
        (NegativeCurl.normalizedComplex (D).diagram false)).Hdeg h q) :=
  ⟨fun hx => FoamCat.Reduced.mapFrom_mem_Hdeg _ _ hx,
    fun hx => FoamCat.Reduced.mapFrom_mem_Hdeg _ _ hx⟩

end NegativeCurlBand

section AntiparallelBigonBand

variable {L : FramedLink} {p : LinkPole L} {K : projectionVertices L p → Set (ℝ × ℝ)}
  (hK : ∀ v, IsVertexSquare L p v (K v))

local notation "b₀" => Classical.choose (SplitBirth.exists_exterior_bound L p hK)
local notation "I" => Icc (-1 / 16 : ℝ) (1 / 16)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The physical bigon band is the cut of the continued antiparallel
fold and its stationary exterior (F l.1272–1283). -/
def antiparallelBigonBandTrace : SurfaceData (SlabSpace E3) :=
  traceOn (AntiparallelBigon.continuation L p b₀) I

/-- Cutting the band preserves the original exterior's ordered normal
equation in every vertex square (F l.1272–1279). -/
theorem antiparallelBigonBandTrace_exterior (z : SlabSpace E3)
    (v : projectionVertices L p) (hz : plane z.2 ∈ K v) :
    (antiparallelBigonBandTrace hK).f z = normalEquation L p z.2 :=
  AntiparallelBigon.continuation_exterior L p b₀ z
    (((SplitBirth.exists_exterior_bound L p hK).choose_spec.2 v _ hz).trans (lt_add_one b₀))

/-- Reverse the physical band while keeping both ordered normal
coordinates on every sheet (F l.1272–1283). -/
def antiparallelBigonReverseBandTrace : SurfaceData (SlabSpace E3) :=
  let flip := fun z : SlabSpace E3 => (-z.1, z.2)
  ⟨flip ⁻¹' (antiparallelBigonBandTrace hK).carrier, (antiparallelBigonBandTrace hK).f ∘ flip⟩

variable (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
  {R k : Type} [CommRing R] (P : Gl2.Pigments R)

local notation "D" => globalFramedDiagram hK hdisj P k

/-- Use the same projected link and vertex squares in the physical band
and in the signed movie (F l.1272–1279). -/
def antiparallelBigonBandExterior :
    AntiparallelBigon.Exterior (AntiparallelBigon.framedContext D) :=
  .split hK hdisj b₀ (SplitBirth.exists_exterior_bound L p hK).choose_spec.1

/-- The signed template uses exactly the same placed continuation and
ordered defining map as the band (F l.1272–1279). -/
theorem antiparallelBigonBandTrace_eq :
    antiparallelBigonBandTrace hK =
      traceOn (antiparallelBigonBandExterior (k := k) hK hdisj P).continued I :=
  rfl

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The forward map of the closed band is the signed inclusion in the
actual exterior, with zero framing offset (F l.1272–1283). -/
def evalAntiparallelBigonBand :=
  FoamCat.Reduced.mapFrom Diagram.vacuum
    (AntiparallelBigon.bandMap D (antiparallelBigonBandExterior hK hdisj P))

/-- The reverse band uses the corresponding signed projection in the
same exterior (F l.1272–1283). -/
def evalAntiparallelBigonReverseBand :=
  FoamCat.Reduced.mapFrom Diagram.vacuum
    (AntiparallelBigon.bandReverseMap D (antiparallelBigonBandExterior hK hdisj P))

/-- The forward antiparallel band map preserves the framed bidegree
(F l.1276–1283). -/
theorem evalAntiparallelBigonBand_mem {h q : ℤ}
    {x : (FoamCat.Reduced.homComplex Diagram.vacuum
      (AntiparallelBigon.bandComplex (D).diagram false)).H}
    (hx : x ∈ (FoamCat.Reduced.homComplex Diagram.vacuum
      (AntiparallelBigon.bandComplex (D).diagram false)).Hdeg h q) :
    evalAntiparallelBigonBand (k := k) hK hdisj P x ∈
      (FoamCat.Reduced.homComplex Diagram.vacuum
        (AntiparallelBigon.bandComplex (D).diagram true)).Hdeg h q :=
  FoamCat.Reduced.mapFrom_mem_Hdeg _
    (AntiparallelBigon.bandMap D (antiparallelBigonBandExterior hK hdisj P)) hx

/-- The reverse antiparallel band map preserves the framed bidegree
(F l.1276–1283). -/
theorem evalAntiparallelBigonReverseBand_mem {h q : ℤ}
    {x : (FoamCat.Reduced.homComplex Diagram.vacuum
      (AntiparallelBigon.bandComplex (D).diagram true)).H}
    (hx : x ∈ (FoamCat.Reduced.homComplex Diagram.vacuum
      (AntiparallelBigon.bandComplex (D).diagram true)).Hdeg h q) :
    evalAntiparallelBigonReverseBand (k := k) hK hdisj P x ∈
      (FoamCat.Reduced.homComplex Diagram.vacuum
        (AntiparallelBigon.bandComplex (D).diagram false)).Hdeg h q :=
  FoamCat.Reduced.mapFrom_mem_Hdeg _
    (AntiparallelBigon.bandReverseMap D (antiparallelBigonBandExterior hK hdisj P)) hx

end AntiparallelBigonBand

section ParallelBigonBand

variable {L : FramedLink} {p : LinkPole L} {K : projectionVertices L p → Set (ℝ × ℝ)}
  (hK : ∀ v, IsVertexSquare L p v (K v))

local notation "b₀" => Classical.choose (SplitBirth.exists_exterior_bound L p hK)
local notation "I" => Icc (-1 / 16 : ℝ) (1 / 16)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The physical bigon band is the cut of the continued parallel
fold and its stationary exterior (F l.1272–1283). -/
def parallelBigonBandTrace : SurfaceData (SlabSpace E3) :=
  traceOn (ParallelBigon.continuation L p b₀) I

/-- Cutting the band preserves the original exterior's ordered normal
equation in every vertex square (F l.1272–1279). -/
theorem parallelBigonBandTrace_exterior (z : SlabSpace E3)
    (v : projectionVertices L p) (hz : plane z.2 ∈ K v) :
    (parallelBigonBandTrace hK).f z = normalEquation L p z.2 :=
  ParallelBigon.continuation_exterior L p b₀ z
    (((SplitBirth.exists_exterior_bound L p hK).choose_spec.2 v _ hz).trans (lt_add_one b₀))

/-- Reverse the physical band while keeping both ordered normal
coordinates on every sheet (F l.1272–1283). -/
def parallelBigonReverseBandTrace : SurfaceData (SlabSpace E3) :=
  let flip := fun z : SlabSpace E3 => (-z.1, z.2)
  ⟨flip ⁻¹' (parallelBigonBandTrace hK).carrier, (parallelBigonBandTrace hK).f ∘ flip⟩

variable (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
  {R k : Type} [CommRing R] (P : Gl2.Pigments R)

local notation "D" => globalFramedDiagram hK hdisj P k

/-- Use the same projected link and vertex squares in the physical band
and in the signed movie (F l.1272–1279). -/
def parallelBigonBandExterior :
    ParallelBigon.Exterior (ParallelBigon.framedContext D) :=
  .split hK hdisj b₀ (SplitBirth.exists_exterior_bound L p hK).choose_spec.1

/-- The signed template uses exactly the same placed continuation and
ordered defining map as the band (F l.1272–1279). -/
theorem parallelBigonBandTrace_eq :
    parallelBigonBandTrace hK =
      traceOn (parallelBigonBandExterior (k := k) hK hdisj P).continued I :=
  rfl

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The forward map of the closed band is the signed inclusion in the
actual exterior, with zero framing offset (F l.1272–1283). -/
def evalParallelBigonBand :=
  FoamCat.Reduced.mapFrom Diagram.vacuum
    (ParallelBigon.bandMap D (parallelBigonBandExterior hK hdisj P))

/-- The reverse band uses the corresponding signed projection in the
same exterior (F l.1272–1283). -/
def evalParallelBigonReverseBand :=
  FoamCat.Reduced.mapFrom Diagram.vacuum
    (ParallelBigon.bandReverseMap D (parallelBigonBandExterior hK hdisj P))

/-- The forward parallel band map preserves the framed bidegree
(F l.1276–1283). -/
theorem evalParallelBigonBand_mem {h q : ℤ}
    {x : (FoamCat.Reduced.homComplex Diagram.vacuum
      (ParallelBigon.bandComplex (D).diagram false)).H}
    (hx : x ∈ (FoamCat.Reduced.homComplex Diagram.vacuum
      (ParallelBigon.bandComplex (D).diagram false)).Hdeg h q) :
    evalParallelBigonBand (k := k) hK hdisj P x ∈
      (FoamCat.Reduced.homComplex Diagram.vacuum
        (ParallelBigon.bandComplex (D).diagram true)).Hdeg h q :=
  FoamCat.Reduced.mapFrom_mem_Hdeg _
    (ParallelBigon.bandMap D (parallelBigonBandExterior hK hdisj P)) hx

/-- The reverse parallel band map preserves the framed bidegree
(F l.1276–1283). -/
theorem evalParallelBigonReverseBand_mem {h q : ℤ}
    {x : (FoamCat.Reduced.homComplex Diagram.vacuum
      (ParallelBigon.bandComplex (D).diagram true)).H}
    (hx : x ∈ (FoamCat.Reduced.homComplex Diagram.vacuum
      (ParallelBigon.bandComplex (D).diagram true)).Hdeg h q) :
    evalParallelBigonReverseBand (k := k) hK hdisj P x ∈
      (FoamCat.Reduced.homComplex Diagram.vacuum
        (ParallelBigon.bandComplex (D).diagram false)).Hdeg h q :=
  FoamCat.Reduced.mapFrom_mem_Hdeg _
    (ParallelBigon.bandReverseMap D (parallelBigonBandExterior hK hdisj P)) hx

end ParallelBigonBand

section BraidReidemeisterThreeBand

variable {L : FramedLink} {p : LinkPole L} {K : projectionVertices L p → Set (ℝ × ℝ)}
  (hK : ∀ v, IsVertexSquare L p v (K v))

local notation "b₀" => Classical.choose (SplitBirth.exists_exterior_bound L p hK)
local notation "I" => Icc (-1 / 16 : ℝ) (1 / 16)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Cut the actual three-sheet trace and its three nested return arcs
at the two braid words in the original pole coordinates
(F l.1272–1283). -/
def braidReidemeisterThreeBandTrace (order : BraidReidemeisterThree.DepthOrder) :
    SurfaceData (SlabSpace E3) :=
  traceOn (BraidReidemeisterThree.continuation L p b₀ order) I

/-- The R3 trace leaves the ordered defining map in each original
vertex square fixed (F l.1272–1279). -/
theorem braidReidemeisterThreeBandTrace_exterior (order : BraidReidemeisterThree.DepthOrder)
    (z : SlabSpace E3) (v : projectionVertices L p) (hz : plane z.2 ∈ K v) :
    (braidReidemeisterThreeBandTrace hK order).f z = normalEquation L p z.2 :=
  BraidReidemeisterThree.continuation_exterior L p b₀ order z
    (((SplitBirth.exists_exterior_bound L p hK).choose_spec.2 v _ hz).trans (lt_add_one b₀))

/-- The reversed braid word uses the reversed trace with both ordered
normal coordinates retained (F l.1272–1283). -/
def braidReidemeisterThreeReverseBandTrace (order : BraidReidemeisterThree.DepthOrder) :
    SurfaceData (SlabSpace E3) :=
  let flip := fun z : SlabSpace E3 => (-z.1, z.2)
  let tr := braidReidemeisterThreeBandTrace hK order
  ⟨flip ⁻¹' tr.carrier, tr.f ∘ flip⟩

variable (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
  {R k : Type} [CommRing R] (P : Gl2.Pigments R)

local notation "D" => globalFramedDiagram hK hdisj P k

/-- The evaluator uses the same projected spectator and the same
physical placement bound as the critical band (F l.1272–1279). -/
def braidReidemeisterThreeBandExterior :
    BraidReidemeisterThree.Exterior (BraidReidemeisterThree.framedContext D) :=
  .split hK hdisj b₀ (SplitBirth.exists_exterior_bound L p hK).choose_spec.1

/-- The placed R3 event uses the continuation of the actual critical
band, including its ordered normal data (F l.1272–1279). -/
theorem braidReidemeisterThreeBandTrace_eq (order : BraidReidemeisterThree.DepthOrder) :
    braidReidemeisterThreeBandTrace hK order =
      traceOn ((braidReidemeisterThreeBandExterior (k := k) hK hdisj P).continued order) I :=
  rfl

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Evaluate the actual closed R3 word in the selected time direction
and depth order (F l.1272–1283). -/
def evalBraidReidemeisterThreeBand (order : BraidReidemeisterThree.DepthOrder) (left : Bool) :=
  FoamCat.Reduced.mapFrom Diagram.vacuum
    (BraidReidemeisterThree.bandMap D (braidReidemeisterThreeBandExterior hK hdisj P) order left)

/-- The two directions of the signed R3 band preserve both framed
gradings (F l.1276–1283). -/
theorem evalBraidReidemeisterThreeBand_mem (order : BraidReidemeisterThree.DepthOrder) (left : Bool)
    {h q : ℤ}
    {x : (FoamCat.Reduced.homComplex Diagram.vacuum
      (BraidReidemeisterThree.bandComplex (D).diagram order left)).H}
    (hx : x ∈ (FoamCat.Reduced.homComplex Diagram.vacuum
      (BraidReidemeisterThree.bandComplex (D).diagram order left)).Hdeg h q) :
    evalBraidReidemeisterThreeBand (k := k) hK hdisj P order left x ∈
      (FoamCat.Reduced.homComplex Diagram.vacuum
        (BraidReidemeisterThree.bandComplex (D).diagram order (!left))).Hdeg h q :=
  FoamCat.Reduced.mapFrom_mem_Hdeg _
    (BraidReidemeisterThree.bandMap D (braidReidemeisterThreeBandExterior hK hdisj P) order left) hx

end BraidReidemeisterThreeBand

end ExoticS4.Movie.SphericalCobordism
