/-
Carter–Saito MM3: R2 insertion/removal (F l.1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Cancellation

/-!
# MM3: the matching-side R2 round trip

Bar-Natan Figure 11 (`mmA-bn.txt` l.1695–1699) distinguishes MM3
(insertion then removal) from MM4 (removal then insertion). This module
uses the actual antiparallel R2 matrices of PR #190 and parallel matrices of
PR #207. The circle term's cup-cap sphere coefficient vanishes, leaving exactly
the surviving matching. Geometric oriented templates and the local Hom bound
remain separate obligations. No arbitrary chain-map pair is declared to be an R2 event.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.Movie.MM3
open CategoryTheory ReidemeisterDiagram
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The actual antiparallel insertion/removal clip. -/
def antiparallel : Movie (ReidemeisterEvent (P := P) (k := k)) r2Strands r2Strands :=
  .then (.event .r2AntiparallelInsert) (.event .r2AntiparallelRemove)

/-- The stationary clip on exactly the same matching. -/
def stationary : Movie (ReidemeisterEvent (P := P) (k := k)) r2Strands r2Strands :=
  .identity r2Strands

/-- The explicit two-event MM3 map is positive identity exactly. -/
theorem antiparallel_map : (antiparallel (P := P) (k := k)).map ReidemeisterEvent.map =
    (stationary (P := P) (k := k)).map ReidemeisterEvent.map :=
  FoamCat.RII.antiparallelInclusion_projection

/-- MM3 already starts and ends on a crossingless matching. -/
def reduction : Cx.LocalHomReduction
    (r2Strands (P := P) (k := k)).complex r2Strands.complex
    r2Strands.complex r2Strands.complex := .ofHEquivs (.refl _) (.refl _)

/-- Reflect the exact matching-side cancellation through the local framework. -/
theorem antiparallel_comparison :
    Cx.Homotopic ((antiparallel (P := P) (k := k)).map ReidemeisterEvent.map)
      (stationary.map ReidemeisterEvent.map) :=
  reduction.reflect (.of_eq (congrArg reduction.bend antiparallel_map))

/-- Antiparallel MM3 is an honest local homotopy in every presented exterior. -/
theorem antiparallel_inContext {C : Type} (H : DiagramContext P k Bool C) :
    Cx.Homotopic ((Movie.inContext H antiparallel).map ReidemeisterEvent.map)
      ((Movie.inContext H stationary).map ReidemeisterEvent.map) :=
  Movie.inContext_homotopic ReidemeisterEvent.map H antiparallel stationary
    antiparallel_comparison

/-- The surviving constant-false matching state has coefficient positive one. -/
theorem antiparallel_coefficient :
    FoamCat.singleCoefficient (FoamCat.swapArcs (P := P) (k := k))
      (fun _ => false) ((antiparallel (P := P) (k := k)).map ReidemeisterEvent.map) = 1 := by
  rw [antiparallel_map]
  simpa only [stationary, Movie.map, r2Strands, Diagram.complex] using
    (FoamCat.singleCoefficient_id (FoamCat.swapArcs (P := P) (k := k))
      (fun _ => false) (fun _ _ => rfl))

/-- The tested MM3 coefficient is nonzero over a nontrivial ring. -/
theorem antiparallel_coefficient_ne_zero [Nontrivial R] :
    FoamCat.singleCoefficient (FoamCat.swapArcs (P := P) (k := k))
      (fun _ => false) ((antiparallel (P := P) (k := k)).map ReidemeisterEvent.map) ≠ 0 :=
  fun h => one_ne_zero (antiparallel_coefficient.symm.trans h)

/-- The missing local Hom bound and `k`-valued normalization functional. -/
def CertificateTarget : Prop :=
  FoamCat.CrossinglessCertificateTarget (FoamCat.swapArcs (P := P) (k := k))

/-- Parallel R2 insertion/removal using the named matrices of PR #207. -/
def parallel : Movie (ReidemeisterEvent (P := P) (k := k)) r2Strands r2Strands :=
  .then (.event .r2ParallelInsert) (.event .r2ParallelRemove)

/-- The stationary clip for parallel MM3, on exactly the same matching. -/
def parallelIdentity : Movie (ReidemeisterEvent (P := P) (k := k))
    r2Strands r2Strands := .identity r2Strands

/-- The explicit parallel MM3 map is positive identity exactly (F l.1272–1283). -/
theorem parallel_map : (parallel (P := P) (k := k)).map ReidemeisterEvent.map =
    (parallelIdentity (P := P) (k := k)).map ReidemeisterEvent.map :=
  FoamCat.RII.Parallel.inclusion_projection

/-- Parallel MM3 uses the same identity reduction on the surviving matching. -/
theorem parallel_comparison :
    Cx.Homotopic ((parallel (P := P) (k := k)).map ReidemeisterEvent.map)
      (parallelIdentity.map ReidemeisterEvent.map) :=
  reduction.reflect (.of_eq (congrArg reduction.bend parallel_map))

/-- The parallel MM3 homotopy extends through every presented exterior. -/
theorem parallel_inContext {C : Type} (H : DiagramContext P k Bool C) :
    Cx.Homotopic ((Movie.inContext H parallel).map ReidemeisterEvent.map)
      ((Movie.inContext H parallelIdentity).map ReidemeisterEvent.map) :=
  Movie.inContext_homotopic ReidemeisterEvent.map H parallel parallelIdentity
    parallel_comparison

/-- The surviving constant-false parallel matching coefficient is positive one. -/
theorem parallel_coefficient :
    FoamCat.singleCoefficient (FoamCat.swapArcs (P := P) (k := k))
      (fun _ => false) ((parallel (P := P) (k := k)).map ReidemeisterEvent.map) = 1 :=
  (congrArg (FoamCat.singleCoefficient FoamCat.swapArcs (fun _ => false))
    parallel_map).trans
    (FoamCat.singleCoefficient_id FoamCat.swapArcs (fun _ => false) (fun _ _ => rfl))

/-- The tested parallel MM3 coefficient is nonzero over a nontrivial ring. -/
theorem parallel_coefficient_ne_zero [Nontrivial R] :
    FoamCat.singleCoefficient (FoamCat.swapArcs (P := P) (k := k))
      (fun _ => false) ((parallel (P := P) (k := k)).map ReidemeisterEvent.map) ≠ 0 :=
  fun h => one_ne_zero (parallel_coefficient.symm.trans h)

end ExoticS4.Gl2.Tangle.Movie.MM3
