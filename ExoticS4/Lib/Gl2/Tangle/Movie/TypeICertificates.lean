/- Type I movie certificates and framing offsets (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Framing
public import ExoticS4.Lib.Gl2.Tangle.Movie.IntegralHom
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM1
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM2
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM3
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM4

/-!
# The eight presented MM1–MM4 clips

Bar-Natan Figure 11 and Section 8.3 (`mmA-bn.txt` l.1695–1699,
1857–1860) use R1/R2 inverse cancellations in both time orders. This file
collects those actual clips, retains their specified cancellation maps, and
extends their comparisons through arbitrary exteriors and quantum offsets.
Every admissible state of the reduced clip has coefficient +1.

The four `CertificateTarget`s now use the proved strand and two-strand matching
Hom equivalences from #323. The signed evaluator still supplies the geometric
blue-orientation, mirror, and framing comparisons.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.Movie.TypeI
open CategoryTheory ReidemeisterDiagram
variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- The proved Type I presentations: both R1 signs, both R2 alignments,
and both time orders in each case. -/
inductive Case
  | mm1Positive | mm1Negative | mm2Positive | mm2Negative
  | mm3Antiparallel | mm3Parallel | mm4Antiparallel | mm4Parallel
  deriving DecidableEq, Fintype

/-- Exact cut type of the displayed local presentation. -/
def Case.boundary : Case → Type
  | .mm1Positive | .mm1Negative | .mm2Positive | .mm2Negative => Unit
  | .mm3Antiparallel | .mm3Parallel | .mm4Antiparallel | .mm4Parallel => Bool

/-- Exact starting and ending diagram, retaining the raw R1 shifts. -/
def endpoint : (c : Case) → Diagram P k c.boundary
  | .mm1Positive => positiveStrand
  | .mm1Negative => negativeStrand
  | .mm2Positive => positiveCurl
  | .mm2Negative => negativeCurl
  | .mm3Antiparallel | .mm3Parallel => r2Strands
  | .mm4Antiparallel => antiparallelBigon
  | .mm4Parallel => parallelBigon

/-- The actual two-event clip, rather than an arbitrary inverse-map pair. -/
def moving : (c : Case) → Movie (ReidemeisterEvent (P := P) (k := k))
    (endpoint c) (endpoint c)
  | .mm1Positive => MM1.positive
  | .mm1Negative => MM1.negative
  | .mm2Positive => MM2.positive
  | .mm2Negative => MM2.negative
  | .mm3Antiparallel => MM3.antiparallel
  | .mm3Parallel => MM3.parallel
  | .mm4Antiparallel => MM4.antiparallel
  | .mm4Parallel => MM4.parallel

/-- The other side of every displayed Type I move is stationary. -/
def stationary (c : Case) : Movie (ReidemeisterEvent (P := P) (k := k))
    (endpoint c) (endpoint c) := .identity (endpoint c)

/-- Assemble the eight existing comparisons without choosing any admitted maps. -/
theorem comparison : (c : Case) →
    Cx.Homotopic ((moving (P := P) (k := k) c).map ReidemeisterEvent.map)
      ((stationary c).map ReidemeisterEvent.map)
  | .mm1Positive => MM1.positive_comparison
  | .mm1Negative => MM1.negative_comparison
  | .mm2Positive => MM2.positive_comparison
  | .mm2Negative => MM2.negative_comparison
  | .mm3Antiparallel => MM3.antiparallel_comparison
  | .mm3Parallel => MM3.parallel_comparison
  | .mm4Antiparallel => MM4.antiparallel_comparison
  | .mm4Parallel => MM4.parallel_comparison

/-- The specified crossingless object after the already proved cancellations. -/
def reducedObject : (c : Case) → FoamCat P k c.boundary
  | .mm1Positive | .mm2Positive => FoamCat.curlStrand.shiftBy 1
  | .mm1Negative | .mm2Negative => FoamCat.curlStrand.shiftBy (-1)
  | .mm3Antiparallel | .mm3Parallel | .mm4Antiparallel | .mm4Parallel => FoamCat.swapArcs

/-- Concrete endpoint cancellation, using exactly the equivalences of #177,
#194 and #207/#216. The crossingless cases require no Gaussian elimination. -/
def cancellation : (c : Case) → Cx.HEquiv (endpoint (P := P) (k := k) c).complex
    (Cx.single (reducedObject c) 0)
  | .mm1Positive | .mm1Negative | .mm3Antiparallel | .mm3Parallel => .refl _
  | .mm2Positive => FoamCat.reidemeisterOnePos
  | .mm2Negative => FoamCat.reidemeisterOneNeg
  | .mm4Antiparallel => FoamCat.antiparallelEquiv
  | .mm4Parallel => FoamCat.RII.Parallel.equiv

/-- The concrete local Hom reduction for each presented case. -/
def reduction (c : Case) : Cx.LocalHomReduction
    (endpoint (P := P) (k := k) c).complex (endpoint c).complex
    (Cx.single (reducedObject c) 0) (Cx.single (reducedObject c) 0) :=
  .ofHEquivs (cancellation c) (cancellation c)

/-- After the same specified cancellation, the actual two-event and stationary
clips are equal on the nose: there are no single-term homotopy boundaries. -/
theorem reduced_comparison (c : Case) :
    (reduction (P := P) (k := k) c).bend ((moving c).map ReidemeisterEvent.map) =
      (reduction c).bend ((stationary c).map ReidemeisterEvent.map) := by
  simpa only [reduction, Cx.LocalHomReduction.ofHEquivs, Category.assoc] using
    Cx.single_homotopic_eq
      (((comparison (P := P) (k := k) c).comp_right (cancellation c).inv).comp_left
        (cancellation c).hom)

/-- The stationary clip has coefficient +1 at every admissible reduced state. -/
theorem stationary_coefficient (c : Case) (σ : (reducedObject (P := P) (k := k) c).E → Bool)
    (hσ : (reducedObject (P := P) (k := k) c).web.Adm σ) :
    FoamCat.singleCoefficient (reducedObject c) σ
      ((reduction c).bend ((stationary c).map ReidemeisterEvent.map)) = 1 :=
  FoamCat.reduced_identity_coefficient _ _ hσ (cancellation c)

/-- Every admissible pigment state, including both constants and every mixed
admissible matching state, detects +1 on all eight actual Type I clips. -/
theorem moving_coefficient (c : Case) (σ : (reducedObject (P := P) (k := k) c).E → Bool)
    (hσ : (reducedObject (P := P) (k := k) c).web.Adm σ) :
    FoamCat.singleCoefficient (reducedObject c) σ
      ((reduction c).bend ((moving c).map ReidemeisterEvent.map)) = 1 :=
  (congrArg (FoamCat.singleCoefficient (reducedObject c) σ) (reduced_comparison c)).trans
    (stationary_coefficient c σ hσ)

/-- The same coefficient +1 survives every common quantum framing offset. -/
theorem framed_coefficient (c : Case) (n : ℤ)
    (σ : (reducedObject (P := P) (k := k) c).E → Bool)
    (hσ : (reducedObject (P := P) (k := k) c).web.Adm σ) :
    FoamCat.singleCoefficient (FoamCat.shiftObj (reducedObject c) n) σ
      (FoamCat.shiftSingle n ((reduction c).bend ((moving c).map ReidemeisterEvent.map))) = 1 :=
  (FoamCat.singleCoefficient_shift (reducedObject c) n σ
    ((reduction c).bend ((moving c).map ReidemeisterEvent.map))).trans
      (moving_coefficient c σ hσ)

/-- All eight comparisons hold after arbitrary presented placement, including
closure/bending exteriors, and every common quantum offset. This supplies the
algebraic comparison once a geometric variant is identified with these data. -/
theorem framed_inContext (c : Case) {D : Type}
    (H : DiagramContext P k c.boundary D) (n : ℤ) :
    Cx.Homotopic
      ((FoamCat.shiftCx n).map ((Movie.inContext H (moving c)).map ReidemeisterEvent.map))
      ((FoamCat.shiftCx n).map ((Movie.inContext H (stationary c)).map ReidemeisterEvent.map)) :=
  (H.map_homotopic (comparison c)).map (FoamCat.shiftFunctor P k D n)

/-- MM1's two raw shifts require exactly one unshifted strand Hom bound. -/
theorem mm1_certificate_iff : MM1.CertificateTarget (P := P) (k := k) ↔
    FoamCat.CrossinglessCertificateTarget (FoamCat.curlStrand (P := P) (k := k)) := by
  simpa only [MM1.CertificateTarget, FoamCat.shiftBy, FoamCat.shiftObj, and_self] using
    and_congr (FoamCat.crossinglessCertificate_shift_iff
      (FoamCat.curlStrand (P := P) (k := k)) 1)
      (FoamCat.crossinglessCertificate_shift_iff
        (FoamCat.curlStrand (P := P) (k := k)) (-1))

/-- The opposite R1 time order has exactly the same base Hom obligation. -/
theorem mm2_certificate_iff : MM2.CertificateTarget (P := P) (k := k) ↔
    FoamCat.CrossinglessCertificateTarget (FoamCat.curlStrand (P := P) (k := k)) := by
  simpa only [MM1.CertificateTarget, MM2.CertificateTarget] using
    (mm1_certificate_iff (P := P) (k := k))

/-- Both R2 time orders and both alignments use one identical matching bound. -/
theorem mm3_mm4_certificate_iff : MM3.CertificateTarget (P := P) (k := k) ↔
    MM4.CertificateTarget (P := P) (k := k) := Iff.rfl

/-- The reduced endomorphisms of all eight clips are spanned by the identity
in the original generated lattice (Bar-Natan Lemma 8.6, l.1766–1768). -/
theorem reduced_scalar : (c : Case) →
    (f : reducedObject (P := P) (k := k) c ⟶ reducedObject c) →
      ∃ a : k, f = a • 𝟙 (reducedObject c)
  | .mm1Positive | .mm2Positive => FoamCat.curlStrand_scalar 1
  | .mm1Negative | .mm2Negative => FoamCat.curlStrand_scalar (-1)
  | .mm3Antiparallel | .mm3Parallel | .mm4Antiparallel | .mm4Parallel =>
      FoamCat.swapArcs_scalar 0

/-- The local single-term certificate for each of the eight actual integral clips. -/
def integralSimple [CharZero R] (c : Case) :
    Cx.SimpleLocalHom (k := ℤ) (Cx.single (reducedObject (P := P) (k := ℤ) c) 0)
      (Cx.single (reducedObject c) 0) :=
  FoamCat.identitySimple _ (reduced_scalar c) Int.cast_injective 0

/-- The two clips have coordinate +1 in the actual integral Hom line.
The previously computed raw coefficients give this by faithful descent. -/
theorem integral_coefficients [CharZero R] (c : Case) :
    (integralSimple (P := P) c).coefficient
        ((reduction c).bend ((moving c).map ReidemeisterEvent.map)) = 1 ∧
      (integralSimple (P := P) c).coefficient
        ((reduction c).bend ((stationary c).map ReidemeisterEvent.map)) = 1 :=
  ⟨(FoamCat.identityHomEquiv_eq_one_iff _ (reduced_scalar c) Int.cast_injective _
      (fun _ => false) (fun _ _ => rfl)).mpr (moving_coefficient c _ (fun _ _ => rfl)),
    (FoamCat.identityHomEquiv_eq_one_iff _ (reduced_scalar c) Int.cast_injective _
      (fun _ => false) (fun _ _ => rfl)).mpr (stationary_coefficient c _ (fun _ _ => rfl))⟩

/-- Discharge both sign-specific bounds in the original MM1 certificate target. -/
theorem mm1_integral_certificate [CharZero R] : MM1.CertificateTarget (P := P) (k := ℤ) :=
  ⟨FoamCat.curlStrand_integral_certificate 1, FoamCat.curlStrand_integral_certificate (-1)⟩

/-- The same strand bounds discharge the original MM2 target. -/
theorem mm2_integral_certificate [CharZero R] : MM2.CertificateTarget (P := P) (k := ℤ) :=
  mm2_certificate_iff.mpr (mm1_certificate_iff.mp mm1_integral_certificate)

/-- The degree-zero matching bound discharges the original MM3 target. -/
theorem mm3_integral_certificate [CharZero R] : MM3.CertificateTarget (P := P) (k := ℤ) :=
  FoamCat.swapArcs_integral_certificate 0

/-- The same matching bound discharges the original MM4 target. -/
theorem mm4_integral_certificate [CharZero R] : MM4.CertificateTarget (P := P) (k := ℤ) :=
  mm3_mm4_certificate_iff.mp mm3_integral_certificate

end ExoticS4.Gl2.Tangle.Movie.TypeI
