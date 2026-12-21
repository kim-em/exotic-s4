import ExoticS4.Paper.Manifold.KnotBarMeridianAnnulusHomotopy

/-!
# Based words of the actual C7 annulus-end legs

The annulus homotopy supplies actual tails from the common north pole
to each leg. Thus the difference-word computation applies to the full
leg circles on the central regions, as well as to the middle cuffs
(X 1493–1496). These topological loop formulas do not assert a positive
smooth pants parametrization.
-/

open AbstractSimplicialComplex Set Topology TauCeti
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- The middle annulus reference point is the original meridian corner
(X 1493–1496). -/
theorem exteriorMeridianLevel_middle_base {n : ℕ} (e : Edge n) :
    exteriorMeridianLevel e meridianMiddle RectangularCircle.base =
      exteriorMeridianCorner e false false :=
  (exteriorMeridianAnnulus_middle e _).trans (exteriorMeridianCuff_base e)

/-- The north-cap tail followed by the actual transverse annulus trace
reaches any specified level, including either leg circle (X 1493–1496). -/
def exteriorMeridianLevelTail {n : ℕ} (e : Edge n) (r : I) :
    Path (closedFacePrismNorth n)
      (exteriorBoundaryInclusion n (exteriorMeridianLevel e r RectangularCircle.base)) :=
  ((exteriorMeridianNorthTail e).cast rfl
    (congrArg (exteriorBoundaryInclusion n) (exteriorMeridianLevel_middle_base e))).trans
    (((exteriorMeridianLevelHomotopy e r).evalAt RectangularCircle.base).map
      (exteriorBoundaryInclusion n).continuous)

/-- The actual annulus-level loop based by the cap and transverse
trace, in the compact exterior itself (X 1493–1496). -/
def basedExteriorMeridianLevel {n : ℕ} (e : Edge n) (r : I) :
    Path (closedFacePrismNorth n) (closedFacePrismNorth n) :=
  ((exteriorMeridianLevelTail e r).trans
    ((exteriorMeridianLevelLoop e r).map (exteriorBoundaryInclusion n).continuous)).trans
      (exteriorMeridianLevelTail e r).symm

/-- The annular trace preserves the exact based meridian class,
including the motion of its corner (X 1493–1496). -/
theorem basedExteriorMeridianLevel_eq {n : ℕ} (e : Edge n) (r : I) :
    Path.Homotopic.Quotient.mk (basedExteriorMeridianLevel e r) =
      Path.Homotopic.Quotient.mk (basedExteriorMeridian e) := by
  let τ := (exteriorMeridianNorthTail e).cast rfl
    (congrArg (exteriorBoundaryInclusion n) (exteriorMeridianLevel_middle_base e))
  have h := congrArg (fun p => p.map (exteriorBoundaryInclusion n))
    (exteriorMeridianLevelLoop_trace e r)
  have h' := congrArg (fun p => Path.Homotopic.Quotient.mk τ ▷ p ▷
    (Path.Homotopic.Quotient.mk τ).symm) h
  have hp : ((τ.trans ((exteriorMeridianLevelLoop e meridianMiddle).map
      (exteriorBoundaryInclusion n).continuous)).trans τ.symm) = basedExteriorMeridian e := by
    ext t
    simp only [basedExteriorMeridian, Path.trans_apply, Path.map_coe,
      Function.comp_apply, Path.symm_apply, Path.cast_coe, exteriorMeridianLevelLoop_middle, τ]
  have h'' : Path.Homotopic.Quotient.mk (basedExteriorMeridian e) =
      Path.Homotopic.Quotient.mk (basedExteriorMeridianLevel e r) := by
    rw [← hp]
    simpa only [basedExteriorMeridianLevel, exteriorMeridianLevelTail,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      map_trans, map_rev, ← Path.Homotopic.Quotient.mk_map, rev_trans,
      Path.Homotopic.Quotient.trans_assoc, τ] using h'
  exact h''.symm

/-- Every actual annulus-level loop, including either whole leg, has
the prescribed ordered difference word with its constructed tail
(X 1493–1496). -/
theorem basedExteriorMeridianLevel_word {n : ℕ} (e : Edge n) (r : I) :
    toLoop (Path.Homotopic.Quotient.mk (basedExteriorMeridianLevel e r)) =
      exteriorPrismFreeBasis n (cuffWord e) := by
  rw [basedExteriorMeridianLevel_eq]
  exact basedExteriorMeridian_word e

/-- The actual loop on the whole leg of an original central region,
with the ordered edge-meridian direction (X 1493–1496). -/
def exteriorTriangleLegLoop {n : ℕ} (P : Face n) (j : Fin 3) :
    Path (exteriorTriangleLeg P j RectangularCircle.base)
      (exteriorTriangleLeg P j RectangularCircle.base) :=
  exteriorMeridianLevelLoop (pants P j) (meridianAnnulusEnd (edgeLinkSide P j))

/-- The full leg loop stays in its specified actual central region
(X 1493–1496). -/
theorem exteriorTriangleLegLoop_mem_region {n : ℕ} (P : Face n) (j : Fin 3) (t : I) :
    exteriorTriangleLegLoop P j t ∈ range (trimmedTriangleBoundaryParam P) :=
  exteriorTriangleLeg_mem_region P j (exteriorMeridianParameterLoop (pants P j) t)

/-- The leg loop traverses its entire already embedded boundary circle,
including all rectangular corners (X 1493–1496). -/
theorem range_exteriorTriangleLegLoop {n : ℕ} (P : Face n) (j : Fin 3) :
    range (exteriorTriangleLegLoop P j) = range (exteriorTriangleLeg P j) :=
  (exteriorMeridianParameterLoop_surjective (pants P j)).range_comp (exteriorTriangleLeg P j)

/-- The actual leg circle, based by the explicit cap and annular trace,
has the original ordered edge word (X 1493–1496). -/
theorem exteriorTriangleLegLoop_word {n : ℕ} (P : Face n) (j : Fin 3) :
    toLoop (Path.Homotopic.Quotient.mk
      (((exteriorMeridianLevelTail (pants P j) (meridianAnnulusEnd (edgeLinkSide P j))).trans
        ((exteriorTriangleLegLoop P j).map (exteriorBoundaryInclusion n).continuous)).trans
          (exteriorMeridianLevelTail (pants P j) (meridianAnnulusEnd (edgeLinkSide P j))).symm)) =
      exteriorPrismFreeBasis n (cuffWord (pants P j)) :=
  basedExteriorMeridianLevel_word (pants P j) _

/-- Reverse the actual leg loop according to the existing `cuffSide`
convention. Agreement with positive pants coordinates remains a
geometric comparison (X 1493–1496). -/
def signedExteriorTriangleLegLoop {n : ℕ} (P : Face n) (j : Fin 3) :
    Path (exteriorTriangleLeg P j RectangularCircle.base)
      (exteriorTriangleLeg P j RectangularCircle.base) :=
  if cuffSide P j then (exteriorTriangleLegLoop P j).symm else exteriorTriangleLegLoop P j

/-- The actual signed leg loop with its cap and annular-trace tail
(X 1493–1496). -/
def basedSignedExteriorTriangleLeg {n : ℕ} (P : Face n) (j : Fin 3) :
    Path (closedFacePrismNorth n) (closedFacePrismNorth n) :=
  let τ := exteriorMeridianLevelTail (pants P j) (meridianAnnulusEnd (edgeLinkSide P j))
  (τ.trans ((signedExteriorTriangleLegLoop P j).map
    (exteriorBoundaryInclusion n).continuous)).trans τ.symm

/-- The signed actual leg loop has the corrected leg word, rather than
three all-positive ordered edge differences (X 1493–1496). -/
theorem basedSignedExteriorTriangleLeg_word {n : ℕ} (P : Face n) (j : Fin 3) :
    toLoop (Path.Homotopic.Quotient.mk (basedSignedExteriorTriangleLeg P j)) =
      exteriorPrismFreeBasis n (legWord P j) := by
  cases hb : cuffSide P j
  · simpa only [basedSignedExteriorTriangleLeg, signedExteriorTriangleLegLoop,
      hb, Bool.false_eq_true, ↓reduceIte, legWord] using exteriorTriangleLegLoop_word P j
  · have hi : toLoop (Path.Homotopic.Quotient.mk (basedSignedExteriorTriangleLeg P j)) =
        (toLoop (Path.Homotopic.Quotient.mk (basedExteriorMeridianLevel (pants P j)
          (meridianAnnulusEnd (edgeLinkSide P j)))))⁻¹ := by
      let τ := exteriorMeridianLevelTail (pants P j) (meridianAnnulusEnd (edgeLinkSide P j))
      let p := exteriorMeridianLevelLoop (pants P j) (meridianAnnulusEnd (edgeLinkSide P j))
      simp only [basedSignedExteriorTriangleLeg, signedExteriorTriangleLegLoop, hb, ↓reduceIte]
      change toLoop (Path.Homotopic.Quotient.mk
        ((τ.trans (p.symm.map (exteriorBoundaryInclusion n).continuous)).trans τ.symm)) =
          (toLoop (Path.Homotopic.Quotient.mk
            ((τ.trans (p.map (exteriorBoundaryInclusion n).continuous)).trans τ.symm)))⁻¹
      rw [← Path.map_symm]
      apply toPathClass_injective
      simp only [toPathClass_inv, toPathClass_toLoop, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, rev_trans, rev_rev,
        Path.Homotopic.Quotient.trans_assoc]
    rw [hi, basedExteriorMeridianLevel_word, ← map_inv]
    simp only [legWord, hb, ↓reduceIte]

/-- The actual face-difference path used to conjugate the second leg
in the cyclic peripheral relation (X 1493–1496). -/
def exteriorTriangleLegConjugator {n : ℕ} (P : Face n) (j : Fin 3) :
    Path (closedFacePrismNorth n) (closedFacePrismNorth n) :=
  if faceReversed P then Path.refl _ else
    if j = 1 then exteriorPrismDifferencePath (face P 0) (face P 1) else Path.refl _

/-- The conjugating path has exactly the already specified leg tail
word (X 1493–1496). -/
theorem exteriorTriangleLegConjugator_word {n : ℕ} (P : Face n) (j : Fin 3) :
    toLoop (Path.Homotopic.Quotient.mk (exteriorTriangleLegConjugator P j)) =
      exteriorPrismFreeBasis n (legTail P j) := by
  cases hb : faceReversed P <;> by_cases hj : j = 1 <;>
    simp only [exteriorTriangleLegConjugator, legTail, hb, hj, ↓reduceIte,
      Bool.false_eq_true, Path.Homotopic.Quotient.mk_refl, toLoop_refl, map_one,
      exteriorPrismDifferencePath_word]

/-- Actual signed leg representatives with the cyclic basing convention
of `basedLegWord` (X 1493–1496). These are paths in the compact exterior;
no positive pants parametrization is asserted. -/
def basedExteriorTriangleLeg {n : ℕ} (P : Face n) (j : Fin 3) :
    Path (closedFacePrismNorth n) (closedFacePrismNorth n) :=
  ((exteriorTriangleLegConjugator P j).trans (basedSignedExteriorTriangleLeg P j)).trans
    (exteriorTriangleLegConjugator P j).symm

/-- Exact based peripheral words for the actual signed leg loops
(X 1493–1496). -/
theorem basedExteriorTriangleLeg_word {n : ℕ} (P : Face n) (j : Fin 3) :
    toLoop (Path.Homotopic.Quotient.mk (basedExteriorTriangleLeg P j)) =
      exteriorPrismFreeBasis n (basedLegWord P j) := by
  simp only [basedExteriorTriangleLeg, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, toLoop_trans, toLoop_symm,
    exteriorTriangleLegConjugator_word, basedSignedExteriorTriangleLeg_word,
    basedLegWord, map_mul, map_inv]

/-- The three actual signed peripheral representatives satisfy the
cyclic pants relation in the compact exterior. This checks the based
words; it does not construct the pants coordinates (X 1493–1496). -/
theorem basedExteriorTriangleLeg_relation {n : ℕ} (P : Face n) :
    toLoop (Path.Homotopic.Quotient.mk (basedExteriorTriangleLeg P 0)) *
      toLoop (Path.Homotopic.Quotient.mk (basedExteriorTriangleLeg P 1)) *
        toLoop (Path.Homotopic.Quotient.mk (basedExteriorTriangleLeg P 2)) = 1 := by
  rw [basedExteriorTriangleLeg_word, basedExteriorTriangleLeg_word, basedExteriorTriangleLeg_word,
    ← map_mul, ← map_mul, basedLegWord_relation, map_one]

end ExoticS4.KnotBar.Pants
