/-
The vacuum on the half-turn cylinder, cut along the pair of pants.
F l.263–266; X l.5857–5864.
-/
module

public import ExoticS4.Lib.Annular.IdentityBandCut
public import ExoticS4.Lib.Homological.GComplexInverse
public import ExoticS4.Lib.Strict.MixedTraceFubini
public import ExoticS4.Lib.Strict.TraceLayerUpperBound

/-!
# The cable vacuum in the strict cut model

At empty ends the band category of the pants is the monoidal dg category
`D` and the cut cylinder is its tautological bimodule. The seam transport
acts on the covariant coefficient slot. Removing the two empty collars
identifies the cyclic cut coefficient with `Hom_D(a, T b)`, with both
dg actions. This comparison applies to an actual cable when its marked
self-gluing comparison with that cut is given.
-/

@[expose] public noncomputable section

namespace ExoticS4.Handles

open DGCat Strict

variable {k : Type} [CommRing k] (D : StrictMonoidalDGCat k) (T : DGFunctor D.cat D.cat)

/-- The half-turn acts on the empty-to-empty bands and fixes their sole
configuration (X l.5840–5849, 5860). -/
def cableSeamTwist : D.toDGBicat.SeamTwist where
  conf := id
  map _ _ := T

/-- Cutting the vacuum leaves the empty cylinder, the identity band at the
empty configuration (X l.5860–5861). -/
def cableVacuum : D.toDGBicat.TwistedTraceObj D.toDGBicat.tautologicalBimodule
    (cableSeamTwist D T) :=
  ⟨PUnit.unit, D.unitObj⟩

/-- The normalized cyclic Hom on the cut cylinder (F l.263–266; X l.5860–5861). -/
abbrev cableCutHom : GComplex k :=
  DGBicat.twistedTraceHom D.toDGBicat.tautologicalBimodule (cableSeamTwist D T)
    (cableVacuum D T) (cableVacuum D T)

/-- Remove both unit collars at every bar length. The untwisted
unit comparison restricts in the covariant variable along the seam
transport (X l.5857–5861). -/
def cableCutToTrace :
    GComplex.Hom (cableCutHom D T) (Trace.twistedComplex (Bimodule.diagonal D.cat) T) :=
  Trace.mapHom ((D.toDGBicat.identityCoefficientToDiagonal PUnit.unit PUnit.unit).restrictTarget T)

/-- Restore the two unit collars, with the same return transport
(X l.5857–5861). -/
def traceToCableCut :
    GComplex.Hom (Trace.twistedComplex (Bimodule.diagonal D.cat) T) (cableCutHom D T) :=
  Trace.mapHom ((D.toDGBicat.diagonalToIdentityCoefficient PUnit.unit PUnit.unit).restrictTarget T)

/-- Restricting a split pair of coefficient maps retains its splitting on the trace. -/
private theorem restrictTrace_comp {C : DGCat k} (S : DGFunctor C C) {P Q : Bimodule C C}
    (φ : Bimodule.Hom P Q) (ψ : Bimodule.Hom Q P)
    (h : ψ.comp φ = Bimodule.Hom.id P) :
    (Trace.mapHom (ψ.restrictTarget S)).comp (Trace.mapHom (φ.restrictTarget S)) =
      GComplex.Hom.id (Trace.twistedComplex P S) :=
  (Trace.mapHom_comp (ψ.restrictTarget S) (φ.restrictTarget S)).symm.trans
    ((congrArg (fun f => Trace.mapHom (f.restrictTarget S)) h).trans Trace.mapHom_id)

/-- The two unit collars can be removed and then restored on the cut complex. -/
theorem traceToCableCut_comp :
    (traceToCableCut D T).comp (cableCutToTrace D T) = GComplex.Hom.id _ := by
  exact restrictTrace_comp T _ _
    (D.toDGBicat.diagonalToIdentityCoefficient_comp PUnit.unit PUnit.unit)

/-- Restoring the two unit collars and removing them again fixes the twisted trace. -/
theorem cableCutToTrace_comp :
    (cableCutToTrace D T).comp (traceToCableCut D T) = GComplex.Hom.id _ := by
  exact restrictTrace_comp T _ _
    (D.toDGBicat.identityCoefficientToDiagonal_comp PUnit.unit PUnit.unit)

/-- The normalization is a dg isomorphism of the modeled vacuum complex
and the normalized twisted Hochschild complex (X l.5857–5864). -/
def cableCutEquiv :
    (cableCutHom D T).V ≃ₗ[k] (Trace.twistedComplex (Bimodule.diagonal D.cat) T).V :=
  LinearEquiv.ofLinearMap (cableCutToTrace D T).f (traceToCableCut D T).f
    (congrArg GComplex.Hom.f (cableCutToTrace_comp D T))
    (congrArg GComplex.Hom.f (traceToCableCut_comp D T))

open Classical in
/-- The comparison sends the actual cut coefficient into the same length-zero
summand, with only the two unit collars removed (F l.265; X l.5860–5861). -/
theorem cableCutToTrace_insert (a : D.cat.Obj)
    (x : (D.cat.Hom (D.mul.obj (D.unitObj, a)) (D.mul.obj (T.obj a, D.unitObj))).V) :
    (cableCutToTrace D T).f
      ((DGBicat.twistedTraceInsert D.toDGBicat.tautologicalBimodule (cableSeamTwist D T)
        (cableVacuum D T) (cableVacuum D T) a).f x) =
      (Trace.insertZeroHom ((Bimodule.diagonal D.cat).twist T) a).f
        ((D.cat.castHom (D.unit_mul a) (D.mul_unit (T.obj a))).f x) :=
  Trace.mapHom_insertZero
    ((D.toDGBicat.identityCoefficientToDiagonal PUnit.unit PUnit.unit).restrictTarget T) a x

/-- Once the marked geometric self-gluing map presents the vacuum complex
by the cut, the same comparison gives the quasi-isomorphism in X l.5860–5861. -/
theorem cableVacuum_quasiIso {R : GComplex k} (glue : GComplex.Hom (cableCutHom D T) R)
    (hglue : glue.QuasiIso) :
    (glue.comp (traceToCableCut D T)).QuasiIso := by
  change Function.Bijective (glue.comp (traceToCableCut D T)).mapH
  rw [show (glue.comp (traceToCableCut D T)).mapH = glue.mapH ∘ₗ (traceToCableCut D T).mapH from
    LinearMap.ext (glue.mapH_comp (traceToCableCut D T))]
  exact hglue.comp ((traceToCableCut D T).quasiIso_of_bijective (cableCutEquiv D T).symm.bijective)

/-- The comparison with the geometric vacuum evaluates a marked return at its
original cut coefficient (F l.265; X l.5860–5861, 5990–5994). -/
theorem cableVacuum_compare_insert {R : GComplex k} (glue : GComplex.Hom (cableCutHom D T) R)
    (a : D.cat.Obj)
    (x : (D.cat.Hom (D.mul.obj (D.unitObj, a)) (D.mul.obj (T.obj a, D.unitObj))).V) :
    (glue.comp (traceToCableCut D T)).f
      ((Trace.insertZeroHom ((Bimodule.diagonal D.cat).twist T) a).f
        ((D.cat.castHom (D.unit_mul a) (D.mul_unit (T.obj a))).f x)) =
      glue.f ((DGBicat.twistedTraceInsert D.toDGBicat.tautologicalBimodule (cableSeamTwist D T)
        (cableVacuum D T) (cableVacuum D T) a).f x) := by
  rw [← cableCutToTrace_insert D T a x]
  let cutArrow := (DGBicat.twistedTraceInsert D.toDGBicat.tautologicalBimodule (cableSeamTwist D T)
    (cableVacuum D T) (cableVacuum D T) a).f x
  exact congrArg (fun f => glue.f (f.f cutArrow)) (traceToCableCut_comp D T)

section Field

variable {K : Type} [Field K] (D' : StrictMonoidalDGCat K) (T' : DGFunctor D'.cat D'.cat)

/-- The upper bound in Proposition 9.3 follows once the pants Homs between
the chosen generators and their transports satisfy Proposition 7.2, and the
marked self-gluing map is a quasi-isomorphism (X l.5850–5864). -/
theorem cableVacuum_cohHLE {R : GComplex K} (glue : GComplex.Hom (cableCutHom D' T') R)
    (hglue : glue.QuasiIso) (hHom : ∀ a b, (D'.cat.Hom a b).CohHLE 0)
    (hTwisted : ∀ a b, (D'.cat.Hom a (T'.obj b)).CohHLE 0) :
    R.CohHLE 0 :=
  GComplex.CohHLE.of_surjective _ (cableVacuum_quasiIso D' T' glue hglue).2
    (Trace.twistedDiagonalCohHLE T' hHom hTwisted)

end Field

end ExoticS4.Handles
