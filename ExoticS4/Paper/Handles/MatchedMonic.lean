module

public import ExoticS4.Paper.Handles.MatchedLaurentCover
public import Mathlib.RingTheory.AdjoinRoot

/-!
# The monic presentation of the second conic and double cover

Over the first conic with (H') invertible, the equation for (Y) is monic over
the polynomial ring in (X). The discriminant presentation is then monic in
(Z=2z-Xx). This gives the generic injection used in X 6124–6146.
-/

@[expose] public noncomputable section

namespace ExoticS4.Handles.MatchedArcs

open Polynomial

section Monic

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A monic polynomial quotient embeds after any injective base change. -/
theorem adjoinRoot_map_injective (f : R →+* S) (hf : Function.Injective f)
    (p : R[X]) (hp : p.Monic) (q : S[X]) (hq : p.map f = q) :
    Function.Injective (AdjoinRoot.map f p q (dvd_of_eq hq.symm)) := by
  subst q
  apply (injective_iff_map_eq_zero _).mpr
  intro v
  induction v using AdjoinRoot.induction_on with
  | ih g =>
    intro hg
    have hm :
        AdjoinRoot.map f p (p.map f) (dvd_refl _) (AdjoinRoot.mk p g) =
          AdjoinRoot.mk (p.map f) (g.map f) := by
      simp [AdjoinRoot.map, ← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq, ← aeval_def]
    rw [hm, AdjoinRoot.mk_eq_zero, Polynomial.map_dvd_map f hf hp] at hg
    exact AdjoinRoot.mk_eq_zero.mpr hg

/-- The monic equation for the trace (Y), where (B=(y-2)/H'+4-C²)
(X l.1184, 6124–6126). -/
def matchingSecondConic (c B : R) : R[X][X] :=
  X ^ 2 - C (C c * X) * X + C (X ^ 2 - C B)

/-- The trace (X) from the polynomial base of the second conic (X l.6126). -/
def secondConicX (c B : R) : AdjoinRoot (matchingSecondConic c B) :=
  AdjoinRoot.of (matchingSecondConic c B) X

/-- The trace (Y) given by the monic generator of the second conic (X l.6126). -/
def secondConicY (c B : R) : AdjoinRoot (matchingSecondConic c B) :=
  AdjoinRoot.root (matchingSecondConic c B)

/-- The discriminant in the coordinate ring of the second conic, for (A=x²-4)
(X l.6127–6129). -/
def matchingDiscriminant (c B A : R) : AdjoinRoot (matchingSecondConic c B) :=
  AdjoinRoot.of _ (C A) * (secondConicX c B ^ 2 - 4) + 4 * (secondConicY c B - 2)

/-- The equation for (Z) is monic over the second conic (X l.6129). -/
def matchingDoubleCover (c B A : R) : (AdjoinRoot (matchingSecondConic c B))[X] :=
  X ^ 2 - C (matchingDiscriminant c B A)

/-- The second conic equation is monic in its second trace (X l.6126). -/
theorem matchingSecondConic_monic (c B : R) :
    (matchingSecondConic c B).Monic := by
  have h : (X ^ 2 - C (C c * X) * X + C (X ^ 2 - C B) : R[X][X]) =
      X ^ 2 + (-C (C c * X) * X + C (X ^ 2 - C B)) := by ring
  rw [matchingSecondConic, h]
  apply monic_X_pow_add
  compute_degree
  norm_num

private theorem matchingSecondConic_map (f : R →+* S) (c B : R) :
    (matchingSecondConic c B).map (Polynomial.mapRingHom f) =
      matchingSecondConic (f c) (f B) := by
  simp [matchingSecondConic]

private def secondConicMap (f : R →+* S) (c B : R) :
    AdjoinRoot (matchingSecondConic c B) →+*
      AdjoinRoot (matchingSecondConic (f c) (f B)) :=
  AdjoinRoot.map (Polynomial.mapRingHom f) _ _ (dvd_of_eq (matchingSecondConic_map f c B).symm)

private theorem secondConicMap_injective (f : R →+* S) (hf : Function.Injective f)
    (c B : R) : Function.Injective (secondConicMap f c B) := by
  exact adjoinRoot_map_injective _ (Polynomial.map_injective f hf) _
    (matchingSecondConic_monic c B) _ (matchingSecondConic_map f c B)

private theorem matchingDoubleCover_map (f : R →+* S) (c B A : R) :
    (matchingDoubleCover c B A).map (secondConicMap f c B) =
      matchingDoubleCover (f c) (f B) (f A) := by
  simp [matchingDoubleCover, matchingDiscriminant, secondConicX, secondConicY,
    secondConicMap, map_ofNat]

/-- Base change of the successive monic quotients defining the double cover
(X l.6124–6129, 6144–6146). -/
@[no_expose] def matchingDoubleCoverMap (f : R →+* S) (c B A : R) :
    AdjoinRoot (matchingDoubleCover c B A) →+*
      AdjoinRoot (matchingDoubleCover (f c) (f B) (f A)) :=
  AdjoinRoot.map (secondConicMap f c B) _ _
    (dvd_of_eq (matchingDoubleCover_map f c B A).symm)

/-- The successive monic equations in (Y) and (Z) give an injection after
passing from the first conic ring to its generic point (X l.6124–6146). -/
theorem matchingDoubleCoverMap_injective (f : R →+* S) (hf : Function.Injective f)
    (c B A : R) : Function.Injective (matchingDoubleCoverMap f c B A) := by
  exact adjoinRoot_map_injective _ (secondConicMap_injective f hf c B) _
    (monic_X_pow_sub_C _ (by decide)) _ (matchingDoubleCover_map f c B A)

end Monic

end ExoticS4.Handles.MatchedArcs
