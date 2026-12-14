module

public import ExoticS4.Lib.Gluing.SweepAlgebra.SingleLiftedAnnulus
public import ExoticS4.Paper.VacuumSewingWiring

/-!
# The marked vacuum of a single annulus

In F l.2465–2468 and 2704–2710 the first oriented sweep leaves the
prescribed lift and the second returns to it. Multiplying the two
translated matrices and then taking the marked entry preserves the
paired coefficient. The existing vacuum equation rules out taking
the marked entry of each oriented factor when the paired class is nonzero.
-/

@[expose] public noncomputable section

namespace ExoticS4.FaceTheory

variable {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation}
  {cut : Cut X} {T : ThomModel} (F : FaceTheory k o cut T)

/-- The marked vacuum in position zero and the object assigned to a
specified translated vacuum in position one (F l.971–983, 2704–2710). -/
def vacuumTranslateObj (translated : F.Link) : Fin 2 → F.C.Obj :=
  ![F.vacObj, F.obj translated]

/-- Matrices of cohomology classes between the two specified face objects,
with target rows and source columns (F l.971–983). -/
abbrev VacuumHomMatrix (translated : F.Link) :=
  ∀ i j, (F.C.Hom (F.vacuumTranslateObj translated j) (F.vacuumTranslateObj translated i)).H

/-- Compose matrices using the face Hom compositions at both
intermediate lifts (F l.971–983, 2704–2710). -/
def vacuumMatrixComp {translated : F.Link} (A B : F.VacuumHomMatrix translated) :
    F.VacuumHomMatrix translated :=
  fun i j => ∑ l : Fin 2,
    (F.C.comp (F.vacuumTranslateObj translated j) (F.vacuumTranslateObj translated l)
      (F.vacuumTranslateObj translated i)).mapH₂ (A i l) (B l j)

/-- The marked entry of an opposite pair of odd sweeps is their actual
face Hom composition through the translated vacuum. This retains the
term with intermediate lift one (F l.2467–2468, 2704–2710). -/
theorem vacuumMatrixComp_marked {translated : F.Link} (A B : F.VacuumHomMatrix translated)
    (hA : A 0 0 = 0) :
    F.vacuumMatrixComp A B 0 0 =
      (F.C.comp F.vacObj (F.obj translated) F.vacObj).mapH₂ (A 0 1) (B 1 0) := by
  rw [vacuumMatrixComp, Fin.sum_univ_two, hA, map_zero, LinearMap.zero_apply, zero_add]
  rfl

end ExoticS4.FaceTheory

namespace ExoticS4.SweepTheory

open SweepAlgebra.SingleLiftedAnnulus

variable {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation}
  {cut : Cut X} {T : ThomModel} {F : FaceTheory k o cut T} {G : SweepFaceGeometry F}

/-- At the actual marked vacuum, `vacValue_paired` forces the annular
pair to vanish if the positive sweep is evaluated by compressing its
two-translate matrix to the original lift (F l.2465–2468, 2704–2710). -/
theorem vacuumCoeff_zero_of_vacTClass_eq_odd_corner
    (W : SweepTheory k F G) (g : W.Lift) {R : Type*} [CommRing R]
    (D : Rˣ) (r : R) (m : ℤ)
    (place : letI := vacEndRing F
      R →+* (F.C.Hom F.vacObj F.vacObj).H)
    (h : W.vacTClass g = place (translate D (2 * m + 1) r 0 0)) :
    W.vacuumCoeff (W.proj g) 0 = 0 := by
  let _ := vacEndRing F
  rw [W.vacuumCoeff_zero_eq_vacTClass_paired g, h, translate_odd]
  simp

/-- At a designated vacuum collar, a compressed odd trace would make
the signed paired torus evaluate to zero in the face Hom. This applies
the vacuum specialization to the existing marked collar reading
(F l.2465–2468, 2485–2490, 2704–2710). -/
theorem torusPair_evaluate_eq_zero_of_vacTClass_eq_odd_corner
    (W : SweepTheory k F G) (g : W.Lift) (t : Fin G.geometry.numCuts)
    (ht : W.proj g = G.cutWord t) {R : Type*} [CommRing R]
    (D : Rˣ) (r : R) (m : ℤ)
    (place : letI := vacEndRing F
      R →+* (F.C.Hom F.vacObj F.vacObj).H)
    (h : W.vacTClass g = place (translate D (2 * m + 1) r 0 0)) :
    (W.collarReading G.vacuum t G.vacuumColor).evaluate (W.torusPair G.vacuum t G.vacuumColor) =
      0 := by
  have hz := W.vacuumCoeff_zero_of_vacTClass_eq_odd_corner g D r m place h
  have hcast {A B : GComplex k} (e : A = B) :
      cast (congrArg GComplex.H e) (0 : A.H) = 0 := by
    cases e
    rfl
  rw [← W.atCuts.specialize _ _ _ (G.vacuum_width t), W.collarReading_class, ← ht]
  apply (Equiv.cast (congrArg GComplex.H G.vacuumEnd_eq)).injective
  change cast (congrArg GComplex.H G.vacuumEnd_eq) _ =
    cast (congrArg GComplex.H G.vacuumEnd_eq) 0
  rw [hcast G.vacuumEnd_eq]
  exact hz

end ExoticS4.SweepTheory
