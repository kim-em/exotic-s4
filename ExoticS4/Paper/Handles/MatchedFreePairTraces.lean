module

public import ExoticS4.Paper.Characters.FiniteTrace
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Trace polynomials for the free pair of a handle bar

Every word trace is a polynomial in the two generator traces and the product
trace. The identity holds over coefficient rings, so comparison with the
diagonal basis requires no extension of the field of definition
(X l.1275–1278, 6082–6089, 6132–6140).
-/

@[expose] public noncomputable section

namespace ExoticS4.Handles.MatchedArcs

open MvPolynomial Matrix
open ExoticS4.Characters SL2
open scoped MatrixGroups

private abbrev Entries := MvPolynomial (Fin 2 × Fin 2 × Fin 2) ℤ

private def generic (i : Fin 2) : Matrix (Fin 2) (Fin 2) Entries :=
  Matrix.of fun a b => X (i, a, b)

private def relations : Ideal Entries :=
  Ideal.span (Set.range fun i => (generic i).det - 1)

private abbrev UniversalPair := Entries ⧸ relations

private def universalPair (i : Fin 2) : SL(2, UniversalPair) :=
  ⟨(Ideal.Quotient.mk relations).mapMatrix (generic i), by
    rw [← (Ideal.Quotient.mk relations).map_det, ← map_one (Ideal.Quotient.mk relations)]
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
      (Ideal.subset_span ⟨i, rfl⟩)⟩

private def pairTraces {R : Type*} [CommRing R] (a b : SL(2, R)) : Fin 3 → R :=
  ![tr a, tr b, tr (a * b)]

private theorem exists_tracePolynomial (w : FreeGroup (Fin 2)) :
    ∃ P : MvPolynomial (Fin 3) ℤ,
      ∀ {R : Type} [CommRing R] (a b : SL(2, R)),
        aeval (pairTraces a b) P = tr (FreeGroup.lift ![a, b] w) := by
  let ρ : FreeGroup (Fin 2) →* SL(2, UniversalPair) := FreeGroup.lift universalPair
  let e := aeval (R := ℤ) (pairTraces (universalPair 0) (universalPair 1))
  have h := tr_mem_of_free_pair e.range ρ
    (show tr (ρ (FreeGroup.of 0)) ∈ e.range from ⟨X 0, by simp [ρ, e, pairTraces]⟩)
    (show tr (ρ (FreeGroup.of 1)) ∈ e.range from ⟨X 1, by simp [ρ, e, pairTraces]⟩)
    (show tr (ρ (FreeGroup.of 0) * ρ (FreeGroup.of 1)) ∈ e.range from
      ⟨X 2, by simp [ρ, e, pairTraces]⟩) w
  obtain ⟨P, hP⟩ := h
  refine ⟨P, ?_⟩
  intro R _ a b
  let g : Fin 2 → SL(2, R) := ![a, b]
  let f : Entries →ₐ[ℤ] R := aeval fun i => (g i.1).val i.2.1 i.2.2
  have hmatrix (i : Fin 2) : f.toRingHom.mapMatrix (generic i) = (g i).val := by
    ext j l
    exact aeval_X _ _
  have hker : relations ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change f ((generic i).det - 1) = 0
    rw [map_sub, map_one]
    change f.toRingHom (generic i).det - 1 = 0
    rw [f.toRingHom.map_det, hmatrix, (g i).property, sub_self]
  let φ : UniversalPair →ₐ[ℤ] R := Ideal.Quotient.liftₐ relations f (fun i hi => hker hi)
  have hu (i : Fin 2) : SpecialLinearGroup.map φ.toRingHom (universalPair i) = g i := by
    apply SpecialLinearGroup.ext
    intro j l
    exact congrFun (congrFun (hmatrix i) j) l
  have hρ : (SpecialLinearGroup.map φ.toRingHom).comp ρ = FreeGroup.lift g := by
    apply FreeGroup.ext_hom
    intro i
    simpa [ρ] using hu i
  have htr (c : SL(2, UniversalPair)) :
      φ (tr c) = tr (SpecialLinearGroup.map φ.toRingHom c) :=
    AddMonoidHom.map_trace φ c.val
  have he : φ.comp e = aeval (R := ℤ) (pairTraces a b) := by
    apply MvPolynomial.algHom_ext
    intro i
    change φ (e (X i)) = _
    simp only [e, aeval_X]
    fin_cases i
    · exact (htr _).trans (congrArg tr (hu 0))
    · exact (htr _).trans (congrArg tr (hu 1))
    · change φ (tr (universalPair 0 * universalPair 1)) = tr (a * b)
      rw [htr, map_mul, hu, hu]
      rfl
  rw [← he, AlgHom.comp_apply]
  change φ (e.toRingHom P) = _
  rw [hP, htr]
  exact congrArg tr (DFunLike.congr_fun hρ w)

/-- The signed trace of a free word, as a polynomial in the Fricke coordinates
(X l.1275–1278, 6082–6089, 6137–6140). -/
@[no_expose] def freePairTracePolynomial (w : FreeGroup (Fin 2)) : MvPolynomial (Fin 3) ℤ :=
  (exists_tracePolynomial w).choose

/-- The trace polynomial specializes to the original word trace for every pair.
In particular its value on the split diagonal slice is independent of the
eigenbasis and descends over any coefficient ring (X l.6137–6140). -/
theorem aeval_freePairTracePolynomial {R : Type} [CommRing R] (a b : SL(2, R))
    (w : FreeGroup (Fin 2)) :
    aeval ![tr a, tr b, tr (a * b)] (freePairTracePolynomial w) =
      tr (FreeGroup.lift ![a, b] w) :=
  (exists_tracePolynomial w).choose_spec a b

/-- Comparing two representations on the two free generators suffices for the
same trace evaluation on all exterior words (X l.6082–6089, 6137–6140). -/
theorem aeval_freePairTracePolynomial_of_rep {R : Type} [CommRing R]
    (ρ : FreeGroup (Fin 2) →* SL(2, R)) (w : FreeGroup (Fin 2)) :
    aeval ![tr (ρ (FreeGroup.of 0)), tr (ρ (FreeGroup.of 1)),
      tr (ρ (FreeGroup.of 0) * ρ (FreeGroup.of 1))] (freePairTracePolynomial w) =
      tr (ρ w) := by
  rw [aeval_freePairTracePolynomial]
  have h : FreeGroup.lift ![ρ (FreeGroup.of 0), ρ (FreeGroup.of 1)] = ρ := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp
  rw [h]

end ExoticS4.Handles.MatchedArcs
