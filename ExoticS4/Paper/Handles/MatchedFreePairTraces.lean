module

public import ExoticS4.Paper.Characters.FiniteTrace
public import ExoticS4.Paper.Characters.DoubleTwistSpecialization
public import ExoticS4.Paper.Handles.MatchedFramedCoordinates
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

variable (k : Type) [CommRing k]

/-- The entry coordinates of the two free generators (X l.6082–6089). -/
abbrev FreePairEntryPolynomial := MvPolynomial (Fin 2 × Fin 2 × Fin 2) k

/-- The matrix of coordinates for one free generator (X l.6082–6089). -/
def freePairMatrix (i : Fin 2) : Matrix (Fin 2) (Fin 2) (FreePairEntryPolynomial k) :=
  Matrix.of fun a b => X (i, a, b)

/-- Determinant-one relations in the two lifts (X l.6124–6129). -/
def freePairDetRelations : Ideal (FreePairEntryPolynomial k) :=
  Ideal.span (Set.range fun i => (freePairMatrix k i).det - 1)

/-- The representation ring of the two actual free generators of bar 45
before taking conjugation invariants (X l.6082–6089). -/
abbrev FreePairRepresentationRing := FreePairEntryPolynomial k ⧸ freePairDetRelations k

private def universalPair (i : Fin 2) : SL(2, FreePairRepresentationRing k) :=
  ⟨(Ideal.Quotient.mk (freePairDetRelations k)).mapMatrix (freePairMatrix k i), by
    rw [← (Ideal.Quotient.mk (freePairDetRelations k)).map_det,
      ← map_one (Ideal.Quotient.mk (freePairDetRelations k))]
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
      (Ideal.subset_span ⟨i, rfl⟩)⟩

private theorem exists_freePairSpecialization {R : Type} [CommRing R] [Algebra k R]
    (g : Fin 2 → SL(2, R)) :
    ∃ φ : FreePairRepresentationRing k →ₐ[k] R,
      ∀ i, SpecialLinearGroup.map φ.toRingHom (universalPair k i) = g i := by
  let f : FreePairEntryPolynomial k →ₐ[k] R := aeval fun i => (g i.1).val i.2.1 i.2.2
  have hmatrix (i : Fin 2) : f.toRingHom.mapMatrix (freePairMatrix k i) = (g i).val := by
    ext j l
    exact aeval_X _ _
  have hker : freePairDetRelations k ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change f ((freePairMatrix k i).det - 1) = 0
    rw [map_sub, map_one]
    change f.toRingHom (freePairMatrix k i).det - 1 = 0
    rw [f.toRingHom.map_det, hmatrix, (g i).property, sub_self]
  let φ : FreePairRepresentationRing k →ₐ[k] R :=
    Ideal.Quotient.liftₐ (freePairDetRelations k) f (fun i hi => hker hi)
  refine ⟨φ, fun i => ?_⟩
  apply Matrix.SpecialLinearGroup.ext
  intro j l
  exact congrFun (congrFun (hmatrix i) j) l

/-- The universal representation of the free group on the self circles of
bar 45 (X l.6082–6085). -/
@[no_expose] def freePairUniversalRep : FreeGroup (Fin 2) →* SL(2, FreePairRepresentationRing k) :=
  FreeGroup.lift (universalPair k)

private def pairTraces {R : Type*} [CommRing R] (a b : SL(2, R)) : Fin 3 → R :=
  ![tr a, tr b, tr (a * b)]

private theorem exists_tracePolynomial (w : FreeGroup (Fin 2)) :
    ∃ P : MvPolynomial (Fin 3) ℤ,
      ∀ {R : Type} [CommRing R] (a b : SL(2, R)),
        aeval (pairTraces a b) P = tr (FreeGroup.lift ![a, b] w) := by
  let ρ : FreeGroup (Fin 2) →* SL(2, FreePairRepresentationRing ℤ) :=
    FreeGroup.lift (universalPair ℤ)
  let e := aeval (R := ℤ) (pairTraces (universalPair ℤ 0) (universalPair ℤ 1))
  have h := tr_mem_of_free_pair e.range ρ
    (show tr (ρ (FreeGroup.of 0)) ∈ e.range from ⟨X 0, by simp [ρ, e, pairTraces]⟩)
    (show tr (ρ (FreeGroup.of 1)) ∈ e.range from ⟨X 1, by simp [ρ, e, pairTraces]⟩)
    (show tr (ρ (FreeGroup.of 0) * ρ (FreeGroup.of 1)) ∈ e.range from
      ⟨X 2, by simp [ρ, e, pairTraces]⟩) w
  obtain ⟨P, hP⟩ := h
  refine ⟨P, ?_⟩
  intro R _ a b
  let g : Fin 2 → SL(2, R) := ![a, b]
  obtain ⟨φ, hu⟩ := exists_freePairSpecialization ℤ g
  have hρ : (SpecialLinearGroup.map φ.toRingHom).comp ρ = FreeGroup.lift g := by
    apply FreeGroup.ext_hom
    intro i
    simpa [ρ] using hu i
  have htr (c : SL(2, FreePairRepresentationRing ℤ)) :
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
    · change φ (tr (universalPair ℤ 0 * universalPair ℤ 1)) = tr (a * b)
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


/-- The algebra of signed word traces in the universal free pair
(X l.6082–6089, 6137–6140). -/
@[no_expose] def freePairTraceAlgebra : Subalgebra k (FreePairRepresentationRing k) :=
  Algebra.adjoin k (Set.range fun w : FreeGroup (Fin 2) =>
    tr (freePairUniversalRep k w))

private def freePairCoordinateHom :
    MvPolynomial (Fin 3) k →ₐ[k] FreePairRepresentationRing k :=
  aeval (pairTraces (universalPair k 0) (universalPair k 1))

private theorem freePairCoordinateHom_range :
    (freePairCoordinateHom k).range = freePairTraceAlgebra k := by
  apply le_antisymm
  · rw [freePairCoordinateHom, aeval_range, freePairTraceAlgebra]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    apply Algebra.subset_adjoin
    fin_cases i
    · exact ⟨FreeGroup.of 0, by simp [pairTraces, freePairUniversalRep]⟩
    · exact ⟨FreeGroup.of 1, by simp [pairTraces, freePairUniversalRep]⟩
    · exact ⟨FreeGroup.of 0 * FreeGroup.of 1, by simp [pairTraces, freePairUniversalRep]⟩
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨w, rfl⟩
    let ρ : FreeGroup (Fin 2) →* SL(2, FreePairRepresentationRing k) :=
      FreeGroup.lift (universalPair k)
    let e := freePairCoordinateHom k
    refine tr_mem_of_free_pair e.range ρ ?_ ?_ ?_ w
    · exact ⟨X 0, by simp [e, freePairCoordinateHom, pairTraces, ρ]⟩
    · exact ⟨X 1, by simp [e, freePairCoordinateHom, pairTraces, ρ]⟩
    · exact ⟨X 2, by simp [e, freePairCoordinateHom, pairTraces, ρ]⟩

section Field

variable {K : Type} [Field K] [CharZero K]

private theorem freePairCoordinateHom_injective : Function.Injective (freePairCoordinateHom K) := by
  let A := MvPolynomial (Fin 3) K
  let L := AlgebraicClosure (FractionRing A)
  let ι : A →ₐ[K] L := IsScalarTower.toAlgHom K A L
  have hι : Function.Injective ι := (algebraMap (FractionRing A) L).injective.comp
    (IsFractionRing.injective A (FractionRing A))
  let x := ι (X 0)
  have hx : x ^ 2 ≠ 4 := by
    intro h
    have hx' : (X (R := K) (0 : Fin 3)) ^ 2 = 4 := hι (by simpa only [map_pow, map_ofNat] using h)
    have hz := congrArg (MvPolynomial.eval (fun _ => (0 : K))) hx'
    rw [map_pow, eval_X, zero_pow (by decide : 2 ≠ 0), map_ofNat] at hz
    exact (by norm_num : (0 : K) ≠ 4) hz
  obtain ⟨q, hq, hq1, he⟩ := ExoticS4.Characters.DoubleTwist.exists_eigenvalue_of_trace hx
  have hqr : q ≠ q⁻¹ := by
    intro hh
    apply hq1
    calc q ^ 2 = q⁻¹ * q := by rw [pow_two, ← hh]
         _ = 1 := inv_mul_cancel₀ hq
  let d := diagonalMeridian q q⁻¹ (mul_inv_cancel₀ hq)
  let b := framedMatrix q⁻¹ q (ι (X 1)) (ι (X 2)) 1
  obtain ⟨hb, hdb⟩ := diagonalFreePair_traces q q⁻¹ (ι (X 1)) (ι (X 2))
    (mul_inv_cancel₀ hq) (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hqr.symm)) 1
  obtain ⟨φ, hφ⟩ := exists_freePairSpecialization K ![d, b]
  have htr (c : SL(2, FreePairRepresentationRing K)) :
      φ (tr c) = tr (SpecialLinearGroup.map φ.toRingHom c) :=
    AddMonoidHom.map_trace φ c.val
  have hd : tr d = x := by
    change (!![q, 0; 0, q⁻¹] : Matrix (Fin 2) (Fin 2) L).trace = x
    rw [Matrix.trace_fin_two]
    exact he
  have hcomp : φ.comp (freePairCoordinateHom K) = ι := by
    apply MvPolynomial.algHom_ext
    intro i
    change φ (freePairCoordinateHom K (X i)) = ι (X i)
    simp only [freePairCoordinateHom, aeval_X]
    fin_cases i
    · exact (htr _).trans ((congrArg tr (hφ 0)).trans hd)
    · exact (htr _).trans ((congrArg tr (hφ 1)).trans hb)
    · change φ (tr (universalPair K 0 * universalPair K 1)) = ι (X 2)
      rw [htr, map_mul, hφ, hφ]
      exact hdb
  intro f g h
  apply hι
  rw [← hcomp, AlgHom.comp_apply, AlgHom.comp_apply, h]

/-- The signed word-trace algebra of bar 45 is the polynomial algebra in the
three Fricke coordinates. The split diagonal pair verifies injectivity,
and the word trace identities give surjectivity over the original field
(X l.6082–6089, 6137–6140). -/
@[no_expose] def freePairTraceAlgebraEquiv :
    MvPolynomial (Fin 3) K ≃ₐ[K] freePairTraceAlgebra K := by
  let e := freePairCoordinateHom K
  let F := e.codRestrict (freePairTraceAlgebra K) fun f => by
    rw [← freePairCoordinateHom_range K]
    exact ⟨f, rfl⟩
  refine AlgEquiv.ofBijective F ⟨?_, ?_⟩
  · intro f g h
    exact freePairCoordinateHom_injective (congrArg Subtype.val h)
  · intro f
    have hf : f.val ∈ e.range := by
      change f.val ∈ (freePairCoordinateHom K).range
      rw [freePairCoordinateHom_range]
      exact f.property
    obtain ⟨g, hg⟩ := hf
    exact ⟨g, Subtype.ext hg⟩

/-- The free-pair coordinate isomorphism represents each word by its original
matrix trace, including the traces used as exterior denominators
(X l.6086–6089, 6137–6140). -/
theorem freePairTraceAlgebraEquiv_word (w : FreeGroup (Fin 2)) :
    (freePairTraceAlgebraEquiv ((freePairTracePolynomial w).map (algebraMap ℤ K))).val =
      tr (freePairUniversalRep K w) := by
  change freePairCoordinateHom K ((freePairTracePolynomial w).map (algebraMap ℤ K)) = _
  have h : (algebraMap K (FreePairRepresentationRing K)).comp (algebraMap ℤ K) =
      Int.castRingHom (FreePairRepresentationRing K) := Subsingleton.elim _ _
  rw [freePairCoordinateHom, aeval_def, eval₂_map, h]
  simpa [pairTraces, freePairUniversalRep, aeval_def] using
    aeval_freePairTracePolynomial_of_rep (freePairUniversalRep K) w

end Field

end ExoticS4.Handles.MatchedArcs
