import ExoticS4.Lib.Gluing.SweepAlgebra.MarkedCoefficients
import ExoticS4.Lib.Gluing.SweepAlgebra.LaurentSupport
import ExoticS4.Lib.Homological.DGCat.BarStringSupport
import ExoticS4.Paper.Characters.MatchedCoordinateRing
import ExoticS4.Paper.SewingWidth

/-!
# A Laurent point from the sweeps on a marked sewing tuple

At a common supporting prime the external coordinates in X l.2096–2138
are the residue classes of the actual page sweep coefficients. Each page
has its own group of sweep coefficients inside the endomorphism cohomology.
Maps from these groups into the string ring record their readings at the
common point. Relations can be checked on generators before specialization.
-/

namespace ExoticS4

namespace SweepTheory

variable {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation}
  {cut : Cut X} {T : ThomModel} {F : FaceTheory k o cut T} {G : SweepFaceGeometry F}
  (W : SweepTheory k F G) (p : G.geometry.AdaptedPresentation) (i : Fin G.geometry.numColors)

/-- The Laurent series of one word in the chosen symbol ring. Its finite lower bound
comes from the sweep on the actual lifted page presentation. -/
noncomputable def symbolSeries {V : Type} [CommRing V] (record : W.coefficientGroup p i →+ V)
    (g : G.Word) : LaurentSeries V :=
  HahnSeries.ofSuppBddBelow (fun n => record (W.coefficient p i g n)) (by
    obtain ⟨b, hb⟩ := W.laurent g p i
    refine ⟨b, fun n hn => le_of_not_gt fun h => ?_⟩
    apply hn
    change record (W.coefficient p i g n) = 0
    rw [show W.coefficient p i g n = 0 from Subtype.ext (hb n h), map_zero])

end SweepTheory

namespace Characters.MatchedCoordinateRing

open MatchedPoint

variable (B : BarGroups) (R : Type) [CommRing R]

/-- Evaluation of an external-word polynomial at the universal squared trace symbols. -/
noncomputable def externalPresentation :
    MvPolynomial (Σ i, ExternalWord B i) R →ₐ[R] ExternalAlgebra B R :=
  MvPolynomial.aeval (fun j => squareSymbol (universal B R) R j.1 j.2)

/-- The universal external squared traces generate the external coordinate algebra
over an arbitrary commutative base. -/
theorem externalPresentation_surjective : Function.Surjective (externalPresentation B R) := by
  intro x
  have hr : (externalPresentation B R).range = ⊤ := by
    rw [externalPresentation, MvPolynomial.aeval_range]
    apply Subalgebra.map_injective (f := (ExternalAlgebra B R).val) Subtype.val_injective
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← Set.range_comp]
    rfl
  exact (show x ∈ (externalPresentation B R).range by rw [hr]; trivial)

end Characters.MatchedCoordinateRing

namespace MarkedInitialSewing

open Characters.MatchedCoordinateRing Characters.MatchedPoint

variable {k : Type} [Field k] [CharZero k] {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {T : ThomModel}
  {F : FaceTheory k K.o K.cutY T} {pin : MatchedPin k K.bars}
  {Y : SweepFaceGeometry F} {P : InitialPageMarking K pin T}
  (S : MarkedInitialSewing Y P)

/-- The two caps and the intervening arrow positions of a length-`m` sewing string. -/
inductive StringFactor (m : ℕ)
  /-- Positive cap at the first object. -/
  | positive
  /-- Arrow from the next object to the preceding object in the two-sided bar. -/
  | arrow (j : Fin m)
  /-- Negative cap at the last object. -/
  | negative

/-- The cohomology-bearing complex of the indicated cap or Hom at the actual string. -/
def stringFactorComplex {m : ℕ} (a : Fin (m + 1) → S.localized.Obj) : StringFactor m → GComplex k
  | .positive => S.pos.obj (a 0)
  | .arrow j => S.localized.Hom (a j.succ) (a j.castSucc)
  | .negative => S.neg.obj (a (Fin.last m))

open scoped DirectSum

/-- A surviving exterior string term admits a single prime supporting all its factors.
For each factor it suffices to generate the term by inserting that factor's classes
with the other entries fixed. The resulting surjection is linear over that factor's
own symbol ring (F l.3001–3008, 3027–3034). -/
theorem exists_commonPrime_of_factor_surjections {m : ℕ}
    (objects : Fin (m + 1) → S.localized.Obj) (rings : StringFactor m → Type)
    [∀ j, CommRing (rings j)] [∀ j, Module (rings j) (S.stringFactorComplex objects j).H]
    {A V N : Type} [CommRing A] [CommRing V] [Algebra A V] [AddCommGroup N]
    [Module A N] [Module V N] [IsScalarTower A V N] [∀ j, Algebra (rings j) V]
    [∀ j, Module (rings j) N] [∀ j, IsScalarTower (rings j) V N]
    (I : StringFactor m → Type)
    (insertions : ∀ j, (⨁ _ : I j, (S.stringFactorComplex objects j).H) →ₗ[rings j] N)
    (generate : ∀ j, Function.Surjective (insertions j))
    (p : PrimeSpectrum A) (hp : p ∈ Module.support A N) :
    ∃ q ∈ Module.support V N, (q.comap (algebraMap A V)).asIdeal ≤ p.asIdeal ∧
      ∀ j, q.comap (algebraMap (rings j) V) ∈
        Module.support (rings j) (S.stringFactorComplex objects j).H := by
  obtain ⟨q, hq, hqp⟩ := (mem_support_iff_exists_support_comap_le (T := V) (M := N) p).mp hp
  refine ⟨q, hq, hqp, fun j => ?_⟩
  have hm := Module.support_subset_preimage_comap (R := rings j) (A := V) (M := N) hq
  have hd := Module.support_subset_of_surjective (insertions j) (generate j) hm
  obtain ⟨_, h⟩ := (mem_support_directSum_iff
    (fun _ : I j => (S.stringFactorComplex objects j).H) (q.comap (algebraMap (rings j) V))).mp hd
  exact h

/-- The ideal generated by the images of symbols that act locally nilpotently
on their own cap or Hom cohomology. It includes sums from multiple string factors. -/
def stringRelationIdeal {m : ℕ} (objects : Fin (m + 1) → S.localized.Obj)
    {V : Type} [CommRing V] (rings : StringFactor m → Type) [∀ j, CommRing (rings j)]
    [∀ j, Module (rings j) (S.stringFactorComplex objects j).H]
    (toString : ∀ j, rings j →+* V) : Ideal V :=
  Ideal.span {z | ∃ (j : StringFactor m) (r : rings j), z = toString j r ∧
    ∀ x : (S.stringFactorComplex objects j).H, ∃ d : ℕ, r ^ d • x = 0}

variable (a : S.localized.Obj) (W : ∀ i, SweepTheory k (P.face i) (P.geometry i))
  (color : ∀ i, Fin (P.geometry i).geometry.numColors)
  (pageToBar : ∀ i, (P.geometry i).Word →* K.bars.H i)
  (word : ∀ i (e : ExternalWord K.bars i), {g // pageToBar i g = e.eval})
  {R V : Type} [CommRing R] [CommRing V] (ground : R →+* V)
  (record : ∀ i, (W i).coefficientGroup ((S.presentation a).2 i) (color i) →+ V)

/-- Read an external-word polynomial in the symbol ring, using the three page
components of a single localized sewing object. -/
noncomputable def externalReading :
    MvPolynomial (Σ i, ExternalWord K.bars i) R →+* LaurentSeries V :=
  MvPolynomial.eval₂Hom (HahnSeries.C.comp ground) fun j =>
    (W j.1).symbolSeries ((S.presentation a).2 j.1) (color j.1) (record j.1) (word j.1 j.2).val

/-- At a common prime of a sewn bar string, coefficientwise local nilpotence
of the defining relations on the corresponding caps or Hom factors gives a
point of the matched external algebra. The point reads every external word
at the chosen object of the string in the same residue field. -/
theorem exists_externalPoint_of_string {m : ℕ} (objects : Fin (m + 1) → S.localized.Obj)
    (atObj : Fin (m + 1)) (rings : StringFactor m → Type) [∀ j, CommRing (rings j)]
    [∀ j, Module (rings j) (S.stringFactorComplex objects j).H]
    (toString : ∀ j, rings j →+* V) (q : PrimeSpectrum V)
    (common : ∀ j, q.comap (toString j) ∈
      Module.support (rings j) (S.stringFactorComplex objects j).H)
    (record : ∀ i, (W i).coefficientGroup ((S.presentation (objects atObj)).2 i) (color i) →+ V)
    (relations : Set (MvPolynomial (Σ i, ExternalWord K.bars i) R))
    (span : RingHom.ker (externalPresentation K.bars R).toRingHom ≤ Ideal.span relations)
    (factor : ∀ f ∈ relations, ∀ n : ℤ,
      (S.externalReading (objects atObj) W color pageToBar word ground record f).coeff n ∈
        S.stringRelationIdeal objects rings toString) :
    ∃ χ : ExternalAlgebra K.bars R →+* LaurentSeries q.asIdeal.ResidueField,
      (∀ r, χ (algebraMap R _ r) = HahnSeries.C (algebraMap V q.asIdeal.ResidueField (ground r))) ∧
      ∀ i e n, (χ (squareSymbol (universal K.bars R) R i e)).coeff n =
        algebraMap V q.asIdeal.ResidueField
          (record i ((W i).coefficient ((S.presentation (objects atObj)).2 i) (color i)
            (word i e).val n)) := by
  let present := externalPresentation K.bars R
  let read := S.externalReading (objects atObj) W color pageToBar word ground record
  have hrel : S.stringRelationIdeal objects rings toString ≤ q.asIdeal := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, r, rfl, hnil⟩
    change r ∈ (q.comap (toString j)).asIdeal
    exact mem_of_mem_support_of_locallyNilpotent hnil (common j)
  obtain ⟨χ, hχ⟩ := SweepAlgebra.exists_laurentPoint_of_prime_span present.toRingHom
    (externalPresentation_surjective K.bars R) read q relations span
    (fun f hf n => hrel (factor f hf n))
  refine ⟨χ, ?_, ?_⟩
  · intro r
    ext n
    have h := hχ (MvPolynomial.C r) n
    rw [show present.toRingHom (MvPolynomial.C r) = algebraMap R _ r from present.commutes r,
      show read (MvPolynomial.C r) = HahnSeries.C (ground r) from
        MvPolynomial.eval₂Hom_C _ _ _] at h
    by_cases hn : n = 0 <;> simpa [HahnSeries.C_apply, HahnSeries.coeff_single, hn] using h
  · intro i e n
    have h := hχ (MvPolynomial.X ⟨i, e⟩) n
    rw [show present.toRingHom (MvPolynomial.X ⟨i, e⟩) = _ from MvPolynomial.aeval_X _ _,
      show read (MvPolynomial.X ⟨i, e⟩) = _ from MvPolynomial.eval₂Hom_X' _ _ _] at h
    exact h

end MarkedInitialSewing

end ExoticS4
