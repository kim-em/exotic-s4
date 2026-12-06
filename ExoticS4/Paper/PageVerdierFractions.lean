module

public import ExoticS4.Lib.Strict.VerdierEndComparison
public import ExoticS4.Paper.PageDenominatorArrow

/-! # Ordinary fractions on the geometric tuples in the completed page quotient

F 3151–3177, X 1998–2024. Kill the ordinary cones for all joint one-color
tests together. A comparison of the two end actions on shifted ordinary Homs
then suffices to clear roofs and detect equality in the completed quotient.
-/

@[expose] public noncomputable section

namespace ExoticS4.DetectionPageSewing

open CategoryTheory Pretriangulated Strict.LowerWidth

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
  {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j} (C : DetectionPageSewing S loops lifts)

local notation "Tests" => SweepAlgebra.oneColorDenominators loops.atPin

/-- The cones of all prescribed one-color polynomials on the geometric tuples,
including their internal translates (F 302–310, 3151–3153, X 1998–2024). -/
def denominatorCones : ObjectProperty C.tupleHull := fun Z =>
  ∃ (a : S.Tuple) (q : ℤ) (d : Tests) (i : C.hullTuple a q ⟶ Z)
    (p : Z ⟶ (C.hullTuple a q)⟦1⟧),
    Triangle.mk (C.denominatorArrow a q d).asHom i p ∈ distTriang C.tupleHull

/-- Map the ordinary finite hull to the idempotent-completed page quotient
for the entire joint denominator set (F 3151–3153). -/
abbrev pageQuotientFunctor := toCompletedQuotient C.denominatorCones

private theorem denominator_trW (a : S.Tuple) (q : ℤ) (d : Tests) :
    (thick C.denominatorCones).trW (C.denominatorArrow a q d).asHom :=
  let ⟨Z, i, p, h⟩ := distinguished_cocone_triangle (C.denominatorArrow a q d).asHom
  ObjectProperty.trW.mk _ h (le_thick C.denominatorCones (i := Z) ⟨a, q, d, i, p, h⟩)

/-- Every geometric test is invertible in this one completed quotient
(F 3151–3153), independently of a comparison with a chosen dg model. -/
theorem denominatorArrow_isIso (a : S.Tuple) (q : ℤ) (d : Tests) :
    IsIso (C.pageQuotientFunctor.map (C.denominatorArrow a q d).asHom) :=
  let P := thick C.denominatorCones
  haveI := Localization.inverts P.trW.Q P.trW _ (C.denominator_trW a q d)
  (Idempotents.toKaroubi _).map_isIso (P.trW.Q.map (C.denominatorArrow a q d).asHom)

/-- Ordinary target denominators are finite products of the evaluated
rational tests at this translated tuple (F 3174–3177). -/
def targetDenominators (b : S.Tuple) (r : ℤ) : Submonoid (End (C.hullTuple b r)) :=
  Submonoid.closure (Set.range (C.denominatorArrow b r))

private theorem targetDenominators_trW (b : S.Tuple) (r : ℤ) (d : C.targetDenominators b r) :
    (thick C.denominatorCones).trW d.val.asHom :=
  Submonoid.closure_induction (s := Set.range (C.denominatorArrow b r))
    (motive := fun x _ => (thick C.denominatorCones).trW x.asHom)
    (fun _ ⟨t, h⟩ => h ▸ C.denominator_trW b r t)
    ((thick C.denominatorCones).trW.id_mem _)
    (fun _ _ _ _ hx hy => (thick C.denominatorCones).trW.comp_mem _ _ hy hx) d.property

/-- The elementwise end comparison on the two adjacent ordinary Hom groups
of the cone sequence. The bound can vary with the map, shifts, and polynomial
(F 3161–3169). -/
def PageEndComparison (b : S.Tuple) (r : ℤ) : Prop :=
  ∀ (a : S.Tuple) (q j : ℤ) (d : Tests),
    let u := C.denominatorArrow a q d
    let t := (shiftFunctor C.tupleHull j).mapEnd _ (C.denominatorArrow b r d)
    NilpotentEndDifference u t ∧ NilpotentEndDifference (End.of (u.asHom⟦1⟧')) t

private theorem denominatorCones_torsion {b : S.Tuple} {r : ℤ} (h : C.PageEndComparison b r) :
    C.denominatorCones ≤ shiftedTargetTorsion (C.targetDenominators b r) :=
  fun _ ⟨a, q, d, i, p, hT⟩ => shiftedTargetTorsion_of_endDifference _
    ⟨_, Submonoid.subset_closure (Set.mem_range_self d)⟩ (C.denominatorArrow a q d)
    i p hT (fun j => h a q j d)

/-- A morphism to an original target in the completed joint quotient clears
by a finite product of ordinary target tests. Equality of ordinary arrows is
exactly denominator torsion. The source may be any finite twisted complex,
and only the end comparison on the original translated tuples is required
(F 3155–3177). -/
theorem pageQuotient_fractions (A : C.tupleHull) (b : S.Tuple) (r : ℤ)
    (h : C.PageEndComparison b r) :
    let Q := C.pageQuotientFunctor
    let B := C.hullTuple b r
    (∀ f : Q.obj A ⟶ Q.obj B, ∃ (d : C.targetDenominators b r) (x : A ⟶ B),
      f ≫ Q.map d.val.asHom = Q.map x) ∧
    (∀ x y : A ⟶ B, Q.map x = Q.map y ↔
      ∃ d : C.targetDenominators b r, x ≫ d.val.asHom = y ≫ d.val.asHom) :=
  ⟨completedQuotient_clear _ _ (C.denominatorCones_torsion h),
    completedQuotient_map_eq_iff _ _ (C.denominatorCones_torsion h) (C.targetDenominators_trW b r)⟩

end ExoticS4.DetectionPageSewing
