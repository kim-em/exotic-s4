module

public import ExoticS4.Paper.PageDenominatorAction
public import ExoticS4.Lib.Strict.VerdierSourceDenominators

/-! # Source fractions in the same completed page quotient

F 3163–3177. An ordinary denominator on the target can be moved to the
source after taking a power that depends on the numerator. Repeating this
operation clears any finite product without a uniform nilpotence bound.
-/

@[expose] public noncomputable section

namespace ExoticS4.DetectionPageSewing

open CategoryTheory Category Preadditive Limits Strict.LowerWidth

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
  {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j}
  (C : DetectionPageSewing S loops lifts)

private theorem unshiftedEndComparison (a b : S.Tuple) (q r : ℤ) (h : C.PageEndComparison b r)
    (d : SweepAlgebra.oneColorDenominators loops.atPin) :
    NilpotentEndDifference (C.denominatorArrow a q d) (C.denominatorArrow b r d) :=
  let e := (shiftFunctorZero C.tupleHull ℤ).symm
  nilpotentEndDifference_of_targetIso _ _ _ (e.app _) (e.hom.naturality _) (h a q 0 d).1

private theorem denominators_iff (a : S.Tuple) (q : ℤ) (P : End (C.hullTuple a q) → Prop) :
    (∃ s : C.targetDenominators a q, P s.val) ↔
      ∃ d : SweepAlgebra.oneColorDenominators loops.atPin, P (C.denominatorArrow a q d) := by
  constructor
  · rintro ⟨⟨s, mem⟩, hs⟩
    rw [C.targetDenominators_eq_range] at mem
    obtain ⟨d, hd⟩ := mem
    exact ⟨d, (congrArg P hd).mpr hs⟩
  · rintro ⟨d, hd⟩
    exact ⟨⟨_, Submonoid.subset_closure (Set.mem_range_self d)⟩, hd⟩

private theorem finiteProducts_isIso (b : S.Tuple) (r : ℤ) (d : C.targetDenominators b r) :
    IsIso (C.pageQuotientFunctor.map d.val.asHom) :=
  let ⟨t, ht⟩ := (C.denominators_iff b r (· = d.val)).mp ⟨d, rfl⟩
  ht ▸ C.denominatorArrow_isIso b r t

/-- The same quotient computes ordinary source fractions. A single target
end comparison gives both variances between the actual internally translated
tuples. No fraction assumption in the chosen dg target is required for this
calculation (F 3155–3158, 3170–3177). -/
theorem pageQuotient_sourceFractions (a b : S.Tuple) (q r : ℤ) (h : C.PageEndComparison b r) :
    let Q := C.pageQuotientFunctor
    let A := C.hullTuple a q
    let B := C.hullTuple b r
    (∀ f : Q.obj A ⟶ Q.obj B, ∃ (s : C.targetDenominators a q) (y : A ⟶ B),
      Q.map s.val.asHom ≫ f = Q.map y) ∧
    (∀ x y : A ⟶ B, Q.map x = Q.map y ↔
      ∃ s : C.targetDenominators a q, s.val.asHom ≫ x = s.val.asHom ≫ y) :=
  let Q := C.pageQuotientFunctor
  let hc := C.pageQuotient_fractions (C.hullTuple a q) b r h
  let move := move_targetDenominators _ _ (C.unshiftedEndComparison a b q r h)
  ⟨fun f =>
    let ⟨d, x, hx⟩ := hc.1 f
    let ⟨s, y, hs⟩ := (move d).1 x
    haveI := C.finiteProducts_isIso b r d
    have hd : f ≫ Q.map d.val.asHom = Q.map x := hx
    ⟨s, y, show Q.map s.val.asHom ≫ f = Q.map y from
      (cancel_mono (Q.map d.val.asHom)).mp (by
        simpa only [assoc, hd, ← Q.map_comp] using congrArg Q.map hs)⟩,
   fun x y =>
     ⟨fun hxy =>
       let ⟨d, hd⟩ := (hc.2 x y).mp hxy
       let ⟨s, hs⟩ := (move d).2 (x - y) (by rw [sub_comp, hd, sub_self])
       ⟨s, sub_eq_zero.mp (by simpa only [comp_sub] using hs)⟩,
      fun ⟨s, hs⟩ =>
        haveI := C.finiteProducts_isIso a q s
        (cancel_epi (Q.map s.val.asHom)).mp (by
          simpa only [Q.map_comp] using congrArg Q.map hs)⟩⟩

/-- Between the translated tuples, every quotient map admits both a source
and a target fraction by a single permitted rational polynomial. Equality of
ordinary numerators is detected in either variance (F 3155–3158, 3170–3177). -/
theorem pageQuotient_polynomialFractions (a b : S.Tuple) (q r : ℤ) (h : C.PageEndComparison b r) :
    let Q := C.pageQuotientFunctor
    let A := C.hullTuple a q
    let B := C.hullTuple b r
    let Tests := SweepAlgebra.oneColorDenominators loops.atPin
    (∀ f : Q.obj A ⟶ Q.obj B,
      (∃ (d : Tests) (x : A ⟶ B), f ≫ Q.map (C.denominatorArrow b r d).asHom = Q.map x) ∧
      (∃ (d : Tests) (x : A ⟶ B), Q.map (C.denominatorArrow a q d).asHom ≫ f = Q.map x)) ∧
    (∀ x y : A ⟶ B,
      (Q.map x = Q.map y ↔ ∃ d : Tests, x ≫ (C.denominatorArrow b r d).asHom =
        y ≫ (C.denominatorArrow b r d).asHom) ∧
      (Q.map x = Q.map y ↔ ∃ d : Tests, (C.denominatorArrow a q d).asHom ≫ x =
        (C.denominatorArrow a q d).asHom ≫ y)) := by
  let ht := C.pageQuotient_fractions (C.hullTuple a q) b r h
  let hs := C.pageQuotient_sourceFractions a b q r h
  let Q := C.pageQuotientFunctor
  exact ⟨fun f =>
    ⟨(C.denominators_iff b r (fun d => ∃ x, f ≫ Q.map d.asHom = Q.map x)).mp (ht.1 f),
     (C.denominators_iff a q (fun d => ∃ x, Q.map d.asHom ≫ f = Q.map x)).mp (hs.1 f)⟩,
    fun x y => ⟨(ht.2 x y).trans (C.denominators_iff b r (fun d => x ≫ d.asHom = y ≫ d.asHom)),
      (hs.2 x y).trans (C.denominators_iff a q (fun d => d.asHom ≫ x = d.asHom ≫ y))⟩⟩

end ExoticS4.DetectionPageSewing
