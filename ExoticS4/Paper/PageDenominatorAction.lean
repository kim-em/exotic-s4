module

public import ExoticS4.Paper.PageVerdierFractions

/-! # Multiplication of rational page tests on the ordinary tuples

F 3151–3153, 3174–3177. Evaluation of the degree-zero cohomology class
respects the monoid structure even when different chain lifts are used.
-/

@[expose] public noncomputable section

namespace ExoticS4.DetectionPageSewing

open CategoryTheory TauCeti

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
  {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j}
  (C : DetectionPageSewing S loops lifts)

private theorem ordinaryAction_mul_right (a : S.Tuple) (f : MvPolynomial (loops.Words × ℤ) ℚ) :
    let b := C.tuple a
    let := DGCat.cohEndRing C.ordinary b
    let F := (C.targetFractions a a).ordinaryAction
    ∀ x y, F f (x * y) = (F f x) * y :=
  let b := C.tuple a
  let E := C.ordinary.Hom b b
  letI := DGCat.cohEndRing C.ordinary b
  let F := (C.targetFractions a a).ordinaryAction
  have hconst (r : ℚ) : F (MvPolynomial.C r) = algebraMap k _ (algebraMap ℚ k r) :=
    DFunLike.congr_fun (RingHom.ext_rat (F.comp MvPolynomial.C)
      ((algebraMap k (Module.End k E.H)).comp (algebraMap ℚ k))) r
  have hX (w : loops.Words × ℤ) (x : E.H) :
      F (MvPolynomial.X w) x = C.ordinaryCoeff a w * x :=
    (C.target_X a a w x).trans (DGCat.cohEnd_mul _ _ _ _).symm
  have hsmul (s : k) (x y : E.H) : (s • x) * y = s • (x * y) :=
    (C.ordinary.cohomologyCategory.compL b b b).map_smul₂ s x y
  MvPolynomial.induction_on f (motive := fun p => ∀ x y : E.H, F p (x * y) = F p x * y)
    (fun r x y => by simp only [hconst, Module.algebraMap_end_apply, hsmul])
    (fun p t hp ht x y => by simp only [map_add, LinearMap.add_apply, hp, ht, add_mul])
    (fun p w hp x y => by simp only [map_mul, mul_apply_eq_comp, hX, ← mul_assoc, hp])

private abbrev embedding :=
  (DGShiftClosure.ι (C := DGCat.InternalTranslate C.ordinary) k).mapDGHomotopyCategory ⋙
    (DGAdditiveClosure.embedding k).mapDGHomotopyCategory ⋙
      (DGTwistedObject.embedding k).mapDGHomotopyCategory

/-- The evaluated test arrows multiply as the rational polynomials do, even
though their neutral chain representatives were chosen independently. Thus a
finite product used in a roof is a single original test (F 3174–3177). -/
def denominatorAction (a : S.Tuple) (q : ℤ) :
    SweepAlgebra.oneColorDenominators loops.atPin →* End (C.hullTuple a q) where
  toFun := C.denominatorArrow a q
  map_one' := by
    let b := C.tuple a
    let z := C.denominatorCycle a 1
    let h := DGCat.InternalTranslate.homOfZeroCycle_congr z.val.property (C.ordinary.id_closed b)
      z.property (C.ordinary.id_deg b) (by simpa only [Submonoid.coe_one, map_one,
        one_apply_eq_self] using C.denominatorCycle_class a 1) q
    apply End.ext
    apply ObjectProperty.hom_ext
    exact (congrArg C.embedding.map (h.trans (DGCat.InternalTranslate.homOfZeroCycle_id b q))).trans
      (C.embedding.map_id _)
  map_mul' d e := by
    let b := C.tuple a
    let E := C.ordinary.Hom b b
    let := DGCat.cohEndRing C.ordinary b
    let x := C.denominatorCycle a e
    let y := C.denominatorCycle a d
    let z := C.denominatorCycle a (d * e)
    let F := (C.targetFractions a a).ordinaryAction
    have hxy : E.cls z.val.val z.val.property =
        (C.ordinary.comp b b b).mapH₂ (E.cls y.val.val y.val.property)
          (E.cls x.val.val x.val.property) := calc
      _ = F d.val (F e.val 1) := (C.denominatorCycle_class a (d * e)).trans
        (show F (d.val * e.val) 1 = F d.val (F e.val 1) by rw [map_mul, mul_apply_eq_comp])
      _ = F d.val 1 * F e.val 1 := by simpa using C.ordinaryAction_mul_right a d.val 1 (F e.val 1)
      _ = _ := by rw [DGCat.cohEnd_mul, C.denominatorCycle_class, C.denominatorCycle_class]; rfl
    have h := (DGCat.InternalTranslate.homOfZeroCycle_comp x.val.val y.val.val
      x.val.property y.val.property x.property y.property q).trans
      (DGCat.InternalTranslate.homOfZeroCycle_congr _ z.val.property _ z.property
        (((C.ordinary.comp b b b).mapH₂_cls y.val.property x.val.property).symm.trans hxy.symm) q)
    apply End.ext
    apply ObjectProperty.hom_ext
    exact (congrArg C.embedding.map h.symm).trans (C.embedding.map_comp _ _)

/-- Each target denominator in the roof calculation is the evaluation of
one permitted polynomial, with the original rational coefficients
(F 3148–3153, 3174–3177). -/
theorem targetDenominators_eq_range (a : S.Tuple) (q : ℤ) :
    C.targetDenominators a q = MonoidHom.mrange (C.denominatorAction a q) :=
  (Submonoid.closure_eq_of_le (fun _ hx => hx) (fun _ hx => Submonoid.subset_closure hx))

end ExoticS4.DetectionPageSewing
