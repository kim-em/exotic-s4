module

public import ExoticS4.Paper.DetectionComparison
public import ExoticS4.Paper.BasedPageLoops

/-!
# The marked refinement of the exterior cut by the three pages

The initial bar and its two localized cap modules are those of the sewing's
width-zero inclusion. The denominators use Laurent coefficients of actual page
loops inserted into a specified tuple (X l.1991–2038, 8160–8173).
-/

@[expose] public noncomputable section

namespace ExoticS4

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k}
  {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}
  {S : VacuumSewing G K pin}

omit [CharZero k] in
/-- The exterior face never meets this positive cap. Thus the actual pulled-back tube
is empty and its integral homotopy is constant (X l.8164–8169). -/
theorem CapLift.exterior_empty {L : LasagnaTheory k}
    {E : ClosedEvaluation k L K.X K.o K.cutY} {j : ℕ} (D : CapLift E j) :
    (CutTangle.ofFilling D.transverse D.lift).lift.tube = ∅ ∧
      ∀ t x, (CutTangle.ofFilling D.transverse D.lift).lift.path (t, x) = E.thom.zero := by
  have outside (x : K.cutY.Face) : x.val ∉ (K.cap 0).closedDisk := by
    rintro ⟨p, _, hp⟩
    have hz : K.cutY.f x.val = 0 := x.property
    exact (K.cap_pos 0 p).ne' ((congrArg K.cutY.f hp).trans hz)
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_, fun t x => ?_⟩
  · exact outside x (D.tube_cap (D.transverse.includeExterior x) hx)
  · exact D.path_cap t (D.transverse.includeExterior x) (outside x)

/-- The tuple before localization and after placing the adapted presentations. -/
abbrev VacuumSewing.Tuple (S : VacuumSewing G K pin) :=
  S.sweepGeometry.geometry.AdaptedPresentation ×
    (∀ i, (S.pageMarking.geometry i).geometry.AdaptedPresentation)

/-- Ordinary module fractions for a specified linear comparison. Clearing one
denominator gives surjectivity, and the kernel consists of denominator torsion
(F l.3148–3158). These conditions make sense on each end of a geometric Hom. -/
structure PageFractionMap {R : Type} [CommRing R] (D : Submonoid R) {V W : Type}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) where
  /-- The ordinary action at the chosen end of the Hom. -/
  ordinaryAction : R →+* Module.End k V
  /-- Its action after inverting the prescribed denominators. -/
  fractionAction : Localization D →+* Module.End k W
  commute : ∀ r v, fractionAction (algebraMap R _ r) (f v) = f (ordinaryAction r v)
  clearDenominator : ∀ w, ∃ (d : D) (v : V), fractionAction (algebraMap R _ d.val) w = f v
  torsion : ∀ v, f v = 0 ↔ ∃ d : D, ordinaryAction d.val v = 0

/-- Refinement, signed page coefficients, and the localization of both caps on the
fixed initial sewing (F l.3118–3158, X l.1991–2028, 8164–8169). -/
structure DetectionPageSewing (S : VacuumSewing G K pin) (loops : BasedPageLoops pin)
    (lifts : ∀ j, CapLift S.eval j) where
  transverse : ∀ i j, (K.polygonPairs G.lasagna j).TransverseAt (S.pageMarking.cut i)
  /-- The restriction has empty normal tube and the constant integral trivialization;
  the defining germ of an empty surface may have arbitrary extension away from it. -/
  page_tube : ∀ i j, (CutTangle.ofFilling (transverse i j) (lifts j).lift).lift.tube = ∅
  page_path : ∀ i j t x,
    (CutTangle.ofFilling (transverse i j) (lifts j).lift).lift.path (t, x) = S.eval.thom.zero
  cap_vac : ∀ i j, (S.pageMarking.face i).obj
    (CutTangle.ofFilling (transverse i j) (lifts j).lift) = (S.pageMarking.face i).vacObj
  /-- The signed sweep theory at each of these three page faces. -/
  sweeps : ∀ i, SweepTheory k (S.pageMarking.face i) (S.pageMarking.geometry i)
  /-- Read the based page group in the loop indexing of those sweeps. -/
  words : ∀ i, KnotBar.PathGroup _ (loops.base i) ≃* (S.pageMarking.geometry i).Word
  /-- The basing paths to the oriented cuff loops inside the pages. -/
  cuffTail : ∀ i e, Path (loops.base i) ((pin.marking i).embeddedPants.cuff e 1)
  cuff_word : ∀ i e, IsConj ((S.pageMarking.geometry i).cutWord (S.pageMarking.cuffIndex i e))
    (words i (KnotBar.pathClass (((cuffTail i e).trans
      (Circle.expLoop.map ((pin.marking i).embeddedPants.cuff e).continuous)).trans
      (cuffTail i e).symm)))
  /-- The ordinary tuple and its actual image in the chosen localized category. -/
  ordinary : DGCat k
  /-- The ordinary object of each exterior and three-page tuple. -/
  tuple : S.Tuple → ordinary.Obj
  generate : ordinary.Generates (Set.range tuple)
  /-- Localization from ordinary tuples to the actual width-reduction category. -/
  loc : DGCat.DGFunctor ordinary S.initialSewing.localized
  loc_obj : ∀ a, S.initialSewing.presentation (loc.obj (tuple a)) = a
  /-- Insert a varying link at one page, keeping the other tuple entries fixed. -/
  place : ∀ (_ : S.Tuple) i, DGCat.DGFunctor (S.pageMarking.face i).C ordinary
  place_obj : ∀ a i p, (place a i).obj
    ((S.pageMarking.face i).obj ((S.pageMarking.geometry i).link p)) =
      tuple (a.1, Function.update a.2 i p)
  /-- The indicated Laurent coefficient at an actual tuple of adapted presentations. -/
  ordinaryCoeff : ∀ a (_ : loops.Words × ℤ), (ordinary.Hom (tuple a) (tuple a)).H
  ordinaryCoeff_eq : ∀ a (w : loops.Words) (n : ℤ), let i := w.1
    HEq (ordinaryCoeff a (w, n)) (((place a i).map _ _).mapH
      (((sweeps i).reading (words i (KnotBar.pathClass w.2.val)) (a.2 i)
        (S.pageMarking.geometry i).vacuumColor).coeff n))
  /-- F:5.3 uses ordinary fractions for either action. Before localization the actions
  of a coefficient at the two ends can differ by a locally nilpotent operator. -/
  targetFractions : ∀ a b, PageFractionMap (SweepAlgebra.oneColorDenominators loops.atPin)
    ((loc.map (tuple a) (tuple b)).mapH)
  /-- The fractions of the same Hom for the source action. -/
  sourceFractions : ∀ a b, PageFractionMap (SweepAlgebra.oneColorDenominators loops.atPin)
    ((loc.map (tuple a) (tuple b)).mapH)
  target_X : ∀ a b w x, (targetFractions a b).ordinaryAction (MvPolynomial.X w) x =
    (ordinary.comp _ _ _).mapH₂ (ordinaryCoeff b w) x
  source_X : ∀ a b w x, (sourceFractions a b).ordinaryAction (MvPolynomial.X w) x =
    (ordinary.comp _ _ _).mapH₂ x (ordinaryCoeff a w)
  target_frac : ∀ a b d x, (targetFractions a b).fractionAction d x =
    (S.initialSewing.localized.comp _ _ _).mapH₂ ((targetFractions b b).fractionAction d
      ((S.initialSewing.localized.Hom _ _).cls (S.initialSewing.localized.id _)
        (S.initialSewing.localized.id_closed _))) x
  source_frac : ∀ a b d x, (sourceFractions a b).fractionAction d x =
    (S.initialSewing.localized.comp _ _ _).mapH₂ x ((targetFractions a a).fractionAction d
      ((S.initialSewing.localized.Hom _ _).cls (S.initialSewing.localized.id _)
        (S.initialSewing.localized.id_closed _)))
  /-- Left and right cap localizations on the same tuple category. -/
  pos : ordinary.RightModule
  /-- The ordinary cap on the left of the tuple category. -/
  neg : ordinary.LeftModule
  /-- The right cap map along tuple localization. -/
  posMap : pos.Hom (loc.restrictRight S.initialSewing.pos)
  /-- The left cap map along the same functor. -/
  negMap : neg.Hom (loc.restrictLeft S.initialSewing.neg)
  pos_baseChange : ∀ T : S.initialSewing.localized.LeftModule, (loc.pushBarTensor posMap (L₂ := T)
    { app a := GComplex.Hom.id ((loc.restrictLeft T).obj a)
      natural _ _ _ _ := rfl }).QuasiIso
  neg_baseChange : ∀ T : S.initialSewing.localized.RightModule, (loc.pushBarTensor (M₂ := T)
    { app a := GComplex.Hom.id ((loc.restrictRight T).obj a)
      natural _ _ _ _ := rfl } negMap).QuasiIso
  /-- Refine the original exterior cut by inserting the three Heegaard pages. -/
  refineCut : GComplex.Hom S.eval.V (DGCat.barTensor pos neg)
  /-- Read the positive exterior cap in the ordinary empty tuple. -/
  capPos : GComplex.Hom (S.eval.capPos.obj S.eval.face.vacObj)
    (pos.obj (tuple (S.initialSewing.presentation S.initialSewing.empty)))
  /-- Read the negative exterior cap in that same empty tuple. -/
  capNeg : GComplex.Hom (S.eval.capNeg.obj S.eval.face.vacObj)
    (neg.obj (tuple (S.initialSewing.presentation S.initialSewing.empty)))
  refineMarked : ∀ j, refineCut.mapH (S.eval.caps.pair (K.polygonPairs G.lasagna j)
    (lifts j).transverse (lifts j).lift) =
    (DGCat.barPair pos neg _).mapH₂
      (capPos.mapH ((S.eval.capPos.obj S.eval.face.vacObj).cls
        (S.eval.torusPos (K.cap 0) (K.cap_pos 0) j) (S.eval.torusPos_closed _ _ _)))
      (capNeg.mapH ((S.eval.capNeg.obj S.eval.face.vacObj).cls
        S.eval.emptyNeg S.eval.emptyNeg_closed))
  /-- The marked endpoint chain maps define the width-zero pairing on every local
  coefficient (X l.8164–8170). -/
  initialPos_eq : ∀ x, HEq (S.initialPos.f x) ((posMap.app _).f (capPos.f x))
  initialNeg_eq : ∀ x, HEq (S.initialNeg.f x) ((negMap.app _).f (capNeg.f x))
  toIni_eq : S.toIni.mapH = ((loc.pushBarTensor posMap negMap).comp refineCut).mapH

namespace DetectionPageSewing

variable {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j}
  (C : DetectionPageSewing S loops lifts)

/-- Use target fractions of the endomorphism complex on the actual tuple
for the joint page action (F 3155–3163, X 1998–2024). -/
abbrev coefficients (a : S.Tuple) := (C.targetFractions a a).fractionAction

/-- The page action on a variable is forced by the ordinary target insertion,
the fraction comparison, and preservation of the vacuum identity by the
localization functor (F 3151–3164). -/
theorem generator (a : S.Tuple) (w : loops.Words × ℤ) (x) :
    C.coefficients a (algebraMap _ _ (MvPolynomial.X w : MvPolynomial _ ℚ)) x =
      (S.initialSewing.localized.comp _ _ _).mapH₂ ((C.loc.map _ _).mapH (C.ordinaryCoeff a w)) x := by
  let b := C.tuple a
  let := DGCat.cohEndRing C.ordinary b
  let := DGCat.cohEndRing S.initialSewing.localized (C.loc.obj b)
  have h₁ : (C.loc.map b b).mapH 1 = 1 := (DGCat.cohEndMap C.loc b).map_one
  have hX : (C.targetFractions a a).ordinaryAction (MvPolynomial.X w) 1 = C.ordinaryCoeff a w :=
    (C.target_X a a w 1).trans ((DGCat.cohEnd_mul _ _ _ _).symm.trans (mul_one _))
  have h := (C.targetFractions a a).commute (MvPolynomial.X w) 1
  rw [h₁, hX] at h
  exact (C.target_frac a a _ x).trans (congrArg (fun y =>
    (S.initialSewing.localized.comp _ _ _).mapH₂ y x) h)

/-- Every admitted rational denominator acts invertibly at the page tuple,
including the geometric empty tuple (F 3151–3158, X 2023–2028). -/
theorem pinned (a : S.Tuple) (d : SweepAlgebra.oneColorDenominators loops.atPin) :
    IsUnit (C.coefficients a (algebraMap _ _ d.val)) :=
  (IsLocalization.map_units (Localization _) d).map (C.coefficients a)

end DetectionPageSewing

/-- The actual localized page bar carries the supported filling to the inclusion of its
marked width-zero cap class (X l.8164–8169). -/
theorem DetectionPageSewing.marked_pair {loops : BasedPageLoops pin}
    {lifts : ∀ j, CapLift S.eval j} (C : DetectionPageSewing S loops lifts) (j : ℕ) :
    ((C.loc.pushBarTensor C.posMap C.negMap).comp C.refineCut).mapH
      (S.eval.caps.pair _ (lifts j).transverse (lifts j).lift) =
        S.zeroIncl.mapH (S.torusZero j) := by
  rw [← C.toIni_eq, (lifts j).pair_eq]
  exact (S.torus_width_zero j).symm

end ExoticS4
