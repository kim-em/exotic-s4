module

public import ExoticS4.Paper.DetectionPageSewing
public import ExoticS4.Paper.VacuumSweepCone
public import ExoticS4.Lib.Strict.BarRightUnit

/-! # Denominator cones and cap values at the splitting-surface interface

F 3151–3179 and X 1991–2028, 3161–3170, 3390–3395. Use the signed
coefficient on the page chosen by a based word. Place its chain in the
ordinary tuple, then apply the same localization functor used for both caps.
-/

@[expose] public noncomputable section

namespace ExoticS4

variable {k : Type} [Field k]

/-- Transport a signed degree-zero chain along a chain map (F 3151–3153). -/
def GComplex.ZeroCycle.map {A B : GComplex k} (z : A.ZeroCycle) (f : GComplex.Hom A B) :
    B.ZeroCycle :=
  ⟨⟨f.f z.val.val, f.map_closed z.val.property⟩, f.map_mem_deg z.property⟩

private theorem zeroCycle_class_cast {A B : GComplex k} (e : A = B) (z : A.ZeroCycle) :
    let t : B.ZeroCycle := e ▸ z
    HEq (B.cls t.val.val t.val.property) (A.cls z.val.val z.val.property) := by
  cases e
  rfl

namespace DetectionPageSewing

open DGCat

variable [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {loops : BasedPageLoops pin}
  {lifts : ∀ j, CapLift S.eval j} (C : DetectionPageSewing S loops lifts)

/-- Placing the tuple's own entry returns its original ordinary object (X 1991–2004). -/
theorem placedObject (a : S.Tuple) (i : Fin 3) :
    (C.place a i).obj ((S.pageMarking.face i).obj ((S.pageMarking.geometry i).link (a.2 i))) =
      C.tuple a := by
  simpa only [Function.update_eq_self] using C.place_obj a i (a.2 i)

/-- The signed old-end reading for this actual based path (F 2467–2480). -/
abbrev reading (a : S.Tuple) (w : loops.Words) :=
  (C.sweeps w.1).reading (C.words w.1 (KnotBar.pathClass w.2.val)) (a.2 w.1)
    (S.pageMarking.geometry w.1).vacuumColor

/-- The ordinary degree-zero page insertion on the marked tuple, including
the fixed exterior argument (F 3151–3153, X 1991–2004). -/
def ordinaryZeroCycle (a : S.Tuple) (w : loops.Words) :
    (C.ordinary.Hom (C.tuple a) (C.tuple a)).ZeroCycle :=
  (congrArg (fun b => C.ordinary.Hom b b) (C.placedObject a w.1)) ▸
    ((C.reading a w).zeroCycle.map ((C.place a w.1).map _ _))

/-- This chain reads the prescribed ordinary Laurent coefficient, with the
basing and placement of the actual page (F 3143–3144, X 1998–2004). -/
theorem ordinaryZeroCycle_class (a : S.Tuple) (w : loops.Words) :
    (C.ordinary.Hom _ _).cls (C.ordinaryZeroCycle a w).val.val
      (C.ordinaryZeroCycle a w).val.property = C.ordinaryCoeff a (w, 0) :=
  eq_of_heq ((zeroCycle_class_cast
    (congrArg (fun b => C.ordinary.Hom b b) (C.placedObject a w.1))
    ((C.reading a w).zeroCycle.map ((C.place a w.1).map _ _))).trans (C.ordinaryCoeff_eq a w 0).symm)

local notation "D" => S.initialSewing.localized

/-- The two signed page insertions, added in the ordinary tuple before
localization (F 3151–3153). -/
def jointOrdinaryCycle (a : S.Tuple) (w v : loops.Words) :
    (C.ordinary.Hom (C.tuple a) (C.tuple a)).ZeroCycle :=
  let x := C.ordinaryZeroCycle a w
  let y := C.ordinaryZeroCycle a v
  ⟨x.val + y.val, add_mem x.property y.property⟩

/-- The placed sum for two based words, mapped through the page localization
functor of the tuple (F 3151–3158). -/
def jointPageCycle (a : S.Tuple) (w v : loops.Words) :
    ((D).Hom (C.loc.obj (C.tuple a)) (C.loc.obj (C.tuple a))).ZeroCycle :=
  (C.jointOrdinaryCycle a w v).map (C.loc.map _ _)

/-- On an endomorphism complex the cohomological action of the sum is
postcomposition with the image of those very two signed chains (F 3155–3164). -/
theorem jointPageCycle_action (a : S.Tuple) (w v : loops.Words) :
    let b := C.loc.obj (C.tuple a)
    let u := C.jointPageCycle a w v
    ((D).postComp u.val.val u.val.property u.property b).mapH =
      C.coefficients a (algebraMap _ _
        (MvPolynomial.X (w, (0 : ℤ)) + MvPolynomial.X (v, 0) : MvPolynomial _ ℚ)) := by
  let b := C.loc.obj (C.tuple a)
  let u := C.jointPageCycle a w v
  have hclass : ((D).Hom b b).cls u.val.val u.val.property =
      (C.loc.map _ _).mapH (C.ordinaryCoeff a (w, 0)) +
      (C.loc.map _ _).mapH (C.ordinaryCoeff a (v, 0)) :=
    ((C.loc.map _ _).mapH.map_add _ _).trans (congrArg₂ (· + ·) (congrArg (C.loc.map _ _).mapH (C.ordinaryZeroCycle_class a w))
      (congrArg (C.loc.map _ _).mapH (C.ordinaryZeroCycle_class a v)))
  apply LinearMap.ext
  intro x
  have hpost : ((D).postComp u.val.val u.val.property u.property b).mapH x =
      ((D).comp b b b).mapH₂ (((D).Hom b b).cls u.val.val u.val.property) x := by
    obtain ⟨t, ht, rfl⟩ := GComplex.exists_cls x
    exact (((D).comp b b b).mapH₂_cls u.val.property ht).symm
  simpa only [hclass, map_add, LinearMap.add_apply, C.generator] using hpost

/-- At every generating tuple whose two-word expression passes the rational
pin test, the Yoneda cone evaluated at that tuple is acyclic. The only
fraction action used is the one on the splitting-page tuple (F 3151–3164,
X 3161–3170, 3390–3395). -/
theorem jointPageCone_acyclic (a : S.Tuple) (w v : loops.Words)
    (h : MvPolynomial.X (w, (0 : ℤ)) + MvPolynomial.X (v, 0) ∈
      SweepAlgebra.oneColorDenominators loops.atPin) :
    let b := C.loc.obj (C.tuple a)
    let u := C.jointPageCycle a w v
    ((RightModule.cone ((D).yonedaArrow u.val.val u.val.property u.property)).obj b).Acyclic :=
  GComplex.Hom.acyclic_cone _ ((Module.End.isUnit_iff _).mp ((C.jointPageCycle_action a w v) ▸
    (IsLocalization.map_units (Localization _) ⟨_, h⟩).map (C.coefficients a)))

/-- Evaluate the right cap's derived left Kan extension on a localized
argument using its covariant representable (F 3177–3184). -/
def posKanMap (b : (D).Obj) : GComplex.Hom
    (barTensor C.pos (C.loc.restrictLeft ((D).yoneda b))) (S.initialSewing.pos.obj b) :=
  (yonedaAug S.initialSewing.pos b).comp (C.loc.pushBarTensor C.posMap
    (L₂ := (D).yoneda b)
    { app _ := GComplex.Hom.id _
      natural _ _ _ _ := rfl })

/-- The left cap uses the contravariant representable on the same category
(F 3177–3184). -/
def negKanMap (b : (D).Obj) : GComplex.Hom
    (barTensor (C.loc.restrictRight ((D).coyoneda b)) C.neg) (S.initialSewing.neg.obj b) :=
  (coyonedaAug S.initialSewing.neg b).comp (C.loc.pushBarTensor
    (M₂ := (D).coyoneda b)
    { app _ := GComplex.Hom.id _
      natural _ _ _ _ := rfl } C.negMap)

omit [CharZero k] in
private theorem composite_qi {A B E : GComplex k} (f : GComplex.Hom A B) (g : GComplex.Hom B E)
    (hf : f.QuasiIso) (hg : g.QuasiIso) : (g.comp f).QuasiIso := by
  simpa only [GComplex.Hom.QuasiIso, show (g.comp f).mapH = g.mapH.comp f.mapH from
    LinearMap.ext (g.mapH_comp f), LinearMap.coe_comp] using
    (hg.comp hf : Function.Bijective (g.mapH ∘ f.mapH))

/-- The supplied base-change maps for the two caps compute their Kan
values on every localized argument (F 3155–3158, 3177–3184). -/
theorem capKan_quasiIso (b : (D).Obj) : (C.posKanMap b).QuasiIso ∧ (C.negKanMap b).QuasiIso :=
  ⟨composite_qi _ _ (C.pos_baseChange ((D).yoneda b)) (yonedaAug_quasiIso _ b),
   composite_qi _ _ (C.neg_baseChange ((D).coyoneda b)) (coyonedaAug_quasiIso _ b)⟩

end DetectionPageSewing

end ExoticS4
