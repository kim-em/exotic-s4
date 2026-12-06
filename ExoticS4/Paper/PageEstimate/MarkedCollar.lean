module

public import ExoticS4.Lib.Gluing.CollaredCut
public import ExoticS4.Lib.Strict.MonoidalTensor
public import ExoticS4.Paper.PageEstimate.MarkedHom

/-! # The reflected three-annulus page Hom -/

@[expose] public noncomputable section

namespace ExoticS4.PageCalculation

open Set Strict
open scoped TensorProduct Topology

variable {k : Type} [Field k] {R B C : DGCat k}

/-- A functor of reflected models maps the vacuum Homs as modules over the same source
(X l.6813–6821, l.6833–6839). -/
def vacuumHomComparison (vacuum : R.DGFunctor B) (F : B.DGFunctor C) (x : B.Obj) :
    (vacuumHom vacuum x).Hom (vacuumHom (vacuum.comp F) (F.obj x)) where
  app a := F.map x (vacuum.obj a)
  natural a b f z := F.map_comp x (vacuum.obj a) (vacuum.obj b) z ((vacuum.map a b).f f)

/-- The reflected Hom comparison is a quasi-isomorphism after every right test,
including tests with arbitrary source actions (X l.6817–6821 and l.6837–6839). -/
theorem vacuumHomComparison_test (vacuum : R.DGFunctor B) (F : B.DGFunctor C)
    (hF : F.IsQuasiFullyFaithful) (x : B.Obj) (T : R.RightModule) :
    (DGCat.barMap T (vacuumHomComparison vacuum F x)).QuasiIso :=
  DGCat.barMap_quasiIso T _ (fun a => hF x (vacuum.obj a))

/-- Transport the comparison to the designated vacuum and joined link in the same model. -/
def vacuumHomComparisonAlong (vacuum : R.DGFunctor B) (F : B.DGFunctor C)
    (x : B.Obj) (v : R.DGFunctor C) (y : C.Obj)
    (hv : vacuum.comp F = v) (hy : F.obj x = y) :
    (vacuumHom vacuum x).Hom (vacuumHom v y) :=
  match hv, hy with
  | rfl, rfl => vacuumHomComparison vacuum F x

private theorem vacuumHomComparison_cast_test (vacuum : R.DGFunctor B) (F : B.DGFunctor C)
    (hF : F.IsQuasiFullyFaithful) (x : B.Obj) (v : R.DGFunctor C) (y : C.Obj)
    (hv : vacuum.comp F = v) (hy : F.obj x = y) (T : R.RightModule) :
    (DGCat.barMap T (vacuumHomComparisonAlong vacuum F x v y hv hy)).QuasiIso :=
  match hv, hy with
  | rfl, rfl => vacuumHomComparison_test vacuum F hF x T

variable {Exterior : Type} [TopologicalSpace Exterior] {T : ThomModel}

/-- The three product strips joining the two pieces of the actual exterior
(X l.6773–6783, l.6803–6812). The bank at 0 is read on the right of the band,
and the bank at 1 is read on the left, in the reflected model. -/
structure PageAnnuli (Exterior : Type) [TopologicalSpace Exterior] where
  /-- The two displaced banks in the exterior. -/
  bank : Fin 2 → Set Exterior
  bank_disjoint : Disjoint (bank 0) (bank 1)
  /-- Product charts for the joining bands at p, y and z in order. -/
  strip : Fin 3 → C((Circle × unitInterval) × unitInterval, Exterior)
  strip_embedding : ∀ j, Topology.IsEmbedding (strip j)
  strip_disjoint : Pairwise fun j j' => Disjoint (range (strip j)) (range (strip j'))
  attach_first : ∀ j, bank 0 ∩ range (strip j) =
    range (fun x : Circle × unitInterval => strip j (x, 0))
  attach_last : ∀ j, bank 1 ∩ range (strip j) =
    range (fun x : Circle × unitInterval => strip j (x, 1))
  cover : ∀ x : Exterior, x ∈ bank 0 ∨ x ∈ bank 1 ∨ ∃ j, x ∈ range (strip j)

/-- The inclusion of one displaced bank, used to restrict a full Thom lift. -/
def PageAnnuli.bankInclusion (A : PageAnnuli Exterior) (b : Fin 2) : C(A.bank b, Exterior) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

/-- A link in the two banks can be nonempty, with the fixed empty-to-empty
configuration in each joining annulus and its full trivial lift there (X l.6803–6812). -/
def PageAnnuli.HasEmptyStrips (A : PageAnnuli Exterior) (s : SurfaceData Exterior)
    (lift : FramedLift T s) : Prop :=
  ∀ j, ∃ empty : (s.pullback (A.strip j)).carrier = ∅,
    lift.pullback (A.strip j) = FramedLift.empty T empty

/-- The tensor of the three empty-configuration annular band categories (X l.6801–6803). -/
def pageBands (band : Fin 3 → StrictMonoidalDGCat k) : DGBicat k :=
  (((band 0).tensor (band 1)).tensor (band 2)).toDGBicat

/-- The reflected reading of (11.1), with (11.3)'s source localization.
The remaining geometric inputs are the annulus actions, their opposite readings,
and the localized sewing functor. The coend and both bank inputs to it are specified. -/
structure MarkedPageCollar (pt : R.Obj) (exteriorVacuum : R.DGFunctor C)
    (read : (s : SurfaceData Exterior) → FramedLift T s → C.Obj) where
  /-- The actual annular cut of the marked exterior. -/
  annuli : PageAnnuli Exterior
  /-- The empty-configuration categories of its three bands. -/
  band : Fin 3 → StrictMonoidalDGCat k
  /-- The reflected right action at the first bank. -/
  right : (pageBands band).RightFamily
  /-- The reflected left action at the other bank. -/
  left : (pageBands band).LeftFamily
  /-- The first-bank object of the actual restricted framed link and lift. -/
  readFirst : (s : SurfaceData (annuli.bank 0)) → FramedLift T s →
    (right.Cat PUnit.unit).Obj
  /-- The second-bank object of the actual restricted framed link and lift. -/
  readLast : (s : SurfaceData (annuli.bank 1)) → FramedLift T s →
    (left.Cat PUnit.unit).Obj
  /-- A model of the reflected annular sewing with ordinary source fractions. -/
  Local : DGCat k
  /-- The ordinary localization out of the reflected two-sided coend category. -/
  localize : ((pageBands band).relTensor right left).DGFunctor Local
  /-- The localized vacuum in the relative model. -/
  vacuum : R.DGFunctor Local
  vacuum_pt : vacuum.obj pt = localize.obj
    ⟨PUnit.unit, readFirst (.empty _) (FramedLift.empty T rfl),
      readLast (.empty _) (FramedLift.empty T rfl)⟩
  /-- The comparison from the reflected coend to the exterior, with its fractions. -/
  sew : Local.DGFunctor C
  sew_ff : sew.IsQuasiFullyFaithful
  sew_vacuum : vacuum.comp sew = exteriorVacuum
  sew_link : ∀ s (lift : FramedLift T s), annuli.HasEmptyStrips s lift →
    sew.obj (localize.obj ⟨PUnit.unit,
      readFirst (s.pullback (annuli.bankInclusion 0)) (lift.pullback (annuli.bankInclusion 0)),
      readLast (s.pullback (annuli.bankInclusion 1)) (lift.pullback (annuli.bankInclusion 1))⟩)
      = read s lift

namespace MarkedPageCollar

variable {pt : R.Obj} {vacuum : R.DGFunctor C}
  {read : (s : SurfaceData Exterior) → FramedLift T s → C.Obj}
  (H : MarkedPageCollar pt vacuum read)

/-- The coend object has the two actual bank restrictions as its entries. -/
def bankPair (s : SurfaceData Exterior) (lift : FramedLift T s) :
    ((pageBands H.band).relTensor H.right H.left).Obj :=
  ⟨PUnit.unit,
    H.readFirst (s.pullback (H.annuli.bankInclusion 0)) (lift.pullback (H.annuli.bankInclusion 0)),
    H.readLast (s.pullback (H.annuli.bankInclusion 1)) (lift.pullback (H.annuli.bankInclusion 1))⟩

/-- The localized parallel test in (11.1), using the opposite bank actions at the vacuum. -/
abbrev parallelTest (s : SurfaceData Exterior) (lift : FramedLift T s) : R.LeftModule :=
  vacuumHom H.vacuum (H.localize.obj (H.bankPair s lift))

/-- Compare the collar coend with the full parallel Hom, with the same vacuum action.
Both bank objects are computed by restricting the actual lifted parallel presentation. -/
def compareParallel (s : SurfaceData Exterior) (lift : FramedLift T s)
    (empty : H.annuli.HasEmptyStrips s lift) :
    (H.parallelTest s lift).Hom (vacuumHom vacuum (read s lift)) :=
  vacuumHomComparisonAlong H.vacuum H.sew (H.localize.obj (H.bankPair s lift))
    vacuum (read s lift) H.sew_vacuum (H.sew_link s lift empty)

/-- The comparison of (11.1) with the reflected parallel Hom is a quasi-isomorphism
for arbitrary right tests (X l.6813–6821, l.6833–6839). -/
theorem compareParallel_test (s : SurfaceData Exterior) (lift : FramedLift T s)
    (empty : H.annuli.HasEmptyStrips s lift) (N : R.RightModule) :
    (DGCat.barMap N (H.compareParallel s lift empty)).QuasiIso :=
  vacuumHomComparison_cast_test H.vacuum H.sew H.sew_ff _ _ _
    H.sew_vacuum (H.sew_link s lift empty) N

end MarkedPageCollar

private theorem testedSplit {L M : R.LeftModule} (i : L.Hom M) (p : M.Hom L)
    (split : ∀ a x, (p.app a).f ((i.app a).f x) = x) (T : R.RightModule) :
    (DGCat.barMap T p).comp (DGCat.barMap T i) = GComplex.Hom.id (DGCat.barTensor T L) := by
  refine GComplex.Hom.ext (LinearMap.ext fun x => ?_)
  exact (DGCat.barMapV_comp false false T (fun a => (p.app a).f) (fun a => (i.app a).f) x).trans
    ((DGCat.barMapV_congr false T (fun a z => split a z) x).trans (DGCat.barMapV_id T x))

/-- A simple summand of a marked parallel power gives a chain retract after each
right test, retaining the ordinary vacuum action (X l.6833–6839, l.7153–7155). -/
theorem vacuumHom_tested_retract (vacuum : R.DGFunctor C) {parallel simple : C.Obj}
    (incl : (C.Hom simple parallel).V) (proj : (C.Hom parallel simple).V)
    (hi : (C.Hom simple parallel).d incl = 0) (hp : (C.Hom parallel simple).d proj = 0)
    (di : incl ∈ (C.Hom simple parallel).deg 0 0) (dp : proj ∈ (C.Hom parallel simple).deg 0 0)
    (split : C.compL simple parallel simple proj incl = C.id simple) (N : R.RightModule) :
    (DGCat.barMap N (vacuumHomMap vacuum incl hi di)).comp
      (DGCat.barMap N (vacuumHomMap vacuum proj hp dp)) =
        GComplex.Hom.id (DGCat.barTensor N (vacuumHom vacuum simple)) := by
  refine testedSplit (vacuumHomMap vacuum proj hp dp) (vacuumHomMap vacuum incl hi di) ?_ N
  intro a x
  change C.compL _ _ _ (C.compL _ _ _ x proj) incl = x
  exact (C.assoc _ _ _ _ incl proj x).trans
    ((congrArg (C.compL _ _ _ x) split).trans (C.comp_id _ _ x))

end ExoticS4.PageCalculation
