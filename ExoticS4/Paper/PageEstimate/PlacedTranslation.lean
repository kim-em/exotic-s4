module

public import ExoticS4.Lib.Homological.DGCat.ColorBankPlacement
public import ExoticS4.Paper.PageEstimate.PlacedSheets

/-! # Geometric inputs to the marked page comparison

The Hom maps here are the actual placements, independently of the maps
defined by the marked roof. The common-list adapters identify the two on
the full Homs. For the two paths of (13.1) the adapter must compare the
composite obtained from the mixed bank construction, with the indicated
length-zero insertion and the same denominators (X l.7997–8014).
-/

@[expose] public noncomputable section

namespace ExoticS4.PageEstimate

open DGCat GComplex

variable {k : Type} [Field k]

/-- The independent common-list reading of an arrow of (13.1).
At each end, the shorter-list inclusion supplies its residue and
infinitesimal Hom readings. The adapter compares composing first in the
ordinary theory with composing after placement in the common list. -/
structure CommonListPlacement {C U D V : DGCat k}
    (I : CutColorInclusion C U) (J : CutColorInclusion D V) (F : DGFunctor C D) where
  /-- The independently specified placement in the common list. -/
  placed : DGFunctor U V
  /-- The natural comparison of the two appending operations on every input Hom. -/
  appending : DGFunctor.NatQuasiIso (I.incl.comp placed) (F.dualNumbers.comp J.incl)

namespace CommonListPlacement

variable {C U D V : DGCat k} {I : CutColorInclusion C U} {J : CutColorInclusion D V}
  {F : DGFunctor C D} (H : CommonListPlacement I J F)

/-- Read the placed output Hom on the shorter-list marking. The two
comparison maps to the common Hom use opposite ends of the adapter
(X l.7997–8001). -/
def read (a b : C.Obj) :
    (V.Hom (H.placed.obj (I.incl.obj a)) (H.placed.obj (I.incl.obj b))).H →ₗ[k]
      (V.Hom (J.incl.obj (F.obj a)) (J.incl.obj (F.obj b))).H :=
  let h := H.appending
  let e := LinearEquiv.ofBijective ((h.yonedaPre a).app b).mapH
    (V.preComp_quasiIso (h.η_closed a) (h.η_deg a) (h.θ_closed a) (h.θ_deg a)
      (h.θ_η a) (h.η_θ a) (J.incl.obj (F.obj b)))
  e.symm.toLinearMap.comp ((h.yonedaPost a).app b).mapH

/-- The independently placed map reads as the marked roof on every
Hom class (X l.7997–8001). -/
theorem read_map (a b : C.Obj) (x : (U.Hom (I.incl.obj a) (I.incl.obj b)).H) :
    H.read a b ((H.placed.map _ _).mapH x) =
      I.toColorHomMarking.arrow J.toColorHomMarking F a b x := by
  unfold read
  dsimp only
  erw [LinearMap.comp_apply, commonListArrow_compare I J F H.placed H.appending a b x]
  exact LinearEquiv.symm_apply_apply _ _

end CommonListPlacement

variable [CharZero k]
  {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {M : PolygonModule S}
  {P : PageEstimate M} {A : UnprojectedDiagram P}

/-- Comparison of the two actual composites of the mixed bars. The
upper adapter uses `S_A → R_A` over `J_a → C_a` and the unit of `R_A`
at a-length zero. The lower adapter uses `S_H → R_H` over `C_b → E_b`,
on both incident banks. Both readings retain the specified `B_{4567}`
and the joint and first-jet denominator maps (X l.7972–8014). -/
structure PlacedPagePaths (A : UnprojectedDiagram P) {U V : DGCat k}
    (I : CutColorInclusion P.Fp U) (J : CutColorInclusion M.Rf V) where
  /-- The common-list reading along the three upper arrows of (13.1). -/
  upper : CommonListPlacement I J ((A.enter.comp A.upper).comp A.finish)
  /-- The common-list reading along the two lower arrows of (13.1). -/
  lower : CommonListPlacement I J (P.lower.comp P.omit3f)

/-- After reading each output at its marked ends, the two independently
translated path maps agree on the specified common balancing diagonal
of (13.1), before applying any sign projection (X l.7997–8001). -/
theorem PlacedPagePaths.balancing {U V : DGCat k}
    {I : CutColorInclusion P.Fp U} {J : CutColorInclusion M.Rf V}
    (T : PlacedPagePaths A I J) (a b : P.Fp.Obj)
    (x : (U.Hom (I.incl.obj a) (I.incl.obj b)).H) :
    let Q := A.balancing
    (Q.first.app a b).dualNumbers.mapH
        ((J.toColorHomMarking.coord _ _).symm
          (T.upper.read a b ((T.upper.placed.map _ _).mapH x))) =
      (Q.second.app a b).dualNumbers.mapH
        ((J.toColorHomMarking.coord _ _).symm
          (T.lower.read a b ((T.lower.placed.map _ _).mapH x))) := by
  dsimp only
  rw [T.upper.read_map, T.lower.read_map]
  exact unprojected_marked_balancing A I.toColorHomMarking J.toColorHomMarking a b x

/-- The normalized projector at an independently read translated vertex
equals the central lift once its placed residue has been identified.
Only idempotence of the independent reading is required upstairs
(X l.8054–8059, 8081–8087). -/
theorem PlacedVolume.identifies_translated {C U : DGCat k}
    (V : PlacedVolume C) (I : CutColorInclusion C U) (χ : Bool) (a : C.Obj)
    (q : (U.Hom (I.incl.obj a) (I.incl.obj a)).H)
    (hq : (U.comp _ _ _).mapH₂ q q = q)
    (hres : (I.layers a a).reduce.mapH q = (I.residue a a).mapH (V.projector χ a)) :
    q = I.toColorHomMarking.liftClass a (V.projector χ a) := by
  let H := I.toColorHomMarking
  let b := I.incl.obj a
  let := cohEndRing C a
  let := cohEndRing C.dualNumbers a
  let := cohEndRing U b
  let e : (C.dualNumbers.Hom a a).H ≃+* (U.Hom b b).H :=
    RingEquiv.ofBijective (cohEndMap I.incl a) (H.hom_equiv a a)
  let r : (U.Hom b b).H →+* (C.Hom a a).H :=
    (cohEndMap C.dualNumbersReduce a).comp e.symm.toRingHom
  have key (x : (U.Hom b b).H) : r x = H.reduction a a x :=
    congrArg (C.dualNumbersReduce.map a a).mapH ((H.coord a a).injective
      ((e.apply_symm_apply x).trans ((H.coord a a).apply_symm_apply x).symm))
  have hred : H.reduction a a q = V.projector χ a :=
    (I.residue_equiv a a).1 ((I.reduce_mapH a a q).symm.trans hres)
  let p := H.liftClass a (V.projector χ a)
  exact SweepAlgebra.map_sheetProjector_of_reduction r
    (fun x hx => (cohEnd_mul U b x x).trans
      (H.reduction_kernel_comp a a a x x ((key x).symm.trans hx) ((key x).symm.trans hx)))
    (RingHom.id _) ((cohEnd_mul U b q q).trans hq)
    ((cohEnd_mul U b p p).trans (H.liftClass_idempotent a _ (V.projector_idempotent χ a)))
    (fun x => (cohEnd_mul U b p x).trans
      ((H.liftClass_central (V.projector χ) (V.projector_central χ) a a x).trans
        (cohEnd_mul U b x p).symm))
    ((key q).trans (hred.trans ((key p).trans (H.reduction_liftClass a _)).symm))

/-- The local sheet readings on the first upper arrow identify both
translated graph actions, using the projectors computed from the eight
placed sheets. In particular the sheet comparison is on the entire
graph with independently chosen target end (X l.8050–8087). -/
theorem upper_placed_projector {U V : DGCat k}
    (I : CutColorInclusion A.first U) (J : CutColorInclusion A.second V)
    (first : PlacedVolume A.first) (second : PlacedVolume A.second)
    (comparison : first.Transport second A.upper) (χ : Bool)
    (a : A.first.Obj) (d : A.second.Obj)
    (x : (V.Hom (J.incl.obj (A.upper.obj a)) (J.incl.obj d)).H) :
    (V.comp _ _ _).mapH₂ (J.toColorHomMarking.liftClass d (second.projector χ d)) x =
      (V.comp _ _ _).mapH₂ x (I.toColorHomMarking.arrow J.toColorHomMarking A.upper a a
        (I.toColorHomMarking.liftClass a (first.projector χ a))) :=
  upper_marked_sheet A I.toColorHomMarking J.toColorHomMarking
    (first.projector χ) (second.projector χ) (second.projector_central χ)
    (PlacedVolume.Transport.map_projector first comparison χ) a d x

end ExoticS4.PageEstimate
