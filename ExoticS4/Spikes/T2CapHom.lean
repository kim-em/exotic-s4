module

public import ExoticS4.Lib.Gl2.Tangle.HomRetraction
public import ExoticS4.Spikes.S5PositiveWidthSlide

/-!
# The integral cap Hom across both balanced back wires

F l.1346–1350, 2572–2574. The geometric six-foot S5 chart places the two
RII clips, sews their common cap leg and tensors with the exterior. Their
retractions split before exterior placement. Consequently the actual
all-quantum foam Hom retracts even when either exterior has crossings.
-/

@[expose] public noncomputable section

namespace ExoticS4.Spikes.S5.CapTwoWireGl2

open CategoryTheory Gl2 Gl2.Tangle

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
    {P : Pigments R} {E : Type}

private theorem placed_split {B D : Type} (H : DiagramContext P k B D) {U V : Diagram P k B}
    (e : Cx.HEquiv U.complex V.complex) (he : e.inv ≫ e.hom = 𝟙 V.complex) :
    (H.mapHEquiv e).inv ≫ (H.mapHEquiv e).hom = 𝟙 (H.plug V).complex :=
  (H.map_comp e.inv e.hom).symm.trans ((congrArg (H.map (X := V) (Y := V)) he).trans (H.map_id V))

private theorem trans_split {A : Type*} [Category A] [Preadditive A] {U V W : Cx A}
    (e : Cx.HEquiv U V) (f : Cx.HEquiv V W)
    (he : e.inv ≫ e.hom = 𝟙 V) (hf : f.inv ≫ f.hom = 𝟙 W) :
    (e.trans f).inv ≫ (e.trans f).hom = 𝟙 W := by
  simpa only [Cx.HEquiv.trans, Category.assoc, reassoc_of% he, Category.id_comp] using hf

/-- In the marked product strip the split survives the gluing and the live
exterior differential (F l.1348–1350, 2572–2574). -/
theorem capSlideEquiv_split (ext : Diagram P k E) :
    (capSlideEquiv ext).inv ≫ (capSlideEquiv ext).hom = 𝟙 _ := by
  exact trans_split _ _
    (placed_split (innerWireContext ReidemeisterDiagram.antiparallelBigon ext)
      (U := ReidemeisterDiagram.parallelBigon) (V := ReidemeisterDiagram.r2Strands)
      FoamCat.RII.Parallel.equiv FoamCat.RII.Parallel.inclusion_projection)
    (placed_split (outerWireContext ReidemeisterDiagram.r2Strands ext)
      (U := ReidemeisterDiagram.antiparallelBigon) (V := ReidemeisterDiagram.r2Strands)
      FoamCat.antiparallelEquiv (Cx.inv_hom_eq_id_of_deg_zero _ (fun _ => rfl)))

/-- Keep both exterior diagrams and cancel both active wires at both ends of
the integral foam Hom, simultaneously in all quantum degrees (F l.1346–1350). -/
def capHomRetraction (old new : Diagram P k E) :
    GComplex.DeformationRetract
      (FoamCat.homComplex (rhsSlidCapTwoWires old).complex (rhsSlidCapTwoWires new).complex)
      (FoamCat.homComplex (lhsCapTwoWires old).complex (lhsCapTwoWires new).complex) :=
  GComplex.DeformationRetract.sum fun q =>
    (Cx.homDeformationRetractOfSplit (capSlideEquiv old)
      ((capSlideEquiv new).map (FoamCat.shiftFunctor P k _ q)) (capSlideEquiv_split old)
      (Cx.HEquiv.map_split _ _ (capSlideEquiv_split new))).qshift q

/-- In the mixed return Hom only the source is capped. Cancel its balanced
wires while retaining the full target complex, e.g. the through point braid
(F l.1346–1350, 2564–2574). -/
def returnHomRetraction (old : Diagram P k E) (K : Cx (FoamCat P k (Fin 3 ⊕ E))) :
    GComplex.DeformationRetract (FoamCat.homComplex (rhsSlidCapTwoWires old).complex K)
      (FoamCat.homComplex (lhsCapTwoWires old).complex K) :=
  GComplex.DeformationRetract.sum fun q =>
    (Cx.homDeformationRetractOfSplit (capSlideEquiv old)
      (Cx.HEquiv.refl ((FoamCat.shiftCx q).obj K))
      (capSlideEquiv_split old) (Category.id_comp _)).qshift q

/-- With crossingless exteriors the integral cap Hom is acyclic outside
homological degree zero, in every quantum degree (F l.1337–1350). -/
theorem capHom_concentrated (old new : FoamCat P k E) {h q : ℤ} (hh : h ≠ 0) :
    (FoamCat.homComplex (rhsSlidCapTwoWires (.flat old)).complex
      (rhsSlidCapTwoWires (.flat new)).complex).Hdeg h q = ⊥ :=
  (capHomRetraction (.flat old) (.flat new)).cohomology_eq_bot
    (fun _ _ hn => FoamCat.hom_deg_eq_bot (fun _ => rfl) (fun _ => rfl) hn) hh

/-- Specialization at zero keeps the same placed clips and gives a
retraction of the actual reduced Hom (F l.1197–1200, 1383). -/
def reducedCapHomRetraction (old new : Diagram P k E) :
    GComplex.DeformationRetract
      (FoamCat.Reduced.homComplex (rhsSlidCapTwoWires old).complex (rhsSlidCapTwoWires new).complex)
      (FoamCat.Reduced.homComplex (lhsCapTwoWires old).complex (lhsCapTwoWires new).complex) :=
  let reduce := FoamCat₀.reduce P k (Fin 3 ⊕ E)
  GComplex.DeformationRetract.sum fun q =>
    (Cx.homDeformationRetractOfSplit ((capSlideEquiv old).map reduce)
      (((capSlideEquiv new).map reduce).map (FoamCat₀.shiftFunctor P k _ q))
      (Cx.HEquiv.map_split reduce _ (capSlideEquiv_split old))
      (Cx.HEquiv.map_split _ _ (Cx.HEquiv.map_split reduce _ (capSlideEquiv_split new)))).qshift q

end ExoticS4.Spikes.S5.CapTwoWireGl2
