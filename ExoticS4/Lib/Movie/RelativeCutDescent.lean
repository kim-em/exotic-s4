/-
Descent of overlap-compatible readings on the isotopy parameter (F l.698–708).
-/
module

public import ExoticS4.Lib.Gluing.BankOrder
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Gluing locally constant readings

The geometric application uses neighborhoods of transverse cut parameters.
The overlap equalities come from marked cylinders or boundary bands.
-/

@[expose] public section

namespace ExoticS4.Movie

open Set

/-- If fixed-cut readings are locally constant wherever defined and the marked
overlap comparisons agree, every reading on the connected parameter space
gives one class (F l.698–708). -/
theorem existsUnique_of_cut_cover {P V ι : Type*} [TopologicalSpace P]
    [PreconnectedSpace P] [Nonempty P] (U : ι → Set P) (hU : ∀ i, IsOpen (U i))
    (cover : ∀ p, ∃ i, p ∈ U i) (read : ∀ i, U i → V)
    (locallyConstant : ∀ i, IsLocallyConstant (read i))
    (agree : ∀ i j p (hi : p ∈ U i) (hj : p ∈ U j), read i ⟨p, hi⟩ = read j ⟨p, hj⟩) :
    ∃! v, ∀ i p, read i p = v := by
  classical
  let f (p : P) : V := read (cover p).choose ⟨p, (cover p).choose_spec⟩
  have hread (i : ι) (p : U i) : f p = read i p :=
    agree (cover (p : P)).choose i p (cover (p : P)).choose_spec p.property
  have hf : IsLocallyConstant f := fun s => by
    have heq : f ⁻¹' s = ⋃ i, Subtype.val '' (read i ⁻¹' s) := by
      refine Set.ext fun p => ⟨fun hp => ?_, fun hp => ?_⟩
      · obtain ⟨i, hi⟩ := cover p
        exact mem_iUnion.mpr ⟨i, ⟨⟨p, hi⟩,
          (show read i ⟨p, hi⟩ ∈ s from (hread i ⟨p, hi⟩) ▸ (show f p ∈ s from hp)), rfl⟩⟩
      · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.mp hp
        exact show f q ∈ s from (hread i q).symm ▸ (show read i q ∈ s from hq)
    exact heq ▸ isOpen_iUnion fun i => (hU i).isOpenMap_subtypeVal _ (locallyConstant i s)
  let p₀ : P := Classical.arbitrary P
  refine ⟨f p₀, fun i p => (hread i p).symm.trans (hf.apply_eq_of_preconnectedSpace p p₀), ?_⟩
  intro v hv
  exact (hv (cover p₀).choose ⟨p₀, (cover p₀).choose_spec⟩).symm

section CutPairing

variable {k : Type} [Field k] {L : LasagnaTheory k} {X : ClosedSmooth4}
  {o : X.Orientation} {base : Cut X} {T : ThomModel}
  {face : FaceTheory k o base T} {caps : MarkedCutCaps k L face}

/-- One relative cut chart and its marked class in the chosen fixed evaluation
(F l.692–708). The cut height is unchanged on the protected region and each
reading uses the lift on the exterior of its actual labelled filling. -/
structure MarkedCutPatch {P : Type*} (F : P → Filling L.algebra.H X o (SurfaceData.empty X))
    (fixedRegion : Set X) (U : Set P) (caps : MarkedCutCaps k L face)
    (grade : ∀ ℓ, ℤ → Submodule k (L.algebra.H ℓ)) where
  /-- The cut used throughout this parameter patch. -/
  cut : Cut X
  cut_fixed : Set.EqOn cut.f base.f fixedRegion
  /-- The tangle category of the patch's actual cutting face. -/
  localFace : FaceTheory k o cut T
  /-- The marked cap modules on the two banks of this cut. -/
  localCaps : MarkedCutCaps k L localFace
  transverse : ∀ p : U, (F p).TransverseAt cut
  /-- The lift at every parameter, on the complement of that filling's input balls. -/
  lift : ∀ p : U, FramedLift T ((F p).surface.pullback (Subtype.val : (F p).Exterior → X))
  grade_internal : ∀ ℓ, DirectSum.IsInternal (grade ℓ)
  /-- The specified comparison to the fixed evaluation. -/
  toFixed : GComplex.Hom (DGCat.barTensor localCaps.pos localCaps.neg)
    (DGCat.barTensor caps.pos caps.neg)
  toFixed_quasiIso : toFixed.QuasiIso

/-- The patch class comes from the two actual bank restrictions and the whole
common lifted cut tangle (F l.692–698). -/
noncomputable def MarkedCutPatch.value {P : Type*}
    {F : P → Filling L.algebra.H X o (SurfaceData.empty X)} {fixedRegion : Set X} {U : Set P}
    {grade : ∀ ℓ, ℤ → Submodule k (L.algebra.H ℓ)}
    (patch : MarkedCutPatch F fixedRegion U caps grade) (p : U) :
    (DGCat.barTensor caps.pos caps.neg).H :=
  patch.toFixed.mapH
    (patch.localCaps.pairByHomologicalDegree grade patch.grade_internal _
      (patch.transverse p) (patch.lift p))

/-- The two readings in a common evaluation of an overlap cylinder or a bent
boundary band, after identification of the geometric marks (F l.692–706). -/
structure MarkedOverlap (v w : (DGCat.barTensor caps.pos caps.neg).H) where
  /-- The source lifted cut tangle. -/
  source : face.Link
  /-- The target lifted cut tangle. -/
  target : face.Link
  /-- The marked class of the transported cylinder. -/
  arrow : (face.C.Hom (face.obj source) (face.obj target)).H
  /-- The positive cap class at the target. -/
  positive : (caps.pos.obj (face.obj target)).H
  /-- The negative cap class at the source. -/
  negative : (caps.neg.obj (face.obj source)).H
  first : v = (DGCat.barPair caps.pos caps.neg (face.obj target)).mapH₂ positive
    ((caps.neg.act (face.obj source) (face.obj target)).mapH₂ arrow negative)
  second : w = (DGCat.barPair caps.pos caps.neg (face.obj source)).mapH₂
    ((caps.pos.act (face.obj source) (face.obj target)).mapH₂ positive arrow) negative

/-- A marked overlap agrees in the bar cohomology in arbitrary bidegrees
(F l.692–706, X l.252–258). -/
theorem MarkedOverlap.value_eq {v w : (DGCat.barTensor caps.pos caps.neg).H}
    (overlap : MarkedOverlap (caps := caps) v w) : v = w :=
  overlap.first.trans ((DGCat.barPair_balance caps.pos caps.neg overlap.positive
    overlap.arrow overlap.negative).trans overlap.second.symm)

/-- Relative cut descent with supplied marked overlap cylinders and boundary
mates (F l.698–708). The class on the connected parameter interval is fixed
by the actual transverse readings. -/
theorem MarkedCutPatch.existsUnique_value {P ι : Type*} [TopologicalSpace P]
    [PreconnectedSpace P] [Nonempty P]
    {F : P → Filling L.algebra.H X o (SurfaceData.empty X)} {fixedRegion : Set X}
    {U : ι → Set P} {grade : ∀ ℓ, ℤ → Submodule k (L.algebra.H ℓ)}
    (patch : ∀ i, MarkedCutPatch F fixedRegion (U i) caps grade)
    (isOpen : ∀ i, IsOpen (U i)) (cover : ∀ p, ∃ i, p ∈ U i)
    (locallyConstant : ∀ i, IsLocallyConstant (patch i).value)
    (overlap : ∀ i j p (hi : p ∈ U i) (hj : p ∈ U j),
      Nonempty (MarkedOverlap (caps := caps) ((patch i).value ⟨p, hi⟩) ((patch j).value ⟨p, hj⟩))) :
    ∃! v, ∀ i p, (patch i).value p = v :=
  existsUnique_of_cut_cover U isOpen cover (fun i => (patch i).value) locallyConstant
    (fun i j p hi hj => (overlap i j p hi hj).elim MarkedOverlap.value_eq)

end CutPairing

end ExoticS4.Movie
