/-
Geometric inputs to F.7–F.10 (F l.220–236, 254–280, 692–713).
-/
module

public import ExoticS4.Lib.Lasagna.Module
public import ExoticS4.Lib.Movie.Geometric
public import ExoticS4.Lib.Movie.Germs
public import Mathlib.Data.Finset.Sort
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Degree
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

/-!
# Cutting geometry and lifts

A closed cutting face is the actual regular zero locus. All restrictions of a
Thom cocycle use its chosen normal collapse, and all restrictions of a lift
precompose the entire nullhomotopy.
-/

@[expose] public noncomputable section

namespace ExoticS4

open Metric Set
open scoped Manifold ContDiff Topology Topology.Homotopy

/-- A nonempty closed separating regular level of a closed four-manifold
(F l.254–266, X l.239–260). The two banks use the same height coordinate. -/
structure Cut (X : ClosedSmooth4) where
  /-- The defining height. -/
  f : X → ℝ
  smooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f
  regular : ∀ x, f x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f x ≠ 0
  nonempty : ∃ x, f x = 0

namespace Cut

variable {X : ClosedSmooth4}

/-- The actual three-dimensional cutting face (F l.269–274). -/
def Face (cut : Cut X) : Set X := cut.f ⁻¹' {0}

/-- The sign of the bank in the common height coordinate (F l.692–698). -/
inductive Side
  | neg
  | pos
  deriving DecidableEq

/-- The bank, including its copy of the cutting face (F l.269–274). -/
def bank (cut : Cut X) : Side → Set X
  | .neg => {x | cut.f x ≤ 0}
  | .pos => {x | 0 ≤ cut.f x}

/-- A separating surface in the actual face, cut out by a second height
whose differential is independent of the first (F l.254–266, 726–728). -/
structure Seam (cut : Cut X) where
  /-- The second height, restricted to the face. -/
  g : X → ℝ
  smooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g
  regular : ∀ x ∈ cut.Face, g x = 0 → Function.Surjective
    ((mfderiv (𝓡 4) 𝓘(ℝ, ℝ) cut.f x).prod (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g x))
  nonempty : ∃ x ∈ cut.Face, g x = 0

/-- One of the two actual pieces of a three-dimensional excision (F l.254–262). -/
def Seam.bank {cut : Cut X} (seam : Seam cut) : Side → Set cut.Face
  | .neg => {x | seam.g x ≤ 0}
  | .pos => {x | 0 ≤ seam.g x}

/-- The actual common surface of the two face pieces (F l.254–262). -/
def Seam.carrier {cut : Cut X} (seam : Seam cut) : Set cut.Face :=
  {x | seam.g x = 0}

/-- Endpoint marks on an actual common surface (F l.220–234). The two framing
vectors record the ordered normal frame in the seam. -/
structure Endpoints {cut : Cut X} (seam : Seam cut) where
  /-- The finite set of seam points. -/
  points : Finset seam.carrier
  /-- The boundary sign of each oriented endpoint. -/
  sign : points → Bool
  /-- The ordered frame of the normal plane at each endpoint. -/
  frame : ∀ p : points, E2 ≃L[ℝ] LinearMap.ker
    (((mfderiv (𝓡 4) 𝓘(ℝ, ℝ) cut.f p.val.val.val).prod
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) seam.g p.val.val.val)).toLinearMap)

end Cut

/-- The classifying space and its based normal-disk generator (F l.220–228).
The one-point compactification of the oriented normal plane sends infinity
to the zero cocycle. -/
structure ThomModel where
  /-- The space `K(ℤ, 2)`. -/
  K : Type
  [topology : TopologicalSpace K]
  /-- The base point representing the zero cocycle. -/
  zero : K
  isK₂ : TauCeti.IsEilenbergMacLaneSpace (Multiplicative ℤ) 2 K zero
  /-- The class of the normal sphere generates `π₂ K`. -/
  sphere : C(OnePoint E2, K)
  sphere_infty : sphere OnePoint.infty = zero
  sphere_generator : Function.Bijective
    (HomotopyGroup.map (N := Fin 2) sphere sphere_infty)

attribute [instance] ThomModel.topology

namespace SurfaceData

/-- Restriction of the surface and its full defining map (F l.223–228). -/
def pullback {W Y : Type} (S : SurfaceData W) (f : Y → W) : SurfaceData Y :=
  ⟨f ⁻¹' S.carrier, S.f ∘ f⟩

end SurfaceData

/-- A normal collapse and a nullhomotopy of the resulting integral Thom cocycle
(F l.220–228, X l.231–237). The open normal neighborhood uses the actual defining
germ with positive radial rescaling and sends the complement to infinity. -/
structure FramedLift (T : ThomModel) {W : Type} [TopologicalSpace W]
    (S : SurfaceData W) where
  /-- The collapse to the normal sphere. -/
  collapse : C(W, OnePoint E2)
  /-- The open neighborhood used for the normal collapse. -/
  tube : Set W
  isOpen_tube : IsOpen tube
  carrier_subset : S.carrier ⊆ tube
  normal : ∀ x ∈ tube, ∃ r : ℝ, 0 < r ∧ collapse x = ((r • S.f x : E2) : OnePoint E2)
  zero_fiber : collapse ⁻¹' {((0 : E2) : OnePoint E2)} = S.carrier
  outside : ∀ x ∉ tube, collapse x = OnePoint.infty
  /-- A path from the zero cocycle to the Thom cocycle. -/
  path : (ContinuousMap.const W T.zero).Homotopy (T.sphere.comp collapse)

namespace FramedLift

/-- A constant lift of an empty geometric support (X l.231–237). -/
def empty {W : Type} [TopologicalSpace W] (T : ThomModel)
    {S : SurfaceData W} (h : S.carrier = ∅) : FramedLift T S where
  collapse := ContinuousMap.const _ OnePoint.infty
  tube := ∅
  isOpen_tube := isOpen_empty
  carrier_subset := h.subset
  normal := fun _ hx => hx.elim
  zero_fiber := (Set.eq_empty_iff_forall_notMem.mpr
    fun _ => OnePoint.infty_ne_coe (0 : E2)).trans h.symm
  outside := fun _ _ => rfl
  path := (ContinuousMap.Homotopy.refl _).cast rfl
    (ContinuousMap.ext fun _ => T.sphere_infty.symm)

/-- Restrict the cocycle and the whole path to a face (F l.223–228). -/
def pullback {T : ThomModel} {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y]
    {S : SurfaceData W} (L : FramedLift T S) (f : C(Y, W)) :
    FramedLift T (S.pullback f) where
  collapse := L.collapse.comp f
  tube := f ⁻¹' L.tube
  isOpen_tube := L.isOpen_tube.preimage f.continuous
  carrier_subset := fun _ hx => L.carrier_subset hx
  normal := fun x hx => L.normal (f x) hx
  zero_fiber := congrArg (Set.preimage f) L.zero_fiber
  outside := fun x hx => L.outside (f x) hx
  path := L.path.compContinuousMap f

end FramedLift

variable {X : ClosedSmooth4} {o : X.Orientation} {H : FramedLink → Type}
  {c : SurfaceData X}

namespace Filling

/-- Sort the positive bank first and retain the original order within either bank.
For a transverse cut the whole input ball is on the side of its center
(F l.692–701). -/
def bankPosition (F : Filling H X o c) (cut : Cut X) (i : Fin F.n) : ℕ :=
  if 0 < cut.f (F.chart i 0) then i.val else F.n + i.val

/-- The bank sort distinguishes all input charts by their original indices
(F l.199–206). -/
theorem bankPosition_injective (F : Filling H X o c) (cut : Cut X) :
    Function.Injective (F.bankPosition cut) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  unfold bankPosition at h
  split_ifs at h <;> omega

/-- The enumeration that reads the positive cap before the negative cap,
with both internal orders retained (F l.203–206, 272–279). -/
def bankOrder (F : Filling H X o c) (cut : Cut X) :
    {e : Fin F.n ≃ Fin F.n // StrictMono (F.bankPosition cut ∘ e)} :=
  let positions := Finset.univ.image (F.bankPosition cut)
  let card : positions.card = F.n :=
    (Finset.card_image_of_injective _ (F.bankPosition_injective cut)).trans
      ((Finset.card_univ).trans (Fintype.card_fin _))
  let rank : Fin F.n ≃ positions :=
    Equiv.ofBijective
      (fun i => ⟨F.bankPosition cut i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      ⟨fun _ _ h => F.bankPosition_injective cut (congrArg Subtype.val h),
        fun x =>
          let ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
          ⟨i, Subtype.ext hi⟩⟩
  let sorted := positions.orderIsoOfFin card
  ⟨sorted.toEquiv.trans rank.symm, fun i j hij =>
    show ((rank (rank.symm (sorted i))).val) < ((rank (rank.symm (sorted j))).val) from
      (rank.apply_symm_apply _).symm ▸ (rank.apply_symm_apply _).symm ▸ sorted.strictMono hij⟩

/-- The complement of the open input balls, including their boundary collars
(F l.199–208, X l.277–278). -/
def Exterior (F : Filling H X o c) : Set X :=
  (⋃ i, F.chart i '' ball (0 : E4) 1)ᶜ

/-- At a transverse reading the balls miss the cutting face and the exterior
sheet is jointly regular with the cut height (F l.692–701). -/
structure TransverseAt (F : Filling H X o c) (cut : Cut X) : Prop where
  balls_clear : ∀ i, Disjoint (F.chart i '' closedBall (0 : E4) 1) cut.Face
  sheet_transverse : Movie.TransverseLevel F.surface cut.f 0

/-- A transverse face sits inside the complement of the open input balls
(F l.692–701). -/
def TransverseAt.includeExterior {F : Filling H X o c} {cut : Cut X}
    (h : F.TransverseAt cut) : C(cut.Face, F.Exterior) :=
  ⟨fun x => ⟨x, fun hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact Set.disjoint_left.mp (h.balls_clear i)
      (Set.image_mono ball_subset_closedBall hi) x.property⟩,
    continuous_subtypeVal.subtype_mk _⟩

/-- The geometric data of a filling on a single bank (F l.275–280).
The list keeps the order inherited from the input balls. -/
structure BankRestriction (cut : Cut X) (side : Cut.Side) where
  /-- Exterior sheet and normal map on this bank. -/
  surface : SurfaceData (cut.bank side)
  /-- Ball charts together with the boundary links and their dependent labels. -/
  balls : List ((E4 → X) × (Σ ℓ : FramedLink, H ℓ))
  /-- The exterior of the open input balls in this bank. -/
  exterior : Set (cut.bank side)
  face_clear : ∀ x : cut.Face,
    ⟨x, by cases side <;> simp [Cut.bank, show cut.f x = 0 from x.property]⟩ ∈ exterior

/-- Restrict a transverse filling to one bank. Each ball misses the cut and is
read on the side containing its center (F l.692–701). -/
def restrictBank (F : Filling H X o c) {cut : Cut X} (h : F.TransverseAt cut)
    (side : Cut.Side) : BankRestriction (H := H) cut side where
  surface := F.surface.pullback Subtype.val
  balls := by
    classical
    exact (((List.finRange F.n).filter fun i => F.chart i 0 ∈ cut.bank side).map
      fun i => (F.chart i, F.tag i))
  exterior := Subtype.val ⁻¹' F.Exterior
  face_clear x := (h.includeExterior x).property

/-- The bank lift uses the actual exterior sheet, including its input collars
(F l.220–228, 275–280). -/
abbrev BankRestriction.Lift {cut : Cut X} {side : Cut.Side}
    (B : BankRestriction (H := H) cut side) (T : ThomModel) :=
  FramedLift T (B.surface.pullback (Subtype.val : B.exterior → cut.bank side))

/-- Restrict a filling's lift to either bank of its transverse cut
(F l.223–228, 275–280). -/
def restrictBankLift {F : Filling H X o c} {cut : Cut X} (h : F.TransverseAt cut)
    (T : ThomModel) (L : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (side : Cut.Side) : (F.restrictBank h side).Lift T :=
  let includeBank : C((F.restrictBank h side).exterior, F.Exterior) :=
    ⟨fun x => ⟨x.val.val, x.property⟩,
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
  L.pullback includeBank

end Filling

/-- The framed link in the actual three-dimensional face (F l.229–236).
A local ambient extension presents it as a jointly regular intersection. -/
structure CutTangle {X : ClosedSmooth4} (cut : Cut X) (T : ThomModel) where
  /-- The link and framing germ, restricted to the face. -/
  surface : SurfaceData cut.Face
  regular : ∃ S : SurfaceData X, ∃ hole : Set X,
    IsFramedSurface S hole ∧ Disjoint hole cut.Face ∧ Movie.TransverseLevel S cut.f 0 ∧
    surface = S.pullback Subtype.val
  /-- The integral Thom trivialization of this tangle. -/
  lift : FramedLift T surface

namespace CutTangle

/-- The empty tangle with its constant lift (X l.231–237). -/
def empty {cut : Cut X} (T : ThomModel) : CutTangle cut T where
  surface := (SurfaceData.empty X).pullback Subtype.val
  regular := ⟨SurfaceData.empty X, ∅, isFramedSurface_empty _, by simp,
    fun _ hx => hx.elim, rfl⟩
  lift := FramedLift.empty T Set.preimage_empty

/-- The tangle and its lift obtained by cutting a transverse filling (F l.275–280). -/
def ofFilling {F : Filling H X o c} {cut : Cut X} (h : F.TransverseAt cut)
    {T : ThomModel} (L : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X))) :
    CutTangle cut T where
  surface := F.surface.pullback Subtype.val
  regular := ⟨F.surface, _, F.isFramedSurface,
    Set.disjoint_left.mpr fun x hx hy => (h.includeExterior ⟨x, hy⟩).property hx,
    h.sheet_transverse, rfl⟩
  lift := L.pullback h.includeExterior

end CutTangle

namespace Filling.BankRestriction

/-- The face inclusion into the bank, using its supplied clearance from the
input balls (F l.692–701). -/
def includeFace {cut : Cut X} {side : Cut.Side} (B : BankRestriction (H := H) cut side) :
    C(cut.Face, B.exterior) :=
  ⟨fun x => ⟨_, B.face_clear x⟩, (continuous_subtypeVal.subtype_mk _).subtype_mk _⟩

/-- Agreement with the entire lifted boundary restriction, on the actual cut
(F l.223–228, 275–280). -/
def Matches {cut : Cut X} {side : Cut.Side} {T : ThomModel}
    (B : BankRestriction (H := H) cut side) (L : B.Lift T) (t : CutTangle cut T) : Prop :=
  (B.surface.pullback (fun x => (B.includeFace x).val)).SameGerm t.surface ∧
    (∀ x, L.collapse (B.includeFace x) = t.lift.collapse x) ∧
    ∀ s x, L.path (s, B.includeFace x) = t.lift.path (s, x)

/-- Both bank restrictions have the same lifted boundary, by precomposing the
same cocycle and the same path (F l.223–228, 275–280). -/
theorem restrict_matches {F : Filling H X o c} {cut : Cut X} (h : F.TransverseAt cut)
    {T : ThomModel} (L : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (side : Cut.Side) :
    (F.restrictBank h side).Matches (F.restrictBankLift h T L side) (CutTangle.ofFilling h L) :=
  ⟨SurfaceData.SameGerm.refl _, fun _ => rfl, fun _ _ => rfl⟩

/-- The empty bank, with no sheet and no input balls (F l.607–609). -/
def empty (cut : Cut X) (side : Cut.Side) : BankRestriction (H := H) cut side where
  surface := ⟨∅, 0⟩
  balls := []
  exterior := univ
  face_clear _ := mem_univ _

/-- The empty bank has the constant lift and the actual vacuum boundary
(X l.231–237). -/
theorem empty_matches (cut : Cut X) (side : Cut.Side) (T : ThomModel) :
    let B := empty (H := H) cut side
    B.Matches (FramedLift.empty T Set.preimage_empty) (CutTangle.empty T) :=
  ⟨SurfaceData.SameGerm.refl _, fun _ => rfl, fun _ _ => rfl⟩

end Filling.BankRestriction

namespace Cut.Seam

variable {cut : Cut X}

/-- The common surface lies in each of the closed face pieces (F l.254–262). -/
theorem boundary_subset_bank (S : cut.Seam) : ∀ side, S.carrier ⊆ S.bank side
  | .neg => fun x hx => (show S.g x = 0 from hx).le
  | .pos => fun x hx => (show S.g x = 0 from hx).ge

/-- The actual inclusion of the common boundary in either bank (F l.254–262). -/
def boundaryInclusion (S : cut.Seam) (side : Cut.Side) : C(S.carrier, S.bank side) :=
  ⟨fun x => ⟨x, S.boundary_subset_bank side x.property⟩,
    continuous_subtypeVal.subtype_mk _⟩

/-- A lift of the signed and framed endpoint configuration on the common surface
(F l.223–234). -/
structure LiftedEndpoints (S : cut.Seam) (T : ThomModel) where
  /-- The geometric endpoints. -/
  ends : Cut.Endpoints S
  /-- The actual normal germ marking the endpoints. -/
  germ : SurfaceData S.carrier
  carrier_eq : germ.carrier = ↑ends.points
  /-- The prescribed integral Thom trivialization of the endpoint germ. -/
  lift : FramedLift T germ

/-- The empty endpoint configuration with constant lift (F l.229–234). -/
def LiftedEndpoints.empty (S : cut.Seam) (T : ThomModel) : S.LiftedEndpoints T where
  ends := ⟨∅, fun p => (Finset.notMem_empty p.val p.property).elim,
    fun p => (Finset.notMem_empty p.val p.property).elim⟩
  germ := ⟨∅, 0⟩
  carrier_eq := by simp
  lift := FramedLift.empty T rfl

/-- A lifted tangle on one actual piece of the face, with a jointly regular
intersection with the seam and prescribed lifted ends (F l.229–236, 254–262). -/
structure PieceTangle (S : cut.Seam) (side : Cut.Side) {T : ThomModel}
    (p : S.LiftedEndpoints T) where
  /-- The tangle and its framing on this bank. -/
  surface : SurfaceData (S.bank side)
  regular : ∃ (A : SurfaceData X) (hole : Set X),
    IsFramedSurface A hole ∧
    Disjoint hole ((Subtype.val : cut.Face → X) '' S.bank side) ∧
    (∀ x : S.bank side, (x : X) ∈ A.carrier → Function.Surjective
      ((mfderiv (𝓡 4) 𝓘(ℝ, E2) A.f x).prod (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) cut.f x))) ∧
    (∀ x : S.carrier, (x : X) ∈ A.carrier → Function.Surjective
      ((mfderiv (𝓡 4) 𝓘(ℝ, E2) A.f x).prod
        ((mfderiv (𝓡 4) 𝓘(ℝ, ℝ) cut.f x).prod (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) S.g x)))) ∧
    surface = A.pullback (fun x : S.bank side => (x : X))
  /-- The integral Thom trivialization of this tangle. -/
  lift : FramedLift T surface
  germ_eq : surface.pullback (S.boundaryInclusion side) = p.germ
  collapse_eq : ∀ x, lift.collapse (S.boundaryInclusion side x) = p.lift.collapse x
  path_eq : ∀ t x, lift.path (t, S.boundaryInclusion side x) = p.lift.path (t, x)

/-- The vacuum tangle of one face piece (F l.245–247, 607–609). -/
def PieceTangle.empty (S : cut.Seam) (side : Cut.Side) (T : ThomModel) :
    S.PieceTangle side (LiftedEndpoints.empty S T) where
  surface := (SurfaceData.empty X).pullback (fun x : S.bank side => (x : X))
  regular := ⟨SurfaceData.empty X, ∅, isFramedSurface_empty _, by simp,
    fun _ hx => hx.elim, fun _ hx => hx.elim, rfl⟩
  lift := FramedLift.empty T Set.preimage_empty
  germ_eq := rfl
  collapse_eq _ := rfl
  path_eq _ _ := rfl

end Cut.Seam

end ExoticS4
