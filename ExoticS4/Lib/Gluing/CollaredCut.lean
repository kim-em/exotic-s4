/-
Product collars and lifted readings for marked face excision.
-/
module

public import ExoticS4.Lib.Gluing.CutGeometry

/-!
# Product collars for a cut in a face

The collar fixes the sign of the seam coordinate and the locations of both banks. A
reading compares the framing and the full Thom trivialization on the two displaced
banks and the joining strip. This is the strict matching presentation of F l.313–326,
with the product data of F l.254–266 and the lift restrictions of F l.943–965.
-/

@[expose] public section

namespace ExoticS4.Cut.Seam

open Set
open scoped ContDiff
open scoped Manifold Topology Topology.Homotopy

variable {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam}

/-- The strip of an actual cut bounded by the two collar levels (F l.254–262). -/
def strip (S : cut.Seam) (w : ℝ) : Set cut.Face := {x | -w ≤ S.g x ∧ S.g x ≤ w}

/-- A bank after making space for the joining strip (F l.726–747). -/
def displacedBank (S : cut.Seam) (w : ℝ) : Side → Set cut.Face
  | .neg => {x | S.g x ≤ -w}
  | .pos => {x | w ≤ S.g x}

/-- Coordinates of the seam collar and its two compressed banks (F l.254–266, 726–747).
The two displacement maps send the seam to the specified ends of the collar. -/
structure ProductCollar (S : cut.Seam) where
  /-- The half-width of the joining strip in the seam height. -/
  width : ℝ
  width_pos : 0 < width
  /-- The product chart on the closed strip. -/
  chart : (S.carrier × Icc (-width) width) ≃ₜ S.strip width
  height : ∀ z, S.g ((chart z).val : X) = z.2.val
  core : ∀ x : S.carrier,
    (chart (x, ⟨0, neg_nonpos.mpr width_pos.le, width_pos.le⟩)).val = x.val
  /-- The placement of each bank outside the interior of the joining strip. -/
  bankChart : ∀ side, S.bank side ≃ₜ S.displacedBank width side
  bank_neg : ∀ x : S.carrier,
    (bankChart .neg (S.boundaryInclusion .neg x)).val =
      (chart (x, ⟨-width, le_rfl, le_trans (neg_nonpos.mpr width_pos.le) width_pos.le⟩)).val
  bank_pos : ∀ x : S.carrier,
    (bankChart .pos (S.boundaryInclusion .pos x)).val =
      (chart (x, ⟨width, le_trans (neg_nonpos.mpr width_pos.le) width_pos.le, le_rfl⟩)).val

namespace ProductCollar

variable (C : S.ProductCollar)

/-- The joining strip embedded into the face (F l.254–262). -/
def placeBand : C(S.carrier × Icc (-C.width) C.width, cut.Face) :=
  ⟨fun z => (C.chart z).val, continuous_subtypeVal.comp C.chart.continuous⟩

/-- A bank embedded after displacement from the seam (F l.726–747). -/
def placeBank (side : Side) : C(S.bank side, cut.Face) :=
  ⟨fun z => (C.bankChart side z).val, continuous_subtypeVal.comp (C.bankChart side).continuous⟩

/-- The three collared domains cover the original face (F l.254–262). -/
theorem cover (x : cut.Face) :
    x ∈ range (C.placeBank .neg) ∨ x ∈ range C.placeBand ∨ x ∈ range (C.placeBank .pos) := by
  rcases le_or_gt (S.g x) (-C.width) with h | h <;>
    rcases le_or_gt (S.g x) C.width with h' | h' <;>
    first
    | exact Or.inl ⟨(C.bankChart .neg).symm ⟨x, h⟩,
        congrArg Subtype.val ((C.bankChart .neg).apply_symm_apply ⟨x, h⟩)⟩
    | exact Or.inr (Or.inl ⟨C.chart.symm ⟨x, h.le, h'⟩,
        congrArg Subtype.val (C.chart.apply_symm_apply ⟨x, h.le, h'⟩)⟩)
    | exact Or.inr (Or.inr ⟨(C.bankChart .pos).symm ⟨x, h'.le⟩,
        congrArg Subtype.val ((C.bankChart .pos).apply_symm_apply ⟨x, h'.le⟩)⟩)

/-- Reading a lift fixes both the cocycle and its whole path to the zero cocycle
(F l.943–965). The collar inclusion specifies the domain of the reading. -/
structure Reads {T : ThomModel} {Y W : Type} [TopologicalSpace Y] [TopologicalSpace W]
    {A : SurfaceData Y} {B : SurfaceData W}
    (f : C(W, Y)) (lift : FramedLift T A) (localLift : FramedLift T B) : Prop where
  surface_eq : A.pullback f = B
  collapse_eq : ∀ x, lift.collapse (f x) = localLift.collapse x
  path_eq : ∀ t x, lift.path (t, f x) = localLift.path (t, x)

/-- The depth of either end of the actual strip (F l.254–262). -/
def endDepth : Side → Icc (-C.width) C.width
  | .neg => ⟨-C.width, le_rfl, le_trans (neg_nonpos.mpr C.width_pos.le) C.width_pos.le⟩
  | .pos => ⟨C.width, le_trans (neg_nonpos.mpr C.width_pos.le) C.width_pos.le, le_rfl⟩

/-- Include either end of the actual strip, with the negative end first
(F l.254–262). -/
def endInBand (side : Side) : C(S.carrier, S.carrier × Icc (-C.width) C.width) :=
  ⟨fun x => (x, C.endDepth side), continuous_id.prodMk continuous_const⟩

/-- An ordered defining germ on the strip extends as a regular framed
tangle in the ambient face and meets both end faces transversely
(F l.229–236, 254–262). -/
abbrev BandRegular (surface : SurfaceData (S.carrier × Icc (-C.width) C.width)) : Prop :=
    ∃ A : SurfaceData X, ∃ hole : Set X,
    IsFramedSurface A hole ∧ Disjoint hole (Subtype.val '' Set.range C.placeBand) ∧
      Movie.TransverseLevel A cut.f 0 ∧
      (∀ side z, (C.placeBand (C.endInBand side z) : X) ∈ A.carrier →
        let x : X := C.placeBand (C.endInBand side z)
        Function.Surjective
          ((mfderiv (𝓡 4) 𝓘(ℝ, E2) A.f x).prod
            ((mfderiv (𝓡 4) 𝓘(ℝ, ℝ) cut.f x).prod (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) S.g x)))) ∧
      surface = A.pullback (fun z => (C.placeBand z : X))

/-- The band datum between its two actual framed, lifted configurations (F l.229–236,
254–262, 943–965). The ambient extension makes the band a transverse tangle in the
face. Its boundary reads the entire specified lift on each end. -/
structure BandTangle {T : ThomModel} (p q : S.LiftedEndpoints T) where
  /-- The oriented band and its defining normal germ in product coordinates. -/
  surface : SurfaceData (S.carrier × Icc (-C.width) C.width)
  regular : C.BandRegular surface
  /-- The Thom trivialization on the full joining strip. -/
  lift : FramedLift T surface
  germ_neg : surface.pullback (C.endInBand .neg) = p.germ
  germ_pos : surface.pullback (C.endInBand .pos) = q.germ
  collapse_neg : ∀ x, lift.collapse (C.endInBand .neg x) = p.lift.collapse x
  collapse_pos : ∀ x, lift.collapse (C.endInBand .pos x) = q.lift.collapse x
  path_neg : ∀ s x, lift.path (s, C.endInBand .neg x) = p.lift.path (s, x)
  path_pos : ∀ s x, lift.path (s, C.endInBand .pos x) = q.lift.path (s, x)

/-- The empty band with the constant lift on the entire strip (F l.374–376, 943–953). -/
def emptyBand (T : ThomModel) :
    C.BandTangle (LiftedEndpoints.empty S T) (LiftedEndpoints.empty S T) where
  surface := (SurfaceData.empty X).pullback (fun z => (C.placeBand z : X))
  regular := ⟨SurfaceData.empty X, ∅, isFramedSurface_empty _, by simp,
    fun _ hx => hx.elim, fun _ _ hx => hx.elim, rfl⟩
  lift := FramedLift.empty T Set.preimage_empty
  germ_neg := rfl
  germ_pos := rfl
  collapse_neg _ := rfl
  collapse_pos _ := rfl
  path_neg _ _ := rfl
  path_pos _ _ := rfl

/-- The product band at a configuration has the unchanged framing and the constant
transport of its prescribed lift through the strip (F l.374–376, 943–965). -/
def BandTangle.IsProduct {T : ThomModel} {p : S.LiftedEndpoints T} (b : C.BandTangle p p) :
    Prop :=
  Reads (ContinuousMap.id _) b.lift (p.lift.pullback ⟨Prod.fst, continuous_fst⟩)

/-- Rescale the joining coordinate into the half adjacent to the selected bank
(F l.374–376, 827–855). -/
noncomputable def halfDepth (side : Side) (z : Icc (-C.width) C.width) : Icc (-C.width) C.width :=
  ⟨(z.val + (C.endDepth side).val) / 2, by
    constructor <;> linarith [z.property.1, z.property.2,
      (C.endDepth side).property.1, (C.endDepth side).property.2]⟩

/-- Compress a band into the first or second half of the joining strip
(F l.374–376, 827–855). The depth increases in both placements. -/
noncomputable def halfBand (side : Side) :
    C(S.carrier × Icc (-C.width) C.width, S.carrier × Icc (-C.width) C.width) where
  toFun z := (z.1, C.halfDepth side z.2)
  continuous_toFun := by
    exact continuous_fst.prodMk <|
      (((continuous_subtypeVal.comp continuous_snd).add continuous_const).div_const _).subtype_mk _

/-- The terminal face of the first placement and the initial face of the second
are the same core of the collar (F l.374–376, 827–855). -/
theorem halfBand_middle (x : S.carrier) :
    C.halfBand .neg (C.endInBand .pos x) = C.halfBand .pos (C.endInBand .neg x) := by
  simp [halfBand, halfDepth, endInBand, endDepth]

/-- The marked stack is read by restricting one band and its lift to the two
ordered substrips (F l.827–855, 951–965). -/
structure Stacks {T : ThomModel} {p q r : S.LiftedEndpoints T}
    (a : C.BandTangle p q) (b : C.BandTangle q r) (ab : C.BandTangle p r) : Prop where
  earlier : Reads (C.halfBand .neg) ab.lift a.lift
  later : Reads (C.halfBand .pos) ab.lift b.lift

/-- A transverse object read on the two displaced banks and the identity band.
The same lifted endpoint configuration is used on both banks (F l.254–262, 943–965). -/
structure Reading {T : ThomModel} (t : CutTangle cut T) (p : S.LiftedEndpoints T)
    (neg : S.PieceTangle .neg p) (pos : S.PieceTangle .pos p) : Prop where
  negative : Reads (C.placeBank .neg) t.lift neg.lift
  positive : Reads (C.placeBank .pos) t.lift pos.lift
  identityBand : Reads C.placeBand t.lift (p.lift.pullback ⟨Prod.fst, continuous_fst⟩)

/-- A tangle meeting the joining strip has a nonempty endpoint profile in any
product-collared reading. This is the obstruction to using the vacuum band at
a crossed slot in the coend of F l.254–266 and X l.7624–7628. -/
theorem Reading.nonempty_profile {T : ThomModel} {t : CutTangle cut T}
    {p : S.LiftedEndpoints T} {neg : S.PieceTangle .neg p} {pos : S.PieceTangle .pos p}
    (h : C.Reading t p neg pos) (z : S.carrier × Icc (-C.width) C.width)
    (hz : C.placeBand z ∈ t.surface.carrier) : p.ends.points.Nonempty :=
  ⟨z.1, show z.1 ∈ (p.ends.points : Set S.carrier) from
    p.carrier_eq ▸ (show z.1 ∈ p.germ.carrier from
      show z ∈ (p.germ.pullback Prod.fst).carrier from
        (congrArg SurfaceData.carrier h.identityBand.surface_eq) ▸
          (show z ∈ (t.surface.pullback C.placeBand).carrier from hz))⟩

/-- Two full paths with the same restrictions on the collared pieces coincide
(F l.943–965). In particular the joining-strip path is needed in addition to the
paths on the two banks. -/
theorem path_eq_of_restrictions {T : ThomModel} {A B : SurfaceData cut.Face}
    (L : FramedLift T A) (R : FramedLift T B)
    (hneg : ∀ s x, L.path (s, C.placeBank .neg x) = R.path (s, C.placeBank .neg x))
    (hband : ∀ s x, L.path (s, C.placeBand x) = R.path (s, C.placeBand x))
    (hpos : ∀ s x, L.path (s, C.placeBank .pos x) = R.path (s, C.placeBank .pos x))
    (s : unitInterval) (x : cut.Face) : L.path (s, x) = R.path (s, x) := by
  rcases C.cover x with ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩
  · exact hneg s z
  · exact hband s z
  · exact hpos s z

/-- The canonical empty reading uses the two empty banks and the constant lift
through the full strip (F l.254–262, 943–953). -/
theorem empty_reading (T : ThomModel) :
    C.Reading (CutTangle.empty T) (LiftedEndpoints.empty S T)
      (PieceTangle.empty S .neg T) (PieceTangle.empty S .pos T) :=
  ⟨⟨rfl, fun _ => rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩,
    ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩⟩

end ProductCollar

end ExoticS4.Cut.Seam
