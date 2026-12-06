/-
Risk spike S5 (R05): instantiate the first positive-width slide in gl₂ and on bar length 1.
X l.1988-1990, 2026-2030, 2711-2713; F l.1272-1283, 1323-1383, 2590-2596, 2729-2756.
-/
module

public import ExoticS4.Lib.Strict.TorusBandBarAcceptance
public import ExoticS4.Lib.Homological.DGCat.BarHigher
public import ExoticS4.Lib.Gl2.Tangle.Movie.Placement
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM9
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Two

/-!
# Spike S5: Instantiating the first positive-width slide in `gl₂`

This file backs the mathematical analysis in `blueprint/spikes/S5.md` (risk R05 on K.5b/K.5c):

1. **Six-position cap/two-wire naturality with a retained exterior (`CapTwoWireGl2`).**
   We construct the actual `gl₂` diagram expressions for the balanced six-position configuration
   of PR #108 (`cap` on `(0, 2)`, balanced wires on `(1, 4)` and `(3, 5)`) with an arbitrary
   retained exterior `ext : Diagram P k E`:
   * `lhsCapTwoWires ext`: `0` active crossings (`1` active cube vertex in `h = 0`);
   * `interleavedCapTwoWires ext`: `2` active crossings (`4` active vertices in `h ∈ {-1, 0, 1}`),
     realizing PR #108's interleaved `CapAndTwoWires` configuration;
   * `rhsSlidCapTwoWires ext`: `4` active crossings (`16` active vertices in `h ∈ {-2, …, 2}`),
     sliding the `(0, 2)` cap across both oppositely oriented wires `(1, 3)` via one antiparallel
     and one parallel Reidemeister II bigon.
   We construct the explicit chain maps `capSlideProjection ext` and `capSlideInclusion ext`,
   prove the exact matching-side round trip `capSlideInclusion_projection`, and package the full
   placed homotopy equivalence `capSlideEquiv ext` with its explicit contracting homotopy.

2. **Point-braid `frontPaste` versus `backPaste` Koszul sign at `h = -2` (`KoszulStacking`).**
   In the 2-over-2 slide of `(0^+, 2^-)` across `(1^+, 3^-)`, `frontPaste` and `backPaste` swap
   the two disjoint positive crossings `(0^+ over 1^+)` and `(2^- over 3^-)`. At the unique
   `h = -2` vertex `(false, false)`, the unsigned swap fails the chain-map equation whenever `2`
   is invertible and the saddle is nonzero, whereas the Koszul sign `(-1)^{(-1)(-1)} = -1`
   (F l.1283) gives an explicit chain isomorphism.

3. **Stacked `cap ∘ cup` circle slide across balanced wires (`BalancedCircleSlide`).**
   Composing parallel R2 insertion on the left arc of a closed circle `cap ∘ cup` with
   antiparallel R2 removal on its right arc across a single wire gives the wire-independent
   off-diagonal pigment-flip matrix `circleSlideMat`, reflecting BHPW checkerboard parity.
   Across the two balanced wires `(1, 3)`, the stacked composite squares to `+1` (`circleSlideMat`).

4. **Cobordism cap/saddle naturality (`MM15Diamond`) and bar-length-one homotopy (`BarLengthOne`).**
   For the cobordism arrow creating the `(0, 2)` cap (`saddle : twoArcs ⟶ swapArcs`), sliding
   then applying the saddle (`pathL`) is nonzero at `h = -1`, whereas applying the saddle then
   sliding via R2 (`pathR`) vanishes outside `h = 0`, so strict naturality fails (`pathL ≠ pathR`).
   We construct the explicit degree-`-1` chain homotopy `mm15HomotopyMatrix` (`-hB` at
   `(true, false) → (false, false)` and `sD ≫ γ₂` at `(true, true) → (true, false)`), verify
   `Cx.Homotopic pathL pathR` and the underlying 4-dot `gl₂` foam identity, and prove in
   `DGCat.BarHigher` that length-`1` chain-map coherence is equivalent to this homotopy equation
   and telescopes under `BarHigher.subst`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Spikes.S5

open CategoryTheory Equiv
open ExoticS4.Gl2
open ExoticS4.Gl2.Tangle

/-! ## 1. Six-position cap/two-wire naturality in `gl₂` with a retained exterior -/

namespace CapTwoWireGl2

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Incoming-end permutation gluing the cap leg between the wire-`1` box and the wire-`3` box. -/
def sixPosPerm : Perm (Bool ⊕ Bool) := Equiv.swap (.inl true) (.inr false)

/-- Retain three open cuts (`6` boundary endpoints: cap `(0, 2)` and wires `(1, 4)`, `(3, 5)`),
closing the internal junction `.inl true` between the two R2 boxes. -/
def sixPosEmb : Fin 3 ↪ Bool ⊕ Bool :=
  ⟨![.inl false, .inr false, .inr true], by decide⟩

/-- Assemble the wire-`1` local diagram `D₁`, the wire-`3` local diagram `D₂`, and an arbitrary
retained exterior diagram `ext`. -/
def capTwoWirePair {E : Type} (D₁ D₂ : Diagram P k Bool) (ext : Diagram P k E) :
    Diagram P k (Fin 3 ⊕ E) :=
  .tensor (.close sixPosEmb (.reglue sixPosPerm (.tensor D₁ D₂))) ext

/-- Placement context for the inner wire (`3 → 5`, parallel to the cap turnback), retaining the
outer wire diagram `D₁` and exterior `ext`. -/
def innerWireContext {E : Type} (D₁ : Diagram P k Bool) (ext : Diagram P k E) :
    DiagramContext P k Bool (Fin 3 ⊕ E) :=
  .left (.close sixPosEmb (.reglue sixPosPerm (.right D₁ .hole))) ext

/-- Placement context for the outer wire (`1 → 4`, antiparallel to the cap turnback), retaining
the inner wire diagram `D₂` and exterior `ext`. -/
def outerWireContext {E : Type} (D₂ : Diagram P k Bool) (ext : Diagram P k E) :
    DiagramContext P k Bool (Fin 3 ⊕ E) :=
  .left (.close sixPosEmb (.reglue sixPosPerm (.left .hole D₂))) ext

/-- LHS of cap naturality: flat cap on `(0, 2)` alongside the two straight balanced wires
`(1, 4)` and `(3, 5)`, tensored with the retained exterior `ext`. -/
def lhsCapTwoWires {E : Type} (ext : Diagram P k E) : Diagram P k (Fin 3 ⊕ E) :=
  capTwoWirePair ReidemeisterDiagram.r2Strands ReidemeisterDiagram.r2Strands ext

/-- Intermediate interleaved routing of PR #108 (`CapAndTwoWires`): the `(0, 2)` cap crosses
wire `1` (`antiparallelBigon`) and is disjoint from wire `3`, with retained exterior `ext`. -/
def interleavedCapTwoWires {E : Type} (ext : Diagram P k E) : Diagram P k (Fin 3 ⊕ E) :=
  capTwoWirePair ReidemeisterDiagram.antiparallelBigon ReidemeisterDiagram.r2Strands ext

/-- RHS of cap naturality: `(0, 2)` slid across both balanced wires `(1, 3)` (`antiparallelBigon`
on wire `1^+` and `parallelBigon` on wire `3^-`) and capped, with retained exterior `ext`. -/
def rhsSlidCapTwoWires {E : Type} (ext : Diagram P k E) : Diagram P k (Fin 3 ⊕ E) :=
  capTwoWirePair ReidemeisterDiagram.antiparallelBigon ReidemeisterDiagram.parallelBigon ext

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Active crossing counts: `0` on the LHS, `2` at the interleaved midpoint, `4` on the RHS. -/
theorem crossing_counts {E : Type} (ext : Diagram P k E) :
    ((lhsCapTwoWires ext).crossings,
      (interleavedCapTwoWires ext).crossings,
      (rhsSlidCapTwoWires ext).crossings) =
      (ext.crossings, 2 + ext.crossings, 4 + ext.crossings) := by
  simp [lhsCapTwoWires, interleavedCapTwoWires, rhsSlidCapTwoWires, capTwoWirePair,
    ReidemeisterDiagram.r2Strands, ReidemeisterDiagram.antiparallelBigon,
    ReidemeisterDiagram.parallelBigon, Diagram.compose, Diagram.crossings]

/-- On a crossingless exterior, the LHS, midpoint, and RHS have `1`, `4`, and `16` cube vertices. -/
theorem cube_cardinalities {E : Type} (X : FoamCat P k E) :
    (Fintype.card (lhsCapTwoWires (.flat X)).complex.X.ι,
      Fintype.card (interleavedCapTwoWires (.flat X)).complex.X.ι,
      Fintype.card (rhsSlidCapTwoWires (.flat X)).complex.X.ι) = (1, 4, 16) :=
  show (Fintype.card ((Unit × Unit) × Unit),
    Fintype.card (((Bool × Bool) × Unit) × Unit),
    Fintype.card (((Bool × Bool) × (Bool × Bool)) × Unit)) = (1, 4, 16) from by decide

/-- Homological degrees on the RHS 16-vertex cube span `-2` to `+2`, with the unique surviving
all-matching vertex `((false, true), (true, false))` in degree `0`. -/
theorem rhs_extreme_and_survivor_degrees {E : Type} (X : FoamCat P k E) :
    ((rhsSlidCapTwoWires (.flat X)).complex.deg (((false, false), (false, false)), ()),
      (rhsSlidCapTwoWires (.flat X)).complex.deg (((false, true), (true, false)), ()),
      (rhsSlidCapTwoWires (.flat X)).complex.deg (((true, true), (true, true)), ()),
      (lhsCapTwoWires (.flat X)).complex.deg (((), ()), ())) = (-2, 0, 2, 0) := rfl

/-- Step 1 of the cap-naturality movie: placed parallel R2 removal pulling the cap off wire `3`. -/
def removeInnerWireMap {E : Type} (ext : Diagram P k E) :
    (rhsSlidCapTwoWires ext).complex ⟶ (interleavedCapTwoWires ext).complex :=
  (innerWireContext ReidemeisterDiagram.antiparallelBigon ext).map
    (X := ReidemeisterDiagram.parallelBigon) (Y := ReidemeisterDiagram.r2Strands)
    FoamCat.RII.Parallel.projection

/-- Step 2 of the cap-naturality movie: placed antiparallel R2 removal pulling the cap off
wire `1`. -/
def removeOuterWireMap {E : Type} (ext : Diagram P k E) :
    (interleavedCapTwoWires ext).complex ⟶ (lhsCapTwoWires ext).complex :=
  (outerWireContext ReidemeisterDiagram.r2Strands ext).map
    (X := ReidemeisterDiagram.antiparallelBigon) (Y := ReidemeisterDiagram.r2Strands)
    FoamCat.RII.antiparallelProjection

/-- Reverse step 2: placed antiparallel R2 insertion pushing the cap across wire `1`. -/
def insertOuterWireMap {E : Type} (ext : Diagram P k E) :
    (lhsCapTwoWires ext).complex ⟶ (interleavedCapTwoWires ext).complex :=
  (outerWireContext ReidemeisterDiagram.r2Strands ext).map
    (X := ReidemeisterDiagram.r2Strands) (Y := ReidemeisterDiagram.antiparallelBigon)
    FoamCat.RII.antiparallelInclusion

/-- Reverse step 1: placed parallel R2 insertion pushing the cap across wire `3`. -/
def insertInnerWireMap {E : Type} (ext : Diagram P k E) :
    (interleavedCapTwoWires ext).complex ⟶ (rhsSlidCapTwoWires ext).complex :=
  (innerWireContext ReidemeisterDiagram.antiparallelBigon ext).map
    (X := ReidemeisterDiagram.r2Strands) (Y := ReidemeisterDiagram.parallelBigon)
    FoamCat.RII.Parallel.inclusion

/-- Full forward cap-naturality comparison `RHS ⟶ LHS` with retained exterior `ext`. -/
def capSlideProjection {E : Type} (ext : Diagram P k E) :
    (rhsSlidCapTwoWires ext).complex ⟶ (lhsCapTwoWires ext).complex :=
  removeInnerWireMap ext ≫ removeOuterWireMap ext

/-- Full backward cap-naturality comparison `LHS ⟶ RHS` with retained exterior `ext`. -/
def capSlideInclusion {E : Type} (ext : Diagram P k E) :
    (lhsCapTwoWires ext).complex ⟶ (rhsSlidCapTwoWires ext).complex :=
  insertOuterWireMap ext ≫ insertInnerWireMap ext

/-- Pushing the `(0, 2)` cap across both balanced wires `(1, 3)` and pulling it back is the
exact identity chain map on the LHS complex, for every retained exterior `ext`. -/
theorem capSlideInclusion_projection {E : Type} (ext : Diagram P k E) :
    capSlideInclusion ext ≫ capSlideProjection ext = 𝟙 (lhsCapTwoWires ext).complex := by
  unfold capSlideInclusion capSlideProjection
  have h_inner : insertInnerWireMap ext ≫ removeInnerWireMap ext =
      𝟙 (interleavedCapTwoWires ext).complex := by
    calc
      insertInnerWireMap ext ≫ removeInnerWireMap ext
        = (innerWireContext ReidemeisterDiagram.antiparallelBigon ext).map
            (X := ReidemeisterDiagram.r2Strands) (Y := ReidemeisterDiagram.r2Strands)
            (FoamCat.RII.Parallel.inclusion ≫ FoamCat.RII.Parallel.projection) :=
          (DiagramContext.map_comp (X := ReidemeisterDiagram.r2Strands)
            (Y := ReidemeisterDiagram.parallelBigon) (Z := ReidemeisterDiagram.r2Strands)
            (innerWireContext ReidemeisterDiagram.antiparallelBigon ext) _ _).symm
      _ = (innerWireContext ReidemeisterDiagram.antiparallelBigon ext).map
            (𝟙 (ReidemeisterDiagram.r2Strands (P := P) (k := k)).complex) :=
          congrArg (fun φ : ReidemeisterDiagram.r2Strands.complex ⟶
            ReidemeisterDiagram.r2Strands.complex =>
            (innerWireContext ReidemeisterDiagram.antiparallelBigon ext).map φ)
            FoamCat.RII.Parallel.inclusion_projection
      _ = 𝟙 (interleavedCapTwoWires ext).complex := DiagramContext.map_id _ _
  have h_outer : insertOuterWireMap ext ≫ removeOuterWireMap ext =
      𝟙 (lhsCapTwoWires ext).complex := by
    calc
      insertOuterWireMap ext ≫ removeOuterWireMap ext
        = (outerWireContext ReidemeisterDiagram.r2Strands ext).map
            (X := ReidemeisterDiagram.r2Strands) (Y := ReidemeisterDiagram.r2Strands)
            (FoamCat.RII.antiparallelInclusion ≫ FoamCat.RII.antiparallelProjection) :=
          (DiagramContext.map_comp (X := ReidemeisterDiagram.r2Strands)
            (Y := ReidemeisterDiagram.antiparallelBigon) (Z := ReidemeisterDiagram.r2Strands)
            (outerWireContext ReidemeisterDiagram.r2Strands ext) _ _).symm
      _ = (outerWireContext ReidemeisterDiagram.r2Strands ext).map
            (𝟙 (ReidemeisterDiagram.r2Strands (P := P) (k := k)).complex) :=
          congrArg (fun φ : ReidemeisterDiagram.r2Strands.complex ⟶
            ReidemeisterDiagram.r2Strands.complex =>
            (outerWireContext ReidemeisterDiagram.r2Strands ext).map φ)
            FoamCat.RII.antiparallelInclusion_projection
      _ = 𝟙 (lhsCapTwoWires ext).complex := DiagramContext.map_id _ _
  calc
    (insertOuterWireMap ext ≫ insertInnerWireMap ext) ≫
        (removeInnerWireMap ext ≫ removeOuterWireMap ext)
      = insertOuterWireMap ext ≫ (insertInnerWireMap ext ≫ removeInnerWireMap ext) ≫
          removeOuterWireMap ext := by simp only [Category.assoc]
    _ = insertOuterWireMap ext ≫ 𝟙 _ ≫ removeOuterWireMap ext := by rw [h_inner]
    _ = insertOuterWireMap ext ≫ removeOuterWireMap ext := by simp only [Category.id_comp]
    _ = 𝟙 (lhsCapTwoWires ext).complex := h_outer

/-- Complete placed homotopy equivalence between the slid 4-crossing cap/two-wire RHS complex
and the uncrossed LHS complex, retaining any exterior `ext`. -/
def capSlideEquiv {E : Type} (ext : Diagram P k E) :
    Cx.HEquiv (rhsSlidCapTwoWires ext).complex (lhsCapTwoWires ext).complex :=
  ((innerWireContext ReidemeisterDiagram.antiparallelBigon ext).mapHEquiv
    (X := ReidemeisterDiagram.parallelBigon) (Y := ReidemeisterDiagram.r2Strands)
    FoamCat.RII.Parallel.equiv).trans
    ((outerWireContext ReidemeisterDiagram.r2Strands ext).mapHEquiv
      (X := ReidemeisterDiagram.antiparallelBigon) (Y := ReidemeisterDiagram.r2Strands)
      FoamCat.antiparallelEquiv)

end CapTwoWireGl2

/-! ## 2. Point-braid `frontPaste` versus `backPaste`: Koszul `-1` sign at `h = -2` -/

namespace KoszulStacking

variable {A₁ A₂ B : Type*} [Category A₁] [Category A₂] [Category B]
  [Preadditive A₁] [Preadditive A₂] [Preadditive B]

/-- Abbreviation for the `4`-vertex matrix object of two `(-1, 0)`-graded 2-term complexes. -/
abbrev twoTermPairObj (T : Pairing A₁ A₂ B) {X₁ Y₁ : A₁} {X₂ Y₂ : A₂}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) : Mat_ B :=
  (T.tensor (Cx.twoTerm f₁ (-1)) (Cx.twoTerm f₂ (-1))).X

/-- Unsigned swap of the four cube vertices of two positive crossings `(X₁ ⟶ Y₁)` and
`(X₂ ⟶ Y₂)` in degrees `-1, 0`. -/
def unsignedSwapMatrix (T₁₂ : Pairing A₁ A₂ B) (T₂₁ : Pairing A₂ A₁ B)
    {X₁ Y₁ : A₁} {X₂ Y₂ : A₂} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (swapObj : ∀ (U : A₁) (V : A₂), T₁₂.obj U V ≅ T₂₁.obj V U) :
    Mat_.Hom (twoTermPairObj T₁₂ f₁ f₂) (twoTermPairObj T₂₁ f₂ f₁)
  | (false, false), (false, false) => (swapObj X₁ X₂).hom
  | (true, false), (false, true) => (swapObj Y₁ X₂).hom
  | (false, true), (true, false) => (swapObj X₁ Y₂).hom
  | (true, true), (true, true) => (swapObj Y₁ Y₂).hom
  | _, _ => 0

/-- Koszul-signed swap: at `(false, false)` (`h = -2`), `(-1)^{(-1)(-1)} = -1` (F l.1283). -/
def koszulSwapMatrix (T₁₂ : Pairing A₁ A₂ B) (T₂₁ : Pairing A₂ A₁ B)
    {X₁ Y₁ : A₁} {X₂ Y₂ : A₂} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (swapObj : ∀ (U : A₁) (V : A₂), T₁₂.obj U V ≅ T₂₁.obj V U) :
    Mat_.Hom (twoTermPairObj T₁₂ f₁ f₂) (twoTermPairObj T₂₁ f₂ f₁)
  | (false, false), (false, false) => -(swapObj X₁ X₂).hom
  | (true, false), (false, true) => (swapObj Y₁ X₂).hom
  | (false, true), (true, false) => (swapObj X₁ Y₂).hom
  | (true, true), (true, true) => (swapObj Y₁ Y₂).hom
  | _, _ => 0

/-- Inverse Koszul-signed swap, with `-1` at `(false, false)`. -/
def koszulSwapInvMatrix (T₁₂ : Pairing A₁ A₂ B) (T₂₁ : Pairing A₂ A₁ B)
    {X₁ Y₁ : A₁} {X₂ Y₂ : A₂} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (swapObj : ∀ (U : A₁) (V : A₂), T₁₂.obj U V ≅ T₂₁.obj V U) :
    Mat_.Hom (twoTermPairObj T₂₁ f₂ f₁) (twoTermPairObj T₁₂ f₁ f₂)
  | (false, false), (false, false) => -(swapObj X₁ X₂).inv
  | (false, true), (true, false) => (swapObj Y₁ X₂).inv
  | (true, false), (false, true) => (swapObj X₁ Y₂).inv
  | (true, true), (true, true) => (swapObj Y₁ Y₂).inv
  | _, _ => 0

/-- Explicit matrix entries of the tensor-product differential on two `(-1, 0)`-graded 2-term
complexes, exhibiting the Koszul `-1` sign on `(false, false) → (false, true)`. -/
def twoTermTensorD (T : Pairing A₁ A₂ B) {X₁ Y₁ : A₁} {X₂ Y₂ : A₂}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    Mat_.Hom (twoTermPairObj T f₁ f₂) (twoTermPairObj T f₁ f₂)
  | (false, false), (true, false) => T.map f₁ (𝟙 X₂)
  | (false, false), (false, true) => -T.map (𝟙 X₁) f₂
  | (false, true), (true, true) => T.map f₁ (𝟙 Y₂)
  | (true, false), (true, true) => T.map (𝟙 Y₁) f₂
  | _, _ => 0

theorem pairing_tensor_d_apply (T : Pairing A₁ A₂ B) (K : Cx A₁) (L : Cx A₂)
    (p q : K.X.ι × L.X.ι) :
    ((T.tensor K L).d : Mat_.Hom _ _) p q =
      T.map ((K.d : Mat_.Hom _ _) p.1 q.1) ((𝟙 L.X : Mat_.Hom _ _) p.2 q.2) +
        T.map ((K.sgn : Mat_.Hom _ _) p.1 q.1) ((L.d : Mat_.Hom _ _) p.2 q.2) := rfl

private theorem twoTerm_sgn_false {X Y : A₁} (f : X ⟶ Y) (q : Bool) :
    ((Cx.twoTerm f (-1)).sgn : Mat_.Hom _ _) false q =
      -((𝟙 (Cx.twoTermX X Y) : Mat_.Hom _ _) false q) := by
  change ((-1 : ℤ).negOnePow : ℤˣ) • (𝟙 (Cx.twoTermX X Y) : Mat_.Hom _ _) false q = _
  rw [show (-1 : ℤ).negOnePow = -1 by decide, Units.smul_def, Units.val_neg, Units.val_one,
    neg_one_zsmul]

private theorem twoTerm_sgn_true {X Y : A₁} (f : X ⟶ Y) (q : Bool) :
    ((Cx.twoTerm f (-1)).sgn : Mat_.Hom _ _) true q =
      (𝟙 (Cx.twoTermX X Y) : Mat_.Hom _ _) true q := by
  change (((-1 : ℤ) + 1).negOnePow : ℤˣ) • (𝟙 (Cx.twoTermX X Y) : Mat_.Hom _ _) true q = _
  rw [show ((-1 : ℤ) + 1).negOnePow = 1 by decide, one_smul]

theorem tensor_twoTerm_d_eq (T : Pairing A₁ A₂ B) {X₁ Y₁ : A₁} {X₂ Y₂ : A₂}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (p q : Bool × Bool) :
    ((T.tensor (Cx.twoTerm f₁ (-1)) (Cx.twoTerm f₂ (-1))).d :
        Mat_.Hom (twoTermPairObj T f₁ f₂) (twoTermPairObj T f₁ f₂)) p q =
      twoTermTensorD T f₁ f₂ p q := by
  refine (pairing_tensor_d_apply T (Cx.twoTerm f₁ (-1)) (Cx.twoTerm f₂ (-1)) p q).trans ?_
  have hid₁_ff : (𝟙 (Cx.twoTermX X₁ Y₁) : Mat_.Hom _ _) false false = 𝟙 X₁ :=
    Mat_.id_apply_self (Cx.twoTermX X₁ Y₁) false
  have hid₁_tt : (𝟙 (Cx.twoTermX X₁ Y₁) : Mat_.Hom _ _) true true = 𝟙 Y₁ :=
    Mat_.id_apply_self (Cx.twoTermX X₁ Y₁) true
  have hid₁_ft : (𝟙 (Cx.twoTermX X₁ Y₁) : Mat_.Hom _ _) false true = 0 :=
    Mat_.id_apply_of_ne (Cx.twoTermX X₁ Y₁) false true Bool.false_ne_true
  have hid₁_tf : (𝟙 (Cx.twoTermX X₁ Y₁) : Mat_.Hom _ _) true false = 0 :=
    Mat_.id_apply_of_ne (Cx.twoTermX X₁ Y₁) true false Bool.false_ne_true.symm
  have hid₂_ff : (𝟙 (Cx.twoTerm f₂ (-1)).X : Mat_.Hom _ _) false false = 𝟙 X₂ :=
    Mat_.id_apply_self (Cx.twoTermX X₂ Y₂) false
  have hid₂_tt : (𝟙 (Cx.twoTerm f₂ (-1)).X : Mat_.Hom _ _) true true = 𝟙 Y₂ :=
    Mat_.id_apply_self (Cx.twoTermX X₂ Y₂) true
  have hid₂_ft : (𝟙 (Cx.twoTerm f₂ (-1)).X : Mat_.Hom _ _) false true = 0 :=
    Mat_.id_apply_of_ne (Cx.twoTermX X₂ Y₂) false true Bool.false_ne_true
  have hid₂_tf : (𝟙 (Cx.twoTerm f₂ (-1)).X : Mat_.Hom _ _) true false = 0 :=
    Mat_.id_apply_of_ne (Cx.twoTermX X₂ Y₂) true false Bool.false_ne_true.symm
  rcases p with ⟨(_ | _), (_ | _)⟩ <;> rcases q with ⟨(_ | _), (_ | _)⟩ <;>
    dsimp only [twoTermTensorD] <;>
    rw [show ((Cx.twoTerm f₁ (-1)).d : Mat_.Hom _ _) _ _ = Cx.twoTermD f₁ _ _ from rfl,
      show ((Cx.twoTerm f₂ (-1)).d : Mat_.Hom _ _) _ _ = Cx.twoTermD f₂ _ _ from rfl] <;>
    dsimp only [Cx.twoTermD] <;>
    simp only [twoTerm_sgn_false, twoTerm_sgn_true,
      hid₁_ff, hid₁_tt, hid₁_ft, hid₁_tf, hid₂_ff, hid₂_tt, hid₂_ft, hid₂_tf,
      neg_zero, Pairing.map_zero_left, Pairing.map_zero_right, Pairing.map_neg_left,
      add_zero, zero_add]

/-- At `(false, false) → (false, true)` (`h = -2 → -1`), the unsigned swap fails the chain-map
equation by `2 • (T₁₂.map f₁ (𝟙 X₂) ≫ (swapObj Y₁ X₂).hom)`. -/
theorem unsignedSwap_defect (T₁₂ : Pairing A₁ A₂ B) (T₂₁ : Pairing A₂ A₁ B)
    {X₁ Y₁ : A₁} {X₂ Y₂ : A₂} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (swapObj : ∀ (U : A₁) (V : A₂), T₁₂.obj U V ≅ T₂₁.obj V U)
    (hswap : ∀ {U U' : A₁} {V V' : A₂} (g₁ : U ⟶ U') (g₂ : V ⟶ V'),
      (swapObj U V).hom ≫ T₂₁.map g₂ g₁ = T₁₂.map g₁ g₂ ≫ (swapObj U' V').hom) :
    (((T₁₂.tensor (Cx.twoTerm f₁ (-1)) (Cx.twoTerm f₂ (-1))).d ≫
        unsignedSwapMatrix T₁₂ T₂₁ f₁ f₂ swapObj -
      unsignedSwapMatrix T₁₂ T₂₁ f₁ f₂ swapObj ≫
        (T₂₁.tensor (Cx.twoTerm f₂ (-1)) (Cx.twoTerm f₁ (-1))).d :
        Mat_.Hom (twoTermPairObj T₁₂ f₁ f₂) (twoTermPairObj T₂₁ f₂ f₁))
        (false, false) (false, true)) =
      (T₁₂.map f₁ (𝟙 X₂) ≫ (swapObj Y₁ X₂).hom) +
        (T₁₂.map f₁ (𝟙 X₂) ≫ (swapObj Y₁ X₂).hom) := by
  change (∑ r : Bool × Bool,
      ((T₁₂.tensor (Cx.twoTerm f₁ (-1)) (Cx.twoTerm f₂ (-1))).d :
        Mat_.Hom (twoTermPairObj T₁₂ f₁ f₂) _) (false, false) r ≫
        unsignedSwapMatrix T₁₂ T₂₁ f₁ f₂ swapObj r (false, true)) -
    (∑ r : Bool × Bool,
      unsignedSwapMatrix T₁₂ T₂₁ f₁ f₂ swapObj (false, false) r ≫
        ((T₂₁.tensor (Cx.twoTerm f₂ (-1)) (Cx.twoTerm f₁ (-1))).d :
          Mat_.Hom (twoTermPairObj T₂₁ f₂ f₁) _) r (false, true)) = _
  simp_rw [tensor_twoTerm_d_eq]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  dsimp only [unsignedSwapMatrix, twoTermTensorD, twoTermPairObj, Pairing.tensor, Pairing.matObj,
    Cx.twoTerm, Cx.twoTermX, Bool.cond_true, Bool.cond_false]
  simp [Preadditive.comp_neg, hswap f₁ (𝟙 X₂), sub_neg_eq_add]

/-- The Koszul-signed swap is an exact chain isomorphism between the two crossing orders. -/
def koszulSwapIso (T₁₂ : Pairing A₁ A₂ B) (T₂₁ : Pairing A₂ A₁ B)
    {X₁ Y₁ : A₁} {X₂ Y₂ : A₂} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (swapObj : ∀ (U : A₁) (V : A₂), T₁₂.obj U V ≅ T₂₁.obj V U)
    (hswap : ∀ {U U' : A₁} {V V' : A₂} (g₁ : U ⟶ U') (g₂ : V ⟶ V'),
      (swapObj U V).hom ≫ T₂₁.map g₂ g₁ = T₁₂.map g₁ g₂ ≫ (swapObj U' V').hom) :
    T₁₂.tensor (Cx.twoTerm f₁ (-1)) (Cx.twoTerm f₂ (-1)) ≅
      T₂₁.tensor (Cx.twoTerm f₂ (-1)) (Cx.twoTerm f₁ (-1)) where
  hom :=
    { f := koszulSwapMatrix T₁₂ T₂₁ f₁ f₂ swapObj
      deg := by
        rintro ⟨(_ | _), (_ | _)⟩ ⟨(_ | _), (_ | _)⟩ h <;>
          first | rfl | exact (h rfl).elim
      comm := by
        refine Mat_.hom_ext _ _ fun (p : Bool × Bool) (q : Bool × Bool) => ?_
        change (∑ r : Bool × Bool,
            ((T₁₂.tensor (Cx.twoTerm f₁ (-1)) (Cx.twoTerm f₂ (-1))).d :
              Mat_.Hom (twoTermPairObj T₁₂ f₁ f₂) _) p r ≫
              koszulSwapMatrix T₁₂ T₂₁ f₁ f₂ swapObj r q) =
          ∑ r : Bool × Bool,
            koszulSwapMatrix T₁₂ T₂₁ f₁ f₂ swapObj p r ≫
              ((T₂₁.tensor (Cx.twoTerm f₂ (-1)) (Cx.twoTerm f₁ (-1))).d :
                Mat_.Hom (twoTermPairObj T₂₁ f₂ f₁) _) r q
        simp_rw [tensor_twoTerm_d_eq]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp only [Fintype.sum_bool]
        rcases p with ⟨(_ | _), (_ | _)⟩ <;> rcases q with ⟨(_ | _), (_ | _)⟩ <;>
          dsimp only [koszulSwapMatrix, twoTermTensorD, twoTermPairObj, Pairing.tensor,
            Pairing.matObj, Cx.twoTerm, Cx.twoTermX, Bool.cond_true, Bool.cond_false] <;>
          simp [Preadditive.neg_comp, Preadditive.comp_neg, hswap] }
  inv :=
    { f := koszulSwapInvMatrix T₁₂ T₂₁ f₁ f₂ swapObj
      deg := by
        rintro ⟨(_ | _), (_ | _)⟩ ⟨(_ | _), (_ | _)⟩ h <;>
          first | rfl | exact (h rfl).elim
      comm := by
        refine Mat_.hom_ext _ _ fun (p : Bool × Bool) (q : Bool × Bool) => ?_
        change (∑ r : Bool × Bool,
            ((T₂₁.tensor (Cx.twoTerm f₂ (-1)) (Cx.twoTerm f₁ (-1))).d :
              Mat_.Hom (twoTermPairObj T₂₁ f₂ f₁) _) p r ≫
              koszulSwapInvMatrix T₁₂ T₂₁ f₁ f₂ swapObj r q) =
          ∑ r : Bool × Bool,
            koszulSwapInvMatrix T₁₂ T₂₁ f₁ f₂ swapObj p r ≫
              ((T₁₂.tensor (Cx.twoTerm f₁ (-1)) (Cx.twoTerm f₂ (-1))).d :
                Mat_.Hom (twoTermPairObj T₁₂ f₁ f₂) _) r q
        simp_rw [tensor_twoTerm_d_eq]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp only [Fintype.sum_bool]
        have hinv : ∀ {U U' : A₁} {V V' : A₂} (g₁ : U ⟶ U') (g₂ : V ⟶ V'),
            T₂₁.map g₂ g₁ ≫ (swapObj U' V').inv = (swapObj U V).inv ≫ T₁₂.map g₁ g₂ :=
          fun g₁ g₂ => by
            rw [← Category.id_comp (T₂₁.map g₂ g₁ ≫ _), ← (swapObj _ _).inv_hom_id,
              Category.assoc, ← Category.assoc (swapObj _ _).hom, hswap g₁ g₂,
              Category.assoc, (swapObj _ _).hom_inv_id, Category.comp_id]
        rcases p with ⟨(_ | _), (_ | _)⟩ <;> rcases q with ⟨(_ | _), (_ | _)⟩ <;>
          dsimp only [koszulSwapInvMatrix, twoTermTensorD, twoTermPairObj, Pairing.tensor,
            Pairing.matObj, Cx.twoTerm, Cx.twoTermX, Bool.cond_true, Bool.cond_false] <;>
          simp [Preadditive.neg_comp, Preadditive.comp_neg, hinv] }
  hom_inv_id := by
    apply Cx.hom_ext
    simp only [Cx.comp_f, Cx.id_f]
    let M₁₂ := twoTermPairObj T₁₂ f₁ f₂
    refine Mat_.hom_ext _ _ fun (p : M₁₂.ι) (q : M₁₂.ι) => ?_
    change (∑ r : Bool × Bool,
        koszulSwapMatrix T₁₂ T₂₁ f₁ f₂ swapObj p r ≫
          koszulSwapInvMatrix T₁₂ T₂₁ f₁ f₂ swapObj r q) =
      (𝟙 M₁₂ : Mat_.Hom M₁₂ M₁₂) p q
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    by_cases hpq : p = q
    · subst hpq
      rw [Mat_.id_apply_self M₁₂ p]
      rcases p with ⟨(_ | _), (_ | _)⟩ <;>
        dsimp only [M₁₂, twoTermPairObj, Pairing.tensor, Pairing.matObj, Cx.twoTerm, Cx.twoTermX,
          Bool.cond_true, Bool.cond_false, koszulSwapMatrix, koszulSwapInvMatrix] <;>
        simp
    · rw [Mat_.id_apply_of_ne M₁₂ p q hpq]
      rcases p with ⟨(_ | _), (_ | _)⟩ <;> rcases q with ⟨(_ | _), (_ | _)⟩ <;>
        first
        | exact (hpq rfl).elim
        | (dsimp only [koszulSwapMatrix, koszulSwapInvMatrix]; simp)
  inv_hom_id := by
    apply Cx.hom_ext
    simp only [Cx.comp_f, Cx.id_f]
    let M₂₁ := twoTermPairObj T₂₁ f₂ f₁
    refine Mat_.hom_ext _ _ fun (p : M₂₁.ι) (q : M₂₁.ι) => ?_
    change (∑ r : Bool × Bool,
        koszulSwapInvMatrix T₁₂ T₂₁ f₁ f₂ swapObj p r ≫
          koszulSwapMatrix T₁₂ T₂₁ f₁ f₂ swapObj r q) =
      (𝟙 M₂₁ : Mat_.Hom M₂₁ M₂₁) p q
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    by_cases hpq : p = q
    · subst hpq
      rw [Mat_.id_apply_self M₂₁ p]
      rcases p with ⟨(_ | _), (_ | _)⟩ <;>
        dsimp only [M₂₁, twoTermPairObj, Pairing.tensor, Pairing.matObj, Cx.twoTerm, Cx.twoTermX,
          Bool.cond_true, Bool.cond_false, koszulSwapMatrix, koszulSwapInvMatrix] <;>
        simp
    · rw [Mat_.id_apply_of_ne M₂₁ p q hpq]
      rcases p with ⟨(_ | _), (_ | _)⟩ <;> rcases q with ⟨(_ | _), (_ | _)⟩ <;>
        first
        | exact (hpq rfl).elim
        | (dsimp only [koszulSwapMatrix, koszulSwapInvMatrix]; simp)

end KoszulStacking

/-! ## 3. Stacked `cap ∘ cup` circle slide: single-wire flip versus balanced two-wire `+1` -/

namespace BalancedCircleSlide

variable {R : Type*} [CommRing R]

/-- The `2 × 2` circle-pigment transition matrix obtained by composing parallel R2 insertion
on the left arc of `cap ∘ cup` with antiparallel R2 removal on its right arc across a wire of
pigment `s`. -/
def circleSlideMat (P : Pigments R) (s : Bool) : Matrix Bool Bool R :=
  fun u v => Web.chi (v = s) * (((P.r u)⁻¹ : Rˣ) : R) * (P.r s : R) -
    Web.chi (u = s) * (P.r s : R) * (((P.r v)⁻¹ : Rˣ) : R)

/-- Diagonal entries vanish: sliding a closed circle across a single strand in the BHPW shaded
model flips the region parity and never preserves the circle's shaded pigment. -/
theorem circleSlideMat_diag_zero (P : Pigments R) (s u : Bool) :
    circleSlideMat P s u u = 0 := by
  simp only [circleSlideMat]
  ring

/-- Because `r_true² + r_false² = 0`, `circleSlideMat P s` is independent of the wire pigment `s`
and equals the off-diagonal pigment-flip matrix. -/
theorem circleSlideMat_eq_offDiag (P : Pigments R) (s u v : Bool) :
    circleSlideMat P s u v =
      Web.chi (u = !v) * (P.r (!u) : R) * (((P.r u)⁻¹ : Rˣ) : R) := by
  by_cases huv : u = v
  · subst huv
    rw [circleSlideMat_diag_zero]
    cases u <;> simp [Web.chi]
  · have hsq := P.sq_add_sq
    have h0 : (P.r false : R) * (((P.r false)⁻¹ : Rˣ) : R) = 1 := Units.mul_inv (P.r false)
    have h1 : (P.r true : R) * (((P.r true)⁻¹ : Rˣ) : R) = 1 := Units.mul_inv (P.r true)
    cases s <;> cases u <;> cases v
    · exact (huv rfl).elim
    · simp only [circleSlideMat, Web.chi, Bool.not_true, Bool.not_false, ↓reduceIte,
        Bool.true_eq_false, one_mul, zero_mul, zero_sub]
      linear_combination -(((P.r false)⁻¹ : Rˣ) : R) * (((P.r true)⁻¹ : Rˣ) : R) * hsq +
        (P.r true : R) * (((P.r false)⁻¹ : Rˣ) : R) * h1 +
        (P.r false : R) * (((P.r true)⁻¹ : Rˣ) : R) * h0
    · simp [circleSlideMat, Web.chi]
      ring
    · exact (huv rfl).elim
    · exact (huv rfl).elim
    · simp [circleSlideMat, Web.chi]
      ring
    · simp only [circleSlideMat, Web.chi, Bool.not_true, Bool.not_false, ↓reduceIte,
        Bool.false_eq_true, one_mul, zero_mul, zero_sub]
      linear_combination -(((P.r false)⁻¹ : Rˣ) : R) * (((P.r true)⁻¹ : Rˣ) : R) * hsq +
        (P.r true : R) * (((P.r false)⁻¹ : Rˣ) : R) * h1 +
        (P.r false : R) * (((P.r true)⁻¹ : Rˣ) : R) * h0
    · exact (huv rfl).elim

/-- Over any nontrivial ring, the unbalanced single-wire circle slide is not the identity. -/
theorem circleSlideMat_ne_one [Nontrivial R] (P : Pigments R) (s : Bool) :
    circleSlideMat P s ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun h false) false
  rw [circleSlideMat_diag_zero, Matrix.one_apply_eq] at h00
  exact zero_ne_one h00

/-- Across the two balanced wires `(1, 3)` (for any wire pigments `s₁, s₂`), the stacked
`cap ∘ cup` slide composite squares to the exact `2 × 2` identity matrix `+1`. -/
theorem circleSlideMat_mul_eq_one (P : Pigments R) (s₁ s₂ : Bool) :
    circleSlideMat P s₁ * circleSlideMat P s₂ = 1 := by
  ext u w
  rw [Matrix.mul_apply, Fintype.sum_bool,
    circleSlideMat_eq_offDiag P s₁ u false, circleSlideMat_eq_offDiag P s₁ u true,
    circleSlideMat_eq_offDiag P s₂ false w, circleSlideMat_eq_offDiag P s₂ true w]
  have h0 : (P.r false : R) * (((P.r false)⁻¹ : Rˣ) : R) = 1 := Units.mul_inv (P.r false)
  have h1 : (P.r true : R) * (((P.r true)⁻¹ : Rˣ) : R) = 1 := Units.mul_inv (P.r true)
  cases u <;> cases w <;> simp [Web.chi]
  · linear_combination (P.r true : R) * (((P.r true)⁻¹ : Rˣ) : R) * h0 + h1
  · linear_combination (P.r false : R) * (((P.r false)⁻¹ : Rˣ) : R) * h1 + h0

end BalancedCircleSlide

/-! ## 4. Cobordism cap/saddle naturality (`MM15Diamond`) and `BarLengthOne` homotopy -/

namespace MM15Diamond

open Cx.RIIDiamond

variable {A : Type*} [Category A] [Preadditive A]

/-- Underlying matrix of the diagonal saddle map on 4-vertex diamonds. -/
def diagonalMatrix {U₁ B₁ V₁ D₁ U₂ B₂ V₂ D₂ : A}
    (sU : U₁ ⟶ U₂) (sB : B₁ ⟶ B₂) (sV : V₁ ⟶ V₂) (sD : D₁ ⟶ D₂) :
    obj U₁ B₁ V₁ D₁ ⟶ obj U₂ B₂ V₂ D₂ :=
  fun p q => match p, q with
    | (false, false), (false, false) => sU
    | (true, false), (true, false) => sB
    | (false, true), (false, true) => sV
    | (true, true), (true, true) => sD
    | _, _ => 0

/-- Diagonal chain map on 4-vertex diamonds (`slide` followed by `saddle` on all 4 vertices). -/
def diagonalHom {U₁ B₁ V₁ D₁ U₂ B₂ V₂ D₂ : A}
    (a₁ : U₁ ⟶ B₁) (b₁ : U₁ ⟶ V₁) (c₁ : B₁ ⟶ D₁) (d₁ : V₁ ⟶ D₁)
    (sq₁ : a₁ ≫ c₁ + b₁ ≫ d₁ = 0)
    (a₂ : U₂ ⟶ B₂) (b₂ : U₂ ⟶ V₂) (c₂ : B₂ ⟶ D₂) (d₂ : V₂ ⟶ D₂)
    (sq₂ : a₂ ≫ c₂ + b₂ ≫ d₂ = 0)
    (sU : U₁ ⟶ U₂) (sB : B₁ ⟶ B₂) (sV : V₁ ⟶ V₂) (sD : D₁ ⟶ D₂)
    (ha : a₁ ≫ sB = sU ≫ a₂) (hb : b₁ ≫ sV = sU ≫ b₂)
    (hc : c₁ ≫ sD = sB ≫ c₂) (hd : d₁ ≫ sD = sV ≫ d₂) :
    complex a₁ b₁ c₁ d₁ sq₁ ⟶ complex a₂ b₂ c₂ d₂ sq₂ where
  f := diagonalMatrix sU sB sV sD
  deg := by
    rintro ⟨(_ | _), (_ | _)⟩ ⟨(_ | _), (_ | _)⟩ h <;>
      first | rfl | exact (h rfl).elim
  comm := by
    refine Mat_.hom_ext _ _ fun p q => ?_
    change (∑ r : Bool × Bool, differential a₁ b₁ c₁ d₁ p r ≫ diagonalMatrix sU sB sV sD r q) =
      ∑ r : Bool × Bool, diagonalMatrix sU sB sV sD p r ≫ differential a₂ b₂ c₂ d₂ r q
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rcases p with ⟨(_ | _), (_ | _)⟩ <;> rcases q with ⟨(_ | _), (_ | _)⟩ <;>
      simp [differential, diagonalMatrix, ha, hb, hc, hd]

/-- Projection from `K₁` onto the 1-term crossingless middle object `Cx.single M 0`. -/
def middleProjMatrix {U₁ B₁ V₁ D₁ M : A} (pB : B₁ ⟶ M) (pV : V₁ ⟶ M) :
    obj U₁ B₁ V₁ D₁ ⟶ singleObj M :=
  fun p _ => match p with
    | (true, false) => pB
    | (false, true) => pV
    | _ => 0

/-- Path R of cap/saddle naturality: bottom saddle into the top-bigon diamond, followed by R2
projection to the 1-term crossingless complex `single M 0` and R2 inclusion into `K₂`. -/
def factoredSlideHom {U₁ B₁ V₁ D₁ U₂ B₂ V₂ D₂ M : A}
    (a₁ : U₁ ⟶ B₁) (b₁ : U₁ ⟶ V₁) (c₁ : B₁ ⟶ D₁) (d₁ : V₁ ⟶ D₁)
    (sq₁ : a₁ ≫ c₁ + b₁ ≫ d₁ = 0)
    (a₂ : U₂ ⟶ B₂) (b₂ : U₂ ⟶ V₂) (c₂ : B₂ ⟶ D₂) (d₂ : V₂ ⟶ D₂)
    (sq₂ : a₂ ≫ c₂ + b₂ ≫ d₂ = 0)
    (pB : B₁ ⟶ M) (pV : V₁ ⟶ M) (hp : a₁ ≫ pB + b₁ ≫ pV = 0)
    (iM : M ⟶ V₂) (γ₂ : D₂ ⟶ B₂) (hγ₂ : γ₂ ≫ c₂ = 𝟙 D₂) :
    complex a₁ b₁ c₁ d₁ sq₁ ⟶ complex a₂ b₂ c₂ d₂ sq₂ :=
  (show complex a₁ b₁ c₁ d₁ sq₁ ⟶ Cx.single M 0 from
    { f := middleProjMatrix pB pV
      deg := by
        rintro ⟨(_ | _), (_ | _)⟩ ⟨⟩ h <;> first | rfl | exact (h rfl).elim
      comm := by
        change differential a₁ b₁ c₁ d₁ ≫ middleProjMatrix pB pV =
          middleProjMatrix pB pV ≫ (0 : singleObj M ⟶ _)
        rw [Limits.comp_zero]
        refine Mat_.hom_ext _ _ fun p q => ?_
        change (∑ r : Bool × Bool, differential a₁ b₁ c₁ d₁ p r ≫ middleProjMatrix pB pV r q) = 0
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_bool]
        rcases p with ⟨(_ | _), (_ | _)⟩ <;> cases q <;>
          simp [differential, middleProjMatrix, hp] }) ≫
  (Cx.singleMap iM 0 ≫ Cx.RIIDiamond.inclusion a₂ b₂ c₂ d₂ sq₂ γ₂ hγ₂)

/-- `pathR` vanishes identically at `(false, false)` (`h = -1`) because it factors through
the crossingless degree-`0` object `M`. -/
theorem factoredSlideHom_false_false_zero {U₁ B₁ V₁ D₁ U₂ B₂ V₂ D₂ M : A}
    (a₁ : U₁ ⟶ B₁) (b₁ : U₁ ⟶ V₁) (c₁ : B₁ ⟶ D₁) (d₁ : V₁ ⟶ D₁)
    (sq₁ : a₁ ≫ c₁ + b₁ ≫ d₁ = 0)
    (a₂ : U₂ ⟶ B₂) (b₂ : U₂ ⟶ V₂) (c₂ : B₂ ⟶ D₂) (d₂ : V₂ ⟶ D₂)
    (sq₂ : a₂ ≫ c₂ + b₂ ≫ d₂ = 0)
    (pB : B₁ ⟶ M) (pV : V₁ ⟶ M) (hp : a₁ ≫ pB + b₁ ≫ pV = 0)
    (iM : M ⟶ V₂) (γ₂ : D₂ ⟶ B₂) (hγ₂ : γ₂ ≫ c₂ = 𝟙 D₂) :
    (factoredSlideHom a₁ b₁ c₁ d₁ sq₁ a₂ b₂ c₂ d₂ sq₂ pB pV hp iM γ₂ hγ₂).f
      (false, false) (false, false) = 0 := by
  change (middleProjMatrix pB pV ≫
    (Cx.singleMap iM 0 ≫ Cx.RIIDiamond.inclusion a₂ b₂ c₂ d₂ sq₂ γ₂ hγ₂).f)
      (false, false) (false, false) = 0
  rw [Mat_.comp_apply, Fintype.sum_unique]
  simp [middleProjMatrix]

/-- Strict chain-level naturality fails (`pathL ≠ pathR`) whenever the `h = -1` saddle `sU`
is nonzero. -/
theorem pathL_ne_pathR {U₁ B₁ V₁ D₁ U₂ B₂ V₂ D₂ M : A}
    (a₁ : U₁ ⟶ B₁) (b₁ : U₁ ⟶ V₁) (c₁ : B₁ ⟶ D₁) (d₁ : V₁ ⟶ D₁)
    (sq₁ : a₁ ≫ c₁ + b₁ ≫ d₁ = 0)
    (a₂ : U₂ ⟶ B₂) (b₂ : U₂ ⟶ V₂) (c₂ : B₂ ⟶ D₂) (d₂ : V₂ ⟶ D₂)
    (sq₂ : a₂ ≫ c₂ + b₂ ≫ d₂ = 0)
    {sU : U₁ ⟶ U₂} {sB : B₁ ⟶ B₂} {sV : V₁ ⟶ V₂} {sD : D₁ ⟶ D₂}
    (ha : a₁ ≫ sB = sU ≫ a₂) (hb : b₁ ≫ sV = sU ≫ b₂)
    (hc : c₁ ≫ sD = sB ≫ c₂) (hd : d₁ ≫ sD = sV ≫ d₂)
    (pB : B₁ ⟶ M) (pV : V₁ ⟶ M) (hp : a₁ ≫ pB + b₁ ≫ pV = 0)
    (iM : M ⟶ V₂) (γ₂ : D₂ ⟶ B₂) (hγ₂ : γ₂ ≫ c₂ = 𝟙 D₂)
    (hsU : sU ≠ 0) :
    diagonalHom a₁ b₁ c₁ d₁ sq₁ a₂ b₂ c₂ d₂ sq₂ sU sB sV sD ha hb hc hd ≠
      factoredSlideHom a₁ b₁ c₁ d₁ sq₁ a₂ b₂ c₂ d₂ sq₂ pB pV hp iM γ₂ hγ₂ := by
  intro heq
  have h := congrFun (congrFun (congrArg Cx.Hom.f heq) (false, false)) (false, false)
  rw [factoredSlideHom_false_false_zero] at h
  exact hsU h

/-- Explicit degree-`-1` MM15 homotopy matrix: `-hB` at `(true, false) → (false, false)` and
`sD ≫ γ₂` at `(true, true) → (true, false)`. -/
def mm15HomotopyMatrix {U₁ B₁ V₁ D₁ U₂ B₂ V₂ D₂ : A}
    (hB : B₁ ⟶ U₂) (sD : D₁ ⟶ D₂) (γ₂ : D₂ ⟶ B₂) :
    obj U₁ B₁ V₁ D₁ ⟶ obj U₂ B₂ V₂ D₂ :=
  fun p q => match p, q with
    | (true, false), (false, false) => -hB
    | (true, true), (true, false) => sD ≫ γ₂
    | _, _ => 0

/-- Universal MM15 chain homotopy between `pathL` (slide then saddle) and `pathR` (saddle then
R2 slide). Two of the six degree-compatible entries cancel automatically from `hγ₂`, `hd`, and
`h_vv`; the remaining four are the local cancellation, matching, and 4-dot foam identities. -/
theorem mm15_homotopic {U₁ B₁ V₁ D₁ U₂ B₂ V₂ D₂ M : A}
    (a₁ : U₁ ⟶ B₁) (b₁ : U₁ ⟶ V₁) (c₁ : B₁ ⟶ D₁) (d₁ : V₁ ⟶ D₁)
    (sq₁ : a₁ ≫ c₁ + b₁ ≫ d₁ = 0)
    (a₂ : U₂ ⟶ B₂) (b₂ : U₂ ⟶ V₂) (c₂ : B₂ ⟶ D₂) (d₂ : V₂ ⟶ D₂)
    (sq₂ : a₂ ≫ c₂ + b₂ ≫ d₂ = 0)
    {sU : U₁ ⟶ U₂} {sB : B₁ ⟶ B₂} {sV : V₁ ⟶ V₂} {sD : D₁ ⟶ D₂}
    (ha : a₁ ≫ sB = sU ≫ a₂) (hb : b₁ ≫ sV = sU ≫ b₂)
    (hc : c₁ ≫ sD = sB ≫ c₂) (hd : d₁ ≫ sD = sV ≫ d₂)
    (pB : B₁ ⟶ M) (pV : V₁ ⟶ M) (hp : a₁ ≫ pB + b₁ ≫ pV = 0)
    (iM : M ⟶ V₂) (γ₂ : D₂ ⟶ B₂) (hγ₂ : γ₂ ≫ c₂ = 𝟙 D₂)
    (hB : B₁ ⟶ U₂)
    (h_u : sU = -(a₁ ≫ hB))
    (h_vv : sV = pV ≫ iM)
    (h_bv : pB ≫ iM = hB ≫ b₂)
    (h_bb : sB = c₁ ≫ sD ≫ γ₂ - hB ≫ a₂ - pB ≫ iM ≫ d₂ ≫ γ₂) :
    Cx.Homotopic (diagonalHom a₁ b₁ c₁ d₁ sq₁ a₂ b₂ c₂ d₂ sq₂ sU sB sV sD ha hb hc hd)
      (factoredSlideHom a₁ b₁ c₁ d₁ sq₁ a₂ b₂ c₂ d₂ sq₂ pB pV hp iM γ₂ hγ₂) := by
  refine ⟨⟨mm15HomotopyMatrix hB sD γ₂, ?_, ?_⟩⟩
  · rintro ⟨(_ | _), (_ | _)⟩ ⟨(_ | _), (_ | _)⟩ h <;>
      first | rfl | exact (h rfl).elim
  · refine Mat_.hom_ext _ _ fun p q => ?_
    change diagonalMatrix sU sB sV sD p q =
      (∑ r : Bool × Bool, differential a₁ b₁ c₁ d₁ p r ≫ mm15HomotopyMatrix hB sD γ₂ r q) +
      (∑ r : Bool × Bool, mm15HomotopyMatrix hB sD γ₂ p r ≫ differential a₂ b₂ c₂ d₂ r q) +
      (∑ u : Unit, middleProjMatrix pB pV p u ≫
        ∑ v : Unit, iM ≫ inclusionMatrix d₂ γ₂ v q)
    simp only [Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_bool]
    rcases p with ⟨(_ | _), (_ | _)⟩ <;> rcases q with ⟨(_ | _), (_ | _)⟩ <;>
      dsimp only [diagonalMatrix, middleProjMatrix, mm15HomotopyMatrix, differential,
        inclusionMatrix] <;>
      simp only [Limits.comp_zero, Limits.zero_comp, Category.comp_id, add_zero, zero_add,
        Preadditive.comp_neg, Preadditive.neg_comp, neg_zero]
    · exact h_u
    · exact h_vv
    · rw [← Category.assoc d₁ sD γ₂, hd, h_vv]
      simp only [Category.assoc, add_neg_cancel]
    · rw [h_bv, neg_add_cancel]
    · rw [h_bb]
      abel
    · rw [Category.assoc, hγ₂, Category.comp_id]

open scoped Web in
/-- The 4-dot foam identity underlying `h_bb` on any 3-arc web `W` and its newborn bigon circle:
splitting the circle off arc `1` plus the double-saddle dot sum on `(0, 2)` equals splitting the
circle off arc `2` plus the double-saddle dot sum on `(0, 1)`. -/
theorem four_dot_birth_identity {C : Type} {R : Type*} [CommRing R] [Invertible (2 : R)]
    (P : Pigments R) (W : Web C (Fin 3)) :
    W.birthMat P ⬝ (W.addCircle.dotMat P (some 1) + W.addCircle.dotMat P none) +
      (W.dotMat P 0 + W.dotMat P 2) ⬝ W.birthMat P =
    W.birthMat P ⬝ (W.addCircle.dotMat P (some 2) + W.addCircle.dotMat P none) +
      (W.dotMat P 0 + W.dotMat P 1) ⬝ W.birthMat P := by
  have hdot : ∀ a : Fin 3,
      W.birthMat P ⬝ W.addCircle.dotMat P (some a) = W.dotMat P a ⬝ W.birthMat P := fun a => by
    ext σ τ
    simp only [Web.dotMat, Matrix.mul_diagonal, Matrix.diagonal_mul, Web.birthMat]
    by_cases hs : τ ∘ some = σ
    · have ha : τ (some a) = σ a := congrFun hs a
      simp only [Web.addCircle_adm, hs, and_true, Pigments.dot, ha]
      ring
    · simp [hs, Web.chi]
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hdot 1, hdot 2]
  abel

/-- Over any nontrivial ring, the `twoArcs` saddle `sU` in `FoamCat` is nonzero, confirming that
`pathL ≠ pathR` at chain level in the actual `gl₂` foam model. -/
theorem twoArcs_saddle_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {P : Pigments R}
    {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    ((FoamCat.twoArcs (P := P) (k := k)).saddle Bool.false_ne_true :
      FoamCat.twoArcs ⟶ FoamCat.twoArcs.surgery false true) ≠ 0 := by
  intro h
  have hval : ((FoamCat.twoArcs (P := P) (k := k)).web.saddleMat P false true)
      (fun _ => false) (fun _ => false) = 0 :=
    congrFun (congrFun (congrArg Subtype.val h) (fun _ => false)) (fun _ => false)
  have hadm : (FoamCat.twoArcs (P := P) (k := k)).web.Adm (fun _ => false) := by
    intro p _; rfl
  rw [Web.saddleMat, Matrix.diagonal_apply_eq, Web.chi_pos ⟨hadm, rfl⟩, one_mul] at hval
  exact Units.ne_zero (P.r false) hval

end MM15Diamond

/-! ## 5. Bar-length-one homotopy naturality and back-stacking substitution (`DGCat.BarHigher`) -/

namespace BarLengthOne

open ExoticS4.DGCat
open ExoticS4.DGCat.BarHigher

variable {k : Type} [CommRing k] {C : DGCat k}

/-- Predicate stating that `f : Operations L L'` satisfies the chain-homotopy naturality equation
at bar length `1` (`z = barGen C (barT L 0) c₁ c₀ a x`), which is the length-`1 → 0` differential
condition of `CoherentBar.Map`. -/
def SatisfiesLengthOneHomotopy {L L' : C.LeftModule} (f : Operations L L') : Prop :=
  ∀ (c₀ c₁ : C.Obj) (a : (C.Hom c₀ c₁).V) (x : (barT L 0 c₀).V),
    (L'.obj c₁).d (f 1 c₁ (barGen C (barT L 0) c₁ c₀ a x)) +
      f 1 c₁ (barGen C (barT L 0) c₁ c₀ ((C.Hom c₀ c₁).d a) x) +
      f 1 c₁ (barGen C (barT L 0) c₁ c₀ ((C.Hom c₀ c₁).sgn a) ((barT L 0 c₀).d x)) =
    f 0 c₁ (L.actL c₀ c₁ a x) - L'.actL c₀ c₁ a (f 0 c₀ x)

/-- The `CoherentBar` length-`1 → 0` convolution equation on `z = barGen C (barT L 0) c₁ c₀ a x`
is equivalent to the chain-homotopy naturality equation for `f 1`. -/
theorem barLengthOne_conv_iff_homotopy {L L' : C.LeftModule} (f : Operations L L')
    (c₀ c₁ : C.Obj) (a : (C.Hom c₀ c₁).V) (x : (barT L 0 c₀).V) :
    ((L'.obj c₁).d (entry f 1 0 c₁ (barGen C (barT L 0) c₁ c₀ a x)) +
        barFaceZero L' c₁ (entry f 1 1 c₁ (barGen C (barT L 0) c₁ c₀ a x)) =
      entry f 0 0 c₁ (barFaceZero L c₁ (barGen C (barT L 0) c₁ c₀ a x)) +
        entry f 1 0 c₁ ((barT L 1 c₁).d (barGen C (barT L 0) c₁ c₀ a x))) ↔
    ((L'.obj c₁).d (f 1 c₁ (barGen C (barT L 0) c₁ c₀ a x)) +
        f 1 c₁ (barGen C (barT L 0) c₁ c₀ ((C.Hom c₀ c₁).d a) x) +
        f 1 c₁ (barGen C (barT L 0) c₁ c₀ ((C.Hom c₀ c₁).sgn a) ((barT L 0 c₀).d x)) =
      f 0 c₁ (L.actL c₀ c₁ a x) - L'.actL c₀ c₁ a (f 0 c₀ x)) := by
  let u : (L'.obj c₁).V := (L'.obj c₁).d (f 1 c₁ (barGen C (barT L 0) c₁ c₀ a x))
  let v₁ : (L'.obj c₁).V := f 1 c₁ (barGen C (barT L 0) c₁ c₀ ((C.Hom c₀ c₁).d a) x)
  let v₂ : (L'.obj c₁).V :=
    f 1 c₁ (barGen C (barT L 0) c₁ c₀ ((C.Hom c₀ c₁).sgn a) ((barT L 0 c₀).d x))
  let w₁ : (L'.obj c₁).V := f 0 c₁ (L.actL c₀ c₁ a x)
  let w₂ : (L'.obj c₁).V := L'.actL c₀ c₁ a (f 0 c₀ x)
  have he11 : entry f 1 1 c₁ (barGen C (barT L 0) c₁ c₀ a x) =
      barGen C (barT L' 0) c₁ c₀ a (f 0 c₀ x) :=
    entry_gen f 0 0 c₁ c₀ a x
  have hd1 : (barT L 1 c₁).d (barGen C (barT L 0) c₁ c₀ a x) =
      -barGen C (barT L 0) c₁ c₀ ((C.Hom c₀ c₁).d a) x -
        barGen C (barT L 0) c₁ c₀ ((C.Hom c₀ c₁).sgn a) ((barT L 0 c₀).d x) :=
    barStep_d_gen (barT L 0) c₁ c₀ a x
  have hfz : barFaceZero L c₁ (barGen C (barT L 0) c₁ c₀ a x) = L.actL c₀ c₁ a x :=
    barFaceZero_gen L c₁ c₀ a x
  have hfz' : barFaceZero L' c₁ (barGen C (barT L' 0) c₁ c₀ a (f 0 c₀ x)) = w₂ :=
    barFaceZero_gen L' c₁ c₀ a (f 0 c₀ x)
  rw [entry_zero, entry_zero, he11, hfz, hfz', hd1, map_sub, map_neg]
  change (u + w₂ = w₁ + (-v₁ - v₂)) ↔ (u + v₁ + v₂ = w₁ - w₂)
  constructor <;> intro h
  · calc
      u + v₁ + v₂ = (u + w₂) - w₂ + v₁ + v₂ := by abel
      _ = (w₁ + (-v₁ - v₂)) - w₂ + v₁ + v₂ := by rw [h]
      _ = w₁ - w₂ := by abel
  · calc
      u + w₂ = (u + v₁ + v₂) + w₂ - v₁ - v₂ := by abel
      _ = (w₁ - w₂) + w₂ - v₁ - v₂ := by rw [h]
      _ = w₁ + (-v₁ - v₂) := by abel

/-- If `f 1 = 0` (no higher bar component), any closed arrow `a` and cycle `x` on which `f 0`
fails strict naturality refutes the length-`1` coherent chain-map equation. -/
theorem no_strict_barLengthOne_of_nonnatural {L L' : C.LeftModule} (f : Operations L L')
    (hf1 : ∀ c, f 1 c = 0) {c₀ c₁ : C.Obj} {a : (C.Hom c₀ c₁).V} {x : (barT L 0 c₀).V}
    (hne : f 0 c₁ (L.actL c₀ c₁ a x) ≠ L'.actL c₀ c₁ a (f 0 c₀ x)) :
    ¬ SatisfiesLengthOneHomotopy f := by
  intro h
  have h0 := h c₀ c₁ a x
  simp only [hf1, LinearMap.zero_apply, map_zero, add_zero] at h0
  exact hne (sub_eq_zero.mp h0.symm)

/-- Under back-stacking substitution `BarHigher.subst g f`, the arity-`1` homotopy on a
bar-length-`1` generator `barGen a x` expands as the two-step telescoping sum
`g₀(f₁(a, x)) + g₁(a, f₀(x))`. -/
theorem subst_lengthOne_barGen {L L' L'' : C.LeftModule}
    (g : Operations L' L'') (f : Operations L L')
    (c₀ c₁ : C.Obj) (a : (C.Hom c₀ c₁).V) (x : (barT L 0 c₀).V) :
    subst g f 1 c₁ (barGen C (barT L 0) c₁ c₀ a x) =
      g 0 c₁ (f 1 c₁ (barGen C (barT L 0) c₁ c₀ a x)) +
        g 1 c₁ (barGen C (barT L' 0) c₁ c₀ a (f 0 c₀ x)) := by
  change (∑ m ∈ Finset.range 2, g m c₁ (entry f 1 m c₁ (barGen C (barT L 0) c₁ c₀ a x))) = _
  rw [Finset.sum_range_succ, Finset.sum_range_one, entry_zero, entry_gen, entry_zero]
  abel

/-- Back-stacking two operations that each satisfy length-`0` chain-map compatibility and the
length-`1` homotopy-naturality equation produces a composite satisfying the length-`1`
homotopy-naturality equation, with the intermediate action `g₀(a • f₀(x))` cancelling. -/
theorem subst_preserves_lengthOne_homotopy {L L' L'' : C.LeftModule}
    (g : Operations L' L'') (f : Operations L L')
    (hf0 : ∀ c (x : (barT L 0 c).V), (barT L' 0 c).d (f 0 c x) = f 0 c ((barT L 0 c).d x))
    (hg0 : ∀ c (y : (barT L' 0 c).V), (L''.obj c).d (g 0 c y) = g 0 c ((L'.obj c).d y))
    (hf1 : SatisfiesLengthOneHomotopy f)
    (hg1 : SatisfiesLengthOneHomotopy g) :
    SatisfiesLengthOneHomotopy (subst g f) := by
  intro c₀ c₁ a x
  rw [subst_lengthOne_barGen, subst_lengthOne_barGen, subst_lengthOne_barGen]
  have h_f := congrArg (g 0 c₁) (hf1 c₀ c₁ a x)
  simp only [map_add, map_sub] at h_f
  have h_g := hg1 c₀ c₁ a (f 0 c₀ x)
  have hd_top : (L''.obj c₁).d
      (g 0 c₁ (f 1 c₁ (barGen C (barT L 0) c₁ c₀ a x)) +
        g 1 c₁ (barGen C (barT L' 0) c₁ c₀ a (f 0 c₀ x))) =
      g 0 c₁ ((L'.obj c₁).d (f 1 c₁ (barGen C (barT L 0) c₁ c₀ a x))) +
        (L''.obj c₁).d (g 1 c₁ (barGen C (barT L' 0) c₁ c₀ a (f 0 c₀ x))) := by
    rw [map_add, hg0 c₁]
  have hd_x : g 1 c₁ (barGen C (barT L' 0) c₁ c₀ ((C.Hom c₀ c₁).sgn a)
      (f 0 c₀ ((barT L 0 c₀).d x))) =
      g 1 c₁ (barGen C (barT L' 0) c₁ c₀ ((C.Hom c₀ c₁).sgn a)
        ((barT L' 0 c₀).d (f 0 c₀ x))) := by
    rw [hf0 c₀ x]
  have h_sub : subst g f 0 c₁ (L.actL c₀ c₁ a x) -
      L''.actL c₀ c₁ a (subst g f 0 c₀ x) =
    g 0 c₁ (f 0 c₁ (L.actL c₀ c₁ a x)) -
      L''.actL c₀ c₁ a (g 0 c₀ (f 0 c₀ x)) := by
    change (∑ m ∈ Finset.range 1, g m c₁ (entry f 0 m c₁ (L.actL c₀ c₁ a x))) -
        L''.actL c₀ c₁ a (∑ m ∈ Finset.range 1, g m c₀ (entry f 0 m c₀ x)) = _
    rw [Finset.sum_range_one, Finset.sum_range_one, entry_zero, entry_zero]
    rfl
  rw [hd_top, hd_x, h_sub]
  let A₁ : (L''.obj c₁).V := g 0 c₁ ((L'.obj c₁).d (f 1 c₁ (barGen C (barT L 0) c₁ c₀ a x)))
  let A₂ : (L''.obj c₁).V := g 0 c₁ (f 1 c₁ (barGen C (barT L 0) c₁ c₀ ((C.Hom c₀ c₁).d a) x))
  let A₃ : (L''.obj c₁).V :=
    g 0 c₁ (f 1 c₁ (barGen C (barT L 0) c₁ c₀ ((C.Hom c₀ c₁).sgn a) ((barT L 0 c₀).d x)))
  let B₁ : (L''.obj c₁).V := (L''.obj c₁).d (g 1 c₁ (barGen C (barT L' 0) c₁ c₀ a (f 0 c₀ x)))
  let B₂ : (L''.obj c₁).V :=
    g 1 c₁ (barGen C (barT L' 0) c₁ c₀ ((C.Hom c₀ c₁).d a) (f 0 c₀ x))
  let B₃ : (L''.obj c₁).V :=
    g 1 c₁ (barGen C (barT L' 0) c₁ c₀ ((C.Hom c₀ c₁).sgn a) ((barT L' 0 c₀).d (f 0 c₀ x)))
  let C₁ : (L''.obj c₁).V := g 0 c₁ (f 0 c₁ (L.actL c₀ c₁ a x))
  let C₂ : (L''.obj c₁).V := g 0 c₁ (L'.actL c₀ c₁ a (f 0 c₀ x))
  let C₃ : (L''.obj c₁).V := L''.actL c₀ c₁ a (g 0 c₀ (f 0 c₀ x))
  change (A₁ + B₁) + (A₂ + B₂) + (A₃ + B₃) = C₁ - C₃
  have h_f' : A₁ + A₂ + A₃ = C₁ - C₂ := h_f
  have h_g' : B₁ + B₂ + B₃ = C₂ - C₃ := h_g
  calc
    (A₁ + B₁) + (A₂ + B₂) + (A₃ + B₃) = (A₁ + A₂ + A₃) + (B₁ + B₂ + B₃) := by abel
    _ = (C₁ - C₂) + (C₂ - C₃) := by rw [h_f', h_g']
    _ = C₁ - C₃ := by abel

end BarLengthOne

end ExoticS4.Spikes.S5

