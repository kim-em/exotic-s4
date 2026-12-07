module

public import ExoticS4.Lib.Annular.SignedFillingAction
public import ExoticS4.Lib.Annular.MarkedFootBraid
public import ExoticS4.Lib.Homological.DGCat.BarFaces

/-! # Primitives on marked internal bar strings

F 2748–2755. Inserting a band homotopy into an internal arrow slot uses
the suspension of that slot and the parity of every preceding factor.
The right-hand tail can be any internal cycle, and the fixed closed
spectators need not be homogeneous.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat

variable {k : Type} [CommRing k] {C : DGCat k}

/-- Inserting a chain in a marked slot and inserting a primitive there use
different signs. The latter takes its boundary to the former (F 2750–2753). -/
structure BarSlot (A B : GComplex k) where
  /-- Place the active entry among the fixed spectators. -/
  insert : A.V →ₗ[k] B.V
  /-- Place a bounding chain with the suspension and spectator signs. -/
  primitive : A.V →ₗ[k] B.V
  /-- The signed insertion bounds the ordinary insertion of the differential. -/
  boundary : ∀ x, B.d (primitive x) = insert (A.d x)

namespace BarSlot

/-- Mark the first suspended arrow and retain any closed tail (F 2750–2753). -/
def arrow (W : C.Obj → GComplex k) (c b : C.Obj) (z : (W b).cocycles) :
    BarSlot (C.Hom b c) (barStep C W c) where
  insert := (barGen C W c b).flip z.val
  primitive := -(barGen C W c b).flip z.val
  boundary x := by simp [barStep_d_gen, show (W b).d z.val = 0 from z.property]

/-- Cross one more suspended spectator in front of the marked slot. Its
suspension contributes the minus sign even for an even arrow (F 2750–2753). -/
def prepend {A : GComplex k} {W : C.Obj → GComplex k} {c b : C.Obj}
    (S : BarSlot A (W b)) (v : (C.Hom b c).cocycles) : BarSlot A (barStep C W c) where
  insert := barGen C W c b v.val ∘ₗ S.insert
  primitive := -(barGen C W c b ((C.Hom b c).sgn v.val) ∘ₗ S.primitive)
  boundary x := by
    simp [barStep_d_gen, GComplex.d_sgn, S.boundary, GComplex.sgn_sgn,
      show (C.Hom b c).d v.val = 0 from v.property]

/-- Close the prefix by its unsuspended right-module input, obtaining the
primitive in the actual internal bar layer (F 2748–2754). -/
def cap {A : GComplex k} {W : C.Obj → GComplex k} {c : C.Obj}
    (S : BarSlot A (W c)) (M : C.RightModule) (m : (M.obj c).cocycles) :
    BarSlot A (layerW M W) where
  insert := layerGen M W c m.val ∘ₗ S.insert
  primitive := layerGen M W c ((M.obj c).sgn m.val) ∘ₗ S.primitive
  boundary x := by
    simp [layerW_d_gen, GComplex.d_sgn, S.boundary, GComplex.sgn_sgn,
      show (M.obj c).d m.val = 0 from m.property]

/-- The endpoint term on a nonclosed input is retained. This allows a signed
disk homotopy to be evaluated before the input is restricted to cycles
(F 2748–2755). -/
theorem action {A B V : GComplex k} (S : BarSlot A B) (f g H : V.V →ₗ[k] A.V)
    (h : ∀ x, A.d (H x) + H (V.d x) = f x - g x) (x : V.V) :
    B.d (S.primitive (H x)) + S.insert (H (V.d x)) = S.insert (f x) - S.insert (g x) := by
  rw [S.boundary, ← map_add, h, map_sub]

/-- Sum the primitives for successive positions of a single insertion. At
fixed length the intermediate signed readings cancel as chains, even when
the marked slot ranges over different Hom complexes along the string
(F 2748–2755). -/
theorem telescope {B : GComplex k} (N : ℕ) (pos : ℕ → B.V)
    {A : ℕ → GComplex k} (S : ∀ j, BarSlot (A j) B) (H : ∀ j, (A j).V)
    (step : ∀ j < N, (S j).insert ((A j).d (H j)) = pos (j + 1) - pos j) :
    B.d (∑ j ∈ Finset.range N, (S j).primitive (H j)) = pos N - pos 0 := by
  simpa only [map_sum, BarSlot.boundary, ← Finset.sum_range_sub pos N] using
    (Finset.sum_congr rfl fun j hj => step j (Finset.mem_range.mp hj))

end BarSlot

end ExoticS4.DGCat

namespace ExoticS4.SignedBallMarking

open Gl2.Tangle Movie CategoryTheory DGCat

variable {k : Type} [Field k] {T : Gl2DiskTheory k} {A : CoherentDiskAlgebra k T}
  {L : LasagnaTheory k} (M : SignedBallMarking A L)
  {a b : FramedLink} (c : SphericalCobordism a b)

local notation "D" => M.evaluator.signed
local notation "G" => M.evaluator.signed.spherical
local notation "q" => M.evaluator.signed.spherical.quantumDegree c

/-- A signed disk presentation of an isotopic spherical filling gives a
primitive in any marked internal slot, with the actual disk input differential.
This is the single disk calculation needed on a common chart of a filling
comparison (F 2712–2717, 2748–2755, 2770–2772). -/
theorem cylinderAction_barSlot {c' : SphericalCobordism a b} (iso : c.Isotopic c')
    (m : (G).Presentation a b q) (hm : (G).represents m c')
    {B : GComplex k} (S : BarSlot ((D).linkComplex b) B) :
    let V := Diagram.vacuum (P := (D).pigments) (k := k)
    let K := ((G).diagram a).diagram.complex
    let N := ((G).diagram b).diagram.complex
    let f := ((G).film m).rawMap (D).signedMovies.eventMap ≫ ((G).targetNormalization b q).hom
    ∃ H ∈ (FoamCat.Reduced.homComplex K N).deg (-1) q, ∀ x : ((D).linkComplex a).V,
      B.d (S.primitive (FoamCat.Reduced.homCompL V K N H x)) +
        S.insert (FoamCat.Reduced.homCompL V K N H (((D).linkComplex a).d x)) =
        S.insert ((M.cylinderAction c).f x) -
          S.insert ((FoamCat.Reduced.fillingAction V q f).f x) :=
  let ⟨H, hH, eq⟩ := M.cylinderAction_isotopic c iso m hm
  ⟨H, hH, S.action (V := (D).linkComplex a) _ _ _ eq⟩

end ExoticS4.SignedBallMarking

namespace ExoticS4.Annular.RadialClosure

open CategoryTheory Gl2 Gl2.Tangle DGCat

variable {R k B : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R} {L N : Cx (FoamCat P k (B ⊕ Unit))}

local notation "F₀" => (subdivideFoot (P := P) (k := k) (B := B) true ⋙ close)
local notation "F₁" => (subdivideFoot (P := P) (k := k) (B := B) false ⋙ close)
local notation "slide" => Cx.mapNatTrans (closedSlideNat (P := P) (k := k) (B := B))

/-- For the two labelled product-foot charts, transport the computed closed
cylinder to a homotopy-equivalent presentation and back. Its discrepancy
has a signed primitive on a marked string, also on an unreduced spectator
complex (F 819–825, 1539–1545, 2742–2754). -/
theorem footSlide_barSlot (e : Cx.HEquiv L N) {Y : GComplex k}
    (S : BarSlot (Cx.homComplex₀ (k := k) ((Cx.map F₀).obj L) ((Cx.map F₁).obj L)) Y) :
    let via := ((Cx.map F₀).map e.hom ≫ (slide).app N) ≫ (Cx.map F₁).map e.inv
    ∃ H ∈ Cx.homPart (k := k) ((Cx.map F₀).obj L) ((Cx.map F₁).obj L) (-1),
      Y.d (S.primitive H) = S.insert via.f - S.insert ((slide).app L).f :=
  let ⟨H, hH, dH⟩ := (Cx.homotopic_iff_boundary (k := k) _ _).mp (footSlide_transport_ends e)
  ⟨H, hH, (S.boundary H).trans ((congrArg S.insert dH).trans (map_sub _ _ _))⟩

end ExoticS4.Annular.RadialClosure
