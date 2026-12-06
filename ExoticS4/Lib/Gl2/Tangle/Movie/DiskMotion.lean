module

public import ExoticS4.Lib.Gl2.Tangle.MarkedSlidePrefix
public import ExoticS4.Lib.Gl2.Tangle.Movie.Recut

/-!
# Signed readings of subdivided disk motions

F l.1313–1327, 1346–1354, 1384–1394. The diagram at every cut is part of
an ordered reading. Local clips are evaluated in their given contexts using the
signed event evaluator. Between clips, finite signed-cube recuts give the
comparison of diagram presentations. The geometry that produces these inputs
from a ribbon motion and compares its two rounded filling movies is separate.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open CategoryTheory DGCat Strict Strict.EndpointBar

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

/-- A reading of a subdivided object motion (F l.1313–1327, 1392–1394).
`Event` is the family of signed local isotopy events. Morse moves of an input
filling are read separately when comparing the two sides of a naturality square. -/
inductive DiskMotionReading (Event : {E : Type} → Diagram P k E → Diagram P k E → Type*) :
    {E : Type} → Diagram P k E → Diagram P k E → Type _
  | recut {E : Type} {D D' : Diagram P k E} : MovieTool.Recut D D' → DiskMotionReading Event D D'
  | event {E : Type} {D D' : Diagram P k E} : Event D D' → DiskMotionReading Event D D'
  | then {E : Type} {D D' D'' : Diagram P k E} :
      DiskMotionReading Event D D' → DiskMotionReading Event D' D'' → DiskMotionReading Event D D''
  | inContext {E E' : Type} (H : DiagramContext P k E E') {D D' : Diagram P k E} :
      DiskMotionReading Event D D' → DiskMotionReading Event (H.plug D) (H.plug D')

namespace DiskMotionReading

variable {Event : {E : Type} → Diagram P k E → Diagram P k E → Type*}
  (readEvent : ∀ {E : Type} {D D' : Diagram P k E},
    Event D D' → Cx.HEquiv D.complex D'.complex)

/-- Read the motion and its inverse by composing the local signed homotopy
equivalences and the computed recut cylinders (F l.1323–1327). -/
def equiv {E : Type} {D D' : Diagram P k E} :
    DiskMotionReading Event D D' → Cx.HEquiv D.complex D'.complex
  | .recut r => .ofIso r.iso
  | .event e => readEvent e
  | .then first next => (equiv first).trans (equiv next)
  | .inContext H m => H.mapHEquiv (equiv m)

/-- At a shared cut the signs compose in the given order (F l.1384–1394). -/
@[simp] theorem equiv_hom_then {E : Type} {D D' D'' : Diagram P k E}
    (m : DiskMotionReading Event D D') (n : DiskMotionReading Event D' D'') :
    ((m.then n).equiv readEvent).hom = (m.equiv readEvent).hom ≫ (n.equiv readEvent).hom := rfl

/-- Moving in a presented exterior applies its actual context map (F l.1313–1327). -/
@[simp] theorem equiv_hom_inContext {E E' : Type} (H : DiagramContext P k E E')
    {D D' : Diagram P k E} (m : DiskMotionReading Event D D') :
    ((m.inContext H).equiv readEvent).hom = H.map (m.equiv readEvent).hom := rfl

/-- Agreement of two signed evaluators on the local clips gives agreement on the
entire reading, including every recut and exterior (F l.1272–1283, 1384–1394). -/
theorem equiv_homotopic
    (readEvent' : ∀ {E : Type} {D D' : Diagram P k E},
      Event D D' → Cx.HEquiv D.complex D'.complex)
    (agree : ∀ {E : Type} {D D' : Diagram P k E} (e : Event D D'),
      Cx.Homotopic (readEvent e).hom (readEvent' e).hom)
    {E : Type} {D D' : Diagram P k E} : (m : DiskMotionReading Event D D') →
      Cx.Homotopic (m.equiv readEvent).hom (m.equiv readEvent').hom
  | .recut r => .refl r.iso.hom
  | .event e => agree e
  | .then m n =>
    ((equiv_homotopic readEvent' agree m).comp_left (n.equiv readEvent).hom).trans
      ((equiv_homotopic readEvent' agree n).comp_right (m.equiv readEvent').hom)
  | .inContext H m => H.map_homotopic (equiv_homotopic readEvent' agree m)

/-- Placing the end diagrams in the two functor values is exact endpoint transport
(F l.1346–1350). The map between them is computed from the entire reading. -/
def atEndpoints {E : Type} {D D' : Diagram P k E} (m : DiskMotionReading Event D D')
    {K L : Cx (FoamCat P k E)} (source : D.complex = K) (target : D'.complex = L) :
    Cx.HEquiv K L := source ▸ target ▸ m.equiv readEvent

section Lee

variable {S : Type} [CommRing S] [Algebra k S] [Invertible (2 : S)] (φ : R →ₐ[k] S)

local notation "Lee[" φ "]" => Cx.map (FoamCat.readSpecialization P φ)

/-- A transport square for two actual signed motion readings (F l.1302–1306).
The vertical maps are the labelled filling readings at the two cuts. They may
already include quantum shifts in the endpoint diagrams. -/
def LeeSquare {E : Type} {D₀ D₁ D₀' D₁' : Diagram P k E}
    (left : DiskMotionReading Event D₀ D₁) (right : DiskMotionReading Event D₀' D₁')
    (atStart : Lee[φ].obj D₀.complex ⟶ Lee[φ].obj D₀'.complex)
    (atEnd : Lee[φ].obj D₁.complex ⟶ Lee[φ].obj D₁'.complex) : Prop :=
  Cx.Homotopic (Lee[φ].map (left.equiv readEvent).hom ≫ atEnd)
    (atStart ≫ Lee[φ].map (right.equiv readEvent).hom)

/-- Paste at the common reading of the transported filling. This gives the
Lee comparison for the concatenated readings, with both signs and the
intermediate labelled map retained (F l.1302–1306, 1351–1354). -/
theorem LeeSquare.then {E : Type} {D₀ D₁ D₂ D₀' D₁' D₂' : Diagram P k E}
    {l₁ : DiskMotionReading Event D₀ D₁} {l₂ : DiskMotionReading Event D₁ D₂}
    {r₁ : DiskMotionReading Event D₀' D₁'} {r₂ : DiskMotionReading Event D₁' D₂'}
    {f₀ : Lee[φ].obj D₀.complex ⟶ Lee[φ].obj D₀'.complex}
    {f₁ : Lee[φ].obj D₁.complex ⟶ Lee[φ].obj D₁'.complex}
    {f₂ : Lee[φ].obj D₂.complex ⟶ Lee[φ].obj D₂'.complex}
    (first : LeeSquare readEvent φ l₁ r₁ f₀ f₁)
    (second : LeeSquare readEvent φ l₂ r₂ f₁ f₂) :
    LeeSquare readEvent φ (l₁.then l₂) (r₁.then r₂) f₀ f₂ := by
  simpa only [LeeSquare, equiv_hom_then, Functor.map_comp, Category.assoc] using
    ((second.comp_right (Lee[φ].map (l₁.equiv readEvent).hom)).trans
      ((Cx.Homotopic.of_eq (Category.assoc _ _ _).symm).trans
        (first.comp_left (Lee[φ].map (r₂.equiv readEvent).hom))))

end Lee

end DiskMotionReading

namespace FoamCat

variable {E : Type} {K L N : Cx (FoamCat P k E)}

/-- Read the actual matrix of a composite in its total quantum summand. The
closed-arrow construction preserves the order and signs of the two input
matrices, as needed to compare a disk motion followed by a labelled arrow or
vice versa (F l.1346–1354). -/
theorem chainMapOfClosed_comp_matrix (q r : ℤ) (f : K ⟶ (shiftCx q).obj L)
    (g : L ⟶ (shiftCx r).obj N)
    (hdeg : homCompL K L N (homIncl L N r g.f) (homIncl K L q f.f) ∈
      (homComplex K N).deg 0 (q + r))
    (hclosed : (homComplex K N).d
      (homCompL K L N (homIncl L N r g.f) (homIncl K L q f.f)) = 0) :
    (chainMapOfClosed (q + r) hdeg hclosed).f = matrixCompQ K L N q r f.f g.f :=
  @DirectSum.of_injective ℤ (fun t => (homComplexQ K N t).V) _
    (fun a b => Classical.propDecidable (a = b)) (q + r) _ _ <|
      (homIncl_chainMapOfClosed (q + r) hdeg hclosed).trans (homCompL_incl K L N q r f.f g.f)

end FoamCat

namespace MatchingModel

variable {E : Type} [Fintype E] [DecidableEq E] {C : DGCat k} {I : Type}
  {F : I → Cx (FoamCat P k E)} {U V : DGFunctor C (FoamCat.dgCatOn F)}
  {Event : {E' : Type} → Diagram P k E' → Diagram P k E' → Type*}
  {S : Type} [CommRing S] [Algebra k S] [Invertible (2 : S)]

/-- Use the motion read from its subdivision as the object component of the
normalized prefix. The Lee comparisons concern that same signed map and its two
composites, including all quantum shifts (F l.1346–1354). -/
def signedPrefixOfDiskMotion (φ : R →ₐ[k] S) (hT : Transcendental k P.teeVal)
    (hLee : φ P.teeVal = 1) (hScalar : Function.Injective (algebraMap k S))
    (hC : C.IsLinear) (Q : QTransferData U V)
    (readEvent : ∀ {E' : Type} {D D' : Diagram P k E'},
      Event D D' → Cx.HEquiv D.complex D'.complex)
    (source target : C.Obj → Diagram P k E)
    (motion : ∀ a, DiskMotionReading Event (source a) (target a))
    (source_eq : ∀ a, (source a).complex = F (U.obj a))
    (target_eq : ∀ a, (target a).complex = (FoamCat.shiftCx 0).obj (F (V.obj a)))
    (leftMatch rightMatch : C.Obj → Arc P k E) (leftShift rightShift : C.Obj → ℤ)
    (left : ∀ a, PlacedMatchingReduction (F (U.obj a)) (leftMatch a) (leftShift a))
    (right : ∀ b q, PlacedMatchingReduction ((FoamCat.shiftCx q).obj (F (V.obj b)))
      (rightMatch b) (rightShift b + q))
    (marked : HasMarkedLeeSquares φ hC
      (fun a => ((motion a).atEndpoints readEvent (source_eq a) (target_eq a)).hom)) :
    SignedMoviePrefix U V :=
  signedPrefixOfPlacedLee φ hT hLee hScalar hC Q
    (fun a => ((motion a).atEndpoints readEvent (source_eq a) (target_eq a)).hom)
    leftMatch rightMatch leftShift rightShift left right marked

end MatchingModel

end ExoticS4.Gl2.Tangle
