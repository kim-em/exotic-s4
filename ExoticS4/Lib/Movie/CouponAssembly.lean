module

public import ExoticS4.Lib.Movie.CollaredPasting
public import ExoticS4.Lib.Movie.FramedVocabulary
public import ExoticS4.Lib.Movie.BallMovieAtlas

/-!
# Assembly of placed input coupons

F l.583–598 and 698–713. The chosen chart of a coupon carries its actual
sphere link, dependent label and radial collar. Use the common ambient
coordinates of the reading to paste these open extensions with the exterior.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Gl2.Tangle
open scoped Manifold ContDiff Topology

namespace CollaredSheet

variable {W : Type} {ι : Type*} [TopologicalSpace W] [ChartedSpace E4 W] {hole : Set W}

/-- F l.698–713. Representatives for the union of the chosen open extensions.
At a point in the cover, read the full defining equation of a containing
extension. Compatibility ensures that every containing extension gives that
same value. -/
def coverSurface (pieces : ι → CollaredSheet W hole) : SurfaceData W where
  carrier := ⋃ i, (pieces i).surface.carrier ∩ (pieces i).domain
  f := by
    classical
    exact fun x => if h : ∃ i, x ∈ (pieces i).domain then (pieces (Classical.choose h)).surface.f x
      else 0

/-- F l.698–713. The cover retains the carrier and entire defining equation
of every piece throughout its open domain. -/
theorem coverSurface_agrees (pieces : ι → CollaredSheet W hole)
    (h : ∀ i j, (pieces i).Compatible (pieces j)) (i : ι) :
    AgreeOn (coverSurface pieces) (pieces i).surface (pieces i).domain := by
  intro x hx
  refine ⟨⟨fun hs =>
    let ⟨j, hj⟩ := mem_iUnion.mp hs
    (h j i x ⟨hj.2, hx⟩).1.mp hj.1,
    fun hs => mem_iUnion.mpr ⟨i, hs, hx⟩⟩, ?_⟩
  exact
    let hdom : ∃ j, x ∈ (pieces j).domain := ⟨i, hx⟩
    by simpa only [coverSurface, dite_eq_left hdom] using
      ((h (Classical.choose hdom) i x ⟨Classical.choose_spec hdom, hx⟩).2)

/-- F l.698–713. Assemble the sheets on the union of their open extensions.
All local framed-surface conditions come from the chosen containing piece. -/
def ofCover (pieces : ι → CollaredSheet W hole)
    (h : ∀ i j, (pieces i).Compatible (pieces j)) : CollaredSheet W hole where
  domain := ⋃ i, (pieces i).domain
  open_domain := isOpen_iUnion fun i => (pieces i).open_domain
  surface := coverSurface pieces
  framed := fun x hx =>
    let ⟨i, hi⟩ := mem_iUnion.mp hx
    (pieces i).framed x hi |>.congr
      ((show ∀ᶠ y in 𝓝 x, y ∈ (pieces i).domain from (pieces i).open_domain.mem_nhds hi).mono
        fun y hy =>
          let ha := coverSurface_agrees pieces h i y hy
          ⟨ha.1.symm, ha.2.symm⟩)

end CollaredSheet

section Coupons

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {H : FramedLink → Type} {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}

/-- F l.583–598. The coupon tag uses the unmodified sphere link as the index
of its actual label. -/
def PastingBall.couponLabel (B : PastingBall H o) : Sigma H := ⟨B.link, B.label⟩

/-- F l.583–598. Read the charted ball by its frozen coupon constructor with
exact decorated endpoints and the supplied geometric coupon model. -/
def PastingBall.readCoupon (I : PastingBall H o) {R : Type*} [CommRing R]
    {P : Gl2.Pigments R} {k : Type*} {T : LocalTemplates P k (Sigma H)}
    {C : Type} {B : DiagramBoundary C} {D E : FramedDiagram P k B}
    (model : T.additional B (.coupon I.couponLabel) D E) : FramedMovie T D E :=
  .additional (.coupon I.couponLabel) ⟨(), model⟩

/-- F l.589–598. An actual input-ball piece in its chosen open reading
extension. The whole closed ball clears both cuts and carries its original
radial defining germ. -/
structure PlacedCoupon (I : PastingBall H o) (holes : Set W) (height : W → ℝ) (a b : ℝ) where
  /-- The local continued carrier in the common ambient reading. -/
  piece : CollaredSheet W holes
  ball_in_piece : I.closedBall ⊆ piece.domain
  ball_between_cuts : I.closedBall ⊆ height ⁻¹' Ioo a b
  radial : I.CollaredBy piece.surface

variable {ι : Type} {c : SurfaceData W} {height : W → ℝ} {a b : ι → ℝ}
  {balls : ι → PastingBall H o}

/-- F l.583–598 and 698–713. The open extension of the exterior sits beside
all placed labelled input-ball pieces. Every overlap is checked in the
common ambient coordinates of the reading. -/
structure CouponAssembly (balls : ι → PastingBall H o) (c : SurfaceData W)
    (height : W → ℝ) (a b : ι → ℝ) where
  /-- The open continuation of the unchanged exterior. -/
  exterior : CollaredSheet W (⋃ i, (balls i).openBall)
  /-- The placed piece for each original input ball. -/
  coupon : ∀ i, PlacedCoupon (balls i) (⋃ j, (balls j).openBall) height (a i) (b i)
  exterior_agrees : ∀ i, exterior.Compatible (coupon i).piece
  pieces_agree : ∀ i j, (coupon i).piece.Compatible (coupon j).piece
  covers : exterior.domain ∪ (⋃ i, (coupon i).piece.domain) = univ
  disjoint : Pairwise (Function.onFun Disjoint fun i => (balls i).closedBall)
  end_eq : ∀ᶠ x in cocompact W,
    x ∈ exterior.domain ∧ exterior.surface.f x = c.f x ∧
      (x ∈ exterior.surface.carrier ↔ x ∈ c.carrier)

namespace CouponAssembly

variable (A : CouponAssembly balls c height a b)

/-- The exterior and each input piece in the same open cover. -/
def piece : Option ι → CollaredSheet W (⋃ i, (balls i).openBall)
  | none => A.exterior
  | some i => (A.coupon i).piece

/-- F l.698–713. The overlap rules of the coupon reading apply to every pair
in its open cover. -/
theorem piece_compatible : ∀ i j : Option ι, (A.piece i).Compatible (A.piece j)
  | .none, .none => fun _ _ => ⟨Iff.rfl, rfl⟩
  | .none, .some j => A.exterior_agrees j
  | .some i, .none => fun x hx =>
      let h := A.exterior_agrees i x ⟨hx.2, hx.1⟩
      ⟨h.1.symm, h.2.symm⟩
  | .some i, .some j => A.pieces_agree i j

/-- F l.698–713. The whole surface obtained by pasting all the coupon
continuations and the exterior. -/
def sheet : CollaredSheet W (⋃ i, (balls i).openBall) :=
  CollaredSheet.ofCover A.piece A.piece_compatible

/-- F l.698–713. The sheet domains cover the ambient manifold. -/
theorem sheet_domain : A.sheet.domain = univ := by
  apply Set.eq_univ_of_forall
  exact fun x =>
    let hx : x ∈ A.exterior.domain ∪ (⋃ i, (A.coupon i).piece.domain) :=
      A.covers.symm ▸ mem_univ x
    hx.elim (fun h => mem_iUnion.mpr ⟨.none, h⟩)
      (fun h => (mem_iUnion.mp h).elim fun i hi => mem_iUnion.mpr ⟨.some i, hi⟩)

/-- F l.583–598 and 698–713. Assemble the framed filling, keeping the exact input
charts, collars, links and dependent labels. The equivalence only enumerates
the already placed input balls. -/
def toFilling {n : ℕ} (e : Fin n ≃ ι) : Filling H W o c :=
  A.sheet.toFilling balls e A.sheet_domain A.disjoint
    (fun i => (balls i).collaredBy_of_agree (A.coupon i).ball_in_piece
      (A.coupon i).piece.open_domain
      (fun x hx =>
        let h := CollaredSheet.coverSurface_agrees A.piece A.piece_compatible (.some i) x hx
        ⟨h.1.symm, h.2.symm⟩) (A.coupon i).radial)
    (A.end_eq.mono fun x hx =>
      let h := CollaredSheet.coverSurface_agrees A.piece A.piece_compatible .none x hx.1
      ⟨h.2.trans hx.2.1, h.1.trans hx.2.2⟩)

/-- F l.583–598. The reconstructed input has the original coupon tag, original
chart, and lies strictly between the same two cuts. -/
theorem toFilling_coupon {n : ℕ} (e : Fin n ≃ ι) (i : Fin n) :
    (A.toFilling e).tag i = (balls (e i)).couponLabel ∧
      (A.toFilling e).chart i = (balls (e i)).chart ∧
      (balls (e i)).closedBall ⊆ height ⁻¹' Ioo (a (e i)) (b (e i)) :=
  ⟨rfl, rfl, (A.coupon (e i)).ball_between_cuts⟩

/-- F l.583–598. The assembled filling retains the chosen exterior carrier
and full defining equation on its open extension. -/
theorem toFilling_agrees_exterior {n : ℕ} (e : Fin n ≃ ι) :
    AgreeOn (A.toFilling e).surface A.exterior.surface A.exterior.domain :=
  CollaredSheet.coverSurface_agrees A.piece A.piece_compatible .none

/-- F l.583–598. The assembled filling agrees with each input piece on its
open extension, including the full radial framing of that coupon. -/
theorem toFilling_agrees_coupon {n : ℕ} (e : Fin n ≃ ι) (i : ι) :
    AgreeOn (A.toFilling e).surface (A.coupon i).piece.surface (A.coupon i).piece.domain :=
  CollaredSheet.coverSurface_agrees A.piece A.piece_compatible (.some i)

end CouponAssembly
end Coupons

section DesignB

universe v

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {ι : Type} {balls : ι → PastingBall H o}
  {height : X → ℝ} {a b : ι → ℝ} {S : Syntax.{0, v} (Filling H X o c)}

/-- F l.589–598, 698–713. When the chosen exterior covers the retained
protected region and its padded product tubes, coupon assembly keeps the
same Design B profiles as the original filling. -/
theorem CouponAssembly.toFilling_hasProductCollars (A : CouponAssembly balls c height a b)
    {n : ℕ} (e : Fin n ≃ ι) (B : BallReadingContext S) {F : Filling H X o c}
    (hF : B.HasProductCollars F) (he : AgreeOn A.exterior.surface F.surface A.exterior.domain)
    (hC : ∀ z ∈ Metric.closedBall (0 : E4) 1,
      B.chart.val z ∈ closure (B.collars : Set X) → B.chart.val z ∈ A.exterior.domain)
    (hP : ∀ P ∈ B.productPatches, B.chart.val '' (P.tube : Set E4) ⊆ A.exterior.domain) :
    B.HasProductCollars (A.toFilling e) :=
  ⟨fun z hz hc hs =>
    let hx := hC z hz hc
    let hj := A.toFilling_agrees_exterior e (B.chart.val z) hx
    hF.1 z hz hc ((he _ hx).1.mp (hj.1.mp hs)),
    fun P hp z hz =>
      let hx := hP P hp (mem_image_of_mem B.chart.val hz)
      let hj := A.toFilling_agrees_exterior e (B.chart.val z) hx
      let hf := he (B.chart.val z) hx
      let hp := hF.2 P hp z hz
      ⟨hj.1.trans (hf.1.trans hp.1), hj.2.trans (hf.2.trans hp.2)⟩⟩

end DesignB
end ExoticS4.Movie
