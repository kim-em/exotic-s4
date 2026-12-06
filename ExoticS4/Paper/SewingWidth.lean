module

public import ExoticS4.Lib.Gluing.SweepWidth
public import ExoticS4.Lib.Homological.DGCat.FullBar
public import ExoticS4.Lib.Homological.DGCat.DerivedCapTensor
public import ExoticS4.Lib.Homological.DGCat.BarModuleAssoc
public import ExoticS4.Paper.MatchedPin

/-!
# The sewing on arguments disjoint from the marked cuts

We use the localized dg model on geometric generating tuples and keep the full Hom
complexes between tuples disjoint from the slots and pants cuffs (X l.1991–1997,
2023–2038). This defines the restricted bar and its map before proving width reduction.
-/

@[expose] public section

namespace ExoticS4

open Set TensorProduct

variable {k : Type} [Field k] [CharZero k]

/-- The three placed Heegaard pages, with the sweep collar slices on the actual
pants cuffs of the pin (X l.1991–1997, 2025–2028). -/
structure InitialPageMarking {p₁ p₂ : ℕ} (K : KnotBarSphere p₁ p₂) (pin : MatchedPin k K.bars)
    (T : ThomModel) where
  /-- The pin uses the same bar factors as their placements in the knot-bar sphere. -/
  bar_eq : ∀ i, (pin.marking i).bar = (K.placedBar i).marked
  /-- The three additional cuts of the four-manifold. -/
  cut : Fin 3 → Cut K.X
  /-- The product chart on each cut face, using the regular circle and Heegaard surface. -/
  chart : ∀ i, (Circle × (pin.marking i).splitting.surface.carrier) ≃ₜ (cut i).Face
  /-- The chart agrees with the placement of the corresponding bar product. -/
  chart_eq : ∀ i z a, (chart i (z, a)).val = (K.placedBar i).place (z,
    cast (congrArg (fun b : MarkedBarSpace K.bars i => b.space.carrier) (bar_eq i))
      ((pin.marking i).splitting.surface.incl a))
  /-- The three face categories use the Thom model of the exterior cut. -/
  face : ∀ i, FaceTheory k K.o (cut i) T
  /-- The adapted tangle presentations and sweep collars on these faces. -/
  geometry : ∀ i, SweepFaceGeometry (face i)
  /-- Every sweep collar on a page corresponds to one cuff of its marked pants. -/
  cuffIndex : ∀ i, Fin (3 * (pin.marking i).genus - 3) ≃ Fin (geometry i).geometry.numCuts
  /-- The central slice of the sweep collar is the product with the embedded cuff. -/
  cuffSlice_eq : ∀ i e, (geometry i).geometry.slice (cuffIndex i e) 0 =
    range (fun z : Circle × Circle => chart i (z.1, (pin.marking i).embeddedPants.cuff e z.2))

variable {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {T : ThomModel}
  {F : FaceTheory k K.o K.cutY T} {pin : MatchedPin k K.bars}

/-- The localized sewing on the full geometric generating tuples (X l.2023–2028).
The localized Hom complexes and cap modules are the inputs of F:5.3. The exterior
collars are supplied with their slot markings. The marked tuple of presentations
for each object identifies its actual wire intersections at every cut. -/
structure MarkedInitialSewing (Y : SweepFaceGeometry F) (P : InitialPageMarking K pin T) where
  /-- The eleven marked slot tori placed on the actual exterior cut. -/
  slotTorus : Fin 11 → C(Circle × Circle, K.cutY.Face)
  /-- Every sweep collar of the exterior face corresponds to one of its slots. -/
  slotIndex : Fin 11 ≃ Fin Y.geometry.numCuts
  /-- The central slice of that collar has the carrier of the corresponding slot torus. -/
  slotSlice_eq : ∀ e, Y.geometry.slice (slotIndex e) 0 = range (slotTorus e)
  /-- The localized dg model on the geometric generators of the four faces. -/
  localized : DGCat k
  /-- The exterior tangle and the three page tangles assigned to a generator. -/
  presentation : localized.Obj ≃
    (Y.geometry.AdaptedPresentation × ∀ i, (P.geometry i).geometry.AdaptedPresentation)
  /-- The positive cap coefficient on the localized generators. -/
  pos : localized.RightModule
  /-- The negative cap coefficient on the localized generators. -/
  neg : localized.LeftModule

namespace MarkedInitialSewing

variable {Y : SweepFaceGeometry F} {P : InitialPageMarking K pin T}
  (S : MarkedInitialSewing Y P)

/-- The exterior width counts at the eleven slot tori (X l.2025–2028). -/
noncomputable def slotWidth (a : S.localized.Obj) (e : Fin 11) (i : Fin Y.geometry.numColors) : ℕ :=
  (S.presentation a).1.width (S.slotIndex e) i

/-- The page width counts at the actual marked pants cuffs (X l.2025–2028). -/
noncomputable def cuffWidth (a : S.localized.Obj) (j : Fin 3)
    (e : Fin (3 * (pin.marking j).genus - 3)) (i : Fin (P.geometry j).geometry.numColors) : ℕ :=
  ((S.presentation a).2 j).width (P.cuffIndex j e) i

/-- Eligibility for the width-zero full subcategory (X l.2025–2028). -/
def Zero (a : S.localized.Obj) : Prop :=
  (∀ e i, S.slotWidth a e i = 0) ∧ (∀ j e i, S.cuffWidth a j e i = 0)

private theorem width_zero_iff_disjoint {M : Type} [TopologicalSpace M]
    {G : SweepGeometry M T} (p : G.AdaptedPresentation) (e : Fin G.numCuts) (i : Fin G.numColors) :
    p.width e i = 0 ↔ Disjoint (p.toLiftedPresentation.wire i) (G.slice e 0) := by
  simpa only [Nat.not_lt, Nat.le_zero, Set.not_nonempty_iff_eq_empty,
    Set.disjoint_iff_inter_eq_empty, SweepGeometry.LiftedPresentation.configuration] using
    not_congr (p.width_pos_iff e i)

/-- Width zero means disjointness from all designated slots and the placed cuff tori
(X l.2025–2028). A tuple with a wire through one of these slices cannot be retained. -/
theorem zero_iff_disjoint (a : S.localized.Obj) : S.Zero a ↔
    (∀ e i, Disjoint ((S.presentation a).1.toLiftedPresentation.wire i)
      (range (S.slotTorus e))) ∧
    (∀ j e i, Disjoint (((S.presentation a).2 j).toLiftedPresentation.wire i)
      (range (fun z : Circle × Circle =>
        P.chart j (z.1, (pin.marking j).embeddedPants.cuff e z.2)))) := by
  simp only [Zero, slotWidth, cuffWidth, width_zero_iff_disjoint, S.slotSlice_eq, P.cuffSlice_eq]

/-- The tuple of the actual empty presentations on the four faces (X l.2036). -/
def empty : S.localized.Obj :=
  S.presentation.symm (Y.vacuum, fun i => (P.geometry i).vacuum)

/-- The geometric empty tuple belongs to the width-zero subcategory (X l.2036). -/
theorem empty_zero : S.Zero S.empty := by
  simpa only [Zero, slotWidth, cuffWidth, empty, Equiv.apply_symm_apply] using
    And.intro (fun e i => Y.vacuum_width (S.slotIndex e) i)
      (fun j e i => (P.geometry j).vacuum_width (P.cuffIndex j e) i)

/-- The initial localized sewing on all geometric tuples (X l.2023–2024).
The ground-field bar computes the derived coend by resolving the negative
cap (F l.3014–3017). -/
noncomputable def Wini : GComplex k :=
  DGCat.barTensor S.pos S.neg

/-- The marked sewing is computed by the balanced tensor with the free
resolution of the negative cap. The zigzag compares the two models at the
scalar endpoints of the bimodule comparison (F l.3014–3017, X l.2032–2038). -/
theorem Wini_derivedCapTensor :
    let N := S.neg.asBimodule
    let M := S.pos.asBimodule
    (((Strict.Bimodule.leftCapResolutionAug N).tensor
      (Strict.Bimodule.Hom.id M)).app () ()).QuasiIso ∧
      ((Strict.Bimodule.leftCapTensorComparison N M).app () ()).QuasiIso :=
  Strict.Bimodule.leftCapTensor_zigzag S.neg.asBimodule S.pos.asBimodule () ()

/-- The bar on the full subcategory at width zero, with the same caps restricted
to this subcategory (X l.2025–2028). -/
noncomputable def Wzero : GComplex k :=
  DGCat.fullBar S.Zero S.pos S.neg

/-- The map of sewings induced by the marked full subcategory inclusion (X l.2032–2038). -/
noncomputable def zeroIncl : GComplex.Hom S.Wzero S.Wini :=
  DGCat.fullBarInclusion S.Zero S.pos S.neg

/-- The length-zero pairing at the marked empty tuple in the restricted bar
(X l.2036, 8165–8168). -/
noncomputable def emptyPair : GComplex.Hom
    ((S.pos.obj S.empty).tensor (S.neg.obj S.empty)) S.Wzero :=
  let I := S.localized.fullInclusion S.Zero
  DGCat.barPair (I.restrictRight S.pos) (I.restrictLeft S.neg) ⟨S.empty, S.empty_zero⟩

/-- Inserting any two cap chains at the marked empty tuple commutes with the width
inclusion (X l.2036, 2251–2252). -/
theorem zeroIncl_emptyPair (x : (S.pos.obj S.empty).V) (y : (S.neg.obj S.empty).V) :
    S.zeroIncl.f (S.emptyPair.f (x ⊗ₜ y)) = (DGCat.barPair S.pos S.neg S.empty).f (x ⊗ₜ y) :=
  DGCat.fullBarInclusion_pair S.Zero S.pos S.neg ⟨S.empty, S.empty_zero⟩ x y

/-- Pair at the empty tuple on cohomology with the given negative cap class
(X l.8165–8168). -/
noncomputable def pasteEmpty (y : (S.neg.obj S.empty).H) : (S.pos.obj S.empty).H →ₗ[k] S.Wzero.H :=
  S.emptyPair.mapH₂.flip y

end MarkedInitialSewing

end ExoticS4
