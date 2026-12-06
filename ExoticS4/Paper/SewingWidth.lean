module

public import ExoticS4.Lib.Gluing.SweepWidth
public import ExoticS4.Lib.Homological.DGCat.FullBar
public import ExoticS4.Lib.Homological.DGCat.DerivedCapTensor
public import ExoticS4.Lib.Homological.DGCat.BarModuleAssoc
public import ExoticS4.Lib.Homological.DGCat.CohomologyBarFaces
public import ExoticS4.Lib.Homological.Filtration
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

omit [CharZero k] in
/-- A width transition is a quasi-isomorphism if its cofiber has the resolved
quotient-bar model and the ground-field quotient bar has empty exterior support.
The comparison of the models uses the free resolution of the left quotient cap
(F l.3014–3017, X l.2224–2244). -/
theorem widthStep_quasiIso_of_resolvedSupport {A B : GComplex k} (f : GComplex.Hom A B)
    {E C F : DGCat k} (P : Strict.Bimodule E C) (Q : Strict.Bimodule C F) (a : E.Obj) (b : F.Obj)
    (q : GComplex.Hom (GComplex.cone f) ((P.leftCapResolution.tensor Q).obj a b))
    (hq : q.QuasiIso) {R : Type*} [CommRing R]
    [Module R (DGCat.barTensor (Q.right b) (P.left a)).H]
    (hSupport : Module.support R (DGCat.barTensor (Q.right b) (P.left a)).H = ∅) :
    f.QuasiIso := by
  apply f.quasiIso_of_acyclic_cone
  intro ξ
  have hzero := (Module.support_eq_empty_iff (R := R)).mp hSupport
  let c := (Strict.Bimodule.leftCapTensorComparison P Q).app a b
  have hc := Strict.Bimodule.leftCapTensorComparison_quasiIso P Q a b
  exact hq.1 ((hc.1 ((hzero.elim (c.mapH (q.mapH ξ)) 0).trans (map_zero c.mapH).symm)).trans
    (map_zero q.mapH).symm)

section QuotientSupport

variable {E C D : DGCat k} (P : Strict.Bimodule E C) (Q : Strict.Bimodule C D)
  (a : E.Obj) (b : D.Obj)

local notation "Mcap" => Q.right b
local notation "Ncap" => P.left a
local notation "Bar" => DGCat.barTensor Mcap Ncap
local notation "GradedBar" => DGCat.barTensor (DGCat.RightModule.cohomology Mcap)
  (DGCat.LeftModule.cohomology Ncap)

omit [CharZero k] in
/-- The graded support test suffices at a width step whose cofiber is identified
with the resolved quotient pairing. Exterior compatibility is required on the
total field bar and on the second-page summands of the graded pairing
(F l.3014–3021, 3039–3048, X l.2224–2244). -/
theorem widthStep_quasiIso_of_resolvedGradedSupport {A B : GComplex k} (f : GComplex.Hom A B)
    (q : GComplex.Hom (GComplex.cone f) ((P.leftCapResolution.tensor Q).obj a b))
    (hq : q.QuasiIso) {R : Type*} [CommRing R]
    [Module R (Bar).H] [Module R (GradedBar).H]
    (lift : R → (Bar).V →ₗ[k] (Bar).V)
    (hLength : ∀ r, DGCat.PreservesLengthLinear Mcap Ncap (lift r))
    (hComm : ∀ r x, lift r ((Bar).d x) = (Bar).d (lift r x))
    (hTotal : ∀ r ξ, GComplex.mapTotalH (lift r) (hComm r) ξ = r • ξ)
    (hGraded : ∀ r n ξ, DGCat.barPageTwoToGradedPairing Mcap Ncap n
      (DGCat.barPageTwoMap Mcap Ncap (lift r) (hLength r) (hComm r) n ξ) =
        r • DGCat.barPageTwoToGradedPairing Mcap Ncap n ξ)
    (hSupport : Module.support R (GradedBar).H = ∅) : f.QuasiIso :=
  widthStep_quasiIso_of_resolvedSupport f P Q a b q hq
    (Set.eq_empty_iff_forall_notMem.2 fun p =>
      DGCat.bar_notMem_support_of_gradedPairing Mcap Ncap p lift hLength hComm hTotal hGraded
        (fun hp => Set.notMem_empty p (hSupport ▸ hp)))

end QuotientSupport

omit [CharZero k] in
private theorem widthFiltration_incl_quasiIso {A : GComplex k} (T : GComplex.Filtration A)
    (h : ∀ n, (T.next n).QuasiIso) : (T.incl 0).QuasiIso := by
  have incl_next (n : ℕ) (ξ : (T.stage n).H) :
      (T.incl (n + 1)).mapH ((T.next n).mapH ξ) = (T.incl n).mapH ξ :=
    (GComplex.Hom.mapH_comp (T.incl (n + 1)) (T.next n) ξ).symm.trans
      (GComplex.Hom.mapH_congr (T.incl_next n) ξ)
  constructor
  · apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun ξ hξ => ?_
    obtain ⟨m, hm⟩ := T.separated 0 ξ hξ
    induction m with
    | zero => exact hm
    | succ m ih =>
      exact ih ((h (0 + m)).1 (hm.trans (map_zero (T.next (0 + m)).mapH).symm))
  · intro ξ
    obtain ⟨n, η, rfl⟩ := T.exhaustive ξ
    induction n with
    | zero => exact ⟨η, rfl⟩
    | succ n ih =>
      obtain ⟨η', rfl⟩ := (h n).2 η
      obtain ⟨ζ, hζ⟩ := ih η'
      exact ⟨ζ, hζ.trans (incl_next n η').symm⟩

/-- An exhaustive width filtration gives the marked width-zero equivalence
once every transition is a quasi-isomorphism and its first stage reads the
actual marked inclusion (X l.2221–2245). -/
theorem zeroIncl_quasiIso_of_widthFiltration (T : GComplex.Filtration S.Wini)
    (zero : GComplex.Hom S.Wzero (T.stage 0)) (hzero : zero.QuasiIso)
    (hIncl : ∀ x, (T.incl 0).f (zero.f x) = S.zeroIncl.f x)
    (hSteps : ∀ n, (T.next n).QuasiIso) : S.zeroIncl.QuasiIso := by
  have h := (widthFiltration_incl_quasiIso T hSteps).comp hzero
  exact show Function.Bijective S.zeroIncl.mapH from
    (show (T.incl 0).mapH ∘ zero.mapH = S.zeroIncl.mapH from
      funext fun ξ => (GComplex.Hom.mapH_comp (T.incl 0) zero ξ).symm.trans
        (GComplex.Hom.mapH_congr hIncl ξ)) ▸ h

/-- The total width of the marked tuple, summed across all designated tori
and colors (X l.2025–2028, 2223–2224). -/
noncomputable def totalWidth (a : S.localized.Obj) : ℕ :=
  (∑ e, ∑ i, S.slotWidth a e i) + ∑ j, ∑ e, ∑ i, S.cuffWidth a j e i

/-- Bounding total width by zero selects exactly the prescribed full
subcategory (X l.2027–2028). -/
theorem zero_iff_totalWidth_le_zero (a : S.localized.Obj) :
    S.Zero a ↔ S.totalWidth a ≤ 0 := by
  simp only [Zero, totalWidth, Nat.le_zero, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff,
    Finset.mem_univ, true_implies]

/-- Full geometric bars bounded by the specified index (X l.2223–2225, 2244–2245). -/
noncomputable def indexFiltration (w : S.localized.Obj → ℕ) : GComplex.Filtration S.Wini :=
  GComplex.Subcomplex.filtration (DGCat.fullBarWidthSubcomplex S.pos S.neg w)
    (DGCat.fullBarWidthSubcomplex_mono S.pos S.neg w) fun x => by
      obtain ⟨n, hn⟩ := DGCat.fullBarInclusion_eventually_range S.pos S.neg w x
      exact ⟨n, hn n le_rfl⟩

private theorem zeroIncl_quasiIso_of_indexSteps (w : S.localized.Obj → ℕ)
    (hz : ∀ a, S.Zero a ↔ w a ≤ 0)
    (hSteps : ∀ n, ((S.indexFiltration w).next n).QuasiIso) : S.zeroIncl.QuasiIso := by
  let zeroToBound := DGCat.fullBarMap S.pos S.neg (fun c => (hz c).mp)
  let boundToStage := DGCat.fullBarToWidthSubcomplex S.pos S.neg w 0
  have h₀ := DGCat.fullBarMap_quasiIso_of_iff S.Zero S.pos S.neg hz
  have h₁ := DGCat.fullBarToWidthSubcomplex_quasiIso S.pos S.neg w 0
  refine S.zeroIncl_quasiIso_of_widthFiltration (S.indexFiltration w)
    (boundToStage.comp zeroToBound) ?_ ?_ hSteps
  · change Function.Bijective (boundToStage.comp zeroToBound).mapH
    convert h₁.comp h₀ using 1
    exact funext (GComplex.Hom.mapH_comp boundToStage zeroToBound)
  · exact DGCat.fullBarInclusion_map S.pos S.neg (fun c => (hz c).mp)

/-- For any indexing of the marked tuples with the prescribed zero stage,
the width-zero comparison follows from the transitions between full
restricted bars. These are the maps to which the quotient cofiber test applies
(X l.2221–2245). -/
theorem zeroIncl_quasiIso_of_indexBarMaps (w : S.localized.Obj → ℕ)
    (hz : ∀ a, S.Zero a ↔ w a ≤ 0)
    (hSteps : ∀ n : ℕ, (DGCat.fullBarMap S.pos S.neg
      (P := fun a => w a ≤ n) (Q := fun a => w a ≤ n + 1)
      (fun _ h => h.trans (Nat.le_succ n))).QuasiIso) : S.zeroIncl.QuasiIso := by
  apply S.zeroIncl_quasiIso_of_indexSteps w hz
  intro n
  let step := DGCat.fullBarMap S.pos S.neg
    (P := fun a => w a ≤ n) (Q := fun a => w a ≤ n + 1)
    (fun _ h => h.trans (Nat.le_succ n))
  let src := DGCat.fullBarToWidthSubcomplex S.pos S.neg w n
  let dst := DGCat.fullBarToWidthSubcomplex S.pos S.neg w (n + 1)
  let next := (S.indexFiltration w).next n
  have hc (x : (DGCat.fullBar (fun a => w a ≤ n) S.pos S.neg).V) :
      next.f (src.f x) = dst.f (step.f x) :=
    Subtype.ext (DGCat.fullBarInclusion_map S.pos S.neg
      (fun _ h => h.trans (Nat.le_succ n)) x).symm
  have heq : next.mapH ∘ src.mapH = dst.mapH ∘ step.mapH :=
    funext fun x => (GComplex.Hom.mapH_comp next src x).symm.trans
      ((GComplex.Hom.mapH_congr hc x).trans (GComplex.Hom.mapH_comp dst step x))
  have hcomp : Function.Bijective (next.mapH ∘ src.mapH) :=
    heq.symm ▸ (DGCat.fullBarToWidthSubcomplex_quasiIso S.pos S.neg w (n + 1)).comp
      (hSteps n)
  exact (Function.Bijective.of_comp_iff next.mapH
    (DGCat.fullBarToWidthSubcomplex_quasiIso S.pos S.neg w n)).mp hcomp

/-- The exhaustive filtration of the marked ground-field sewing by its full
bars up to the indicated total width (X l.2223–2225, 2244–2245). -/
noncomputable def widthFiltration : GComplex.Filtration S.Wini :=
  S.indexFiltration S.totalWidth

/-- The actual marked width-zero inclusion is a quasi-isomorphism once the
transitions of its total-width filtration are quasi-isomorphisms
(X l.2221–2245). The initial stage uses the original cap restrictions. -/
theorem zeroIncl_quasiIso_of_widthSteps
    (hSteps : ∀ n, (S.widthFiltration.next n).QuasiIso) : S.zeroIncl.QuasiIso :=
  S.zeroIncl_quasiIso_of_indexSteps S.totalWidth S.zero_iff_totalWidth_le_zero hSteps

/-- The marked width-zero comparison from the transitions between full
restricted bars. These are the maps to which the quotient cofiber test applies
(X l.2221–2245). -/
theorem zeroIncl_quasiIso_of_widthBarMaps
    (hSteps : ∀ n : ℕ, (DGCat.fullBarMap S.pos S.neg
      (P := fun a => S.totalWidth a ≤ n) (Q := fun a => S.totalWidth a ≤ n + 1)
      (fun _ h => h.trans (Nat.le_succ n))).QuasiIso) : S.zeroIncl.QuasiIso :=
  S.zeroIncl_quasiIso_of_indexBarMaps S.totalWidth S.zero_iff_totalWidth_le_zero hSteps

end MarkedInitialSewing

end ExoticS4
