/-
Paper X, Part IV, Sections 11 and 13: the page estimate and survival under sewing.
-/
module

public import ExoticS4.Paper.Polygon
public import ExoticS4.Paper.Handles.JetTelescope
public import ExoticS4.Lib.Homological.DGCat.CommonDiagonal
public import ExoticS4.Lib.Homological.DGCat.MarkedInduction
public import ExoticS4.Lib.Homological.Filtration
public import ExoticS4.Paper.PageEstimate.TestModel

/-!
# The page estimate and Theorem 13.1 (paper X, Sections 11 and 13)

`PageEstimate M` is the structure parameter for the four-holed-page analysis of the cap of `O`
(Section 11) and the comparison diagram (13.1) of seam algebras (Section 13). Blueprint nodes
IV.1-IV.12.

Theorem 11.1 is assembled here from the fields by induction on node intersection numbers.
Theorem 13.1 is stated as a theorem about the structure; its proof in the paper
(X l.8137-8155) is pure homological algebra from Theorem 11.1 at the final localization,
strictness of the arrows of (13.1), the sector decomposition and Theorem 10.6. It is proved
here from the fields through `DGCat.sector_survival`.

**Interface warnings.**
* The transfer of Theorem 11.1 from the ordinary to the final localization is one sentence in
  the source: "Its estimate extends across first-jet inversion by restricting the localized
  test module to the ordinary algebra before tensoring" (X l.7962-7964; also l.7687-7688).
  Both tested comparisons are derived from the single square `markedLocalization`.
* The framing and shift table of Section 11.5 (X l.7289-7456, table at l.7449-7452) is read
  off Figures 7 and 8. Its support consequence is part of `pageTests.geometry`, on the
  actual placed parallel presentations and with the source vacuum action retained.
* Diagram (13.1) is recorded sector by sector (review `blueprint/astra-skeleton-review.md`,
  item 3): the unprojected map `F' → F₁` adjoins a square root and is not strict, so only the
  projections `F' → F₁^χ → F₂^χ → R_f^χ` appear. The maps of relative diagonals factor through
  the common model in `diagram`. The resulting cofiber comparisons transport strictness.
* Every functor along which a bound is transported is surjective on objects (review item 2).
-/

@[expose] public section

namespace ExoticS4

variable {k : Type} [Field k] [CharZero k]

/-- **A resolution by cells that are retracts of shifted test modules** (Proposition 9.2,
node III.17; X l.5805-5811): "It has an increasing filtration induced by the counit
resolution. Each layer is built by retracts and successive extensions, allowing filtered
colimits, from sums of representable presheaves ... shifted up in `δ` by nonnegative amounts."

* `filtration`: the filtration by bar length of the counit resolution, and inside each layer
  the filtration by cells, after tensoring with a test module (X l.6845-6847: "Evaluation at
  `b` respects its endomorphism action, so this gives a filtration by modules"). The filtration
  is one of modules, so it is asked for every right module `T`, with no bound on `T`: the
  regular right module then gives the untested filtration
  (`CellResolution.cohGE_obj` in `PageEstimate/RegularModule.lean`), and a residue field
  gives the fibre (`CellResolution.cohGE_tensor`).
* `retract`: each cell is a summand of a test module shifted up in `δ` by `shift p n ≥ 0`
  (X l.6847-6851). Recorded on cohomology after tensoring: an injection that lowers the degree
  `δ` by the shift.

The index type of the test modules must be inhabited for a resolution to exist. -/
structure CellResolution {C : DGCat k} {ι : Type} (test : ι → C.LeftModule)
    (V : C.LeftModule) where
  /-- The cells of the resolution: `cell p n` is the `n`-th cell of bar length `p`. -/
  cell : ℕ → ℕ → C.LeftModule
  /-- The test module of which a cell is a shifted summand. -/
  label : ℕ → ℕ → ι
  /-- The shift of a cell, up in `δ`. -/
  shift : ℕ → ℕ → ℕ
  filtration : ∀ T : C.RightModule,
    GComplex.DoubleFiltered (DGCat.barTensor T V) (fun p n => DGCat.barTensor T (cell p n))
  retract : ∀ (p n : ℕ) (T : C.RightModule),
    ∃ r : (DGCat.barTensor T (cell p n)).H →ₗ[k] (DGCat.barTensor T (test (label p n))).H,
      Function.Injective r ∧ ∀ (d : ℤ), ∀ x ∈ (DGCat.barTensor T (cell p n)).Hδ d,
        r x ∈ (DGCat.barTensor T (test (label p n))).Hδ (d - shift p n)

omit [CharZero k] in
/-- **Lemma 11.2 on one test module** (node IV.2; X l.6866-6868). If the Homs (11.3) tensored
with a right module `T` have no cohomology in negative `δ`, neither has the resolved module
tensored with `T`: "the layers of both filtrations therefore have nonnegative cohomology. The
bound passes to each finite skeleton and then to their filtered colimit." Only the one module
`T` is tested, and nothing is asked of it. -/
theorem CellResolution.cohGE_tensor {C : DGCat k} {ι : Type} {test : ι → C.LeftModule}
    {V : C.LeftModule} (R : CellResolution test V) (T : C.RightModule)
    (h : ∀ l, (DGCat.barTensor T (test l)).CohGE 0) : (DGCat.barTensor T V).CohGE 0 := by
  refine (R.filtration T).cohGE fun p n m hm => ?_
  rw [eq_bot_iff]
  intro ξ hξ
  obtain ⟨r, hr, hdeg⟩ := R.retract p n T
  have h1 := hdeg m ξ hξ
  rw [h (R.label p n) (m - R.shift p n) (by omega), Submodule.mem_bot] at h1
  rw [Submodule.mem_bot]
  exact hr (h1.trans (map_zero r).symm)

omit [CharZero k] in
/-- **Lemma 11.2, the estimate** (node IV.2; X l.6866-6868): "After tensoring with any
nonnegative right test module, the layers of both filtrations therefore have nonnegative
cohomology. The bound passes to each finite skeleton and then to their filtered colimit." -/
theorem CellResolution.hasRelativeBound {C : DGCat k} {ι : Type} {test : ι → C.LeftModule}
    {V : C.LeftModule} (R : CellResolution test V) (h : ∀ l, (test l).HasRelativeBound 0) :
    V.HasRelativeBound 0 :=
  fun T hT => R.cohGE_tensor T fun l => h l T hT

/-- The two b-slots on polygon 2 incident to seam 1 (X l.583–591, l.2820–2827). -/
def incidentSlots : Fin 2 → Fin 11 := ![slotOneFour, 5]

/-- The page estimates and comparison diagram prior to the vacuum-sign calculation
(X 6764–6839, 7962–8094). -/
structure PageEstimateData {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
    {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} (M : PolygonModule S) where
  /-- `R'_o`: the boundary algebra with seam 3 omitted, at the ordinary localization
  (node IV.1; X l.6764-6839). -/
  R3o : DGCat k
  /-- Its object. -/
  pt3o : R3o.Obj
  /-- The map `R'_o → R` through which `K_O(e)` is restricted (X l.6736-6737). -/
  omit3o : DGCat.DGFunctor R3o S.R
  /-- The empty filling, as an element of the restricted module. -/
  kO3 : ((omit3o.restrictLeft S.Kmod).obj pt3o).V
  kO3_closed : ((omit3o.restrictLeft S.Kmod).obj pt3o).d kO3 = 0
  kO3_deg : kO3 ∈ ((omit3o.restrictLeft S.Kmod).obj pt3o).deg 0 0
  omit3o_pt : omit3o.obj pt3o = S.pt
  kO3_eq : HEq kO3 S.kO
  /-- The placed page geometry and its reflected source-localized vacuum action
  (node IV.1, X l.6764–6839). Counts and tests are read on its actual simple labels. -/
  pageGeometry : PageCalculation.PageTestGeometry R3o pt3o
  /-- Uniform geometric support comparisons for all truncated tests (nodes IV.3–IV.7). -/
  pageTests : PageCalculation.PageTestModel pageGeometry
  /-- **Proposition 9.2 for the cap of the filling** (nodes III.17, IV.2; X l.5805-5811,
  6842-6851): the counit resolution of `K_O(e)_o`, evaluated at the vacuum pair, has cells that
  are "shifts and summands of the Homs in (11.3)". -/
  resK : CellResolution pageGeometry.test (omit3o.restrictLeft S.Kmod)
  /-- **The same resolution for the cofibre of the free module** (node IV.2; X l.6852-6868):
  "the regular summand maps to the cap by the ordinary vacuum map of Theorem 11.1. Forming the
  cofiber removes exactly this summand from the length-zero term. The other blocks there, and
  every positive-length layer, retain the cell bound." -/
  resCone : CellResolution pageGeometry.test
    (DGCat.LeftModule.cone ((omit3o.restrictLeft S.Kmod).ofElement pt3o kO3 kO3_closed kO3_deg))
  /-- `R'_f = R̂₃ = B ⊗_{E_b} R_H`: the boundary algebra with seam 3 omitted, at the final
  localization (X l.7979). -/
  R3f : DGCat k
  /-- The map `R'_f → R_f`, inserting the unit of `R_A` (X l.7979, 7999-8000). It covers the
  objects of `R_f`. -/
  omit3f : DGCat.DGFunctor R3f M.Rf
  omit3f_surj : Function.Surjective omit3f.obj
  /-- The algebra `F' = B ⊗_{C_b} S_H` at the source of diagram (13.1) (node IV.10;
  X l.7979): "In `F'` the three neighboring pants are classical and `A` is absent". -/
  Fp : DGCat k
  /-- The base object of `F'`. -/
  ptF : Fp.Obj
  /-- The lower path `F' → R̂₃` (X l.7985-7987): "we first replace the neighboring pants by
  their full algebras, reaching the algebra of the page estimate". -/
  lower : DGCat.DGFunctor Fp R3f
  lower_surj : Function.Surjective lower.obj
  /-- "The arrow `F' → R̂₃` is strict" (node IV.10; X l.8013-8016). -/
  lower_strict : lower.IsStrict
  /-- The base objects correspond under the lower path. -/
  lower_pt : omit3f.obj (lower.obj ptF) = M.ptf
  /-- The further inversion of first jets `R'_o → R'_f` (X l.7605-7606: "the subscript `o`
  denotes ordinary localization and `f` the further inversion of first jets"). -/
  loc3 : DGCat.DGFunctor R3o R3f
  /-- The ordinary and final empty fillings use the same object under localization
  (X l.7624–7632). -/
  loc3_pt : loc3.obj pt3o = lower.obj ptF
  /-- The eleven ordinary collar placements, including the three exposed collars
  when the seam is omitted (X l.7624–7632, l.7975–7981). -/
  ordinarySlot : ∀ e, DGCat.DGFunctor (S.slotAlg e) R3o
  ordinarySlot_vacuum : ∀ e, (ordinarySlot e).comp omit3o = S.slotToR e
  ordinarySlot_pt : ∀ e, (ordinarySlot e).obj (M.slotVacuum e) = pt3o
  /-- The same marked placements in the final model (X l.7997–8014). -/
  localizedSlot_vacuum : ∀ e, ((ordinarySlot e).comp loc3).comp omit3f =
    (S.slotToR e).comp M.vacuumToFinal
  /-- The placed first jets act invertibly on the localized Hom complexes at
  their marked end (X l.6042–6063, l.8003–8014). -/
  invertedSlotJets : ∀ e a,
    ((M.slotFirstJet e).placedNext ((ordinarySlot e).comp loc3)
      (M.slotVacuum e) a 0).QuasiIso
  /-- One comparison of the induced vacuum arrow with the final vacuum arrow, at
  the localized object. The tested module and cofiber comparisons follow from this
  square (X l.7624–7632, l.7687–7689, l.7962–7964). -/
  markedLocalization : DGCat.DGFunctor.MarkedInduction loc3
    ((omit3o.restrictLeft S.Kmod).ofElement pt3o kO3 kO3_closed kO3_deg)
    (loc3_pt.symm ▸ (omit3f.restrictLeft M.Kf).ofElement (lower.obj ptF)
      (M.Kf.elemAt lower_pt M.kOf) (M.Kf.elemAt_closed lower_pt M.kOf_closed)
      (M.Kf.elemAt_deg lower_pt M.kOf_deg))
  /-- The sector factors `F₁^χ` of `F₁ = S_A ⊗_{J_a} F'` (X l.7982, 8068-8072). -/
  F1 : Bool → DGCat k
  /-- The sector factors `F₂^χ` of `F₂ = R_A ⊗_{C_a} F'` (X l.7982, 8068-8072). -/
  F2 : Bool → DGCat k
  /-- The map `F' → F₁^χ`. -/
  toF1 : ∀ χ, DGCat.DGFunctor Fp (F1 χ)
  toF1_surj : ∀ χ, Function.Surjective (toF1 χ).obj
  /-- "For each `χ`, the natural map `F' → F₁^χ` is an equivalence" (X l.8080-8087). The
  unprojected map `F' → F₁` is not: it adjoins a square root (X l.8040). -/
  toF1_equiv : ∀ χ, (toF1 χ).IsQuasiFullyFaithful
  /-- The map `F₁^χ → F₂^χ`: change (1) at `A`, from `C_a ⊗_{J_a} S_A` to `R_A`
  (X l.8019-8023), projected to the sector. -/
  f12 : ∀ χ, DGCat.DGFunctor (F1 χ) (F2 χ)
  f12_surj : ∀ χ, Function.Surjective (f12 χ).obj
  /-- The map `F₂^χ → R_f^χ`: change (2) at the three pants of `H` (X l.8024-8028), projected
  to the sector. -/
  f2R : ∀ χ, DGCat.DGFunctor (F2 χ) (M.sectors.alg χ)
  /-- Change (1) passes through the full collars at A, X l.8019–8023. -/
  F1sharp : Bool → DGCat k
  /-- Replace the transverse collars at seam 3 by full collars. -/
  f1Axis : ∀ χ, DGCat.DGFunctor (F1 χ) (F1sharp χ)
  /-- Replace the full collar extension at seam 3 by the pants algebra. -/
  f1Cuff : ∀ χ, DGCat.DGFunctor (F1sharp χ) (F2 χ)
  /-- The full-cofiber comparisons for the axis change at seam 3. -/
  f1AxisSewing : ∀ χ, Handles.SewnCofibers (M.boundaryFirstJet 3).axisFirstJet (f1Axis χ)
  /-- The full-cofiber comparisons for the cuff change at seam 3. -/
  f1CuffSewing : ∀ χ, Handles.SewnCofibers (M.boundaryFirstJet 3).fullFirstJet (f1Cuff χ)
  f1_same_seam : ∀ χ, (f1AxisSewing χ).target = (f1CuffSewing χ).source
  f12_eq : ∀ χ, f12 χ = (f1Axis χ).comp (f1Cuff χ)
  f1Axis_surj : ∀ χ, Function.Surjective (f1Axis χ).obj
  /-- Change (2) replaces pants 0, 1, and 2 in order, with the other cuts
  still present in each step (X l.8024–8028). -/
  F2afterZero : Bool → DGCat k
  /-- The algebra after replacing neighboring pants 0 and 1. -/
  F2afterOne : Bool → DGCat k
  /-- Replace the first neighboring pants. -/
  f2Zero : ∀ χ, DGCat.DGFunctor (F2 χ) (F2afterZero χ)
  /-- Replace the second neighboring pants. -/
  f2One : ∀ χ, DGCat.DGFunctor (F2afterZero χ) (F2afterOne χ)
  /-- Replace the third neighboring pants and reach the corresponding sector. -/
  f2Two : ∀ χ, DGCat.DGFunctor (F2afterOne χ) (M.sectors.alg χ)
  /-- The full-cofiber comparisons for the replacement at seam 0. -/
  f2ZeroSewing : ∀ χ, Handles.SewnCofibers (M.boundaryFirstJet 0).fullFirstJet (f2Zero χ)
  /-- The full-cofiber comparisons for the replacement at seam 1. -/
  f2OneSewing : ∀ χ, Handles.SewnCofibers (M.boundaryFirstJet 1).fullFirstJet (f2One χ)
  /-- The full-cofiber comparisons for the replacement at seam 2. -/
  f2TwoSewing : ∀ χ, Handles.SewnCofibers (M.boundaryFirstJet 2).fullFirstJet (f2Two χ)
  f2R_eq : ∀ χ, f2R χ = ((f2Zero χ).comp (f2One χ)).comp (f2Two χ)
  f2Zero_surj : ∀ χ, Function.Surjective (f2Zero χ).obj
  f2One_surj : ∀ χ, Function.Surjective (f2One χ).obj
  /-- The two incident exterior slots enter both paths through the fork
  (X l.7972–7979, l.7997–8014). -/
  forkSlot : ∀ j, DGCat.DGFunctor (S.slotAlg (incidentSlots j)) Fp
  fork_slot_lower : ∀ j, (forkSlot j).comp lower =
    (ordinarySlot (incidentSlots j)).comp loc3
  /-- The upper cofiber models retain both exterior actions. -/
  exterior_axis : ∀ χ j, (f1AxisSewing χ).Retains ((forkSlot j).comp (toF1 χ))
  exterior_cuff : ∀ χ j, (f1CuffSewing χ).Retains
    (((forkSlot j).comp (toF1 χ)).comp (f1Axis χ))
  exterior_zero : ∀ χ j, (f2ZeroSewing χ).Retains
    (((forkSlot j).comp (toF1 χ)).comp (f12 χ))
  exterior_one : ∀ χ j, (f2OneSewing χ).Retains
    ((((forkSlot j).comp (toF1 χ)).comp (f12 χ)).comp (f2Zero χ))
  exterior_two : ∀ χ j, (f2TwoSewing χ).Retains
    (((((forkSlot j).comp (toF1 χ)).comp (f12 χ)).comp (f2Zero χ)).comp (f2One χ))
  /-- The two marked sewings in diagram (13.1) give a common relative diagonal in
  each sector (X l.7989–8001, l.8081–8087). Both bimodule maps agree on the source
  diagonal. In the common bar this agreement uses the same b-slot placements
  and the length-zero insertion of the unit of `R_A`. The translation assertion on the
  unprojected arrow additionally uses marked Hom comparisons (X l.7997–8001, 8086–8087);
  see `PageEstimate/MarkedTranslation.lean`. -/
  diagram : ∀ χ, DGCat.DGFunctor.CommonSewing (((toF1 χ).comp (f12 χ)).comp (f2R χ))
    ((lower.comp omit3f).comp (M.sectors.proj χ))

/-- **The page estimate and the seam comparison** (nodes IV.1–IV.11),
with the signed vacuum boundary on the assembled polygon module (X 8096–8127). -/
structure PageEstimate {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
    {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} (M : PolygonModule S)
    extends PageEstimateData M where
  /-- The geometric volume acts as the identity on the class of the empty
  filling. The framed push-off and lift comparison supplies this boundary
  (X l.8095–8127). -/
  volume_fixes_kO : ∃ v, (M.Kf.obj M.ptf).d v =
    M.Kf.actL M.ptf M.ptf (M.volume M.ptf) M.kOf - M.kOf

namespace PageEstimate

variable {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {M : PolygonModule S}
  (P : PageEstimate M)

/-- Pairs of simple labels on the prescribed two pages (X l.6833–6839). -/
abbrev PageLabel := P.pageGeometry.Label

/-- The node counts of the actual parallel presentations (X l.7153–7155). -/
noncomputable abbrev nodeInt (l : P.PageLabel) := P.pageGeometry.nodeInt l

/-- The reflected, source-localized Hom (11.3), X l.6833–6839. -/
abbrev test (l : P.PageLabel) := P.pageGeometry.test l

/-- Section 11.6 (node IV.7; X l.7469-7586): every geometric test module has relative
bound zero, by induction on the actual node intersection numbers. -/
theorem test_hasRelativeBound (l : P.PageLabel) : (P.test l).HasRelativeBound 0 :=
  P.pageTests.relative_bound l

/-- **Lemma 11.2** (node IV.2; X l.6840-6870): "If every module in (11.3) has bound zero,
then Theorem 11.1 holds." From the counit resolutions `resK` and `resCone`. -/
theorem lemma_11_2 (h : ∀ l, (P.test l).HasRelativeBound 0) :
    (P.omit3o.restrictLeft S.Kmod).HasRelativeBound 0 ∧
      (DGCat.LeftModule.cone ((P.omit3o.restrictLeft S.Kmod).ofElement P.pt3o P.kO3 P.kO3_closed
        P.kO3_deg)).HasRelativeBound 0 :=
  ⟨P.resK.hasRelativeBound h, P.resCone.hasRelativeBound h⟩

/-- **Theorem 11.1** (node IV.8; X l.6741-6752): "Over `R'_o`, both `K_O(e)_o` and the cofiber
of the map `R'_o → K_O(e)_o` sending the unit to the ordinary empty filling have bound
zero." -/
theorem thm_11_1 :
    (P.omit3o.restrictLeft S.Kmod).HasRelativeBound 0 ∧
      (DGCat.LeftModule.cone ((P.omit3o.restrictLeft S.Kmod).ofElement P.pt3o P.kO3 P.kO3_closed
        P.kO3_deg)).HasRelativeBound 0 :=
  P.lemma_11_2 P.test_hasRelativeBound

/-- The actual ordinary cap value, with its shifts and transition maps at
one of the eleven marked first jets (X l.6051–6063, l.7624–7632). -/
def slotCapStages (e : Fin 11) : GComplex.DirectedComplex k ℕ :=
  (M.slotFirstJet e).placedLeftStages (P.ordinarySlot e) (P.omit3o.restrictLeft S.Kmod)
    (M.slotVacuum e)

/-- The ordinary and localized page readings induce a square of the shifted
first-jet stages, using the U03 collar coefficient (X l.6042–6063). -/
theorem slotTransition_natural (e : Fin 11) (a : P.R3o.Obj) (r : ℕ)
    (x : (Handles.jetStage (P.R3o.Hom a ((P.ordinarySlot e).obj (M.slotVacuum e))) r).V) :
    (Handles.jetStageMap (P.loc3.map a ((P.ordinarySlot e).obj (M.slotVacuum e))) (r + 1)).f
        (((M.slotFirstJet e).placedNext (P.ordinarySlot e) (M.slotVacuum e) a r).f x) =
      ((M.slotFirstJet e).placedNext ((P.ordinarySlot e).comp P.loc3)
        (M.slotVacuum e) (P.loc3.obj a) r).f
        ((Handles.jetStageMap (P.loc3.map a ((P.ordinarySlot e).obj (M.slotVacuum e))) r).f x) :=
  (M.slotFirstJet e).placedNext_natural (P.ordinarySlot e) P.loc3 (M.slotVacuum e) a r x

/-- The module comparison tested against a localized right module (X l.7687–7688). -/
theorem first_jet (T : P.R3f.RightModule) : GComplex.QuasiIsomorphic
    (DGCat.barTensor (P.loc3.restrictRight T) (P.omit3o.restrictLeft S.Kmod))
    (DGCat.barTensor T (P.omit3f.restrictLeft M.Kf)) :=
  P.markedLocalization.test T

/-- The cofiber comparison from the same marked vacuum arrow (X l.7624–7632). -/
theorem first_jet_cone (T : P.R3f.RightModule) : GComplex.QuasiIsomorphic
    (DGCat.barTensor (P.loc3.restrictRight T)
      (DGCat.LeftModule.cone ((P.omit3o.restrictLeft S.Kmod).ofElement P.pt3o P.kO3 P.kO3_closed
        P.kO3_deg)))
    (DGCat.barTensor T
      (DGCat.LeftModule.cone ((P.omit3f.restrictLeft M.Kf).ofElement (P.lower.obj P.ptF)
        (M.Kf.elemAt P.lower_pt M.kOf) (M.Kf.elemAt_closed P.lower_pt M.kOf_closed)
        (M.Kf.elemAt_deg P.lower_pt M.kOf_deg)))) :=
  DGCat.DGFunctor.MarkedInduction.testConeAt P.loc3_pt _ P.markedLocalization T

/-- **"Theorem 11.1_f"** (node IV.9; X l.7624-7632, 7687-7689, 7962-7964; unnumbered): the
page estimate at the final localization, for `K_f` restricted to `R'_f` and for the cofibre of
the unit given by the empty filling `k_O`. "In one color the input is Theorem 11.1. Its
estimate extends across first-jet inversion by restricting the localized test module to the
ordinary algebra before tensoring." -/
theorem thm_11_1_f :
    (P.omit3f.restrictLeft M.Kf).HasRelativeBound 0 ∧
      (DGCat.LeftModule.cone ((P.omit3f.restrictLeft M.Kf).ofElement (P.lower.obj P.ptF)
        (M.Kf.elemAt P.lower_pt M.kOf) (M.Kf.elemAt_closed P.lower_pt M.kOf_closed)
        (M.Kf.elemAt_deg P.lower_pt M.kOf_deg))).HasRelativeBound 0 :=
  ⟨fun T hT => GComplex.CohGE.of_quasiIsomorphic (P.first_jet T)
      (P.thm_11_1.1 (P.loc3.restrictRight T) (fun _ => hT _)),
    fun T hT => GComplex.CohGE.of_quasiIsomorphic (P.first_jet_cone T)
      (P.thm_11_1.2 (P.loc3.restrictRight T) (fun _ => hT _))⟩

/-- The first upper arrow is strict by the two full-cofiber comparisons
at A (X l.8019–8023, 8031–8038). -/
theorem f12_strict (χ : Bool) : (P.f12 χ).IsStrict :=
  (P.f12_eq χ).symm ▸
    ((P.f1AxisSewing χ).strict (M.boundaryFirstJet 3).axisStrict).comp
      (P.f1Axis_surj χ) ((P.f1CuffSewing χ).strict (M.thm_8_5_3 3))

/-- The second upper arrow is strict by the three further full-cofiber
comparisons (X l.8024–8038). -/
theorem f2R_strict (χ : Bool) : (P.f2R χ).IsStrict :=
  (P.f2R_eq χ).symm ▸
    (((P.f2ZeroSewing χ).strict (M.thm_8_5_3 0)).comp
      (P.f2Zero_surj χ) ((P.f2OneSewing χ).strict (M.thm_8_5_3 1))).comp
      ((P.f2One_surj χ).comp (P.f2Zero_surj χ))
      ((P.f2TwoSewing χ).strict (M.thm_8_5_3 2))

/-- "Thus `F' → R^χ` is strict" (X l.8147): in each sector the composite of the lower path
with the projection is strict by the common relative diagonal. The upper path is an
equivalence followed by two strict maps. -/
theorem sector_strict (χ : Bool) :
    ((P.lower.comp P.omit3f).comp (M.sectors.proj χ)).IsStrict := by
  refine (P.diagram χ).toCommonDiagonal.strict_iff.mp ?_
  exact ((DGCat.DGFunctor.IsStrict.of_isQuasiFullyFaithful (P.toF1_equiv χ)).comp
    (P.toF1_surj χ) (P.f12_strict χ)).comp
    ((P.f12_surj χ).comp (P.toF1_surj χ)) (P.f2R_strict χ)

omit [CharZero k] in
/-- Cancel the slot denominator on cap cohomology after comparing the two
unnormalized framed cylinders (X l.8098–8126). The relation between numerator
and denominator is an equality up to a boundary in the sewn Hom. -/
theorem volumeBoundary_of_sheetDifference {A : DGCat k} (L : A.LeftModule) (a : A.Obj)
    {u numerator denominator : (A.Hom a a).V} {x : (L.obj a).V}
    (hu : (A.Hom a a).d u = 0) (hud : u ∈ (A.Hom a a).deg 0 0)
    (hx : (L.obj a).d x = 0) (hxd : x ∈ (L.obj a).deg 0 0)
    (normalize : ∃ z, (A.Hom a a).d z = numerator - A.compL a a a denominator u)
    (sheetDifference : ∃ y, (L.obj a).d y =
      L.actL a a numerator x - L.actL a a denominator x)
    (cancel : ∀ v, (L.obj a).d v = 0 →
      (∃ w, (L.obj a).d w = L.actL a a denominator v) → ∃ w, (L.obj a).d w = v) :
    ∃ w ∈ (L.obj a).deg (-1) 0, (L.obj a).d w = L.actL a a u x - x := by
  obtain ⟨z, hz⟩ := normalize
  obtain ⟨y, hy⟩ := sheetDifference
  have closed : (L.obj a).d (L.actL a a u x - x) = 0 := by
    rw [map_sub, L.d_actL, hu, hx, map_zero, map_zero, LinearMap.zero_apply, add_zero, sub_zero]
  have boundary : (L.obj a).d (y - L.actL a a z x) =
      L.actL a a denominator (L.actL a a u x - x) := by
    rw [map_sub, hy, L.d_actL, hz, hx, map_zero, add_zero, map_sub, LinearMap.sub_apply,
      ← L.actL_actL, map_sub]
    abel
  obtain ⟨w, hw⟩ := cancel _ closed ⟨_, boundary⟩
  exact (L.obj a).exists_primitive_of_mem_deg
    (Submodule.sub_mem _ (L.actL_mem a a hud hxd (zero_add 0) (zero_add 0)) hxd) w hw

include P in
/-- The negative sector admits a primitive of the projected vacuum in bidegree
`(-1,0)`. This is the correction to the suspended vacuum of the pointed cone
(X l.8126–8127, l.8143–8145). -/
theorem negativeVacuumPrimitive :
    let p := (M.sectors.toLeft false).app M.ptf
    ∃ y ∈ ((M.sectors.left false).obj ((M.sectors.proj false).obj M.ptf)).deg (-1) 0,
      ((M.sectors.left false).obj ((M.sectors.proj false).obj M.ptf)).d y = p.f M.kOf := by
  let D := M.sectors.alg false
  let b := (M.sectors.proj false).obj M.ptf
  let L := M.sectors.left false
  let f := M.sectors.toLeft false
  let p : GComplex.Hom (M.Kf.obj M.ptf) (L.obj b) := f.app M.ptf
  let x : (L.obj b).V := p.f M.kOf
  let u := ((M.sectors.proj false).map M.ptf M.ptf).f (M.volume M.ptf)
  change ∃ y ∈ (L.obj b).deg (-1) 0, (L.obj b).d y = x
  obtain ⟨v, hv⟩ := P.volume_fixes_kO
  obtain ⟨w, hw⟩ := M.volume_proj false M.ptf
  have hw' : (D.Hom b b).d w = u + D.id b := by
    simpa only [Bool.false_eq_true, ite_false, neg_smul, one_smul, sub_neg_eq_add] using hw
  have hx : (L.obj b).d x = 0 := p.map_closed M.kOf_closed
  have hpos : (L.obj b).d (L.actL b b w x) = L.actL b b u x + x := by
    rw [L.d_actL, hw', hx, map_zero, add_zero, map_add, LinearMap.add_apply, L.id_actL]
  have hneg : (L.obj b).d (p.f v) = L.actL b b u x - x := by
    rw [← p.comm_apply, hv, map_sub]
    exact congrArg (· - x) (f.app_actL M.ptf M.ptf (M.volume M.ptf) M.kOf)
  have htwo : (2 : k) ≠ 0 := by norm_num
  have hy : (L.obj b).d ((2 : k)⁻¹ • (L.actL b b w x - p.f v)) = x := by
    rw [map_smul, map_sub, hpos, hneg]
    rw [show L.actL b b u x + x - (L.actL b b u x - x) = (2 : k) • x by
      rw [two_smul]
      abel, smul_smul, inv_mul_cancel₀ htwo, one_smul]
  exact (L.obj b).exists_primitive_of_mem_deg (p.deg_le _ _ M.kOf_deg) _ hy

include P in
/-- The class of the vacuum lies in the positive sector (X l.8126–8127). -/
theorem kO_plus : ((M.sectors.toLeft false).app M.ptf).mapH
    ((M.Kf.obj M.ptf).cls M.kOf M.kOf_closed) = 0 := by
  rw [GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists]
  obtain ⟨y, _, hy⟩ := P.negativeVacuumPrimitive
  exact ⟨y, hy⟩

/-- **Theorem 13.1** (node IV.12; X l.8132-8155): "`W^fin = N_f ⊗_{R_f} K_f` has nonnegative
`δ`-cohomology. Sewing with `k_O` gives an injection `H_δ^0 N_f^+ ↪ H_δ^0 W^fin` at length
zero."

The positive sector `N_f^+` is the kernel of the projection to the negative sector. The proof
is `DGCat.sector_survival`: the lower path of (13.1) transports the page estimate to `F'`
(X l.8137-8144), and in each sector the upper path is strict (X l.8145-8153). -/
theorem thm_13_1 (P : PageEstimate M) :
    M.Wfin.CohGE 0 ∧
      ∀ ξ ∈ (M.Nf.obj M.ptf).Hδ 0, ((M.sectors.toRight false).app M.ptf).mapH ξ = 0 →
        M.sewKO ξ = 0 → ξ = 0 :=
  DGCat.sector_survival (P.lower.comp P.omit3f) M.Nf M.Kf M.sectors P.ptF M.ptf P.lower_pt
    M.kOf M.kOf_closed M.kOf_deg P.sector_strict
    (fun χ => (M.sectors.proj_surj χ).comp (P.omit3f_surj.comp P.lower_surj))
    (DGCat.LeftModule.HasRelativeBound.restrict_of_strict P.lower P.lower_surj P.lower_strict
      P.omit3f P.thm_11_1_f.1)
    (DGCat.LeftModule.cone_ofElement_restrict_of_strict P.lower P.lower_surj P.lower_strict
      P.omit3f M.Kf P.ptF _ _ _ P.thm_11_1_f.2)
    P.kO_plus M.thm_10_6_Nf

/-- Theorem 13.1, last sentence (X l.8135-8136): "In particular the map from the one-color
ring `A_f` of matched scalars to `H_δ^0 W^fin` is injective". -/
theorem scalFin_injective (P : PageEstimate M) : Function.Injective M.scalFin := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h := P.thm_13_1.2 (M.scal a) (M.thm_10_6_degree a) (M.thm_10_6_positive a) ha
  exact (injective_iff_map_eq_zero M.scal).mp M.thm_10_6_injective a h

end PageEstimate

end ExoticS4
