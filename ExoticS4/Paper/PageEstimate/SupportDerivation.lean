/-
Paper X, Sections 11.2–11.6: the support of the truncated page tests, derived from named
statements of the paper and from Propositions 7.2 and 7.3.
-/
module

public import ExoticS4.Paper.Heart.FilteredSource
public import ExoticS4.Paper.Heart.QuantumLayer
public import ExoticS4.Paper.PageEstimate.TestedShift
public import ExoticS4.Paper.PageEstimate.ElementaryBound
public import ExoticS4.Paper.PageEstimate.UpperSeries
public import ExoticS4.Paper.PageEstimate.TestModel
public import ExoticS4.Lib.Homological.DGCat.LeftModuleSuspension
public import ExoticS4.Lib.Homological.DGCat.BarEvenNilpotence

/-!
# The intersection induction, from the heart

`PageEstimate/Support.lean` runs the induction on node intersections from the three fields
`bounded`, `small`, `large` of an `IntersectionSupport`. This file derives the three fields
from statements of Sections 11.2–11.6 of X, each a field of `SupportInputs`, and from
`DGCat.ExactStacking` (Propositions X:7.2 and X:7.3, `Heart/Statement.lean`).

Homological lemmas, for a fixed right test module `T`:

* `DGCat.barMap_Hdeg_ne_bot`, `DGCat.Series`, `DGCat.Series.cohGE`
  (`Heart/CompositionSeries.lean`): the exact segment of X 7317–7320, and the modules built
  by cones, extensions, suspensions and quasi-isomorphisms from base modules with given
  shifts ("Generation uses finite extensions, finite sums and retracts", X 7085–7086; "a
  bound `b` means that the elementary terms […] occur with shifts `δ ≥ b`", X 7334–7335),
  which have the tested bound of their shifts.
* `DGCat.Sweep`, `DGCat.Sweep.Hdeg_eq_bot`: the end of the proof of Lemma X:11.3(2)
  (X 6955–6957). A map `s : L⟨a, b⟩ → L`, `a > 0`, that is locally nilpotent on tested
  cohomology and whose tested cone is bounded above in `h`, forces the tested cohomology to
  be bounded above in `h`. The test of `L⟨a, b⟩` is the shift of the test of `L`
  (`Lib/Homological/DGCat/BarBishift.lean`, `PageEstimate/TestedShift.lean`).

The three sections of the paper:

* `UpperInputs`, `UpperInputs.exists_upper`: **Lemma X:11.3(2)**, field `bounded`, by
  induction on the total width, for a test module bounded above in `h`. The remaining
  hypotheses are that a width-zero test is a retract of a module built from shifted free
  modules (X 6923–6930) and, at positive width, the product `s` of the leading sweep coefficients
  with its local nilpotence on the cohomology of the marked Hom at every object
  (X 6936–6945) and the construction of its cone from tests of finitely many labels of
  smaller width with shifts independent of the lift (X 6950–6954). That `s` is then locally
  nilpotent on the tests (X 6945–6949) is `DGCat.Sweep.onH_locallyNilpotent`.
  The bound on that cone is `DGCat.UpperSeries.cohHLE` (`PageEstimate/UpperSeries.lean`).
* `TubeReduction`, `TubeReduction.series`: **Lemma X:11.5**, the induction on width that
  removes a regular fiber (X 7113–7135), used for the closures of Section X:11.5. The
  perverse bound on the cone of the map of Lemma X:11.4 is proved from
  `DGCat.SimpleLabels`, and its composition series (`TubeReduction.factor_series`) from a
  finite filtration of the power by shifted simples, in any order, whose factors other than
  `L(n + 2)` are shifts of simples `L(m)`, `m ≤ n`: the placement of `L(m)⟨a, b⟩` is built
  with shifts at least `a + b` because the shift is exact (`Series.bishift`,
  `Series.transfer_bishift_yoneda` in `PageEstimate/TestedShift.lean`). The remaining hypotheses
  are the lower bound of `X(V^{⊗n})` (X 7113–7121, which contains the estimate for the
  auxiliary slope `Z`), the map of Lemma X:11.4, the start of the induction and the two
  filtrations.
* `PassStep`, `PassTable`, `PassFamily`: **Section X:11.5**, field `small`.
  `PassStep.raise` is the kernel argument (X 7262–7279). `Closures` is the table of
  X 7449–7453 with its columns, and `PassTable.passStep` derives the step from the cone
  filtered by the last switch, the closures on `Q` being reduced by `TubeReduction.series`
  (`TubeClosure.series`). `PassFamily.cohGE` is the argument for a pass on each page
  (X 7456–7468). The remaining hypotheses are the map `f : l⟨2, -2⟩ → l` of the four half
  twists (X 7236–7239), the filtration of its cone by the last switch with the shifts of the
  columns "curl", `P` and "hoop" (X 7279–7447), the fields of `TubeReduction` at each
  closure on `Q`, the upper bound of Lemma X:11.3(2) for the elementary outputs with a pass,
  and Lemma X:11.3(1) for the elementary terms.
* `CrossingStep`, `CrossingStep.transfer`: **Section X:11.6**, field `large`. The two maps
  to and from the through states are maps in the page category. The page category is a
  separate dg category `P` with a placement functor to the reflected model of the exterior:
  Propositions X:7.2 and X:7.3 are statements about `P`, its simples being the unshifted
  products of irreducible labels, and the tests are those of the placements. The source
  `g = L(r) ⊠ P` of Lemma X:11.4 need not be simple: it is filtered by simples of perverse
  degree zero, and the map `g⟨d, -d⟩ → S` is a monomorphism of the heart
  (`Heart/FilteredSource.lean`). It is the composite of the inclusion of `g⟨d, -d⟩` in the
  bottom quantum layer of `S` and the inclusion of that layer, and the second is injective on
  perverse cohomology by Proposition X:7.2(2) (X 6997–7001, `Heart/QuantumLayer.lean`). The
  perverse bounds on the fibers of the two maps are proved from `DGCat.ExactStacking`
  (`CrossingStep.proj_cohGE`, `Heart/ThroughState.lean`), and the
  shifts of the tests of `g⟨d, -d⟩` and `g'⟨-d', d'⟩` from `TestedShift.of_shift`. The
  remaining hypotheses are the placement, the objects `g`, `g'` with their shifts, the maps
  themselves (for the first, the bottom quantum layer with the quantum shifts of its factors
  and of the factors of the higher layers, X 6988–6996, and the injectivity of the inclusion
  of the socle, X 7036–7060), the isotopy between the two stacks, the two
  unshifted comparisons of tests, and two finite filtrations by shifted simples, in any
  order: one of the positive stack by the factors of `g⟨d, -d⟩` and shifts of other simples
  of smaller intersection (`StackFactors`, X 6983–6984, 7061–7063; for the stack of `γ_(1,2)`
  on `γ_(-1,2)` it follows from the cube of resolutions, `Heart/CubeFiltration.lean`), and
  one of the fiber of the projection of the negative stack, with factors of smaller
  intersection ("The switched cube filters this fiber by shifts of smaller-intersection
  states", X 7565–7566). The composition series `PlacedFiltration` of the two fibers, in
  nondecreasing perverse degree, are theorems: `CrossingStep.proj_series` and
  `CrossingStep.incl_series`, by `PlacedFiltration.of_filteredSource` and
  `PlacedFiltration.of_simpleFiltration`. They use the existence of the perverse
  truncations, proved in `Heart/PerverseSorting.lean` from Proposition X:7.2(2)
  (`DGCat.SimpleFiltration.sort`). That the factors have shifts at least `n` when the fiber
  has maps from the simples in `δ ≥ n` ("By finite perverse truncations and composition
  series", X 7574–7575) is `PlacedFiltration.series`, from
  `DGCat.SortedFiltration.series_cone_vacuumHom`.
* Lemma X:11.3(1) is derived in `PageEstimate/ElementaryBound.lean` from its last step: the
  elementary terms of the passes are retracts of modules built from shifted free modules
  (`FreeRetract`, X 6919–6922).

`SupportInputs.intersectionSupport` assembles the three, and `PageTestModel.ofSupportInputs`
is the resulting `PageTestModel`.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat

variable {k : Type} [Field k] {C : DGCat k}

/-- A map of left modules `L⟨a, b⟩ → L` (the product `s` of the leading sweep coefficients,
X 6933–6934, of bidegree `(2m, -2m)`). -/
abbrev Sweep (L : C.LeftModule) (a b : ℤ) : Type := (L.bishift a b).Hom L

namespace Sweep

variable (T : C.RightModule) {L : C.LeftModule} {a b : ℤ} (s : Sweep L a b)

/-- The operator of bidegree `(a, b)` on tested cohomology: the test of `L⟨a, b⟩` is the shift
of the test of `L` (`DGCat.barTensorBishiftH`). -/
def onH : (barTensor T L).H →ₗ[k] (barTensor T L).H :=
  (barMap T s).mapH ∘ₗ barTensorBishiftH T L a b

variable {T}

theorem onH_mem {h q : ℤ} {ξ : (barTensor T L).H} (hξ : ξ ∈ (barTensor T L).Hdeg h q) :
    s.onH T ξ ∈ (barTensor T L).Hdeg (h + a) (q + b) :=
  (barMap T s).mapH_mem_Hdeg (barTensorBishiftH_mem T L a b hξ)

/-- The operator is injective in a bidegree where the tested cone vanishes. -/
theorem eq_zero_of_onH {h q : ℤ}
    (hcone : (barTensor T (LeftModule.cone s)).Hdeg (h + a - 1) (q + b) = ⊥)
    {ξ : (barTensor T L).H} (hξ : ξ ∈ (barTensor T L).Hdeg h q) (h0 : s.onH T ξ = 0) : ξ = 0 :=
  barTensorBishiftH_injective T L a b ((barMap_mapH_eq_zero_of_cone_Hdeg T s hcone
    (barTensorBishiftH_mem T L a b hξ) h0).trans (map_zero _).symm)

/-- **The end of the proof of Lemma X:11.3(2)** (X 6957–6959): "The cone sequence makes `s`
injective on `D`-cohomology in all sufficiently high `h`. Its positive `h`-degree `2m` would
then keep a nonzero class in that range nonzero under every iterate, contrary to local
nilpotence." -/
theorem Hdeg_eq_bot (ha : 0 < a) (nil : ∀ ξ, ∃ N : ℕ, (s.onH T)^[N] ξ = 0) {B : ℤ}
    (hcone : (barTensor T (LeftModule.cone s)).CohHLE (B + a - 1)) {h q : ℤ} (hh : B < h) :
    (barTensor T L).Hdeg h q = ⊥ := by
  have key : ∀ N : ℕ, ∀ (h q : ℤ) (ξ : (barTensor T L).H), B < h →
      ξ ∈ (barTensor T L).Hdeg h q → (s.onH T)^[N] ξ = 0 → ξ = 0 := by
    intro N
    induction N with
    | zero => intro h q ξ _ _ h0; exact h0
    | succ N ih =>
      intro h q ξ hh hξ h0
      rw [Function.iterate_succ_apply] at h0
      exact s.eq_zero_of_onH (hcone _ _ (by omega)) hξ
        (ih (h + a) (q + b) (s.onH T ξ) (by omega) (s.onH_mem hξ) h0)
  rw [eq_bot_iff]
  intro ξ hξ
  obtain ⟨N, hN⟩ := nil ξ
  exact (Submodule.mem_bot k).2 (key N h q ξ hh hξ hN)

/-- The underlying linear maps of a map `L⟨2m, b⟩ → L` are even operators on `L`. -/
theorem app_mem_evenEnds {m : ℤ} (s : Sweep L (2 * m) b) (c : C.Obj) :
    ((s.app c).f : Module.End k (L.obj c).V) ∈ GComplex.evenEnds (L.obj c) :=
  GComplex.mem_evenEnds_of_shift m b
    (fun h q x hx => (s.app c).deg_le _ _ (show x ∈ (L.obj c).deg (h + 2 * m - 2 * m)
      (q + b - b) by rwa [add_sub_cancel_right, add_sub_cancel_right]))
    (fun x => (s.app c).comm_apply x)

/-- **Local nilpotence passes to the tests** (X 6945–6949): "On each layer of the bar for
tensor with `N`, tensoring over the ground field gives the same local nilpotence on
cohomology. Every class comes from a finite skeleton. Some power of `s` lowers its
filtration, so after finitely many such decreases it vanishes." If `s : L⟨2m, b⟩ → L` is
locally nilpotent on the cohomology of `L` at every object, it is locally nilpotent on the
tested cohomology `H(T ⊗ᴸ L)`, for every right module `T`. -/
theorem onH_locallyNilpotent {m : ℤ} (s : Sweep L (2 * m) b)
    (nil : ∀ (c : C.Obj) (ξ : (L.obj c).H),
      ∃ N : ℕ, (GComplex.Hom.bishiftMapH (A := L.obj c) (s.app c))^[N] ξ = 0)
    (ξ : (barTensor T L).H) : ∃ N : ℕ, (s.onH T)^[N] ξ = 0 := by
  have hact : ∀ a' b' (f : (C.Hom a' b').V) (x : (L.obj a').V),
      (s.app b').f (L.actL a' b' f x) = L.actL a' b' f ((s.app a').f x) :=
    fun a' b' f x => s.app_actL a' b' f x
  have e : s.onH T = GComplex.evenMapH _
      (barMapV_mem_evenEnds T (L := L) (g := fun c => (s.app c).f) s.app_mem_evenEnds hact) := by
    refine LinearMap.ext fun η => ?_
    obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls η
    exact GComplex.cls_congr _ _ _ ((barMapV_comp false false T _ _ x).trans
      (barMapV_congr false T (fun _ _ => rfl) x))
  obtain ⟨N, hN⟩ := barMapV_locallyNilpotent T (L := L) (g := fun c => (s.app c).f)
    s.app_mem_evenEnds hact (fun c η => by
      obtain ⟨N, hN⟩ := nil c η
      exact ⟨N, (pow_apply_eq_iterate _ N η).trans hN⟩) ξ
  exact ⟨N, by rw [e, ← pow_apply_eq_iterate]; exact hN⟩

end Sweep

end ExoticS4.DGCat

namespace ExoticS4.PageCalculation

open DGCat

variable {k : Type} [Field k] {R : DGCat k} {pt : R.Obj}

variable (G : PageTestGeometry R pt) (T : R.RightModule)

/-- The support of the test `T` on a label: the bidegrees of nonzero tested cohomology, for
some lift (X 6886–6903). -/
abbrev PageTestGeometry.testedSupport (l : G.Label) (h q : ℤ) : Prop :=
  ∃ a : l.Relift, (barTensor T (G.test a.val)).Hdeg h q ≠ ⊥

/-- The total width of a label: the sum of its intersection numbers with the two nodes
("the sum of the transverse widths at the two nodes", X 6931). -/
abbrev PageTestGeometry.totalWidth (l : G.Label) : ℕ := (G.nodeInt l).1 + (G.nodeInt l).2

/-- A term of the construction of X 6952–6954: a module that is, on tested cohomology, the
test of a label of the finite list `terms`, at some lift, shifted by `(i', j)` with
`i' ≤ i`. -/
def WidthTerm (terms : List G.Label) (i : ℤ) (M : R.LeftModule) : Prop :=
  ∃ l' ∈ terms, ∃ (a' : l'.Relift) (i' j : ℤ), i' ≤ i ∧
    TestedShift T M (G.test a'.val) (-i') (-j)

/-- **The inputs of Lemma X:11.3(2)** (X 6909–6911, 6923–6954): "If `H(N)` is bounded above
in `h`, then for each fixed pair of liftable links `l`, the cohomology of `D(l)` is bounded
above in `h`, uniformly over the lifts on the two pieces." The hypothesis on `N` enters in
`UpperInputs.exists_upper`. -/
structure UpperInputs (G : PageTestGeometry R pt) (T : R.RightModule) : Prop where
  /-- Width zero (X 6923–6930): "Its vacuum projection belongs to the thick subcategory
  generated by the vacuum, so `D(l)` is built by finite operations from shifts of the
  bounded-above module `N`. […] These insertions give degree-preserving isomorphisms on the
  tests, so the bound holds for every lift by the integral generation just proved." At
  every lift the test is a retract of a module built from shifted free modules, with shifts
  in `h` bounded independently of the lift. -/
  zero : ∀ l : G.Label, G.totalWidth l = 0 →
    ∃ i₀ : ℤ, ∀ a : l.Relift, UpperFreeRetract pt i₀ (G.test a.val)
  /-- Positive width (X 6931–6954). "Let `s` be the product of the leading sweep
  coefficients for the two orientations. By Theorem F:4.4 their lift translations cancel and
  their bidegrees add to `(2m, -2m)`." At every lift `s` is a map `l⟨2m, -2m⟩ → l` that is
  locally nilpotent on the cohomology of the marked Hom `hom(e, l)` at every object `e`
  ("Its action therefore lowers the finite skeletal filtration of each class and is locally
  nilpotent. Vacuum fractions preserve this conclusion", X 6943–6945; that it then "acts
  locally nilpotently on `H(D(l))`" is `DGCat.Sweep.onH_locallyNilpotent`), and its cone is
  a "finite smaller-width construction": it is built from the tests of finitely many labels
  of smaller total width, at lifts that may depend on the lift of `l`, with shifts bounded
  independently of the lift ("Exterior torus translations preserve the construction and its
  shifts"). -/
  sweep : ∀ l : G.Label, 0 < G.totalWidth l →
    ∃ (m i₀ : ℤ) (terms : List G.Label), 0 < m ∧
      (∀ l' ∈ terms, G.totalWidth l' < G.totalWidth l) ∧
      ∀ a : l.Relift, ∃ s : Sweep (G.test a.val) (2 * m) (-(2 * m)),
        (∀ (c : R.Obj) (ξ : ((G.test a.val).obj c).H), ∃ N : ℕ,
            (GComplex.Hom.bishiftMapH (A := (G.test a.val).obj c) (s.app c))^[N] ξ = 0) ∧
          UpperSeries (WidthTerm G T terms) i₀ (LeftModule.cone s)

variable {G T}

/-- Finitely many labels with a bound uniform over the lifts have a common bound. -/
theorem exists_common_upper (terms : List G.Label)
    (h : ∀ l' ∈ terms, ∃ B : ℤ, ∀ a : l'.Relift, (barTensor T (G.test a.val)).CohHLE B) :
    ∃ V : ℤ, ∀ l' ∈ terms, ∀ a : l'.Relift, (barTensor T (G.test a.val)).CohHLE V := by
  induction terms with
  | nil => exact ⟨0, fun l' hl' => absurd hl' List.not_mem_nil⟩
  | cons l₀ terms ih =>
    obtain ⟨B, hB⟩ := h l₀ List.mem_cons_self
    obtain ⟨V, hV⟩ := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    refine ⟨max B V, fun l' hl' a h' q hh => ?_⟩
    rcases List.mem_cons.1 hl' with rfl | hl'
    · exact hB a h' q (lt_of_le_of_lt (le_max_left B V) hh)
    · exact hV l' hl' a h' q (lt_of_le_of_lt (le_max_right B V) hh)

/-- **Lemma X:11.3(2)** (X 6909–6911), by induction on the total width (X 6931): the tests of
a label are bounded above in `h`, uniformly over the lifts. "The induction hypothesis bounds
its finitely many terms at all lifts. The cone sequence makes `s` injective on
`D`-cohomology in all sufficiently high `h`. Its positive `h`-degree `2m` would then keep a
nonzero class in that range nonzero under every iterate, contrary to local nilpotence."
(X 6954–6957.) -/
theorem UpperInputs.exists_upper (I : UpperInputs G T) {n₀ : ℤ} (hT : (T.obj pt).CohHLE n₀)
    (l : G.Label) : ∃ B : ℤ, ∀ a : l.Relift, (barTensor T (G.test a.val)).CohHLE B := by
  induction hn : G.totalWidth l using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · obtain ⟨i₀, hz⟩ := I.zero l (hn.trans h0)
      exact ⟨n₀ + i₀, fun a => (hz a).cohHLE hT⟩
    obtain ⟨m, i₀, terms, hm, hterms, hs⟩ := I.sweep l (hn ▸ hpos)
    obtain ⟨V, hV⟩ := exists_common_upper terms fun l' hl' =>
      ih _ (hn ▸ hterms l' hl') l' rfl
    refine ⟨V + i₀ - 2 * m + 1, fun a => ?_⟩
    obtain ⟨s, nil, hser⟩ := hs a
    have hc := hser.cohHLE T V fun i M hM => by
      obtain ⟨l', hl', a', i', j, hle, ht⟩ := hM
      intro h q hh
      by_contra hne
      exact ht h q hne (hV l' hl' a' _ _ (by omega))
    have hc' : (barTensor T (LeftModule.cone s)).CohHLE (V + i₀ - 2 * m + 1 + 2 * m - 1) :=
      fun h q hh => hc h q (by omega)
    exact fun h q hh => s.Hdeg_eq_bot (by omega) (s.onH_locallyNilpotent nil) hc' hh

variable (G T)

/-- A module that is, on tested cohomology, the test of a label of smaller intersection with
the nodes shifted by at least `n` in `δ`: a composition factor `L⟨a, b⟩` with `a + b ≥ n`,
with any lift. These are the base modules of Section X:11.6. -/
def SmallerFactor (l : G.Label) (n : ℤ) (M : R.LeftModule) : Prop :=
  ∃ l' : G.Label, (G.nodeInt l').1 + (G.nodeInt l').2 < (G.nodeInt l).1 + (G.nodeInt l).2 ∧
    ∀ h q, (barTensor T M).Hdeg h q ≠ ⊥ →
      ∃ h' q' : ℤ, h' + q' + n ≤ h + q ∧ G.testedSupport T l' h' q'

variable {G T}

/-- Under the induction hypothesis a smaller factor of shift `n` is tested in `δ ≥ n`. -/
theorem SmallerFactor.cohGE {l : G.Label}
    (ih : ∀ l' : G.Label, (G.nodeInt l').1 + (G.nodeInt l').2 < (G.nodeInt l).1 + (G.nodeInt l).2 →
      ∀ h q, G.testedSupport T l' h q → 0 ≤ h + q)
    (n : ℤ) (M : R.LeftModule) (hM : SmallerFactor G T l n M) : (barTensor T M).CohGE n := by
  obtain ⟨l', hlt, hM⟩ := hM
  intro m hm
  refine iSup_eq_bot.mpr fun h => ?_
  by_contra hne
  obtain ⟨h', q', hle, hs⟩ := hM h (m - h) hne
  have := ih l' hlt _ _ hs
  omega

variable (G T)

/-- The map of tests induced by a closed map `u : X → Y` of bidegree `(0, 0)` of a category
`P` placed in the reflected model by `place` (the page category, placed with the fixed
generator on the other page and a lift, X 7568–7572; or the category of a tube, placed in
the lifted exterior, X 7093–7094). -/
def placedMap {P : DGCat k} (place : P.DGFunctor G.C) {X Y : P.Obj} (u : (P.Hom X Y).V)
    (hu : (P.Hom X Y).d u = 0) (hdeg : u ∈ (P.Hom X Y).deg 0 0) :
    (vacuumHom G.vacuum (place.obj Y)).Hom (vacuumHom G.vacuum (place.obj X)) :=
  vacuumHomMap G.vacuum ((place.map X Y).f u) ((place.map X Y).map_closed hu)
    ((place.map X Y).map_mem_deg hdeg)

/-- **Composition series** (X 4202–4203, 6984, 7564–7565). For a closed map `u : X → Y` of
bidegree `(0, 0)` of the page category `P`: the fiber of `u` has a finite filtration by
shifted simples in nondecreasing perverse degree, and each factor, placed, is built from the
base modules with the shift of its degree. This is the finite length of the heart of
Proposition X:7.3 and the statement of Lemma X:11.4 and Section X:11.6 that the factors have
smaller intersection. It contains no bound on the degrees. It is derived from a filtration in
any order by `PlacedFiltration.of_simpleFiltration` and
`PlacedFiltration.of_stackFiltration`. -/
def PlacedFiltration {P : DGCat k} (place : P.DGFunctor G.C) {ι : Type} (L : ι → P.Obj)
    (base : ℤ → R.LeftModule → Prop) {X Y : P.Obj} (u : (P.Hom X Y).V)
    (hu : (P.Hom X Y).d u = 0) (hdeg : u ∈ (P.Hom X Y).deg 0 0) : Prop :=
  ∃ e, SortedFiltration
    (fun e N => ShiftedSimple L e N ∧ Series base e (G.vacuum.transfer place N)) e
    (LeftModule.cone ((P.yoneda X).ofElement Y u hu hdeg))

variable {G} in
/-- **"By finite perverse truncations and composition series"** (X 7574–7575): if the fiber
of `u` has maps from the simples of `P` in `δ ≥ n`, the cone of the induced map of tests of
the placements is built from the base modules with shifts at least `n`. The bound on the
degrees of the factors is `DGCat.SortedFiltration.of_cohGE`, from Proposition X:7.2(2), and
the placement is exact because it is a dg functor (`DGCat.Series.of_transfer_cone`). -/
theorem PlacedFiltration.series {P : DGCat k} {place : P.DGFunctor G.C} {ι : Type}
    {L : ι → P.Obj} (S : P.SimpleLabels L) {base : ℤ → R.LeftModule → Prop} {X Y : P.Obj}
    {u : (P.Hom X Y).V} {hu : (P.Hom X Y).d u = 0} {hdeg : u ∈ (P.Hom X Y).deg 0 0}
    (F : PlacedFiltration G place L base u hu hdeg) {n : ℤ}
    (hn : ∀ μ, ((LeftModule.cone ((P.yoneda X).ofElement Y u hu hdeg)).obj (L μ)).CohGE n) :
    Series base n (LeftModule.cone (placedMap G place u hu hdeg)) := by
  obtain ⟨e, F⟩ := F
  exact F.series_cone_vacuumHom G.vacuum place S (fun _ _ h => h.1) (fun _ _ h => h.2) u hu
    hdeg hn

variable {G} in
/-- **Finite perverse truncations** (X 7563–7565, 7574–7575): "The switched cube filters this
fiber by shifts of smaller-intersection states, so both cohomologies have only
smaller-intersection factors." If the fiber of `u` has a finite filtration by shifted simples,
in any order, each of which, placed, is built from the base modules with the shift of its
degree, then it has a composition series with such factors. The sorting is
`DGCat.SimpleFiltration.sort`, from Proposition X:7.2(2). -/
theorem PlacedFiltration.of_simpleFiltration {P : DGCat k} {place : P.DGFunctor G.C} {ι : Type}
    {L : ι → P.Obj} (S : P.SimpleLabels L) {base : ℤ → R.LeftModule → Prop} {X Y : P.Obj}
    {u : (P.Hom X Y).V} {hu : (P.Hom X Y).d u = 0} {hdeg : u ∈ (P.Hom X Y).deg 0 0}
    {l : Multiset (ShiftLabel ι)} {e : ℤ}
    (F : SimpleFiltration L false l e (LeftModule.cone ((P.yoneda X).ofElement Y u hu hdeg)))
    (hl : ∀ x ∈ l, Series base x.deg (G.vacuum.transfer place (shiftedSimple L x))) :
    PlacedFiltration G place L base u hu hdeg := by
  obtain ⟨l', e', F', hmem⟩ := F.exists_sorted S
  exact ⟨e', F'.sortedFiltration fun x hx =>
    ⟨ShiftedSimple.bishift L x.1 x.2.1 x.2.2, hl x (hmem x hx)⟩⟩

variable {G} in
/-- **The composition series of the cone of Lemma X:11.4** (X 6983–6984, "with `U` in perverse
degrees at least `s` and all its simple factors of smaller width"), from a finite filtration
of the stack. Let `u : X → L ν` be the map of the lemma, reflected, and let the module of `X`
have a finite filtration by shifted simples, in any order, in which `L ν` occurs once,
unshifted, and every other factor is a shift of a different simple that, placed, is built from
the base modules with the shift of its degree. If the fiber of `u` has maps from the simples
in `δ ≥ 0`, it has a composition series with such factors: the factor `L ν[1]` of the fiber
can only cancel against the factor `L ν` of `X` (`DGCat.SimpleFiltration.sort_of_cohGE`). -/
theorem PlacedFiltration.of_stackFiltration {P : DGCat k} {place : P.DGFunctor G.C} {ι : Type}
    {L : ι → P.Obj} (S : P.SimpleLabels L) {base : ℤ → R.LeftModule → Prop} {X : P.Obj} {ν : ι}
    {u : (P.Hom X (L ν)).V} {hu : (P.Hom X (L ν)).d u = 0}
    {hdeg : u ∈ (P.Hom X (L ν)).deg 0 0} {l : Multiset (ShiftLabel ι)} {e : ℤ}
    (F : SimpleFiltration L false ((ν, 0, 0) ::ₘ l) e (P.yoneda X))
    (hl : ∀ x ∈ l, x.1 ≠ ν ∧ Series base x.deg (G.vacuum.transfer place (shiftedSimple L x)))
    (hn : ∀ μ, ((LeftModule.cone ((P.yoneda X).ofElement (L ν) u hu hdeg)).obj (L μ)).CohGE 0) :
    PlacedFiltration G place L base u hu hdeg := by
  obtain ⟨l', e', F', hmem⟩ := F.cone_ofElement S u hu hdeg (fun x hx => (hl x hx).1) hn
  exact ⟨e', F'.sortedFiltration fun x hx =>
    ⟨ShiftedSimple.bishift L x.1 x.2.1 x.2.2, (hl x (hmem x hx)).2⟩⟩

variable {G} in
/-- **The composition series of the cone of Lemma X:11.4 for the source `(L(r) ⊠ P)⟨b⟩`**
(X 6983–6984). Let `u : X → Y` be the map of the lemma, reflected. Let the module of `Y` have
a finite filtration by a multiset `t` of shifted simples of perverse degree zero, and the
module of `X` a finite filtration, in any order, by `t` and by shifts of simples that do not
occur in `t` and that, placed, are built from the base modules with the shift of their degree.
If the fiber of `u` has maps from the simples in `δ ≥ 0`, it has a composition series with
such factors (`DGCat.SimpleFiltration.cone_ofElement_of_filtration`). -/
theorem PlacedFiltration.of_filteredSource {P : DGCat k} {place : P.DGFunctor G.C} {ι : Type}
    {L : ι → P.Obj} (S : P.SimpleLabels L) {base : ℤ → R.LeftModule → Prop} {X Y : P.Obj}
    {u : (P.Hom X Y).V} {hu : (P.Hom X Y).d u = 0} {hdeg : u ∈ (P.Hom X Y).deg 0 0}
    {t l : Multiset (ShiftLabel ι)} {e e₂ : ℤ} (ht : ∀ x ∈ t, x.deg = 0)
    (FY : SimpleFiltration L false t e₂ (P.yoneda Y))
    (FX : SimpleFiltration L false (t + l) e (P.yoneda X))
    (hl : ∀ x ∈ l, (∀ y ∈ t, x.1 ≠ y.1) ∧
      Series base x.deg (G.vacuum.transfer place (shiftedSimple L x)))
    (hn : ∀ μ, ((LeftModule.cone ((P.yoneda X).ofElement Y u hu hdeg)).obj (L μ)).CohGE 0) :
    PlacedFiltration G place L base u hu hdeg := by
  obtain ⟨l', e', F', hmem⟩ := SimpleFiltration.cone_ofElement_of_filtration S u hu hdeg ht FY FX
    (fun x hx => (hl x hx).1) hn
  exact ⟨e', F'.sortedFiltration fun x hx =>
    ⟨ShiftedSimple.bishift L x.1 x.2.1 x.2.2, (hl x (hmem x hx)).2⟩⟩

/-- **Removing a regular fiber** (Lemma X:11.5, X 7121–7135). `A` is the category of the
tube, reflected, with its simples `L`, and `place` its placement in the lifted exterior with
everything else fixed. `simple n` is the simple `L(n)` on the longitude parallels and
`power n` is `X(V^{⊗n})⟨-b⟩`, the full power surrounded by a regular fiber, with
`δ(b) = -1`. The elementary systems are generated with shifts (X 7075–7077): the modules built
are built from the modules that are, on tests, shifts of base modules
(`ShiftedBase T base`), so every statement is about unshifted placements. -/
structure TubeReduction {A : DGCat k} (place : A.DGFunctor G.C) {ι : Type} (L : ι → A.Obj)
    (base : ℤ → R.LeftModule → Prop) where
  /-- The simple of highest weight `n`. -/
  simple : ℕ → ι
  /-- The full power of width `n` surrounded by a regular fiber, shifted by `-b`. -/
  power : ℕ → A.Obj
  /-- "In particular `X(V^{⊗n})` has lower bound `-1`" (X 7120–7121), after the shift. -/
  power_bound : ∀ n μ, (A.Hom (power n) (L μ)).CohGE 0
  /-- The map `L(n + 2)⟨b⟩ → X(V^{⊗n})` of Lemma X:11.4 (X 7126–7128), reflected. -/
  proj : ∀ n, (A.Hom (power n) (L (simple (n + 2)))).V
  proj_closed : ∀ n, (A.Hom (power n) (L (simple (n + 2)))).d (proj n) = 0
  proj_deg : ∀ n, proj n ∈ (A.Hom (power n) (L (simple (n + 2)))).deg 0 0
  proj_ne : ∀ n, (A.Hom (power n) (L (simple (n + 2)))).cls (proj n) (proj_closed n) ≠ 0
  /-- "The empty input and one strand start this induction." (X 7135.) -/
  start_zero : Series (ShiftedBase T base) 0 (vacuumHom G.vacuum (place.obj (L (simple 0))))
  start_one : Series (ShiftedBase T base) 0 (vacuumHom G.vacuum (place.obj (L (simple 1))))
  /-- "The other term, `X(V^{⊗n})⟨-b⟩`, has an outer regular fiber and shift `+1` in `δ`"
  (X 7131–7132): it is built with shifts at least one once the simples of width at most `n`
  are built. -/
  power_series : ∀ n,
    (∀ m ≤ n, Series (ShiftedBase T base) 0 (vacuumHom G.vacuum (place.obj (L (simple m))))) →
      Series (ShiftedBase T base) 1 (vacuumHom G.vacuum (place.obj (power n)))
  /-- The factors, other than `L(n + 2)⟨b⟩`, of a finite filtration of the power by shifted
  simples, in any order: the states of the cube of resolutions of the regular fiber, with
  their powers filtered by simples (Lemma X:11.4, X 6976–6980, 7064–7066). -/
  powerFactors : ℕ → Multiset (ShiftLabel ι)
  power_filtration : ∀ n, ∃ e, SimpleFiltration L false
    ((simple (n + 2), 0, 0) ::ₘ powerFactors n) e (A.yoneda (power n))
  /-- The other factors have "widths at most `n`" (X 7129): each is a shift of a simple
  `L(m)`, `m ≤ n`, other than `L(n + 2)`. There is no condition on the shifts. -/
  factor_small : ∀ n, ∀ x ∈ powerFactors n, x.1 ≠ simple (n + 2) ∧ ∃ m ≤ n, x.1 = simple m

variable {G T}

/-- **The composition series of the cone of Lemma X:11.4 in the tube** (X 7128–7129, "The
triangle in the lemma has a cone with nonnegative lower bound and widths at most `n`"), from
the filtration of the power and Proposition X:7.2(2). The placement of a factor
`L(m)⟨a, b⟩` is built with shifts at least `a + b` once the placement of `L(m)` is built with
shifts at least zero (`Series.transfer_bishift_yoneda`). -/
theorem TubeReduction.factor_series {A : DGCat k} {place : A.DGFunctor G.C} {ι : Type}
    {L : ι → A.Obj} {base : ℤ → R.LeftModule → Prop} (S : A.SimpleLabels L)
    (D : TubeReduction G T place L base) (n : ℕ)
    (hm : ∀ m ≤ n,
      Series (ShiftedBase T base) 0 (vacuumHom G.vacuum (place.obj (L (D.simple m))))) :
    PlacedFiltration G place L (ShiftedBase T base) (D.proj n) (D.proj_closed n)
      (D.proj_deg n) := by
  obtain ⟨e, F⟩ := D.power_filtration n
  refine PlacedFiltration.of_stackFiltration S F (fun x hx => ⟨(D.factor_small n x hx).1, ?_⟩)
    (S.cone_to_simple_cohGE (D.power_bound n) (D.proj n) (D.proj_closed n) (D.proj_deg n)
      (D.proj_ne n))
  obtain ⟨-, m, hmn, hxm⟩ := D.factor_small n x hx
  have h := hm m hmn
  rw [← hxm] at h
  exact Series.transfer_bishift_yoneda G.vacuum place (L x.1) x.2.1 x.2.2 h

/-- **Lemma X:11.5, the induction on width** (X 7129–7135): "We can therefore induct on width,
applying the construction to the smaller simples on the first side and to the inner power of
width `n` on the second." Every simple of the tube is built from the base modules with
shifts at least zero. Proposition X:7.2(2) gives the perverse bound on the cone
(`DGCat.SimpleLabels.cone_to_simple_cohGE`). -/
theorem TubeReduction.series {A : DGCat k} {place : A.DGFunctor G.C} {ι : Type} {L : ι → A.Obj}
    {base : ℤ → R.LeftModule → Prop} (S : A.SimpleLabels L) (D : TubeReduction G T place L base)
    (n : ℕ) :
    Series (ShiftedBase T base) 0 (vacuumHom G.vacuum (place.obj (L (D.simple n)))) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => exact D.start_zero
    | 1, _ => exact D.start_one
    | n + 2, ih =>
      have hm : ∀ m ≤ n, Series (ShiftedBase T base) 0
          (vacuumHom G.vacuum (place.obj (L (D.simple m)))) := fun m hm => ih m (by omega)
      exact Series.fiber (placedMap G place (D.proj n) (D.proj_closed n) (D.proj_deg n))
        (Series.mono (show (0 : ℤ) ≤ 1 by omega) (D.power_series n hm))
        (Series.mono (show (0 : ℤ) - 1 ≤ 0 by omega) ((D.factor_series S n hm).series S
          (S.cone_to_simple_cohGE (D.power_bound n) (D.proj n) (D.proj_closed n) (D.proj_deg n)
            (D.proj_ne n))))

/-- **One step of the kernel argument of Section X:11.5** (X 7236–7279), at level `s`. There
is a map `f : M⟨2, -2⟩ → M'` ("Including the all-through term gives `f : l⟨2, -2⟩ → l`",
X 7238) whose cone is built from the base modules with shifts at least `s - 1`: "It suffices
to prove nonnegative support for this shifted cone […]. Its shift adds one to the combined
degree of every resolution" (X 7277–7278). -/
def PassStep (base : ℤ → R.LeftModule → Prop) (s : ℤ) (M M' : R.LeftModule) : Prop :=
  ∃ f : (M.bishift 2 (-2)).Hom M', Series base (s - 1) (LeftModule.cone f)

/-- **The exact segment** (X 7268–7274): a tested class of `M` of `δ < s` is not in the kernel
of `f`. The test of `M⟨2, -2⟩` is the shift of the test of `M` (`TestedShift.bishift`). -/
theorem PassStep.raise {base : ℤ → R.LeftModule → Prop} {s : ℤ} {M M' : R.LeftModule}
    (hb : ∀ n M, base n M → (barTensor T M).CohGE n) (P : PassStep base s M M') {h q : ℤ}
    (hne : (barTensor T M).Hdeg h q ≠ ⊥) (hn : h + q < s) :
    (barTensor T M').Hdeg (h + 2) (q - 2) ≠ ⊥ := by
  obtain ⟨f, hser⟩ := P
  rw [sub_eq_add_neg]
  exact barMap_Hdeg_ne_bot T f ((hser.cohGE T hb).Hdeg_eq_bot (by omega))
    (TestedShift.bishift T M 2 (-2) h q hne)

/-- The rows of the table of X 7449–7453: the closures left by a last switch at `H` or `I`
(X 7302–7305). -/
inductive Closures
  /-- `(L_I, U_I)`. -/
  | lowerI_upperI
  /-- `(L_H, U_H)`. -/
  | lowerH_upperH
  /-- `(L_I, middle hoop, U_H)`. -/
  | lowerI_hoop_upperH

namespace Closures

/-- The column "curl": "the cap acquires a positive curl of shift `δ = -1`" (X 7300–7301). -/
def curl : Closures → ℤ := fun _ => -1

/-- The column `P`: "`L_H` has bound zero and `L_I` has bound `-1`" (X 7359–7360). -/
def lower : Closures → ℤ
  | lowerI_upperI => -1
  | lowerH_upperH => 0
  | lowerI_hoop_upperH => -1

/-- The column "hoop": "one negative twist relative to the torus framing, contributing `+1` to
`δ`" (X 7329–7330). -/
def hoop : Closures → ℤ
  | lowerI_hoop_upperH => 1
  | _ => 0

/-- The column `Q` is `+∞`: every term of the closure `U_I` contains an exceptional core
(X 7401–7402, 7431–7432); `U_H` has bound zero (X 7419–7420, 7445). -/
def cored : Closures → Bool
  | lowerI_upperI => true
  | _ => false

/-- The shift of a row outside the tube of `Q`: curl, `P` and hoop. -/
def outside (r : Closures) : ℤ := r.curl + r.lower + r.hoop

/-- The column "total" (X 7449–7453): with the `+1` of the cone and the bound zero of `U_H`,
every row is cored or has total zero. -/
theorem total (r : Closures) : r.cored = true ∨ 1 + r.outside + 0 = 0 := by
  cases r <;> decide

end Closures

variable (G T)

/-- **The closure on `Q` in one row of the table**, reduced by Lemma X:11.5 (X 7075–7082,
used at X 7401–7402 and 7419–7420). `A` is the category of the filling tube, reflected, with
its simples, and `place` its placement in the lifted exterior with the closures on `P`, the
hoop and every other label fixed. The elementary systems that generate the closure are base
modules with the shift `s` of the row outside the tube; when every term contains an
exceptional core they are base modules of every shift. -/
structure TubeClosure (base : ℤ → R.LeftModule → Prop) (s : ℤ) (cored : Bool) where
  /-- The category of the tube. -/
  A : DGCat k
  /-- The index of its simples. -/
  ι : Type
  /-- The simples. -/
  L : ι → A.Obj
  /-- Proposition X:7.2(2) for the tube. -/
  simples : A.SimpleLabels L
  /-- The placement of the tube. -/
  place : A.DGFunctor G.C
  /-- Lemma X:11.5 at this placement. -/
  reduction : TubeReduction G T place L
    (fun n M => (cored = true → ∀ m, base m M) ∧ (cored = false → base (n + s) M))
  /-- The width of the closure. -/
  width : ℕ

variable {G T}

/-- The test of the closure. -/
def TubeClosure.term {base : ℤ → R.LeftModule → Prop} {s : ℤ} {cored : Bool}
    (c : TubeClosure G T base s cored) : R.LeftModule :=
  vacuumHom G.vacuum (c.place.obj (c.L (c.reduction.simple c.width)))

/-- **Lemma X:11.5 in a row of the table**: the closure is built from shifts of the base
modules with the shift of the row, and with every shift when the row is cored. -/
theorem TubeClosure.series {base : ℤ → R.LeftModule → Prop} {s : ℤ} {cored : Bool}
    (c : TubeClosure G T base s cored) {n : ℤ} (hn : cored = true ∨ n ≤ s) :
    Series (ShiftedBase T base) n c.term := by
  have h := c.reduction.series c.simples c.width
  have hcored : cored = true → Series (ShiftedBase T base) n c.term := fun hc => by
    have h' := h.translate (b' := ShiftedBase T base) n fun j M hM => by
      obtain ⟨M₀, m, a, b, hm, hj, ht⟩ := hM
      exact Series.base ⟨M₀, j + n - a - b, a, b, hm.1 hc _, by omega, ht⟩
    rwa [zero_add] at h'
  rcases hn with hc | hn
  · exact hcored hc
  · by_cases hc : cored = true
    · exact hcored hc
    · have h' := h.translate (b' := ShiftedBase T base) s fun j M hM => by
        obtain ⟨M₀, m, a, b, hm, hj, ht⟩ := hM
        exact Series.base ⟨M₀, m + s, a, b, hm.2 (by simpa using hc), by omega, ht⟩
      rw [zero_add] at h'
      exact h'.mono hn

variable (G T)

/-- The terms of the cone filtered by the last switch (X 7279–7281, 7286–7289, 7449–7455):
a base module with its shift (the switches at `A` and `B₀`, "The width-zero reductions
apply"), or the closure on `Q` of a row of the table, at a level at most the shift of the
row outside the tube unless the row is cored. -/
def tableBase (base : ℤ → R.LeftModule → Prop) (s n : ℤ) (M : R.LeftModule) : Prop :=
  base n M ∨ ∃ (r : Closures) (c : TubeClosure G T base (s + r.outside) r.cored),
    c.term = M ∧ (r.cored = true ∨ n ≤ s + r.outside)

/-- **The test for the pair of generators** (X 7448–7455), at level `s`: the map
`f : M⟨2, -2⟩ → M'` of the four half twists, with its cone filtered by the last switch into
the terms of `tableBase`. -/
def PassTable (base : ℤ → R.LeftModule → Prop) (s : ℤ) (M M' : R.LeftModule) : Prop :=
  ∃ f : (M.bishift 2 (-2)).Hom M', Series (tableBase G T base s) (s - 1) (LeftModule.cone f)

variable {G T}

/-- **"every elementary term of the shifted cone now either has nonnegative shift or contains
an exceptional core"** (X 7454–7455): the table gives the step of the kernel argument. The
closures on `Q` are reduced by Lemma X:11.5 (`TubeReduction.series`), which uses Proposition
X:7.2(2) for the tube. -/
theorem PassTable.passStep {base : ℤ → R.LeftModule → Prop} {s : ℤ} {M M' : R.LeftModule}
    (P : PassTable G T base s M M') : PassStep (ShiftedBase T base) s M M' := by
  obtain ⟨f, hser⟩ := P
  refine ⟨f, hser.bind fun n M hM => ?_⟩
  rcases hM with hM | ⟨r, c, rfl, hn⟩
  · exact .base (.of_base hM)
  · exact c.series hn

variable (G T)

/-- **A pass on the other page** (X 7456–7468). A family of modules `test x`, closed under
the changes of lift, bounded above in `h` uniformly (Lemma X:11.3), each with the table of
its pass at level `s`: "Fix an elementary output `E` of the first shifted cone, with its
shift. Resolve the second pass while keeping `E` in place." -/
def PassFamily (base : ℤ → R.LeftModule → Prop) (s : ℤ) (M : R.LeftModule) : Prop :=
  ∃ (X : Type) (test : X → R.LeftModule) (x₀ : X) (upper : ℤ), test x₀ = M ∧
    (∀ x, (barTensor T (test x)).CohHLE upper) ∧
    ∀ x, ∃ x', PassTable G T base s (test x) (test x')

variable {G T}

/-- **The kernel argument for the second pass** (X 7262–7267, 7463–7467): "every nonzero
class eventually has a last nonzero iterate". A module with a pass at level `s` is tested in
`δ ≥ s`. -/
theorem PassFamily.cohGE {base : ℤ → R.LeftModule → Prop} {s : ℤ} {M : R.LeftModule}
    (hb : ∀ n M, base n M → (barTensor T M).CohGE n) (F : PassFamily G T base s M) :
    (barTensor T M).CohGE s := by
  obtain ⟨X, test, x₀, upper, rfl, bounded, step⟩ := F
  have key : ∀ N : ℕ, ∀ (x : X) (h q : ℤ), h + q < s → upper - h < 2 * N →
      (barTensor T (test x)).Hdeg h q = ⊥ := by
    intro N
    induction N with
    | zero => intro x h q _ hN; exact bounded x h q (by omega)
    | succ N ih =>
      intro x h q hn hN
      by_contra hne
      obtain ⟨x', hx'⟩ := step x
      exact hx'.passStep.raise (ShiftedBase.cohGE hb) hne hn
        (ih x' (h + 2) (q - 2) (by omega) (by omega))
  exact fun m hm => iSup_eq_bot.mpr fun h =>
    key ((upper - h).toNat + 1) x₀ h (m - h) (by omega) (by omega)

variable (G T)

/-- The base modules of the first pass: an elementary term with its shift, or an elementary
output of the first cone together with the pass on the other page (X 7456–7468). -/
def twoPassBase (elementary : ℤ → R.LeftModule → Prop) (n : ℤ) (M : R.LeftModule) : Prop :=
  elementary n M ∨ PassFamily G T elementary n M

variable {G T}

theorem twoPassBase.cohGE {elementary : ℤ → R.LeftModule → Prop}
    (hb : ∀ n M, elementary n M → (barTensor T M).CohGE n) (n : ℤ) (M : R.LeftModule)
    (hM : twoPassBase G T elementary n M) : (barTensor T M).CohGE n :=
  hM.elim (hb n M) fun F => F.cohGE hb

variable (G T)

/-- The label `(ν, d, -d)` of the shifted simple `L ν⟨d, -d⟩`. -/
abbrev internalShift {ι : Type} (d : ℤ) (ν : ι) : ShiftLabel ι := (ν, d, -d)

/-- **The factors of a stack** (Lemma X:11.4, X 6983–6984, 7061–7063): the module of `X` has a
finite filtration by shifted simples, in any order, with factors the multiset `t` and shifts
of simples that do not occur in `t`, such that the module (11.3) of the placement of each of
these other simples, unshifted, is built from tests of labels of smaller intersection than
`l` with shifts at least zero. In the lemma `t` consists of the factors of `(L(r) ⊠ P)⟨b⟩`
and the other factors come from the states of the cube of resolutions, with their powers
filtered by simples. -/
def StackFactors {P : DGCat k} (place : P.DGFunctor G.C) {ι : Type} (L : ι → P.Obj)
    (l : G.Label) (t : Multiset (ShiftLabel ι)) (X : P.Obj) : Prop :=
  ∃ (others : Multiset (ShiftLabel ι)) (e : ℤ),
    SimpleFiltration L false (t + others) e (P.yoneda X) ∧
      ∀ x ∈ others, (∀ y ∈ t, x.1 ≠ y.1) ∧
        Series (SmallerFactor G T l) 0 (vacuumHom G.vacuum (place.obj (L x.1)))

/-- **One comparison of Section X:11.6** (X 7556–7586), for a lift `a` of the label and a
threshold `N`. `P` is the category of the page, reflected, so a map of page links `x → y` is
an element of `Hom(y, x)`, with its simples `L` (the products of irreducible labels,
unshifted) and its stacks. An object `X` is the shift `X₀⟨a, b⟩` of an object `X₀` when its
module is quasi-isomorphic to `Hom(X₀, -)⟨a, b⟩`. -/
structure CrossingStep {P : DGCat k} {ι γ : Type} (L : ι → P.Obj) (stack : γ → ι → P.Obj)
    (l target : G.Label) (a : l.Relift) (N : ℤ) where
  /-- The placement of the page in the mapping torus, paired with the fixed generator on the
  other page, at the lift transported from `a` (X 7568–7572): "Pair the two maps with the
  fixed other page and apply `D`. For any lift of the original placement, translate the first
  presentation to give that lift and transport it along the isotopy." -/
  place : P.DGFunctor G.C
  /-- Half the number of crossings of the positive stack (X 7517–7520). -/
  d : ℤ
  /-- Half the number of crossings of the negative stack (X 7537–7538). -/
  d' : ℤ
  /-- "both `d` and `d'` tend to infinity with `|b₁|`" (X 7539). -/
  large : N < d + d'
  /-- The object `g = L(r) ⊠ P` of Lemma X:11.4 (X 6973–6974): "`g` carries the original
  highest-weight simple on the nonperipheral family" (X 7561–7562), with the peripheral
  powers. It need not be simple. -/
  g : P.Obj
  /-- The object `g⟨d, -d⟩`. -/
  gShift : P.Obj
  /-- `gShift` is the shift `g⟨d, -d⟩`. -/
  shift : ((P.yoneda g).bishift d (-d)).Hom (P.yoneda gShift)
  shift_quasiIso : ∀ c, (shift.app c).QuasiIso
  /-- The simple factors `L(r) ⊠ Q` of `g`, for `Q` the simple factors of the peripheral
  powers. -/
  gFactors : Multiset ι
  /-- `g⟨d, -d⟩` has a finite filtration by the simples `(L(r) ⊠ Q)⟨d, -d⟩`. -/
  g_filtration : ∃ e, SimpleFiltration L false (gFactors.map (internalShift d)) e
    (P.yoneda gShift)
  /-- The positive stack `S` is `stack gPos μPos`. -/
  gPos : γ
  /-- The positive stack `S` is `stack gPos μPos`. -/
  μPos : ι
  /-- The bottom quantum layer of `S` (Lemma X:11.4, X 6984–6996), of quantum shift `-d`,
  with the inclusion of `g⟨d, -d⟩` in it (X 7058–7059). The map `g⟨d, -d⟩ → S` of the lemma
  (X 7556–7558) is the composite `CrossingStep.proj`. It is a monomorphism of the heart:
  "This is injective on bottom perverse cohomology, so its cone has no negative perverse
  cohomology" (X 7059–7060), which is `DGCat.BottomLayer.proj_injective`. -/
  bottom : BottomLayer L gShift (stack gPos μPos) (-d)
  /-- "The padded `g` contains the desired placement as an unshifted retract" (X 7570–7571):
  a nonzero tested bidegree of the lift `a` is a nonzero tested bidegree of the placement of
  `g`, with no shift. -/
  source : TestedShift T (G.test a.val) (vacuumHom G.vacuum (place.obj g)) 0 0
  /-- "The cone has […] only factors of smaller width" (X 7562–7563): the positive stack has
  a finite filtration by the factors of `g⟨d, -d⟩` and shifts of other simples whose
  placements are built from tests of smaller intersection (Lemma X:11.4, X 6975–6979,
  7061–7063). -/
  pos : StackFactors G T place L l (gFactors.map (internalShift d)) (stack gPos μPos)
  /-- The negative stack `S'` is `stack gNeg μNeg`. -/
  gNeg : γ
  /-- The negative stack `S'` is `stack gNeg μNeg`. -/
  μNeg : ι
  /-- "Their placements in the mapping torus are isotopic with page framing" (X 7543–7544). -/
  isotopy : TestedShift T (vacuumHom G.vacuum (place.obj (stack gPos μPos)))
    (vacuumHom G.vacuum (place.obj (stack gNeg μNeg))) 0 0
  /-- The full through object `g'⟨-d', d'⟩` is `stack gThr μThr`. -/
  gThr : γ
  /-- The full through object `g'⟨-d', d'⟩` is `stack gThr μThr`. -/
  μThr : ι
  /-- The object `g'`, unshifted. -/
  g' : P.Obj
  /-- `stack gThr μThr` is the shift `g'⟨-d', d'⟩`. -/
  shift' : ((P.yoneda g').bishift (-d') d').Hom (P.yoneda (stack gThr μThr))
  shift'_quasiIso : ∀ c, (shift'.app c).QuasiIso
  /-- "Project the negative stack to its full through object" (X 7560–7561), reflected. -/
  incl : (P.Hom (stack gThr μThr) (stack gNeg μNeg)).V
  incl_closed : (P.Hom (stack gThr μThr) (stack gNeg μNeg)).d incl = 0
  incl_deg : incl ∈ (P.Hom (stack gThr μThr) (stack gNeg μNeg)).deg 0 0
  /-- "The switched cube filters this fiber by shifts of smaller-intersection states"
  (X 7563–7564): the factors of a finite filtration of the fiber by shifted simples, in any
  order. -/
  negFactors : Multiset (ShiftLabel ι)
  neg_filtration : ∃ e, SimpleFiltration L false negFactors e
    (LeftModule.cone ((P.yoneda (stack gThr μThr)).ofElement (stack gNeg μNeg) incl incl_closed
      incl_deg))
  /-- The module (11.3) of the placement of the simple of each factor, unshifted, is built
  from tests of labels of smaller intersection with shifts at least zero. -/
  neg_small : ∀ x ∈ negFactors,
    Series (SmallerFactor G T l) 0 (vacuumHom G.vacuum (place.obj (L x.1)))
  /-- The lift of the fixed target (X 7570–7572). -/
  tgt : target.Relift
  /-- "The unshifted placement of `g'`, including its framing and all peripheral labels, is
  fixed up to lift" (X 7581–7582): a nonzero tested bidegree of the placement of `g'` is a
  nonzero tested bidegree of the lift `tgt` of the target, with no shift. -/
  through : TestedShift T (vacuumHom G.vacuum (place.obj g')) (G.test tgt.val) 0 0

variable {G T}

/-- The map `g⟨d, -d⟩ → S` of Lemma X:11.4 (X 7556–7558), reflected. -/
abbrev CrossingStep.proj {P : DGCat k} {ι γ : Type} {L : ι → P.Obj} {stack : γ → ι → P.Obj}
    {l target : G.Label} {a : l.Relift} {N : ℤ} (c : CrossingStep G T L stack l target a N) :
    (P.Hom (stack c.gPos c.μPos) c.gShift).V := c.bottom.proj

theorem CrossingStep.proj_closed {P : DGCat k} {ι γ : Type} {L : ι → P.Obj}
    {stack : γ → ι → P.Obj} {l target : G.Label} {a : l.Relift} {N : ℤ}
    (c : CrossingStep G T L stack l target a N) :
    (P.Hom (stack c.gPos c.μPos) c.gShift).d c.proj = 0 := c.bottom.proj_closed

theorem CrossingStep.proj_deg {P : DGCat k} {ι γ : Type} {L : ι → P.Obj}
    {stack : γ → ι → P.Obj} {l target : G.Label} {a : l.Relift} {N : ℤ}
    (c : CrossingStep G T L stack l target a N) :
    c.proj ∈ (P.Hom (stack c.gPos c.μPos) c.gShift).deg 0 0 := c.bottom.proj_deg

/-- **The perverse bound of Lemma X:11.4** (X 6983–6984) for the map `g⟨d, -d⟩ → S`: the
positive stack is in the heart by Proposition X:7.3 and the map is a monomorphism, because the
bottom quantum layer injects on perverse cohomology (X 6997–7001,
`DGCat.SimpleFiltration.layer_injective`). -/
theorem CrossingStep.proj_cohGE {P : DGCat k} {ι γ : Type} {L : ι → P.Obj}
    {stack : γ → ι → P.Obj} (E : P.ExactStacking L stack) {l target : G.Label} {a : l.Relift}
    {N : ℤ} (c : CrossingStep G T L stack l target a N) (μ : ι) :
    ((LeftModule.cone ((P.yoneda (stack c.gPos c.μPos)).ofElement c.gShift c.proj c.proj_closed
      c.proj_deg)).obj (L μ)).CohGE 0 := by
  obtain ⟨e, F⟩ := c.g_filtration
  refine SimpleFiltration.cone_ofElement_cohGE_of_injective E.simples c.proj c.proj_closed
    c.proj_deg F (fun x hx => ?_) (E.stack_inHeart c.gPos c.μPos).to_simple
    (c.bottom.proj_injective E.simples (E.stack_inHeart c.gPos c.μPos).to_simple) μ
  obtain ⟨ν, -, rfl⟩ := Multiset.mem_map.1 hx
  exact (add_neg_cancel c.d).ge

/-- **"The cone has nonnegative perverse degrees and only factors of smaller width"**
(X 7558–7559): the composition series of the cone of the map of Lemma X:11.4, from the
filtrations of `g⟨d, -d⟩` and of the positive stack, Proposition X:7.2(2) and Proposition
X:7.3. The placement of a shifted simple is the shift of the placement
(`Series.transfer_shiftedSimple`). -/
theorem CrossingStep.proj_series {P : DGCat k} {ι γ : Type} {L : ι → P.Obj}
    {stack : γ → ι → P.Obj} (E : P.ExactStacking L stack) {l target : G.Label} {a : l.Relift}
    {N : ℤ} (c : CrossingStep G T L stack l target a N) :
    PlacedFiltration G c.place L (ShiftOfSeries T (SmallerFactor G T l)) c.proj c.proj_closed
      c.proj_deg := by
  obtain ⟨others, e, F, hsmall⟩ := c.pos
  obtain ⟨e₂, FY⟩ := c.g_filtration
  refine PlacedFiltration.of_filteredSource E.simples (fun x hx => ?_) FY F
    (fun x hx => ⟨(hsmall x hx).1, ?_⟩) (c.proj_cohGE E)
  · obtain ⟨ν, -, rfl⟩ := Multiset.mem_map.1 hx
    exact add_neg_cancel c.d
  · exact Series.transfer_shiftedSimple T G.vacuum c.place L x (hsmall x hx).2

/-- **"so both cohomologies have only smaller-intersection factors"** (X 7564–7565): the
composition series of the fiber of the projection of the negative stack, from its filtration
by the switched states and Proposition X:7.2(2). -/
theorem CrossingStep.incl_series {P : DGCat k} {ι γ : Type} {L : ι → P.Obj}
    {stack : γ → ι → P.Obj} (S : P.SimpleLabels L) {l target : G.Label} {a : l.Relift}
    {N : ℤ} (c : CrossingStep G T L stack l target a N) :
    PlacedFiltration G c.place L (ShiftOfSeries T (SmallerFactor G T l)) c.incl c.incl_closed
      c.incl_deg := by
  obtain ⟨e, F⟩ := c.neg_filtration
  exact PlacedFiltration.of_simpleFiltration S F fun x hx =>
    Series.transfer_shiftedSimple T G.vacuum c.place L x (c.neg_small x hx)

/-- **The two long exact sequences and the isotopy** (X 7576–7583): for `h + q < 0`,
`H^{h,q} D(g) ↪ H^{h+d,q-d} D(S) ≃ H^{h+d,q-d} D(S') ↪ H^{h+d+d',q-d-d'} D(g')`. The bounds on
the two tested cones come from `DGCat.ExactStacking` and the induction hypothesis, and the
shifts of the tests of `g⟨d, -d⟩` and `g'⟨-d', d'⟩` from `TestedShift.of_shift`. -/
theorem CrossingStep.transfer {P : DGCat k} {ι γ : Type} {L : ι → P.Obj}
    {stack : γ → ι → P.Obj} (E : P.ExactStacking L stack) {l target : G.Label} {a : l.Relift}
    {N : ℤ}
    (c : CrossingStep G T L stack l target a N)
    (ih : ∀ n M, SmallerFactor G T l n M → (barTensor T M).CohGE n) {h q : ℤ}
    (hn : h + q < 0) (hne : (barTensor T (G.test a.val)).Hdeg h q ≠ ⊥) :
    (barTensor T (G.test c.tgt.val)).Hdeg (h + c.d + c.d') (q - c.d - c.d') ≠ ⊥ := by
  have hc1 := ((c.proj_series E).series E.simples (c.proj_cohGE E)).cohGE T
    (ShiftOfSeries.cohGE ih)
  have hc2 := ((c.incl_series E.simples).series E.simples (E.cone_stack_stack_cohGE c.gThr c.gNeg
    c.μThr c.μNeg c.incl c.incl_closed c.incl_deg)).cohGE T (ShiftOfSeries.cohGE ih)
  have h1 := (c.source.trans (TestedShift.of_shift c.shift c.shift_quasiIso)) h q hne
  have h2 := barMap_Hdeg_ne_bot T _ (hc1.Hdeg_eq_bot (by omega)) h1
  have h4 := barMap_Hdeg_ne_bot T _ (hc2.Hdeg_eq_bot (by omega)) (c.isotopy _ _ h2)
  have h5 := ((TestedShift.of_shift' c.shift' c.shift'_quasiIso).trans c.through) _ _ h4
  have e1 : h + c.d + c.d' = h + (0 + c.d) + 0 + (-(-c.d') + 0) := by ring
  have e2 : q - c.d - c.d' = q + (0 + -c.d) + 0 + (-c.d' + 0) := by ring
  rw [e1, e2]
  exact h5

variable (G T)

/-- **The inputs of Sections X:11.2–11.6** for one right test module `T` (in the paper a
bounded-above truncation, X 6877–6885). -/
structure SupportInputs where
  /-- The inputs of Lemma X:11.3(2). -/
  upper : UpperInputs G T
  /-- **Section X:11.5**: for every lift, the table of the pass (X 7448–7455), over the
  elementary terms of Lemma X:11.3(1) with their shifts (X 7334–7338) and, when the other
  page carries a pass too, the elementary outputs with that pass (X 7456–7468). An
  elementary term of shift `δ ≥ n` is a retract of a module built from the shifted free
  modules `Hom(pt, -)⟨a, b⟩`, `a + b ≥ n` (`FreeRetract`, X 6919–6921); one that contains an
  exceptional core is acyclic. -/
  pass : ∀ l : G.Label, (G.nodeInt l).1 ≤ 2 → (G.nodeInt l).2 ≤ 2 → ∀ a : l.Relift,
    ∃ a' : l.Relift, PassTable G T (twoPassBase G T (FreeRetract pt)) 0 (G.test a.val)
      (G.test a'.val)
  /-- The category of the four-holed page, reflected. -/
  page : DGCat k
  /-- The index of the simples of the page. -/
  ι : Type
  /-- The index of the planar generators. -/
  γ : Type
  /-- The simples. -/
  simple : ι → page.Obj
  /-- The stacks of a simple by a planar generator. -/
  stack : γ → ι → page.Obj
  /-- **Propositions X:7.2(2) and X:7.3** for the page. -/
  heart : page.ExactStacking simple stack
  /-- The fixed target of Section X:11.6 (X 7584–7585): "The unshifted placement of `g'`,
  including its framing and all peripheral labels, is fixed up to lift." -/
  target : ∀ l : G.Label, (2 < (G.nodeInt l).1 ∨ 2 < (G.nodeInt l).2) → G.Label
  /-- Section X:11.6: the comparisons, with `d + d'` as large as we please. -/
  crossing : ∀ (l : G.Label) (hl : 2 < (G.nodeInt l).1 ∨ 2 < (G.nodeInt l).2) (a : l.Relift)
    (N : ℤ), CrossingStep G T simple stack l (target l hl) a N

variable {G T}

/-- **The intersection induction of Sections X:11.2–11.6**, from the named inputs. -/
def SupportInputs.intersectionSupport (I : SupportInputs G T) (hT : T.CohGE 0) {n₀ : ℤ}
    (hup : (T.obj pt).CohHLE n₀) : IntersectionSupport G.nodeInt (G.testedSupport T) where
  upper l := Classical.choose (I.upper.exists_upper hup l)
  bounded l h q hs := by
    obtain ⟨a, ha⟩ := hs
    by_contra hlt
    exact ha (Classical.choose_spec (I.upper.exists_upper hup l) a h q (by omega))
  small l h1 h2 _ _ hs hn := by
    obtain ⟨a, ha⟩ := hs
    obtain ⟨a', ht⟩ := I.pass l h1 h2 a
    exact ⟨a', ht.passStep.raise
      (ShiftedBase.cohGE (twoPassBase.cohGE fun n M => FreeRetract.cohGE hT n M)) ha (by omega)⟩
  large l hl ih := ⟨I.target l hl, fun h q hs hn n => by
    obtain ⟨a, ha⟩ := hs
    have c := I.crossing l hl a (n - h)
    exact ⟨h + c.d + c.d', q - c.d - c.d', by have := c.large; omega, c.tgt,
      c.transfer I.heart (SmallerFactor.cohGE ih) hn ha⟩⟩

/-- The page test model from the inputs of Sections X:11.2–11.6 on the bounded-above
truncations. -/
def PageTestModel.ofSupportInputs (hR : R.NonpositiveHomological)
    (inputs : ∀ T : R.RightModule, T.CohGE 0 → ∀ n : ℕ, SupportInputs G (T.upperTruncation hR n)) :
    PageTestModel G :=
  PageTestModel.ofNonpositive hR fun T hT n =>
    (inputs T hT n).intersectionSupport (T.upperTruncation_cohGE hR n 0 hT)
      ((T.obj pt).upperTruncation_cohHLE n)

/-- The page test model from the inputs of Sections X:11.2–11.6 over a cohomologically
nonpositive source `R` (`∀ a b, (R.Hom a b).CohHLE 0`, X l.6877–6885), replacing `R`
by its canonical nonpositive model `R.nonpositiveModel` rather than requiring chain-level
`R.NonpositiveHomological`. -/
def PageTestModel.ofHomUpperSupportInputs (hR : ∀ a b, (R.Hom a b).CohHLE 0)
    (inputs : ∀ T : R.RightModule, T.CohGE 0 → ∀ n : ℕ,
      SupportInputs G.restrictNonpositive
        ((R.nonpositiveModelIncl.restrictRight T).upperTruncation
          R.nonpositiveModel_nonpositive n)) :
    PageTestModel G :=
  PageTestModel.ofHomUpperRestrict hR fun T hT n =>
    (inputs T hT n).intersectionSupport
      ((R.nonpositiveModelIncl.restrictRight T).upperTruncation_cohGE
        R.nonpositiveModel_nonpositive n 0 fun c => hT c)
      (((R.nonpositiveModelIncl.restrictRight T).obj pt).upperTruncation_cohHLE n)

end ExoticS4.PageCalculation
