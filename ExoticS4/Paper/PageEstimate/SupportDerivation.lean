/-
Paper X, Sections 11.2–11.6: the support of the truncated page tests, derived from named
statements of the paper and from Propositions 7.2 and 7.3.
-/
module

public import ExoticS4.Paper.Heart.ThroughState
public import ExoticS4.Paper.PageEstimate.TestModel
public import ExoticS4.Lib.Homological.DGCat.LeftModuleSuspension

/-!
# The intersection induction, from the heart

`PageEstimate/Support.lean` runs the induction on node intersections from the three fields
`bounded`, `small`, `large` of an `IntersectionSupport`. This file derives the three fields
from statements of Sections 11.2–11.6 of X, each a field of `SupportInputs`, and from
`DGCat.ExactStacking` (Propositions X:7.2 and X:7.3, `Heart/Statement.lean`).

Homological lemmas, for a fixed right test module `T`:

* `DGCat.barMap_Hdeg_ne_bot`: the exact segment of X 7317–7320. If the tested cone of
  `φ : L → L'` vanishes in bidegree `(h - 1, q)`, a nonzero tested class of `L` of bidegree
  `(h, q)` stays nonzero in `L'`.
* `DGCat.Series`, `DGCat.Series.cohGE`: the modules built by cones, suspensions and
  quasi-isomorphisms from base modules with given shifts ("Generation uses finite
  extensions, finite sums and retracts", X 7085–7086; "a bound `b` means that the elementary
  terms […] occur with shifts `δ ≥ b`", X 7334–7335) have the tested bound of their shifts.
* `DGCat.Sweep`, `DGCat.Sweep.Hdeg_eq_bot`: the end of the proof of Lemma X:11.3(2)
  (X 6957–6959). A locally nilpotent operator of bidegree `(a, b)`, `a > 0`, whose tested cone
  is bounded above in `h`, forces the tested cohomology to be bounded above in `h`.

The three sections of the paper:

* `UpperBound`, `UpperBound.le`: **Lemma X:11.3(2)**, field `bounded`. The remaining
  hypotheses are the bound at width zero (X 6920–6929) and, at positive width, the product
  `s` of the leading sweep coefficients with its local nilpotence (X 6934–6951) and the bound
  of its cone (X 6952–6956).
* `PassCone`, `PassCone.raise`: **Section X:11.5**, field `small`. The remaining hypothesis
  is the map `f : l⟨2, -2⟩ → l` of the four half twists (X 7305–7310) with the reduction of
  its cone to elementary terms of total shift at least one (X 7334–7476), and Lemma
  X:11.3(1) for the elementary terms.
* `TubeReduction`, `TubeReduction.series`: **Lemma X:11.5**, the induction on width that
  removes a regular fiber (X 7121–7135), used for the closures of Section X:11.5. The
  perverse bound on the cone of the map of Lemma X:11.4 is proved from
  `DGCat.SimpleLabels`. The remaining hypotheses are the lower bound of `X(V^{⊗n})`
  (X 7111–7121, which contains the estimate for the auxiliary slope `Z`), the map of Lemma
  X:11.4, the start of the induction and the two filtrations.
* `CrossingStep`, `CrossingStep.transfer`: **Section X:11.6**, field `large`. The two maps
  to and from the through states are maps in the page category between a stack and a simple,
  and between two stacks. The page category is a separate dg category `P` with a placement
  functor to the reflected model of the exterior: Propositions X:7.2 and X:7.3 are statements
  about `P`, and the tests are those of the placements. The perverse bounds on the fibers
  of the two maps are proved from `DGCat.ExactStacking` (`Heart/ThroughState.lean`). The
  remaining hypotheses are the placement, the maps themselves (Lemma X:11.4 for the positive
  stack), the isotopy between the two stacks, the three regradings, and
  `HasCompositionSeries`: a fiber with maps to the simples in `δ ≥ n`
  is built from the tests of labels of smaller intersection with shifts at least `n`
  ("By finite perverse truncations and composition series", X 7574–7575; the finite length
  of the heart, X 4202–4203, and the widths of the factors, X 6984, 7564–7565).

`SupportInputs.intersectionSupport` assembles the three, and `PageTestModel.ofSupportInputs`
is the resulting `PageTestModel`.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat

variable {k : Type} [Field k] {C : DGCat k}

/-- **The exact segment of X 7317–7320.** A tested class of bidegree `(h, q)` that dies under
`φ` is zero when the tested cone vanishes in bidegree `(h - 1, q)`. -/
theorem barMap_mapH_eq_zero_of_cone_Hdeg {L L' : C.LeftModule} (T : C.RightModule)
    (φ : L.Hom L') {h q : ℤ} (hcone : (barTensor T (LeftModule.cone φ)).Hdeg (h - 1) q = ⊥)
    {ξ : (barTensor T L).H} (hξ : ξ ∈ (barTensor T L).Hdeg h q)
    (h0 : (barMap T φ).mapH ξ = 0) : ξ = 0 := by
  obtain ⟨z, hz, hdeg, rfl⟩ := GComplex.exists_cls_of_mem_Hdeg _ hξ
  rw [GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists] at h0
  obtain ⟨w, hw⟩ := h0
  obtain ⟨v, hv⟩ := barCone_exact T φ hcone z hz hdeg w hw
  exact (GComplex.cls_eq_zero_iff_exists _ z hz).2 ⟨v, hv⟩

/-- A nonzero tested bidegree of `L` is a nonzero tested bidegree of `L'` when the tested cone
vanishes one step below. -/
theorem barMap_Hdeg_ne_bot {L L' : C.LeftModule} (T : C.RightModule) (φ : L.Hom L') {h q : ℤ}
    (hcone : (barTensor T (LeftModule.cone φ)).Hdeg (h - 1) q = ⊥)
    (hne : (barTensor T L).Hdeg h q ≠ ⊥) : (barTensor T L').Hdeg h q ≠ ⊥ := by
  obtain ⟨ξ, hξ, hξ0⟩ := (Submodule.ne_bot_iff _).mp hne
  exact (Submodule.ne_bot_iff _).mpr ⟨(barMap T φ).mapH ξ, (barMap T φ).mapH_mem_Hdeg hξ,
    fun h0 => hξ0 (barMap_mapH_eq_zero_of_cone_Hdeg T φ hcone hξ h0)⟩

/-- The left modules built from base modules by cones, suspensions and quasi-isomorphisms,
with the lower bound of their shifts (X 7085–7086, 7334–7335). `base n M` says that `M` is a
base module of shift at least `n`. -/
inductive Series (base : ℤ → C.LeftModule → Prop) : ℤ → C.LeftModule → Prop
  | base {n : ℤ} {M : C.LeftModule} (h : base n M) : Series base n M
  | mono {n m : ℤ} {M : C.LeftModule} (hm : m ≤ n) (h : Series base n M) : Series base m M
  | cone {n : ℤ} {L L' : C.LeftModule} (φ : L.Hom L') (hL : Series base (n + 1) L)
      (hL' : Series base n L') : Series base n (LeftModule.cone φ)
  | suspend {n : ℤ} {M : C.LeftModule} (h : Series base n M) : Series base (n - 1) M.suspend
  | fiber {n : ℤ} {L L' : C.LeftModule} (φ : L.Hom L') (hL' : Series base n L')
      (hc : Series base (n - 1) (LeftModule.cone φ)) : Series base n L
  | quasiIso {n : ℤ} {M M' : C.LeftModule} (φ : M.Hom M') (hφ : ∀ c, (φ.app c).QuasiIso)
      (h : Series base n M) : Series base n M'
  | quasiIso' {n : ℤ} {M M' : C.LeftModule} (φ : M.Hom M') (hφ : ∀ c, (φ.app c).QuasiIso)
      (h : Series base n M') : Series base n M

/-- A module built with shifts at least `n` from base modules that have the tested bound of
their shifts has tested bound `n`. -/
theorem Series.cohGE {base : ℤ → C.LeftModule → Prop} (T : C.RightModule)
    (hb : ∀ n M, base n M → (barTensor T M).CohGE n) {n : ℤ} {M : C.LeftModule}
    (h : Series base n M) : (barTensor T M).CohGE n := by
  induction h with
  | base h => exact hb _ _ h
  | mono hm _ ih => exact ih.mono hm
  | cone φ _ _ ihL ihL' =>
    exact GComplex.CohGE.of_surjective _ (leftBarCone_quasiIso T φ).2
      (GComplex.cone_cohGE_of_bounds (barMap T φ) ihL ihL')
  | @suspend n M _ ih =>
    refine GComplex.CohGE.of_surjective _ ((barTensorSuspend T M).quasiIso_of_bijective
      (barTensorSuspend_bijective T M)).2 ((GComplex.shift_cohGE_iff _ (n - 1)).2 ?_)
    rwa [sub_add_cancel]
  | fiber φ _ _ ihL' ihc =>
    intro m hm
    refine iSup_eq_bot.mpr fun h => ?_
    rw [eq_bot_iff]
    intro ξ hξ
    have hz := (barMap T φ).mapH_mem_Hdeg hξ
    rw [ihL'.Hdeg_eq_bot (by omega), Submodule.mem_bot] at hz
    exact (Submodule.mem_bot k).2
      (barMap_mapH_eq_zero_of_cone_Hdeg T φ (ihc.Hdeg_eq_bot (by omega)) hξ hz)
  | quasiIso φ hφ _ ih => exact GComplex.CohGE.of_surjective _ (barMap_quasiIso T φ hφ).2 ih
  | quasiIso' φ hφ _ ih => exact GComplex.CohGE.of_injective _ (barMap_quasiIso T φ hφ).1 ih

/-- An operator of bidegree `(a, b)` on the tested cohomology of `L`, induced by a map of left
modules from a regrading of `L` (the product `s` of the leading sweep coefficients,
X 6932–6934). The regrading is given on tested cohomology. -/
structure Sweep (T : C.RightModule) (L : C.LeftModule) (a b : ℤ) where
  /-- The source of the map: `L` shifted by `(a, b)`. -/
  shifted : C.LeftModule
  /-- The regrading on tested cohomology. -/
  regrade : (barTensor T L).H →ₗ[k] (barTensor T shifted).H
  regrade_injective : Function.Injective regrade
  regrade_mem : ∀ (h q : ℤ) (ξ : (barTensor T L).H), ξ ∈ (barTensor T L).Hdeg h q →
    regrade ξ ∈ (barTensor T shifted).Hdeg (h + a) (q + b)
  /-- The map of left modules. -/
  map : shifted.Hom L

namespace Sweep

variable {T : C.RightModule} {L : C.LeftModule} {a b : ℤ} (s : Sweep T L a b)

/-- The operator on tested cohomology. -/
def onH : (barTensor T L).H →ₗ[k] (barTensor T L).H := (barMap T s.map).mapH ∘ₗ s.regrade

theorem onH_mem {h q : ℤ} {ξ : (barTensor T L).H} (hξ : ξ ∈ (barTensor T L).Hdeg h q) :
    s.onH ξ ∈ (barTensor T L).Hdeg (h + a) (q + b) :=
  (barMap T s.map).mapH_mem_Hdeg (s.regrade_mem h q ξ hξ)

/-- The operator is injective in a bidegree where the tested cone vanishes. -/
theorem eq_zero_of_onH {h q : ℤ}
    (hcone : (barTensor T (LeftModule.cone s.map)).Hdeg (h + a - 1) (q + b) = ⊥)
    {ξ : (barTensor T L).H} (hξ : ξ ∈ (barTensor T L).Hdeg h q) (h0 : s.onH ξ = 0) : ξ = 0 :=
  s.regrade_injective ((barMap_mapH_eq_zero_of_cone_Hdeg T s.map hcone
    (s.regrade_mem h q ξ hξ) h0).trans (map_zero _).symm)

/-- **The end of the proof of Lemma X:11.3(2)** (X 6957–6959): "The cone sequence makes `s`
injective on `D`-cohomology in all sufficiently high `h`. Its positive `h`-degree `2m` would
then keep a nonzero class in that range nonzero under every iterate, contrary to local
nilpotence." -/
theorem Hdeg_eq_bot (ha : 0 < a) (nil : ∀ ξ, ∃ N : ℕ, s.onH^[N] ξ = 0) {B : ℤ}
    (hcone : (barTensor T (LeftModule.cone s.map)).CohHLE (B + a - 1)) {h q : ℤ} (hh : B < h) :
    (barTensor T L).Hdeg h q = ⊥ := by
  have key : ∀ N : ℕ, ∀ (h q : ℤ) (ξ : (barTensor T L).H), B < h →
      ξ ∈ (barTensor T L).Hdeg h q → s.onH^[N] ξ = 0 → ξ = 0 := by
    intro N
    induction N with
    | zero => intro h q ξ _ _ h0; exact h0
    | succ N ih =>
      intro h q ξ hh hξ h0
      rw [Function.iterate_succ_apply] at h0
      exact s.eq_zero_of_onH (hcone _ _ (by omega)) hξ
        (ih (h + a) (q + b) (s.onH ξ) (by omega) (s.onH_mem hξ) h0)
  rw [eq_bot_iff]
  intro ξ hξ
  obtain ⟨N, hN⟩ := nil ξ
  exact (Submodule.mem_bot k).2 (key N h q ξ hh hξ hN)

end Sweep

end ExoticS4.DGCat

namespace ExoticS4.PageCalculation

open DGCat

variable {k : Type} [Field k] {R : DGCat k} {pt : R.Obj}

/-- `M'` is `M` shifted by `(a, b)`, on tested cohomology: a nonzero tested bidegree `(h, q)`
of `M` is a nonzero tested bidegree `(h + a, q + b)` of `M'`. -/
def TestedShift (T : R.RightModule) (M M' : R.LeftModule) (a b : ℤ) : Prop :=
  ∀ h q, (barTensor T M).Hdeg h q ≠ ⊥ → (barTensor T M').Hdeg (h + a) (q + b) ≠ ⊥

variable (G : PageTestGeometry R pt) (T : R.RightModule)

/-- The support of the test `T` on a label: the bidegrees of nonzero tested cohomology, for
some lift (X 6886–6903). -/
abbrev PageTestGeometry.testedSupport (l : G.Label) (h q : ℤ) : Prop :=
  ∃ a : l.Relift, (barTensor T (G.test a.val)).Hdeg h q ≠ ⊥

/-- **Lemma X:11.3(2)** for a label (X 6912–6914): "If `H(N)` is bounded above in `h`, then
for each fixed pair of liftable links `l`, the cohomology of `D(l)` is bounded above in `h`,
uniformly over the lifts on the two pieces." At every lift either the bound is given (width
zero, X 6920–6929), or there is an operator `s` of bidegree `(m, b)`, `m > 0`, that is locally
nilpotent (X 6934–6951) and whose tested cone is bounded above (X 6952–6956). -/
structure UpperBound (l : G.Label) where
  /-- The bound on `h`, uniform over the lifts. -/
  upper : ℤ
  bound : ∀ a : l.Relift, (barTensor T (G.test a.val)).CohHLE upper ∨
    ∃ (m b : ℤ) (s : Sweep T (G.test a.val) m b), 0 < m ∧ (∀ ξ, ∃ N : ℕ, s.onH^[N] ξ = 0) ∧
      (barTensor T (LeftModule.cone s.map)).CohHLE (upper + m - 1)

variable {G T}

/-- The field `bounded` of the intersection induction. -/
theorem UpperBound.le {l : G.Label} (U : UpperBound G T l) {h q : ℤ}
    (hs : G.testedSupport T l h q) : h ≤ U.upper := by
  obtain ⟨a, ha⟩ := hs
  by_contra hlt
  rcases U.bound a with hb | ⟨m, b, s, hm, nil, hcone⟩
  · exact ha (hb h q (by omega))
  · exact ha (s.Hdeg_eq_bot hm nil hcone (by omega))

variable (G T)

/-- **The shifted cone of Section X:11.5** (X 7305–7335). For every lift of the label there is
a lift of the same label and a map `f : l⟨2, -2⟩ → l` between them, "It suffices to prove
nonnegative support for this shifted cone, for all lifts. Its shift adds one to the combined
degree of every resolution." The cone of `f` is built from the base modules with shifts at
least one (the table of X 7443–7447 and the two-pass argument of X 7462–7476). -/
structure PassCone (base : ℤ → R.LeftModule → Prop) (l : G.Label) : Prop where
  step : ∀ a : l.Relift, ∃ (a' : l.Relift) (shifted : R.LeftModule)
    (f : shifted.Hom (G.test a'.val)), TestedShift T (G.test a.val) shifted 2 (-2) ∧
      Series base 1 (LeftModule.cone f)

variable {G T}

/-- **The kernel argument of Section X:11.5** (X 7311–7330), the field `small` of the
intersection induction: a tested class of negative `δ` is not in the kernel of `f`. -/
theorem PassCone.raise {base : ℤ → R.LeftModule → Prop} {l : G.Label}
    (hb : ∀ n M, base n M → (barTensor T M).CohGE n) (P : PassCone G T base l) {h q : ℤ}
    (hs : G.testedSupport T l h q) (hn : h + q < 0) : G.testedSupport T l (h + 2) (q - 2) := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨a', shifted, f, hshift, hser⟩ := P.step a
  refine ⟨a', ?_⟩
  rw [sub_eq_add_neg]
  exact barMap_Hdeg_ne_bot T f ((hser.cohGE T hb).Hdeg_eq_bot (by omega)) (hshift h q ha)

variable (G T)

/-- A module that is, on tested cohomology, a shift that does not lower `δ` of the test of a
label of smaller intersection with the nodes: a composition factor `L⟨j, -j⟩[-e]`, `e ≥ 0`,
with any lift. These are the base modules of Section X:11.6, with shift zero. -/
def SmallerFactor (l : G.Label) (n : ℤ) (M : R.LeftModule) : Prop :=
  n ≤ 0 ∧ ∃ l' : G.Label, (G.nodeInt l').1 + (G.nodeInt l').2 < (G.nodeInt l).1 + (G.nodeInt l).2 ∧
    ∀ h q, (barTensor T M).Hdeg h q ≠ ⊥ →
      ∃ h' q' : ℤ, h' + q' ≤ h + q ∧ G.testedSupport T l' h' q'

variable {G T}

/-- Under the induction hypothesis the smaller factors are tested in `δ ≥ 0`. -/
theorem SmallerFactor.cohGE {l : G.Label}
    (ih : ∀ l' : G.Label, (G.nodeInt l').1 + (G.nodeInt l').2 < (G.nodeInt l).1 + (G.nodeInt l).2 →
      ∀ h q, G.testedSupport T l' h q → 0 ≤ h + q)
    (n : ℤ) (M : R.LeftModule) (hM : SmallerFactor G T l n M) : (barTensor T M).CohGE n := by
  obtain ⟨hn, l', hlt, hM⟩ := hM
  refine (cohGE_of_bidegrees _ fun h q hneg => ?_).mono hn
  by_contra hne
  obtain ⟨h', q', hle, hs⟩ := hM h q hne
  have := ih l' hlt _ _ hs
  omega

variable (G)

/-- The map of tests induced by a closed map `u : X → Y` of bidegree `(0, 0)` of a category
`P` placed in the reflected model by `place` (the page category, placed with the fixed
generator on the other page and a lift, X 7568–7572; or the category of a tube, placed in
the lifted exterior, X 7093–7094). -/
def placedMap {P : DGCat k} (place : P.DGFunctor G.C) {X Y : P.Obj} (u : (P.Hom X Y).V)
    (hu : (P.Hom X Y).d u = 0) (hdeg : u ∈ (P.Hom X Y).deg 0 0) :
    (vacuumHom G.vacuum (place.obj Y)).Hom (vacuumHom G.vacuum (place.obj X)) :=
  vacuumHomMap G.vacuum ((place.map X Y).f u) ((place.map X Y).map_closed hu)
    ((place.map X Y).map_mem_deg hdeg)

/-- **Composition series** (X 4202–4203, 6984, 7564–7565, 7574–7575). For a closed map
`u : X → Y` of bidegree `(0, 0)` of the page category `P`: if the fiber of `u` has maps to the
simples of `P` in `δ ≥ n`, the cone of the induced map of tests of the placements is built
from the base modules with shifts at least `n`. This is the finite length of the heart of
Proposition X:7.3, the statement of Lemma X:11.4 and Section X:11.6 that the factors have
smaller intersection, and exactness of the placement followed by the test. -/
def HasCompositionSeries {P : DGCat k} (place : P.DGFunctor G.C) {ι : Type} (L : ι → P.Obj)
    (base : ℤ → R.LeftModule → Prop) {X Y : P.Obj} (u : (P.Hom X Y).V)
    (hu : (P.Hom X Y).d u = 0) (hdeg : u ∈ (P.Hom X Y).deg 0 0) (n : ℤ) : Prop :=
  (∀ μ, ((LeftModule.cone ((P.yoneda X).ofElement Y u hu hdeg)).obj (L μ)).CohGE n) →
    Series base n (LeftModule.cone (placedMap G place u hu hdeg))

/-- **Removing a regular fiber** (Lemma X:11.5, X 7121–7135). `A` is the category of the
tube, reflected, with its simples `L`, and `place` its placement in the lifted exterior with
everything else fixed. `simple n` is the simple `L(n)` on the longitude parallels and
`power n` is `X(V^{⊗n})⟨-b⟩`, the full power surrounded by a regular fiber, with
`δ(b) = -1`. -/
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
  start_zero : Series base 0 (vacuumHom G.vacuum (place.obj (L (simple 0))))
  start_one : Series base 0 (vacuumHom G.vacuum (place.obj (L (simple 1))))
  /-- "The other term, `X(V^{⊗n})⟨-b⟩`, has an outer regular fiber and shift `+1` in `δ`"
  (X 7131–7132): it is built with shifts at least one once the simples of width at most `n`
  are built. -/
  power_series : ∀ n, (∀ m ≤ n, Series base 0 (vacuumHom G.vacuum (place.obj (L (simple m))))) →
    Series base 1 (vacuumHom G.vacuum (place.obj (power n)))
  /-- The factors of the cone have "widths at most `n`" (X 7129): once the simples of width at
  most `n` are built, the composition series of the cone is built from them. -/
  factor_series : ∀ n, (∀ m ≤ n, Series base 0 (vacuumHom G.vacuum (place.obj (L (simple m))))) →
    HasCompositionSeries G place L base (proj n) (proj_closed n) (proj_deg n) 0

variable {G}

/-- **Lemma X:11.5, the induction on width** (X 7129–7135): "We can therefore induct on width,
applying the construction to the smaller simples on the first side and to the inner power of
width `n` on the second." Every simple of the tube is built from the base modules with
shifts at least zero. Proposition X:7.2(2) gives the perverse bound on the cone
(`DGCat.SimpleLabels.cone_to_simple_cohGE`). -/
theorem TubeReduction.series {A : DGCat k} {place : A.DGFunctor G.C} {ι : Type} {L : ι → A.Obj}
    {base : ℤ → R.LeftModule → Prop} (S : A.SimpleLabels L) (D : TubeReduction G place L base)
    (n : ℕ) : Series base 0 (vacuumHom G.vacuum (place.obj (L (D.simple n)))) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => exact D.start_zero
    | 1, _ => exact D.start_one
    | n + 2, ih =>
      have hm : ∀ m ≤ n, Series base 0 (vacuumHom G.vacuum (place.obj (L (D.simple m)))) :=
        fun m hm => ih m (by omega)
      exact Series.fiber (placedMap G place (D.proj n) (D.proj_closed n) (D.proj_deg n))
        (Series.mono (show (0 : ℤ) ≤ 1 by omega) (D.power_series n hm))
        (Series.mono (show (0 : ℤ) - 1 ≤ 0 by omega) (D.factor_series n hm
          (S.cone_to_simple_cohGE (D.power_bound n) (D.proj n) (D.proj_closed n) (D.proj_deg n)
            (D.proj_ne n))))

variable (G T)

/-- **One comparison of Section X:11.6** (X 7556–7586), for a lift `a` of the label and a
threshold `N`. `P` is the category of the page, reflected, so a map of page links `x → y` is
an element of `Hom(y, x)`, with its simples `L` and its stacks. -/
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
  /-- The simple `g⟨d, -d⟩`. -/
  ν : ι
  /-- The positive stack `S` is `stack gPos μPos`. -/
  gPos : γ
  /-- The positive stack `S` is `stack gPos μPos`. -/
  μPos : ι
  /-- The map `g⟨d, -d⟩ → S` of Lemma X:11.4 (X 7556–7558), reflected. -/
  proj : (P.Hom (stack gPos μPos) (L ν)).V
  proj_closed : (P.Hom (stack gPos μPos) (L ν)).d proj = 0
  proj_deg : proj ∈ (P.Hom (stack gPos μPos) (L ν)).deg 0 0
  proj_ne : (P.Hom (stack gPos μPos) (L ν)).cls proj proj_closed ≠ 0
  /-- The test of the placement of `g⟨d, -d⟩` is the test of the lift `a`, shifted. -/
  source : TestedShift T (G.test a.val) (vacuumHom G.vacuum (place.obj (L ν))) d (-d)
  /-- "The cone has nonnegative perverse degrees and only factors of smaller width"
  (X 7558–7559). -/
  proj_series : HasCompositionSeries G place L (SmallerFactor G T l) proj proj_closed proj_deg 0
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
  /-- "Project the negative stack to its full through object" (X 7560–7561), reflected. -/
  incl : (P.Hom (stack gThr μThr) (stack gNeg μNeg)).V
  incl_closed : (P.Hom (stack gThr μThr) (stack gNeg μNeg)).d incl = 0
  incl_deg : incl ∈ (P.Hom (stack gThr μThr) (stack gNeg μNeg)).deg 0 0
  /-- "The switched cube filters this fiber by shifts of smaller-intersection states, so both
  cohomologies have only smaller-intersection factors." (X 7563–7565.) -/
  incl_series :
    HasCompositionSeries G place L (SmallerFactor G T l) incl incl_closed incl_deg (-1)
  /-- The lift of the fixed target (X 7570–7572). -/
  tgt : target.Relift
  /-- The test of the target is the test of `g'⟨-d', d'⟩`, shifted back. -/
  through :
    TestedShift T (vacuumHom G.vacuum (place.obj (stack gThr μThr))) (G.test tgt.val) d' (-d')

variable {G T}

/-- **The two long exact sequences and the isotopy** (X 7576–7583): for `h + q < 0`,
`H^{h,q} D(g) ↪ H^{h+d,q-d} D(S) ≃ H^{h+d,q-d} D(S') ↪ H^{h+d+d',q-d-d'} D(g')`. The bounds on
the two tested cones come from `DGCat.ExactStacking` and the induction hypothesis. -/
theorem CrossingStep.transfer {P : DGCat k} {ι γ : Type} {L : ι → P.Obj}
    {stack : γ → ι → P.Obj} (E : P.ExactStacking L stack) {l target : G.Label} {a : l.Relift}
    {N : ℤ}
    (c : CrossingStep G T L stack l target a N)
    (ih : ∀ n M, SmallerFactor G T l n M → (barTensor T M).CohGE n) {h q : ℤ}
    (hn : h + q < 0) (hne : (barTensor T (G.test a.val)).Hdeg h q ≠ ⊥) :
    (barTensor T (G.test c.tgt.val)).Hdeg (h + c.d + c.d') (q - c.d - c.d') ≠ ⊥ := by
  have hc1 := (c.proj_series (E.cone_stack_to_simple_cohGE c.gPos c.μPos c.proj c.proj_closed
    c.proj_deg c.proj_ne)).cohGE T ih
  have hc2 := (c.incl_series (E.cone_stack_stack_cohGE c.gThr c.gNeg c.μThr c.μNeg c.incl
    c.incl_closed c.incl_deg)).cohGE T ih
  have h2 := barMap_Hdeg_ne_bot T _ (hc1.Hdeg_eq_bot (by omega)) (c.source h q hne)
  have h4 := barMap_Hdeg_ne_bot T _ (hc2.Hdeg_eq_bot (by omega)) (c.isotopy _ _ h2)
  have h5 := c.through _ _ h4
  have e1 : h + c.d + c.d' = h + c.d + 0 + c.d' := by ring
  have e2 : q - c.d - c.d' = q + -c.d + 0 + -c.d' := by ring
  rw [e1, e2]
  exact h5

variable (G T)

/-- **The inputs of Sections X:11.2–11.6** for one right test module `T` (in the paper a
bounded-above truncation, X 6877–6885). -/
structure SupportInputs where
  /-- Lemma X:11.3(2). -/
  upperBound : ∀ l : G.Label, UpperBound G T l
  /-- The elementary terms of Lemma X:11.3(1) with their shifts (X 7334–7338): `elementary n M`
  for an elementary term of shift `δ ≥ n`, and for every `n` when the term contains an
  exceptional core. -/
  elementary : ℤ → R.LeftModule → Prop
  /-- **Lemma X:11.3(1)** (X 6906–6911). -/
  elementary_bound : ∀ n M, elementary n M → (barTensor T M).CohGE n
  /-- Section X:11.5: the shifted cone of a pass. -/
  pass : ∀ l : G.Label, (G.nodeInt l).1 ≤ 2 → (G.nodeInt l).2 ≤ 2 → PassCone G T elementary l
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
def SupportInputs.intersectionSupport (I : SupportInputs G T) :
    IntersectionSupport G.nodeInt (G.testedSupport T) where
  upper l := (I.upperBound l).upper
  bounded l _ _ hs := (I.upperBound l).le hs
  small l h1 h2 _ _ hs hn := (I.pass l h1 h2).raise I.elementary_bound hs hn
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
  PageTestModel.ofNonpositive hR fun T hT n => (inputs T hT n).intersectionSupport

end ExoticS4.PageCalculation
