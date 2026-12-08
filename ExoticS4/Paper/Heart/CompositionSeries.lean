/-
Paper X, Proposition 7.3 and Sections 11.4–11.6: composition series, and their image under
a placement.
-/
module

public import ExoticS4.Paper.Heart.ThroughState
public import ExoticS4.Paper.PageEstimate.MarkedHom
public import ExoticS4.Lib.Homological.DGCat.MarkedInduction
public import ExoticS4.Lib.Homological.DGCat.ConeComposition
public import ExoticS4.Lib.Homological.DGCat.LeftModuleSuspension
public import ExoticS4.Lib.Homological.DGCat.ChangeOfRings
public import ExoticS4.Lib.Homological.DGCat.RelativeBarShift
public import ExoticS4.Lib.Homological.DGCat.Bishift

/-!
# Finite perverse truncations and composition series

"By finite perverse truncations and composition series" (X 7574–7575) the paper passes from
a bound on the maps from the simples to a fiber, to a bound on the tests of the fiber. This
file separates the three statements involved.

* **Finite length** (X 4202–4203, "a bounded finite-length heart for the grading `δ`").
  `DGCat.SortedFiltration fac e M`: the left module `M` has a finite filtration whose factors
  satisfy `fac`, in nondecreasing perverse degree, all degrees at least `e`. The submodule of
  lowest degree comes first: a step is a map `S → M` from a factor of degree `e` whose cone
  has a filtration of degrees at least `e`. For `fac` the shifts of the simples
  (`DGCat.ShiftedSimple`), existence of such a filtration *for some* `e` is the statement
  that `M` has finitely many nonzero perverse cohomology objects, each of finite length. It
  carries no bound. `Heart/PerverseSorting.lean` proves its existence, from Proposition
  X:7.2(2), for every module with a finite filtration by shifted simples in any order.
* **The bound** (`DGCat.SortedFiltration.of_cohGE`). If the values of `M` on the simples are
  in `δ ≥ n`, a sorted filtration of `M` has all its degrees at least `n`. The proof is the
  usual one: the factor of lowest degree `e` maps to `M`, the cone has values on the simples
  in `δ ≥ e` by Proposition X:7.2(2), so the unit class of the factor survives in `M` in
  `δ = e`, and `e ≥ n`.
* **Exactness of the placement** (`DGCat.DGFunctor.transfer`). A dg functor `place : P → C`
  and a functor `vacuum : R → C` send a left `P`-module `N` to the left `R`-module
  `vacuum^* (C(place -, -) ⊗ᴸ_P N)`. This preserves cones
  (`DGCat.Series.of_transfer_cone`) and sends the representable of `X` to
  `C(place X, vacuum -)`, the module of (11.3) (`DGCat.Series.cone_yoneda`). Nothing is
  assumed of the placement beyond being a dg functor.

`DGCat.SortedFiltration.series_cone_vacuumHom` combines them: Hom bounds against the simples
give a `DGCat.Series` of the cone of the placed tests.

The modules are those of a reflected category, so a map of page links `x → y` is an element
of `Hom(y, x)`, the value of a left module `M` on a simple `L` is the complex of maps from
`L`, and the lowest perverse truncation of `M` is a submodule.
-/

@[expose] public noncomputable section

namespace ExoticS4.GComplex

variable {k : Type} [CommRing k] {A B : GComplex k}

/-- Exactness of `H(cone f)[-1] → H(A) → H(B)` at `H(A)`, in one bidegree. -/
theorem Hom.eq_zero_of_cone_Hdeg (f : Hom A B) {h q : ℤ} (hc : (cone f).Hdeg (h - 1) q = ⊥)
    {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q) (h0 : f.mapH ξ = 0) : ξ = 0 := by
  obtain ⟨a, ha, hdeg, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
  rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at h0
  obtain ⟨b, hb⟩ := h0
  obtain ⟨b', hb'deg, hb'⟩ := B.exists_primitive_of_mem_deg (f.deg_le h q hdeg) b hb
  have hcl : (cone f).d ((a, -b') : A.V × B.V) = 0 := by
    rw [cone_d_apply, ha, map_neg, hb', neg_zero, add_neg_cancel]
    rfl
  have hmem : ((a, -b') : A.V × B.V) ∈ (cone f).deg (h - 1) q :=
    (mem_cone_deg f).2 ⟨by rwa [sub_add_cancel], neg_mem hb'deg⟩
  have hz : (cone f).cls _ hcl = 0 := by
    have hm := (cone f).cls_mem_Hdeg hcl hmem
    rw [hc] at hm
    exact (Submodule.mem_bot k).1 hm
  obtain ⟨⟨a', b''⟩, hd⟩ := ((cone f).cls_eq_zero_iff_exists _ hcl).1 hz
  rw [cone_d_apply] at hd
  refine (A.cls_eq_zero_iff_exists a ha).2 ⟨-a', ?_⟩
  rw [map_neg]
  exact congrArg Prod.fst hd

/-- Exactness of `H(A) → H(B) → H(cone f)` at `H(B)`, in one bidegree. -/
theorem Hom.Hdeg_eq_bot_of_cone (f : Hom A B) {h q : ℤ} (hA : A.Hdeg h q = ⊥)
    (hc : (cone f).Hdeg h q = ⊥) : B.Hdeg h q = ⊥ := by
  rw [eq_bot_iff]
  intro ξ hξ
  obtain ⟨b, hb, hdeg, rfl⟩ := B.exists_cls_of_mem_Hdeg hξ
  have hcl : (cone f).d ((0, b) : A.V × B.V) = 0 := by
    rw [cone_d_apply, map_zero, map_zero, neg_zero, zero_add, hb]
    rfl
  have hmem : ((0, b) : A.V × B.V) ∈ (cone f).deg h q :=
    (mem_cone_deg f).2 ⟨zero_mem _, hdeg⟩
  have hz : (cone f).cls _ hcl = 0 := by
    have hm := (cone f).cls_mem_Hdeg hcl hmem
    rw [hc] at hm
    exact (Submodule.mem_bot k).1 hm
  obtain ⟨y, hy⟩ := ((cone f).cls_eq_zero_iff_exists _ hcl).1 hz
  obtain ⟨⟨a, b'⟩, hdeg', hd⟩ := (cone f).exists_primitive_of_mem_deg hmem y hy
  rw [cone_d_apply] at hd
  have ha : A.d a = 0 := neg_eq_zero.mp (congrArg Prod.fst hd)
  have hb' : f.f a + B.d b' = b := congrArg Prod.snd hd
  have ha_deg : a ∈ A.deg h q := by
    have := ((mem_cone_deg f).1 hdeg').1
    rwa [sub_add_cancel] at this
  have hacls : A.cls a ha = 0 := by
    have hm := A.cls_mem_Hdeg ha ha_deg
    rw [hA] at hm
    exact (Submodule.mem_bot k).1 hm
  obtain ⟨a', ha'⟩ := (A.cls_eq_zero_iff_exists a ha).1 hacls
  refine (Submodule.mem_bot k).2 ((B.cls_eq_zero_iff_exists b hb).2 ⟨f.f a' + b', ?_⟩)
  rw [map_add, ← f.comm_apply, ha', hb']

/-- A lower bound on the source and on the cone of a map is a lower bound on the target. -/
theorem CohGE.of_cone (f : Hom A B) {n : ℤ} (hA : A.CohGE n) (hc : (cone f).CohGE n) :
    B.CohGE n :=
  fun _ hm => iSup_eq_bot.mpr fun _ =>
    f.Hdeg_eq_bot_of_cone (hA.Hdeg_eq_bot (by omega)) (hc.Hdeg_eq_bot (by omega))

end ExoticS4.GComplex

namespace ExoticS4.DGCat

open Strict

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

/-- The left modules built from base modules by cones, extensions, suspensions and
quasi-isomorphisms, with the lower bound of their shifts (X 7085–7086, 7334–7335).
`base n M` says that `M` is a base module of shift at least `n`. -/
inductive Series (base : ℤ → C.LeftModule → Prop) : ℤ → C.LeftModule → Prop
  | base {n : ℤ} {M : C.LeftModule} (h : base n M) : Series base n M
  | zero {n : ℤ} {M : C.LeftModule} (h : ∀ c, (M.obj c).Acyclic) : Series base n M
  | mono {n m : ℤ} {M : C.LeftModule} (hm : m ≤ n) (h : Series base n M) : Series base m M
  | cone {n : ℤ} {L L' : C.LeftModule} (φ : L.Hom L') (hL : Series base (n + 1) L)
      (hL' : Series base n L') : Series base n (LeftModule.cone φ)
  | ext {n : ℤ} {L L' : C.LeftModule} (φ : L.Hom L') (hL : Series base n L)
      (hc : Series base n (LeftModule.cone φ)) : Series base n L'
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
  | zero h => exact (barTensor_acyclic T _ h).cohGE _
  | mono hm _ ih => exact ih.mono hm
  | cone φ _ _ ihL ihL' =>
    exact GComplex.CohGE.of_surjective _ (leftBarCone_quasiIso T φ).2
      (GComplex.cone_cohGE_of_bounds (barMap T φ) ihL ihL')
  | ext φ _ _ ihL ihc =>
    exact GComplex.CohGE.of_cone (barMap T φ) ihL
      (GComplex.CohGE.of_injective _ (leftBarCone_quasiIso T φ).1 ihc)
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

/-- Substituting series for the base modules, with all shifts translated by `c`. -/
theorem Series.translate {b b' : ℤ → C.LeftModule → Prop} (c : ℤ)
    (hb : ∀ n M, b n M → Series b' (n + c) M) {n : ℤ} {M : C.LeftModule} (h : Series b n M) :
    Series b' (n + c) M := by
  induction h with
  | base h => exact hb _ _ h
  | zero h => exact .zero h
  | mono hm _ ih => exact ih.mono (by omega)
  | @cone n L L' φ _ _ ihL ihL' =>
    rw [add_right_comm] at ihL
    exact .cone φ ihL ihL'
  | ext φ _ _ ihL ihc => exact .ext φ ihL ihc
  | @suspend n M _ ih =>
    rw [show n - 1 + c = n + c - 1 by ring]
    exact .suspend ih
  | @fiber n L L' φ _ _ ihL' ihc =>
    rw [show n - 1 + c = n + c - 1 by ring] at ihc
    exact .fiber φ ihL' ihc
  | quasiIso φ hφ _ ih => exact .quasiIso φ hφ ih
  | quasiIso' φ hφ _ ih => exact .quasiIso' φ hφ ih

/-- Substituting series for the base modules. -/
theorem Series.bind {b b' : ℤ → C.LeftModule → Prop} (hb : ∀ n M, b n M → Series b' n M)
    {n : ℤ} {M : C.LeftModule} (h : Series b n M) : Series b' n M := by
  have := h.translate 0 fun n M hM => by rw [add_zero]; exact hb n M hM
  rwa [add_zero] at this

/-! ### Shifted simples and sorted filtrations -/

/-- `N'` is `N` shifted by `(a, b)`, on the cohomology of every value: the internal shift
`⟨j, -j⟩` and the cohomological shift of X 4202–4204, read on cohomology. The shift
`N.bishift a b` of `Lib/Homological/DGCat/Bishift.lean` is one (`LeftModule.isShift_bishift`),
and so is every module quasi-isomorphic to it. -/
def LeftModule.IsShift (N N' : C.LeftModule) (a b : ℤ) : Prop :=
  ∀ c, ∃ f : (N.obj c).H ≃ₗ[k] (N'.obj c).H,
    (∀ (h q : ℤ) (ξ : (N.obj c).H), ξ ∈ (N.obj c).Hdeg h q →
      f ξ ∈ (N'.obj c).Hdeg (h + a) (q + b)) ∧
    ∀ (h q : ℤ) (ξ : (N'.obj c).H), ξ ∈ (N'.obj c).Hdeg h q →
      f.symm ξ ∈ (N.obj c).Hdeg (h - a) (q - b)

/-- **The bigraded shift of a left module is a shift**: the cohomology of `N⟨a, b⟩` is the
cohomology of `N` with `H^{h,q}` placed in bidegree `(h + a, q + b)`. -/
theorem LeftModule.isShift_bishift (N : C.LeftModule) (a b : ℤ) : N.IsShift (N.bishift a b) a b :=
  fun c => ⟨LinearEquiv.refl k (N.obj c).H, fun h q ξ hξ => by
    change ξ ∈ (N.obj c).Hdeg (h + a - a) (q + b - b)
    rwa [add_sub_cancel_right, add_sub_cancel_right], fun _ _ _ hξ => hξ⟩

/-- A shift of a simple, of perverse degree `e`: the module `L(μ)⟨a, b⟩` with `a + b = e`
(X 4202–4204, "The internal shifts of the products of irreducible axis labels form the
simples"). -/
def ShiftedSimple {ι : Type} (L : ι → C.Obj) (e : ℤ) (N : C.LeftModule) : Prop :=
  ∃ (μ : ι) (a b : ℤ), a + b = e ∧ (C.yoneda (L μ)).IsShift N a b

/-- The module `Hom(L μ, -)⟨a, b⟩` is a shifted simple of degree `a + b`. -/
theorem ShiftedSimple.bishift {ι : Type} (L : ι → C.Obj) (μ : ι) (a b : ℤ) :
    ShiftedSimple L (a + b) ((C.yoneda (L μ)).bishift a b) :=
  ⟨μ, a, b, rfl, (C.yoneda (L μ)).isShift_bishift a b⟩

namespace ShiftedSimple

variable {ι : Type} {L : ι → C.Obj} {e : ℤ} {N : C.LeftModule}

/-- The maps from a simple to a shifted simple of degree `e` are in `δ ≥ e`
(Proposition X:7.2(2)). -/
theorem cohGE (S : C.SimpleLabels L) (hN : ShiftedSimple L e N) (ν : ι) :
    (N.obj (L ν)).CohGE e := by
  obtain ⟨μ, a, b, rfl, hs⟩ := hN
  obtain ⟨f, -, hf⟩ := hs (L ν)
  intro m hm
  refine iSup_eq_bot.mpr fun h => ?_
  rw [eq_bot_iff]
  intro ξ hξ
  have hz := hf _ _ ξ hξ
  rw [(S.lower μ ν).Hdeg_eq_bot (by omega), Submodule.mem_bot] at hz
  exact (Submodule.mem_bot k).2 (f.symm.map_eq_zero_iff.1 hz)

/-- A shifted simple of degree `e` receives a nonzero class of `δ = e` from its simple: the
shift of the identity (Proposition X:7.2(2), "scalar endomorphisms in bidegree `(0, 0)`"). -/
theorem exists_ne_bot (S : C.SimpleLabels L) (hN : ShiftedSimple L e N) :
    ∃ (μ : ι) (h q : ℤ), h + q = e ∧ (N.obj (L μ)).Hdeg h q ≠ ⊥ := by
  obtain ⟨μ, a, b, rfl, hs⟩ := hN
  obtain ⟨f, hf, -⟩ := hs (L μ)
  refine ⟨μ, 0 + a, 0 + b, by ring, fun hbot => S.id_ne_zero μ ?_⟩
  have hz := hf 0 0 _ ((C.Hom (L μ) (L μ)).cls_mem_Hdeg (C.id_closed (L μ)) (C.id_deg (L μ)))
  rw [hbot, Submodule.mem_bot] at hz
  exact f.map_eq_zero_iff.1 hz

end ShiftedSimple

/-- **A finite filtration in nondecreasing perverse degree** (X 4202–4203, 7574–7575).
`SortedFiltration fac e M`: the module `M` is filtered by finitely many factors satisfying
`fac`, the degree of a factor being the first argument of `fac`; the degrees are at least `e`
and do not decrease along the filtration, the lowest coming first as a submodule. -/
inductive SortedFiltration (fac : ℤ → C.LeftModule → Prop) : ℤ → C.LeftModule → Prop
  | zero {e : ℤ} {M : C.LeftModule} (h : ∀ c, (M.obj c).Acyclic) : SortedFiltration fac e M
  | single {e : ℤ} {M : C.LeftModule} (h : fac e M) : SortedFiltration fac e M
  | step {e : ℤ} {S M : C.LeftModule} (ψ : S.Hom M) (hS : fac e S)
      (hQ : SortedFiltration fac e (LeftModule.cone ψ)) : SortedFiltration fac e M
  | mono {e e' : ℤ} {M : C.LeftModule} (he : e ≤ e') (h : SortedFiltration fac e' M) :
      SortedFiltration fac e M

namespace SortedFiltration

variable {ι : Type} {L : ι → C.Obj} {fac : ℤ → C.LeftModule → Prop} {e : ℤ} {M : C.LeftModule}

/-- A module filtered by shifted simples of degrees at least `e` has its maps from the
simples in `δ ≥ e`. -/
theorem cohGE (S : C.SimpleLabels L) (hfac : ∀ e N, fac e N → ShiftedSimple L e N)
    (F : SortedFiltration fac e M) (ν : ι) : (M.obj (L ν)).CohGE e := by
  induction F with
  | zero h => exact (h _).cohGE _
  | single h => exact (hfac _ _ h).cohGE S ν
  | step ψ hS _ ih => exact GComplex.CohGE.of_cone (ψ.app (L ν)) ((hfac _ _ hS).cohGE S ν) ih
  | mono he _ ih => exact ih.mono he

/-- **Hom bounds against the simples bound the composition factors.** If the maps from the
simples to `M` are in `δ ≥ n`, every factor of a sorted filtration of `M` by shifted simples
has degree at least `n`. -/
theorem of_cohGE (S : C.SimpleLabels L) (hfac : ∀ e N, fac e N → ShiftedSimple L e N) {n : ℤ}
    (F : SortedFiltration fac e M) (hM : ∀ ν, (M.obj (L ν)).CohGE n) :
    SortedFiltration fac n M := by
  induction F with
  | zero h => exact .zero h
  | @single e M h =>
    rcases le_or_gt n e with hle | hlt
    · exact .mono hle (.single h)
    · obtain ⟨μ, h', q', he, hne⟩ := (hfac _ _ h).exists_ne_bot S
      exact (hne ((hM μ).Hdeg_eq_bot (by omega))).elim
  | @step e S' M ψ hS hQ _ =>
    rcases le_or_gt n e with hle | hlt
    · exact .mono hle (.step ψ hS hQ)
    · obtain ⟨μ, h', q', he, hne⟩ := (hfac _ _ hS).exists_ne_bot S
      obtain ⟨ξ, hξ, hξ0⟩ := (Submodule.ne_bot_iff _).mp hne
      have hz := (ψ.app (L μ)).mapH_mem_Hdeg hξ
      rw [(hM μ).Hdeg_eq_bot (by omega), Submodule.mem_bot] at hz
      exact (hξ0 ((ψ.app (L μ)).eq_zero_of_cone_Hdeg
        ((hQ.cohGE S hfac μ).Hdeg_eq_bot (by omega)) hξ hz)).elim
  | mono _ _ ih => exact ih hM

end SortedFiltration

/-! ### The placement -/

variable {R P : DGCat k}

/-- The left `R`-module `vacuum^* (C(place -, -) ⊗ᴸ_P N)` of a left `P`-module `N`: derived
induction along the placement, read at the vacuum (X 7568–7572, "Pair the two maps with the
fixed other page and apply `D`"). -/
def DGFunctor.transfer (vacuum : R.DGFunctor C) (place : P.DGFunctor C) (N : P.LeftModule) :
    R.LeftModule :=
  vacuum.restrictLeft (place.induceLeft N)

/-- The transfer of a map of modules. -/
def DGFunctor.transferMap (vacuum : R.DGFunctor C) (place : P.DGFunctor C) {N N' : P.LeftModule}
    (φ : N.Hom N') : (vacuum.transfer place N).Hom (vacuum.transfer place N') :=
  vacuum.restrictLeftMap ((Bimodule.ofFunctor place).mapTensorLeft φ)

/-- Restriction along a functor commutes with the cone. -/
def DGFunctor.restrictLeftCone {D : DGCat k} (F : DGFunctor C D) {X Y : D.LeftModule}
    (g : X.Hom Y) :
    (F.restrictLeft (LeftModule.cone g)).Hom (LeftModule.cone (F.restrictLeftMap g)) where
  app _ := GComplex.Hom.id _
  natural a b f := by
    rintro ⟨x, y⟩
    change (X.actL _ _ ((D.Hom _ _).sgn ((F.map a b).f f)) x, Y.actL _ _ ((F.map a b).f f) y) =
      (X.actL _ _ ((F.map a b).f ((C.Hom a b).sgn f)) x, Y.actL _ _ ((F.map a b).f f) y)
    rw [(F.map a b).sgn_apply]

variable {base : ℤ → R.LeftModule → Prop} (vacuum : R.DGFunctor C) (place : P.DGFunctor C)

/-- **The transfer is exact**: the transfer of a cone is the cone of the transfer. -/
theorem Series.of_transfer_cone {n : ℤ} {N N' : P.LeftModule} (ψ : N.Hom N')
    (h : Series base n (vacuum.transfer place (LeftModule.cone ψ))) :
    Series base n (LeftModule.cone (vacuum.transferMap place ψ)) := by
  let B := Bimodule.ofFunctor place
  refine Series.quasiIso (vacuum.restrictLeftCone (B.mapTensorLeft ψ))
    (fun c => GComplex.Hom.quasiIso_of_bijective _ Function.bijective_id) ?_
  exact Series.quasiIso' (vacuum.restrictLeftMap (B.tensorLeftModuleCone ψ))
    (fun c => GComplex.Hom.quasiIso_of_bijective _
      (B.tensorLeftModuleCone_bijective ψ (vacuum.obj c))) h

/-- A sorted filtration whose factors, placed, are built from the base modules with the shift
of their degree, gives a series of the placed module. -/
theorem SortedFiltration.series_transfer {fac : ℤ → P.LeftModule → Prop}
    (hbase : ∀ e N, fac e N → Series base e (vacuum.transfer place N)) {e : ℤ}
    {M : P.LeftModule} (F : SortedFiltration fac e M) :
    Series base e (vacuum.transfer place M) := by
  induction F with
  | zero h => exact .zero fun c => barTensor_acyclic _ _ h
  | single h => exact hbase _ _ h
  | step ψ hS _ ih =>
    exact .ext (vacuum.transferMap place ψ) (hbase _ _ hS)
      (Series.of_transfer_cone vacuum place ψ ih)
  | mono he _ ih => exact ih.mono he

/-- The transfer of a representable is the module of (11.3), compatibly with the maps
induced by a closed element of bidegree `(0, 0)`. -/
theorem Series.cone_yoneda {n : ℤ} {X Y : P.Obj} (u : (P.Hom X Y).V)
    (hu : (P.Hom X Y).d u = 0) (hdeg : u ∈ (P.Hom X Y).deg 0 0)
    (h : Series base n
      (vacuum.transfer place (LeftModule.cone ((P.yoneda X).ofElement Y u hu hdeg)))) :
    Series base n (LeftModule.cone (PageCalculation.vacuumHomMap vacuum ((place.map X Y).f u)
      ((place.map X Y).map_closed hu) ((place.map X Y).map_mem_deg hdeg))) := by
  let B := Bimodule.ofFunctor place
  let η := (P.yoneda X).ofElement Y u hu hdeg
  have w : ∀ a x, ((vacuum.restrictLeftMap (place.induceRepresentable X)).app a).f
      (((vacuum.transferMap place η).app a).f x) =
      ((PageCalculation.vacuumHomMap vacuum ((place.map X Y).f u)
        ((place.map X Y).map_closed hu) ((place.map X Y).map_mem_deg hdeg)).app a).f
        (((vacuum.restrictLeftMap (place.induceRepresentable Y)).app a).f x) :=
    fun a x => yonedaAug_precomp (B.right (vacuum.obj a)) X Y u x
  refine Series.quasiIso (LeftModule.coneComparison (vacuum.transferMap place η) _
    (vacuum.restrictLeftMap (place.induceRepresentable Y))
    (vacuum.restrictLeftMap (place.induceRepresentable X)) w)
    (fun a => GComplex.coneComparison_quasiIso _ _ _ _ (w a)
      (Bimodule.leftUnitHom_quasiIso B Y (vacuum.obj a))
      (Bimodule.leftUnitHom_quasiIso B X (vacuum.obj a))) ?_
  exact Series.of_transfer_cone vacuum place η h

/-- **Hom bounds against the simples give a series of the placed cone** (X 6983–6984,
7558–7559, 7563–7565, 7574–7575). Let `u : X → Y` be a closed map of bidegree `(0, 0)` of `P`
whose fiber has a finite filtration by shifted simples in nondecreasing degree, the placed
factors being built from the base modules with the shift of their degree. If the maps from
the simples to the fiber are in `δ ≥ n`, the cone of the induced map of the modules (11.3) is
built from the base modules with shifts at least `n`. -/
theorem SortedFiltration.series_cone_vacuumHom {ι : Type} {L : ι → P.Obj}
    (S : P.SimpleLabels L) {fac : ℤ → P.LeftModule → Prop}
    (hfac : ∀ e N, fac e N → ShiftedSimple L e N)
    (hbase : ∀ e N, fac e N → Series base e (vacuum.transfer place N)) {e n : ℤ} {X Y : P.Obj}
    (u : (P.Hom X Y).V) (hu : (P.Hom X Y).d u = 0) (hdeg : u ∈ (P.Hom X Y).deg 0 0)
    (F : SortedFiltration fac e (LeftModule.cone ((P.yoneda X).ofElement Y u hu hdeg)))
    (hM : ∀ μ, ((LeftModule.cone ((P.yoneda X).ofElement Y u hu hdeg)).obj (L μ)).CohGE n) :
    Series base n (LeftModule.cone (PageCalculation.vacuumHomMap vacuum ((place.map X Y).f u)
      ((place.map X Y).map_closed hu) ((place.map X Y).map_mem_deg hdeg))) :=
  Series.cone_yoneda vacuum place u hu hdeg
    ((F.of_cohGE S hfac hM).series_transfer vacuum place hbase)

end ExoticS4.DGCat
