/-
Paper X, Lemma 11.4: the cone of a map from `L(r) ⊠ P`, a source that is not simple.
-/
module

public import ExoticS4.Paper.Heart.StagedFiltration

/-!
# The cone of Lemma X:11.4 for the source `L(r) ⊠ P`

Lemma X:11.4 gives a triangle `(L(r) ⊠ P)⟨b⟩ → W → U` "with `U` in perverse degrees at least
`s` and all its simple factors of smaller width" (X 6983–6984), where `P` is "a fixed product
of peripheral powers" (X 6973–6974). In positive characteristic the powers are not
semisimple, so the source `g = L(r) ⊠ P` is not simple: it has a finite filtration by the
simples `L(r) ⊠ Q`, `Q` a simple factor of `P`, all of perverse degree zero.
`Heart/PerverseSorting.lean` treats a simple source. This file treats a source with a finite
filtration by simples of one perverse degree.

* `SimpleFiltration.cone_hom`: the cone of a map `N → M` between filtered modules is filtered
  by the factors of `M` and the suspensions of the factors of `N`.
* `SimpleFiltration.sort_of_cohGE_of_factors`: let `U` be filtered by the suspensions of a
  multiset `T` of factors of one degree `d` and by the factors `l` of `W`, where each member
  of `T` occurs in `l` exactly as often as in `T`. If the values of `U` on the simples are in
  `δ ≥ d`, then `U` has a sorted filtration whose factors are factors of `W` not in `T`.
* `SimpleFiltration.cone_ofElement_of_filtration`: the same for the fiber of a closed map
  `u : X → Y` of bidegree `(0, 0)`, from a filtration of `Y` by shifted simples of perverse
  degree zero and a filtration of `X` by those factors and shifts of other simples.
* `SimpleFiltration.cohGE_of_le_deg`, `cone_ofElement_cohGE_of_injective`: **the perverse
  bound.** The fiber of `u` has maps from the simples in `δ ≥ 0` when `X` has, and `u`
  induces an injection on the classes of `δ = 0` of maps from each simple to `Y`: the map
  `g⟨b⟩ → W` is a monomorphism of the heart ("This is injective on bottom perverse
  cohomology, so its cone has no negative perverse cohomology", X 7062–7063).
* `SimpleFiltration.yoneda_simple`, `injective_of_cls_ne_zero`: a simple source is the case
  of one factor, and there the injectivity says that the class of `u` is not zero.

The modules are those of a reflected category, as in `Heart/CompositionSeries.lean`: the
value of the module of `X` on a simple `L μ` is the complex of maps from `L μ` to `X` in the
page category.
-/

@[expose] public noncomputable section

namespace ExoticS4

namespace DGCat

variable {k : Type} [Field k] {P : DGCat k} {ι : Type} {L : ι → P.Obj}

namespace SimpleFiltration

variable {l l₁ l₂ : Multiset (ShiftLabel ι)} {e e₂ : ℤ} {M N : P.LeftModule}

/-- **The cone of a map between filtered modules.** If `N` has factors `l₁` and `M` has
factors `l₂`, the cone of `φ : N → M` has the factors `l₂` and the suspensions of the factors
`l₁`. -/
theorem cone_hom (F₁ : SimpleFiltration L false l₁ e N) (φ : N.Hom M)
    (F₂ : SimpleFiltration L false l₂ e₂ M) :
    SimpleFiltration L false (l₁.map ShiftLabel.susp + l₂) e (LeftModule.cone φ) := by
  induction F₁ generalizing M l₂ e₂ with
  | zero h =>
    rw [Multiset.map_zero, zero_add]
    exact F₂.bound_irrelevant.of_quasiIso (LeftModule.coneIncl φ)
      (LeftModule.coneIncl_quasiIso_of_acyclic φ h)
  | step t ψ _ _ ih =>
    rw [Multiset.map_cons, Multiset.cons_add, ← Multiset.add_cons]
    exact (ih (LeftModule.conePush ψ φ) (F₂.cone t (φ.comp ψ))).of_quasiIso
      (LeftModule.coneOctahedron ψ φ) (LeftModule.coneOctahedron_quasiIso ψ φ)
  | mono _ _ ih => exact (ih φ F₂).bound_irrelevant

/-- **The factors of the cone of Lemma X:11.4** (X 6983–6984), for a source that is not
simple. Let `U` be filtered by the suspensions of a multiset `T` of shifted simples of one
perverse degree `d` and by the factors `l` of a module `W`, where every member of `T` occurs
in `l` exactly as often as in `T`, and no double suspension of a member of `T` occurs in `l`.
If the values of `U` on the simples are in `δ ≥ d`, then `U` has a sorted filtration whose
factors are factors of `W` not in `T`. -/
theorem sort_of_cohGE_of_factors [DecidableEq ι] (S : P.SimpleLabels L) {U : P.LeftModule}
    {T : Multiset (ShiftLabel ι)} {d : ℤ}
    (F : SimpleFiltration L false (T.map ShiftLabel.susp + l) e U) (hT : ∀ t ∈ T, t.deg = d)
    (hU : ∀ ν, (U.obj (L ν)).CohGE d) (hcount : ∀ t ∈ T, l.count t = T.count t)
    (h2 : ∀ t ∈ T, t.susp.susp ∉ l) :
    ∃ (l' : Multiset (ShiftLabel ι)) (e' : ℤ), SimpleFiltration L true l' e' U ∧
      ∀ x ∈ l', x ∈ l ∧ x ∉ T := by
  obtain ⟨l', c, e', F', hl⟩ := F.sort S
  have hdeg := F'.forall_deg_ge S hU
  have hE : ∀ x, Multiset.count x (T.map ShiftLabel.susp) + Multiset.count x l =
      Multiset.count x l' + Multiset.count x c + Multiset.count x (c.map ShiftLabel.susp) :=
    fun x => by rw [← Multiset.count_add, hl, Multiset.count_add, Multiset.count_add]
  have hmap : ∀ (m : Multiset (ShiftLabel ι)) (x : ShiftLabel ι),
      Multiset.count x.susp (m.map ShiftLabel.susp) = Multiset.count x m := fun m x =>
    Multiset.count_map_eq_count' _ _ ShiftLabel.susp_injective x
  have hsd : ∀ x : ShiftLabel ι, x.susp.deg = x.deg - 1 := fun x => by
    change x.2.1 - 1 + x.2.2 = x.2.1 + x.2.2 - 1
    ring
  -- A label of degree other than `d - 1` is not the suspension of a member of `T`.
  have hnotT : ∀ x : ShiftLabel ι, x.deg ≠ d - 1 → Multiset.count x (T.map ShiftLabel.susp) = 0 :=
    fun x hx => Multiset.count_eq_zero.2 fun hmem => by
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hmem
      exact hx (by rw [hsd, hT t ht])
  refine ⟨l', e', F', fun x hx => ⟨?_, fun hxT => ?_⟩⟩
  · have hx' : x ∈ T.map ShiftLabel.susp + l := by
      rw [hl]
      exact Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inl hx)))
    rcases Multiset.mem_add.1 hx' with h | h
    · have h0 := hnotT x (by have := hdeg x hx; omega)
      exact absurd h (Multiset.count_eq_zero.1 h0)
    · exact h
  · have hxd := hT x hxT
    have h0 : Multiset.count x.susp l' = 0 := Multiset.count_eq_zero.2 fun hmem => by
      have := hdeg _ hmem
      have := hsd x
      omega
    have e1 := hE x.susp
    rw [hmap T, hmap c, h0, zero_add] at e1
    have e2 := hE x.susp.susp
    rw [hnotT x.susp.susp (by have := hsd x; have := hsd x.susp; omega),
      Multiset.count_eq_zero.2 (h2 x hxT), hmap c] at e2
    have e3 := hE x
    rw [hnotT x (by omega), hcount x hxT] at e3
    have hpos : 0 < Multiset.count x l' := Multiset.count_pos.2 hx
    omega

/-- A module with a filtration by shifted simples of degrees at least `d`, in any order, has
its values on the simples in `δ ≥ d` (Proposition X:7.2(2)). -/
theorem cohGE_of_le_deg (S : P.SimpleLabels L) {sorted : Bool}
    (F : SimpleFiltration L sorted l e M) {d : ℤ} (hl : ∀ x ∈ l, d ≤ x.deg) (ν : ι) :
    (M.obj (L ν)).CohGE d := by
  induction F with
  | zero h' => exact (h' _).cohGE _
  | step t ψ _ _ ih =>
    exact GComplex.CohGE.of_cone (ψ.app (L ν))
      ((shiftedSimple_cohGE S t ν).mono (hl t (Multiset.mem_cons_self t _)))
      (ih fun x hx => hl x (Multiset.mem_cons_of_mem hx))
  | mono _ _ ih => exact ih hl

/-- The module of a simple is filtered by that simple. -/
theorem yoneda_simple (ν : ι) (e : ℤ) :
    SimpleFiltration L false {((ν, 0, 0) : ShiftLabel ι)} e (P.yoneda (L ν)) := by
  rw [← Multiset.cons_zero]
  exact .step (ν, 0, 0) (P.yoneda (L ν)).unshiftZero (fun hf => absurd hf Bool.false_ne_true)
    (.zero fun c => ((P.yoneda (L ν)).unshiftZero.app c).acyclic_cone
      ((P.yoneda (L ν)).unshiftZero_quasiIso c))

/-- **The perverse bound of Lemma X:11.4** (X 6983–6984, 7062–7063), reflected, for a source
`Y` filtered by shifted simples of perverse degree zero. If `X` has maps to the simples in
`δ ≥ 0` and precomposition with `u : X → Y` is injective on the classes of `δ = 0` of maps
from `Y` to each simple, the fiber of `u` has maps to the simples in `δ ≥ 0`. -/
theorem cone_ofElement_cohGE_of_injective (S : P.SimpleLabels L) {X Y : P.Obj}
    (u : (P.Hom X Y).V) (hu : (P.Hom X Y).d u = 0) (hdeg : u ∈ (P.Hom X Y).deg 0 0)
    (FY : SimpleFiltration L false l e (P.yoneda Y)) (hl : ∀ x ∈ l, 0 ≤ x.deg)
    (hX : ∀ μ, (P.Hom X (L μ)).CohGE 0)
    (hinj : ∀ μ, ∀ ξ ∈ (P.Hom Y (L μ)).Hδ 0,
      (((P.yoneda X).ofElement Y u hu hdeg).app (L μ)).mapH ξ = 0 → ξ = 0) (μ : ι) :
    ((LeftModule.cone ((P.yoneda X).ofElement Y u hu hdeg)).obj (L μ)).CohGE 0 := by
  refine GComplex.Hom.cone_cohGE_of_exact _ (fun m hm η hη => ⟨0, zero_mem _, ?_⟩)
    fun m hm ξ hξ h0 => ?_
  · rw [hX μ m hm, Submodule.mem_bot] at hη
    rw [map_zero, hη]
  · by_cases hm0 : m = 0
    · subst hm0
      exact hinj μ ξ hξ h0
    · have hb := FY.cohGE_of_le_deg S hl μ m (by omega)
      change ξ ∈ (P.Hom Y (L μ)).Hδ m at hξ
      rw [show (P.Hom Y (L μ)).Hδ m = ⊥ from hb, Submodule.mem_bot] at hξ
      exact hξ

/-- For a simple source the injectivity says that the class of the map is not zero. -/
theorem injective_of_cls_ne_zero (S : P.SimpleLabels L) {X : P.Obj} {ν : ι}
    (u : (P.Hom X (L ν)).V) (hu : (P.Hom X (L ν)).d u = 0)
    (hdeg : u ∈ (P.Hom X (L ν)).deg 0 0) (hne : (P.Hom X (L ν)).cls u hu ≠ 0) (μ : ι) :
    ∀ ξ ∈ (P.Hom (L ν) (L μ)).Hδ 0,
      (((P.yoneda X).ofElement (L ν) u hu hdeg).app (L μ)).mapH ξ = 0 → ξ = 0 := by
  intro ξ hξ h0
  by_cases hνμ : ν = μ
  · subst hνμ
    obtain ⟨c, rfl⟩ := S.exists_smul_id ν hξ
    rw [map_smul, ofElement_mapH_id] at h0
    rcases smul_eq_zero.mp h0 with hc | hc
    · rw [hc, zero_smul]
    · exact absurd hc hne
  · rw [S.Hδ_zero_eq_bot hνμ, Submodule.mem_bot] at hξ
    exact hξ

/-- **The composition series of the cone of Lemma X:11.4** (X 6983–6984), for the source
`(L(r) ⊠ P)⟨b⟩`. Let `u : X → Y` be a closed map of bidegree `(0, 0)`. Let the module of `Y`
have a finite filtration by a multiset `T` of shifted simples of perverse degree zero, and
the module of `X` a finite filtration by `T` and by shifts of simples that do not occur in
`T`. If the fiber of `u` has maps from the simples in `δ ≥ 0`, it has a sorted filtration
whose factors are among the other factors of `X`: each suspended factor of `Y` in the fiber
cancels against the same factor of `X`. -/
theorem cone_ofElement_of_filtration (S : P.SimpleLabels L) {X Y : P.Obj} (u : (P.Hom X Y).V)
    (hu : (P.Hom X Y).d u = 0) (hdeg : u ∈ (P.Hom X Y).deg 0 0) {T : Multiset (ShiftLabel ι)}
    (hT : ∀ t ∈ T, t.deg = 0) (FY : SimpleFiltration L false T e₂ (P.yoneda Y))
    (FX : SimpleFiltration L false (T + l) e (P.yoneda X))
    (hl : ∀ x ∈ l, ∀ t ∈ T, x.1 ≠ t.1)
    (hn : ∀ μ, ((LeftModule.cone ((P.yoneda X).ofElement Y u hu hdeg)).obj (L μ)).CohGE 0) :
    ∃ (l' : Multiset (ShiftLabel ι)) (e' : ℤ),
      SimpleFiltration L true l' e' (LeftModule.cone ((P.yoneda X).ofElement Y u hu hdeg)) ∧
        ∀ x ∈ l', x ∈ l := by
  classical
  have hnot : ∀ t ∈ T, t ∉ l := fun t ht h => hl t h t ht rfl
  obtain ⟨l', e', F', hmem⟩ := (FY.cone_hom ((P.yoneda X).ofElement Y u hu hdeg)
    FX).sort_of_cohGE_of_factors S hT hn
    (fun t ht => by
      rw [Multiset.count_add, Multiset.count_eq_zero.2 (hnot t ht), add_zero])
    (fun t ht h => by
      rcases Multiset.mem_add.1 h with h | h
      · have h1 : t.susp.susp.deg = 0 := hT _ h
        have h2 : t.deg = 0 := hT t ht
        have h3 : t.susp.susp.deg = t.deg - 2 := by
          change t.2.1 - 1 - 1 + t.2.2 = t.2.1 + t.2.2 - 2
          ring
        omega
      · exact hl _ h t ht rfl)
  refine ⟨l', e', F', fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hmem x hx
  exact (Multiset.mem_add.1 h1).resolve_left h2

end SimpleFiltration

end DGCat

end ExoticS4
