/-
Paper X, Lemma 11.4: a quantum layer injects on perverse cohomology (X l.6988-7001).
-/
module

public import ExoticS4.Paper.Heart.PerverseSorting
public import ExoticS4.Lib.Homological.DGCat.ConeExtension
public import ExoticS4.Lib.Homological.DGCat.RelativeBarShift

/-!
# The lowest quantum layer injects on perverse cohomology

The proof of Lemma X:11.4 filters the stack `W`, with the shift `⟨b⟩` removed, by quantum
shift: "By semiorthogonality we may therefore sort a finite expression into a triangle with
the shifts `≤ a` first and those `> a` last" (X 6992–6994). It continues:

"On each side of the triangle, all simple factors of perverse cohomology have quantum shifts
on that side of `a`. This holds on generators and passes through the long exact sequences,
since the condition is closed under subquotients and extensions. The connecting maps thus
vanish on perverse cohomology. In particular the bottom layer injects on perverse cohomology
and inherits the lower bound zero." (X 6997–7001.)

This file proves that paragraph from Proposition X:7.2(2), for left modules over the
reflected category, as in `Heart/CompositionSeries.lean`: the value of the module of `X` on a
simple `L ν` is the complex of maps from `L ν` to `X`. Let `u : B → W` be a map of modules.
Let `B` have a finite filtration by shifted simples `L μ⟨a, b⟩`, in any order, whose quantum
shifts `b` lie in a set `J`, and let the cone of `u` have one whose quantum shifts lie outside
`J`. If the values of `W` on the simples are in `δ ≥ 0`, then so are those of `B`, and `u` is
injective on the classes of `δ = 0` of the values on the simples.

* `SimpleFiltration.Hdeg_eq_bot`: a filtered module has no cohomology in a bidegree where
  none of its factors has.
* `SimpleFiltration.mapH_eq_zero`: the connecting map vanishes. Let `N` have a sorted
  filtration and let `φ : N → M` be a map of modules. Fix an object `c`, a bidegree `(h, q)`
  and a degree `n`. If every factor of degree less than `n` has no nonzero map to `M` (its
  unit class has nowhere to go) and no factor of degree at least `n` has cohomology at `c` in
  bidegree `(h, q)`, then `φ` is zero on `H^{h,q}(N(c))`. The factors of low degree are peeled
  off one at a time by `LeftModule.coneExtend`: this is the factorization of `φ` through the
  truncation of `N`.
* `SimpleFiltration.eq_zero_of_mapH_eq_zero`: one bidegree of the statement. A class of `B` of
  the lowest degree `δ = m` and quantum degree `b` that dies in `W` is the image under the
  connecting map of a class of the cone of degree `m - 1`. The factors of the cone of degree
  at least `m - 1` do not carry it, by Proposition X:7.2(2) ("with `q = 0` on that boundary")
  and the hypothesis on the quantum shifts, and those of lower degree do not map to `B[1]`.
* `SimpleFiltration.layer_cohGE`, `SimpleFiltration.layer_injective`: **the statement.**
* `BottomLayer`, `BottomLayer.proj_injective`: the map `(L(r) ⊠ P)⟨b⟩ → W` of the lemma as the
  composite of the inclusion of the socle, tensored by `P`, in the bottom layer and the
  inclusion of the bottom layer in the stack (X 7058–7060). The composite is injective on the
  classes of `δ = 0` of maps from the simples once the first map is.

Only the disjointness of the two sets of quantum shifts is used. The order of the layers
("the smaller shifts first", X 6989) is what makes the triangle exist: "A morphism preserving
quantum degree from a label shifted by `i ≤ a` to one shifted by `j > a` would have unshifted
quantum degree `i - j < 0`. Such Hom complexes vanish." (X 6990–6992.) The existence of the
triangle is not proved here.
-/

@[expose] public noncomputable section

namespace ExoticS4

namespace DGCat

variable {k : Type} [Field k] {P : DGCat k} {ι : Type} {L : ι → P.Obj}

namespace SimpleFiltration

variable {l : Multiset (ShiftLabel ι)} {e : ℤ} {M N : P.LeftModule}

/-- A filtered module has no cohomology at `c` in a bidegree where none of its factors has. -/
theorem Hdeg_eq_bot {sorted : Bool} (F : SimpleFiltration L sorted l e M) (c : P.Obj) {h q : ℤ}
    (hl : ∀ t ∈ l, ((shiftedSimple L t).obj c).Hdeg h q = ⊥) : (M.obj c).Hdeg h q = ⊥ := by
  induction F with
  | zero h' => exact eq_bot_iff.2 fun ξ _ => (Submodule.mem_bot k).2 (h' c ξ)
  | step t ψ _ _ ih =>
    exact (ψ.app c).Hdeg_eq_bot_of_cone (hl t (Multiset.mem_cons_self t _))
      (ih fun x hx => hl x (Multiset.mem_cons_of_mem hx))
  | mono _ _ ih => exact ih hl

/-- **The connecting map vanishes** (X 6999–7000). Let `N` have a sorted filtration by shifted
simples and let `φ : N → M` be a map of left modules. Suppose that for every factor
`L μ⟨a, b⟩` of degree less than `n` the module `M` has no cohomology at `L μ` in bidegree
`(a, b)`, so that the factor has no nonzero map to `M`, and that no factor of degree at least
`n` has cohomology at `c` in bidegree `(h, q)`. Then `φ` is zero on `H^{h,q}(N(c))`. -/
theorem mapH_eq_zero (F : SimpleFiltration L true l e N) (φ : N.Hom M) (c : P.Obj)
    {n h q : ℤ} (hlow : ∀ t ∈ l, t.deg < n → (M.obj (L t.1)).Hdeg t.2.1 t.2.2 = ⊥)
    (hhigh : ∀ t ∈ l, n ≤ t.deg → ((shiftedSimple L t).obj c).Hdeg h q = ⊥)
    {ξ : (N.obj c).H} (hξ : ξ ∈ (N.obj c).Hdeg h q) : (φ.app c).mapH ξ = 0 := by
  induction F with
  | zero h' => rw [h' c ξ, map_zero]
  | @step e N l t ψ ht hQ ih =>
    by_cases hlt : t.deg < n
    · have hu := hlow t (Multiset.mem_cons_self t _) hlt
      have hcl := (φ.comp ψ).unitImage_closed
      have hmem := (φ.comp ψ).unitImage_mem
      have hz : (M.obj (L t.1)).cls _ hcl = 0 := by
        have hm := (M.obj (L t.1)).cls_mem_Hdeg hcl hmem
        rw [hu] at hm
        exact (Submodule.mem_bot k).1 hm
      obtain ⟨w₀, hw₀⟩ := ((M.obj (L t.1)).cls_eq_zero_iff_exists _ hcl).1 hz
      obtain ⟨w, hwdeg, hw⟩ := (M.obj (L t.1)).exists_primitive_of_mem_deg hmem w₀ hw₀
      have hfac : (φ.app c).mapH ξ = ((LeftModule.coneExtend ψ φ w hw hwdeg).app c).mapH
          (((LeftModule.coneIncl ψ).app c).mapH ξ) := by
        obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
        rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
        exact GComplex.cls_congr _ _ _ (LeftModule.coneExtend_coneIncl ψ φ w hw hwdeg c x).symm
      rw [hfac]
      exact ih (LeftModule.coneExtend ψ φ w hw hwdeg)
        (fun t' ht' => hlow t' (Multiset.mem_cons_of_mem ht'))
        (fun t' ht' => hhigh t' (Multiset.mem_cons_of_mem ht'))
        (((LeftModule.coneIncl ψ).app c).mapH_mem_Hdeg hξ)
    · have hbot : (N.obj c).Hdeg h q = ⊥ :=
        (SimpleFiltration.step t ψ ht hQ).Hdeg_eq_bot c fun t' ht' => hhigh t' ht'
          ((not_lt.1 hlt).trans ((ht rfl).le.trans
            ((SimpleFiltration.step t ψ ht hQ).le_deg t' ht')))
      rw [hbot, Submodule.mem_bot] at hξ
      rw [hξ, map_zero]
  | mono _ _ ih => exact ih φ hlow hhigh hξ

/-- **One bidegree of the injection** (X 6997–7001). Let `u : B → W` be a map of left modules
whose cone has a sorted filtration by shifted simples of quantum shifts other than `b`, and
let the values of `B` on the simples be in `δ ≥ m`. A class of `B` at a simple of bidegree
`(a, b)`, `a + b = m`, that dies in `W` is zero. -/
theorem eq_zero_of_mapH_eq_zero (S : P.SimpleLabels L) {B W : P.LeftModule} (u : B.Hom W)
    (FC : SimpleFiltration L true l e (LeftModule.cone u)) {m : ℤ}
    (hB : ∀ ν, (B.obj (L ν)).CohGE m) {ν : ι} {a b : ℤ} (hab : a + b = m)
    (hq : ∀ t ∈ l, t.2.2 ≠ b) {ξ : (B.obj (L ν)).H} (hξ : ξ ∈ (B.obj (L ν)).Hdeg a b)
    (h0 : (u.app (L ν)).mapH ξ = 0) : ξ = 0 := by
  obtain ⟨x, w, hx, hcl, hdeg, rfl⟩ := (u.app (L ν)).exists_cone_of_mapH_eq_zero hξ h0
  have hz := FC.mapH_eq_zero (LeftModule.coneProj u) (L ν) (n := m - 1)
    (fun t _ ht => by
      have hd : t.deg = t.2.1 + t.2.2 := rfl
      have hs : ((B.obj (L t.1)).shift).CohGE (m - 1) :=
        ((B.obj (L t.1)).shift_cohGE_iff (m - 1)).2 (by rw [sub_add_cancel]; exact hB t.1)
      exact hs.Hdeg_eq_bot (by omega))
    (fun t ht hle => by
      have hd : t.deg = t.2.1 + t.2.2 := rfl
      change (P.Hom (L t.1) (L ν)).Hdeg (a - 1 - t.2.1) (b - t.2.2) = ⊥
      by_cases h0 : a - 1 - t.2.1 + (b - t.2.2) = 0
      · exact S.boundary t.1 ν _ _ h0 (sub_ne_zero.2 (hq t ht).symm)
      · exact (S.lower t.1 ν).Hdeg_eq_bot (by omega))
    (GComplex.cls_mem_Hdeg _ hcl hdeg)
  have hx₁ : ((B.obj (L ν)).shift).d x = 0 := by
    change -(B.obj (L ν)).d x = 0
    rw [hx, neg_zero]
  have hz' : ((B.obj (L ν)).shift).cls x hx₁ = 0 := hz
  obtain ⟨x', hx'⟩ : ∃ x' : (B.obj (L ν)).V, -(B.obj (L ν)).d x' = x :=
    (GComplex.cls_eq_zero_iff_exists _ _ _).1 hz'
  refine ((B.obj (L ν)).cls_eq_zero_iff_exists x hx).2 ⟨-x', ?_⟩
  rw [map_neg, hx']

variable {lB lC : Multiset (ShiftLabel ι)} {eB eC : ℤ} {B W : P.LeftModule}

/-- A class of the lowest degree `δ = m` of `B` at a simple that dies in `W` is zero, when the
quantum shifts of the factors of `B` lie in `J` and those of the cone lie outside `J`. -/
private theorem eq_zero_of_layers (S : P.SimpleLabels L) (u : B.Hom W) (J : ℤ → Prop)
    (FB : SimpleFiltration L true lB eB B) (hlB : ∀ t ∈ lB, J t.2.2)
    (FC : SimpleFiltration L true lC eC (LeftModule.cone u)) (hlC : ∀ t ∈ lC, ¬ J t.2.2)
    {m : ℤ} (hB : ∀ ν, (B.obj (L ν)).CohGE m) {ν : ι} {a b : ℤ} (hab : a + b = m)
    {ξ : (B.obj (L ν)).H} (hξ : ξ ∈ (B.obj (L ν)).Hdeg a b)
    (h0 : (u.app (L ν)).mapH ξ = 0) : ξ = 0 := by
  by_cases hJ : J b
  · exact eq_zero_of_mapH_eq_zero S u FC hB hab (fun t ht hEq => hlC t ht (hEq ▸ hJ)) hξ h0
  · have hbot : (B.obj (L ν)).Hdeg a b = ⊥ := FB.Hdeg_eq_bot (L ν) fun t ht => by
      have hd : t.deg = t.2.1 + t.2.2 := rfl
      have hge := FB.forall_deg_ge S hB t ht
      change (P.Hom (L t.1) (L ν)).Hdeg (a - t.2.1) (b - t.2.2) = ⊥
      by_cases h0 : a - t.2.1 + (b - t.2.2) = 0
      · exact S.boundary t.1 ν _ _ h0 (sub_ne_zero.2 fun hEq => hJ (hEq ▸ hlB t ht))
      · exact (S.lower t.1 ν).Hdeg_eq_bot (by omega)
    rw [hbot, Submodule.mem_bot] at hξ
    exact hξ

/-- **The bottom layer inherits the lower bound zero** (X 7000–7001). Let `u : B → W` be a map
of left modules, `B` with a finite filtration by shifted simples of quantum shifts in `J` and
the cone of `u` with one of quantum shifts outside `J`, in any order. If the values of `W` on
the simples are in `δ ≥ 0`, so are those of `B`. -/
theorem layer_cohGE (S : P.SimpleLabels L) (u : B.Hom W) (J : ℤ → Prop)
    (FB : SimpleFiltration L false lB eB B) (hlB : ∀ t ∈ lB, J t.2.2)
    (FC : SimpleFiltration L false lC eC (LeftModule.cone u)) (hlC : ∀ t ∈ lC, ¬ J t.2.2)
    (hW : ∀ ν, (W.obj (L ν)).CohGE 0) (ν : ι) : (B.obj (L ν)).CohGE 0 := by
  obtain ⟨lB', eB', FB', hB'⟩ := FB.exists_sorted S
  obtain ⟨lC', eC', FC', hC'⟩ := FC.exists_sorted S
  have key : ∀ j : ℕ, min eB' 0 + j ≤ 0 → ∀ ν, (B.obj (L ν)).CohGE (min eB' 0 + j) := by
    intro j
    induction j with
    | zero => exact fun _ ν => (FB'.cohGE S ν).mono (by simp)
    | succ j ih =>
      intro hj ν m' hm'
      have hB := ih (by omega)
      by_cases hlt : m' < min eB' 0 + j
      · exact hB ν m' hlt
      · obtain rfl : m' = min eB' 0 + j := by push_cast at hm'; omega
        refine iSup_eq_bot.mpr fun h => eq_bot_iff.2 fun ξ hξ => ?_
        have hz := (u.app (L ν)).mapH_mem_Hdeg hξ
        rw [(hW ν).Hdeg_eq_bot (by push_cast at hj; omega), Submodule.mem_bot] at hz
        exact (Submodule.mem_bot k).2 (eq_zero_of_layers S u J FB'
          (fun t ht => hlB t (hB' t ht)) FC' (fun t ht => hlC t (hC' t ht)) hB (by omega) hξ hz)
  have h := key (-min eB' 0).toNat (by omega) ν
  rwa [show min eB' 0 + ((-min eB' 0).toNat : ℤ) = 0 by omega] at h

/-- **The bottom layer injects on perverse cohomology** (X 7000–7001). In the situation of
`SimpleFiltration.layer_cohGE`, the map `u` is injective on the classes of `δ = 0` of the
values on each simple. -/
theorem layer_injective (S : P.SimpleLabels L) (u : B.Hom W) (J : ℤ → Prop)
    (FB : SimpleFiltration L false lB eB B) (hlB : ∀ t ∈ lB, J t.2.2)
    (FC : SimpleFiltration L false lC eC (LeftModule.cone u)) (hlC : ∀ t ∈ lC, ¬ J t.2.2)
    (hW : ∀ ν, (W.obj (L ν)).CohGE 0) (ν : ι) {ξ : (B.obj (L ν)).H}
    (hξ : ξ ∈ (B.obj (L ν)).Hδ 0) (h0 : (u.app (L ν)).mapH ξ = 0) : ξ = 0 := by
  have hB := layer_cohGE S u J FB hlB FC hlC hW
  obtain ⟨lB', eB', FB', hB'⟩ := FB.exists_sorted S
  obtain ⟨lC', eC', FC', hC'⟩ := FC.exists_sorted S
  refine (B.obj (L ν)).eq_zero_of_HProj_eq_zero hξ fun p hp => ?_
  exact eq_zero_of_layers S u J FB' (fun t ht => hlB t (hB' t ht)) FC'
    (fun t ht => hlC t (hC' t ht)) hB hp ((B.obj (L ν)).HProj_mem p ξ)
    (by rw [GComplex.Hom.mapH_HProj, h0, map_zero])

end SimpleFiltration

/-- **The bottom quantum layer of a stack** (Lemma X:11.4, X 6984–6996, 7036–7060), for the
source `Y = (L(r) ⊠ P)⟨b⟩` and the stack `X`, in the reflected category; `q` is the quantum
shift of the through state.

"Remove `⟨b⟩` and filter the resulting object by quantum shift, with the smaller shifts
first. […] By semiorthogonality we may therefore sort a finite expression into a triangle
with the shifts `≤ a` first and those `> a` last." (X 6988–6994.) The module `layer` is the
first term of this triangle for the lowest shift, with the shift `⟨b⟩` restored, and `incl`
is its map to the stack. Its simple factors have the quantum shift `q` of the through state
and those of the cone have larger quantum shifts. "Include the socle `L(r)` of `∇(r)`, tensor
by `P`, and include the bottom layer in `W`." (X 7058–7059.) The map `socle` is the first of
these two maps, which is injective on the classes of `δ = 0` of the values on the simples
because the layer is `∇(r) ⊠ P` in perverse degree zero (X 7036–7057). -/
structure BottomLayer (L : ι → P.Obj) (Y X : P.Obj) (q : ℤ) where
  /-- The bottom quantum layer of the stack. -/
  layer : P.LeftModule
  /-- The inclusion of the bottom layer. -/
  incl : layer.Hom (P.yoneda X)
  /-- The inclusion of `(L(r) ⊠ P)⟨b⟩` in the bottom layer. -/
  socle : (P.yoneda Y).Hom layer
  /-- The simple factors of the bottom layer. -/
  layerFactors : Multiset (ShiftLabel ι)
  layer_filtration : ∃ e, SimpleFiltration L false layerFactors e layer
  /-- The factors of the bottom layer have the quantum shift of the through state. -/
  layer_shift : ∀ t ∈ layerFactors, t.2.2 = q
  /-- The simple factors of the higher layers. -/
  upperFactors : Multiset (ShiftLabel ι)
  upper_filtration : ∃ e, SimpleFiltration L false upperFactors e (LeftModule.cone incl)
  /-- The factors of the higher layers have larger quantum shifts. -/
  upper_shift : ∀ t ∈ upperFactors, q < t.2.2
  /-- The inclusion of the socle, tensored by `P`, is injective on the classes of `δ = 0` of
  maps from each simple. -/
  socle_injective : ∀ μ, ∀ ξ ∈ (P.Hom Y (L μ)).Hδ 0, (socle.app (L μ)).mapH ξ = 0 → ξ = 0

namespace BottomLayer

variable {Y X : P.Obj} {q : ℤ} (D : BottomLayer L Y X q)

/-- The map `(L(r) ⊠ P)⟨b⟩ → W` of Lemma X:11.4, reflected: the image of the identity under
the composite of the two inclusions. -/
def proj : (P.Hom X Y).V := ((D.incl.comp D.socle).app Y).f (P.id Y)

theorem proj_closed : (P.Hom X Y).d D.proj = 0 :=
  ((D.incl.comp D.socle).app Y).map_closed (P.id_closed Y)

theorem proj_deg : D.proj ∈ (P.Hom X Y).deg 0 0 :=
  ((D.incl.comp D.socle).app Y).map_mem_deg (P.id_deg Y)

/-- The map of modules given by `proj` is the composite of the two inclusions (the Yoneda
lemma). -/
theorem ofElement_proj (c : P.Obj) (f : (P.Hom Y c).V) :
    (((P.yoneda X).ofElement Y D.proj D.proj_closed D.proj_deg).app c).f f =
      ((D.incl.comp D.socle).app c).f f := by
  have h := (D.incl.comp D.socle).natural Y c f (P.id Y)
  change ((D.incl.comp D.socle).app c).f (P.compL Y Y c f (P.id Y)) = _ at h
  rw [P.compL_id] at h
  exact h.symm

/-- **"This is injective on bottom perverse cohomology"** (X 7059–7060): the map
`(L(r) ⊠ P)⟨b⟩ → W` is injective on the classes of `δ = 0` of maps from each simple, when the
stack `W` has maps from the simples in `δ ≥ 0`. The second inclusion is injective by
`SimpleFiltration.layer_injective` (X 6997–7001), from Proposition X:7.2(2). -/
theorem proj_injective (S : P.SimpleLabels L) (hX : ∀ μ, (P.Hom X (L μ)).CohGE 0) (μ : ι)
    (ξ : (P.Hom Y (L μ)).H) (hξ : ξ ∈ (P.Hom Y (L μ)).Hδ 0)
    (h0 : (((P.yoneda X).ofElement Y D.proj D.proj_closed D.proj_deg).app (L μ)).mapH ξ = 0) :
    ξ = 0 := by
  obtain ⟨eB, FB⟩ := D.layer_filtration
  obtain ⟨eC, FC⟩ := D.upper_filtration
  have h1 : (D.incl.app (L μ)).mapH ((D.socle.app (L μ)).mapH ξ) = 0 := by
    rw [← h0]
    obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
    rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
    exact GComplex.cls_congr _ _ _ (D.ofElement_proj (L μ) x).symm
  exact D.socle_injective μ ξ hξ (SimpleFiltration.layer_injective S D.incl (fun b => b = q) FB
    D.layer_shift FC (fun t ht => (D.upper_shift t ht).ne') hX μ
    ((D.socle.app (L μ)).mapH_mem_Hδ hξ) h1)

end BottomLayer

end DGCat

end ExoticS4
