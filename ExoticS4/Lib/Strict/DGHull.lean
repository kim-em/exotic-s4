/-
Perfect hulls over a dg source (node K.3m.hull of `PLAN.md`, towards node K.3m of
`blueprint/blueprint-F.md`; paper F, l.1328-1340).
-/
module

public import ExoticS4.Lib.Strict.DGCone

/-!
# Morita invariance of the transformation tower for perfect hulls

The three step results over a dg source each add one object `x` to a family of generators `ι`
(the family `Cone.obj x ι` on `Option I`) and show that restriction back to `ι` is bijective on
`Tower.Cohomology n` in every degree:

* `DGCoeff.restrictMap_cohomology_bijective` (K.3d.split): `x` is a retract of a finite sum of
  generators through closed even arrows of degree `0`;
* `DGCoeff.cone_cohomology_bijective` (K.3m.nil): `x` is the cone of a closed odd arrow of degree
  `1` between two generators;
* `DGCoeff.restrictMap_cohomology_bijective_oddRetract` (K.3m.shift): `x` is a retract of a
  generator through closed odd arrows of degrees `d`, `-d` (`d` odd), e.g. `x ≅ g[±1]`.

This file assembles them. `DGLinCat.InHull u ι` is the closure of the generators inside `C`
under these three operations (the perfect hull of `ι` in `C`, with cones in the shift-free
convention of `Lib/Strict/DGCone.lean`: the usual cone of a closed degree-`0` arrow `a → b` is
the cone of the composite `a[1] ≅ a → b`, and `a[1]` is an odd retract of `a`).

Restriction along composites of full inclusions is the composite of restrictions
(`DGCoeff.restrictMap_comp_cohomology`), so bijectivity on cohomology (`DGCoeff.ResBij`) is
transitive, satisfies two out of three and is invariant under surjective reindexing. Induction
on the hull then shows that adding one hull object to any family containing `ι` does not change
cohomology (`DGCoeff.addInv_of_inHull`), and by induction on finite index types the same holds
for finitely many hull objects at once.

## Main results

* `DGLinCat.InHull`: the perfect hull of a family of objects;
* `DGCoeff.restrictMap_comp_cohomology`: restricting in two steps is restricting along the
  composite;
* `DGCoeff.restrictMap_cohomology_bijective_hull_sum`: restriction from `ι` plus finitely many
  hull objects to `ι` is bijective on cohomology in every degree;
* `DGCoeff.restrictMap_cohomology_bijective_hull`: if every object of `C` is a retract (closed,
  even, degree `0`) of a finite sum of generators and finitely many hull objects, restriction
  from `C` to `ι` is bijective on cohomology in every degree;
* `DGCoeff.restrictMap_cohomology_bijective_of_finite`: in particular when `C` has finitely many
  objects, all in the hull of `ι`.

The cone step and the odd-retract step enter as hypotheses `DGCoeff.ConeStep` and
`DGCoeff.OddRetractStep` (statements of the step results for every family of generators). They
are discharged in `Lib/Strict/DGHullCone.lean` (`DGCoeff.coneStep`, from
`DGCoeff.cone_cohomology_bijective`) and `Lib/Strict/DGHullShift.lean`
(`DGCoeff.oddRetractStep`, from `DGCoeff.restrictMap_cohomology_bijective_oddRetract`). Both are
discharged together in `DGCoeff.restrictMap_cohomology_bijective_perfectHull`
(`Lib/Strict/DGHullShift.lean`).

Finiteness is needed: the step results add one object at a time (the split step adds any
number of retracts at once, but cones and odd retracts do not), so only finitely many cones and
shifts can be added.
-/

@[expose] public section

namespace ExoticS4.Strict

open Fam

variable {k : Type} [CommRing k] {I J K L : Type}

namespace DGLinCat

variable {C : DGLinCat k} {u : C.toLinCat.Units}

/-- A single splitting whose arrows are closed, even and of degree `0`. -/
structure SplitClosedAt {ι : I → C.Obj} {a : C.Obj} (S : Split u ι a) : Prop where
  i_dH : ∀ j, C.dH _ _ (S.i j) = 0
  i_odd : ∀ j, C.odd _ _ (S.i j) = 0
  i_deg : ∀ j, S.i j ∈ C.degH _ _ 0
  p_dH : ∀ j, C.dH _ _ (S.p j) = 0
  p_odd : ∀ j, C.odd _ _ (S.p j) = 0
  p_deg : ∀ j, S.p j ∈ C.degH _ _ 0

theorem SplitClosedAt.splitClosed {ι : I → C.Obj} {S : ∀ a, Split u ι a}
    (h : ∀ a, SplitClosedAt (S a)) : SplitClosed S :=
  ⟨fun a => (h a).i_dH, fun a => (h a).i_odd, fun a => (h a).i_deg, fun a => (h a).p_dH,
    fun a => (h a).p_odd, fun a => (h a).p_deg⟩

/-- Identities are closed. -/
private theorem dH_one_hull (u : C.toLinCat.Units) (a : C.Obj) : C.dH a a (u.one a) = 0 := by
  have h := C.dH_comp' (u.one a) (u.one a)
  simp only [u.one_comp, u.comp_one, sgn_of_odd_eq (odd_one u a)] at h
  exact left_eq_add.mp h

theorem splitClosedAt_refl (ι : I → C.Obj) (i : I) (hone : u.one (ι i) ∈ C.degH _ _ 0) :
    SplitClosedAt (Split.refl u ι i) :=
  ⟨fun _ => dH_one_hull u _, fun _ => odd_one u _, fun _ => hone, fun _ => dH_one_hull u _,
    fun _ => odd_one u _, fun _ => hone⟩

/-- The trivial splitting of an object equal to a generator. -/
def eqSplit (ι : I → C.Obj) {a : C.Obj} (i : I) (h : ι i = a) : Split u ι a :=
  h ▸ Split.refl u ι i

theorem splitClosedAt_eqSplit (ι : I → C.Obj) {a : C.Obj} (i : I) (h : ι i = a)
    (hone : ∀ a, u.one a ∈ C.degH a a 0) : SplitClosedAt (eqSplit (u := u) ι i h) := by
  subst h
  exact splitClosedAt_refl ι i (hone _)

/-- The splittings of the generators `ι` and one more object `x` over `ι`, given a splitting of
`x`; the generators split trivially. -/
def optionSplit (ι : I → C.Obj) {x : C.Obj} (S : Split u ι x) :
    ∀ o, Split u (Cone.obj x ι ∘ some) (Cone.obj x ι o)
  | none => S
  | some i => Split.refl u ι i

theorem optionSplit_closed (ι : I → C.Obj) {x : C.Obj} {S : Split u ι x}
    (hS : SplitClosedAt S) (hone : ∀ a, u.one a ∈ C.degH a a 0) :
    ∀ o, SplitClosedAt (optionSplit ι S o)
  | none => hS
  | some i => splitClosedAt_refl ι i (hone _)

/-- A splitting of `x` over `g`, read over the family `κ` followed by the summands of `x`. -/
def sumSplit (κ : K → C.Obj) {g : J → C.Obj} {x : C.Obj} (S : Split u g x) :
    Split u (Sum.elim κ fun j => g (S.g j)) x where
  J := S.J
  g := Sum.inr
  i := S.i
  p := S.p
  sum := S.sum

theorem sumSplit_closed (κ : K → C.Obj) {g : J → C.Obj} {x : C.Obj} {S : Split u g x}
    (hS : SplitClosedAt S) : SplitClosedAt (sumSplit κ S) :=
  ⟨hS.i_dH, hS.i_odd, hS.i_deg, hS.p_dH, hS.p_odd, hS.p_deg⟩

variable (u) in
/-- **The perfect hull** of a family of objects `ι` inside `C`: the smallest class of objects
containing the generators and closed under retracts of finite sums through closed even arrows of
degree `0`, cones of closed odd arrows of degree `1` (`DGLinCat.Cone`, shift-free convention)
and retracts through closed odd arrows of degrees `d`, `-d` with `d` odd (shifts). -/
inductive InHull (ι : I → C.Obj) : C.Obj → Prop
  /-- The generators are in the hull. -/
  | gen (i : I) : InHull ι (ι i)
  /-- Retracts of finite sums of hull objects through closed even arrows of degree `0`. -/
  | split {J : Type} {g : J → C.Obj} {x : C.Obj} (S : Split u g x) (hS : SplitClosedAt S)
      (hg : ∀ j, InHull ι (g j)) : InHull ι x
  /-- Cones of closed odd arrows of degree `1` between hull objects. -/
  | cone {x y c : C.Obj} (H : C.Cone u x y c) (hx : InHull ι x) (hy : InHull ι y) :
      InHull ι c
  /-- Retracts of a hull object through closed odd arrows of degrees `d`, `-d`, `d` odd. -/
  | oddRetract {x z : C.Obj} {d : ℤ} (hd : Odd d) (α : C.Hom x z) (β : C.Hom z x)
      (hβα : C.comp _ _ _ β α = u.one x) (hα : C.dH _ _ α = 0) (hβ : C.dH _ _ β = 0)
      (hαo : C.odd _ _ α = α) (hβo : C.odd _ _ β = β) (hαd : α ∈ C.degH _ _ d)
      (hβd : β ∈ C.degH _ _ (-d)) (hz : InHull ι z) : InHull ι x

end DGLinCat

namespace DGCoeff

open DGLinCat

variable {C : DGLinCat k} (M : DGCoeff C) {u : C.toLinCat.Units}

/-! ### Restriction in two steps -/

/-- Restricting in two steps is restricting along the composite, on totalizations. -/
theorem restrictMap_comp_tot (ι : I → C.Obj) (κ : K → I) (φ : M.tower.Tot) :
    ((M.restrict ι).restrictMap κ).tot ((M.restrictMap ι).tot φ) =
      (M.restrictMap (ι ∘ κ)).tot φ := by
  funext s m
  exact Fam.resIter_comp (M.B (ι (κ m))) ι κ s m (φ s (ι (κ m)))

/-- Restricting in two steps is restricting along the composite, on cohomology. -/
theorem restrictMap_comp_cohomology (ι : I → C.Obj) (κ : K → I) (n : ℤ) :
    ⇑(((M.restrict ι).restrictMap κ).cohomology n) ∘ ⇑((M.restrictMap ι).cohomology n) =
      ⇑((M.restrictMap (ι ∘ κ)).cohomology n) := by
  funext c
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact congrArg Submodule.Quotient.mk (Subtype.ext (M.restrictMap_comp_tot ι κ φ))

/-! ### Bijectivity of restriction between families -/

/-- Restriction from the full subcategory on `κ` to the one on `κ ∘ e` is bijective on
cohomology of the tower in every degree. -/
def ResBij (κ : K → C.Obj) (e : I → K) : Prop :=
  ∀ n : ℤ, Function.Bijective (((M.restrict κ).restrictMap e).cohomology n)

variable {M}

theorem ResBij.congr {κ κ' : K → C.Obj} {e : I → K} (h : M.ResBij κ e)
    (hκ : ∀ k, κ k = κ' k) : M.ResBij κ' e := by
  obtain rfl : κ = κ' := funext hκ
  exact h

/-- **Transitivity.** -/
theorem ResBij.trans {κ : K → C.Obj} {e : J → K} {e' : I → J} {e'' : I → K}
    (h1 : M.ResBij κ e) (h2 : M.ResBij (κ ∘ e) e') (he : ∀ i, e (e' i) = e'' i) :
    M.ResBij κ e'' := by
  obtain rfl : e ∘ e' = e'' := funext he
  intro n
  have h2' : Function.Bijective
      ((((M.restrict κ).restrict e).restrictMap e').cohomology n) := h2 n
  rw [← (M.restrict κ).restrictMap_comp_cohomology e e' n]
  exact h2'.comp (h1 n)

/-- **Two out of three.** -/
theorem ResBij.cancel {κ : K → C.Obj} {e : J → K} {e' : I → J} {e'' : I → K}
    {μ : J → C.Obj} (h1 : M.ResBij κ e) (h2 : M.ResBij κ e'') (he : ∀ i, e (e' i) = e'' i)
    (hμ : ∀ j, κ (e j) = μ j) : M.ResBij μ e' := by
  obtain rfl : e ∘ e' = e'' := funext he
  obtain rfl : κ ∘ e = μ := funext hμ
  intro n
  have h2' := h2 n
  rw [← (M.restrict κ).restrictMap_comp_cohomology e e' n] at h2'
  exact (Function.Bijective.of_comp_iff _ (h1 n)).mp h2'

/-- **Split generators** (K.3d.split), between families. -/
theorem resBij_of_split (hu : M.Unital u) (κ : K → C.Obj) (e : I → K)
    (S : ∀ k, Split u (κ ∘ e) (κ k)) (hS : ∀ k, SplitClosedAt (S k)) : M.ResBij κ e :=
  fun n => (M.restrict κ).restrictMap_cohomology_bijective (fun k => (S k).toFull)
    hu.restrict (SplitClosedAt.splitClosed (C := C.full κ) fun k =>
      ⟨(hS k).i_dH, (hS k).i_odd, (hS k).i_deg, (hS k).p_dH, (hS k).p_odd, (hS k).p_deg⟩) n

/-- **Reindexing.** Restriction along a surjective reindexing is bijective on cohomology. -/
theorem resBij_of_surjective (hu : M.Unital u) (hone : ∀ a, u.one a ∈ C.degH a a 0)
    (κ : K → C.Obj) {e : I → K} (he : Function.Surjective e) : M.ResBij κ e :=
  resBij_of_split hu κ e
    (fun k => eqSplit (κ ∘ e) (he k).choose (congrArg κ (he k).choose_spec))
    fun _ => splitClosedAt_eqSplit _ _ _ hone

theorem resBij_option_of_split (hu : M.Unital u) (hone : ∀ a, u.one a ∈ C.degH a a 0)
    (ι : I → C.Obj) {x : C.Obj} (S : Split u ι x) (hS : SplitClosedAt S) :
    M.ResBij (Cone.obj x ι) some :=
  resBij_of_split hu (Cone.obj x ι) some (optionSplit ι S) (optionSplit_closed ι hS hone)

/-! ### The step results as hypotheses -/

variable (M u) in
/-- **The cone step** (K.3m.nil, `DGCoeff.cone_cohomology_bijective`): for every family of
generators `ι`, adding the cone of a closed odd arrow of degree `1` between two generators does
not change cohomology. -/
def ConeStep : Prop :=
  ∀ (I : Type) (ι : I → C.Obj) (i₁ i₂ : I) (c : C.Obj), C.Cone u (ι i₁) (ι i₂) c →
    M.ResBij (Cone.obj c ι) some

variable (M u) in
/-- **The odd-retract step** (K.3m.shift,
`DGCoeff.restrictMap_cohomology_bijective_oddRetract`): for every family of generators `ι`,
adding a retract of a generator through closed odd arrows of degrees `d`, `-d` (`d` odd) does
not change cohomology. -/
def OddRetractStep : Prop :=
  ∀ (I : Type) (ι : I → C.Obj) (x : C.Obj) (i0 : I) (d : ℤ), Odd d →
    ∀ (α : C.Hom x (ι i0)) (β : C.Hom (ι i0) x), C.comp _ _ _ β α = u.one x →
      C.dH _ _ α = 0 → C.dH _ _ β = 0 → C.odd _ _ α = α → C.odd _ _ β = β →
        α ∈ C.degH _ _ d → β ∈ C.degH _ _ (-d) → M.ResBij (Cone.obj x ι) some

/-! ### Adding hull objects -/

variable (M) in
/-- Adding `x` to any family of objects containing the generators `ι` does not change
cohomology of the tower, in any degree. -/
def AddInv (ι : I → C.Obj) (x : C.Obj) : Prop :=
  ∀ (K : Type) (κ : K → C.Obj), (∀ i, ∃ k, κ k = ι i) → M.ResBij (Cone.obj x κ) some

/-- **Finitely many objects at once.** If adding each `g j` does not change cohomology, neither
does adding all of them, for finitely many `j`. -/
theorem resBij_sum (hu : M.Unital u) (hone : ∀ a, u.one a ∈ C.degH a a 0) {ι : I → C.Obj}
    [Finite J] (g : J → C.Obj) (hg : ∀ j, M.AddInv ι (g j)) (κ : K → C.Obj)
    (hκ : ∀ i, ∃ k, κ k = ι i) : M.ResBij (Sum.elim κ g) Sum.inl := by
  have := Fintype.ofFinite J
  revert g
  refine Fintype.induction_empty_option (P := fun J _ => ∀ g : J → C.Obj,
    (∀ j, M.AddInv ι (g j)) → M.ResBij (Sum.elim κ g) Sum.inl) ?_ ?_ ?_ J
  · intro α β _ σ hα g hg
    have h1 := hα (g ∘ σ) fun a => hg (σ a)
    have h2 : M.ResBij (Sum.elim κ g) (Sum.map id σ) := by
      refine resBij_of_surjective hu hone _ fun l => ?_
      rcases l with k | b
      · exact ⟨.inl k, rfl⟩
      · exact ⟨.inr (σ.symm b), by simp⟩
    exact h2.trans (h1.congr fun l => by rcases l with k | a <;> rfl) fun _ => rfl
  · intro g _
    refine resBij_of_surjective hu hone _ fun l => ?_
    rcases l with k | p
    · exact ⟨k, rfl⟩
    · exact p.elim
  · intro α _ ih g hg
    have h1 : M.ResBij (Sum.elim κ (g ∘ some)) Sum.inl := ih (g ∘ some) fun a => hg (some a)
    have h2 : M.ResBij (Cone.obj (g none) (Sum.elim κ (g ∘ some))) some :=
      hg none _ _ fun i => (hκ i).elim fun k hk => ⟨.inl k, hk⟩
    have h3 : M.ResBij (Cone.obj (g none) (Sum.elim κ (g ∘ some)))
        (fun k => some (Sum.inl k)) := h2.trans h1 fun _ => rfl
    have h4 : M.ResBij (Cone.obj (g none) (Sum.elim κ (g ∘ some)))
        (Sum.elim (fun k => some (Sum.inl k)) (Option.map Sum.inr)) := by
      refine resBij_of_surjective hu hone _ fun o => ?_
      rcases o with _ | k | a
      · exact ⟨.inr none, rfl⟩
      · exact ⟨.inl k, rfl⟩
      · exact ⟨.inr (some a), rfl⟩
    exact h4.cancel h3 (fun _ => rfl) fun l => by rcases l with k | _ | a <;> rfl

/-- The reindexing `Option (K ⊕ J) → Option K ⊕ J`. -/
def assocL : Option (K ⊕ J) → Option K ⊕ J
  | none => .inl none
  | some (.inl k) => .inl (some k)
  | some (.inr j) => .inr j

theorem assocL_surjective : Function.Surjective (assocL (K := K) (J := J))
  | .inl none => ⟨none, rfl⟩
  | .inl (some k) => ⟨some (.inl k), rfl⟩
  | .inr j => ⟨some (.inr j), rfl⟩

/-- **Adding one object, given finitely many auxiliary ones.** If adding each `g j` does not
change cohomology, and adding `x` to `κ` together with all `g j` does not either, for every
family `κ`, then adding `x` alone does not change cohomology. -/
theorem addInv_of_sum (hu : M.Unital u) (hone : ∀ a, u.one a ∈ C.degH a a 0) {ι : I → C.Obj}
    [Finite J] (g : J → C.Obj) (hg : ∀ j, M.AddInv ι (g j)) {x : C.Obj}
    (h : ∀ (K : Type) (κ : K → C.Obj), M.ResBij (Cone.obj x (Sum.elim κ g)) some) :
    M.AddInv ι x := by
  intro K κ hκ
  have ha : M.ResBij (Sum.elim (Cone.obj x κ) g) Sum.inl :=
    resBij_sum hu hone g hg (Cone.obj x κ) fun i => (hκ i).elim fun k hk => ⟨some k, hk⟩
  have hρ : M.ResBij (Sum.elim (Cone.obj x κ) g) assocL :=
    resBij_of_surjective hu hone _ assocL_surjective
  have hb1 : M.ResBij (Sum.elim (Cone.obj x κ) g) (fun l => assocL (some l)) :=
    hρ.trans ((h K κ).congr fun o => by rcases o with _ | k | j <;> rfl) fun _ => rfl
  have hb : M.ResBij (Sum.elim (Cone.obj x κ) g) (fun k => Sum.inl (some k)) :=
    hb1.trans ((resBij_sum hu hone g hg κ hκ).congr fun l => by rcases l with k | j <;> rfl)
      fun _ => rfl
  exact ha.cancel hb (fun _ => rfl) fun _ => rfl

/-- **Adding a hull object does not change cohomology**, in any degree. -/
theorem addInv_of_inHull (hu : M.Unital u) (hone : ∀ a, u.one a ∈ C.degH a a 0)
    (hcone : M.ConeStep u) (hodd : M.OddRetractStep u) {ι : I → C.Obj} {x : C.Obj}
    (hx : InHull u ι x) : M.AddInv ι x := by
  induction hx with
  | gen i =>
    intro K κ hκ
    obtain ⟨k, hk⟩ := hκ i
    exact resBij_option_of_split hu hone κ (eqSplit κ k hk) (splitClosedAt_eqSplit κ k hk hone)
  | @split J g x S hS hg ih =>
    refine addInv_of_sum hu hone (fun j => g (S.g j)) (fun j => ih (S.g j)) fun K κ => ?_
    exact resBij_option_of_split hu hone _ (sumSplit κ S) (sumSplit_closed κ hS)
  | @cone x y c H hx hy ihx ihy =>
    refine addInv_of_sum hu hone (fun b : Bool => bif b then x else y)
      (fun b => by cases b; exacts [ihy, ihx]) fun K κ => ?_
    exact hcone _ (Sum.elim κ fun b => bif b then x else y) (.inr true) (.inr false) c H
  | @oddRetract x z d hd α β hβα hα hβ hαo hβo hαd hβd hz ihz =>
    refine addInv_of_sum hu hone (fun _ : Unit => z) (fun _ => ihz) fun K κ => ?_
    exact hodd _ (Sum.elim κ fun _ => z) x (.inr ()) d hd α β hβα hα hβ hαo hβo hαd hβd

/-! ### Morita invariance for perfect hulls -/

/-- **Morita invariance for finitely many hull objects**, in every degree: on the full
subcategory on the generators `ι` and finitely many objects `ξ j` of the perfect hull of `ι`,
restriction to `ι` is bijective on cohomology of the transformation tower. Assumes a unital
bimodule, identities of degree `0` and the two step results. -/
theorem restrictMap_cohomology_bijective_hull_sum (hu : M.Unital u)
    (hone : ∀ a, u.one a ∈ C.degH a a 0) (hcone : M.ConeStep u) (hodd : M.OddRetractStep u)
    {ι : I → C.Obj} [Finite J] (ξ : J → C.Obj)
    (hξ : ∀ j, InHull u ι (ξ j)) (n : ℤ) :
    Function.Bijective (((M.restrict (Sum.elim ι ξ)).restrictMap Sum.inl).cohomology n) :=
  resBij_sum hu hone ξ (fun j => addInv_of_inHull hu hone hcone hodd (hξ j)) ι (fun i => ⟨i, rfl⟩) n

/-- **Morita invariance for perfect hulls**, in every degree: if every object of `C` is a
retract, through closed even arrows of degree `0`, of a finite sum of generators `ι i` and of
finitely many objects `ξ j` of the perfect hull of `ι`, then restriction to the full
subcategory on `ι` is bijective on cohomology of the transformation tower. Assumes a unital
bimodule, identities of degree `0` and the two step results. -/
theorem restrictMap_cohomology_bijective_hull (hu : M.Unital u)
    (hone : ∀ a, u.one a ∈ C.degH a a 0) (hcone : M.ConeStep u) (hodd : M.OddRetractStep u)
    {ι : I → C.Obj} [Finite J] (ξ : J → C.Obj)
    (hξ : ∀ j, InHull u ι (ξ j)) (S : ∀ a, Split u (Sum.elim ι ξ) a) (hS : SplitClosed S)
    (n : ℤ) : Function.Bijective ((M.restrictMap ι).cohomology n) := by
  have h := (restrictMap_cohomology_bijective_hull_sum hu hone hcone hodd ξ hξ n).comp
    (M.restrictMap_cohomology_bijective S hu hS n)
  rw [M.restrictMap_comp_cohomology] at h
  exact h

/-- **Morita invariance for perfect hulls with finitely many objects**: if `C` has finitely
many objects, all in the perfect hull of `ι`, restriction to `ι` is bijective on cohomology of
the transformation tower in every degree. -/
theorem restrictMap_cohomology_bijective_of_finite [Finite C.Obj] (hu : M.Unital u)
    (hone : ∀ a, u.one a ∈ C.degH a a 0) (hcone : M.ConeStep u) (hodd : M.OddRetractStep u)
    {ι : I → C.Obj} (h : ∀ a, InHull u ι a) (n : ℤ) :
    Function.Bijective ((M.restrictMap ι).cohomology n) :=
  restrictMap_cohomology_bijective_hull hu hone hcone hodd (fun a => a) h
    (fun a => Split.refl u _ (Sum.inr a))
    (SplitClosedAt.splitClosed fun a => splitClosedAt_refl _ (Sum.inr a) (hone a)) n

end DGCoeff

end ExoticS4.Strict
