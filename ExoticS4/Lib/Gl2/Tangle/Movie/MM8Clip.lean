/- Algebraic MM8 clip and phase agreement (Bar-Natan Fig. 12; ETW Lemma 4.14). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM8
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM8CubeRecut
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM7Entries
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM4
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM9
public import ExoticS4.Lib.Gl2.Tangle.Movie.SignedEvaluator
public import ExoticS4.Lib.Gl2.Tangle.Movie.IntegralHom
public import ExoticS4.Lib.Movie.R3MixedGroupedEvaluation

/-!
# The algebraic MM8 movie-move clip

In the reversed-regular grouped chart of `MM8.lean` (`reversed_regular_axis`),
the triple crossing has mixed signs `(+, -, -)` (`leftSigned true false false`
and `rightSigned true false false`), paired with a parallel R2 bigon on one side
and an antiparallel R2 bigon on the other.

Using the five finite recut chain isomorphisms (`e0`, `e1Iso`, `e2`, `e3Iso`, `e4`)
from `MM8Recut.lean` and `MM8CubeRecut.lean`, we assemble:
* `directFromStrand`: the direct R1 curl insertion beside the transverse strand.
* `tripleFromStrand`: the R2 + R1 + mixed R3 + R2 route sliding the curl across
  the transverse strand.
* `physicalDirectEquiv` / `physicalTripleEquiv`: the `s < 0` vs `s > 0` physical
  movie readings from the parallel-bigon complex to the negative-curl complex.
* `mm8Loop`: the closed 5-step pentagon loop on the common two-arc base complex.

Evaluating `mm8Loop` on the opposite-pigment state yields exact scalar `+1`, and
the matching Hom bound (`MatchingModel.degree_zero_matching_span`) upgrades this
to `mm8Loop = 𝟙 baseComplex`, exact chain-map equality `tripleFromStrand.hom =
directFromStrand.hom`, exact coefficient agreement on all boundary colourings,
physical chain homotopy `Cx.Homotopic physicalDirectEquiv.hom physicalTripleEquiv.hom`,
and `SignedEvaluatorComparison` in both charts.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.MovieMove.MM8

open CategoryTheory MovieTool MM8Recut ReidemeisterDiagram ReidemeisterThree R3Input
open scoped Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! ### Placed equivalences and assembled MM8 clips -/

/-- Apply a quantum shift functor to a chain homotopy equivalence. -/
def shiftHEquiv (n : ℤ) {C : Type} {K L : Cx (FoamCat P k C)} (e : Cx.HEquiv K L) :
    Cx.HEquiv ((FoamCat.shiftCx n).obj K) ((FoamCat.shiftCx n).obj L) where
  hom := (FoamCat.shiftCx n).map e.hom
  inv := (FoamCat.shiftCx n).map e.inv
  hom_inv := by
    have h := e.hom_inv.map (FoamCat.shiftFunctor P k C n)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h
    exact h
  inv_hom := by
    have h := e.inv_hom.map (FoamCat.shiftFunctor P k C n)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h
    exact h

/-- Common shifted two-arc base complex `S` at the top of the MM8 pentagon. -/
abbrev baseComplex : Cx (FoamCat P k Bool) :=
  (FoamCat.shiftCx (-1)).obj
    ((parallelContext (P := P) (k := k)).plug r2Strands).complex

/-- Direct negative R1 curl insertion beside the transverse strand. -/
def directR1Equiv :
    Cx.HEquiv
      ((directContext (P := P) (k := k)).plug negativeStrand).complex
      ((directContext (P := P) (k := k)).plug negativeCurl).complex :=
  ((directContext (P := P) (k := k)).mapHEquiv (X := negativeCurl) (Y := negativeStrand)
    (FoamCat.reidemeisterOneNeg (P := P) (k := k))).symm

/-- Parallel R2 bigon insertion (shifted by `-1`) from the common two-arc base. -/
def parallelR2Equiv :
    Cx.HEquiv
      (baseComplex (P := P) (k := k))
      ((FoamCat.shiftCx (-1)).obj
        ((parallelContext (P := P) (k := k)).plug parallelBigon).complex) :=
  shiftHEquiv (-1) ((parallelContext (P := P) (k := k)).mapHEquiv (X := parallelBigon)
    (Y := r2Strands) (FoamCat.RII.Parallel.equiv (P := P) (k := k))).symm

/-- Negative R1 curl insertion inside the middle layer between `2-` and `2+`. -/
def middleR1Equiv :
    Cx.HEquiv
      ((middleR1Context (P := P) (k := k)).plug negativeStrand).complex
      ((middleR1Context (P := P) (k := k)).plug negativeCurl).complex :=
  ((middleR1Context (P := P) (k := k)).mapHEquiv (X := negativeCurl) (Y := negativeStrand)
    (FoamCat.reidemeisterOneNeg (P := P) (k := k))).symm

/-- Mixed R3 slide in the reversed-regular chart `(+, -, -)` with cut `0` closed. -/
def mixedR3Equiv :
    Cx.HEquiv
      ((closeZeroContext (P := P) (k := k)).plug (rightSigned true false false)).complex
      ((closeZeroContext (P := P) (k := k)).plug (leftSigned true false false)).complex :=
  ((closeZeroContext (P := P) (k := k)).mapHEquiv (X := leftSigned true false (!true))
    (Y := rightSigned true false (!true)) (mixedPrimitive (P := P) (k := k) true false)).symm

/-- Antiparallel R2 bigon removal beside the remaining `2-` spectator crossing. -/
def antiR2Equiv :
    Cx.HEquiv
      ((antiR2Context (P := P) (k := k)).plug antiparallelBigon).complex
      ((antiR2Context (P := P) (k := k)).plug r2Strands).complex :=
  (antiR2Context (P := P) (k := k)).mapHEquiv (X := antiparallelBigon) (Y := r2Strands)
    (FoamCat.antiparallelEquiv (P := P) (k := k))

/-- The placed mixed R3 through-block is an explicit product block in both directions. -/
theorem mixedR3_oriented_block :
    R3Placement.ProductBlock
      (((closeZeroContext (P := P) (k := k)).map
        (X := leftSigned true false (!true)) (Y := rightSigned true false (!true))
        (mixedPrimitive (P := P) (k := k) true false).hom).f
          (R3Placement.vertex (X := leftSigned true false (!true)) closeZeroContext
            (leftOriented true false (!true)) ())
          (R3Placement.vertex (X := rightSigned true false (!true)) closeZeroContext
            (rightOriented true false (!true)) ())) ∧
    R3Placement.ProductBlock
      ((mixedR3Equiv (P := P) (k := k)).hom.f
        (R3Placement.vertex (X := rightSigned true false (!true)) closeZeroContext
          (rightOriented true false (!true)) ())
        (R3Placement.vertex (X := leftSigned true false (!true)) closeZeroContext
          (leftOriented true false (!true)) ())) :=
  ExoticS4.Movie.R3Placement.mixed_contextual_blocks (P := P) (k := k) true false
    closeZeroContext ()

/-- Physical `s < 0` side: parallel R2 removal followed by direct R1 curl insertion. -/
def physicalDirectEquiv :
    Cx.HEquiv
      ((FoamCat.shiftCx (-1)).obj
        ((parallelContext (P := P) (k := k)).plug parallelBigon).complex)
      ((directContext (P := P) (k := k)).plug negativeCurl).complex :=
  parallelR2Equiv.symm.trans ((Cx.HEquiv.ofIso e0.iso).trans directR1Equiv)

/-- Physical `s > 0` side: middle R1 insertion, mixed R3 slide, and antiparallel R2 removal. -/
def physicalTripleEquiv :
    Cx.HEquiv
      ((FoamCat.shiftCx (-1)).obj
        ((parallelContext (P := P) (k := k)).plug parallelBigon).complex)
      ((directContext (P := P) (k := k)).plug negativeCurl).complex :=
  (Cx.HEquiv.ofIso e1Iso).trans
    (middleR1Equiv.trans
      ((Cx.HEquiv.ofIso e2.iso).trans
        (mixedR3Equiv.trans
          ((Cx.HEquiv.ofIso e3Iso.symm).trans
            (antiR2Equiv.trans (Cx.HEquiv.ofIso e4.iso.symm))))))

/-- Direct one-step MM8 side from the two-strand base to the negative-curl diagram. -/
def directFromStrand :
    Cx.HEquiv
      ((directContext (P := P) (k := k)).plug negativeStrand).complex
      ((directContext (P := P) (k := k)).plug negativeCurl).complex :=
  directR1Equiv

/-- Multi-step MM8 side sliding the curl across the transverse strand via R2 + R1 + R3 + R2. -/
def tripleFromStrand :
    Cx.HEquiv
      ((directContext (P := P) (k := k)).plug negativeStrand).complex
      ((directContext (P := P) (k := k)).plug negativeCurl).complex :=
  (Cx.HEquiv.ofIso e0.iso.symm).trans (parallelR2Equiv.trans physicalTripleEquiv)

/-- The closed 5-step MM8 pentagon loop on the common two-arc base complex `S`. -/
def mm8Loop : baseComplex (P := P) (k := k) ⟶ baseComplex :=
  parallelR2Equiv.hom ≫ physicalTripleEquiv.hom ≫ directR1Equiv.inv ≫ e0.iso.inv

/-! ### Local matrix helpers for the opposite-pigment test -/

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem matrix_mul_row {I J H : Type} [Fintype J]
    (A : I → J → R) (M : J → H → R) (i : I) (j₀ : J) (h : H) (c : R)
    (ha : ∀ j, A i j = Web.chi (j = j₀) * c) :
    (A ⬝ M) i h = c * M j₀ h := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j₀]
  · simp [ha, Web.chi]
  · intro j _ hj
    simp [ha, Web.chi, hj]
  · simp

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem matrix_mul_zero_row {I J H : Type} [Fintype J]
    (A : I → J → R) (M : J → H → R) (i : I) (h : H) (ha : ∀ j, A i j = 0) :
    (A ⬝ M) i h = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun j _ => by simp [ha j]

private theorem val_eq_transport {C : Type} {X Y X' Y' : FoamCat P k C}
    (hX : X = X') (hY : Y = Y') (f : X ⟶ Y) (σ : X.E → Bool) (τ : Y.E → Bool)
    (σ' : X'.E → Bool) (τ' : Y'.E → Bool) (hσ : HEq σ σ') (hτ : HEq τ τ') :
    f.val σ τ = (eqToHom hX.symm ≫ f ≫ eqToHom hY).val σ' τ' := by
  cases hX; cases hY; cases hσ; cases hτ; simp

private theorem eqToIso_trans_cancel_inv {C : Type} {X Y X' Y' : FoamCat P k C}
    (hX : X = X') (hY : Y = Y') (e : X' ≅ Y') :
    eqToHom hY.symm ≫ ((eqToIso hX).trans (e.trans (eqToIso hY.symm))).inv ≫ eqToHom hX =
      e.inv := by
  cases hX; cases hY; simp

private theorem reindex_map_val {C D : Type} (emb : D ↪ C) {X Y : FoamCat P k C} (f : X ⟶ Y) :
    ((FoamCat.reindex emb).map f).val = ((FoamCat.reindex emb).obj X).web.proj ⬝ f.val := rfl

private theorem reglue_map_val {C : Type} (p : Equiv.Perm C) {X Y : FoamCat P k C} (f : X ⟶ Y) :
    ((FoamCat.reglue p).map f).val = f.val := rfl

private theorem tensor_map_val {C D : Type} {X X' : FoamCat P k C} {Y Y' : FoamCat P k D}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (FoamCat.tensor.map f g).val = Web.tmul f.val g.val := rfl

private theorem reindex_obj_adm {C D : Type} {A : FoamCat P k C} (emb : D ↪ C) {σ : A.E → Bool}
    (h : ((FoamCat.reindex emb).obj A).web.Adm σ) : A.web.Adm σ :=
  fun x hx => h x fun ⟨d, hd⟩ => hx ⟨emb d, hd⟩

private theorem reglue_obj_adm {C : Type} {A : FoamCat P k C} (p : Equiv.Perm C) {σ : A.E → Bool}
    (h : ((FoamCat.reglue p).obj A).web.Adm σ) : A.web.Adm σ :=
  (Web.reglue_adm p).mp h

private theorem tensor_obj_adm {C D : Type} {A : FoamCat P k C} {B : FoamCat P k D}
    {σ : A.E ⊕ B.E → Bool} (h : (FoamCat.tensor.obj A B).web.Adm σ) :
    A.web.Adm (σ ∘ Sum.inl) ∧ B.web.Adm (σ ∘ Sum.inr) :=
  Web.tensor_adm.mp h

private theorem mat_id_ne {C : Type} {X : Mat_ (FoamCat P k C)} {i j : X.ι} (h : i ≠ j) :
    (𝟙 X) i j = 0 :=
  Mat_.id_apply_of_ne X i j h

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem adm_of_obj_eq {C : Type} {X Y : FoamCat P k C} (h : X = Y)
    {σ : X.E → Bool} {σ' : Y.E → Bool} (hσ : HEq σ σ') (ha : Y.web.Adm σ') :
    X.web.Adm σ := by
  cases h; cases hσ; exact ha

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem bdOut_of_obj_eq {C : Type} {X Y : FoamCat P k C} (h : X = Y)
    {σ : X.E → Bool} {σ' : Y.E → Bool} (hσ : HEq σ σ') (c : C) :
    X.web.bdOut σ c = Y.web.bdOut σ' c := by
  cases h; cases hσ; rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem bdIn_of_obj_eq {C : Type} {X Y : FoamCat P k C} (h : X = Y)
    {σ : X.E → Bool} {σ' : Y.E → Bool} (hσ : HEq σ σ') (c : C) :
    X.web.bdIn σ c = Y.web.bdIn σ' c := by
  cases h; cases hσ; rfl

private theorem coordHom_sum {C : Type} {M N : Mat_ (FoamCat P k C)}
    (e : M.ι ≃ N.ι) (c : ∀ i, M.X i ≅ N.X (e i)) (u : M.ι) {Z : FoamCat P k C}
    (g : ∀ v, N.X v ⟶ Z) :
    (∑ v, MatIndex.coordinateHom e c u v ≫ g v) = (c u).hom ≫ g (e u) :=
  MatIndex.coordinateHom_comp e c (Q := ⟨Unit, fun _ => Z⟩) (fun v _ => g v) u ()

private theorem coordInv_sum {C : Type} {M N : Mat_ (FoamCat P k C)}
    (e : M.ι ≃ N.ι) (c : ∀ i, M.X i ≅ N.X (e i)) (u : N.ι) {Z : FoamCat P k C}
    (g : ∀ v, M.X v ⟶ Z) :
    (∑ v, MatIndex.coordinateInv e c u v ≫ g v) =
      eqToHom (congrArg N.X (e.apply_symm_apply u)).symm ≫ (c (e.symm u)).inv ≫ g (e.symm u) := by
  rw [Finset.sum_eq_single (e.symm u)]
  · simp only [MatIndex.coordinateInv, Equiv.apply_symm_apply, dite_true, Category.assoc]
  · intro v _ hv
    have hv' : ¬(e v = u) := fun h => hv (by rw [← h, Equiv.symm_apply_apply])
    simp only [MatIndex.coordinateInv, hv', dite_false, Limits.zero_comp]
  · simp

private theorem identify_then_cancel {C : Type} {X Y X' Y' : FoamCat P k C}
    (hX : X = X') (hY : Y = Y') (r : FoamCat.WebRecut X' Y') :
    eqToHom hX.symm ≫ ((FoamCat.WebRecut.identify hX).then
      (r.then (FoamCat.WebRecut.identify hY.symm))).iso.hom ≫ eqToHom hY = r.iso.hom := by
  cases hX; cases hY; simp [FoamCat.WebRecut.iso]

private theorem signIso_false {C : Type} {X Y : FoamCat P k C} (e : X ≅ Y) :
    signIso false e = e := by
  simp [signIso]

private theorem rrt_zero_left {C D : Type} (p : Equiv.Perm (C ⊕ C)) (emb : D ↪ C ⊕ C)
    {A A' B B' : FoamCat P k C} {f : A ⟶ A'} (g : B ⟶ B') (hf : f = 0) :
    (FoamCat.reindex emb).map ((FoamCat.reglue p).map (FoamCat.tensor.map f g)) = 0 := by
  rw [hf, Pairing.map_zero_left, Functor.map_zero, Functor.map_zero]

private theorem rrt_zero_right {C D : Type} (p : Equiv.Perm (C ⊕ C)) (emb : D ↪ C ⊕ C)
    {A A' B B' : FoamCat P k C} (f : A ⟶ A') {g : B ⟶ B'} (hg : g = 0) :
    (FoamCat.reindex emb).map ((FoamCat.reglue p).map (FoamCat.tensor.map f g)) = 0 := by
  rw [hg, Pairing.map_zero_right, Functor.map_zero, Functor.map_zero]

private theorem rt_zero_left {C₁ C₂ D : Type} (emb : D ↪ C₁ ⊕ C₂)
    {A A' : FoamCat P k C₁} {B B' : FoamCat P k C₂} {f : A ⟶ A'} (g : B ⟶ B') (hf : f = 0) :
    (FoamCat.reindex emb).map (FoamCat.tensor.map f g) = 0 := by
  rw [hf, Pairing.map_zero_left, Functor.map_zero]

private theorem cubeRecut_comp_f {C : Type} {K L M : Cx (FoamCat P k C)}
    (r : CubeRecut K L) (ψ : L ⟶ M) (u : K.X.ι) (h : M.X.ι) :
    (r.iso.hom ≫ ψ).f u h = (r.term u).iso.hom ≫ ψ.f (r.vertex u) h := by
  rw [Cx.comp_f, Mat_.comp_apply]
  exact r.matrix_comp ψ.f u h

omit [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem sum_fintype_eq {α β : Type} [AddCommMonoid β] (i1 i2 : Fintype α) (f : α → β) :
    @Finset.sum α β _ (@Finset.univ α i1) f = @Finset.sum α β _ (@Finset.univ α i2) f := by
  cases Subsingleton.elim i1 i2; rfl

omit [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem sum_unit_bool {α : Type} [AddCommMonoid α] (f : Unit × Bool → α) :
    ∑ x : Unit × Bool, f x = f ((), true) + f ((), false) := by
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool]

omit [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem sum_unit_unit {α : Type} [AddCommMonoid α] (f : Unit × Unit → α) :
    ∑ x : Unit × Unit, f x = f ((), ()) := by
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique]

private theorem mat_f_val_congr {C : Type} {K L : Cx (FoamCat P k C)} (φ : K ⟶ L)
    {i i' : K.X.ι} {j j' : L.X.ι} (hi : i = i') (hj : j = j')
    (σ : (K.X.X i).E → Bool) (τ : (L.X.X j).E → Bool)
    (σ' : (K.X.X i').E → Bool) (τ' : (L.X.X j').E → Bool)
    (hσ : HEq σ σ') (hτ : HEq τ τ') :
    (φ.f i j).val σ τ = (φ.f i' j').val σ' τ' := by
  cases hi; cases hj; cases hσ; cases hτ; rfl

omit [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem sum_triple_bool {α : Type} [AddCommMonoid α]
    (f : (Bool × Bool) × Bool → α) :
    ∑ w : (Bool × Bool) × Bool, f w =
      f ((false, false), false) + f ((false, false), true) +
      f ((false, true), false) + f ((false, true), true) +
      f ((true, false), false) + f ((true, false), true) +
      f ((true, true), false) + f ((true, true), true) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  abel

private theorem cubeRecut_inv_sum {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) (u : K.X.ι) {Z : FoamCat P k C}
    (g : ∀ v, K.X.X v ⟶ Z) :
    (∑ v, r.iso.inv.f (r.vertex u) v ≫ g v) = (r.term u).iso.inv ≫ g u := by
  classical
  rw [Finset.sum_eq_single u]
  · exact congrArg (· ≫ g u) (r.inverse_vertex u)
  · intro v _ hv
    have hv' : ¬(r.vertex u = r.vertex v) := fun h => hv (r.vertex.injective h).symm
    change (if h : r.vertex u = r.vertex v then _ else 0) ≫ g v = 0
    rw [dite_eq_right fun h => (hv' h).elim, Limits.zero_comp]
  · simp

private theorem base_vertex_eq :
    (baseComplex (P := P) (k := k)).X.X () = e0SrcObj := rfl

/-- Opposite-pigment test state on the two-strand base: `false ↦ false`, `true ↦ true`. -/
def oppBase : Bool → Bool := id

/-- Intermediate state in `middleR1Context(negativeCurl)` after middle R1 insertion. -/
def midCurlOppState : E1TgtArcs → Bool
  | .inl (.inl false) => false
  | .inl (.inl true) => true
  | .inl (.inr (.inl false)) => false
  | .inl (.inr (.inl true)) => true
  | .inl (.inr (.inr ())) => true
  | .inr false => false
  | .inr true => true

/-- Intermediate state in `antiR2Context(antiparallelBigon)` at `((true, false), false)`. -/
def antiBigonOppState : E3SrcArcs → Bool
  | .inl a => MM7Recut.nestedState false true a
  | .inr b => b

/-- Intermediate state in `antiR2Context(r2Strands)` at `((), false)`. -/
def antiStrandOppState : Bool ⊕ Bool → Bool
  | .inl _ => false
  | .inr b => b

/-- Intermediate state in `directContext(negativeCurl)` at `((), false)`. -/
def directCurlOppState : Unit ⊕ Bool → Bool
  | .inl () => false
  | .inr b => MM7Recut.curlState true false b

private theorem parallelInsert_opp_zero (υ : Bool ⊕ Bool → Bool) :
    ((parallelR2Equiv (P := P) (k := k)).hom.f () (false, true)).val oppBase υ = 0 := by
  change ((FoamCat.RII.Parallel.survivorIso (P := P) (k := k)).hom.val ⬝
    (-((FoamCat.RII.edgePD (P := P) (k := k)).val ⬝
      (FoamCat.RII.gammaActual (P := P) (k := k)).val))) oppBase υ = 0
  rw [MM9.parallel_survivor_hom_val, Matrix.mul_neg, Matrix.neg_apply, ← Matrix.mul_assoc]
  have hrow : ∀ x, ((FoamCat.RII.isoC (P := P) (k := k)).hom.val ⬝
      (FoamCat.RII.edgePD (P := P) (k := k)).val) oppBase x = 0 := by
    intro x
    rw [matrix_mul_row _ _ oppBase (FoamCat.RII.expandC oppBase) x 1
      (fun j => by simpa [Web.chi] using FoamCat.RII.isoC_hom_apply (P := P) (k := k) oppBase j)]
    rw [MM9.parallel_exit_row_zero oppBase Bool.false_ne_true x, mul_zero]
  rw [matrix_mul_zero_row _ _ oppBase υ hrow, neg_zero]

private theorem parallelInsert_opp_surv (υ : Bool ⊕ Bool → Bool) :
    ((parallelR2Equiv (P := P) (k := k)).hom.f () (true, false)).val oppBase υ =
      Web.chi (υ = FoamCat.RII.expandC oppBase) * 1 := by
  change (FoamCat.RII.Parallel.survivorIso (P := P) (k := k)).hom.val oppBase υ = _
  rw [MM9.parallel_survivor_hom_val, FoamCat.RII.isoC_hom_apply oppBase υ]
  simp [Web.chi]

private theorem e1_opp_entry (υ : E1TgtArcs → Bool) :
    ((e1Block (P := P) (k := k) (true, false)).hom).val (FoamCat.RII.expandC oppBase) υ =
      Web.chi (υ = extendE1 (FoamCat.RII.expandC oppBase)) * 1 := by
  have ht := e1Block_transport_val (P := P) (k := k) true false (FoamCat.RII.expandC oppBase) υ
  have htr := val_eq_transport (e1_src_vertex (P := P) (k := k) true false)
    (e1_tgt_vertex true false) (e1Block (P := P) (k := k) (true, false)).hom
    (FoamCat.RII.expandC oppBase) υ (FoamCat.RII.expandC oppBase) υ HEq.rfl HEq.rfl
  refine htr.trans (ht.trans ?_)
  have ha : (e1SrcWeb true false).Adm (FoamCat.RII.expandC oppBase) := by
    simp [e1SrcWeb, Web.reglue_adm, Web.bigonResolution_adm, FoamCat.RII.expandC, oppBase]
  simp [ha, e1Odd, parity, Web.chi]

private theorem middleR1Equiv_hom_f (q p q' r' p' : Bool) :
    (middleR1Equiv (P := P) (k := k)).hom.f ((q, ((), ())), p) ((q', (r', ())), p') =
      (FoamCat.reindex stack2Boundary).map ((FoamCat.reglue (Equiv.sumComm Bool Bool)).map
        (FoamCat.tensor.map
          ((FoamCat.reindex stack2Boundary).map ((FoamCat.reglue (Equiv.sumComm Bool Bool)).map
            (FoamCat.tensor.map ((𝟙 (twoNeg (P := P) (k := k)).complex.X) q q')
              ((FoamCat.reindex middleEmb).map
                (FoamCat.tensor.map ((FoamCat.negativeCurlInclusion (P := P) (k := k)).f () r')
                  ((𝟙 (Cx.single (straightWire (P := P) (k := k)) 0).X) () ()))))))
          ((𝟙 (twoPos (P := P) (k := k)).complex.X) p p'))) := rfl

private theorem middleR1_opp_entry (υ : E1TgtArcs → Bool) :
    ((middleR1Equiv (P := P) (k := k)).hom.f
      ((false, ((), ())), true) ((false, (false, ())), true)).val
        (extendE1 (FoamCat.RII.expandC oppBase)) υ =
      Web.chi (υ = midCurlOppState) * (P.r true : R) := by
  have hi1 : (𝟙 (twoNeg (P := P) (k := k)).complex.X) false false =
      𝟙 ((twoNeg (P := P) (k := k)).complex.X.X false) :=
    Mat_.id_apply_self _ _
  have hi2 : (𝟙 (Cx.single (straightWire (P := P) (k := k)) 0).X) () () =
      𝟙 (straightWire (P := P) (k := k)) :=
    Mat_.id_apply_self _ _
  have hi3 : (𝟙 (twoPos (P := P) (k := k)).complex.X) true true =
      𝟙 ((twoPos (P := P) (k := k)).complex.X.X true) :=
    Mat_.id_apply_self _ _
  have hi4 : (FoamCat.negativeCurlInclusion (P := P) (k := k)).f () false =
      FoamCat.negativeCurlInclusionFoam := rfl
  rw [middleR1Equiv_hom_f, hi1, hi2, hi3, hi4, reindex_map_val, reglue_map_val, tensor_map_val,
    reindex_map_val, reglue_map_val, tensor_map_val, reindex_map_val, tensor_map_val,
    FoamCat.id_val, FoamCat.id_val, FoamCat.id_val]
  have h1 : ((FoamCat.reindex stack2Boundary).obj
      ((FoamCat.reglue (Equiv.sumComm Bool Bool)).obj
        (FoamCat.tensor.obj
          ((FoamCat.reindex stack2Boundary).obj
            ((FoamCat.reglue (Equiv.sumComm Bool Bool)).obj
              (FoamCat.tensor.obj ((twoNeg (P := P) (k := k)).complex.X.X false)
                ((FoamCat.reindex middleEmb).obj
                  (FoamCat.tensor.obj
                    ((Cx.single ((FoamCat.curlStrand (P := P) (k := k)).shiftBy (-1)) 0).X.X ())
                    ((Cx.single (straightWire (P := P) (k := k)) 0).X.X ()))))))
          ((twoPos (P := P) (k := k)).complex.X.X true)))).web.Adm
      (extendE1 (FoamCat.RII.expandC oppBase)) := by
    refine adm_of_obj_eq (e1_tgt_vertex (P := P) (k := k) true false) HEq.rfl ?_
    change (e1TgtWeb true false).Adm (extendE1 (FoamCat.RII.expandC oppBase))
    rw [extendE1_adm]
    simp [e1SrcWeb, Web.reglue_adm, Web.bigonResolution_adm, FoamCat.RII.expandC, oppBase]
  have h1' := tensor_obj_adm (reglue_obj_adm _ (reindex_obj_adm _ h1))
  have h2' := tensor_obj_adm (reglue_obj_adm _ (reindex_obj_adm _ h1'.1))
  have h3' := tensor_obj_adm (reindex_obj_adm _ h2'.2)
  have hsw : (straightWire (P := P) (k := k)).web.Adm
      (((extendE1 (FoamCat.RII.expandC oppBase) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) := h3'.2
  simp only [Web.proj, Matrix.diagonal_mul, Web.tmul, Matrix.diagonal_apply]
  have hst : ((extendE1 (FoamCat.RII.expandC oppBase) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl =
      fun _ => false := by
    funext b; cases b <;> rfl
  rw [hst]
  erw [MM7Recut.negativeInsertion_val false]
  simp only [h1, h1'.1, h1'.2, h2'.1, h2'.2, hsw, Web.chi_pos, one_mul]
  by_cases hυ : υ = midCurlOppState
  · subst υ
    have hc1 : (midCurlOppState ∘ Sum.inl) ∘ Sum.inl =
        (extendE1 (FoamCat.RII.expandC oppBase) ∘ Sum.inl) ∘ Sum.inl := by
      funext b; cases b <;> rfl
    have hc2 : ((midCurlOppState ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl =
        MM7Recut.curlState false true := by
      funext b; cases b <;> rfl
    have hc3 : ((midCurlOppState ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr =
        ((extendE1 (FoamCat.RII.expandC oppBase) ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr := by
      funext u; cases u; rfl
    have hc4 : midCurlOppState ∘ Sum.inr = extendE1 (FoamCat.RII.expandC oppBase) ∘ Sum.inr := by
      funext b; cases b <;> rfl
    simp [hc1, hc2, hc3, hc4, Web.chi]
  · simp only [hυ, Web.chi, ite_false, zero_mul]
    split_ifs with hA hB hC hD
    · exfalso
      apply hυ
      funext x
      rcases x with (((_ | _) | ((_ | _) | ⟨⟩)) | (_ | _))
      · exact congrFun hA false |>.symm
      · exact congrFun hA true |>.symm
      · exact congrFun hB false
      · exact congrFun hB true
      · exact congrFun hC () |>.symm
      · exact congrFun hD false |>.symm
      · exact congrFun hD true |>.symm
    all_goals simp

private theorem extendE2_midCurlOpp :
    extendE2 midCurlOppState = orientedState ![true, true, false] := by
  funext x
  rcases x with ((c | c) | c) <;> fin_cases c <;> rfl

private theorem e2_opp_entry (υ : Arcs → Bool) :
    ((e2 (P := P) (k := k)).term ((false, (false, ())), true)).iso.hom.val midCurlOppState υ =
      Web.chi (υ = orientedState ![true, true, false]) * 1 := by
  dsimp only [e2]
  refine (val_eq_transport (e2_src_vertex_v (P := P) (k := k) ((false, (false, ())), true))
    (e2_tgt_vertex_u ((false, (false, ())), true)) _ _ _ midCurlOppState υ
    HEq.rfl HEq.rfl).trans ?_
  dsimp only [e2Term]
  rw [identify_then_cancel, e2Program_val, extendE2_midCurlOpp]
  have ha : (e2SrcWeb false false true).Adm midCurlOppState := by
    rw [e2Src_adm_iff]
    simp [midCurlOppState]
  simp [ha, Web.chi]

private theorem mixedPrimitive_opp_oriented (υ : Arcs → Bool) :
    ((mixedPrimitive (P := P) (k := k) true false).inv.f
      (rightOriented true false (!true)) (leftOriented true false (!true))).val
        (orientedState ![true, true, false]) υ =
      Web.chi (υ = orientedState ![true, true, false]) := by
  refine (val_eq_transport (right_oriented_obj (P := P) (k := k) true false (!true))
    (left_oriented_obj (P := P) (k := k) true false (!true)) _ _ _
    (orientedState ![true, true, false]) υ HEq.rfl HEq.rfl).trans ?_
  have hblock : (backwardEntry (mixedPrimitive (P := P) (k := k) true false).inv).val
      (orientedState ![true, true, false]) υ =
      Subtype.val (𝟙 (orientedObject (P := P) (k := k)))
        (orientedState ![true, true, false]) υ :=
    congrFun (congrFun (congrArg Subtype.val
      (mixedBackward_entry_id (P := P) (k := k) true false)) _) _
  refine hblock.trans ?_
  rw [FoamCat.id_val, Web.proj, Matrix.diagonal_apply]
  by_cases h : orientedState ![true, true, false] = υ
  · subst υ
    have ha : (orientedObject (P := P) (k := k)).web.Adm (orientedState ![true, true, false]) :=
      orientedState_adm ![true, true, false]
    simp [ha, Web.chi]
  · simp [h, Ne.symm h, Web.chi]

private theorem mixedR3_opp_oriented (υ : Arcs → Bool) :
    ((mixedR3Equiv (P := P) (k := k)).hom.f
      ((false, false), true) ((true, false), false)).val
        (orientedState ![true, true, false]) υ =
      Web.chi (υ = orientedState ![true, true, false]) * 1 := by
  have hmap : (mixedR3Equiv (P := P) (k := k)).hom.f
      ((false, false), true) ((true, false), false) =
      (FoamCat.reindex closeZeroEmb).map
        ((mixedPrimitive (P := P) (k := k) true false).inv.f
          ((false, false), true) ((true, false), false)) := rfl
  rw [hmap, reindex_map_val, Web.proj, Matrix.diagonal_mul]
  have hval : ((mixedPrimitive (P := P) (k := k) true false).inv.f
      ((false, false), true) ((true, false), false)).val
        (orientedState ![true, true, false]) υ =
      Web.chi (υ = orientedState ![true, true, false]) :=
    (mat_f_val_congr (mixedPrimitive (P := P) (k := k) true false).inv
      (rfl : ((false, false), true) = rightOriented (P := P) (k := k) true false (!true))
      (rfl : ((true, false), false) = leftOriented (P := P) (k := k) true false (!true))
      _ _ (orientedState ![true, true, false]) υ HEq.rfl HEq.rfl).trans
      (mixedPrimitive_opp_oriented υ)
  rw [hval]
  have ha : ((FoamCat.reindex closeZeroEmb).obj
      ((rightSigned (P := P) (k := k) true false (!true)).complex.X.X
        ((false, false), true))).web.Adm (orientedState ![true, true, false]) := by
    refine adm_of_obj_eq (e2_tgt_vertex (P := P) (k := k) false false true) HEq.rfl ?_
    change ((resolution false false false false).reindex closeZeroEmb).Adm
      (orientedState ![true, true, false])
    rw [closedRes_adm_iff]
    intro x _ _
    rcases x with ((c | c) | c) <;> fin_cases c <;> rfl
  simp [ha, Web.chi]

private theorem mixedR3_opp_fft_zero (υ : Arcs → Bool) :
    ((mixedR3Equiv (P := P) (k := k)).hom.f
      ((false, false), true) ((false, false), true)).val
        (orientedState ![true, true, false]) υ = 0 := by
  have hmap : (mixedR3Equiv (P := P) (k := k)).hom.f
      ((false, false), true) ((false, false), true) =
      (FoamCat.reindex closeZeroEmb).map
        ((mixedPrimitive (P := P) (k := k) true false).inv.f
          (rightOriented true false (!true)) ((false, false), true)) := rfl
  rw [hmap, reindex_map_val, Web.proj, Matrix.diagonal_mul]
  suffices h : ((mixedPrimitive (P := P) (k := k) true false).inv.f
      (rightOriented true false (!true)) ((false, false), true)).val
        (orientedState ![true, true, false]) υ = 0 by
    rw [h, mul_zero]
  by_contra hn
  have hsup := ((mixedPrimitive (P := P) (k := k) true false).inv.f
    (rightOriented true false (!true)) ((false, false), true)).property.supported
    (orientedState ![true, true, false]) υ hn
  have hout2 := congrFun hsup.2.2.1 2
  have hin0 := congrFun hsup.2.2.2 0
  have hsrc_out : ((rightSigned (P := P) (k := k) true false (!true)).complex.X.X
      (rightOriented true false (!true))).web.bdOut (orientedState ![true, true, false]) 2 =
      false :=
    (bdOut_of_obj_eq (right_oriented_obj (P := P) (k := k) true false (!true)) HEq.rfl 2).trans rfl
  have hsrc_in : ((rightSigned (P := P) (k := k) true false (!true)).complex.X.X
      (rightOriented true false (!true))).web.bdIn (orientedState ![true, true, false]) 0 =
      true :=
    (bdIn_of_obj_eq (right_oriented_obj (P := P) (k := k) true false (!true)) HEq.rfl 0).trans
      (by
        change (resolution true false false false).bdIn (orientedState ![true, true, false]) 0 =
          true
        rw [Web.bdIn, resolution_out, resolution_next]; rfl)
  have htgt_obj : ((leftSigned (P := P) (k := k) true false (!true)).complex.X.X
      ((false, false), true)) =
      ⟨Arcs, resolution true true false true,
        (crossingDegree true false + crossingDegree false false) + crossingDegree false true⟩ := by
    simp only [leftSigned, stack_obj, first_positive_obj, second_negative_obj]
    rfl
  have htgt_out : ((leftSigned (P := P) (k := k) true false (!true)).complex.X.X
      ((false, false), true)).web.bdOut υ 2 = υ (.inr 2) :=
    (bdOut_of_obj_eq htgt_obj HEq.rfl 2).trans (by
      rw [Web.bdOut, resolution_out]; rfl)
  have htgt_in : ((leftSigned (P := P) (k := k) true false (!true)).complex.X.X
      ((false, false), true)).web.bdIn υ 0 = υ (.inr 2) :=
    (bdIn_of_obj_eq htgt_obj HEq.rfl 0).trans (by
      rw [Web.bdIn, resolution_out, resolution_next]; rfl)
  rw [hsrc_out, htgt_out] at hout2
  rw [hsrc_in, htgt_in] at hin0
  exact Bool.false_ne_true (hout2.trans hin0.symm)

private theorem extendE3_antiBigonOpp :
    extendE3 true false antiBigonOppState = orientedState ![true, true, false] := by
  funext x
  rcases x with ((c | c) | c) <;> fin_cases c <;> rfl

private theorem e3_opp_inv_entry (υ : E3SrcArcs → Bool) :
    ((e3Block (P := P) (k := k) ((true, false), false)).inv).val
        (orientedState ![true, true, false]) υ =
      Web.chi (υ = antiBigonOppState) * 1 := by
  have hblk : e3Block (P := P) (k := k) ((true, false), false) =
      (eqToIso (e3_src_vertex true false false)).trans
        ((e3Program true false false).iso.trans
          (eqToIso (e3_tgt_vertex true false false).symm)) :=
    signIso_false _
  have heq : eqToHom (e3_tgt_vertex (P := P) (k := k) true false false).symm ≫
      (e3Block (P := P) (k := k) ((true, false), false)).inv ≫
        eqToHom (e3_src_vertex true false false) =
      (e3Program (P := P) (k := k) true false false).iso.inv := by
    rw [hblk]
    exact eqToIso_trans_cancel_inv (e3_src_vertex true false false)
      (e3_tgt_vertex true false false) (e3Program true false false).iso
  refine (val_eq_transport (e3_tgt_vertex (P := P) (k := k) true false false)
    (e3_src_vertex true false false) _ _ _ (orientedState ![true, true, false]) υ
    HEq.rfl HEq.rfl).trans ?_
  rw [heq, e3Program_oriented_inv_val]
  have ha : (e3SrcWeb true false false).Adm antiBigonOppState := by
    rw [e3Src_adm_iff]
    simp [antiBigonOppState, MM7Recut.nestedState]
  by_cases hυ : υ = antiBigonOppState
  · subst υ
    simp [ha, extendE3_antiBigonOpp, Web.chi]
  · have hne : orientedState ![true, true, false] ≠ extendE3 true false υ := by
      intro he
      apply hυ
      funext x
      rcases x with ((_ | _) | (_ | _)) | (_ | _)
      · exact (congrFun he (.inl (.inl 0))).symm
      · exact (congrFun he (.inl (.inl 2))).symm
      · exact (congrFun he (.inr 0)).symm
      · exact (congrFun he (.inr 2)).symm
      · exact (congrFun he (.inl (.inr 2))).symm
      · exact (congrFun he (.inl (.inl 1))).symm
    simp [hυ, hne, Web.chi]

private theorem antiR2_opp_entry (υ : Bool ⊕ Bool → Bool) :
    ((antiR2Equiv (P := P) (k := k)).hom.f ((true, false), false) ((), false)).val
        antiBigonOppState υ =
      Web.chi (υ = antiStrandOppState) *
        ((((P.r true)⁻¹ : Rˣ) : R) * (P.r false : R)) := by
  have heq : (antiR2Equiv (P := P) (k := k)).hom.f ((true, false), false) ((), false) =
      (FoamCat.reindex antiEmb).map ((FoamCat.reglue antiPerm).map
        (FoamCat.tensor.map
          ((FoamCat.RII.antiparallelProjection (P := P) (k := k)).f (true, false) ())
          (𝟙 ((twoNeg (P := P) (k := k)).complex.X.X false)))) := by
    change (FoamCat.reindex antiEmb).map ((FoamCat.reglue antiPerm).map
      (FoamCat.tensor.map ((FoamCat.antiparallelEquiv (P := P) (k := k)).hom.f (true, false) ())
        ((𝟙 (twoNeg (P := P) (k := k)).complex.X) false false))) = _
    rw [Movie.MM4.equiv_hom, Mat_.id_apply_self]
  rw [heq]
  change ((e3SrcWeb true false false).proj ⬝ Web.tmul
    ((FoamCat.RII.antiparallelProjection (P := P) (k := k)).f (true, false) ()).val
    (Web.smoothing false).proj) antiBigonOppState υ = _
  simp only [Web.proj, Matrix.diagonal_mul, Web.tmul, Matrix.diagonal_apply]
  have ha : (e3SrcWeb true false false).Adm antiBigonOppState := by
    rw [e3Src_adm_iff]
    simp [antiBigonOppState, MM7Recut.nestedState]
  have hsm : (Web.smoothing false).Adm (antiBigonOppState ∘ Sum.inr) :=
    fun x hx => (hx ⟨x, rfl⟩).elim
  simp only [ha, hsm, Web.chi_pos, one_mul]
  by_cases hυ : υ = antiStrandOppState
  · subst υ
    have h1 : antiStrandOppState ∘ Sum.inl = fun _ => false := by
      funext b; cases b <;> rfl
    have h2 : antiStrandOppState ∘ Sum.inr = antiBigonOppState ∘ Sum.inr := by
      funext b; cases b <;> rfl
    have h3 : antiBigonOppState ∘ Sum.inl = MM7Recut.nestedState false true := by
      funext a; rfl
    have hproj := MM7Recut.r2Projection_entry (P := P) (k := k) false true
    rw [h1, h2, h3]
    erw [hproj]
    simp [Web.chi]
  · simp only [hυ, Web.chi, ite_false, zero_mul]
    by_cases hR : antiBigonOppState ∘ Sum.inr = υ ∘ Sum.inr
    · suffices hL : ((FoamCat.RII.antiparallelProjection (P := P) (k := k)).f (true, false) ()).val
          (antiBigonOppState ∘ Sum.inl) (υ ∘ Sum.inl) = 0 by
        rw [hL, zero_mul]
      by_contra hn
      have hsup := ((FoamCat.RII.antiparallelProjection (P := P) (k := k)).f (true, false)
        ()).property.supported (antiBigonOppState ∘ Sum.inl) (υ ∘ Sum.inl) hn
      have hb0 := congrFun hsup.2.2.1 false
      have hb1 := congrFun hsup.2.2.1 true
      have hsrc0 : (FoamCat.RII.antiCx (P := P) (k := k) |>.X.X (true, false)).web.out false =
          .inl true := rfl
      have hsrc1 : (FoamCat.RII.antiCx (P := P) (k := k) |>.X.X (true, false)).web.out true =
          .inr true := rfl
      have h0 : υ (.inl false) = false := by
        simpa [Web.bdOut, hsrc0, antiBigonOppState, MM7Recut.nestedState, Cx.single,
          FoamCat.swapArcs] using hb0.symm
      have h1 : υ (.inl true) = false := by
        simpa [Web.bdOut, hsrc1, antiBigonOppState, MM7Recut.nestedState, Cx.single,
          FoamCat.swapArcs] using hb1.symm
      apply hυ
      funext x
      rcases x with (_ | _) | (_ | _)
      · exact h0
      · exact h1
      · exact (congrFun hR false).symm
      · exact (congrFun hR true).symm
    · simp [hR]

private theorem extendE4_directCurlOpp :
    extendE4 directCurlOppState = antiStrandOppState := by
  funext x
  rcases x with (_ | _) | (_ | _) <;> rfl

private theorem e4_opp_inv_entry (υ : Unit ⊕ Bool → Bool) :
    ((e4 (P := P) (k := k)).term ((), false)).iso.inv.val antiStrandOppState υ =
      Web.chi (υ = directCurlOppState) * 1 := by
  rw [show (e4 (P := P) (k := k)).term ((), false) = e4Term ((), false) from rfl,
    e4Term_false_inv_val]
  by_cases hυ : υ = directCurlOppState
  · subst υ
    simp [e4SrcWeb_false_adm, extendE4_directCurlOpp, Web.chi]
  · have hne : antiStrandOppState ≠ extendE4 υ := by
      intro he
      apply hυ
      funext x
      rcases x with ⟨⟩ | (_ | _)
      · exact (congrFun he (.inl true)).symm
      · exact (congrFun he (.inr true)).symm
      · exact (congrFun he (.inl false)).symm
    simp [hυ, hne, Web.chi]

/-- Exact undotted-cap matrix entry of `FoamCat.negativeCurlProjectionFoam`. -/
theorem negativeRemoval_entry (s t : Bool) :
    (FoamCat.negativeCurlProjectionFoam (P := P) (k := k)).val
      (MM7Recut.curlState s t) (fun _ => s) = ((P.r t)⁻¹ : Rˣ) := by
  have hrel : FoamCat.negativeCurlProjectionFoam (P := P) (k := k) =
      eqToHom FoamCat.negCurl_first ≫ (FoamCat.curlCircleIso 0).inv ≫
        FoamCat.RI.negativeRemoval ≫ (FoamCat.curlStrandIso (-1)).hom := by
    rw [FoamCat.RI.negativeRemoval_eq]
    rfl
  rw [hrel]
  simp only [FoamCat.curlStrandIso, FoamCat.curlCircleIso, Iso.trans_hom, Iso.trans_inv,
    eqToIso.hom, eqToIso.inv, FoamCat.comp_val, FoamCat.webEqToHom_val,
    FoamCat.subdivisionIso, FoamCat.relabelIso, FoamCat.homMk_val]
  rw [FoamCat.RI.negativeRemoval_eq]
  simp only [FoamCat.circleCap, FoamCat.homMk_val, Matrix.mul_assoc, Web.proj, Matrix.diagonal_mul]
  erw [Web.chi_pos (R := R) (show ((FoamCat.negCurl (P := P) (k := k)).X.X false).web.Adm
    (MM7Recut.curlState s t) from fun b hb => by
      cases b
      · exact (hb ⟨(), rfl⟩).elim
      · rfl), one_mul]
  erw [Matrix.mul_apply, Finset.sum_eq_single (FoamCat.RI.circleState s t)]
  · erw [Matrix.mul_apply, Finset.sum_eq_single (FoamCat.RI.strandState s)]
    · rw [Web.insertMat_mul_apply, Matrix.mul_diagonal]
      simp [Web.relabelMat, Web.deathMat, Web.subdivide, FoamCat.curlCore, FoamCat.shiftBy,
        FoamCat.subdivide, FoamCat.circleObject, FoamCat.curlArcEquiv, FoamCat.RI.circleState,
        FoamCat.RI.strandState, MM7Recut.curlState, Web.Adm, Web.addCircle, Web.extend, Web.chi,
        funext_iff, Option.forall]
    · intro b _ hb
      rw [Web.deathMat,
        Web.chi_neg (R := R) (fun h => hb (funext fun () => (congrFun h.2 ()).symm)),
        zero_mul, zero_mul]
    · simp
  · intro b _ hb
    rw [Matrix.transpose_apply]
    erw [Web.relabelMat, Web.chi_neg (R := R) (fun h => hb (funext fun x => by
      cases x with
      | none => exact (congrFun h.2 none).symm
      | some u => cases u; exact (congrFun h.2 (some ())).symm)), zero_mul]
  · simp

private theorem directR1_inv_opp_entry (υ : Unit ⊕ Bool → Bool) :
    ((directR1Equiv (P := P) (k := k)).inv.f ((), false) ((), ())).val
        directCurlOppState υ =
      Web.chi (υ = extendE0 oppBase) * (((P.r false)⁻¹ : Rˣ) : R) := by
  have hmap : (directR1Equiv (P := P) (k := k)).inv.f ((), false) ((), ()) =
      (FoamCat.reindex directEmb).map (FoamCat.tensor.map
        (𝟙 (straightWire (P := P) (k := k))) FoamCat.negativeCurlProjectionFoam) := by
    change (FoamCat.reindex directEmb).map (FoamCat.tensor.map
      ((𝟙 (Cx.single (straightWire (P := P) (k := k)) 0).X) () ())
      ((FoamCat.negativeCurlProjection (P := P) (k := k)).f false ())) = _
    rw [Mat_.id_apply_self]
    rfl
  rw [hmap, reindex_map_val, tensor_map_val, FoamCat.id_val]
  simp only [Web.proj, Matrix.diagonal_mul, Web.tmul, Matrix.diagonal_apply]
  have ha : ((FoamCat.reindex directEmb).obj (FoamCat.tensor.obj
      (straightWire (P := P) (k := k)) ((FoamCat.negCurl (P := P) (k := k)).X.X false))).web.Adm
      directCurlOppState :=
    adm_of_obj_eq (e4_src_vertex (P := P) (k := k) false) HEq.rfl
      (e4SrcWeb_false_adm directCurlOppState)
  have hsw : (straightWire (P := P) (k := k)).web.Adm (directCurlOppState ∘ Sum.inl) :=
    fun _ _ => rfl
  simp only [ha, hsw, Web.chi_pos, one_mul]
  by_cases hυ : υ = extendE0 oppBase
  · subst υ
    have h1 : directCurlOppState ∘ Sum.inl = extendE0 oppBase ∘ Sum.inl := by
      funext u; cases u; rfl
    have h2 : directCurlOppState ∘ Sum.inr = MM7Recut.curlState true false := rfl
    have h3 : extendE0 oppBase ∘ Sum.inr = fun _ => true := by
      funext b; cases b <;> rfl
    rw [h1, h2, h3]
    erw [negativeRemoval_entry true false]
    simp [Web.chi]
  · simp only [hυ, Web.chi, ite_false, zero_mul]
    by_cases hL : directCurlOppState ∘ Sum.inl = υ ∘ Sum.inl
    · suffices hR : (FoamCat.negativeCurlProjectionFoam (P := P) (k := k)).val
          (directCurlOppState ∘ Sum.inr) (υ ∘ Sum.inr) = 0 by
        rw [hR, mul_zero]
      by_contra hn
      have hsup := (FoamCat.negativeCurlProjectionFoam (P := P) (k := k)).property.supported
        (directCurlOppState ∘ Sum.inr) (υ ∘ Sum.inr) hn
      have hbd1 : ((FoamCat.negCurl (P := P) (k := k)).X.X false).web.bdOut
          (directCurlOppState ∘ Sum.inr) () = true := rfl
      have hbd2 : ((FoamCat.curlStrand (P := P) (k := k)).shiftBy (-1)).web.bdOut
          (υ ∘ Sum.inr) () = υ (.inr false) := rfl
      have h0 : υ (.inr false) = true :=
        hbd2.symm.trans ((congrFun hsup.2.2.1 ()).symm.trans hbd1)
      have hadm : υ (.inr false) = υ (.inr true) :=
        (FoamCat.curlStrand_adm (P := P) (k := k) (υ ∘ Sum.inr)).mp hsup.2.1
      apply hυ
      funext x
      rcases x with ⟨⟩ | (_ | _)
      · exact (congrFun hL ()).symm
      · exact h0
      · exact hadm.symm.trans h0
    · simp [hL]

/-! ### Exact scalar evaluation of the 5-step MM8 loop -/

private def midCurlObj (v : (Bool × (Bool × Unit)) × Bool) : FoamCat P k Bool :=
  ((middleR1Context (P := P) (k := k)).plug negativeCurl).complex.X.X v

private def midR1Hom (v : (Bool × (Bool × Unit)) × Bool) :
    ((middleR1Context (P := P) (k := k)).plug negativeStrand).complex.X.X
      ((false, ((), ())), true) ⟶ midCurlObj (P := P) (k := k) v :=
  (middleR1Equiv (P := P) (k := k)).hom.f ((false, ((), ())), true) v

private theorem midR1Hom_zero_p (q r : Bool) :
    midR1Hom (P := P) (k := k) ((q, (r, ())), false) = 0 := by
  dsimp only [midR1Hom, midCurlObj]
  rw [middleR1Equiv_hom_f]
  apply rrt_zero_right
  exact mat_id_ne (X := (twoPos (P := P) (k := k)).complex.X) (i := true) (j := false)
    Bool.false_ne_true.symm

private theorem midR1Hom_zero_q (r p : Bool) :
    midR1Hom (P := P) (k := k) ((true, (r, ())), p) = 0 := by
  dsimp only [midR1Hom, midCurlObj]
  rw [middleR1Equiv_hom_f]
  apply rrt_zero_left
  apply rrt_zero_left
  exact mat_id_ne (X := (twoNeg (P := P) (k := k)).complex.X) (i := false) (j := true)
    Bool.false_ne_true

private theorem midR1Hom_zero_r (q p : Bool) :
    midR1Hom (P := P) (k := k) ((q, (true, ())), p) = 0 := by
  dsimp only [midR1Hom, midCurlObj]
  rw [middleR1Equiv_hom_f]
  apply rrt_zero_left
  apply rrt_zero_right
  exact rt_zero_left middleEmb _ (show (FoamCat.negativeCurlInclusion (P := P) (k := k)).f () true =
    0 from rfl)

private theorem sum_mid_cancel {C : Type} {X Z : FoamCat P k C}
    {Y : (Bool × (Bool × Unit)) × Bool → FoamCat P k C}
    (f : ∀ v, X ⟶ Y v) (g : ∀ v, Y v ⟶ Z)
    (hp : ∀ q r, f ((q, (r, ())), false) = 0)
    (hq : ∀ r p, f ((true, (r, ())), p) = 0)
    (hr : ∀ q p, f ((q, (true, ())), p) = 0) :
    (∑ v : (Bool × (Bool × Unit)) × Bool, f v ≫ g v) =
      f ((false, (false, ())), true) ≫ g ((false, (false, ())), true) := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
  have h1 : (∑ qr : Bool × (Bool × Unit), f (qr, false) ≫ g (qr, false)) = 0 := by
    refine Finset.sum_eq_zero fun qr _ => ?_
    rcases qr with ⟨q, ⟨r, ⟨⟩⟩⟩
    rw [hp q r, Limits.zero_comp]
  rw [h1, add_zero, Fintype.sum_prod_type, Fintype.sum_bool]
  have h2 : (∑ ru : Bool × Unit, f ((true, ru), true) ≫ g ((true, ru), true)) = 0 := by
    refine Finset.sum_eq_zero fun ru _ => ?_
    rcases ru with ⟨r, ⟨⟩⟩
    rw [hq r true, Limits.zero_comp]
  rw [h2, zero_add, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  rw [Fintype.sum_bool, hr false true, Limits.zero_comp, zero_add]

private theorem midR1Hom_sum_cancel {Z : FoamCat P k Bool}
    (g : ∀ v : (Bool × (Bool × Unit)) × Bool, midCurlObj (P := P) (k := k) v ⟶ Z) :
    (∑ v : (Bool × (Bool × Unit)) × Bool, midR1Hom (P := P) (k := k) v ≫ g v) =
      midR1Hom (P := P) (k := k) ((false, (false, ())), true) ≫
        g ((false, (false, ())), true) :=
  sum_mid_cancel (midR1Hom (P := P) (k := k)) g
    midR1Hom_zero_p midR1Hom_zero_q midR1Hom_zero_r

private theorem antiR2_f_zero (v : (Bool × Bool) × Bool) (k0 : Bool)
    (hv : ¬((v.1 = (true, false) ∨ v.1 = (false, true)) ∧ v.2 = k0)) :
    (antiR2Equiv (P := P) (k := k)).hom.f v ((), k0) = 0 := by
  rcases v with ⟨⟨i, l⟩, j⟩
  change (FoamCat.reindex antiEmb).map ((FoamCat.reglue antiPerm).map
    (FoamCat.tensor.map ((FoamCat.antiparallelEquiv (P := P) (k := k)).hom.f (i, l) ())
      ((𝟙 (twoNeg (P := P) (k := k)).complex.X) j k0))) = 0
  rw [Movie.MM4.equiv_hom]
  by_cases hj : j = k0
  · subst hj
    have hil : (FoamCat.RII.antiparallelProjection (P := P) (k := k)).f (i, l) () = 0 := by
      cases i <;> cases l <;> first | rfl | exact (hv ⟨Or.inl rfl, rfl⟩).elim |
        exact (hv ⟨Or.inr rfl, rfl⟩).elim
    rw [hil, Pairing.map_zero_left, Functor.map_zero, Functor.map_zero]
  · erw [mat_id_ne (X := (twoNeg (P := P) (k := k)).complex.X) hj]
    rw [Pairing.map_zero_right, Functor.map_zero, Functor.map_zero]

private theorem directR1_inv_f_true :
    (directR1Equiv (P := P) (k := k)).inv.f ((), true) ((), ()) = 0 := by
  change (FoamCat.reindex directEmb).map
    (FoamCat.tensor.map ((𝟙 (Cx.single (straightWire (P := P) (k := k)) 0).X) () ())
      ((FoamCat.negativeCurlProjection (P := P) (k := k)).f true ())) = 0
  change (FoamCat.reindex directEmb).map (FoamCat.tensor.map _ 0) = 0
  rw [Pairing.map_zero_right, Functor.map_zero]

private theorem e1_comp_row (u : Bool × Bool) {Z : FoamCat P k Bool}
    (g : ∀ v, ((middleR1Context (P := P) (k := k)).plug negativeStrand).complex.X.X v ⟶ Z) :
    (∑ v, (e1Iso (P := P) (k := k)).hom.f u v ≫ g v) = (e1Block u).hom ≫ g (e1Vertex u) :=
  coordHom_sum
    (M := ((FoamCat.shiftCx (-1)).obj ((parallelContext (P := P) (k := k)).plug
      parallelBigon).complex).X)
    (N := ((middleR1Context (P := P) (k := k)).plug negativeStrand).complex.X)
    e1Vertex (e1Block (P := P) (k := k)) u g

private theorem e3_inv_comp_row (u : (Bool × Bool) × Bool) {Z : FoamCat P k Bool}
    (g : ∀ v, ((antiR2Context (P := P) (k := k)).plug antiparallelBigon).complex.X.X v ⟶ Z) :
    (∑ v, (e3Iso (P := P) (k := k)).inv.f u v ≫ g v) =
      (e3Block (e3Vertex.symm u)).inv ≫ g (e3Vertex.symm u) := by
  rcases u with ⟨⟨a, b⟩, c⟩
  dsimp only [e3Iso, Cx.coordinateIso]
  have h := coordInv_sum
    (M := ((antiR2Context (P := P) (k := k)).plug antiparallelBigon).complex.X)
    (N := ((closeZeroContext (P := P) (k := k)).plug (leftSigned true false false)).complex.X)
    e3Vertex (e3Block (P := P) (k := k)) ((a, b), c) g
  simp only [eqToHom_refl, Category.id_comp] at h
  exact (sum_fintype_eq _ _ _).trans h

private theorem e4_inv_comp_row (u : Unit × Bool) {Z : FoamCat P k Bool}
    (g : ∀ v, ((directContext (P := P) (k := k)).plug negativeCurl).complex.X.X v ⟶ Z) :
    (∑ v, (e4 (P := P) (k := k)).iso.inv.f u v ≫ g v) =
      ((e4 (P := P) (k := k)).term u).iso.inv ≫ g u :=
  cubeRecut_inv_sum (e4 (P := P) (k := k)) u g

private theorem mm8Loop_postR3 (w : (Bool × Bool) × Bool) :
    ((e3Iso (P := P) (k := k)).inv ≫
      (antiR2Equiv (P := P) (k := k)).hom ≫
      (e4 (P := P) (k := k)).iso.inv ≫
      (directR1Equiv (P := P) (k := k)).inv ≫
      (e0 (P := P) (k := k)).iso.inv).f w () =
      (e3Block (P := P) (k := k) (e3Vertex.symm w)).inv ≫
        (antiR2Equiv (P := P) (k := k)).hom.f (e3Vertex.symm w) ((), false) ≫
          ((e4 (P := P) (k := k)).term ((), false)).iso.inv ≫
            (directR1Equiv (P := P) (k := k)).inv.f ((), false) ((), ()) ≫
              ((e0 (P := P) (k := k)).term ()).iso.inv := by
  simp only [Cx.comp_f, Mat_.comp_apply]
  rw [e3_inv_comp_row w]
  refine congrArg ((e3Block (P := P) (k := k) (e3Vertex.symm w)).inv ≫ ·) ?_
  refine (sum_fintype_eq _ (inferInstance : Fintype (Unit × Bool)) _).trans ?_
  refine (sum_unit_bool _).trans ?_
  have htrue : (∑ z, (e4 (P := P) (k := k)).iso.inv.f ((), true) z ≫
      ∑ t, (directR1Equiv (P := P) (k := k)).inv.f z t ≫
        (e0 (P := P) (k := k)).iso.inv.f t ()) = 0 := by
    rw [e4_inv_comp_row ((), true)]
    refine (congrArg (((e4 (P := P) (k := k)).term ((), true)).iso.inv ≫ ·) ?_).trans
      Limits.comp_zero
    refine (sum_fintype_eq _ (inferInstance : Fintype (Unit × Unit)) _).trans ?_
    refine (sum_unit_unit _).trans ?_
    rw [directR1_inv_f_true, Limits.zero_comp]
  rw [htrue, Limits.comp_zero, zero_add]
  refine congrArg ((antiR2Equiv (P := P) (k := k)).hom.f (e3Vertex.symm w) ((), false) ≫ ·) ?_
  rw [e4_inv_comp_row ((), false)]
  refine congrArg (((e4 (P := P) (k := k)).term ((), false)).iso.inv ≫ ·) ?_
  refine (sum_fintype_eq _ (inferInstance : Fintype (Unit × Unit)) _).trans ?_
  refine (sum_unit_unit _).trans ?_
  exact congrArg _ ((e0 (P := P) (k := k)).inverse_vertex ())

private theorem mm8Loop_fromR3 :
    ((mixedR3Equiv (P := P) (k := k)).hom ≫
      (e3Iso (P := P) (k := k)).inv ≫
      (antiR2Equiv (P := P) (k := k)).hom ≫
      (e4 (P := P) (k := k)).iso.inv ≫
      (directR1Equiv (P := P) (k := k)).inv ≫
      (e0 (P := P) (k := k)).iso.inv).f ((false, false), true) () =
      (mixedR3Equiv (P := P) (k := k)).hom.f ((false, false), true) ((true, false), false) ≫
        (e3Block (P := P) (k := k) ((true, false), false)).inv ≫
        (antiR2Equiv (P := P) (k := k)).hom.f ((true, false), false) ((), false) ≫
        ((e4 (P := P) (k := k)).term ((), false)).iso.inv ≫
        (directR1Equiv (P := P) (k := k)).inv.f ((), false) ((), ()) ≫
        ((e0 (P := P) (k := k)).term ()).iso.inv +
      (mixedR3Equiv (P := P) (k := k)).hom.f ((false, false), true) ((false, false), true) ≫
        (e3Block (P := P) (k := k) ((false, true), false)).inv ≫
        (antiR2Equiv (P := P) (k := k)).hom.f ((false, true), false) ((), false) ≫
        ((e4 (P := P) (k := k)).term ((), false)).iso.inv ≫
        (directR1Equiv (P := P) (k := k)).inv.f ((), false) ((), ()) ≫
        ((e0 (P := P) (k := k)).term ()).iso.inv := by
  change (∑ w : (Bool × Bool) × Bool,
    (mixedR3Equiv (P := P) (k := k)).hom.f ((false, false), true) w ≫
      ((e3Iso (P := P) (k := k)).inv ≫
        (antiR2Equiv (P := P) (k := k)).hom ≫
        (e4 (P := P) (k := k)).iso.inv ≫
        (directR1Equiv (P := P) (k := k)).inv ≫
        (e0 (P := P) (k := k)).iso.inv).f w ()) = _
  simp_rw [mm8Loop_postR3]
  refine (sum_triple_bool _).trans ?_
  dsimp only [e3Vertex, Equiv.coe_fn_symm_mk]
  have hzero (u : (Bool × Bool) × Bool)
      (hw : (antiR2Equiv (P := P) (k := k)).hom.f u ((), false) = 0) :
      (mixedR3Equiv (P := P) (k := k)).hom.f ((false, false), true) (e3Vertex u) ≫
        (e3Block (P := P) (k := k) u).inv ≫
        (antiR2Equiv (P := P) (k := k)).hom.f u ((), false) ≫
        ((e4 (P := P) (k := k)).term ((), false)).iso.inv ≫
        (directR1Equiv (P := P) (k := k)).inv.f ((), false) ((), ()) ≫
        ((e0 (P := P) (k := k)).term ()).iso.inv = 0 := by
    rw [hw, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero]
  have hz1 := hzero ((false, false), false)
    (antiR2_f_zero ((false, false), false) false (by decide))
  have hz2 := hzero ((false, false), true)
    (antiR2_f_zero ((false, false), true) false (by decide))
  have hz3 := hzero ((false, true), true)
    (antiR2_f_zero ((false, true), true) false (by decide))
  have hz4 := hzero ((true, true), false)
    (antiR2_f_zero ((true, true), false) false (by decide))
  have hz5 := hzero ((true, false), true)
    (antiR2_f_zero ((true, false), true) false (by decide))
  have hz6 := hzero ((true, true), true)
    (antiR2_f_zero ((true, true), true) false (by decide))
  dsimp only [e3Vertex, Equiv.coe_fn_mk] at hz1 hz2 hz3 hz4 hz5 hz6
  have hadd : ∀ {α : Type} [AddCommMonoid α] {a1 a2 a3 a4 a5 a6 a7 a8 : α},
      a1 = 0 → a3 = 0 → a4 = 0 → a6 = 0 → a7 = 0 → a8 = 0 →
      a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 = a5 + a2 := by
    intro α _ a1 a2 a3 a4 a5 a6 a7 a8 h1 h3 h4 h6 h7 h8
    rw [h1, h3, h4, h6, h7, h8, zero_add, add_zero, add_zero, add_zero, add_zero, add_zero]
    exact add_comm _ _
  exact hadd hz1 hz2 hz3 hz4 hz5 hz6

private theorem mm8Loop_fromE2 :
    ((e2 (P := P) (k := k)).iso.hom ≫
      (mixedR3Equiv (P := P) (k := k)).hom ≫
      (e3Iso (P := P) (k := k)).inv ≫
      (antiR2Equiv (P := P) (k := k)).hom ≫
      (e4 (P := P) (k := k)).iso.inv ≫
      (directR1Equiv (P := P) (k := k)).inv ≫
      (e0 (P := P) (k := k)).iso.inv).f ((false, (false, ())), true) () =
      ((e2 (P := P) (k := k)).term ((false, (false, ())), true)).iso.hom ≫
      ((mixedR3Equiv (P := P) (k := k)).hom.f ((false, false), true) ((true, false), false) ≫
        (e3Block (P := P) (k := k) ((true, false), false)).inv ≫
        (antiR2Equiv (P := P) (k := k)).hom.f ((true, false), false) ((), false) ≫
        ((e4 (P := P) (k := k)).term ((), false)).iso.inv ≫
        (directR1Equiv (P := P) (k := k)).inv.f ((), false) ((), ()) ≫
        ((e0 (P := P) (k := k)).term ()).iso.inv +
      (mixedR3Equiv (P := P) (k := k)).hom.f ((false, false), true) ((false, false), true) ≫
        (e3Block (P := P) (k := k) ((false, true), false)).inv ≫
        (antiR2Equiv (P := P) (k := k)).hom.f ((false, true), false) ((), false) ≫
        ((e4 (P := P) (k := k)).term ((), false)).iso.inv ≫
        (directR1Equiv (P := P) (k := k)).inv.f ((), false) ((), ()) ≫
        ((e0 (P := P) (k := k)).term ()).iso.inv) := by
  refine (cubeRecut_comp_f (e2 (P := P) (k := k))
    ((mixedR3Equiv (P := P) (k := k)).hom ≫ (e3Iso (P := P) (k := k)).inv ≫
      (antiR2Equiv (P := P) (k := k)).hom ≫ (e4 (P := P) (k := k)).iso.inv ≫
      (directR1Equiv (P := P) (k := k)).inv ≫ (e0 (P := P) (k := k)).iso.inv)
    ((false, (false, ())), true) ()).trans ?_
  exact congrArg (((e2 (P := P) (k := k)).term ((false, (false, ())), true)).iso.hom ≫ ·)
    mm8Loop_fromR3

private theorem mm8Loop_fromMidR1 :
    ((middleR1Equiv (P := P) (k := k)).hom ≫
      (e2 (P := P) (k := k)).iso.hom ≫
      (mixedR3Equiv (P := P) (k := k)).hom ≫
      (e3Iso (P := P) (k := k)).inv ≫
      (antiR2Equiv (P := P) (k := k)).hom ≫
      (e4 (P := P) (k := k)).iso.inv ≫
      (directR1Equiv (P := P) (k := k)).inv ≫
      (e0 (P := P) (k := k)).iso.inv).f ((false, ((), ())), true) () =
      (middleR1Equiv (P := P) (k := k)).hom.f
        ((false, ((), ())), true) ((false, (false, ())), true) ≫
      ((e2 (P := P) (k := k)).term ((false, (false, ())), true)).iso.hom ≫
      ((mixedR3Equiv (P := P) (k := k)).hom.f ((false, false), true) ((true, false), false) ≫
        (e3Block (P := P) (k := k) ((true, false), false)).inv ≫
        (antiR2Equiv (P := P) (k := k)).hom.f ((true, false), false) ((), false) ≫
        ((e4 (P := P) (k := k)).term ((), false)).iso.inv ≫
        (directR1Equiv (P := P) (k := k)).inv.f ((), false) ((), ()) ≫
        ((e0 (P := P) (k := k)).term ()).iso.inv +
      (mixedR3Equiv (P := P) (k := k)).hom.f ((false, false), true) ((false, false), true) ≫
        (e3Block (P := P) (k := k) ((false, true), false)).inv ≫
        (antiR2Equiv (P := P) (k := k)).hom.f ((false, true), false) ((), false) ≫
        ((e4 (P := P) (k := k)).term ((), false)).iso.inv ≫
        (directR1Equiv (P := P) (k := k)).inv.f ((), false) ((), ()) ≫
        ((e0 (P := P) (k := k)).term ()).iso.inv) := by
  rw [Cx.comp_f, Mat_.comp_apply]
  refine (sum_fintype_eq _ (inferInstance : Fintype ((Bool × (Bool × Unit)) × Bool)) _).trans ?_
  refine (midR1Hom_sum_cancel (P := P) (k := k) (fun v =>
    ((e2 (P := P) (k := k)).iso.hom ≫ (mixedR3Equiv (P := P) (k := k)).hom ≫
      (e3Iso (P := P) (k := k)).inv ≫ (antiR2Equiv (P := P) (k := k)).hom ≫
      (e4 (P := P) (k := k)).iso.inv ≫ (directR1Equiv (P := P) (k := k)).inv ≫
      (e0 (P := P) (k := k)).iso.inv).f v ())).trans ?_
  exact congrArg ((middleR1Equiv (P := P) (k := k)).hom.f
    ((false, ((), ())), true) ((false, (false, ())), true) ≫ ·) mm8Loop_fromE2

private theorem mm8Loop_f_reduce :
    (mm8Loop (P := P) (k := k)).f () () =
      ((parallelR2Equiv (P := P) (k := k)).hom.f () (true, false) ≫
        (e1Block (P := P) (k := k) (true, false)).hom ≫
        (middleR1Equiv (P := P) (k := k)).hom.f
          ((false, ((), ())), true) ((false, (false, ())), true) ≫
        ((e2 (P := P) (k := k)).term ((false, (false, ())), true)).iso.hom ≫
        ((mixedR3Equiv (P := P) (k := k)).hom.f ((false, false), true) ((true, false), false) ≫
          (e3Block (P := P) (k := k) ((true, false), false)).inv ≫
          (antiR2Equiv (P := P) (k := k)).hom.f ((true, false), false) ((), false) ≫
          ((e4 (P := P) (k := k)).term ((), false)).iso.inv ≫
          (directR1Equiv (P := P) (k := k)).inv.f ((), false) ((), ()) ≫
          ((e0 (P := P) (k := k)).term ()).iso.inv +
        (mixedR3Equiv (P := P) (k := k)).hom.f ((false, false), true) ((false, false), true) ≫
          (e3Block (P := P) (k := k) ((false, true), false)).inv ≫
          (antiR2Equiv (P := P) (k := k)).hom.f ((false, true), false) ((), false) ≫
          ((e4 (P := P) (k := k)).term ((), false)).iso.inv ≫
          (directR1Equiv (P := P) (k := k)).inv.f ((), false) ((), ()) ≫
          ((e0 (P := P) (k := k)).term ()).iso.inv)) +
      ((parallelR2Equiv (P := P) (k := k)).hom.f () (false, true) ≫
        ((physicalTripleEquiv (P := P) (k := k)).hom ≫
          (directR1Equiv (P := P) (k := k)).inv ≫ (e0 (P := P) (k := k)).iso.inv).f
            (false, true) ()) := by
  have h0 : (mm8Loop (P := P) (k := k)).f () () =
      ∑ p : Bool × Bool, (parallelR2Equiv (P := P) (k := k)).hom.f () p ≫
        ((physicalTripleEquiv (P := P) (k := k)).hom ≫
          (directR1Equiv (P := P) (k := k)).inv ≫ (e0 (P := P) (k := k)).iso.inv).f p () := by
    change ((parallelR2Equiv (P := P) (k := k)).hom.f ≫
      ((physicalTripleEquiv (P := P) (k := k)).hom ≫
        (directR1Equiv (P := P) (k := k)).inv ≫ (e0 (P := P) (k := k)).iso.inv).f) () () = _
    rw [Mat_.comp_apply]
    rfl
  rw [h0, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have hff : (parallelR2Equiv (P := P) (k := k)).hom.f () (false, false) ≫
      ((physicalTripleEquiv (P := P) (k := k)).hom ≫
        (directR1Equiv (P := P) (k := k)).inv ≫ (e0 (P := P) (k := k)).iso.inv).f
          (false, false) () = 0 := by
    have h : (parallelR2Equiv (P := P) (k := k)).hom.f () (false, false) = 0 := by
      change (FoamCat.shiftFunctor P k Bool (-1)).map
        ((FoamCat.reglue (Equiv.swap false true)).map 0) = 0
      simp
    rw [h, Limits.zero_comp]
  have htt : (parallelR2Equiv (P := P) (k := k)).hom.f () (true, true) ≫
      ((physicalTripleEquiv (P := P) (k := k)).hom ≫
        (directR1Equiv (P := P) (k := k)).inv ≫ (e0 (P := P) (k := k)).iso.inv).f
          (true, true) () = 0 := by
    have h : (parallelR2Equiv (P := P) (k := k)).hom.f () (true, true) = 0 := by
      change (FoamCat.shiftFunctor P k Bool (-1)).map
        ((FoamCat.reglue (Equiv.swap false true)).map 0) = 0
      simp
    rw [h, Limits.zero_comp]
  have hsum : ((parallelR2Equiv (P := P) (k := k)).hom.f () (true, true) ≫
      ((physicalTripleEquiv (P := P) (k := k)).hom ≫
        (directR1Equiv (P := P) (k := k)).inv ≫ (e0 (P := P) (k := k)).iso.inv).f
          (true, true) () +
      (parallelR2Equiv (P := P) (k := k)).hom.f () (true, false) ≫
        ((physicalTripleEquiv (P := P) (k := k)).hom ≫
          (directR1Equiv (P := P) (k := k)).inv ≫ (e0 (P := P) (k := k)).iso.inv).f
            (true, false) ()) +
      ((parallelR2Equiv (P := P) (k := k)).hom.f () (false, true) ≫
        ((physicalTripleEquiv (P := P) (k := k)).hom ≫
          (directR1Equiv (P := P) (k := k)).inv ≫ (e0 (P := P) (k := k)).iso.inv).f
            (false, true) () +
      (parallelR2Equiv (P := P) (k := k)).hom.f () (false, false) ≫
        ((physicalTripleEquiv (P := P) (k := k)).hom ≫
          (directR1Equiv (P := P) (k := k)).inv ≫ (e0 (P := P) (k := k)).iso.inv).f
            (false, false) ()) =
      (parallelR2Equiv (P := P) (k := k)).hom.f () (true, false) ≫
        ((physicalTripleEquiv (P := P) (k := k)).hom ≫
          (directR1Equiv (P := P) (k := k)).inv ≫ (e0 (P := P) (k := k)).iso.inv).f
            (true, false) () +
      (parallelR2Equiv (P := P) (k := k)).hom.f () (false, true) ≫
        ((physicalTripleEquiv (P := P) (k := k)).hom ≫
          (directR1Equiv (P := P) (k := k)).inv ≫ (e0 (P := P) (k := k)).iso.inv).f
            (false, true) () := by
    rw [htt, hff, zero_add, add_zero]
  rw [hsum]
  refine congrArg (· + _) ?_
  refine congrArg ((parallelR2Equiv (P := P) (k := k)).hom.f () (true, false) ≫ ·) ?_
  have h1 : ((physicalTripleEquiv (P := P) (k := k)).hom ≫
      (directR1Equiv (P := P) (k := k)).inv ≫ (e0 (P := P) (k := k)).iso.inv) =
      (e1Iso (P := P) (k := k)).hom ≫
        (middleR1Equiv (P := P) (k := k)).hom ≫
          (e2 (P := P) (k := k)).iso.hom ≫
            ((mixedR3Equiv (P := P) (k := k)).hom ≫
              (e3Iso (P := P) (k := k)).inv ≫
              (antiR2Equiv (P := P) (k := k)).hom ≫
              (e4 (P := P) (k := k)).iso.inv ≫
              (directR1Equiv (P := P) (k := k)).inv ≫
              (e0 (P := P) (k := k)).iso.inv) := by
    simp only [physicalTripleEquiv, Cx.HEquiv.trans, Cx.HEquiv.ofIso, Iso.symm_hom, Category.assoc]
  rw [h1, Cx.comp_f, Mat_.comp_apply, e1_comp_row (true, false)]
  refine congrArg ((e1Block (P := P) (k := k) (true, false)).hom ≫ ·) ?_
  dsimp only [e1Vertex, Equiv.coe_fn_mk]
  exact mm8Loop_fromMidR1

/-- Evaluating the 5-step MM8 loop on the opposite-pigment state gives exact `+1`. -/
theorem mm8Loop_opp_coeff :
    FoamCat.movieCoefficient () () oppBase oppBase (mm8Loop (P := P) (k := k)) = 1 := by
  change ((mm8Loop (P := P) (k := k)).f () ()).val oppBase oppBase = 1
  rw [mm8Loop_f_reduce, FoamCat.add_val, Matrix.add_apply]
  have h2 : ((parallelR2Equiv (P := P) (k := k)).hom.f () (false, true) ≫
      ((physicalTripleEquiv (P := P) (k := k)).hom ≫
        (directR1Equiv (P := P) (k := k)).inv ≫ (e0 (P := P) (k := k)).iso.inv).f
          (false, true) ()).val oppBase oppBase = 0 := by
    rw [FoamCat.comp_val]
    exact matrix_mul_zero_row _ _ oppBase oppBase parallelInsert_opp_zero
  rw [h2, add_zero]
  simp only [FoamCat.comp_val]
  rw [matrix_mul_row _ _ oppBase (FoamCat.RII.expandC oppBase) oppBase 1
    parallelInsert_opp_surv, one_mul]
  rw [matrix_mul_row _ _ (FoamCat.RII.expandC oppBase)
    (extendE1 (FoamCat.RII.expandC oppBase)) oppBase 1 e1_opp_entry, one_mul]
  rw [matrix_mul_row _ _ (extendE1 (FoamCat.RII.expandC oppBase))
    midCurlOppState oppBase (P.r true : R) middleR1_opp_entry]
  rw [matrix_mul_row _ _ midCurlOppState
    (orientedState ![true, true, false]) oppBase 1 e2_opp_entry, one_mul]
  rw [FoamCat.add_val, Matrix.add_apply]
  have hfft : ((mixedR3Equiv (P := P) (k := k)).hom.f
        ((false, false), true) ((false, false), true) ≫
      (e3Block (P := P) (k := k) ((false, true), false)).inv ≫
      (antiR2Equiv (P := P) (k := k)).hom.f ((false, true), false) ((), false) ≫
      ((e4 (P := P) (k := k)).term ((), false)).iso.inv ≫
      (directR1Equiv (P := P) (k := k)).inv.f ((), false) ((), ()) ≫
      ((e0 (P := P) (k := k)).term ()).iso.inv).val
        (orientedState ![true, true, false]) oppBase = 0 := by
    rw [FoamCat.comp_val]
    exact matrix_mul_zero_row _ _ (orientedState ![true, true, false]) oppBase
      mixedR3_opp_fft_zero
  rw [hfft, add_zero]
  simp only [FoamCat.comp_val]
  rw [matrix_mul_row _ _ (orientedState ![true, true, false])
    (orientedState ![true, true, false]) oppBase 1 mixedR3_opp_oriented, one_mul]
  rw [matrix_mul_row _ _ (orientedState ![true, true, false])
    antiBigonOppState oppBase 1 e3_opp_inv_entry, one_mul]
  rw [matrix_mul_row _ _ antiBigonOppState
    antiStrandOppState oppBase ((((P.r true)⁻¹ : Rˣ) : R) * (P.r false : R)) antiR2_opp_entry]
  rw [matrix_mul_row _ _ antiStrandOppState
    directCurlOppState oppBase 1 e4_opp_inv_entry, one_mul]
  rw [matrix_mul_row _ _ directCurlOppState
    (extendE0 oppBase) oppBase (((P.r false)⁻¹ : Rˣ) : R) directR1_inv_opp_entry]
  have he0 : ((e0 (P := P) (k := k)).term ()).iso.inv.val (extendE0 oppBase) oppBase = 1 := by
    change (e0Program (P := P) (k := k)).iso.inv.val (extendE0 oppBase) oppBase = 1
    rw [e0Program_inv_val]
    simp [Web.chi]
  rw [he0, mul_one]
  calc (P.r true : R) * ((((P.r true)⁻¹ : Rˣ) : R) * (P.r false : R) * (((P.r false)⁻¹ : Rˣ) : R))
      = ((P.r true : R) * (((P.r true)⁻¹ : Rˣ) : R)) *
          ((P.r false : R) * (((P.r false)⁻¹ : Rˣ) : R)) := by ring
    _ = 1 * 1 := by rw [Units.mul_inv, Units.mul_inv]
    _ = 1 := one_mul 1

/-! ### Matching Hom bound and exact MM8 phase agreement -/

/-- Every degree-zero endomorphism of `e0SrcObj` is a `k`-scalar multiple of the identity. -/
theorem e0SrcObj_scalar (f : e0SrcObj (P := P) (k := k) ⟶ e0SrcObj) :
    ∃ c : k, f = c • 𝟙 e0SrcObj := by
  have hweb : e0SrcWeb = MatchingModel.web (1 : Equiv.Perm Bool) := by
    apply Web.ext
    · apply Equiv.ext
      intro x
      exact (e0SrcWeb_next x).trans rfl
    · rfl
  have hf : IsFoam P k (MatchingModel.web (1 : Equiv.Perm Bool))
      (MatchingModel.web (1 : Equiv.Perm Bool)) 0 f.val := by
    rw [← hweb]
    exact f.property.of_eq (sub_self _)
  obtain ⟨c, hc⟩ := MatchingModel.degree_zero_matching_span (1 : Equiv.Perm Bool) hf
  refine ⟨c, FoamCat.hom_ext ?_⟩
  rw [hc, FoamCat.smul_val, FoamCat.id_val]
  exact congrArg (c • Web.proj ·) hweb.symm

/-- The closed 5-step MM8 pentagon loop is literally the identity on `baseComplex`. -/
theorem mm8Loop_eq_id : mm8Loop (P := P) (k := k) = 𝟙 baseComplex := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun () () => ?_
  rw [Cx.id_f, Mat_.id_apply_self]
  let g : e0SrcObj (P := P) (k := k) ⟶ e0SrcObj :=
    eqToHom (base_vertex_eq (P := P) (k := k)).symm ≫
      (mm8Loop (P := P) (k := k)).f () () ≫ eqToHom base_vertex_eq
  obtain ⟨c, hc⟩ := e0SrcObj_scalar g
  have hgval : g.val oppBase oppBase = 1 :=
    (val_eq_transport (base_vertex_eq (P := P) (k := k)) base_vertex_eq
      ((mm8Loop (P := P) (k := k)).f () ()) oppBase oppBase oppBase oppBase
      HEq.rfl HEq.rfl).symm.trans mm8Loop_opp_coeff
  have hcalg : algebraMap k R c = 1 := by
    have h := congrArg (fun f : e0SrcObj (P := P) (k := k) ⟶ e0SrcObj =>
      f.val oppBase oppBase) hc
    have ha : e0SrcWeb.Adm oppBase := fun p hp => (hp ⟨p, rfl⟩).elim
    simpa only [e0SrcObj, hgval, FoamCat.smul_val, FoamCat.id_val, Matrix.smul_apply,
      Algebra.smul_def, Web.proj_apply_self, Web.chi_pos ha, mul_one] using h.symm
  have hgid : g = 𝟙 e0SrcObj := by
    apply FoamCat.hom_ext
    rw [hc, FoamCat.smul_val]
    ext σ τ
    simp only [Matrix.smul_apply, Algebra.smul_def, hcalg, one_mul]
  have hf := congrArg (fun u : e0SrcObj (P := P) (k := k) ⟶ e0SrcObj =>
    eqToHom (base_vertex_eq (P := P) (k := k)) ≫ u ≫ eqToHom base_vertex_eq.symm) hgid
  simpa only [g, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id, eqToHom_trans] using hf

/-- Exact `+1` loop coefficient on every boundary colouring of the two-strand base. -/
theorem mm8Loop_coefficient (σ : Bool → Bool) :
    FoamCat.movieCoefficient () () σ σ (mm8Loop (P := P) (k := k)) = 1 := by
  rw [mm8Loop_eq_id]
  unfold FoamCat.movieCoefficient
  rw [Cx.id_f, Mat_.id_apply_self]
  have htr : Subtype.val (𝟙 ((baseComplex (P := P) (k := k)).X.X ())) σ σ =
      Subtype.val (𝟙 (e0SrcObj (P := P) (k := k))) σ σ :=
    (val_eq_transport (base_vertex_eq (P := P) (k := k)) base_vertex_eq
      (𝟙 ((baseComplex (P := P) (k := k)).X.X ())) σ σ σ σ HEq.rfl HEq.rfl).trans (by simp)
  have ha : (e0SrcObj (P := P) (k := k)).web.Adm σ := fun p hp => (hp ⟨p, rfl⟩).elim
  rw [htr, FoamCat.id_val, Web.proj_apply_self, Web.chi_pos ha]

/-- Exact chain-homotopy agreement between the multi-step and direct MM8 clips from the strand. -/
theorem tripleFromStrand_homotopic_direct :
    Cx.Homotopic (tripleFromStrand (P := P) (k := k)).hom directFromStrand.hom := by
  have hloop : (tripleFromStrand (P := P) (k := k)).hom ≫ directFromStrand.inv =
      𝟙 ((directContext (P := P) (k := k)).plug negativeStrand).complex := by
    have h : e0.iso.hom ≫ (tripleFromStrand (P := P) (k := k)).hom ≫
        directFromStrand.inv ≫ e0.iso.inv = 𝟙 baseComplex := by
      simpa only [tripleFromStrand, directFromStrand, mm8Loop, Cx.HEquiv.trans, Cx.HEquiv.ofIso,
        Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc] using mm8Loop_eq_id (P := P) (k := k)
    apply (cancel_epi e0.iso.hom).mp
    apply (cancel_mono e0.iso.inv).mp
    simpa only [Category.assoc, Category.id_comp, Iso.hom_inv_id] using h
  have h1 : Cx.Homotopic
      ((tripleFromStrand (P := P) (k := k)).hom ≫ directFromStrand.inv ≫ directFromStrand.hom)
      ((tripleFromStrand (P := P) (k := k)).hom ≫ 𝟙 _) :=
    directFromStrand.inv_hom.comp_right tripleFromStrand.hom
  rw [← Category.assoc, hloop, Category.id_comp, Category.comp_id] at h1
  exact h1.symm

/-- Literal chain-map equality `tripleFromStrand.hom = directFromStrand.hom` (ETW Lemma 4.14). -/
theorem tripleFromStrand_eq_direct :
    (tripleFromStrand (P := P) (k := k)).hom = directFromStrand.hom := by
  obtain ⟨H⟩ := tripleFromStrand_homotopic_direct (P := P) (k := k)
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun p q => ?_
  have h0 := congrFun (congrFun H.eq p) q
  have hdsrc : ∀ t, ((directContext (P := P) (k := k)).plug negativeStrand).complex.d p t = 0 := by
    intro ⟨⟨⟩, ⟨⟩⟩
    rcases p with ⟨⟨⟩, ⟨⟩⟩
    exact Classical.byContradiction fun h => (by decide : (0 : ℤ) ≠ 0 + 1)
      (((directContext (P := P) (k := k)).plug negativeStrand).complex.d_deg _ _ h)
  have hhzero : ∀ t, H.h p t = 0 := by
    intro ⟨⟨⟩, b⟩
    rcases p with ⟨⟨⟩, ⟨⟩⟩
    exact Classical.byContradiction fun h => by
      have hd := H.deg ((), ()) ((), b) h
      cases b
      · exact (by decide : (0 : ℤ) ≠ 0 + -1) hd
      · exact (by decide : (1 : ℤ) ≠ 0 + -1) hd
  rw [h0, Mat_.add_apply, Mat_.add_apply, Mat_.comp_apply, Mat_.comp_apply]
  simp [hdsrc, hhzero]

/-- Surviving state on `directContext(negativeCurl)` at `((), false)` for boundary `(s, t)`. -/
def directCurlState (s t : Bool) : Unit ⊕ Bool → Bool
  | .inl () => s
  | .inr b => MM7Recut.curlState t (!t) b

/-- Source state on `directContext(negativeStrand)` for boundary `(s, t)`. -/
def directStrandState (s t : Bool) : Unit ⊕ Bool → Bool
  | .inl () => s
  | .inr _ => t

/-- Both sides agree with exact coefficient `r_{!t}` on every boundary colouring `(s, t)`. -/
theorem direct_vs_triple_coefficients (s t : Bool) :
    FoamCat.movieCoefficient ((), ()) ((), false) (directStrandState s t) (directCurlState s t)
        (directFromStrand (P := P) (k := k)).hom = (P.r (!t) : R) ∧
    FoamCat.movieCoefficient ((), ()) ((), false) (directStrandState s t) (directCurlState s t)
        (tripleFromStrand (P := P) (k := k)).hom = (P.r (!t) : R) := by
  have hdirect :
      FoamCat.movieCoefficient ((), ()) ((), false) (directStrandState s t) (directCurlState s t)
        (directFromStrand (P := P) (k := k)).hom = (P.r (!t) : R) := by
    unfold FoamCat.movieCoefficient
    have hmap : (directFromStrand (P := P) (k := k)).hom.f ((), ()) ((), false) =
        (FoamCat.reindex directEmb).map (FoamCat.tensor.map
          (𝟙 (straightWire (P := P) (k := k))) FoamCat.negativeCurlInclusionFoam) := by
      change (FoamCat.reindex directEmb).map (FoamCat.tensor.map
        ((𝟙 (Cx.single (straightWire (P := P) (k := k)) 0).X) () ())
        ((FoamCat.negativeCurlInclusion (P := P) (k := k)).f () false)) = _
      rw [Mat_.id_apply_self]
      rfl
    rw [hmap, reindex_map_val, tensor_map_val, FoamCat.id_val]
    change (e0TgtWeb.proj ⬝ Web.tmul (straightWire (P := P) (k := k)).web.proj
      (FoamCat.negativeCurlInclusionFoam (P := P) (k := k)).val)
        (directStrandState s t) (directCurlState s t) = (P.r (!t) : R)
    simp only [Web.proj, Matrix.diagonal_mul, Web.tmul, Matrix.diagonal_apply]
    have ha : e0TgtWeb.Adm (directStrandState s t) := by
      have h : directStrandState s t = extendE0 (fun b => if b then t else s) := by
        funext x; rcases x with ⟨⟩ | (_ | _) <;> rfl
      rw [h, ← e0_web, Web.relabel_adm, Web.subdivide_adm]
      have h1 : (extendE0 (fun b => if b then t else s) ∘ e0Labels) ∘ some =
          fun b => if b then t else s := by
        funext b; cases b <;> rfl
      rw [h1]
      exact ⟨fun p hp => (hp ⟨p, rfl⟩).elim, rfl⟩
    have hsw : (straightWire (P := P) (k := k)).web.Adm (directCurlState s t ∘ Sum.inl) :=
      fun _ _ => rfl
    have hL : directStrandState s t ∘ Sum.inl = directCurlState s t ∘ Sum.inl := by
      funext u; cases u; rfl
    have hR1 : directStrandState s t ∘ Sum.inr = fun _ => t := rfl
    have hR2 : directCurlState s t ∘ Sum.inr = MM7Recut.curlState t (!t) := rfl
    rw [hR1, hR2]
    erw [MM7Recut.negativeInsertion_val t]
    simp [ha, hL, hsw, Web.chi]
  exact ⟨hdirect, by rw [tripleFromStrand_eq_direct]; exact hdirect⟩

/-- Physical `s < 0` vs `s > 0` MM8 readings are chain homotopic with phase `+1`. -/
theorem physical_homotopic :
    Cx.Homotopic (physicalDirectEquiv (P := P) (k := k)).hom physicalTripleEquiv.hom := by
  have hcomp : (parallelR2Equiv (P := P) (k := k)).hom ≫ physicalDirectEquiv.hom =
      parallelR2Equiv.hom ≫ physicalTripleEquiv.hom := by
    have hpp : (parallelR2Equiv (P := P) (k := k)).hom ≫ parallelR2Equiv.inv = 𝟙 baseComplex := by
      change (FoamCat.shiftCx (-1)).map ((parallelContext (P := P) (k := k)).map
        (X := r2Strands) (Y := r2Strands)
        ((FoamCat.RII.Parallel.inclusion (P := P) (k := k)) ≫
          (FoamCat.RII.Parallel.projection (P := P) (k := k)))) = 𝟙 baseComplex
      rw [FoamCat.RII.Parallel.inclusion_projection]
      erw [DiagramContext.map_id, CategoryTheory.Functor.map_id]
    have htd : e0.iso.hom ≫ (directFromStrand (P := P) (k := k)).hom =
        parallelR2Equiv.hom ≫ physicalTripleEquiv.hom := by
      rw [← tripleFromStrand_eq_direct]
      simp [tripleFromStrand, Cx.HEquiv.trans, Cx.HEquiv.ofIso, Category.assoc]
    calc (parallelR2Equiv (P := P) (k := k)).hom ≫ physicalDirectEquiv.hom
        = (parallelR2Equiv.hom ≫ parallelR2Equiv.inv) ≫ e0.iso.hom ≫ directFromStrand.hom := by
            simp [physicalDirectEquiv, directFromStrand, Cx.HEquiv.trans, Cx.HEquiv.ofIso,
              Cx.HEquiv.symm, Category.assoc]
      _ = e0.iso.hom ≫ directFromStrand.hom := by rw [hpp, Category.id_comp]
      _ = parallelR2Equiv.hom ≫ physicalTripleEquiv.hom := htd
  have h1 : Cx.Homotopic
      (((parallelR2Equiv (P := P) (k := k)).inv ≫ parallelR2Equiv.hom) ≫ physicalDirectEquiv.hom)
      (𝟙 _ ≫ physicalDirectEquiv.hom) :=
    parallelR2Equiv.inv_hom.comp_left physicalDirectEquiv.hom
  have h2 : Cx.Homotopic
      (((parallelR2Equiv (P := P) (k := k)).inv ≫ parallelR2Equiv.hom) ≫ physicalTripleEquiv.hom)
      (𝟙 _ ≫ physicalTripleEquiv.hom) :=
    parallelR2Equiv.inv_hom.comp_left physicalTripleEquiv.hom
  rw [Category.assoc, Category.id_comp] at h1 h2
  rw [hcomp] at h1
  exact h1.symm.trans h2

/-- Reverse physical `s < 0` vs `s > 0` MM8 readings are also chain homotopic with phase `+1`. -/
theorem physical_inv_homotopic :
    Cx.Homotopic (physicalDirectEquiv (P := P) (k := k)).inv physicalTripleEquiv.inv := by
  have h1 : Cx.Homotopic
      (((physicalDirectEquiv (P := P) (k := k)).inv ≫ physicalDirectEquiv.hom) ≫
        physicalTripleEquiv.inv)
      (𝟙 _ ≫ physicalTripleEquiv.inv) :=
    physicalDirectEquiv.inv_hom.comp_left physicalTripleEquiv.inv
  have h2 : Cx.Homotopic
      ((physicalDirectEquiv (P := P) (k := k)).inv ≫ physicalDirectEquiv.hom ≫
        physicalTripleEquiv.inv)
      (physicalDirectEquiv.inv ≫ physicalTripleEquiv.hom ≫ physicalTripleEquiv.inv) :=
    (physical_homotopic.comp_left physicalTripleEquiv.inv).comp_right physicalDirectEquiv.inv
  have h3 : Cx.Homotopic
      ((physicalDirectEquiv (P := P) (k := k)).inv ≫ physicalTripleEquiv.hom ≫
        physicalTripleEquiv.inv)
      (physicalDirectEquiv.inv ≫ 𝟙 _) :=
    physicalTripleEquiv.hom_inv.comp_right physicalDirectEquiv.inv
  rw [Category.assoc, Category.id_comp] at h1
  rw [Category.comp_id] at h3
  exact h3.symm.trans (h2.symm.trans h1)

/-- Exact signed evaluator comparison in the common strand-to-curl chart (`Eq`, phase `+1`). -/
theorem signedEvaluator_strand_eq :
    Movie.SignedEvaluatorComparison (Iso.refl _) (Iso.refl _)
      (directFromStrand (P := P) (k := k)).hom tripleFromStrand.hom
      directFromStrand.hom directFromStrand.hom Eq where
  left := by simp
  right := by simpa using tripleFromStrand_eq_direct (P := P) (k := k)

/-- Signed evaluator comparison in the physical `s < 0` vs `s > 0` chart (`Cx.Homotopic`, `+1`). -/
theorem signedEvaluator_physical_homotopic :
    Movie.SignedEvaluatorComparison (Iso.refl _) (Iso.refl _)
      (physicalDirectEquiv (P := P) (k := k)).hom physicalTripleEquiv.hom
      physicalDirectEquiv.hom physicalDirectEquiv.hom Cx.Homotopic where
  left := Cx.Homotopic.of_eq (by simp)
  right := by simpa using (physical_homotopic (P := P) (k := k)).symm

end ExoticS4.Gl2.Tangle.MovieMove.MM8
