/- Eight-vertex cube recuts e2 and e3 for MM8 (Bar-Natan Fig. 12; ETW Lemma 4.14). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM8Recut

/-!
# The two three-crossing MM8 cube recuts (`e2` and `e3`)

* `e2Iso` identifies `middleR1Context.plug negativeCurl` (`2-`, negative curl, `2+`)
  with `closeZeroContext.plug (rightSigned true false false)` (`2- 1- 2+` with cut `0`
  closed), via two fixed subdivisions and zero Koszul sign.
* `e3Iso` identifies `antiR2Context.plug antiparallelBigon` (`(1+, 1-)` antiparallel
  bigon beside `2-`) with `closeZeroContext.plug (leftSigned true false false)`
  (`1+ 2- 1-` with cut `0` closed), via three subdivisions and the Koszul braiding
  sign `(-1)^(j && l)`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.MovieTool.MM8Recut

open CategoryTheory Equiv ReidemeisterDiagram ReidemeisterThree R3Input
open scoped Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Differential of a stacked three-strand diagram. -/
theorem stack3_d_apply (U V : Diagram P k (Fin 3))
    (u u' : U.complex.X.ι) (v v' : V.complex.X.ι) :
    (stack U V).complex.d (u, v) (u', v') =
      (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue (Equiv.sumComm (Fin 3) (Fin 3))).map
        (FoamCat.tensor.map (U.complex.d u u') ((𝟙 V.complex.X) v v') +
          FoamCat.tensor.map (U.complex.sgn u u') (V.complex.d v v'))) := rfl

/-- Admissibility of a closed three-strand resolution web via its successor table. -/
theorem closedRes_adm_iff (w a b c : Bool) (τ : Arcs → Bool) :
    ((resolution w a b c).reindex closeZeroEmb).Adm τ ↔
      ∀ x : Arcs, x ≠ .inr 2 → x ≠ .inl (.inl 1) → τ (successor w a b c x) = τ x := by
  constructor
  · intro h x hx2 hx1
    have hm : x ∉ Set.range ((resolution w a b c).reindex closeZeroEmb).out := by
      rintro ⟨d, hd⟩
      cases d
      · exact hx2 hd.symm
      · exact hx1 hd.symm
    simpa [resolution_next] using h x hm
  · intro h x hx
    rw [Web.reindex_next, resolution_next]
    refine h x (fun h2 => hx ⟨false, h2.symm⟩) (fun h1 => hx ⟨true, h1.symm⟩)

private theorem adm_of_reindex {C D E : Type} {W : Web C E} {emb : D ↪ C} {σ : E → Bool}
    (h : (W.reindex emb).Adm σ) : W.Adm σ :=
  fun x hx => h x fun ⟨d, hd⟩ => hx ⟨emb d, hd⟩

private theorem adm_of_reglue {C E : Type} {W : Web C E} {p : Equiv.Perm C} {σ : E → Bool}
    (h : (W.reglue p).Adm σ) : W.Adm σ :=
  (Web.reglue_adm p).mp h

private theorem rrt_web_adm_lr {C D E F : Type} {U : Web C E} {V : Web C F}
    {p : Equiv.Perm (C ⊕ C)} {emb : D ↪ C ⊕ C} {σ : E ⊕ F → Bool}
    (h : (((U.tensor V).reglue p).reindex emb).Adm σ) :
    U.Adm (σ ∘ Sum.inl) ∧ V.Adm (σ ∘ Sum.inr) :=
  Web.tensor_adm.mp (adm_of_reglue (adm_of_reindex h))

private theorem rt_web_adm_lr {C₁ C₂ D E F : Type} {U : Web C₁ E} {V : Web C₂ F}
    {emb : D ↪ C₁ ⊕ C₂} {σ : E ⊕ F → Bool}
    (h : ((U.tensor V).reindex emb).Adm σ) :
    U.Adm (σ ∘ Sum.inl) ∧ V.Adm (σ ∘ Sum.inr) :=
  Web.tensor_adm.mp (adm_of_reindex h)

private theorem rrt_obj_adm_lr {C D : Type} {A B : FoamCat P k C}
    (p : Equiv.Perm (C ⊕ C)) (emb : D ↪ C ⊕ C) {σ : A.E ⊕ B.E → Bool}
    (h : ((FoamCat.reindex emb).obj ((FoamCat.reglue p).obj
      (FoamCat.tensor.obj A B))).web.Adm σ) :
    A.web.Adm (σ ∘ Sum.inl) ∧ B.web.Adm (σ ∘ Sum.inr) :=
  Web.tensor_adm.mp (adm_of_reglue (adm_of_reindex h))

private theorem rt_obj_adm_lr {C₁ C₂ D : Type} {A : FoamCat P k C₁} {B : FoamCat P k C₂}
    (emb : D ↪ C₁ ⊕ C₂) {σ : A.E ⊕ B.E → Bool}
    (h : ((FoamCat.reindex emb).obj (FoamCat.tensor.obj A B)).web.Adm σ) :
    A.web.Adm (σ ∘ Sum.inl) ∧ B.web.Adm (σ ∘ Sum.inr) :=
  Web.tensor_adm.mp (adm_of_reindex h)

private theorem reindex_obj_adm {C D : Type} {A : FoamCat P k C}
    (emb : D ↪ C) {σ : A.E → Bool}
    (h : ((FoamCat.reindex emb).obj A).web.Adm σ) : A.web.Adm σ :=
  adm_of_reindex h

private theorem reindex_map_val {C D : Type} (emb : D ↪ C) {X Y : FoamCat P k C} (f : X ⟶ Y) :
    ((FoamCat.reindex emb).map f).val = ((FoamCat.reindex emb).obj X).web.proj ⬝ f.val := rfl

private theorem reglue_map_val {C : Type} (p : Equiv.Perm C) {X Y : FoamCat P k C} (f : X ⟶ Y) :
    ((FoamCat.reglue p).map f).val = f.val := rfl

private theorem tensor_map_val {C D : Type} {X X' : FoamCat P k C} {Y Y' : FoamCat P k D}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (FoamCat.tensor.map f g).val = Web.tmul f.val g.val := rfl

omit [Invertible (2 : R)] in
private theorem tmul_apply {E E' F F' : Type} (M : Matrix (E → Bool) (E' → Bool) R)
    (N : Matrix (F → Bool) (F' → Bool) R) (σ : E ⊕ F → Bool) (τ : E' ⊕ F' → Bool) :
    Web.tmul M N σ τ = M (σ ∘ Sum.inl) (τ ∘ Sum.inl) * N (σ ∘ Sum.inr) (τ ∘ Sum.inr) := rfl

private theorem sum_funext {E F : Type} {σ τ : E ⊕ F → Bool}
    (hl : σ ∘ Sum.inl = τ ∘ Sum.inl) (hr : σ ∘ Sum.inr = τ ∘ Sum.inr) : σ = τ :=
  funext fun x => match x with | .inl a => congrFun hl a | .inr b => congrFun hr b

private theorem rrt_map_left_val {C D : Type} {A A' : FoamCat P k C} {B : FoamCat P k C}
    (p : Equiv.Perm (C ⊕ C)) (emb : D ↪ C ⊕ C) (f : A ⟶ A')
    (σ : A.E ⊕ B.E → Bool) (τ : A'.E ⊕ B.E → Bool) :
    ((FoamCat.reindex emb).map ((FoamCat.reglue p).map (FoamCat.tensor.map f (𝟙 B)))).val σ τ =
      Web.chi (((FoamCat.reindex emb).obj ((FoamCat.reglue p).obj
        (FoamCat.tensor.obj A B))).web.Adm σ) *
        (f.val (σ ∘ Sum.inl) (τ ∘ Sum.inl) * Web.chi (σ ∘ Sum.inr = τ ∘ Sum.inr)) := by
  rw [reindex_map_val, reglue_map_val, tensor_map_val, FoamCat.id_val, Web.proj,
    Matrix.diagonal_mul, tmul_apply]
  by_cases ha : ((FoamCat.reindex emb).obj ((FoamCat.reglue p).obj
      (FoamCat.tensor.obj A B))).web.Adm σ
  · have hB := (rrt_obj_adm_lr p emb ha).2
    by_cases hr : σ ∘ Sum.inr = τ ∘ Sum.inr
    · rw [hr] at hB
      simp [Web.proj, hr, hB, ha, Web.chi]
    · simp [Web.proj, hr, Web.chi]
  · simp [ha, Web.chi]

private theorem rrt_map_right_val {C D : Type} {A : FoamCat P k C} {B B' : FoamCat P k C}
    (p : Equiv.Perm (C ⊕ C)) (emb : D ↪ C ⊕ C) (g : B ⟶ B')
    (σ : A.E ⊕ B.E → Bool) (τ : A.E ⊕ B'.E → Bool) :
    ((FoamCat.reindex emb).map ((FoamCat.reglue p).map (FoamCat.tensor.map (𝟙 A) g))).val σ τ =
      Web.chi (((FoamCat.reindex emb).obj ((FoamCat.reglue p).obj
        (FoamCat.tensor.obj A B))).web.Adm σ) *
        (Web.chi (σ ∘ Sum.inl = τ ∘ Sum.inl) * g.val (σ ∘ Sum.inr) (τ ∘ Sum.inr)) := by
  rw [reindex_map_val, reglue_map_val, tensor_map_val, FoamCat.id_val, Web.proj,
    Matrix.diagonal_mul, tmul_apply]
  by_cases ha : ((FoamCat.reindex emb).obj ((FoamCat.reglue p).obj
      (FoamCat.tensor.obj A B))).web.Adm σ
  · have hA := (rrt_obj_adm_lr p emb ha).1
    by_cases hl : σ ∘ Sum.inl = τ ∘ Sum.inl
    · rw [hl] at hA
      simp [Web.proj, hl, hA, ha, Web.chi]
    · simp [Web.proj, hl, Web.chi]
  · simp [ha, Web.chi]

private theorem rrt_map_neg_right_val {C D : Type} {A : FoamCat P k C} {B B' : FoamCat P k C}
    (p : Equiv.Perm (C ⊕ C)) (emb : D ↪ C ⊕ C) (g : B ⟶ B')
    (σ : A.E ⊕ B.E → Bool) (τ : A.E ⊕ B'.E → Bool) :
    ((FoamCat.reindex emb).map ((FoamCat.reglue p).map (FoamCat.tensor.map (-𝟙 A) g))).val σ τ =
      -(Web.chi (((FoamCat.reindex emb).obj ((FoamCat.reglue p).obj
        (FoamCat.tensor.obj A B))).web.Adm σ) *
        (Web.chi (σ ∘ Sum.inl = τ ∘ Sum.inl) * g.val (σ ∘ Sum.inr) (τ ∘ Sum.inr))) := by
  rw [Pairing.map_neg_left, Functor.map_neg, Functor.map_neg, FoamCat.neg_val, Matrix.neg_apply,
    rrt_map_right_val]

private theorem rt_map_left_val {C₁ C₂ D : Type} {A A' : FoamCat P k C₁} {B : FoamCat P k C₂}
    (emb : D ↪ C₁ ⊕ C₂) (f : A ⟶ A') (σ : A.E ⊕ B.E → Bool) (τ : A'.E ⊕ B.E → Bool) :
    ((FoamCat.reindex emb).map (FoamCat.tensor.map f (𝟙 B))).val σ τ =
      Web.chi (((FoamCat.reindex emb).obj (FoamCat.tensor.obj A B)).web.Adm σ) *
        (f.val (σ ∘ Sum.inl) (τ ∘ Sum.inl) * Web.chi (σ ∘ Sum.inr = τ ∘ Sum.inr)) := by
  rw [reindex_map_val, tensor_map_val, FoamCat.id_val, Web.proj, Matrix.diagonal_mul, tmul_apply]
  by_cases ha : ((FoamCat.reindex emb).obj (FoamCat.tensor.obj A B)).web.Adm σ
  · have hB := (rt_obj_adm_lr emb ha).2
    by_cases hr : σ ∘ Sum.inr = τ ∘ Sum.inr
    · rw [hr] at hB
      simp [Web.proj, hr, hB, ha, Web.chi]
    · simp [Web.proj, hr, Web.chi]
  · simp [ha, Web.chi]

private theorem reindex_map_entry {C D : Type} {A A' : FoamCat P k C}
    (emb : D ↪ C) (f : A ⟶ A') (σ : A.E → Bool) (τ : A'.E → Bool) :
    ((FoamCat.reindex emb).map f).val σ τ =
      Web.chi (((FoamCat.reindex emb).obj A).web.Adm σ) * f.val σ τ := by
  rw [reindex_map_val, Web.proj, Matrix.diagonal_mul]

private theorem identify_then_cancel {C : Type} {X Y X' Y' : FoamCat P k C}
    (hX : X = X') (hY : Y = Y') (r : FoamCat.WebRecut X' Y') :
    eqToHom hX.symm ≫ ((FoamCat.WebRecut.identify hX).then
      (r.then (FoamCat.WebRecut.identify hY.symm))).iso.hom ≫ eqToHom hY = r.iso.hom := by
  cases hX; cases hY; simp [FoamCat.WebRecut.iso]

private theorem cancel_eqToHom_square {C : Type _} [Category C]
    {X Y X' Y' A B A' B' : C} (hX : X = X') (hY : Y = Y') (hA : A = A') (hB : B = B')
    {f : X ⟶ Y} {g : A ⟶ B} {u : X ⟶ A} {v : Y ⟶ B}
    (h : (eqToHom hX.symm ≫ f ≫ eqToHom hY) ≫ (eqToHom hY.symm ≫ v ≫ eqToHom hB) =
      (eqToHom hX.symm ≫ u ≫ eqToHom hA) ≫ (eqToHom hA.symm ≫ g ≫ eqToHom hB)) :
    f ≫ v = u ≫ g := by
  cases hX; cases hY; cases hA; cases hB; simpa using h

private theorem diagram_eq_transport_d {C : Type} {D₁ D₂ : Diagram P k C} (hD : D₁ = D₂)
    {u v : D₁.complex.X.ι} {u' v' : D₂.complex.X.ι}
    (hu : HEq u u') (hv : HEq v v')
    {X Y : FoamCat P k C}
    (hX : D₁.complex.X.X u = X) (hY : D₁.complex.X.X v = Y)
    (hX' : D₂.complex.X.X u' = X) (hY' : D₂.complex.X.X v' = Y) :
    (eqToHom hX.symm ≫ D₁.complex.d u v ≫ eqToHom hY).val =
      (eqToHom hX'.symm ≫ D₂.complex.d u' v' ≫ eqToHom hY').val := by
  cases hD; cases hu; cases hv; rfl

private theorem stack2_obj_eq (U V : Diagram P k Bool) {u : U.complex.X.ι} {v : V.complex.X.ι} :
    (stack2 U V).complex.X.X (u, v) =
      (FoamCat.reindex stack2Boundary).obj ((FoamCat.reglue (Equiv.sumComm Bool Bool)).obj
        (FoamCat.tensor.obj (U.complex.X.X u) (V.complex.X.X v))) := rfl

private theorem stack3_obj_eq (U V : Diagram P k (Fin 3))
    {u : U.complex.X.ι} {v : V.complex.X.ι} :
    (stack U V).complex.X.X (u, v) =
      (FoamCat.reindex stackingBoundary).obj
        ((FoamCat.reglue (Equiv.sumComm (Fin 3) (Fin 3))).obj
          (FoamCat.tensor.obj (U.complex.X.X u) (V.complex.X.X v))) := rfl

private theorem closeZero_obj_eq (D : Diagram P k (Fin 3)) {u : D.complex.X.ι} :
    ((closeZeroContext (P := P) (k := k)).plug D).complex.X.X u =
      (FoamCat.reindex closeZeroEmb).obj (D.complex.X.X u) := rfl

private theorem diagram_eq_vertex {C : Type} {D₁ D₂ : Diagram P k C} (hD : D₁ = D₂)
    {u : D₁.complex.X.ι} {u' : D₂.complex.X.ι} (hu : HEq u u')
    {X : FoamCat P k C} (h : D₁.complex.X.X u = X) : D₂.complex.X.X u' = X := by
  cases hD; cases hu; exact h

private theorem diagram_eq_d_zero {C : Type} {D₁ D₂ : Diagram P k C} (hD : D₁ = D₂)
    {u v : D₁.complex.X.ι} {u' v' : D₂.complex.X.ι}
    (hu : HEq u u') (hv : HEq v v') (h : D₂.complex.d u' v' = 0) :
    D₁.complex.d u v = 0 := by
  cases hD; cases hu; cases hv; exact h

private theorem rrt_obj_mk {C D EA EB : Type}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    {A B : FoamCat P k C} {WA : Web C EA} {WB : Web C EB} {nA nB : ℤ}
    (hA : A = ⟨EA, WA, nA⟩) (hB : B = ⟨EB, WB, nB⟩)
    (p : Equiv.Perm (C ⊕ C)) (emb : D ↪ C ⊕ C) :
    (FoamCat.reindex emb).obj ((FoamCat.reglue p).obj (FoamCat.tensor.obj A B)) =
      ⟨EA ⊕ EB, ((WA.tensor WB).reglue p).reindex emb, nA + nB⟩ := by
  cases hA; cases hB; rfl

private theorem transport_rrt_left {C D EA EA' EB : Type}
    [Fintype EA] [DecidableEq EA] [Fintype EA'] [DecidableEq EA'] [Fintype EB] [DecidableEq EB]
    {A A' B : FoamCat P k C} {WA : Web C EA} {WA' : Web C EA'} {WB : Web C EB}
    {nA nA' nB : ℤ}
    (hA : A = ⟨EA, WA, nA⟩) (hA' : A' = ⟨EA', WA', nA'⟩) (hB : B = ⟨EB, WB, nB⟩)
    (p : Equiv.Perm (C ⊕ C)) (emb : D ↪ C ⊕ C)
    (f : A ⟶ A') (M : Matrix (EA → Bool) (EA' → Bool) R)
    (hf : (eqToHom hA.symm ≫ f ≫ eqToHom hA').val = M)
    {nX nY : ℤ}
    (hX : (FoamCat.reindex emb).obj ((FoamCat.reglue p).obj (FoamCat.tensor.obj A B)) =
      ⟨EA ⊕ EB, ((WA.tensor WB).reglue p).reindex emb, nX⟩)
    (hY : (FoamCat.reindex emb).obj ((FoamCat.reglue p).obj (FoamCat.tensor.obj A' B)) =
      ⟨EA' ⊕ EB, ((WA'.tensor WB).reglue p).reindex emb, nY⟩) :
    (eqToHom hX.symm ≫
      (FoamCat.reindex emb).map ((FoamCat.reglue p).map (FoamCat.tensor.map f (𝟙 B))) ≫
      eqToHom hY).val =
      fun σ τ =>
        Web.chi ((((WA.tensor WB).reglue p).reindex emb).Adm σ) *
          (M (σ ∘ Sum.inl) (τ ∘ Sum.inl) * Web.chi (σ ∘ Sum.inr = τ ∘ Sum.inr)) := by
  cases hA; cases hA'; cases hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf
  have hnX : nA + nB = nX := congrArg FoamCat.shift hX
  have hnY : nA' + nB = nY := congrArg FoamCat.shift hY
  subst hnX; subst hnY
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  ext σ τ
  rw [rrt_map_left_val, hf]; rfl

private theorem transport_rrt_unit_right {C D EA EB EB' : Type}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB] [Fintype EB'] [DecidableEq EB']
    {A B B' : FoamCat P k C} {WA : Web C EA} {WB : Web C EB} {WB' : Web C EB'}
    {nA nB nB' : ℤ}
    (hA : A = ⟨EA, WA, nA⟩) (hB : B = ⟨EB, WB, nB⟩) (hB' : B' = ⟨EB', WB', nB'⟩)
    (p : Equiv.Perm (C ⊕ C)) (emb : D ↪ C ⊕ C) (u : ℤˣ)
    (g : B ⟶ B') (M : Matrix (EB → Bool) (EB' → Bool) R)
    (hg : (eqToHom hB.symm ≫ g ≫ eqToHom hB').val = M)
    {nX nY : ℤ}
    (hX : (FoamCat.reindex emb).obj ((FoamCat.reglue p).obj (FoamCat.tensor.obj A B)) =
      ⟨EA ⊕ EB, ((WA.tensor WB).reglue p).reindex emb, nX⟩)
    (hY : (FoamCat.reindex emb).obj ((FoamCat.reglue p).obj (FoamCat.tensor.obj A B')) =
      ⟨EA ⊕ EB', ((WA.tensor WB').reglue p).reindex emb, nY⟩) :
    (eqToHom hX.symm ≫
      (FoamCat.reindex emb).map ((FoamCat.reglue p).map (FoamCat.tensor.map (u • 𝟙 A) g)) ≫
      eqToHom hY).val =
      ((u : ℤ) : R) • fun σ τ =>
        Web.chi ((((WA.tensor WB).reglue p).reindex emb).Adm σ) *
          (Web.chi (σ ∘ Sum.inl = τ ∘ Sum.inl) * M (σ ∘ Sum.inr) (τ ∘ Sum.inr)) := by
  cases hA; cases hB; cases hB'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg
  have hnX : nA + nB = nX := congrArg FoamCat.shift hX
  have hnY : nA + nB' = nY := congrArg FoamCat.shift hY
  subst hnX; subst hnY
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [one_smul, Units.val_one, Int.cast_one]
    ext σ τ; rw [rrt_map_right_val, hg]; rfl
  · simp only [Units.smul_def, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, neg_one_smul]
    ext σ τ; rw [Matrix.neg_apply, rrt_map_neg_right_val, hg]; rfl

private theorem transport_rt_left {C₁ C₂ D EA EA' EB : Type}
    [Fintype EA] [DecidableEq EA] [Fintype EA'] [DecidableEq EA'] [Fintype EB] [DecidableEq EB]
    {A A' : FoamCat P k C₁} {B : FoamCat P k C₂} {WA : Web C₁ EA} {WA' : Web C₁ EA'}
    {WB : Web C₂ EB} {nA nA' nB : ℤ}
    (hA : A = ⟨EA, WA, nA⟩) (hA' : A' = ⟨EA', WA', nA'⟩) (hB : B = ⟨EB, WB, nB⟩)
    (emb : D ↪ C₁ ⊕ C₂)
    (f : A ⟶ A') (M : Matrix (EA → Bool) (EA' → Bool) R)
    (hf : (eqToHom hA.symm ≫ f ≫ eqToHom hA').val = M)
    {nX nY : ℤ}
    (hX : (FoamCat.reindex emb).obj (FoamCat.tensor.obj A B) =
      ⟨EA ⊕ EB, (WA.tensor WB).reindex emb, nX⟩)
    (hY : (FoamCat.reindex emb).obj (FoamCat.tensor.obj A' B) =
      ⟨EA' ⊕ EB, (WA'.tensor WB).reindex emb, nY⟩) :
    (eqToHom hX.symm ≫
      (FoamCat.reindex emb).map (FoamCat.tensor.map f (𝟙 B)) ≫ eqToHom hY).val =
      fun σ τ =>
        Web.chi (((WA.tensor WB).reindex emb).Adm σ) *
          (M (σ ∘ Sum.inl) (τ ∘ Sum.inl) * Web.chi (σ ∘ Sum.inr = τ ∘ Sum.inr)) := by
  cases hA; cases hA'; cases hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf
  have hnX : nA + nB = nX := congrArg FoamCat.shift hX
  have hnY : nA' + nB = nY := congrArg FoamCat.shift hY
  subst hnX; subst hnY
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  ext σ τ
  rw [rt_map_left_val, hf]; rfl

private theorem transport_reindex {C D EA EA' : Type}
    [Fintype EA] [DecidableEq EA] [Fintype EA'] [DecidableEq EA']
    {A A' : FoamCat P k C} {WA : Web C EA} {WA' : Web C EA'} {nA nA' : ℤ}
    (hA : A = ⟨EA, WA, nA⟩) (hA' : A' = ⟨EA', WA', nA'⟩) (emb : D ↪ C)
    (f : A ⟶ A') (M : Matrix (EA → Bool) (EA' → Bool) R)
    (hf : (eqToHom hA.symm ≫ f ≫ eqToHom hA').val = M)
    {nX nY : ℤ}
    (hX : (FoamCat.reindex emb).obj A = ⟨EA, WA.reindex emb, nX⟩)
    (hY : (FoamCat.reindex emb).obj A' = ⟨EA', WA'.reindex emb, nY⟩) :
    (eqToHom hX.symm ≫ (FoamCat.reindex emb).map f ≫ eqToHom hY).val =
      fun σ τ => Web.chi ((WA.reindex emb).Adm σ) * M σ τ := by
  cases hA; cases hA'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf
  have hnX : nA = nX := congrArg FoamCat.shift hX
  have hnY : nA' = nY := congrArg FoamCat.shift hY
  subst hnX; subst hnY
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  ext σ τ
  rw [reindex_map_entry, hf]; rfl

private theorem d_transport_idx_eq {C : Type} (K : Cx (FoamCat P k C))
    {u u' v v' : K.X.ι} (hu : u = u') (hv : v = v')
    {X Y : FoamCat P k C}
    (hX : K.X.X u = X) (hY : K.X.X v = Y)
    (hX' : K.X.X u' = X) (hY' : K.X.X v' = Y) :
    (eqToHom hX.symm ≫ K.d u v ≫ eqToHom hY).val =
      (eqToHom hX'.symm ≫ K.d u' v' ≫ eqToHom hY').val := by
  cases hu; cases hv; rfl

private theorem stack2_obj_mk {U V : Diagram P k Bool} {EA EB : Type}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    {u : U.complex.X.ι} {v : V.complex.X.ι}
    {WA : Web Bool EA} {WB : Web Bool EB} {nA nB : ℤ}
    (hA : U.complex.X.X u = ⟨EA, WA, nA⟩) (hB : V.complex.X.X v = ⟨EB, WB, nB⟩) :
    (stack2 U V).complex.X.X (u, v) = ⟨EA ⊕ EB, stack2Web WA WB, nA + nB⟩ :=
  (stack2_obj_eq U V).trans (rrt_obj_mk hA hB (Equiv.sumComm Bool Bool) stack2Boundary)

private theorem transport_stack2_left {EA EA' EB : Type}
    [Fintype EA] [DecidableEq EA] [Fintype EA'] [DecidableEq EA'] [Fintype EB] [DecidableEq EB]
    {U V : Diagram P k Bool} {u u' : U.complex.X.ι} {v : V.complex.X.ι}
    {WA : Web Bool EA} {WA' : Web Bool EA'} {WB : Web Bool EB} {nA nA' nB nX nY : ℤ}
    (hA : U.complex.X.X u = ⟨EA, WA, nA⟩) (hA' : U.complex.X.X u' = ⟨EA', WA', nA'⟩)
    (hB : V.complex.X.X v = ⟨EB, WB, nB⟩)
    (f : U.complex.X.X u ⟶ U.complex.X.X u') (M : Matrix (EA → Bool) (EA' → Bool) R)
    (hf : (eqToHom hA.symm ≫ f ≫ eqToHom hA').val = M)
    (hX : (stack2 U V).complex.X.X (u, v) = ⟨EA ⊕ EB, stack2Web WA WB, nX⟩)
    (hY : (stack2 U V).complex.X.X (u', v) = ⟨EA' ⊕ EB, stack2Web WA' WB, nY⟩) :
    (eqToHom hX.symm ≫
      (FoamCat.reindex stack2Boundary).map ((FoamCat.reglue (Equiv.sumComm Bool Bool)).map
        (FoamCat.tensor.map f (𝟙 (V.complex.X.X v)))) ≫ eqToHom hY).val =
      fun σ τ =>
        Web.chi ((stack2Web WA WB).Adm σ) *
          (M (σ ∘ Sum.inl) (τ ∘ Sum.inl) * Web.chi (σ ∘ Sum.inr = τ ∘ Sum.inr)) :=
  transport_rrt_left hA hA' hB (Equiv.sumComm Bool Bool) stack2Boundary f M hf hX hY

private theorem transport_stack2_unit_right {EA EB EB' : Type}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB] [Fintype EB'] [DecidableEq EB']
    {U V : Diagram P k Bool} {u : U.complex.X.ι} {v v' : V.complex.X.ι}
    {WA : Web Bool EA} {WB : Web Bool EB} {WB' : Web Bool EB'} {nA nB nB' nX nY : ℤ}
    (hA : U.complex.X.X u = ⟨EA, WA, nA⟩) (hB : V.complex.X.X v = ⟨EB, WB, nB⟩)
    (hB' : V.complex.X.X v' = ⟨EB', WB', nB'⟩) (c : ℤˣ)
    (g : V.complex.X.X v ⟶ V.complex.X.X v') (M : Matrix (EB → Bool) (EB' → Bool) R)
    (hg : (eqToHom hB.symm ≫ g ≫ eqToHom hB').val = M)
    (hX : (stack2 U V).complex.X.X (u, v) = ⟨EA ⊕ EB, stack2Web WA WB, nX⟩)
    (hY : (stack2 U V).complex.X.X (u, v') = ⟨EA ⊕ EB', stack2Web WA WB', nY⟩) :
    (eqToHom hX.symm ≫
      (FoamCat.reindex stack2Boundary).map ((FoamCat.reglue (Equiv.sumComm Bool Bool)).map
        (FoamCat.tensor.map (c • 𝟙 (U.complex.X.X u)) g)) ≫ eqToHom hY).val =
      ((c : ℤ) : R) • fun σ τ =>
        Web.chi ((stack2Web WA WB).Adm σ) *
          (Web.chi (σ ∘ Sum.inl = τ ∘ Sum.inl) * M (σ ∘ Sum.inr) (τ ∘ Sum.inr)) :=
  transport_rrt_unit_right hA hB hB' (Equiv.sumComm Bool Bool) stack2Boundary c g M hg hX hY

private theorem stack3_obj_mk {U V : Diagram P k (Fin 3)} {EA EB : Type}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    {u : U.complex.X.ι} {v : V.complex.X.ι}
    {WA : Web (Fin 3) EA} {WB : Web (Fin 3) EB} {nA nB : ℤ}
    (hA : U.complex.X.X u = ⟨EA, WA, nA⟩) (hB : V.complex.X.X v = ⟨EB, WB, nB⟩) :
    (stack U V).complex.X.X (u, v) =
      ⟨EA ⊕ EB, ((WA.tensor WB).reglue (Equiv.sumComm (Fin 3) (Fin 3))).reindex stackingBoundary,
        nA + nB⟩ :=
  (stack3_obj_eq U V).trans (rrt_obj_mk hA hB (Equiv.sumComm (Fin 3) (Fin 3)) stackingBoundary)

private theorem transport_stack3_left {EA EA' EB : Type}
    [Fintype EA] [DecidableEq EA] [Fintype EA'] [DecidableEq EA'] [Fintype EB] [DecidableEq EB]
    {U V : Diagram P k (Fin 3)} {u u' : U.complex.X.ι} {v : V.complex.X.ι}
    {WA : Web (Fin 3) EA} {WA' : Web (Fin 3) EA'} {WB : Web (Fin 3) EB} {nA nA' nB nX nY : ℤ}
    (hA : U.complex.X.X u = ⟨EA, WA, nA⟩) (hA' : U.complex.X.X u' = ⟨EA', WA', nA'⟩)
    (hB : V.complex.X.X v = ⟨EB, WB, nB⟩)
    (f : U.complex.X.X u ⟶ U.complex.X.X u') (M : Matrix (EA → Bool) (EA' → Bool) R)
    (hf : (eqToHom hA.symm ≫ f ≫ eqToHom hA').val = M)
    (hX : (stack U V).complex.X.X (u, v) =
      ⟨EA ⊕ EB, ((WA.tensor WB).reglue (Equiv.sumComm (Fin 3) (Fin 3))).reindex stackingBoundary,
        nX⟩)
    (hY : (stack U V).complex.X.X (u', v) =
      ⟨EA' ⊕ EB, ((WA'.tensor WB).reglue (Equiv.sumComm (Fin 3) (Fin 3))).reindex stackingBoundary,
        nY⟩) :
    (eqToHom hX.symm ≫
      (FoamCat.reindex stackingBoundary).map
        ((FoamCat.reglue (Equiv.sumComm (Fin 3) (Fin 3))).map
          (FoamCat.tensor.map f (𝟙 (V.complex.X.X v)))) ≫ eqToHom hY).val =
      fun σ τ =>
        Web.chi ((((WA.tensor WB).reglue (Equiv.sumComm (Fin 3) (Fin 3))).reindex
          stackingBoundary).Adm σ) *
          (M (σ ∘ Sum.inl) (τ ∘ Sum.inl) * Web.chi (σ ∘ Sum.inr = τ ∘ Sum.inr)) :=
  transport_rrt_left hA hA' hB (Equiv.sumComm (Fin 3) (Fin 3)) stackingBoundary f M hf hX hY

private theorem transport_stack3_unit_right {EA EB EB' : Type}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB] [Fintype EB'] [DecidableEq EB']
    {U V : Diagram P k (Fin 3)} {u : U.complex.X.ι} {v v' : V.complex.X.ι}
    {WA : Web (Fin 3) EA} {WB : Web (Fin 3) EB} {WB' : Web (Fin 3) EB'} {nA nB nB' nX nY : ℤ}
    (hA : U.complex.X.X u = ⟨EA, WA, nA⟩) (hB : V.complex.X.X v = ⟨EB, WB, nB⟩)
    (hB' : V.complex.X.X v' = ⟨EB', WB', nB'⟩) (c : ℤˣ)
    (g : V.complex.X.X v ⟶ V.complex.X.X v') (M : Matrix (EB → Bool) (EB' → Bool) R)
    (hg : (eqToHom hB.symm ≫ g ≫ eqToHom hB').val = M)
    (hX : (stack U V).complex.X.X (u, v) =
      ⟨EA ⊕ EB, ((WA.tensor WB).reglue (Equiv.sumComm (Fin 3) (Fin 3))).reindex stackingBoundary,
        nX⟩)
    (hY : (stack U V).complex.X.X (u, v') =
      ⟨EA ⊕ EB', ((WA.tensor WB').reglue (Equiv.sumComm (Fin 3) (Fin 3))).reindex stackingBoundary,
        nY⟩) :
    (eqToHom hX.symm ≫
      (FoamCat.reindex stackingBoundary).map
        ((FoamCat.reglue (Equiv.sumComm (Fin 3) (Fin 3))).map
          (FoamCat.tensor.map (c • 𝟙 (U.complex.X.X u)) g)) ≫ eqToHom hY).val =
      ((c : ℤ) : R) • fun σ τ =>
        Web.chi ((((WA.tensor WB).reglue (Equiv.sumComm (Fin 3) (Fin 3))).reindex
          stackingBoundary).Adm σ) *
          (Web.chi (σ ∘ Sum.inl = τ ∘ Sum.inl) * M (σ ∘ Sum.inr) (τ ∘ Sum.inr)) :=
  transport_rrt_unit_right hA hB hB' (Equiv.sumComm (Fin 3) (Fin 3)) stackingBoundary c g M hg
    hX hY

private theorem closeZero_obj_mk {D : Diagram P k (Fin 3)} {EA : Type}
    [Fintype EA] [DecidableEq EA] {u : D.complex.X.ι} {WA : Web (Fin 3) EA} {nA : ℤ}
    (hA : D.complex.X.X u = ⟨EA, WA, nA⟩) :
    ((closeZeroContext (P := P) (k := k)).plug D).complex.X.X u =
      ⟨EA, WA.reindex closeZeroEmb, nA⟩ :=
  (closeZero_obj_eq D).trans (by rw [hA]; rfl)

private theorem transport_closeZero {EA EA' : Type}
    [Fintype EA] [DecidableEq EA] [Fintype EA'] [DecidableEq EA']
    {D : Diagram P k (Fin 3)} {u u' : D.complex.X.ι}
    {WA : Web (Fin 3) EA} {WA' : Web (Fin 3) EA'} {nA nA' nX nY : ℤ}
    (hA : D.complex.X.X u = ⟨EA, WA, nA⟩) (hA' : D.complex.X.X u' = ⟨EA', WA', nA'⟩)
    (f : D.complex.X.X u ⟶ D.complex.X.X u') (M : Matrix (EA → Bool) (EA' → Bool) R)
    (hf : (eqToHom hA.symm ≫ f ≫ eqToHom hA').val = M)
    (hX : ((closeZeroContext (P := P) (k := k)).plug D).complex.X.X u =
      ⟨EA, WA.reindex closeZeroEmb, nX⟩)
    (hY : ((closeZeroContext (P := P) (k := k)).plug D).complex.X.X u' =
      ⟨EA', WA'.reindex closeZeroEmb, nY⟩) :
    (eqToHom hX.symm ≫ (FoamCat.reindex closeZeroEmb).map f ≫ eqToHom hY).val =
      fun σ τ => Web.chi ((WA.reindex closeZeroEmb).Adm σ) * M σ τ :=
  transport_reindex hA hA' closeZeroEmb f M hf hX hY

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem diag_left_collapse {C C' E F : Type} [Fintype E] [Fintype F]
    {W : Web C (E ⊕ F)} {U : Web C' E} (hU : ∀ σ, W.Adm σ → U.Adm (σ ∘ Sum.inl))
    (Q : (E → Bool) → Prop) (c : (E → Bool) → R) :
    (fun σ τ : E ⊕ F → Bool => Web.chi (W.Adm σ) *
      ((Matrix.diagonal fun u => Web.chi (U.Adm u ∧ Q u) * c u) (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
        Web.chi (σ ∘ Sum.inr = τ ∘ Sum.inr))) =
    Matrix.diagonal fun σ => Web.chi (W.Adm σ ∧ Q (σ ∘ Sum.inl)) * c (σ ∘ Sum.inl) := by
  ext σ τ
  rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : σ = τ
  · subst τ
    by_cases ha : W.Adm σ
    · have hu := hU σ ha
      by_cases hp : Q (σ ∘ Sum.inl) <;> simp [ha, hu, hp, Web.chi]
    · simp [ha, Web.chi]
  · simp only [h, ite_false]
    by_cases hl : σ ∘ Sum.inl = τ ∘ Sum.inl
    · have hr : σ ∘ Sum.inr ≠ τ ∘ Sum.inr := fun hr => h (sum_funext hl hr)
      simp [hr, Web.chi]
    · simp [hl]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem diag_right_collapse {C C' E F : Type} [Fintype E] [Fintype F]
    {W : Web C (E ⊕ F)} {V : Web C' F} (hV : ∀ σ, W.Adm σ → V.Adm (σ ∘ Sum.inr))
    (Q : (F → Bool) → Prop) (c : (F → Bool) → R) :
    (fun σ τ : E ⊕ F → Bool => Web.chi (W.Adm σ) *
      (Web.chi (σ ∘ Sum.inl = τ ∘ Sum.inl) *
        (Matrix.diagonal fun v => Web.chi (V.Adm v ∧ Q v) * c v) (σ ∘ Sum.inr) (τ ∘ Sum.inr))) =
    Matrix.diagonal fun σ => Web.chi (W.Adm σ ∧ Q (σ ∘ Sum.inr)) * c (σ ∘ Sum.inr) := by
  ext σ τ
  rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : σ = τ
  · subst τ
    by_cases ha : W.Adm σ
    · have hv := hV σ ha
      by_cases hp : Q (σ ∘ Sum.inr) <;> simp [ha, hv, hp, Web.chi]
    · simp [ha, Web.chi]
  · simp only [h, ite_false]
    by_cases hl : σ ∘ Sum.inl = τ ∘ Sum.inl
    · have hr : σ ∘ Sum.inr ≠ τ ∘ Sum.inr := fun hr => h (sum_funext hl hr)
      simp [hr]
    · simp [hl, Web.chi]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem diag_reindex_collapse {C D E : Type} [Fintype E]
    {W : Web C E} {emb : D ↪ C} (Q : (E → Bool) → Prop) (c : (E → Bool) → R) :
    (fun σ τ : E → Bool => Web.chi ((W.reindex emb).Adm σ) *
      (Matrix.diagonal fun s => Web.chi (W.Adm s ∧ Q s) * c s) σ τ) =
    Matrix.diagonal fun σ => Web.chi ((W.reindex emb).Adm σ ∧ Q σ) * c σ := by
  ext σ τ
  rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : σ = τ
  · subst τ
    by_cases ha : (W.reindex emb).Adm σ
    · have hw := adm_of_reindex ha
      by_cases hp : Q σ <;> simp [ha, hw, hp, Web.chi]
    · simp [ha, Web.chi]
  · simp only [h, ite_false, mul_zero]

private theorem twoNeg_vertex (q : Bool) :
    (twoNeg (P := P) (k := k)).complex.X.X q = ⟨Bool, Web.smoothing q, bif q then 1 else 0⟩ := by
  cases q <;> simp [twoNeg, Diagram.complex, FoamCat.negCrossing, Cx.twoTerm, Cx.twoTermX,
    FoamCat.twoArcs, FoamCat.surgery, Web.surgery, Web.smoothing]

private theorem twoPos_vertex (p : Bool) :
    (twoPos (P := P) (k := k)).complex.X.X p =
      ⟨Bool, Web.smoothing (!p), bif p then 0 else -1⟩ := by
  cases p <;> simp [twoPos, Diagram.complex, FoamCat.posCrossing, Cx.twoTerm, Cx.twoTermX,
    FoamCat.swapArcs, FoamCat.surgery, FoamCat.shiftBy, Web.surgery, Web.smoothing,
    Equiv.swap_mul_self]

private theorem negCurl_vertex (r : Bool) :
    (negativeCurl (P := P) (k := k)).complex.X.X r =
      ⟨Bool, (Web.smoothing r).reindex FoamCat.curlEmb, bif r then 1 else 0⟩ := by
  cases r <;> rfl

private theorem middleLayer_curl_vertex (r : Bool) :
    ((middleLayerContext (P := P) (k := k)).plug negativeCurl).complex.X.X (r, ()) =
      ⟨Bool ⊕ Unit, middleLayerWeb r, (bif r then 1 else 0) + 0⟩ := by
  change (FoamCat.reindex middleEmb).obj
    (FoamCat.tensor.obj ((negativeCurl (P := P) (k := k)).complex.X.X r)
      (straightWire (P := P) (k := k))) = _
  rw [negCurl_vertex r]
  rfl

private theorem twoNeg_d_tr :
    (eqToHom (twoNeg_vertex (P := P) (k := k) false).symm ≫
      (twoNeg (P := P) (k := k)).complex.d false true ≫
      eqToHom (twoNeg_vertex true)).val =
      Matrix.diagonal fun u : Bool → Bool =>
        Web.chi ((Web.smoothing false).Adm u ∧ u false = u true) * (P.r (u false) : R) :=
  transport_hom_val (twoNeg_vertex false) (twoNeg_vertex true) _ _ fun _ _ => rfl

private theorem twoPos_d_tr :
    (eqToHom (twoPos_vertex (P := P) (k := k) false).symm ≫
      (twoPos (P := P) (k := k)).complex.d false true ≫
      eqToHom (twoPos_vertex true)).val =
      Matrix.diagonal fun u : Bool → Bool =>
        Web.chi ((Web.smoothing true).Adm u ∧ u false = u true) * (P.r (u false) : R) :=
  transport_hom_val (twoPos_vertex false) (twoPos_vertex true) _ _ fun _ _ => rfl

private theorem anti_d_ff_tf_val :
    ((antiparallelBigon (P := P) (k := k)).complex.d (false, false) (true, false)).val =
      Matrix.diagonal fun u : Bool ⊕ Bool → Bool =>
        Web.chi ((Web.bigonResolution false false).Adm u ∧ u (.inl false) = u (.inl true)) *
          (P.r (u (.inl false)) : R) := by
  rw [show (antiparallelBigon (P := P) (k := k)).complex.d (false, false) (true, false) =
    FoamCat.RII.edgeA from rfl, FoamCat.RII.edgeA_val]
  congr 1; funext u; congr 1; apply Web.chi_congr
  simp [Web.bigonResolution_adm]
  grind

private theorem anti_d_ft_tt_val :
    ((antiparallelBigon (P := P) (k := k)).complex.d (false, true) (true, true)).val =
      Matrix.diagonal fun u : Bool ⊕ Bool → Bool =>
        Web.chi ((Web.bigonResolution false true).Adm u ∧ u (.inl false) = u (.inl true)) *
          (P.r (u (.inl false)) : R) :=
  FoamCat.RII.edgeD_val

private theorem anti_d_ff_ft_val :
    ((antiparallelBigon (P := P) (k := k)).complex.d (false, false) (false, true)).val =
      -(Matrix.diagonal fun u : Bool ⊕ Bool → Bool =>
        Web.chi ((Web.bigonResolution false false).Adm u ∧ u (.inr false) = u (.inr true)) *
          (P.r (u (.inr false)) : R)) :=
  FoamCat.RII.edgeB_val

private theorem anti_d_tf_tt_val :
    ((antiparallelBigon (P := P) (k := k)).complex.d (true, false) (true, true)).val =
      Matrix.diagonal fun u : Bool ⊕ Bool → Bool =>
        Web.chi ((Web.bigonResolution true false).Adm u ∧ u (.inr false) = u (.inr true)) *
          (P.r (u (.inr false)) : R) := by
  rw [show (antiparallelBigon (P := P) (k := k)).complex.d (true, false) (true, true) =
    FoamCat.RII.edgeC from rfl, FoamCat.RII.edgeC_val]
  congr 1; funext u; congr 1; apply Web.chi_congr
  simp [Web.bigonResolution_adm]
  grind

private theorem negCurl_d_tr :
    (eqToHom (negCurl_vertex (P := P) (k := k) false).symm ≫
      (FoamCat.negCurl (P := P) (k := k)).d false true ≫
      eqToHom (negCurl_vertex true)).val =
      Matrix.diagonal fun u : Bool → Bool =>
        Web.chi (((Web.smoothing false).reindex FoamCat.curlEmb).Adm u ∧ u false = u true) *
          (P.r (u false) : R) := by
  refine transport_hom_val (negCurl_vertex false) (negCurl_vertex true) _ _ fun σ τ => ?_
  have hc : ∀ h : Bool = Bool, cast h = id := fun _ => funext fun _ => cast_eq _ _
  simp only [hc, Function.comp_id]
  exact congrFun (congrFun (FoamCat.negCurl_d_val (P := P) (k := k)) σ) τ

private theorem first_true_d_tr :
    (eqToHom (first_positive_obj (P := P) (k := k) false).symm ≫
      (first (P := P) (k := k) true).complex.d false true ≫
      eqToHom (first_positive_obj true)).val =
      Matrix.diagonal fun u : Fin 3 → Bool =>
        Web.chi ((smoothing true true).Adm u ∧ u 0 = u 2) * (P.r (u 0) : R) :=
  transport_hom_val (first_positive_obj false) (first_positive_obj true) _ _ fun _ _ => rfl

private theorem first_false_d_tr :
    (eqToHom (first_negative_obj (P := P) (k := k) false).symm ≫
      (first (P := P) (k := k) false).complex.d false true ≫
      eqToHom (first_negative_obj true)).val =
      Matrix.diagonal fun u : Fin 3 → Bool =>
        Web.chi ((smoothing true false).Adm u ∧ u 0 = u 2) * (P.r (u 0) : R) :=
  transport_hom_val (first_negative_obj false) (first_negative_obj true) _ _ fun _ _ => rfl

private theorem second_true_d_tr :
    (eqToHom (second_positive_obj (P := P) (k := k) false).symm ≫
      (second (P := P) (k := k) true).complex.d false true ≫
      eqToHom (second_positive_obj true)).val =
      Matrix.diagonal fun u : Fin 3 → Bool =>
        Web.chi ((smoothing false true).Adm u ∧ u 1 = u 2) * (P.r (u 1) : R) :=
  transport_hom_val (second_positive_obj false) (second_positive_obj true) _ _ fun _ _ => rfl

private theorem second_false_d_tr :
    (eqToHom (second_negative_obj (P := P) (k := k) false).symm ≫
      (second (P := P) (k := k) false).complex.d false true ≫
      eqToHom (second_negative_obj true)).val =
      Matrix.diagonal fun u : Fin 3 → Bool =>
        Web.chi ((smoothing false false).Adm u ∧ u 1 = u 2) * (P.r (u 1) : R) :=
  transport_hom_val (second_negative_obj false) (second_negative_obj true) _ _ fun _ _ => rfl

private theorem anti_obj_eq (i l : Bool) :
    (antiparallelBigon (P := P) (k := k)).complex.X.X (i, l) =
      ⟨Bool ⊕ Bool, Web.bigonResolution i l,
        (bif i then 0 else -1) + (bif l then 1 else 0)⟩ :=
  FoamCat.antiparallel_resolution_obj i l

private theorem anti_d_ff_tf_tr :
    (eqToHom (anti_obj_eq (P := P) (k := k) false false).symm ≫
      (antiparallelBigon (P := P) (k := k)).complex.d (false, false) (true, false) ≫
      eqToHom (anti_obj_eq true false)).val =
      Matrix.diagonal fun u : Bool ⊕ Bool → Bool =>
        Web.chi ((Web.bigonResolution false false).Adm u ∧ u (.inl false) = u (.inl true)) *
          (P.r (u (.inl false)) : R) := by
  refine transport_hom_val (anti_obj_eq false false) (anti_obj_eq true false) _ _ fun σ τ => ?_
  have hc : ∀ h : (Bool ⊕ Bool) = (Bool ⊕ Bool), cast h = id := fun _ => funext fun _ => cast_eq _ _
  simp only [hc, Function.comp_id]
  exact congrFun (congrFun (anti_d_ff_tf_val (P := P) (k := k)) σ) τ

private theorem anti_d_ft_tt_tr :
    (eqToHom (anti_obj_eq (P := P) (k := k) false true).symm ≫
      (antiparallelBigon (P := P) (k := k)).complex.d (false, true) (true, true) ≫
      eqToHom (anti_obj_eq true true)).val =
      Matrix.diagonal fun u : Bool ⊕ Bool → Bool =>
        Web.chi ((Web.bigonResolution false true).Adm u ∧ u (.inl false) = u (.inl true)) *
          (P.r (u (.inl false)) : R) := by
  refine transport_hom_val (anti_obj_eq false true) (anti_obj_eq true true) _ _ fun σ τ => ?_
  have hc : ∀ h : (Bool ⊕ Bool) = (Bool ⊕ Bool), cast h = id := fun _ => funext fun _ => cast_eq _ _
  simp only [hc, Function.comp_id]
  exact congrFun (congrFun (anti_d_ft_tt_val (P := P) (k := k)) σ) τ

private theorem anti_d_ff_ft_tr :
    (eqToHom (anti_obj_eq (P := P) (k := k) false false).symm ≫
      (antiparallelBigon (P := P) (k := k)).complex.d (false, false) (false, true) ≫
      eqToHom (anti_obj_eq false true)).val =
      -(Matrix.diagonal fun u : Bool ⊕ Bool → Bool =>
        Web.chi ((Web.bigonResolution false false).Adm u ∧ u (.inr false) = u (.inr true)) *
          (P.r (u (.inr false)) : R)) := by
  refine transport_hom_val (anti_obj_eq false false) (anti_obj_eq false true) _ _ fun σ τ => ?_
  have hc : ∀ h : (Bool ⊕ Bool) = (Bool ⊕ Bool), cast h = id := fun _ => funext fun _ => cast_eq _ _
  simp only [hc, Function.comp_id]
  exact congrFun (congrFun (anti_d_ff_ft_val (P := P) (k := k)) σ) τ

private theorem anti_d_tf_tt_tr :
    (eqToHom (anti_obj_eq (P := P) (k := k) true false).symm ≫
      (antiparallelBigon (P := P) (k := k)).complex.d (true, false) (true, true) ≫
      eqToHom (anti_obj_eq true true)).val =
      Matrix.diagonal fun u : Bool ⊕ Bool → Bool =>
        Web.chi ((Web.bigonResolution true false).Adm u ∧ u (.inr false) = u (.inr true)) *
          (P.r (u (.inr false)) : R) := by
  refine transport_hom_val (anti_obj_eq true false) (anti_obj_eq true true) _ _ fun σ τ => ?_
  have hc : ∀ h : (Bool ⊕ Bool) = (Bool ⊕ Bool), cast h = id := fun _ => funext fun _ => cast_eq _ _
  simp only [hc, Function.comp_id]
  exact congrFun (congrFun (anti_d_tf_tt_val (P := P) (k := k)) σ) τ

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem rightSigned_eq :
    rightSigned (P := P) (k := k) true false false =
      stack (stack (second false) (first false)) (second true) := rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem leftSigned_eq :
    leftSigned (P := P) (k := k) true false false =
      stack (stack (first true) (second false)) (first false) := rfl

private theorem closeZero_d_apply (D : Diagram P k (Fin 3)) (u v : D.complex.X.ι) :
    ((closeZeroContext (P := P) (k := k)).plug D).complex.d u v =
      (FoamCat.reindex closeZeroEmb).map (D.complex.d u v) := rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem diag_left_smul_collapse {C C' E F : Type} [Fintype E] [Fintype F]
    {W : Web C (E ⊕ F)} {U : Web C' E} (hU : ∀ σ, W.Adm σ → U.Adm (σ ∘ Sum.inl))
    (a : R) (Q : (E → Bool) → Prop) (c : (E → Bool) → R) :
    (fun σ τ : E ⊕ F → Bool => Web.chi (W.Adm σ) *
      ((a • Matrix.diagonal fun u => Web.chi (U.Adm u ∧ Q u) * c u) (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
        Web.chi (σ ∘ Sum.inr = τ ∘ Sum.inr))) =
    a • Matrix.diagonal fun σ => Web.chi (W.Adm σ ∧ Q (σ ∘ Sum.inl)) * c (σ ∘ Sum.inl) := by
  have h := diag_left_collapse hU Q c
  ext σ τ
  have h1 := congrFun (congrFun h σ) τ
  simp only [Matrix.smul_apply, smul_eq_mul] at h1 ⊢
  rw [← h1]; ring

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem diag_reindex_smul_collapse {C D E : Type} [Fintype E]
    {W : Web C E} {emb : D ↪ C} (a : R) (Q : (E → Bool) → Prop)
    (c : (E → Bool) → R) :
    (fun σ τ : E → Bool => Web.chi ((W.reindex emb).Adm σ) *
      (a • Matrix.diagonal fun s => Web.chi (W.Adm s ∧ Q s) * c s) σ τ) =
    a • Matrix.diagonal fun σ => Web.chi ((W.reindex emb).Adm σ ∧ Q σ) * c σ := by
  have h := diag_reindex_collapse (W := W) (emb := emb) Q c
  ext σ τ
  have h1 := congrFun (congrFun h σ) τ
  simp only [Matrix.smul_apply, smul_eq_mul] at h1 ⊢
  rw [← h1]; ring

private theorem comp_val_apply {C : Type} {X Y Z : FoamCat P k C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).val = f.val ⬝ g.val := rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Admissibility of a stacked two-strand web implies admissibility of both factors. -/
theorem stack2Web_adm_lr {EA EB : Type} {WA : Web Bool EA} {WB : Web Bool EB}
    {σ : EA ⊕ EB → Bool} (h : (stack2Web WA WB).Adm σ) :
    WA.Adm (σ ∘ Sum.inl) ∧ WB.Adm (σ ∘ Sum.inr) :=
  rrt_web_adm_lr h

private theorem square_of_transport_val {C I J : Type}
    [instI : Fintype I] [instDI : DecidableEq I] [instJ : Fintype J] [instDJ : DecidableEq J]
    {X Y X' Y' A B A' B' : FoamCat P k C}
    (hX : X = X') (hY : Y = Y') (hA : A = A') (hB : B = B')
    {f : X ⟶ Y} {g : A ⟶ B} {u : X ⟶ A} {v : Y ⟶ B}
    {Mf : Matrix (X'.E → Bool) (Y'.E → Bool) R}
    {Mg : Matrix (A'.E → Bool) (B'.E → Bool) R}
    {Mu : Matrix (X'.E → Bool) (A'.E → Bool) R}
    {Mv : Matrix (Y'.E → Bool) (B'.E → Bool) R}
    (hf : (eqToHom hX.symm ≫ f ≫ eqToHom hY).val = Mf)
    (hg : (eqToHom hA.symm ≫ g ≫ eqToHom hB).val = Mg)
    (hu : (eqToHom hX.symm ≫ u ≫ eqToHom hA).val = Mu)
    (hv : (eqToHom hY.symm ≫ v ≫ eqToHom hB).val = Mv)
    (eY : Y'.E = I) (eA : A'.E = J)
    (hmat : ∀ (σ : X'.E → Bool) (τ : B'.E → Bool),
      (∑ x : I → Bool, Mf σ (x ∘ cast eY) * Mv (x ∘ cast eY) τ) =
      (∑ y : J → Bool, Mu σ (y ∘ cast eA) * Mg (y ∘ cast eA) τ)) :
    f ≫ v = u ≫ g := by
  cases hX; cases hY; cases hA; cases hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf hg hu hv
  apply FoamCat.hom_ext
  ext σ τ
  rw [comp_val_apply, comp_val_apply, hf, hg, hu, hv, Matrix.mul_apply, Matrix.mul_apply]
  cases eY; cases eA
  have hI : Y.fintype = instI := Subsingleton.elim _ _
  have hJ : A.fintype = instJ := Subsingleton.elim _ _
  have hDI : Y.decEq = instDI := Subsingleton.elim _ _
  have hDJ : A.decEq = instDJ := Subsingleton.elim _ _
  have hm := hmat σ τ
  have hc : ∀ {α : Type} (h : α = α), cast h = id := fun _ => funext fun _ => cast_eq _ _
  simp only [hc, Function.comp_id] at hm
  rw [← hI, ← hJ, ← hDI, ← hDJ] at hm
  exact hm

/-! ### Recut `e2`: `middleR1Context(negativeCurl)` ≅ `closeZeroContext(rightSigned + - -)` -/

/-- Vertex bijection for `e2`: `((q, (r, ())), p) ↦ ((q, r), p)`. -/
def e2Vertex : (Bool × (Bool × Unit)) × Bool ≃ (Bool × Bool) × Bool where
  toFun v := ((v.1.1, v.1.2.1), v.2)
  invFun v := ((v.1.1, (v.1.2, ())), v.2)
  left_inv := fun ⟨⟨_, ⟨_, ()⟩⟩, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

/-- Source web of `e2` at `(q, r, p)`. -/
def e2SrcWeb (q r p : Bool) : Web Bool E1TgtArcs :=
  stack2Web (stack2Web (Web.smoothing q) (middleLayerWeb r)) (Web.smoothing (!p))

/-- Target web of `e2` at `(q, r, p)`: `rightSigned true false false` closed on cut `0`. -/
def e2TgtWeb (q r p : Bool) : Web Bool Arcs :=
  (resolution false q r (!p)).reindex closeZeroEmb

/-- Arc relabeling from two subdivisions of `e2SrcWeb` to `e2TgtWeb`. -/
def e2Labels : Option (Option E1TgtArcs) ≃ Arcs where
  toFun
    | some (some (.inr false)) => .inr 2
    | some (some (.inl (.inl true))) => .inl (.inl 1)
    | some (some (.inr true)) => .inr 1
    | some (some (.inl (.inr (.inr ())))) => .inl (.inr 1)
    | some (some (.inl (.inl false))) => .inl (.inl 2)
    | none => .inl (.inr 0)
    | some none => .inl (.inl 0)
    | some (some (.inl (.inr (.inl true)))) => .inr 0
    | some (some (.inl (.inr (.inl false)))) => .inl (.inr 2)
  invFun
    | .inr 2 => some (some (.inr false))
    | .inl (.inl 1) => some (some (.inl (.inl true)))
    | .inr 1 => some (some (.inr true))
    | .inl (.inr 1) => some (some (.inl (.inr (.inr ()))))
    | .inl (.inl 2) => some (some (.inl (.inl false)))
    | .inl (.inr 0) => none
    | .inl (.inl 0) => some none
    | .inr 0 => some (some (.inl (.inr (.inl true))))
    | .inl (.inr 2) => some (some (.inl (.inr (.inl false))))
  left_inv := by rintro (_ | (_ | (((_ | _) | ((_ | _) | ⟨⟩)) | (_ | _)))) <;> rfl
  right_inv := by rintro (((i | i) | i)) <;> fin_cases i <;> rfl

/-- Successor table of `e2SrcWeb q r p`. -/
theorem e2SrcWeb_next (q r p : Bool) (x : E1TgtArcs) :
    (e2SrcWeb q r p).next x = match x with
      | .inl (.inl false) => .inl (.inr (.inl r))
      | .inl (.inl true) => .inr p
      | .inl (.inr (.inl false)) => .inr (!p)
      | .inl (.inr (.inl true)) => .inl (.inr (.inl (!r)))
      | .inl (.inr (.inr ())) => .inl (.inl (!q))
      | .inr false => .inl (.inl q)
      | .inr true => .inl (.inr (.inr ())) :=
  middleTripleWeb_next q r p x

/-- Two fixed subdivisions turn `e2SrcWeb q r p` into `e2TgtWeb q r p` for all `(q, r, p)`. -/
theorem e2_web (q r p : Bool) :
    (((e2SrcWeb q r p).subdivide (.inl (.inr (.inl true)))).subdivide none).relabel e2Labels =
      e2TgtWeb q r p := by
  apply Web.ext
  · apply Equiv.ext
    rintro ((i | i) | i) <;> fin_cases i <;> cases q <;> cases r <;> cases p
    all_goals
      simp [e2SrcWeb_next, e2TgtWeb, resolution_next, successor, smoothing,
        e2Labels, Web.relabel, Web.subdivide, Web.surgery, Web.addCircle, swap_apply_def]
  · apply Function.Embedding.ext
    rintro (_ | _) <;> rfl

/-- Normalized source object of `e2`. -/
def e2SrcObj (q r p : Bool) : FoamCat P k Bool :=
  ⟨E1TgtArcs, e2SrcWeb q r p,
    ((bif q then 1 else 0) + ((bif r then 1 else 0) + 0)) + (bif p then 0 else -1)⟩

/-- Normalized target object of `e2`. -/
def e2TgtObj (q r p : Bool) : FoamCat P k Bool :=
  ⟨Arcs, e2TgtWeb q r p,
    (crossingDegree false q + crossingDegree false r) + crossingDegree true p⟩

/-- Shift arithmetic equality between `e2SrcObj` and `e2TgtObj`. -/
theorem e2_shift_eq (q r p : Bool) :
    ((bif q then 1 else 0) + ((bif r then 1 else 0) + 0)) + (bif p then 0 else -1 : ℤ) =
      (crossingDegree false q + crossingDegree false r) + crossingDegree true p := by
  cases q <;> cases r <;> cases p <;> rfl

/-- Actual source vertex of `e2`. -/
theorem e2_src_vertex (q r p : Bool) :
    ((middleR1Context (P := P) (k := k)).plug negativeCurl).complex.X.X
      ((q, (r, ())), p) = e2SrcObj q r p := by
  cases q <;> cases r <;> cases p
  all_goals
    simp only [middleR1Context, middleLayerContext, DiagramContext.plug, negativeCurl,
      twoNeg, twoPos, Diagram.complex, Cx.map, Functor.mapMat_, Pairing.tensor, Pairing.matObj,
      FoamCat.reindex, FoamCat.reglue, FoamCat.tensor, FoamCat.tensorObj, FoamCat.negCrossing,
      FoamCat.posCrossing, Cx.twoTerm, Cx.twoTermX, Cx.single, FoamCat.surgery, FoamCat.shiftBy,
      FoamCat.twoArcs, FoamCat.swapArcs, straightWire, e2SrcObj, e2SrcWeb, middleLayerWeb,
      stack2Web, Web.surgery, Web.smoothing, cond, Equiv.swap_mul_self]
    rfl

/-- Actual target vertex of `e2`. -/
theorem e2_tgt_vertex (q r p : Bool) :
    ((closeZeroContext (P := P) (k := k)).plug (rightSigned true false false)).complex.X.X
      ((q, r), p) = e2TgtObj q r p := by
  change (FoamCat.reindex closeZeroEmb).obj
    ((rightSigned (P := P) (k := k) true false false).complex.X.X ((q, r), p)) = e2TgtObj q r p
  simp only [rightSigned, stack_obj]
  simp only [second_negative_obj, first_negative_obj, second_positive_obj]
  rfl

/-- Finite 2-subdivision `WebRecut` for `e2`. -/
def e2Program (q r p : Bool) :
    FoamCat.WebRecut (e2SrcObj (P := P) (k := k) q r p) (e2TgtObj q r p) :=
  let X := e2SrcObj (P := P) (k := k) q r p
  let X1 := X.subdivide (.inl (.inr (.inl true)))
  let X2 := X1.subdivide none
  (FoamCat.WebRecut.subdivide X (.inl (.inr (.inl true)))).then
    ((FoamCat.WebRecut.subdivide X1 none).then
      ((FoamCat.WebRecut.relabel X2 e2Labels).then
        (.identify (show (X2.relabel e2Labels : FoamCat P k Bool) = e2TgtObj q r p by
          dsimp only [X2, X1, X, e2SrcObj, e2TgtObj, FoamCat.subdivide, FoamCat.relabel]
          rw [e2_web q r p, e2_shift_eq q r p]))))

/-- Actual source vertex of `e2` indexed by a vertex tuple. -/
theorem e2_src_vertex_v (u : (Bool × (Bool × Unit)) × Bool) :
    ((middleR1Context (P := P) (k := k)).plug negativeCurl).complex.X.X u =
      e2SrcObj u.1.1 u.1.2.1 u.2 :=
  (congrArg ((middleR1Context (P := P) (k := k)).plug negativeCurl).complex.X.X
    (rfl : u = ((u.1.1, (u.1.2.1, ())), u.2))).trans (e2_src_vertex u.1.1 u.1.2.1 u.2)

/-- Actual target vertex of `e2` indexed by a source vertex tuple. -/
theorem e2_tgt_vertex_u (u : (Bool × (Bool × Unit)) × Bool) :
    ((closeZeroContext (P := P) (k := k)).plug (rightSigned true false false)).complex.X.X
      (e2Vertex u) = e2TgtObj u.1.1 u.1.2.1 u.2 :=
  (congrArg ((closeZeroContext (P := P) (k := k)).plug (rightSigned true false false)).complex.X.X
    (rfl : e2Vertex u = ((u.1.1, u.1.2.1), u.2))).trans (e2_tgt_vertex u.1.1 u.1.2.1 u.2)

/-- Wrapped term recut for `e2` at actual diagram vertices. -/
def e2Term (v : (Bool × (Bool × Unit)) × Bool) : FoamCat.WebRecut
    (((middleR1Context (P := P) (k := k)).plug negativeCurl).complex.X.X v)
    (((closeZeroContext (P := P) (k := k)).plug (rightSigned true false false)).complex.X.X
      (e2Vertex v)) :=
  (FoamCat.WebRecut.identify (e2_src_vertex_v v)).then
    ((e2Program v.1.1 v.1.2.1 v.2).then
      (FoamCat.WebRecut.identify (e2_tgt_vertex_u v).symm))

/-- State extension computed by `e2Program`. -/
def extendE2 (σ : E1TgtArcs → Bool) : Arcs → Bool
  | .inl (.inl 0) => σ (.inl (.inr (.inl true)))
  | .inl (.inl 1) => σ (.inl (.inl true))
  | .inl (.inl 2) => σ (.inl (.inl false))
  | .inl (.inr 0) => σ (.inl (.inr (.inl true)))
  | .inl (.inr 1) => σ (.inl (.inr (.inr ())))
  | .inl (.inr 2) => σ (.inl (.inr (.inl false)))
  | .inr 0 => σ (.inl (.inr (.inl true)))
  | .inr 1 => σ (.inr true)
  | .inr 2 => σ (.inr false)

/-- Admissibility equivalence under `extendE2`. -/
theorem extendE2_adm (q r p : Bool) (σ : E1TgtArcs → Bool) :
    (e2TgtWeb q r p).Adm (extendE2 σ) ↔ (e2SrcWeb q r p).Adm σ := by
  rw [← e2_web q r p, Web.relabel_adm, Web.subdivide_adm, Web.subdivide_adm]
  have h : ((extendE2 σ ∘ e2Labels) ∘ some) ∘ some = σ := by
    funext x; rcases x with (((_ | _) | ((_ | _) | ⟨⟩)) | (_ | _)) <;> rfl
  rw [h]
  simp [extendE2, e2Labels]

/-- Exact matrix entries of `e2Program`. -/
theorem e2Program_val (q r p : Bool) (σ : E1TgtArcs → Bool) (τ : Arcs → Bool) :
    (e2Program (P := P) (k := k) q r p).iso.hom.val σ τ =
      Web.chi ((e2SrcWeb q r p).Adm σ ∧ τ = extendE2 σ) := by
  dsimp [e2Program, FoamCat.WebRecut.iso]
  simp only [← Category.assoc]
  rw [comp_webShiftEq_val (e2_web q r p) (e2_shift_eq q r p)]
  change (((e2SrcWeb q r p).insertMat (.inl (.inr (.inl true))) ⬝
    ((e2SrcWeb q r p).subdivide (.inl (.inr (.inl true)))).insertMat none) ⬝
    (((e2SrcWeb q r p).subdivide (.inl (.inr (.inl true)))).subdivide none).relabelMat
      e2Labels) σ τ = _
  rw [Matrix.mul_assoc, Web.insertMat_mul_apply, Web.insertMat_mul_apply]
  simp only [Web.subdivide_adm, Web.relabelMat, Web.extend, Web.chi_mul_chi]
  apply Web.chi_congr
  simp [funext_iff, Option.forall, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ,
    e2Labels, extendE2, Function.comp_def]
  grind

/-- Transported matrix entries of `e2Term`. -/
theorem e2Term_transport_val (u : (Bool × (Bool × Unit)) × Bool)
    (σ : E1TgtArcs → Bool) (τ : Arcs → Bool) :
    (eqToHom (e2_src_vertex_v (P := P) (k := k) u).symm ≫
      (e2Term u).iso.hom ≫ eqToHom (e2_tgt_vertex_u u)).val σ τ =
      Web.chi ((e2SrcWeb u.1.1 u.1.2.1 u.2).Adm σ ∧ τ = extendE2 σ) := by
  rw [e2Term, identify_then_cancel (e2_src_vertex_v u) (e2_tgt_vertex_u u)
    (e2Program u.1.1 u.1.2.1 u.2), e2Program_val]

private theorem e2Term_transport_mat_v (u : (Bool × (Bool × Unit)) × Bool) :
    (eqToHom (e2_src_vertex_v (P := P) (k := k) u).symm ≫
      (e2Term u).iso.hom ≫ eqToHom (e2_tgt_vertex_u u)).val =
      fun s t => Web.chi ((e2SrcWeb u.1.1 u.1.2.1 u.2).Adm s ∧ t = extendE2 s) :=
  funext fun s => funext fun t => e2Term_transport_val u s t

/-- Explicit matrix of the transported `e2` source differential. -/
def e2SrcDiffMat (q r p q' r' p' : Bool) : Matrix (E1TgtArcs → Bool) (E1TgtArcs → Bool) R :=
  if q = false ∧ q' = true ∧ r = r' ∧ p = p' then
    Matrix.diagonal fun σ =>
      Web.chi ((e2SrcWeb q r p).Adm σ ∧ σ (.inl (.inl false)) = σ (.inl (.inl true))) *
        (P.r (σ (.inl (.inl false))) : R)
  else if r = false ∧ r' = true ∧ q = q' ∧ p = p' then
    (parity q : R) • Matrix.diagonal fun σ =>
      Web.chi ((e2SrcWeb q r p).Adm σ ∧
        σ (.inl (.inr (.inl false))) = σ (.inl (.inr (.inl true)))) *
        (P.r (σ (.inl (.inr (.inl false)))) : R)
  else if p = false ∧ p' = true ∧ q = q' ∧ r = r' then
    (parity (q != r) : R) • Matrix.diagonal fun σ =>
      Web.chi ((e2SrcWeb q r p).Adm σ ∧ σ (.inr false) = σ (.inr true)) * (P.r (σ (.inr false)) : R)
  else 0

/-- Explicit matrix of the transported `e2` target differential. -/
def e2TgtDiffMat (q r p q' r' p' : Bool) : Matrix (Arcs → Bool) (Arcs → Bool) R :=
  if q = false ∧ q' = true ∧ r = r' ∧ p = p' then
    Matrix.diagonal fun τ =>
      Web.chi ((e2TgtWeb q r p).Adm τ ∧ τ (.inl (.inl 1)) = τ (.inl (.inl 2))) *
        (P.r (τ (.inl (.inl 1))) : R)
  else if r = false ∧ r' = true ∧ q = q' ∧ p = p' then
    (parity q : R) • Matrix.diagonal fun τ =>
      Web.chi ((e2TgtWeb q r p).Adm τ ∧ τ (.inl (.inr 0)) = τ (.inl (.inr 2))) *
        (P.r (τ (.inl (.inr 0))) : R)
  else if p = false ∧ p' = true ∧ q = q' ∧ r = r' then
    (parity (q != r) : R) • Matrix.diagonal fun τ =>
      Web.chi ((e2TgtWeb q r p).Adm τ ∧ τ (.inr 1) = τ (.inr 2)) * (P.r (τ (.inr 1)) : R)
  else 0

/-- Admissibility characterization for `e2SrcWeb q r p`. -/
theorem e2Src_adm_iff (q r p : Bool) (σ : E1TgtArcs → Bool) :
    (e2SrcWeb q r p).Adm σ ↔
      σ (.inl (.inr (.inl r))) = σ (.inl (.inl false)) ∧
      σ (.inr (!p)) = σ (.inl (.inr (.inl false))) ∧
      σ (.inl (.inr (.inl (!r)))) = σ (.inl (.inr (.inl true))) ∧
      σ (.inl (.inl (!q))) = σ (.inl (.inr (.inr ()))) ∧
      σ (.inl (.inr (.inr ()))) = σ (.inr true) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [e2SrcWeb, middleTripleWeb_next] using
        h (.inl (.inl false)) (by rintro ⟨(_ | _), hc⟩ <;> cases hc)
    · simpa [e2SrcWeb, middleTripleWeb_next] using
        h (.inl (.inr (.inl false))) (by rintro ⟨(_ | _), hc⟩ <;> cases hc)
    · simpa [e2SrcWeb, middleTripleWeb_next] using
        h (.inl (.inr (.inl true))) (by rintro ⟨(_ | _), hc⟩ <;> cases hc)
    · simpa [e2SrcWeb, middleTripleWeb_next] using
        h (.inl (.inr (.inr ()))) (by rintro ⟨(_ | _), hc⟩ <;> cases hc)
    · simpa [e2SrcWeb, middleTripleWeb_next] using
        h (.inr true) (by rintro ⟨(_ | _), hc⟩ <;> cases hc)
  · rintro ⟨h1, h2, h3, h4, h5⟩ x hx
    rcases x with (((_ | _) | ((_ | _) | ⟨⟩)) | (_ | _))
    · simpa [e2SrcWeb, middleTripleWeb_next] using h1
    · exact (hx ⟨true, rfl⟩).elim
    · simpa [e2SrcWeb, middleTripleWeb_next] using h2
    · simpa [e2SrcWeb, middleTripleWeb_next] using h3
    · simpa [e2SrcWeb, middleTripleWeb_next] using h4
    · exact (hx ⟨false, rfl⟩).elim
    · simpa [e2SrcWeb, middleTripleWeb_next] using h5

private theorem middleLayer_d_false_true :
    ((middleLayerContext (P := P) (k := k)).plug negativeCurl).complex.d (false, ()) (true, ()) =
      (FoamCat.reindex middleEmb).map
        (FoamCat.tensor.map ((FoamCat.negCurl (P := P) (k := k)).d false true)
          (𝟙 (straightWire (P := P) (k := k)))) := by
  change (FoamCat.reindex middleEmb).map
    (FoamCat.tensor.map ((FoamCat.negCurl (P := P) (k := k)).d false true)
        ((𝟙 (Cx.single (straightWire (P := P) (k := k)) 0).X) () ()) +
      FoamCat.tensor.map ((FoamCat.negCurl (P := P) (k := k)).sgn false true)
        ((Cx.single (straightWire (P := P) (k := k)) 0).d () ())) = _
  rw [Mat_.id_apply_self]
  have hz : (Cx.single (straightWire (P := P) (k := k)) 0).d () () = 0 := rfl
  rw [hz, Pairing.map_zero_right, add_zero]
  rfl

private theorem twoNeg_d_of_ne (q q' : Bool) (h : ¬(q = false ∧ q' = true)) :
    (twoNeg (P := P) (k := k)).complex.d q q' = 0 := by
  cases q <;> cases q' <;> first | rfl | exact (h ⟨rfl, rfl⟩).elim

private theorem twoPos_d_of_ne (p p' : Bool) (h : ¬(p = false ∧ p' = true)) :
    (twoPos (P := P) (k := k)).complex.d p p' = 0 := by
  cases p <;> cases p' <;> first | rfl | exact (h ⟨rfl, rfl⟩).elim

private theorem midCurl_d_of_ne (r r' : Bool) (h : ¬(r = false ∧ r' = true)) :
    ((middleLayerContext (P := P) (k := k)).plug negativeCurl).complex.d (r, ()) (r', ()) = 0 := by
  refine Classical.byContradiction fun hn => ?_
  have hd := ((middleLayerContext (P := P) (k := k)).plug negativeCurl).complex.d_deg
    (r, ()) (r', ()) hn
  cases r <;> cases r'
  · exact (by decide : (0 : ℤ) ≠ 0 + 1) hd
  · exact h ⟨rfl, rfl⟩
  · exact (by decide : (0 : ℤ) ≠ 1 + 1) hd
  · exact (by decide : (1 : ℤ) ≠ 1 + 1) hd

private theorem sgn_of_ne {C : Type} (K : Cx (FoamCat P k C)) {a b : K.X.ι} (h : a ≠ b) :
    K.sgn a b = 0 := by
  change Int.negOnePow _ • (𝟙 K.X) a b = 0
  rw [Mat_.id_apply_of_ne _ a b h, smul_zero]

private theorem middleLayer_curl_d_tr :
    (eqToHom (middleLayer_curl_vertex (P := P) (k := k) false).symm ≫
      ((middleLayerContext (P := P) (k := k)).plug negativeCurl).complex.d (false, ()) (true, ()) ≫
      eqToHom (middleLayer_curl_vertex true)).val =
      Matrix.diagonal fun u : Bool ⊕ Unit → Bool =>
        Web.chi ((middleLayerWeb false).Adm u ∧ u (.inl false) = u (.inl true)) *
          (P.r (u (.inl false)) : R) := by
  rw [middleLayer_d_false_true]
  have h := transport_rt_left (negCurl_vertex (P := P) (k := k) false) (negCurl_vertex true)
    (rfl : straightWire (P := P) (k := k) = _) middleEmb _ _ (negCurl_d_tr (P := P))
    (middleLayer_curl_vertex false) (middleLayer_curl_vertex true)
  rw [h]
  exact diag_left_collapse (fun _ ha => (rt_web_adm_lr ha).1) _ _

private theorem twoNeg_deg_pow (q : Bool) :
    ((((twoNeg (P := P) (k := k)).complex.deg q).negOnePow : ℤ) : R) = (parity q : R) := by
  cases q <;> rfl

private theorem stack2_neg_mid_deg_pow (q r : Bool) :
    ((((stack2 (twoNeg (P := P) (k := k))
      (middleLayerContext.plug negativeCurl)).complex.deg (q, (r, ()))).negOnePow : ℤ) : R) =
      (parity (q != r) : R) := by
  cases q <;> cases r <;> rfl

private theorem second_false_deg_pow (q : Bool) :
    ((((second (P := P) (k := k) false).complex.deg q).negOnePow : ℤ) : R) = (parity q : R) := by
  cases q <;> rfl

private theorem stack3_right_deg_pow (q r : Bool) :
    ((((stack (second (P := P) (k := k) false)
      (first false)).complex.deg (q, r)).negOnePow : ℤ) : R) = (parity (q != r) : R) := by
  cases q <;> cases r <;> rfl

private theorem stack3_triple_d_left (U V W : Diagram P k (Fin 3))
    {u u' : U.complex.X.ι} {v : V.complex.X.ι} {w : W.complex.X.ι}
    (hv : V.complex.d v v = 0) (hw : W.complex.d w w = 0) :
    (stack (stack U V) W).complex.d ((u, v), w) ((u', v), w) =
      (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue (Equiv.sumComm (Fin 3) (Fin 3))).map
        (FoamCat.tensor.map
          ((FoamCat.reindex stackingBoundary).map
            ((FoamCat.reglue (Equiv.sumComm (Fin 3) (Fin 3))).map
              (FoamCat.tensor.map (U.complex.d u u') (𝟙 (V.complex.X.X v)))))
          (𝟙 (W.complex.X.X w)))) := by
  rw [stack3_d_apply, Mat_.id_apply_self, hw, Pairing.map_zero_right, add_zero,
    stack3_d_apply, Mat_.id_apply_self, hv, Pairing.map_zero_right, add_zero]

private theorem stack3_triple_d_mid (U V W : Diagram P k (Fin 3))
    {u : U.complex.X.ι} {v v' : V.complex.X.ι} {w : W.complex.X.ι}
    (hv : v ≠ v') (hw : W.complex.d w w = 0) :
    (stack (stack U V) W).complex.d ((u, v), w) ((u, v'), w) =
      (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue (Equiv.sumComm (Fin 3) (Fin 3))).map
        (FoamCat.tensor.map
          ((FoamCat.reindex stackingBoundary).map
            ((FoamCat.reglue (Equiv.sumComm (Fin 3) (Fin 3))).map
              (FoamCat.tensor.map ((U.complex.deg u).negOnePow • 𝟙 (U.complex.X.X u))
                (V.complex.d v v'))))
          (𝟙 (W.complex.X.X w)))) := by
  rw [stack3_d_apply, Mat_.id_apply_self, hw, Pairing.map_zero_right, add_zero,
    stack3_d_apply, Mat_.id_apply_of_ne _ v v' hv, Pairing.map_zero_right, zero_add]
  change (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue _).map (FoamCat.tensor.map
    ((FoamCat.reindex stackingBoundary).map ((FoamCat.reglue _).map (FoamCat.tensor.map
      ((U.complex.deg u).negOnePow • ((𝟙 U.complex.X) u u)) _))) _)) = _
  rw [Mat_.id_apply_self]

private theorem stack3_triple_d_right (U V W : Diagram P k (Fin 3))
    {u : U.complex.X.ι} {v : V.complex.X.ι} {w w' : W.complex.X.ι} (hw : w ≠ w') :
    (stack (stack U V) W).complex.d ((u, v), w) ((u, v), w') =
      (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue (Equiv.sumComm (Fin 3) (Fin 3))).map
        (FoamCat.tensor.map (((stack U V).complex.deg (u, v)).negOnePow •
          𝟙 ((stack U V).complex.X.X (u, v))) (W.complex.d w w'))) := by
  rw [stack3_d_apply, Mat_.id_apply_of_ne _ w w' hw, Pairing.map_zero_right, zero_add]
  change (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue _).map (FoamCat.tensor.map
    (((stack U V).complex.deg (u, v)).negOnePow • ((𝟙 (stack U V).complex.X) (u, v) (u, v))) _)) = _
  rw [Mat_.id_apply_self]

private theorem stack3_triple_d_zero (U V W : Diagram P k (Fin 3))
    {u u' : U.complex.X.ι} {v v' : V.complex.X.ι} {w w' : W.complex.X.ι}
    (h1 : U.complex.d u u' = 0 ∨ v ≠ v' ∨ w ≠ w')
    (h2 : u ≠ u' ∨ V.complex.d v v' = 0 ∨ w ≠ w')
    (h3 : (u, v) ≠ (u', v') ∨ W.complex.d w w' = 0) :
    (stack (stack U V) W).complex.d ((u, v), w) ((u', v'), w') = 0 := by
  rw [stack3_d_apply]
  have hb : FoamCat.tensor.map ((stack U V).complex.sgn (u, v) (u', v'))
      (W.complex.d w w') = 0 := by
    rcases h3 with h | h
    · rw [sgn_of_ne _ h, Pairing.map_zero_left]
    · rw [h, Pairing.map_zero_right]
  have ha : FoamCat.tensor.map ((stack U V).complex.d (u, v) (u', v'))
      ((𝟙 W.complex.X) w w') = 0 := by
    by_cases hw : w = w'
    · subst hw
      rw [stack3_d_apply]
      have ha1 : FoamCat.tensor.map (U.complex.d u u') ((𝟙 V.complex.X) v v') = 0 := by
        rcases h1 with h | h | h
        · rw [h, Pairing.map_zero_left]
        · rw [Mat_.id_apply_of_ne _ v v' h, Pairing.map_zero_right]
        · exact (h rfl).elim
      have ha2 : FoamCat.tensor.map (U.complex.sgn u u') (V.complex.d v v') = 0 := by
        rcases h2 with h | h | h
        · rw [sgn_of_ne _ h, Pairing.map_zero_left]
        · rw [h, Pairing.map_zero_right]
        · exact (h rfl).elim
      rw [ha1, ha2, add_zero, Functor.map_zero, Functor.map_zero, Pairing.map_zero_left]
    · rw [Mat_.id_apply_of_ne _ w w' hw, Pairing.map_zero_right]
  rw [ha, hb, add_zero, Functor.map_zero, Functor.map_zero]

private theorem stack2_triple_d_zero' (U V W : Diagram P k Bool)
    {u u' : U.complex.X.ι} {v v' : V.complex.X.ι} {w w' : W.complex.X.ι}
    (h1 : U.complex.d u u' = 0 ∨ v ≠ v' ∨ w ≠ w')
    (h2 : u ≠ u' ∨ V.complex.d v v' = 0 ∨ w ≠ w')
    (h3 : (u, v) ≠ (u', v') ∨ W.complex.d w w' = 0) :
    (stack2 (stack2 U V) W).complex.d ((u, v), w) ((u', v'), w') = 0 :=
  stack2_triple_d_zero U V W u u' v v' w w' h1 h2 h3

private theorem transport_zero_val {C : Type} {X Y X' Y' : FoamCat P k C}
    (hX : X = X') (hY : Y = Y') {f : X ⟶ Y} (hf : f = 0) :
    (eqToHom hX.symm ≫ f ≫ eqToHom hY).val = 0 := by
  subst hf; simp

private theorem stack2_e2_src_vertex (q r p : Bool) :
    (stack2 (stack2 (twoNeg (P := P) (k := k))
      (middleLayerContext.plug negativeCurl)) twoPos).complex.X.X ((q, (r, ())), p) =
      e2SrcObj q r p :=
  stack2_obj_mk (stack2_obj_mk (twoNeg_vertex q) (middleLayer_curl_vertex r)) (twoPos_vertex p)

private theorem e2_src_d_val_q (r p : Bool) :
    (eqToHom (stack2_e2_src_vertex (P := P) (k := k) false r p).symm ≫
      (stack2 (stack2 (twoNeg (P := P) (k := k))
        (middleLayerContext.plug negativeCurl)) twoPos).complex.d
        ((false, (r, ())), p) ((true, (r, ())), p) ≫
      eqToHom (stack2_e2_src_vertex true r p)).val = e2SrcDiffMat (P := P) false r p true r p := by
  let hM (q : Bool) := stack2_obj_mk (twoNeg_vertex (P := P) (k := k) q)
    (middleLayer_curl_vertex r)
  rw [stack2_triple_d_left twoNeg (middleLayerContext.plug negativeCurl) twoPos
    _ _ _ _ (midCurl_d_of_ne r r (by simp)) (twoPos_d_of_ne p p (by simp))]
  have h1 := transport_stack2_left (twoNeg_vertex (P := P) (k := k) false) (twoNeg_vertex true)
    (middleLayer_curl_vertex r) _ _ (twoNeg_d_tr (P := P)) (hM false) (hM true)
  rw [diag_left_collapse (fun _ ha => (stack2Web_adm_lr ha).1) _ _] at h1
  have h2 := transport_stack2_left (hM false) (hM true) (twoPos_vertex p) _ _ h1
    (stack2_e2_src_vertex false r p) (stack2_e2_src_vertex true r p)
  rw [h2, diag_left_collapse (fun _ ha => (stack2Web_adm_lr ha).1) _ _]
  simp only [e2SrcDiffMat, and_self, ite_true]
  rfl

private theorem e2_src_d_val_r (q p : Bool) :
    (eqToHom (stack2_e2_src_vertex (P := P) (k := k) q false p).symm ≫
      (stack2 (stack2 (twoNeg (P := P) (k := k))
        (middleLayerContext.plug negativeCurl)) twoPos).complex.d
        ((q, (false, ())), p) ((q, (true, ())), p) ≫
      eqToHom (stack2_e2_src_vertex q true p)).val = e2SrcDiffMat (P := P) q false p q true p := by
  let hM (r : Bool) := stack2_obj_mk (twoNeg_vertex (P := P) (k := k) q)
    (middleLayer_curl_vertex r)
  rw [stack2_triple_d_mid twoNeg (middleLayerContext.plug negativeCurl) twoPos
    _ _ _ _ (fun h => Bool.false_ne_true (congrArg Prod.fst h)) (twoPos_d_of_ne p p (by simp))]
  have h1 := transport_stack2_unit_right (twoNeg_vertex (P := P) (k := k) q)
    (middleLayer_curl_vertex false) (middleLayer_curl_vertex true)
    ((twoNeg (P := P) (k := k)).complex.deg q).negOnePow
    _ _ (middleLayer_curl_d_tr (P := P)) (hM false) (hM true)
  rw [diag_right_collapse (fun _ ha => (stack2Web_adm_lr ha).2) _ _, twoNeg_deg_pow] at h1
  have h2 := transport_stack2_left (hM false) (hM true) (twoPos_vertex p) _ _ h1
    (stack2_e2_src_vertex q false p) (stack2_e2_src_vertex q true p)
  rw [h2, diag_left_smul_collapse (fun _ ha => (stack2Web_adm_lr ha).1) _ _ _]
  simp only [e2SrcDiffMat, Bool.false_eq_true, and_false, false_and, ite_false, and_self, ite_true]
  rfl

private theorem e2_src_d_val_p (q r : Bool) :
    (eqToHom (stack2_e2_src_vertex (P := P) (k := k) q r false).symm ≫
      (stack2 (stack2 (twoNeg (P := P) (k := k))
        (middleLayerContext.plug negativeCurl)) twoPos).complex.d
        ((q, (r, ())), false) ((q, (r, ())), true) ≫
      eqToHom (stack2_e2_src_vertex q r true)).val = e2SrcDiffMat (P := P) q r false q r true := by
  let hM := stack2_obj_mk (twoNeg_vertex (P := P) (k := k) q) (middleLayer_curl_vertex r)
  rw [stack2_triple_d_right twoNeg (middleLayerContext.plug negativeCurl) twoPos
    _ _ _ _ (fun h => Bool.false_ne_true h)]
  have h1 := transport_stack2_unit_right hM (twoPos_vertex (P := P) (k := k) false)
    (twoPos_vertex true)
    ((stack2 (twoNeg (P := P) (k := k))
      (middleLayerContext.plug negativeCurl)).complex.deg (q, (r, ()))).negOnePow
    _ _ (twoPos_d_tr (P := P)) (stack2_e2_src_vertex q r false) (stack2_e2_src_vertex q r true)
  simp only [Bool.not_false] at h1
  rw [h1, diag_right_collapse (fun _ ha => (stack2Web_adm_lr ha).2) _ _, stack2_neg_mid_deg_pow]
  simp only [e2SrcDiffMat, Bool.false_eq_true, and_false, ite_false, and_self, ite_true]
  rfl

private theorem e2_src_d_zero (q r p q' r' p' : Bool)
    (hq : ¬(q = false ∧ q' = true ∧ r = r' ∧ p = p'))
    (hr : ¬(r = false ∧ r' = true ∧ q = q' ∧ p = p'))
    (hp : ¬(p = false ∧ p' = true ∧ q = q' ∧ r = r')) :
    (stack2 (stack2 (twoNeg (P := P) (k := k))
      (middleLayerContext.plug negativeCurl)) twoPos).complex.d
      ((q, (r, ())), p) ((q', (r', ())), p') = 0 := by
  refine stack2_triple_d_zero' twoNeg (middleLayerContext.plug negativeCurl) twoPos ?_ ?_ ?_
  · by_cases hpp : p = p'
    · by_cases hrr : r = r'
      · exact Or.inl (twoNeg_d_of_ne q q' fun h => hq ⟨h.1, h.2, hrr, hpp⟩)
      · exact Or.inr (Or.inl fun h => hrr (congrArg Prod.fst h))
    · exact Or.inr (Or.inr hpp)
  · by_cases hpp : p = p'
    · by_cases hqq : q = q'
      · exact Or.inr (Or.inl (midCurl_d_of_ne r r' fun h => hr ⟨h.1, h.2, hqq, hpp⟩))
      · exact Or.inl hqq
    · exact Or.inr (Or.inr hpp)
  · by_cases hqr : (q, (r, ())) = (q', (r', ()))
    · rcases Prod.mk.inj hqr with ⟨hqq, hrr⟩
      exact Or.inr (twoPos_d_of_ne p p' fun h => hp ⟨h.1, h.2, hqq, congrArg Prod.fst hrr⟩)
    · exact Or.inl hqr

private theorem e2_src_d_val (q r p q' r' p' : Bool) :
    (eqToHom (stack2_e2_src_vertex (P := P) (k := k) q r p).symm ≫
      (stack2 (stack2 (twoNeg (P := P) (k := k))
        (middleLayerContext.plug negativeCurl)) twoPos).complex.d
        ((q, (r, ())), p) ((q', (r', ())), p') ≫
      eqToHom (stack2_e2_src_vertex q' r' p')).val = e2SrcDiffMat (P := P) q r p q' r' p' := by
  by_cases hq : q = false ∧ q' = true ∧ r = r' ∧ p = p'
  · rcases hq with ⟨rfl, rfl, rfl, rfl⟩
    exact e2_src_d_val_q r p
  · by_cases hr : r = false ∧ r' = true ∧ q = q' ∧ p = p'
    · rcases hr with ⟨rfl, rfl, rfl, rfl⟩
      exact e2_src_d_val_r q p
    · by_cases hp : p = false ∧ p' = true ∧ q = q' ∧ r = r'
      · rcases hp with ⟨rfl, rfl, rfl, rfl⟩
        exact e2_src_d_val_p q r
      · rw [transport_zero_val (stack2_e2_src_vertex q r p) (stack2_e2_src_vertex q' r' p')
          (e2_src_d_zero q r p q' r' p' hq hr hp)]
        simp only [e2SrcDiffMat, hq, hr, hp, ite_false]

private theorem first_true_d_of_ne (i i' : Bool) (h : ¬(i = false ∧ i' = true)) :
    (first (P := P) (k := k) true).complex.d i i' = 0 := by
  cases i <;> cases i' <;> first | rfl | exact (h ⟨rfl, rfl⟩).elim

private theorem first_false_d_of_ne (i i' : Bool) (h : ¬(i = false ∧ i' = true)) :
    (first (P := P) (k := k) false).complex.d i i' = 0 := by
  cases i <;> cases i' <;> first | rfl | exact (h ⟨rfl, rfl⟩).elim

private theorem second_true_d_of_ne (i i' : Bool) (h : ¬(i = false ∧ i' = true)) :
    (second (P := P) (k := k) true).complex.d i i' = 0 := by
  cases i <;> cases i' <;> first | rfl | exact (h ⟨rfl, rfl⟩).elim

private theorem second_false_d_of_ne (i i' : Bool) (h : ¬(i = false ∧ i' = true)) :
    (second (P := P) (k := k) false).complex.d i i' = 0 := by
  cases i <;> cases i' <;> first | rfl | exact (h ⟨rfl, rfl⟩).elim

private theorem e2_tgt_d_val_q (r p : Bool) :
    (eqToHom (e2_tgt_vertex (P := P) (k := k) false r p).symm ≫
      ((closeZeroContext (P := P) (k := k)).plug (rightSigned true false false)).complex.d
        ((false, r), p) ((true, r), p) ≫
      eqToHom (e2_tgt_vertex true r p)).val = e2TgtDiffMat (P := P) false r p true r p := by
  let hM (q : Bool) := stack3_obj_mk (second_negative_obj (P := P) (k := k) q)
    (first_negative_obj r)
  let hS (q : Bool) := stack3_obj_mk (hM q) (second_positive_obj p)
  let hZ (q : Bool) := closeZero_obj_mk (hS q)
  rw [diagram_eq_transport_d (congrArg closeZeroContext.plug rightSigned_eq) HEq.rfl HEq.rfl
    (e2_tgt_vertex false r p) (e2_tgt_vertex true r p) (hZ false) (hZ true)]
  rw [closeZero_d_apply, stack3_triple_d_left (second false) (first false) (second true)
    (first_false_d_of_ne r r (by simp)) (second_true_d_of_ne p p (by simp))]
  have h1 := transport_stack3_left (second_negative_obj (P := P) (k := k) false)
    (second_negative_obj true) (first_negative_obj r) _ _ (second_false_d_tr (P := P))
    (hM false) (hM true)
  rw [diag_left_collapse (fun _ ha => (rrt_web_adm_lr ha).1) _ _] at h1
  have h2 := transport_stack3_left (hM false) (hM true) (second_positive_obj p) _ _ h1
    (hS false) (hS true)
  rw [diag_left_collapse (fun _ ha => (rrt_web_adm_lr ha).1) _ _] at h2
  have h3 := transport_closeZero (hS false) (hS true) _ _ h2 (hZ false) (hZ true)
  rw [h3, diag_reindex_collapse]
  simp only [e2TgtDiffMat, and_self, ite_true]
  rfl

private theorem e2_tgt_d_val_r (q p : Bool) :
    (eqToHom (e2_tgt_vertex (P := P) (k := k) q false p).symm ≫
      ((closeZeroContext (P := P) (k := k)).plug (rightSigned true false false)).complex.d
        ((q, false), p) ((q, true), p) ≫
      eqToHom (e2_tgt_vertex q true p)).val = e2TgtDiffMat (P := P) q false p q true p := by
  let hM (r : Bool) := stack3_obj_mk (second_negative_obj (P := P) (k := k) q)
    (first_negative_obj r)
  let hS (r : Bool) := stack3_obj_mk (hM r) (second_positive_obj p)
  let hZ (r : Bool) := closeZero_obj_mk (hS r)
  rw [diagram_eq_transport_d (congrArg closeZeroContext.plug rightSigned_eq) HEq.rfl HEq.rfl
    (e2_tgt_vertex q false p) (e2_tgt_vertex q true p) (hZ false) (hZ true)]
  rw [closeZero_d_apply, stack3_triple_d_mid (second false) (first false) (second true)
    Bool.false_ne_true (second_true_d_of_ne p p (by simp))]
  have h1 := transport_stack3_unit_right (second_negative_obj (P := P) (k := k) q)
    (first_negative_obj false) (first_negative_obj true)
    ((second (P := P) (k := k) false).complex.deg q).negOnePow
    _ _ (first_false_d_tr (P := P)) (hM false) (hM true)
  rw [diag_right_collapse (fun _ ha => (rrt_web_adm_lr ha).2) _ _, second_false_deg_pow] at h1
  have h2 := transport_stack3_left (hM false) (hM true) (second_positive_obj p) _ _ h1
    (hS false) (hS true)
  rw [diag_left_smul_collapse (fun _ ha => (rrt_web_adm_lr ha).1) _ _ _] at h2
  have h3 := transport_closeZero (hS false) (hS true) _ _ h2 (hZ false) (hZ true)
  rw [h3, diag_reindex_smul_collapse]
  simp only [e2TgtDiffMat, Bool.false_eq_true, and_false, false_and, ite_false, and_self, ite_true]
  rfl

private theorem e2_tgt_d_val_p (q r : Bool) :
    (eqToHom (e2_tgt_vertex (P := P) (k := k) q r false).symm ≫
      ((closeZeroContext (P := P) (k := k)).plug (rightSigned true false false)).complex.d
        ((q, r), false) ((q, r), true) ≫
      eqToHom (e2_tgt_vertex q r true)).val = e2TgtDiffMat (P := P) q r false q r true := by
  let hM := stack3_obj_mk (second_negative_obj (P := P) (k := k) q) (first_negative_obj r)
  let hS (p : Bool) := stack3_obj_mk hM (second_positive_obj p)
  let hZ (p : Bool) := closeZero_obj_mk (hS p)
  rw [diagram_eq_transport_d (congrArg closeZeroContext.plug rightSigned_eq) HEq.rfl HEq.rfl
    (e2_tgt_vertex q r false) (e2_tgt_vertex q r true) (hZ false) (hZ true)]
  rw [closeZero_d_apply, stack3_triple_d_right (second false) (first false) (second true)
    Bool.false_ne_true]
  have h1 := transport_stack3_unit_right hM (second_positive_obj (P := P) (k := k) false)
    (second_positive_obj true)
    ((stack (second (P := P) (k := k) false) (first false)).complex.deg (q, r)).negOnePow
    _ _ (second_true_d_tr (P := P)) (hS false) (hS true)
  simp only [Bool.not_false] at h1
  rw [diag_right_collapse (fun _ ha => (rrt_web_adm_lr ha).2) _ _, stack3_right_deg_pow] at h1
  have h2 := transport_closeZero (hS false) (hS true) _ _ h1 (hZ false) (hZ true)
  simp only [Bool.not_false] at h2
  rw [h2, diag_reindex_smul_collapse]
  simp only [e2TgtDiffMat, Bool.false_eq_true, and_false, ite_false, and_self, ite_true]
  rfl

private theorem e2_tgt_d_val (q r p q' r' p' : Bool) :
    (eqToHom (e2_tgt_vertex (P := P) (k := k) q r p).symm ≫
      ((closeZeroContext (P := P) (k := k)).plug (rightSigned true false false)).complex.d
        ((q, r), p) ((q', r'), p') ≫
      eqToHom (e2_tgt_vertex q' r' p')).val = e2TgtDiffMat (P := P) q r p q' r' p' := by
  by_cases hq : q = false ∧ q' = true ∧ r = r' ∧ p = p'
  · rcases hq with ⟨rfl, rfl, rfl, rfl⟩
    exact e2_tgt_d_val_q r p
  · by_cases hr : r = false ∧ r' = true ∧ q = q' ∧ p = p'
    · rcases hr with ⟨rfl, rfl, rfl, rfl⟩
      exact e2_tgt_d_val_r q p
    · by_cases hp : p = false ∧ p' = true ∧ q = q' ∧ r = r'
      · rcases hp with ⟨rfl, rfl, rfl, rfl⟩
        exact e2_tgt_d_val_p q r
      · apply transport_hom_val (e2_tgt_vertex q r p) (e2_tgt_vertex q' r' p')
        intro σ τ
        rw [closeZero_d_apply]
        simp only [e2TgtDiffMat, hq, hr, hp, ite_false, Matrix.zero_apply]
        have hd0 : (rightSigned (P := P) (k := k) true false false).complex.d
            ((q, r), p) ((q', r'), p') = 0 := by
          refine diagram_eq_d_zero rightSigned_eq HEq.rfl HEq.rfl ?_
          refine stack3_triple_d_zero (second false) (first false) (second true) ?_ ?_ ?_
          · by_cases hpp : p = p'
            · by_cases hrr : r = r'
              · exact Or.inl (second_false_d_of_ne q q' fun h => hq ⟨h.1, h.2, hrr, hpp⟩)
              · exact Or.inr (Or.inl hrr)
            · exact Or.inr (Or.inr hpp)
          · by_cases hpp : p = p'
            · by_cases hqq : q = q'
              · exact Or.inr (Or.inl (first_false_d_of_ne r r' fun h => hr ⟨h.1, h.2, hqq, hpp⟩))
              · exact Or.inl hqq
            · exact Or.inr (Or.inr hpp)
          · by_cases hqr : (q, r) = (q', r')
            · rcases Prod.mk.inj hqr with ⟨hqq, hrr⟩
              exact Or.inr (second_true_d_of_ne p p' fun h => hp ⟨h.1, h.2, hqq, hrr⟩)
            · exact Or.inl hqr
        rw [hd0, Functor.map_zero, FoamCat.zero_val, Matrix.zero_apply]

omit [Invertible (2 : R)] in
private theorem e2_diff_commutes (q r p q' r' p' : Bool) :
    e2SrcDiffMat (P := P) q r p q' r' p' ⬝
      (fun s t => Web.chi ((e2SrcWeb q' r' p').Adm s ∧ t = extendE2 s)) =
    (fun s t => Web.chi ((e2SrcWeb q r p).Adm s ∧ t = extendE2 s)) ⬝
      e2TgtDiffMat (P := P) q r p q' r' p' := by
  ext σ τ
  by_cases hq : q = false ∧ q' = true ∧ r = r' ∧ p = p'
  · rcases hq with ⟨rfl, rfl, rfl, rfl⟩
    simp only [e2SrcDiffMat, e2TgtDiffMat, and_self, ite_true, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
    by_cases hτ : τ = extendE2 σ
    · subst τ
      rw [extendE2_adm]
      by_cases ha : (e2SrcWeb false r p).Adm σ ∧ σ (.inl (.inl false)) = σ (.inl (.inl true))
      · have ht : (e2SrcWeb true r p).Adm σ := by
          rw [e2Src_adm_iff] at ha ⊢; grind
        have ha' : (e2SrcWeb false r p).Adm σ ∧ σ (.inl (.inl true)) = σ (.inl (.inl false)) :=
          ⟨ha.1, ha.2.symm⟩
        have hr : (P.r (σ (.inl (.inl true))) : R) = (P.r (σ (.inl (.inl false))) : R) := by
          rw [ha.2]
        dsimp only [extendE2]
        rw [Web.chi_pos ha, Web.chi_pos (⟨ht, rfl⟩ : (e2SrcWeb true r p).Adm σ ∧ _),
          Web.chi_pos (⟨ha.1, rfl⟩ : (e2SrcWeb false r p).Adm σ ∧ _), Web.chi_pos ha', hr]
        simp only [one_mul, mul_one]
      · have hna : ¬((e2SrcWeb false r p).Adm σ ∧
            extendE2 σ (.inl (.inl 1)) = extendE2 σ (.inl (.inl 2))) := by
          simpa [extendE2, eq_comm] using ha
        simp [ha, hna, Web.chi]
    · simp [hτ, Web.chi]
  · by_cases hr : r = false ∧ r' = true ∧ q = q' ∧ p = p'
    · rcases hr with ⟨rfl, rfl, rfl, rfl⟩
      simp only [e2SrcDiffMat, e2TgtDiffMat, Bool.false_eq_true, and_false,
        false_and, ite_false, and_self, ite_true, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hτ : τ = extendE2 σ
      · subst τ
        rw [extendE2_adm]
        by_cases ha : (e2SrcWeb q false p).Adm σ ∧
            σ (.inl (.inr (.inl false))) = σ (.inl (.inr (.inl true)))
        · have ht : (e2SrcWeb q true p).Adm σ := by
            rw [e2Src_adm_iff] at ha ⊢; grind
          have ha' : (e2SrcWeb q false p).Adm σ ∧
              σ (.inl (.inr (.inl true))) = σ (.inl (.inr (.inl false))) :=
            ⟨ha.1, ha.2.symm⟩
          have hrr : (P.r (σ (.inl (.inr (.inl true)))) : R) =
              (P.r (σ (.inl (.inr (.inl false)))) : R) := by rw [ha.2]
          dsimp only [extendE2]
          rw [Web.chi_pos ha, Web.chi_pos (⟨ht, rfl⟩ : (e2SrcWeb q true p).Adm σ ∧ _),
            Web.chi_pos (⟨ha.1, rfl⟩ : (e2SrcWeb q false p).Adm σ ∧ _), Web.chi_pos ha', hrr]
          simp only [one_mul, mul_one, smul_eq_mul]
        · have hna : ¬((e2SrcWeb q false p).Adm σ ∧
              extendE2 σ (.inl (.inr 0)) = extendE2 σ (.inl (.inr 2))) := by
            simpa [extendE2, eq_comm] using ha
          simp [ha, hna, Web.chi]
      · simp [hτ, Web.chi]
    · by_cases hp : p = false ∧ p' = true ∧ q = q' ∧ r = r'
      · rcases hp with ⟨rfl, rfl, rfl, rfl⟩
        simp only [e2SrcDiffMat, e2TgtDiffMat, Bool.false_eq_true, and_false,
          ite_false, and_self, ite_true, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases hτ : τ = extendE2 σ
        · subst τ
          rw [extendE2_adm]
          by_cases ha : (e2SrcWeb q r false).Adm σ ∧ σ (.inr false) = σ (.inr true)
          · have ht : (e2SrcWeb q r true).Adm σ := by
              rw [e2Src_adm_iff] at ha ⊢; grind
            have ha' : (e2SrcWeb q r false).Adm σ ∧ σ (.inr true) = σ (.inr false) :=
              ⟨ha.1, ha.2.symm⟩
            have hpp : (P.r (σ (.inr true)) : R) = (P.r (σ (.inr false)) : R) := by rw [ha.2]
            dsimp only [extendE2]
            rw [Web.chi_pos ha, Web.chi_pos (⟨ht, rfl⟩ : (e2SrcWeb q r true).Adm σ ∧ _),
              Web.chi_pos (⟨ha.1, rfl⟩ : (e2SrcWeb q r false).Adm σ ∧ _), Web.chi_pos ha', hpp]
            simp only [one_mul, mul_one, smul_eq_mul]
          · have hna : ¬((e2SrcWeb q r false).Adm σ ∧
                extendE2 σ (.inr 1) = extendE2 σ (.inr 2)) := by
              simpa [extendE2, eq_comm] using ha
            simp [ha, hna, Web.chi]
        · simp [hτ, Web.chi]
      · simp only [e2SrcDiffMat, e2TgtDiffMat, hq, hr, hp, ite_false, Matrix.zero_mul,
          Matrix.mul_zero, Matrix.zero_apply]

private theorem e2_src_d_val_v (u v : (Bool × (Bool × Unit)) × Bool) :
    (eqToHom (e2_src_vertex_v (P := P) (k := k) u).symm ≫
      ((middleR1Context (P := P) (k := k)).plug negativeCurl).complex.d u v ≫
      eqToHom (e2_src_vertex_v v)).val =
      e2SrcDiffMat (P := P) u.1.1 u.1.2.1 u.2 v.1.1 v.1.2.1 v.2 := by
  have hu : HEq u (((u.1.1, (u.1.2.1, ())), u.2) :
      (stack2 (stack2 (twoNeg (P := P) (k := k))
        (middleLayerContext.plug negativeCurl)) twoPos).complex.X.ι) := by
    rcases u with ⟨⟨q, ⟨r, ⟨⟩⟩⟩, p⟩; exact HEq.rfl
  have hv : HEq v (((v.1.1, (v.1.2.1, ())), v.2) :
      (stack2 (stack2 (twoNeg (P := P) (k := k))
        (middleLayerContext.plug negativeCurl)) twoPos).complex.X.ι) := by
    rcases v with ⟨⟨q', ⟨r', ⟨⟩⟩⟩, p'⟩; exact HEq.rfl
  rw [diagram_eq_transport_d (middleR1_plug_eq negativeCurl) hu hv
    (e2_src_vertex_v u) (e2_src_vertex_v v)
    (stack2_e2_src_vertex u.1.1 u.1.2.1 u.2) (stack2_e2_src_vertex v.1.1 v.1.2.1 v.2)]
  exact e2_src_d_val u.1.1 u.1.2.1 u.2 v.1.1 v.1.2.1 v.2

private theorem e2_tgt_d_val_uv (u v : (Bool × (Bool × Unit)) × Bool) :
    (eqToHom (e2_tgt_vertex_u (P := P) (k := k) u).symm ≫
      ((closeZeroContext (P := P) (k := k)).plug (rightSigned true false false)).complex.d
        (e2Vertex u) (e2Vertex v) ≫
      eqToHom (e2_tgt_vertex_u v)).val =
      e2TgtDiffMat (P := P) u.1.1 u.1.2.1 u.2 v.1.1 v.1.2.1 v.2 :=
  (d_transport_idx_eq ((closeZeroContext (P := P) (k := k)).plug
    (rightSigned true false false)).complex
    (rfl : e2Vertex u = ((u.1.1, u.1.2.1), u.2))
    (rfl : e2Vertex v = ((v.1.1, v.1.2.1), v.2))
    (e2_tgt_vertex_u u) (e2_tgt_vertex_u v)
    (e2_tgt_vertex u.1.1 u.1.2.1 u.2) (e2_tgt_vertex v.1.1 v.1.2.1 v.2)).trans
    (e2_tgt_d_val u.1.1 u.1.2.1 u.2 v.1.1 v.1.2.1 v.2)

/-- All 64 differential squares of `e2` commute with zero Koszul sign (`+1`). -/
theorem e2_edge (u v : (Bool × (Bool × Unit)) × Bool) :
    ((middleR1Context (P := P) (k := k)).plug negativeCurl).complex.d u v ≫
      (e2Term v).iso.hom = (e2Term u).iso.hom ≫
        ((closeZeroContext (P := P) (k := k)).plug (rightSigned true false false)).complex.d
          (e2Vertex u) (e2Vertex v) :=
  square_of_transport_val
    (e2_src_vertex_v (P := P) (k := k) u) (e2_src_vertex_v (P := P) (k := k) v)
    (e2_tgt_vertex_u (P := P) (k := k) u) (e2_tgt_vertex_u (P := P) (k := k) v)
    (e2_src_d_val_v (P := P) (k := k) u v)
    (e2_tgt_d_val_uv (P := P) (k := k) u v)
    (e2Term_transport_mat_v (P := P) (k := k) u)
    (e2Term_transport_mat_v (P := P) (k := k) v)
    (rfl : (e2SrcObj (P := P) (k := k) v.1.1 v.1.2.1 v.2).E = E1TgtArcs)
    (rfl : (e2TgtObj (P := P) (k := k) u.1.1 u.1.2.1 u.2).E = Arcs)
    (fun σ τ => by
      have h := congrFun (congrFun
        (e2_diff_commutes (P := P) u.1.1 u.1.2.1 u.2 v.1.1 v.1.2.1 v.2) σ) τ
      simp only [Matrix.mul_apply] at h
      exact h)

/-- Constructed `CubeRecut` for `e2` (8-vertex cube, zero Koszul sign). -/
def e2 : CubeRecut
    ((middleR1Context (P := P) (k := k)).plug negativeCurl).complex
    ((closeZeroContext (P := P) (k := k)).plug (rightSigned true false false)).complex where
  vertex := e2Vertex
  term := e2Term
  degree := fun ⟨⟨q, ⟨r, ()⟩⟩, p⟩ => by cases q <;> cases r <;> cases p <;> rfl
  edge := e2_edge

/-! ### Recut `e3`: `antiR2Context(antiparallelBigon)` ≅ `closeZeroContext(leftSigned + - -)` -/

/-- Six-arc type of `antiR2Context.plug antiparallelBigon`. -/
abbrev E3SrcArcs := (Bool ⊕ Bool) ⊕ Bool

/-- Vertex bijection for `e3`: `((i, l), j) ↦ ((i, j), l)`. -/
def e3Vertex : (Bool × Bool) × Bool ≃ (Bool × Bool) × Bool where
  toFun v := ((v.1.1, v.2), v.1.2)
  invFun v := ((v.1.1, v.2), v.1.2)
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

/-- Koszul parity bit of `e3`: odd precisely when both `j = true` and `l = true`. -/
def e3Odd (v : (Bool × Bool) × Bool) : Bool := v.2 && v.1.2

/-- Source web of `e3` at `((i, l), j)`. -/
def e3SrcWeb (i l j : Bool) : Web Bool E3SrcArcs :=
  (((Web.bigonResolution i l).tensor (Web.smoothing j)).reglue antiPerm).reindex antiEmb

/-- Target web of `e3` at `((i, j), l)`: `leftSigned true false false` closed on cut `0`. -/
def e3TgtWeb (i j l : Bool) : Web Bool Arcs :=
  (resolution true (!i) j l).reindex closeZeroEmb

/-- Successor table of `e3SrcWeb i l j`. -/
theorem e3SrcWeb_next (i l j : Bool) (x : E3SrcArcs) :
    (e3SrcWeb i l j).next x = match x with
      | .inl (.inl false) => .inl (.inr l)
      | .inl (.inl true) => .inr j
      | .inl (.inr false) => .inl (.inl (!i))
      | .inl (.inr true) => .inl (.inl i)
      | .inr false => .inl (.inr (!l))
      | .inr true => .inr (!j) := by
  let U := (Web.bigonResolution i l).tensor (Web.smoothing j)
  rcases x with ((_ | _) | (_ | _)) | (_ | _)
  · exact (Web.reglue_next_of_notMem U antiPerm (by
      rintro ⟨((_ | _) | (_ | _)), hc⟩ <;>
        simp [U, Web.tensor, Web.bigonResolution_out] at hc)).trans
      (congrArg Sum.inl (Web.bigonResolution_next i l (.inl false)))
  · exact (Web.reglue_next_out U antiPerm (.inl false)).trans (by cases j <;> rfl)
  · exact (Web.reglue_next_of_notMem U antiPerm (by
      rintro ⟨((_ | _) | (_ | _)), hc⟩ <;>
        simp [U, Web.tensor, Web.bigonResolution_out] at hc)).trans
      (congrArg Sum.inl (Web.bigonResolution_next i l (.inr false)))
  · exact (Web.reglue_next_out U antiPerm (.inl true)).trans
      (congrArg Sum.inl (Web.bigonResolution_next i l (.inl true)))
  · exact (Web.reglue_next_out U antiPerm (.inr false)).trans
      (congrArg Sum.inl (Web.bigonResolution_next i l (.inr true)))
  · exact (Web.reglue_next_out U antiPerm (.inr true)).trans (by cases j <;> rfl)

/-- Fixed relabeling from three subdivisions of `e3SrcWeb` to `e3TgtWeb`. -/
def e3Labels : Option (Option (Option E3SrcArcs)) ≃ Arcs where
  toFun
    | some (some (some (.inl (.inl false)))) => .inl (.inl 0)
    | some (some (some (.inl (.inl true)))) => .inl (.inl 2)
    | some (some (some (.inl (.inr false)))) => .inr 0
    | some (some (some (.inl (.inr true)))) => .inr 2
    | some (some (some (.inr false))) => .inl (.inr 2)
    | some (some (some (.inr true))) => .inl (.inl 1)
    | some (some none) => .inl (.inr 1)
    | some none => .inr 1
    | none => .inl (.inr 0)
  invFun
    | .inl (.inl 0) => some (some (some (.inl (.inl false))))
    | .inl (.inl 2) => some (some (some (.inl (.inl true))))
    | .inr 0 => some (some (some (.inl (.inr false))))
    | .inr 2 => some (some (some (.inl (.inr true))))
    | .inl (.inr 2) => some (some (some (.inr false)))
    | .inl (.inl 1) => some (some (some (.inr true)))
    | .inl (.inr 1) => some (some none)
    | .inr 1 => some none
    | .inl (.inr 0) => none
  left_inv := by rintro (_ | (_ | (_ | (((_ | _) | (_ | _)) | (_ | _))))) <;> rfl
  right_inv := by rintro ((i | i) | i) <;> fin_cases i <;> rfl

/-- Second subdivision site of `e3`, depending on `j`. -/
def e3Sub2 (j : Bool) : Option E3SrcArcs :=
  if j then some (.inr false) else none

/-- Third subdivision site of `e3`, depending on `i`. -/
def e3Sub3 (i : Bool) : Option (Option E3SrcArcs) :=
  some (some (.inl (.inl (!i))))

/-- Three subdivisions turn `e3SrcWeb i l j` into `e3TgtWeb i j l` for all `(i, l, j)`. -/
theorem e3_web (i l j : Bool) :
    ((((e3SrcWeb i l j).subdivide (.inr true)).subdivide (e3Sub2 j)).subdivide
      (e3Sub3 i)).relabel e3Labels = e3TgtWeb i j l := by
  apply Web.ext
  · apply Equiv.ext
    rintro ((c | c) | c) <;> fin_cases c <;> cases i <;> cases l <;> cases j
    all_goals
      simp [e3SrcWeb_next, e3TgtWeb, resolution_next, successor, smoothing, e3Sub2, e3Sub3,
        e3Labels, Web.relabel, Web.subdivide, Web.surgery, Web.addCircle, swap_apply_def]
  · apply Function.Embedding.ext
    rintro (_ | _) <;> rfl

/-- Normalized source object of `e3`. -/
def e3SrcObj (i l j : Bool) : FoamCat P k Bool :=
  ⟨E3SrcArcs, e3SrcWeb i l j,
    ((bif i then 0 else -1) + (bif l then 1 else 0)) + (bif j then 1 else 0)⟩

/-- Normalized target object of `e3`. -/
def e3TgtObj (i j l : Bool) : FoamCat P k Bool :=
  ⟨Arcs, e3TgtWeb i j l,
    (crossingDegree true i + crossingDegree false j) + crossingDegree false l⟩

/-- Shift arithmetic equality between `e3SrcObj` and `e3TgtObj`. -/
theorem e3_shift_eq (i l j : Bool) :
    ((bif i then 0 else -1) + (bif l then 1 else 0)) + (bif j then 1 else 0 : ℤ) =
      (crossingDegree true i + crossingDegree false j) + crossingDegree false l := by
  cases i <;> cases l <;> cases j <;> rfl

/-- Actual source vertex of `e3`. -/
theorem e3_src_vertex (i l j : Bool) :
    ((antiR2Context (P := P) (k := k)).plug antiparallelBigon).complex.X.X ((i, l), j) =
      e3SrcObj i l j := by
  change (FoamCat.reindex antiEmb).obj ((FoamCat.reglue antiPerm).obj
    (FoamCat.tensorObj (FoamCat.RII.antiCx.X.X (i, l))
      ((twoNeg (P := P) (k := k)).complex.X.X j))) = _
  rw [FoamCat.antiparallel_resolution_obj]
  cases i <;> cases l <;> cases j
  all_goals
    simp only [twoNeg, Diagram.complex, FoamCat.negCrossing, Cx.twoTerm, Cx.twoTermX,
      FoamCat.surgery, FoamCat.twoArcs, FoamCat.reindex, FoamCat.reglue,
      FoamCat.tensorObj, e3SrcObj, e3SrcWeb, Web.surgery, Web.smoothing, cond]
    rfl

/-- Actual target vertex of `e3`. -/
theorem e3_tgt_vertex (i j l : Bool) :
    ((closeZeroContext (P := P) (k := k)).plug (leftSigned true false false)).complex.X.X
      ((i, j), l) = e3TgtObj i j l := by
  change (FoamCat.reindex closeZeroEmb).obj
    ((leftSigned (P := P) (k := k) true false false).complex.X.X ((i, j), l)) = e3TgtObj i j l
  simp only [leftSigned, stack_obj]
  simp only [first_positive_obj, second_negative_obj, first_negative_obj]
  rfl

/-- Finite 3-subdivision `WebRecut` for `e3`. -/
def e3Program (i l j : Bool) :
    FoamCat.WebRecut (e3SrcObj (P := P) (k := k) i l j) (e3TgtObj i j l) :=
  let X := e3SrcObj (P := P) (k := k) i l j
  let X1 := X.subdivide (.inr true)
  let X2 := X1.subdivide (e3Sub2 j)
  let X3 := X2.subdivide (e3Sub3 i)
  (FoamCat.WebRecut.subdivide X (.inr true)).then
    ((FoamCat.WebRecut.subdivide X1 (e3Sub2 j)).then
      ((FoamCat.WebRecut.subdivide X2 (e3Sub3 i)).then
        ((FoamCat.WebRecut.relabel X3 e3Labels).then
          (.identify (show (X3.relabel e3Labels : FoamCat P k Bool) = e3TgtObj i j l by
            dsimp only [X3, X2, X1, X, e3SrcObj, e3TgtObj, FoamCat.subdivide, FoamCat.relabel]
            rw [e3_web i l j, e3_shift_eq i l j])))))

/-- Signed block isomorphism for `e3` at actual diagram vertices. -/
def e3Block (v : (Bool × Bool) × Bool) :
    ((antiR2Context (P := P) (k := k)).plug antiparallelBigon).complex.X.X v ≅
    ((closeZeroContext (P := P) (k := k)).plug (leftSigned true false false)).complex.X.X
      (e3Vertex v) :=
  signIso (e3Odd v)
    ((eqToIso (e3_src_vertex v.1.1 v.1.2 v.2)).trans
      ((e3Program v.1.1 v.1.2 v.2).iso.trans (eqToIso (e3_tgt_vertex v.1.1 v.2 v.1.2).symm)))

/-- State extension computed by `e3Program`. -/
def extendE3 (i j : Bool) (σ : E3SrcArcs → Bool) : Arcs → Bool
  | .inl (.inl 0) => σ (.inl (.inl false))
  | .inl (.inl 1) => σ (.inr true)
  | .inl (.inl 2) => σ (.inl (.inl true))
  | .inl (.inr 0) => σ (.inl (.inl (!i)))
  | .inl (.inr 1) => σ (.inr true)
  | .inl (.inr 2) => σ (.inr false)
  | .inr 0 => σ (.inl (.inr false))
  | .inr 1 => σ (.inr (!j))
  | .inr 2 => σ (.inl (.inr true))

/-- Admissibility equivalence under `extendE3`. -/
theorem extendE3_adm (i l j : Bool) (σ : E3SrcArcs → Bool) :
    (e3TgtWeb i j l).Adm (extendE3 i j σ) ↔ (e3SrcWeb i l j).Adm σ := by
  rw [← e3_web i l j, Web.relabel_adm, Web.subdivide_adm, Web.subdivide_adm, Web.subdivide_adm]
  have h : (((extendE3 i j σ ∘ e3Labels) ∘ some) ∘ some) ∘ some = σ := by
    funext x; rcases x with ((_ | _) | (_ | _)) | (_ | _) <;> rfl
  rw [h]
  cases i <;> cases j <;> simp [extendE3, e3Labels, e3Sub2, e3Sub3]

/-- Exact matrix entries of `e3Program`. -/
theorem e3Program_val (i l j : Bool) (σ : E3SrcArcs → Bool) (τ : Arcs → Bool) :
    (e3Program (P := P) (k := k) i l j).iso.hom.val σ τ =
      Web.chi ((e3SrcWeb i l j).Adm σ ∧ τ = extendE3 i j σ) := by
  dsimp [e3Program, FoamCat.WebRecut.iso]
  simp only [← Category.assoc]
  rw [comp_webShiftEq_val (e3_web i l j) (e3_shift_eq i l j)]
  change ((((e3SrcWeb i l j).insertMat (.inr true) ⬝
    ((e3SrcWeb i l j).subdivide (.inr true)).insertMat (e3Sub2 j)) ⬝
    (((e3SrcWeb i l j).subdivide (.inr true)).subdivide (e3Sub2 j)).insertMat (e3Sub3 i)) ⬝
    ((((e3SrcWeb i l j).subdivide (.inr true)).subdivide (e3Sub2 j)).subdivide
      (e3Sub3 i)).relabelMat e3Labels) σ τ = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Web.insertMat_mul_apply, Web.insertMat_mul_apply,
    Web.insertMat_mul_apply]
  simp only [Web.subdivide_adm, Web.relabelMat, Web.extend, Web.chi_mul_chi]
  apply Web.chi_congr
  cases i <;> cases j <;>
    simp [funext_iff, Option.forall, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ,
      e3Sub2, e3Sub3, e3Labels, extendE3, Function.comp_def] <;> grind

/-- Transported matrix entries of `e3Block`. -/
theorem e3Block_transport_val (i l j : Bool) (σ : E3SrcArcs → Bool) (τ : Arcs → Bool) :
    (eqToHom (e3_src_vertex (P := P) (k := k) i l j).symm ≫
      (e3Block ((i, l), j)).hom ≫ eqToHom (e3_tgt_vertex i j l)).val σ τ =
      (parity (e3Odd ((i, l), j)) : R) *
        Web.chi ((e3SrcWeb i l j).Adm σ ∧ τ = extendE3 i j σ) := by
  have h : eqToHom (e3_src_vertex (P := P) (k := k) i l j).symm ≫
      (e3Block ((i, l), j)).hom ≫ eqToHom (e3_tgt_vertex i j l) =
      (signIso (e3Odd ((i, l), j)) (e3Program i l j).iso).hom := by
    cases hodd : e3Odd ((i, l), j) <;>
      simp [e3Block, signIso, hodd, Category.assoc]
  rw [h, signIso_hom_val, Matrix.smul_apply, e3Program_val, smul_eq_mul]

/-- Inverse matrix entries of `e3Program` at the oriented vertex `((true, false), false)`. -/
theorem e3Program_oriented_inv_val (τ : Arcs → Bool) (σ : E3SrcArcs → Bool) :
    (e3Program (P := P) (k := k) true false false).iso.inv.val τ σ =
      Web.chi ((e3SrcWeb true false false).Adm σ ∧ τ = extendE3 true false σ) := by
  have h1 : (e3Program (P := P) (k := k) true false false).iso.inv.val =
      ((e3TgtWeb true false false).proj ⬝
        (((((e3SrcWeb true false false).subdivide (.inr true)).subdivide
          (e3Sub2 false)).subdivide (e3Sub3 true)).relabelMat e3Labels).transpose) ⬝
      ((((((e3SrcWeb true false false).subdivide (.inr true)).subdivide
          (e3Sub2 false)).insertMat (e3Sub3 true)).transpose ⬝
        (((e3SrcWeb true false false).subdivide (.inr true)).insertMat (e3Sub2 false)).transpose) ⬝
        ((e3SrcWeb true false false).insertMat (.inr true)).transpose) := by
    dsimp [e3Program, FoamCat.WebRecut.iso, FoamCat.relabelIso, FoamCat.subdivisionIso]
    simp only [FoamCat.comp_val, FoamCat.homMk_val]
    rw [webEq_val (show (⟨Arcs, e3TgtWeb true false false, 0⟩ : FoamCat P k Bool) =
      ⟨Arcs, ((((e3SrcWeb true false false).subdivide (.inr true)).subdivide
        (e3Sub2 false)).subdivide (e3Sub3 true)).relabel e3Labels, 0⟩ by
      rw [e3_web true false false])]
    rw [e3_web true false false]
    simp only [Matrix.mul_assoc]
    rfl
  rw [h1]
  have hmul {I J : Type} [Fintype J] [DecidableEq J] (W : Web Bool J) (a : J)
      (M : Matrix I (Option J → Bool) R) (u : I) (s : J → Bool) :
      (M ⬝ (W.insertMat a).transpose) u s =
        Web.chi (W.Adm s) * M u (Web.extend (s a) s) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Web.extend (s a) s)]
    · simp only [Matrix.transpose_apply, Web.insertMat, and_true, mul_comm]
    · intro x _ hx
      simp [Matrix.transpose_apply, Web.insertMat, Web.chi, hx]
    · simp
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hmul, hmul, hmul, Web.proj, Matrix.diagonal_mul]
  rw [← e3_web true false false, Web.relabel_adm]
  simp only [Matrix.transpose_apply, Web.relabelMat, Web.subdivide_adm, Web.extend,
    Web.chi_mul_chi]
  apply Web.chi_congr
  simp [funext_iff, Option.forall, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ,
    e3Sub2, e3Sub3, e3Labels, extendE3, Function.comp_def]
  grind

/-- Admissibility characterization for `e3SrcWeb i l j`. -/
theorem e3Src_adm_iff (i l j : Bool) (σ : E3SrcArcs → Bool) :
    (e3SrcWeb i l j).Adm σ ↔
      σ (.inl (.inr l)) = σ (.inl (.inl false)) ∧
      σ (.inr j) = σ (.inl (.inl true)) ∧
      σ (.inl (.inl (!i))) = σ (.inl (.inr false)) ∧
      σ (.inl (.inr (!l))) = σ (.inr false) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [e3SrcWeb_next] using h (.inl (.inl false)) (by rintro ⟨(_ | _), hc⟩ <;> cases hc)
    · simpa [e3SrcWeb_next] using h (.inl (.inl true)) (by rintro ⟨(_ | _), hc⟩ <;> cases hc)
    · simpa [e3SrcWeb_next] using h (.inl (.inr false)) (by rintro ⟨(_ | _), hc⟩ <;> cases hc)
    · simpa [e3SrcWeb_next] using h (.inr false) (by rintro ⟨(_ | _), hc⟩ <;> cases hc)
  · rintro ⟨h1, h2, h3, h4⟩ x hx
    rcases x with ((_ | _) | (_ | _)) | (_ | _)
    · simpa [e3SrcWeb_next] using h1
    · simpa [e3SrcWeb_next] using h2
    · simpa [e3SrcWeb_next] using h3
    · exact (hx ⟨false, rfl⟩).elim
    · simpa [e3SrcWeb_next] using h4
    · exact (hx ⟨true, rfl⟩).elim

/-- Explicit matrix of the transported `e3` source differential. -/
def e3SrcDiffMat (i l j i' l' j' : Bool) : Matrix (E3SrcArcs → Bool) (E3SrcArcs → Bool) R :=
  if i = false ∧ i' = true ∧ l = l' ∧ j = j' then
    Matrix.diagonal fun σ =>
      Web.chi ((e3SrcWeb i l j).Adm σ ∧ σ (.inl (.inl false)) = σ (.inl (.inl true))) *
        (P.r (σ (.inl (.inl false))) : R)
  else if l = false ∧ l' = true ∧ i = i' ∧ j = j' then
    (parity (!i) : R) • Matrix.diagonal fun σ =>
      Web.chi ((e3SrcWeb i l j).Adm σ ∧ σ (.inl (.inr false)) = σ (.inl (.inr true))) *
        (P.r (σ (.inl (.inr false))) : R)
  else if j = false ∧ j' = true ∧ i = i' ∧ l = l' then
    (parity ((!i) != l) : R) • Matrix.diagonal fun σ =>
      Web.chi ((e3SrcWeb i l j).Adm σ ∧ σ (.inr false) = σ (.inr true)) *
        (P.r (σ (.inr false)) : R)
  else 0

/-- Explicit matrix of the transported `e3` target differential. -/
def e3TgtDiffMat (i j l i' j' l' : Bool) : Matrix (Arcs → Bool) (Arcs → Bool) R :=
  if i = false ∧ i' = true ∧ j = j' ∧ l = l' then
    Matrix.diagonal fun τ =>
      Web.chi ((e3TgtWeb i j l).Adm τ ∧ τ (.inl (.inl 0)) = τ (.inl (.inl 2))) *
        (P.r (τ (.inl (.inl 0))) : R)
  else if j = false ∧ j' = true ∧ i = i' ∧ l = l' then
    (parity (!i) : R) • Matrix.diagonal fun τ =>
      Web.chi ((e3TgtWeb i j l).Adm τ ∧ τ (.inl (.inr 1)) = τ (.inl (.inr 2))) *
        (P.r (τ (.inl (.inr 1))) : R)
  else if l = false ∧ l' = true ∧ i = i' ∧ j = j' then
    (parity ((!i) != j) : R) • Matrix.diagonal fun τ =>
      Web.chi ((e3TgtWeb i j l).Adm τ ∧ τ (.inr 0) = τ (.inr 2)) *
        (P.r (τ (.inr 0)) : R)
  else 0

private theorem antiCx_d_zero (u v : Bool × Bool)
    (h : FoamCat.RII.cubeDegree v ≠ FoamCat.RII.cubeDegree u + 1) :
    (FoamCat.RII.antiCx (P := P) (k := k)).d u v = 0 :=
  Classical.byContradiction fun hn => h (FoamCat.RII.antiCx.d_deg u v hn)

private theorem antiR2_d_apply (U : Diagram P k Bool)
    (u u' : U.complex.X.ι) (j j' : (twoNeg (P := P) (k := k)).complex.X.ι) :
    ((antiR2Context (P := P) (k := k)).plug U).complex.d (u, j) (u', j') =
      (FoamCat.reindex antiEmb).map ((FoamCat.reglue antiPerm).map
        (FoamCat.tensor.map (U.complex.d u u') ((𝟙 (twoNeg (P := P) (k := k)).complex.X) j j') +
          FoamCat.tensor.map (U.complex.sgn u u') ((twoNeg (P := P) (k := k)).complex.d j j'))) :=
  rfl

private theorem antiR2_d_left (U : Diagram P k Bool)
    {u u' : U.complex.X.ι} {j : (twoNeg (P := P) (k := k)).complex.X.ι}
    (hj : (twoNeg (P := P) (k := k)).complex.d j j = 0) :
    ((antiR2Context (P := P) (k := k)).plug U).complex.d (u, j) (u', j) =
      (FoamCat.reindex antiEmb).map ((FoamCat.reglue antiPerm).map
        (FoamCat.tensor.map (U.complex.d u u')
          (𝟙 ((twoNeg (P := P) (k := k)).complex.X.X j)))) := by
  rw [antiR2_d_apply, Mat_.id_apply_self, hj, Pairing.map_zero_right, add_zero]

private theorem antiR2_d_right (U : Diagram P k Bool)
    {u : U.complex.X.ι} {j j' : (twoNeg (P := P) (k := k)).complex.X.ι} (hj : j ≠ j') :
    ((antiR2Context (P := P) (k := k)).plug U).complex.d (u, j) (u, j') =
      (FoamCat.reindex antiEmb).map ((FoamCat.reglue antiPerm).map
        (FoamCat.tensor.map ((U.complex.deg u).negOnePow • 𝟙 (U.complex.X.X u))
          ((twoNeg (P := P) (k := k)).complex.d j j'))) := by
  rw [antiR2_d_apply, Mat_.id_apply_of_ne _ j j' hj, Pairing.map_zero_right, zero_add]
  change (FoamCat.reindex antiEmb).map ((FoamCat.reglue antiPerm).map
    (FoamCat.tensor.map ((U.complex.deg u).negOnePow • ((𝟙 U.complex.X) u u)) _)) = _
  rw [Mat_.id_apply_self]

private theorem antiR2_d_zero (U : Diagram P k Bool)
    {u u' : U.complex.X.ι} {j j' : (twoNeg (P := P) (k := k)).complex.X.ι}
    (h1 : U.complex.d u u' = 0 ∨ j ≠ j')
    (h2 : u ≠ u' ∨ (twoNeg (P := P) (k := k)).complex.d j j' = 0) :
    ((antiR2Context (P := P) (k := k)).plug U).complex.d (u, j) (u', j') = 0 := by
  rw [antiR2_d_apply]
  have ha : FoamCat.tensor.map (U.complex.d u u')
      ((𝟙 (twoNeg (P := P) (k := k)).complex.X) j j') = 0 := by
    rcases h1 with h | h
    · rw [h, Pairing.map_zero_left]
    · rw [Mat_.id_apply_of_ne _ j j' h, Pairing.map_zero_right]
  have hb : FoamCat.tensor.map (U.complex.sgn u u')
      ((twoNeg (P := P) (k := k)).complex.d j j') = 0 := by
    rcases h2 with h | h
    · rw [sgn_of_ne _ h, Pairing.map_zero_left]
    · rw [h, Pairing.map_zero_right]
  rw [ha, hb, add_zero, Functor.map_zero, Functor.map_zero]

private theorem anti_deg_pow (i l : Bool) :
    ((((antiparallelBigon (P := P) (k := k)).complex.deg (i, l)).negOnePow : ℤ) : R) =
      (parity ((!i) != l) : R) := by
  cases i <;> cases l <;> rfl

private theorem first_true_deg_pow (i : Bool) :
    ((((first (P := P) (k := k) true).complex.deg i).negOnePow : ℤ) : R) =
      (parity (!i) : R) := by
  cases i <;> rfl

private theorem stack3_left_deg_pow (i j : Bool) :
    ((((stack (first (P := P) (k := k) true)
      (second false)).complex.deg (i, j)).negOnePow : ℤ) : R) = (parity ((!i) != j) : R) := by
  cases i <;> cases j <;> rfl

private theorem e3_src_d_val_i (l j : Bool) :
    (eqToHom (e3_src_vertex (P := P) (k := k) false l j).symm ≫
      ((antiR2Context (P := P) (k := k)).plug antiparallelBigon).complex.d
        ((false, l), j) ((true, l), j) ≫
      eqToHom (e3_src_vertex true l j)).val = e3SrcDiffMat (P := P) false l j true l j := by
  rw [antiR2_d_left antiparallelBigon (twoNeg_d_of_ne j j (by simp))]
  have hanti : (eqToHom (anti_obj_eq (P := P) (k := k) false l).symm ≫
      (antiparallelBigon (P := P) (k := k)).complex.d (false, l) (true, l) ≫
      eqToHom (anti_obj_eq true l)).val =
      Matrix.diagonal fun u : Bool ⊕ Bool → Bool =>
        Web.chi ((Web.bigonResolution false l).Adm u ∧ u (.inl false) = u (.inl true)) *
          (P.r (u (.inl false)) : R) := by
    cases l
    · exact anti_d_ff_tf_tr
    · exact anti_d_ft_tt_tr
  have h1 := transport_rrt_left (anti_obj_eq (P := P) (k := k) false l)
    (anti_obj_eq true l) (twoNeg_vertex j) antiPerm antiEmb _ _ hanti
    (e3_src_vertex false l j) (e3_src_vertex true l j)
  rw [h1, diag_left_collapse (fun _ ha => (rrt_web_adm_lr ha).1) _ _]
  simp only [e3SrcDiffMat, and_self, ite_true]
  rfl

private theorem e3_src_d_val_l (i j : Bool) :
    (eqToHom (e3_src_vertex (P := P) (k := k) i false j).symm ≫
      ((antiR2Context (P := P) (k := k)).plug antiparallelBigon).complex.d
        ((i, false), j) ((i, true), j) ≫
      eqToHom (e3_src_vertex i true j)).val = e3SrcDiffMat (P := P) i false j i true j := by
  rw [antiR2_d_left antiparallelBigon (twoNeg_d_of_ne j j (by simp))]
  have hanti : (eqToHom (anti_obj_eq (P := P) (k := k) i false).symm ≫
      (antiparallelBigon (P := P) (k := k)).complex.d (i, false) (i, true) ≫
      eqToHom (anti_obj_eq i true)).val =
      (parity (!i) : R) • Matrix.diagonal fun u : Bool ⊕ Bool → Bool =>
        Web.chi ((Web.bigonResolution i false).Adm u ∧ u (.inr false) = u (.inr true)) *
          (P.r (u (.inr false)) : R) := by
    cases i
    · simpa [parity] using anti_d_ff_ft_tr (P := P) (k := k)
    · simpa [parity] using anti_d_tf_tt_tr (P := P) (k := k)
  have h1 := transport_rrt_left (anti_obj_eq (P := P) (k := k) i false)
    (anti_obj_eq i true) (twoNeg_vertex j) antiPerm antiEmb _ _ hanti
    (e3_src_vertex i false j) (e3_src_vertex i true j)
  rw [h1, diag_left_smul_collapse (fun _ ha => (rrt_web_adm_lr ha).1) _ _ _]
  simp only [e3SrcDiffMat, Bool.false_eq_true, and_false, false_and, ite_false, and_self, ite_true]
  rfl

private theorem e3_src_d_val_j (i l : Bool) :
    (eqToHom (e3_src_vertex (P := P) (k := k) i l false).symm ≫
      ((antiR2Context (P := P) (k := k)).plug antiparallelBigon).complex.d
        ((i, l), false) ((i, l), true) ≫
      eqToHom (e3_src_vertex i l true)).val = e3SrcDiffMat (P := P) i l false i l true := by
  rw [antiR2_d_right antiparallelBigon (fun h => Bool.false_ne_true h)]
  have h1 := transport_rrt_unit_right (anti_obj_eq (P := P) (k := k) i l)
    (twoNeg_vertex false) (twoNeg_vertex true) antiPerm antiEmb
    ((antiparallelBigon (P := P) (k := k)).complex.deg (i, l)).negOnePow
    _ _ (twoNeg_d_tr (P := P)) (e3_src_vertex i l false) (e3_src_vertex i l true)
  rw [h1, diag_right_collapse (fun _ ha => (rrt_web_adm_lr ha).2) _ _, anti_deg_pow]
  simp only [e3SrcDiffMat, Bool.false_eq_true, and_false, ite_false, and_self, ite_true]
  rfl

private theorem e3_src_d_val (i l j i' l' j' : Bool) :
    (eqToHom (e3_src_vertex (P := P) (k := k) i l j).symm ≫
      ((antiR2Context (P := P) (k := k)).plug antiparallelBigon).complex.d
        ((i, l), j) ((i', l'), j') ≫
      eqToHom (e3_src_vertex i' l' j')).val = e3SrcDiffMat (P := P) i l j i' l' j' := by
  by_cases hi : i = false ∧ i' = true ∧ l = l' ∧ j = j'
  · rcases hi with ⟨rfl, rfl, rfl, rfl⟩
    exact e3_src_d_val_i l j
  · by_cases hl : l = false ∧ l' = true ∧ i = i' ∧ j = j'
    · rcases hl with ⟨rfl, rfl, rfl, rfl⟩
      exact e3_src_d_val_l i j
    · by_cases hj : j = false ∧ j' = true ∧ i = i' ∧ l = l'
      · rcases hj with ⟨rfl, rfl, rfl, rfl⟩
        exact e3_src_d_val_j i l
      · apply transport_hom_val (e3_src_vertex i l j) (e3_src_vertex i' l' j')
        intro σ τ
        simp only [e3SrcDiffMat, hi, hl, hj, ite_false, Matrix.zero_apply]
        have hd0 : ((antiR2Context (P := P) (k := k)).plug antiparallelBigon).complex.d
            ((i, l), j) ((i', l'), j') = 0 := by
          refine antiR2_d_zero (P := P) (k := k) antiparallelBigon ?_ ?_
          · by_cases hjj : j = j'
            · refine Or.inl ?_
              have hne : ¬(i = false ∧ i' = true ∧ l = l') ∧ ¬(l = false ∧ l' = true ∧ i = i') :=
                ⟨fun h => hi ⟨h.1, h.2.1, h.2.2, hjj⟩, fun h => hl ⟨h.1, h.2.1, h.2.2, hjj⟩⟩
              cases i <;> cases l <;> cases i' <;> cases l'
              all_goals first
                | exact antiCx_d_zero _ _ (by dsimp [FoamCat.RII.cubeDegree]; decide)
                | exact (hne.1 ⟨rfl, rfl, rfl⟩).elim
                | exact (hne.2 ⟨rfl, rfl, rfl⟩).elim
            · exact Or.inr hjj
          · by_cases hil : (i, l) = (i', l')
            · rcases hil with ⟨rfl, rfl⟩
              exact Or.inr (twoNeg_d_of_ne j j' fun h => hj ⟨h.1, h.2, rfl, rfl⟩)
            · exact Or.inl hil
        rw [hd0, FoamCat.zero_val, Matrix.zero_apply]

private theorem e3_tgt_d_val_i (j l : Bool) :
    (eqToHom (e3_tgt_vertex (P := P) (k := k) false j l).symm ≫
      ((closeZeroContext (P := P) (k := k)).plug (leftSigned true false false)).complex.d
        ((false, j), l) ((true, j), l) ≫
      eqToHom (e3_tgt_vertex true j l)).val = e3TgtDiffMat (P := P) false j l true j l := by
  let hM (i : Bool) := stack3_obj_mk (first_positive_obj (P := P) (k := k) i)
    (second_negative_obj j)
  let hS (i : Bool) := stack3_obj_mk (hM i) (first_negative_obj l)
  let hZ (i : Bool) := closeZero_obj_mk (hS i)
  rw [diagram_eq_transport_d (congrArg closeZeroContext.plug leftSigned_eq) HEq.rfl HEq.rfl
    (e3_tgt_vertex false j l) (e3_tgt_vertex true j l) (hZ false) (hZ true)]
  rw [closeZero_d_apply, stack3_triple_d_left (first true) (second false) (first false)
    (second_false_d_of_ne j j (by simp)) (first_false_d_of_ne l l (by simp))]
  have h1 := transport_stack3_left (first_positive_obj (P := P) (k := k) false)
    (first_positive_obj true) (second_negative_obj j) _ _ (first_true_d_tr (P := P))
    (hM false) (hM true)
  simp only [Bool.not_false] at h1
  rw [diag_left_collapse (fun _ ha => (rrt_web_adm_lr ha).1) _ _] at h1
  have h2 := transport_stack3_left (hM false) (hM true) (first_negative_obj l) _ _ h1
    (hS false) (hS true)
  simp only [Bool.not_false] at h2
  rw [diag_left_collapse (fun _ ha => (rrt_web_adm_lr ha).1) _ _] at h2
  have h3 := transport_closeZero (hS false) (hS true) _ _ h2 (hZ false) (hZ true)
  simp only [Bool.not_false] at h3
  rw [h3, diag_reindex_collapse]
  simp only [e3TgtDiffMat, and_self, ite_true]
  rfl

private theorem e3_tgt_d_val_j (i l : Bool) :
    (eqToHom (e3_tgt_vertex (P := P) (k := k) i false l).symm ≫
      ((closeZeroContext (P := P) (k := k)).plug (leftSigned true false false)).complex.d
        ((i, false), l) ((i, true), l) ≫
      eqToHom (e3_tgt_vertex i true l)).val = e3TgtDiffMat (P := P) i false l i true l := by
  let hM (j : Bool) := stack3_obj_mk (first_positive_obj (P := P) (k := k) i)
    (second_negative_obj j)
  let hS (j : Bool) := stack3_obj_mk (hM j) (first_negative_obj l)
  let hZ (j : Bool) := closeZero_obj_mk (hS j)
  rw [diagram_eq_transport_d (congrArg closeZeroContext.plug leftSigned_eq) HEq.rfl HEq.rfl
    (e3_tgt_vertex i false l) (e3_tgt_vertex i true l) (hZ false) (hZ true)]
  rw [closeZero_d_apply, stack3_triple_d_mid (first true) (second false) (first false)
    Bool.false_ne_true (first_false_d_of_ne l l (by simp))]
  have h1 := transport_stack3_unit_right (first_positive_obj (P := P) (k := k) i)
    (second_negative_obj false) (second_negative_obj true)
    ((first (P := P) (k := k) true).complex.deg i).negOnePow
    _ _ (second_false_d_tr (P := P)) (hM false) (hM true)
  rw [diag_right_collapse (fun _ ha => (rrt_web_adm_lr ha).2) _ _, first_true_deg_pow] at h1
  have h2 := transport_stack3_left (hM false) (hM true) (first_negative_obj l) _ _ h1
    (hS false) (hS true)
  rw [diag_left_smul_collapse (fun _ ha => (rrt_web_adm_lr ha).1) _ _ _] at h2
  have h3 := transport_closeZero (hS false) (hS true) _ _ h2 (hZ false) (hZ true)
  rw [h3, diag_reindex_smul_collapse]
  simp only [e3TgtDiffMat, Bool.false_eq_true, and_false, false_and, ite_false, and_self, ite_true]
  rfl

private theorem e3_tgt_d_val_l (i j : Bool) :
    (eqToHom (e3_tgt_vertex (P := P) (k := k) i j false).symm ≫
      ((closeZeroContext (P := P) (k := k)).plug (leftSigned true false false)).complex.d
        ((i, j), false) ((i, j), true) ≫
      eqToHom (e3_tgt_vertex i j true)).val = e3TgtDiffMat (P := P) i j false i j true := by
  let hM := stack3_obj_mk (first_positive_obj (P := P) (k := k) i) (second_negative_obj j)
  let hS (l : Bool) := stack3_obj_mk hM (first_negative_obj l)
  let hZ (l : Bool) := closeZero_obj_mk (hS l)
  rw [diagram_eq_transport_d (congrArg closeZeroContext.plug leftSigned_eq) HEq.rfl HEq.rfl
    (e3_tgt_vertex i j false) (e3_tgt_vertex i j true) (hZ false) (hZ true)]
  rw [closeZero_d_apply, stack3_triple_d_right (first true) (second false) (first false)
    Bool.false_ne_true]
  have h1 := transport_stack3_unit_right hM (first_negative_obj (P := P) (k := k) false)
    (first_negative_obj true)
    ((stack (first (P := P) (k := k) true) (second false)).complex.deg (i, j)).negOnePow
    _ _ (first_false_d_tr (P := P)) (hS false) (hS true)
  rw [diag_right_collapse (fun _ ha => (rrt_web_adm_lr ha).2) _ _, stack3_left_deg_pow] at h1
  have h2 := transport_closeZero (hS false) (hS true) _ _ h1 (hZ false) (hZ true)
  rw [h2, diag_reindex_smul_collapse]
  simp only [e3TgtDiffMat, Bool.false_eq_true, and_false, ite_false, and_self, ite_true]
  rfl

private theorem e3_tgt_d_val (i j l i' j' l' : Bool) :
    (eqToHom (e3_tgt_vertex (P := P) (k := k) i j l).symm ≫
      ((closeZeroContext (P := P) (k := k)).plug (leftSigned true false false)).complex.d
        ((i, j), l) ((i', j'), l') ≫
      eqToHom (e3_tgt_vertex i' j' l')).val = e3TgtDiffMat (P := P) i j l i' j' l' := by
  by_cases hi : i = false ∧ i' = true ∧ j = j' ∧ l = l'
  · rcases hi with ⟨rfl, rfl, rfl, rfl⟩
    exact e3_tgt_d_val_i j l
  · by_cases hj : j = false ∧ j' = true ∧ i = i' ∧ l = l'
    · rcases hj with ⟨rfl, rfl, rfl, rfl⟩
      exact e3_tgt_d_val_j i l
    · by_cases hl : l = false ∧ l' = true ∧ i = i' ∧ j = j'
      · rcases hl with ⟨rfl, rfl, rfl, rfl⟩
        exact e3_tgt_d_val_l i j
      · apply transport_hom_val (e3_tgt_vertex i j l) (e3_tgt_vertex i' j' l')
        intro σ τ
        rw [closeZero_d_apply]
        simp only [e3TgtDiffMat, hi, hj, hl, ite_false, Matrix.zero_apply]
        have hd0 : (leftSigned (P := P) (k := k) true false false).complex.d
            ((i, j), l) ((i', j'), l') = 0 := by
          refine diagram_eq_d_zero leftSigned_eq HEq.rfl HEq.rfl ?_
          refine stack3_triple_d_zero (first true) (second false) (first false) ?_ ?_ ?_
          · by_cases hll : l = l'
            · by_cases hjj : j = j'
              · exact Or.inl (first_true_d_of_ne i i' fun h => hi ⟨h.1, h.2, hjj, hll⟩)
              · exact Or.inr (Or.inl hjj)
            · exact Or.inr (Or.inr hll)
          · by_cases hll : l = l'
            · by_cases hii : i = i'
              · exact Or.inr (Or.inl (second_false_d_of_ne j j' fun h => hj ⟨h.1, h.2, hii, hll⟩))
              · exact Or.inl hii
            · exact Or.inr (Or.inr hll)
          · by_cases hij : (i, j) = (i', j')
            · rcases Prod.mk.inj hij with ⟨hii, hjj⟩
              exact Or.inr (first_false_d_of_ne l l' fun h => hl ⟨h.1, h.2, hii, hjj⟩)
            · exact Or.inl hij
        rw [hd0, Functor.map_zero, FoamCat.zero_val, Matrix.zero_apply]

/-- All 64 differential squares of `e3` commute with Koszul sign `(-1)^(j && l)`. -/
theorem e3_edge (u v : (Bool × Bool) × Bool) :
    ((antiR2Context (P := P) (k := k)).plug antiparallelBigon).complex.d u v ≫
      (e3Block v).hom = (e3Block u).hom ≫
        ((closeZeroContext (P := P) (k := k)).plug (leftSigned true false false)).complex.d
          (e3Vertex u) (e3Vertex v) := by
  rcases u with ⟨⟨i, l⟩, j⟩
  rcases v with ⟨⟨i', l'⟩, j'⟩
  refine cancel_eqToHom_square (e3_src_vertex (P := P) (k := k) i l j)
    (e3_src_vertex i' l' j') (e3_tgt_vertex i j l) (e3_tgt_vertex i' j' l') ?_
  let dSrc := eqToHom (e3_src_vertex (P := P) (k := k) i l j).symm ≫
    ((antiR2Context (P := P) (k := k)).plug antiparallelBigon).complex.d
      ((i, l), j) ((i', l'), j') ≫ eqToHom (e3_src_vertex i' l' j')
  let dTgt := eqToHom (e3_tgt_vertex (P := P) (k := k) i j l).symm ≫
    ((closeZeroContext (P := P) (k := k)).plug (leftSigned true false false)).complex.d
      ((i, j), l) ((i', j'), l') ≫ eqToHom (e3_tgt_vertex i' j' l')
  let bU := eqToHom (e3_src_vertex (P := P) (k := k) i l j).symm ≫
    (e3Block ((i, l), j)).hom ≫ eqToHom (e3_tgt_vertex i j l)
  let bV := eqToHom (e3_src_vertex (P := P) (k := k) i' l' j').symm ≫
    (e3Block ((i', l'), j')).hom ≫ eqToHom (e3_tgt_vertex i' j' l')
  change dSrc ≫ bV = bU ≫ dTgt
  apply FoamCat.hom_ext
  rw [comp_val_apply dSrc bV, comp_val_apply bU dTgt]
  have hdSrc : dSrc.val = e3SrcDiffMat (P := P) i l j i' l' j' := e3_src_d_val i l j i' l' j'
  have hdTgt : dTgt.val = e3TgtDiffMat (P := P) i j l i' j' l' := e3_tgt_d_val i j l i' j' l'
  have hbU : bU.val = fun s t => (parity (e3Odd ((i, l), j)) : R) *
      Web.chi ((e3SrcWeb i l j).Adm s ∧ t = extendE3 i j s) :=
    funext fun s => funext fun t => e3Block_transport_val i l j s t
  have hbV : bV.val = fun s t => (parity (e3Odd ((i', l'), j')) : R) *
      Web.chi ((e3SrcWeb i' l' j').Adm s ∧ t = extendE3 i' j' s) :=
    funext fun s => funext fun t => e3Block_transport_val i' l' j' s t
  rw [hdSrc, hdTgt, hbU, hbV]
  ext σ τ
  by_cases hi : i = false ∧ i' = true ∧ l = l' ∧ j = j'
  · rcases hi with ⟨rfl, rfl, rfl, rfl⟩
    simp only [e3SrcDiffMat, e3TgtDiffMat, and_self, ite_true, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
    by_cases hτ : τ = extendE3 false j σ
    · subst τ
      have heq : extendE3 false j σ = extendE3 true j σ ↔
          σ (.inl (.inl false)) = σ (.inl (.inl true)) := by
        simp [funext_iff, Sum.forall, Fin.forall_fin_succ, extendE3, eq_comm]
      rw [extendE3_adm]
      by_cases ha : (e3SrcWeb false l j).Adm σ ∧ σ (.inl (.inl false)) = σ (.inl (.inl true))
      · have ht : (e3SrcWeb true l j).Adm σ := by
          rw [e3Src_adm_iff] at ha ⊢; grind
        have he : extendE3 false j σ = extendE3 true j σ := heq.mpr ha.2
        dsimp only [extendE3]
        rw [Web.chi_pos ha, Web.chi_pos (⟨ht, he⟩ : (e3SrcWeb true l j).Adm σ ∧ _),
          Web.chi_pos (⟨ha.1, rfl⟩ : (e3SrcWeb false l j).Adm σ ∧ _)]
        simp only [e3Odd, one_mul, mul_one]
        ring
      · have hna : ¬((e3SrcWeb false l j).Adm σ ∧
            extendE3 false j σ (.inl (.inl 0)) = extendE3 false j σ (.inl (.inl 2))) := by
          simpa [extendE3] using ha
        simp [ha, hna, Web.chi]
    · by_cases hτ' : τ = extendE3 true j σ
      · subst τ
        have hne : σ (.inl (.inl false)) ≠ σ (.inl (.inl true)) := by
          intro heq
          apply hτ
          funext x
          rcases x with ((c | c) | c) <;> fin_cases c <;> simp [extendE3, heq]
        simp [hτ, hne, Web.chi]
      · simp [hτ, hτ', Web.chi]
  · by_cases hl : l = false ∧ l' = true ∧ i = i' ∧ j = j'
    · rcases hl with ⟨rfl, rfl, rfl, rfl⟩
      simp only [e3SrcDiffMat, e3TgtDiffMat, Bool.false_eq_true, and_false,
        false_and, ite_false, and_self, ite_true, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hτ : τ = extendE3 i j σ
      · subst τ
        rw [extendE3_adm]
        have hsign : (parity (!i) : R) * (parity (e3Odd ((i, true), j)) : R) =
            (parity (e3Odd ((i, false), j)) : R) * (parity ((!i) != j) : R) := by
          cases i <;> cases j <;> simp [e3Odd, parity]
        by_cases ha : (e3SrcWeb i false j).Adm σ ∧ σ (.inl (.inr false)) = σ (.inl (.inr true))
        · have ht : (e3SrcWeb i true j).Adm σ := by
            rw [e3Src_adm_iff] at ha ⊢; grind
          dsimp only [extendE3]
          rw [Web.chi_pos ha, Web.chi_pos (⟨ht, rfl⟩ : (e3SrcWeb i true j).Adm σ ∧ _),
            Web.chi_pos (⟨ha.1, rfl⟩ : (e3SrcWeb i false j).Adm σ ∧ _)]
          simp only [one_mul, mul_one, smul_eq_mul]
          calc (parity (!i) : R) * ((P.r (σ (.inl (.inr false))) : R) *
                (parity (e3Odd ((i, true), j)) : R))
              = ((parity (!i) : R) * (parity (e3Odd ((i, true), j)) : R)) *
                  (P.r (σ (.inl (.inr false))) : R) := by ring
            _ = ((parity (e3Odd ((i, false), j)) : R) * (parity ((!i) != j) : R)) *
                  (P.r (σ (.inl (.inr false))) : R) := by rw [hsign]
            _ = _ := by ring
        · have hna : ¬((e3SrcWeb i false j).Adm σ ∧
              extendE3 i j σ (.inr 0) = extendE3 i j σ (.inr 2)) := by
            simpa [extendE3] using ha
          simp [ha, hna, Web.chi]
      · simp [hτ, Web.chi]
    · by_cases hj : j = false ∧ j' = true ∧ i = i' ∧ l = l'
      · rcases hj with ⟨rfl, rfl, rfl, rfl⟩
        simp only [e3SrcDiffMat, e3TgtDiffMat, Bool.false_eq_true, and_false,
          false_and, ite_false, and_self, ite_true, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases hτ : τ = extendE3 i false σ
        · subst τ
          have heq : extendE3 i false σ = extendE3 i true σ ↔
              σ (.inr false) = σ (.inr true) := by
            simp [funext_iff, Sum.forall, Fin.forall_fin_succ, extendE3, eq_comm]
          rw [extendE3_adm]
          have hsign : (parity ((!i) != l) : R) * (parity (e3Odd ((i, l), true)) : R) =
              (parity (e3Odd ((i, l), false)) : R) * (parity (!i) : R) := by
            cases i <;> cases l <;> simp [e3Odd, parity]
          by_cases ha : (e3SrcWeb i l false).Adm σ ∧ σ (.inr false) = σ (.inr true)
          · have ht : (e3SrcWeb i l true).Adm σ := by
              rw [e3Src_adm_iff] at ha ⊢; grind
            have he : extendE3 i false σ = extendE3 i true σ := heq.mpr ha.2
            have ha' : (e3SrcWeb i l false).Adm σ ∧ σ (.inr true) = σ (.inr false) :=
              ⟨ha.1, ha.2.symm⟩
            have hr : (P.r (σ (.inr true)) : R) = (P.r (σ (.inr false)) : R) := by rw [ha.2]
            dsimp only [extendE3]
            rw [Web.chi_pos ha, Web.chi_pos (⟨ht, he⟩ : (e3SrcWeb i l true).Adm σ ∧ _),
              Web.chi_pos (⟨ha.1, rfl⟩ : (e3SrcWeb i l false).Adm σ ∧ _),
              Web.chi_pos ha', hr]
            simp only [one_mul, mul_one, smul_eq_mul]
            calc (parity ((!i) != l) : R) * ((P.r (σ (.inr false)) : R) *
                  (parity (e3Odd ((i, l), true)) : R))
                = ((parity ((!i) != l) : R) * (parity (e3Odd ((i, l), true)) : R)) *
                    (P.r (σ (.inr false)) : R) := by ring
              _ = ((parity (e3Odd ((i, l), false)) : R) * (parity (!i) : R)) *
                    (P.r (σ (.inr false)) : R) := by rw [hsign]
              _ = _ := by ring
          · have hna : ¬((e3SrcWeb i l false).Adm σ ∧
                extendE3 i false σ (.inl (.inr 1)) = extendE3 i false σ (.inl (.inr 2))) := by
              simpa [extendE3, eq_comm] using ha
            simp [ha, hna, Web.chi]
        · by_cases hτ' : τ = extendE3 i true σ
          · subst τ
            have hne : σ (.inr false) ≠ σ (.inr true) := by
              intro heq
              apply hτ
              funext x
              rcases x with ((c | c) | c) <;> fin_cases c <;> simp [extendE3, heq]
            simp [hτ, hne, Web.chi]
          · simp [hτ, hτ', Web.chi]
      · have hi' : ¬(i = false ∧ i' = true ∧ j = j' ∧ l = l') :=
          fun h => hi ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩
        simp only [e3SrcDiffMat, e3TgtDiffMat, hi, hl, hj, hi', ite_false,
          Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_apply]

/-- The signed chain isomorphism `e3` from `antiR2Context(antiparallelBigon)` to
`closeZeroContext(leftSigned true false false)`. -/
def e3Iso :
    ((antiR2Context (P := P) (k := k)).plug antiparallelBigon).complex ≅
    ((closeZeroContext (P := P) (k := k)).plug (leftSigned true false false)).complex :=
  Cx.coordinateIso _ _ e3Vertex e3Block
    (fun ⟨⟨i, l⟩, j⟩ => by cases i <;> cases l <;> cases j <;> rfl)
    e3_edge

end ExoticS4.Gl2.Tangle.MovieTool.MM8Recut
