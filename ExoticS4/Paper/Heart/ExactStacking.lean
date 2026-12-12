/-
Paper X, Proposition 7.3 (X 4202–4264): exactness of stacking by a planar generator on the
perverse heart, proved by strong induction on geometric intersection number using finite
perverse truncations (Proposition 7.2(2)), crossing-resolution filtrations, and the bending
adjunction (Theorem F:1.1(2)).
-/
module

public import ExoticS4.Lib.Homological.Koszul
public import ExoticS4.Paper.Heart.PerverseSorting
public import ExoticS4.Paper.Heart.StagedFiltration
public import ExoticS4.Paper.Heart.Placement

/-!
# Proposition 7.3: Exact stacking on the perverse heart

`Heart/Statement.lean` defines `DGCat.InHeart L X` and `DGCat.ExactStacking C L stack`
(Proposition X:7.3, first paragraph, X 4202–4205), and `Heart/PerverseSorting.lean` proves
finite perverse truncations (`DGCat.SimpleFiltration.sort`) from Proposition X:7.2(2)
(`DGCat.SimpleLabels`).

This file proves the exact-stacking theorem of Proposition X:7.3 (X 4223–4264):

1. **Opposite dg category (`DGCat.op`) and heart invariance**:
   * `DGCat.op C`: the opposite bigraded dg category over any commutative ring `k`, with
     composition twisted by `GComplex.koszulHom`.
   * `DGCat.SimpleLabels.op`, `DGCat.InHeart.op_iff`: Proposition X:7.2(2) and heart
     membership are self-dual under `DGCat.op`.
   * `DGCat.InHeart.of_retract`: `InHeart L` passes to homotopy retracts (covering both
     characteristic-zero direct summands of powers and tilting summands).
2. **Factor-controlled perverse bounds (`SimpleFiltration`)**:
   * `SimpleFiltration.cohGE_of_factors`: an unsorted finite filtration by shifted simples of
     degrees `≥ n` gives `CohGE n` at every object `X` with `∀ μ, (Hom(L μ, X)).CohGE 0`
     (in particular, objects in the heart test in `δ ≥ 0` against any object filtered by
     simples in `δ ≥ 0`).
   * `SimpleFiltration.cohGE_of_factor_Hdeg`: by `SimpleFiltration.exists_sorted`, if an
     unsorted filtration of `M` has `(M.obj (L t.1)).Hdeg t.2.1 t.2.2 = ⊥` for every factor
     `t` with `t.deg < n`, then `(M.obj (L ν)).CohGE n` holds for **every** simple `L ν`.
3. **Proposition X:7.3 exact stacking (`ExactStackingInputs`, `PowerRetractExactStackingInputs`)**:
   * `PowerRetractExactStackingInputs.exactStacking`: proves `C.ExactStacking L stack` by
     strong induction on geometric intersection number `inter g μ`. Each simple `L μ` is
     realized as a retract of a heart-filtered object `power μ` (e.g., a power or tilting
     object of the same intersection number) whose stack `stackPower g μ` admits finite
     crossing-resolution filtrations whose negative-`δ` factors have strictly smaller
     intersection with `g`. Any negative-`δ` factor is moved across by the bending adjunction
     (Theorem F:1.1(2)) and excluded by the induction hypothesis;
     `SimpleFiltration.cohGE_of_factor_Hdeg` then forces `InHeart L (stackPower g μ)` and
     retraction yields `InHeart L (stack g μ)`.
   * `ExactStackingInputs.exactStacking`: the direct specialization with `power μ = L μ` and
     `stackPower g μ = stack g μ`.
   * `ExactStackingInputs.ofResolutionCube`: builds `ExactStackingInputs` directly from
     crossing-resolution `StagedFiltration` cubes whose all-through states have `δ ≥ 0` and
     whose switched states have strictly smaller intersection with `g`, together with
     `GComplex.QuasiIsomorphic` bending adjunctions.
-/

@[expose] public noncomputable section

namespace ExoticS4

namespace DGCat

open TensorProduct

section Opposite

variable {k : Type} [CommRing k]

/-- Bilinear opposite composition `(g, f) ↦ (C.comp c b a)(koszul(g ⊗ f))`. -/
def opCompL (C : DGCat k) (a b c : C.Obj) :
    (C.Hom c b).V →ₗ[k] (C.Hom b a).V →ₗ[k] (C.Hom c a).V :=
  LinearMap.compr₂ (TensorProduct.mk k (C.Hom c b).V (C.Hom b a).V)
    (show (C.Hom c b).V ⊗[k] (C.Hom b a).V →ₗ[k] (C.Hom c a).V from
      ((C.comp c b a).comp (GComplex.koszulHom (C.Hom c b) (C.Hom b a))).f)

/-- Associativity of the Koszul-twisted opposite composition. -/
theorem op_assoc (C : DGCat k) (a b c e : C.Obj)
    (f : (C.Hom b a).V) (g : (C.Hom c b).V) (h : (C.Hom e c).V) :
    ((C.comp e b a).comp (GComplex.koszulHom (C.Hom e b) (C.Hom b a))).f
      (((C.comp e c b).comp (GComplex.koszulHom (C.Hom e c) (C.Hom c b))).f (h ⊗ₜ g) ⊗ₜ f) =
    ((C.comp e c a).comp (GComplex.koszulHom (C.Hom e c) (C.Hom c a))).f
      (h ⊗ₜ ((C.comp c b a).comp (GComplex.koszulHom (C.Hom c b) (C.Hom b a))).f (g ⊗ₜ f)) := by
  let L : (C.Hom e c).V →ₗ[k] (C.Hom c b).V →ₗ[k] (C.Hom b a).V →ₗ[k] (C.Hom e a).V :=
    { toFun := fun h => (C.opCompL a b e).comp (C.opCompL b c e h)
      map_add' := fun h₁ h₂ => by ext g f; simp [map_add]
      map_smul' := fun r h => by ext g f; simp [map_smul] }
  let R : (C.Hom e c).V →ₗ[k] (C.Hom c b).V →ₗ[k] (C.Hom b a).V →ₗ[k] (C.Hom e a).V :=
    { toFun := fun h => (LinearMap.llcomp k (C.Hom b a).V (C.Hom c a).V (C.Hom e a).V
        (C.opCompL a c e h)).comp (C.opCompL a b c)
      map_add' := fun h₁ h₂ => by ext g f; simp [map_add]
      map_smul' := fun r h => by ext g f; simp [map_smul] }
  change L h g f = R h g f
  suffices hLR : L = R by rw [hLR]
  refine (C.Hom e c).hom_ext fun h₃ q₃ x₃ hx₃ => ?_
  refine (C.Hom c b).hom_ext fun h₂ q₂ x₂ hx₂ => ?_
  refine (C.Hom b a).hom_ext fun h₁ q₁ x₁ hx₁ => ?_
  change (C.comp e b a).f (GComplex.koszul (C.Hom e b) (C.Hom b a)
    ((C.comp e c b).f (GComplex.koszul (C.Hom e c) (C.Hom c b) (x₃ ⊗ₜ x₂)) ⊗ₜ x₁)) =
    (C.comp e c a).f (GComplex.koszul (C.Hom e c) (C.Hom c a)
      (x₃ ⊗ₜ (C.comp c b a).f (GComplex.koszul (C.Hom c b) (C.Hom b a) (x₂ ⊗ₜ x₁))))
  have h23 : (C.comp e c b).f (x₂ ⊗ₜ x₃) ∈ (C.Hom e b).deg (h₂ + h₃) (q₂ + q₃) :=
    (C.comp e c b).deg_le _ _ (GComplex.tmul_mem_tensorDeg _ _ hx₂ hx₃ rfl rfl)
  have h12 : (C.comp c b a).f (x₁ ⊗ₜ x₂) ∈ (C.Hom c a).deg (h₁ + h₂) (q₁ + q₂) :=
    (C.comp c b a).deg_le _ _ (GComplex.tmul_mem_tensorDeg _ _ hx₁ hx₂ rfl rfl)
  have map_zsmul_comp : ∀ (u v w : C.Obj) (n : ℤ) (z : (C.Hom v w).V ⊗[k] (C.Hom u v).V),
      (C.comp u v w).f (n • z) = n • (C.comp u v w).f z := fun u v w n z =>
    map_zsmul (show (C.Hom v w).V ⊗[k] (C.Hom u v).V →ₗ[k] (C.Hom u w).V from (C.comp u v w).f) n z
  have hzl : ∀ {U W : Type} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
      (n : ℤ) (u : U) (w : W), (n • u) ⊗ₜ[k] w = n • (u ⊗ₜ[k] w) := fun n u w => by
    rw [← Int.cast_smul_eq_zsmul k, TensorProduct.smul_tmul', Int.cast_smul_eq_zsmul]
  have hzr : ∀ {U W : Type} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
      (n : ℤ) (u : U) (w : W), u ⊗ₜ[k] (n • w) = n • (u ⊗ₜ[k] w) := fun n u w => by
    rw [← Int.cast_smul_eq_zsmul k, TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]
  rw [GComplex.koszul_tmul (C.Hom e c) (C.Hom c b) hx₃ hx₂,
    GComplex.koszul_tmul (C.Hom c b) (C.Hom b a) hx₂ hx₁,
    map_zsmul_comp e c b, hzl, map_zsmul, map_zsmul_comp e b a,
    GComplex.koszul_tmul (C.Hom e b) (C.Hom b a) h23 hx₁, map_zsmul_comp e b a,
    map_zsmul_comp c b a, hzr, map_zsmul, map_zsmul_comp e c a,
    GComplex.koszul_tmul (C.Hom e c) (C.Hom c a) hx₃ h12, map_zsmul_comp e c a,
    C.assoc e c b a x₃ x₂ x₁]
  rw [← mul_smul, ← mul_smul]
  have hexp : ((Int.negOnePow (h₃ * h₂) : ℤ) * (Int.negOnePow ((h₂ + h₃) * h₁) : ℤ)) =
      ((Int.negOnePow (h₂ * h₁) : ℤ) * (Int.negOnePow (h₃ * (h₁ + h₂)) : ℤ)) := by
    rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
    congr 2
    ring
  rw [hexp]

/-- The opposite bigraded dg category `C.op`, with `(C.op).Hom a b = C.Hom b a` and composition
twisted by the Koszul symmetry `GComplex.koszulHom`. -/
def op (C : DGCat k) : DGCat k where
  Obj := C.Obj
  Hom a b := C.Hom b a
  comp a b c := (C.comp c b a).comp (GComplex.koszulHom (C.Hom c b) (C.Hom b a))
  id := C.id
  id_deg := C.id_deg
  id_closed := C.id_closed
  id_comp a b f := by
    have hφ : C.opCompL a b b (C.id b) = (LinearMap.id : (C.Hom b a).V →ₗ[k] (C.Hom b a).V) :=
      (C.Hom b a).hom_ext fun h q x hx => by
        change (C.comp b b a).f (GComplex.koszul (C.Hom b b) (C.Hom b a) (C.id b ⊗ₜ x)) = x
        rw [GComplex.koszul_tmul (C.Hom b b) (C.Hom b a) (C.id_deg b) hx, zero_mul,
          Int.negOnePow_zero, Units.val_one, one_zsmul, C.comp_id]
    exact LinearMap.congr_fun hφ f
  comp_id a b f := by
    have hφ : (C.opCompL a a b).flip (C.id a) =
        (LinearMap.id : (C.Hom b a).V →ₗ[k] (C.Hom b a).V) :=
      (C.Hom b a).hom_ext fun h q x hx => by
        change (C.comp b a a).f (GComplex.koszul (C.Hom b a) (C.Hom a a) (x ⊗ₜ C.id a)) = x
        rw [GComplex.koszul_tmul (C.Hom b a) (C.Hom a a) hx (C.id_deg a), mul_zero,
          Int.negOnePow_zero, Units.val_one, one_zsmul, C.id_comp]
    exact LinearMap.congr_fun hφ f
  assoc a b c e f g h := op_assoc C a b c e f g h

/-- Proposition X:7.2(2) is self-dual: `C.SimpleLabels L` passes to `C.op`. -/
theorem SimpleLabels.op {C : DGCat k} {ι : Type} {L : ι → C.Obj} (S : C.SimpleLabels L) :
    C.op.SimpleLabels L where
  lower μ ν := S.lower ν μ
  boundary μ ν := S.boundary ν μ
  scalar μ := S.scalar μ
  id_ne_zero μ := S.id_ne_zero μ
  orthogonal μ ν hne := S.orthogonal ν μ hne.symm

/-- Heart membership is self-dual under `DGCat.op`. -/
theorem InHeart.op_iff {C : DGCat k} {ι : Type} {L : ι → C.Obj} {X : C.Obj} :
    C.op.InHeart L X ↔ C.InHeart L X :=
  ⟨fun h => ⟨h.to_simple, h.from_simple⟩, fun h => ⟨h.to_simple, h.from_simple⟩⟩

/-- Postcomposition by a closed degree-`(0, 0)` morphism `f : X → Y` induces a chain map
`Hom(Z, X) → Hom(Z, Y)`. -/
def postcompHom (C : DGCat k) {X Y : C.Obj} (Z : C.Obj) (f : (C.Hom X Y).V)
    (hf : (C.Hom X Y).d f = 0) (hfdeg : f ∈ (C.Hom X Y).deg 0 0) :
    GComplex.Hom (C.Hom Z X) (C.Hom Z Y) where
  f := C.compL Z X Y f
  comm := LinearMap.ext fun g => by
    change C.compL Z X Y f ((C.Hom Z X).d g) = (C.Hom Z Y).d (C.compL Z X Y f g)
    rw [C.d_compL, hf, map_zero, LinearMap.zero_apply, zero_add,
      (C.Hom X Y).sgn_deg 0 0 f hfdeg, Int.negOnePow_zero, Units.val_one, one_zsmul]
  deg_le h q g hg := C.compL_mem Z X Y hfdeg hg (zero_add h) (zero_add q)

/-- Precomposition by a closed degree-`(0, 0)` morphism `f : X → Y` induces a chain map
`Hom(Y, Z) → Hom(X, Z)`. -/
def precompHom (C : DGCat k) {X Y : C.Obj} (Z : C.Obj) (f : (C.Hom X Y).V)
    (hf : (C.Hom X Y).d f = 0) (hfdeg : f ∈ (C.Hom X Y).deg 0 0) :
    GComplex.Hom (C.Hom Y Z) (C.Hom X Z) where
  f := (C.compL X Y Z).flip f
  comm := LinearMap.ext fun g => by
    change C.compL X Y Z ((C.Hom Y Z).d g) f = (C.Hom X Z).d (C.compL X Y Z g f)
    rw [C.d_compL, hf, map_zero, add_zero]
  deg_le h q g hg := C.compL_mem X Y Z hg hfdeg (add_zero h) (add_zero q)

/-- Homotopy retraction of objects in a dg category: closed degree-`(0, 0)` morphisms
`incl : X → Y` and `retr : Y → X` whose composite is homologous to `id X`. -/
structure ObjRetract (C : DGCat k) (X Y : C.Obj) where
  /-- Inclusion morphism `X → Y`. -/
  incl : (C.Hom X Y).V
  /-- Retraction morphism `Y → X`. -/
  retr : (C.Hom Y X).V
  incl_closed : (C.Hom X Y).d incl = 0
  incl_deg : incl ∈ (C.Hom X Y).deg 0 0
  retr_closed : (C.Hom Y X).d retr = 0
  retr_deg : retr ∈ (C.Hom Y X).deg 0 0
  /-- `retr ∘ incl` is homologous to `id X`. -/
  homotopy : ∃ w, (C.Hom X X).d w = C.compL X Y X retr incl - C.id X

/-- Heart membership passes to homotopy retracts: if `X` is a retract of `Y` and `Y` lies in
the heart, then `X` lies in the heart. -/
theorem InHeart.of_retract {C : DGCat k} {ι : Type} {L : ι → C.Obj} {X Y : C.Obj}
    (R : C.ObjRetract X Y) (hY : C.InHeart L Y) : C.InHeart L X where
  from_simple μ := by
    refine GComplex.CohGE.of_injective (C.postcompHom (L μ) R.incl R.incl_closed R.incl_deg)
      (fun ξ₁ ξ₂ h => ?_) (hY.from_simple μ)
    have hid : ∀ ξ, (C.postcompHom (L μ) R.retr R.retr_closed R.retr_deg).mapH
        ((C.postcompHom (L μ) R.incl R.incl_closed R.incl_deg).mapH ξ) = ξ := fun ξ => by
      obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
      rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
      obtain ⟨w, hw⟩ := R.homotopy
      refine GComplex.cls_eq_of_sub_eq_d _ _ _ (C.compL (L μ) X X w x) ?_
      rw [C.d_compL, hx, map_zero, add_zero, hw, map_sub, LinearMap.sub_apply]
      have h1 : C.compL (L μ) X X (C.id X) x = x := C.id_comp (L μ) X x
      have h2 : C.compL (L μ) X X (C.compL X Y X R.retr R.incl) x =
          C.compL (L μ) Y X R.retr (C.compL (L μ) X Y R.incl x) := by
        rw [C.compL_apply, C.compL_apply, C.compL_apply, C.compL_apply, C.assoc]
      rw [h1, h2]
      rfl
    rw [← hid ξ₁, ← hid ξ₂, h]
  to_simple μ := by
    refine GComplex.CohGE.of_injective (C.precompHom (L μ) R.retr R.retr_closed R.retr_deg)
      (fun ξ₁ ξ₂ h => ?_) (hY.to_simple μ)
    have hid : ∀ ξ, (C.precompHom (L μ) R.incl R.incl_closed R.incl_deg).mapH
        ((C.precompHom (L μ) R.retr R.retr_closed R.retr_deg).mapH ξ) = ξ := fun ξ => by
      obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
      rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
      obtain ⟨w, hw⟩ := R.homotopy
      refine GComplex.cls_eq_of_sub_eq_d _ _ _ (C.compL X X (L μ) ((C.Hom X (L μ)).sgn x) w) ?_
      rw [C.d_compL, GComplex.d_sgn, hx, map_zero, neg_zero, map_zero, LinearMap.zero_apply,
        zero_add, GComplex.sgn_sgn, hw, map_sub]
      have h1 : C.compL X X (L μ) x (C.id X) = x := C.comp_id X (L μ) x
      have h2 : C.compL X X (L μ) x (C.compL X Y X R.retr R.incl) =
          C.compL X Y (L μ) (C.compL Y X (L μ) x R.retr) R.incl := by
        rw [C.compL_apply, C.compL_apply, C.compL_apply, C.compL_apply, C.assoc]
      rw [h1, h2]
      rfl
    rw [← hid ξ₁, ← hid ξ₂, h]

/-- The identity homotopy retraction of an object onto itself. -/
def ObjRetract.refl (C : DGCat k) (X : C.Obj) : C.ObjRetract X X where
  incl := C.id X
  retr := C.id X
  incl_closed := C.id_closed X
  incl_deg := C.id_deg X
  retr_closed := C.id_closed X
  retr_deg := C.id_deg X
  homotopy := ⟨0, by rw [map_zero, C.compL_apply, C.id_comp, sub_self]⟩

end Opposite

section FactorControlledBounds

variable {k : Type} [Field k] {P : DGCat k} {ι : Type} {L : ι → P.Obj}

/-- An unsorted finite filtration of a left module `M` by shifted simples of perverse degrees
`≥ n` implies `(M.obj X).CohGE n` at every object `X` receiving morphisms from all simples in
`δ ≥ 0`. In particular, any object filtered by simples of `δ ≥ 0` tests in `δ ≥ 0` against
every heart object. -/
theorem SimpleFiltration.cohGE_of_factors {sorted : Bool} {l : Multiset (ShiftLabel ι)}
    {e n : ℤ} {M : P.LeftModule} (F : SimpleFiltration L sorted l e M)
    (hdeg : ∀ t ∈ l, n ≤ t.deg) {X : P.Obj} (hX : ∀ μ, (P.Hom (L μ) X).CohGE 0) :
    (M.obj X).CohGE n := by
  induction F with
  | zero h => exact (h X).cohGE n
  | step t ψ _ _ ih =>
    have ht : n ≤ t.deg := hdeg t (Multiset.mem_cons_self t _)
    have hshift : ((shiftedSimple L t).obj X).CohGE n := by
      intro m hm
      refine iSup_eq_bot.mpr fun h => ?_
      change (P.Hom (L t.1) X).Hdeg (h - t.2.1) (m - h - t.2.2) = ⊥
      have hd : t.deg = t.2.1 + t.2.2 := rfl
      exact (hX t.1).Hdeg_eq_bot (by omega)
    exact GComplex.CohGE.of_cone (ψ.app X) hshift
      (ih fun t' ht' => hdeg t' (Multiset.mem_cons_of_mem ht'))
  | mono _ _ ih => exact ih hdeg

/-- In a sorted filtration `F : SimpleFiltration L true l e M`, every factor has degree `≥ n`
as soon as `M` vanishes in the exact bidegree `(t.2.1, t.2.2)` at `L t.1` for every factor
`t ∈ l` with `t.deg < n`. -/
theorem SimpleFiltration.forall_deg_ge_of_mem (S : P.SimpleLabels L) {l : Multiset (ShiftLabel ι)}
    {e : ℤ} {M : P.LeftModule} (F : SimpleFiltration L true l e M) {n : ℤ}
    (hM : ∀ t ∈ l, t.deg < n → (M.obj (L t.1)).Hdeg t.2.1 t.2.2 = ⊥) :
    ∀ t ∈ l, n ≤ t.deg := by
  induction F with
  | zero _ => intro t ht; simp at ht
  | @step e M l₁ t ψ ht hQ _ =>
    rcases le_or_gt n e with hle | hlt
    · exact fun t' ht' => hle.trans ((SimpleFiltration.step t ψ ht hQ).le_deg t' ht')
    · exfalso
      have hid : (P.Hom (L t.1) (L t.1)).cls (P.id (L t.1)) (P.id_closed (L t.1)) ∈
          ((shiftedSimple L t).obj (L t.1)).Hdeg t.2.1 t.2.2 :=
        GComplex.cls_mem_Hdeg _ _ (P.id_mem_bishift (L t.1) t.2.1 t.2.2)
      have hz := (ψ.app (L t.1)).mapH_mem_Hdeg hid
      have hte : t.deg = e := ht rfl
      have hd : t.deg = t.2.1 + t.2.2 := rfl
      rw [hM t (Multiset.mem_cons_self t _) (by omega), Submodule.mem_bot] at hz
      exact S.id_ne_zero t.1 ((ψ.app (L t.1)).eq_zero_of_cone_Hdeg
        ((hQ.cohGE S t.1).Hdeg_eq_bot (by omega)) hid hz)
  | mono _ _ ih => exact ih hM

/-- **Perverse negativity exclusion (Paper X 4254–4262).** Given an arbitrary unsorted finite
filtration `F : SimpleFiltration L false l e M`, if `(M.obj (L t.1)).Hdeg t.2.1 t.2.2 = ⊥`
holds for every factor `t ∈ l` with `t.deg < n`, then `(M.obj (L ν)).CohGE n` holds for
**all** simples `L ν`. -/
theorem SimpleFiltration.cohGE_of_factor_Hdeg (S : P.SimpleLabels L) {l : Multiset (ShiftLabel ι)}
    {e : ℤ} {M : P.LeftModule} (F : SimpleFiltration L false l e M) {n : ℤ}
    (hM : ∀ t ∈ l, t.deg < n → (M.obj (L t.1)).Hdeg t.2.1 t.2.2 = ⊥) (ν : ι) :
    (M.obj (L ν)).CohGE n := by
  obtain ⟨l', e', F', hsub⟩ := F.exists_sorted S
  have hge : ∀ t ∈ l', n ≤ t.deg :=
    F'.forall_deg_ge_of_mem S fun t ht hlt => hM t (hsub t ht) hlt
  exact F'.cohGE_of_factors hge fun μ => S.lower μ ν

/-- Specialization of `SimpleFiltration.cohGE_of_factor_Hdeg` when `CohGE n` is known on the
negative-degree factors. -/
theorem SimpleFiltration.cohGE_of_factor_cohGE (S : P.SimpleLabels L) {l : Multiset (ShiftLabel ι)}
    {e : ℤ} {M : P.LeftModule} (F : SimpleFiltration L false l e M) {n : ℤ}
    (hM : ∀ t ∈ l, t.deg < n → (M.obj (L t.1)).CohGE n) (ν : ι) :
    (M.obj (L ν)).CohGE n :=
  F.cohGE_of_factor_Hdeg S (fun t ht hlt => (hM t ht hlt).Hdeg_eq_bot hlt) ν

end FactorControlledBounds

section ExactStackingProof

variable {k : Type} [Field k]

/-- **Proposition X:7.3 exact-stacking inputs with power/tilting retracts** (X 4223–4264).

Each simple `L μ` is realized as a retract of an object `power μ` filtered by simples in
`δ ≥ 0` (in characteristic zero, a tensor power of the same intersection number; in general, a
tilting object), and `stack g μ` is a homotopy retract of `stackPower g μ`. Resolving the
crossings of `stackPower g μ` in a collar of `g` yields finite filtrations whose negative-`δ`
factors all have strictly smaller geometric intersection number `inter g t.1 < inter g μ`.
The bending adjunction (Theorem F:1.1(2)) moves negative-`δ` Hom classes to stacks of smaller
intersection number. -/
structure PowerRetractExactStackingInputs (C : DGCat k) {ι γ : Type}
    (L : ι → C.Obj) (stack : γ → ι → C.Obj) where
  /-- Proposition X:7.2(2) for the simples `L`. -/
  simples : C.SimpleLabels L
  /-- Geometric intersection number `i(g, L μ)` (X 4235). -/
  inter : γ → ι → ℕ
  /-- Left adjoint planar generator from the bending adjunction (Theorem F:1.1(2)). -/
  leftAdj : γ → γ
  /-- Right adjoint planar generator from the bending adjunction (Theorem F:1.1(2)). -/
  rightAdj : γ → γ
  /-- Bending adjunction does not increase geometric intersection with a simple. -/
  inter_leftAdj : ∀ g ν, inter (leftAdj g) ν ≤ inter g ν
  inter_rightAdj : ∀ g ν, inter (rightAdj g) ν ≤ inter g ν
  /-- Power/tilting object `power μ` dominating `L μ` (X 4236–4240). -/
  power : ι → C.Obj
  /-- The stack of `g` on `power μ`. -/
  stackPower : γ → ι → C.Obj
  /-- `stack g μ` is a homotopy retract of `stackPower g μ`. -/
  stackRetract : ∀ g μ, C.ObjRetract (stack g μ) (stackPower g μ)
  /-- `C.yoneda (power μ)` has a finite filtration by shifted simples of degree `≥ 0`. -/
  power_to_filtration : ∀ μ, ∃ (l : Multiset (ShiftLabel ι)) (e : ℤ),
    SimpleFiltration L false l e (C.yoneda (power μ)) ∧ ∀ t ∈ l, 0 ≤ t.deg
  /-- `C.op.yoneda (power μ)` has a finite filtration by shifted simples of degree `≥ 0`. -/
  power_from_filtration : ∀ μ, ∃ (l : Multiset (ShiftLabel ι)) (e : ℤ),
    SimpleFiltration (P := C.op) L false l e (C.op.yoneda (power μ)) ∧ ∀ t ∈ l, 0 ≤ t.deg
  /-- Left bending adjunction on `stackPower g μ` in `δ ≥ 0`. -/
  leftAdj_hom : ∀ g μ ν, (C.Hom (stack (leftAdj g) ν) (power μ)).CohGE 0 →
    (C.Hom (L ν) (stackPower g μ)).CohGE 0
  /-- Right bending adjunction on `stackPower g μ` in `δ ≥ 0`. -/
  rightAdj_hom : ∀ g μ ν, (C.Hom (power μ) (stack (rightAdj g) ν)).CohGE 0 →
    (C.Hom (stackPower g μ) (L ν)).CohGE 0
  /-- Crossing-resolution filtration of `C.yoneda (stackPower g μ)`: every factor of negative
  perverse degree has strictly smaller intersection with `g` (X 4240–4253). -/
  to_filtration : ∀ g μ, ∃ (l : Multiset (ShiftLabel ι)) (e : ℤ),
    SimpleFiltration L false l e (C.yoneda (stackPower g μ)) ∧
      ∀ t ∈ l, t.deg < 0 → inter g t.1 < inter g μ
  /-- Crossing-resolution filtration of `C.op.yoneda (stackPower g μ)`: every factor of
  negative perverse degree has strictly smaller intersection with `g` (X 4240–4253). -/
  from_filtration : ∀ g μ, ∃ (l : Multiset (ShiftLabel ι)) (e : ℤ),
    SimpleFiltration (P := C.op) L false l e (C.op.yoneda (stackPower g μ)) ∧
      ∀ t ∈ l, t.deg < 0 → inter g t.1 < inter g μ

/-- **Proposition X:7.3 (Exact stacking)** (X 4202–4264): from `PowerRetractExactStackingInputs`,
stacking any simple by any planar generator lands in the perverse heart (`C.ExactStacking`). -/
theorem PowerRetractExactStackingInputs.exactStacking {C : DGCat k} {ι γ : Type}
    {L : ι → C.Obj} {stack : γ → ι → C.Obj}
    (I : PowerRetractExactStackingInputs C L stack) : C.ExactStacking L stack := by
  have hheart : ∀ n : ℕ, ∀ (g : γ) (μ : ι), I.inter g μ = n → C.InHeart L (stack g μ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro g μ hμ
      have hpower : C.InHeart L (I.stackPower g μ) := by
        refine ⟨?_, ?_⟩
        · obtain ⟨l, e, F, hsmall⟩ := I.from_filtration g μ
          intro ν
          refine F.cohGE_of_factor_cohGE I.simples.op (fun t ht hlt => ?_) ν
          have hlt' : I.inter (I.leftAdj g) t.1 < n :=
            (I.inter_leftAdj g t.1).trans_lt (hμ ▸ hsmall t ht hlt)
          have hIH : C.InHeart L (stack (I.leftAdj g) t.1) :=
            ih _ hlt' (I.leftAdj g) t.1 rfl
          obtain ⟨lp, ep, Fp, hpdeg⟩ := I.power_from_filtration μ
          exact I.leftAdj_hom g μ t.1 (Fp.cohGE_of_factors hpdeg hIH.to_simple)
        · obtain ⟨l, e, F, hsmall⟩ := I.to_filtration g μ
          intro ν
          refine F.cohGE_of_factor_cohGE I.simples (fun t ht hlt => ?_) ν
          have hlt' : I.inter (I.rightAdj g) t.1 < n :=
            (I.inter_rightAdj g t.1).trans_lt (hμ ▸ hsmall t ht hlt)
          have hIH : C.InHeart L (stack (I.rightAdj g) t.1) :=
            ih _ hlt' (I.rightAdj g) t.1 rfl
          obtain ⟨lp, ep, Fp, hpdeg⟩ := I.power_to_filtration μ
          exact I.rightAdj_hom g μ t.1 (Fp.cohGE_of_factors hpdeg hIH.from_simple)
      exact InHeart.of_retract (I.stackRetract g μ) hpower
  exact ⟨I.simples, fun g μ => hheart (I.inter g μ) g μ rfl⟩

/-- **Direct Proposition X:7.3 exact-stacking inputs** (X 4223–4264): specialization of
`PowerRetractExactStackingInputs` directly on `stack g μ`, with no auxiliary power retract. -/
structure ExactStackingInputs (C : DGCat k) {ι γ : Type}
    (L : ι → C.Obj) (stack : γ → ι → C.Obj) where
  /-- Proposition X:7.2(2) for the simples `L`. -/
  simples : C.SimpleLabels L
  /-- Geometric intersection number `i(g, L μ)` (X 4235). -/
  inter : γ → ι → ℕ
  /-- Left adjoint planar generator from the bending adjunction (Theorem F:1.1(2)). -/
  leftAdj : γ → γ
  /-- Right adjoint planar generator from the bending adjunction (Theorem F:1.1(2)). -/
  rightAdj : γ → γ
  /-- Bending adjunction does not increase geometric intersection with a simple. -/
  inter_leftAdj : ∀ g ν, inter (leftAdj g) ν ≤ inter g ν
  inter_rightAdj : ∀ g ν, inter (rightAdj g) ν ≤ inter g ν
  /-- Left bending adjunction on `stack g μ` in `δ ≥ 0`. -/
  leftAdj_hom : ∀ g μ ν, (C.Hom (stack (leftAdj g) ν) (L μ)).CohGE 0 →
    (C.Hom (L ν) (stack g μ)).CohGE 0
  /-- Right bending adjunction on `stack g μ` in `δ ≥ 0`. -/
  rightAdj_hom : ∀ g μ ν, (C.Hom (L μ) (stack (rightAdj g) ν)).CohGE 0 →
    (C.Hom (stack g μ) (L ν)).CohGE 0
  /-- Crossing-resolution filtration of `C.yoneda (stack g μ)`: every factor of negative
  perverse degree has strictly smaller intersection with `g` (X 4240–4253). -/
  to_filtration : ∀ g μ, ∃ (l : Multiset (ShiftLabel ι)) (e : ℤ),
    SimpleFiltration L false l e (C.yoneda (stack g μ)) ∧
      ∀ t ∈ l, t.deg < 0 → inter g t.1 < inter g μ
  /-- Crossing-resolution filtration of `C.op.yoneda (stack g μ)`: every factor of negative
  perverse degree has strictly smaller intersection with `g` (X 4240–4253). -/
  from_filtration : ∀ g μ, ∃ (l : Multiset (ShiftLabel ι)) (e : ℤ),
    SimpleFiltration (P := C.op) L false l e (C.op.yoneda (stack g μ)) ∧
      ∀ t ∈ l, t.deg < 0 → inter g t.1 < inter g μ

/-- The canonical one-step filtration of `C.yoneda (L μ)` by the unshifted simple `(μ, 0, 0)`. -/
theorem simpleFiltration_yoneda_self {C : DGCat k} {ι : Type} (L : ι → C.Obj) (μ : ι) :
    SimpleFiltration L false {(μ, 0, 0)} 0 (C.yoneda (L μ)) := by
  let ψ : (shiftedSimple L (μ, 0, 0)).Hom (C.yoneda (L μ)) :=
    { app := fun c =>
        { f := LinearMap.id
          comm := rfl
          deg_le := fun h q x hx => by
            change x ∈ (C.Hom (L μ) c).deg (h - 0) (q - 0) at hx
            rwa [sub_zero, sub_zero] at hx }
      natural := fun _ _ _ _ => rfl }
  refine .step (μ, 0, 0) ψ (fun h => absurd h Bool.false_ne_true) (.zero fun c ξ => ?_)
  obtain ⟨⟨a, b⟩, hcl, rfl⟩ := GComplex.exists_cls ξ
  have hd : (-((C.Hom (L μ) c).d a), a + (C.Hom (L μ) c).d b) = (0, 0) :=
    (GComplex.cone_d_apply (ψ.app c) a b).symm.trans hcl
  have hab : -(C.Hom (L μ) c).d b = a := by
    have h2 : a + (C.Hom (L μ) c).d b = 0 := congrArg Prod.snd hd
    exact (eq_neg_of_add_eq_zero_right (add_comm a _ ▸ h2)).symm
  refine (GComplex.cls_eq_zero_iff_exists _ _ hcl).mpr ⟨(b, (0 : (C.Hom (L μ) c).V)), ?_⟩
  change (GComplex.cone (ψ.app c)).d (b, (0 : (C.Hom (L μ) c).V)) = (a, b)
  rw [GComplex.cone_d_apply]
  exact Prod.ext hab (by change b + (C.Hom (L μ) c).d 0 = b; rw [map_zero, add_zero])

/-- View `ExactStackingInputs` as `PowerRetractExactStackingInputs` with `power := L` and
`stackPower := stack`. -/
def ExactStackingInputs.toPowerRetract {C : DGCat k} {ι γ : Type}
    {L : ι → C.Obj} {stack : γ → ι → C.Obj}
    (I : ExactStackingInputs C L stack) : PowerRetractExactStackingInputs C L stack where
  simples := I.simples
  inter := I.inter
  leftAdj := I.leftAdj
  rightAdj := I.rightAdj
  inter_leftAdj := I.inter_leftAdj
  inter_rightAdj := I.inter_rightAdj
  power := L
  stackPower := stack
  stackRetract g μ := ObjRetract.refl C (stack g μ)
  power_to_filtration μ :=
    ⟨{(μ, 0, 0)}, 0, simpleFiltration_yoneda_self L μ, fun t ht => by
      simp only [Multiset.mem_singleton] at ht
      subst ht
      simp [ShiftLabel.deg]⟩
  power_from_filtration μ :=
    ⟨{(μ, 0, 0)}, 0, simpleFiltration_yoneda_self (C := C.op) L μ, fun t ht => by
      simp only [Multiset.mem_singleton] at ht
      subst ht
      simp [ShiftLabel.deg]⟩
  leftAdj_hom := I.leftAdj_hom
  rightAdj_hom := I.rightAdj_hom
  to_filtration := I.to_filtration
  from_filtration := I.from_filtration

/-- **Proposition X:7.3 (Exact stacking)** from `ExactStackingInputs`. -/
theorem ExactStackingInputs.exactStacking {C : DGCat k} {ι γ : Type}
    {L : ι → C.Obj} {stack : γ → ι → C.Obj}
    (I : ExactStackingInputs C L stack) : C.ExactStacking L stack :=
  I.toPowerRetract.exactStacking

/-- Build `ExactStackingInputs` directly from `GComplex.QuasiIsomorphic` bending adjunctions
and `StagedFiltration` crossing-resolution cubes whose all-through states have nonnegative
perverse shifts and whose switched states have strictly smaller intersection with `g`
(Paper X 4236–4262). -/
def ExactStackingInputs.ofResolutionCube {C : DGCat k} {ι γ : Type}
    {L : ι → C.Obj} {stack : γ → ι → C.Obj}
    (simples : C.SimpleLabels L)
    (inter : γ → ι → ℕ)
    (leftAdj rightAdj : γ → γ)
    (inter_leftAdj : ∀ g ν, inter (leftAdj g) ν ≤ inter g ν)
    (inter_rightAdj : ∀ g ν, inter (rightAdj g) ν ≤ inter g ν)
    (leftAdj_iso : ∀ g μ ν,
      GComplex.QuasiIsomorphic (C.Hom (stack (leftAdj g) ν) (L μ)) (C.Hom (L ν) (stack g μ)))
    (rightAdj_iso : ∀ g μ ν,
      GComplex.QuasiIsomorphic (C.Hom (L μ) (stack (rightAdj g) ν)) (C.Hom (stack g μ) (L ν)))
    (to_cube : ∀ g μ, ∃ (σ : Type) (states : List σ) (fac : σ → Multiset (ShiftLabel ι)),
      StagedFiltration L (states.map fac) (C.yoneda (stack g μ)) ∧
        ∀ s ∈ states, (∀ t ∈ fac s, 0 ≤ t.deg) ∨ (∀ t ∈ fac s, inter g t.1 < inter g μ))
    (from_cube : ∀ g μ, ∃ (σ : Type) (states : List σ) (fac : σ → Multiset (ShiftLabel ι)),
      StagedFiltration (P := C.op) L (states.map fac) (C.op.yoneda (stack g μ)) ∧
        ∀ s ∈ states, (∀ t ∈ fac s, 0 ≤ t.deg) ∨ (∀ t ∈ fac s, inter g t.1 < inter g μ)) :
    ExactStackingInputs C L stack where
  simples := simples
  inter := inter
  leftAdj := leftAdj
  rightAdj := rightAdj
  inter_leftAdj := inter_leftAdj
  inter_rightAdj := inter_rightAdj
  leftAdj_hom g μ ν h := GComplex.CohGE.of_quasiIsomorphic (leftAdj_iso g μ ν) h
  rightAdj_hom g μ ν h := GComplex.CohGE.of_quasiIsomorphic (rightAdj_iso g μ ν) h
  to_filtration g μ := by
    obtain ⟨σ, states, fac, F, hst⟩ := to_cube g μ
    refine ⟨(states.map fac).sum, 0, F.simpleFiltration 0, fun t ht hlt => ?_⟩
    obtain ⟨m, hm, htm⟩ := StagedFiltration.exists_mem_of_mem_sum ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
    rcases hst s hs with hge | hsm
    · exact absurd (hge t htm) (not_le.mpr hlt)
    · exact hsm t htm
  from_filtration g μ := by
    obtain ⟨σ, states, fac, F, hst⟩ := from_cube g μ
    refine ⟨(states.map fac).sum, 0, F.simpleFiltration 0, fun t ht hlt => ?_⟩
    obtain ⟨m, hm, htm⟩ := StagedFiltration.exists_mem_of_mem_sum ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
    rcases hst s hs with hge | hsm
    · exact absurd (hge t htm) (not_le.mpr hlt)
    · exact hsm t htm

end ExactStackingProof

end DGCat

end ExoticS4
