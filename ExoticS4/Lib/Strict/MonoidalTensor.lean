/-
External product of strict monoidal dg categories.
Route S K.10b; X l.3211–3233.
-/
module

public import ExoticS4.Lib.Strict.RelativeCategory

/-!
# The tensor product of independent seam categories

The multiplication rearranges the middle factors with the Koszul symmetry.
The underlying actions on the two coordinates remain independent.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.DGCat

open TensorProduct

variable {k : Type} [CommRing k]

set_option maxHeartbeats 900000 in
-- Elaboration compares the nested product objects on both sides of the inverse associator.
/-- Inverse of the dg tensor associator. -/
def tensorAssocInvFunctor (C D E : DGCat k) :
    DGFunctor (C.tensor (D.tensor E)) ((C.tensor D).tensor E) where
  obj x := ((x.1, x.2.1), x.2.2)
  map x y := GComplex.tensorAssocInv (C.Hom x.1 y.1) (D.Hom x.2.1 y.2.1) (E.Hom x.2.2 y.2.2)
  map_id _ := rfl
  map_comp x y z f g := by
    rcases x with ⟨x₁, x₂, x₃⟩
    rcases y with ⟨y₁, y₂, y₃⟩
    rcases z with ⟨z₁, z₂, z₃⟩
    let F := tensorAssocFunctor C D E
    let C₁ := (C.tensor D).tensor E
    let C₂ := C.tensor (D.tensor E)
    let x' : C₁.Obj := ((x₁, x₂), x₃)
    let y' : C₁.Obj := ((y₁, y₂), y₃)
    let z' : C₁.Obj := ((z₁, z₂), z₃)
    let x : C₂.Obj := (x₁, (x₂, x₃))
    let y : C₂.Obj := (y₁, (y₂, y₃))
    let z : C₂.Obj := (z₁, (z₂, z₃))
    let e₁ := TensorProduct.assoc k (C.Hom x₁ y₁).V (D.Hom x₂ y₂).V (E.Hom x₃ y₃).V
    let e₂ := TensorProduct.assoc k (C.Hom y₁ z₁).V (D.Hom y₂ z₂).V (E.Hom y₃ z₃).V
    let e₃ := TensorProduct.assoc k (C.Hom x₁ z₁).V (D.Hom x₂ z₂).V (E.Hom x₃ z₃).V
    let fg := (C₂.comp x y z).f (g ⊗ₜ[k] f)
    let gf' := (C₁.comp x' y' z').f (e₂.symm g ⊗ₜ[k] e₁.symm f)
    have h : e₃ gf' = (C₂.comp x y z).f (e₂ (e₂.symm g) ⊗ₜ[k] e₁ (e₁.symm f)) :=
      F.map_comp x' y' z' (e₁.symm f) (e₂.symm g)
    have hs : e₃ gf' = fg := h.trans
      (congrArg₂ (fun u v => (C₂.comp x y z).f (u ⊗ₜ[k] v))
        (e₂.apply_symm_apply g) (e₁.apply_symm_apply f))
    exact e₃.injective ((e₃.apply_symm_apply fg).trans hs.symm)

/-- The graded interchange functor for two independent tensor products. -/
def middleFourFunctor (A B C D : DGCat k) :
    DGFunctor ((A.tensor B).tensor (C.tensor D)) ((A.tensor C).tensor (B.tensor D)) :=
  (tensorAssocInvFunctor A C (B.tensor D)).compFunctor
    (((DGFunctor.id A).tensor
      ((tensorAssocFunctor C B D).compFunctor
        (((braid B C).tensor (DGFunctor.id D)).compFunctor
          (tensorAssocInvFunctor B C D)))).compFunctor
      (tensorAssocFunctor A B (C.tensor D)))

theorem tensor_castHom_tmul (C D : DGCat k)
    {a a' b b' : C.Obj} {x x' y y' : D.Obj}
    (ha : a = a') (hb : b = b') (hx : x = x') (hy : y = y')
    (u : (C.Hom a b).V) (v : (D.Hom x y).V) :
    ((C.tensor D).castHom (Prod.ext ha hx : (a, x) = (a', x'))
      (Prod.ext hb hy : (b, y) = (b', y'))).f (u ⊗ₜ[k] v) =
      (C.castHom ha hb).f u ⊗ₜ[k] (D.castHom hx hy).f v := by
  subst a'
  subst b'
  subst x'
  subst y'
  rfl

end ExoticS4.DGCat

namespace ExoticS4.Strict.StrictMonoidalDGCat

open DGCat TensorProduct

variable {k : Type} [CommRing k]

/-- Multiplication of two independent seam categories with signed interchange. -/
def tensorMul (A B : StrictMonoidalDGCat k) :
    DGFunctor ((A.cat.tensor B.cat).tensor (A.cat.tensor B.cat)) (A.cat.tensor B.cat) :=
  (A.mul.tensor B.mul).compFunctor (middleFourFunctor A.cat B.cat A.cat B.cat)

set_option maxHeartbeats 1500000 in
-- Expand the middle-factor map on a pure tensor before comparing the carrier types.
theorem tensorMul_tmul (A B : StrictMonoidalDGCat k)
    {a a' b b' : A.cat.Obj} {d d' e e' : B.cat.Obj}
    {j : (B.cat.Hom d d').V} {g : (A.cat.Hom b b').V} {hj qj hg qg : ℤ}
    (k₁ : (A.cat.Hom a a').V) (k₂ : (B.cat.Hom e e').V)
    (hj_mem : j ∈ (B.cat.Hom d d').deg hj qj) (hg_mem : g ∈ (A.cat.Hom b b').deg hg qg) :
    (tensorMul A B).onTensor (a := (a, d)) (b := (a', d')) (c := (b, e)) (d := (b', e'))
      (k₁ ⊗ₜ[k] j) (g ⊗ₜ[k] k₂) =
      (Int.negOnePow (hj * hg) : ℤ) •
        ((A.mul.onTensor k₁ g ⊗ₜ[k] B.mul.onTensor j k₂) :
          ((A.cat.Hom (A.mul.obj (a, b)) (A.mul.obj (a', b'))).tensor
            (B.cat.Hom (B.mul.obj (d, e)) (B.mul.obj (d', e')))).V) := by
  let U := A.cat.Hom a a'
  let V := B.cat.Hom d d'
  let W := A.cat.Hom b b'
  let J := B.cat.Hom e e'
  let F := (A.mul.tensor B.mul).map ((a, b), (d, e)) ((a', b'), (d', e'))
  let h := GComplex.middleFour_tmul U V W J k₁ k₂ hj_mem hg_mem
  change F.f
      ((GComplex.tensorAssocInv U W (V.tensor J)).f
        (((GComplex.Hom.id U).tensorMap ((GComplex.tensorAssoc W V J).comp
          (((GComplex.koszulHom V W).tensorMap (GComplex.Hom.id J)).comp
            (GComplex.tensorAssocInv V W J)))).f
              ((GComplex.tensorAssoc U V (W.tensor J)).f
                ((k₁ ⊗ₜ[k] j) ⊗ₜ[k] (g ⊗ₜ[k] k₂))))) = _
  exact (congrArg F.f h).trans (map_zsmul F.f _ _)

theorem tensorMul_leftRight_obj (A B : StrictMonoidalDGCat k) (a : A.cat.Obj) (b : B.cat.Obj) :
    (tensorMul A B).obj ((a, B.unitObj), (A.unitObj, b)) = (a, b) := by
  change (A.mul.obj (a, A.unitObj), B.mul.obj (B.unitObj, b)) = (a, b)
  exact Prod.ext (A.mul_unit a) (B.unit_mul b)

theorem tensorMul_rightLeft_obj (A B : StrictMonoidalDGCat k) (a : A.cat.Obj) (b : B.cat.Obj) :
    (tensorMul A B).obj ((A.unitObj, b), (a, B.unitObj)) = (a, b) := by
  change (A.mul.obj (A.unitObj, a), B.mul.obj (b, B.unitObj)) = (a, b)
  exact Prod.ext (A.unit_mul a) (B.mul_unit b)

/-- Stacking a first-coordinate band and a second-coordinate band gives their pure tensor. -/
theorem tensorMul_leftRight (A B : StrictMonoidalDGCat k)
    {a a' : A.cat.Obj} {b b' : B.cat.Obj} (f : (A.cat.Hom a a').V) (g : (B.cat.Hom b b').V) :
    ((A.cat.tensor B.cat).castHom (tensorMul_leftRight_obj A B a b)
      (tensorMul_leftRight_obj A B a' b')).f
      ((tensorMul A B).onTensor (a := (a, B.unitObj)) (b := (a', B.unitObj))
        (c := (A.unitObj, b)) (d := (A.unitObj, b'))
        (f ⊗ₜ[k] B.cat.id B.unitObj) (A.cat.id A.unitObj ⊗ₜ[k] g)) = f ⊗ₜ[k] g := by
  have h := tensorMul_tmul A B f g (B.cat.id_deg B.unitObj) (A.cat.id_deg A.unitObj)
  simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at h
  refine (congrArg ((A.cat.tensor B.cat).castHom (tensorMul_leftRight_obj A B a b)
    (tensorMul_leftRight_obj A B a' b')).f h).trans ?_
  exact (tensor_castHom_tmul A.cat B.cat (A.mul_unit a) (A.mul_unit a')
    (B.unit_mul b) (B.unit_mul b') _ _).trans
      (congrArg₂ (fun f g => f ⊗ₜ[k] g) (A.mul_unit_hom a a' f) (B.unit_mul_hom b b' g))

/-- Reversing the order of the independent bands gives the Koszul interchange sign. -/
theorem tensorMul_rightLeft (A B : StrictMonoidalDGCat k)
    {a a' : A.cat.Obj} {b b' : B.cat.Obj} {f : (A.cat.Hom a a').V} {g : (B.cat.Hom b b').V}
    {hf qf hg qg : ℤ} (hf_mem : f ∈ (A.cat.Hom a a').deg hf qf)
    (hg_mem : g ∈ (B.cat.Hom b b').deg hg qg) :
    ((A.cat.tensor B.cat).castHom (tensorMul_rightLeft_obj A B a b)
      (tensorMul_rightLeft_obj A B a' b')).f
      ((tensorMul A B).onTensor (a := (A.unitObj, b)) (b := (A.unitObj, b'))
        (c := (a, B.unitObj)) (d := (a', B.unitObj))
        (A.cat.id A.unitObj ⊗ₜ[k] g) (f ⊗ₜ[k] B.cat.id B.unitObj)) =
      (Int.negOnePow (hg * hf) : ℤ) •
        (f ⊗ₜ[k] g : ((A.cat.tensor B.cat).Hom (a, b) (a', b')).V) := by
  let e := ((A.cat.tensor B.cat).castHom (tensorMul_rightLeft_obj A B a b)
    (tensorMul_rightLeft_obj A B a' b')).f
  have h := tensorMul_tmul A B (A.cat.id A.unitObj) (B.cat.id B.unitObj) hg_mem hf_mem
  refine (congrArg e h).trans ((map_zsmul e _ _).trans ?_)
  exact congrArg ((Int.negOnePow (hg * hf) : ℤ) • ·)
    ((tensor_castHom_tmul A.cat B.cat (A.unit_mul a) (A.unit_mul a')
      (B.mul_unit b) (B.mul_unit b') _ _).trans
        (congrArg₂ (fun f g => f ⊗ₜ[k] g) (A.unit_mul_hom a a' f) (B.mul_unit_hom b b' g)))

theorem tensorMul_unitL_obj (A B : StrictMonoidalDGCat k) (a : (A.cat.tensor B.cat).Obj) :
    (tensorMul A B).obj ((A.unitObj, B.unitObj), a) = a := by
  change (A.mul.obj (A.unitObj, a.1), B.mul.obj (B.unitObj, a.2)) = (a.1, a.2)
  exact Prod.ext (A.unit_mul a.1) (B.unit_mul a.2)

theorem tensorMul_unitR_obj (A B : StrictMonoidalDGCat k) (a : (A.cat.tensor B.cat).Obj) :
    (tensorMul A B).obj (a, (A.unitObj, B.unitObj)) = a := by
  change (A.mul.obj (a.1, A.unitObj), B.mul.obj (a.2, B.unitObj)) = (a.1, a.2)
  exact Prod.ext (A.mul_unit a.1) (B.mul_unit a.2)

theorem tensorMul_assoc_obj (A B : StrictMonoidalDGCat k) (a b c : (A.cat.tensor B.cat).Obj) :
    (tensorMul A B).obj ((tensorMul A B).obj (a, b), c) =
      (tensorMul A B).obj (a, (tensorMul A B).obj (b, c)) := by
  change (A.mul.obj (A.mul.obj (a.1, b.1), c.1), B.mul.obj (B.mul.obj (a.2, b.2), c.2)) =
    (A.mul.obj (a.1, A.mul.obj (b.1, c.1)), B.mul.obj (a.2, B.mul.obj (b.2, c.2)))
  exact Prod.ext (A.mul_assoc a.1 b.1 c.1) (B.mul_assoc a.2 b.2 c.2)

set_option maxHeartbeats 900000 in
-- Elaboration identifies the coordinate transports with the transport in the product.
theorem tensorMul_unit_left (A B : StrictMonoidalDGCat k)
    (a b : (A.cat.tensor B.cat).Obj) (u : ((A.cat.tensor B.cat).Hom a b).V) :
    ((A.cat.tensor B.cat).castHom (tensorMul_unitL_obj A B a) (tensorMul_unitL_obj A B b)).f
        ((tensorMul A B).onTensor ((A.cat.tensor B.cat).id (A.unitObj, B.unitObj)) u) = u := by
  let T := A.cat.tensor B.cat
  let i : T.Obj := (A.unitObj, B.unitObj)
  let F := tensorMul A B
  let ea := tensorMul_unitL_obj A B a
  let eb := tensorMul_unitL_obj A B b
  let l := (T.castHom ea eb).f ∘ₗ
    (F.map (i, a) (i, b)).f ∘ₗ TensorProduct.mk k (T.Hom i i).V (T.Hom a b).V (T.id i)
  suffices h : l = LinearMap.id from LinearMap.congr_fun h u
  refine GComplex.tensor_hom_ext (A.cat.Hom a.1 b.1) (B.cat.Hom a.2 b.2)
    fun h q _ _ x y hx_mem _ => ?_
  change (T.castHom ea eb).f
    (F.onTensor (A.cat.id A.unitObj ⊗ₜ[k] B.cat.id B.unitObj) (x ⊗ₜ[k] y)) = x ⊗ₜ[k] y
  have h := tensorMul_tmul A B (A.cat.id A.unitObj) y (B.cat.id_deg B.unitObj) hx_mem
  simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at h
  exact (congrArg (T.castHom ea eb).f h).trans
    ((tensor_castHom_tmul A.cat B.cat (A.unit_mul a.1) (A.unit_mul b.1)
      (B.unit_mul a.2) (B.unit_mul b.2) _ _).trans
        (congrArg₂ (fun u v => u ⊗ₜ[k] v) (A.unit_mul_hom a.1 b.1 x) (B.unit_mul_hom a.2 b.2 y)))

set_option maxHeartbeats 900000 in
-- Elaboration identifies the coordinate transports with the transport in the product.
theorem tensorMul_unit_right (A B : StrictMonoidalDGCat k)
    (a b : (A.cat.tensor B.cat).Obj) (u : ((A.cat.tensor B.cat).Hom a b).V) :
    ((A.cat.tensor B.cat).castHom (tensorMul_unitR_obj A B a) (tensorMul_unitR_obj A B b)).f
        ((tensorMul A B).onTensor u ((A.cat.tensor B.cat).id (A.unitObj, B.unitObj))) = u := by
  let T := A.cat.tensor B.cat
  let i : T.Obj := (A.unitObj, B.unitObj)
  let F := tensorMul A B
  let ea := tensorMul_unitR_obj A B a
  let eb := tensorMul_unitR_obj A B b
  let l := (T.castHom ea eb).f ∘ₗ
    (F.map (a, i) (b, i)).f ∘ₗ (TensorProduct.mk k (T.Hom a b).V (T.Hom i i).V).flip (T.id i)
  suffices h : l = LinearMap.id from LinearMap.congr_fun h u
  refine GComplex.tensor_hom_ext (A.cat.Hom a.1 b.1) (B.cat.Hom a.2 b.2)
    fun _ _ h q x y _ hy_mem => ?_
  change (T.castHom ea eb).f
    (F.onTensor (x ⊗ₜ[k] y) (A.cat.id A.unitObj ⊗ₜ[k] B.cat.id B.unitObj)) = x ⊗ₜ[k] y
  have h := tensorMul_tmul A B x (B.cat.id B.unitObj) hy_mem (A.cat.id_deg A.unitObj)
  simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul] at h
  exact (congrArg (T.castHom ea eb).f h).trans
    ((tensor_castHom_tmul A.cat B.cat (A.mul_unit a.1) (A.mul_unit b.1)
      (B.mul_unit a.2) (B.mul_unit b.2) _ _).trans
        (congrArg₂ (fun u v => u ⊗ₜ[k] v) (A.mul_unit_hom a.1 b.1 x) (B.mul_unit_hom a.2 b.2 y)))

end ExoticS4.Strict.StrictMonoidalDGCat

namespace ExoticS4.GComplex

open TensorProduct

variable {k : Type} [CommRing k]

theorem tensorPairs_ext (A B C D E F : GComplex k) {W : Type} [AddCommGroup W] [Module k W]
    {f g : (((A.tensor B).tensor (C.tensor D)).tensor (E.tensor F)).V →ₗ[k] W}
    (hfg : ∀ ha qa hb qb hc qc hd qd he qe hf qf (a : A.V) (b : B.V) (c : C.V)
      (d : D.V) (e : E.V) (j : F.V), a ∈ A.deg ha qa → b ∈ B.deg hb qb →
        c ∈ C.deg hc qc → d ∈ D.deg hd qd → e ∈ E.deg he qe → j ∈ F.deg hf qf →
        f (((a ⊗ₜ[k] b) ⊗ₜ[k] (c ⊗ₜ[k] d)) ⊗ₜ[k] (e ⊗ₜ[k] j)) =
          g (((a ⊗ₜ[k] b) ⊗ₜ[k] (c ⊗ₜ[k] d)) ⊗ₜ[k] (e ⊗ₜ[k] j))) : f = g := by
  let AB := A.tensor B
  let CD := C.tensor D
  let EF := E.tensor F
  refine tensor_hom_ext₃ AB CD EF fun h₁ q₁ h₂ q₂ h₃ q₃ x y z hx hy hz => ?_
  let f₁ := f ∘ₗ (TensorProduct.mk k (AB.tensor CD).V EF.V).flip z ∘ₗ
    (TensorProduct.mk k AB.V CD.V).flip y
  let g₁ := g ∘ₗ (TensorProduct.mk k (AB.tensor CD).V EF.V).flip z ∘ₗ
    (TensorProduct.mk k AB.V CD.V).flip y
  refine (tensorDeg_le A B (S := LinearMap.eqLocus f₁ g₁)
    fun ha qa a b ha_mem hb_mem => ?_) hx
  let f₂ := f ∘ₗ (TensorProduct.mk k (AB.tensor CD).V EF.V).flip z ∘ₗ
    TensorProduct.mk k AB.V CD.V (a ⊗ₜ[k] b)
  let g₂ := g ∘ₗ (TensorProduct.mk k (AB.tensor CD).V EF.V).flip z ∘ₗ
    TensorProduct.mk k AB.V CD.V (a ⊗ₜ[k] b)
  refine (tensorDeg_le C D (S := LinearMap.eqLocus f₂ g₂)
    fun hc qc c d hc_mem hd_mem => ?_) hy
  let f₃ := f ∘ₗ TensorProduct.mk k (AB.tensor CD).V EF.V ((a ⊗ₜ[k] b) ⊗ₜ[k] (c ⊗ₜ[k] d))
  let g₃ := g ∘ₗ TensorProduct.mk k (AB.tensor CD).V EF.V ((a ⊗ₜ[k] b) ⊗ₜ[k] (c ⊗ₜ[k] d))
  refine (tensorDeg_le E F (S := LinearMap.eqLocus f₃ g₃)
    fun he qe e j he_mem hj_mem => ?_) hz
  exact hfg ha qa (h₁ - ha) (q₁ - qa) hc qc (h₂ - hc) (q₂ - qc) he qe (h₃ - he) (q₃ - qe)
    a b c d e j ha_mem hb_mem hc_mem hd_mem he_mem hj_mem

end ExoticS4.GComplex

namespace ExoticS4.Strict.StrictMonoidalDGCat

open DGCat TensorProduct

variable {k : Type} [CommRing k]

set_option maxHeartbeats 1500000 in
-- The sign comparison uses the two bracketings of three product morphism complexes.
theorem tensorMul_assoc (A B : StrictMonoidalDGCat k)
    (a a' b b' c c' : (A.cat.tensor B.cat).Obj)
    (u : ((A.cat.tensor B.cat).Hom a a').V) (v : ((A.cat.tensor B.cat).Hom b b').V)
    (w : ((A.cat.tensor B.cat).Hom c c').V) :
    ((A.cat.tensor B.cat).castHom
      (tensorMul_assoc_obj A B a b c) (tensorMul_assoc_obj A B a' b' c')).f
        ((tensorMul A B).onTensor ((tensorMul A B).onTensor u v) w) =
      (tensorMul A B).onTensor u ((tensorMul A B).onTensor v w) := by
  let T := A.cat.tensor B.cat
  let F := tensorMul A B
  let U := T.Hom a a'
  let V := T.Hom b b'
  let W := T.Hom c c'
  let e := T.castHom (tensorMul_assoc_obj A B a b c) (tensorMul_assoc_obj A B a' b' c')
  let l := e.f ∘ₗ (F.map (F.obj (a, b), c) (F.obj (a', b'), c')).f ∘ₗ
    TensorProduct.map (F.map (a, b) (a', b')).f (LinearMap.id : W.V →ₗ[k] W.V)
  let r := (F.map (a, F.obj (b, c)) (a', F.obj (b', c'))).f ∘ₗ
    TensorProduct.map (LinearMap.id : U.V →ₗ[k] U.V) (F.map (b, c) (b', c')).f ∘ₗ
      (GComplex.tensorAssoc U V W).f
  suffices h : l = r from LinearMap.congr_fun h ((u ⊗ₜ[k] v) ⊗ₜ[k] w)
  refine GComplex.tensorPairs_ext (A.cat.Hom a.1 a'.1) (B.cat.Hom a.2 a'.2)
    (A.cat.Hom b.1 b'.1) (B.cat.Hom b.2 b'.2) (A.cat.Hom c.1 c'.1) (B.cat.Hom c.2 c'.2)
    fun h₁ q₁ j₁ p₁ h₂ q₂ j₂ p₂ h₃ q₃ j₃ p₃ u₁ v₁ u₂ v₂ u₃ v₃ hu₁ hv₁ hu₂ hv₂ hu₃ hv₃ => ?_
  have hv₁₂ : B.mul.onTensor v₁ v₂ ∈
      (B.cat.Hom (B.mul.obj (a.2, b.2)) (B.mul.obj (a'.2, b'.2))).deg (j₁ + j₂) (p₁ + p₂) :=
    (B.mul.map (a.2, b.2) (a'.2, b'.2)).deg_le _ _
      (GComplex.tmul_mem_tensorDeg _ _ hv₁ hv₂ rfl rfl)
  have hu₂₃ : A.mul.onTensor u₂ u₃ ∈
      (A.cat.Hom (A.mul.obj (b.1, c.1)) (A.mul.obj (b'.1, c'.1))).deg (h₂ + h₃) (q₂ + q₃) :=
    (A.mul.map (b.1, c.1) (b'.1, c'.1)).deg_le _ _
      (GComplex.tmul_mem_tensorDeg _ _ hu₂ hu₃ rfl rfl)
  change e.f (F.onTensor (F.onTensor (u₁ ⊗ₜ[k] v₁) (u₂ ⊗ₜ[k] v₂)) (u₃ ⊗ₜ[k] v₃)) =
    F.onTensor (u₁ ⊗ₜ[k] v₁) (F.onTensor (u₂ ⊗ₜ[k] v₂) (u₃ ⊗ₜ[k] v₃))
  let fL := e.f ∘ₗ (F.map (F.obj (a, b), c) (F.obj (a', b'), c')).f ∘ₗ
    (TensorProduct.mk k (T.Hom (F.obj (a, b)) (F.obj (a', b'))).V W.V).flip (u₃ ⊗ₜ[k] v₃)
  let fR := (F.map (a, F.obj (b, c)) (a', F.obj (b', c'))).f ∘ₗ
    TensorProduct.mk k U.V (T.Hom (F.obj (b, c)) (F.obj (b', c'))).V (u₁ ⊗ₜ[k] v₁)
  have hL : fL (F.onTensor (u₁ ⊗ₜ[k] v₁) (u₂ ⊗ₜ[k] v₂)) =
      (Int.negOnePow (j₁ * h₂ + (j₁ + j₂) * h₃) : ℤ) •
        e.f (A.mul.onTensor (A.mul.onTensor u₁ u₂) u₃ ⊗ₜ[k]
          B.mul.onTensor (B.mul.onTensor v₁ v₂) v₃) := by
    refine (congrArg fL (tensorMul_tmul A B u₁ v₂ hv₁ hu₂)).trans ?_
    refine (map_zsmul fL _ _).trans ?_
    have hs := tensorMul_tmul A B (A.mul.onTensor u₁ u₂) v₃ hv₁₂ hu₃
    refine (congrArg ((Int.negOnePow (j₁ * h₂) : ℤ) • ·) (congrArg e.f hs)).trans ?_
    rw [map_zsmul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    rfl
  have hR : fR (F.onTensor (u₂ ⊗ₜ[k] v₂) (u₃ ⊗ₜ[k] v₃)) =
      (Int.negOnePow (j₂ * h₃ + j₁ * (h₂ + h₃)) : ℤ) •
        (A.mul.onTensor u₁ (A.mul.onTensor u₂ u₃) ⊗ₜ[k]
          B.mul.onTensor v₁ (B.mul.onTensor v₂ v₃)) := by
    refine (congrArg fR (tensorMul_tmul A B u₂ v₃ hv₂ hu₃)).trans ?_
    refine (map_zsmul fR _ _).trans ?_
    have hs := tensorMul_tmul A B u₁ (B.mul.onTensor v₂ v₃) hv₁ hu₂₃
    refine (congrArg ((Int.negOnePow (j₂ * h₃) : ℤ) • ·) hs).trans ?_
    rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  have he : j₁ * h₂ + (j₁ + j₂) * h₃ = j₂ * h₃ + j₁ * (h₂ + h₃) := by ring
  refine hL.trans (Eq.trans ?_ hR.symm)
  rw [he]
  refine congrArg ((Int.negOnePow _ : ℤ) • ·) ?_
  exact (tensor_castHom_tmul A.cat B.cat (A.mul_assoc a.1 b.1 c.1) (A.mul_assoc a'.1 b'.1 c'.1)
    (B.mul_assoc a.2 b.2 c.2) (B.mul_assoc a'.2 b'.2 c'.2) _ _).trans
      (congrArg₂ (fun u v => u ⊗ₜ[k] v)
        (A.mul_assoc_hom a.1 a'.1 b.1 b'.1 c.1 c'.1 u₁ u₂ u₃)
        (B.mul_assoc_hom a.2 a'.2 b.2 b'.2 c.2 c'.2 v₁ v₂ v₃))

/-- The strict monoidal dg category of two independent seams. -/
def tensor (A B : StrictMonoidalDGCat k) : StrictMonoidalDGCat k where
  cat := A.cat.tensor B.cat
  unitObj := (A.unitObj, B.unitObj)
  mul := tensorMul A B
  unit_mul := tensorMul_unitL_obj A B
  mul_unit := tensorMul_unitR_obj A B
  mul_assoc := tensorMul_assoc_obj A B
  unit_mul_hom := tensorMul_unit_left A B
  mul_unit_hom := tensorMul_unit_right A B
  mul_assoc_hom := tensorMul_assoc A B

end ExoticS4.Strict.StrictMonoidalDGCat
