/-
Associativity of relative gluing composition.
Route S K.9; F l.562–576.
-/
module

public import ExoticS4.Lib.Strict.RelativeCoefficientAssoc
public import ExoticS4.Lib.Strict.BarShuffleNaturality
public import ExoticS4.Lib.Strict.BarTensorShuffleAssoc

/-!
# Relative gluing as a dg category

Horizontal stacking and the external two-sided shuffle give an associative
composition with the length-zero identity of the seam.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.DGCat

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- Equal seam functors and equal transported coefficients give equal bar pushforwards. -/
private theorem DGFunctor.pushBarTensor_eq_of_components (F G : DGFunctor C D) (e : F = G)
    (M : C.RightModule) (M' : D.RightModule) (L : C.LeftModule) (L' : D.LeftModule)
    (φ : M.Hom (F.restrictRight M')) (φ' : M.Hom (G.restrictRight M'))
    (ψ : L.Hom (F.restrictLeft L')) (ψ' : L.Hom (G.restrictLeft L'))
    (hM : ∀ a m, cast (congrArg (fun b => (M'.obj b).V) (congrArg (fun H => H.obj a) e))
      ((φ.app a).f m) = (φ'.app a).f m)
    (hL : ∀ a l, cast (congrArg (fun b => (L'.obj b).V) (congrArg (fun H => H.obj a) e))
      ((ψ.app a).f l) = (ψ'.app a).f l)
    (z : (barTensor M L).V) : (F.pushBarTensor φ ψ).f z = (G.pushBarTensor φ' ψ').f z := by
  subst F
  have hφ : φ = φ' := by
    have h : φ.app = φ'.app := by
      funext a
      exact GComplex.Hom.ext (LinearMap.ext (hM a))
    rcases φ with ⟨app, natural⟩
    rcases φ' with ⟨app', natural'⟩
    cases h
    rfl
  have hψ : ψ = ψ' := by
    have h : ψ.app = ψ'.app := by
      funext a
      exact GComplex.Hom.ext (LinearMap.ext (hL a))
    rcases ψ with ⟨app, natural⟩
    rcases ψ' with ⟨app', natural'⟩
    cases h
    rfl
  subst φ
  subst ψ
  rfl

end ExoticS4.DGCat

namespace ExoticS4.GComplex

open TensorProduct

variable {k : Type} [CommRing k]

/-- Three homogeneous factors determine a map out of their iterated tensor. -/
private theorem tensor_hom_ext₃ (A B C : GComplex k) {W : Type} [AddCommGroup W] [Module k W]
    {f g : ((A.tensor B).tensor C).V →ₗ[k] W}
    (hfg : ∀ h₁ q₁ h₂ q₂ h₃ q₃ (x : A.V) (y : B.V) (z : C.V),
      x ∈ A.deg h₁ q₁ → y ∈ B.deg h₂ q₂ → z ∈ C.deg h₃ q₃ →
        f ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = g ((x ⊗ₜ[k] y) ⊗ₜ[k] z)) : f = g := by
  refine tensor_hom_ext (A.tensor B) C fun h q hz qz xy z hxy hz_mem => ?_
  refine (tensorDeg_le A B
    (S := LinearMap.eqLocus
      (f ∘ₗ (TensorProduct.mk k (A.tensor B).V C.V).flip z)
      (g ∘ₗ (TensorProduct.mk k (A.tensor B).V C.V).flip z))
    fun hx qx x y hx_mem hy_mem => ?_) hxy
  exact hfg hx qx (h - hx) (q - qx) hz qz x y z hx_mem hy_mem hz_mem

end ExoticS4.GComplex

namespace ExoticS4.Strict.DGBicat

open DGCat TensorProduct BarShuffle

variable {k : Type} [CommRing k] {A : DGBicat k}

private theorem relTensorStack_assoc (R : A.RightFamily) (L : A.LeftFamily)
    (x y z w : RelTensorObj R L) (u : (relTensorHom R L x y).V) (v : (relTensorHom R L y z).V)
    (t : (relTensorHom R L z w).V) :
    (relTensorStack R L x z w).f ((relTensorStack R L x y z).f (u ⊗ₜ[k] v) ⊗ₜ[k] t) =
      (relTensorStack R L x y w).f (u ⊗ₜ[k] (relTensorStack R L y z w).f (v ⊗ₜ[k] t)) := by
  let C := A.Cat x.1 y.1
  let D := A.Cat y.1 z.1
  let E := A.Cat z.1 w.1
  let M := R.homModule x.2.1 y.2.1
  let N := R.homModule y.2.1 z.2.1
  let P := R.homModule z.2.1 w.2.1
  let J := L.homModule x.2.2 y.2.2
  let K := L.homModule y.2.2 z.2.2
  let Q := L.homModule z.2.2 w.2.2
  let F := A.hcomp x.1 y.1 z.1
  let G := A.hcomp y.1 z.1 w.1
  let H₁ := A.hcomp x.1 z.1 w.1
  let H₂ := A.hcomp x.1 y.1 w.1
  let ψ₁ := R.composeModule x.2.1 y.2.1 z.2.1
  let ψ₂ := R.composeModule y.2.1 z.2.1 w.2.1
  let ψ₃ := R.composeModule x.2.1 z.2.1 w.2.1
  let ψ₄ := R.composeModule x.2.1 y.2.1 w.2.1
  let φ₁ := L.composeModule x.2.2 y.2.2 z.2.2
  let φ₂ := L.composeModule y.2.2 z.2.2 w.2.2
  let φ₃ := L.composeModule x.2.2 z.2.2 w.2.2
  let φ₄ := L.composeModule x.2.2 y.2.2 w.2.2
  let iC := DGFunctor.id C
  let iE := DGFunctor.id E
  let F₁ := F.tensor iE
  let F₂ := iC.tensor G
  let S₁ := H₁.compFunctor F₁
  let S₂ := H₂.compFunctor F₂
  let A₃ := tensorAssocFunctor C D E
  let α := ψ₁.boxtimes F iE (DGFunctor.idRightHom P)
  let β := φ₁.boxtimes F iE (DGFunctor.idLeftHom Q)
  let γ := (DGFunctor.idRightHom M).boxtimes iC G ψ₂
  let δ := (DGFunctor.idLeftHom J).boxtimes iC G φ₂
  let ψL := DGFunctor.compRightHom F₁ H₁ α ψ₃
  let φL := DGFunctor.compLeftHom F₁ H₁ β φ₃
  let ψR := DGFunctor.compRightHom F₂ H₂ γ ψ₄
  let φR := DGFunctor.compLeftHom F₂ H₂ δ φ₄
  let ψA := boxtimesAssocRightHom M N P
  let φA := boxtimesAssocLeftHom J K Q
  let left := (barTensorShuffle (M.boxtimes N) P (J.boxtimes K) Q).f
    ((barTensorShuffle M N J K).f (u ⊗ₜ[k] v) ⊗ₜ[k] t)
  let right := (barTensorShuffle M (N.boxtimes P) J (K.boxtimes Q)).f
    (u ⊗ₜ[k] (barTensorShuffle N P K Q).f (v ⊗ₜ[k] t))
  have hl :
      (relTensorStack R L x z w).f ((relTensorStack R L x y z).f (u ⊗ₜ[k] v) ⊗ₜ[k] t) =
        (S₁.pushBarTensor ψL φL).f left := by
    have h := barTensorShuffle_natural F iE ψ₁ (DGFunctor.idRightHom P) φ₁ (DGFunctor.idLeftHom Q)
      ((barTensorShuffle M N J K).f (u ⊗ₜ[k] v)) t
    rw [DGFunctor.pushBarTensor_id] at h
    have h' : (F₁.pushBarTensor α β).f left =
        (barTensorShuffle (R.homModule x.2.1 z.2.1) P (L.homModule x.2.2 z.2.2) Q).f
          ((relTensorStack R L x y z).f (u ⊗ₜ[k] v) ⊗ₜ[k] t) := h
    exact (congrArg (H₁.pushBarTensor ψ₃ φ₃).f h'.symm).trans
      (DGFunctor.pushBarTensor_comp F₁ H₁ α ψ₃ β φ₃ left)
  have hr :
      (relTensorStack R L x y w).f (u ⊗ₜ[k] (relTensorStack R L y z w).f (v ⊗ₜ[k] t)) =
        (S₂.pushBarTensor ψR φR).f right := by
    have h := barTensorShuffle_natural iC G (DGFunctor.idRightHom M) ψ₂ (DGFunctor.idLeftHom J) φ₂
      u ((barTensorShuffle N P K Q).f (v ⊗ₜ[k] t))
    rw [DGFunctor.pushBarTensor_id] at h
    have h' : (F₂.pushBarTensor γ δ).f right =
        (barTensorShuffle M (R.homModule y.2.1 w.2.1) J (L.homModule y.2.2 w.2.2)).f
          (u ⊗ₜ[k] (relTensorStack R L y z w).f (v ⊗ₜ[k] t)) := h
    exact (congrArg (H₂.pushBarTensor ψ₄ φ₄).f h'.symm).trans
      (DGFunctor.pushBarTensor_comp F₂ H₂ γ ψ₄ δ φ₄ right)
  have hA : (A₃.pushBarTensor ψA φA).f left = right := barTensorShuffle_assoc M N P J K Q u v t
  refine hl.trans ((Eq.trans ?_ (congrArg (S₂.pushBarTensor ψR φR).f hA)).trans hr.symm)
  refine Eq.trans ?_ (DGFunctor.pushBarTensor_comp A₃ S₂ ψA ψR φA φR left).symm
  refine DGFunctor.pushBarTensor_eq_of_components S₁ (S₂.compFunctor A₃)
    (A.hcompFunctor_assoc x.1 y.1 z.1 w.1) ((M.boxtimes N).boxtimes P) (R.homModule x.2.1 w.2.1)
    ((J.boxtimes K).boxtimes Q) (L.homModule x.2.2 w.2.2) ψL (DGFunctor.compRightHom A₃ S₂ ψA ψR)
    φL (DGFunctor.compLeftHom A₃ S₂ φA φR) ?_ ?_ left
  · rintro ⟨⟨a, b⟩, c⟩ n
    let e := R.castCoefficient x.2.1 w.2.1 (A.mul_assoc a b c)
    refine (R.castCoefficient_f x.2.1 w.2.1 (A.mul_assoc a b c) _).symm.trans ?_
    refine LinearMap.congr_fun (f := e.f ∘ₗ (ψL.app ((a, b), c)).f)
      (g := ((DGFunctor.compRightHom A₃ S₂ ψA ψR).app ((a, b), c)).f) ?_ n
    refine GComplex.tensor_hom_ext₃ (M.obj a) (N.obj b) (P.obj c)
      fun hm qm hn qn ht qt m n t hm_mem hn_mem ht_mem => ?_
    exact R.composeCoefficients_assoc x.2.1 y.2.1 z.2.1 w.2.1 a b c hm_mem hn_mem ht_mem
  · rintro ⟨⟨a, b⟩, c⟩ n
    let e := L.castCoefficient x.2.2 w.2.2 (A.mul_assoc a b c)
    refine (L.castCoefficient_f x.2.2 w.2.2 (A.mul_assoc a b c) _).symm.trans ?_
    refine LinearMap.congr_fun (f := e.f ∘ₗ (φL.app ((a, b), c)).f)
      (g := ((DGFunctor.compLeftHom A₃ S₂ φA φR).app ((a, b), c)).f) ?_ n
    refine GComplex.tensor_hom_ext₃ (J.obj a) (K.obj b) (Q.obj c)
      fun hm qm hn qn ht qt m n t hm_mem hn_mem ht_mem => ?_
    exact L.composeCoefficients_assoc x.2.2 y.2.2 z.2.2 w.2.2 a b c hm_mem hn_mem ht_mem

private theorem relTensorComp_eq_stack (R : A.RightFamily) (L : A.LeftFamily)
    (x y z : RelTensorObj R L) {u : (relTensorHom R L x y).V} {v : (relTensorHom R L y z).V}
    {hu qu hv qv : ℤ} (hu_mem : u ∈ (relTensorHom R L x y).deg hu qu)
    (hv_mem : v ∈ (relTensorHom R L y z).deg hv qv) :
    (relTensorComp R L x y z).f (v ⊗ₜ[k] u) =
      (Int.negOnePow (hv * hu) : ℤ) • (relTensorStack R L x y z).f (u ⊗ₜ[k] v) :=
  (congrArg (relTensorStack R L x y z).f (GComplex.koszul_tmul _ _ hv_mem hu_mem)).trans
    (map_zsmul (relTensorStack R L x y z).f _ _)

/-- Relative gluing composition is associative on all chains (F l.562–576). -/
theorem relTensorComp_assoc (R : A.RightFamily) (L : A.LeftFamily)
    (x y z w : RelTensorObj R L) (u : (relTensorHom R L x y).V) (v : (relTensorHom R L y z).V)
    (t : (relTensorHom R L z w).V) :
    (relTensorComp R L x y w).f ((relTensorComp R L y z w).f (t ⊗ₜ[k] v) ⊗ₜ[k] u) =
      (relTensorComp R L x z w).f (t ⊗ₜ[k] (relTensorComp R L x y z).f (v ⊗ₜ[k] u)) := by
  let U := relTensorHom R L x y
  let V := relTensorHom R L y z
  let W := relTensorHom R L z w
  let S := relTensorHom R L y w
  let T := relTensorHom R L x z
  let lhs := (relTensorComp R L x y w).f ∘ₗ TensorProduct.map (relTensorComp R L y z w).f
    (LinearMap.id : U.V →ₗ[k] U.V)
  let rhs := (relTensorComp R L x z w).f ∘ₗ TensorProduct.map (LinearMap.id : W.V →ₗ[k] W.V)
    (relTensorComp R L x y z).f ∘ₗ (GComplex.tensorAssoc W V U).f
  suffices h : lhs = rhs from LinearMap.congr_fun h ((t ⊗ₜ[k] v) ⊗ₜ[k] u)
  refine GComplex.tensor_hom_ext₃ W V U fun ht qt hv qv hu qu t' v' u' ht_mem hv_mem hu_mem => ?_
  let tv := (relTensorComp R L y z w).f (t' ⊗ₜ[k] v')
  let vu := (relTensorComp R L x y z).f (v' ⊗ₜ[k] u')
  have htv : tv ∈ S.deg (ht + hv) (qt + qv) :=
    (relTensorComp R L y z w).deg_le _ _ (GComplex.tmul_mem_tensorDeg _ _ ht_mem hv_mem rfl rfl)
  have hvu : vu ∈ T.deg (hv + hu) (qv + qu) :=
    (relTensorComp R L x y z).deg_le _ _ (GComplex.tmul_mem_tensorDeg _ _ hv_mem hu_mem rfl rfl)
  change (relTensorComp R L x y w).f (tv ⊗ₜ[k] u') =
    (relTensorComp R L x z w).f (t' ⊗ₜ[k] vu)
  rw [relTensorComp_eq_stack R L x y w hu_mem htv, relTensorComp_eq_stack R L x z w hvu ht_mem]
  dsimp only [tv, vu]
  rw [relTensorComp_eq_stack R L y z w hv_mem ht_mem,
    relTensorComp_eq_stack R L x y z hu_mem hv_mem,
    tmul_zsmul'', zsmul_tmul'', map_zsmul, map_zsmul, smul_smul, smul_smul,
    ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
  have hSign : (ht + hv) * hu + ht * hv = ht * (hv + hu) + hv * hu := by ring
  rw [hSign]
  exact congrArg ((Int.negOnePow _ : ℤ) • ·) (relTensorStack_assoc R L x y z w u' v' t').symm

/-- The relative tensor product dg category of the two strict families along the seam
(F l.254–261, 562–576). -/
def relTensor (R : A.RightFamily) (L : A.LeftFamily) : DGCat k where
  Obj := RelTensorObj R L
  Hom := relTensorHom R L
  comp := relTensorComp R L
  id := relTensorUnit R L
  id_deg := relTensorUnit_mem R L
  id_closed := relTensorUnit_closed R L
  id_comp := relTensorComp_unitLater R L
  comp_id := relTensorComp_unitEarlier R L
  assoc := relTensorComp_assoc R L

end ExoticS4.Strict.DGBicat
